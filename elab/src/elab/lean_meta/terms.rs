//! Lean's C++ term primitives on Lean objects (`kernel/instantiate.cpp`, `abstract.cpp`), for terms that
//! mention free variables or metavariables Lean code made and the engine does not know yet. Nodes are rebuilt
//! with Lean's constructors (`Lean.Expr.app._override`, ...), so their `data` is Lean's; subterms may be
//! handles, read through the same views as the interpreter's `case` and `proj`.
use crate::elab::lean_meta::lend::Lend as _;
use super::MetaHost;
use super::handles::term as expr;
use crate::core::Core;
use lean_rt::interp::{Host, R, Rt, Trap};
use lean_rt::obj::*;
use lean_rt::calls;
use lean_rt::typed::Fun;
use lean_rt::view::{List, Nat, Opt};
use lean_rt::views::{self as lean, DataValueView, ExprView, LevelView, LiteralView};
use rustc_hash::{FxHashMap, FxHashSet};

mod levels;
pub(super) mod constructors;
mod queries;
mod sharing;
mod normalize;
pub(super) mod transform;
mod classify;
mod mark;
mod apps;
pub(super) mod debug;

pub fn register<C: Core>(rt: &mut Rt<H<C>>) {
    levels::register(rt);
    constructors::register(rt);
    queries::register(rt);
    sharing::register(rt);
    normalize::register(rt);
    transform::register(rt);
    classify::register(rt);
    mark::register(rt);
    apps::register(rt);
}

type H<C> = MetaHost<C>;
/// A Lean term, borrowed.
type E<'a> = Ref<'a, lean::Expr>;

/// A Lean name, compared structurally and borrowed from the term or scope that owns it.
#[derive(Clone, Copy)]
struct NameKey<'a>(Ref<'a, lean::Name>);

impl std::hash::Hash for NameKey<'_> {
    fn hash<S: std::hash::Hasher>(&self, state: &mut S) { state.write_u64(self.0.hash()); }
}

impl PartialEq for NameKey<'_> {
    fn eq(&self, other: &Self) -> bool { self.0.eq(other.0) }
}

impl Eq for NameKey<'_> {}

const BVAR: usize = 0;
const FVAR: usize = 1;
const MVAR: usize = 2;
const SORT: usize = 3;
const CONST: usize = 4;
const APP: usize = 5;
const LAM: usize = 6;
const FORALL: usize = 7;
const LET: usize = 8;
const MDATA: usize = 10;
const PROJ: usize = 11;

/// The Lean functions the term primitives call, resolved and checked against their declarations at load.
pub(super) struct Fns {
    transform_visit: transform::Visit,
    sharing: sharing::Functions,
    mark: mark::Constants,
    classify: classify::Functions,
}

impl Fns {
    pub(super) fn resolve<C: Core>(rt: &mut Rt<H<C>>) -> Fns {
        fn typed<C: Core, A: lean_rt::typed::Args, T: lean_rt::typed::Param>(rt: &mut Rt<H<C>>, n: &str) -> Fun<A, T> {
            let f = super::fun(rt, n);
            rt.typed_fn(f)
        }
        Fns {
            transform_visit: transform::Visit::resolve(rt),
            sharing: sharing::Functions::resolve(rt),
            mark: mark::Constants::resolve(rt),
            classify: classify::Functions::resolve(rt),
        }
    }
}

/// The term primitives' Lean functions (resolved when the layer loads).
fn fns<C: Core>(rt: &Rt<H<C>>) -> &Fns {
    rt.host.term_fns.as_ref().expect("the meta layer's term functions are resolved at load")
}

/// Lean's `Expr.data` of a term, a handle or one of Lean's objects.
fn expr_data<C: Core>(rt: &mut Rt<H<C>>, e: E) -> R<u64> {
    super::handles::expr_data(rt, e.erase())
}
/// The term's variable flags and loose bound variable range, in `Expr.data`'s layout without its hash.
fn expr_flags<C: Core>(rt: &mut Rt<H<C>>, e: E) -> R<u64> {
    super::handles::expr_flags(rt, e.erase())
}
/// The engine's term for `e`, when it has a variable for each `e` mentions.
fn known_expr<C: Core>(h: &mut MetaHost<C>, e: E) -> R<Option<crate::expr::Expr>> {
    super::handles::known_expr(h, e.erase())
}
fn has_fvar<C: Core>(rt: &mut Rt<H<C>>, o: E) -> R<bool> {
    Ok((expr_flags(rt, o)? >> 40) & 1 == 1)
}
fn has_mvar<C: Core>(rt: &mut Rt<H<C>>, o: E) -> R<bool> {
    Ok((expr_flags(rt, o)? >> 41) & 1 == 1)
}

/// `Expr.bvar i`.
pub fn mk_bvar<C: Core>(rt: &mut Rt<H<C>>, i: usize) -> R<Obj<lean::Expr>> {
    calls::expr_bvar(rt, Obj::small(i))
}
/// `Expr.mdata d e`.
fn mk_mdata<C: Core>(rt: &mut Rt<H<C>>, d: Obj<lean::KVMap>, e: Obj<lean::Expr>) -> R<Obj<lean::Expr>> {
    calls::expr_mdata(rt, d, e)
}
/// `Expr.proj s i e`.
fn mk_proj<C: Core>(rt: &mut Rt<H<C>>, s: Obj<lean::Name>, i: Obj<Nat>, e: Obj<lean::Expr>) -> R<Obj<lean::Expr>> {
    calls::expr_proj(rt, s, i, e)
}
use constructors::{mk_app, mk_binding, mk_let, mk_mvar};
pub(super) use queries::expr_eq;

/// `EST.Out.ok v`.
fn io_ok<T>(v: Obj<T>) -> Obj<lean_rt::view::IoResult<T>> {
    Obj::<lean_rt::view::IoResult<T>>::ok(v)
}

/// A replacement callback: a subterm and its binder depth, and the replacement or `None` to visit its children.
type Replace<'f, C> = dyn FnMut(&mut Rt<H<C>>, E, u32) -> R<Option<Obj<lean::Expr>>> + 'f;

/// `replace`: the term with `f`'s replacements, `f` seeing each subterm and its binder depth.
fn replace<C: Core>(rt: &mut Rt<H<C>>, e: E, f: &mut Replace<C>) -> R<Obj<lean::Expr>> {
    let mut cache: FxHashMap<(usize, u32), Obj<lean::Expr>> = FxHashMap::default();
    go(rt, e, 0, f, &mut cache, true)
}

/// [`replace`] for an `f` whose replacements do not depend on the binder depth: a shared subterm is visited once
/// wherever it occurs, as Lean's `instantiateMVars` caches by the term alone.
fn replace_at_any_depth<C: Core>(rt: &mut Rt<H<C>>, e: E, f: &mut Replace<C>) -> R<Obj<lean::Expr>> {
    let mut cache: FxHashMap<(usize, u32), Obj<lean::Expr>> = FxHashMap::default();
    go(rt, e, 0, f, &mut cache, false)
}

fn go<C: Core>(rt: &mut Rt<H<C>>, e: E, off: u32, f: &mut Replace<C>, cache: &mut FxHashMap<(usize, u32), Obj<lean::Expr>>, by_depth: bool) -> R<Obj<lean::Expr>> {
    let shared = e.is_shared();
    let key = (e.addr(), if by_depth { off } else { 0 });
    if shared && let Some(r) = cache.get(&key) {
        return Ok(r.clone());
    }
    let r = match f(rt, e, off)? {
        Some(r) => r,
        None => match e.view(rt)? {
            ExprView::App(v) => {
                let (x, y) = (v.fn_(rt)?, v.arg(rt)?);
                let a = go(rt, x, off, f, cache, by_depth)?;
                let b = go(rt, y, off, f, cache, by_depth)?;
                if a.borrow().same(x) && b.borrow().same(y) { drop((a, b)); e.to_owned() }
                else { mk_app(rt, a, b)? }
            }
            ExprView::Lam(v) => {
                let (x, y) = (v.binder_type(rt)?, v.body(rt)?);
                let ty = go(rt, x, off, f, cache, by_depth)?;
                let b = go(rt, y, off + 1, f, cache, by_depth)?;
                if ty.borrow().same(x) && b.borrow().same(y) { drop((ty, b)); e.to_owned() }
                else {
                    let n = v.binder_name(rt)?.to_owned();
                    let bi = v.binder_info(rt)?;
                    mk_binding(rt, LAM, n, ty, b, bi)?
                }
            }
            ExprView::ForallE(v) => {
                let (x, y) = (v.binder_type(rt)?, v.body(rt)?);
                let ty = go(rt, x, off, f, cache, by_depth)?;
                let b = go(rt, y, off + 1, f, cache, by_depth)?;
                if ty.borrow().same(x) && b.borrow().same(y) { drop((ty, b)); e.to_owned() }
                else {
                    let n = v.binder_name(rt)?.to_owned();
                    let bi = v.binder_info(rt)?;
                    mk_binding(rt, FORALL, n, ty, b, bi)?
                }
            }
            ExprView::LetE(v) => {
                let (x, y, z) = (v.type_(rt)?, v.value(rt)?, v.body(rt)?);
                let ty = go(rt, x, off, f, cache, by_depth)?;
                let val = go(rt, y, off, f, cache, by_depth)?;
                let b = go(rt, z, off + 1, f, cache, by_depth)?;
                if ty.borrow().same(x) && val.borrow().same(y) && b.borrow().same(z) { drop((ty, val, b)); e.to_owned() }
                else {
                    let n = v.decl_name(rt)?.to_owned();
                    let nd = v.nondep(rt)?;
                    mk_let(rt, n, ty, val, b, nd)?
                }
            }
            ExprView::Mdata(v) => {
                let old = v.expr(rt)?;
                let x = go(rt, old, off, f, cache, by_depth)?;
                if x.borrow().same(old) { drop(x); e.to_owned() }
                else { let d = v.data(rt)?.to_owned(); mk_mdata(rt, d, x)? }
            }
            ExprView::Proj(v) => {
                let old = v.struct_(rt)?;
                let x = go(rt, old, off, f, cache, by_depth)?;
                if x.borrow().same(old) { drop(x); e.to_owned() }
                else { let s = v.type_name(rt)?.to_owned(); let i = v.idx(rt)?.to_owned(); mk_proj(rt, s, i, x)? }
            }
            _ => e.to_owned(),
        },
    };
    if shared {
        cache.insert(key, r.clone());
    }
    Ok(r)
}

fn keep(e: E) -> R<Option<Obj<lean::Expr>>> {
    Ok(Some(e.to_owned()))
}


/// `f a₁ … aₙ`.
fn apply<C: Core>(rt: &mut Rt<H<C>>, mut f: Obj<lean::Expr>, args: &[E]) -> R<Obj<lean::Expr>> {
    for &a in args {
        f = mk_app(rt, f, a.to_owned())?;
    }
    Ok(f)
}

/// The identity of a free variable or metavariable: its kind and id.
fn variable<'a, C: Core>(rt: &mut Rt<H<C>>, e: E<'a>) -> R<Option<(usize, Ref<'a, lean::Name>)>> {
    Ok(match e.view(rt)? {
        ExprView::Fvar(v) => Some((FVAR, v.fvar_id(rt)?)),
        ExprView::Mvar(v) => Some((MVAR, v.mvar_id(rt)?)),
        _ => None,
    })
}

/// `abstract e xs`: occurrences of the free variables or metavariables `xs[i]` become loose bound variables,
/// `xs[n - 1]` the innermost.
pub fn abstract_<C: Core>(rt: &mut Rt<H<C>>, e: E, xs: &[E]) -> R<Obj<lean::Expr>> {
    if !has_fvar(rt, e)? && !has_mvar(rt, e)? {
        return Ok(e.to_owned());
    }
    let mut keys = Vec::new();
    for &x in xs {
        keys.push(variable(rt, x)?);
    }
    let n = xs.len();
    replace(rt, e, &mut |rt, m, off| {
        if !has_fvar(rt, m)? && !has_mvar(rt, m)? {
            return keep(m);
        }
        if let Some((t, id)) = variable(rt, m)? {
            for i in (0..n).rev() {
                if keys[i].is_some_and(|(k, x)| k == t && lean_rt::name::name_eq(x.erase(), id.erase())) {
                    return Ok(Some(mk_bvar(rt, off as usize + n - i - 1)?));
                }
            }
        }
        Ok(None)
    })
}


/// The constructor index and fields of a level (scalar `zero`, handle or Lean's object): its level fields, or the
/// name of a parameter or metavariable.
enum LevelFields<'a> {
    Levels(smallvec::SmallVec<[Ref<'a, lean::Level>; 2]>),
    Name(Ref<'a, lean::Name>),
}

fn level_view<'a, C: Core>(rt: &mut Rt<H<C>>, l: Ref<'a, lean::Level>) -> R<(usize, LevelFields<'a>)> {
    Ok(match l.view(rt)? {
        LevelView::Zero => (0, LevelFields::Levels(smallvec::SmallVec::new())),
        LevelView::Succ(v) => (1, LevelFields::Levels([v.field0(rt)?].into_iter().collect())),
        LevelView::Max(v) => (2, LevelFields::Levels([v.field0(rt)?, v.field1(rt)?].into_iter().collect())),
        LevelView::Imax(v) => (3, LevelFields::Levels([v.field0(rt)?, v.field1(rt)?].into_iter().collect())),
        LevelView::Param(v) => (4, LevelFields::Name(v.field0(rt)?)),
        LevelView::Mvar(v) => (5, LevelFields::Name(v.field0(rt)?)),
    })
}
pub fn level_eq<C: Core>(rt: &mut Rt<H<C>>, a: Ref<lean::Level>, b: Ref<lean::Level>) -> R<bool> {
    if a.same(b) {
        return Ok(true);
    }
    let (ta, fa) = level_view(rt, a)?;
    let (tb, fb) = level_view(rt, b)?;
    if ta != tb {
        return Ok(false);
    }
    match (fa, fb) {
        (LevelFields::Name(x), LevelFields::Name(y)) => Ok(lean_rt::name::name_eq(x.erase(), y.erase())),
        (LevelFields::Levels(xs), LevelFields::Levels(ys)) => {
            for (x, y) in xs.into_iter().zip(ys) {
                if !level_eq(rt, x, y)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => unreachable!("levels of one constructor"),
    }
}
fn levels_eq<C: Core>(rt: &mut Rt<H<C>>, mut a: Ref<List<lean::Level>>, mut b: Ref<List<lean::Level>>) -> R<bool> {
    loop {
        match (a.uncons(), b.uncons()) {
            (None, None) => return Ok(true),
            (Some((x, xs)), Some((y, ys))) => {
                if !level_eq(rt, x, y)? {
                    return Ok(false);
                }
                (a, b) = (xs, ys);
            }
            _ => return Ok(false),
        }
    }
}

fn name_eq(x: Ref<lean::Name>, y: Ref<lean::Name>) -> bool {
    lean_rt::name::name_eq(x.erase(), y.erase())
}

/// Structural equality of terms on Lean objects: `Expr.equal` with `binders`, `Expr.eqv` (binder names and
/// infos ignored) without.
pub fn eq<C: Core>(rt: &mut Rt<H<C>>, a: E, b: E, binders: bool) -> R<bool> {
    let mut todo = vec![(a, b)];
    while let Some((a, b)) = todo.pop() {
        if a.same(b) {
            continue;
        }
        if expr_data(rt, a)? as u32 != expr_data(rt, b)? as u32 {
            return Ok(false);
        }
        match (a.view(rt)?, b.view(rt)?) {
            (ExprView::Bvar(x), ExprView::Bvar(y)) => {
                if !x.de_bruijn_index(rt)?.same(y.de_bruijn_index(rt)?) {
                    return Ok(false);
                }
            }
            (ExprView::Lit(x), ExprView::Lit(y)) => {
                if !lit_eq(x.field0(rt)?, y.field0(rt)?) {
                    return Ok(false);
                }
            }
            (ExprView::Fvar(x), ExprView::Fvar(y)) => {
                if !name_eq(x.fvar_id(rt)?, y.fvar_id(rt)?) {
                    return Ok(false);
                }
            }
            (ExprView::Mvar(x), ExprView::Mvar(y)) => {
                if !name_eq(x.mvar_id(rt)?, y.mvar_id(rt)?) {
                    return Ok(false);
                }
            }
            (ExprView::Sort(x), ExprView::Sort(y)) => {
                let (x, y) = (x.u(rt)?, y.u(rt)?);
                if !level_eq(rt, x, y)? {
                    return Ok(false);
                }
            }
            (ExprView::Const(x), ExprView::Const(y)) => {
                if !name_eq(x.decl_name(rt)?, y.decl_name(rt)?) {
                    return Ok(false);
                }
                let (us, vs) = (x.us(rt)?, y.us(rt)?);
                if !levels_eq(rt, us, vs)? {
                    return Ok(false);
                }
            }
            (ExprView::App(x), ExprView::App(y)) => todo.extend([(x.fn_(rt)?, y.fn_(rt)?), (x.arg(rt)?, y.arg(rt)?)]),
            (ExprView::Lam(x), ExprView::Lam(y)) => {
                if binders && (!name_eq(x.binder_name(rt)?, y.binder_name(rt)?) || x.binder_info(rt)? != y.binder_info(rt)?) {
                    return Ok(false);
                }
                todo.extend([(x.binder_type(rt)?, y.binder_type(rt)?), (x.body(rt)?, y.body(rt)?)]);
            }
            (ExprView::ForallE(x), ExprView::ForallE(y)) => {
                if binders && (!name_eq(x.binder_name(rt)?, y.binder_name(rt)?) || x.binder_info(rt)? != y.binder_info(rt)?) {
                    return Ok(false);
                }
                todo.extend([(x.binder_type(rt)?, y.binder_type(rt)?), (x.body(rt)?, y.body(rt)?)]);
            }
            (ExprView::LetE(x), ExprView::LetE(y)) => {
                if x.nondep(rt)? != y.nondep(rt)? || (binders && !name_eq(x.decl_name(rt)?, y.decl_name(rt)?)) {
                    return Ok(false);
                }
                todo.extend([(x.type_(rt)?, y.type_(rt)?), (x.value(rt)?, y.value(rt)?), (x.body(rt)?, y.body(rt)?)]);
            }
            (ExprView::Mdata(x), ExprView::Mdata(y)) => todo.push((x.expr(rt)?, y.expr(rt)?)),
            (ExprView::Proj(x), ExprView::Proj(y)) => {
                if !name_eq(x.type_name(rt)?, y.type_name(rt)?) || !x.idx(rt)?.eq(y.idx(rt)?) {
                    return Ok(false);
                }
                todo.push((x.struct_(rt)?, y.struct_(rt)?));
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// Equality of `Literal`s: `natVal` (small or big) or `strVal`.
fn lit_eq(x: Ref<lean::Literal>, y: Ref<lean::Literal>) -> bool {
    match (x.view(), y.view()) {
        (LiteralView::NatVal(a), LiteralView::NatVal(b)) => a.val().big() == b.val().big(),
        (LiteralView::StrVal(a), LiteralView::StrVal(b)) => a.val().bytes() == b.val().bytes(),
        _ => false,
    }
}


/// `findImpl?` and `findExtImpl?` on Lean objects, including variables outside the engine's context.
/// The extended predicate returns `FindStep` and skips partial applications, as Lean's `for_each_fn<false>`.
pub fn find<H: Host>(rt: &mut Rt<H>, e: E, p: Ref, extended: bool) -> R<Obj<Opt<lean::Expr>>> {
    let mut seen = FxHashSet::default();
    let mut todo = vec![e];
    while let Some(x) = todo.pop() {
        let v = x.view(rt)?;
        if !matches!(v, ExprView::Const(_) | ExprView::Bvar(_) | ExprView::Sort(_)) && x.is_shared() && !seen.insert(x.addr()) {
            continue;
        }
        let step = rt.apply_obj::<Obj>(p.to_owned(), [x.to_owned().erase()])?.borrow().obj_tag();
        if if extended { step == 0 } else { step != 0 } {
            return Ok(Obj::some(x.to_owned()));
        }
        if extended && step == 2 {
            continue;
        }
        match v {
            ExprView::App(a) => {
                todo.push(a.arg(rt)?);
                let mut f = a.fn_(rt)?;
                if extended {
                    while let ExprView::App(g) = f.view(rt)? {
                        todo.push(g.arg(rt)?);
                        f = g.fn_(rt)?;
                    }
                }
                todo.push(f);
            }
            ExprView::Lam(b) => todo.extend([b.body(rt)?, b.binder_type(rt)?]),
            ExprView::ForallE(b) => todo.extend([b.body(rt)?, b.binder_type(rt)?]),
            ExprView::LetE(l) => todo.extend([l.body(rt)?, l.value(rt)?, l.type_(rt)?]),
            ExprView::Proj(p) => todo.push(p.struct_(rt)?),
            ExprView::Mdata(m) => todo.push(m.expr(rt)?),
            _ => {}
        }
    }
    Ok(Obj::none())
}

/// `Expr.lt` (`hash` false) and `Expr.quickLt` (`hash` true): `is_lt` of Lean's `library/expr_lt.cpp`, a total
/// order on terms by kind, then (with `hash`) hash, then structure; names by `name::cmp`.
pub fn lt<C: Core>(rt: &mut Rt<H<C>>, a: E, b: E, hash: bool) -> R<bool> {
    if a.same(b) {
        return Ok(false);
    }
    let (va, vb) = (a.view(rt)?, b.view(rt)?);
    let (ta, tb) = (expr_kind(va), expr_kind(vb));
    if ta != tb {
        return Ok(ta < tb);
    }
    if hash {
        let (ha, hb) = (expr_data(rt, a)? as u32, expr_data(rt, b)? as u32);
        if ha != hb {
            return Ok(ha < hb);
        }
    }
    if eq(rt, a, b, false)? {
        return Ok(false);
    }
    // The first of the fields on which the terms differ decides.
    macro_rules! first_diff {
        ($(($x:expr, $y:expr)),*) => {{
            $(
                let (x, y) = ($x, $y);
                if !eq(rt, x, y, false)? {
                    return lt(rt, x, y, hash);
                }
            )*
            Ok(false)
        }};
    }
    match (va, vb) {
        (ExprView::Bvar(x), ExprView::Bvar(y)) => Ok(x.de_bruijn_index(rt)?.lt(y.de_bruijn_index(rt)?)),
        (ExprView::Fvar(x), ExprView::Fvar(y)) => Ok(name_cmp(x.fvar_id(rt)?, y.fvar_id(rt)?).is_lt()),
        (ExprView::Mvar(x), ExprView::Mvar(y)) => Ok(name_cmp(x.mvar_id(rt)?, y.mvar_id(rt)?).is_lt()),
        (ExprView::Sort(x), ExprView::Sort(y)) => {
            let (x, y) = (x.u(rt)?, y.u(rt)?);
            level_lt(rt, x, y, hash)
        }
        (ExprView::Const(x), ExprView::Const(y)) => {
            let c = name_cmp(x.decl_name(rt)?, y.decl_name(rt)?);
            if c.is_ne() {
                return Ok(c.is_lt());
            }
            let (x, y) = (x.us(rt)?, y.us(rt)?);
            levels_lt(rt, x, y, hash)
        }
        (ExprView::App(x), ExprView::App(y)) => first_diff!((x.fn_(rt)?, y.fn_(rt)?), (x.arg(rt)?, y.arg(rt)?)),
        (ExprView::Lam(x), ExprView::Lam(y)) => first_diff!((x.binder_type(rt)?, y.binder_type(rt)?), (x.body(rt)?, y.body(rt)?)),
        (ExprView::ForallE(x), ExprView::ForallE(y)) => first_diff!((x.binder_type(rt)?, y.binder_type(rt)?), (x.body(rt)?, y.body(rt)?)),
        (ExprView::LetE(x), ExprView::LetE(y)) => {
            let (p, q) = (x.nondep(rt)?, y.nondep(rt)?);
            if p != q {
                return Ok(p < q);
            }
            first_diff!((x.type_(rt)?, y.type_(rt)?), (x.value(rt)?, y.value(rt)?), (x.body(rt)?, y.body(rt)?))
        }
        (ExprView::Mdata(x), ExprView::Mdata(y)) => {
            let (p, q) = (x.expr(rt)?, y.expr(rt)?);
            if !eq(rt, p, q, false)? {
                return lt(rt, p, q, hash);
            }
            Ok(kvmap_lt(x.data(rt)?, y.data(rt)?))
        }
        (ExprView::Proj(x), ExprView::Proj(y)) => {
            let (p, q) = (x.struct_(rt)?, y.struct_(rt)?);
            if !eq(rt, p, q, false)? {
                return lt(rt, p, q, hash);
            }
            let c = name_cmp(x.type_name(rt)?, y.type_name(rt)?);
            if c.is_ne() {
                return Ok(c.is_lt());
            }
            Ok(x.idx(rt)?.lt(y.idx(rt)?))
        }
        // Literals: `natVal` before `strVal`, then by value.
        (ExprView::Lit(x), ExprView::Lit(y)) => {
            Ok(match (x.field0(rt)?.view(), y.field0(rt)?.view()) {
                (LiteralView::NatVal(m), LiteralView::NatVal(n)) => m.val().lt(n.val()),
                (LiteralView::StrVal(s), LiteralView::StrVal(t)) => s.val().bytes() < t.val().bytes(),
                (LiteralView::NatVal(_), LiteralView::StrVal(_)) => true,
                (LiteralView::StrVal(_), LiteralView::NatVal(_)) => false,
            })
        }
        _ => unreachable!("terms of one constructor"),
    }
}
/// A term's constructor index.
fn expr_kind(v: ExprView) -> usize {
    match v {
        ExprView::Bvar(_) => BVAR,
        ExprView::Fvar(_) => FVAR,
        ExprView::Mvar(_) => MVAR,
        ExprView::Sort(_) => SORT,
        ExprView::Const(_) => CONST,
        ExprView::App(_) => APP,
        ExprView::Lam(_) => LAM,
        ExprView::ForallE(_) => FORALL,
        ExprView::LetE(_) => LET,
        ExprView::Lit(_) => 9,
        ExprView::Mdata(_) => MDATA,
        ExprView::Proj(_) => PROJ,
    }
}
/// `name::cmp`: component-wise from the root, a numeral before a string, a prefix first.
fn name_cmp(a: Ref<lean::Name>, b: Ref<lean::Name>) -> std::cmp::Ordering {
    use lean_rt::views::NameView;
    use std::cmp::Ordering;

    fn components(mut name: Ref<lean::Name>) -> smallvec::SmallVec<[NameView<'_>; 8]> {
        let mut components = smallvec::SmallVec::new();
        loop {
            let view = name.view();
            name = match view {
                NameView::Anonymous => return components,
                NameView::Str(s) => s.pre(),
                NameView::Num(n) => n.pre(),
            };
            components.push(view);
        }
    }

    let (x, y) = (components(a), components(b));
    for (p, q) in x.iter().rev().zip(y.iter().rev()) {
        let order = match (*p, *q) {
            (NameView::Num(m), NameView::Num(n)) => {
                let (m, n) = (m.i(), n.i());
                match (m.small(), n.small()) {
                    (Some(m), Some(n)) => m.cmp(&n),
                    _ => m.big().cmp(&n.big()),
                }
            }
            (NameView::Str(s), NameView::Str(t)) => s.str().bytes().cmp(t.str().bytes()),
            (NameView::Num(_), NameView::Str(_)) => Ordering::Less,
            (NameView::Str(_), NameView::Num(_)) => Ordering::Greater,
            _ => unreachable!("components of a non-anonymous name"),
        };
        if order.is_ne() { return order; }
    }
    x.len().cmp(&y.len())
}
/// A level's data word (`Level.data`): hash in the low 32 bits, depth from bit 40.
fn level_data_of<C: Core>(rt: &mut Rt<H<C>>, l: Ref<lean::Level>) -> R<u64> {
    Ok(match l.view(rt)? {
        LevelView::Zero => {
            calls::level_data(rt, l)?
        }
        LevelView::Succ(v) => v.data(rt)?,
        LevelView::Max(v) => v.data(rt)?,
        LevelView::Imax(v) => v.data(rt)?,
        LevelView::Param(v) => v.data(rt)?,
        LevelView::Mvar(v) => v.data(rt)?,
    })
}
/// `is_lt` on levels (`kernel/level.cpp`): by depth, kind, (with `hash`) hash, then structure.
fn level_lt<C: Core>(rt: &mut Rt<H<C>>, a: Ref<lean::Level>, b: Ref<lean::Level>, hash: bool) -> R<bool> {
    if a.same(b) {
        return Ok(false);
    }
    let (da, db) = (level_data_of(rt, a)?, level_data_of(rt, b)?);
    if da >> 40 != db >> 40 {
        return Ok(da >> 40 < db >> 40);
    }
    let (ta, fa) = level_view(rt, a)?;
    let (tb, fb) = level_view(rt, b)?;
    if ta != tb {
        return Ok(ta < tb);
    }
    if hash && da as u32 != db as u32 {
        return Ok((da as u32) < db as u32);
    }
    if level_eq(rt, a, b)? {
        return Ok(false);
    }
    match (fa, fb) {
        (LevelFields::Name(x), LevelFields::Name(y)) => Ok(name_cmp(x, y).is_lt()),
        (LevelFields::Levels(xs), LevelFields::Levels(ys)) => {
            for (x, y) in xs.into_iter().zip(ys) {
                if !level_eq(rt, x, y)? {
                    return level_lt(rt, x, y, hash);
                }
            }
            Ok(false)
        }
        _ => unreachable!("levels of one constructor"),
    }
}
fn levels_lt<C: Core>(rt: &mut Rt<H<C>>, mut a: Ref<List<lean::Level>>, mut b: Ref<List<lean::Level>>, hash: bool) -> R<bool> {
    loop {
        let Some((x, xs)) = a.uncons() else { return Ok(b.uncons().is_some()) };
        let Some((y, ys)) = b.uncons() else { return Ok(false) };
        if !level_eq(rt, x, y)? {
            return level_lt(rt, x, y, hash);
        }
        (a, b) = (xs, ys);
    }
}
/// `kvmap`'s `<`: entries in order, each by key, then value (`data_value`'s `<`: by kind, then string, `Bool`,
/// name or `Nat` value; `Int` and `Syntax` values compare equal).
fn kvmap_lt(mut a: Ref<lean::KVMap>, mut b: Ref<lean::KVMap>) -> bool {
    loop {
        let (Some((p, ps)), Some((q, qs))) = (a.uncons(), b.uncons()) else { break };
        if a.same(b) {
            return false;
        }
        let c = name_cmp(p.fst(), q.fst());
        if c.is_ne() {
            return c.is_lt();
        }
        let (v, w) = (p.snd(), q.snd());
        let (lt, gt) = match (v.view(), w.view()) {
            (DataValueView::OfString(x), DataValueView::OfString(y)) => (x.v().bytes() < y.v().bytes(), x.v().bytes() > y.v().bytes()),
            (DataValueView::OfBool(x), DataValueView::OfBool(y)) => (x.v() < y.v(), x.v() > y.v()),
            (DataValueView::OfName(x), DataValueView::OfName(y)) => {
                let c = name_cmp(x.v(), y.v());
                (c.is_lt(), c.is_gt())
            }
            (DataValueView::OfNat(x), DataValueView::OfNat(y)) => (x.v().lt(y.v()), y.v().lt(x.v())),
            _ if v.obj_tag() != w.obj_tag() => (v.obj_tag() < w.obj_tag(), v.obj_tag() > w.obj_tag()),
            _ => (false, false),
        };
        if lt || gt {
            return lt;
        }
        (a, b) = (ps, qs);
    }
    a.uncons().is_none() && b.uncons().is_some()
}


fn range<C: Core>(rt: &mut Rt<H<C>>, o: E) -> R<u32> {
    super::handles::expr_range(rt, o.erase())
}

/// The application spine of `e`: its head and arguments, in order.
fn spine<'a, C: Core>(rt: &mut Rt<H<C>>, e: E<'a>) -> R<(E<'a>, Vec<E<'a>>)> {
    let mut args = Vec::new();
    let mut h = e;
    while let ExprView::App(a) = h.view(rt)? {
        args.push(a.arg(rt)?);
        h = a.fn_(rt)?;
    }
    args.reverse();
    Ok((h, args))
}

/// `instantiateMVars e`: each largest subterm with metavariables that the engine knows instantiated by the engine.
pub fn instantiate_mvars<C: Core>(rt: &mut Rt<H<C>>, e: E) -> R<Obj<lean::Expr>> {
    replace_at_any_depth(rt, e, &mut |rt, m, _| {
        if (expr_flags(rt, m)? >> 41) & 3 == 0 {
            return keep(m);
        }
        if let Some(x) = known_expr(&mut rt.host, m)? {
            let r = rt.elab().m.instantiate_mvars(x);
            return Ok(Some(expr(&mut rt.host, r)));
        }
        // An application of a metavariable the engine assigned, over terms of Lean code's own: the value applied to
        // the instantiated arguments, beta-reduced (`instantiateMVars`' `betaRev`).
        if !matches!(m.view(rt)?, ExprView::App(_)) {
            return Ok(None);
        }
        let (h, args) = spine(rt, m)?;
        if !matches!(h.view(rt)?, ExprView::Mvar(_)) {
            return Ok(None);
        }
        let Some(x) = known_expr(&mut rt.host, h)? else { return Ok(None) };
        let r = rt.elab().m.instantiate_mvars(x);
        if r == x {
            return Ok(None);
        }
        let head = expr(&mut rt.host, r);
        let args = args.iter().map(|&a| instantiate_mvars(rt, a)).collect::<R<Vec<Obj<lean::Expr>>>>()?;
        let args: Vec<E> = args.iter().map(Obj::borrow).collect();
        beta(rt, head.borrow(), &args).map(Some)
    })
}


/// The index of a loose bound variable, `None` for another term or an index beyond `u32`.
fn bvar_index<C: Core>(rt: &mut Rt<H<C>>, m: E) -> R<Option<u32>> {
    Ok(match m.view(rt)? {
        ExprView::Bvar(v) => v.de_bruijn_index(rt)?.to_machine(),
        _ => None,
    })
}

/// `liftLooseBVars e s d`: loose bound variables `≥ s` raised by `d`.
pub fn lift<C: Core>(rt: &mut Rt<H<C>>, e: E, s: u32, d: u32) -> R<Obj<lean::Expr>> {
    if d == 0 || s >= range(rt, e)? {
        return Ok(e.to_owned());
    }
    replace(rt, e, &mut |rt, m, off| {
        let Some(s1) = s.checked_add(off) else { return keep(m) };
        if s1 >= range(rt, m)? {
            return keep(m);
        }
        if let Some(i) = bvar_index(rt, m)? {
            let index = i.checked_add(d).ok_or_else(|| Trap("too many bound variables".into()))?;
            return Ok(Some(mk_bvar(rt, index as usize)?));
        }
        Ok(None)
    })
}

/// `lowerLooseBVars e s d`: loose bound variables `≥ s` lowered by `d`.
pub fn lower<C: Core>(rt: &mut Rt<H<C>>, e: E, s: u32, d: u32) -> R<Obj<lean::Expr>> {
    if d == 0 || d > s || s >= range(rt, e)? {
        return Ok(e.to_owned());
    }
    replace(rt, e, &mut |rt, m, off| {
        let Some(s1) = s.checked_add(off) else { return keep(m) };
        if s1 >= range(rt, m)? {
            return keep(m);
        }
        if let Some(i) = bvar_index(rt, m)? {
            return Ok(Some(mk_bvar(rt, (i - d) as usize)?));
        }
        Ok(None)
    })
}

/// `instantiate e s subst`: a loose bound variable `s + i` becomes `subst[i]` (or `subst[n - 1 - i]` when
/// `rev`), lifted under binders; those beyond are lowered by `n`.
pub fn instantiate<C: Core>(rt: &mut Rt<H<C>>, e: E, s: u32, subst: &[E], rev: bool) -> R<Obj<lean::Expr>> {
    let n = subst.len();
    if n == 0 || s >= range(rt, e)? {
        return Ok(e.to_owned());
    }
    replace(rt, e, &mut |rt, m, off| {
        let Some(s1) = s.checked_add(off) else { return keep(m) };
        if s1 >= range(rt, m)? {
            return keep(m);
        }
        if let Some(i) = bvar_index(rt, m)? && i >= s1 {
            let k = (i - s1) as usize;
            if k < n {
                let v = if rev { subst[n - 1 - k] } else { subst[k] };
                return Ok(Some(lift(rt, v, 0, off)?));
            }
            return Ok(Some(mk_bvar(rt, i as usize - n)?));
        }
        Ok(None)
    })
}

/// `hasLooseBVar e i`.
pub fn has_loose_bvar<C: Core>(rt: &mut Rt<H<C>>, e: E, i: u32) -> R<bool> {
    if i >= range(rt, e)? { return Ok(false); }
    let mut seen = rustc_hash::FxHashSet::default();
    let mut todo = vec![(e, 0u32)];
    while let Some((m, off)) = todo.pop() {
        let Some(target) = i.checked_add(off) else { continue };
        if !seen.insert((m.addr(), off)) || target >= range(rt, m)? {
            continue;
        }
        match m.view(rt)? {
            ExprView::Bvar(v) => if v.de_bruijn_index(rt)?.to_machine() == Some(target) { return Ok(true); },
            ExprView::App(v) => { let x = v.fn_(rt)?; let y = v.arg(rt)?; todo.extend([(x, off), (y, off)]) },
            ExprView::Lam(v) => { let x = v.binder_type(rt)?; let y = v.body(rt)?; todo.extend([(x, off), (y, off + 1)]) },
            ExprView::ForallE(v) => { let x = v.binder_type(rt)?; let y = v.body(rt)?; todo.extend([(x, off), (y, off + 1)]) },
            ExprView::LetE(v) => { let x = v.type_(rt)?; let y = v.value(rt)?; let z = v.body(rt)?; todo.extend([(x, off), (y, off), (z, off + 1)]) },
            ExprView::Mdata(v) => { let x = v.expr(rt)?; todo.push((x, off)) },
            ExprView::Proj(v) => { let x = v.struct_(rt)?; todo.push((x, off)) },
            _ => {}
        }
    }
    Ok(false)
}

/// `replaceImpl f? e` on Lean objects: `f?` (a Lean closure) gives replacements, top-down.
pub fn replace_with<C: Core>(rt: &mut Rt<H<C>>, e: E, f: Ref) -> R<Obj<lean::Expr>> {
    replace(rt, e, &mut |rt, m, _| {
        let r = rt.apply_obj::<Obj<Opt<lean::Expr>>>(f.to_owned(), [m.to_owned().erase()])?;
        Ok(r.borrow().get().map(Ref::to_owned))
    })
}

/// `instantiateMVars e` under Lean's metavariable context `mctx`, which assigns metavariables the engine leaves
/// unassigned (values with locals it does not know): the engine's instantiation, then each application of a
/// metavariable `mctx` assigns replaced by its value applied to the arguments (beta-reduced), and of a delayed-assigned
/// one whose pending metavariable is assigned by that value with its locals the arguments, as Lean's
/// `instantiateMVars` does.
pub fn instantiate_mvars_in<C: Core>(rt: &mut Rt<H<C>>, mctx: Ref<lean::MetavarContext>, e: E) -> R<Obj<lean::Expr>> {
    instantiate_assignments::<C, false>(rt, mctx, e)
}

/// Read a materialized context directly. Its names and bindings describe the saved state even if
/// a later engine operation has translated some of the same names into native metavariables.
pub(super) fn instantiate_frozen_mvars<C: Core>(rt: &mut Rt<H<C>>, mctx: Ref<lean::MetavarContext>, e: E) -> R<Obj<lean::Expr>> {
    instantiate_assignments::<C, true>(rt, mctx, e)
}

pub(super) use levels::instantiate_frozen_level;

/// What one instantiation has made of the terms it instantiated (Lean's `instantiateMVars` cache): by each term's
/// address, the term itself (held, so that the address stays its own) and its instantiation; and of each delayed
/// assignment's pending metavariable, by the assignment's. An assigned metavariable's value, the arguments it is applied
/// to and a delayed assignment's pending value are instantiated once however often they occur.
#[derive(Default)]
struct Instantiated {
    terms: FxHashMap<usize, (Obj<lean::Expr>, Obj<lean::Expr>)>,
    pending: FxHashMap<usize, (Obj<lean::DelayedMetavarAssignment>, Obj<lean::Expr>)>,
}

fn instantiate_assignments<C: Core, const FROZEN: bool>(rt: &mut Rt<H<C>>, mctx: Ref<lean::MetavarContext>, e: E) -> R<Obj<lean::Expr>> {
    instantiate_assignments_in::<C, FROZEN>(rt, mctx, e, &mut Instantiated::default())
}

fn instantiate_assignments_in<C: Core, const FROZEN: bool>(rt: &mut Rt<H<C>>, mctx: Ref<lean::MetavarContext>, e: E, done: &mut Instantiated) -> R<Obj<lean::Expr>> {
    if let Some((_, r)) = done.terms.get(&e.addr()) {
        return Ok(r.clone());
    }
    let instantiated;
    let given = e;
    let e = if FROZEN { e } else {
        instantiated = instantiate_mvars(rt, e)?;
        instantiated.borrow()
    };
    let r = replace_at_any_depth(rt, e, &mut |rt, m, _| {
        let flags = expr_flags(rt, m)?;
        let expr_mvars = flags & (1 << 41) != 0;
        let level_mvars = FROZEN && flags & (1 << 42) != 0;
        if !expr_mvars && !level_mvars {
            return keep(m);
        }
        if level_mvars {
            match m.view(rt)? {
                ExprView::Sort(v) => {
                    let old = v.u(rt)?;
                    let level = instantiate_frozen_level(rt, mctx, old)?;
                    return if level.borrow().same(old) { keep(m) }
                    else { constructors::mk_sort(rt, level).map(Some) };
                }
                ExprView::Const(v) => {
                    let mut changed = false;
                    let mut levels = Vec::new();
                    for old in v.us(rt)?.iter() {
                        let level = instantiate_frozen_level(rt, mctx, old)?;
                        changed |= !level.borrow().same(old);
                        levels.push(level);
                    }
                    return if changed {
                        let name = v.decl_name(rt)?.to_owned();
                        constructors::mk_const(rt, name, Obj::list_of(levels.into_iter())).map(Some)
                    } else { keep(m) };
                }
                _ => {}
            }
        }
        if !expr_mvars { return Ok(None); }
        if !matches!(m.view(rt)?, ExprView::Mvar(_) | ExprView::App(_)) {
            return Ok(None);
        }
        let (h, args) = spine(rt, m)?;
        let ExprView::Mvar(v) = h.view(rt)? else { return Ok(None) };
        let name = v.mvar_id(rt)?;
        if let Some(value) = super::phm::id_value(mctx.e_assignment(), name) {
            let value = instantiate_assignments_in::<C, FROZEN>(rt, mctx, value, done)?;
            let args = args.iter().map(|&a| instantiate_assignments_in::<C, FROZEN>(rt, mctx, a, done)).collect::<R<Vec<Obj<lean::Expr>>>>()?;
            let args: Vec<E> = args.iter().map(Obj::borrow).collect();
            return beta(rt, value.borrow(), &args).map(Some);
        }
        let Some(a) = super::phm::id_value(mctx.d_assignment(), name) else { return Ok(None) };
        let (fvars, pending) = (a.fvars(), a.mvar_id_pending());
        let n = fvars.len();
        if args.len() < n {
            return Ok(None);
        }
        let value = match done.pending.get(&a.addr()) {
            Some((_, value)) => value.clone(),
            None => {
                let pending = mk_mvar(pending.to_owned());
                let value = instantiate_assignments_in::<C, FROZEN>(rt, mctx, pending.borrow(), done);
                drop(pending);
                let value = value?;
                done.pending.insert(a.addr(), (a.to_owned(), value.clone()));
                value
            }
        };
        // Whether the pending value is substituted, and for how many of the occurrence's arguments, is the
        // occurrence's.
        if has_mvar(rt, value.borrow())? {
            return Ok(None);
        }
        let xs: Vec<E> = fvars.iter().collect();
        let body = abstract_(rt, value.borrow(), &xs);
        drop(xs);
        drop(value);
        let body = body?;
        let args = args.iter().map(|&a| instantiate_assignments_in::<C, FROZEN>(rt, mctx, a, done)).collect::<R<Vec<Obj<lean::Expr>>>>()?;
        let args: Vec<E> = args.iter().map(Obj::borrow).collect();
        let r = instantiate(rt, body.borrow(), 0, &args[..n], true)?;
        apply(rt, r, &args[n..]).map(Some)
    })?;
    done.terms.insert(given.addr(), (given.to_owned(), r.clone()));
    Ok(r)
}

/// `f args` with the leading lambdas of `f` applied (Lean's `betaRev`).
fn beta<C: Core>(rt: &mut Rt<H<C>>, f: E, args: &[E]) -> R<Obj<lean::Expr>> {
    let mut body = f;
    let mut k = 0;
    while k < args.len() && let ExprView::Lam(v) = body.view(rt)? {
        body = v.body(rt)?;
        k += 1;
    }
    let r = instantiate(rt, body, 0, &args[..k], true)?;
    apply(rt, r, &args[k..])
}

/// Running a host replacement and the Lean code it replaces on the same arguments.
#[cfg(test)]
pub(super) mod testing {
    use lean_rt::interp::{Kind, R, Rt};
    use lean_rt::typed::{Args, Fun, Param};

    /// `f` on `args` by Lean's code, with `f` and the functions `ir` running their IR rather than the host's
    /// replacements.
    pub(crate) fn lean<H: lean_rt::interp::Host, A: Args, T: Param>(rt: &mut Rt<H>, f: Fun<A, T>, ir: &[u32], args: A) -> R<T> {
        let mut saved = Vec::new();
        for &g in std::iter::once(&f.id()).chain(ir) {
            let kind = std::mem::replace(&mut rt.fns[g as usize].kind, Kind::Ir);
            saved.push((g, kind, std::mem::replace(&mut rt.fns[g as usize].host, false)));
        }
        let r = rt.call_fn(f, args);
        for (g, kind, host) in saved {
            rt.fns[g as usize].kind = kind;
            rt.fns[g as usize].host = host;
        }
        r
    }

    /// [`lean`]'s result, then the host's on the same arguments.
    pub(crate) fn lean_and_host<H: lean_rt::interp::Host, A: Args + Clone, T: Param>(rt: &mut Rt<H>, f: Fun<A, T>, ir: &[u32], args: A) -> R<(T, T)> {
        let expected = lean(rt, f, ir, args.clone())?;
        Ok((expected, rt.call_fn(f, args)?))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::interp::{Kind, Own};

    #[test]
    fn name_order_compares_large_numerals() {
        let prefix = Obj::<lean::Name>::of_str("A.B");
        let big = Obj::<Nat>::of_big(u64::MAX.into());
        let bigger = Obj::<Nat>::of_big(big.borrow().big() + 1);
        let left = Obj::<lean::Name>::num(prefix.clone(), big);
        let right = Obj::<lean::Name>::num(prefix, bigger);
        assert!(name_cmp(left.borrow(), right.borrow()).is_lt());
        assert!(name_cmp(right.borrow(), left.borrow()).is_gt());
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn replacement_preserves_unchanged_expression_nodes() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let name = Obj::<lean::Name>::of_str("replace.unassigned");
            let var = mk_mvar(name);
            let ty = constructors::mk_sort(rt, Obj::<lean::Level>::zero_impl()).unwrap();
            let mut nodes = vec![var.clone(), ty.clone()];
            let anonymous = Obj::<lean::Name>::anonymous_impl;
            nodes.push(mk_app(rt, var.clone(), var.clone()).unwrap());
            nodes.push(mk_binding(rt, LAM, anonymous(), ty.clone(), var.clone(), 1).unwrap());
            nodes.push(mk_binding(rt, FORALL, anonymous(), ty.clone(), var.clone(), 2).unwrap());
            nodes.push(mk_let(rt, anonymous(), ty.clone(), var.clone(), var.clone(), false).unwrap());
            nodes.push(mk_mdata(rt, Obj::list_of(std::iter::empty()), var.clone()).unwrap());
            nodes.push(mk_proj(rt, anonymous(), Obj::small(1), var.clone()).unwrap());
            for node in &nodes {
                for shared in [false, true] {
                    let extra = shared.then(|| node.clone());
                    let replaced = replace(rt, node.borrow(), &mut |_, _, _| Ok(None)).unwrap();
                    assert!(replaced.borrow().same(node.borrow()));
                    drop((replaced, extra));
                }
            }
        }).unwrap().join().unwrap();
    }

    /// A host whose predicate closure finds `target` and prunes below `skip`, recording the terms it visits.
    struct FindHost {
        target: usize,
        skip: usize,
        extended: bool,
        visited: Vec<usize>,
    }

    impl Host for FindHost {
        fn can_hold_local_handles(&self) -> bool { false }
        fn ext_tag(_: &mut Rt<Self>, _: O) -> R<usize> { unreachable!() }
        fn ext_proj(_: &mut Rt<Self>, _: O, _: usize) -> R<O> { unreachable!() }
        fn ext_sproj(_: &mut Rt<Self>, _: O, _: usize, _: usize) -> R<u64> { unreachable!() }
    }

    lean_rt::prim! {
        fn predicate[](rt: FindHost, x: Obj) -> Obj<Nat> {
            let x = x.borrow().addr();
            rt.host.visited.push(x);
            let step = if rt.host.extended {
                if x == rt.host.target { 0 } else if x == rt.host.skip { 2 } else { 1 }
            } else {
                usize::from(x == rt.host.target)
            };
            Ok(Obj::small(step))
        }
    }

    fn setup(target: Ref<lean::Expr>) -> (Rt<FindHost>, Obj) {
        let mut rt = Rt::new(FindHost { target: target.addr(), skip: 0, extended: false, visited: Vec::new() });
        let f = rt.fun_id(lean_rt::name::mk_name_str(bx(0), "findPredicate"));
        let typed = predicate();
        rt.fns[f as usize].kind = Kind::Prim(typed.imp, Own::Decl);
        let p = Obj::closure(f, 1);
        (rt, p)
    }

    // Expression constructors with owned fields; find only reads their tag and object fields.
    fn var(s: &str) -> Obj<lean::Expr> {
        Obj::<lean::Expr>::fvar_impl(0, Obj::<lean::Name>::of_str(s))
    }

    fn app(f: Obj<lean::Expr>, a: Obj<lean::Expr>) -> Obj<lean::Expr> {
        Obj::<lean::Expr>::app_impl(0, f, a)
    }

    #[test]
    fn find_keeps_unregistered_variable_result_alive() {
        let x = var("unregistered");
        let (mut rt, p) = setup(x.borrow());
        let e = app(var("f"), x);
        let result = find(&mut rt, e.borrow(), p.borrow(), false).unwrap();
        drop(e);
        let found = result.borrow().get().expect("a found term");
        let ExprView::Fvar(v) = found.view(&mut rt).unwrap() else { panic!("a free variable") };
        assert_eq!(v.fvar_id(&mut rt).unwrap().to_string(), "unregistered");
    }

    #[test]
    fn find_ext_skips_partial_applications_and_prunes() {
        let (f, a, b) = (var("f"), var("a"), var("b"));
        let (fa, aa, ba) = (f.borrow().addr(), a.borrow().addr(), b.borrow().addr());
        let partial = app(f, a);
        let pa = partial.borrow().addr();
        let (mut rt, p) = setup(partial.borrow());
        let e = app(partial.clone(), b);
        let result = find(&mut rt, e.borrow(), p.borrow(), false).unwrap();
        assert!(result.borrow().get().is_some());
        drop(result);
        rt.host.extended = true;
        rt.host.visited.clear();
        assert!(find(&mut rt, e.borrow(), p.borrow(), true).unwrap().borrow().get().is_none());
        assert_eq!(rt.host.visited, [e.borrow().addr(), fa, aa, ba]);
        // The same application in argument position is visited and can prune its children.
        let g = var("g");
        let ga = g.borrow().addr();
        let outer = app(g, partial);
        rt.host.target = aa;
        rt.host.skip = pa;
        rt.host.visited.clear();
        assert!(find(&mut rt, outer.borrow(), p.borrow(), true).unwrap().borrow().get().is_none());
        assert_eq!(rt.host.visited, [outer.borrow().addr(), ga, pa]);
        rt.host.skip = 0;
        let result = find(&mut rt, outer.borrow(), p.borrow(), true).unwrap();
        assert_eq!(result.borrow().get().expect("a found term").addr(), aa);
    }
}
