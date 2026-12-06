//! Native info trees (`elab::info_tree`) as Lean `InfoTree`s, made when the declaration whose terms they refer to ends.
//! Scoped command contexts are captured where Lean saves them (`withSaveInfoContext`). Their terms, metavariables instantiated,
//! and local contexts are materialized as Lean objects, so that the trees outlive the declaration; a tree Lean code
//! recorded is made so too (`Leap.freezeInfoTree`, whose primitives this module implements). The engine's free
//! variables and metavariables get names of the conversion's own, distinct from every other conversion's.
use crate::elab::lean_meta::lend::Lend as _;
use super::{MetaHost, boundary, env, handles, parser, state, syntax};
use crate::core::Core;
use crate::elab::info_tree::{Context, Elaborator, Info, InfoAssignment, LeanContext, LeanTree, TacticState, Tree};
use crate::expr::{E, Expr};
use crate::level::{LNode, Level};
use crate::meta::Ctx;
use crate::meta::projection::{History, Metavariables, Reference, TacticVersion};
use crate::syntax::Syntax;
use handles::tags;
use lean_rt::interp::{R, Rt};
use lean_rt::typed::{Erased, Value};
use lean_rt::name::NameKey;
use lean_rt::obj::*;
use lean_rt::view::{Array, List, Opt};
use lean_rt::views::{self as lean, MetavarContext};
use rustc_hash::FxHashMap;
use std::rc::Rc;

type H<C> = MetaHost<C>;

/// A tactic's projected metavariable context, as Lean's.
pub(super) type Projection = (Rc<Metavariables>, Obj<MetavarContext>);

/// One conversion: its materialized objects, each map holding one reference.
pub struct Conv {
    /// `_uniq`, the prefix of the names the conversion gives the engine's free variables, metavariables and
    /// universe metavariables: `_uniq.n` as Lean's name generator names them, `n` in a range of each kind's own for
    /// the conversion (`var_bases`).
    fvar_prefix: Obj<lean::Name>,
    mvar_prefix: Obj<lean::Name>,
    lmvar_prefix: Obj<lean::Name>,
    /// Reserved prefix (`_leap_fvar`) for unreachable local-bearing assignments stored in `eAssignment`
    /// only for the unused-variables linter, without `decls` entries.
    fvar_only_prefix: Obj<lean::Name>,
    /// The first number of each kind's names (free variables, metavariables, universe metavariables).
    var_bases: [u64; 3],
    keep_var_names: bool,
    /// The name generator's prefix of the trees' command contexts, which Lean code making metavariables in them
    /// (`ContextInfo.runMetaM`) uses: distinct from the names of the metavariables the context declares.
    ngen_prefix: Obj<lean::Name>,
    exprs: FxHashMap<u32, Obj<lean::Expr>>,
    levels: FxHashMap<u32, Obj<lean::Level>>,
    lctxs: FxHashMap<u32, Obj<lean::LocalContext>>,
    raw_lctxs: FxHashMap<u32, Obj<lean::LocalContext>>,
    tactic_history: History,
    tactic_contexts: FxHashMap<TacticVersion, usize>,
    pending_contexts: Vec<(TacticVersion, TacticRoots, Obj<MetavarContext>)>,
    last_projection: Option<Projection>,
    /// Children of a tactic use its after context, up to another tactic or command context.
    tactic_roots: Option<TacticRoots>,
    stxs: FxHashMap<(usize, crate::syntax::Info), Obj<lean::Syntax>>,
    elaborators: FxHashMap<(u8, u32), Obj<lean::Name>>,
    /// Lean objects (terms, levels, local contexts) of Lean code's trees, by address, as materialized; the keys
    /// are held too, so that their addresses are not reused while the conversion runs.
    lean_levels: FxHashMap<usize, (Obj<lean::Level>, Obj<lean::Level>)>,
    lean_exprs: FxHashMap<usize, (Obj<lean::Expr>, Obj<lean::Expr>)>,
    lean_mctxs: FxHashMap<usize, (Obj<MetavarContext>, Obj<MetavarContext>)>,
    lean_lctxs: FxHashMap<usize, (Obj<lean::LocalContext>, Obj<lean::LocalContext>)>,
    /// The engine's metavariables and universe metavariables the conversion's objects mention, which its
    /// metavariable context declares.
    mvars: Vec<u32>,
    mvars_seen: rustc_hash::FxHashSet<u32>,
    lmvars: Vec<u32>,
    lmvars_seen: rustc_hash::FxHashSet<u32>,
    /// The holes of the trees made so far that the conversion's assignment can fill: native holes, and those of Lean
    /// code's trees it named.
    holes: Vec<u32>,
    insts: FxHashMap<u32, Obj<Array<lean::LocalInstance>>>,
    env: Obj,
    /// The conversion's metavariable context, made empty and given its declarations once the trees are made; for a
    /// live conversion, the Lean caller's.
    mctx: Option<Obj<MetavarContext>>,
    /// A conversion for Lean code running in the declaration: the engine's terms, local contexts and variables as
    /// the meta layer gives them to Lean code, which the trees are frozen with when the declaration ends.
    live: bool,
}

#[derive(Default)]
struct TacticRoots {
    terms: Vec<Expr>,
    locals: Vec<Ctx>,
}

/// The metavariable contexts the current top-level command's conversions made, each owned so that its address names it
/// while the command's trees can hold it.
#[derive(Default)]
pub struct FrozenContexts {
    owned: FxHashMap<usize, (Obj<MetavarContext>, ContextStorage)>,
    live_after_sweep: usize,
}

enum ContextStorage {
    Frozen,
    /// A native tactic context handed to Lean with live terms and names.
    Tactic(std::rc::Rc<Metavariables>),
}

impl FrozenContexts {
    /// This context's bindings are materialized Lean objects and can be read without the engine.
    pub(super) fn is_frozen(&self, m: Ref<'_, MetavarContext>) -> bool {
        matches!(self.owned.get(&m.addr()), Some((_, ContextStorage::Frozen)))
    }

    /// Release the module's indexed contexts.
    pub(super) fn clear(&mut self) {
        self.owned.clear();
        self.live_after_sweep = 0;
    }

    fn insert(&mut self, m: Ref<'_, MetavarContext>, storage: ContextStorage) {
        // Readers, including deferred linters, can hold a context after its command returns. Release
        // contexts only this set holds once the set doubles (a persistent context is not exclusive).
        if self.owned.len() >= self.live_after_sweep.saturating_mul(2).max(64) {
            self.owned.retain(|_, (o, _)| !o.is_exclusive());
            self.live_after_sweep = self.owned.len();
        }
        match self.owned.get_mut(&m.addr()) {
            Some(entry) => entry.1 = storage,
            None => { self.owned.insert(m.addr(), (m.to_owned(), storage)); }
        }
    }

    pub(super) fn forget_tactics(&mut self) {
        self.owned.retain(|_, (_, storage)| matches!(storage, ContextStorage::Frozen));
    }
}

/// The Lean trees `ts`, as an array.
pub(super) fn tree_array(ts: &[LeanTree]) -> Obj<lean_rt::view::Array<lean_rt::views::InfoTree>> {
    Obj::array_of(ts.iter().map(|t| t.0.clone()))
}

/// `o` as a value of type `T`, which its outermost object is checked to be.
fn typed<T: lean_rt::verified::Shape>(o: Obj) -> R<Obj<T>> {
    o.borrow().downcast::<T>().map(|t| t.to_owned()).map_err(lean_rt::interp::Trap)
}

/// `f` on the running conversion.
fn with_conv<C: Core, T>(rt: &mut Rt<H<C>>, f: impl FnOnce(&mut Conv, &mut Rt<H<C>>) -> R<T>) -> R<T> {
    let mut c = rt.host.info_conv.take().expect("an info tree conversion running");
    let r = f(&mut c, rt);
    rt.host.info_conv = Some(c);
    r
}

impl Conv {
    fn new([fvar_prefix, mvar_prefix, lmvar_prefix, ngen_prefix]: [Obj<lean::Name>; 4], var_bases: [u64; 3], env: Obj, mctx: Option<Obj<MetavarContext>>, live: bool, keep_var_names: bool) -> Self {
        let fvar_only_prefix = Obj::<lean::Name>::of_str("_leap_fvar");
        Self {
            fvar_prefix, mvar_prefix, lmvar_prefix, fvar_only_prefix, var_bases, ngen_prefix, env, mctx, live, keep_var_names,
            exprs: Default::default(), levels: Default::default(), lctxs: Default::default(),
            raw_lctxs: Default::default(), tactic_history: History::default(),
            tactic_contexts: Default::default(), pending_contexts: Vec::new(), last_projection: None,
            tactic_roots: None,
            stxs: Default::default(), elaborators: Default::default(), lean_levels: Default::default(), lean_exprs: Default::default(), lean_mctxs: Default::default(), lean_lctxs: Default::default(),
            mvars: Vec::new(), mvars_seen: Default::default(), lmvars: Vec::new(), lmvars_seen: Default::default(),
            holes: Vec::new(), insts: Default::default(),
        }
    }

    /// The metavariable context of the conversion's trees.
    fn trees_mctx(&self) -> Obj<MetavarContext> {
        self.mctx.clone().expect("a conversion of trees has their metavariable context")
    }

    fn var(prefix: &Obj<lean::Name>, base: u64, i: u32) -> Obj<lean::Name> {
        lean_rt::name::mk_num(prefix.clone(), base + i as u64)
    }

    /// Every version of a local declaration has the same Lean free-variable ID.
    fn fvar<C: Core>(&self, rt: &mut Rt<H<C>>, i: u32) -> Obj<lean::Name> {
        if self.live || self.keep_var_names {
            return handles::fvar_name(&mut rt.host, i);
        }
        Self::var(&self.fvar_prefix, self.var_bases[0], rt.elab().m.st_ref().fvar_root(i))
    }

    /// The conversion's name for metavariable `m`.
    fn mvar<C: Core>(&self, rt: &mut Rt<H<C>>, m: u32) -> Obj<lean::Name> {
        if self.live || self.keep_var_names {
            return handles::mvar_name(&mut rt.host, m);
        }
        Self::var(&self.mvar_prefix, self.var_bases[1], m)
    }

    fn level<C: Core>(&mut self, rt: &mut Rt<H<C>>, l: Level) -> R<Obj<lean::Level>> {
        if let Some(o) = self.levels.get(&l.0) {
            return Ok(o.clone());
        }
        use lean_rt::calls::{level_imax, level_max, level_mvar, level_param, level_succ};
        let n = rt.elab().m.st_ref().lv.get(l);
        let o = match n {
            LNode::Zero => Obj::<lean::Level>::zero_impl(),
            LNode::Succ(u) => {
                let u = self.level(rt, u)?;
                level_succ(rt, u)?
            }
            LNode::Max(u, v) | LNode::IMax(u, v) => {
                let (u, v) = (self.level(rt, u)?, self.level(rt, v)?);
                if matches!(n, LNode::Max(..)) { level_max(rt, u, v)? } else { level_imax(rt, u, v)? }
            }
            LNode::Param(p) => {
                let p = syntax::lean_name_owned(&mut rt.host, p);
                level_param(rt, p)?
            }
            LNode::MVar(m) => {
                let name = if self.keep_var_names {
                    handles::lmvar_name(&mut rt.host, m)
                } else {
                    Self::var(&self.lmvar_prefix, self.var_bases[2], m)
                };
                level_mvar(rt, name)?
            }
        };
        self.levels.insert(l.0, o.clone());
        Ok(o)
    }

    fn levels<C: Core>(&mut self, rt: &mut Rt<H<C>>, us: crate::level::Levels) -> R<Obj<List<lean::Level>>> {
        let us = rt.elab().m.st_ref().lv.list_get(us).to_vec();
        let us = us.into_iter().map(|u| self.level(rt, u)).collect::<R<Vec<_>>>()?;
        Ok(Obj::list_of(us.into_iter()))
    }

    /// `e`, its metavariables instantiated first by the caller, as a Lean term: children first, with an explicit
    /// stack since terms can be very deep.
    fn expr<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Expr) -> R<Obj<lean::Expr>> {
        if self.live {
            return Ok(boundary::lean_expr(&mut rt.host, e));
        }
        if let Some(o) = self.exprs.get(&e.0) {
            return Ok(o.clone());
        }
        let mut stack = vec![(e, false)];
        while let Some((x, ready)) = stack.pop() {
            if self.exprs.contains_key(&x.0) {
                continue;
            }
            let lasting = rt.elab().m.st_ref().ex.is_lasting(x);
            if lasting && let Some(o) = rt.host.info_lasting_exprs.get(&x.0) {
                self.exprs.insert(x.0, o.clone());
                continue;
            }
            let n = rt.elab().m.st_ref().get(x);
            if !ready {
                stack.push((x, true));
                match n {
                    E::App(f, a) => stack.extend([(a, false), (f, false)]),
                    E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([(b, false), (t, false)]),
                    E::Let(_, t, v, b, _) => stack.extend([(b, false), (v, false), (t, false)]),
                    E::Proj(_, _, y) | E::MData(_, y) => stack.push((y, false)),
                    _ => {}
                }
                continue;
            }
            use lean_rt::calls::*;
            let kid = |s: &Self, k: Expr| s.exprs[&k.0].clone();
            let name = |rt: &mut Rt<H<C>>, n| syntax::lean_name_owned(&mut rt.host, n);
            let o = match n {
                E::BVar(j) => expr_bvar(rt, Obj::<lean_rt::view::Nat>::small(j as usize))?,
                E::FVar(i) => {
                    let id = self.fvar(rt, i);
                    expr_fvar(rt, id)?
                }
                E::MVar(m) => {
                    let id = self.mvar(rt, m);
                    expr_mvar(rt, id)?
                }
                E::Sort(l) => {
                    let l = self.level(rt, l)?;
                    expr_sort(rt, l)?
                }
                E::Const(c, us) => {
                    let (c, us) = (name(rt, c), self.levels(rt, us)?);
                    expr_const(rt, c, us)?
                }
                E::App(f, a) => expr_app(rt, kid(self, f), kid(self, a))?,
                E::Lam(y, bi, t, b) | E::Pi(y, bi, t, b) => {
                    let (y, bi) = (name(rt, y), handles::bi_byte(bi) as u8);
                    if matches!(n, E::Lam(..)) { expr_lam(rt, y, kid(self, t), kid(self, b), bi)? }
                    else { expr_forall(rt, y, kid(self, t), kid(self, b), bi)? }
                }
                E::Let(y, t, v, b, nondep) => {
                    let y = name(rt, y);
                    expr_let(rt, y, kid(self, t), kid(self, v), kid(self, b), nondep)?
                }
                E::Nat(_) | E::BigNat(_) | E::Str(_) => {
                    let l = typed(handles::literal(&mut rt.host, x, n))?;
                    expr_lit(rt, l)?
                }
                E::MData(kv, y) => {
                    let kv = typed(handles::kvmap(&mut rt.host, kv))?;
                    expr_mdata(rt, kv, kid(self, y))?
                }
                E::Proj(s, j, y) => {
                    let s = name(rt, s);
                    let index = handles::projection_index(&mut rt.host, j);
                    expr_proj(rt, s, typed(index)?, kid(self, y))?
                }
            };
            if lasting {
                rt.host.info_lasting_exprs.insert(x.0, o.clone());
            }
            self.exprs.insert(x.0, o);
        }
        Ok(self.exprs[&e.0].clone())
    }

    /// `e` with its metavariables instantiated, as a Lean term.
    fn term<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Expr) -> R<Obj<lean::Expr>> {
        if let Some(roots) = &mut self.tactic_roots {
            if rt.elab().m.st_ref().ex.has_any_mvar(e) {
                roots.terms.push(e);
            }
            return self.expr(rt, e);
        }
        if self.live {
            return self.expr(rt, e);
        }
        let e = rt.elab().m.instantiate_mvars(e);
        self.recorded_term(rt, e)
    }

    /// Keep a recorded expression's metavariables for its tree context to interpret.
    fn recorded_term<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Expr) -> R<Obj<lean::Expr>> {
        for &reference in self.tactic_history.term_references(&rt.elab().m, e) {
            match reference {
                Reference::Expr(i) if self.mvars_seen.insert(i) => self.mvars.push(i),
                Reference::Level(i) if self.lmvars_seen.insert(i) => self.lmvars.push(i),
                _ => {}
            }
        }
        self.expr(rt, e)
    }

    fn opt_term<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Option<Expr>) -> R<Obj<Opt<lean::Expr>>> {
        Ok(match e {
            Some(e) => Obj::some(if self.live { self.term(rt, e)? } else { self.recorded_term(rt, e)? }),
            None => Obj::none(),
        })
    }

    /// The local context `c` as Lean's, built on its predecessor's.
    fn lctx<C: Core>(&mut self, rt: &mut Rt<H<C>>, c: Ctx) -> R<Obj<lean::LocalContext>> {
        if let Some(roots) = &mut self.tactic_roots {
            roots.locals.push(c);
            return self.local_context(rt, c, true);
        }
        self.local_context(rt, c, false)
    }

    fn local_context<C: Core>(&mut self, rt: &mut Rt<H<C>>, c: Ctx, raw: bool) -> R<Obj<lean::LocalContext>> {
        if self.live {
            return super::state::lean_lctx(rt, c);
        }
        let mut suffix = Vec::new();
        let mut prefix = c;
        let lookup = if raw { &self.raw_lctxs } else { &self.lctxs };
        while !lookup.contains_key(&prefix.0) {
            let Some((prev, x)) = rt.elab().m.ctx_tail(prefix) else { break };
            suffix.push((prefix, x));
            prefix = prev;
        }
        let mut l = match lookup.get(&prefix.0) {
            Some(l) => l.clone(),
            None => lean_rt::calls::lctx_empty(rt)?,
        };
        for (ctx, x) in suffix.into_iter().rev() {
            let d = rt.elab().m.fdecl(x).clone();
            let id = self.fvar(rt, x);
            let un = syntax::lean_name_owned(&mut rt.host, d.name);
            let ty = if raw { self.expr(rt, d.ty)? } else { self.term(rt, d.ty)? };
            l = match (d.val, d.kind) {
                (None, crate::meta::LocalKind::AuxDecl(Some(full))) => {
                    let full = syntax::lean_name_owned(&mut rt.host, full);
                    lean_rt::calls::lctx_mk_aux_decl(rt, l, id, un, ty, full)?
                }
                (None, kind) => lean_rt::calls::lctx_mk_local_decl(rt, l, id, un, ty, handles::bi_byte(d.bi) as u8, kind.lean_index() as u8)?,
                (Some(v), kind) => {
                    let v = if raw { self.expr(rt, v)? } else { self.term(rt, v)? };
                    lean_rt::calls::lctx_mk_let_decl(rt, l, id, un, ty, v, d.nondep, kind.lean_index() as u8)?
                }
            };
            let cache = if raw { &mut self.raw_lctxs } else { &mut self.lctxs };
            cache.insert(ctx.0, l.clone());
        }
        Ok(l)
    }

    /// Native syntax as Lean's, a subtree converted once.
    fn syntax<C: Core>(&mut self, rt: &mut Rt<H<C>>, s: &Syntax) -> Obj<lean::Syntax> {
        use crate::syntax::Node;
        let key = (std::rc::Rc::as_ptr(&s.0) as usize, s.1);
        if let Some(o) = self.stxs.get(&key) {
            return o.clone();
        }
        let inp = rt.host.source.clone();
        let info = || parser::encode_info(inp.borrow(), s.1);
        let o = match &*s.0 {
            Node::Missing => Obj::<lean::Syntax>::missing(),
            Node::Node(k, args) => {
                let xs: Vec<_> = args.iter().map(|a| self.syntax(rt, a)).collect();
                Obj::<lean::Syntax>::node(info(), syntax::lean_name_owned(&mut rt.host, *k), Obj::array_of(xs.into_iter()))
            }
            Node::Atom(v) => Obj::<lean::Syntax>::atom(info(), Obj::string_of(v)),
            Node::Ident(n, pre) => {
                let (a, b) = match s.1 {
                    crate::syntax::Info::Orig { pos, end, .. } => (pos, end),
                    _ => (0, 0),
                };
                let val = syntax::lean_name_owned(&mut rt.host, *n);
                Obj::<lean::Syntax>::ident(info(), parser::substring(inp.borrow(), a, b), val, parser::encode_preresolved(&mut rt.host, pre))
            }
        };
        self.stxs.insert(key, o.clone());
        o
    }

    fn elaborator<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Elaborator) -> R<Obj<lean::Name>> {
        let (cat, kind) = match e {
            Elaborator::Anonymous => return Ok(Obj::<lean::Name>::anonymous_impl()),
            Elaborator::Decl(n) => return Ok(syntax::lean_name_owned(&mut rt.host, n)),
            Elaborator::TermKind(k) => (0u8, k),
            Elaborator::CommandKind(k) => (1, k),
            Elaborator::TacticKind(k) => (2, k),
        };
        if let Some(o) = self.elaborators.get(&(cat, kind.0)) {
            return Ok(o.clone());
        }
        let k = syntax::lean_name_owned(&mut rt.host, kind);
        let category = Obj::<lean_rt::view::Nat>::small(cat as usize);
        let o = lean_rt::calls::elaborator_of(rt, self.env.clone(), category.borrow(), k.borrow())?;
        o.mark_persistent();
        self.elaborators.insert((cat, kind.0), o.clone());
        Ok(o)
    }

    fn info<C: Core>(&mut self, rt: &mut Rt<H<C>>, i: &Info, roots: TacticRoots) -> R<Obj> {
        use lean_rt::calls::*;
        use lean_rt::view::{Array, Nat, Opt};
        use lean_rt::views::{Expr as LeanExpr, LocalContext, MetavarContext, Name as LeanName, Syntax as LeanSyntax};
        let name = |rt: &mut Rt<H<C>>, n: crate::name::Name| syntax::lean_name_owned(&mut rt.host, n);
        let out = match i {
            Info::Term { elaborator, stx, lctx, expected, expr, is_binder, displayable } => {
                let el = self.elaborator(rt, *elaborator)?;
                let stx = self.syntax(rt, stx);
                let lctx = self.lctx(rt, *lctx)?;
                let expected = self.opt_term(rt, *expected)?;
                let expr = self.term(rt, *expr)?;
                let flags = Obj::<Nat>::small(*is_binder as usize | (*displayable as usize) << 1);
                term_info(rt, el, stx, lctx, expected, expr, flags.borrow())?
            }
            Info::PartialTerm { elaborator, stx, lctx, expected } => {
                let el = self.elaborator(rt, *elaborator)?;
                let stx = self.syntax(rt, stx);
                let lctx = self.lctx(rt, *lctx)?;
                let expected = self.opt_term(rt, *expected)?;
                partial_term_info(rt, el, stx, lctx, expected)?
            }
            Info::Command { elaborator, stx } => {
                let el = self.elaborator(rt, *elaborator)?;
                let stx = self.syntax(rt, stx);
                command_info(rt, el, stx)?
            }
            Info::Tactic { elaborator, stx, before, after } => {
                let el = self.elaborator(rt, *elaborator)?;
                let stx = self.syntax(rt, stx);
                let goals = |s: &Self, rt: &mut Rt<H<C>>, gs: &[u32]| -> Obj<Array<LeanName>> {
                    Obj::array_of(gs.iter().map(|&m| s.mvar(rt, m)).collect::<Vec<_>>().into_iter())
                };
                let goals_before = goals(self, rt, &before.goals);
                let goals_after = goals(self, rt, &after.goals);
                let mctx_before = self.tactic_context(rt, before, &[], TacticRoots::default())?;
                let mctx_after = self.tactic_context(rt, after, &before.goals, roots)?;
                tactic_info(rt, el, stx, mctx_before, goals_before, mctx_after, goals_after)?
            }
            Info::MacroExpansion { lctx, stx, output } => {
                let lctx = self.lctx(rt, *lctx)?;
                let (stx, output) = (self.syntax(rt, stx), self.syntax(rt, output));
                macro_expansion_info(rt, lctx, stx, output)?
            }
            Info::FieldCompletion { stx, name: n, lctx, structure } => {
                let stx = self.syntax(rt, stx);
                let n = name(rt, *n);
                let lctx = self.lctx(rt, *lctx)?;
                let structure = name(rt, *structure);
                field_completion(rt, stx, n, lctx, structure)?
            }
            Info::DotTermCompletion { stx, lctx, expr, expected } => {
                let stx = self.syntax(rt, stx);
                let lctx = self.lctx(rt, *lctx)?;
                let expr = self.term(rt, *expr)?;
                let expected = self.opt_term(rt, *expected)?;
                dot_term_completion(rt, stx, lctx, expr, expected)?
            }
            Info::DotCompletion { stx, name: n, lctx, expected } => {
                let stx = self.syntax(rt, stx);
                let n = name(rt, *n);
                let lctx = self.lctx(rt, *lctx)?;
                let expected = self.opt_term(rt, *expected)?;
                dot_completion(rt, stx, n, lctx, expected)?
            }
            Info::IdCompletion { stx, id, dangling, lctx, expected } => {
                let stx = self.syntax(rt, stx);
                let id = name(rt, *id);
                let lctx = self.lctx(rt, *lctx)?;
                let expected = self.opt_term(rt, *expected)?;
                id_completion(rt, stx, id, *dangling, lctx, expected)?
            }
            Info::EndSectionCompletion { stx, id, dangling, scopes } => {
                let stx = self.syntax(rt, stx);
                let id = id.map_or_else(Obj::none, |n| Obj::some(name(rt, n)));
                let scopes = Obj::array_of(scopes.iter().map(|s| Obj::string_of(s)).collect::<Vec<_>>().into_iter());
                end_section_completion(rt, stx, id, *dangling, scopes)?
            }
            Info::ErrorNameCompletion { stx, partial } => {
                let stx = self.syntax(rt, stx);
                let partial = self.syntax(rt, partial);
                error_name_completion(rt, stx, partial)?
            }
            Info::ErrorName { stx, name: n } => {
                let stx = self.syntax(rt, stx);
                let n = name(rt, *n);
                error_name_info(rt, stx, n)?
            }
            Info::Field { proj, field, lctx, val, stx } => {
                let (proj, field) = (name(rt, *proj), name(rt, *field));
                let lctx = self.lctx(rt, *lctx)?;
                let val = self.term(rt, *val)?;
                let stx = self.syntax(rt, stx);
                field_info(rt, proj, field, lctx, val, stx)?
            }
            Info::FieldRedecl { stx } => {
                let stx = self.syntax(rt, stx);
                field_redecl_info(rt, stx)?
            }
            Info::FVarAlias { user_name, id, base } => {
                let un = name(rt, *user_name);
                let (id, base) = (self.fvar(rt, *id), self.fvar(rt, *base));
                fvar_alias_info(rt, un, id, base)?
            }
            Info::Body { stx, value } => {
                let stx = self.syntax(rt, stx);
                let value = self.opt_term(rt, *value)?;
                body_info(rt, stx, value)?
            }
            Info::AsyncBody { stx } => {
                let stx = self.syntax(rt, stx);
                async_body_info(rt, stx)?
            }
            Info::CoeExpansion { stx, declarations } => {
                let stx = self.syntax(rt, stx);
                let names: Vec<_> = declarations.iter().map(|&n| name(rt, n)).collect();
                coe_expansion_info(rt, stx, Obj::array_of(names.into_iter()))?
            }
            Info::UnusedSimpArgs { stx, mask } => {
                let stx = self.syntax(rt, stx);
                let mask = Obj::array_of(mask.iter().map(|&b| Obj::scalar(b as usize)).collect::<Vec<_>>().into_iter());
                unused_simp_args_info(rt, stx, mask)?
            }
        };
        Ok(out)
    }

    fn context<C: Core>(&mut self, rt: &mut Rt<H<C>>, c: &Context) -> R<Obj> {
        use lean_rt::calls::*;
        let out = match c {
            Context::Command => {
                let opts = super::options::caller(rt)?;
                let ns = rt.elab().scope.ns;
                let ns = syntax::lean_name_owned(&mut rt.host, ns);
                let opens = super::open_decls(&mut rt.host);
                let out = info_command_ctx(rt, self.env.clone(), self.trees_mctx(), opts, ns, opens, self.ngen_prefix.clone(), lean_rt::typed::Erased)?;
                super::io_value(rt, out, "an info tree's command context")?
            }
            Context::SavedCommand(context) => {
                let out = info_command_ctx(rt, context.env.clone(), self.trees_mctx(), context.options.clone(),
                    context.namespace.clone(), context.opens.clone(), self.ngen_prefix.clone(), lean_rt::typed::Erased)?;
                super::io_value(rt, out, "a saved command info context")?
            }
            Context::ParentDecl(n) => {
                let n = syntax::lean_name_owned(&mut rt.host, *n);
                info_parent_decl_ctx(rt, n)?
            }
            Context::AutoImplicit(xs) => {
                let mut v = Vec::with_capacity(xs.len());
                for &x in xs {
                    v.push(self.term(rt, x)?);
                }
                info_auto_implicit_ctx(rt, Obj::array_of(v.into_iter()))?
            }
        };
        Ok(out)
    }

    /// A free variable or metavariable ID of Lean code's trees: the conversion's name for an engine variable, Lean's
    /// own ones as they are.
    fn lean_var_id<C: Core>(&mut self, rt: &mut Rt<H<C>>, n: Ref<'_, lean::Name>, mvar: bool) -> Obj<lean::Name> {
        let hs = &rt.host.hs;
        let known = if mvar { hs.mvar_bindings().get(&NameKey::of(n)) } else { hs.fvar_of.get(&NameKey::of(n)) };
        match known {
            Some(&i) if mvar => {
                if !self.live && self.mvars_seen.insert(i) { self.mvars.push(i); }
                self.mvar(rt, i)
            }
            Some(&i) => self.fvar(rt, i),
            None => n.to_owned(),
        }
    }

    /// The local instances of context `c` (`LocalInstances`), their variables the conversion's.
    fn insts<C: Core>(&mut self, rt: &mut Rt<H<C>>, c: Ctx) -> R<Obj<Array<lean::LocalInstance>>> {
        if let Some(o) = self.insts.get(&c.0) {
            return Ok(o.clone());
        }
        let mut v = Vec::new();
        for x in rt.elab().m.ctx_insts(c) {
            let d = rt.elab().m.fdecl(x).clone();
            if !d.inst {
                continue;
            }
            let saved = rt.elab().m.lctx();
            rt.elab().m.set_lctx(c);
            let cls = rt.elab().m.is_class(d.ty);
            rt.elab().m.set_lctx(saved);
            // A local instance's class: `isClass?` answered when the local was declared one.
            let Ok(Some(cls)) = cls else { continue };
            let fv = rt.elab().m.st().fvar(x);
            let fv = self.expr(rt, fv)?;
            v.push(Obj::<lean::LocalInstance>::new(syntax::lean_name_owned(&mut rt.host, cls), fv));
        }
        let a = Obj::array_of(v.into_iter().rev());
        self.insts.insert(c.0, a.clone());
        Ok(a)
    }

    fn tactic_context<C: Core>(&mut self, rt: &mut Rt<H<C>>, point: &TacticState, extra_goals: &[u32], roots: TacticRoots) -> R<Obj<MetavarContext>> {
        let i = match self.tactic_contexts.get(&point.version) {
            Some(&i) => i,
            None => {
                let empty = lean_rt::calls::info_empty_mctx(rt, Obj::scalar(0))?;
                let target = empty.borrow().copy_ctor();
                drop(empty);
                let i = self.pending_contexts.len();
                self.pending_contexts.push((point.version.clone(), TacticRoots::default(), target));
                self.tactic_contexts.insert(point.version.clone(), i);
                i
            }
        };
        let (_, pending, target) = &mut self.pending_contexts[i];
        pending.terms.extend(point.goals.iter().chain(extra_goals).map(|&g| rt.elab().m.st().mvar(g)));
        pending.terms.extend(roots.terms);
        pending.locals.extend(roots.locals);
        Ok(target.clone())
    }

    /// Each recorded state shares one projection of everything the converted trees read in
    /// that state. Fill its context before handing the trees to Lean.
    fn finish_tactics<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<()> {
        let mut pending = std::mem::take(&mut self.pending_contexts);
        pending.sort_by_key(|(version, _, _)| version.order());
        for (version, mut roots, target) in pending {
            roots.terms.sort_unstable();
            roots.terms.dedup();
            roots.locals.sort_unstable_by_key(|c| c.0);
            roots.locals.dedup();
            let projection = Rc::new(rt.elab().m.project_tactic_version(&version, &mut self.tactic_history, roots.terms, &roots.locals));
            let built = self.projected_context(rt, projection.clone())?;
            fill_context(target.borrow(), built.borrow());
            let storage = if self.live { ContextStorage::Tactic(projection) } else { ContextStorage::Frozen };
            rt.host.frozen_mctxs.insert(target.borrow(), storage);
        }
        Ok(())
    }

    /// Adjacent projections share the unchanged entries of their persistent maps.
    fn projected_context<C: Core>(&mut self, rt: &mut Rt<H<C>>, projection: Rc<Metavariables>) -> R<Obj<MetavarContext>> {
        let last = self.last_projection.take();
        let empty_fvars = im::OrdMap::new();
        let (old_exprs, old_levels, old_fvars, mut m) = match &last {
            Some((old, m)) => (old.exprs.as_slice(), old.levels.as_slice(), &old.fvar_assignments, m.clone()),
            None => {
                (&[][..], &[][..], &empty_fvars, lean_rt::calls::info_empty_mctx(rt, Obj::scalar(0))?)
            }
        };
        m = state::with_depth(m, projection.depth);
        for (old, new) in projection_delta(old_exprs, &projection.exprs, |d| d.0) {
            let i = new.or(old).expect("a declaration to update").0;
            let id = self.mvar(rt, i);
            let name = id.borrow();
            let old_decl = old.map(|(_, d, _, _)| d);
            let decl = new.map(|(_, d, _, _)| d);
            if decl != old_decl {
                m = if let Some(d) = decl {
                    let user = syntax::lean_name_owned(&mut rt.host, d.user_name);
                    let lctx = self.local_context(rt, d.lctx, true)?;
                    let insts = self.insts(rt, d.lctx)?;
                    let ty = self.expr(rt, d.ty)?;
                    let kind = match d.kind {
                        crate::meta::MKind::Natural => 0,
                        crate::meta::MKind::Synthetic => 1,
                        crate::meta::MKind::SyntheticOpaque => 2,
                    };
                    let d = state::expr_decl(user, lctx, insts, ty, kind, d.num_scope_args as usize, d.depth, i as usize);
                    state::add_decl_of(m, name, d)
                } else {
                    state::erase_field(m, state::mctx::DECLS, name)
                };
            }
            let value = new.and_then(|d| d.2);
            if value != old.and_then(|d| d.2) {
                let value = value.map(|e| self.expr(rt, e)).transpose()?;
                m = match value { Some(v) => state::assign_expr(m, name, v), None => state::erase_field(m, state::mctx::EASSIGNMENT, name) };
            }
            let delayed = new.and_then(|d| d.3.as_ref());
            if delayed != old.and_then(|d| d.3.as_ref()) {
                let value = if let Some(delayed) = delayed {
                    let fvars = delayed.fvars.iter().map(|&i| {
                        let e = rt.elab().m.st().fvar(i);
                        self.expr(rt, e)
                    }).collect::<R<Vec<_>>>()?;
                    let pending = self.mvar(rt, delayed.pending);
                    Some(Obj::<lean::DelayedMetavarAssignment>::new(Obj::array_of(fvars.into_iter()), pending))
                } else {
                    None
                };
                m = match value { Some(v) => state::assign_delayed(m, name, v), None => state::erase_field(m, state::mctx::DASSIGNMENT, name) };
            }
        }
        if !(old_fvars.ptr_eq(&projection.fvar_assignments)
            || (old_fvars.is_empty() && projection.fvar_assignments.is_empty()))
        {
            for diff in old_fvars.diff(&projection.fvar_assignments) {
                let (i, value) = match diff {
                    im::ordmap::DiffItem::Add(i, e) | im::ordmap::DiffItem::Update { new: (i, e), .. } => (*i, Some(*e)),
                    im::ordmap::DiffItem::Remove(i, _) => (*i, None),
                };
                let id = Self::var(&self.fvar_only_prefix, 0, i);
                let value = value.map(|e| self.expr(rt, e)).transpose()?;
                m = match value { Some(v) => state::assign_expr(m, id.borrow(), v), None => state::erase_field(m, state::mctx::EASSIGNMENT, id.borrow()) };
            }
        }
        for (old, new) in projection_delta(old_levels, &projection.levels, |d| d.0) {
            let i = new.or(old).expect("a universe declaration to update").0;
            let id = if self.live {
                handles::lmvar_name(&mut rt.host, i)
            } else {
                Self::var(&self.lmvar_prefix, self.var_bases[2], i)
            };
            let name = id.borrow();
            if new.map(|d| d.1) != old.map(|d| d.1) {
                m = if let Some(&(_, depth, _)) = new {
                    state::add_level_decl(m, name, depth, i as usize)
                } else {
                    state::erase_field(m, state::mctx::LDECLS, name)
                };
            }
            let value = new.and_then(|d| d.2);
            if value != old.and_then(|d| d.2) {
                let value = value.map(|l| if self.live {
                    Ok(handles::level(&mut rt.host, l))
                } else {
                    self.level(rt, l)
                }).transpose()?;
                m = match value { Some(v) => state::assign_level(m, name, v), None => state::erase_field(m, state::mctx::LASSIGNMENT, name) };
            }
        }
        // A name can be shared by several metavariables. Rebuild its table in declaration order when the names change.
        let old_names = old_exprs.iter().filter(|d| !d.1.user_name.is_anon()).map(|d| (d.0, d.1.user_name));
        let new_names = projection.exprs.iter().filter(|d| !d.1.user_name.is_anon()).map(|d| (d.0, d.1.user_name));
        if !old_names.eq(new_names.clone()) {
            let empty = lean_rt::calls::info_empty_mctx(rt, Obj::scalar(0))?;
            m = state::with_user_names(m, empty.borrow());
            for (i, name) in new_names {
                let id = self.mvar(rt, i);
                let name = syntax::lean_name_owned(&mut rt.host, name);
                m = state::add_user_name(m, name, id.borrow());
            }
        }
        let next_expr = projection.exprs.last().map_or(0, |d| d.0 as usize + 1);
        let next_level = projection.levels.last().map_or(0, |d| d.0 as usize + 1);
        m = state::with_counters(m, next_expr, next_level);
        self.last_projection = Some((projection, m.clone()));
        Ok(m)
    }

    /// The conversion's metavariable context given the declarations of the metavariables its objects mention,
    /// and of those their declarations mention in turn.
    fn declare<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<()> {
        let f = rt.host.sync.f;
        // Each declaration's parts first (they can mention more metavariables), then the declarations in the order
        // the metavariables were made (Lean's `MetavarDecl.index`), so that each one's context and type mention only
        // earlier ones.
        let mut decls = Vec::new();
        let mut assigns = Vec::new();
        let mut delays = Vec::new();
        let mut i = 0;
        while i < self.mvars.len() {
            let x = self.mvars[i];
            i += 1;
            let d = rt.elab().m.mdecl(x).clone();
            // Lean's own metavariables keep Lean's declarations, as the meta layer's synchronization leaves them.
            if !d.declared() {
                continue;
            }
            let un = syntax::lean_name_owned(&mut rt.host, d.user_name);
            let lctx = self.lctx(rt, d.lctx)?;
            let insts = self.insts(rt, d.lctx)?;
            let ty = self.term(rt, d.ty)?;
            let kind = match d.kind {
                crate::meta::MKind::Natural => 0,
                crate::meta::MKind::Synthetic => 1,
                crate::meta::MKind::SyntheticOpaque => 2,
            };
            let num_scope_args = Obj::<lean_rt::view::Nat>::small(d.num_scope_args as usize);
            decls.push((x, [Value::Obj(un.erase()), Value::Obj(lctx.erase()), Value::Obj(insts.erase()), Value::Obj(ty.erase()),
                Value::Scalar(kind), Value::Obj(num_scope_args.erase())]));
            // Its assignment, instantiated (`mctxAfter.eAssignment`, where the unused variables linter finds the uses
            // in a tactic's proof); the metavariables it mentions are declared too.
            if let Some(v) = rt.elab().m.assignment(x) {
                let v = rt.elab().m.instantiate_mvars(v);
                let v = self.term(rt, v)?;
                assigns.push((x, v));
            }
            // Its delayed assignment, through which Lean instantiates a recorded term that abstracts a metavariable
            // over locals (the value of a `let rec` whose body elaboration postponed): the pending metavariable is
            // declared too.
            if let Some(d) = rt.elab().m.delayed(x).cloned() {
                let mut fvars = Vec::with_capacity(d.fvars.len());
                for &i in &d.fvars {
                    let e = rt.elab().m.st().fvar(i);
                    fvars.push(self.term(rt, e)?);
                }
                if self.mvars_seen.insert(d.pending) {
                    self.mvars.push(d.pending);
                }
                delays.push((x, fvars, d.pending));
            }
        }
        // Each declaration after the metavariables its type and context mention, as declared (instantiated).
        let declared: rustc_hash::FxHashSet<u32> = decls.iter().map(|(x, _)| *x).collect();
        let mut deps: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        for &(x, _) in &decls {
            let d = rt.elab().m.mdecl(x).clone();
            let mut terms = vec![d.ty];
            for y in rt.elab().m.ctx_fvars(d.lctx) {
                let fd = rt.elab().m.fdecl(y).clone();
                terms.push(fd.ty);
                terms.extend(fd.val);
            }
            let mut ds = Vec::new();
            for t in terms {
                let t = rt.elab().m.instantiate_mvars(t);
                ds.extend(rt.elab().m.collect_mvars(t).into_iter().filter(|y| *y != x && declared.contains(y)));
            }
            deps.insert(x, ds);
        }
        let mut order = Vec::with_capacity(decls.len());
        let mut done = rustc_hash::FxHashSet::default();
        let mut open = rustc_hash::FxHashSet::default();
        let mut ids: Vec<u32> = decls.iter().map(|(x, _)| *x).collect();
        ids.sort();
        for x in ids {
            let mut stack = vec![(x, false)];
            while let Some((y, ready)) = stack.pop() {
                if done.contains(&y) {
                    continue;
                }
                if ready {
                    done.insert(y);
                    order.push(y);
                    continue;
                }
                if !open.insert(y) {
                    continue;
                }
                stack.push((y, true));
                stack.extend(deps[&y].iter().filter(|z| !done.contains(z)).map(|&z| (z, false)));
            }
        }
        let mut parts_of: FxHashMap<u32, [Value; 6]> = decls.into_iter().collect();
        let mut m = lean_rt::calls::info_empty_mctx(rt, Obj::scalar(0))?;
        // `MetavarContext` functions of Lean's (which number the declarations), on the conversion's context.
        let mctx_call = |rt: &mut Rt<H<C>>, f: u32, args: Vec<Value>| -> R<Obj<MetavarContext>> {
            let m = rt.call_values(f, args)?;
            m.borrow().downcast::<MetavarContext>().map(|m| m.to_owned()).map_err(lean_rt::interp::Trap)
        };
        for x in order {
            let parts = parts_of.remove(&x).expect("a declaration's parts");
            let name = Self::var(&self.mvar_prefix, self.var_bases[1], x);
            let mut args = vec![Value::Obj(m.erase()), Value::Obj(name.erase())];
            args.extend(parts);
            m = mctx_call(rt, f.add_mvar_decl, args)?;
        }
        for &l in &self.lmvars {
            let name = Self::var(&self.lmvar_prefix, self.var_bases[2], l);
            m = mctx_call(rt, f.add_lmvar_decl, vec![Value::Obj(m.erase()), Value::Obj(name.erase())])?;
        }
        for (x, v) in assigns {
            let name = Self::var(&self.mvar_prefix, self.var_bases[1], x);
            m = mctx_call(rt, f.assign, vec![Value::Obj(m.erase()), Value::Obj(name.erase()), Value::Obj(v.erase())])?;
        }
        for (x, fvars, pending) in delays {
            let name = Self::var(&self.mvar_prefix, self.var_bases[1], x);
            let pending = Self::var(&self.mvar_prefix, self.var_bases[1], pending);
            m = state::assign_delayed(m, name.borrow(), Obj::<lean::DelayedMetavarAssignment>::new(Obj::array_of(fvars.into_iter()), pending));
        }
        // The context every object of the conversion shares, which no one has read yet, takes the declarations; later
        // conversions keep it as it is (`frozen_mctx_in`).
        let target = self.trees_mctx();
        fill_context(target.borrow(), m.borrow());
        rt.host.frozen_mctxs.insert(target.borrow(), ContextStorage::Frozen);
        Ok(())
    }

    /// A universe level of Lean code's trees, materialized.
    fn lean_level<C: Core>(&mut self, rt: &mut Rt<H<C>>, o: Ref<'_, lean::Level>) -> R<Obj<lean::Level>> {
        if o.is_scalar() {
            return Ok(o.to_owned());
        }
        if let Some((_, r)) = self.lean_levels.get(&o.addr()) {
            return Ok(r.clone());
        }
        use lean::LevelView as V;
        use lean_rt::calls::{level_imax, level_max, level_succ};
        let r = if o.is_external() {
            let (k, l) = handles::handle_id(o.erase())?;
            if k != handles::K_LEVEL {
                return Err(lean_rt::interp::Trap(format!("an external object of kind {k} as a level")));
            }
            let l = rt.elab().m.instantiate_level(Level(l));
            self.command_level(rt, l)?
        } else {
            match o.view(rt)? {
                V::Succ(x) => {
                    let u = x.field0(rt)?;
                    let u = self.lean_level(rt, u)?;
                    level_succ(rt, u)?
                }
                V::Max(x) => {
                    let (u, v) = (x.field0(rt)?, x.field1(rt)?);
                    let (u, v) = (self.lean_level(rt, u)?, self.lean_level(rt, v)?);
                    level_max(rt, u, v)?
                }
                V::Imax(x) => {
                    let (u, v) = (x.field0(rt)?, x.field1(rt)?);
                    let (u, v) = (self.lean_level(rt, u)?, self.lean_level(rt, v)?);
                    level_imax(rt, u, v)?
                }
                V::Mvar(x) => match { let id = x.field0(rt)?; rt.host.hs.lmvar_bindings().get(&NameKey::of(id)).copied() } {
                    Some(m) => {
                        let l = rt.elab().m.st().lv.mvar(m);
                        let l = rt.elab().m.instantiate_level(l);
                        self.command_level(rt, l)?
                    }
                    None => o.to_owned(),
                },
                V::Zero | V::Param(_) => o.to_owned(),
            }
        };
        self.lean_levels.insert(o.addr(), (o.to_owned(), r.clone()));
        Ok(r)
    }

    fn command_level<C: Core>(&mut self, rt: &mut Rt<H<C>>, l: Level) -> R<Obj<lean::Level>> {
        for &reference in self.tactic_history.level_references(&rt.elab().m, l) {
            if let Reference::Level(i) = reference
                && self.lmvars_seen.insert(i) {
                self.lmvars.push(i);
            }
        }
        self.level(rt, l)
    }

    /// A term of Lean code's trees, materialized: an engine term instantiated as the native trees' are, Lean's own
    /// terms rebuilt around the engine terms and variables they contain.
    fn lean_expr<C: Core>(&mut self, rt: &mut Rt<H<C>>, o: Ref<'_, lean::Expr>) -> R<Obj<lean::Expr>> {
        if o.is_scalar() {
            return Ok(o.to_owned());
        }
        if let Some((_, r)) = self.lean_exprs.get(&o.addr()) {
            return Ok(r.clone());
        }
        use lean::ExprView as V;
        use lean_rt::calls::*;
        let r = if o.is_external() {
            // A lazy value root: the store term of its value.
            let e = match super::lazy_value::term(&mut rt.host, o.erase()) {
                Some(e) => e,
                None => {
                    let (k, e) = handles::handle_id(o.erase())?;
                    if k != handles::K_EXPR {
                        return Err(lean_rt::interp::Trap(format!("an external object of kind {k} as a term")));
                    }
                    Expr(e)
                }
            };
            self.term(rt, e)?
        } else {
            match o.view(rt)? {
                V::Fvar(x) => {
                    let id = x.fvar_id(rt)?;
                    let x = self.lean_var_id(rt, id, false);
                    expr_fvar(rt, x)?
                }
                V::Mvar(x) => match { let id = x.mvar_id(rt)?; rt.host.hs.mvar_bindings().get(&NameKey::of(id)).copied() } {
                    Some(m) => {
                        let e = rt.elab().m.st().mvar(m);
                        self.term(rt, e)?
                    }
                    None => o.to_owned(),
                },
                V::Sort(x) => {
                    let u = x.u(rt)?;
                    let l = self.lean_level(rt, u)?;
                    expr_sort(rt, l)?
                }
                V::Const(x) => {
                    let (c, us) = (x.decl_name(rt)?, x.us(rt)?);
                    let us = us.iter().map(|u| self.lean_level(rt, u)).collect::<R<Vec<_>>>()?;
                    expr_const(rt, c.to_owned(), Obj::list_of(us.into_iter()))?
                }
                V::App(x) => {
                    let (f, a) = (x.fn_(rt)?, x.arg(rt)?);
                    let (f, a) = (self.lean_expr(rt, f)?, self.lean_expr(rt, a)?);
                    expr_app(rt, f, a)?
                }
                V::Lam(x) => {
                    let (y, t, b, bi) = (x.binder_name(rt)?, x.binder_type(rt)?, x.body(rt)?, x.binder_info(rt)?);
                    let (t, b) = (self.lean_expr(rt, t)?, self.lean_expr(rt, b)?);
                    expr_lam(rt, y.to_owned(), t, b, bi)?
                }
                V::ForallE(x) => {
                    let (y, t, b, bi) = (x.binder_name(rt)?, x.binder_type(rt)?, x.body(rt)?, x.binder_info(rt)?);
                    let (t, b) = (self.lean_expr(rt, t)?, self.lean_expr(rt, b)?);
                    expr_forall(rt, y.to_owned(), t, b, bi)?
                }
                V::LetE(x) => {
                    let (y, t, v, b, nondep) = (x.decl_name(rt)?, x.type_(rt)?, x.value(rt)?, x.body(rt)?, x.nondep(rt)?);
                    let (t, v, b) = (self.lean_expr(rt, t)?, self.lean_expr(rt, v)?, self.lean_expr(rt, b)?);
                    expr_let(rt, y.to_owned(), t, v, b, nondep)?
                }
                V::Mdata(x) => {
                    let (kv, y) = (x.data(rt)?, x.expr(rt)?);
                    let y = self.lean_expr(rt, y)?;
                    expr_mdata(rt, kv.to_owned(), y)?
                }
                V::Proj(x) => {
                    let (s, i, y) = (x.type_name(rt)?, x.idx(rt)?, x.struct_(rt)?);
                    let y = self.lean_expr(rt, y)?;
                    expr_proj(rt, s.to_owned(), i.to_owned(), y)?
                }
                V::Bvar(_) | V::Lit(_) => o.to_owned(),
            }
        };
        self.lean_exprs.insert(o.addr(), (o.to_owned(), r.clone()));
        Ok(r)
    }
}

/// Represent a rejected declaration's preliminary terms as Lean objects that outlive their metavariable context.
pub(super) fn preliminary_terms<C: Core>(rt: &mut Rt<H<C>>, ty: Expr, value: Option<Expr>) -> R<(env::State, Option<env::State>)> {
    let mut conv = Conv::new(std::array::from_fn(|_| Obj::<lean::Name>::anonymous_impl()), [0; 3], Obj::scalar(0), None, false, true);
    let ty = env::State(conv.expr(rt, ty)?.into_raw());
    let value = value.map(|e| conv.expr(rt, e).map(|e| env::State(e.into_raw()))).transpose()?;
    Ok((ty, value))
}

/// Lean code's term `o` as a frozen info tree holds it, through a conversion that is not live ([`Conv::lean_expr`]).
#[cfg(test)]
pub(super) fn frozen_term<C: Core>(rt: &mut Rt<H<C>>, o: Obj<lean::Expr>) -> R<Obj<lean::Expr>> {
    let mut conv = Conv::new(std::array::from_fn(|_| Obj::<lean::Name>::anonymous_impl()), [0; 3], Obj::scalar(0), None, false, true);
    conv.lean_expr(rt, o.borrow())
}

/// The native holes of Lean's info tree `t`, whose metavariable names are those under the name at address `prefix`
/// (`Conv::var`).
fn lean_holes(t: Ref<'_, lean_rt::views::InfoTree>, prefix: usize, base: u64, out: &mut Vec<u32>) {
    use lean_rt::views::{InfoTreeView, NameView, PersistentArrayNode, PersistentArrayNodeView};
    fn children(n: Ref<'_, PersistentArrayNode<lean_rt::views::InfoTree>>, prefix: usize, base: u64, out: &mut Vec<u32>) {
        match n.view() {
            PersistentArrayNodeView::Node(n) => for c in n.cs().iter() { children(c, prefix, base, out) },
            PersistentArrayNodeView::Leaf(l) => for t in l.vs().iter() { lean_holes(t, prefix, base, out) },
        }
    }
    match t.view() {
        InfoTreeView::Context(c) => lean_holes(c.t(), prefix, base, out),
        InfoTreeView::Node(n) => {
            let cs = n.children();
            children(cs.root(), prefix, base, out);
            for t in cs.tail().iter() {
                lean_holes(t, prefix, base, out);
            }
        }
        InfoTreeView::Hole(h) => {
            if let NameView::Num(n) = h.mvar_id().view()
                && n.pre().addr() == prefix
                && let Some(index) = n.i().to_machine::<u64>().and_then(|n| n.checked_sub(base)).and_then(|i| u32::try_from(i).ok())
            {
                out.push(index);
            }
        }
    }
}

/// The changed entries of two projections sorted by declaration index.
fn projection_delta<'a, T: PartialEq>(
    mut old: &'a [T], mut new: &'a [T], id: impl Fn(&T) -> u32,
) -> impl Iterator<Item = (Option<&'a T>, Option<&'a T>)> {
    use std::cmp::Ordering;
    std::iter::from_fn(move || loop {
        match (old.split_first(), new.split_first()) {
            (Some((a, xs)), Some((b, ys))) => match id(a).cmp(&id(b)) {
                Ordering::Less => { old = xs; return Some((Some(a), None)); }
                Ordering::Greater => { new = ys; return Some((None, Some(b))); }
                Ordering::Equal => {
                    (old, new) = (xs, ys);
                    if a != b { return Some((Some(a), Some(b))); }
                }
            },
            (Some((a, xs)), None) => { old = xs; return Some((Some(a), None)); }
            (None, Some((b, ys))) => { new = ys; return Some((None, Some(b))); }
            (None, None) => return None,
        }
    })
}

/// Install completed fields in a context whose readers have yet to receive it.
fn fill_context(target: Ref<'_, MetavarContext>, source: Ref<'_, MetavarContext>) {
    let (target, source) = (target.raw(), source.raw());
    // SAFETY: `target` is a context the conversion made empty and no reader has read, of `source`'s fields.
    unsafe {
        for k in 0..ctor_num_objs(source) {
            let (a, b) = (ctor_get(target, k), ctor_get(source, k));
            inc(b);
            ctor_set(target, k, b);
            dec(a);
        }
    }
}

/// The Lean tree of `t`.
fn tree<C: Core>(rt: &mut Rt<H<C>>, t: &Tree) -> R<Obj<lean::InfoTree>> {
    match t {
        Tree::Context(c, t) => {
            let outer = if matches!(c, Context::Command | Context::SavedCommand(_)) {
                with_conv(rt, |cv, _| Ok(cv.tactic_roots.take()))?
            } else { None };
            let c = with_conv(rt, |cv, rt| cv.context(rt, c))?;
            let t = tree(rt, t)?;
            if outer.is_some() {
                with_conv(rt, |cv, _| { cv.tactic_roots = outer; Ok(()) })?;
            }
            lean_rt::calls::info_context(rt, c, t)
        }
        Tree::Node(i, cs) => {
            let tactic = matches!(i, Info::Tactic { .. });
            let mut info = if tactic { None } else {
                Some(with_conv(rt, |cv, rt| cv.info(rt, i, TacticRoots::default()))?)
            };
            let outer = if tactic {
                with_conv(rt, |cv, _| Ok(cv.tactic_roots.replace(TacticRoots::default())))?
            } else { None };
            let mut v = Vec::with_capacity(cs.len());
            for c in cs {
                v.push(tree(rt, c)?);
            }
            if tactic {
                info = Some(with_conv(rt, |cv, rt| {
                    let roots = std::mem::replace(&mut cv.tactic_roots, outer).expect("a tactic's child roots");
                    cv.info(rt, i, roots)
                })?);
            }
            let children = Obj::array_of(v.into_iter());
            lean_rt::calls::info_node(rt, info.expect("converted info node"), children.borrow())
        }
        Tree::Hole(m) => {
            let m = with_conv(rt, |cv, rt| {
                cv.holes.push(*m);
                Ok(cv.mvar(rt, *m))
            })?;
            lean_rt::calls::info_hole(rt, m)
        }
        Tree::Lean(t) => {
            let t = t.0.clone();
            if rt.host.info_conv.as_ref().is_some_and(|c| c.live) {
                return Ok(t);
            }
            let frozen = lean_rt::calls::freeze_info_tree(rt, t)?;
            with_conv(rt, |cv, _| {
                lean_holes(frozen.borrow(), cv.mvar_prefix.borrow().addr(), cv.var_bases[1], &mut cv.holes);
                Ok(())
            })?;
            Ok(frozen)
        }
        Tree::Frozen(t) => Ok(t.0.clone()),
    }
}

/// The command context's scoped values, kept until its native info tree is converted.
pub(super) fn snapshot_command_context<C: Core>(rt: &mut Rt<H<C>>) -> R<LeanContext> {
    let module = rt.elab().module;
    let environment = env::environment(rt, module)?;
    let options = super::options::caller(rt)?;
    let namespace = rt.elab().scope.ns;
    let namespace = syntax::lean_name_owned(&mut rt.host, namespace);
    let opens = super::open_decls(&mut rt.host);
    Ok(LeanContext { env: environment.into_obj(), options, namespace, opens })
}

/// The trees `ts` of the current declaration as Lean's, their holes, also those of the trees Lean code recorded,
/// filled in by the trees `holes` assigns. Lean's trees are the objects its elaborator made; making them anew is the
/// boundary's work, which counts no heartbeats, the engine's terms it makes neither.
pub(super) fn convert<C: Core>(rt: &mut Rt<H<C>>, ts: &[Tree], holes: &InfoAssignment) -> R<Vec<LeanTree>> {
    let beats = rt.elab().m.heartbeats();
    let empty = lean_rt::calls::info_empty_mctx(rt, Obj::scalar(0))?;
    let mctx = empty.borrow().copy_ctor();
    drop(empty);
    let r = convert_with(rt, ts, holes, mctx, false);
    rt.elab().m.heartbeats();
    lean_rt::obj::set_heartbeats(beats);
    r
}

fn convert_with<C: Core>(rt: &mut Rt<H<C>>, ts: &[Tree], holes: &InfoAssignment, mctx: Obj<MetavarContext>, live: bool) -> R<Vec<LeanTree>> {
    rt.host.info_epoch += 1;
    let epoch = rt.host.info_epoch;
    let module = rt.elab().module;
    let env = env::environment(rt, module)?.into_obj();
    // The variables' names are Lean's `_uniq.n`, each kind of each conversion numbered in a range of 2^32 of its own,
    // above the ranges of Lean code's runs (`frame::RUN_NAMES`); Lean code's name generator in the trees' contexts
    // takes a prefix of its own.
    let uniq = Obj::<lean::Name>::of_str("_uniq");
    let base = |kind: u64| (1u64 << 62) | (kind << 60) | ((epoch as u64 & ((1 << 28) - 1)) << 32);
    let ngen = lean_rt::name::mk_num(Obj::<lean::Name>::of_str("_leap_info_uniq"), epoch as u64);
    let mut conv = Box::new(Conv::new([uniq.clone(), uniq.clone(), uniq, ngen], [base(0), base(1), base(2)], env, Some(mctx), live, false));
    // A live conversion continues the declaration's last tactic context and projection history: it names the
    // variables by their handles, so each context shares the unchanged entries of the one before, as Lean's tactic
    // infos share its one context, and the terms' and local contexts' references stay those of the declaration's
    // terms and contexts (the history reindexes the assignment trail when it changed).
    if live {
        conv.last_projection = rt.host.info_projection.take();
        conv.tactic_history = std::mem::take(&mut rt.host.info_history);
    }
    let outer = rt.host.info_conv.replace(conv);
    let r = convert_all(rt, ts, holes).and_then(|ts| {
        with_conv(rt, |c, rt| {
            c.finish_tactics(rt)?;
            if live {
                rt.host.info_projection = c.last_projection.take();
                rt.host.info_history = std::mem::take(&mut c.tactic_history);
            }
            if !live { c.declare(rt)?; }
            Ok(ts)
        })
    });
    rt.host.info_conv = outer;
    r
}

fn convert_all<C: Core>(rt: &mut Rt<H<C>>, ts: &[Tree], holes: &InfoAssignment) -> R<Vec<LeanTree>> {
    let mut out = Vec::with_capacity(ts.len());
    for t in ts {
        out.push(tree(rt, t)?);
    }
    // The holes the trees reach, also through the trees filling them: `InfoTree.substitute` looks up no others.
    let (mut ids, mut vals) = (Vec::new(), Vec::new());
    let mut filled = rustc_hash::FxHashSet::default();
    while let Some(m) = with_conv(rt, |c, _| Ok(c.holes.pop()))? {
        let Some(t) = holes.get(&m) else { continue };
        if !filled.insert(m) { continue; }
        ids.push(with_conv(rt, |c, _| Ok(Conv::var(&c.mvar_prefix, c.var_bases[1], m)))?);
        vals.push(tree(rt, t)?);
    }
    if !ids.is_empty() {
        let ts = Obj::array_of(out.into_iter());
        let ids = Obj::array_of(ids.into_iter());
        let vals = Obj::array_of(vals.into_iter());
        let a = lean_rt::calls::substitute_info_trees(rt, ts, ids.borrow(), vals.borrow())?;
        out = a.borrow().iter().map(|t| t.to_owned()).collect();
    }
    Ok(out.into_iter().map(LeanTree).collect())
}

/// Hand the trees the native elaborator recorded for a command Lean code had it elaborate to the command state
/// `s_ref` (`Command.State` in a reference) of that Lean code.
pub(super) fn push_command_trees<C: Core>(rt: &mut Rt<H<C>>, s_ref: O, ts: &[Tree], holes: &InfoAssignment) -> R<()> {
    let ts = tree_array(&convert(rt, ts, holes)?);
    super::boundary::lent_cell::<lean_rt::views::CommandState>(s_ref).take_with(rt, |rt, st| Ok((lean_rt::calls::push_command_info_trees(rt, st, ts.borrow())?, ())))
}

/// The trees of a Lean `Array InfoTree` (borrowed).
pub(super) fn lean_trees(a: Ref<'_, lean_rt::view::Array<lean_rt::views::InfoTree>>) -> Vec<LeanTree> {
    a.iter().map(|t| LeanTree(t.to_owned())).collect()
}

fn freeze_expr_in<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>) -> R<Obj<lean::Expr>> {
    if rt.host.info_conv.is_none() {
        return Ok(e.to_owned());
    }
    with_conv(rt, |c, rt| c.lean_expr(rt, e))
}

fn freeze_var_in<const MVAR: bool, C: Core>(rt: &mut Rt<H<C>>, x: Ref<'_, lean::Name>) -> R<Obj<lean::Name>> {
    if rt.host.info_conv.is_none() {
        return Ok(x.to_owned());
    }
    with_conv(rt, |c, rt| Ok(c.lean_var_id(rt, x, MVAR)))
}

/// The context a frozen tree's `m` stands for: a context a conversion made, itself; any other (Lean code's own, or one
/// Lean code made from a frozen context, which can declare and assign more since), the conversion's.
fn frozen_mctx_in<C: Core>(rt: &mut Rt<H<C>>, m: Ref<'_, MetavarContext>) -> R<Obj<MetavarContext>> {
    let Some(c) = rt.host.info_conv.as_ref() else {
        return Ok(m.to_owned());
    };
    match rt.host.frozen_mctxs.owned.get(&m.addr()) {
        Some((_, ContextStorage::Frozen)) => Ok(m.to_owned()),
        Some((_, ContextStorage::Tactic(projection))) => {
            if let Some((_, frozen)) = c.lean_mctxs.get(&m.addr()) {
                return Ok(frozen.clone());
            }
            let projection = projection.clone();
            with_conv(rt, |cv, rt| {
                let frozen = cv.projected_context(rt, projection)?;
                cv.lean_mctxs.insert(m.addr(), (m.to_owned(), frozen.clone()));
                rt.host.frozen_mctxs.insert(frozen.borrow(), ContextStorage::Frozen);
                Ok(frozen)
            })
        }
        None => Ok(c.trees_mctx()),
    }
}

fn freeze_lctx_in<C: Core>(rt: &mut Rt<H<C>>, l: Ref<'_, lean::LocalContext>) -> R<Obj<lean::LocalContext>> {
    let Some(c) = &rt.host.info_conv else {
        return Ok(l.to_owned());
    };
    if let Some((_, r)) = c.lean_lctxs.get(&l.addr()) {
        return Ok(r.clone());
    }
    let r = lean_rt::calls::freeze_lctx_core(rt, l)?;
    with_conv(rt, |c, _| {
        c.lean_lctxs.insert(l.addr(), (l.to_owned(), r.clone()));
        Ok(())
    })?;
    Ok(r)
}

lean_rt::prim! {
    /// `Leap.freezeExpr (e : @&)`.
    fn freeze_expr[C: Core](rt: H<C>) for lean_rt::overrides::LeapFreezeExpr => (e) -> Obj<lean::Expr> {
        freeze_expr_in(rt, e)
    }
}

lean_rt::prim! {
    /// `Leap.instantiateInContext (mctx : @&) (e : @&)`: `e` read in Lean's metavariable context `mctx`, which need
    /// not be a context the engine synchronized (a tree's context, once its declaration's frames ended).
    fn instantiate_in_context[C: Core](rt: H<C>) for lean_rt::overrides::LeapInstantiateInContext => (mctx, e) -> Obj<lean::Expr> {
        if rt.host.frozen_mctxs.is_frozen(mctx) { super::terms::instantiate_frozen_mvars(rt, mctx, e) }
        else { super::terms::instantiate_mvars_in(rt, mctx, e) }
    }
}

lean_rt::prim! {
    /// `Leap.freezeFVarId (x : @&)` and `Leap.freezeMVarId (m : @&)`.
    fn freeze_fvar[C: Core](rt: H<C>) for lean_rt::overrides::LeapFreezeFVarId => (x) -> Obj<lean::Name> {
        freeze_var_in::<false, C>(rt, x)
    }
}

lean_rt::prim! {
    /// `Leap.freezeMVarId (m : @&)`.
    fn freeze_mvar[C: Core](rt: H<C>) for lean_rt::overrides::LeapFreezeMVarId => (x) -> Obj<lean::Name> {
        freeze_var_in::<true, C>(rt, x)
    }
}

lean_rt::prim! {
    /// `Leap.frozenMCtx (m : @&)`.
    fn frozen_mctx[C: Core](rt: H<C>) for lean_rt::overrides::LeapFrozenMCtx => (m) -> Obj<MetavarContext> {
        frozen_mctx_in(rt, m)
    }
}

lean_rt::prim! {
    /// `Leap.freezeObject (α) (a : @&)`.
    fn freeze_object[C: Core](rt: H<C>, _t: Erased, a: Ref) -> Obj {
        if rt.host.info_conv.is_none() {
            return Ok(a.to_owned());
        }
        env::retain_value(rt, a)
    }
}

lean_rt::prim! {
    /// `Leap.freezeLCtx (lctx : @&)`.
    fn freeze_lctx[C: Core](rt: H<C>) for lean_rt::overrides::LeapFreezeLCtx => (lctx) -> Obj<lean::LocalContext> {
        freeze_lctx_in(rt, lctx)
    }
}

/// Whether `k` is a synthetic `_leap_fvar.<i>` key carrying an unreachable local-bearing
/// assignment in `eAssignment` for the unused-variables linter (without a `decls` entry).
pub(super) fn is_fvar_only_mvar(k: Ref<'_, lean_rt::views::Name>) -> bool {
    use lean_rt::views::NameView;
    let NameView::Num(n) = k.view() else { return false };
    let NameView::Str(p) = n.pre().view() else { return false };
    matches!(p.pre().view(), NameView::Anonymous) && p.str().as_str() == "_leap_fvar"
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(freeze_expr::<C>());
    rt.over_sig(instantiate_in_context::<C>());
    rt.over_sig(freeze_fvar::<C>());
    rt.over_sig(freeze_mvar::<C>());
    rt.over_sig(frozen_mctx::<C>());
    rt.over_sig(freeze_lctx::<C>());
    rt.over_typed("Leap.freezeObject", freeze_object::<C>());
}

/// Hand the trees the native elaborator recorded for Lean code that had it elaborate in the current declaration to
/// that code's `Core.State` (in the reference `s_ref`), whose metavariable context is `mctx` (borrowed): the trees
/// Lean's own elaborator would have recorded there (`withInfoContext'` in the caller), live, and the holes `filled` the
/// native elaborator filled meanwhile in that state's assignment (`assignInfoHoleId`).
pub(super) fn push_core_trees<C: Core>(rt: &mut Rt<H<C>>, s_ref: Ref<'_, lean_rt::view::StRef<lean_rt::views::CoreState>>, mctx: Obj<MetavarContext>,
    ts: &[Tree], filled: &[(u32, std::rc::Rc<Tree>)],
) -> R<()> {
    if ts.is_empty() && filled.is_empty() {
        return Ok(());
    }
    let enabled = s_ref.with_value(rt, |core| core.info_state().enabled());
    if !enabled {
        return Ok(());
    }
    let all: Vec<Tree> = ts.iter().cloned().chain(filled.iter().map(|(_, t)| (**t).clone())).collect();
    let converted = convert_with(rt, &all, &InfoAssignment::default(), mctx, true)?;
    let (trees, vals) = converted.split_at(ts.len());
    let ids: Vec<_> = filled.iter().map(|&(m, _)| handles::mvar_name(&mut rt.host, m)).collect();
    let (trees, ids, vals) = (tree_array(trees), Obj::array_of(ids.into_iter()), tree_array(vals));
    s_ref.take_with(rt, |rt, st| {
        Ok((lean_rt::calls::push_core_info_trees(rt, st, trees.borrow(), ids.borrow(), vals.borrow())?, ()))
    })
}

/// The trees in the info state of the command state `s_ref` (`Command.State` in a reference) of Lean code, which can
/// hold the trees the native elaborator gave it live, frozen (`Leap.freezeInfoTree`) before a command the code has
/// the native elaborator elaborate ends the declaration their terms are of.
pub(super) fn freeze_command_trees<C: Core>(rt: &mut Rt<H<C>>, s_ref: O) -> R<()> {
    let cell = super::boundary::lent_cell::<lean_rt::views::CommandState>(s_ref);
    let trees = cell.with_value(rt, |st| st.to_owned());
    let a = lean_rt::calls::command_info_trees(rt, trees.borrow())?;
    drop(trees);
    let ts: Vec<Tree> = a.borrow().iter().map(|t| Tree::Lean(LeanTree(t.to_owned()))).collect();
    if ts.is_empty() {
        return Ok(());
    }
    let frozen = tree_array(&convert(rt, &ts, &InfoAssignment::default())?);
    super::boundary::lent_cell::<lean_rt::views::CommandState>(s_ref).take_with(rt, |rt, st| Ok((lean_rt::calls::set_command_info_trees(rt, st, frozen.borrow())?, ())))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn info_nodes_release_their_temporary_children() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut meta = super::super::Meta::<crate::meta::Meta>::load().expect("meta image");
            let mvar = super::super::syntax::lean_name_owned(&mut meta.rt.host, crate::name::Name::ANON);
            let child = Obj::<lean::InfoTree>::hole(mvar);
            let children = Obj::array_of(std::iter::once(child.clone()));
            let node = lean_rt::calls::info_node(&mut meta.rt, Obj::scalar(0), children.borrow()).unwrap();
            drop(children);
            assert!(!child.is_exclusive());
            drop(node);
            assert!(child.is_exclusive());
        }).unwrap().join().unwrap();
    }
}
