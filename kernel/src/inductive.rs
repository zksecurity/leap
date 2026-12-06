use crate::{
    check::{Checker, Result},
    env::*,
    error::Error,
    ingest::exactly,
    json::Value,
    parse::*,
    term::*,
};
use rustc_hash::{FxHashMap, FxHashSet};
#[path = "inductive/dependencies.rs"]
mod dependencies;
#[derive(Clone)]
struct Ind {
    d: Decl,
    params: usize,
    indices: usize,
    ctors: Vec<Name>,
    nested: usize,
    recursive: bool,
    reflexive: bool,
    all: Vec<Name>,
}
#[derive(Clone)]
struct Ctor {
    d: Decl,
    induct: Name,
    index: usize,
    params: usize,
    fields: usize,
}
struct Rec {
    d: Decl,
    all: Vec<Name>,
}
/// Type `e` of a container member copied for a nested occurrence at levels `ls`, its universe parameters `ps` replaced
/// as stock Lean's `instantiate` replaces them: every sort and constant level argument of `e` is visited, a level
/// subtree with no replaced parameter stays as it is, and every ancestor of a replaced parameter is rebuilt with stock's
/// level constructors ([`LevelCopy::level`]), even where the rebuilt level equals the original. An occurrence whose
/// levels do not match the parameters in number is refused.
fn copy_levels(t: &mut Terms, e: Expr, ps: &[Name], ls: &[Level]) -> Result<Expr> {
    fn go(t: &mut Terms, e: Expr, copy: &mut LevelCopy<'_>, cache: &mut FxHashMap<Expr, Expr>) -> Expr {
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let n = match t.nodes[e as usize].clone() {
            Node::Sort(l) => Node::Sort(copy.level(t, l).0),
            Node::Const(c, us) => {
                let mut out = Vec::with_capacity(us.as_slice().len());
                for &l in us.as_slice() {
                    out.push(copy.level(t, l).0);
                }
                Node::Const(c, crate::expr_ast::UniverseArgs::new(out))
            }
            Node::App(a, b) => Node::App(go(t, a, copy, cache), go(t, b, copy, cache)),
            Node::Pi(a, b) => Node::Pi(go(t, a, copy, cache), go(t, b, copy, cache)),
            Node::Lam(a, b) => Node::Lam(go(t, a, copy, cache), go(t, b, copy, cache)),
            Node::Let(a, b, c) => Node::Let(go(t, a, copy, cache), go(t, b, copy, cache), go(t, c, copy, cache)),
            Node::Proj(n, i, a) => Node::Proj(n, i, go(t, a, copy, cache)),
            n => n,
        };
        let r = if crate::verified_node_eq::same(&t.nodes[e as usize], &n) { e } else { t.node(n) };
        cache.insert(e, r);
        r
    }
    if ps.len() != ls.len() {
        return Err("nested occurrence's universe levels do not match its container's parameters".into());
    }
    // Without parameters no level has a replaced parameter, so every level, and `e`, stays as it is.
    if ps.is_empty() {
        return Ok(e);
    }
    let mut copy = LevelCopy::new(ps, ls);
    Ok(go(t, e, &mut copy, &mut FxHashMap::default()))
}
/// The level instantiation of one nested copy ([`copy_levels`]): universe parameters `ps` replaced by `ls`, with the
/// result of each level and stock's `is_not_zero` of each level remembered, as a level shares its subtrees.
struct LevelCopy<'a> {
    ps: &'a [Name],
    ls: &'a [Level],
    copied: FxHashMap<Level, (Level, bool)>,
    not_zero: FxHashMap<Level, bool>,
}
impl<'a> LevelCopy<'a> {
    fn new(ps: &'a [Name], ls: &'a [Level]) -> Self {
        LevelCopy { ps, ls, copied: FxHashMap::default(), not_zero: FxHashMap::default() }
    }
    /// Level `l` with the parameters replaced, and whether it contains a replaced parameter: a parameter of `ps` is
    /// replaced even by itself; a subtree without one is `l` itself; every node above one is rebuilt from its
    /// children's results with `succ`, [`LevelCopy::mk_max`] and [`LevelCopy::mk_imax`].
    fn level(&mut self, t: &mut Terms, l: Level) -> (Level, bool) {
        if let Some(&r) = self.copied.get(&l) {
            return r;
        }
        let r = match t.u.levels[l as usize] {
            Univ::Zero => (l, false),
            Univ::Param(p) => match self.ps.iter().position(|&q| q == p) {
                Some(i) => (self.ls[i], true),
                None => (l, false),
            },
            Univ::Succ(a) => {
                let (a, replaced) = self.level(t, a);
                if replaced { (t.level(Univ::Succ(a)), true) } else { (l, false) }
            }
            Univ::Max(a, b) => {
                let (a, ra) = self.level(t, a);
                let (b, rb) = self.level(t, b);
                if ra || rb { (self.mk_max(t, a, b), true) } else { (l, false) }
            }
            Univ::IMax(a, b) => {
                let (a, ra) = self.level(t, a);
                let (b, rb) = self.level(t, b);
                if ra || rb { (self.mk_imax(t, a, b), true) } else { (l, false) }
            }
        };
        self.copied.insert(l, r);
        r
    }
    /// Stock's `is_not_zero`: a successor, a maximum with a non-zero operand, or an `imax` with a non-zero right operand.
    fn is_not_zero(&mut self, t: &Terms, l: Level) -> bool {
        if let Some(&r) = self.not_zero.get(&l) {
            return r;
        }
        let r = match t.u.levels[l as usize] {
            Univ::Succ(_) => true,
            Univ::Max(a, b) => self.is_not_zero(t, a) || self.is_not_zero(t, b),
            Univ::IMax(_, b) => self.is_not_zero(t, b),
            Univ::Zero | Univ::Param(_) => false,
        };
        self.not_zero.insert(l, r);
        r
    }
    /// Stock Lean's `mk_max` (`level.cpp`): two numerals give the larger; equal levels the one; a zero operand the
    /// other; a maximum that has the other operand as an operand itself; two offsets of one base the larger; else
    /// `max l1 l2`.
    fn mk_max(&mut self, t: &mut Terms, l1: Level, l2: Level) -> Level {
        let (b1, k1) = offset(t, l1);
        let (b2, k2) = offset(t, l2);
        if is_zero(t, b1) && is_zero(t, b2) {
            return if k1 >= k2 { l1 } else { l2 };
        }
        if l1 == l2 {
            return l1;
        }
        if is_zero(t, l1) {
            return l2;
        }
        if is_zero(t, l2) {
            return l1;
        }
        if let Univ::Max(x, y) = t.u.levels[l2 as usize]
            && (x == l1 || y == l1)
        {
            return l2;
        }
        if let Univ::Max(x, y) = t.u.levels[l1 as usize]
            && (x == l2 || y == l2)
        {
            return l1;
        }
        if b1 == b2 {
            return if k1 > k2 { l1 } else { l2 };
        }
        t.level(Univ::Max(l1, l2))
    }
    /// Stock Lean's `mk_imax` (`level.cpp`): `mk_max` when `l2` is not zero; `l2` when it is zero or `l1` is zero or
    /// one; `l1` when the two are equal; else `imax l1 l2`.
    fn mk_imax(&mut self, t: &mut Terms, l1: Level, l2: Level) -> Level {
        if self.is_not_zero(t, l2) {
            return self.mk_max(t, l1, l2);
        }
        if is_zero(t, l2) {
            return l2;
        }
        let (b1, k1) = offset(t, l1);
        if is_zero(t, b1) && k1 <= 1 {
            return l2;
        }
        if l1 == l2 {
            return l1;
        }
        t.level(Univ::IMax(l1, l2))
    }
}
/// `l` as stock's `to_offset`: its base below its outer successors, and their number.
fn offset(t: &Terms, mut l: Level) -> (Level, u32) {
    let mut k = 0;
    while let Univ::Succ(a) = t.u.levels[l as usize] {
        l = a;
        k += 1;
    }
    (l, k)
}
fn is_zero(t: &Terms, l: Level) -> bool {
    matches!(t.u.levels[l as usize], Univ::Zero)
}
/// Literal expansions mention global constants even when their syntax is a leaf: whether the name one of `literals`
/// spells is one of `names`, whatever a context resolves the spelling to.
fn literal_has_occ(env: &Environment, literals: &[&str], names: &[Name]) -> bool {
    for text in literals {
        if let Some(n) = env.name_map().get(*text) {
            if names.contains(n) {
                return true;
            }
        }
    }
    false
}
/// Whether one of `exprs` mentions one of `names` ([`has_occ`]).
fn has_occ_any(t: &Terms, env: &Environment, exprs: &[Expr], names: &[Name]) -> bool {
    for &e in exprs {
        if has_occ(t, env, e, names) {
            return true;
        }
    }
    false
}

fn has_occ(t: &Terms, env: &Environment, e: Expr, names: &[Name]) -> bool {
    let mut todo = vec![e];
    let mut seen = FxHashSet::default();
    while let Some(e) = todo.pop() {
        if !seen.insert(e) {
            continue;
        }
        match t.nodes[e as usize] {
            Node::Const(n, _) | Node::Proj(n, _, _) if names.contains(&n) => return true,
            Node::Nat(_) if literal_has_occ(env, &NAT_LITERAL_NAMES, names) => return true,
            Node::Str(_) if literal_has_occ(env, &STRING_LITERAL_NAMES, names) => return true,
            Node::App(a, b) | Node::Pi(a, b) | Node::Lam(a, b) => {
                todo.push(a);
                todo.push(b);
            }
            Node::Let(a, b, c) => {
                todo.push(a);
                todo.push(b);
                todo.push(c);
            }
            Node::Proj(_, _, a) => todo.push(a),
            _ => {}
        }
    }
    false
}
/// Whether the sorts and constants of `e` mention only universe parameters `ps`.
pub(crate) fn params_within(t: &Terms, e: Expr, ps: &[Name]) -> bool {
    let mut todo = vec![e];
    let mut seen = FxHashSet::default();
    while let Some(e) = todo.pop() {
        if !t.meta[e as usize].polymorphic || !seen.insert(e) {
            continue;
        }
        match &t.nodes[e as usize] {
            Node::Sort(l) => {
                if !t.u.level_allowed(*l, ps) {
                    return false;
                }
            }
            Node::Const(_, us) => {
                if us.as_slice().iter().any(|&l| !t.u.level_allowed(l, ps)) {
                    return false;
                }
            }
            Node::App(a, b) | Node::Pi(a, b) | Node::Lam(a, b) => {
                todo.push(*a);
                todo.push(*b);
            }
            Node::Let(a, b, c) => {
                todo.push(*a);
                todo.push(*b);
                todo.push(*c);
            }
            Node::Proj(_, _, a) => todo.push(*a),
            _ => {}
        }
    }
    true
}
/// Whether `a` and `b` are the same term, whatever their sharing. `seen`
/// holds pairs already found the same.
fn same_term(t: &Terms, a: Expr, b: Expr, seen: &mut FxHashSet<(Expr, Expr)>) -> bool {
    if a == b || seen.contains(&(a, b)) {
        return true;
    }
    let same = match (&t.nodes[a as usize], &t.nodes[b as usize]) {
        (Node::App(x, y), Node::App(u, v))
        | (Node::Lam(x, y), Node::Lam(u, v))
        | (Node::Pi(x, y), Node::Pi(u, v)) => {
            let (x, y, u, v) = (*x, *y, *u, *v);
            same_term(t, x, u, seen) && same_term(t, y, v, seen)
        }
        (Node::Let(x, y, z), Node::Let(u, v, w)) => {
            let (x, y, z, u, v, w) = (*x, *y, *z, *u, *v, *w);
            same_term(t, x, u, seen) && same_term(t, y, v, seen) && same_term(t, z, w, seen)
        }
        (Node::Proj(n, i, x), Node::Proj(m, j, y)) => {
            let (x, y) = (*x, *y);
            n == m && i == j && same_term(t, x, y, seen)
        }
        (l, r) => l == r,
    };
    if same {
        seen.insert((a, b));
    }
    same
}
/// Check that the inductives `names` occur in `e`, under `depth` binders,
/// only applied to their parameters as bound variables. `seen` holds the
/// subterms and depths already checked.
fn uniform(
    t: &Terms,
    env: &Environment,
    e: Expr,
    names: &[Name],
    levels: &[Level],
    np: usize,
    depth: u32,
    seen: &mut FxHashSet<(Expr, u32)>,
) -> Result<()> {
    if !seen.insert((e, depth)) {
        return Ok(());
    }
    let (f, args) = t.spine(e);
    if let Node::Const(n, us) = &t.nodes[f as usize]
        && names.contains(n)
        && args.len() <= np
    {
        if args.len() != np || us.as_ref() != levels || depth < np as u32 {
            return Err(format!("invalid occurrence of datatype '{}' being declared: it must be applied to the parameters and universe levels of the mutual declaration", env.names()[*n as usize]).into());
        }
        for (i, &a) in args.iter().enumerate() {
            if t.nodes[a as usize] != Node::Bound(depth - 1 - i as u32) {
                return Err(format!("invalid occurrence of datatype '{}' being declared: it must be applied to the parameters and universe levels of the mutual declaration", env.names()[*n as usize]).into());
            }
        }
        return Ok(());
    }
    match t.nodes[e as usize] {
        Node::Nat(_) if literal_has_occ(env, &NAT_LITERAL_NAMES, names) => {
            return Err("inductive occurrence in literal expansion".into());
        }
        Node::Str(_) if literal_has_occ(env, &STRING_LITERAL_NAMES, names) => {
            return Err("inductive occurrence in literal expansion".into());
        }
        Node::Proj(n, _, _) if names.contains(&n) => {
            return Err("inductive occurrence in projection owner".into());
        }
        Node::Pi(a, b) | Node::Lam(a, b) => {
            uniform(t, env, a, names, levels, np, depth, seen)?;
            uniform(t, env, b, names, levels, np, depth + 1, seen)?;
        }
        Node::App(a, b) => {
            uniform(t, env, a, names, levels, np, depth, seen)?;
            uniform(t, env, b, names, levels, np, depth, seen)?;
        }
        Node::Let(a, b, c) => {
            uniform(t, env, a, names, levels, np, depth, seen)?;
            uniform(t, env, b, names, levels, np, depth, seen)?;
            uniform(t, env, c, names, levels, np, depth + 1, seen)?;
        }
        Node::Proj(_, _, a) => uniform(t, env, a, names, levels, np, depth, seen)?,
        _ => {}
    }
    Ok(())
}
fn ind_app(
    ck: &mut Checker<'_>,
    e: Expr,
    inds: &[Ind],
    params: &[Expr],
    levels: &[Level],
) -> Option<(usize, Vec<Expr>)> {
    let (f, args) = ck.en.t.spine(e);
    let Node::Const(n, us) = &ck.en.t.nodes[f as usize] else {
        return None;
    };
    let i = inds.iter().position(|i| i.d.name == *n)?;
    if us.as_ref() != levels
        || args.len() != params.len() + inds[i].indices
        || args[..params.len()] != *params
    {
        return None;
    }
    let names = inds.iter().map(|i| i.d.name).collect::<Vec<_>>();
    if args[params.len()..]
        .iter()
        .any(|&e| has_occ(&ck.en.t, ck.en.env, e, &names))
    {
        return None;
    }
    Some((i, args[params.len()..].to_vec()))
}
/// Check that field type `e` mentions the block's types only strictly
/// positively, and none of the `earlier` recursive fields. A recursive field
/// gives the block application its Π telescope ends in, and the locals of that
/// telescope after the locals `xs` already opened. A field that is not clean
/// has its head exposed by source β, ζ and δ steps alone (`expose_head`) and is
/// tested again before every step, so no reduct read back from evaluation
/// decides positivity. A head that only an earlier recursor, a projection or a
/// quotient eliminator would expose is declined as unsupported.
fn positive(
    ck: &mut Checker<'_>,
    mut e: Expr,
    inds: &[Ind],
    params: &[Expr],
    levels: &[Level],
    earlier: &[Expr],
    mut xs: Vec<Expr>,
    argument: (Name, usize),
) -> Result<Option<(Expr, Vec<Expr>)>> {
    let names = inds.iter().map(|i| i.d.name).collect::<Vec<_>>();
    loop {
        let occurs = has_occ(&ck.en.t, ck.en.env, e, &names);
        if !occurs && independent(&ck.en.t, e, earlier).is_ok() {
            return Ok(None);
        }
        if let Some(contractum) = expose_head(ck, e) {
            ck.en.budget.beat()?;
            e = contractum;
            continue;
        }
        if let Node::Pi(a, b) = ck.en.t.nodes[e as usize] {
            if has_occ(&ck.en.t, ck.en.env, a, &names) {
                return Err(format!("arg #{} of '{}' has a non positive occurrence of the datatypes being declared",
                    argument.1 + 1, ck.en.env.names()[argument.0 as usize]).into());
            }
            independent(&ck.en.t, a, earlier)?;
            let a = unannotated(ck, a);
            let x = ck.checked_local(a, Some(e))?;
            xs.push(x);
            e = ck.en.t.subst(b, x);
            continue;
        }
        if ind_app(ck, e, inds, params, levels).is_some() {
            independent(&ck.en.t, e, earlier)?;
            return Ok(Some((e, xs)));
        }
        if computed_head(ck, e) {
            return Err(Error::Unsupported(format!(
                "arg #{} of '{}' needs a recursor, projection or quotient step to expose its head",
                argument.1 + 1, ck.en.env.names()[argument.0 as usize]).as_str().into()));
        }
        if !occurs {
            independent(&ck.en.t, e, earlier)?;
        }
        return Err(format!("arg #{} of '{}' contains a non valid occurrence of the datatypes being declared",
            argument.1 + 1, ck.en.env.names()[argument.0 as usize]).into());
    }
}
/// One source contraction at the head of `e`, its trailing arguments
/// reapplied: β of a head λ with its first argument, ζ of a head `let` with
/// its value, or δ of a head constant naming a safe definition with a body, at
/// the supplied levels. Nothing under a binder or inside an argument is
/// contracted. `None` for any other head.
fn expose_head(ck: &mut Checker<'_>, e: Expr) -> Option<Expr> {
    let t = &mut ck.en.t;
    let (f, args) = t.spine(e);
    let (head, rest) = match t.nodes[f as usize].clone() {
        Node::Lam(_, body) => {
            let (&arg, rest) = args.split_first()?;
            (t.subst(body, arg), rest)
        }
        Node::Let(_, value, body) => (t.subst(body, value), &args[..]),
        Node::Const(n, us) => {
            let d = ck.en.env.decls().get(&n)?;
            let Kind::Definition { value, .. } = d.kind else {
                return None;
            };
            if d.unsafe_ || d.partial || d.params.len() != us.len() {
                return None;
            }
            let us = us.to_vec();
            (t.instantiate_levels(value, &d.params, &us), &args[..])
        }
        _ => return None,
    };
    Some(t.apps(head, rest))
}
/// Whether the head of `e` is an earlier recursor, a projection or a quotient
/// eliminator, which a field's head exposure does not compute.
fn computed_head(ck: &Checker<'_>, e: Expr) -> bool {
    let t = &ck.en.t;
    let (f, _) = t.spine(e);
    match &t.nodes[f as usize] {
        Node::Proj(..) => true,
        Node::Const(n, _) => ck.en.env.decls().get(n).is_some_and(|d| match &d.kind {
            Kind::Recursor { .. } => true,
            Kind::Quot(k) => matches!(k.as_str(), "lift" | "ind"),
            _ => false,
        }),
        _ => false,
    }
}
/// Classify an unsafe constructor field by the result of its reduced telescope.
fn recursive_argument(
    ck: &mut Checker<'_>,
    mut e: Expr,
    inds: &[Ind],
    params: &[Expr],
    levels: &[Level],
) -> Result<Option<(Expr, Vec<Expr>)>> {
    let mut xs = Vec::new();
    loop {
        e = ck.whnf(e)?;
        let Node::Pi(a, b) = ck.en.t.nodes[e as usize] else {
            return Ok(ind_app(ck, e, inds, params, levels).map(|_| (e, xs)));
        };
        let a = unannotated(ck, a);
        let x = ck.checked_local(a, Some(e))?;
        xs.push(x);
        e = ck.en.t.subst(b, x);
    }
}
/// The type annotation gadgets that have Lean's canonical definitions:
/// `outParam` and `semiOutParam` are `fun (α : Sort u) => α`, `optParam` and
/// `autoParam` are `fun (α : Sort u) _ => α`.
#[derive(Clone, Copy)]
pub(crate) struct Gadgets {
    unary: [Option<Name>; 2],
    binary: [Option<Name>; 2],
}
impl Gadgets {
    fn find(t: &Terms, env: &Environment, context: &crate::synthetic::Context) -> Self {
        let canonical = |name: &str, binary: bool| {
            let n = crate::synthetic::resolve(env, context, name)?;
            let d = env.decls().get(&n)?;
            let Kind::Definition { value, .. } = d.kind else {
                return None;
            };
            if d.unsafe_ || d.partial || d.params.len() != 1 {
                return None;
            }
            let Node::Lam(sort, mut body) = t.nodes[value as usize] else {
                return None;
            };
            let Node::Sort(l) = t.nodes[sort as usize] else {
                return None;
            };
            if !matches!(t.u.levels[l as usize], Univ::Param(p) if p == d.params[0]) {
                return None;
            }
            if binary {
                let Node::Lam(_, b) = t.nodes[body as usize] else {
                    return None;
                };
                body = b;
            }
            let first = u32::from(binary);
            matches!(t.nodes[body as usize], Node::Bound(i) if i == first).then_some(n)
        };
        Self {
            unary: [canonical("outParam", false), canonical("semiOutParam", false)],
            binary: [canonical("optParam", true), canonical("autoParam", true)],
        }
    }
}
/// Binder type `ty` without its outer type annotations: `outParam α` and
/// `semiOutParam α` read as `α`, `optParam α d` and `autoParam α t` as `α`.
/// Lean's inductive checker types every binder it opens this way
/// (`consume_type_annotations`), so the recursors generated here are Lean's.
/// Only gadgets with their canonical definitions are dropped, so the plain
/// type is the annotated one by δβ.
fn unannotated(ck: &mut Checker<'_>, ty: Expr) -> Expr {
    let gadgets = match ck.gadgets {
        Some(g) => g,
        None => {
            let g = Gadgets::find(&ck.en.t, ck.en.env, ck.en.context);
            ck.gadgets = Some(g);
            g
        }
    };
    let t = &ck.en.t;
    let mut e = ty;
    while let Node::App(f, a) = t.nodes[e as usize] {
        e = match t.nodes[f as usize] {
            Node::Const(n, _) if gadgets.unary.contains(&Some(n)) => a,
            Node::App(g, b) => match t.nodes[g as usize] {
                Node::Const(n, _) if gadgets.binary.contains(&Some(n)) => b,
                _ => break,
            },
            _ => break,
        };
    }
    e
}
/// Reject `e` if it mentions one of the locals `fields`.
fn independent(t: &Terms, e: Expr, fields: &[Expr]) -> Result<()> {
    let indices = fields
        .iter()
        .map(|&x| match t.nodes[x as usize] {
            Node::Free(i) => i,
            _ => unreachable!(),
        })
        .collect::<Vec<_>>();
    let Some(&first) = indices.iter().min() else {
        return Ok(());
    };
    let mut todo = vec![e];
    let mut seen = FxHashSet::default();
    while let Some(e) = todo.pop() {
        // `free` is one more than the greatest local `e` mentions.
        if t.meta[e as usize].free <= first || !seen.insert(e) {
            continue;
        }
        match t.nodes[e as usize] {
            Node::Free(i) if indices.contains(&i) => {
                return Err("constructor field depends on an earlier recursive field".into());
            }
            Node::App(a, b) | Node::Pi(a, b) | Node::Lam(a, b) => {
                todo.push(a);
                todo.push(b);
            }
            Node::Let(a, b, c) => {
                todo.push(a);
                todo.push(b);
                todo.push(c);
            }
            Node::Proj(_, _, a) => todo.push(a),
            _ => {}
        }
    }
    Ok(())
}
fn ctor_fields(ck: &mut Checker<'_>, c: &Ctor, params: &[Expr]) -> Result<(Vec<Expr>, Expr)> {
    let (ps, ty) = ck.telescope(c.d.ty, |_, i, _, _| Ok(params.get(i).copied()))?;
    if ps.len() < params.len() {
        return Err("constructor has fewer parameters than its inductive".into());
    }
    ck.telescope(ty, |ck, _, a, binder| {
        let a = unannotated(ck, a);
        Ok(Some(ck.checked_local(a, Some(binder))?))
    })
}
pub(crate) fn add(input: &mut Input, v: Value<'_>) -> Result<()> {
    exactly(v, &["types", "ctors", "recs"])?;
    let inds = read_inds(input, v.field("types")?)?;
    let header = block_header(input, &inds)?;
    let ctors = read_ctors(input, v.field("ctors")?)?;
    let ctors = ordered_ctors(&inds, ctors)?;
    let recs = read_recs(input, v.field("recs")?)?;
    check_block(input, inds, ctors, header, BlockRecords::Export(recs))
}
struct BlockHeader {
    names: Vec<Name>,
    np: usize,
    ps: Vec<Name>,
    levels: Vec<Level>,
}
/// Typed blocks compute metadata and recursors; exports must agree with both.
enum BlockRecords {
    Generated,
    Export(Vec<Rec>),
}
fn block_header(input: &mut Input, inds: &[Ind]) -> Result<BlockHeader> {
    if inds.is_empty() {
        return Err("invalid empty (mutual) inductive datatype declaration, it must contain at least one inductive type.".into());
    }
    let names = inds.iter().map(|i| i.d.name).collect();
    let np = inds[0].params;
    let ps = inds[0].d.params.clone();
    let levels = input.t.param_levels(&ps);
    Ok(BlockHeader {
        names,
        np,
        ps,
        levels,
    })
}
fn ordered_ctors(inds: &[Ind], mut ctors: Vec<Ctor>) -> Result<Vec<Ctor>> {
    // The type records fix constructor order, independently of record order.
    let order = ctor_order(inds);
    if order.len() != ctors.len() || !all_ordered(&order, &ctors) {
        return Err("constructor list or recursion metadata mismatch".into());
    }
    ctors.sort_by_key(|c| ctor_position(&order, c));
    Ok(ctors)
}
pub(crate) fn add_typed(
    input: &mut Input,
    block: crate::declaration::InductiveBlock,
) -> Result<()> {
    let names = block
        .types
        .iter()
        .map(|i| i.signature.name)
        .collect::<Vec<_>>();
    let mut inds = Vec::new();
    let mut ctors = Vec::new();
    for i in block.types {
        let name = i.signature.name;
        let ctor_names = i.constructors.iter().map(|c| c.signature.name).collect();
        inds.push(Ind {
            d: i.signature
                .into_decl(input, Kind::Axiom, i.unsafe_, false)?,
            params: block.params as usize,
            indices: i.indices as usize,
            ctors: ctor_names,
            nested: 0,
            recursive: false,
            reflexive: false,
            all: names.clone(),
        });
        for (index, c) in i.constructors.into_iter().enumerate() {
            let index = u32::try_from(index).map_err(|_| "too many constructors")?;
            ctors.push(Ctor {
                d: c.signature
                    .into_decl(input, Kind::Axiom, c.unsafe_, false)?,
                induct: name,
                index: index as usize,
                params: block.params as usize,
                fields: c.fields as usize,
            });
        }
    }
    let header = block_header(input, &inds)?;
    let ctors = ordered_ctors(&inds, ctors)?;
    check_block(input, inds, ctors, header, BlockRecords::Generated)
}
fn check_block(
    input: &mut Input,
    inds: Vec<Ind>,
    ctors: Vec<Ctor>,
    header: BlockHeader,
    recursors: BlockRecords,
) -> Result<()> {
    let BlockHeader {
        names,
        np,
        ps,
        levels,
    } = header;
    input.record_package_verdicts();
    check_block_closed(input, &inds, &ctors, &recursors)?;
    check_block_literals(input, &inds, &ctors, &recursors)?;
    let mut used = match &recursors {
        BlockRecords::Generated => reserve_names(input, &inds, &ctors, &[])?,
        BlockRecords::Export(recs) => reserve_names(input, &inds, &ctors, recs)?,
    };
    let unsafe_ = inds[0].d.unsafe_;
    check_ind_metadata(&inds, np, &ps, &names, unsafe_)?;
    check_ctor_params(input, &ctors, &ps, np, &names, &levels, unsafe_)?;
    reject_block_nested_names(input, &inds, &ctors)?;
    let recnames = reserved_recursor_names(input, &names);
    check_recursor_names(input, &recnames, &names, &ctors)?;
    let (generated, recursive, reflexive, nested, result, index_levels) =
        generate_nested(input, &inds, &ctors, &recnames, &recursors)?;
    match recursors {
        BlockRecords::Export(recs) => {
            if inds.iter().any(|i| i.recursive != recursive || i.reflexive != reflexive) {
                return Err(package_error(input, &inds, &ctors, &generated, "recursion metadata mismatch".into()));
            }
            verify_recs(input, &recs, &generated, &names)
                .map_err(|error| package_error(input, &inds, &ctors, &generated, error))?;
        }
        BlockRecords::Generated => {
            for d in &generated {
                used.insert(d.name);
            }
        }
    }
    install_inductive_metadata(input, &inds, recursive, reflexive, nested, result, &index_levels);
    validate_all(input, used)
        .map_err(|error| package_error(input, &inds, &ctors, &generated, error))
}
/// The block's submitted types and recursor rules are closed.
fn check_block_closed(input: &Input, inds: &[Ind], ctors: &[Ctor], recursors: &BlockRecords) -> Result<()> {
    for d in inds.iter().map(|i| &i.d).chain(ctors.iter().map(|c| &c.d)) {
        input.check_closed(d.name, d.ty)?;
    }
    if let BlockRecords::Export(recs) = recursors {
        for r in recs {
            input.check_closed(r.d.name, r.d.ty)?;
            if let Kind::Recursor { rules, .. } = &r.d.kind {
                for rule in rules {
                    input.check_closed(r.d.name, rule.rhs)?;
                }
            }
        }
    }
    Ok(())
}

fn check_block_literals(input: &mut Input, inds: &[Ind], ctors: &[Ctor], recursors: &BlockRecords) -> Result<()> {
    for d in inds.iter().map(|i| &i.d).chain(ctors.iter().map(|c| &c.d)) {
        input.check_string_literals(d.ty)?;
    }
    if let BlockRecords::Export(recs) = recursors {
        for r in recs {
            input.check_string_literals(r.d.ty)?;
            if let Kind::Recursor { rules, .. } = &r.d.kind {
                for rule in rules {
                    input.check_string_literals(rule.rhs)?;
                }
            }
        }
    }
    Ok(())
}

fn read_inds(input: &mut Input, types: Value<'_>) -> Result<Vec<Ind>> {
    let mut inds = Vec::new();
    for i in types.elements()? {
        exactly(
            i,
            &[
                "name",
                "levelParams",
                "type",
                "numParams",
                "numIndices",
                "all",
                "ctors",
                "numNested",
                "isRec",
                "isUnsafe",
                "isReflexive",
            ],
        )?;
        let d = input.base_decl(i, Kind::Axiom)?;
        inds.push(Ind {
            d,
            params: uint(i, "numParams")?,
            indices: uint(i, "numIndices")?,
            ctors: input.constant_names(i.field("ctors")?)?,
            nested: uint(i, "numNested")?,
            recursive: flag(i, "isRec")?,
            reflexive: flag(i, "isReflexive")?,
            all: input.constant_names(i.field("all")?)?,
        });
    }
    Ok(inds)
}
fn read_ctors(input: &mut Input, records: Value<'_>) -> Result<Vec<Ctor>> {
    let mut ctors = Vec::new();
    for c in records.elements()? {
        exactly(
            c,
            &[
                "name",
                "levelParams",
                "type",
                "induct",
                "cidx",
                "numParams",
                "numFields",
                "isUnsafe",
            ],
        )?;
        ctors.push(Ctor {
            d: input.base_decl(c, Kind::Axiom)?,
            induct: input.constant_name(c.field("induct")?)?,
            index: uint(c, "cidx")?,
            params: uint(c, "numParams")?,
            fields: uint(c, "numFields")?,
        });
    }
    Ok(ctors)
}
fn read_recs(input: &mut Input, records: Value<'_>) -> Result<Vec<Rec>> {
    let mut recs = Vec::new();
    for r in records.elements()? {
        recs.push(read_rec(input, r)?);
    }
    Ok(recs)
}
/// The block's constructor names, in the order of the type records' `ctors` lists.
fn ctor_order(inds: &[Ind]) -> Vec<Name> {
    let mut order = Vec::new();
    for i in inds {
        order.extend_from_slice(&i.ctors);
    }
    order
}
fn ctor_position(order: &[Name], c: &Ctor) -> Option<usize> {
    order.iter().position(|&n| n == c.d.name)
}
/// Whether every constructor record is in `order`.
fn all_ordered(order: &[Name], ctors: &[Ctor]) -> bool {
    for c in ctors {
        if ctor_position(order, c).is_none() {
            return false;
        }
    }
    true
}
/// The names the block declares, which must be distinct and new.
fn reserve_names(
    input: &Input,
    inds: &[Ind],
    ctors: &[Ctor],
    recs: &[Rec],
) -> Result<FxHashSet<Name>> {
    let mut used = FxHashSet::default();
    for n in inds
        .iter()
        .map(|i| i.d.name)
        .chain(ctors.iter().map(|i| i.d.name))
        .chain(recs.iter().map(|i| i.d.name))
    {
        if input.env.taken(n) || !used.insert(n) {
            if !input.env.taken(n) && !inds.iter().any(|i| i.d.name == n)
                && ctors.iter().filter(|c| c.d.name == n).count() > 1 {
                return Err(format!("duplicate constructor name '{}'", input.env.names()[n as usize]).into());
            }
            return Err(Error::structured(crate::error::KernelException::AlreadyDeclared { name: n }, "inductive declaration name collision"));
        }
    }
    Ok(used)
}
fn check_ind_metadata(inds: &[Ind], np: usize, ps: &[Name], names: &[Name], unsafe_: bool) -> Result<()> {
    for i in inds {
        if i.d.unsafe_ != unsafe_ {
            return Err("inconsistent inductive block safety".into());
        }
        if i.params != np || i.d.params != ps || i.all != names {
            return Err("inconsistent mutual inductive metadata".into());
        }
    }
    Ok(())
}
fn check_ctor_params(
    input: &Input,
    ctors: &[Ctor],
    ps: &[Name],
    np: usize,
    names: &[Name],
    levels: &[Level],
    unsafe_: bool,
) -> Result<()> {
    let mut seen = FxHashSet::default();
    for c in ctors {
        if c.d.unsafe_ != unsafe_ {
            return Err("inconsistent inductive block safety".into());
        }
        if c.d.params != ps || c.params != np {
            return Err("inconsistent constructor parameters".into());
        }
        uniform(&input.t, &input.env, c.d.ty, names, levels, np, 0, &mut seen)?;
    }
    Ok(())
}
fn reject_block_nested_names(input: &Input, inds: &[Ind], ctors: &[Ctor]) -> Result<()> {
    for d in inds
        .iter()
        .map(|i| &i.d)
        .chain(ctors.iter().map(|c| &c.d))
    {
        if input.env.has_root(d.name, "_nested") {
            return Err(format!("invalid declaration '{}', it uses the reserved prefix '_nested'", input.env.names()[d.name as usize]).into());
        }
        input.reject_copy_name(d.name)?;
        reject_nested_names(input, d.name, d.ty)?;
    }
    Ok(())
}
/// The reserved recursor name of each of the block's types.
fn reserved_recursor_names(input: &mut Input, names: &[Name]) -> Vec<Name> {
    let mut recnames = Vec::with_capacity(names.len());
    for &n in names {
        recnames.push(input.env.str_name(n, "rec"));
    }
    recnames
}
fn check_recursor_names(
    input: &Input,
    recnames: &[Name],
    names: &[Name],
    ctors: &[Ctor],
) -> Result<()> {
    for &rn in recnames {
        if input.env.taken(rn)
            || names.contains(&rn)
            || ctors.iter().any(|c| c.d.name == rn)
        {
            return Err(Error::structured(crate::error::KernelException::AlreadyDeclared { name: rn }, "reserved recursor name collision"));
        }
    }
    Ok(())
}
/// Validate the block's declarations against the builtins they define.
fn validate_all(input: &mut Input, used: FxHashSet<Name>) -> Result<()> {
    for name in used {
        let declaration = input.env.decls().get(&name)
            .ok_or_else(|| format!("unknown constant {}", input.env.names()[name as usize]))?
            .clone();
        // Resolve syntax in the restored package, after nested auxiliaries
        // have been rolled back and supplied recursors have been installed.
        input.check_dependencies(declaration.ty)?;
        if let Kind::Recursor { rules, .. } = &declaration.kind {
            for rule in rules {
                input.check_dependencies(rule.rhs)?;
            }
        }
        let context = input.context();
        crate::builtins::validate(&mut input.t, &input.env, &context, &declaration)?;
    }
    Ok(())
}
fn read_rec(input: &mut Input, r: Value<'_>) -> Result<Rec> {
    exactly(
        r,
        &[
            "name",
            "levelParams",
            "type",
            "all",
            "numParams",
            "numIndices",
            "numMotives",
            "numMinors",
            "rules",
            "k",
            "isUnsafe",
        ],
    )?;
    let mut rules = Vec::new();
    for rule in r.field("rules")?.elements()? {
        exactly(rule, &["ctor", "nfields", "rhs"])?;
        rules.push(Rule {
            ctor: input.constant_name(rule.field("ctor")?)?,
            nfields: uint(rule, "nfields")?,
            rhs: input.expr(rule.field("rhs")?)?,
        });
    }
    let kind = Kind::Recursor {
        params: uint(r, "numParams")?,
        indices: uint(r, "numIndices")?,
        motives: uint(r, "numMotives")?,
        minors: uint(r, "numMinors")?,
        rules,
        k: flag(r, "k")?,
        induct: 0,
    };
    Ok(Rec {
        d: input.base_decl(r, kind)?,
        all: input.constant_names(r.field("all")?)?,
    })
}
/// Reject references to the reserved names of nested auxiliaries in `e`.
fn reject_nested_names(input: &Input, name: Name, e: Expr) -> Result<()> {
    let mut todo = vec![e];
    let mut seen = FxHashSet::default();
    while let Some(e) = todo.pop() {
        if !seen.insert(e) {
            continue;
        }
        match input.t.nodes[e as usize] {
            Node::Const(n, _) | Node::Proj(n, _, _) if input.env.has_root(n, "_nested") => {
                return Err(format!("invalid declaration '{}', it uses the reserved prefix '_nested'", input.env.names()[name as usize]).into());
            }
            Node::App(a, b) | Node::Pi(a, b) | Node::Lam(a, b) => {
                todo.push(a);
                todo.push(b);
            }
            Node::Let(a, b, c) => {
                todo.push(a);
                todo.push(b);
                todo.push(c);
            }
            Node::Proj(_, _, a) => todo.push(a),
            _ => {}
        }
    }
    Ok(())
}
/// Identify constructor fields from their source telescope before diagnostic
/// binders are mapped back from nested auxiliary syntax.
#[cold]
fn constructor_field_origins(t: &Terms, c: &Ctor, error: &mut Error) {
    let Some(context) = error.local_context_mut() else { return; };
    let mut origins = FxHashMap::default();
    let mut ty = c.d.ty;
    let mut position = 0u32;
    while let Node::Pi(_, body) = t.nodes[ty as usize] {
        if position as usize >= c.params {
            origins.insert(ty, (c.d.name, position));
        }
        ty = body;
        position += 1;
    }
    let mut index = 0;
    while index < context.locals.len() {
        if context.locals[index].binder_origin.is_none() {
            if let Some(binder) = context.locals[index].binder {
                context.locals[index].binder_origin = origins.get(&binder).copied();
            }
        }
        index += 1;
    }
    let mut index = 0;
    while index < context.bound.len() {
        if context.bound[index].binder_origin.is_none() {
            if let Some(binder) = context.bound[index].binder {
                context.bound[index].binder_origin = origins.get(&binder).copied();
            }
        }
        index += 1;
    }
}

/// Retain exactly the declarations installed at a failed generation checkpoint.
#[cold]
fn generation_error(input: &Input, inds: &[Ind], ctors: &[Ctor], recnames: &[Name], mut error: Error) -> Error {
    for c in ctors { constructor_field_origins(&input.t, c, &mut error); }
    let mut constants = Vec::new();
    for i in inds {
        if let Some(d) = input.env.decls().get(&i.d.name) {
            constants.push(crate::declaration::Signature { name: d.name, params: d.params.clone(), ty: d.ty });
        }
    }
    for c in ctors {
        if let Some(d) = input.env.decls().get(&c.d.name) {
            constants.push(crate::declaration::Signature { name: d.name, params: d.params.clone(), ty: d.ty });
        }
    }
    for name in recnames {
        if let Some(d) = input.env.decls().get(name) {
            constants.push(crate::declaration::Signature { name: d.name, params: d.params.clone(), ty: d.ty });
        }
    }
    error.with_provisional_constants(constants, &input.t, &input.env)
}

#[cold]
fn package_error(input: &Input, inds: &[Ind], ctors: &[Ctor], generated: &[Decl], error: Error) -> Error {
    let recnames = generated.iter().map(|d| d.name).collect::<Vec<_>>();
    generation_error(input, inds, ctors, &recnames, error)
}

fn generate(
    input: &mut Input,
    inds: &[Ind],
    ctors: &[Ctor],
    recnames: &[Name],
) -> Result<(Vec<Decl>, bool, bool, Level, Vec<Level>)> {
    generate_inner(input, inds, ctors, recnames)
        .map_err(|error| generation_error(input, inds, ctors, recnames, error))
}

/// `check_type_formers`, then `check_ctor_param_domains` over the parameters it binds.
fn check_formers_and_domains(
    ck: &mut Checker<'_>,
    inds: &[Ind],
    ctors: &[Ctor],
    np: usize,
    params: &mut Vec<Expr>,
) -> Result<(Level, Vec<Level>)> {
    let formed = check_type_formers(ck, inds, np, params)?;
    check_ctor_param_domains(ck, ctors, params, np)?;
    Ok(formed)
}

fn generate_inner(
    input: &mut Input,
    inds: &[Ind],
    ctors: &[Ctor],
    recnames: &[Name],
) -> Result<(Vec<Decl>, bool, bool, Level, Vec<Level>)> {
    let names = inds.iter().map(|i| i.d.name).collect::<Vec<_>>();
    let np = inds[0].params;
    let ps = inds[0].d.params.clone();
    let levels = input.t.param_levels(&ps);
    let unsafe_ = inds[0].d.unsafe_;
    // Type formers are checked before putting any member of the group in scope.
    let context = input.context();
    let store = input.package_store(&context);
    let mut ck = Checker::with_safety(
        std::mem::take(&mut input.t),
        &input.env,
        &context,
        store,
        ps.clone(),
        unsafe_,
    );
    let mut params = Vec::new();
    let result = check_formers_and_domains(&mut ck, inds, ctors, np, &mut params);
    let saved_locals = ck.en.locals().to_vec();
    let saved_binders = ck.en.local_binders.clone();
    (input.t, input.checks) = ck.into_parts();
    let (result, index_levels) = result?;
    let recursive = has_recursive_ctor(&input.t, &input.env, ctors, &names);
    declare_checked_inductives(input, inds, ctors, &names, recursive, result, &index_levels)?;
    let context = input.context();
    let store = input.package_store(&context);
    let mut ck = Checker::continuing(
        std::mem::take(&mut input.t),
        &input.env,
        &context,
        store,
        ps.clone(),
        unsafe_,
        saved_locals,
        saved_binders,
    );
    let checked = check_ctors(&mut ck, ctors, inds, &params, &levels, result, &names, Fields::Positive);
    let saved_locals = ck.en.locals().to_vec();
    let saved_binders = ck.en.local_binders.clone();
    (input.t, input.checks) = ck.into_parts();
    let (reflexive, shapes) = checked?;
    declare_constructors(input, ctors, np)?;
    let context = input.context();
    let store = input.package_store(&context);
    let mut ck = Checker::continuing(
        std::mem::take(&mut input.t),
        &input.env,
        &context,
        store,
        ps.clone(),
        unsafe_,
        saved_locals,
        saved_binders,
    );
    let only_prop = eliminates_only_into_prop(&mut ck, inds, ctors, &params, result);
    let k =
        inds.len() == 1 && ck.en.t.level_eq(result, 0) && ctors.len() == 1 && ctors[0].fields == 0;
    (input.t, input.checks) = ck.into_parts();
    let only_prop = only_prop?;
    let mut recps = ps.clone();
    let elim = if only_prop {
        0
    } else {
        let n = fresh_universe(&mut input.env, &ps);
        recps.insert(0, n);
        input.t.level(Univ::Param(n))
    };
    let context = input.context();
    let store = input.package_store(&context);
    let mut ck = Checker::with_safety(
        std::mem::take(&mut input.t),
        &input.env,
        &context,
        store,
        recps.clone(),
        unsafe_,
    );
    let generated =
        recursor_declarations(&mut ck, inds, ctors, &shapes, recnames, &recps, &levels, k, elim);
    (input.t, input.checks) = ck.into_parts();
    let generated = generated?;
    let known = input.context().known();
    dependencies::check(input, known, inds, ctors, &generated)?;
    declare(input, &without_rules(&generated))?;
    check_computation_rules(input, &generated)?;
    install_rules(input, &generated);
    Ok((generated, recursive, reflexive, result, index_levels))
}
/// Whether the block's recursor eliminates only into `Prop`, given the
/// universe `result` of its type formers.
fn eliminates_only_into_prop(
    ck: &mut Checker<'_>,
    inds: &[Ind],
    ctors: &[Ctor],
    params: &[Expr],
    result: Level,
) -> Result<bool> {
    let mut only_prop = !ck.en.t.positive(result);
    if only_prop && inds.len() == 1 {
        only_prop = ctors.len() > 1;
        if ctors.len() == 1 {
            only_prop = has_unfixed_data_field(ck, &ctors[0], params)?;
        }
    }
    Ok(only_prop)
}
/// The recursors of the block, under universe parameters `recps` (whose first
/// is the elimination universe `elim` unless the block eliminates only into
/// `Prop`), in a fresh local context.
#[allow(clippy::too_many_arguments)]
fn recursor_declarations(
    ck: &mut Checker<'_>,
    inds: &[Ind],
    ctors: &[Ctor],
    shapes: &[FieldShapes],
    recnames: &[Name],
    recps: &[Name],
    levels: &[Level],
    k: bool,
    elim: Level,
) -> Result<Vec<Decl>> {
    let reclevels = ck.en.t.param_levels(recps);
    // Recreate the global parameters in this fresh local context.
    let params = binder_locals(ck, inds[0].d.ty, inds[0].params)?;
    let infos = motive_infos(ck, inds, &params, levels, elim)?;
    let motives = infos.iter().map(|info| info.motive).collect::<Vec<_>>();
    let (minors, ctor_args) = minor_premises(ck, ctors, shapes, inds, &params, levels, &motives)?;
    let recursors = Recursors {
        names: recnames,
        universes: recps,
        levels: &reclevels,
        k,
        params: &params,
        motives: &motives,
        minors: &minors,
    };
    Ok(recursors.declarations(ck, inds, &infos, ctors, &ctor_args))
}
/// Check the block's type formers, introducing its parameters into `params`.
/// Returns their common result universe.
/// Type each constructor's parameter domains and compare them with the formers' shared parameters in the
/// predecessor environment, before the block's families exist: a domain that mentions one, even where no reduction
/// needs it, is not a type there. The constructor's own check (`check_ctor`) types it as a whole later.
fn check_ctor_param_domains(ck: &mut Checker<'_>, ctors: &[Ctor], params: &[Expr], np: usize) -> Result<()> {
    for c in ctors {
        ck.telescope(c.d.ty, |ck, count, a, _| {
            if count == np {
                return Ok(None);
            }
            let p = params[count];
            let pt = ck.annotation(p);
            if a != pt {
                ck.infer_sort(a, true)?;
            }
            if !ck.defeq(a, pt)? {
                return Err(format!("arg #{} of '{}' does not match inductive datatypes parameters'",
                    count + 1, ck.en.env.names()[c.d.name as usize]).into());
            }
            Ok(Some(p))
        })?;
    }
    Ok(())
}
fn check_type_formers(
    ck: &mut Checker<'_>,
    inds: &[Ind],
    np: usize,
    params: &mut Vec<Expr>,
) -> Result<(Level, Vec<Level>)> {
    let mut result = 0;
    let mut index_levels = Vec::with_capacity(inds.len());
    for (idx, i) in inds.iter().enumerate() {
        ck.infer_sort(i.d.ty, true)?;
        let (count, ty, index_level) = type_former_telescope(ck, i.d.ty, np, idx == 0, params)?;
        index_levels.push(index_level);
        if count < np {
            return Err("number of parameters mismatch in inductive datatype declaration".into());
        }
        if count - np != i.indices {
            return Err("inductive arity metadata mismatch".into());
        }
        let l = ck.ensure_sort(ty)?;
        if idx == 0 {
            result = l;
        } else if !ck.en.t.level_eq(l, result) {
            return Err("mutually inductive types must live in the same universe".into());
        }
    }
    Ok((result, index_levels))
}
/// Whether a binder of a constructor's type mentions the block's types.
fn has_recursive_ctor(t: &Terms, env: &Environment, ctors: &[Ctor], names: &[Name]) -> bool {
    for c in ctors {
        if has_recursive_binder(t, env, c.d.ty, names) {
            return true;
        }
    }
    false
}
fn has_recursive_binder(t: &Terms, env: &Environment, mut ty: Expr, names: &[Name]) -> bool {
    while let Node::Pi(a, b) = t.nodes[ty as usize] {
        if has_occ(t, env, a, names) {
            return true;
        }
        ty = b;
    }
    false
}
/// Declare the block's inductive types, after checking each one's
/// constructor list against the constructor records.
fn declare_checked_inductives(
    input: &mut Input,
    inds: &[Ind],
    ctors: &[Ctor],
    names: &[Name],
    recursive: bool,
    result: Level,
    index_levels: &[Level],
) -> Result<()> {
    if input.t.u.levels.try_get(result as usize).is_none() {
        return Err("missing inductive result universe".into());
    }
    for (i, &index) in inds.iter().zip(index_levels) {
        if ctors_of(ctors, i.d.name) != i.ctors {
            return Err("constructor list or recursion metadata mismatch".into());
        }
        let mut d = i.d.clone();
        d.identity = Some(std::sync::Arc::new(Identity::Inductive {
            params: i.params, indices: i.indices, ctors: i.ctors.clone(), all: i.all.clone(),
            nested: i.nested, recursive: i.recursive, reflexive: i.reflexive, unsafe_: i.d.unsafe_,
        }));
        d.kind = Kind::Inductive {
            params: inds[0].params,
            indices: i.indices,
            ctors: i.ctors.clone(),
            recursive,
            reflexive: i.reflexive,
            nested: i.nested,
            all: names.to_vec(),
            result,
            index,
        };
        input.env.insert(d)?;
    }
    Ok(())
}
/// The names of the constructors of `induct`, in order.
fn ctors_of(ctors: &[Ctor], induct: Name) -> Vec<Name> {
    let mut names = Vec::new();
    for c in ctors {
        if c.induct == induct {
            names.push(c.d.name);
        }
    }
    names
}
/// Check the constructors' types. Returns whether one is reflexive.
/// For each field of a constructor, whether it is recursive and if so its
/// reduced type: the Π telescope over the parameters, the earlier fields and
/// the field's own arguments, ending in the application of a block type.
/// Each field's shape when it is recursive: its reduced type closed over
/// the parameters and earlier fields, and the number of its own arguments.
type FieldShapes = Vec<Option<(Expr, usize)>>;
/// Whether a constructor check reads its fields' positivity. The restored
/// constructors of a nested block are checked without it: they hold nested
/// occurrences, and the expanded block's check established positivity.
#[derive(Clone, Copy)]
enum Fields {
    Positive,
    Restored,
}
/// Check the constructors' types. Returns whether one is reflexive, and each
/// constructor's field shapes.
#[allow(clippy::too_many_arguments)]
fn check_ctors(
    ck: &mut Checker<'_>,
    ctors: &[Ctor],
    inds: &[Ind],
    params: &[Expr],
    levels: &[Level],
    result: Level,
    names: &[Name],
    fields: Fields,
) -> Result<(bool, Vec<FieldShapes>)> {
    let mut reflexive = false;
    let mut shapes = Vec::new();
    for c in ctors {
        let (r, s) = match check_ctor(ck, c, inds, params, levels, result, names, fields) {
            Ok(checked) => checked,
            Err(mut error) => {
                constructor_field_origins(&ck.en.t, c, &mut error);
                return Err(error);
            }
        };
        if r {
            reflexive = true;
        }
        shapes.push(s);
    }
    Ok((reflexive, shapes))
}
/// Check a constructor's type. Returns whether it is reflexive: whether a
/// field is a function into one of the block's types; and its field shapes,
/// none when `fields` is `Restored`.
#[allow(clippy::too_many_arguments)]
fn check_ctor(
    ck: &mut Checker<'_>,
    c: &Ctor,
    inds: &[Ind],
    params: &[Expr],
    levels: &[Level],
    result: Level,
    names: &[Name],
    fields: Fields,
) -> Result<(bool, FieldShapes)> {
    let np = inds[0].params;
    ck.infer_sort(c.d.ty, true)?;
    let mut reflexive = false;
    let mut recursive_fields = Vec::new();
    let mut opened = Vec::new();
    let mut shapes = Vec::new();
    let (values, ty) = ck.telescope(c.d.ty, |ck, count, a, binder| {
        if count < np {
            let p = params[count];
            let pt = ck.annotation(p);
            // A domain that differs from the former's parameter type must be
            // a type at the former's parameters, not only convertible to it.
            // Lean's kernel compares the two by conversion alone, so it also
            // accepts domains that are ill-typed there and convert by δ.
            if a != pt {
                ck.infer_sort(a, true)?;
            }
            if !ck.defeq(a, pt)? {
                return Err(format!("arg #{} of '{}' does not match inductive datatypes parameters'",
                    count + 1, ck.en.env.names()[c.d.name as usize]).into());
            }
            opened.push(p);
            return Ok(Some(p));
        }
        let u = ck.infer_sort(a, true)?;
        if !ck.en.t.level_eq(result, 0) && !ck.en.t.level_le(u, result) {
            return Err(format!("universe level of type_of(arg #{}) of '{}' is too big for the corresponding inductive datatype",
                count + 1, ck.en.env.names()[c.d.name as usize]).into());
        }
        let shape = match fields {
            Fields::Restored => None,
            Fields::Positive if c.d.unsafe_ => recursive_argument(ck, a, inds, params, levels)?,
            Fields::Positive => {
                positive(ck, a, inds, params, levels, &recursive_fields, Vec::new(), (c.d.name, count))?
            }
        };
        if matches!(ck.en.t.nodes[a as usize], Node::Pi(..)) && has_occ(&ck.en.t, ck.en.env, a, names) {
            reflexive = true;
        }
        let a = unannotated(ck, a);
        let x = ck.local(a, None, Some(binder));
        match shape {
            Some((family, xs)) => {
                let mut binders = opened.clone();
                for &y in &xs {
                    binders.push(y);
                }
                shapes.push(Some((ck.bind(&binders, family, false), xs.len())));
                recursive_fields.push(x);
            }
            None => shapes.push(None),
        }
        opened.push(x);
        Ok(Some(x))
    })?;
    let count = values.len();
    let Some((idx, indices)) = ind_app(ck, ty, inds, params, levels) else {
        return Err(format!("invalid return type for '{}'", ck.en.env.names()[c.d.name as usize]).into());
    };
    // The result indices are the constructor's ordinary data: they may not mention its recursive fields.
    for &index in &indices {
        independent(&ck.en.t, index, &recursive_fields).map_err(|_| {
            format!("invalid return type for '{}': an index depends on a recursive field", ck.en.env.names()[c.d.name as usize])
        })?;
    }
    if inds[idx].d.name != c.induct
        || count < np
        || count - np != c.fields
        || inds[idx].ctors.get(c.index) != Some(&c.d.name)
    {
        return Err("constructor metadata mismatch".into());
    }
    Ok((reflexive, shapes))
}
/// Whether the single constructor `c` of a proposition has a field that is
/// not a proof and does not occur in the constructor's result type.
fn has_unfixed_data_field(ck: &mut Checker<'_>, c: &Ctor, params: &[Expr]) -> Result<bool> {
    let (fields, ret) = ctor_fields(ck, c, params)?;
    let (_, ra) = ck.en.t.spine(ret);
    let mut found = false;
    for f in fields {
        let ft = ck.annotation(f);
        if !ck.is_prop(ft)? && !ra.contains(&f) {
            found = true;
        }
    }
    Ok(found)
}
/// A universe parameter name not among `ps`: `u`, else the first of `u_1`,
/// `u_2`, ..., as Lean's kernel names a recursor's elimination universe.
fn fresh_universe(env: &mut Environment, ps: &[Name]) -> Name {
    let mut s = String::from("u");
    let mut idx = 1u64;
    while ps.iter().any(|&p| env.names()[p as usize].as_ref() == s) {
        s = String::from("u_");
        push_decimal(&mut s, idx);
        idx += 1;
    }
    env.name(&s)
}
/// Check the binders of a type former's type, the first `np` of which are
/// the block's parameters: the first type former introduces them as locals
/// into `params`, the others must have the same types. Returns the number of
/// binders and the remaining type, in weak head normal form.
fn type_former_telescope(
    ck: &mut Checker<'_>,
    ty: Expr,
    np: usize,
    first: bool,
    params: &mut Vec<Expr>,
) -> Result<(usize, Expr, Level)> {
    let mut ty = ck.whnf(ty)?;
    let mut count = 0;
    let mut index_level = None;
    while let Node::Pi(a, b) = ck.en.t.nodes[ty as usize] {
        let x = if count < np {
            if first {
                let a = unannotated(ck, a);
                let x = ck.checked_local(a, Some(ty))?;
                params.push(x);
                x
            } else {
                let p = params[count];
                let pt = ck.annotation(p);
                if a != pt {
                    ck.infer_sort(a, true)?;
                }
                if !ck.defeq(a, pt)? {
                    return Err("parameters of all inductive datatypes must match".into());
                }
                p
            }
        } else {
            // Each index's domain is checked to be a type, and the maximum of
            // their sorts is the former's index level.
            let l = ck.infer_sort(a, true)?;
            index_level = Some(match index_level {
                None => l,
                Some(m) => ck.en.t.max(m, l),
            });
            let a = unannotated(ck, a);
            ck.local(a, None, Some(ty))
        };
        ty = ck.en.t.subst(b, x);
        ty = ck.whnf(ty)?;
        count += 1;
    }
    Ok((count, ty, index_level.unwrap_or(0)))
}
/// The indices and major premise of a recursor, and the motive over them.
struct Info {
    indices: Vec<Expr>,
    major: Expr,
    motive: Expr,
}
/// Locals for the first `n` binders of `ty`, reducing to expose each binder.
fn binder_locals(ck: &mut Checker<'_>, mut ty: Expr, n: usize) -> Result<Vec<Expr>> {
    let mut locals = Vec::new();
    for _ in 0..n {
        let (binder, a, b) = ck.pi(ty)?;
        let a = unannotated(ck, a);
        let x = ck.checked_local(a, Some(binder))?;
        locals.push(x);
        ty = ck.en.t.subst(b, x);
    }
    Ok(locals)
}
/// `ty`'s body under binders instantiated with `values`, reducing to expose each binder.
fn instantiate_pis(ck: &mut Checker<'_>, mut ty: Expr, values: &[Expr]) -> Result<Expr> {
    for &p in values {
        let (_, _, b) = ck.pi(ty)?;
        ty = ck.en.t.subst(b, p);
    }
    Ok(ty)
}
/// Locals for the binders of `ty`, reducing to expose each binder.
fn index_locals(ck: &mut Checker<'_>, mut ty: Expr) -> Result<Vec<Expr>> {
    let mut indices = Vec::new();
    loop {
        ty = ck.whnf(ty)?;
        let Node::Pi(a, b) = ck.en.t.nodes[ty as usize] else {
            return Ok(indices);
        };
        let a = unannotated(ck, a);
        let x = ck.checked_local(a, Some(ty))?;
        indices.push(x);
        ty = ck.en.t.subst(b, x);
    }
}
fn motive_info(
    ck: &mut Checker<'_>,
    i: &Ind,
    params: &[Expr],
    levels: &[Level],
    elim: Level,
) -> Result<Info> {
    let ty = instantiate_pis(ck, i.d.ty, params)?;
    let indices = index_locals(ck, ty)?;
    if indices.len() != i.indices {
        return Err("recursor motive's index count differs from its former's".into());
    }
    let cf = ck.en.t.constant(i.d.name, levels);
    let it = ck.en.t.apps(cf, params);
    let it = ck.en.t.apps(it, &indices);
    let major = ck.checked_local(it, None)?;
    let sort = ck.en.t.node(Node::Sort(elim));
    let mt = ck.bind(&[major], sort, false);
    let mt = ck.bind(&indices, mt, false);
    let motive = ck.checked_local(mt, None)?;
    Ok(Info {
        indices,
        major,
        motive,
    })
}
fn motive_infos(
    ck: &mut Checker<'_>,
    inds: &[Ind],
    params: &[Expr],
    levels: &[Level],
    elim: Level,
) -> Result<Vec<Info>> {
    let mut infos = Vec::new();
    for i in inds {
        infos.push(motive_info(ck, i, params, levels, elim)?);
    }
    Ok(infos)
}
/// A recursive field, the recursor it recurses into, and the indices and
/// arguments of its occurrence.
type RecursiveField = (Expr, usize, Vec<Expr>, Vec<Expr>);
/// The minor premise of constructor `c`, with the constructor's fields and
/// its recursive ones, which `shapes` gives as its constructor check found
/// them.
fn minor_premise(
    ck: &mut Checker<'_>,
    c: &Ctor,
    shapes: &[Option<(Expr, usize)>],
    inds: &[Ind],
    params: &[Expr],
    levels: &[Level],
    motives: &[Expr],
) -> Result<(Expr, Vec<Expr>, Vec<RecursiveField>)> {
    let (fields, ret) = ctor_fields(ck, c, params)?;
    if shapes.len() != fields.len() {
        return Err("constructor field count mismatch".into());
    }
    let (idx, is) = ind_app(ck, ret, inds, params, levels).ok_or("invalid constructor return")?;
    let cf = ck.en.t.constant(c.d.name, levels);
    let cv = ck.en.t.apps(cf, params);
    let cv = ck.en.t.apps(cv, &fields);
    let mt = ck.en.t.apps(motives[idx], &is);
    let mt = ck.en.t.app(mt, cv);
    let mut ihs = Vec::new();
    let mut recursive = Vec::new();
    let mut opened = params.to_vec();
    for (&f, &shape) in fields.iter().zip(shapes) {
        if let Some((shape, nargs)) = shape {
            // Reopen the reduced type at this context's parameters and
            // earlier fields, with fresh locals for the field's arguments.
            let (values, family) = ck.telescope(shape, |ck, i, a, binder| {
                Ok(Some(if i < opened.len() {
                    opened[i]
                } else {
                    let a = unannotated(ck, a);
                    ck.checked_local(a, Some(binder))?
                }))
            })?;
            if values.len() != opened.len() + nargs {
                return Err("recursive field's argument count differs from its constructor check's".into());
            }
            let xs = values[opened.len()..].to_vec();
            let (idx, is) =
                ind_app(ck, family, inds, params, levels).ok_or("invalid recursive field")?;
            let m = ck.en.t.apps(motives[idx], &is);
            let fx = ck.en.t.apps(f, &xs);
            let it = ck.en.t.app(m, fx);
            let it = ck.bind(&xs, it, false);
            ihs.push(ck.checked_local(it, None)?);
            recursive.push((f, idx, is, xs));
        }
        opened.push(f);
    }
    let mt = ck.bind(&ihs, mt, false);
    let mt = ck.bind(&fields, mt, false);
    Ok((ck.checked_local(mt, None)?, fields, recursive))
}
/// Each constructor's fields, and its recursive ones with their arguments,
/// for its minor premise and its computation rule.
type CtorArgs = (Vec<Expr>, Vec<RecursiveField>);
/// The minor premises of the constructors, and their arguments.
fn minor_premises(
    ck: &mut Checker<'_>,
    ctors: &[Ctor],
    shapes: &[FieldShapes],
    inds: &[Ind],
    params: &[Expr],
    levels: &[Level],
    motives: &[Expr],
) -> Result<(Vec<Expr>, Vec<CtorArgs>)> {
    let mut minors = Vec::new();
    let mut ctor_args = Vec::new();
    for (c, s) in ctors.iter().zip(shapes) {
        let (minor, fields, recursive) = minor_premise(ck, c, s, inds, params, levels, motives)?;
        minors.push(minor);
        ctor_args.push((fields, recursive));
    }
    Ok((minors, ctor_args))
}
/// The recursors of a block: their names, universe parameters and the
/// corresponding levels, whether they are K-like, and the locals their types
/// and computation rules bind.
struct Recursors<'r> {
    names: &'r [Name],
    universes: &'r [Name],
    levels: &'r [Level],
    k: bool,
    params: &'r [Expr],
    motives: &'r [Expr],
    minors: &'r [Expr],
}
impl Recursors<'_> {
    /// The recursors of `inds`, whose indices, major premises and motives
    /// are `infos`.
    fn declarations(
        &self,
        ck: &mut Checker<'_>,
        inds: &[Ind],
        infos: &[Info],
        ctors: &[Ctor],
        ctor_args: &[CtorArgs],
    ) -> Vec<Decl> {
        let mut generated = Vec::new();
        let mut minor_idx = 0;
        for (idx, i) in inds.iter().enumerate() {
            let info = &infos[idx];
            let ret = ck.en.t.apps(info.motive, &info.indices);
            let ret = ck.en.t.app(ret, info.major);
            let ty = ck.bind(&[info.major], ret, false);
            let ty = ck.bind(&info.indices, ty, false);
            let ty = ck.bind(self.minors, ty, false);
            let ty = ck.bind(self.motives, ty, false);
            let ty = ck.bind(self.params, ty, false);
            let rules = self.rules(ck, i.d.name, ctors, ctor_args, minor_idx);
            minor_idx += rules.len();
            generated.push(Decl {
                name: self.names[idx],
                params: self.universes.to_vec(),
                ty,
                kind: Kind::Recursor {
                    params: inds[0].params,
                    indices: i.indices,
                    motives: inds.len(),
                    minors: self.minors.len(),
                    rules,
                    k: self.k,
                    induct: i.d.name,
                },
                unsafe_: i.d.unsafe_,
                partial: false,
                identity: None,
            });
        }
        generated
    }
    /// The computation rules of the recursor of `induct`, whose first
    /// constructor's minor premise is `minors[first]`.
    fn rules(
        &self,
        ck: &mut Checker<'_>,
        induct: Name,
        ctors: &[Ctor],
        ctor_args: &[CtorArgs],
        first: usize,
    ) -> Vec<Rule> {
        let mut rules = Vec::new();
        for (c, (fields, recursive)) in ctors.iter().zip(ctor_args) {
            if c.induct != induct {
                continue;
            }
            let minor = self.minors[first + rules.len()];
            rules.push(self.rule(ck, c.d.name, fields, recursive, minor));
        }
        rules
    }
    fn rule(
        &self,
        ck: &mut Checker<'_>,
        ctor: Name,
        fields: &[Expr],
        recursive: &[RecursiveField],
        minor: Expr,
    ) -> Rule {
        let mut ihs = Vec::new();
        for (f, j, is, xs) in recursive {
            let r = ck.en.t.constant(self.names[*j], self.levels);
            let r = ck.en.t.apps(r, self.params);
            let r = ck.en.t.apps(r, self.motives);
            let r = ck.en.t.apps(r, self.minors);
            let r = ck.en.t.apps(r, is);
            let fx = ck.en.t.apps(*f, xs);
            let r = ck.en.t.app(r, fx);
            ihs.push(ck.bind(xs, r, true));
        }
        let rhs = ck.en.t.apps(minor, fields);
        let rhs = ck.en.t.apps(rhs, &ihs);
        let rhs = ck.bind(fields, rhs, true);
        let rhs = ck.bind(self.minors, rhs, true);
        let rhs = ck.bind(self.motives, rhs, true);
        let rhs = ck.bind(self.params, rhs, true);
        Rule {
            ctor,
            nfields: fields.len(),
            rhs,
        }
    }
}
/// Verify subject reduction for each independently generated computation rule.
/// The recursors without their computation rules, under which the rules are
/// checked: no rule reduces before every rule of its block is checked.
fn without_rules(recs: &[Decl]) -> Vec<Decl> {
    let mut out = recs.to_vec();
    for d in &mut out {
        if let Kind::Recursor { rules, .. } = &mut d.kind {
            rules.clear();
        }
    }
    out
}
/// Replace the rule-free recursors by `recs`, whose rules are checked. The
/// checks made so far saw the recursors stuck, so they are dropped.
fn install_rules(input: &mut Input, recs: &[Decl]) {
    for d in recs {
        replace(input, d.clone());
    }
    input.checks.reset_keeping_verdicts();
}
fn check_computation_rules(input: &mut Input, recs: &[Decl]) -> Result<()> {
    for d in recs {
        check_recursor_rules(input, d)?;
    }
    Ok(())
}
fn check_recursor_rules(input: &mut Input, d: &Decl) -> Result<()> {
    let context = input.context();
    let store = input.package_store(&context);
    let mut ck = Checker::with_safety(
        std::mem::take(&mut input.t),
        &input.env,
        &context,
        store,
        d.params.clone(),
        d.unsafe_,
    );
    let r = recursor_rules_preserve_types(&mut ck, d);
    (input.t, input.checks) = ck.into_parts();
    r
}
fn recursor_rules_preserve_types(ck: &mut Checker<'_>, d: &Decl) -> Result<()> {
    let Kind::Recursor {
        params,
        indices,
        motives,
        minors,
        rules,
        ..
    } = &d.kind
    else {
        unreachable!()
    };
    let us = ck.en.t.param_levels(&d.params);
    ck.infer_sort(d.ty, true)?;
    let leading = params + motives + minors + indices;
    let (mut prefix, rest) = ck.telescope(d.ty, |ck, i, a, binder| {
        Ok(if i < leading {
            Some(ck.local(a, None, Some(binder)))
        } else {
            None
        })
    })?;
    if prefix.len() < leading {
        return Err("recursor type has fewer binders than its arguments".into());
    }
    prefix.truncate(params + motives + minors);
    let (_, major_ty, _) = ck.pi(rest)?;
    let (major_fn, major_args) = ck.en.t.spine(major_ty);
    let Node::Const(major_name, cls) = ck.en.t.nodes[major_fn as usize].clone() else {
        return Err("recursor major is not inductive".into());
    };
    let app = RecursorApp {
        name: d.name,
        levels: &us,
        prefix: &prefix,
        induct: major_name,
        induct_levels: &cls,
        induct_args: &major_args,
    };
    for rule in rules {
        app.check_rule(ck, rule)?;
    }
    Ok(())
}
/// A recursor applied to its parameters, motives and minor premises, and
/// the inductive type, universe arguments and arguments of its major premise.
struct RecursorApp<'r> {
    name: Name,
    levels: &'r [Level],
    prefix: &'r [Expr],
    induct: Name,
    induct_levels: &'r [Level],
    induct_args: &'r [Expr],
}
impl RecursorApp<'_> {
    /// Check that `rule` preserves types: the recursor applied to a
    /// constructor application and the right-hand side applied to its fields
    /// have the same type.
    fn check_rule(&self, ck: &mut Checker<'_>, rule: &Rule) -> Result<()> {
        let ctor = ck.en.env.get(rule.ctor)?;
        let Kind::Constructor {
            params: ctor_params,
            induct,
            ..
        } = ctor.kind
        else {
            return Err("computation rule refers to non-constructor".into());
        };
        if induct != self.induct || self.induct_args.len() < ctor_params {
            return Err("computation rule constructor belongs to another inductive".into());
        }
        let cty = ck
            .en
            .t
            .instantiate_levels(ctor.ty, &ctor.params, self.induct_levels);
        let (ps, cty) = ck.telescope(cty, |_, i, _, _| {
            Ok(self.induct_args[..ctor_params].get(i).copied())
        })?;
        if ps.len() < ctor_params {
            return Err("constructor has fewer parameters than its inductive".into());
        }
        let (fields, cty) = whnf_fields(ck, cty)?;
        let (_, retargs) = ck.en.t.spine(cty);
        if retargs.len() < ctor_params {
            return Err("computation rule constructor result arity".into());
        }
        let cf = ck.en.t.constant(ctor.name, self.induct_levels);
        let cv = ck.en.t.apps(cf, &self.induct_args[..ctor_params]);
        let cv = ck.en.t.apps(cv, &fields);
        let rf = ck.en.t.constant(self.name, self.levels);
        let lhs = ck.en.t.apps(rf, self.prefix);
        let lhs = ck.en.t.apps(lhs, &retargs[ctor_params..]);
        let lhs = ck.en.t.app(lhs, cv);
        let expected = ck.infer(lhs, true)?;
        let rhs = ck.en.t.apps(rule.rhs, self.prefix);
        let rhs = ck.en.t.apps(rhs, &fields);
        let actual = ck.infer(rhs, true)?;
        if !ck.defeq(actual, expected)? {
            return Err(format!("generated recursor computation rule for '{}' is not type-preserving", ck.en.env.names()[ctor.name as usize]).into());
        }
        Ok(())
    }
}
/// The fields of constructor type `cty`, as locals, and its result type, in
/// weak head normal form.
fn whnf_fields(ck: &mut Checker<'_>, mut cty: Expr) -> Result<(Vec<Expr>, Expr)> {
    let mut fields = Vec::new();
    loop {
        let (fs, rest) = ck.telescope(cty, |ck, _, a, binder| {
            let a = unannotated(ck, a);
            Ok(Some(ck.local(a, None, Some(binder))))
        })?;
        fields.extend(fs);
        cty = ck.whnf(rest)?;
        if !matches!(ck.en.t.nodes[cty as usize], Node::Pi(..)) {
            return Ok((fields, cty));
        }
    }
}
fn verify_recs(input: &mut Input, recs: &[Rec], generated: &[Decl], names: &[Name]) -> Result<()> {
    // The stream may leave out recursors of the block, as long as the ones
    // it declares do not reduce to them.
    let omitted = generated
        .iter()
        .map(|g| g.name)
        .filter(|&n| recs.iter().all(|r| r.d.name != n))
        .collect::<Vec<_>>();
    reject_omitted_reductions(input, recs, &omitted)?;
    for actual in recs {
        verify_rec(input, actual, generated, names)?;
    }
    // The supplied terms have now been checked against the independently generated package.
    // Keep them so the scratch expressions produced by elaboration can be reclaimed.
    declare_supplied(input, recs, generated);
    // An omitted recursor's terms are such scratch expressions: it is not declared. Its name stays reserved for
    // the block (`Environment::recursor_family`).
    let decls = input.env.decls_mut();
    for n in &omitted {
        decls.remove(n);
    }
    Ok(())
}
fn reject_omitted_reductions(input: &Input, recs: &[Rec], omitted: &[Name]) -> Result<()> {
    for actual in recs {
        let Kind::Recursor { rules, .. } = &actual.d.kind else {
            unreachable!()
        };
        let rhs: Vec<Expr> = rules.iter().map(|r| r.rhs).collect();
        if has_occ_any(&input.t, &input.env, &rhs, omitted) {
            return Err("recursor reduces to an undeclared recursor".into());
        }
    }
    Ok(())
}
/// Declare the supplied recursors, with the inductive types the generated
/// ones of their names eliminate.
fn declare_supplied(input: &mut Input, recs: &[Rec], generated: &[Decl]) {
    for actual in recs {
        let mut d = actual.d.clone();
        let generated = generated.iter().find(|g| g.name == d.name).unwrap();
        if let (Kind::Recursor { induct: a, .. }, Kind::Recursor { induct: b, .. }) =
            (&mut d.kind, &generated.kind)
        {
            *a = *b;
        }
        replace(input, d);
    }
}
/// Replace a declaration of the environment by one of the same name.
fn replace(input: &mut Input, d: Decl) {
    input.env.put(std::sync::Arc::new(d));
}

/// Check a supplied recursor against the generated one of its name.
fn verify_rec(input: &mut Input, actual: &Rec, generated: &[Decl], names: &[Name]) -> Result<()> {
    if actual.all != names {
        return Err("recursor group mismatch".into());
    }
    let expected = generated
        .iter()
        .find(|d| d.name == actual.d.name)
        .ok_or("unexpected recursor name")?;
    if actual.d.unsafe_ != expected.unsafe_ {
        return Err("inconsistent inductive block safety".into());
    }
    if actual.d.params.len() != expected.params.len() {
        return Err("recursor universe arity mismatch".into());
    }
    // The supplied terms are compared after renaming the record's own
    // universe parameters to the generated ones, so they may mention no other.
    // Under the generated names the renaming is the identity.
    let Kind::Recursor { rules, .. } = &actual.d.kind else {
        unreachable!()
    };
    if actual.d.params != expected.params
        && (!params_within(&input.t, actual.d.ty, &actual.d.params)
            || rules
                .iter()
                .any(|r| !params_within(&input.t, r.rhs, &actual.d.params)))
    {
        return Err("recursor mentions an undeclared universe parameter".into());
    }
    let (
        Kind::Recursor {
            params: ap,
            indices: ai,
            motives: am,
            minors: an,
            rules: ar,
            k: ak,
            ..
        },
        Kind::Recursor {
            params: ep,
            indices: ei,
            motives: em,
            minors: en,
            rules: er,
            k: ek,
            ..
        },
    ) = (&actual.d.kind, &expected.kind)
    else {
        unreachable!()
    };
    if (ap, ai, am, an, ak) != (ep, ei, em, en, ek) || ar.len() != er.len() {
        return Err("recursor metadata mismatch".into());
    }
    for (a, e) in ar.iter().zip(er) {
        if a.ctor != e.ctor || a.nfields != e.nfields {
            return Err("recursor rule metadata mismatch".into());
        }
    }
    let us = input.t.param_levels(&expected.params);
    let actual_ty = input
        .t
        .instantiate_levels(actual.d.ty, &actual.d.params, &us);
    let mut rhss = Vec::with_capacity(ar.len());
    for a in ar {
        rhss.push(input.t.instantiate_levels(a.rhs, &actual.d.params, &us));
    }
    // The supplied type and rules must be the generated ones. The evaluator
    // computes with the installed rules: a rule only definitionally equal to
    // the generated one, by the generated rules, need not reduce (it can
    // return its own redex).
    let mut seen = FxHashSet::default();
    if !same_term(&input.t, actual_ty, expected.ty, &mut seen) {
        return Err(format!("recursor type mismatch for {}", input.env.names()[expected.name as usize]).into());
    }
    for (rhs, e) in rhss.iter().zip(er) {
        if !same_term(&input.t, *rhs, e.rhs, &mut seen) {
            return Err(format!(
                "recursor reduction rule mismatch for '{}'",
                input.env.names()[e.ctor as usize]
            )
            .into());
        }
    }
    Ok(())
}
/// The number of leading Π binders of `e`.
fn pi_arity(t: &Terms, mut e: Expr) -> usize {
    let mut arity = 0;
    loop {
        e = match t.nodes[e as usize] {
            Node::Pi(_, b) => b,
            _ => return arity,
        };
        arity += 1;
    }
}
/// Locals for the first `np` binders of `ty`.
fn param_locals(ck: &mut Checker<'_>, mut ty: Expr, np: usize) -> Result<Vec<Expr>> {
    let mut params = Vec::new();
    for _ in 0..np {
        let Node::Pi(a, b) = ck.en.t.nodes[ty as usize] else {
            return Err("invalid inductive datatype declaration, incorrect number of parameters".into());
        };
        let a = unannotated(ck, a);
        let p = ck.checked_local(a, Some(ty))?;
        params.push(p);
        ty = ck.en.t.subst(b, p);
    }
    Ok(params)
}
/// Pair binder nodes before and after nested replacement. A hidden signature
/// has no submitted binder; shared source nodes take precedence over that case.
#[cold]
fn signature_binder_origins(t: &Terms, original: Option<Expr>, translated: Expr,
    origins: &mut FxHashMap<Expr, Option<Expr>>) {
    let mut todo = vec![(original, translated)];
    let mut seen = FxHashSet::default();
    while let Some((original, translated)) = todo.pop() {
        if !seen.insert((original, translated)) { continue; }
        let node = t.nodes[translated as usize].clone();
        let source = match original {
            Some(e) => Some(t.nodes[e as usize].clone()),
            None => None,
        };
        match (node, source) {
            (Node::Pi(a, b), Some(Node::Pi(x, y)))
            | (Node::Lam(a, b), Some(Node::Lam(x, y))) => {
                origins.insert(translated, original);
                todo.push((Some(x), a));
                todo.push((Some(y), b));
            }
            (Node::Let(a, v, b), Some(Node::Let(x, w, y))) => {
                origins.insert(translated, original);
                todo.push((Some(x), a));
                todo.push((Some(w), v));
                todo.push((Some(y), b));
            }
            (Node::App(a, b), Some(Node::App(x, y))) => {
                todo.push((Some(x), a));
                todo.push((Some(y), b));
            }
            (Node::Proj(_, _, a), Some(Node::Proj(_, _, x))) => todo.push((Some(x), a)),
            (Node::Pi(a, b) | Node::Lam(a, b), _) => {
                if !origins.contains_key(&translated) { origins.insert(translated, None); }
                todo.push((None, a));
                todo.push((None, b));
            }
            (Node::Let(a, v, b), _) => {
                if !origins.contains_key(&translated) { origins.insert(translated, None); }
                todo.push((None, a));
                todo.push((None, v));
                todo.push((None, b));
            }
            (Node::App(a, b), _) => {
                todo.push((None, a));
                todo.push((None, b));
            }
            (Node::Proj(_, _, a), _) => todo.push((None, a)),
            _ => {}
        }
    }
}

struct Nested {
    params: Vec<Expr>,
    locals: Vec<(Expr, Option<Expr>)>,
    local_binders: Vec<(u32, Expr)>,
    levels: Vec<Level>,
    ps: Vec<Name>,
    np: usize,
    unsafe_: bool,
    inds: Vec<Ind>,
    ctors: Vec<Ctor>,
    mapping: Vec<(Name, Expr)>,
    ctor_mapping: Vec<(Name, Name, Name)>,
    /// The index in `mapping` of each group's first auxiliary: one group per
    /// nested occurrence, holding an auxiliary for each member of its
    /// container's mutual block.
    groups: Vec<usize>,
    next: usize,
    /// Results of `replace`, which do not change once computed: a nested
    /// occurrence met again finds the auxiliary made for it.
    replaced: FxHashMap<Expr, Expr>,
}
impl Nested {
    /// The block's parameters as locals, with no auxiliaries yet.
    fn new(input: &mut Input, inds: &[Ind], ctors: &[Ctor]) -> Result<Self> {
        let np = inds[0].params;
        let ps = inds[0].d.params.clone();
        let levels = input.t.param_levels(&ps);
        let unsafe_ = inds[0].d.unsafe_;
        let context = input.context();
        let store = input.package_store(&context);
        let mut ck = Checker::with_safety(
            std::mem::take(&mut input.t),
            &input.env,
            &context,
            store,
            ps.clone(),
            unsafe_,
        );
        let params = param_locals(&mut ck, inds[0].d.ty, np);
        let locals = ck.en.locals().to_vec();
        let local_binders = ck.en.local_binders.clone();
        (input.t, input.checks) = ck.into_parts();
        let params = params?;
        Ok(Nested {
            params,
            locals,
            local_binders,
            levels,
            ps,
            np,
            unsafe_,
            inds: inds.to_vec(),
            ctors: ctors.to_vec(),
            mapping: Vec::new(),
            ctor_mapping: Vec::new(),
            groups: Vec::new(),
            next: 1,
            replaced: FxHashMap::default(),
        })
    }
    /// Replace the nested occurrences in the constructor types by
    /// auxiliaries, whose constructors are added and replaced in turn.
    fn replace_ctors(&mut self, input: &mut Input) -> Result<()> {
        let mut idx = 0;
        while idx < self.ctors.len() {
            let c = self.ctors[idx].clone();
            // As Lean's nested elimination consumes each constructor's
            // parameters: a missing parameter binder is a parameter count
            // error, before any nested occurrence is examined.
            if pi_arity(&input.t, c.d.ty) < self.params.len() {
                return Err("invalid inductive datatype declaration, incorrect number of parameters".into());
            }
            let ty = self.instantiate_params(input, c.d.ty, &self.params)?;
            let ty = self.replace(input, ty)?;
            self.ctors[idx].d.ty = self.bind(input, ty, false);
            idx += 1;
        }
        Ok(())
    }
    /// Each member key of a group has the same parameter spine. Does a
    /// parameter apply a member of that mutual block to a proper prefix
    /// of the spine? The member's universe instance is unrestricted.
    fn has_own_prefix(t: &Terms, members: &[Name], params: &[Expr]) -> bool {
        for &param in params {
            let (head, prefix) = t.spine(param);
            if let Node::Const(name, _) = t.nodes[head as usize]
                && members.contains(&name)
                && prefix.len() < params.len()
            {
                let mut i = 0;
                while i < prefix.len() && t.same_nested_key(prefix[i], params[i]) {
                    i += 1;
                }
                if i == prefix.len() {
                    return true;
                }
            }
        }
        false
    }
    /// Order the ordinary groups, whose container is not nested itself, so
    /// that each comes after every other ordinary group its auxiliaries'
    /// constructors mention, and reject the block if no such order exists.
    /// Groups are numbered as in `groups`; a group's position in the order is
    /// its rank. Groups of nested containers are exempt.
    fn group_order(&self, input: &Input) -> Result<Vec<usize>> {
        let ngroups = self.groups.len();
        let mut group_of = FxHashMap::default();
        let mut ordinary = Vec::with_capacity(ngroups);
        let mut own_prefix = false;
        let mut g = 0;
        while g < ngroups {
            let end = if g + 1 < ngroups { self.groups[g + 1] } else { self.mapping.len() };
            let mut k = self.groups[g];
            while k < end {
                group_of.insert(self.mapping[k].0, g);
                k += 1;
            }
            let (head, params) = input.t.spine(self.mapping[self.groups[g]].1);
            let Node::Const(container, _) = input.t.nodes[head as usize] else {
                return Err("nested occurrence is not headed by its container".into());
            };
            let Kind::Inductive { nested, all, .. } = &input.env.get(container)?.kind else {
                return Err("nested mutual group is not inductive".into());
            };
            if *nested == 0 && Self::has_own_prefix(&input.t, all, params.as_slice()) {
                own_prefix = true;
            }
            ordinary.push(*nested == 0);
            g += 1;
        }
        // `waiting[g]` counts the edges from `g` to ordinary groups not yet
        // ordered; `users[h]` lists the source group of each edge into `h`.
        let mut waiting = vec![0usize; ngroups];
        let mut users = vec![Vec::new(); ngroups];
        for c in &self.ctors {
            let Some(&from) = group_of.get(&c.induct) else { continue };
            if !ordinary[from] {
                continue;
            }
            let mut todo = vec![c.d.ty];
            let mut seen = FxHashSet::default();
            while let Some(e) = todo.pop() {
                if !seen.insert(e) {
                    continue;
                }
                match input.t.nodes[e as usize] {
                    Node::Const(n, _) => {
                        if let Some(&to) = group_of.get(&n)
                            && to != from
                            && ordinary[to]
                        {
                            waiting[from] += 1;
                            users[to].push(from);
                        }
                    }
                    Node::App(a, b) | Node::Pi(a, b) | Node::Lam(a, b) => {
                        todo.push(a);
                        todo.push(b);
                    }
                    Node::Let(a, b, c) => {
                        todo.push(a);
                        todo.push(b);
                        todo.push(c);
                    }
                    Node::Proj(_, _, a) => todo.push(a),
                    _ => {}
                }
            }
        }
        let mut order = Vec::new();
        let mut g = 0;
        while g < ngroups {
            if ordinary[g] && waiting[g] == 0 {
                order.push(g);
            }
            g += 1;
        }
        let mut at = 0;
        while at < order.len() {
            let h = order[at];
            for &g in &users[h] {
                waiting[g] -= 1;
                if waiting[g] == 0 {
                    order.push(g);
                }
            }
            at += 1;
        }
        if order.len() < ordinary.iter().filter(|&&o| o).count() {
            return Err(format!(
                "invalid nested inductive datatype '{}', its nested occurrences depend on each other in a cycle through their containers",
                input.env.names()[self.inds[0].d.name as usize]
            )
            .into());
        }
        if own_prefix {
            return Err("nested container parameter applies a mutual member to its own parameter prefix".into());
        }
        Ok(order)
    }
    fn set_nested_count(&mut self, nnested: usize) {
        for i in &mut self.inds {
            i.nested = nnested;
        }
    }
    /// The recursor names of the auxiliary block, and for each auxiliary's
    /// recursor the name it is declared under.
    #[allow(clippy::type_complexity)]
    fn recursor_names(
        &self,
        input: &mut Input,
        inds: &[Ind],
        recnames: &[Name],
    ) -> Result<(Vec<Name>, Vec<(Name, Name)>)> {
        let mut auxrecnames = recnames.to_vec();
        let mut recmap = Vec::new();
        for (idx, i) in self.inds[inds.len()..].iter().enumerate() {
            let old = input.env.str_name(i.d.name, "rec");
            let mut suffix = String::from("rec_");
            push_decimal(&mut suffix, (idx + 1) as u64);
            let new = input.env.str_name(inds[0].d.name, &suffix);
            // Fresh in the environment and among the block's own declarations, as the
            // primary recursor names are (`check_recursor_names`).
            if input.env.taken(new)
                || inds.iter().any(|i| i.d.name == new)
                || self.ctors.iter().any(|c| c.d.name == new)
            {
                return Err(Error::structured(crate::error::KernelException::AlreadyDeclared { name: new }, "nested recursor name collision"));
            }
            auxrecnames.push(old);
            recmap.push((old, new));
        }
        Ok((auxrecnames, recmap))
    }
    fn restore_recursors(
        &self,
        input: &mut Input,
        generated: Vec<Decl>,
        recmap: &[(Name, Name)],
    ) -> Result<Vec<Decl>> {
        let mut restored = Vec::new();
        for d in generated {
            restored.push(self.restore_recursor(input, d, recmap)?);
        }
        Ok(restored)
    }
    /// Fully infer each nested occurrence at the block's parameters, with
    /// only the block's formers declared, so every occurrence is well typed
    /// on its own and not only as part of the constructor type it came from.
    fn check_occurrences(&self, input: &mut Input) -> Result<()> {
        let context = input.context();
        let store = input.package_store(&context);
        let mut ck = Checker::with_safety(
            std::mem::take(&mut input.t),
            &input.env,
            &context,
            store,
            self.ps.clone(),
            self.unsafe_,
        );
        ck.en.initialize_locals(self.locals.clone());
        ck.en.local_binders = self.local_binders.clone();
        let mut result = Ok(());
        for &(_, occurrence) in &self.mapping {
            if let Err(error) = ck.infer(occurrence, true) {
                result = Err(error);
                break;
            }
        }
        (input.t, input.checks) = ck.into_parts();
        result
    }
    /// Check the original constructors `ctors` of the block `inds`, at the
    /// saved parameters, with every check of `check_ctor` but positivity.
    fn check_original_ctors(&self, input: &mut Input, inds: &[Ind], ctors: &[Ctor], result: Level) -> Result<()> {
        let names = inds.iter().map(|i| i.d.name).collect::<Vec<_>>();
        let context = input.context();
        let store = input.package_store(&context);
        let mut ck = Checker::with_safety(
            std::mem::take(&mut input.t),
            &input.env,
            &context,
            store,
            self.ps.clone(),
            self.unsafe_,
        );
        let params = match param_locals(&mut ck, inds[0].d.ty, self.np) {
            Ok(params) => params,
            Err(error) => {
                (input.t, input.checks) = ck.into_parts();
                return Err(error);
            }
        };
        let checked = check_ctors(&mut ck, ctors, inds, &params, &self.levels, result, &names, Fields::Restored);
        (input.t, input.checks) = ck.into_parts();
        match checked {
            Ok(_) => Ok(()),
            Err(error) => Err(error),
        }
    }
    fn bind(&self, input: &mut Input, e: Expr, lambda: bool) -> Expr {
        let context = input.context();
        let store = input.package_store(&context);
        let mut ck = Checker::new(
            std::mem::take(&mut input.t),
            &input.env,
            &context,
            store,
            self.ps.clone(),
        );
        ck.en.initialize_locals(self.locals.clone());
        ck.en.local_binders = self.local_binders.clone();
        let e = ck.bind(&self.params, e, lambda);
        (input.t, input.checks) = ck.into_parts();
        e
    }
    fn instantiate_params(&self, input: &mut Input, mut e: Expr, params: &[Expr]) -> Result<Expr> {
        for &p in params {
            let Node::Pi(_, b) = input.t.nodes[e as usize] else {
                return Err("invalid nested inductive datatype, ill-formed declaration".into());
            };
            e = input.t.subst(b, p);
        }
        Ok(e)
    }
    /// Diagnostic binders refer to the corresponding original signature nodes.
    #[cold]
    fn source_error(&self, input: &Input, inds: &[Ind], ctors: &[Ctor], mut error: Error) -> Error {
        let mut origins = FxHashMap::default();
        for translated in &self.inds {
            let mut original = None;
            for i in inds {
                if i.d.name == translated.d.name { original = Some(i.d.ty); break; }
            }
            signature_binder_origins(&input.t, original, translated.d.ty, &mut origins);
        }
        for translated in &self.ctors {
            let mut original = None;
            for c in ctors {
                if c.d.name == translated.d.name { original = Some(c.d.ty); break; }
            }
            signature_binder_origins(&input.t, original, translated.d.ty, &mut origins);
        }
        if let Some(context) = error.local_context_mut() {
            let mut index = 0;
            while index < context.locals.len() {
                if let Some(origin) = context.locals[index].binder_origin {
                    context.locals[index].binder_origin = Some(self.constructor_origin(input, origin));
                }
                if let Some(binder) = context.locals[index].binder {
                    if let Some(original) = origins.get(&binder) { context.locals[index].binder = *original; }
                }
                index += 1;
            }
            let mut index = 0;
            while index < context.bound.len() {
                if let Some(origin) = context.bound[index].binder_origin {
                    context.bound[index].binder_origin = Some(self.constructor_origin(input, origin));
                }
                if let Some(binder) = context.bound[index].binder {
                    if let Some(original) = origins.get(&binder) { context.bound[index].binder = *original; }
                }
                index += 1;
            }
        }
        error.refresh_storage(&input.t, &input.env)
    }
    /// Specialization replaces the container's parameters by the block's;
    /// field positions retain their offset within the original constructor.
    #[cold]
    fn constructor_origin(&self, input: &Input, origin: (Name, u32)) -> (Name, u32) {
        let mut name = origin.0;
        let mut position = origin.1;
        let mut index = 0;
        while index < self.ctor_mapping.len() {
            let (auxiliary, original, _) = self.ctor_mapping[index];
            if auxiliary == origin.0 {
                if let Some(declaration) = input.env.decls().get(&original) {
                    if let Kind::Constructor { params, .. } = declaration.kind {
                        name = original;
                        position = (params + origin.1 as usize - self.np) as u32;
                        break;
                    }
                }
            }
            index += 1;
        }
        (name, position)
    }
    fn replace(&mut self, input: &mut Input, e: Expr) -> Result<Expr> {
        if let Some(&r) = self.replaced.get(&e) {
            return Ok(r);
        }
        let r = self.replace_uncached(input, e)?;
        self.replaced.insert(e, r);
        Ok(r)
    }
    fn replace_uncached(&mut self, input: &mut Input, e: Expr) -> Result<Expr> {
        let (f, args) = input.t.spine(e);
        if let Node::Const(n, us) = input.t.nodes[f as usize].clone()
            && let Some(d) = input.env.decls().get(&n).cloned()
            && let Kind::Inductive { params, all, .. } = &d.kind
        {
            let np = *params;
            let names: Vec<Name> = self.inds.iter().map(|i| i.d.name).collect();
            if args.len() >= np && has_occ_any(&input.t, &input.env, &args[..np], &names) {
                if args[..np].iter().any(|&a| input.t.meta[a as usize].short_bound() > 0) {
                    return Err(format!("invalid nested inductive datatype '{}', nested inductive datatypes parameters cannot contain local variables.", input.env.names()[n as usize]).into());
                }
                let nested = input.t.apps(f, &args[..np]);
                if let Some(&(aux, _)) = self
                    .mapping
                    .iter()
                    .find(|(_, x)| input.t.same_nested_key(*x, nested))
                {
                    let aux = input.t.constant(aux, &self.levels);
                    let aux = input.t.apps(aux, &self.params);
                    return Ok(input.t.apps(aux, &args[np..]));
                }
                self.groups.push(self.mapping.len());
                let mut result = None;
                let mut at = 0;
                while at < all.len() {
                    let j = all[at];
                    let aux = self.add_auxiliary(input, j, &us, &args[..np])?;
                    if j == n {
                        let aux = input.t.constant(aux, &self.levels);
                        let aux = input.t.apps(aux, &self.params);
                        result = Some(input.t.apps(aux, &args[np..]));
                    }
                    at += 1;
                }
                return result.ok_or_else(|| "nested mutual group missing its member".into());
            }
        }
        let node = match input.t.nodes[e as usize].clone() {
            Node::App(a, b) => Node::App(self.replace(input, a)?, self.replace(input, b)?),
            Node::Pi(a, b) => Node::Pi(self.replace(input, a)?, self.replace(input, b)?),
            Node::Lam(a, b) => Node::Lam(self.replace(input, a)?, self.replace(input, b)?),
            Node::Let(a, b, c) => Node::Let(
                self.replace(input, a)?,
                self.replace(input, b)?,
                self.replace(input, c)?,
            ),
            Node::Proj(n, i, a) => Node::Proj(n, i, self.replace(input, a)?),
            n => n,
        };
        Ok(input.t.node(node))
    }
    fn restore_all(
        &self,
        input: &mut Input,
        es: &[Expr],
        recmap: &[(Name, Name)],
    ) -> Result<Vec<Expr>> {
        let mut out = Vec::with_capacity(es.len());
        for &e in es {
            out.push(self.restore(input, e, recmap)?);
        }
        Ok(out)
    }
    /// Add the auxiliary inductive type, and its constructors, that stands
    /// for member `j` of a nested occurrence's group applied to `params`.
    fn add_auxiliary(
        &mut self,
        input: &mut Input,
        j: Name,
        us: &[Level],
        params: &[Expr],
    ) -> Result<Name> {
        let jd = input.env.get(j)?.clone();
        let Kind::Inductive {
            indices, ctors: cs, ..
        } = &jd.kind
        else {
            return Err("nested mutual group is not inductive".into());
        };
        let aux = self.auxiliary_name(input, j);
        let jf = input.t.constant(j, us);
        let nested = input.t.apps(jf, params);
        self.mapping.push((aux, nested));
        let mut ty = copy_levels(&mut input.t, jd.ty, &jd.params, us)?;
        ty = self.instantiate_params(input, ty, params)?;
        ty = self.bind(input, ty, false);
        let mut auxctors = Vec::new();
        for (idx, &cn) in cs.iter().enumerate() {
            auxctors.push(self.add_auxiliary_ctor(input, j, aux, idx, cn, us, params)?);
        }
        self.inds.push(Ind {
            d: Decl {
                name: aux,
                params: self.ps.clone(),
                ty,
                kind: Kind::Axiom,
                unsafe_: self.unsafe_,
                partial: false,
                identity: None,
            },
            params: self.np,
            indices: *indices,
            ctors: auxctors,
            nested: 0,
            recursive: false,
            reflexive: false,
            all: Vec::new(),
        });
        Ok(aux)
    }
    /// Each container's recorded result and index levels, at the universes
    /// of its occurrence, agree with those of its auxiliary.
    fn check_container_levels(&self, input: &mut Input, result: Level, index_levels: &[Level]) -> Result<()> {
        for (aux, occurrence) in &self.mapping {
            let mut head = *occurrence;
            while let Node::App(f, _) = &input.t.nodes[head as usize] {
                head = *f;
            }
            let Node::Const(container, us) = input.t.nodes[head as usize].clone() else {
                return Err("nested occurrence is not headed by its container".into());
            };
            let (level, index, params) = {
                let d = input.env.get(container)?;
                let Kind::Inductive { result, index, .. } = &d.kind else {
                    return Err("nested mutual group is not inductive".into());
                };
                (*result, *index, d.params.clone())
            };
            let level = input.t.subst_level(level, &params, us.as_slice());
            if !input.t.level_eq(level, result) {
                return Err("nested container's universe level differs from its block's".into());
            }
            let position = self.inds.iter().position(|i| i.d.name == *aux).ok_or("missing nested auxiliary")?;
            let index = input.t.subst_level(index, &params, us.as_slice());
            if !input.t.level_eq(index, index_levels[position]) {
                return Err("nested container's index level differs from its auxiliary's".into());
            }
        }
        Ok(())
    }
    /// A fresh name for the auxiliary inductive type standing for `j`.
    fn auxiliary_name(&mut self, input: &mut Input, j: Name) -> Name {
        loop {
            let prefix = input.env.name("_nested");
            let base = input.env.replace_prefix(j, 0, prefix).unwrap();
            let mut suffix = String::from("_");
            push_decimal(&mut suffix, self.next as u64);
            let aux = input.env.append_after(base, &suffix);
            self.next += 1;
            if !input.env.decls().contains_key(&aux) && !self.inds.iter().any(|i| i.d.name == aux) {
                return aux;
            }
        }
    }
    /// Add the constructor of auxiliary `aux` standing for constructor `cn`,
    /// number `idx` of `j`.
    #[allow(clippy::too_many_arguments)]
    fn add_auxiliary_ctor(
        &mut self,
        input: &mut Input,
        j: Name,
        aux: Name,
        idx: usize,
        cn: Name,
        us: &[Level],
        params: &[Expr],
    ) -> Result<Name> {
        let cd = input.env.get(cn)?.clone();
        let an = input
            .env
            .replace_prefix(cn, j, aux)
            .ok_or("constructor is outside inductive namespace")?;
        let mut cty = copy_levels(&mut input.t, cd.ty, &cd.params, us)?;
        cty = self.instantiate_params(input, cty, params)?;
        cty = self.bind(input, cty, false);
        let arity = pi_arity(&input.t, cty);
        if arity < self.np {
            return Err("nested constructor arity".into());
        }
        let d = Decl {
            name: an,
            params: self.ps.clone(),
            ty: cty,
            kind: Kind::Axiom,
            unsafe_: self.unsafe_,
            partial: false,
            identity: None,
        };
        self.ctors.push(Ctor {
            d,
            induct: aux,
            index: idx,
            params: self.np,
            fields: arity - self.np,
        });
        self.ctor_mapping.push((an, cn, aux));
        Ok(an)
    }
    fn restore(&self, input: &mut Input, e: Expr, recmap: &[(Name, Name)]) -> Result<Expr> {
        let (f, args) = input.t.spine(e);
        if let Node::Const(n, us) = input.t.nodes[f as usize].clone() {
            if let Some(&(_, new)) = recmap.iter().find(|(old, _)| *old == n) {
                let nf = input.t.constant(new, &us);
                let args = self.restore_all(input, &args, recmap)?;
                return Ok(input.t.apps(nf, &args));
            }
            let (aux, nf) = if let Some(&(_, base)) = self.mapping.iter().find(|(aux, _)| *aux == n)
            {
                (n, base)
            } else if let Some(&(_, old, aux)) =
                self.ctor_mapping.iter().find(|(an, _, _)| *an == n)
            {
                let base = self
                    .mapping
                    .iter()
                    .find(|(an, _)| *an == aux)
                    .ok_or("missing nested mapping")?
                    .1;
                let (f, args) = input.t.spine(base);
                let Node::Const(_, us) = input.t.nodes[f as usize].clone() else {
                    unreachable!()
                };
                let cf = input.t.constant(old, &us);
                (aux, input.t.apps(cf, &args))
            } else {
                (0, e)
            };
            if aux != 0 {
                if args.len() < self.np {
                    let what = if self.mapping.iter().any(|(name, _)| *name == n) { "type" } else { "constructor" };
                    return Err(format!("failed to restore nested inductive types, auxiliary {what} is not applied to all parameters").into());
                }
                // Mapping values use the global parameters; bind then instantiate with this occurrence's arguments.
                let template = self.bind(input, nf, true);
                let mut nf = template;
                for &a in &args[..self.np] {
                    let Node::Lam(_, body) = input.t.nodes[nf as usize] else {
                        return Err("invalid nested restoration template".into());
                    };
                    let a = self.restore(input, a, recmap)?;
                    nf = input.t.subst(body, a);
                }
                let extra = self.restore_all(input, &args[self.np..], recmap)?;
                return Ok(input.t.apps(nf, &extra));
            }
        }
        let node = match input.t.nodes[e as usize].clone() {
            Node::App(a, b) => Node::App(
                self.restore(input, a, recmap)?,
                self.restore(input, b, recmap)?,
            ),
            Node::Pi(a, b) => Node::Pi(
                self.restore(input, a, recmap)?,
                self.restore(input, b, recmap)?,
            ),
            Node::Lam(a, b) => Node::Lam(
                self.restore(input, a, recmap)?,
                self.restore(input, b, recmap)?,
            ),
            Node::Let(a, b, c) => Node::Let(
                self.restore(input, a, recmap)?,
                self.restore(input, b, recmap)?,
                self.restore(input, c, recmap)?,
            ),
            Node::Proj(n, i, a) => Node::Proj(n, i, self.restore(input, a, recmap)?),
            n => n,
        };
        Ok(input.t.node(node))
    }
    /// Recursor `d` of the auxiliary block with the auxiliary types and
    /// constructors replaced by the nested occurrences they stand for.
    fn restore_recursor(
        &self,
        input: &mut Input,
        d: Decl,
        recmap: &[(Name, Name)],
    ) -> Result<Decl> {
        let name = recmap
            .iter()
            .find(|(old, _)| *old == d.name)
            .map_or(d.name, |(_, new)| *new);
        let ty = self.restore_binders(input, d.ty, recmap)?;
        let Kind::Recursor {
            params,
            indices,
            motives,
            minors,
            rules,
            k,
            induct,
        } = d.kind
        else {
            unreachable!()
        };
        let mut newrules = Vec::new();
        for rule in rules {
            let ctor = self
                .ctor_mapping
                .iter()
                .find(|(aux, _, _)| *aux == rule.ctor)
                .map_or(rule.ctor, |(_, old, _)| *old);
            let rhs = self.restore_binders(input, rule.rhs, recmap)?;
            newrules.push(Rule {
                ctor,
                nfields: rule.nfields,
                rhs,
            });
        }
        let induct =
            self.mapping
                .iter()
                .find(|(aux, _)| *aux == induct)
                .map_or(induct, |(_, e)| {
                    let (f, _) = input.t.head_arity(*e);
                    if let Node::Const(n, _) = input.t.nodes[f as usize] {
                        n
                    } else {
                        unreachable!()
                    }
                });
        Ok(Decl {
            name,
            params: d.params,
            ty,
            kind: Kind::Recursor {
                params,
                indices,
                motives,
                minors,
                rules: newrules,
                k,
                induct,
            },
            unsafe_: d.unsafe_,
            partial: false,
            identity: None,
        })
    }
    fn restore_binders(
        &self,
        input: &mut Input,
        mut e: Expr,
        recmap: &[(Name, Name)],
    ) -> Result<Expr> {
        let lambda = matches!(input.t.nodes[e as usize], Node::Lam(..));
        for &p in &self.params {
            let body = match input.t.nodes[e as usize] {
                Node::Pi(_, b) | Node::Lam(_, b) => b,
                _ => return Err("failed to restore nested inductive types, fewer binders than parameters".into()),
            };
            e = input.t.subst(body, p);
        }
        let e = self.restore(input, e, recmap)?;
        Ok(self.bind(input, e, lambda))
    }
}
/// Check the type and rule right-hand sides of a restored recursor.
fn check_restored(input: &mut Input, d: &Decl) -> Result<()> {
    let context = input.context();
    let store = input.package_store(&context);
    let mut ck = Checker::with_safety(
        std::mem::take(&mut input.t),
        &input.env,
        &context,
        store,
        d.params.clone(),
        d.unsafe_,
    );
    let r = restored_types(&mut ck, d);
    (input.t, input.checks) = ck.into_parts();
    r
}
fn restored_types(ck: &mut Checker<'_>, d: &Decl) -> Result<()> {
    ck.infer_sort(d.ty, true)?;
    if let Kind::Recursor { rules, .. } = &d.kind {
        for rule in rules {
            ck.infer(rule.rhs, true)?;
        }
    }
    Ok(())
}
/// The nested block's auxiliary generation, on the declarations `with_saved_decls` restores: the generated block, its
/// container levels checked, its recursors restored to the original block's names.
fn generate_auxiliary(
    input: &mut Input,
    nested: &Nested,
    inds: &[Ind],
    ctors: &[Ctor],
    auxrecnames: &[Name],
    recmap: &[(Name, Name)],
) -> Result<(bool, bool, Level, Vec<Level>, Vec<Decl>)> {
    let (generated, recursive, reflexive, result, index_levels) =
        generate(input, &nested.inds, &nested.ctors, auxrecnames)
            .map_err(|error| nested.source_error(input, inds, ctors, error))?;
    nested.check_container_levels(input, result, &index_levels)?;
    let index_levels = index_levels[..inds.len()].to_vec();
    let restored = nested.restore_recursors(input, generated, recmap)
        .map_err(|error| generation_error(input, &nested.inds, &nested.ctors, auxrecnames, error))?;
    Ok((recursive, reflexive, result, index_levels, restored))
}
fn generate_nested(
    input: &mut Input,
    inds: &[Ind],
    ctors: &[Ctor],
    recnames: &[Name],
    records: &BlockRecords,
) -> Result<(Vec<Decl>, bool, bool, usize, Level, Vec<Level>)> {
    let mut nested = Nested::new(input, inds, ctors)?;
    nested.replace_ctors(input)?;
    nested.group_order(input)?;
    let nnested = nested.mapping.len();
    if let BlockRecords::Export(_) = records {
        if inds.iter().any(|i| i.nested != nnested) {
            return Err("nested inductive count mismatch".into());
        }
    }
    if nnested == 0 {
        let (generated, recursive, reflexive, result, index_levels) =
            generate(input, inds, ctors, recnames)?;
        return Ok((generated, recursive, reflexive, nnested, result, index_levels));
    }
    nested.set_nested_count(nnested);
    let (auxrecnames, recmap) = nested.recursor_names(input, inds, recnames)?;
    // The declarations are saved while the auxiliary block is generated and restored once its recursors are; on an
    // error they stay as generation left them, as the error reports.
    let (recursive, reflexive, result, index_levels, restored) =
        input.with_saved_decls(|input| generate_auxiliary(input, &nested, inds, ctors, &auxrecnames, &recmap))?;
    // Check the original constructors, including their nested parameters,
    // with only the group's formers declared, so they cannot mention the
    // group's constructors or recursors.
    input.checks.reset_keeping_verdicts();
    declare_inductives(input, inds, recursive, result, &index_levels)
        .map_err(|error| package_error(input, inds, ctors, &restored, error))?;
    nested.check_original_ctors(input, inds, ctors, result)
        .map_err(|error| package_error(input, inds, ctors, &restored, error))?;
    nested.check_occurrences(input)
        .map_err(|error| package_error(input, inds, ctors, &restored, error))?;
    declare_constructors(input, ctors, inds[0].params)
        .map_err(|error| package_error(input, inds, ctors, &restored, error))?;
    let known = input.context().known();
    dependencies::check(input, known, inds, ctors, &restored)
        .map_err(|error| package_error(input, inds, ctors, &restored, error))?;
    declare(input, &without_rules(&restored))
        .map_err(|error| package_error(input, inds, ctors, &restored, error))?;
    check_all_restored(input, &restored)
        .map_err(|error| package_error(input, inds, ctors, &restored, error))?;
    check_computation_rules(input, &restored)
        .map_err(|error| package_error(input, inds, ctors, &restored, error))?;
    install_rules(input, &restored);
    Ok((restored, recursive, reflexive, nnested, result, index_levels))
}
/// Publish the metadata derived from the checked constructor expansion.
fn install_inductive_metadata(
    input: &mut Input,
    inds: &[Ind],
    recursive: bool,
    reflexive: bool,
    nested: usize,
    result: Level,
    index_levels: &[Level],
) {
    for (i, &index) in inds.iter().zip(index_levels) {
        let mut d = i.d.clone();
        d.kind = Kind::Inductive {
            params: i.params,
            indices: i.indices,
            ctors: i.ctors.clone(),
            all: i.all.clone(),
            recursive,
            reflexive,
            nested,
            result,
            index,
        };
        d.identity = Some(std::sync::Arc::new(Identity::Inductive {
            params: i.params,
            indices: i.indices,
            ctors: i.ctors.clone(),
            all: i.all.clone(),
            recursive,
            reflexive,
            nested,
            unsafe_: i.d.unsafe_,
        }));
        replace(input, d);
    }
}
/// Install the original inductive signatures for restored nested recursors.
fn declare_inductives(
    input: &mut Input,
    inds: &[Ind],
    recursive: bool,
    result: Level,
    index_levels: &[Level],
) -> Result<()> {
    let names = inds.iter().map(|i| i.d.name).collect::<Vec<_>>();
    for (i, &index) in inds.iter().zip(index_levels) {
        let mut d = i.d.clone();
        d.identity = Some(std::sync::Arc::new(Identity::Inductive {
            params: i.params, indices: i.indices, ctors: i.ctors.clone(), all: i.all.clone(),
            nested: i.nested, recursive: i.recursive, reflexive: i.reflexive, unsafe_: i.d.unsafe_,
        }));
        d.kind = Kind::Inductive {
            params: inds[0].params,
            indices: i.indices,
            ctors: i.ctors.clone(),
            recursive,
            reflexive: i.reflexive,
            nested: i.nested,
            all: names.clone(),
            result,
            index,
        };
        input.env.insert(d)?;
    }
    Ok(())
}
fn declare_constructors(input: &mut Input, ctors: &[Ctor], np: usize) -> Result<()> {
    for c in ctors {
        let mut d = c.d.clone();
        d.kind = Kind::Constructor {
            induct: c.induct,
            params: np,
            fields: c.fields,
        };
        input.env.insert(d)?;
    }
    Ok(())
}
fn declare(input: &mut Input, decls: &[Decl]) -> Result<()> {
    for d in decls {
        input.env.insert(d.clone())?;
    }
    Ok(())
}
fn check_all_restored(input: &mut Input, restored: &[Decl]) -> Result<()> {
    for d in restored {
        check_restored(input, d)?;
    }
    Ok(())
}
#[cfg(test)]
mod tests {
    use crate::nbe::Store;
    use super::*;
    use crate::declaration::{Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature};
    use std::num::NonZeroUsize;

    /// Check a fixture of `tests/nested/`, made by its `Nest.lean`, which also
    /// prints Lean 4.35.0's kernel verdict on each.
    fn check(source: &str) -> Result<()> {
        Input::new(NonZeroUsize::MIN).read(source.as_bytes(), None)
    }

    fn rejected(source: &str, message: &str) {
        let error = check(source).unwrap_err().to_string();
        assert!(error.contains(message), "{error}");
    }

    const META: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"5045d0056413266e57c625dcd7c365b10e377c52","version":"4.34.1"}}}"#;

    /// The level `l` of `input` as a tree of parameter names, for comparing levels across interning orders.
    fn shape(input: &Input, l: Level) -> String {
        let levels = &input.t.u.levels;
        assert!((l as usize) < levels.len(), "level handle {l} beyond the level store's {}", levels.len());
        match levels[l as usize] {
            crate::term::Univ::Zero => "0".into(),
            crate::term::Univ::Param(n) => input.env.names()[n as usize].to_string(),
            crate::term::Univ::Succ(a) => format!("({} + 1)", shape(input, a)),
            crate::term::Univ::Max(a, b) => format!("max {} {}", shape(input, a), shape(input, b)),
            crate::term::Univ::IMax(a, b) => format!("imax {} {}", shape(input, a), shape(input, b)),
        }
    }

    /// An exported inductive's installed result level is a level of the store after its record: `I.{u, v} : Wrap.{u, v}`
    /// with `Wrap.{a, b} := Sort (max a b)` has the result `max u v`, which no record interned before `I`'s, and a level
    /// record after it takes the next free handle.
    #[test]
    fn an_exported_inductives_result_level_outlives_its_record() {
        let source = [META,
            r#"{"in":1,"str":{"pre":0,"str":"Wrap"}}"#, r#"{"in":2,"str":{"pre":0,"str":"a"}}"#, r#"{"in":3,"str":{"pre":0,"str":"b"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"I"}}"#, r#"{"in":5,"str":{"pre":0,"str":"u"}}"#, r#"{"in":6,"str":{"pre":0,"str":"v"}}"#,
            r#"{"in":7,"str":{"pre":4,"str":"mk"}}"#, r#"{"in":8,"str":{"pre":4,"str":"rec"}}"#, r#"{"in":9,"str":{"pre":0,"str":"w"}}"#,
            r#"{"in":10,"str":{"pre":0,"str":"motive"}}"#, r#"{"in":11,"str":{"pre":0,"str":"t"}}"#, r#"{"in":12,"str":{"pre":0,"str":"h"}}"#,
            r#"{"il":1,"param":2}"#, r#"{"il":2,"param":3}"#, r#"{"il":3,"max":[1,2]}"#, r#"{"il":4,"succ":3}"#,
            r#"{"il":5,"param":5}"#, r#"{"il":6,"param":6}"#, r#"{"il":7,"param":9}"#,
            r#"{"ie":0,"sort":4}"#, r#"{"ie":1,"sort":3}"#,
            r#"{"def":{"all":[1],"hints":"abbrev","levelParams":[2,3],"name":1,"safety":"safe","type":0,"value":1}}"#,
            r#"{"ie":2,"const":{"name":1,"us":[5,6]}}"#, r#"{"ie":3,"const":{"name":4,"us":[5,6]}}"#,
            r#"{"ie":4,"sort":7}"#, r#"{"ie":5,"forallE":{"name":11,"type":3,"body":4,"binderInfo":"default"}}"#,
            r#"{"ie":6,"const":{"name":7,"us":[5,6]}}"#, r#"{"bvar":0,"ie":7}"#, r#"{"ie":8,"app":{"fn":7,"arg":6}}"#,
            r#"{"bvar":2,"ie":9}"#, r#"{"bvar":0,"ie":10}"#, r#"{"ie":11,"app":{"fn":9,"arg":10}}"#,
            r#"{"ie":12,"forallE":{"name":11,"type":3,"body":11,"binderInfo":"default"}}"#,
            r#"{"ie":13,"forallE":{"name":12,"type":8,"body":12,"binderInfo":"default"}}"#,
            r#"{"ie":14,"forallE":{"name":10,"type":5,"body":13,"binderInfo":"implicit"}}"#,
            r#"{"ie":15,"lam":{"name":12,"type":8,"body":10,"binderInfo":"default"}}"#,
            r#"{"ie":16,"lam":{"name":10,"type":5,"body":15,"binderInfo":"implicit"}}"#,
            r#"{"inductive":{"ctors":[{"cidx":0,"induct":4,"isUnsafe":false,"levelParams":[5,6],"name":7,"numFields":0,"numParams":0,"type":3}],"recs":[{"all":[4],"isUnsafe":false,"k":false,"levelParams":[9,5,6],"name":8,"numIndices":0,"numMinors":1,"numMotives":1,"numParams":0,"rules":[{"ctor":7,"nfields":0,"rhs":16}],"type":14}],"types":[{"all":[4],"ctors":[7],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[5,6],"name":4,"numIndices":0,"numNested":0,"numParams":0,"type":2}]}}"#,
            r#"{"il":8,"succ":0}"#,
        ].join("\n") + "\n";
        let mut input = Input::new(NonZeroUsize::MIN);
        input.read(source.as_bytes(), None).unwrap();
        let i = input.env.name_map()["I"];
        let Kind::Inductive { result, .. } = input.env.get(i).unwrap().kind else { panic!("I is an inductive") };
        assert_eq!(shape(&input, result), "max u v");
    }

    /// An exported inductive's installed index level is a level of the store after its record: `J.{u, v} : Sort u →
    /// Sort v → Prop` has the index level `max (u + 1) (v + 1)`, which no record interned.
    #[test]
    fn an_exported_inductives_index_level_outlives_its_record() {
        let source = [META,
            r#"{"in":1,"str":{"pre":0,"str":"J"}}"#, r#"{"in":2,"str":{"pre":0,"str":"u"}}"#, r#"{"in":3,"str":{"pre":0,"str":"v"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"x"}}"#, r#"{"in":5,"str":{"pre":0,"str":"y"}}"#, r#"{"in":6,"str":{"pre":1,"str":"rec"}}"#,
            r#"{"in":7,"str":{"pre":0,"str":"w"}}"#, r#"{"in":8,"str":{"pre":0,"str":"motive"}}"#, r#"{"in":9,"str":{"pre":0,"str":"t"}}"#,
            r#"{"il":1,"param":2}"#, r#"{"il":2,"param":3}"#, r#"{"il":3,"param":7}"#,
            r#"{"ie":0,"sort":1}"#, r#"{"ie":1,"sort":2}"#, r#"{"ie":2,"sort":0}"#,
            r#"{"ie":3,"forallE":{"name":5,"type":1,"body":2,"binderInfo":"default"}}"#,
            r#"{"ie":4,"forallE":{"name":4,"type":0,"body":3,"binderInfo":"default"}}"#,
            r#"{"ie":5,"const":{"name":1,"us":[1,2]}}"#, r#"{"bvar":1,"ie":6}"#, r#"{"bvar":0,"ie":7}"#,
            r#"{"ie":8,"app":{"fn":5,"arg":6}}"#, r#"{"ie":9,"app":{"fn":8,"arg":7}}"#, r#"{"ie":10,"sort":3}"#,
            r#"{"ie":11,"forallE":{"name":9,"type":9,"body":10,"binderInfo":"default"}}"#,
            r#"{"ie":12,"forallE":{"name":5,"type":1,"body":11,"binderInfo":"default"}}"#,
            r#"{"ie":13,"forallE":{"name":4,"type":0,"body":12,"binderInfo":"default"}}"#,
            r#"{"bvar":3,"ie":14}"#, r#"{"bvar":2,"ie":15}"#, r#"{"ie":16,"app":{"fn":14,"arg":15}}"#,
            r#"{"ie":17,"app":{"fn":16,"arg":6}}"#, r#"{"ie":18,"app":{"fn":17,"arg":7}}"#,
            r#"{"ie":19,"forallE":{"name":9,"type":9,"body":18,"binderInfo":"default"}}"#,
            r#"{"ie":20,"forallE":{"name":5,"type":1,"body":19,"binderInfo":"default"}}"#,
            r#"{"ie":21,"forallE":{"name":4,"type":0,"body":20,"binderInfo":"default"}}"#,
            r#"{"ie":22,"forallE":{"name":8,"type":13,"body":21,"binderInfo":"implicit"}}"#,
            r#"{"inductive":{"ctors":[],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[7,2,3],"name":6,"numIndices":2,"numMinors":0,"numMotives":1,"numParams":0,"rules":[],"type":22}],"types":[{"all":[1],"ctors":[],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[2,3],"name":1,"numIndices":2,"numNested":0,"numParams":0,"type":4}]}}"#,
            r#"{"il":4,"succ":0}"#,
        ].join("\n") + "\n";
        let mut input = Input::new(NonZeroUsize::MIN);
        input.read(source.as_bytes(), None).unwrap();
        let j = input.env.name_map()["J"];
        let Kind::Inductive { index, .. } = input.env.get(j).unwrap().kind else { panic!("J is an inductive") };
        assert_eq!(shape(&input, index), "max (u + 1) (v + 1)");
    }

    #[test]
    fn former_installation_requires_a_stored_result_universe() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let name = input.env.name("Empty");
        let result = input.t.succ(0);
        let ty = input.t.node(Node::Sort(result));
        let d = Signature { name, params: vec![], ty }
            .into_decl(&input, Kind::Axiom, false, false)
            .unwrap();
        let inds = [Ind {
            d,
            params: 0,
            indices: 0,
            ctors: vec![],
            nested: 0,
            recursive: false,
            reflexive: false,
            all: vec![name],
        }];

        let error = declare_checked_inductives(&mut input, &inds, &[], &[name], false, u32::MAX, &[0])
            .unwrap_err();
        assert!(error.to_string().contains("missing inductive result universe"), "{error}");
        assert!(input.env.get(name).is_err());

        declare_checked_inductives(&mut input, &inds, &[], &[name], false, result, &[0]).unwrap();
        assert!(matches!(input.env.get(name).unwrap().kind, Kind::Inductive { result: stored, .. } if stored == result));
    }

    #[test]
    fn typed_recursor_reaches_index_domain_through_an_alias() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let domain = input.env.name("Domain");
        let alias = input.env.name("Arity");
        let family = input.env.name("Indexed");
        let one = input.t.succ(0);
        let two = input.t.succ(one);
        let type_zero = input.t.node(Node::Sort(one));
        let type_one = input.t.node(Node::Sort(two));
        let signature = |name, ty| Signature { name, ty, params: vec![] };
        input.declare(Declaration::Axiom {
            signature: signature(domain, type_zero),
            unsafe_: false,
        }).unwrap();
        let domain_ref = input.t.constant(domain, &[]);
        let arity = input.t.node(Node::Pi(domain_ref, type_zero));
        input.declare(Declaration::Definition {
            signature: signature(alias, type_one),
            value: arity,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        }).unwrap();
        let alias_ref = input.t.constant(alias, &[]);
        input.declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: signature(family, alias_ref),
                indices: 1,
                constructors: vec![],
                unsafe_: false,
            }],
        })).unwrap();
        input.flush().unwrap();
        let rec = input.env.str_name(family, "rec");
        let ty = input.env.get(rec).unwrap().ty;
        assert!(has_occ(&input.t, &input.env, ty, &[domain]));
    }

    fn negative_block(input: &mut Input, unsafe_: bool) -> InductiveBlock {
        let name = input.env.name("Negative");
        let ctor = input.env.str_name(name, "mk");
        let one = input.t.succ(0);
        let ty = input.t.node(Node::Sort(one));
        let family = input.t.constant(name, &[]);
        let field = input.t.node(Node::Pi(family, family));
        let ctor_ty = input.t.node(Node::Pi(field, family));
        InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature {
                    name,
                    params: vec![],
                    ty,
                },
                indices: 0,
                constructors: vec![Constructor {
                    signature: Signature {
                        name: ctor,
                        params: vec![],
                        ty: ctor_ty,
                    },
                    fields: 1,
                    unsafe_,
                }],
                unsafe_,
            }],
        }
    }

    #[test]
    fn negative_constructor_fields_get_induction_hypotheses_in_unsafe_blocks() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let block = negative_block(&mut input, false);
        let error = input.declare(Declaration::Inductive(block)).unwrap_err();
        assert!(error.to_string().contains("non positive occurrence"), "{error}");

        let mut input = Input::new(NonZeroUsize::MIN);
        let block = negative_block(&mut input, true);
        input.declare(Declaration::Inductive(block)).unwrap();
        for name in ["Negative", "Negative.mk", "Negative.rec"] {
            assert!(input.env.get(input.env.name_map()[name]).unwrap().unsafe_);
        }
        let rec = input.env.name_map()["Negative.rec"];
        let Kind::Recursor { rules, .. } = &input.env.get(rec).unwrap().kind else {
            panic!("expected a generated recursor");
        };
        assert!(has_occ(&input.t, &input.env, rules[0].rhs, &[rec]));
    }

    #[test]
    fn a_safe_definition_cannot_use_an_unsafe_constructor() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let block = negative_block(&mut input, true);
        input.declare(Declaration::Inductive(block)).unwrap();
        let ctor = input.env.name_map()["Negative.mk"];
        let value = input.t.constant(ctor, &[]);
        let ty = input.t.node(Node::Sort(0));
        let name = input.env.name("SafeUse");
        input
            .declare(Declaration::Definition {
                signature: Signature {
                    name,
                    params: vec![],
                    ty,
                },
                value,
                hints: Hints::Abbrev,
                safety: Safety::Safe,
            })
            .unwrap();
        let error = input.flush().unwrap_err();
        assert!(error.to_string().contains("it uses unsafe declaration 'Negative.mk'"), "{error}");
    }

    #[test]
    fn unsafe_blocks_still_check_constructor_types_and_results() {
        for (bad_result, message) in [
            (false, "universe level of type_of"),
            (true, "invalid return type"),
        ] {
            let mut input = Input::new(NonZeroUsize::MIN);
            let mut block = negative_block(&mut input, true);
            let datatype = &mut block.types[0];
            let ctor = &mut datatype.constructors[0];
            let Node::Pi(field, family) = input.t.nodes[ctor.signature.ty as usize] else {
                unreachable!()
            };
            let ty = datatype.signature.ty;
            ctor.signature.ty = if bad_result {
                input.t.node(Node::Pi(field, ty))
            } else {
                input.t.node(Node::Pi(ty, family))
            };
            let error = input.declare(Declaration::Inductive(block)).unwrap_err();
            assert!(error.to_string().contains(message), "{error}");
        }
    }

    #[test]
    fn typed_constructor_safety_must_match_its_block() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let mut block = negative_block(&mut input, true);
        block.types[0].constructors[0].unsafe_ = false;
        let error = input.declare(Declaration::Inductive(block)).unwrap_err();
        assert!(error.to_string().contains("inconsistent inductive block safety"), "{error}");
    }

    #[test]
    fn exported_member_and_recursor_safety_must_match_their_block() {
        let ml_list = include_str!("../tests/unsafe-inductive/ml-list.ndjson");
        let mutual = include_str!("../tests/unsafe-inductive/mutual-tree.ndjson");
        let flag = r#""isUnsafe":true"#;
        for (source, flag_pos) in [
            (ml_list, ml_list.match_indices(flag).nth(1).unwrap().0),
            (ml_list, ml_list.rfind(flag).unwrap()),
            (mutual, mutual.match_indices(flag).nth(1).unwrap().0),
        ] {
            let mut mixed = source.to_string();
            mixed.replace_range(flag_pos..flag_pos + flag.len(), r#""isUnsafe":false"#);
            rejected(&mixed, "inconsistent inductive block safety");
        }
    }

    #[test]
    fn nested_auxiliary_recursors_inherit_the_blocks_safety() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let source = include_bytes!("../tests/unsafe-inductive/mutual-tree.ndjson");
        input.read(source.as_slice(), None).unwrap();
        for name in ["GoalUnsafe.rec_1", "GoalUnsafe.rec_2", "GoalUnsafe.rec_3"] {
            let decl = input.env.get(input.env.name_map()[name]).unwrap();
            assert!(decl.unsafe_);
            assert!(matches!(decl.kind, Kind::Recursor { .. }));
        }
    }

    #[test]
    fn unsafe_compound_inferences_are_scoped_to_unsafe_checkers() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let block = negative_block(&mut input, true);
        let ty = block.types[0].constructors[0].signature.ty;
        input.declare(Declaration::Inductive(block)).unwrap();
        let terms = std::mem::take(&mut input.t);
        let mut ck = Checker::with_safety(terms, &input.env, &crate::synthetic::Context::LIVE, Store::default(), vec![], true);
        ck.infer_sort(ty, true).unwrap();

        let (terms, store) = ck.into_parts();
        let mut ck = Checker::new(terms, &input.env, &crate::synthetic::Context::LIVE, store, vec![]);
        let error = ck.infer_sort(ty, true).unwrap_err();
        assert!(error.to_string().contains("it uses unsafe declaration 'Negative'"), "{error}");
    }

    /// A constructor named as the block's first auxiliary recursor (`T.rec_1`) is refused before the block's
    /// recursors are generated.
    #[test]
    fn auxiliary_recursor_names_are_fresh_among_the_blocks_declarations() {
        let renamed = include_str!("../tests/nested/nested-phantom-identity.ndjson")
            .replace(r#"{"in":11,"str":{"pre":10,"str":"z"}}"#, r#"{"in":11,"str":{"pre":10,"str":"rec_1"}}"#);
        rejected(&renamed, "nested recursor name collision");
    }

    #[test]
    fn ordinary_declarations_cannot_use_the_reserved_nested_root() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let nested = input.env.name("_nested");
        let name = input.env.str_name(nested, "C_1");
        let ty = input.t.node(Node::Sort(0));
        let error = input.declare(Declaration::Axiom { signature: Signature { name, params: vec![], ty }, unsafe_: false })
            .unwrap_err().to_string();
        assert!(error.contains("it uses the reserved prefix '_nested'"), "{error}");
    }

    #[test]
    fn block_members_cannot_use_the_reserved_nested_root() {
        rejected(
            include_str!("../tests/nested/nested-reserved-member-name.ndjson"),
            "it uses the reserved prefix '_nested'",
        );
    }

    #[test]
    fn nested_parameters_are_checked_without_the_block_recursors() {
        rejected(
            include_str!("../tests/nested/nested-phantom-illtyped-parameter.ndjson"),
            "function type expected",
        );
        // The recursor signature itself mentions the block's constructor.
        rejected(
            include_str!("../tests/nested/nested-phantom-mentions-recursor.ndjson"),
            "unknown constant T.mk",
        );
        // Lean rejects the mismatch but accepts the matching iota case.
        for source in [
            include_str!("../tests/nested/nested-phantom-recursor-iota-mismatch.ndjson"),
            include_str!("../tests/nested/nested-phantom-recursor-iota.ndjson"),
        ] {
            rejected(source, "unknown constant T.rec");
        }
    }

    #[test]
    fn nested_parameters_are_checked_without_the_block_constructors() {
        rejected(
            include_str!("../tests/nested/nested-phantom-mentions-constructor.ndjson"),
            "unknown constant T.s",
        );
        check(include_str!("../tests/nested/nested-phantom-identity.ndjson")).unwrap();
    }

    /// `N : Type` with `z : N` and `s : N → N`, and an `N.rec` record of
    /// the wrong universe arity: the block fails after its recursor is
    /// generated, which keeps the generated terms.
    const NAT_LIKE: &str = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"N"}}
{"in":2,"str":{"pre":1,"str":"z"}}
{"in":3,"str":{"pre":1,"str":"s"}}
{"il":1,"succ":0}
{"ie":0,"sort":1}
{"ie":1,"const":{"name":1,"us":[]}}
{"in":4,"str":{"pre":1,"str":"rec"}}
{"ie":2,"forallE":{"name":0,"type":1,"body":1,"binderInfo":"default"}}
{"inductive":{"types":[{"name":1,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1],"ctors":[2,3],"numNested":0,"isRec":true,"isUnsafe":false,"isReflexive":false}],"ctors":[{"name":2,"levelParams":[],"type":1,"induct":1,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false},{"name":3,"levelParams":[],"type":2,"induct":1,"cidx":1,"numParams":0,"numFields":1,"isUnsafe":false}],"recs":[{"name":4,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"numMotives":1,"numMinors":2,"all":[1],"k":false,"rules":[],"isUnsafe":false}]}}
"#;

    #[test]
    fn supplied_recursor_failure_retains_provisional_installation_order() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let error = input.read(NAT_LIKE.as_bytes(), None).unwrap_err();
        let constants = error.provisional_constants();
        let names = constants.iter().map(|d| &*input.env.names()[d.name as usize]).collect::<Vec<_>>();
        assert_eq!(names, ["N", "N.z", "N.s", "N.rec"]);
        for constant in constants {
            let installed = input.env.decls().get(&constant.name).unwrap();
            assert_eq!(constant.params, installed.params);
            assert_eq!(constant.ty, installed.ty);
        }
        assert_eq!(constants[3].params.len(), 1);
    }

    #[test]
    fn rules_are_checked_without_reducing_by_their_own_recursor() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let error = input.read(NAT_LIKE.as_bytes(), None).unwrap_err();
        assert!(error.to_string().contains("universe arity"), "{error}");
        let n = input.env.name_map()["N"];
        let z = input.env.name_map()["N.z"];
        let s = input.env.name_map()["N.s"];
        let rec = input.env.name_map()["N.rec"];
        let mut d = input.env.get(rec).unwrap().clone();
        let u = input.t.level(Univ::Param(d.params[0]));
        let sort_u = input.t.node(Node::Sort(u));
        let large = input.t.level(Univ::Succ(u));
        let Kind::Recursor { rules, .. } = &mut d.kind else {
            panic!("recursor expected");
        };
        let rule = rules.iter_mut().find(|r| r.ctor == s).unwrap();
        // The rule `fun motive hz hs n => hs n ih` becomes
        // `fun motive hz hs n => (fun (x : R) => x) (hs n ih)`, where
        // `R := N.rec (fun _ => Sort u) (motive (N.s n)) (fun _ ih => ih) N.z`
        // is `motive (N.s n)` only by `N.rec`'s rule for `N.z`.
        let mut domains = Vec::new();
        let mut body = rule.rhs;
        for _ in 0..4 {
            let Node::Lam(a, b) = input.t.nodes[body as usize] else {
                panic!("rule binder expected");
            };
            domains.push(a);
            body = b;
        }
        let t = &mut input.t;
        let ty = t.constant(n, &[]);
        let motive = t.node(Node::Lam(ty, sort_u));
        let var = |t: &mut Terms, i| t.node(Node::Bound(i));
        let (n0, m3) = (var(t, 0), var(t, 3));
        let succ = t.constant(s, &[]);
        let succ_n = t.app(succ, n0);
        let minor_z = t.app(m3, succ_n);
        let ih = var(t, 0);
        let minor_s = t.node(Node::Lam(sort_u, ih));
        let minor_s = t.node(Node::Lam(ty, minor_s));
        let zero = t.constant(z, &[]);
        let r = t.constant(rec, &[large]);
        let r = t.apps(r, &[motive, minor_z, minor_s, zero]);
        let x = var(t, 0);
        let cast = t.node(Node::Lam(r, x));
        let mut rhs = t.app(cast, body);
        for &a in domains.iter().rev() {
            rhs = t.node(Node::Lam(a, rhs));
        }
        rule.rhs = rhs;
        let recs = [d];
        // The rewritten rule preserves types when its recursor reduces by
        // the block's rules, and not under the rule-free recursor.
        replace(&mut input, recs[0].clone());
        input.checks = Store::default();
        check_computation_rules(&mut input, &recs).unwrap();
        replace(&mut input, without_rules(&recs).remove(0));
        input.checks = Store::default();
        let error = check_computation_rules(&mut input, &recs).unwrap_err().to_string();
        assert!(error.contains("mismatch"), "{error}");
    }

    /// A definition by `N.rec`, which the stream's `N` package leaves out.
    const OMITTED_RECURSOR: &str = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"N"}}
{"in":2,"str":{"pre":1,"str":"z"}}
{"in":3,"str":{"pre":1,"str":"s"}}
{"il":1,"succ":0}
{"ie":0,"sort":1}
{"ie":1,"const":{"name":1,"us":[]}}
{"ie":2,"forallE":{"name":0,"type":1,"body":1,"binderInfo":"default"}}
{"inductive":{"types":[{"name":1,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1],"ctors":[2,3],"numNested":0,"isRec":true,"isUnsafe":false,"isReflexive":false}],"ctors":[{"name":2,"levelParams":[],"type":1,"induct":1,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false},{"name":3,"levelParams":[],"type":2,"induct":1,"cidx":1,"numParams":0,"numFields":1,"isUnsafe":false}],"recs":[]}}
{"in":4,"str":{"pre":1,"str":"rec"}}
{"in":5,"str":{"pre":0,"str":"f"}}
{"il":2,"succ":1}
{"ie":3,"sort":2}
{"ie":4,"lam":{"name":0,"type":1,"body":0,"binderInfo":"default"}}
{"ie":5,"const":{"name":4,"us":[2]}}
{"ie":6,"app":{"fn":5,"arg":4}}
{"ie":7,"app":{"fn":6,"arg":1}}
{"ie":8,"bvar":0}
{"ie":9,"lam":{"name":0,"type":0,"body":8,"binderInfo":"default"}}
{"ie":10,"lam":{"name":0,"type":1,"body":9,"binderInfo":"default"}}
{"ie":11,"app":{"fn":7,"arg":10}}
{"ie":12,"forallE":{"name":0,"type":1,"body":0,"binderInfo":"default"}}
{"def":{"name":5,"levelParams":[],"type":12,"value":11,"hints":"opaque","safety":"safe","all":[5]}}
"#;

    #[test]
    fn an_omitted_recursor_is_not_declared() {
        rejected(OMITTED_RECURSOR, "unknown constant N.rec");
    }

    /// Declare the axiom `name : Prop`.
    fn declare_axiom(input: &mut Input, name: Name) -> Result<()> {
        let ty = input.t.node(Node::Sort(0));
        input.declare(Declaration::Axiom { signature: Signature { name, params: vec![], ty }, unsafe_: false })
    }

    #[test]
    fn an_omitted_recursor_name_stays_reserved_while_its_block_is_installed() {
        let block = &OMITTED_RECURSOR[..OMITTED_RECURSOR.find(r#"{"in":4,"#).unwrap()];
        let mut input = Input::new(NonZeroUsize::MIN);
        let n = input.env.name("N");
        let rec = input.env.str_name(n, "rec");
        let checkpoint = input.checkpoint().unwrap();
        input.read(block.as_bytes(), None).unwrap();
        let error = declare_axiom(&mut input, rec).unwrap_err().to_string();
        assert!(error.contains("duplicate declaration N.rec"), "{error}");
        input.rollback(checkpoint).unwrap();
        declare_axiom(&mut input, rec).unwrap();
    }

    #[test]
    fn an_omitted_auxiliary_recursor_name_stays_reserved() {
        let mut input = Input::new(NonZeroUsize::MIN);
        input.read(include_str!("../tests/nested/nested-phantom-identity.ndjson").as_bytes(), None).unwrap();
        let t = input.env.name("T");
        let (first, second) = (input.env.str_name(t, "rec_1"), input.env.str_name(t, "rec_2"));
        // The block has one auxiliary.
        declare_axiom(&mut input, second).unwrap();
        let error = declare_axiom(&mut input, first).unwrap_err().to_string();
        assert!(error.contains("duplicate declaration T.rec_1"), "{error}");
    }

    /// A supplied `Eq.rec` declaring universe parameters `rogue_rec_v` and
    /// `rogue_rec_w` while its terms mention `u` and `u_1`, the generated
    /// recursor's.
    const UNIVERSE_CAPTURE: &str =
        include_str!("../verification/counterexamples/recursor-universe-parameter-capture.ndjson");

    /// `T.rec` with the supplied rule `fun motive mk => (fun (_ : k) => mk) Bool.true`, where the safe
    /// definition `k : Type := (fun (_ : Prop) => Bool) ax` reads the unapproved axiom `ax`.
    const SUPPLIED_EXCLUDED_RHS: &str =
        include_str!("../verification/counterexamples/supplied-recursor-excluded-rhs.ndjson");

    /// `N.rec` with the supplied rule for `N.zero` `fun motive zero succ => N.rec motive zero succ N.zero`, its own
    /// redex: definitionally the generated rule, by the generated rule, but evaluation by it does not end.
    #[test]
    fn a_supplied_rule_returning_its_own_redex_is_rejected() {
        let source = include_str!("../tests/reserved/unsafe-nat.ndjson")
            .replace(r#""isUnsafe":true"#, r#""isUnsafe":false"#)
            .replace(r#"{"in":71,"str":{"pre":0,"str":"Nat"}}"#, r#"{"in":71,"str":{"pre":0,"str":"N"}}"#)
            .replace(r#"{"ctor":72,"nfields":0,"rhs":352}"#, r#"{"ctor":72,"nfields":0,"rhs":906}"#)
            .replace(r#"{"inductive":"#, concat!(
                r#"{"app":{"arg":12,"fn":353},"ie":900}"#, "\n",
                r#"{"app":{"arg":7,"fn":900},"ie":901}"#, "\n",
                r#"{"app":{"arg":1,"fn":901},"ie":902}"#, "\n",
                r#"{"app":{"arg":339,"fn":902},"ie":903}"#, "\n",
                r#"{"ie":904,"lam":{"binderInfo":"default","body":903,"name":77,"type":345}}"#, "\n",
                r#"{"ie":905,"lam":{"binderInfo":"default","body":904,"name":76,"type":340}}"#, "\n",
                r#"{"ie":906,"lam":{"binderInfo":"default","body":905,"name":15,"type":338}}"#, "\n",
                r#"{"inductive":"#));
        rejected(&source, "recursor reduction rule mismatch for 'N.zero'");
        // The block with the generated rule is accepted.
        let generated = source.replace(r#"{"ctor":72,"nfields":0,"rhs":906}"#, r#"{"ctor":72,"nfields":0,"rhs":352}"#);
        check(&generated).unwrap();
    }

    /// `N.rec` with the type `(fun _ : N => T) N.zero` for its generated type `T`: convertible to it by β, and not
    /// the generated type.
    #[test]
    fn a_supplied_recursor_type_other_than_the_generated_one_is_rejected() {
        let source = include_str!("../tests/reserved/unsafe-nat.ndjson")
            .replace(r#""isUnsafe":true"#, r#""isUnsafe":false"#)
            .replace(r#"{"in":71,"str":{"pre":0,"str":"Nat"}}"#, r#"{"in":71,"str":{"pre":0,"str":"N"}}"#);
        check(&source).unwrap();
        let expanded = source.replace(r#""type":349"#, r#""type":902"#).replace(r#"{"inductive":"#, concat!(
            r#"{"ie":901,"lam":{"binderInfo":"default","body":349,"name":74,"type":336}}"#, "\n",
            r#"{"app":{"arg":339,"fn":901},"ie":902}"#, "\n",
            r#"{"inductive":"#));
        rejected(&expanded, "recursor type mismatch for N.rec");
    }

    #[test]
    fn a_supplied_rule_other_than_the_generated_one_is_rejected() {
        rejected(SUPPLIED_EXCLUDED_RHS, "recursor reduction rule mismatch for 'T.mk'");
    }

    #[test]
    fn supplied_recursors_mention_only_their_own_universe_parameters() {
        rejected(
            UNIVERSE_CAPTURE,
            "recursor mentions an undeclared universe parameter",
        );
        let own =
            UNIVERSE_CAPTURE.replace(r#""levelParams": [900, 901]"#, r#""levelParams": [2, 14]"#);
        check(&own).unwrap();
        // The record's parameters are renamed to the generated ones by position.
        let renamed = own
            .replace(r#""str":"u"}"#, r#""str":"v"}"#)
            .replace(r#""str":"u_1"}"#, r#""str":"w"}"#);
        check(&renamed).unwrap();
        let swapped =
            UNIVERSE_CAPTURE.replace(r#""levelParams": [900, 901]"#, r#""levelParams": [14, 2]"#);
        rejected(&swapped, "recursor type mismatch");
        // Under the generated names, a term mentioning another parameter is
        // not the generated one.
        let stray = own.replace(
            r#"{"il":1,"param":2}"#,
            concat!(r#"{"in":902,"str":{"pre":0,"str":"x"}}"#, "\n", r#"{"il":1,"param":902}"#),
        );
        rejected(&stray, "recursor type mismatch");
    }

    fn positivity_inductive(input: &mut Input) -> Ind {
        input.read(NAT_LIKE.as_bytes(), None).unwrap_err();
        let n = input.env.name_map()["N"];
        Ind {
            d: input.env.get(n).unwrap().clone(),
            params: 0,
            indices: 0,
            ctors: vec![input.env.name_map()["N.z"], input.env.name_map()["N.s"]],
            nested: 0,
            recursive: true,
            reflexive: false,
            all: vec![n],
        }
    }

    #[test]
    fn nonrecursive_fields_expose_their_head_by_source_steps_alone() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let inds = [positivity_inductive(&mut input)];
        let one = input.t.succ(0);
        let type_ = input.t.node(Node::Sort(one));
        let prop = input.t.node(Node::Sort(0));
        let n = input.t.constant(inds[0].d.name, &[]);
        let lam = input.t.node(Node::Lam(type_, prop));
        let erased = input.t.app(lam, n);
        let mut ck = Checker::new(
            std::mem::take(&mut input.t),
            &input.env,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
        );

        ck.infer_sort(prop, true).unwrap();
        let ordinary = positive(&mut ck, prop, &inds, &[], &[], &[], Vec::new(), (0, 0));
        assert!(ordinary.unwrap().is_none());
        assert_eq!(ck.reductions, 0);
        assert_eq!(ck.certifications, 0);

        // The only occurrence of N is the argument of `(fun _ : Type => Prop) N`, which head β erases.
        ck.infer_sort(erased, true).unwrap();
        let ordinary = positive(&mut ck, erased, &inds, &[], &[], &[], Vec::new(), (0, 0));
        assert!(ordinary.unwrap().is_none());
        assert_eq!(ck.reductions, 0);
        assert_eq!(ck.certifications, 0);
    }

    /// Declarations for the field exposure tests: the axiom `A : Type` and definitions by name.
    struct Exposure {
        input: Input,
        type_: Expr,
        a: Expr,
    }
    impl Exposure {
        fn new() -> Self {
            let mut input = Input::new(NonZeroUsize::MIN);
            let one = input.t.succ(0);
            let type_ = input.t.node(Node::Sort(one));
            let name = input.env.name("A");
            input.declare(Declaration::Axiom { signature: Signature { name, params: vec![], ty: type_ }, unsafe_: false }).unwrap();
            let a = input.t.constant(name, &[]);
            Self { input, type_, a }
        }
        fn def(&mut self, name: &str, params: &[Name], ty: Expr, value: Expr) -> Name {
            let name = self.input.env.name(name);
            let signature = Signature { name, params: params.to_vec(), ty };
            self.input.declare(Declaration::Definition { signature, value, hints: Hints::Regular(1), safety: Safety::Safe }).unwrap();
            self.input.flush().unwrap();
            name
        }
        /// `Type → Type`.
        fn family(&mut self) -> Expr {
            self.input.t.node(Node::Pi(self.type_, self.type_))
        }
        /// `T : Type` with `T.mk : fields T → T`; the number of its recursive fields, the induction hypotheses of
        /// `T.rec`'s minor premise.
        fn block(&mut self, name: &str, fields: impl FnOnce(&mut Input, Expr) -> Vec<Expr>) -> Result<usize> {
            let n = self.input.env.name(name);
            let mk = self.input.env.str_name(n, "mk");
            let t = self.input.t.constant(n, &[]);
            let fields = fields(&mut self.input, t);
            let ty = fields.iter().rev().fold(t, |b, &f| self.input.t.node(Node::Pi(f, b)));
            let block = InductiveBlock {
                params: 0,
                types: vec![Inductive {
                    signature: Signature { name: n, params: vec![], ty: self.type_ },
                    indices: 0,
                    constructors: vec![Constructor { signature: Signature { name: mk, params: vec![], ty }, fields: fields.len() as u32, unsafe_: false }],
                    unsafe_: false,
                }],
            };
            self.input.declare(Declaration::Inductive(block)).and_then(|()| self.input.flush())?;
            let rec = self.input.env.str_name(n, "rec");
            let Node::Pi(_, minors) = self.input.t.nodes[self.input.env.get(rec).unwrap().ty as usize] else { unreachable!() };
            let Node::Pi(mut minor, _) = self.input.t.nodes[minors as usize] else { unreachable!() };
            let mut binders = 0;
            while let Node::Pi(_, b) = self.input.t.nodes[minor as usize] {
                binders += 1;
                minor = b;
            }
            Ok(binders - fields.len())
        }
    }

    #[test]
    fn fields_are_classified_after_source_beta_zeta_and_delta() {
        let mut w = Exposure::new();
        // `Ignore _ := A` and `Id X := X`: `Ignore (T p)` is ordinary and `Id T` recursive, by δβ.
        let family = w.family();
        let ignore_value = w.input.t.node(Node::Lam(w.type_, w.a));
        let ignore = w.def("Ignore", &[], family, ignore_value);
        let x = w.input.t.node(Node::Bound(0));
        let id_value = w.input.t.node(Node::Lam(w.type_, x));
        let id = w.def("Id", &[], family, id_value);
        let ignored = w.block("I", |input, t| {
            let ignore = input.t.constant(ignore, &[]);
            vec![input.t.app(ignore, t)]
        });
        assert_eq!(ignored.unwrap(), 0);
        let identity = w.block("J", |input, t| {
            let id = input.t.constant(id, &[]);
            vec![input.t.app(id, t)]
        });
        assert_eq!(identity.unwrap(), 1);
        // A head λ, as specialization leaves in the copied `Std.DTreeMap.Internal.Impl.inner` fields.
        let (type_, a) = (w.type_, w.a);
        let beta = w.block("K", |input, t| {
            let x = input.t.node(Node::Bound(0));
            let lam = input.t.node(Node::Lam(type_, x));
            vec![input.t.app(lam, t), a]
        });
        assert_eq!(beta.unwrap(), 1);
        // `outParam.{u} α := α`, a gadget unfolded by δ and one β.
        let u = w.input.env.name("u");
        let sort_u = { let p = w.input.t.param_levels(&[u])[0]; w.input.t.node(Node::Sort(p)) };
        let gadget_ty = w.input.t.node(Node::Pi(sort_u, sort_u));
        let x = w.input.t.node(Node::Bound(0));
        let gadget_value = w.input.t.node(Node::Lam(sort_u, x));
        let out = w.def("outParam", &[u], gadget_ty, gadget_value);
        let annotated = w.block("L", |input, t| {
            let one = input.t.succ(0);
            let out = input.t.constant(out, &[one]);
            vec![input.t.app(out, t)]
        });
        assert_eq!(annotated.unwrap(), 1);
    }

    #[test]
    fn an_occurrence_a_head_contraction_leaves_in_a_domain_is_rejected() {
        // `Wrap X := (let _ : Type := X; A) → X`: the `let` in the exposed domain is not contracted.
        let mut w = Exposure::new();
        let family = w.family();
        let (type_, a) = (w.type_, w.a);
        let x = w.input.t.node(Node::Bound(0));
        let domain = w.input.t.node(Node::Let(type_, x, a));
        let x = w.input.t.node(Node::Bound(1));
        let body = w.input.t.node(Node::Pi(domain, x));
        let value = w.input.t.node(Node::Lam(type_, body));
        let wrap = w.def("Wrap", &[], family, value);
        let error = w.block("T", |input, t| {
            let wrap = input.t.constant(wrap, &[]);
            vec![input.t.app(wrap, t)]
        }).unwrap_err();
        assert!(matches!(error, Error::Invalid(_)), "{error}");
        assert!(error.to_string().contains("non positive occurrence"), "{error}");
    }

    #[test]
    fn a_field_whose_head_a_recursor_would_expose_is_declined() {
        // `B` with `B.t`, `B.f`, and `R X := B.rec (motive := fun _ => Type) X A B.t`, which stock reduces to `X`.
        let mut w = Exposure::new();
        let b = w.input.env.name("B");
        let (bt, bf) = (w.input.env.str_name(b, "t"), w.input.env.str_name(b, "f"));
        let bty = w.input.t.constant(b, &[]);
        let block = InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature { name: b, params: vec![], ty: w.type_ },
                indices: 0,
                constructors: [bt, bf].map(|name| Constructor { signature: Signature { name, params: vec![], ty: bty }, fields: 0, unsafe_: false }).to_vec(),
                unsafe_: false,
            }],
        };
        w.input.declare(Declaration::Inductive(block)).unwrap();
        w.input.flush().unwrap();
        let family = w.family();
        let (type_, a) = (w.type_, w.a);
        let two = { let one = w.input.t.succ(0); w.input.t.succ(one) };
        let rec = w.input.env.str_name(b, "rec");
        let rec = w.input.t.constant(rec, &[two]);
        let motive = w.input.t.node(Node::Lam(bty, type_));
        let x = w.input.t.node(Node::Bound(0));
        let major = w.input.t.constant(bt, &[]);
        let body = w.input.t.apps(rec, &[motive, x, a, major]);
        let value = w.input.t.node(Node::Lam(type_, body));
        let r = w.def("R", &[], family, value);
        let error = w.block("T", |input, t| {
            let r = input.t.constant(r, &[]);
            vec![input.t.app(r, t)]
        }).unwrap_err();
        assert!(matches!(error, Error::Unsupported(_)), "{error}");
        assert!(error.to_string().contains("needs a recursor, projection or quotient step"), "{error}");
    }

    #[test]
    fn a_field_type_may_not_mention_an_earlier_recursive_field() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let inds = [positivity_inductive(&mut input)];
        let mut ck = Checker::new(
            std::mem::take(&mut input.t),
            &input.env,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
        );
        let ty = ck.en.t.constant(inds[0].d.name, &[]);
        let prop = ck.en.t.node(Node::Sort(0));
        let rty = ck.en.t.node(Node::Pi(prop, prop));
        let r = ck.local(rty, None, None);
        let p = ck.local(prop, None, None);
        let earlier = [r];
        let error = "constructor field depends on an earlier recursive field";
        // An ordinary field `r p`, a recursive field `r p → N`, and an
        // ordinary field `(fun _ => Prop) r`, which reduces to `Prop`.
        let uses_r = ck.en.t.app(r, p);
        let domain = ck.en.t.node(Node::Pi(uses_r, ty));
        let constant = ck.en.t.node(Node::Lam(rty, prop));
        let reduced = ck.en.t.app(constant, r);
        for (field, recursive) in [(uses_r, false), (domain, true)] {
            assert_eq!(positive(&mut ck, field, &inds, &[], &[], &[], Vec::new(), (0, 0)).unwrap().is_some(), recursive);
            let found = positive(&mut ck, field, &inds, &[], &[], &earlier, Vec::new(), (0, 0)).unwrap_err();
            assert!(found.to_string().contains(error), "{found}");
        }
        let certifications = ck.certifications;
        assert!(positive(&mut ck, reduced, &inds, &[], &[], &earlier, Vec::new(), (0, 0)).unwrap().is_none());
        assert_eq!(ck.certifications, certifications);
        // The recursive field `N` itself mentions no field.
        assert!(positive(&mut ck, ty, &inds, &[], &[], &earlier, Vec::new(), (0, 0)).unwrap().is_some());
    }

    #[test]
    fn literal_support_is_visible_in_negative_domains_and_indices() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let natural = input.t.node(Node::Nat(std::sync::Arc::new(0u32.into())));
        let string = input.t.node(Node::Str(std::sync::Arc::new(String::new())));
        let prop = input.t.node(Node::Sort(0));
        let literals: [(Expr, &[&str]); 2] = [
            (natural, &NAT_LITERAL_NAMES), (string, &STRING_LITERAL_NAMES),
        ];
        for (literal, support) in literals {
            for text in support {
                let nm = input.env.name(text);
                let mut ind = Ind {
                    d: Decl {
                        name: nm,
                        params: vec![],
                        ty: prop,
                        kind: Kind::Axiom,
                        unsafe_: false,
                        partial: false,
                        identity: None,
                    },
                    params: 0,
                    indices: 0,
                    ctors: vec![],
                    nested: 0,
                    recursive: false,
                    reflexive: false,
                    all: vec![nm],
                };
                let family = input.t.constant(nm, &[]);
                let field = input.t.node(Node::Pi(literal, prop));
                let indexed = input.t.app(family, literal);
                let mut ck = Checker::new(
                    std::mem::take(&mut input.t),
                    &input.env,
                    &crate::synthetic::Context::LIVE,
                    Store::default(),
                    vec![],
                );
                let error =
                    positive(&mut ck, field, &[ind.clone()], &[], &[], &[], vec![], (nm, 0)).unwrap_err();
                assert!(
                    error.to_string().contains("has a non positive occurrence of the datatypes being declared"),
                    "{text}: {error}"
                );
                ind.indices = 1;
                assert!(
                    ind_app(&mut ck, indexed, &[ind], &[], &[]).is_none(),
                    "{text}"
                );
                (input.t, input.checks) = ck.into_parts();
            }
        }
    }

    #[test]
    fn nested_container_index_level_must_match_its_auxiliary() {
        use crate::declaration::{Constructor, Declaration, Inductive, InductiveBlock, Signature};

        // C.{u} (α : Sort u) : Sort u → Sort u has index level u + 1.
        // T : Type has a field C.{1} T Prop, whose auxiliary has index level 2.
        // A checked container cannot supply a differing level: corrupt its
        // recorded metadata to exercise rejection of that invariant violation.
        for corrupt in [false, true] {
            let mut input = Input::new(NonZeroUsize::MIN);
            let u = input.env.name("u");
            let ul = input.t.level(Univ::Param(u));
            let sort_u = input.t.node(Node::Sort(ul));
            let tail = input.t.node(Node::Pi(sort_u, sort_u));
            let ty = input.t.node(Node::Pi(sort_u, tail));
            let c = input.env.name("C");
            input.declare(Declaration::Inductive(InductiveBlock {
                params: 1,
                types: vec![Inductive {
                    signature: Signature { name: c, params: vec![u], ty },
                    indices: 1,
                    constructors: vec![],
                    unsafe_: false,
                }],
            })).unwrap();
            let mut container = input.env.get(c).unwrap().clone();
            let Kind::Inductive { index, .. } = &mut container.kind else {
                panic!("inductive expected");
            };
            let expected = input.t.succ(ul);
            assert!(input.t.level_eq(*index, expected));
            if corrupt {
                *index = ul;
                replace(&mut input, container);
            }
            let one = input.t.succ(0);
            let ty = input.t.node(Node::Sort(one));
            let t = input.env.name("T");
            let tc = input.t.constant(t, &[]);
            let cc = input.t.constant(c, &[one]);
            let prop = input.t.node(Node::Sort(0));
            let field = input.t.apps(cc, &[tc, prop]);
            let ctor_ty = input.t.node(Node::Pi(field, tc));
            let ctor = input.env.name("T.mk");
            let checked = input.declare(Declaration::Inductive(InductiveBlock {
                params: 0,
                types: vec![Inductive {
                    signature: Signature { name: t, params: vec![], ty },
                    indices: 0,
                    constructors: vec![Constructor {
                        signature: Signature { name: ctor, params: vec![], ty: ctor_ty },
                        fields: 1,
                        unsafe_: false,
                    }],
                    unsafe_: false,
                }],
            }));
            if corrupt {
                let error = checked.unwrap_err().to_string();
                assert!(error.contains("nested container's index level differs from its auxiliary's"), "{error}");
            } else {
                checked.unwrap();
                let Kind::Inductive { index, .. } = input.env.get(t).unwrap().kind else {
                    panic!("inductive expected");
                };
                assert!(input.t.level_eq(index, 0));
            }
        }
    }

    #[test]
    fn nested_original_constructors_get_a_positivity_free_constructor_check() {
        use crate::declaration::{Constructor, Declaration, Inductive, InductiveBlock, Signature};

        // L (α : Type) : Type with nil : L α and cons : α → L α → L α.
        let mut input = Input::new(NonZeroUsize::MIN);
        let one = input.t.succ(0);
        let ty = input.t.node(Node::Sort(one));
        let l = input.env.name("L");
        let lc = input.t.constant(l, &[]);
        let former = input.t.node(Node::Pi(ty, ty));
        let var = |t: &mut Terms, i| t.node(Node::Bound(i));
        let (a0, a1, a2) = (var(&mut input.t, 0), var(&mut input.t, 1), var(&mut input.t, 2));
        let (l_a0, l_a1, l_a2) = (input.t.app(lc, a0), input.t.app(lc, a1), input.t.app(lc, a2));
        let nil = input.t.node(Node::Pi(ty, l_a0));
        let cons_tail = input.t.node(Node::Pi(l_a1, l_a2));
        let cons_fields = input.t.node(Node::Pi(a0, cons_tail));
        let cons = input.t.node(Node::Pi(ty, cons_fields));
        let ctor = |input: &mut Input, name: &str, ty, fields| Constructor {
            signature: Signature { name: input.env.name(name), params: vec![], ty },
            fields,
            unsafe_: false,
        };
        let constructors = vec![ctor(&mut input, "L.nil", nil, 0), ctor(&mut input, "L.cons", cons, 2)];
        input.declare(Declaration::Inductive(InductiveBlock {
            params: 1,
            types: vec![Inductive {
                signature: Signature { name: l, params: vec![], ty: former },
                indices: 0,
                constructors,
                unsafe_: false,
            }],
        })).unwrap();
        // Tree : Type with node : L Tree → Tree is accepted.
        let tree = input.env.name("Tree");
        let tc = input.t.constant(tree, &[]);
        let l_tree = input.t.app(lc, tc);
        let node = input.t.node(Node::Pi(l_tree, tc));
        let constructors = vec![ctor(&mut input, "Tree.node", node, 1)];
        input.declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature { name: tree, params: vec![], ty },
                indices: 0,
                constructors,
                unsafe_: false,
            }],
        })).unwrap();
        assert!(input.env.name_map().contains_key("Tree.rec_1"));
        // The restored check accepts the nested field that positivity rejects,
        // and still bounds the field levels: a field of type `Type` is too big.
        let node_name = input.env.name("Tree.node");
        let ind = Ind {
            d: input.env.get(tree).unwrap().clone(),
            params: 0,
            indices: 0,
            ctors: vec![node_name],
            nested: 0,
            recursive: false,
            reflexive: false,
            all: vec![tree],
        };
        let big = input.t.node(Node::Pi(ty, tc));
        let original = |ty| Ctor {
            d: Decl { name: node_name, params: vec![], ty, kind: Kind::Axiom, unsafe_: false, partial: false, identity: None },
            induct: tree,
            index: 0,
            params: 0,
            fields: 1,
        };
        let mut ck = Checker::new(std::mem::take(&mut input.t), &input.env, &crate::synthetic::Context::LIVE, Store::default(), vec![]);
        let inds = [ind];
        let check = |ck: &mut Checker<'_>, ty, fields| {
            check_ctors(ck, &[original(ty)], &inds, &[], &[], one, &[tree], fields).map(|_| ())
        };
        let error = check(&mut ck, node, Fields::Positive).unwrap_err().to_string();
        assert!(error.contains("non valid occurrence of the datatypes being declared"), "{error}");
        check(&mut ck, node, Fields::Restored).unwrap();
        let error = check(&mut ck, big, Fields::Restored).unwrap_err().to_string();
        assert!(error.contains("is too big for the corresponding inductive datatype"), "{error}");
    }

    /// The nested count of `T.{ps} | mk : PC.{a} T → PC.{b} T → T`, where
    /// `PC.{u} (α : Type) : Type | mk : α → PC α` and `keys` gives `a` and `b`
    /// from `ps`'s levels.
    fn nested_level_keys(ps: &[&str], keys: fn(&mut Terms, &[Level]) -> (Level, Level)) -> usize {
        let mut input = Input::new(NonZeroUsize::MIN);
        let one = input.t.succ(0);
        let ty = input.t.node(Node::Sort(one));
        let pc = input.env.name("PC");
        let pc_mk = input.env.str_name(pc, "mk");
        let u = input.env.name("u");
        let ul = input.t.level(Univ::Param(u));
        let pc_ty = input.t.node(Node::Pi(ty, ty));
        let pc_u = input.t.constant(pc, &[ul]);
        let alpha = input.t.node(Node::Bound(1));
        let pc_alpha = input.t.app(pc_u, alpha);
        let field = input.t.node(Node::Bound(0));
        let pc_mk_ty = input.t.node(Node::Pi(field, pc_alpha));
        let pc_mk_ty = input.t.node(Node::Pi(ty, pc_mk_ty));
        let block = InductiveBlock {
            params: 1,
            types: vec![Inductive {
                signature: Signature { name: pc, params: vec![u], ty: pc_ty },
                indices: 0,
                constructors: vec![Constructor {
                    signature: Signature { name: pc_mk, params: vec![u], ty: pc_mk_ty },
                    fields: 1,
                    unsafe_: false,
                }],
                unsafe_: false,
            }],
        };
        input.declare(Declaration::Inductive(block)).unwrap();
        input.flush().unwrap();

        let t = input.env.name("T");
        let t_mk = input.env.str_name(t, "mk");
        let ps: Vec<Name> = ps.iter().map(|p| input.env.name(p)).collect();
        let pls = input.t.param_levels(&ps);
        let (a, b) = keys(&mut input.t, &pls);
        let tt = input.t.constant(t, &pls);
        let pca = input.t.constant(pc, &[a]);
        let pca = input.t.app(pca, tt);
        let pcb = input.t.constant(pc, &[b]);
        let pcb = input.t.app(pcb, tt);
        let mk_ty = input.t.node(Node::Pi(pcb, tt));
        let mk_ty = input.t.node(Node::Pi(pca, mk_ty));
        let block = InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature { name: t, params: ps.clone(), ty },
                indices: 0,
                constructors: vec![Constructor {
                    signature: Signature { name: t_mk, params: ps, ty: mk_ty },
                    fields: 2,
                    unsafe_: false,
                }],
                unsafe_: false,
            }],
        };
        input.declare(Declaration::Inductive(block)).unwrap();
        input.flush().unwrap();
        match input.env.get(t).unwrap().kind {
            Kind::Inductive { nested, .. } => nested,
            _ => panic!("not inductive"),
        }
    }

    #[test]
    fn nested_keys_compare_levels_by_structure() {
        // Two handles that both read `succ zero`: one key, one auxiliary group.
        let count = nested_level_keys(&[], |t, _| {
            let a = t.succ(0);
            t.u.levels.push(Univ::Succ(0));
            let b = (t.u.levels.len() - 1) as Level;
            assert_ne!(a, b);
            (a, b)
        });
        assert_eq!(count, 1);
        // `max u v` and `max v u` are different keys.
        let count = nested_level_keys(&["u", "v"], |t, ps| (t.max(ps[0], ps[1]), t.max(ps[1], ps[0])));
        assert_eq!(count, 2);
    }
}

#[cfg(test)]
mod group_order_tests {
    use super::*;
    use crate::declaration::{Constructor, Declaration, Inductive, InductiveBlock, Signature};
    use std::num::NonZeroUsize;

    /// A parameter kind: `Type`, or an arrow between kinds.
    #[derive(Clone)]
    enum K {
        Type,
        Arrow(Box<K>, Box<K>),
    }
    fn arrow(ks: &[K]) -> K {
        ks.iter().rev().fold(K::Type, |out, k| K::Arrow(Box::new(k.clone()), Box::new(out)))
    }
    /// A field type built from constants and the container's parameters.
    #[derive(Clone)]
    enum Tm {
        C(&'static str),
        P(u32),
        App(Box<Tm>, Box<Tm>),
    }
    fn app(f: Tm, xs: &[Tm]) -> Tm {
        xs.iter().fold(f, |f, x| Tm::App(Box::new(f), Box::new(x.clone())))
    }
    fn c(name: &'static str) -> Tm {
        Tm::C(name)
    }

    struct World {
        input: Input,
        ty: Expr,
    }
    impl World {
        /// Containers with one constructor each, in the style of the O1 key
        /// searches: `D` ignores its first parameter, `C` and `E` nest under
        /// an applied higher-kinded parameter, and `Rose` is itself nested.
        fn new() -> World {
            let mut input = Input::new(NonZeroUsize::MIN);
            let one = input.t.succ(0);
            let ty = input.t.node(Node::Sort(one));
            let mut w = World { input, ty };
            let (t, f1, f2) = (K::Type, arrow(&[K::Type]), arrow(&[K::Type, K::Type]));
            let p = Tm::P;
            w.container("Nat0", &[], &[]);
            w.container("List", &[t.clone()], &[p(0), app(c("List"), &[p(0)])]);
            w.container("Prod", &[t.clone(), t.clone()], &[p(0), p(1)]);
            w.container("D", &[t.clone(), t.clone()], &[p(1)]);
            w.container("E", &[f1.clone()], &[app(p(0), &[c("Nat0")])]);
            w.container("C", &[f1.clone()], &[app(p(0), &[app(c("E"), &[p(0)])])]);
            w.container("D2", &[f2.clone(), t.clone()], &[app(p(0), &[p(1), p(1)])]);
            w.container("S", &[f2, f1, t.clone()], &[app(p(0), &[p(2), app(p(1), &[p(2)])])]);
            w.container("Rose", &[t], &[app(c("List"), &[app(c("Rose"), &[p(0)])])]);
            w
        }
        fn kind(&mut self, k: &K) -> Expr {
            match k {
                K::Type => self.ty,
                K::Arrow(a, b) => {
                    let a = self.kind(a);
                    let b = self.kind(b);
                    self.input.t.node(Node::Pi(a, b))
                }
            }
        }
        fn term(&mut self, t: &Tm, depth: u32) -> Expr {
            match t {
                Tm::C(name) => {
                    let n = self.input.env.str_name(0, name);
                    self.input.t.constant(n, &[])
                }
                Tm::P(i) => self.input.t.node(Node::Bound(depth - 1 - i)),
                Tm::App(f, a) => {
                    let f = self.term(f, depth);
                    let a = self.term(a, depth);
                    self.input.t.app(f, a)
                }
            }
        }
        /// `name params | mk : fields → name params`.
        fn block(&mut self, name: &str, params: &[K], fields: &[Tm]) -> InductiveBlock {
            let n = self.input.env.str_name(0, name);
            let mk = self.input.env.str_name(n, "mk");
            let (np, nf) = (params.len() as u32, fields.len() as u32);
            let mut cty = self.input.t.constant(n, &[]);
            for i in 0..np {
                let b = self.input.t.node(Node::Bound(np + nf - 1 - i));
                cty = self.input.t.app(cty, b);
            }
            for (j, f) in fields.iter().enumerate().rev() {
                let d = self.term(f, np + j as u32);
                cty = self.input.t.node(Node::Pi(d, cty));
            }
            let mut ity = self.ty;
            for p in params.iter().rev() {
                let k = self.kind(p);
                cty = self.input.t.node(Node::Pi(k, cty));
                ity = self.input.t.node(Node::Pi(k, ity));
            }
            InductiveBlock {
                params: np,
                types: vec![Inductive {
                    signature: Signature { name: n, params: vec![], ty: ity },
                    indices: 0,
                    constructors: vec![Constructor {
                        signature: Signature { name: mk, params: vec![], ty: cty },
                        fields: nf,
                        unsafe_: false,
                    }],
                    unsafe_: false,
                }],
            }
        }
        /// Declare the block, returning its nested count.
        fn declare(&mut self, name: &str, params: &[K], fields: &[Tm]) -> Result<usize> {
            let block = self.block(name, params, fields);
            self.input.declare(Declaration::Inductive(block))?;
            self.input.flush()?;
            let n = self.input.env.str_name(0, name);
            match self.input.env.get(n)?.kind {
                Kind::Inductive { nested, .. } => Ok(nested),
                _ => Err("not inductive".into()),
            }
        }
        fn container(&mut self, name: &str, params: &[K], fields: &[Tm]) {
            if let Err(error) = self.declare(name, params, fields) {
                panic!("container {name}: {error}");
            }
        }
        /// The ordinary group order of `T | mk : field → T`, and the
        /// auxiliaries' containers by group.
        fn order(&mut self, field: Tm) -> (Result<Vec<usize>>, Vec<String>) {
            let block = self.block("T", &[], &[field]);
            let input = &mut self.input;
            let i = block.types.into_iter().next().unwrap();
            let name = i.signature.name;
            let ctor_names = i.constructors.iter().map(|c| c.signature.name).collect();
            let ind = Ind {
                d: i.signature.into_decl(input, Kind::Axiom, false, false).unwrap(),
                params: 0,
                indices: 0,
                ctors: ctor_names,
                nested: 0,
                recursive: false,
                reflexive: false,
                all: vec![name],
            };
            let c = i.constructors.into_iter().next().unwrap();
            let ctor = Ctor {
                d: c.signature.into_decl(input, Kind::Axiom, false, false).unwrap(),
                induct: name,
                index: 0,
                params: 0,
                fields: c.fields as usize,
            };
            let mut nested = Nested::new(input, &[ind], &[ctor]).unwrap();
            nested.replace_ctors(input).unwrap();
            let heads = nested
                .groups
                .iter()
                .map(|&k| {
                    let (head, _) = input.t.head_arity(nested.mapping[k].1);
                    let Node::Const(n, _) = input.t.nodes[head as usize] else { unreachable!() };
                    input.env.names()[n as usize].to_string()
                })
                .collect();
            (nested.group_order(input), heads)
        }
    }

    #[test]
    fn own_prefix_compares_siblings_and_prefix_arguments() {
        let mut w = World::new();
        let left = w.input.env.name("Left");
        let right = w.input.env.name("Right");
        let t = &mut w.input.t;
        let head = t.constant(right, &[0]);
        let a = t.node(Node::Sort(0));
        let b = t.node(Node::Sort(1));
        let partial = t.app(head, a);
        let full = t.app(partial, partial);
        assert!(Nested::has_own_prefix(t, &[left, right], &[a, partial, partial]));
        assert!(Nested::has_own_prefix(t, &[left, right], &[head]));
        assert!(!Nested::has_own_prefix(t, &[left], &[a, partial]));
        assert!(!Nested::has_own_prefix(t, &[left, right], &[b, partial]));
        assert!(!Nested::has_own_prefix(t, &[left, right], &[a, full]));
    }

    #[test]
    fn higher_kinded_chain_is_ordered_by_dependency() {
        let mut w = World::new();
        let field = app(c("C"), &[app(c("D"), &[c("T")])]);
        let (order, heads) = w.order(field.clone());
        // C (D T) → D T (E (D T)) → E (D T) → D T Nat0
        assert_eq!(heads, ["C", "D", "E", "D"]);
        assert_eq!(order.unwrap(), [3, 2, 1, 0]);
        assert_eq!(w.declare("T", &[], &[field]).unwrap(), 4);
    }

    #[test]
    fn order_differs_from_creation_order() {
        let mut w = World::new();
        let list = app(c("List"), &[c("T")]);
        let prod = app(c("Prod"), &[c("T"), list.clone()]);
        let field = app(c("Prod"), &[list, prod]);
        let (order, heads) = w.order(field.clone());
        // Prod (List T) (Prod T (List T)) → List T, Prod T (List T); the
        // later group Prod T (List T) → List T points back to an earlier one.
        assert_eq!(heads, ["Prod", "List", "Prod"]);
        assert_eq!(order.unwrap(), [1, 2, 0]);
        assert_eq!(w.declare("T", &[], &[field]).unwrap(), 3);
    }

    #[test]
    fn untyped_cycle_through_containers_is_rejected() {
        let mut w = World::new();
        let field = app(c("S"), &[c("D2"), c("D2"), app(c("S"), &[c("T")])]);
        let (order, heads) = w.order(field.clone());
        // S D2 D2 (S T) → D2 (S T) (D2 (S T)) ⇄ S T (D2 (S T)) (D2 (S T))
        assert_eq!(heads, ["S", "D2", "S"]);
        let error = order.unwrap_err().to_string();
        assert!(error.contains("cycle through their containers"), "{error}");
        let error = w.declare("T", &[], &[field]).unwrap_err().to_string();
        assert!(error.contains("cycle through their containers"), "{error}");
    }

    #[test]
    fn list_and_rose_nestings_are_unchanged() {
        let mut w = World::new();
        let field = app(c("List"), &[c("T")]);
        let (order, _) = w.order(field.clone());
        assert_eq!(order.unwrap(), [0]);
        assert_eq!(w.declare("T", &[], &[field]).unwrap(), 1);

        // Rose T ⇄ List (Rose T): the cycle runs through the exempt Rose group.
        let mut w = World::new();
        let field = app(c("Rose"), &[c("T")]);
        let (order, heads) = w.order(field.clone());
        assert_eq!(heads, ["Rose", "List"]);
        assert_eq!(order.unwrap(), [1]);
        assert_eq!(w.declare("T", &[], &[field]).unwrap(), 2);
    }

    /// `n.{ups} (α : Type) : Type | mk : field → n α`, `field` built under `α` (bound 0) from the parameter levels.
    fn copy_container(input: &mut Input, n: &str, ups: &[&str], field: impl Fn(&mut Input, &[Level]) -> Expr) {
        let one = input.t.succ(0);
        let ty = input.t.node(Node::Sort(one));
        let nn = input.env.name(n);
        let mk = input.env.str_name(nn, "mk");
        let ps: Vec<Name> = ups.iter().map(|p| input.env.name(p)).collect();
        let pls = input.t.param_levels(&ps);
        let ity = input.t.node(Node::Pi(ty, ty));
        let f = field(input, &pls);
        let head = input.t.constant(nn, &pls);
        let a1 = input.t.node(Node::Bound(1));
        let res = input.t.app(head, a1);
        let cty = input.t.node(Node::Pi(f, res));
        let cty = input.t.node(Node::Pi(ty, cty));
        input
            .declare(Declaration::Inductive(InductiveBlock {
                params: 1,
                types: vec![Inductive {
                    signature: Signature { name: nn, params: ps.clone(), ty: ity },
                    indices: 0,
                    constructors: vec![Constructor { signature: Signature { name: mk, params: ps, ty: cty }, fields: 1, unsafe_: false }],
                    unsafe_: false,
                }],
            }))
            .and_then(|()| input.flush())
            .unwrap();
    }

    /// `t.{ups} : Type | mk : fields → t`, the fields built from `t.{ups}` and the parameter levels: its number of
    /// nested auxiliaries, asserting one public recursor (`t.rec`, `t.rec_1`, …) for the type and each auxiliary.
    fn copy_block(input: &mut Input, t: &str, ups: &[&str], fields: impl Fn(&mut Input, Expr, &[Level]) -> Vec<Expr>) -> usize {
        let one = input.t.succ(0);
        let ty = input.t.node(Node::Sort(one));
        let tn = input.env.name(t);
        let mk = input.env.str_name(tn, "mk");
        let ps: Vec<Name> = ups.iter().map(|p| input.env.name(p)).collect();
        let pls = input.t.param_levels(&ps);
        let tt = input.t.constant(tn, &pls);
        let fs = fields(input, tt, &pls);
        let mut cty = tt;
        for &f in fs.iter().rev() {
            cty = input.t.node(Node::Pi(f, cty));
        }
        input
            .declare(Declaration::Inductive(InductiveBlock {
                params: 0,
                types: vec![Inductive {
                    signature: Signature { name: tn, params: ps.clone(), ty },
                    indices: 0,
                    constructors: vec![Constructor { signature: Signature { name: mk, params: ps, ty: cty }, fields: fs.len() as u32, unsafe_: false }],
                    unsafe_: false,
                }],
            }))
            .and_then(|()| input.flush())
            .unwrap();
        let Kind::Inductive { nested, .. } = input.env.get(tn).unwrap().kind else { unreachable!() };
        let mut recursors = 0;
        for suffix in ["rec", "rec_1", "rec_2", "rec_3", "rec_4"] {
            let r = input.env.str_name(tn, suffix);
            if input.env.contains_decl(r) {
                recursors += 1;
            }
        }
        assert_eq!(recursors, nested + 1, "{t}");
        nested
    }

    /// `PC.{w} (α : Type) : Type | mk : α → PC α`.
    fn pc(input: &mut Input, name: &str, ups: &[&str]) {
        copy_container(input, name, ups, |i, _| i.t.node(Node::Bound(0)));
    }

    /// `n.{us} α` for `α` bound 0.
    fn applied(input: &mut Input, n: &str, us: &[Level], arg: Expr) -> Expr {
        let n = input.env.name(n);
        let c = input.t.constant(n, us);
        input.t.app(c, arg)
    }

    /// The nested-copy cases measured against Lean 4.35.0's kernel (`numNested`): a container specialized at the levels
    /// of a nested occurrence is copied with stock's level instantiation, so the auxiliaries are stock's.
    #[test]
    fn nested_copies_instantiate_levels_as_stock_does() {
        let d_max_uv = |input: &mut Input| {
            pc(input, "PC", &["w"]);
            copy_container(input, "D", &["u", "v"], |i, ls| {
                let m = i.t.level(Univ::Max(ls[0], ls[1]));
                let a = i.t.node(Node::Bound(0));
                applied(i, "PC", &[m], a)
            });
        };
        // Case 1: `D.{u,v} α := PC.{max u v} α`; `T | mk : D.{0,0} T → PC.{0} T → T`.
        let mut input = Input::new(NonZeroUsize::MIN);
        d_max_uv(&mut input);
        let nested = copy_block(&mut input, "T", &[], |i, tt, _| vec![applied(i, "D", &[0, 0], tt), applied(i, "PC", &[0], tt)]);
        assert_eq!(nested, 2, "case 1");
        // Case 1b: `T | mk : D.{1,2} T → PC.{2} T → T`.
        let mut input = Input::new(NonZeroUsize::MIN);
        d_max_uv(&mut input);
        let nested = copy_block(&mut input, "T", &[], |i, tt, _| {
            let one = i.t.succ(0);
            let two = i.t.succ(one);
            vec![applied(i, "D", &[one, two], tt), applied(i, "PC", &[two], tt)]
        });
        assert_eq!(nested, 2, "case 1b");
        // Case 1c: `D.{u} α := PC.{max 0 0} α → PC.{u} α` with a raw `max 0 0`; `T | mk : D.{0} T → T`.
        let mut input = Input::new(NonZeroUsize::MIN);
        pc(&mut input, "PC", &["w"]);
        let one = input.t.succ(0);
        let ty = input.t.node(Node::Sort(one));
        let (dn, un) = (input.env.name("D"), input.env.name("u"));
        let dmk = input.env.str_name(dn, "mk");
        let ul = input.t.level(Univ::Param(un));
        let raw = input.t.level(Univ::Max(0, 0));
        let a0 = input.t.node(Node::Bound(0));
        let f1 = applied(&mut input, "PC", &[raw], a0);
        let a1 = input.t.node(Node::Bound(1));
        let f2 = applied(&mut input, "PC", &[ul], a1);
        let a2 = input.t.node(Node::Bound(2));
        let res = applied(&mut input, "D", &[ul], a2);
        let cty = input.t.node(Node::Pi(f2, res));
        let cty = input.t.node(Node::Pi(f1, cty));
        let cty = input.t.node(Node::Pi(ty, cty));
        let ity = input.t.node(Node::Pi(ty, ty));
        input
            .declare(Declaration::Inductive(InductiveBlock {
                params: 1,
                types: vec![Inductive {
                    signature: Signature { name: dn, params: vec![un], ty: ity },
                    indices: 0,
                    constructors: vec![Constructor { signature: Signature { name: dmk, params: vec![un], ty: cty }, fields: 2, unsafe_: false }],
                    unsafe_: false,
                }],
            }))
            .and_then(|()| input.flush())
            .unwrap();
        let nested = copy_block(&mut input, "T", &[], |i, tt, _| vec![applied(i, "D", &[0], tt)]);
        assert_eq!(nested, 3, "case 1c");
        // Case 1d: `D.{u} α := PC2.{max 0 0, u} α`; `T | mk : D.{0} T → PC2.{max 0 0, 0} T → T`, raw `max 0 0`.
        let mut input = Input::new(NonZeroUsize::MIN);
        pc(&mut input, "PC2", &["w1", "w2"]);
        copy_container(&mut input, "D", &["u"], |i, ls| {
            let raw = i.t.level(Univ::Max(0, 0));
            let a = i.t.node(Node::Bound(0));
            applied(i, "PC2", &[raw, ls[0]], a)
        });
        let nested = copy_block(&mut input, "T", &[], |i, tt, _| {
            let raw = i.t.level(Univ::Max(0, 0));
            vec![applied(i, "D", &[0], tt), applied(i, "PC2", &[raw, 0], tt)]
        });
        assert_eq!(nested, 2, "case 1d");
        // Case 1e: `D.{u} α := PC.{max u u} α`, raw; `T.{u} | mk : D.{u} T → PC.{u} T → T`.
        let mut input = Input::new(NonZeroUsize::MIN);
        pc(&mut input, "PC", &["w"]);
        copy_container(&mut input, "D", &["u"], |i, ls| {
            let m = i.t.level(Univ::Max(ls[0], ls[0]));
            let a = i.t.node(Node::Bound(0));
            applied(i, "PC", &[m], a)
        });
        let nested = copy_block(&mut input, "T", &["u"], |i, tt, ls| vec![applied(i, "D", &[ls[0]], tt), applied(i, "PC", &[ls[0]], tt)]);
        assert_eq!(nested, 2, "case 1e");
        // Case 2: `W α | mk : α → W α`, a public `_aux_0`, `T | mk : W T → W _aux_0 → T`.
        let mut input = Input::new(NonZeroUsize::MIN);
        pc(&mut input, "W", &[]);
        assert_eq!(copy_block(&mut input, "_aux_0", &[], |_, _, _| vec![]), 0);
        let nested = copy_block(&mut input, "T", &[], |i, tt, _| {
            let aux = i.env.name("_aux_0");
            let aux = i.t.constant(aux, &[]);
            vec![applied(i, "W", &[], tt), applied(i, "W", &[], aux)]
        });
        assert_eq!(nested, 1, "case 2");
    }

    /// Stock's `mk_max` and `mk_imax` on each of their cases.
    #[test]
    fn copy_level_constructors_follow_stock() {
        let mut t = Terms::new();
        let mut c = LevelCopy::new(&[], &[]);
        let (u, v) = (t.level(Univ::Param(1)), t.level(Univ::Param(2)));
        let one = t.succ(0);
        let two = t.succ(one);
        let su = t.succ(u);
        let ssu = t.succ(su);
        let max_uv = t.level(Univ::Max(u, v));
        let max_vu = t.level(Univ::Max(v, u));
        let imax_uv = t.level(Univ::IMax(u, v));
        let imax_v_one = t.level(Univ::IMax(v, one));
        // mk_max
        assert_eq!(c.mk_max(&mut t, one, two), two, "numerals");
        assert_eq!(c.mk_max(&mut t, two, one), two, "numerals");
        assert_eq!(c.mk_max(&mut t, u, u), u, "equal");
        assert_eq!(c.mk_max(&mut t, 0, u), u, "zero left");
        assert_eq!(c.mk_max(&mut t, u, 0), u, "zero right");
        assert_eq!(c.mk_max(&mut t, u, max_uv), max_uv, "in the right maximum");
        assert_eq!(c.mk_max(&mut t, max_vu, u), max_vu, "in the left maximum");
        assert_eq!(c.mk_max(&mut t, su, ssu), ssu, "offsets of one base");
        assert_eq!(c.mk_max(&mut t, ssu, u), ssu, "offsets of one base");
        let raw = t.level(Univ::Max(u, v));
        assert_eq!(c.mk_max(&mut t, u, v), raw, "else");
        // mk_imax
        assert_eq!(c.mk_imax(&mut t, u, su), c.mk_max(&mut t, u, su), "successor right");
        assert_eq!(c.mk_imax(&mut t, u, imax_v_one), c.mk_max(&mut t, u, imax_v_one), "imax with a non-zero right");
        assert_eq!(c.mk_imax(&mut t, u, 0), 0, "zero right");
        assert_eq!(c.mk_imax(&mut t, 0, v), v, "zero left");
        assert_eq!(c.mk_imax(&mut t, one, v), v, "one left");
        assert_eq!(c.mk_imax(&mut t, v, v), v, "equal");
        assert_eq!(c.mk_imax(&mut t, u, v), imax_uv, "else");
    }

    /// A level subtree with no replaced parameter stays as it is, a raw `max 0 0` included; a parameter replaced by
    /// itself marks its ancestors, which are rebuilt (`max u u` becomes `u`); a parameter outside the substitution stays.
    #[test]
    fn copy_level_rebuilds_only_above_replaced_parameters() {
        let mut t = Terms::new();
        let (u, w) = (t.level(Univ::Param(1)), t.level(Univ::Param(3)));
        let raw = t.level(Univ::Max(0, 0));
        let mut to_zero = LevelCopy::new(&[1], &[0]);
        assert_eq!(to_zero.level(&mut t, raw), (raw, false));
        assert_eq!(to_zero.level(&mut t, w), (w, false));
        let max_uu = t.level(Univ::Max(u, u));
        assert_eq!(LevelCopy::new(&[1], &[u]).level(&mut t, max_uu), (u, true));
        let max_raw_u = t.level(Univ::Max(raw, u));
        assert_eq!(to_zero.level(&mut t, max_raw_u), (raw, true));
        assert!(copy_levels(&mut t, 0, &[1], &[]).is_err(), "a level count other than the parameters'");
    }
}
