//! Theorems with other theorems for hypotheses: from `B : Q`, whose proof uses `A : P`, the theorem `B._given : P → Q`, which
//! does not. Its claim says nothing about `A`'s proof, and `B` is `B._given A` in the source.
//!
//! A theorem between the two, whose own proof uses `A`, becomes a lemma inside of the new proof, at each choice of its universes
//! that the proof has. Something else than a theorem that rests on `A` cannot be taken along: it would be another definition.
use super::graph::uses;
use super::{Refusal, refuse};
use crate::build::export::Env;
use crate::elab::decl_places::FullName;
use crate::env::{Block, Const, Kind, LazyExpr};
use crate::expr::{BI, E, Expr};
use crate::level::Levels;
use crate::name::Name;
use rustc_hash::{FxHashMap, FxHashSet};

/// The last part of the new theorem's name. `VLean.given` in `lean-vlean/VLean.lean` has it too.
pub(super) const GIVEN: &str = "_given";

/// `B._given`, and which of the assumed theorems are its hypotheses, in their order.
pub(super) struct Implication { pub theorem: Const, pub hypotheses: Vec<Name> }

fn shown(env: &Env, n: Name) -> String { FullName::of(&env.st.names, n).user().to_string() }

/// The constants that rest on one of `assumed` among those that `root` rests on, each with one that it uses for that.
struct Resting(FxHashMap<Name, Name>);

impl Resting {
    fn of(env: &mut Env, root: Name, assumed: &[Name]) -> Self {
        let mut users: FxHashMap<Name, Vec<Name>> = FxHashMap::default();
        let mut seen = FxHashSet::from_iter([root]);
        let mut queue = vec![root];
        while let Some(n) = queue.pop() {
            // The proof of an assumed theorem is not looked at, nor is there one in a certificate.
            let of_type_alone = assumed.contains(&n) || env.find(n).is_some_and(|d| matches!(d.c.kind, Kind::Thm { .. }) && env.certificate(d.module, d.values[0]).is_some());
            for used in uses(env, n, of_type_alone) {
                users.entry(used).or_default().push(n);
                if seen.insert(used) { queue.push(used); }
            }
        }
        let mut resting = FxHashMap::default();
        let mut queue: std::collections::VecDeque<Name> = assumed.iter().copied().collect();
        while let Some(n) = queue.pop_front() {
            for &user in users.get(&n).into_iter().flatten() {
                if let std::collections::hash_map::Entry::Vacant(slot) = resting.entry(user) { slot.insert(n); queue.push_back(user); }
            }
        }
        Resting(resting)
    }

    /// From `n` to the assumed theorem that it rests on.
    fn path(&self, env: &Env, mut n: Name, assumed: &[Name]) -> String {
        let mut path = vec![shown(env, n)];
        while let Some(&next) = self.0.get(&n) {
            path.push(shown(env, next));
            if assumed.contains(&next) { break; }
            n = next;
        }
        path.join(" -> ")
    }
}

/// What has a variable in the new proof.
struct Bound { ty: Expr, proof: Option<Expr> }

struct Proof<'e, 'a> {
    env: &'e mut Env<'a>,
    root: Name,
    assumed: &'e [Name],
    resting: Resting,
    hypotheses: Vec<Name>,
    /// The hypotheses, then the lemmas. Each uses only what is before it.
    bound: Vec<Bound>,
    place: FxHashMap<(Name, Levels), usize>,
}

impl Proof<'_, '_> {
    /// The assumed theorems, and the constants that rest on them, in `e`, each once, in the order they are met.
    fn needs(&self, e: Expr) -> Vec<(Name, Levels)> {
        let (mut found, mut seen, mut stack) = (Vec::new(), FxHashSet::default(), vec![e]);
        while let Some(e) = stack.pop() {
            if !seen.insert(e) { continue; }
            match self.env.st.get(e) {
                E::Const(n, us) if self.assumed.contains(&n) || self.resting.0.contains_key(&n) => found.push((n, us)),
                // The structure of a projection is a constant as well.
                E::Proj(n, _, x) => {
                    if self.resting.0.contains_key(&n) { found.push((n, Levels::default())); }
                    stack.push(x);
                }
                E::App(f, x) => stack.extend([x, f]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([b, t]),
                E::Let(_, t, v, b, _) => stack.extend([b, v, t]),
                E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        found
    }

    /// `e` where the variables of the first `scope` of `bound` are around it: they stand for their constants.
    fn inside(&mut self, e: Expr, scope: usize) -> Expr {
        let place = &self.place;
        self.env.st.replace(e, &mut |st, e, depth| {
            let E::Const(n, us) = st.get(e) else { return None };
            let at = *place.get(&(n, us))?;
            Some(st.bvar(depth + (scope - 1 - at) as u32))
        })
    }

    /// Bind the theorem `n` at `us`, after what it needs.
    fn bind(&mut self, n: Name, us: Levels) -> Result<(), Refusal> {
        if self.place.contains_key(&(n, us)) { return Ok(()); }
        let Some((c, proof)) = self.env.theorem(n) else {
            let (root, path) = (shown(self.env, self.root), self.resting.path(self.env, n, self.assumed));
            return refuse("assumption", format!("the proof of {root} uses {}, which is no theorem and rests on an assumed one: {path}. \
                It cannot be the same definition for any other proof. Leave that theorem out of `--assume`.", shown(self.env, n)));
        };
        let levels = self.env.st.lv.list_get(us).to_vec();
        let [ty, proof] = [c.ty, proof].map(|e| self.env.st.instantiate_lparams(e, &c.lparams, &levels));
        for (n, us) in [self.needs(ty), self.needs(proof)].concat() { self.bind(n, us)?; }
        let scope = self.bound.len();
        let bound = Bound { ty: self.inside(ty, scope), proof: Some(self.inside(proof, scope)) };
        self.place.insert((n, us), scope);
        self.bound.push(bound);
        Ok(())
    }
}

/// The theorem `root` from those of `assumed` that its proof uses. None when it uses none.
pub(super) fn of(env: &mut Env, root: Name, assumed: &[Name]) -> Result<Option<Implication>, Refusal> {
    let resting = Resting::of(env, root, assumed);
    if !resting.0.contains_key(&root) { return Ok(None); }
    let (c, proof) = env.theorem(root).expect("a selected theorem");
    let mut p = Proof { env, root, assumed, resting, hypotheses: Vec::new(), bound: Vec::new(), place: FxHashMap::default() };
    if let Some(&(n, _)) = p.needs(c.ty).first() {
        let path = if assumed.contains(&n) { shown(p.env, n) } else { p.resting.path(p.env, n, assumed) };
        return refuse("assumption", format!("the statement of {} rests on an assumed theorem: {path}. So it cannot be stated with that as a \
            hypothesis. Leave it out of `--assume`.", shown(p.env, root)));
    }
    // Only what the proof uses, also by way of other theorems, is a hypothesis.
    let used: FxHashSet<Name> = {
        let (mut used, mut seen, mut queue) = (FxHashSet::default(), FxHashSet::from_iter([root]), vec![root]);
        while let Some(n) = queue.pop() {
            for next in uses(p.env, n, false) {
                if assumed.contains(&next) { used.insert(next); } else if p.resting.0.contains_key(&next) && seen.insert(next) { queue.push(next); }
            }
        }
        used
    };
    for &a in assumed.iter().filter(|a| used.contains(a)) {
        let (of, _) = p.env.theorem(a).expect("an assumed theorem");
        if let Some(&(n, _)) = p.needs(of.ty).first() {
            return refuse("assumption", format!("the statement of {} rests on {}, and both are assumed. A claim takes only one of them for a hypothesis: \
                leave the other out of `--assume`.", shown(p.env, a), shown(p.env, n)));
        }
        p.place.insert((a, Levels::default()), p.bound.len());
        p.bound.push(Bound { ty: of.ty, proof: None });
        p.hypotheses.push(a);
    }
    for (n, us) in p.needs(proof) { p.bind(n, us)?; }
    let mut value = p.inside(proof, p.bound.len());
    let Proof { env, bound, hypotheses, .. } = p;
    let h = env.st.names.of("h");
    let mut ty = c.ty;
    for Bound { ty: of, proof } in bound.into_iter().rev() {
        value = env.st.lam(h, BI::Default, of, value);
        match proof {
            Some(proof) => value = env.st.app(value, proof),
            None => ty = env.st.pi(h, BI::Default, of, ty),
        }
    }
    let name = env.st.names.str(root, GIVEN);
    let theorem = Const { name, lparams: c.lparams, ty, kind: Kind::Thm { value: LazyExpr::ready(value), all: Block::Alone }, unsafe_: false };
    Ok(Some(Implication { theorem, hypotheses }))
}

/// The theorems that `root` is proved from in the source already, by `vlean_verify .. using ..`: its proof is `given`, which a claim
/// proves, applied to them and to the variables of `root`.
pub(super) fn existing(env: &mut Env, root: Name, given: Name) -> Option<Vec<Name>> {
    let helper = env.find(given)?;
    if !matches!(helper.c.kind, Kind::Thm { .. }) { return None; }
    env.certificate(helper.module, helper.values[0])?;
    let (_, proof) = env.theorem(root)?;
    let st = &env.st;
    let strip = |mut e: Expr| { while let E::MData(_, inner) = st.get(e) { e = inner; } e };
    let (mut e, mut variables) = (strip(proof), 0);
    while let E::Lam(_, _, _, body) = st.get(e) { (e, variables) = (strip(body), variables + 1); }
    for i in 0..variables {
        let E::App(f, x) = st.get(e) else { return None };
        if st.get(strip(x)) != E::BVar(i) { return None; }
        e = strip(f);
    }
    let mut hypotheses = Vec::new();
    while let E::App(f, x) = st.get(e) {
        let E::Const(n, _) = st.get(strip(x)) else { return None };
        hypotheses.push(n);
        e = strip(f);
    }
    hypotheses.reverse();
    matches!(st.get(e), E::Const(n, _) if n == given).then_some(hypotheses)
}

/// The theorem that a caller calls `wanted`, which `root` can take for a hypothesis.
pub(super) fn assumed(env: &mut Env, wanted: &FullName) -> Result<Name, Refusal> {
    let about = |code, message: String| refuse::<Name>(code, message).map_err(|r| r.about([wanted.to_string()]));
    let found: Vec<Name> = env.order.iter().copied().filter(|&n| { let name = FullName::of(&env.st.names, n); name == *wanted || name.user() == *wanted }).collect();
    let [n] = found[..] else {
        return about("selection", if found.is_empty() { format!("the selected modules and their imports have no theorem {wanted} to assume") } else {
            let whole: Vec<String> = found.iter().map(|&n| FullName::of(&env.st.names, n).to_string()).collect();
            format!("there are {} theorems {wanted}. Name one to assume by its whole name: {}", whole.len(), whole.join(", "))
        });
    };
    let c = env.find(n).expect("a constant of the environment").c;
    if !matches!(c.kind, Kind::Thm { .. }) { return about("assumption", format!("{wanted} is no theorem, and only theorems can be assumed")); }
    if !c.lparams.is_empty() {
        return about("assumption", format!("{wanted} is about every universe, and a hypothesis is about one. State the case that is needed as a theorem without universe \
            parameters, use that, and assume it instead."));
    }
    Ok(n)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Hints, Store};
    use crate::level::Level;

    fn c(st: &mut Store, n: &str, us: &[Level]) -> Expr { let n = st.names.of(n); st.cnst(n, us) }

    /// `P Q : Prop`, `R.{u} : Prop`, `mk.{u} : P → R.{u}` and `use : R.{0} → R.{1} → P → Q` are axioms, and so is `p : P`. `A : P` is
    /// proved by `p`, `helper.{u} : R.{u}` by `A`, and `B : Q` by `helper` at both universes and `A`. `D : P` is a definition by `A`,
    /// which `ByD : P` is proved by.
    fn world(st: &mut Store) -> Vec<Const> {
        let (prop, u, h) = (st.prop(), st.names.of("u"), st.names.of("h"));
        let (zero, at_u) = (crate::level::LevelStore::ZERO, st.lv.param(u));
        let one = st.lv.succ(zero);
        let [p, q, r_u, r_0, r_1] = [("P", None), ("Q", None), ("R", Some(at_u)), ("R", Some(zero)), ("R", Some(one))].map(|(n, us)| c(st, n, us.as_slice()));
        let mk_ty = st.pi(h, BI::Default, p, r_u);
        let use_ty = [p, r_1, r_0].into_iter().fold(q, |b, a| st.pi(h, BI::Default, a, b));
        let [a, small_p, d] = ["A", "p", "D"].map(|n| c(st, n, &[]));
        let [mk, helper_0, helper_1] = [("mk", at_u), ("helper", zero), ("helper", one)].map(|(n, l)| c(st, n, &[l]));
        let helper = st.app(mk, a);
        let used = c(st, "use", &[]);
        let b = st.apps(used, &[helper_0, helper_1, a]);
        let mut all = Vec::new();
        for (n, lparams, ty) in [("P", vec![], prop), ("Q", vec![], prop), ("R", vec![u], prop), ("mk", vec![u], mk_ty), ("use", vec![], use_ty), ("p", vec![], p)] {
            all.push(Const { name: st.names.of(n), lparams, ty, kind: Kind::Axiom, unsafe_: false });
        }
        for (n, lparams, ty, value) in [("A", vec![], p, small_p), ("helper", vec![u], r_u, helper), ("B", vec![], q, b), ("ByD", vec![], p, d)] {
            all.push(Const { name: st.names.of(n), lparams, ty, kind: Kind::Thm { value: LazyExpr::ready(value), all: Block::Alone }, unsafe_: false });
        }
        all.push(Const { name: st.names.of("D"), lparams: vec![], ty: p, kind: Kind::Def { value: a, hints: Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: false });
        all
    }

    /// What is between a theorem and an assumed one is a lemma at each universe, after the hypothesis and before what uses it.
    #[test]
    fn the_uses_of_a_theorem_become_a_hypothesis() {
        let mut st = Store::empty();
        let consts = world(&mut st);
        crate::build::export::with_env_of(&st, &consts, |mut env| {
            let [a, b] = ["A", "B"].map(|n| env.st.names.of(n));
            let Implication { theorem, hypotheses } = of(&mut env, b, &[a]).unwrap().unwrap();
            assert_eq!((env.st.names.display(theorem.name).to_string(), hypotheses), ("B._given".to_owned(), vec![a]));
            let st = &mut env.st;
            let (h, zero) = (st.names.of("h"), crate::level::LevelStore::ZERO);
            let one = st.lv.succ(zero);
            let [p, q, used] = ["P", "Q", "use"].map(|n| c(st, n, &[]));
            let ty = st.pi(h, BI::Default, p, q);
            assert!(st.expr_eqv(theorem.ty, ty));
            // `fun h : P => (fun h₀ : R.{0} => (fun h₁ : R.{1} => use h₀ h₁ h) (mk.{1} h)) (mk.{0} h)`
            let [b0, b1, b2] = [0, 1, 2].map(|i| st.bvar(i));
            let mut value = st.apps(used, &[b1, b0, b2]);
            for (level, hypothesis) in [(one, b1), (zero, b0)] {
                let [r, mk] = ["R", "mk"].map(|n| c(st, n, &[level]));
                let (lemma, rest) = (st.app(mk, hypothesis), st.lam(h, BI::Default, r, value));
                value = st.app(rest, lemma);
            }
            let value = st.lam(h, BI::Default, p, value);
            let Kind::Thm { value: made, .. } = &theorem.kind else { panic!("no theorem") };
            assert!(st.expr_eqv(made.get_ready().unwrap(), value));
        });
    }

    #[test]
    fn what_cannot_have_a_hypothesis_is_refused() {
        let mut st = Store::empty();
        let consts = world(&mut st);
        crate::build::export::with_env_of(&st, &consts, |mut env| {
            let [a, by_d] = ["A", "ByD"].map(|n| env.st.names.of(n));
            let refusal = of(&mut env, by_d, &[a]).err().unwrap();
            assert!(refusal.code == "assumption" && refusal.message.contains("D -> A"), "{refusal:?}");
            let named = |n: &str| FullName(vec![crate::elab::decl_places::Component::Str(n.into())]);
            for (n, code) in [("helper", "assumption"), ("D", "assumption"), ("Z", "selection")] { assert_eq!(assumed(&mut env, &named(n)).unwrap_err().code, code, "{n}"); }
            assert_eq!(assumed(&mut env, &named("A")).unwrap(), a);
            // One that does not use it.
            assert!(of(&mut env, a, &[by_d]).unwrap().is_none());
        });
    }
}
