//! Lean's `abstractNestedProofs`: the proofs nested in a definition's value become auxiliary theorems `D._proof_i`.
use super::super::Elab;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::R;
use crate::name::Name;

/// `abstractNestedProofs`' cache of the terms it visited, which Lean keys by the terms themselves: a subterm the value
/// shares is visited once. The store can hold one term under two ids (a copy made before an equal one was persisted,
/// and terms built over each), so a term its id misses is looked up by its structure.
#[derive(Default)]
struct AnpMemo {
    by_id: rustc_hash::FxHashMap<Expr, Expr>,
    by_shape: rustc_hash::FxHashMap<u64, Vec<Expr>>,
    shapes: rustc_hash::FxHashMap<Expr, u64>,
}

impl AnpMemo {
    fn get(&mut self, st: &crate::env::Store, e: Expr) -> Option<Expr> {
        if let Some(&r) = self.by_id.get(&e) {
            return Some(r);
        }
        let h = shape_hash(st, e, &mut self.shapes);
        let k = self.by_shape.get(&h)?.iter().copied().find(|&k| st.expr_equal(k, e, true))?;
        let r = self.by_id[&k];
        self.by_id.insert(e, r);
        Some(r)
    }
    fn insert(&mut self, st: &crate::env::Store, e: Expr, r: Expr) {
        let h = shape_hash(st, e, &mut self.shapes);
        self.by_shape.entry(h).or_default().push(e);
        self.by_id.insert(e, r);
    }
}

/// A hash of `e`'s structure, the same for any copy of it: of its nodes' kinds, names and children, leaving out the
/// levels, metadata and literals that a copy may hold under other ids too (`expr_equal` tells candidates apart).
fn shape_hash(st: &crate::env::Store, e: Expr, shapes: &mut rustc_hash::FxHashMap<Expr, u64>) -> u64 {
    use std::hash::{BuildHasher, Hash, Hasher};
    if let Some(&h) = shapes.get(&e) {
        return h;
    }
    let mut s = rustc_hash::FxBuildHasher.build_hasher();
    match st.get(e) {
        E::BVar(i) => (0u8, i).hash(&mut s),
        E::FVar(i) => (1u8, i).hash(&mut s),
        E::MVar(i) => (2u8, i).hash(&mut s),
        E::Sort(_) => 3u8.hash(&mut s),
        E::Const(n, _) => (4u8, n).hash(&mut s),
        E::App(f, a) => (5u8, shape_hash(st, f, shapes), shape_hash(st, a, shapes)).hash(&mut s),
        E::Lam(n, bi, d, b) => (6u8, n, bi, shape_hash(st, d, shapes), shape_hash(st, b, shapes)).hash(&mut s),
        E::Pi(n, bi, d, b) => (7u8, n, bi, shape_hash(st, d, shapes), shape_hash(st, b, shapes)).hash(&mut s),
        E::Let(n, t, v, b, nd) => (8u8, n, nd, shape_hash(st, t, shapes), shape_hash(st, v, shapes), shape_hash(st, b, shapes)).hash(&mut s),
        E::Nat(v) => (9u8, v).hash(&mut s),
        E::BigNat(_) => 10u8.hash(&mut s),
        E::Str(_) => 11u8.hash(&mut s),
        E::Proj(n, _, x) => (12u8, n, shape_hash(st, x, shapes)).hash(&mut s),
        E::MData(_, x) => (13u8, shape_hash(st, x, shapes)).hash(&mut s),
    }
    let h = s.finish();
    shapes.insert(e, h);
    h
}

impl<C: Core> Elab<C> {
    /// Lean's `Meta.abstractNestedProofs` with auxiliary theorems named after `base` (`withDeclNameForAuxNaming`).
    pub(super) fn abstract_nested_proofs(&mut self, e: Expr, base: Name, cache: bool) -> R<Expr> {
        if self.m.is_proof(e)? {
            return Ok(e);
        }
        let mut memo = AnpMemo::default();
        self.anp_visit(e, base, cache, &mut memo)
    }

    /// Whether `e` is a constant, sort, bound or free variable, literal or metavariable (Lean's `isAtomic`).
    fn is_atomic_expr(&self, e: Expr) -> bool {
        matches!(self.m.st_ref().get(e), E::Const(..) | E::Sort(_) | E::BVar(_) | E::Nat(_) | E::BigNat(_) | E::Str(_) | E::MVar(_) | E::FVar(_))
    }

    /// Lean's `isNonTrivialProof`.
    fn is_non_trivial_proof(&mut self, e: Expr) -> R<bool> {
        if !self.m.is_proof(e)? {
            return Ok(false);
        }
        let (f, args) = self.m.st_ref().app_args(e);
        let nested = self.m.n("Grind.nestedProof");
        if self.m.st_ref().const_name(f) == Some(nested) {
            return Ok(false);
        }
        let mut b = e;
        while let E::Lam(_, _, _, x) = self.m.st_ref().get(b) {
            b = x;
        }
        let (f, args2) = self.m.st_ref().app_args(b);
        let _ = args;
        Ok(!self.is_atomic_expr(f) || args2.iter().any(|&a| !self.is_atomic_expr(a)))
    }

    fn anp_visit(&mut self, e: Expr, base: Name, cache: bool, memo: &mut AnpMemo) -> R<Expr> {
        if self.is_atomic_expr(e) {
            return Ok(e);
        }
        if let Some(r) = memo.get(self.m.st_ref(), e) {
            return Ok(r);
        }
        let r = if self.is_non_trivial_proof(e)? && !self.has_sorry(e) {
            self.abstract_proof(e, base, cache, memo)?
        } else {
            match self.m.st_ref().get(e) {
                E::Lam(..) | E::Let(..) => {
                    let saved = self.m.lctx();
                    let r = (|| {
                        let mut xs = Vec::new();
                        let mut b = e;
                        loop {
                            match self.m.st_ref().get(b) {
                                E::Lam(x, bi, d, body) => {
                                    let d = self.m.st().instantiate_rev(d, &xs);
                                    xs.push(self.m.push_local(x, d, None, bi, false));
                                    b = body;
                                }
                                E::Let(x, t, v, body, nd) => {
                                    let t = self.m.st().instantiate_rev(t, &xs);
                                    let v = self.m.st().instantiate_rev(v, &xs);
                                    xs.push(self.m.push_local(x, t, Some(v), crate::expr::BI::Default, nd));
                                    b = body;
                                }
                                _ => break,
                            }
                        }
                        let b = self.m.st().instantiate_rev(b, &xs);
                        self.anp_visit_binders(&xs, base, cache, memo, |this, memo| {
                            let b = this.anp_visit(b, base, cache, memo)?;
                            this.mk_lambda_keeping_haves(&xs, b)
                        })
                    })();
                    self.m.set_lctx(saved);
                    r?
                }
                E::Pi(..) => {
                    let saved = self.m.lctx();
                    let r = (|| {
                        let mut xs = Vec::new();
                        let mut b = e;
                        while let E::Pi(x, bi, d, body) = self.m.st_ref().get(b) {
                            let d = self.m.st().instantiate_rev(d, &xs);
                            xs.push(self.m.push_local(x, d, None, bi, false));
                            b = body;
                        }
                        let b = self.m.st().instantiate_rev(b, &xs);
                        self.anp_visit_binders(&xs, base, cache, memo, |this, memo| {
                            let b = this.anp_visit(b, base, cache, memo)?;
                            this.m.mk_forall(&xs, b)
                        })
                    })();
                    self.m.set_lctx(saved);
                    r?
                }
                E::MData(kv, b) => {
                    let b = self.anp_visit(b, base, cache, memo)?;
                    self.m.st().mdata(kv, b)
                }
                E::Proj(s, i, b) => {
                    let b = self.anp_visit(b, base, cache, memo)?;
                    self.m.st().mk(E::Proj(s, i, b))
                }
                E::App(..) => {
                    let (f, args) = self.m.st_ref().app_args(e);
                    let f = self.anp_visit(f, base, cache, memo)?;
                    let mut out = Vec::new();
                    for &a in args.iter() {
                        out.push(self.anp_visit(a, base, cache, memo)?);
                    }
                    self.m.st().apps(f, &out)
                }
                _ => e,
            }
        };
        memo.insert(self.m.st_ref(), e, r);
        Ok(r)
    }

    /// Lean's `visitBinders`: every binder's type and value is visited in the telescope's own context, where
    /// all of `xs` still have their original declarations (a proof abstracted from a later binder's type closes
    /// over the earlier binders as they were), and `k` runs with the visited declarations.
    fn anp_visit_binders(
        &mut self,
        xs: &[Expr],
        base: Name,
        cache: bool,
        memo: &mut AnpMemo,
        k: impl FnOnce(&mut Self, &mut AnpMemo) -> R<Expr>,
    ) -> R<Expr> {
        let mut visited = Vec::with_capacity(xs.len());
        for &x in xs {
            let id = self.m.fvar_id(x);
            let (ty, val) = (self.m.fdecl(id).ty, self.m.fdecl(id).val);
            let ty = self.anp_visit(ty, base, cache, memo)?;
            let val = match val {
                Some(v) => Some(self.anp_visit(v, base, cache, memo)?),
                None => None,
            };
            visited.push((id, ty, val));
        }
        let orig: Vec<_> = visited.into_iter().map(|(id, ty, val)| (id, self.m.set_local_type_value(id, ty, val))).collect();
        let r = k(self, memo);
        for (id, (ty, val)) in orig {
            self.m.set_local_type_value(id, ty, val);
        }
        r
    }

    /// `mkLambdaFVars xs b (generalizeNondepLet := false)`: `let`s, `have`s included, stay `let`s.
    fn mk_lambda_keeping_haves(&mut self, xs: &[Expr], b: Expr) -> R<Expr> {
        use crate::meta::binding::{BindingOpts, Bound};
        let xs: Vec<Bound> = xs.iter().map(|&x| Bound::FVar(self.m.fvar_id(x))).collect();
        self.m.mk_binding_vars(&xs, b, BindingOpts {
            lambda: true, used_only: false, used_let_only: false,
            eta_reduce: false, generalize_nondep: false, mvar_bi: crate::expr::BI::Implicit,
        }, &[])
    }

    /// Whether `e` mentions `sorryAx`.
    pub(crate) fn has_sorry(&mut self, e: Expr) -> bool {
        let sorry = self.m.n("sorryAx");
        self.mentions_any(e, &[sorry])
    }

    /// Lean's `abstractProof` with `postprocessType` the nested-proof visit.
    fn abstract_proof(&mut self, proof: Expr, base: Name, cache: bool, memo: &mut AnpMemo) -> R<Expr> {
        let ty = self.m.infer(proof)?;
        let ty = self.m.instantiate_mvars(ty);
        let ty = self.beta_reduce(ty);
        let ty = self.zeta_reduce(ty);
        let ty = self.anp_visit(ty, base, cache, memo)?;
        self.mk_aux_theorem(ty, proof, base, cache)
    }

    /// Lean's `Core.betaReduce`.
    pub(super) fn beta_reduce(&mut self, e: Expr) -> Expr {
        beta_reduce_store(self.m.st(), e)
    }

    /// Lean's `mkAuxTheorem` with `zetaDelta`: the closure of `proof : ty` as an auxiliary lemma, applied to the
    /// variables it abstracts.
    pub(crate) fn mk_aux_theorem(&mut self, ty: Expr, proof: Expr, base: Name, cache: bool) -> R<Expr> {
        self.mk_aux_theorem_kind(ty, proof, true, "_proof", base, cache)
    }

    /// Lean's `mkAuxTheorem (zetaDelta) (kind?) (cache)`: the lemma `kind_i` of the closure of `proof : ty`, applied to
    /// the variables it abstracts.
    pub(crate) fn mk_aux_theorem_kind(&mut self, ty: Expr, proof: Expr, zeta_delta: bool, kind: &str, base: Name, cache: bool) -> R<Expr> {
        let c = self.mk_value_type_closure(ty, proof, zeta_delta)?;
        let name = self.with_aux_name_base(base, |me| me.mk_aux_lemma_kind(c.level_params.clone(), c.ty, c.value, kind, cache, false, false))?;
        let f = self.cnst(name, &c.level_args);
        Ok(self.m.st().apps(f, &c.expr_args))
    }

    /// Lean's `mkAuxLemma`: the auxiliary lemma `kind_i` of the declaration name generator, or with `cache` the
    /// module's lemma of the same key (statement, whether made outside the exporting context, `defeq`; a private
    /// context also reuses a public one) when it has the same universe parameters. A `_simp` lemma is exposed
    /// (`forceExpose`); `defeq` tags it `@[defeq]`, `infer_rfl` when `inferDefEqAttr` gives the tag.
    pub(crate) fn mk_aux_lemma_kind(&mut self, lparams: Vec<Name>, ty: Expr, value: Expr, kind: &str, cache: bool, infer_rfl: bool, defeq: bool) -> R<Name> {
        let private = !(self.module_file && self.exporting());
        if cache && let Some(n) = self.cached_aux_lemma(&lparams, ty, private, defeq) {
            return Ok(n);
        }
        let n = self.mk_aux_decl_name(kind);
        use super::super::decl::{AuxDecl, AuxKind};
        use crate::modules::Exported;
        let exporting = self.replace_exporting(false);
        let unsafe_ = self.mentions_unsafe(ty) || self.mentions_unsafe(value);
        self.set_exporting(exporting);
        let aux_kind = match (unsafe_, kind) {
            (true, _) => AuxKind::Def(crate::env::Hints::Opaque),
            (false, "_simp") => AuxKind::ExposedThm,
            (false, _) => AuxKind::Thm,
        };
        let exported = match (self.aux_export(n, aux_kind), kind) {
            (Exported::Axiom, "_simp") => Exported::AsIs,
            (exported, _) => exported,
        };
        self.add_aux_decl(AuxDecl { name: n, lparams, ty, value, kind: aux_kind, exported, unsafe_, partial: false, kernel_replacement: None, all: crate::env::Block::Alone }, None, None)?;
        self.fork_on_add(aux_kind, false);
        if defeq {
            self.tag_defeq(n);
        }
        if infer_rfl {
            self.infer_defeq_attr(n, ty, value)?;
        }
        self.module_aux_lemmas.push(super::super::AuxLemma { name: n, private, defeq });
        Ok(n)
    }

    /// The `auxLemmasExt` lookup: the latest lemma of the key, with the given universe parameters; for a private
    /// context, then the latest public one.
    pub(crate) fn cached_aux_lemma(&mut self, lparams: &[Name], ty: Expr, private: bool, defeq: bool) -> Option<Name> {
        let keys: &[bool] = if private { &[true, false] } else { &[false] };
        for &want in keys {
            let native = self.module_aux_lemmas.iter().rev().find_map(|l| {
                if l.private != want || l.defeq != defeq { return None; }
                let c = self.m.find(l.name)?;
                self.alpha_eq(c.ty, ty).then_some(l.name)
            });
            let n = native.or_else(|| self.interpreted_aux_lemma(ty, want, defeq));
            if let Some(n) = n && self.m.find(n).is_some_and(|c| c.lparams == lparams) {
                return Some(n);
            }
        }
        None
    }
}

fn beta_reduce_store(st: &mut crate::env::Store, e: Expr) -> Expr {
    st.replace(e, &mut |st, x, _| {
        if st.is_head_beta_target(x) {
            let r = st.head_beta(x);
            Some(beta_reduce_store(st, r))
        } else {
            None
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{env::{Const, Env, Kind, Store}, expr::BI, meta::Meta};

    fn axiom(e: &mut Elab<Meta>, name: &str, ty: Expr) -> Expr {
        let name = e.m.n(name);
        e.m.env.push(Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false });
        e.m.st.cnst(name, &[])
    }

    #[test]
    fn closure_abstracts_one_parameter_across_level_segments() {
        let mut e = Elab::new(Meta::new(Store::empty(), Env::new(vec![]), Default::default()));
        let name = e.m.n("u");
        let u = e.m.st.lv.param(name);
        let persistent = e.m.st.lv.persist(u).unwrap();
        assert_eq!(u, persistent, "a level without metavariables is made persisted");
        let succ = e.m.st.lv.succ(u);
        let ty = e.m.st.sort(succ);
        let value = e.m.st.sort(persistent);
        let closure = e.mk_value_type_closure(ty, value, true).unwrap();
        assert_eq!(closure.level_args, [u]);
        assert_eq!(e.m.infer(closure.value).unwrap(), closure.ty);
    }

    #[test]
    fn closure_reads_binder_dependencies_in_its_local_context() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::new(vec![]), Default::default()));
        let one = el.m.st.lv.of_nat(1);
        let sort = el.m.st.sort(one);
        let alpha = el.m.push_local_raw(Name::ANON, sort, None, BI::Default);
        let original = el.m.lctx();
        let id = el.m.fvar_id(alpha);
        el.m.set_lctx(crate::meta::Ctx(0));
        let current = el.m.push_local_alias(original, id, sort, None, false);
        let x = el.m.push_local_raw(Name::ANON, alpha, None, BI::Default);

        let closure = el.mk_value_type_closure(current, x, true).unwrap();
        assert_eq!(closure.expr_args, [current, x]);
        assert_eq!(el.m.infer(closure.value).unwrap(), closure.ty);
    }

    #[test]
    fn nested_proof_traversal_head_beta_reduces_lambda_binder_types() {
        let mut e = Elab::new(Meta::new(Store::empty(), Env::new(vec![]), Default::default()));
        let prop = e.m.st.prop();
        let one = e.m.st.lv.of_nat(1);
        let sort = e.m.st.sort(one);
        let body = e.m.st.bvar(0);
        let identity = e.m.st.lam(Name::ANON, BI::Default, sort, body);
        let domain = e.m.st.app(identity, prop);
        let name = e.m.n("p");
        let value = e.m.st.lam(name, BI::Default, domain, body);
        let expected = e.m.st.lam(name, BI::Default, prop, body);
        assert_eq!(e.abstract_nested_proofs(value, Name::ANON, false).unwrap(), expected);
    }

    /// A proof the store holds under two ids (made in the declaration, and its persisted copy) is one proof to Lean,
    /// whose cache is keyed by the term: it becomes one auxiliary theorem.
    #[test]
    fn a_proof_under_two_store_ids_is_abstracted_once() {
        let mut e = Elab::new(Meta::new(Store::empty(), Env::new(vec![]), Default::default()));
        let prop = e.m.st.prop();
        let p_ty = axiom(&mut e, "P", prop);
        let p = axiom(&mut e, "p", p_ty);
        let imp = e.m.st.pi(Name::ANON, BI::Default, p_ty, p_ty);
        let h = axiom(&mut e, "h", imp);
        let one = e.m.st.lv.of_nat(1);
        let ty = e.m.st.sort(one);
        let q = axiom(&mut e, "Q", ty);
        let k_ty = e.m.st.pi(Name::ANON, BI::Default, p_ty, q);
        let k_ty = e.m.st.pi(Name::ANON, BI::Default, p_ty, k_ty);
        let k = axiom(&mut e, "k", k_ty);
        let hp = e.m.st.app(h, p);
        let proof = e.m.st.app(h, hp);
        let copy = e.m.st.persist(proof).unwrap();
        assert_eq!(proof, copy, "a closed term is made persisted");
        let value = e.m.st.apps(k, &[proof, copy]);
        let base = e.m.n("D");
        let r = e.abstract_nested_proofs(value, base, false).unwrap();
        let (_, args) = e.m.st_ref().app_args(r);
        assert_eq!(args[0], args[1]);
        assert_eq!(e.module_aux_lemmas.len(), 1);
    }
}
