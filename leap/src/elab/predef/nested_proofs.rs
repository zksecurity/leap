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
    by_id: rustc_hash::FxHashMap<(Expr, crate::meta::Ctx), Expr>,
    by_shape: rustc_hash::FxHashMap<(u64, crate::meta::Ctx), Vec<Expr>>,
    shapes: rustc_hash::FxHashMap<Expr, u64>,
}

impl AnpMemo {
    fn get(&mut self, st: &crate::env::Store, e: Expr, ctx: crate::meta::Ctx) -> Option<Expr> {
        if let Some(&r) = self.by_id.get(&(e, ctx)) {
            return Some(r);
        }
        let h = shape_hash(st, e, &mut self.shapes);
        let k = self.by_shape.get(&(h, ctx))?.iter().copied().find(|&k| st.expr_equal(k, e, true))?;
        let r = self.by_id[&(k, ctx)];
        self.by_id.insert((e, ctx), r);
        Some(r)
    }
    fn insert(&mut self, st: &crate::env::Store, e: Expr, ctx: crate::meta::Ctx, r: Expr) {
        let h = shape_hash(st, e, &mut self.shapes);
        self.by_shape.entry((h, ctx)).or_default().push(e);
        self.by_id.insert((e, ctx), r);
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
        E::ByteArray(_) => 14u8.hash(&mut s),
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
        let mut bvars = Vec::new();
        let mut bvar_ids = Vec::new();
        self.anp_visit(e, &mut bvars, &mut bvar_ids, base, cache, &mut memo)
    }

    fn anp_visit_closed(&mut self, e: Expr, base: Name, cache: bool, memo: &mut AnpMemo) -> R<Expr> {
        let mut bvars = Vec::new();
        let mut bvar_ids = Vec::new();
        self.anp_visit(e, &mut bvars, &mut bvar_ids, base, cache, memo)
    }

    /// Whether `e` is a constant, sort, bound or free variable, literal or metavariable (Lean's `isAtomic`).
    fn is_atomic_expr(&self, e: Expr) -> bool {
        matches!(self.m.st_ref().get(e), E::Const(..) | E::Sort(_) | E::BVar(_) | E::Nat(_) | E::BigNat(_) | E::Str(_) | E::MVar(_) | E::FVar(_))
    }

    /// Lean's `isNonTrivialProof` under deferred loose-bvar bindings `bvars`.
    fn is_non_trivial_proof_under(&mut self, e: Expr, bvars: &[Expr]) -> R<bool> {
        if !self.m.is_proof_under(e, bvars)? {
            return Ok(false);
        }
        let (f, args) = self.m.st_ref().app_args(e);
        let nested = self.m.n("Lean.Grind.nestedProof");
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

    /// `PSigma.mk`/`PProd.mk` (arity 4) can build proofs (e.g. packed proof arguments of well-founded
    /// recursion): keep the constructor manifest so `casesOn` reduces (Lean 4.38 `AbstractNestedProofs`).
    fn is_packed_proof_ctor(&mut self, e: Expr) -> bool {
        let (f, args) = self.m.st_ref().app_args(e);
        args.len() == 4 && {
            let psigma = self.m.n("PSigma.mk");
            let pprod = self.m.n("PProd.mk");
            self.m.st_ref().const_name(f).is_some_and(|n| n == psigma || n == pprod)
        }
    }

    fn anp_visit(
        &mut self,
        e: Expr,
        bvars: &mut Vec<Expr>,
        bvar_ids: &mut Vec<u32>,
        base: Name,
        cache: bool,
        memo: &mut AnpMemo,
    ) -> R<Expr> {
        if self.is_atomic_expr(e) {
            return Ok(e);
        }
        let ctx_key = if self.m.st_ref().ex.closed(e) { crate::meta::Ctx(0) } else { self.m.lctx() };
        if let Some(r) = memo.get(self.m.st_ref(), e, ctx_key) {
            return Ok(r);
        }
        let r = if self.is_packed_proof_ctor(e) {
            let (f, args) = self.m.st_ref().app_args(e);
            let mut out = Vec::with_capacity(args.len());
            for &a in args.iter() {
                out.push(self.anp_visit(a, bvars, bvar_ids, base, cache, memo)?);
            }
            self.m.st().apps(f, &out)
        } else if self.is_non_trivial_proof_under(e, bvars)? && !self.has_sorry(e) {
            let closed = self.m.st_ref().ex.closed(e);
            if bvars.is_empty() || closed {
                self.abstract_proof(e, base, cache, memo)?
            } else {
                let e_inst = self.m.st().instantiate_rev(e, bvars);
                let r_inst = match memo.get(self.m.st_ref(), e_inst, crate::meta::Ctx(0)) {
                    Some(cached) => cached,
                    None => {
                        let r_inst = self.abstract_proof(e_inst, base, cache, memo)?;
                        memo.insert(self.m.st_ref(), e_inst, crate::meta::Ctx(0), r_inst);
                        r_inst
                    }
                };
                self.m.st().abstract_fvars(r_inst, bvar_ids)
            }
        } else {
            match self.m.st_ref().get(e) {
                E::Lam(..) | E::Let(..) => {
                    let saved = self.m.lctx();
                    // Keep the eager instantiated path when `cache == false` (e.g. WF predef) so
                    // repeated binder terms across distinct outer contexts share via `AnpMemo` on
                    // instantiated terms, matching Lean's `checkCache`.
                    let eager = !cache || self.m.st_ref().has_mvar(e);
                    let r = if eager {
                        let e_inst = if bvars.is_empty() || self.m.st_ref().ex.closed(e) {
                            e
                        } else {
                            self.m.st().instantiate_rev(e, bvars)
                        };
                        (|| {
                            let mut xs = Vec::new();
                            let mut b = e_inst;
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
                                let b = this.anp_visit_closed(b, base, cache, memo)?;
                                let res = this.mk_lambda_keeping_haves(&xs, b)?;
                                Ok(if bvar_ids.is_empty() { res } else { this.m.st().abstract_fvars(res, bvar_ids) })
                            })
                        })()
                    } else {
                        let outer = bvars.len();
                        let res = (|| {
                            let mut info: Vec<(bool, Name, crate::expr::BI, bool, Expr, Option<Expr>)> = Vec::new();
                            let mut b = e;
                            loop {
                                match self.m.st_ref().get(b) {
                                    E::Lam(x, bi, d, body) => {
                                        let d_inst = self.m.st().instantiate_rev(d, bvars);
                                        let fv = self.m.push_local(x, d_inst, None, bi, false);
                                        bvar_ids.push(self.m.fvar_id(fv));
                                        bvars.push(fv);
                                        info.push((false, x, bi, false, d_inst, None));
                                        b = body;
                                    }
                                    E::Let(x, t, v, body, nd) => {
                                        let t_inst = self.m.st().instantiate_rev(t, bvars);
                                        let v_inst = self.m.st().instantiate_rev(v, bvars);
                                        let fv = self.m.push_local(x, t_inst, Some(v_inst), crate::expr::BI::Default, nd);
                                        bvar_ids.push(self.m.fvar_id(fv));
                                        bvars.push(fv);
                                        info.push((true, x, crate::expr::BI::Default, nd, t_inst, Some(v_inst)));
                                        b = body;
                                    }
                                    _ => break,
                                }
                            }
                            let mut visited = Vec::with_capacity(info.len());
                            let mut binders_changed = false;
                            for idx in 0..info.len() {
                                let id = bvar_ids[outer + idx];
                                let (ty, val) = (self.m.fdecl(id).ty, self.m.fdecl(id).val);
                                let ty2 = self.anp_visit_closed(ty, base, cache, memo)?;
                                let val2 = match val {
                                    Some(v) => Some(self.anp_visit_closed(v, base, cache, memo)?),
                                    None => None,
                                };
                                let ty_final = if !info[idx].0 { self.m.st().head_beta(ty2) } else { ty2 };
                                binders_changed |= ty_final != info[idx].4 || val2 != info[idx].5;
                                visited.push((id, ty2, val2, ty_final));
                            }
                            let orig: Vec<_> = visited
                                .iter()
                                .map(|&(id, ty, val, _)| (id, self.m.set_local_type_value(id, ty, val)))
                                .collect();
                            let b2 = self.anp_visit(b, bvars, bvar_ids, base, cache, memo);
                            for (id, (ty, val)) in orig {
                                self.m.set_local_type_value(id, ty, val);
                            }
                            let b2 = b2?;
                            if !binders_changed && b2 == b {
                                return Ok(e);
                            }
                            let mut acc = b2;
                            for k in (0..info.len()).rev() {
                                let (is_let, name, bi, nd, _, _) = info[k];
                                let (_, _, val2, ty_final) = visited[k];
                                let prefix = &bvar_ids[..outer + k];
                                let ty_abs = self.m.st().abstract_fvars(ty_final, prefix);
                                if is_let {
                                    let val_abs = self.m.st().abstract_fvars(val2.unwrap(), prefix);
                                    acc = self.m.st().mk(E::Let(name, ty_abs, val_abs, acc, nd));
                                } else {
                                    acc = self.m.st().lam(name, bi, ty_abs, acc);
                                }
                            }
                            Ok(acc)
                        })();
                        bvars.truncate(outer);
                        bvar_ids.truncate(outer);
                        res
                    };
                    self.m.set_lctx(saved);
                    r?
                }
                E::Pi(..) => {
                    let saved = self.m.lctx();
                    let eager = !cache || self.m.st_ref().has_mvar(e);
                    let r = if eager {
                        let e_inst = if bvars.is_empty() || self.m.st_ref().ex.closed(e) {
                            e
                        } else {
                            self.m.st().instantiate_rev(e, bvars)
                        };
                        (|| {
                            let mut xs = Vec::new();
                            let mut b = e_inst;
                            while let E::Pi(x, bi, d, body) = self.m.st_ref().get(b) {
                                let d = self.m.st().instantiate_rev(d, &xs);
                                xs.push(self.m.push_local(x, d, None, bi, false));
                                b = body;
                            }
                            let b = self.m.st().instantiate_rev(b, &xs);
                            self.anp_visit_binders(&xs, base, cache, memo, |this, memo| {
                                let b = this.anp_visit_closed(b, base, cache, memo)?;
                                let res = this.m.mk_forall(&xs, b)?;
                                Ok(if bvar_ids.is_empty() { res } else { this.m.st().abstract_fvars(res, bvar_ids) })
                            })
                        })()
                    } else {
                        let outer = bvars.len();
                        let res = (|| {
                            let mut info: Vec<(Name, crate::expr::BI, Expr)> = Vec::new();
                            let mut b = e;
                            while let E::Pi(x, bi, d, body) = self.m.st_ref().get(b) {
                                let d_inst = self.m.st().instantiate_rev(d, bvars);
                                let fv = self.m.push_local(x, d_inst, None, bi, false);
                                bvar_ids.push(self.m.fvar_id(fv));
                                bvars.push(fv);
                                info.push((x, bi, d_inst));
                                b = body;
                            }
                            let mut visited = Vec::with_capacity(info.len());
                            let mut binders_changed = false;
                            for idx in 0..info.len() {
                                let id = bvar_ids[outer + idx];
                                let ty = self.m.fdecl(id).ty;
                                let ty2 = self.anp_visit_closed(ty, base, cache, memo)?;
                                let ty_final = self.m.st().head_beta(ty2);
                                binders_changed |= ty_final != info[idx].2;
                                visited.push((id, ty2, ty_final));
                            }
                            let orig: Vec<_> = visited
                                .iter()
                                .map(|&(id, ty, _)| (id, self.m.set_local_type_value(id, ty, None)))
                                .collect();
                            let b2 = self.anp_visit(b, bvars, bvar_ids, base, cache, memo);
                            for (id, (ty, val)) in orig {
                                self.m.set_local_type_value(id, ty, val);
                            }
                            let b2 = b2?;
                            if !binders_changed && b2 == b {
                                return Ok(e);
                            }
                            let mut acc = b2;
                            for k in (0..info.len()).rev() {
                                let (name, bi, _) = info[k];
                                let (_, _, ty_final) = visited[k];
                                let prefix = &bvar_ids[..outer + k];
                                let ty_abs = self.m.st().abstract_fvars(ty_final, prefix);
                                acc = self.m.st().pi(name, bi, ty_abs, acc);
                            }
                            Ok(acc)
                        })();
                        bvars.truncate(outer);
                        bvar_ids.truncate(outer);
                        res
                    };
                    self.m.set_lctx(saved);
                    r?
                }
                E::MData(kv, b) => {
                    let b2 = self.anp_visit(b, bvars, bvar_ids, base, cache, memo)?;
                    if b2 == b { e } else { self.m.st().mdata(kv, b2) }
                }
                E::Proj(s, i, b) => {
                    let b2 = self.anp_visit(b, bvars, bvar_ids, base, cache, memo)?;
                    if b2 == b { e } else { self.m.st().mk(E::Proj(s, i, b2)) }
                }
                E::App(..) => {
                    let (f, args) = self.m.st_ref().app_args(e);
                    let f2 = self.anp_visit(f, bvars, bvar_ids, base, cache, memo)?;
                    let mut changed = f2 != f;
                    let mut out = Vec::with_capacity(args.len());
                    for &a in args.iter() {
                        let a2 = self.anp_visit(a, bvars, bvar_ids, base, cache, memo)?;
                        changed |= a2 != a;
                        out.push(a2);
                    }
                    if !changed { e } else { self.m.st().apps(f2, &out) }
                }
                _ => e,
            }
        };
        memo.insert(self.m.st_ref(), e, ctx_key, r);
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
            let ty = self.anp_visit_closed(ty, base, cache, memo)?;
            let val = match val {
                Some(v) => Some(self.anp_visit_closed(v, base, cache, memo)?),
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

    /// Lean's `abstractProof` (`postprocessType := pure`): infer the proof's type outside the exporting context,
    /// beta/zeta-reduce it, and close it as an auxiliary theorem.
    pub(crate) fn abstract_proof_plain(&mut self, proof: Expr, base: Name, cache: bool) -> R<Expr> {
        let saved = self.exporting();
        self.set_exporting(false);
        let ty = self.m.infer(proof);
        self.set_exporting(saved);
        let ty = self.m.instantiate_mvars(ty?);
        let ty = self.beta_reduce(ty);
        let ty = self.zeta_reduce(ty);
        let cache = cache && !self.has_sorry(proof);
        self.mk_aux_theorem(ty, proof, base, cache)
    }

    /// Lean's `abstractProof` with `postprocessType` the nested-proof visit.
    fn abstract_proof(&mut self, proof: Expr, base: Name, cache: bool, memo: &mut AnpMemo) -> R<Expr> {
        let saved = self.exporting();
        self.set_exporting(false);
        let ty = self.m.infer(proof);
        self.set_exporting(saved);
        let ty = self.m.instantiate_mvars(ty?);
        let ty = self.beta_reduce(ty);
        let ty = self.zeta_reduce(ty);
        let ty = self.anp_visit_closed(ty, base, cache, memo)?;
        let cache = cache && !self.has_sorry(proof);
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
        let uses_native = self.has_native_computation_axiom(value);
        if cache && !uses_native && let Some(n) = self.cached_aux_lemma(&lparams, ty, private, defeq) {
            return Ok(n);
        }
        let n = self.mk_aux_decl_name(kind);
        use super::super::decl::{AuxDecl, AuxKind};
        use crate::modules::Exported;
        // `Environment.hasUnsafe`: the lookups of the declaration's view (`setExporting false`).
        let saved_view = self.m.enter_view(false);
        let unsafe_ = self.mentions_unsafe(ty) || self.mentions_unsafe(value);
        self.m.leave_view(saved_view);
        let aux_kind = match (unsafe_, kind) {
            (true, _) => AuxKind::Def(crate::env::Hints::Opaque),
            (false, "_simp") => AuxKind::ExposedThm,
            (false, _) => AuxKind::Thm,
        };
        let exported = match (self.aux_export(n, aux_kind), kind) {
            (Exported::Axiom, "_simp") => Exported::AsIs,
            (exported, _) => exported,
        };
        self.add_aux_decl(AuxDecl { name: n, lparams, ty, value, kind: aux_kind, exported, unsafe_, partial: false, check_limit: None, kernel_replacement: None, all: crate::env::Block::Alone }, None, None)?;
        self.fork_on_add(aux_kind, false);
        if defeq {
            self.tag_defeq(n);
        }
        if infer_rfl {
            self.infer_defeq_attr(n, ty, value)?;
        }
        if !uses_native && !self.m.st_ref().ex.has_any_mvar(ty) && !self.m.st_ref().has_fvar(ty) {
            let ty = self.m.st().persist(ty).expect("persistent auxiliary lemma type");
            self.module_aux_lemmas.push(super::super::AuxLemma { name: n, ty, private, defeq });
        }
        Ok(n)
    }

    /// The `auxLemmasExt` lookup: the latest lemma of the key, with the given universe parameters; for a private
    /// context, then the latest public one.
    pub(crate) fn cached_aux_lemma(&mut self, lparams: &[Name], ty: Expr, private: bool, defeq: bool) -> Option<Name> {
        let keys: &[bool] = if private { &[true, false] } else { &[false] };
        let (skip_lo, skip_hi) = self.realization_aux_lemma_skip;
        for &want in keys {
            let native = self.module_aux_lemmas.iter().enumerate().rev().find_map(|(idx, l)| {
                if idx >= skip_lo && idx < skip_hi { return None; }
                if l.private != want || l.defeq != defeq { return None; }
                if !self.m.contains(l.name) { return None; }
                self.alpha_eq(l.ty, ty).then_some(l.name)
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
    fn closure_preprocess_checks_only_with_an_ambient_let() {
        let mut e = Elab::new(Meta::new(Store::empty(), Env::new(vec![]), Default::default()));
        let prop = e.m.st.prop();
        let one = e.m.st.lv.of_nat(1);
        let sort = e.m.st.sort(one);
        // An ill-typed application makes a call to Meta.check observable without adding a declaration.
        let bad = e.m.st.app(prop, prop);
        assert!(e.m.check(bad).is_err());
        assert_eq!(e.mk_value_type_closure(sort, bad, false).unwrap().value, bad);

        let have = e.m.push_local(Name::ANON, sort, Some(prop), BI::Default, true);
        let closure = e.mk_value_type_closure(bad, have, false).unwrap();
        assert_eq!(closure.expr_args, [have]);
        let outer = e.m.lctx();
        e.m.push_local_raw(Name::ANON, sort, Some(crate::meta::LAZY_LET_VAL), BI::Default);
        assert!(e.mk_value_type_closure(sort, bad, false).is_err());
        assert!(e.mk_value_type_closure(bad, prop, false).is_err());
        assert!(e.mk_value_type_closure(sort, bad, true).is_ok());
        e.m.set_lctx(outer);
        assert!(e.mk_value_type_closure(sort, bad, false).is_ok());
    }

    #[test]
    fn closure_keeps_a_let_unfolded_by_argument_checking() {
        let mut e = Elab::new(Meta::new(Store::empty(), Env::new(vec![]), Default::default()));
        let prop = e.m.st.prop();
        let one = e.m.st.lv.of_nat(1);
        let sort = e.m.st.sort(one);
        // With A := Prop and p : Prop, (fun x : A => x) p needs A's value to type-check.
        let a = e.m.push_local_raw(Name::ANON, sort, Some(prop), BI::Default);
        let p = e.m.push_local_raw(Name::ANON, prop, None, BI::Default);
        let body = e.m.st.bvar(0);
        let id = e.m.st.lam(Name::ANON, BI::Default, a, body);
        let value = e.m.st.app(id, p);
        let closure = e.mk_value_type_closure(a, value, false).unwrap();
        assert_eq!(closure.expr_args, [p]);
        assert!(matches!(e.m.st.get(closure.value), E::Lam(_, _, _, b) if matches!(e.m.st.get(b), E::Let(..))));
        e.m.check(closure.value).unwrap();
        let inferred = e.m.infer(closure.value).unwrap();
        assert!(e.m.is_def_eq(inferred, closure.ty).unwrap());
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

    /// `mk_value_type_closure` preserves a context's overridden binder info (`withExplicitToImplicit`),
    /// so auxiliary proofs abstracted inside inductive constructors bind header parameters implicitly.
    #[test]
    fn closure_respects_context_overridden_binder_info() {
        let mut e = Elab::new(Meta::new(Store::empty(), Env::new(vec![]), Default::default()));
        let prop = e.m.st.prop();
        let one = e.m.st.lv.of_nat(1);
        let type0 = e.m.st.sort(one);
        let a_ty = axiom(&mut e, "A", type0);
        let p_ty = e.m.st.pi(Name::ANON, BI::Default, a_ty, prop);
        let p = axiom(&mut e, "P", p_ty);
        let b0 = e.m.st.bvar(0);
        let pb0 = e.m.st.app(p, b0);
        let mk_ty = e.m.st.pi(Name::ANON, BI::Default, a_ty, pb0);
        let mk = axiom(&mut e, "mkP", mk_ty);

        let x_name = e.m.n("ps");
        let x = e.m.push_local(x_name, a_ty, None, BI::Default, false);
        let proof = e.m.st.app(mk, x);
        let ty = e.m.st.app(p, x);

        let outer = e.m.lctx();
        e.enter_explicit_to_implicit(&[x]);
        let cl = e.mk_value_type_closure(ty, proof, true).unwrap();
        e.m.set_lctx(outer);

        match e.m.st_ref().get(cl.ty) {
            E::Pi(n, bi, _, _) => {
                assert_eq!(n, x_name);
                assert_eq!(bi, BI::Implicit);
            }
            other => panic!("expected Pi with implicit binder, got {other:?}"),
        }
    }

    /// `abstract_proof_plain` infers the proof's actual type (under `withoutExporting`), matching
    /// Lean's `Meta.abstractProof` used by `fillHolesFromWhereFinally`.
    #[test]
    fn abstract_proof_plain_uses_inferred_type() {
        let mut e = Elab::new(Meta::new(Store::empty(), Env::new(vec![]), Default::default()));
        let prop = e.m.st.prop();
        let unfolded = axiom(&mut e, "Unfolded", prop);
        let folded_name = e.m.n("Folded");
        e.m.env.push(Const {
            name: folded_name,
            lparams: vec![],
            ty: prop,
            kind: Kind::Def { value: unfolded, hints: crate::env::Hints::Regular(1), all: crate::env::Block::Alone, partial: false },
            unsafe_: false,
        });
        let pf = axiom(&mut e, "pf", unfolded);
        let base = e.m.n("D");
        let call = e.abstract_proof_plain(pf, base, false).unwrap();
        let aux_name = e.m.st_ref().const_name(call).expect("aux theorem const");
        let aux = e.m.find(aux_name).expect("aux theorem added");
        assert_eq!(aux.ty, unfolded);
    }

    /// Deep nested lambdas with no nested proofs stay linear in `Store` work, while a proof nested
    /// under those lambdas that references outer bound variables is still abstracted with its binders.
    #[test]
    fn nested_proofs_defers_bvars_linearly_and_abstracts_deep_proofs() {
        let mut e = Elab::new(Meta::new(Store::empty(), Env::new(vec![]), Default::default()));
        let prop = e.m.st.prop();
        let one = e.m.st.lv.of_nat(1);
        let type0 = e.m.st.sort(one);
        let a_ty = axiom(&mut e, "A", type0);
        let a_to_a = e.m.st.pi(Name::ANON, BI::Default, a_ty, a_ty);
        let wrap_ty = e.m.st.pi(Name::ANON, BI::Default, a_to_a, a_ty);
        let wrap = axiom(&mut e, "wrap", wrap_ty);
        let add_ty = e.m.st.pi(Name::ANON, BI::Default, a_ty, a_to_a);
        let add = axiom(&mut e, "add", add_ty);
        let p_ty = e.m.st.pi(Name::ANON, BI::Default, a_ty, prop);
        let p = axiom(&mut e, "P", p_ty);
        let b0 = e.m.st.bvar(0);
        let pb0 = e.m.st.app(p, b0);
        let mk_ty = e.m.st.pi(Name::ANON, BI::Default, a_ty, pb0);
        let mk = axiom(&mut e, "mkP", mk_ty);
        // `useP : (x : A) → P x → A`
        let use_p_inner = e.m.st.pi(Name::ANON, BI::Default, pb0, a_ty);
        let use_p_ty = e.m.st.pi(Name::ANON, BI::Default, a_ty, use_p_inner);
        let use_p = axiom(&mut e, "useP", use_p_ty);
        let x_n = e.m.n("x");
        let base_n = e.m.n("D");

        let build_no_proof = |e: &mut Elab<Meta>, n: usize| -> Expr {
            let mut sum = e.m.st.bvar((n - 1) as u32);
            for i in (0..n - 1).rev() {
                let bv = e.m.st.bvar(i as u32);
                sum = e.m.st.apps(add, &[sum, bv]);
            }
            let mut cur = sum;
            for _ in 0..n {
                let lam = e.m.st.lam(x_n, BI::Default, a_ty, cur);
                cur = e.m.st.app(wrap, lam);
            }
            cur
        };

        let measure = |e: &mut Elab<Meta>, n: usize| -> u64 {
            let term = build_no_proof(e, n);
            let before = crate::units::by_path()[crate::units::Path::Store as usize];
            let out = e.abstract_nested_proofs(term, base_n, true).unwrap();
            let after = crate::units::by_path()[crate::units::Path::Store as usize];
            assert_eq!(out, term, "proof-free term should be returned unchanged");
            after - before
        };

        let s50 = measure(&mut e, 50);
        let s200 = measure(&mut e, 200);
        assert!(
            s200 <= s50 * 6 + 64,
            "abstract_nested_proofs store work grew superlinearly on proof-free chain: n=50 -> {s50}, n=200 -> {s200}"
        );

        // Now place a non-atomic proof `mkP (add #3 #0)` under 4 nested lambdas and verify abstraction.
        let b3 = e.m.st.bvar(3);
        let arg = e.m.st.apps(add, &[b3, b0]);
        let proof = e.m.st.app(mk, arg);
        let mut cur = e.m.st.apps(use_p, &[arg, proof]);
        for _ in 0..4 {
            let lam = e.m.st.lam(x_n, BI::Default, a_ty, cur);
            cur = e.m.st.app(wrap, lam);
        }
        let out = e.abstract_nested_proofs(cur, base_n, true).unwrap();
        assert_ne!(out, cur, "nested non-atomic proof under deferred lambdas should be abstracted");
        let mut leaf = out;
        for _ in 0..4 {
            let E::App(_, lam) = e.m.st.get(leaf) else { panic!("expected wrap app") };
            let E::Lam(_, _, _, body) = e.m.st.get(lam) else { panic!("expected lam") };
            leaf = body;
        }
        let (_, args) = e.m.st.app_args(leaf);
        assert_eq!(args.len(), 2);
        let (aux_head, aux_args) = e.m.st.app_args(args[1]);
        let aux_name = e.m.st.const_name(aux_head).expect("abstracted proof should call aux theorem");
        assert!(e.m.find(aux_name).is_some(), "aux theorem must exist in environment");
        assert_eq!(aux_args.as_slice(), &[b3, b0], "aux theorem call should pass the two referenced outer bvars");
    }

    /// With `cache = false`, the same instantiated proof under sibling binders and at different
    /// depths shares one auxiliary theorem, matching Lean's `checkCache` on instantiated terms.
    #[test]
    fn nested_proofs_shares_instantiated_proof_across_binders_and_depths_without_cache() {
        let mut e = Elab::new(Meta::new(Store::empty(), Env::new(vec![]), Default::default()));
        let prop = e.m.st.prop();
        let one = e.m.st.lv.of_nat(1);
        let type0 = e.m.st.sort(one);
        let a_ty = axiom(&mut e, "A", type0);
        let a_to_a = e.m.st.pi(Name::ANON, BI::Default, a_ty, a_ty);
        let add_ty = e.m.st.pi(Name::ANON, BI::Default, a_ty, a_to_a);
        let add = axiom(&mut e, "add", add_ty);
        let pair_ty = e.m.st.pi(Name::ANON, BI::Default, a_ty, a_to_a);
        let pair = axiom(&mut e, "pair", pair_ty);
        let wrap_ty = e.m.st.pi(Name::ANON, BI::Default, a_to_a, a_ty);
        let wrap = axiom(&mut e, "wrap", wrap_ty);
        let p_ty = e.m.st.pi(Name::ANON, BI::Default, a_ty, prop);
        let p = axiom(&mut e, "P", p_ty);
        let b0 = e.m.st.bvar(0);
        let b1 = e.m.st.bvar(1);
        let pb0 = e.m.st.app(p, b0);
        let mk_ty = e.m.st.pi(Name::ANON, BI::Default, a_ty, pb0);
        let mk = axiom(&mut e, "mkP", mk_ty);
        let use_p_inner = e.m.st.pi(Name::ANON, BI::Default, pb0, a_ty);
        let use_p_ty = e.m.st.pi(Name::ANON, BI::Default, a_ty, use_p_inner);
        let use_p = axiom(&mut e, "useP", use_p_ty);
        let x_n = e.m.n("x");
        let y_n = e.m.n("y");
        let z_n = e.m.n("z");

        // 1. Sibling binders: `fun x => pair (wrap fun y => useP (add x x) (mkP (add x x)))
        //                                    (wrap fun z => useP (add x x) (mkP (add x x)))`
        let add_b1 = e.m.st.apps(add, &[b1, b1]);
        let pf_b1 = e.m.st.app(mk, add_b1);
        let use_b1 = e.m.st.apps(use_p, &[add_b1, pf_b1]);
        let lam_y = e.m.st.lam(y_n, BI::Default, a_ty, use_b1);
        let branch_y = e.m.st.app(wrap, lam_y);
        let lam_z = e.m.st.lam(z_n, BI::Default, a_ty, use_b1);
        let branch_z = e.m.st.app(wrap, lam_z);
        let sib_body = e.m.st.apps(pair, &[branch_y, branch_z]);
        let sib_term = e.m.st.lam(x_n, BI::Default, a_ty, sib_body);
        let base_sib = e.m.n("Sib");
        let out_sib = e.abstract_nested_proofs(sib_term, base_sib, false).unwrap();
        let E::Lam(_, _, _, out_sib_body) = e.m.st.get(out_sib) else { panic!("expected lam") };
        let (_, sib_args) = e.m.st.app_args(out_sib_body);
        let extract_wrapped_aux = |st: &crate::env::Store, wrapped: Expr| -> (Name, Vec<Expr>) {
            let E::App(_, lam) = st.get(wrapped) else { panic!("expected wrap app") };
            let E::Lam(_, _, _, body) = st.get(lam) else { panic!("expected lam") };
            let (_, args) = st.app_args(body);
            let (h, h_args) = st.app_args(args[1]);
            (st.const_name(h).expect("aux const"), h_args.to_vec())
        };
        let (aux_y, args_y) = extract_wrapped_aux(&e.m.st, sib_args[0]);
        let (aux_z, args_z) = extract_wrapped_aux(&e.m.st, sib_args[1]);
        assert_eq!(aux_y, aux_z, "sibling binders sharing `mkP (add x x)` must reuse one aux theorem");
        assert_eq!(args_y, vec![b1]);
        assert_eq!(args_z, vec![b1]);
        let sib_proof_2 = e.m.n("Sib._proof_2");
        assert!(e.m.find(sib_proof_2).is_none(), "second aux theorem must not be created");

        // 2. Two depths: `fun x => pair (useP (add x x) (mkP (add x x)))
        //                               (wrap fun y => useP (add x x) (mkP (add x x)))`
        let add_b0 = e.m.st.apps(add, &[b0, b0]);
        let pf_b0 = e.m.st.app(mk, add_b0);
        let use_b0 = e.m.st.apps(use_p, &[add_b0, pf_b0]);
        let depth_body = e.m.st.apps(pair, &[use_b0, branch_y]);
        let depth_term = e.m.st.lam(x_n, BI::Default, a_ty, depth_body);
        let base_depth = e.m.n("Depth");
        let out_depth = e.abstract_nested_proofs(depth_term, base_depth, false).unwrap();
        let E::Lam(_, _, _, out_depth_body) = e.m.st.get(out_depth) else { panic!("expected lam") };
        let (_, depth_args) = e.m.st.app_args(out_depth_body);
        let (_, shallow_args) = e.m.st.app_args(depth_args[0]);
        let (sh_h, sh_args) = e.m.st.app_args(shallow_args[1]);
        let aux_shallow = e.m.st.const_name(sh_h).expect("aux const at depth 1");
        let (aux_deep, deep_args) = extract_wrapped_aux(&e.m.st, depth_args[1]);
        assert_eq!(aux_shallow, aux_deep, "same instantiated proof at two depths must reuse one aux theorem");
        assert_eq!(sh_args.as_slice(), &[b0]);
        assert_eq!(deep_args, vec![b1]);
        let depth_proof_2 = e.m.n("Depth._proof_2");
        assert!(e.m.find(depth_proof_2).is_none(), "second aux theorem must not be created across depths");

        // 3. Repeated binder term whose proof mentions both outer `x` and its own binder `y`:
        //    `fun x => pair (wrap fun w => wrap fun y => useP (add x y) (mkP (add x y)))
        //                   (wrap fun z => wrap fun y => useP (add x y) (mkP (add x y)))`
        let b2 = e.m.st.bvar(2);
        let w_n = e.m.n("w");
        let add_xy = e.m.st.apps(add, &[b2, b0]);
        let pf_xy = e.m.st.app(mk, add_xy);
        let use_xy = e.m.st.apps(use_p, &[add_xy, pf_xy]);
        let inner_y = e.m.st.lam(y_n, BI::Default, a_ty, use_xy);
        let wrap_y = e.m.st.app(wrap, inner_y);
        let lam_w = e.m.st.lam(w_n, BI::Default, a_ty, wrap_y);
        let branch_w = e.m.st.app(wrap, lam_w);
        let lam_z2 = e.m.st.lam(z_n, BI::Default, a_ty, wrap_y);
        let branch_z2 = e.m.st.app(wrap, lam_z2);
        let binder_body = e.m.st.apps(pair, &[branch_w, branch_z2]);
        let binder_term = e.m.st.lam(x_n, BI::Default, a_ty, binder_body);
        let base_binder = e.m.n("Binder");
        let out_binder = e.abstract_nested_proofs(binder_term, base_binder, false).unwrap();
        let E::Lam(_, _, _, out_binder_body) = e.m.st.get(out_binder) else { panic!("expected lam") };
        let (_, binder_args) = e.m.st.app_args(out_binder_body);
        let extract_double_wrapped_aux = |st: &crate::env::Store, wrapped: Expr| -> (Name, Vec<Expr>) {
            let E::App(_, lam1) = st.get(wrapped) else { panic!("expected outer wrap app") };
            let E::Lam(_, _, _, body1) = st.get(lam1) else { panic!("expected outer lam") };
            let E::App(_, lam2) = st.get(body1) else { panic!("expected inner wrap app") };
            let E::Lam(_, _, _, body2) = st.get(lam2) else { panic!("expected inner lam") };
            let (_, args) = st.app_args(body2);
            let (h, h_args) = st.app_args(args[1]);
            (st.const_name(h).expect("aux const"), h_args.to_vec())
        };
        let (aux_w, args_w) = extract_double_wrapped_aux(&e.m.st, binder_args[0]);
        let (aux_z2, args_z2) = extract_double_wrapped_aux(&e.m.st, binder_args[1]);
        assert_eq!(aux_w, aux_z2, "repeated binder term under distinct outer binders must reuse one aux theorem");
        assert_eq!(args_w, vec![b2, b0]);
        assert_eq!(args_z2, vec![b2, b0]);
        let binder_proof_2 = e.m.n("Binder._proof_2");
        assert!(e.m.find(binder_proof_2).is_none(), "second aux theorem must not be created for repeated binder term");
    }
}
