//! Lean 4.38 `addSmartUnfoldingDef`: `f._sunfold`, the recursive pre-definition with the matches on the recursion
//! argument marked (`sunfoldMatch` / `sunfoldMatchInputs`), which `whnf` unfolds instead of `f`'s `.brecOn` value.
use super::super::Elab;
use super::PreDef;
use crate::core::Core;
use crate::expr::{E, Expr, KVal};
use crate::meta::{R, err};
use crate::name::Name;
use num_bigint::BigUint;

impl<C: Core> Elab<C> {
    /// Lean's `mkAnnotation kind e`.
    fn annotate(&mut self, kind: &str, e: Expr) -> Expr {
        let k = self.m.n(kind);
        let kv = self.m.st().kv(&[(k, KVal::Bool(true))]);
        self.m.st().mdata(kv, e)
    }

    /// Lean 4.38's `markSmartUnfoldingMatch`: `sunfoldMatch := true` when `inputs == 0`,
    /// else `sunfoldMatchInputs := inputs`.
    fn mark_smart_unfolding_match(&mut self, e: Expr, inputs: BigUint) -> Expr {
        if inputs == BigUint::from(0u8) {
            self.annotate("sunfoldMatch", e)
        } else {
            let k = self.m.n("sunfoldMatchInputs");
            let kv = self.m.st().kv(&[(k, KVal::Nat(inputs))]);
            self.m.st().mdata(kv, e)
        }
    }

    /// Lean 4.38's `smartUnfoldingInputMask`: sets bit `start + i` when `args[i]` contains a marked match.
    fn smart_unfolding_input_mask(&self, start: usize, args: &[Expr]) -> BigUint {
        let mut mask = BigUint::from(0u8);
        for (i, &arg) in args.iter().enumerate() {
            if self.contains_smart_unfolding_match(arg) {
                mask |= BigUint::from(1u8) << (start + i);
            }
        }
        mask
    }

    /// Lean's `addSmartUnfoldingDefAux`: the `_sunfold` pre-definition of `p`.
    pub(super) fn smart_unfolding_pre_def(&mut self, p: &PreDef, rec_fns: &[(Name, usize)]) -> R<PreDef> {
        let name = self.m.st().names.str(p.name, "_sunfold");
        let value = self.sunfold_visit(rec_fns, p.value)?;
        Ok(PreDef { name, value, modifiers: super::Modifiers::default(), ..p.clone() })
    }

    fn sunfold_visit(&mut self, rec_fns: &[(Name, usize)], e: Expr) -> R<Expr> {
        match self.m.st_ref().get(e) {
            E::Lam(..) => {
                let saved = self.m.lctx();
                let r = (|| {
                    let (xs, b) = self.lambda_telescope(e);
                    let b = self.sunfold_visit(rec_fns, b)?;
                    self.m.mk_lambda(&xs, b)
                })();
                self.m.set_lctx(saved);
                r
            }
            E::Pi(..) => {
                let saved = self.m.lctx();
                let r = (|| {
                    let mut xs = Vec::new();
                    let mut cur = e;
                    while let E::Pi(n, bi, d, b) = self.m.st_ref().get(cur) {
                        let d = self.m.st().instantiate_rev(d, &xs);
                        let d = self.sunfold_visit(rec_fns, d)?;
                        let x = self.m.push_local(n, d, None, bi, false);
                        xs.push(x);
                        cur = b;
                    }
                    let b = self.m.st().instantiate_rev(cur, &xs);
                    let b = self.sunfold_visit(rec_fns, b)?;
                    self.m.mk_forall(&xs, b)
                })();
                self.m.set_lctx(saved);
                r
            }
            E::Let(..) => {
                let saved = self.m.lctx();
                let r = (|| {
                    let mut xs = Vec::new();
                    let mut ids = Vec::new();
                    let mut cur = e;
                    while let E::Let(n, t, v, b, nd) = self.m.st_ref().get(cur) {
                        let t = self.m.st().instantiate_rev(t, &xs);
                        let v = self.m.st().instantiate_rev(v, &xs);
                        let v = self.sunfold_visit(rec_fns, v)?;
                        let x = self.m.push_local(n, t, Some(v), crate::expr::BI::Default, nd);
                        ids.push(self.m.fvar_id(x));
                        xs.push(x);
                        cur = b;
                    }
                    let b = self.m.st().instantiate_rev(cur, &xs);
                    let b = self.sunfold_visit(rec_fns, b)?;
                    self.m.mk_binding_ext(true, &ids, b, false, true, false)
                })();
                self.m.set_lctx(saved);
                r
            }
            E::MData(kv, b) => {
                let b = self.sunfold_visit(rec_fns, b)?;
                Ok(self.m.st().mdata(kv, b))
            }
            E::Proj(s, i, b) => {
                let b = self.sunfold_visit(rec_fns, b)?;
                Ok(self.m.st().mk(E::Proj(s, i, b)))
            }
            E::App(..) => {
                if let Some(mut ma) = self.match_matcher_app(e, false)
                    && rec_fns.iter().any(|&(f, pos)| self.rec_arg_has_loose_bvars_at(f, pos, e))
                {
                    for k in 0..ma.alts.len() {
                        let n = ma.alt_num_params[k];
                        let saved = self.m.lctx();
                        let r = (|| {
                            let (xs, body) = self.lambda_bounded(ma.alts[k], n);
                            if xs.len() != n {
                                return err("unexpected matcher application alternative");
                            }
                            let body = self.sunfold_visit(rec_fns, body)?;
                            let body = if self.contains_smart_unfolding_match(body) {
                                body
                            } else {
                                self.annotate("sunfoldMatchAlt", body)
                            };
                            self.m.mk_lambda(&xs, body)
                        })();
                        self.m.set_lctx(saved);
                        ma.alts[k] = r?;
                    }
                    for d in &mut ma.discrs {
                        *d = self.sunfold_visit(rec_fns, *d)?;
                    }
                    for rem in &mut ma.remaining {
                        *rem = self.sunfold_visit(rec_fns, *rem)?;
                    }
                    let first_discr_pos = ma.params.len() + 1;
                    let arity = first_discr_pos + ma.discrs.len() + ma.alts.len();
                    let inputs = self.smart_unfolding_input_mask(first_discr_pos, &ma.discrs)
                        | self.smart_unfolding_input_mask(arity, &ma.remaining);
                    let m = self.matcher_app_to_expr(&ma);
                    return Ok(self.mark_smart_unfolding_match(m, inputs));
                }
                let (g, args) = self.m.st_ref().app_args(e);
                let g = self.sunfold_visit(rec_fns, g)?;
                let mut out = Vec::new();
                for &a in args.iter() {
                    out.push(self.sunfold_visit(rec_fns, a)?);
                }
                Ok(self.m.st().apps(g, &out))
            }
            _ => Ok(e),
        }
    }

    /// Lean 4.38's `containsSmartUnfoldingMatch`: whether `e` contains `sunfoldMatch` or `sunfoldMatchInputs`.
    fn contains_smart_unfolding_match(&self, e: Expr) -> bool {
        let st = self.m.st_ref();
        let mut seen = rustc_hash::FxHashSet::default();
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match st.get(e) {
                E::MData(kv, x) => {
                    if st.smart_unfolding_match_inputs(kv).is_some() {
                        return true;
                    }
                    stack.push(x)
                }
                E::App(f, a) => stack.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, x) => stack.push(x),
                _ => {}
            }
        }
        false
    }
}
