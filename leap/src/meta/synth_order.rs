//! Lean's `computeSynthOrder`: the order in which instance resolution synthesizes an instance's instance arguments.

use super::{Meta, R, Transparency};
use crate::core::Core;
use crate::expr::{E, Expr, BI};
use crate::name::Name;

/// The result of computing an instance's synthesis order in its telescope.
pub enum SynthOrder {
    Ready { order: Vec<u32>, types: Vec<Expr> },
    Stuck(Vec<Expr>),
    OutParams(Expr),
}

impl Meta {
    /// Compute the order at reducible transparency. The caller owns the temporary metavariable and local context.
    pub fn compute_synth_order(&mut self, decl: Name, strict: bool, trace: bool) -> R<SynthOrder> {
        let ty = self.find(decl).map(|c| c.ty).ok_or_else(|| super::Ex::error("unknown instance"))?;
        let proj = self.info.projections.get(&decl).map(|p| p.nparams as usize);
        self.with_transparency(Transparency::Reducible, |m| m.synth_order_core(ty, proj, strict, trace))
    }

    fn synth_order_core(&mut self, ty: Expr, proj: Option<usize>, strict: bool, trace: bool) -> R<SynthOrder> {
        let (mvars, bis, t) = self.meta_telescope_reducing(ty)?;
        let t = self.whnf(t)?;
        let (vars, _) = self.forall_telescope_reducing(ty)?;
        let ids: Vec<u32> = mvars.iter().map(|&x| match self.st.get(x) {
            E::MVar(m) => m,
            _ => unreachable!("a fresh metavariable"),
        }).collect();
        // The non-out-parameters of the result are known during resolution.
        let outs = self.semi_out_params(t)?;
        let targs = self.st.app_args(t).1;
        for (i, &a) in targs.iter().enumerate() {
            if !outs.contains(&i) {
                self.assign_mvars_in(a, &ids, &vars)?;
            }
        }
        let mut order = Vec::new();
        let mut to_synth: Vec<usize> = (0..mvars.len()).filter(|&i| bis[i] == BI::Inst).collect();
        while !to_synth.is_empty() {
            let mut next = None;
            for &i in &to_synth {
                let at = self.infer(mvars[i])?;
                let at = self.instantiate_mvars(at);
                // A structure projection's instance argument is the structure itself.
                if proj == Some(i) {
                    self.assign_mvars_in(at, &ids, &vars)?;
                    next = Some(i);
                    break;
                }
                let lctx = self.lctx;
                let (_, b) = self.forall_telescope_reducing(at)?;
                let b = self.whnf(b)?;
                let outs = self.semi_out_params(b)?;
                let bargs = self.st.app_args(b).1;
                let ready = bargs.iter().enumerate().all(|(j, &a)| outs.contains(&j) || !self.st.has_mvar(a));
                self.lctx = lctx;
                if ready {
                    next = Some(i);
                    break;
                }
            }
            let next = match next {
                Some(i) => i,
                None if strict => {
                    let mut remaining = Vec::with_capacity(to_synth.len());
                    for &i in &to_synth {
                        let at = self.infer(mvars[i])?;
                        remaining.push(self.instantiate_mvars(at));
                    }
                    return Ok(SynthOrder::Stuck(remaining));
                }
                None => to_synth[0],
            };
            order.push(next as u32);
            to_synth.retain(|&i| i != next);
            let nt = self.infer(mvars[next])?;
            self.assign_mvars_in(nt, &ids, &vars)?;
            self.assign_mvars_in(mvars[next], &ids, &vars)?;
        }
        if strict {
            let result = self.instantiate_mvars(t);
            if self.st.has_mvar(result) {
                return Ok(SynthOrder::OutParams(result));
            }
        }
        let types = if trace {
            order.iter().map(|&i| self.infer(vars[i as usize])).collect::<R<Vec<_>>>()?
        } else {
            Vec::new()
        };
        Ok(SynthOrder::Ready { order, types })
    }

    /// `getSemiOutParamPositionsOf`: the out- and semi-out-parameter positions of the class application `t`.
    fn semi_out_params(&mut self, t: Expr) -> R<Vec<usize>> {
        let f = self.st.app_fn(t);
        let E::Const(c, _) = self.st.get(f) else { return Ok(Vec::new()) };
        let mut pos: Vec<usize> = self.info.classes.get(&c).map(|ci| ci.out_params.iter().map(|&i| i as usize).collect()).unwrap_or_default();
        let fty = self.infer(f)?;
        let lctx = self.lctx;
        let (args, _) = self.forall_telescope_reducing(fty)?;
        let semi = self.k.semi_out_param;
        for (i, &a) in args.iter().enumerate() {
            let at = self.infer(a)?;
            if self.st.head_const(at) == Some(semi) {
                pos.push(i);
            }
        }
        self.lctx = lctx;
        Ok(pos)
    }

    /// `assignMVarsIn`: each of the telescope's metavariables in `e` (and in their types) assigned its free variable.
    fn assign_mvars_in(&mut self, e: Expr, ids: &[u32], vars: &[Expr]) -> R<()> {
        for m in self.collect_mvars(e) {
            if let Some(i) = ids.iter().position(|&x| x == m) {
                self.assign(m, vars[i]);
            }
            let t = self.mdecl(m).ty;
            self.assign_mvars_in(t, ids, vars)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Const, Env, Kind, Store};

    /// An instance whose return type lists a dependent argument `?b : Dep ?a` before `?a`:
    /// `collect_mvars` yields `[?b, ?a]`, so recursing into `?b`'s type assigns `?a` before the outer
    /// loop visits `?a` again (matching Lean's `computeSynthOrder.assignMVarsIn`).
    #[test]
    fn compute_synth_order_handles_dependent_mvar_revisit() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let prop = m.st.prop();
        let one = m.st.lv.one();
        let type0 = m.st.sort(one);
        let dep_n = m.n("Dep");
        let dep_ty = m.st.pi(Name::ANON, BI::Default, type0, type0);
        m.env.push(Const { name: dep_n, lparams: vec![], ty: dep_ty, kind: Kind::Axiom, unsafe_: false });
        let dep_e = m.st.cnst(dep_n, &[]);

        let cls_n = m.n("DepCls");
        // `DepCls (a : Type) (b : Dep a) (a' : Type) : Prop`, with `b` appearing before `a'` (both non-out).
        let cls_ty = {
            let b0 = m.st.bvar(0);
            let dep_b0 = m.st.app(dep_e, b0);
            let inner = m.st.pi(Name::ANON, BI::Default, type0, prop);
            let mid = m.st.pi(Name::ANON, BI::Default, dep_b0, inner);
            m.st.pi(Name::ANON, BI::Default, type0, mid)
        };
        m.env.push(Const { name: cls_n, lparams: vec![], ty: cls_ty, kind: Kind::Axiom, unsafe_: false });
        // Mark parameter 0 as an outParam so `b : Dep ?a` is visited first in non-out-params, then `a' = ?a`.
        m.info.classes.insert(cls_n, crate::info::ClassInfo { out_params: vec![0], ..Default::default() });

        let inst_n = m.n("instDep");
        // `∀ (a : Type) (b : Dep a), DepCls a b a`
        let inst_ty = {
            let a = m.st.bvar(1);
            let b = m.st.bvar(0);
            let cls_e = m.st.cnst(cls_n, &[]);
            let ret = m.st.apps(cls_e, &[a, b, a]);
            let dep_a = m.st.app(dep_e, b);
            let inner = m.st.pi(Name::ANON, BI::Default, dep_a, ret);
            m.st.pi(Name::ANON, BI::Default, type0, inner)
        };
        m.env.push(Const { name: inst_n, lparams: vec![], ty: inst_ty, kind: Kind::Axiom, unsafe_: false });

        let res = m.compute_synth_order(inst_n, true, false).unwrap();
        assert!(matches!(res, SynthOrder::Ready { order, .. } if order.is_empty()));
    }
}
