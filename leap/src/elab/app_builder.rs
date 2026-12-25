//! Lean's `mkAppM` and `mkAppM'` (`Lean.Meta.AppBuilder`): a constant applied to its explicit arguments, the arguments before them
//! that it binds implicitly made metavariables for unification to assign and its instance arguments synthesized. The
//! fresh names Lean's implementation draws for its metavariables (`mkFreshLevelMVar`, `mkFreshExprMVar`) are counted
//! in `Elab::app_builder_fresh`, which the meta layer's entry advances Lean's name generator by.
use super::Elab;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::{Ex, LeanThrow, MKind, Msg, R, Transparency, err};
use crate::meta::msg_data::MsgData;
use crate::name::Name;

/// What `mkAppM` builds, `instantiateMVars (mkAppN head args)`: the head and the arguments, metavariables
/// instantiated, and for each argument the index of the explicit argument of the call it is.
pub(in crate::elab) struct Built {
    pub head: Expr,
    pub args: Vec<Expr>,
    pub from: Vec<Option<usize>>,
}

/// A failed application keeps the bindings needed by the diagnostic across depth rollback.
pub(in crate::elab) enum Outcome {
    Application(Built),
    Mismatch(Expr, Expr, Box<crate::meta::projection::DiagnosticContext>),
}

impl<C: Core> Elab<C> {
    /// `mk_app_m_of` of the constant named `c`.
    pub(in crate::elab) fn mk_app_m(&mut self, c: &str, xs: &[Expr]) -> R<Expr> {
        let n = self.m.n(c);
        self.mk_app_m_of(n, xs)
    }

    /// Lean's `mkAppM c xs`.
    pub(in crate::elab) fn mk_app_m_of(&mut self, c: Name, xs: &[Expr]) -> R<Expr> {
        self.with_new_mctx_depth(|me| {
            let (f, t) = me.app_builder_const(c)?;
            match me.mk_app_m_args(f, t, xs)? {
                Outcome::Application(b) => Ok(me.m.st().apps(b.head, &b.args)),
                Outcome::Mismatch(f, x, _) => me.throw_builder_mismatch(f, x),
            }
        })
    }

    /// Lean's `mkAppM c xs` in parts, under a new metavariable context depth (`withNewMCtxDepth`): the
    /// metavariables of `xs` stay as they are.
    pub(in crate::elab) fn mk_app_m_built(&mut self, c: Name, xs: &[Expr]) -> R<Outcome> {
        self.with_new_mctx_depth(|me| {
            let (f, t) = me.app_builder_const(c)?;
            me.mk_app_m_args(f, t, xs)
        })
    }

    fn app_builder_const(&mut self, c: Name) -> R<(Expr, Expr)> {
        let Some((lparams, ty)) = self.m.find(c).map(|k| (k.lparams.clone(), k.ty)) else {
            return err(format!("unknown constant '{}'", self.m.st_ref().names.display(c)));
        };
        let us: Vec<Level> = lparams.iter().map(|_| self.m.new_lmvar()).collect();
        self.app_builder_fresh += us.len() as u64;
        let f = self.m.st().cnst(c, &us);
        Ok((f, self.m.st().instantiate_lparams(ty, &lparams, &us)))
    }

    /// `mkAppOptM` takes positions in the entire telescope. A later argument can
    /// determine the type of an earlier instance, so synthesis follows argument checking.
    pub(super) fn mk_app_opt_m(&mut self, c: Name, xs: &[Option<Expr>]) -> R<Expr> {
        self.with_new_mctx_depth(|me| {
            let (f, mut ty) = me.app_builder_const(c)?;
            let mut args = Vec::with_capacity(xs.len());
            let mut insts = Vec::new();
            for &x in xs {
                if !matches!(me.m.st_ref().get(ty), E::Pi(..)) {
                    ty = me.whnf_d(ty)?;
                }
                let E::Pi(n, bi, dom, body) = me.m.st_ref().get(ty) else {
                    return me.throw_msg(crate::md![
                        "AppBuilder for `mkAppOptM`, too many arguments provided to",
                        MsgData::indent_expr(f), MsgData::Line, "arguments",
                        MsgData::OptionalExprArray(xs.to_vec()),
                    ]);
                };
                let arg = if let Some(x) = x {
                    let xt = me.m.infer(x)?;
                    if !me.m.is_def_eq(dom, xt)? {
                        return me.app_builder_mismatch(f, &args, x);
                    }
                    x
                } else {
                    me.app_builder_fresh += 1;
                    let kind = if bi == BI::Inst { MKind::Synthetic } else { MKind::Natural };
                    let m = me.m.new_mvar_named(dom, kind, n);
                    if bi == BI::Inst { insts.push(m); }
                    m
                };
                args.push(arg);
                ty = me.m.st().instantiate1(body, arg);
            }
            let (head, args) = me.app_builder_final("mkAppOptM", f, args, insts)?;
            Ok(me.m.st().apps(head, &args))
        })
    }

    fn app_builder_mismatch<T>(&mut self, f: Expr, args: &[Expr], x: Expr) -> R<T> {
        let fa = self.m.st().apps(f, args);
        let (f, x) = (self.m.instantiate_mvars(fa), self.m.instantiate_mvars(x));
        self.throw_builder_mismatch(f, x)
    }

    fn throw_builder_mismatch<T>(&mut self, f: Expr, x: Expr) -> R<T> {
        let args = vec![f, x];
        let msg = Msg::Throw { lean: LeanThrow::AppTypeMismatch, args };
        Err(Ex::error(self.structured_message("Application type mismatch".into(), msg)))
    }

    /// Lean's `mkAppM' f xs` in parts: `mkAppM` of the term `f`, whose type is inferred before the new depth.
    pub(in crate::elab) fn mk_app_m_term_built(&mut self, f: Expr, xs: &[Expr]) -> R<Outcome> {
        let t = self.m.infer(f)?;
        self.with_new_mctx_depth(|me| me.mk_app_m_args(f, t, xs))
    }

    /// `mkAppMArgs`: the binders of `f`'s type `t` taken in order until every explicit argument is placed.
    fn mk_app_m_args(&mut self, f: Expr, t: Expr, xs: &[Expr]) -> R<Outcome> {
        let mut t = t;
        let mut args = Vec::new();
        let mut from = Vec::new();
        let mut insts = Vec::new();
        let mut i = 0;
        while i < xs.len() {
            if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
                let w = self.whnf_d(t)?;
                if !matches!(self.m.st_ref().get(w), E::Pi(..)) {
                    return self.throw_msg(crate::md![
                        "AppBuilder for `mkAppM`, too many explicit arguments provided to", MsgData::indent_expr(f),
                        MsgData::Line, "arguments", MsgData::indent_d(MsgData::ExprArray(xs.to_vec())),
                    ]);
                }
                t = w;
            }
            let E::Pi(n, bi, d, b) = self.m.st_ref().get(t) else { unreachable!("a binder") };
            if bi != BI::Default {
                self.app_builder_fresh += 1;
            }
            let a = match bi {
                BI::Implicit | BI::StrictImplicit => self.m.new_mvar_named(d, MKind::Natural, n),
                BI::Inst => {
                    let m = self.m.new_mvar_named(d, MKind::Synthetic, n);
                    insts.push(m);
                    m
                }
                BI::Default => {
                    let x = xs[i];
                    let xt = self.m.infer(x)?;
                    let at_least = self.m.transparency().max(Transparency::Default);
                    if !self.m.with_transparency(at_least, |m| m.is_def_eq(d, xt))? {
                        let fa = self.m.st().apps(f, &args);
                        let (fa, x) = (self.m.instantiate_mvars(fa), self.m.instantiate_mvars(x));
                        let reader = self.m.diagnostic_reader();
                        let ctx = self.m.project_diagnostic(&reader, &[fa, x]);
                        return Ok(Outcome::Mismatch(fa, x, Box::new(ctx)));
                    }
                    i += 1;
                    x
                }
            };
            from.push((bi == BI::Default).then(|| i - 1));
            args.push(a);
            t = self.m.st().instantiate1(b, a);
        }
        let (head, args) = self.app_builder_final("mkAppM", f, args, insts)?;
        Ok(Outcome::Application(Built { head, args, from }))
    }

    fn app_builder_final(&mut self, method: &str, f: Expr, args: Vec<Expr>, insts: Vec<Expr>) -> R<(Expr, Vec<Expr>)> {
        for m in insts {
            let id = self.mvar_id(m);
            let ty = self.m.mdecl(id).ty;
            let ty = self.m.instantiate_mvars(ty);
            match self.m.synth_instance(ty)? {
                Some(v) => self.m.assign(id, v),
                None => return self.throw_failed_to_synthesize(ty),
            }
        }
        let head = self.m.instantiate_mvars(f);
        let args: Vec<Expr> = args.into_iter().map(|a| self.m.instantiate_mvars(a)).collect();
        let r = self.m.st().apps(head, &args);
        let mut lmvars = Vec::new();
        self.collect_level_mvars(r, &mut lmvars, &mut Default::default());
        let assignable = self.m.collect_mvars(r).iter().any(|&m| self.m.is_assignable(m))
            || lmvars.iter().any(|&l| self.m.is_lassignable(l));
        if assignable {
            return self.throw_msg(crate::md![
                format!("AppBuilder for `{method}`, result contains metavariables"), MsgData::indent_expr(r),
            ]);
        }
        Ok((head, args))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Const, Env, Kind, Store};
    use crate::meta::Meta;

    /// `mkAppM` overwrites an instance metavariable that explicit-argument unification already assigned
    /// (`Lean.Meta.mkAppMFinal` calls `mvarId.assign mvarVal` unconditionally after synthesizing).
    #[test]
    fn mk_app_m_overwrites_instance_mvar_assigned_by_arg_unification() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let one = m.st.lv.one();
        let type0 = m.st.sort(one);
        let nat_n = m.n("MyNat");
        m.env.push(Const { name: nat_n, lparams: vec![], ty: type0, kind: Kind::Axiom, unsafe_: false });
        let nat_e = m.st.cnst(nat_n, &[]);

        let cls_n = m.n("MyC");
        let cls_ty = m.st.pi(Name::ANON, BI::Default, type0, type0);
        m.env.push(Const { name: cls_n, lparams: vec![], ty: cls_ty, kind: Kind::Axiom, unsafe_: false });
        m.info.classes.insert(cls_n, crate::info::ClassInfo::default());
        let cls_e = m.st.cnst(cls_n, &[]);
        let cls_nat = m.st.app(cls_e, nat_e);

        let inst1_n = m.n("inst1");
        let inst1_e = m.push_local(inst1_n, cls_nat, None, BI::Inst, false);
        let inst2_n = m.n("inst2");
        m.env.push(Const { name: inst2_n, lparams: vec![], ty: cls_nat, kind: Kind::Axiom, unsafe_: false });
        let inst2_e = m.st.cnst(inst2_n, &[]);

        let box_n = m.n("Box");
        let box_ty = {
            let b0 = m.st.bvar(0);
            let cls_b0 = m.st.app(cls_e, b0);
            let inner = m.st.pi(Name::ANON, BI::Default, cls_b0, type0);
            m.st.pi(Name::ANON, BI::Default, type0, inner)
        };
        m.env.push(Const { name: box_n, lparams: vec![], ty: box_ty, kind: Kind::Axiom, unsafe_: false });
        let box_e = m.st.cnst(box_n, &[]);

        let x_n = m.n("boxOfInst2");
        let x_ty = m.st.apps(box_e, &[nat_e, inst2_e]);
        m.env.push(Const { name: x_n, lparams: vec![], ty: x_ty, kind: Kind::Axiom, unsafe_: false });
        let x_e = m.st.cnst(x_n, &[]);

        let use_n = m.n("useBox");
        // `useBox {α : Type} [i : MyC α] (_ : Box α i) : MyNat`
        let use_ty = {
            let b1 = m.st.bvar(1);
            let b0 = m.st.bvar(0);
            let box_a_i = m.st.apps(box_e, &[b1, b0]);
            let p2 = m.st.pi(Name::ANON, BI::Default, box_a_i, nat_e);
            let cls_a = m.st.app(cls_e, b0);
            let p1 = m.st.pi(Name::ANON, BI::Inst, cls_a, p2);
            m.st.pi(Name::ANON, BI::Implicit, type0, p1)
        };
        m.env.push(Const { name: use_n, lparams: vec![], ty: use_ty, kind: Kind::Axiom, unsafe_: false });

        let mut el = Elab::new(m);
        let app = el.mk_app_m("useBox", &[x_e]).unwrap();
        let (_, args) = el.m.st().app_args(app);
        assert_eq!(args.as_slice(), &[nat_e, inst1_e, x_e]);
    }
}
