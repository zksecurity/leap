//! Lean's `mkInjectiveTheorems` (`Meta/Injective`): for each constructor with fields, `C.inj : C ps a = C ps b → a₁ =
//! b₁ ∧ …` and `C.injEq : (C ps a = C ps b) = (a₁ = b₁ ∧ …)` with its simp entry. The statements are Lean's; the
//! proofs (which no comparison reads) are built directly: `C.inj` by the constructor's `noConfusion`, the converse of
//! `C.injEq` by substituting the fields one equation at a time.
use super::Elab;
use crate::core::Core;
use crate::env::{Const, Block, Kind};
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::{R, err};
use crate::modules::Exported;
use crate::name::Name;

/// A constructor's injectivity statement in the making: the parameters, the first fields, the second ones (the first
/// field itself where the result type mentions it), the fresh second fields, the equated pairs, and for each field
/// whether its equation is heterogeneous.
struct InjShape {
    params: Vec<Expr>,
    args1: Vec<Expr>,
    args2: Vec<Expr>,
    fresh: Vec<Expr>,
    eqs: Vec<Expr>,
    heq: Vec<bool>,
    lhs: Expr,
    rhs: Expr,
}

impl<C: Core> Elab<C> {
    /// `mkInjectiveTheorems` for the inductive type `t`.
    pub(super) fn add_injective_theorems(&mut self, t: Name) -> R<()> {
        if !self.m.opts().gen_injectivity {
            return Ok(());
        }
        let prop_intro = self.m.n("Eq.propIntro");
        if !self.m.opts().gen_injectivity || self.m.find(prop_intro).is_none() {
            return Ok(());
        }
        let Some(k) = self.m.find(t).cloned() else { return err("unknown inductive type") };
        let Kind::Induct { ctors, .. } = &k.kind else { return Ok(()) };
        if k.unsafe_ || self.is_inductive_predicate_name(t)? {
            return Ok(());
        }
        for c in ctors.clone() {
            let Some(Kind::Ctor { nfields, .. }) = self.m.find(c).map(|x| x.kind.clone()) else { continue };
            if nfields == 0 {
                continue;
            }
            let private = self.m.st_ref().names.display(self.m.st_ref().names.root(c)) == "_private";
            let exported = match () {
                _ if !self.module_file => Exported::AsIs,
                _ if private => Exported::Absent,
                _ => Exported::Axiom,
            };
            if let Some((inj, scopes)) = self.mk_injective_theorem(c)? {
                // The scopes the tactics of Lean's proof take (`injection`'s and `subst`'s fresh names), which later
                // hygienic names of the declaration follow.
                for _ in 0..scopes {
                    self.fresh_macro_scope();
                }
                self.add_derived(inj, exported, &[])?;
                let inj_eq = self.mk_injective_eq_theorem(c)?;
                let name = inj_eq.name;
                self.add_derived(inj_eq, exported, &[])?;
                let simp = self.m.n("simp");
                self.add_simp_theorem(simp, name, true, false, 1000, super::instances::AttrKind::Global)?;
            }
        }
        Ok(())
    }

    /// `mkInjectiveTheoremTypeCore?` up to the statement: the locals pushed (the caller restores the context);
    /// `None` when no field is equated.
    fn inj_shape(&mut self, c: Name, use_eq: bool) -> R<Option<InjShape>> {
        let ci = self.m.find(c).cloned().ok_or_else(|| crate::meta::Ex::error("unknown constructor"))?;
        let Kind::Ctor { nparams, .. } = ci.kind else { return err("not a constructor") };
        let ty = self.elim_opt_param(ci.ty);
        let mut params = Vec::new();
        let mut t = ty;
        for _ in 0..nparams {
            let tw = self.m.whnf(t)?;
            let E::Pi(x, bi, d, b) = self.m.st_ref().get(tw) else { return err("constructor type") };
            let v = self.m.push_local(x, d, None, bi, false);
            params.push(v);
            t = self.m.st().instantiate1(b, v);
        }
        let rest = t;
        let (args1, result) = self.m.forall_telescope(rest);
        let mut args2 = Vec::new();
        let mut fresh = Vec::new();
        let mut t = rest;
        for &a1 in &args1 {
            let tw = self.m.whnf(t)?;
            let E::Pi(x, _, d, b) = self.m.st_ref().get(tw) else { return err("unexpected constructor type") };
            if self.occurs_or_in_type(a1, result) {
                args2.push(a1);
                t = self.m.st().instantiate1(b, a1);
            } else {
                let bi = if use_eq { BI::Default } else { BI::Implicit };
                let v = self.m.push_local(x, d, None, bi, false);
                args2.push(v);
                fresh.push(v);
                t = self.m.st().instantiate1(b, v);
            }
        }
        let us: Vec<Level> = ci.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let cc = self.m.st().cnst(c, &us);
        let lhs = self.m.st().apps(cc, &params);
        let lhs = self.m.st().apps(lhs, &args1);
        let rhs = self.m.st().apps(cc, &params);
        let rhs = self.m.st().apps(rhs, &args2);
        // `mkEqs`: the fields that are no proofs and not shared.
        let mut eqs = Vec::new();
        let mut heq = vec![false; args1.len()];
        let heq_name = self.m.n("HEq");
        for (j, (&a1, &a2)) in args1.iter().zip(&args2).enumerate() {
            let at = self.m.infer(a1)?;
            if self.m.is_prop(at)? || a1 == a2 {
                continue;
            }
            let e = self.mk_eq_heq(a1, a2)?;
            heq[j] = self.m.st_ref().is_app_of(e, heq_name, 4);
            eqs.push(e);
        }
        if eqs.is_empty() {
            return Ok(None);
        }
        Ok(Some(InjShape { params, args1, args2, fresh, eqs, heq, lhs, rhs }))
    }

    /// `mkAnd?`: right-nested.
    fn mk_and(&mut self, xs: &[Expr]) -> Expr {
        let (&last, init) = xs.split_last().expect("a nonempty conjunction");
        init.iter().rev().fold(last, |acc, &x| self.mk_const_app("And", &[], &[x, acc]))
    }

    /// `e` with its first `n` binders implicit (`withImplicitBinderInfos`).
    fn all_implicit(&mut self, e: Expr, n: usize) -> Expr {
        if n == 0 {
            return e;
        }
        match self.m.st_ref().get(e) {
            E::Pi(x, _, t, b) => {
                let b = self.all_implicit(b, n - 1);
                self.m.st().pi(x, BI::Implicit, t, b)
            }
            E::Lam(x, _, t, b) => {
                let b = self.all_implicit(b, n - 1);
                self.m.st().lam(x, BI::Implicit, t, b)
            }
            _ => e,
        }
    }

    /// `C.inj`, and the macro scopes Lean's proof of it and of `C.injEq` take after its statement's: one for each
    /// equated field, one more when a field's type depends on an earlier field, and one for each further equated field
    /// a later field's type depends on.
    fn mk_injective_theorem(&mut self, c: Name) -> R<Option<(Const, usize)>> {
        let saved = self.m.lctx();
        let r = (|| {
            let Some(s) = self.inj_shape(c, false)? else { return Ok(None) };
            let eq = self.mk_eq(s.lhs, s.rhs)?;
            let conj = self.mk_and(&s.eqs);
            // `mkArrow`, its binder named by `mkFreshUserName`: the statement's scope, the first.
            let xn = self.fresh_size_of_name("x");
            // One more when a field's type depends on an earlier field, and one for each further equated field a
            // later field's type depends on: `introSubstEq` reverts more than that field and falls back to `intro1`
            // and `substEq`.
            let types = s.args1.iter().map(|&a| self.m.infer(a)).collect::<R<Vec<_>>>()?;
            let mut dependent = false;
            let mut depended = 0usize;
            for (i, (&a1, &a2)) in s.args1.iter().zip(&s.args2).enumerate() {
                if !types[i + 1..].iter().any(|&t| self.occurs_or_in_type(a1, t)) {
                    continue;
                }
                dependent = true;
                if a1 != a2 && !self.m.is_prop(types[i])? {
                    depended += 1;
                }
            }
            let scopes = s.eqs.len() + usize::from(dependent) + depended.saturating_sub(1);
            let hn = self.m.n("h");
            let h = self.m.push_local(hn, eq, None, BI::Default, false);
            let proof = self.inj_proof(c, &s, conj, h)?;
            let mut bs = s.params.clone();
            bs.extend(&s.args1);
            let nimp = bs.len();
            bs.extend(&s.fresh);
            let conj_l = self.m.st().lift_loose(conj, 0, 1);
            let body = self.m.st().pi(xn, BI::Default, eq, conj_l);
            let ty = self.m.mk_forall(&bs, body)?;
            let ty = self.all_implicit(ty, nimp);
            bs.push(h);
            let value = self.m.mk_lambda(&bs, proof)?;
            let value = self.all_implicit(value, nimp);
            let lparams = self.m.find(c).unwrap().lparams.clone();
            let name = self.m.st().names.str_scoped(c, "inj");
            Ok(Some((Const { name, lparams, ty, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false }, scopes)))
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `C.noConfusion params conj args1 args2 … h (fun field equations => conj)`.
    fn inj_proof(&mut self, c: Name, s: &InjShape, conj: Expr, h: Expr) -> R<Expr> {
        let nc = self.m.st().names.str(c, "noConfusion");
        let Some(k) = self.m.find(nc).cloned() else { return err("injectivity: the constructor has no noConfusion") };
        let mut us = vec![crate::level::LevelStore::ZERO];
        let lps = self.m.find(c).unwrap().lparams.clone();
        us.extend(lps.iter().map(|&p| self.m.st().lv.param(p)));
        let mut e = self.m.st().cnst(nc, &us);
        let mut t = self.m.st().instantiate_lparams(k.ty, &k.lparams, &us);
        let mut fixed: Vec<Expr> = s.params.clone();
        fixed.push(conj);
        fixed.extend(&s.args1);
        fixed.extend(&s.args2);
        for a in fixed {
            let tw = self.m.whnf(t)?;
            let E::Pi(_, _, _, b) = self.m.st_ref().get(tw) else { return err("injectivity: noConfusion's type") };
            e = self.m.st().app(e, a);
            t = self.m.st().instantiate1(b, a);
        }
        // The equations: the constructor one is `h`, the others (indices, equal here) by reflexivity.
        loop {
            let tw = self.m.whnf(t)?;
            let E::Pi(_, _, d, b) = self.m.st_ref().get(tw) else { return err("injectivity: noConfusion's type") };
            if !self.m.st_ref().has_loose_bvar(b, 0) && !self.is_eq_like(d) {
                break;
            }
            let ht = self.m.infer(h)?;
            let a = if self.m.is_def_eq(d, ht)? {
                h
            } else if let Some(hh) = self.heq_of_eq_if(d, h, ht)? {
                hh
            } else {
                self.refl_of(d)?
            };
            e = self.m.st().app(e, a);
            t = self.m.st().instantiate1(b, a);
        }
        let tw = self.m.whnf(t)?;
        let E::Pi(_, _, kty, _) = self.m.st_ref().get(tw) else { return err("injectivity: noConfusion's continuation") };
        // `k`: from the field equations to the conjunction.
        let saved = self.m.lctx();
        let r = (|| {
            let (hs, _) = self.m.forall_telescope(kty);
            let mut parts = Vec::new();
            for &goal in &s.eqs {
                parts.push(self.prove_from_heqs(goal, &hs)?);
            }
            let pf = self.mk_and_intro(&s.eqs, &parts);
            self.m.mk_lambda(&hs, pf)
        })();
        self.m.set_lctx(saved);
        let kv = r?;
        Ok(self.m.st().app(e, kv))
    }

    fn is_eq_like(&mut self, t: Expr) -> bool {
        let (eq, heq) = (self.m.n("Eq"), self.m.n("HEq"));
        let st = self.m.st_ref();
        st.is_app_of(t, eq, 3) || st.is_app_of(t, heq, 4)
    }

    /// `heq_of_eq h` when `d` is the heterogeneous form of `h`'s equation `ht` (an indexed family's constructor
    /// equation).
    fn heq_of_eq_if(&mut self, d: Expr, h: Expr, ht: Expr) -> R<Option<Expr>> {
        let (eq, heq) = (self.m.n("Eq"), self.m.n("HEq"));
        let ht = self.m.whnf(ht)?;
        let (f, args) = self.m.st().app_args(ht);
        if self.m.st_ref().const_name(f) != Some(eq) || args.len() != 3 {
            return Ok(None);
        }
        let dw = self.m.whnf(d)?;
        let (g, _) = self.m.st().app_args(dw);
        if self.m.st_ref().const_name(g) != Some(heq) {
            return Ok(None);
        }
        let E::Const(_, us) = self.m.st_ref().get(f) else { return Ok(None) };
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        let p = self.mk_const_app("heq_of_eq", &us, &[args[0], args[1], args[2], h]);
        let pt = self.m.infer(p)?;
        Ok(if self.m.is_def_eq(d, pt)? { Some(p) } else { None })
    }

    /// `Eq.refl a` or `HEq.refl a` for the statement `t` whose sides are equal.
    fn refl_of(&mut self, t: Expr) -> R<Expr> {
        let (f, args) = self.m.st_ref().app_args(t);
        let E::Const(n, us) = self.m.st_ref().get(f) else { return err("injectivity: an equation expected") };
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        if args.len() == 3 {
            let r = self.m.n("Eq.refl");
            let _ = n;
            let rc = self.m.st().cnst(r, &us);
            return Ok(self.m.st().apps(rc, &[args[0], args[1]]));
        }
        let r = self.m.n("HEq.refl");
        let rc = self.m.st().cnst(r, &us);
        Ok(self.m.st().apps(rc, &[args[0], args[1]]))
    }

    /// A proof of the equation `goal` (`a = b` or `a ≍ b`) from the hypotheses `hs` relating the same sides.
    fn prove_from_heqs(&mut self, goal: Expr, hs: &[Expr]) -> R<Expr> {
        let (eq, heq) = (self.m.n("Eq"), self.m.n("HEq"));
        let (_, gargs) = self.m.st_ref().app_args(goal);
        let goal_eq = self.m.st_ref().is_app_of(goal, eq, 3);
        let (ga, gb) = if goal_eq { (gargs[1], gargs[2]) } else { (gargs[1], gargs[3]) };
        for &h in hs {
            let ht = self.m.infer(h)?;
            let ht = self.m.instantiate_mvars(ht);
            let (_, hargs) = self.m.st_ref().app_args(ht);
            let h_eq = self.m.st_ref().is_app_of(ht, eq, 3);
            let h_heq = self.m.st_ref().is_app_of(ht, heq, 4);
            let sides = if h_eq { Some((hargs[1], hargs[2])) } else if h_heq { Some((hargs[1], hargs[3])) } else { None };
            if sides != Some((ga, gb)) {
                continue;
            }
            return Ok(match (goal_eq, h_eq) {
                (true, true) | (false, false) => h,
                (true, false) => {
                    let u = self.m.get_level(hargs[0])?;
                    self.mk_const_app("eq_of_heq", &[u], &[hargs[0], ga, gb, h])
                }
                (false, true) => {
                    let u = self.m.get_level(hargs[0])?;
                    self.mk_const_app("heq_of_eq", &[u], &[hargs[0], ga, gb, h])
                }
            });
        }
        err("injectivity: no equation for a field")
    }

    /// `And.intro` of the proofs `ps` of the right-nested conjunction of `ts`.
    fn mk_and_intro(&mut self, ts: &[Expr], ps: &[Expr]) -> Expr {
        if ts.len() == 1 {
            return ps[0];
        }
        let rest_t = self.mk_and(&ts[1..]);
        let rest_p = self.mk_and_intro(&ts[1..], &ps[1..]);
        self.mk_const_app("And.intro", &[], &[ts[0], rest_t, ps[0], rest_p])
    }

    /// `C.injEq`, by `Eq.propIntro` of `C.inj` and the converse.
    fn mk_injective_eq_theorem(&mut self, c: Name) -> R<Const> {
        let saved = self.m.lctx();
        let r = (|| {
            let s = self.inj_shape(c, true)?.ok_or_else(|| crate::meta::Ex::error("injectivity: no equated field"))?;
            let eq = self.mk_eq(s.lhs, s.rhs)?;
            let conj = self.mk_and(&s.eqs);
            let target = self.mk_eq(eq, conj)?;
            let mut bs = s.params.clone();
            bs.extend(&s.args1);
            bs.extend(&s.fresh);
            let ty = self.m.mk_forall(&bs, target)?;
            let lparams = self.m.find(c).unwrap().lparams.clone();
            let us: Vec<Level> = lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let inj_name = self.m.st().names.str_scoped(c, "inj");
            let inj = self.m.st().cnst(inj_name, &us);
            let inj = self.m.st().apps(inj, &bs);
            let conv = self.inj_converse(&s, conj)?;
            let pi = self.mk_const_app("Eq.propIntro", &[], &[eq, conj, inj, conv]);
            let value = self.m.mk_lambda(&bs, pi)?;
            let name = self.m.st().names.str_scoped(c, "injEq");
            Ok(Const { name, lparams, ty, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false })
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `conj → C ps args1 = C ps args2`: `R₁ args2' hc`, where `Rᵢ : ∀ bᵢ … bₙ, conjᵢ → C ps a₁…aᵢ₋₁ a… = C ps a₁…aᵢ₋₁ bᵢ…`
    /// substitutes the equated fields from the first on (`Eq.ndrec`), a proof field by proof irrelevance, and a shared
    /// field is no binder.
    fn inj_converse(&mut self, s: &InjShape, conj: Expr) -> R<Expr> {
        let cn = self.m.n("h");
        let hc = self.m.push_local(cn, conj, None, BI::Default, false);
        let n = s.args1.len();
        let r1 = self.inj_r(s, 0, &s.args1.clone())?;
        // `R₁` applied to the fresh second fields and the conjunction.
        let mut e = r1;
        for i in 0..n {
            if s.args1[i] != s.args2[i] {
                e = self.m.st().app(e, s.args2[i]);
            }
        }
        e = self.m.st().app(e, hc);
        self.m.mk_lambda(&[hc], e)
    }

    /// The statement of `Rᵢ` (see `inj_converse`) with the first `i` fields `pre`: its binders (pushed; the caller
    /// restores the context), the fields, the equations and `C ps args1 = C ps fields`.
    fn inj_r_stmt(&mut self, s: &InjShape, i: usize, pre: &[Expr]) -> R<(Vec<Expr>, Vec<Expr>, Vec<Expr>, Expr)> {
        let mut bs = Vec::new();
        let mut cur: Vec<Expr> = pre[..i].to_vec();
        for j in i..s.args1.len() {
            if s.args1[j] == s.args2[j] {
                cur.push(s.args1[j]);
                continue;
            }
            let t = self.field_type(s, j, &cur)?;
            let x = self.m.fdecl(self.m.fvar_id(s.args2[j])).name;
            let b = self.m.push_local(x, t, None, BI::Default, false);
            bs.push(b);
            cur.push(b);
        }
        let mut eqs = Vec::new();
        for j in i..s.args1.len() {
            let at = self.m.infer(s.args1[j])?;
            if self.m.is_prop(at)? || s.args1[j] == s.args2[j] {
                continue;
            }
            let u = self.m.get_level(at)?;
            eqs.push(if s.heq[j] {
                let bt = self.m.infer(cur[j])?;
                self.mk_const_app("HEq", &[u], &[at, s.args1[j], bt, cur[j]])
            } else {
                self.mk_const_app("Eq", &[u], &[at, s.args1[j], cur[j]])
            });
        }
        let lhs = self.inj_ctor_app(s, &s.args1);
        let rhs = self.inj_ctor_app(s, &cur);
        let goal = self.mk_eq(lhs, rhs)?;
        Ok((bs, cur, eqs, goal))
    }

    /// The type of `Rᵢ` with the first `i` fields `pre`.
    fn inj_r_type(&mut self, s: &InjShape, i: usize, pre: &[Expr]) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let (bs, _, eqs, goal) = self.inj_r_stmt(s, i, pre)?;
            let body = if eqs.is_empty() {
                goal
            } else {
                let conj = self.mk_and(&eqs);
                let h = self.m.n("h");
                let goal = self.m.st().lift_loose(goal, 0, 1);
                self.m.st().pi(h, BI::Default, conj, goal)
            };
            self.m.mk_forall(&bs, body)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `Rᵢ` (see `inj_converse`) with the first `i` fields `pre` (the first fields up to proofs).
    fn inj_r(&mut self, s: &InjShape, i: usize, pre: &[Expr]) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let n = s.args1.len();
            let (bs, cur, eqs, _) = self.inj_r_stmt(s, i, pre)?;
            let lhs = self.inj_ctor_app(s, &s.args1);
            if eqs.is_empty() {
                // Every remaining field shared or a proof: the sides agree by proof irrelevance.
                let ty = self.m.infer(lhs)?;
                let u = self.m.get_level(ty)?;
                let refl = self.mk_const_app("Eq.refl", &[u], &[ty, lhs]);
                return self.m.mk_lambda(&bs, refl);
            }
            let conj = self.mk_and(&eqs);
            let hn = self.m.n("h");
            let hc = self.m.push_local(hn, conj, None, BI::Default, false);
            // The first equated field from `i` on; the fields before it from `i` on are shared or proofs, for which
            // the first fields stand.
            let mut j = i;
            while j < n && (s.args1[j] == s.args2[j] || self.m.is_proof(s.args1[j])?) {
                j += 1;
            }
            assert!(j < n, "an equated field");
            let mut pre2: Vec<Expr> = cur[..i].to_vec();
            pre2.extend(&s.args1[i..=j]);
            let rest = self.inj_r(s, j + 1, &pre2)?;
            let and = self.m.n("And");
            let first = if eqs.len() == 1 { hc } else { self.m.st().proj(and, 0, hc) };
            let first = self.to_eq(first)?;
            // `Eq.ndrec (motive := fun x => Rⱼ₊₁'s type at x) rest first`, then the later binders and the rest of the
            // conjunction.
            let x_ty = self.m.infer(s.args1[j])?;
            let u = self.m.get_level(x_ty)?;
            let saved2 = self.m.lctx();
            let motive = (|| {
                let xn = self.m.n("x");
                let xv = self.m.push_local(xn, x_ty, None, BI::Default, false);
                let mut at_x = pre2[..j].to_vec();
                at_x.push(xv);
                let body = self.inj_r_type(s, j + 1, &at_x)?;
                self.m.mk_lambda(&[xv], body)
            })();
            self.m.set_lctx(saved2);
            let motive = motive?;
            let bj = cur[j];
            let mut e = self.mk_const_app("Eq.ndrec", &[crate::level::LevelStore::ZERO, u], &[x_ty, s.args1[j], motive, rest, bj, first]);
            for &b in &bs[bs.iter().position(|&b| b == bj).unwrap() + 1..] {
                e = self.m.st().app(e, b);
            }
            if eqs.len() > 1 {
                let snd = self.m.st().proj(and, 1, hc);
                e = self.m.st().app(e, snd);
            }
            let mut all = bs.clone();
            all.push(hc);
            self.m.mk_lambda(&all, e)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// The type of field `j` with the earlier fields `cur`.
    fn field_type(&mut self, s: &InjShape, j: usize, cur: &[Expr]) -> R<Expr> {
        let t = self.m.fdecl(self.m.fvar_id(s.args1[j])).ty;
        let ids: Vec<u32> = s.args1[..j].iter().map(|&a| self.m.fvar_id(a)).collect();
        let t = self.m.st().abstract_fvars(t, &ids);
        Ok(self.m.st().instantiate_rev(t, &cur[..j]))
    }

    fn inj_ctor_app(&mut self, s: &InjShape, fields: &[Expr]) -> Expr {
        let (f, _) = self.m.st_ref().app_args(s.lhs);
        let e = self.m.st().apps(f, &s.params);
        self.m.st().apps(e, fields)
    }

    /// An `Eq` proof from an `Eq` or a homogeneous `HEq` one.
    fn to_eq(&mut self, h: Expr) -> R<Expr> {
        let t = self.m.infer(h)?;
        let heq = self.m.n("HEq");
        if !self.m.st_ref().is_app_of(t, heq, 4) {
            return Ok(h);
        }
        let (_, a) = self.m.st_ref().app_args(t);
        let u = self.m.get_level(a[0])?;
        Ok(self.mk_const_app("eq_of_heq", &[u], &[a[0], a[1], a[3], h]))
    }
}
