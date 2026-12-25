//! Lean's `Meta.letToHave`: the nondependent `let`s of an expression made `have`s.
//!
//! A `let x : t := v; b` is nondependent when `fun x : t => b` is type correct. The body is type checked with the
//! `let` variable in the local context and zeta-delta tracking on: the `let`s whose variables were never unfolded
//! become `have`s. Checking only runs under a dependent `let` (outside of one, nothing can depend on it), and results
//! are cached per expression.
use super::msg_data::MsgData;
use super::trace::Class;
use super::{Ex, Meta, R, Transparency, err};
use crate::core::Core;
use crate::expr::{BI, E, Expr, ProjIndex};
use crate::name::Name;
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Clone, Copy)]
struct Res {
    expr: Expr,
    ty: Option<Expr>,
}

struct St {
    /// The number of `let`s made `have`s.
    count: usize,
    results: FxHashMap<Expr, Res>,
    /// The dependent `let` variables being checked under (Lean's `Context.letFVars`): checking is needed when any.
    let_fvars: Vec<u32>,
}

impl St {
    fn check(&self) -> bool {
        !self.let_fvars.is_empty()
    }
}

/// An enclosing binder traversed while `!st.check()`, kept uninstantiated until a dependent `let` is reached.
struct DeferredBinder {
    name: Name,
    bi: BI,
    ty: Expr,
    val: Option<Expr>,
    nondep: bool,
    saved_lctx: Option<super::Ctx>,
}

/// Stack of deferred binders during unchecked traversal.
///
/// Outside any dependent `let`, entering `Lam`/`Pi`/`have` pushes onto `binders` without instantiating the body.
/// Only when a dependent `let` referring to these binders is reached are the pending prefix entries materialized
/// into `Meta`'s local context once, and restored as those binders are popped.
#[derive(Default)]
struct DeferredScope {
    binders: Vec<DeferredBinder>,
    fvars: Vec<Expr>,
    ids: Vec<u32>,
    next_id: u64,
    open_results: FxHashMap<(u64, Expr), Expr>,
}

impl DeferredScope {
    fn push(&mut self, name: Name, bi: BI, ty: Expr, val: Option<Expr>, nondep: bool) -> u64 {
        self.binders.push(DeferredBinder { name, bi, ty, val, nondep, saved_lctx: None });
        self.next_id += 1;
        self.next_id
    }

    fn pop(&mut self, meta: &mut Meta) {
        let b = self.binders.pop().expect("balanced deferred binder");
        if let Some(saved) = b.saved_lctx {
            meta.set_lctx(saved);
            self.fvars.pop();
            self.ids.pop();
        }
    }

    fn materialize(&mut self, meta: &mut Meta) {
        for i in self.fvars.len()..self.binders.len() {
            let saved = meta.lctx();
            let b = &mut self.binders[i];
            let ty = meta.st().instantiate_rev(b.ty, &self.fvars);
            let val = b.val.map(|v| meta.st().instantiate_rev(v, &self.fvars));
            let x = meta.push_local(b.name, ty, val, b.bi, b.nondep);
            b.saved_lctx = Some(saved);
            self.ids.push(meta.fvar_id(x));
            self.fvars.push(x);
        }
    }
}

impl Meta {
    /// Lean's `letToHave`: `e` with its nondependent `let`s made `have`s.
    pub fn let_to_have(&mut self, e: Expr) -> R<Expr> {
        let e = self.instantiate_mvars(e);
        let (e, _) = self.trace_action(Class::LetToHave, |me| {
            if !me.has_dep_let(e) {
                return Ok((e, None));
            }
            let can_cache_top = !me.st.ex.has_fvar(e)
                && !me.st.ex.has_any_mvar(e)
                && me.zeta_delta_set.is_empty()
                && me.can_unfold_custom.is_none()
                && !me.opts.diagnostics
                && !me.cfg.no_proof_irrel
                && !me.opts.trace_meta.enabled(Class::LetToHave)
                && !me.opts.trace_meta.enabled(Class::LetToHaveDebug);
            if can_cache_top {
                me.sync_reducibility();
                if let Some(&cached) = me.closed_let_to_have.get(&e) {
                    return Ok((cached, Some(0)));
                }
            }
            let tracking = me.enter_zeta_tracking();
            let mut st = St { count: 0, results: FxHashMap::default(), let_fvars: Vec::new() };
            let r = me.with_transparency(Transparency::All, |me| me.with_infer_type_config(|me| me.lth_visit(e, &mut st)));
            let unfolded = me.exit_zeta_tracking(tracking);
            // `withTrackingZetaDelta` leaves the unfolded variables in an enclosing tracking's set.
            for x in unfolded {
                me.note_zeta(x);
            }
            let r = r?;
            if can_cache_top {
                me.closed_let_to_have.insert(e, r.expr);
                me.closed_let_to_have.insert(r.expr, r.expr);
            }
            if st.count == 0 {
                me.trace_leaf(Class::LetToHave, |_| "result: (no change)".into());
            } else {
                me.trace_leaf(Class::LetToHave, |_| crate::md!["result:", MsgData::Indent(r.expr)]);
            }
            Ok((r.expr, Some(st.count)))
        }, |_, r| {
            let msg = match r {
                Ok((_, None)) => MsgData::from("no `let` expressions"),
                Ok((_, Some(n))) => MsgData::from(format!("transformed {n} `let` expressions into `have` expressions")),
                Err(_) => MsgData::from("letToHave failed"),
            };
            (msg, true)
        })?;
        Ok(e)
    }

    /// `hasDepLet`: a `let` that is not a `have` occurs.
    fn has_dep_let(&self, e: Expr) -> bool {
        let st = self.st_ref();
        if st.ex.flags(e) & crate::expr::F_LET == 0 {
            return false;
        }
        let mut stack = vec![e];
        let mut seen = FxHashSet::default();
        while let Some(x) = stack.pop() {
            if !seen.insert(x) {
                continue;
            }
            match st.get(x) {
                E::Let(_, _, _, _, false) => return true,
                E::Let(_, t, v, b, true) => stack.extend([t, v, b]),
                E::App(f, a) => stack.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Proj(_, _, y) | E::MData(_, y) => stack.push(y),
                _ => {}
            }
        }
        false
    }

    /// `approxDepth ≤ d`, Lean's depth saturating at 255.
    fn depth_at_most(&self, e: Expr, d: u32) -> bool {
        let st = self.st_ref();
        match st.get(e) {
            E::App(f, a) => d > 0 && self.depth_at_most(f, d - 1) && self.depth_at_most(a, d - 1),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => d > 0 && self.depth_at_most(t, d - 1) && self.depth_at_most(b, d - 1),
            E::Let(_, t, v, b, _) => d > 0 && self.depth_at_most(t, d - 1) && self.depth_at_most(v, d - 1) && self.depth_at_most(b, d - 1),
            E::Proj(_, _, y) | E::MData(_, y) => d > 0 && self.depth_at_most(y, d - 1),
            _ => true,
        }
    }

    /// `canSkip`: a closed, metavariable-free, shallow expression without dependent `let`s needs no visit.
    fn lth_can_skip(&self, e: Expr, max_depth: u32) -> bool {
        let st = self.st_ref();
        !st.has_fvar(e) && !st.has_mvar(e) && self.depth_at_most(e, max_depth) && !self.has_dep_let(e)
    }

    /// `Result.type`: the type of `r`, computed and cached when unknown.
    fn lth_type(&mut self, r: Res, st: &mut St) -> R<Expr> {
        if let Some(t) = r.ty {
            return Ok(t);
        }
        let t = self.infer(r.expr)?;
        st.results.insert(r.expr, Res { expr: r.expr, ty: Some(t) });
        Ok(t)
    }

    /// `checkCache`.
    fn lth_cached(&mut self, e: Expr, st: &mut St, f: impl FnOnce(&mut Self, &mut St) -> R<Res>) -> R<Res> {
        if let Some(&r) = st.results.get(&e) {
            return Ok(r);
        }
        let can_global = !st.check()
            && !self.st.ex.has_fvar(e)
            && !self.st.ex.has_any_mvar(e)
            && self.zeta_delta_set.is_empty()
            && self.can_unfold_custom.is_none()
            && !self.opts.diagnostics
            && !self.cfg.no_proof_irrel
            && !self.opts.trace_meta.enabled(Class::LetToHave)
            && !self.opts.trace_meta.enabled(Class::LetToHaveDebug);
        if can_global {
            self.sync_reducibility();
            if let Some(&cached) = self.closed_let_to_have.get(&e) {
                let r = Res { expr: cached, ty: None };
                st.results.insert(e, r);
                return Ok(r);
            }
        }
        let r = if self.lth_can_skip(e, 2) { Res { expr: e, ty: None } } else { f(self, st)? };
        if can_global && (self.st.ex.flags(e) & crate::expr::F_LET != 0) {
            self.closed_let_to_have.insert(e, r.expr);
            self.closed_let_to_have.insert(r.expr, r.expr);
        }
        st.results.insert(e, r);
        Ok(r)
    }

    /// `visitDepExpr`: the `let` variables `e` reaches, through types too, marked unfolded.
    fn lth_visit_dep_expr(&mut self, e: Expr) {
        let mut visited = FxHashSet::default();
        let mut worklist = vec![e];
        while let Some(e) = worklist.pop() {
            let e = self.instantiate_mvars(e);
            for x in self.lth_fvars(e) {
                if visited.insert(x) {
                    let d = self.fdecl(x);
                    let (is_let, ty) = (d.val.is_some(), d.ty);
                    if is_let {
                        self.note_zeta(x);
                    }
                    worklist.push(ty);
                }
            }
        }
    }

    fn lth_fvars(&self, e: Expr) -> Vec<u32> {
        let st = self.st_ref();
        let mut out = Vec::new();
        let mut stack = vec![e];
        let mut seen = FxHashSet::default();
        while let Some(x) = stack.pop() {
            if !st.has_fvar(x) || !seen.insert(x) {
                continue;
            }
            match st.get(x) {
                E::FVar(i) => out.push(i),
                E::App(f, a) => stack.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, y) | E::MData(_, y) => stack.push(y),
                _ => {}
            }
        }
        out
    }

    /// `checkMVar`: a delayed assignment's arguments for `let` variables of its pending context are dependencies.
    fn lth_check_mvar(&mut self, m: u32, args: &[Expr], st: &St) {
        let Some(d) = self.delayed(m).cloned() else { return };
        if d.fvars.len() > args.len() {
            // An invalid delayed assignment: no `let` in scope becomes a `have`.
            for &x in &st.let_fvars {
                self.note_zeta(x);
            }
            return;
        }
        for (&x, &a) in d.fvars.iter().zip(args) {
            if self.fdecl(x).val.is_some() {
                self.lth_visit_dep_expr(a);
            }
        }
    }

    /// `ensureType`: when checking, `r`'s type a sort.
    fn lth_ensure_type(&mut self, r: Res, st: &mut St) -> R<Res> {
        if !st.check() {
            return Ok(r);
        }
        let ty = self.lth_type(r, st)?;
        if matches!(self.st_ref().get(ty), E::Sort(_)) {
            return Ok(Res { expr: r.expr, ty: Some(ty) });
        }
        let w = self.whnf(ty)?;
        if !matches!(self.st_ref().get(w), E::Sort(_)) {
            let parts = vec!["type expected".into(), MsgData::Indent(r.expr)];
            return Err(Ex::error(self.message_from_parts(parts)));
        }
        let r = Res { expr: r.expr, ty: Some(w) };
        st.results.insert(r.expr, r);
        Ok(r)
    }

    fn lth_visit(&mut self, e: Expr, st: &mut St) -> R<Res> {
        let check = st.check();
        if !check && !self.opts.trace_meta.enabled(Class::LetToHaveDebug) {
            return self.lth_visit_unchecked_root(e, st);
        }
        self.trace_action(Class::LetToHaveDebug, |me| me.lth_visit_core(e, st), |_, _| {
            (crate::md![format!("visit (check := {check})"), MsgData::Indent(e)], true)
        })
    }

    /// Unchecked traversal (`!st.check()`) with deferred binders: avoids `instantiate_rev`/`abstract_fvars` at each
    /// enclosing `Lam`/`Pi`/`have` until a dependent `let` is actually reached.
    fn lth_visit_unchecked_root(&mut self, e: Expr, st: &mut St) -> R<Res> {
        let saved = self.lctx();
        let mut ds = DeferredScope::default();
        let r = self.lth_visit_unchecked(e, &mut ds, 0, st);
        self.set_lctx(saved);
        Ok(Res { expr: r?, ty: None })
    }

    fn lth_visit_unchecked(&mut self, e: Expr, ds: &mut DeferredScope, scope_id: u64, st: &mut St) -> R<Expr> {
        let lbr = self.st_ref().ex.lbr(e);
        if self.st_ref().ex.flags(e) & crate::expr::F_LET == 0 && (lbr as usize) <= ds.binders.len() {
            return Ok(e);
        }
        let closed_wrt_ds = lbr == 0;
        let can_global = closed_wrt_ds
            && !self.st.ex.has_fvar(e)
            && !self.st.ex.has_any_mvar(e)
            && self.zeta_delta_set.is_empty()
            && self.can_unfold_custom.is_none()
            && !self.opts.diagnostics
            && !self.cfg.no_proof_irrel
            && !self.opts.trace_meta.enabled(Class::LetToHave)
            && !self.opts.trace_meta.enabled(Class::LetToHaveDebug);
        if closed_wrt_ds {
            if let Some(&r) = st.results.get(&e) {
                return Ok(r.expr);
            }
            if can_global {
                self.sync_reducibility();
                if let Some(&cached) = self.closed_let_to_have.get(&e) {
                    st.results.insert(e, Res { expr: cached, ty: None });
                    return Ok(cached);
                }
            }
        } else if let Some(&cached) = ds.open_results.get(&(scope_id, e)) {
            return Ok(cached);
        }
        let out = match self.st_ref().get(e) {
            E::BVar(i) => {
                if (i as usize) < ds.binders.len() {
                    e
                } else {
                    return err("unexpected bound variable");
                }
            }
            E::FVar(_) | E::MVar(_) | E::Sort(_) | E::Const(..) | E::Nat(_) | E::BigNat(_) | E::Str(_) | E::ByteArray(_) => e,
            E::App(f, a) => {
                let f2 = self.lth_visit_unchecked(f, ds, scope_id, st)?;
                let a2 = self.lth_visit_unchecked(a, ds, scope_id, st)?;
                if f2 == f && a2 == a { e } else { self.st().app(f2, a2) }
            }
            E::MData(kv, x) => {
                let x2 = self.lth_visit_unchecked(x, ds, scope_id, st)?;
                if x2 == x { e } else { self.st().mdata(kv, x2) }
            }
            E::Proj(s, i, x) => {
                let x2 = self.lth_visit_unchecked(x, ds, scope_id, st)?;
                if x2 == x { e } else { self.st().mk(E::Proj(s, i, x2)) }
            }
            E::Pi(n, bi, t, b) => {
                let t2 = self.lth_visit_unchecked(t, ds, scope_id, st)?;
                let child_scope = ds.push(n, bi, t2, None, false);
                let b2 = self.lth_visit_unchecked(b, ds, child_scope, st);
                ds.pop(self);
                let b2 = b2?;
                if t2 == t && b2 == b { e } else { self.st().pi(n, bi, t2, b2) }
            }
            E::Lam(n, bi, t, b) => {
                let t2 = self.lth_visit_unchecked(t, ds, scope_id, st)?;
                let child_scope = ds.push(n, bi, t2, None, false);
                let b2 = self.lth_visit_unchecked(b, ds, child_scope, st);
                ds.pop(self);
                let b2 = b2?;
                if t2 == t && b2 == b { e } else { self.st().lam(n, bi, t2, b2) }
            }
            E::Let(n, t, v, b, true) => {
                let t2 = self.lth_visit_unchecked(t, ds, scope_id, st)?;
                let v2 = self.lth_visit_unchecked(v, ds, scope_id, st)?;
                let child_scope = ds.push(n, BI::Default, t2, Some(v2), true);
                let b2 = self.lth_visit_unchecked(b, ds, child_scope, st);
                ds.pop(self);
                let b2 = b2?;
                if t2 == t && v2 == v && b2 == b { e } else { self.st().mk(E::Let(n, t2, v2, b2, true)) }
            }
            E::Let(_, _, _, _, false) => {
                if closed_wrt_ds {
                    self.lth_visit_lambda_let(e, st)?.expr
                } else {
                    ds.materialize(self);
                    let inst_e = self.st().instantiate_rev(e, &ds.fvars);
                    let res = self.lth_cached(inst_e, st, |me, st| me.lth_visit_lambda_let(inst_e, st))?;
                    self.st().abstract_fvars(res.expr, &ds.ids)
                }
            }
        };
        if closed_wrt_ds {
            if can_global && (self.st.ex.flags(e) & crate::expr::F_LET != 0) {
                self.closed_let_to_have.insert(e, out);
                self.closed_let_to_have.insert(out, out);
            }
            st.results.insert(e, Res { expr: out, ty: None });
        } else {
            ds.open_results.insert((scope_id, e), out);
        }
        Ok(out)
    }

    fn lth_visit_core(&mut self, e: Expr, st: &mut St) -> R<Res> {
        match self.st_ref().get(e) {
            E::BVar(_) => err("unexpected bound variable"),
            E::FVar(x) => Ok(Res { expr: e, ty: Some(self.fdecl(x).ty) }),
            E::MVar(m) => {
                if st.check() {
                    self.lth_check_mvar(m, &[], st);
                }
                Ok(Res { expr: e, ty: Some(self.mdecl(m).ty) })
            }
            E::Sort(u) => {
                let u1 = self.st().lv.succ(u);
                Ok(Res { expr: e, ty: Some(self.st().sort(u1)) })
            }
            E::Const(n, us) => {
                if !st.check() {
                    return Ok(Res { expr: e, ty: None });
                }
                let ty = self.instantiate_type(n, us).ok_or_else(|| self.invalid_constant(e, n))?;
                Ok(Res { expr: e, ty: Some(ty) })
            }
            E::App(..) => self.lth_cached(e, st, |me, st| me.lth_visit_app_args(e, st)),
            E::Pi(..) => self.lth_cached(e, st, |me, st| me.lth_visit_forall(e, st)),
            E::Lam(..) | E::Let(..) => self.lth_cached(e, st, |me, st| me.lth_visit_lambda_let(e, st)),
            E::Nat(_) | E::BigNat(_) | E::Str(_) | E::ByteArray(_) => Ok(Res { expr: e, ty: Some(self.infer(e)?) }),
            E::MData(kv, x) => {
                let r = self.lth_visit(x, st)?;
                let expr = if r.expr == x { e } else { self.st().mdata(kv, r.expr) };
                Ok(Res { expr, ty: r.ty })
            }
            E::Proj(s, i, x) => self.lth_cached(e, st, |me, st| {
                let r = me.lth_visit(x, st)?;
                me.lth_visit_proj(e, s, i, r, st)
            }),
        }
    }

    /// `visitApp`: the application of `f` to `a`, its type checked when checking.
    fn lth_app(&mut self, e: Expr, f: Res, a: Res, st: &mut St) -> R<Res> {
        let expr = match self.st_ref().get(e) {
            E::App(f0, a0) if f0 == f.expr && a0 == a.expr => e,
            _ => self.st().app(f.expr, a.expr),
        };
        if !st.check() {
            return Ok(Res { expr, ty: None });
        }
        let mut ft = self.lth_type(f, st)?;
        if !matches!(self.st_ref().get(ft), E::Pi(..)) {
            ft = self.whnf(ft)?;
        }
        let E::Pi(_, _, d, b) = self.st_ref().get(ft) else {
            return err("function expected");
        };
        let at = self.lth_type(a, st)?;
        if !self.is_def_eq(d, at)? {
            return err("application type mismatch");
        }
        Ok(Res { expr, ty: Some(self.st().instantiate1(b, a.expr)) })
    }

    /// `visitAppArgs`: when checking, every prefix of the application is cached.
    fn lth_visit_app_args(&mut self, e: Expr, st: &mut St) -> R<Res> {
        if st.check() {
            let (h, args) = self.st_ref().app_args(e);
            if let E::MVar(m) = self.st_ref().get(h) {
                let args = args.to_vec();
                self.lth_check_mvar(m, &args, st);
            }
            self.lth_app_go(e, st)
        } else {
            let expr = self.lth_app_go_unchecked(e, st)?;
            Ok(Res { expr, ty: None })
        }
    }

    fn lth_app_go(&mut self, e: Expr, st: &mut St) -> R<Res> {
        let E::App(f, a) = self.st_ref().get(e) else { return self.lth_visit(e, st) };
        let fr = self.lth_cached(f, st, |me, st| me.lth_app_go(f, st))?;
        let ar = self.lth_visit(a, st)?;
        self.lth_app(e, fr, ar, st)
    }

    fn lth_app_go_unchecked(&mut self, e: Expr, st: &mut St) -> R<Expr> {
        let E::App(f, a) = self.st_ref().get(e) else { return Ok(self.lth_visit(e, st)?.expr) };
        let f2 = self.lth_app_go_unchecked(f, st)?;
        let a2 = self.lth_visit(a, st)?.expr;
        Ok(if f2 == f && a2 == a { e } else { self.st().app(f2, a2) })
    }

    /// `visitForall`: the whole telescope entered, the domains' and body's levels giving its sort when checking.
    fn lth_visit_forall(&mut self, e: Expr, st: &mut St) -> R<Res> {
        if self.lth_can_skip(e, 5) {
            return Ok(Res { expr: e, ty: None });
        }
        let saved = self.lctx();
        let r = (|| {
            let mut xs: Vec<Expr> = Vec::new();
            let mut doms: Vec<Res> = Vec::new();
            let mut b = e;
            let body = loop {
                if self.st_ref().ex.lbr(b) == 0 && let Some(&r) = st.results.get(&b) {
                    break r;
                }
                match self.st_ref().get(b) {
                    E::Pi(n, bi, t, body) => {
                        let t = self.st().instantiate_rev(t, &xs);
                        let tr = self.lth_visit(t, st)?;
                        let tr = self.lth_ensure_type(tr, st)?;
                        xs.push(self.push_local(n, tr.expr, None, bi, false));
                        doms.push(tr);
                        b = body;
                    }
                    _ => {
                        let b = self.st().instantiate_rev(b, &xs);
                        break self.lth_visit(b, st)?;
                    }
                }
            };
            let ids: Vec<u32> = xs.iter().map(|&x| self.fvar_id(x)).collect();
            let mut out = self.st().abstract_fvars(body.expr, &ids);
            for i in (0..ids.len()).rev() {
                let d = self.fdecl(ids[i]).clone();
                let t = self.st().abstract_fvars(d.ty, &ids[..i]);
                out = self.st().pi(d.name, d.bi, t, out);
            }
            let ty = if st.check() {
                let body = self.lth_ensure_type(body, st)?;
                let E::Sort(mut u) = self.st_ref().get(body.ty.expect("checked sort")) else { unreachable!() };
                for dom in doms.iter().rev() {
                    let dt = self.lth_type(*dom, st)?;
                    let E::Sort(v) = self.st_ref().get(dt) else { return err("type expected") };
                    u = self.st().lv.imax(v, u);
                }
                Some(self.st().sort(u))
            } else {
                None
            };
            Ok(Res { expr: out, ty })
        })();
        self.set_lctx(saved);
        r
    }

    /// `visitLambdaLet`: the whole lambda/`let`/`have` telescope entered; each `let`'s value checked against its type
    /// under a dependent `let`, and the `let`s whose variables were never unfolded made `have`s (`finalize`).
    fn lth_visit_lambda_let(&mut self, e: Expr, st: &mut St) -> R<Res> {
        if self.lth_can_skip(e, 5) {
            return Ok(Res { expr: e, ty: None });
        }
        let saved = self.lctx();
        let outer_lets = st.let_fvars.len();
        let r = (|| {
            let mut xs: Vec<Expr> = Vec::new();
            let mut b = e;
            loop {
                match self.st_ref().get(b) {
                    E::Lam(n, bi, t, body) => {
                        let t = self.st().instantiate_rev(t, &xs);
                        let tr = self.lth_visit(t, st)?;
                        let tr = self.lth_ensure_type(tr, st)?;
                        xs.push(self.push_local(n, tr.expr, None, bi, false));
                        b = body;
                    }
                    E::Let(n, t, v, body, nondep) => {
                        let t = self.st().instantiate_rev(t, &xs);
                        let tr = self.lth_visit(t, st)?;
                        let tr = self.lth_ensure_type(tr, st)?;
                        let v = self.st().instantiate_rev(v, &xs);
                        let vr = self.lth_visit(v, st)?;
                        if st.check() {
                            let vt = self.lth_type(vr, st)?;
                            if !self.is_def_eq(tr.expr, vt)? {
                                return err("invalid let declaration: the value's type is not the declared one");
                            }
                        }
                        let x = self.push_local(n, tr.expr, Some(vr.expr), BI::Default, nondep);
                        if !nondep {
                            st.let_fvars.push(self.fvar_id(x));
                        }
                        xs.push(x);
                        b = body;
                    }
                    _ => break,
                }
            }
            let b = self.st().instantiate_rev(b, &xs);
            let body = self.lth_visit(b, st)?;
            self.lth_finalize(&xs, body, st)
        })();
        st.let_fvars.truncate(outer_lets);
        self.set_lctx(saved);
        r
    }

    /// `finalize`: the telescope rebuilt around `body`, a dependent `let` whose variable was never unfolded made a
    /// `have`.
    fn lth_finalize(&mut self, xs: &[Expr], body: Res, st: &mut St) -> R<Res> {
        self.trace_leaf(Class::LetToHaveDebug, |_| crate::md!["finalize ", MsgData::ExprArray(xs.to_vec()), ",", MsgData::Indent(body.expr)]);
        let ids: Vec<u32> = xs.iter().map(|&x| self.fvar_id(x)).collect();
        let mut expr = self.st().abstract_fvars(body.expr, &ids);
        let mut ty = body.ty.map(|t| self.st().abstract_fvars(t, &ids));
        for i in (0..ids.len()).rev() {
            let d = self.fdecl(ids[i]).clone();
            let t = self.st().abstract_fvars(d.ty, &ids[..i]);
            match d.val {
                None => {
                    expr = self.st().lam(d.name, d.bi, t, expr);
                    ty = ty.map(|b| self.st().pi(d.name, d.bi, t, b));
                }
                Some(v) => {
                    let nondep = d.nondep || {
                        let unfolded = self.zeta_tracked_contains(ids[i]);
                        if !unfolded {
                            st.count += 1;
                        }
                        !unfolded
                    };
                    let v = self.st().abstract_fvars(v, &ids[..i]);
                    expr = self.st().mk(E::Let(d.name, t, v, expr, nondep));
                    ty = ty.map(|b| {
                        if self.st_ref().has_loose_bvar(b, 0) {
                            self.st().mk(E::Let(d.name, t, v, b, nondep))
                        } else {
                            self.st().lower_loose(b, 1, 1)
                        }
                    });
                }
            }
        }
        Ok(Res { expr, ty })
    }

    /// `visitProj`: when checking, the field's type from the structure's constructor.
    fn lth_visit_proj(&mut self, e: Expr, s: Name, i: ProjIndex, r: Res, st: &mut St) -> R<Res> {
        let expr = match self.st_ref().get(e) {
            E::Proj(_, _, x) if x == r.expr => e,
            _ => self.st().mk(E::Proj(s, i, r.expr)),
        };
        if !st.check() {
            return Ok(Res { expr, ty: None });
        }
        let sty = self.lth_type(r, st)?;
        let sty = self.whnf(sty)?;
        let prop = self.is_prop(sty)?;
        let failed = |me: &mut Self| -> R<Res> {
            let parts = vec![
                "invalid projection".into(), MsgData::Indent(expr),
                "\nfrom type".into(), MsgData::Indent(sty),
            ];
            Err(Ex::error(me.message_from_parts(parts)))
        };
        let Some(i) = i.small() else { return failed(self) };
        let (h, targs) = self.st_ref().app_args(sty);
        let targs = targs.to_vec();
        let E::Const(sn, slv) = self.st_ref().get(h) else { return failed(self) };
        // `matchConstStructure`: any inductive type with one constructor.
        let Some((ctor, nparams, _)) = self.one_ctor_induct(sn) else { return failed(self) };
        let Some(&crate::env::Kind::Induct { nindices, .. }) = self.find(sn).map(|c| &c.kind) else { return failed(self) };
        if sn != s || (nparams + nindices) as usize != targs.len() {
            return failed(self);
        }
        let slv = self.st_ref().lv.list_get(slv).to_vec();
        let c = self.st().cnst(ctor, &slv);
        let c = self.st().apps(c, &targs[..nparams as usize]);
        let mut ct = self.infer(c)?;
        let mut args: Vec<Expr> = Vec::new();
        let mut j = 0;
        let mut last = ct;
        for k in 0..=i as usize {
            if !matches!(self.st_ref().get(ct), E::Pi(..)) {
                let inst = self.st().instantiate_rev(ct, &args[j..k]);
                ct = self.whnf(inst)?;
                j = k;
            }
            let E::Pi(_, _, dom, body) = self.st_ref().get(ct) else { return failed(self) };
            let dom = self.st().instantiate_rev(dom, &args[j..k]);
            if prop && !self.is_prop(dom)? {
                return failed(self);
            }
            args.push(self.st().proj(s, k as u32, r.expr));
            ct = body;
            last = dom;
        }
        let last = self.cleanup_annotations(last);
        Ok(Res { expr, ty: Some(last) })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Const, Env, Kind};
    use crate::meta::Store;

    fn add_axiom(m: &mut Meta, name: &str, ty: Expr) -> Expr {
        let n = m.n(name);
        m.env.push(Const { name: n, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false });
        m.st.cnst(n, &[])
    }

    /// Deep chain `f (fun x_0 : A => f (fun x_1 : A => ... => let r : A := add (... add x_0 ...) x_{n-1}; r))`
    /// converts the inner `let` to `have` in linear store/traverse work rather than O(n^2) instantiate/abstract.
    #[test]
    fn deep_lambdas_around_let_stay_linear() {
        let mut m = Meta::new(Store::empty(), Env::new(vec![]), Default::default());
        let one = m.st.lv.of_nat(1);
        let type0 = m.st.sort(one);
        let a_ty = add_axiom(&mut m, "A", type0);
        let a_to_a = m.st.pi(Name::ANON, BI::Default, a_ty, a_ty);
        let wrap_ty = m.st.pi(Name::ANON, BI::Default, a_to_a, a_ty);
        let wrap = add_axiom(&mut m, "wrap", wrap_ty);
        let add_ty = m.st.pi(Name::ANON, BI::Default, a_ty, a_to_a);
        let add = add_axiom(&mut m, "add", add_ty);
        let x_n = m.n("x");
        let r_n = m.n("r");

        let build = |m: &mut Meta, n: usize| -> Expr {
            // `add (... (add #(n-1) #(n-2)) ...) #0`
            let mut sum = m.st.bvar((n - 1) as u32);
            for i in (0..n - 1).rev() {
                let bv = m.st.bvar(i as u32);
                sum = m.st.apps(add, &[sum, bv]);
            }
            let b0 = m.st.bvar(0);
            let mut cur = m.st.mk(E::Let(r_n, a_ty, sum, b0, false));
            for _ in 0..n {
                let lam = m.st.lam(x_n, BI::Default, a_ty, cur);
                cur = m.st.app(wrap, lam);
            }
            cur
        };

        let run = |m: &mut Meta, n: usize| -> (Expr, u64) {
            let e = build(m, n);
            let before = crate::units::by_path()[crate::units::Path::Store as usize];
            let out = m.let_to_have(e).unwrap();
            let after = crate::units::by_path()[crate::units::Path::Store as usize];
            (out, after - before)
        };

        let (_out50, s50) = run(&mut m, 50);
        let (out200, s200) = run(&mut m, 200);
        // Walk down 200 `wrap (fun x => ...)` layers and verify `let r` became `have r` (nondep = true).
        let mut cur = out200;
        for _ in 0..200 {
            let E::App(_, lam) = m.st.get(cur) else { panic!("expected wrap app") };
            let E::Lam(_, _, _, body) = m.st.get(lam) else { panic!("expected lam") };
            cur = body;
        }
        match m.st.get(cur) {
            E::Let(_, _, _, _, nondep) => assert!(nondep, "inner nondependent let should become have"),
            other => panic!("expected let/have at leaf, got {other:?}"),
        }
        // 4x size must stay well below quadratic (16x); linear is ~4x.
        assert!(
            s200 < s50 * 7,
            "let_to_have store work grew superlinearly: n=50 -> {s50}, n=200 -> {s200}"
        );
    }

    /// Deferred binders preserve dependent-let detection, domain `let`s, sibling `let`s, and loose-bvar errors.
    #[test]
    fn deferred_binders_preserve_dependency_domain_siblings_and_errors() {
        let mut m = Meta::new(Store::empty(), Env::new(vec![]), Default::default());
        let one = m.st.lv.of_nat(1);
        let type0 = m.st.sort(one);
        let a_ty = add_axiom(&mut m, "A", type0);
        let a_to_type = m.st.pi(Name::ANON, BI::Default, a_ty, type0);
        let fam = add_axiom(&mut m, "Fam", a_to_type);
        let b0 = m.st.bvar(0);
        let fam_b0 = m.st.app(fam, b0);
        let mk_fam_ty = m.st.pi(Name::ANON, BI::Default, a_ty, fam_b0);
        let mk_fam = add_axiom(&mut m, "mkFam", mk_fam_ty);
        // `useFam : (x : A) → Fam x → A`
        let b1 = m.st.bvar(1);
        let fam_b0_2 = m.st.app(fam, b0);
        let use_inner = m.st.pi(Name::ANON, BI::Default, fam_b0_2, a_ty);
        let use_fam_ty = m.st.pi(Name::ANON, BI::Default, a_ty, use_inner);
        let use_fam = add_axiom(&mut m, "useFam", use_fam_ty);
        let a_to_a = m.st.pi(Name::ANON, BI::Default, a_ty, a_ty);
        let pair_ty = m.st.pi(Name::ANON, BI::Default, a_ty, a_to_a);
        let pair = add_axiom(&mut m, "pair", pair_ty);
        let id_ty = m.st.pi(Name::ANON, BI::Default, a_ty, a_ty);
        let id_a = add_axiom(&mut m, "idA", id_ty);
        let x_n = m.n("x");
        let y_n = m.n("y");
        let t_n = m.n("T");

        // 1. Domain has a nondependent `let T : Type := A; T`, body has two sibling `let`s:
        //    - left: `let y : A := x; useFam x (mkFam y)` (dependent: `y` is unfolded to match `Fam x`)
        //    - right: `let y : A := x; idA y` (nondependent: becomes `have`)
        let dom_let = m.st.mk(E::Let(t_n, type0, a_ty, b0, false));
        let mk_y = m.st.app(mk_fam, b0);
        let dep_body = m.st.apps(use_fam, &[b1, mk_y]);
        let dep_let = m.st.mk(E::Let(y_n, a_ty, b0, dep_body, false));
        let nondep_body = m.st.app(id_a, b0);
        let nondep_let = m.st.mk(E::Let(y_n, a_ty, b0, nondep_body, false));
        let body = m.st.apps(pair, &[dep_let, nondep_let]);
        let expr = m.st.lam(x_n, BI::Default, dom_let, body);

        let out = m.let_to_have(expr).unwrap();
        let E::Lam(_, _, out_dom, out_body) = m.st.get(out) else { panic!("expected lam") };
        match m.st.get(out_dom) {
            E::Let(_, _, _, _, nondep) => assert!(nondep, "domain let should become have"),
            other => panic!("expected domain let, got {other:?}"),
        }
        let (_, args) = m.st.app_args(out_body);
        assert_eq!(args.len(), 2);
        match m.st.get(args[0]) {
            E::Let(_, _, _, _, nondep) => assert!(!nondep, "dependent let must stay let"),
            other => panic!("expected dep let, got {other:?}"),
        }
        match m.st.get(args[1]) {
            E::Let(_, _, _, _, nondep) => assert!(nondep, "sibling nondependent let should become have"),
            other => panic!("expected nondep let, got {other:?}"),
        }

        // 2. Out-of-range loose bound variable inside a lambda with a `let` still fails cleanly.
        let bad_bv = m.st.bvar(5);
        let bad_app = m.st.apps(pair, &[nondep_let, bad_bv]);
        let bad = m.st.lam(x_n, BI::Default, a_ty, bad_app);
        assert!(m.let_to_have(bad).is_err(), "loose bound variable must still error");
    }

    /// Deferred unchecked traversal produces identical results to the eager `lth_visit_core`
    /// path (exercised when `Class::LetToHaveDebug` tracing is enabled).
    #[test]
    fn deferred_and_debug_eager_paths_match() {
        let mut m = Meta::new(Store::empty(), Env::new(vec![]), Default::default());
        let one = m.st.lv.of_nat(1);
        let type0 = m.st.sort(one);
        let a_ty = add_axiom(&mut m, "A", type0);
        let a_to_type = m.st.pi(Name::ANON, BI::Default, a_ty, type0);
        let fam = add_axiom(&mut m, "Fam", a_to_type);
        let b0 = m.st.bvar(0);
        let b1 = m.st.bvar(1);
        let fam_b0 = m.st.app(fam, b0);
        let mk_fam_ty = m.st.pi(Name::ANON, BI::Default, a_ty, fam_b0);
        let mk_fam = add_axiom(&mut m, "mkFam", mk_fam_ty);
        let use_inner = m.st.pi(Name::ANON, BI::Default, fam_b0, a_ty);
        let use_fam_ty = m.st.pi(Name::ANON, BI::Default, a_ty, use_inner);
        let use_fam = add_axiom(&mut m, "useFam", use_fam_ty);
        let a_to_a = m.st.pi(Name::ANON, BI::Default, a_ty, a_ty);
        let pair_ty = m.st.pi(Name::ANON, BI::Default, a_ty, a_to_a);
        let pair = add_axiom(&mut m, "pair", pair_ty);
        let id_a = add_axiom(&mut m, "idA", a_to_a);
        let x_n = m.n("x");
        let y_n = m.n("y");
        let h_n = m.n("h");
        let t_n = m.n("T");

        // Case 1: domain let + sibling dependent & nondependent lets under lambda
        let dom_let = m.st.mk(E::Let(t_n, type0, a_ty, b0, false));
        let mk_y = m.st.app(mk_fam, b0);
        let dep_body = m.st.apps(use_fam, &[b1, mk_y]);
        let dep_let = m.st.mk(E::Let(y_n, a_ty, b0, dep_body, false));
        let nondep_body = m.st.app(id_a, b0);
        let nondep_let = m.st.mk(E::Let(y_n, a_ty, b0, nondep_body, false));
        let e1_body = m.st.apps(pair, &[dep_let, nondep_let]);
        let e1 = m.st.lam(x_n, BI::Default, dom_let, e1_body);

        // Case 2: enclosing `have` + nested `let`
        let inner_body = m.st.apps(pair, &[b1, b0]);
        let inner_let = m.st.mk(E::Let(y_n, a_ty, b0, inner_body, false));
        let with_have = m.st.mk(E::Let(h_n, a_ty, b0, inner_let, true));
        let e2 = m.st.lam(x_n, BI::Default, a_ty, with_have);

        // Case 3: `Pi` with a nondependent `let` in its codomain
        let pi_body = m.st.mk(E::Let(t_n, type0, a_ty, b0, false));
        let e3 = m.st.pi(x_n, BI::Default, a_ty, pi_body);

        // Case 4: shared open subterm under the same binders
        let e4_body = m.st.apps(pair, &[nondep_let, nondep_let]);
        let e4 = m.st.lam(x_n, BI::Default, a_ty, e4_body);

        let cases = [e1, e2, e3, e4];
        let outs_def: Vec<Expr> = cases.iter().map(|&e| m.let_to_have(e).unwrap()).collect();
        m.opts.trace_meta.set("Meta.letToHave.debug", true);
        assert!(m.opts.trace_meta.enabled(Class::LetToHaveDebug));
        let outs_dbg: Vec<Expr> = cases.iter().map(|&e| m.let_to_have(e).unwrap()).collect();
        for (i, (&a, &b)) in outs_def.iter().zip(&outs_dbg).enumerate() {
            assert_eq!(a, b, "case {i} differed between deferred and debug-eager paths");
        }
    }
}
