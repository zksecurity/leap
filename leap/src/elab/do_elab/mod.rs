//! Lean's `do` notation (`Lean.Elab.Do` and `Lean.Elab.BuiltinDo`, the default elaborator): a block elaborated
//! element by element, each given the continuation that elaborates the rest of the block (`DoElemCont`), with `pure`
//! and `bind` built directly, join points where branches share a continuation, `mut` variables rebound as `let`s and
//! carried through loops and handlers in state tuples. The elements' terms are expanded as Lean's `do` elaborator
//! expands them, after lifting their nested actions (`expand_term_macros`).
#![forbid(unsafe_code)]
mod control;
mod control_info;
mod do_match;
mod elems;
mod for_loop;
mod loop_annotations;
mod pattern_vars;

use super::Elab;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::level::{Level, LevelStore};
use crate::meta::{Ctx, Ex, MKind, R, err, msg_data::MsgData};
use crate::name::{Name, Part};
use crate::syntax::{Node, Pre, Syntax};
pub(super) use control_info::{ControlInfo, ControlInfoCache};
use std::rc::Rc;

/// An elaborator an `elabToSyntax%` node stands for (Lean's `FixedTermElab`).
pub type FixedElab<C> = Rc<dyn Fn(&mut Elab<C>, Option<Expr>) -> R<Expr>>;
/// The reader's fixed term elaborators. Lean callbacks remain in their shared array. Rust
/// continuations extend it in lexical order and use declaration-local storage for their bodies.
#[derive(Clone, Default)]
pub struct FixedScope {
    pub(super) interpreted: Option<lean_rt::obj::Obj>,
    native: Option<Rc<Vec<usize>>>,
}

impl FixedScope {
    pub(super) fn from_lean(array: lean_rt::obj::Ref<'_>) -> Self {
        Self {
            interpreted: (array.array_size() != 0).then(|| array.to_owned()),
            native: None,
        }
    }

    fn interpreted_len(&self) -> usize {
        self.interpreted.as_ref().map_or(0, |a| a.borrow().array_size())
    }

    pub(super) fn native_ids(&self) -> &[usize] {
        self.native.as_deref().map(Vec::as_slice).unwrap_or_default()
    }

    fn push(&mut self, id: usize) {
        Rc::make_mut(self.native.get_or_insert_with(Rc::default)).push(id);
    }

    fn len(&self) -> usize { self.interpreted_len() + self.native_ids().len() }
}

impl std::fmt::Debug for FixedScope {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("FixedScope").field(&self.len()).finish()
    }
}

/// A computation of the `do` elaborator (Lean's `DoElabM Expr`), run in the context it is given.
pub(super) type DoK<C> = Rc<dyn Fn(&mut Elab<C>, &DoCtx<C>) -> R<Expr>>;
pub(super) type DoAction<C> = Rc<dyn Fn(&mut Elab<C>, &DoCtx<C>, Option<Expr>) -> R<Expr>>;

/// Lean's `MonadInfo`: the monad `m : Type u → Type v`.
#[derive(Clone, Copy)]
pub(super) struct MonadInfo {
    pub(super) m: Expr,
    pub(super) u: Level,
    pub(super) v: Level,
}

/// A `let mut` variable: its name and the variable of its declaration.
#[derive(Clone)]
pub(super) struct MutVar {
    pub(super) name: Name,
    pub(super) ident: Syntax,
    pub(super) base: u32,
    pub(super) erased: bool,
}

/// Lean's `ReturnCont`: the jump of `return e`, given `e`.
pub(super) struct ReturnCont<C: Core> {
    pub(super) ty: Expr,
    pub(super) k: Rc<dyn Fn(&mut Elab<C>, &DoCtx<C>, Expr) -> R<Expr>>,
}

impl<C: Core> Clone for ReturnCont<C> {
    fn clone(&self) -> Self {
        ReturnCont { ty: self.ty, k: self.k.clone() }
    }
}

/// Lean's `ContInfo`: the continuations of `return`, `break` and `continue`.
pub(super) struct ContInfo<C: Core> {
    pub(super) ret: ReturnCont<C>,
    pub(super) brk: Option<DoK<C>>,
    pub(super) cont: Option<DoK<C>>,
}

impl<C: Core> Clone for ContInfo<C> {
    fn clone(&self) -> Self {
        ContInfo { ret: self.ret.clone(), brk: self.brk.clone(), cont: self.cont.clone() }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum CodeLiveness {
    Alive,
    DeadSyntactically,
    DeadSemantically,
}

/// Lean's `Do.Context`.
pub(super) struct DoCtx<C: Core> {
    pub(super) mi: MonadInfo,
    pub(super) liveness: CodeLiveness,
    /// The `mut` variables in declaration order.
    pub(super) muts: Rc<Vec<MutVar>>,
    /// The result type of the current block.
    pub(super) block_ty: Expr,
    pub(super) ci: Rc<ContInfo<C>>,
    pub(super) ops: Option<lean_rt::obj::Obj>,
    pub(super) control_info_cache: ControlInfoCache,
}

impl<C: Core> Clone for DoCtx<C> {
    fn clone(&self) -> Self {
        DoCtx { mi: self.mi, liveness: self.liveness, muts: self.muts.clone(), block_ty: self.block_ty, ci: self.ci.clone(), ops: self.ops.clone(), control_info_cache: self.control_info_cache.clone() }
    }
}

/// Lean's `DoElemCont`: the rest of the block, elaborated with its result bound to `name : ty`; `dup` when it may be
/// elaborated more than once (Lean's `.duplicable`).
pub(super) struct DoCont<C: Core> {
    pub(super) name: Name,
    pub(super) ty: Expr,
    pub(super) k: DoK<C>,
    pub(super) dup: bool,
}

impl<C: Core> Clone for DoCont<C> {
    fn clone(&self) -> Self {
        DoCont { name: self.name, ty: self.ty, k: self.k.clone(), dup: self.dup }
    }
}

impl<C: Core> Elab<C> {
    /// `do seq` (Lean's `elabDo`).
    pub(super) fn elab_do(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        if self.m.opts().legacy_do {
            return self.lean_legacy_do(stx, expected);
        }
        self.try_postpone_if_none_or_mvar(expected)?;
        let (mi, ty) = self.extract_monad_info(expected)?;
        let ret = ReturnCont {
            ty,
            k: Rc::new(|me: &mut Self, ctx: &DoCtx<C>, x: Expr| {
                let t = me.m.infer(x)?;
                me.mk_pure_app(ctx, t, x)
            }),
        };
        let ctx = DoCtx { mi, liveness: CodeLiveness::Alive, muts: Rc::new(Vec::new()), block_ty: ty, ci: Rc::new(ContInfo { ret, brk: None, cont: None }), ops: None, control_info_cache: ControlInfoCache::default() };
        let cont = self.pure_cont(ty);
        let res = self.elab_do_seq(&ctx, &stx.arg(1), cont, true)?;
        let res_inst = self.m.instantiate_mvars(res);
        self.check_scoped(self.m.lctx(), res_inst)?;
        if self.m.opts().trace_elab_do {
            self.capture_trace("Elab.do", &[crate::elab::lean_meta::traces::Part::Expr(res_inst)])?;
        }
        Ok(res)
    }

    /// `elabFixedTermElab`.
    pub(super) fn elab_fixed(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let Some(index) = self.syntax_nat_lit(&stx.arg(1)) else {
            return err("unexpected syntax");
        };
        let size = self.term_reader.fixed.len();
        let Some(i) = usize::try_from(&index).ok().filter(|&i| i < size) else {
            return err(format!("Fixed term elaborator {index} not found. There were only {size} fixed term elaborators registered."));
        };
        if let Some(offset) = i.checked_sub(self.term_reader.fixed.interpreted_len()) {
            self.run_native_fixed(self.term_reader.fixed.native_ids()[offset], expected)
        } else {
            self.lean_builtin_term("Lean.Elab.Term.elabFixedTermElab", stx, expected)
        }
    }

    pub(super) fn run_native_fixed(&mut self, id: usize, expected: Option<Expr>) -> R<Expr> {
        let Some(f) = id.checked_sub(self.fixed_elab_base).and_then(|i| self.fixed_elabs.get(i)).cloned() else {
            return err("Fixed term elaborator belongs to a finished declaration");
        };
        f(self, expected)
    }

    fn with_fixed_scope<T>(&mut self, k: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.term_reader.fixed.clone();
        let r = k(self);
        self.term_reader.fixed = saved;
        r
    }

    /// `doElabToSyntax`: syntax that elaborates as `f` in the context `ctx`.
    fn do_elab_to_syntax(&mut self, ctx: &DoCtx<C>, f: impl Fn(&mut Self, &DoCtx<C>, Option<Expr>) -> R<Expr> + 'static) -> Syntax {
        let ctx = ctx.clone();
        let i = self.term_reader.fixed.len();
        self.term_reader.fixed.push(self.fixed_elab_base + self.fixed_elabs.len());
        self.fixed_elabs.push(Rc::new(move |me: &mut Self, ty: Option<Expr>| f(me, &ctx, ty)));
        Syntax::node(self.k.native_fixed_term, vec![Syntax::atom("elabToSyntax%"), Syntax::node(self.k.num, vec![Syntax::atom(&i.to_string())])])
    }

    /// `doElabToSyntax f (postponeElabTerm · (m γ))`: `f` postponed.
    pub(super) fn postpone_do(&mut self, ctx: &DoCtx<C>, f: impl Fn(&mut Self, &DoCtx<C>) -> R<Expr> + 'static) -> R<Expr> {
        self.with_fixed_scope(|me| {
            let stx = me.do_elab_to_syntax(ctx, move |me, ctx, _| f(me, ctx));
            let mg = me.monad_app(ctx, ctx.block_ty)?;
            me.postpone_elab_pub(&stx, Some(mg))
        })
    }

    // The monad.

    /// Lean's `extractMonadInfo`: the monad and result type of the expected type `m α`.
    fn extract_monad_info(&mut self, expected: Option<Expr>) -> R<(MonadInfo, Expr)> {
        let Some(et) = expected else { return self.unknown_monad() };
        let expected = self.m.instantiate_mvars(et);
        let mut t = expected;
        loop {
            if let Some(r) = self.split_monad_app(t)? {
                return Ok(r);
            }
            let t2 = self.m.whnf_core(t)?;
            if t2 != t {
                t = t2;
                continue;
            }
            if matches!(self.m.st_ref().get(self.m.st_ref().app_fn(t)), E::MVar(_)) {
                return self.unknown_monad();
            }
            match self.m.unfold_definition(t)? {
                Some(t3) => t = t3,
                None => {
                    return self.throw_msg(crate::md![
                        "invalid `do` notation, expected type is not a monad application",
                        MsgData::indent_expr(expected),
                        "\nYou can use the `do` notation in pure code by writing `Id.run do` instead of `do`, where `Id` is the identity monad.",
                    ]);
                }
            }
        }
    }

    fn unknown_monad(&mut self) -> R<(MonadInfo, Expr)> {
        let (u, v) = (self.m.new_lmvar(), self.m.new_lmvar());
        let (su, sv) = (self.m.st().lv.succ(u), self.m.st().lv.succ(v));
        let (a, b) = (self.m.st().sort(su), self.m.st().sort(sv));
        let arr = self.do_arrow(a, b);
        let m = self.m.new_mvar(arr, MKind::Natural);
        let ty = self.m.new_mvar(a, MKind::Natural);
        let m_name = self.m.n("m");
        self.m.set_mvar_user_name(self.mvar_id(m), m_name);
        let result_name = self.m.n("α");
        self.m.set_mvar_user_name(self.mvar_id(ty), result_name);
        Ok((MonadInfo { m, u, v }, ty))
    }

    /// `DoOps.default.splitMonadApp?`.
    fn split_monad_app(&mut self, ty: Expr) -> R<Option<(MonadInfo, Expr)>> {
        let t = self.consume_mdata(ty);
        let E::App(m, r) = self.m.st_ref().get(t) else { return Ok(None) };
        if !self.m.is_type(r)? {
            return Ok(None);
        }
        let u = self.dec_level_of(r)?;
        let v = self.dec_level_of(ty)?;
        let (u, v) = (self.m.normalize_level(u), self.m.normalize_level(v));
        Ok(Some((MonadInfo { m, u, v }, r)))
    }

    fn consume_mdata(&self, mut e: Expr) -> Expr {
        while let E::MData(_, x) = self.m.st_ref().get(e) {
            e = x;
        }
        e
    }

    fn monad_app(&mut self, ctx: &DoCtx<C>, a: Expr) -> R<Expr> {
        if ctx.ops.is_some() {
            return self.lean_do_op(ctx, crate::elab::lean_meta::DoOp::MonadApp(a));
        }
        Ok(self.m.st().app(ctx.mi.m, a))
    }

    /// `PUnit` at the monad's level (`Unit` at level 0).
    fn punit(&mut self, ctx: &DoCtx<C>) -> Expr {
        if ctx.mi.u == LevelStore::ZERO {
            return self.mk_const_app("Unit", &[], &[]);
        }
        let l = self.m.st().lv.succ(ctx.mi.u);
        self.mk_const_app("PUnit", &[l], &[])
    }

    fn punit_unit(&mut self, ctx: &DoCtx<C>) -> Expr {
        if ctx.mi.u == LevelStore::ZERO {
            return self.mk_const_app("Unit.unit", &[], &[]);
        }
        let l = self.m.st().lv.succ(ctx.mi.u);
        self.mk_const_app("PUnit.unit", &[l], &[])
    }

    /// `mkFreshResultType`: a fresh `α` of `m α`.
    fn fresh_result_type(&mut self, ctx: &DoCtx<C>, user_name: &str) -> Expr {
        let l = self.m.st().lv.succ(ctx.mi.u);
        let s = self.m.st().sort(l);
        let ty = self.m.new_mvar(s, MKind::Natural);
        let name = self.m.n(user_name);
        self.m.set_mvar_user_name(self.mvar_id(ty), name);
        ty
    }

    /// Lean's `mkArrow`.
    fn do_arrow(&mut self, a: Expr, b: Expr) -> Expr {
        let x = self.fresh_user_name("x");
        let b = self.m.st().lift_loose(b, 0, 1);
        self.m.st().pi(x, BI::Default, a, b)
    }

    /// Lean's `mkFreshUserName`.
    fn fresh_user_name(&mut self, base: &str) -> Name {
        let n = self.m.n(base);
        self.inaccessible(n)
    }

    /// `pure (α := α) e` (`DoOps.default.mkPureApp`).
    fn mk_pure_app(&mut self, ctx: &DoCtx<C>, a: Expr, e: Expr) -> R<Expr> {
        if ctx.ops.is_some() {
            return self.lean_do_op(ctx, crate::elab::lean_meta::DoOp::Pure(a, e));
        }
        let MonadInfo { m, u, v } = ctx.mi;
        if ctx.liveness == CodeLiveness::DeadSyntactically {
            let ty = self.monad_app(ctx, a)?;
            return Ok(self.m.new_mvar(ty, MKind::Natural));
        }
        let l = self.m.st().lv.succ(u);
        let s = self.m.st().sort(l);
        let a = self.ensure_has_type(Some(s), a)?;
        let e = self.ensure_has_type(Some(a), e)?;
        let cls = self.mk_const_app("Pure", &[u, v], &[m]);
        let inst = self.mk_inst_mvar(cls)?;
        let inst = self.m.instantiate_mvars(inst);
        Ok(self.mk_const_app("Pure.pure", &[u, v], &[m, inst, a, e]))
    }

    /// Check the `α : Sort (u + 1)` and `e : m α` arguments of `Bind.bind`.
    fn check_bind_lhs(&mut self, ctx: &DoCtx<C>, a: Expr, e: Expr) -> R<(Expr, Expr)> {
        let MonadInfo { m, u, .. } = ctx.mi;
        let l = self.m.st().lv.succ(u);
        let s = self.m.st().sort(l);
        let a = self.ensure_has_type(Some(s), a)?;
        let ma = self.m.st().app(m, a);
        let e = self.ensure_has_type(Some(ma), e)?;
        Ok((a, e))
    }

    /// Synthesize the `Bind.{u, v} m` instance for `Bind.bind`.
    fn synth_bind_inst(&mut self, ctx: &DoCtx<C>) -> R<Expr> {
        let MonadInfo { m, u, v } = ctx.mi;
        let cls = self.mk_const_app("Bind", &[u, v], &[m]);
        self.mk_inst_mvar(cls)
    }

    /// `bind (α := α) (β := β) e k` (`DoOps.default.mkBindApp`).
    fn mk_bind_app(&mut self, ctx: &DoCtx<C>, a: Expr, b: Expr, e: Expr, k: Expr) -> R<Expr> {
        if ctx.ops.is_some() {
            return self.lean_do_op(ctx, crate::elab::lean_meta::DoOp::Bind(a, b, e, k));
        }
        let MonadInfo { m, u, v } = ctx.mi;
        let (a, e) = self.check_bind_lhs(ctx, a, e)?;
        let mb = self.m.st().app(m, b);
        let arr = self.do_arrow(a, mb);
        let k = self.ensure_has_type(Some(arr), k)?;
        let inst = self.synth_bind_inst(ctx)?;
        Ok(self.mk_const_app("Bind.bind", &[u, v], &[m, inst, a, b, e, k]))
    }

    /// `DoOps.default.isPureApp?`.
    fn is_pure_app(&mut self, ctx: &DoCtx<C>, e: Expr) -> R<Option<Expr>> {
        if let Some(ops) = &ctx.ops {
            return self.lean_do_is_pure(ops, e);
        }
        let pure = self.m.n("Pure.pure");
        if !self.m.st_ref().is_app_of(e, pure, 4) {
            return Ok(None);
        }
        Ok(Some(self.m.st_ref().app_args(e).1[3]))
    }

    /// `isDefEqGuarded`.
    fn do_def_eq_guarded(&mut self, a: Expr, b: Expr) -> bool {
        self.m.is_def_eq(a, b).unwrap_or(false)
    }

    /// The latest local named `n` (Lean's `getFVarFromUserName`).
    fn do_local(&mut self, n: Name) -> R<Expr> {
        let lctx = self.m.lctx();
        match self.m.ctx_find_name(lctx, n) {
            Some(x) => Ok(self.m.st().fvar(x)),
            None => err(format!("unknown free variable `{}`", self.m.st_ref().names.display(n))),
        }
    }

    fn local_type(&mut self, n: Name) -> R<Expr> {
        let x = self.do_local(n)?;
        Ok(self.m.fdecl(self.m.fvar_id(x)).ty)
    }

    fn register_mut_var_alias(&mut self, ctx: &DoCtx<C>, name: Name) -> R<()> {
        if let Some(v) = Self::find_mut_var(ctx, name) {
            let local = self.do_local(name)?;
            let id = self.m.fvar_id(local);
            if v.base != id {
                self.push_info_leaf(super::info_tree::Info::FVarAlias { user_name: name, id, base: v.base });
            }
        }
        Ok(())
    }

    fn mut_state_type(&mut self, v: &MutVar) -> R<Expr> {
        let ty = self.local_type(v.name)?;
        if !v.erased { return Ok(ty); }
        let u = self.m.get_level(ty)?;
        Ok(self.mk_const_app("Erased", &[u], &[ty]))
    }

    fn mut_state_value(&mut self, v: &MutVar) -> R<Expr> {
        let val = self.do_local(v.name)?;
        if !v.erased { return Ok(val); }
        let ty = self.m.infer(val)?;
        let u = self.m.get_level(ty)?;
        Ok(self.mk_const_app("Erased.mk", &[u], &[ty, val]))
    }

    /// Give source occurrences the underlying type while the surrounding state carries `Erased α`.
    fn with_erased_projections<'v>(&mut self, ctx: &DoCtx<C>, mut vars: impl Iterator<Item = &'v Syntax>, info: bool, k: impl FnOnce(&mut Self) -> R<Expr>) -> R<Expr> {
        let Some(ident) = vars.next() else { return k(self); };
        let name = ident.ident_name().unwrap();
        let carried = self.do_local(name)?;
        let carried_id = self.m.fvar_id(carried);
        // `let_expr`'s `instantiateMVarsIfMVarApp`: a type whose head is a metavariable is instantiated first.
        let ty = self.m.fdecl(carried_id).ty;
        let (head, _) = self.m.st_ref().app_args(ty);
        let ty = if matches!(self.m.st_ref().get(head), E::MVar(_)) { self.m.instantiate_mvars(ty) } else { ty };
        let erased = self.m.n("Erased");
        if !self.m.st_ref().is_app_of(ty, erased, 1) {
            return self.throw_msg(crate::md!["the carried binding of erased variable `", MsgData::Name(name), "` has type", MsgData::Indent(ty), "\ninstead of an `Erased` type"]);
        }
        let E::App(head, underlying) = self.m.st_ref().get(ty) else { unreachable!() };
        let E::Const(_, levels) = self.m.st_ref().get(head) else { unreachable!() };
        let u = self.m.st_ref().lv.list_get(levels)[0];
        let value = self.mk_const_app("Erased.out", &[u], &[underlying, carried]);
        let base = Self::find_mut_var(ctx, name).map_or(carried_id, |v| v.base);
        self.map_let_decl_zeta(name, underlying, value, |me| {
            let projection = me.do_local(name)?;
            if info { me.add_local_var_info(ident, projection); }
            me.push_info_leaf(super::info_tree::Info::FVarAlias { user_name: name, id: me.m.fvar_id(projection), base });
            me.with_erased_projections(ctx, vars, info, k)
        })
    }

    /// `observingPostpone`: `None` (the state restored) when `f` postpones.
    fn observing_postpone(&mut self, f: impl FnOnce(&mut Self) -> R<Expr>) -> R<Option<Expr>> {
        let s = self.save_elab();
        match f(self) {
            Ok(e) => Ok(Some(e)),
            Err(ex) if ex.is_postpone() => {
                self.restore_elab(&s);
                Ok(None)
            }
            Err(e) => Err(e),
        }
    }

    /// `replaceFVarsM #[id] #[val]`: eliminates metavariable dependencies on `id`, abstracts `id`, and substitutes `val`.
    pub(super) fn replace_fvar_m(&mut self, id: u32, val: Expr, body: Expr) -> R<Expr> {
        let b = self.m.elim_mvar_deps(&[id], body)?;
        let b = self.m.st().abstract_fvars(b, &[id]);
        Ok(self.m.st().instantiate1(b, val))
    }

    /// `mapLetDeclZeta`: `k` with `name : ty := val` in context, the variable replaced by `val` in its result.
    fn map_let_decl_zeta(&mut self, name: Name, ty: Expr, val: Expr, k: impl FnOnce(&mut Self) -> R<Expr>) -> R<Expr> {
        let lctx = self.m.lctx();
        let r = (|| {
            let x = self.m.push_binder(name, ty, Some(val), BI::Default, true);
            let b = k(self)?;
            let id = self.m.fvar_id(x);
            self.replace_fvar_m(id, val, b)
        })();
        self.m.set_lctx(lctx);
        r
    }

    // Continuations.

    /// `DoElemCont.mkPure`.
    fn pure_cont(&mut self, ty: Expr) -> DoCont<C> {
        let r = self.fresh_user_name("r");
        let k: DoK<C> = Rc::new(move |me: &mut Self, ctx: &DoCtx<C>| {
            let x = me.do_local(r)?;
            let t = me.m.fdecl(me.m.fvar_id(x)).ty;
            me.mk_pure_app(ctx, t, x)
        });
        DoCont { name: r, ty, k, dup: true }
    }

    /// Adapt a continuation to a unit-valued element. On recovery the old continuation
    /// receives a synthetic sorry of its own type when it runs.
    fn ensure_unit_at(&mut self, ctx: &DoCtx<C>, dec: DoCont<C>, reference: &Syntax) -> R<DoCont<C>> {
        let unit = self.punit(ctx);
        if self.do_def_eq_guarded(dec.ty, unit) {
            return Ok(dec);
        }
        let msg = self.with_ref(reference, |el| {
            let mut msg = el.msg(crate::md![
                "Type mismatch. The `do` element has monadic result type",
                MsgData::indent_expr(unit),
                "\nbut the rest of the `do` block has monadic result type",
                MsgData::indent_expr(dec.ty),
            ]);
            msg.set_ref(reference);
            Ok(msg)
        })?;
        if !self.err_to_sorry {
            return Err(Ex::error(msg));
        }
        self.log_at(reference, super::log::Severity::Error, msg)?;
        let dup = dec.dup;
        let k = Rc::new(move |el: &mut Self, ctx: &DoCtx<C>| {
            let sorry = el.mk_sorry(dec.ty, true)?;
            let saved = el.m.lctx();
            let local = el.m.push_impl_detail(dec.name, dec.ty, Some(sorry), true);
            let id = el.m.fvar_id(local);
            let result = (dec.k)(el, ctx).and_then(|body| {
                let body = el.m.instantiate_mvars(body);
                el.m.mk_let_fvars(&[id], body, true)
            });
            el.m.set_lctx(saved);
            result
        });
        Ok(DoCont { name: self.fresh_user_name("__r"), ty: unit, k, dup })
    }

    /// `DoElemCont.continueWithUnit`.
    fn continue_with_unit(&mut self, ctx: &DoCtx<C>, dec: DoCont<C>) -> R<Expr> {
        let dec = self.ensure_unit_at(ctx, dec, &self.get_ref().clone())?;
        let (t, v) = (self.punit(ctx), self.punit_unit(ctx));
        self.map_let_decl_zeta(dec.name, t, v, |me| {
            let b = (dec.k)(me, ctx)?;
            Ok(me.m.instantiate_mvars(b))
        })
    }

    /// The innermost subterm of `e` that contains the free variable `x`, has no loose bound variables and is not `x`.
    fn enclosing_closed_term(&mut self, x: u32, mut e: Expr) -> Expr {
        let x_expr = self.m.st().fvar(x);
        loop {
            let children: smallvec::SmallVec<[Expr; 3]> = match self.m.st_ref().get(e) {
                E::App(f, a) | E::Lam(_, _, f, a) | E::Pi(_, _, f, a) => smallvec::smallvec![f, a],
                E::Let(_, t, v, b, _) => smallvec::smallvec![t, v, b],
                E::MData(_, b) | E::Proj(_, _, b) => smallvec::smallvec![b],
                _ => smallvec::SmallVec::new(),
            };
            let next = children.into_iter().find(|&c| {
                c != x_expr
                    && !self.m.st_ref().has_loose_bvar_below(c, u32::MAX)
                    && self.m.st().contains_fvar(c, x)
            });
            match next {
                Some(c) => e = c,
                None => return e,
            }
        }
    }

    /// Throws if `e` refers to a free variable outside of the local context `lctx` (Lean's `checkScoped`).
    fn check_scoped(&mut self, lctx: Ctx, e: Expr) -> R<()> {
        if !self.m.st_ref().has_fvar(e) {
            return Ok(());
        }
        let mut seen = rustc_hash::FxHashSet::default();
        let mut stack = vec![e];
        let mut escaped = None;
        while let Some(cur) = stack.pop() {
            if !self.m.st_ref().has_fvar(cur) || !seen.insert(cur) {
                continue;
            }
            match self.m.st_ref().get(cur) {
                E::FVar(id) => {
                    if self.m.local_fvar(lctx, id).is_none() {
                        escaped = Some((id, cur));
                        break;
                    }
                }
                E::App(f, a) | E::Lam(_, _, f, a) | E::Pi(_, _, f, a) => {
                    stack.push(a);
                    stack.push(f);
                }
                E::Let(_, t, v, b, _) => {
                    stack.push(b);
                    stack.push(v);
                    stack.push(t);
                }
                E::MData(_, b) | E::Proj(_, _, b) => stack.push(b),
                _ => {}
            }
        }
        let Some((id, x)) = escaped else { return Ok(()) };
        let enclosing = self.enclosing_closed_term(id, e);
        self.throw_msg(crate::md![
            "Bug in a `do` elaborator. The free variable `",
            x,
            "` is not in scope in",
            MsgData::indent_expr(enclosing),
        ])
    }

    /// Runs `k` and reports whether it declared a `let rec` (Lean's `withLetRecDecls`).
    fn with_let_rec_decls<T>(&mut self, k: impl FnOnce(&mut Self) -> R<T>) -> R<(T, bool)> {
        let num_let_recs = self.let_recs_to_lift.len();
        let a = k(self)?;
        Ok((a, self.let_recs_to_lift.len() != num_let_recs))
    }

    /// Lean's `mkLambdaFVarsLazily`: returns `fun xs => e` for `e : ty`. When `e` contains expression
    /// metavariables and `k` declared no `let rec` (and `debug.do.eagerAbstraction` is false), routes the
    /// abstraction through a delayed-assigned synthetic-opaque metavariable so pending metavariables in `e`
    /// keep `xs` in their local contexts instead of being eagerly reverted at every enclosing `do` binder.
    fn mk_lambda_fvars_lazily(&mut self, xs: &[Expr], e: Expr, ty: Expr, declares_let_rec: bool) -> R<Expr> {
        if !self.m.st_ref().has_mvar(e) || declares_let_rec || self.m.opts().debug_do_eager_abstraction {
            return self.m.mk_lambda(xs, e);
        }
        let body = self.m.new_mvar(ty, MKind::SyntheticOpaque);
        let body_id = self.mvar_id(body);
        let lam = self.m.mk_lambda(xs, body)?;
        self.check_scoped(self.m.lctx(), e)?;
        self.m.assign(body_id, e);
        Ok(lam)
    }

    /// Lean's `mkJoinRhs`: elaborates the right-hand side `e : ty` of a join point with parameters `xs` and
    /// returns `fun xs => e`, abstracted with `mk_lambda_fvars_lazily` when `lazy` holds.
    fn mk_join_rhs(&mut self, xs: &[Expr], ty: Expr, lazy: bool, k: impl FnOnce(&mut Self) -> R<Expr>) -> R<Expr> {
        let (e, declares_let_rec) = self.with_let_rec_decls(k)?;
        let e = self.m.instantiate_mvars(e);
        if lazy {
            self.mk_lambda_fvars_lazily(xs, e, ty, declares_let_rec)
        } else {
            self.m.mk_lambda(xs, e)
        }
    }

    /// Visit the continuation after a jump for its warnings. Its terms, assignments,
    /// diagnostics of other severities and environment changes are speculative.
    fn elab_as_syntactically_dead(&mut self, ctx: &DoCtx<C>, dec: DoCont<C>) -> R<()> {
        self.with_new_mctx_depth(|me| {
            let outer = me.m.lctx();
            let ty = me.fresh_result_type(ctx, "α");
            me.m.push_impl_detail(dec.name, ty, None, false);
            let ctx = DoCtx { liveness: CodeLiveness::DeadSyntactically, ..ctx.clone() };
            let saved = me.save_elab();
            let outcome = me.isolate_messages().map(|()| {
                let _ = (dec.k)(me, &ctx);
                std::mem::take(&mut me.messages)
            });
            me.restore_elab(&saved);
            me.m.set_lctx(outer);
            me.append_warning_messages(outcome?)
        })
    }

    /// Run the continuation after a control-flow region in its computed liveness.
    fn continue_after_region(&mut self, ctx: &DoCtx<C>, k: &DoK<C>, no_fallthrough: bool) -> R<Expr> {
        let liveness = if no_fallthrough { CodeLiveness::DeadSemantically } else { CodeLiveness::Alive };
        k(self, &DoCtx { liveness, ..ctx.clone() })
    }

    /// Whether `body` contracts `e >>= fun x => body` to `e` (`body` is definitionally `pure (α := ety) x`).
    fn is_pure_of_fvar(&mut self, ctx: &DoCtx<C>, ety: Expr, x_id: u32, body: Expr) -> R<bool> {
        let xf = self.m.st().fvar(x_id);
        let body1 = self.consume_mdata(body);
        if self.is_pure_app(ctx, body1)? == Some(xf) {
            let body2 = self.mk_pure_app(ctx, ety, xf)?;
            if self.m.new_depth(|m| m.is_def_eq(body1, body2))? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `DoElemCont.mkBindUnlessPure`: `e >>= fun dec.name => dec.k`, contracted when the continuation is `pure` of its
    /// result, or `e` is `pure` of a `PUnit`.
    fn mk_bind_unless_pure(&mut self, ctx: &DoCtx<C>, dec: DoCont<C>, e: Expr) -> R<Expr> {
        let (x, ety) = (dec.name, dec.ty);
        let kty = self.fresh_result_type(ctx, "kResultTy");
        let lctx = self.m.lctx();
        let r = (|| {
            let xf = self.m.push_binder(x, ety, None, BI::Default, false);
            let x_id = self.m.fvar_id(xf);
            let (body, declares_let_rec) = self.with_let_rec_decls(|me| (dec.k)(me, ctx))?;
            if self.is_pure_of_fvar(ctx, ety, x_id, body)? {
                return Ok(e);
            }
            let e1 = self.consume_mdata(e);
            if let Some(eres) = self.is_pure_app(ctx, e1)? {
                let e2 = self.mk_pure_app(ctx, ety, eres)?;
                let unit = self.punit(ctx);
                let (is_pure, is_dup) = self.m.new_depth(|m| -> R<(bool, bool)> { Ok((m.is_def_eq(e, e2)?, m.is_def_eq(ety, unit)?)) })?;
                if is_pure && is_dup {
                    return self.replace_fvar_m(x_id, eres, body);
                }
            }
            let body_ty = self.monad_app(ctx, kty)?;
            let body = self.ensure_has_type(Some(body_ty), body)?;
            let body = self.m.instantiate_mvars(body);
            let k = self.mk_lambda_fvars_lazily(&[xf], body, body_ty, declares_let_rec)?;
            self.mk_bind_app(ctx, ety, kty, e, k)
        })();
        self.m.set_lctx(lctx);
        r
    }

    /// Extend the current context with a version of a local from `original`. Later
    /// declarations read the version visible in this context when they refer to it.
    fn push_do_local_decl(&mut self, original: Ctx, x: u32, ty: Expr, nondep: bool, replacements: &mut super::goal::FVarSubst) -> Expr {
        let d = self.m.fdecl(x).clone();
        let ty = self.fsub_apply(replacements, ty);
        let val = d.val.map(|e| self.fsub_apply(replacements, e));
        if (ty, val, nondep) == (d.ty, d.val, d.nondep) {
            let name = self.m.local_name(original, x);
            let bi = self.m.local_bi(original, x);
            let next = self.m.ctx_push_bi(self.m.lctx(), x, name, bi);
            self.m.set_lctx(next);
            self.m.st().fvar(x)
        } else {
            let local = self.m.push_local_alias(original, x, ty, val, nondep);
            replacements.insert(x, local);
            local
        }
    }

    /// `withLCtxKeepingMutVarDefs`: `k` in the local context `old`, to which the latest definitions of the `mut`
    /// variables `muts` and of `result` (and what their types mention) are added, with `muts` as the `mut` variables.
    fn with_lctx_keeping_mut_var_defs(&mut self, cur: &DoCtx<C>, old: Ctx, muts: Rc<Vec<MutVar>>, result: Name, k: impl FnOnce(&mut Self, &DoCtx<C>) -> R<Expr>) -> R<Expr> {
        let mut names: rustc_hash::FxHashSet<_> = muts.iter().map(|v| v.name).collect();
        names.insert(result);
        let child = self.m.lctx();
        let first = self.m.ctx_len(old);
        let mut tunnel = Vec::new();
        let mut prefix = child;
        while !names.is_empty() && self.m.ctx_len(prefix) > first {
            let (prev, x) = self.m.ctx_tail(prefix).expect("nonempty child context");
            if names.remove(&self.m.local_name(prefix, x)) { tunnel.push(x); }
            prefix = prev;
        }
        tunnel.reverse();

        // Collect the new locals mentioned in the reaching definitions' types and
        // introduce them in declaration order before the definitions that use them.
        let mut deps = rustc_hash::FxHashSet::default();
        for &x in &tunnel {
            let ty = self.m.fdecl(x).ty;
            deps.extend(self.fvars_of(ty));
        }
        let mut locals = Vec::new();
        if !deps.is_empty() {
            let mut prefix = child;
            while self.m.ctx_len(prefix) > first {
                let (prev, x) = self.m.ctx_tail(prefix).expect("nonempty child context");
                if deps.contains(&x) { locals.push(x); }
                prefix = prev;
            }
            locals.reverse();
        }
        locals.extend(tunnel.into_iter().filter(|x| !deps.contains(x)));
        self.m.set_lctx(old);
        let mut replacements = super::goal::FVarSubst::default();
        for x in locals {
            let d = self.m.fdecl(x);
            self.push_do_local_decl(child, x, d.ty, d.val.is_some(), &mut replacements);
        }
        let ctx = DoCtx { muts, ..cur.clone() };
        let r = k(self, &ctx);
        self.m.set_lctx(child);
        r
    }

    /// `DoElemCont.withDuplicableCont`: `caller` given a duplicable continuation, a jump to a join point whose
    /// right-hand side is `nondup`'s continuation when it is not duplicable.
    fn with_duplicable_cont(&mut self, ctx: &DoCtx<C>, nondup: DoCont<C>, info: &ControlInfo, caller: Rc<dyn Fn(&mut Self, &DoCtx<C>, DoCont<C>) -> R<Expr>>) -> R<Expr> {
        if nondup.dup {
            return caller(self, ctx, nondup);
        }
        let mg = self.monad_app(ctx, ctx.block_ty)?;
        let muts: Rc<Vec<MutVar>> = Rc::new(ctx.muts.iter().filter(|v| info.reassigns.contains(&v.name)).cloned().collect());
        let jn = self.fresh_user_name("__do_jp");
        let mut tys = Vec::new();
        for v in muts.iter() {
            tys.push(self.mut_state_type(v)?);
        }
        let mut jty = mg;
        for &t in tys.iter().rev() {
            jty = self.do_arrow(t, jty);
        }
        let jty = self.do_arrow(nondup.ty, jty);
        let rhs_mv = self.m.new_mvar(jty, MKind::SyntheticOpaque);
        let rhs_id = self.mvar_id(rhs_mv);
        let lctx = self.m.lctx();
        let r = (|| {
            let jp = self.m.push_impl_detail(jn, jty, Some(rhs_mv), true);
            let (result, muts2) = (nondup.name, muts.clone());
            let jump: DoK<C> = Rc::new(move |me: &mut Self, _: &DoCtx<C>| {
                let j = me.do_local(jn)?;
                let r = me.do_local(result)?;
                let mut e = me.m.st().app(j, r);
                for v in muts2.iter() {
                    let x = me.do_local(v.name)?;
                    me.add_term_info(&v.ident, x, None, None, super::info_tree::Elaborator::Anonymous, false);
                    let value = me.mut_state_value(v)?;
                    e = me.m.st().app(e, value);
                }
                Ok(e)
            });
            let jdec = DoCont { k: jump, dup: true, ..nondup.clone() };
            let body_k = {
                let caller = caller.clone();
                move |me: &mut Self, ctx: &DoCtx<C>| caller(me, ctx, jdec.clone())
            };
            let body = self.observing_postpone(|me| body_k(me, ctx))?;
            let saved = self.m.lctx();
            let mctx = self.m.mdecl(rhs_id).lctx;
            self.m.set_lctx(mctx);
            let rhs = (|| {
                let r = self.m.push_local(nondup.name, nondup.ty, None, BI::Default, false);
                let mut xs = vec![r];
                for (v, &t) in muts.iter().zip(&tys) {
                    let x = self.m.push_local(v.name, t, None, BI::Default, false);
                    self.add_term_info(&v.ident, x, None, None, super::info_tree::Elaborator::Anonymous, false);
                    xs.push(x);
                }
                let erased = muts.iter().filter(|v| v.erased).map(|v| &v.ident);
                self.mk_join_rhs(&xs, mg, info.num_regular_exits > 1, |me| {
                    me.with_erased_projections(ctx, erased, true, |me| me.continue_after_region(ctx, &nondup.k, info.no_fallthrough))
                })
            })();
            self.m.set_lctx(saved);
            let rhs = rhs?;
            // `joinRhs` is checked as part of the enclosing delayed join point body or of the whole `do` block.
            self.m.assign(rhs_id, rhs);
            let body = match body {
                Some(b) => b,
                None => self.postpone_do(ctx, body_k)?,
            };
            let body = self.m.instantiate_mvars(body);
            let jid = self.m.fvar_id(jp);
            if info.num_regular_exits > 1 {
                self.m.mk_let_fvars(&[jid], body, true)
            } else {
                let body = self.m.elim_mvar_deps(&[jid], body)?;
                let b = self.m.st().abstract_fvars(body, &[jid]);
                Ok(self.m.instantiate_beta_rev(b, &[rhs]))
            }
        })();
        self.m.set_lctx(lctx);
        r
    }

    /// `bindMutVarsFromTuple`: `k` with the variables `vars` bound to the components of the tuple fvar `tuple`.
    fn bind_mut_vars_from_tuple(&mut self, ctx: &DoCtx<C>, vars: &[Name], tuple: Expr, k: impl FnOnce(&mut Self) -> R<Expr>) -> R<Expr> {
        let tid = self.m.fvar_id(tuple);
        let d = self.m.fdecl(tid);
        let (tty, tn) = (d.ty, d.name);
        self.bind_mut_vars_from_tuple_expr(ctx, vars, tuple, tty, tn, k)
    }

    /// `bindMutVarsFromTupleExpr`: `k` with the variables `vars` bound to the components of `tuple : tuple_ty`.
    fn bind_mut_vars_from_tuple_expr(
        &mut self,
        ctx: &DoCtx<C>,
        vars: &[Name],
        tuple: Expr,
        tuple_ty: Expr,
        rest_name: Name,
        k: impl FnOnce(&mut Self) -> R<Expr>,
    ) -> R<Expr> {
        let lctx = self.m.lctx();
        let r = (|| {
            let mut lets = Vec::new();
            let mut t = tuple;
            let mut tty = tuple_ty;
            let mut rest = vars;
            loop {
                match rest {
                    [] => break,
                    [x] => {
                        let xf = self.m.push_local(*x, tty, Some(t), BI::Default, false);
                        self.register_mut_var_alias(ctx, *x)?;
                        lets.push(self.m.fvar_id(xf));
                        break;
                    }
                    [x, y] => {
                        let (fst, fty, snd, sty) = self.prod_fields(t, tty)?;
                        let xf = self.m.push_local(*x, fty, Some(fst), BI::Default, false);
                        let yf = self.m.push_local(*y, sty, Some(snd), BI::Default, false);
                        self.register_mut_var_alias(ctx, *x)?;
                        self.register_mut_var_alias(ctx, *y)?;
                        lets.extend([self.m.fvar_id(xf), self.m.fvar_id(yf)]);
                        break;
                    }
                    [x, xs @ ..] => {
                        let (fst, fty, snd, sty) = self.prod_fields(t, tty)?;
                        let xf = self.m.push_local(*x, fty, Some(fst), BI::Default, false);
                        self.register_mut_var_alias(ctx, *x)?;
                        let r = self.m.push_local(rest_name, sty, Some(snd), BI::Default, false);
                        lets.extend([self.m.fvar_id(xf), self.m.fvar_id(r)]);
                        t = r;
                        tty = sty;
                        rest = xs;
                    }
                }
            }
            let erased = ctx.muts.iter().filter(|v| v.erased && vars.contains(&v.name)).map(|v| &v.ident);
            let b = self.with_erased_projections(ctx, erased, false, k)?;
            let b = self.m.instantiate_mvars(b);
            self.m.mk_binding(false, &lets, b, true)
        })();
        self.m.set_lctx(lctx);
        r
    }

    /// `getProdFields`.
    fn prod_fields(&mut self, tuple: Expr, ty: Expr) -> R<(Expr, Expr, Expr, Expr)> {
        let ty = if matches!(self.m.st_ref().get(self.m.st_ref().app_fn(ty)), E::MVar(_)) { self.m.instantiate_mvars(ty) } else { ty };
        let prod = self.m.n("Prod");
        if !self.m.st_ref().is_app_of(ty, prod, 2) {
            return self.throw_msg(crate::md!["Internal error: Expected Prod, got ", tuple, " of type ", ty]);
        }
        let (f, args) = self.m.st_ref().app_args(ty);
        let E::Const(_, us) = self.m.st_ref().get(f) else { unreachable!() };
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        let (a, b) = (args[0], args[1]);
        let fst = self.mk_const_app("Prod.fst", &us, &[a, b, tuple]);
        let snd = self.mk_const_app("Prod.snd", &us, &[a, b, tuple]);
        Ok((fst, a, snd, b))
    }

    /// `mkProdMkN`: the tuple of `es` and its type, `PUnit.unit` at level `u` when there are none.
    fn mk_prod_mk_n(&mut self, es: &[Expr], u: Level) -> R<(Expr, Expr)> {
        let Some((&last, init)) = es.split_last() else {
            let l = self.m.st().lv.succ(u);
            return Ok((self.mk_const_app("PUnit.unit", &[l], &[]), self.mk_const_app("PUnit", &[l], &[])));
        };
        let mut tuple = last;
        let mut tty = self.m.infer(last)?;
        let mut u = self.dec_level_of(tty)?;
        for &e in init.iter().rev() {
            let t = self.m.infer(e)?;
            let u2 = self.dec_level_of(t)?;
            tuple = self.mk_const_app("Prod.mk", &[u2, u], &[t, tty, e, tuple]);
            tty = self.mk_const_app("Prod", &[u2, u], &[t, tty]);
            let mx = self.m.st().lv.max(u, u2);
            u = self.m.normalize_level(mx);
        }
        Ok((tuple, tty))
    }

    /// `mkProdN`: the tuple type of `ts`, `PUnit` at level `u` when there are none.
    fn mk_prod_n(&mut self, ts: &[Expr], u: Level) -> R<Expr> {
        let Some((&last, init)) = ts.split_last() else {
            let l = self.m.st().lv.succ(u);
            return Ok(self.mk_const_app("PUnit", &[l], &[]));
        };
        let mut tty = last;
        let mut u = self.dec_level_of(last)?;
        for &t in init.iter().rev() {
            let u2 = self.dec_level_of(t)?;
            tty = self.mk_const_app("Prod", &[u2, u], &[t, tty]);
            let mx = self.m.st().lv.max(u, u2);
            u = self.m.normalize_level(mx);
        }
        Ok(tty)
    }

    // Elements.

    /// `elabDoSeq`.
    fn elab_do_seq(&mut self, ctx: &DoCtx<C>, seq: &Syntax, dec: DoCont<C>, catch_postpone: bool) -> R<Expr> {
        let elems = self.do_elems(seq);
        if elems.is_empty() {
            return err("Empty array of `do` elements passed to `elabDoElems1`.");
        }
        let s = self.save_elab();
        match self.elab_do_elems(ctx, Rc::new(elems), dec.clone(), catch_postpone) {
            Err(ex) if ex.is_postpone() && catch_postpone => {
                self.restore_elab(&s);
                let seq = seq.clone();
                self.postpone_do(ctx, move |me, ctx| me.elab_do_seq(ctx, &seq, dec.clone(), true))
            }
            r => r,
        }
    }

    /// Lean's `getDoElems`.
    fn do_elems(&self, seq: &Syntax) -> Vec<Syntax> {
        let items = if seq.kind() == self.k.do_seq_bracketed {
            seq.arg(1)
        } else if seq.kind() == self.k.do_seq_indent {
            seq.arg(0)
        } else {
            return Vec::new();
        };
        items.args().iter().map(|i| i.arg(0)).collect()
    }

    /// `elabDoElems1`: each element continued by the next, the last by `dec`.
    fn elab_do_elems(&mut self, ctx: &DoCtx<C>, elems: Rc<Vec<Syntax>>, dec: DoCont<C>, catch_postpone: bool) -> R<Expr> {
        let r = self.fresh_user_name("__r");
        let unit = self.punit(ctx);
        self.elab_do_elems_from(ctx, elems, 0, dec, (r, unit), catch_postpone)
    }

    fn elab_do_elems_from(&mut self, ctx: &DoCtx<C>, elems: Rc<Vec<Syntax>>, mut i: usize, dec: DoCont<C>, unit: (Name, Expr), catch_postpone: bool) -> R<Expr> {
        enum BatchStep<C: Core> {
            Batched(DoCtx<C>),
            Done(Expr),
        }
        let make_next_dec = |elems: &Rc<Vec<Syntax>>, next_i: usize, dec: &DoCont<C>| {
            let elems = elems.clone();
            let dec = dec.clone();
            let k: DoK<C> = Rc::new(move |me: &mut Self, ctx: &DoCtx<C>| {
                me.elab_do_elems_from(ctx, elems.clone(), next_i, dec.clone(), unit, catch_postpone)
            });
            DoCont { name: unit.0, ty: unit.1, k, dup: false }
        };
        let mut cur_ctx = ctx.clone();
        let punit_unit = self.punit_unit(ctx);
        let unit_binder = (unit.0, unit.1, punit_unit);
        let mut batch_entries = Vec::new();
        let mut batch_binds = Vec::new();
        let outer_lctx = self.m.lctx();
        let mut outer_ref: Option<Syntax> = None;
        let mut batched_depth: usize = 0;
        let make_bind_fallback_cont = |id: Syntax, ety: Expr, mutable: bool, next_dec: DoCont<C>| {
            let x = id.ident_name().expect("do binder is an identifier");
            let k: DoK<C> = Rc::new(move |me: &mut Self, ctx: &DoCtx<C>| {
                let fvar = me.do_local(x)?;
                me.add_local_var_info(&id, fvar);
                let ctx = if mutable {
                    me.declare_mut_vars(ctx, std::slice::from_ref(&id), false)?
                } else {
                    ctx.clone()
                };
                me.continue_with_unit(&ctx, next_dec.clone())
            });
            DoCont { name: x, ty: ety, k, dup: false }
        };
        let mut res = (|| -> R<Expr> {
            let mut body = None;
            if cur_ctx.liveness == CodeLiveness::Alive {
                while i + 1 < elems.len() {
                    let el = elems[i].clone();
                    let Some(candidate) = self.batch_do_let_candidate(&cur_ctx, &el)? else {
                        break;
                    };
                    let step = self.with_do_elem_frame(&el, |me| {
                        if let Some(r) = me.expand_macro_reporting_deprecated(&el) {
                            let s = r?;
                            let next_dec = make_next_dec(&elems, i + 1, &dec);
                            let b = me.with_macro_expansion_info(&el, &s, |me| {
                                me.with_deprecation_context_for_do_elem(&el, next_dec, |me, dec| me.elab_do_elem(&cur_ctx, &s, dec, true))
                            })?;
                            return Ok(BatchStep::Done(b));
                        }
                        me.check_deprecated_syntax(&el)?;
                        let saved = me.save_elab();
                        let saved_lctx = me.m.lctx();
                        match me.elab_batch_do_let(&cur_ctx, &el, &candidate, unit_binder, &mut batch_entries) {
                            Ok(next_ctx) => Ok(BatchStep::Batched(next_ctx)),
                            Err(ex) if ex.is_postpone() && catch_postpone => {
                                me.restore_elab(&saved);
                                me.m.set_lctx(saved_lctx);
                                let scope = me.command_scope;
                                let stx = el.clone();
                                let next_dec = make_next_dec(&elems, i + 1, &dec);
                                let b = me.postpone_do(&cur_ctx, move |me, ctx| {
                                    me.with_macro_scope(scope, |me| {
                                        me.with_deprecation_context_for_do_elem(&stx, next_dec.clone(), |me, dec| me.elab_do_elem_core(ctx, &stx, dec, false))
                                    })
                                })?;
                                Ok(BatchStep::Done(b))
                            }
                            Err(ex) => {
                                me.m.set_lctx(saved_lctx);
                                Err(ex)
                            }
                        }
                    })?;
                    match step {
                        BatchStep::Batched(next_ctx) => {
                            // Keep each batched element's `withRef` and `withIncRecDepth` active across its
                            // continuation, matching stock `elabDoElem`.
                            if el.head_pos().is_some() {
                                let prev = self.replace_ref(el);
                                if outer_ref.is_none() {
                                    outer_ref = Some(prev);
                                }
                            }
                            self.m.inc_rec_depth()?;
                            batched_depth += 1;
                            cur_ctx = next_ctx;
                            i += 1;
                        }
                        BatchStep::Done(b) => {
                            body = Some(b);
                            break;
                        }
                    }
                }
                if batch_entries.is_empty() && body.is_none() {
                    while i + 1 < elems.len() {
                        let el = elems[i].clone();
                        let Some(candidate) = self.batch_do_bind_candidate(&cur_ctx, &el)? else {
                            break;
                        };
                        let step = self.with_do_elem_frame(&el, |me| {
                            if let Some(r) = me.expand_macro_reporting_deprecated(&el) {
                                let s = r?;
                                let next_dec = make_next_dec(&elems, i + 1, &dec);
                                let b = me.with_macro_expansion_info(&el, &s, |me| {
                                    me.with_deprecation_context_for_do_elem(&el, next_dec, |me, dec| me.elab_do_elem(&cur_ctx, &s, dec, true))
                                })?;
                                return Ok(BatchStep::Done(b));
                            }
                            me.check_deprecated_syntax(&el)?;
                            let saved = me.save_elab();
                            let saved_lctx = me.m.lctx();
                            match me.elab_batch_do_bind(&cur_ctx, &el, &candidate, unit_binder) {
                                Ok(elems::BatchBindStep::Batched(next_ctx, bind)) => {
                                    batch_binds.push(bind);
                                    Ok(BatchStep::Batched(next_ctx))
                                }
                                Ok(elems::BatchBindStep::PureFallback { ety, e, id, mutable }) => {
                                    let next_dec = make_next_dec(&elems, i + 1, &dec);
                                    let bind_dec = make_bind_fallback_cont(id, ety, mutable, next_dec);
                                    let b = me.mk_bind_unless_pure(&cur_ctx, bind_dec, e)?;
                                    Ok(BatchStep::Done(b))
                                }
                                Ok(elems::BatchBindStep::RhsPostponed { ety, id, mutable, rhs, rhs_scope }) => {
                                    let next_dec = make_next_dec(&elems, i + 1, &dec);
                                    let bind_dec = make_bind_fallback_cont(id, ety, mutable, next_dec);
                                    let b = me.postpone_do(&cur_ctx, move |me, ctx| {
                                        me.with_macro_scope(rhs_scope, |me| {
                                            me.with_deprecation_context_for_do_elem(&rhs, bind_dec.clone(), |me, dec| me.elab_do_elem_core(ctx, &rhs, dec, false))
                                        })
                                    })?;
                                    Ok(BatchStep::Done(b))
                                }
                                Err(ex) if ex.is_postpone() && catch_postpone => {
                                    me.restore_elab(&saved);
                                    me.m.set_lctx(saved_lctx);
                                    let scope = me.command_scope;
                                    let stx = el.clone();
                                    let next_dec = make_next_dec(&elems, i + 1, &dec);
                                    let b = me.postpone_do(&cur_ctx, move |me, ctx| {
                                        me.with_macro_scope(scope, |me| {
                                            me.with_deprecation_context_for_do_elem(&stx, next_dec.clone(), |me, dec| me.elab_do_elem_core(ctx, &stx, dec, false))
                                        })
                                    })?;
                                    Ok(BatchStep::Done(b))
                                }
                                Err(ex) => {
                                    me.m.set_lctx(saved_lctx);
                                    Err(ex)
                                }
                            }
                        })?;
                        match step {
                            BatchStep::Batched(next_ctx) => {
                                if el.head_pos().is_some() {
                                    let prev = self.replace_ref(el);
                                    if outer_ref.is_none() {
                                        outer_ref = Some(prev);
                                    }
                                }
                                // Match stock `elabDoElem`: one depth for `doLetArrow` and one for its `doExpr` rhs.
                                self.m.inc_rec_depth()?;
                                self.m.inc_rec_depth()?;
                                batched_depth += 2;
                                cur_ctx = next_ctx;
                                i += 1;
                            }
                            BatchStep::Done(b) => {
                                body = Some(b);
                                break;
                            }
                        }
                    }
                }
            }
            let body = match body {
                Some(b) => b,
                None => {
                    let el = elems[i].clone();
                    if i + 1 == elems.len() {
                        self.elab_do_elem(&cur_ctx, &el, dec, catch_postpone)?
                    } else {
                        let next_dec = make_next_dec(&elems, i + 1, &dec);
                        self.elab_do_elem(&cur_ctx, &el, next_dec, catch_postpone)?
                    }
                }
            };
            if !batch_entries.is_empty() {
                self.close_batch_do_lets(&batch_entries, body, punit_unit)
            } else if !batch_binds.is_empty() {
                self.close_batch_do_binds(&cur_ctx, batch_binds, body, punit_unit)
            } else {
                Ok(body)
            }
        })();
        for _ in 0..batched_depth {
            self.m.dec_rec_depth();
        }
        if let Some(prev) = outer_ref {
            if let Err(error) = self.retain_meta_traces().and_then(|()| self.log_refused_exponents()) {
                res = Err(error);
            }
            if let Err(ex) = &mut res && let Some(msg) = ex.message_mut() {
                msg.set_ref(&self.reference);
                if let Err(error) = self.bind_meta_message(msg) {
                    res = Err(error);
                }
            }
            self.replace_ref(prev);
        }
        self.m.set_lctx(outer_lctx);
        res
    }

    /// Close a run of batched `let x ← e` elements around `body`. When `body` and the bind arguments are
    /// metavariable-free and do not reference the synthetic `continueWithUnit` binders, abstracts all bound
    /// variables from `body` in one linear pass instead of `O(k²)` single-variable abstractions.
    fn close_batch_do_binds(
        &mut self,
        ctx: &DoCtx<C>,
        mut binds: Vec<elems::BatchDoBind>,
        mut body: Expr,
        punit_unit: Expr,
    ) -> R<Expr> {
        // First close the innermost `continueWithUnit` binder if a metavariable or reference depends on it
        // (continuing with the instantiated body to match `replaceFVarsM`'s `elimMVarDeps`), and try to
        // contract `e >>= pure` (matching `mk_bind_unless_pure`).
        let mut last_r_closed = false;
        if let Some(last) = binds.last() {
            let body_chk = self.m.instantiate_mvars(body);
            if self.m.st_ref().has_mvar(body_chk) || self.exprs_use_any_fvar(&[body_chk], &[last.r_id]) {
                self.m.set_lctx(last.lctx_with_r);
                body = self.replace_fvar_m(last.r_id, punit_unit, body)?;
                last_r_closed = true;
            } else {
                body = body_chk;
            }
            self.m.set_lctx(last.lctx_with_x);
            if self.is_pure_of_fvar(ctx, last.ety, last.id, body)? {
                body = last.e;
                binds.pop();
                last_r_closed = false;
            }
        }
        if binds.is_empty() {
            return Ok(body);
        }
        let last_idx = binds.len() - 1;
        if !last_r_closed {
            let body_chk = self.m.instantiate_mvars(body);
            if self.m.st_ref().has_mvar(body_chk) || self.exprs_use_any_fvar(&[body_chk], &[binds[last_idx].r_id]) {
                self.m.set_lctx(binds[last_idx].lctx_with_r);
                body = self.replace_fvar_m(binds[last_idx].r_id, punit_unit, body)?;
                last_r_closed = true;
            } else {
                body = body_chk;
            }
        }
        self.m.set_lctx(binds[last_idx].lctx_with_x);
        let last_body_ty = self.monad_app(ctx, binds[last_idx].kty)?;
        body = self.ensure_has_type(Some(last_body_ty), body)?;
        let body_inst = self.m.instantiate_mvars(body);

        let MonadInfo { m, u, v } = ctx.mi;
        let m_inst = self.m.instantiate_mvars(m);
        let can_batch_abs = binds.len() > 1
            && !self.m.st_ref().has_mvar(body_inst)
            && !self.m.st_ref().has_mvar(m_inst);

        let mut split = binds.len();
        if can_batch_abs {
            struct ResolvedBind {
                a: Expr,
                kty: Expr,
                e: Expr,
                inst: Expr,
                binder_ty: Expr,
            }
            let batch_saved = self.save_elab();
            let mut resolved_rev: Vec<ResolvedBind> = Vec::with_capacity(binds.len());
            let mut cur_ty = last_body_ty;
            let mut stop_at: Option<usize> = None;
            for j in (0..binds.len()).rev() {
                let saved = self.save_elab();
                self.m.set_lctx(binds[j].lctx_with_x);
                if j < last_idx {
                    let body_ty = self.monad_app(ctx, binds[j].kty)?;
                    if !self.m.is_def_eq(cur_ty, body_ty)? {
                        self.restore_elab(&saved);
                        stop_at = Some(j);
                        break;
                    }
                }
                let (a, e) = self.check_bind_lhs(ctx, binds[j].ety, binds[j].e)?;
                if a != binds[j].ety {
                    self.restore_elab(&saved);
                    stop_at = Some(j);
                    break;
                }
                let inst = self.synth_bind_inst(ctx)?;
                let a_i = self.m.instantiate_mvars(a);
                let kty_i = self.m.instantiate_mvars(binds[j].kty);
                let e_i = self.m.instantiate_mvars(e);
                let inst_i = self.m.instantiate_mvars(inst);
                // Match `MetavarContext.mkBinding` (`Lean/MetavarContext.lean`): call `headBeta` on the
                // local's type *before* instantiating metavariables so a type hole assigned to a
                // beta-redex is preserved without extra head-beta reduction.
                let raw_bty = self.m.fdecl(binds[j].id).ty;
                let beta_bty = self.m.st().head_beta(raw_bty);
                let binder_ty = self.m.instantiate_mvars(beta_bty);
                if self.m.st_ref().has_mvar(a_i)
                    || self.m.st_ref().has_mvar(kty_i)
                    || self.m.st_ref().has_mvar(e_i)
                    || self.m.st_ref().has_mvar(inst_i)
                    || self.m.st_ref().has_mvar(binder_ty)
                {
                    self.restore_elab(&saved);
                    stop_at = Some(j);
                    break;
                }
                cur_ty = self.m.st().app(m, binds[j].kty);
                resolved_rev.push(ResolvedBind {
                    a: a_i,
                    kty: kty_i,
                    e: e_i,
                    inst: inst_i,
                    binder_ty,
                });
            }
            let start = match stop_at {
                Some(j) => j + 1,
                None => 0,
            };
            if start < binds.len() {
                let r_ids: Vec<u32> = binds[start..].iter().map(|b| b.r_id).collect();
                let mut roots = Vec::with_capacity(resolved_rev.len() * 5 + 2);
                roots.push(body_inst);
                roots.push(m_inst);
                for r in &resolved_rev {
                    roots.extend([r.a, r.kty, r.e, r.inst, r.binder_ty]);
                }
                if !self.exprs_use_any_fvar(&roots, &r_ids) {
                    // Match `mk_bind_app` -> `do_arrow` (`mkArrow` -> `mkFreshBinderName`), which consumes one
                    // macro scope per emitted `Bind.bind`.
                    for _ in 0..resolved_rev.len() {
                        self.fresh_macro_scope();
                    }
                    resolved_rev.reverse();
                    let xs: Vec<u32> = binds[start..].iter().map(|b| b.id).collect();
                    let mut acc = self.m.st().abstract_fvars(body_inst, &xs);
                    for idx in (0..xs.len()).rev() {
                        let b = &binds[start + idx];
                        let r = &resolved_rev[idx];
                        let prefix = &xs[..idx];
                        let ty_abs = self.m.st().abstract_fvars(r.binder_ty, prefix);
                        let lam = self.m.st().lam(b.name, BI::Default, ty_abs, acc);
                        let m_abs = self.m.st().abstract_fvars(m_inst, prefix);
                        let inst_abs = self.m.st().abstract_fvars(r.inst, prefix);
                        let a_abs = self.m.st().abstract_fvars(r.a, prefix);
                        let kty_abs = self.m.st().abstract_fvars(r.kty, prefix);
                        let e_abs = self.m.st().abstract_fvars(r.e, prefix);
                        acc = self.mk_const_app("Bind.bind", &[u, v], &[m_abs, inst_abs, a_abs, kty_abs, e_abs, lam]);
                    }
                    body = acc;
                    split = start;
                } else {
                    self.restore_elab(&batch_saved);
                }
            }
        }

        for j in (0..split).rev() {
            let b = &binds[j];
            if j < last_idx || !last_r_closed {
                self.m.set_lctx(b.lctx_with_r);
                body = self.replace_fvar_m(b.r_id, punit_unit, body)?;
            }
            self.m.set_lctx(b.lctx_with_x);
            let body_ty = self.monad_app(ctx, b.kty)?;
            if j < last_idx {
                body = self.ensure_has_type(Some(body_ty), body)?;
            }
            let xf = self.m.st().fvar(b.id);
            let body_inst = self.m.instantiate_mvars(body);
            let declares_let_rec = self.let_recs_to_lift.len() != b.num_let_recs;
            let k = self.mk_lambda_fvars_lazily(&[xf], body_inst, body_ty, declares_let_rec)?;
            body = self.mk_bind_app(ctx, b.ety, b.kty, b.e, k)?;
        }
        Ok(body)
    }

    /// Run `f` inside one `do` element's frame: trace, heartbeat tick, syntax ref, recursion depth, and macro scope.
    pub(super) fn with_do_elem_frame<T>(&mut self, stx: &Syntax, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        if self.m.opts().trace_elab_do_step {
            self.capture_trace("Elab.do.step", &[
                crate::elab::lean_meta::traces::Part::Text("do element: "),
                crate::elab::lean_meta::traces::Part::Syntax(stx),
            ])?;
        }
        if !self.m.tick() {
            return Err(self.m.limit_error("do element elaborator"));
        }
        self.with_ref(stx, |me| me.with_inc_rec_depth(|me| {
            let scope = me.fresh_macro_scope();
            me.with_macro_scope(scope, f)
        }))
    }

    /// `elabDoElem`: the element's macro expanded, its nested actions lifted, then its elaborator.
    fn elab_do_elem(&mut self, ctx: &DoCtx<C>, stx: &Syntax, dec: DoCont<C>, catch_postpone: bool) -> R<Expr> {
        self.with_do_elem_frame(stx, |me| match ctx.liveness {
            CodeLiveness::DeadSyntactically => {
                me.log_at(stx, super::log::Severity::Warning, "This `do` element and its control-flow region are dead code. Consider removing it.".into())?;
                let ty = me.monad_app(ctx, ctx.block_ty)?;
                let goal = me.m.new_mvar(ty, MKind::Natural);
                let name = me.m.n("deadCode");
                let id = me.mvar_id(goal);
                me.m.set_mvar_user_name(id, name);
                Ok(goal)
            }
            CodeLiveness::DeadSemantically => {
                me.log_at(stx, super::log::Severity::Warning, "This `do` element and its control-flow region are dead code. Consider refactoring your code to remove it.".into())?;
                let live = DoCtx { liveness: CodeLiveness::Alive, ..ctx.clone() };
                me.elab_live_do_elem(&live, stx, dec, catch_postpone)
            }
            CodeLiveness::Alive => me.elab_live_do_elem(ctx, stx, dec, catch_postpone),
        })
    }

    fn elab_live_do_elem(&mut self, ctx: &DoCtx<C>, stx: &Syntax, dec: DoCont<C>, catch_postpone: bool) -> R<Expr> {
        if let Some(r) = self.expand_macro_reporting_deprecated(stx) {
            let s = r?;
            return self.with_macro_expansion_info(stx, &s, |me| {
                me.with_deprecation_context_for_do_elem(stx, dec, |me, dec| me.elab_do_elem(ctx, &s, dec, true))
            });
        }
        let (mut lifted, stx) = self.expand_nested_actions(stx)?;
        if !lifted.is_empty() {
            lifted.push(stx);
            return self.elab_do_elems(ctx, Rc::new(lifted), dec, true);
        }
        // After `expandNestedActions`, as syntax with nested actions is elaborated again without them.
        self.check_deprecated_syntax(&stx)?;
        let s = self.save_elab();
        let result = self.with_deprecation_context_for_do_elem(&stx, dec.clone(), |me, dec| me.elab_do_elem_core(ctx, &stx, dec, catch_postpone));
        if crate::tactic_dump::enabled() && let Ok(value) = result {
            let expected = self.monad_app(ctx, ctx.block_ty)?;
            crate::tactic_dump::do_term(self, &stx, expected, value);
        }
        match result {
            Err(ex) if ex.is_postpone() && catch_postpone => {
                self.restore_elab(&s);
                let scope = self.command_scope;
                self.postpone_do(ctx, move |me, ctx| {
                    me.with_macro_scope(scope, |me| {
                        me.with_deprecation_context_for_do_elem(&stx, dec.clone(), |me, dec| me.elab_do_elem_core(ctx, &stx, dec, false))
                    })
                })
            }
            r => r,
        }
    }

    /// `withDeprecationContextForDoElem`: `f` elaborating the `do` element `stx` or its expansion, followed by `dec`,
    /// like `withDeprecationContextForSyntax stx`. The rest of the block (`dec`'s continuation) is not part of `stx`,
    /// so it is elaborated with the current deprecation checks.
    fn with_deprecation_context_for_do_elem(&mut self, stx: &Syntax, dec: DoCont<C>, f: impl FnOnce(&mut Self, DoCont<C>) -> R<Expr>) -> R<Expr> {
        if !self.syntax_is_deprecated(stx.kind())? {
            return f(self, dec);
        }
        let check = self.check_deprecated;
        let rest = dec.k.clone();
        let k: DoK<C> = Rc::new(move |me: &mut Self, ctx: &DoCtx<C>| {
            let outer = std::mem::replace(&mut me.check_deprecated, check);
            let r = rest(me, ctx);
            me.check_deprecated = outer;
            r
        });
        self.with_deprecated_syntax_context(true, |me| f(me, DoCont { k, ..dec }))
    }

    // Nested actions.

    /// Lean's `expandNestedActions`: the `let x ← e` elements of the nested actions `(← e)` of `stx`, and `stx` with
    /// them replaced by their variables.
    fn expand_nested_actions(&mut self, stx: &Syntax) -> R<(Vec<Syntax>, Syntax)> {
        if !self.has_nested_actions(stx) {
            return Ok((Vec::new(), stx.clone()));
        }
        let base = self.macro_scoped("__do_lift");
        let mut lifts = Vec::new();
        let s = self.expand_nested_actions_aux(base, false, false, stx, &mut lifts)?;
        Ok((lifts, s))
    }

    /// `liftNestedActionDelimiter`.
    fn nested_action_delimiter(&self, k: Name) -> bool {
        let kk = &self.k;
        [kk.term_do, kk.do_seq_indent, kk.do_seq_bracketed, kk.term_return, kk.term_unless, kk.term_try, kk.term_for].contains(&k)
    }

    /// `hasNestedActionsToLift`.
    fn has_nested_actions(&self, stx: &Syntax) -> bool {
        let Node::Node(k, args) = &*stx.0 else { return false };
        if self.nested_action_delimiter(*k) {
            return false;
        }
        if *k == self.k.nested_action {
            return true;
        }
        if *k == self.k.term_if_then_else || *k == self.k.term_dep_if_then_else {
            return args.len() >= 2 && self.has_nested_actions(&args[1]);
        }
        args.iter().any(|a| self.has_nested_actions(a))
    }

    pub(in crate::elab) fn is_quot(&self, stx: &Syntax) -> bool {
        let k = stx.kind();
        k == self.k.dynamic_quot || matches!(self.m.st_ref().names.part(k), Part::Str(s) if self.m.st_ref().names.sym_str(s) == "quot")
    }

    pub(super) fn is_antiquot(&self, stx: &Syntax) -> bool {
        matches!(&*stx.0, Node::Node(..)) && matches!(self.m.st_ref().names.part(stx.kind()), Part::Str(s) if self.m.st_ref().names.sym_str(s) == "antiquot")
    }

    /// `nestedActionForbiddenBinder`.
    fn nested_action_forbidden_binder(&self, stx: &Syntax) -> bool {
        let k = stx.kind();
        let kk = &self.k;
        if [kk.fun_, kk.match_alts, kk.do_let_rec, kk.letrec].contains(&k) {
            return true;
        }
        if k == kk.let_decl {
            let d = stx.arg(0);
            return d.kind() == kk.let_eqns_decl || d.kind() == kk.let_id_decl && d.arg(1).nargs() > 0;
        }
        false
    }

    /// `expandNestedActionsAux`.
    fn expand_nested_actions_aux(&mut self, base: Name, in_quot: bool, in_binder: bool, stx: &Syntax, lifts: &mut Vec<Syntax>) -> R<Syntax> {
        let Node::Node(k, args) = &*stx.0 else { return Ok(stx.clone()) };
        let k = *k;
        if k == self.k.choice {
            let mut alts = Vec::with_capacity(args.len());
            let mut first: Option<Vec<Syntax>> = None;
            let mut agree = true;
            for a in args {
                let mut ls = Vec::new();
                alts.push(self.expand_nested_actions_aux(base, in_quot, in_binder, a, &mut ls)?);
                if let Some(first) = &first {
                    agree &= first.len() == ls.len() && first.iter().zip(&ls).all(|(a, b)| a.struct_eq(b));
                } else {
                    first = Some(ls);
                }
            }
            if !agree {
                use crate::meta::msg_data::MsgData;
                return self.with_ref(stx, |me| me.throw_msg(crate::md![
                    "Cannot lift nested action `", MsgData::Syntax(stx.clone()), "` over inconsistent syntax variants.\nConsider lifting out the binding manually."
                ]));
            }
            lifts.extend(first.unwrap_or_default());
            return Ok(Syntax::with_info(Node::Node(k, alts), stx.1));
        }
        if self.nested_action_delimiter(k) {
            return Ok(stx.clone());
        }
        let quot = self.is_quot(stx);
        let in_antiquot = self.is_antiquot(stx) && stx.arg(1).nargs() == 0;
        if args.len() >= 2 && (k == self.k.term_if_then_else || k == self.k.term_dep_if_then_else) {
            let a1 = self.expand_nested_actions_aux(base, in_quot && !in_antiquot || quot, in_binder, &args[1], lifts)?;
            let mut args = args.clone();
            args[1] = a1;
            return Ok(Syntax::with_info(Node::Node(k, args), stx.1));
        }
        if k == self.k.nested_action && !in_quot {
            self.fresh_macro_scope();
            if in_binder {
                use crate::meta::msg_data::MsgData;
                return self.with_ref(stx, |me| me.throw_msg(crate::md![
                    "Cannot lift nested action `", MsgData::Syntax(stx.clone()), "` over a binder.\nThis error usually happens when you are trying to lift a method nested in a `fun`, `let`, or `match`-alternative, and it can often be fixed by adding a missing `do`."
                ]));
            }
            let arg = self.expand_nested_actions_aux(base, in_quot, in_binder, &stx.arg(1), lifts)?;
            let act = if self.is_do_elem(&arg)? { arg } else { Syntax::node(self.k.do_expr, vec![arg]) };
            let id = self.m.st().names.num(base, lifts.len() as u64);
            let id = Syntax::with_info(Node::Ident(id, vec![]), self.get_ref().synth_info());
            lifts.push(self.do_let_arrow(id.clone(), act));
            return Ok(id);
        }
        let in_binder = in_binder || !in_quot && self.nested_action_forbidden_binder(stx);
        let in_quot = in_quot && !in_antiquot || quot;
        let args = args.iter().map(|a| self.expand_nested_actions_aux(base, in_quot, in_binder, a, lifts)).collect::<R<Vec<_>>>()?;
        Ok(Syntax::with_info(Node::Node(k, args), stx.1))
    }

    /// Whether `stx` is a `do` element.
    fn is_do_elem(&mut self, stx: &Syntax) -> R<bool> {
        let category = self.k.do_elem_category;
        let kind = stx.kind_in(&mut self.m.st().names);
        if let Some(view) = &self.parser_view {
            return Ok(view.scope.cats.get(&category).is_some_and(|cat| cat.decls.contains_key(&kind)));
        }
        self.imported_parser_category_contains(category, kind)
    }

    // Syntax.

    fn do_hole(&self) -> Syntax {
        Syntax::node(self.k.hole, vec![Syntax::atom("_")])
    }

    fn null(&self, xs: Vec<Syntax>) -> Syntax {
        Syntax::node(self.k.null, xs)
    }

    /// `let x ← act`.
    fn do_let_arrow(&self, x: Syntax, act: Syntax) -> Syntax {
        let decl = Syntax::node(self.k.do_id_decl, vec![x, self.null(vec![]), Syntax::atom("←"), act]);
        Syntax::node(self.k.do_let_arrow, vec![Syntax::atom("let"), self.null(vec![]), self.empty_let_config(), decl])
    }

    pub(in crate::elab) fn empty_let_config(&self) -> Syntax {
        Syntax::node(self.k.let_config, vec![self.null(vec![])])
    }

    /// A `doSeq` of the elements `xs`.
    fn do_seq(&self, xs: Vec<Syntax>) -> Syntax {
        let items = xs.into_iter().map(|x| Syntax::node(self.k.do_seq_item, vec![x, self.null(vec![])])).collect();
        Syntax::node(self.k.do_seq_indent, vec![self.null(items)])
    }

    /// `(e : t)`.
    fn type_ascription(&self, e: Syntax, t: Syntax) -> Syntax {
        Syntax::node(self.k.type_ascription, vec![Syntax::atom("("), e, Syntax::atom(":"), self.null(vec![t]), Syntax::atom(")")])
    }

    /// `let_mvar% ?m := c; wait_if_type_mvar% ?m; body ?m`, the expansion of a `do` block's `let` pattern.
    fn let_mvar_wait(&mut self, c: Syntax, body: impl FnOnce(&mut Self, Syntax) -> Syntax) -> Syntax {
        let m = self.fresh_user_name("m");
        let hole = Syntax::node(self.k.synthetic_hole, vec![Syntax::atom("?"), Syntax::ident(m)]);
        // `Lean.withRef c `(?m)`: the metavariable the body mentions is at `c`.
        let b = body(self, hole.with_ref_info(c.synth_info()));
        let wait = Syntax::node(self.k.wait_if_type_mvar, vec![Syntax::atom("wait_if_type_mvar%"), Syntax::atom("?"), Syntax::ident(m), Syntax::atom(";"), b]);
        Syntax::node(self.k.let_mvar, vec![Syntax::atom("let_mvar%"), Syntax::atom("?"), Syntax::ident(m), Syntax::atom(":="), c, Syntax::atom(";"), wait])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{env::{Env, Store}, meta::Meta};

    #[test]
    fn nested_action_choices_compare_the_lifted_actions() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::new(vec![]), Default::default()));
        let nested = |v: &str| Syntax::node(el.k.nested_action, vec![Syntax::atom("←"), Syntax::atom(v)]);
        let a = nested("a");
        let b = nested("b");
        let span = crate::syntax::Info::Orig { lead: 0, pos: 1, end: 8, trail: 9 };
        let agree = Syntax::with_info(Node::Node(el.k.choice, vec![a.clone(), a.clone()]), span);
        let (lifts, result) = el.expand_nested_actions(&agree).unwrap();
        assert_eq!(lifts.len(), 1);
        assert_eq!(result.1, span);
        assert!(result.arg(0).struct_eq(&result.arg(1)));
        let disagree = Syntax::with_info(Node::Node(el.k.choice, vec![a.clone(), b.clone()]), span);
        let ex = el.expand_nested_actions(&disagree).unwrap_err();
        assert!(ex.error_msg().is_some_and(|msg| msg.native_text().contains("inconsistent syntax variants")));

        let forbidden = Syntax::node(el.k.fun_, vec![a.clone()]);
        let choices = Syntax::with_info(Node::Node(el.k.choice, vec![a, b, forbidden]), span);
        let ex = el.expand_nested_actions(&choices).unwrap_err();
        assert!(ex.error_msg().is_some_and(|msg| msg.native_text().contains("over a binder")));
    }

    #[test]
    #[ignore = "requires LEAP_TEST_SNAPSHOT and LEAP_LEAN_PATH with LeapMeta"]
    fn preparsed_nested_actions_use_the_imported_do_elem_category() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            crate::elab::lean_meta::set_imports(&["Lean".into()]);
            let snapshot = std::env::var("LEAP_TEST_SNAPSHOT").expect("an imported declaration snapshot");
            let mut m = crate::load(&snapshot);
            m.modules = Some(crate::modules::Modules::load(std::path::Path::new(&snapshot), &mut m.st.names, &m.env));
            let mut el = Elab::new(m);
            // Elaborate as a module of the snapshot whose closure has the `doElem` parsers: without a module, Lean code
            // sees the entries of every module the meta layer loaded, `Std.Time.Notation`'s too, whose constants a
            // project's snapshot need not have.
            let module = el.m.n("Lean.Elab.Do");
            el.m.enter_module(module);
            let (view, order) = (el.m.module_view(), el.m.module_import_order());
            crate::elab::lean_meta::enter_module(&el, &view, &order);
            el.module = module;
            assert!(el.parser_view.is_none());
            let do_expr = Syntax::node(el.k.do_expr, vec![Syntax::ident(el.m.n("act"))]);
            let term = Syntax::ident(el.m.n("act"));
            for argument in [do_expr.clone(), term] {
                let nested = Syntax::node(el.k.nested_action, vec![Syntax::atom("←"), argument]);
                let (lifts, _) = el.expand_nested_actions(&nested).unwrap();
                let [binding] = lifts.as_slice() else { panic!("expected one lifted action") };
                assert!(binding.arg(3).arg(3).struct_eq(&do_expr));
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    fn join_point_rhs_cannot_capture_an_out_of_scope_local() {
        let mut m = Meta::new(Store::empty(), Env::new(vec![]), Default::default());
        let prop = m.st.prop();
        let arrow = m.st.pi(Name::ANON, BI::Default, prop, prop);
        let monad = m.push_local_raw(Name::ANON, arrow, None, BI::Default);
        let lctx = m.lctx();
        let escaped_name = m.n("escaped");
        let escaped = m.push_local_raw(escaped_name, prop, None, BI::Default);
        m.set_lctx(lctx);

        let mut el = Elab::new(m);
        let level = LevelStore::ZERO;
        let ctx = DoCtx {
            mi: MonadInfo { m: monad, u: level, v: level },
            liveness: CodeLiveness::Alive,
            muts: Rc::default(),
            block_ty: prop,
            ops: None,
            control_info_cache: ControlInfoCache::default(),
            ci: Rc::new(ContInfo {
                ret: ReturnCont { ty: prop, k: Rc::new(|_, _, value| Ok(value)) },
                brk: None,
                cont: None,
            }),
        };
        let mv = el.m.new_mvar(arrow, MKind::Natural);
        let escaped_app = el.m.st().app(mv, escaped);
        let dec = DoCont { name: el.m.n("__r"), ty: prop, k: Rc::new(move |_, _| Ok(escaped_app)), dup: false };
        let multi_exit = ControlInfo { num_regular_exits: 2, ..ControlInfo::pure() };
        let result = el.with_duplicable_cont(&ctx, dec, &multi_exit, Rc::new(move |_, _, _| Ok(prop)));
        assert!(result.as_ref().err().and_then(Ex::error_msg).is_some_and(|msg| msg.native_text().contains("is not in scope in")));
        assert_eq!(el.m.lctx(), lctx);
    }

    #[test]
    fn zeta_scope_closure_preserves_assignment_application_boundaries() {
        let mut m = Meta::new(Store::empty(), Env::new(vec![]), Default::default());
        let prop = m.st.prop();
        let p = m.push_local_raw(Name::ANON, prop, None, BI::Default);
        let q = m.push_local_raw(Name::ANON, prop, None, BI::Default);
        let arrow = m.st.pi(Name::ANON, BI::Default, prop, prop);
        let binary = m.st.pi(Name::ANON, BI::Default, prop, arrow);
        let f = m.new_mvar(binary, MKind::Natural);
        let E::MVar(fid) = m.st.get(f) else { unreachable!() };
        let one = m.st.bvar(1);
        let body = m.st.lam(Name::ANON, BI::Default, prop, one);
        let choose_first = m.st.lam(Name::ANON, BI::Default, prop, body);
        m.assign(fid, choose_first);
        let g = m.new_mvar(arrow, MKind::Natural);
        let E::MVar(gid) = m.st.get(g) else { unreachable!() };
        let partial = m.st.app(f, p);
        m.assign(gid, partial);
        let call = m.st.app(g, q);
        let lambda = m.st.lam(Name::ANON, BI::Default, prop, p);
        let expected = m.st.app(lambda, q);
        let mut e = Elab::new(m);
        let result = e.map_let_decl_zeta(Name::ANON, prop, p, |_| Ok(call)).unwrap();
        assert_eq!(result, expected);
    }
}
