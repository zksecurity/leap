//! Lean's `BuiltinDo` elements other than `for`, `match` and `try`: expressions, `let`s and reassignments, `if`,
//! `unless`, the jumps and the debugging elements.
use super::super::Elab;
use super::super::binders::LetConfig;
use super::{DoCont, DoCtx, DoK, MutVar};
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{R, err};
use crate::name::Name;
use crate::syntax::{Node, Syntax};
use std::rc::Rc;

/// Lean's `LetOrReassign`.
#[derive(Clone, Copy, PartialEq)]
enum LetKind {
    Let { mutable: bool, erased: bool },
    Have,
    Reassign,
}

pub(super) struct BatchDoLet {
    kind: LetKind,
    raw_decl: Syntax,
    vars: Vec<Syntax>,
}

/// One batched `let`/`have`/reassignment entry plus the synthetic `continueWithUnit` binder
/// (`__r : PUnit := PUnit.unit`) pushed into `lctx` before the following element.
pub(super) struct BatchDoLetEntry {
    pub(super) x_id: u32,
    pub(super) r_id: u32,
    pub(super) lctx_with_x: crate::meta::Ctx,
    pub(super) lctx_with_r: crate::meta::Ctx,
}

pub(super) struct BatchDoBindCandidate {
    mutable: bool,
    id: Syntax,
    ty: Option<Syntax>,
    rhs: Syntax,
}

pub(super) struct BatchDoBind {
    pub(super) id: u32,
    pub(super) r_id: u32,
    pub(super) name: Name,
    pub(super) ety: Expr,
    pub(super) kty: Expr,
    pub(super) e: Expr,
    pub(super) lctx_with_x: crate::meta::Ctx,
    pub(super) lctx_with_r: crate::meta::Ctx,
    pub(super) num_let_recs: usize,
}

pub(super) enum BatchBindStep<C: Core> {
    Batched(DoCtx<C>, BatchDoBind),
    PureFallback { ety: Expr, e: Expr, id: Syntax, mutable: bool },
    RhsPostponed { ety: Expr, id: Syntax, mutable: bool, rhs: Syntax, rhs_scope: u64 },
}

impl<C: Core> Elab<C> {
    /// The elaborator of the `do` element `stx` (Lean's `doElemElabAttribute` entries).
    pub(super) fn elab_do_elem_core(&mut self, ctx: &DoCtx<C>, stx: &Syntax, dec: DoCont<C>, catch_postpone: bool) -> R<Expr> {
        if self.do_elem_overrides_builtin(stx.kind())? {
            return self.registered_do_elem(ctx, stx, dec, 0, true, catch_postpone);
        }
        self.elab_native_do_elem(ctx, stx, dec, 0, catch_postpone)
    }

    pub(in crate::elab) fn elab_native_do_elem(&mut self, ctx: &DoCtx<C>, stx: &Syntax, dec: DoCont<C>,
        index: usize, catch_postpone: bool,
    ) -> R<Expr> {
        let k = stx.kind();
        let kk = &self.k;
        if k == kk.do_expr {
            return self.elab_do_expr(ctx, stx, dec);
        }
        if k == kk.do_nested {
            return self.elab_do_seq(ctx, &stx.arg(1), dec, true);
        }
        if k == kk.do_let {
            let mutable = stx.arg(1).nargs() > 0;
            let cfg = self.do_let_config(&stx.arg(2), mutable, false)?;
            return self.elab_do_let_or_reassign(ctx, cfg, LetKind::Let { mutable, erased: false }, &stx.arg(3), &stx.arg(0), dec);
        }
        if k == kk.do_erased {
            let mutable = stx.arg(1).nargs() > 0;
            let id_decl = Syntax::node(self.k.let_id_decl, stx.arg(2).args().to_vec());
            let decl = Syntax::node(self.k.let_decl, vec![id_decl]);
            return self.elab_do_let_or_reassign(ctx, LetConfig::default(), LetKind::Let { mutable, erased: true }, &decl, &stx.arg(0), dec);
        }
        if k == kk.do_have {
            let cfg = self.do_let_config(&stx.arg(1), false, true)?;
            return self.elab_do_let_or_reassign(ctx, cfg, LetKind::Have, &stx.arg(2), &stx.arg(0), dec);
        }
        if k == kk.do_reassign {
            let d = stx.arg(0);
            let (d, reference) = if d.kind() == self.k.let_id_decl_no_binders {
                (Syntax::node(self.k.let_id_decl, d.args().to_vec()), d.arg(3))
            } else {
                (d.clone(), d)
            };
            let decl = Syntax::node(self.k.let_decl, vec![d]);
            return self.elab_do_let_or_reassign(ctx, LetConfig::default(), LetKind::Reassign, &decl, &reference, dec);
        }
        if k == kk.do_let_arrow {
            let cfg = self.do_let_config(&stx.arg(2), stx.arg(1).nargs() > 0, false)?;
            if cfg.nondep || cfg.used_only || cfg.zeta || cfg.eq.is_some() {
                return self.with_ref(&stx.arg(2), |_| err("configuration options are not supported with `←`"));
            }
            return self.elab_do_let_arrow(ctx, stx.arg(1).nargs() > 0, &stx.arg(3), &stx.arg(0), dec);
        }
        if k == kk.do_reassign_arrow {
            return self.elab_do_reassign_arrow(ctx, &stx.arg(0), dec);
        }
        if k == kk.do_let_else {
            return self.elab_do_let_else(ctx, stx, dec);
        }
        if k == kk.do_let_rec {
            return self.elab_do_let_rec(ctx, stx, dec);
        }
        if k == kk.do_if {
            let expanded = matches!(stx.args(), [if_kw, cond, then_kw, _, else_ifs, otherwise]
                if if_kw.atom_val() == Some("if") && then_kw.atom_val() == Some("then")
                    && cond.kind() == kk.do_if_prop && else_ifs.nargs() == 0
                    && matches!(otherwise.args(), [else_kw, _] if else_kw.atom_val() == Some("else")));
            if expanded {
                return self.elab_do_if(ctx, stx, dec);
            }
            return self.registered_do_elem(ctx, stx, dec, index + 1, true, catch_postpone);
        }
        if k == kk.do_unless {
            // `if cond then skip else body`.
            let cond = Syntax::node(self.k.do_if_prop, vec![self.null(vec![]), stx.arg(1)]);
            let token = Syntax::with_info(Node::Atom("skip".into()), stx.arg(0).1);
            let skip = Syntax::node(self.k.do_skip, vec![token]);
            let then = self.do_seq(vec![skip]);
            let els = self.null(vec![Syntax::atom("else"), stx.arg(3)]);
            let s = Syntax::node(self.k.do_if, vec![Syntax::atom("if"), cond, Syntax::atom("then"), then, self.null(vec![]), els]);
            return self.elab_do_elem(ctx, &s, dec, true);
        }
        if k == kk.do_assertion {
            return self.elab_do_assertion(ctx, stx, dec);
        }
        if k == kk.do_skip {
            let dec = self.ensure_unit_at(ctx, dec, &stx.arg(0))?;
            return self.continue_with_unit(ctx, dec);
        }
        if k == kk.do_return {
            let ret = ctx.ci.ret.clone();
            let e = if stx.arg(1).nargs() == 0 {
                let u = self.punit_unit(ctx);
                self.ensure_has_type(Some(ret.ty), u)?
            } else {
                self.elab_ensuring(&stx.arg(1).arg(0), Some(ret.ty))?
            };
            self.elab_as_syntactically_dead(ctx, dec)?;
            return (ret.k)(self, ctx, e);
        }
        if k == kk.do_break {
            let Some(b) = ctx.ci.brk.clone() else { return err("`break` must be nested inside a loop") };
            self.elab_as_syntactically_dead(ctx, dec)?;
            return b(self, ctx);
        }
        if k == kk.do_continue {
            let Some(c) = ctx.ci.cont.clone() else { return err("`continue` must be nested inside a loop") };
            self.elab_as_syntactically_dead(ctx, dec)?;
            return c(self, ctx);
        }
        if k == kk.do_for {
            return self.elab_do_for(ctx, stx, dec);
        }
        if k == kk.do_match {
            return self.elab_do_match(ctx, stx, dec);
        }
        if k == kk.do_try {
            return self.elab_do_try(ctx, stx, dec);
        }
        if k == kk.do_match_expr {
            return self.elab_do_match_expr(ctx, stx, dec);
        }
        if k == kk.do_repeat {
            return self.elab_do_repeat(ctx, stx, dec);
        }
        // `elabDoDbgTrace`, `elabDoAssert`, `elabDoDebugAssert`: the term `dbg_trace msg; body` (`assert! c; body`,
        // `debug_assert! c; body`) at the block's monad, its body the rest of the block with a unit result.
        let term_kind = if k == kk.do_dbg_trace {
            Some((kk.term_dbg_trace, "dbg_trace"))
        } else if k == kk.do_assert {
            Some((kk.term_assert, "assert!"))
        } else if k == kk.do_debug_assert {
            Some((kk.term_debug_assert, "debug_assert!"))
        } else {
            None
        };
        if let Some((tk, kw)) = term_kind {
            let mg = self.monad_app(ctx, ctx.block_ty)?;
            let dec = self.ensure_unit_at(ctx, dec, &stx.arg(0))?;
            return self.with_fixed_scope(|me| {
                let body = me.do_elab_to_syntax(ctx, move |me, ctx, _| me.continue_with_unit(ctx, dec.clone()));
                let term = Syntax::with_info(crate::syntax::Node::Node(tk, vec![Syntax::atom(kw), stx.arg(1), Syntax::atom(";"), body]), stx.synth_info());
                me.elab(&term, Some(mg))
            });
        }
        self.registered_do_elem(ctx, stx, dec, index, false, catch_postpone)
    }

    /// `elabDoExpr`: `e >>= dec`.
    fn elab_do_expr(&mut self, ctx: &DoCtx<C>, stx: &Syntax, dec: DoCont<C>) -> R<Expr> {
        let term = stx.arg(0);
        if let Some(arg) = self.match_do_forward(&term) {
            return self.elab_do_forward(ctx, dec, arg);
        }
        let ma = self.monad_app(ctx, dec.ty)?;
        let e = self.elab_ensuring(&term, Some(ma))?;
        self.mk_bind_unless_pure(ctx, dec, e)
    }

    /// `mkLetConfig`, with the restrictions of `getLetConfigAndCheckMut` and `checkLetConfigInDo`.
    fn do_let_config(&mut self, stx: &Syntax, mutable: bool, nondep: bool) -> R<LetConfig> {
        if mutable && stx.arg(0).nargs() != 0 {
            return self.with_ref(stx, |_| err("configuration options are not allowed with `let mut`"));
        }
        let cfg = self.mk_let_config(stx, LetConfig { nondep, ..Default::default() });
        if cfg.postpone_value { return err("`+postponeValue` is not supported in `do` blocks"); }
        if cfg.generalize { return err("`+generalize` is not supported in `do` blocks"); }
        Ok(cfg)
    }

    pub(super) fn find_mut_var(ctx: &DoCtx<C>, n: Name) -> Option<&MutVar> {
        ctx.muts.iter().rev().find(|v| v.name == n)
    }

    /// `checkMutVarsForShadowing`.
    pub(super) fn check_mut_shadowing(&mut self, ctx: &DoCtx<C>, vars: &[Syntax]) -> R<()> {
        for id in vars {
            let x = id.get_id();
            if Self::find_mut_var(ctx, x).is_some() {
                let name = self.m.st_ref().names.erase_macro_scopes(x);
                return self.with_ref(id, |me| err(format!("mutable variable `{}` cannot be shadowed", me.m.st_ref().names.display(name))));
            }
        }
        Ok(())
    }

    /// `throwUnlessMutVarsDeclared`.
    fn check_mut_declared(&mut self, ctx: &DoCtx<C>, vars: &[Syntax]) -> R<()> {
        for id in vars {
            let x = id.get_id();
            if Self::find_mut_var(ctx, x).is_none() {
                let s = self.m.st_ref().names.display(self.m.st_ref().names.erase_macro_scopes(x));
                return self.with_ref(id, |_| err(format!(
                    "Variable `{s}` cannot be mutated. Only variables declared using `let mut` can be mutated.\n      If you did not intend to mutate but define `{s}`, consider using `let {s}` instead"
                )));
            }
        }
        Ok(())
    }

    /// `declareMutVars`: the context with `vars` (just bound) as `mut` variables.
    pub(super) fn declare_mut_vars(&mut self, ctx: &DoCtx<C>, vars: &[Syntax], erased: bool) -> R<DoCtx<C>> {
        let mut muts = (*ctx.muts).clone();
        for ident in vars {
            let name = ident.get_id();
            let local = self.do_local(name)?;
            muts.push(MutVar { name, ident: ident.clone(), base: self.m.fvar_id(local), erased });
        }
        Ok(DoCtx { muts: Rc::new(muts), ..ctx.clone() })
    }

    /// `elabWithReassignments` then `continueWithUnit`.
    fn apply_do_let_ctx(&mut self, ctx: &DoCtx<C>, kind: LetKind, vars: &[Syntax]) -> R<DoCtx<C>> {
        let next_ctx = match kind {
            LetKind::Let { mutable: true, erased } => self.declare_mut_vars(ctx, vars, erased)?,
            _ => ctx.clone(),
        };
        if kind == LetKind::Reassign {
            for id in vars {
                self.register_mut_var_alias(&next_ctx, id.get_id())?;
            }
        }
        Ok(next_ctx)
    }

    fn continue_with_reassignments(&mut self, ctx: &DoCtx<C>, kind: LetKind, vars: &[Syntax], dec: DoCont<C>) -> R<Expr> {
        let ctx = self.apply_do_let_ctx(ctx, kind, vars)?;
        if Self::is_erased_binding(&ctx, kind, vars) {
            self.with_erased_projections(&ctx, vars.iter(), true, |me| me.continue_with_unit(&ctx, dec))
        } else {
            self.continue_with_unit(&ctx, dec)
        }
    }

    fn is_erased_binding(ctx: &DoCtx<C>, kind: LetKind, vars: &[Syntax]) -> bool {
        match kind {
            LetKind::Let { erased, .. } => erased,
            LetKind::Have => false,
            LetKind::Reassign => vars.first().and_then(Syntax::ident_name)
                .and_then(|name| Self::find_mut_var(ctx, name)).is_some_and(|v| v.erased),
        }
    }

    /// `wrapErasedDecl`: check the original ascription before applying `Erased.mk`.
    fn wrap_erased_decl(&mut self, decl: &Syntax) -> R<Syntax> {
        let id = decl.arg(0);
        if id.kind() != self.k.let_id_decl || id.arg(1).nargs() != 0 {
            return err("unsupported syntax");
        }
        let (mut rhs, mut id) = (id.arg(4), id);
        if id.arg(2).nargs() != 0 {
            let ty = id.arg(2).arg(0).arg(1);
            rhs = self.type_ascription(rhs, ty.clone());
            let erased = self.quoted_global("Erased");
            let wrapped = Syntax::node(self.k.app, vec![erased, self.null(vec![ty])]);
            id = id.set_arg(2, self.null(vec![Syntax::node(self.k.type_spec, vec![Syntax::atom(":"), wrapped])]));
        }
        let mk = self.quoted_global("Erased.mk");
        let id = id.set_arg(4, Syntax::node(self.k.app, vec![mk, self.null(vec![rhs])]));
        Ok(Syntax::node(self.k.let_decl, vec![Syntax::node(self.k.let_id_decl, id.args().to_vec())]))
    }

    /// `elabDoLetOrReassign`.
    fn elab_do_let_or_reassign(&mut self, ctx: &DoCtx<C>, cfg: LetConfig, kind: LetKind, decl: &Syntax, reference: &Syntax, dec: DoCont<C>) -> R<Expr> {
        if let Some(ref h) = cfg.eq {
            self.check_mut_shadowing(ctx, std::slice::from_ref(h))?;
        }
        let vars = self.do_let_decl_vars(decl)?;
        match kind {
            LetKind::Reassign => {
                self.check_mut_declared(ctx, &vars)?;
                if vars.len() != 1 {
                    for var in &vars {
                        let name = var.get_id();
                        if Self::find_mut_var(ctx, name).is_some_and(|v| v.erased) {
                            let n = self.m.st_ref().names.display(name);
                            return self.with_ref(var, |_| err(format!("an erased variable takes a plain reassignment, as in `{n} := e`")));
                        }
                    }
                }
            }
            _ => self.check_mut_shadowing(ctx, &vars)?,
        }
        let dec = self.ensure_unit_at(ctx, dec, reference)?;
        let decl = if kind == LetKind::Reassign { self.push_type_into_reassignment(decl)? } else { decl.clone() };
        let decl = if Self::is_erased_binding(ctx, kind, &vars) { self.wrap_erased_decl(&decl)? } else { decl };
        let mg = self.monad_app(ctx, ctx.block_ty)?;
        let d = decl.arg(0);
        if d.kind() == self.k.let_eqns_decl {
            let id = self.expand_let_eqns_decl(&d);
            let expanded = Syntax::node(self.k.let_decl, vec![id]);
            return self.with_macro_expansion_info(&decl, &expanded, |me| {
                me.elab_do_let_or_reassign(ctx, cfg, kind, &expanded, reference, dec)
            });
        }
        if d.kind() == self.k.let_pat_decl {
            // `let_mvar% ?m := rhs; wait_if_type_mvar% ?m; match (motive := ∀ _, m γ) ?m with | pattern => body`.
            let rhs = if d.arg(2).nargs() > 0 { self.type_ascription(d.arg(4), d.arg(2).arg(0).arg(1)) } else { d.arg(4) };
            let (vars2, ctx2) = (vars.clone(), ctx.clone());
            return self.with_fixed_scope(|me| {
                let body = me.do_elab_to_syntax(ctx, move |me, _, _| me.continue_with_reassignments(&ctx2, kind, &vars2, dec.clone()));
                let motive = if cfg.eq.is_none() {
                    let mgs = me.expr_to_syntax(mg)?;
                    let hole = Syntax::node(me.k.hole, vec![Syntax::atom("_")]);
                    let ty = Syntax::node(me.k.forall, vec![Syntax::atom("∀"), me.null(vec![hole]), me.null(vec![]), Syntax::atom(","), mgs]);
                    Some(Syntax::node(me.k.motive, vec![Syntax::atom("("), Syntax::atom("motive"), Syntax::atom(":="), ty, Syntax::atom(")")]))
                } else {
                    None
                };
                let pat = d.arg(0);
                let term = me.let_mvar_wait(rhs, |me, m| {
                    let s = me.mk_match_one(m.clone(), pat, body);
                    let mut args = s.args().to_vec();
                    if let Some(h) = cfg.eq {
                        let name = me.null(vec![h, Syntax::atom(":")]);
                        args[3] = me.null(vec![Syntax::node(me.k.match_discr, vec![name, m])]);
                    } else if let Some(motive) = motive {
                        args[2] = me.null(vec![motive]);
                    }
                    Syntax::node(s.kind(), args)
                });
                me.elab_ensuring(&term, Some(mg))
            });
        }
        if d.kind() != self.k.let_id_decl {
            return err("unsupported syntax");
        }
        let name = vars.first().and_then(Syntax::ident_name).unwrap_or_else(|| self.macro_scoped("x"));
        let nondep = cfg.nondep || kind == LetKind::Have;
        let lctx = self.m.lctx();
        let (ty, val) = self.elab_do_let_id_tv(&d, nondep)?;
        let r = (|| {
            let x = self.m.push_binder(name, ty, Some(val), BI::Default, nondep);
            if let Some(ident) = vars.first() { self.add_local_var_info(ident, x); }
            let id = self.m.fvar_id(x);
            if let Some(h) = &cfg.eq {
                let eq = self.mk_eq(x, val)?;
                let refl = self.mk_eq_refl(x)?;
                let hyp = self.m.push_binder(h.get_id(), eq, Some(refl), BI::Default, true);
                self.add_local_var_info(h, hyp);
                let ids = [id, self.m.fvar_id(hyp)];
                let body = self.continue_with_reassignments(ctx, kind, &vars, dec)?;
                let body = self.m.instantiate_mvars(body);
                if cfg.zeta || nondep {
                    let refl = self.mk_eq_refl(val)?;
                    if cfg.zeta {
                        let body = self.m.elim_mvar_deps(&ids, body)?;
                        let body = self.m.st().abstract_fvars(body, &ids);
                        return Ok(self.m.st().instantiate_rev(body, &[val, refl]));
                    }
                    let f = self.m.mk_lambda(&[x, hyp], body)?;
                    return Ok(self.m.st().apps(f, &[val, refl]));
                }
                self.m.mk_let_fvars(&ids, body, cfg.used_only)
            } else {
                let body = self.continue_with_reassignments(ctx, kind, &vars, dec)?;
                let body = self.m.instantiate_mvars(body);
                if cfg.zeta {
                    let body = self.m.elim_mvar_deps(&[id], body)?;
                    let body = self.m.st().abstract_fvars(body, &[id]);
                    return Ok(self.m.st().instantiate1(body, val));
                }
                self.m.mk_let_fvars(&[id], body, cfg.used_only)
            }
        })();
        self.m.set_lctx(lctx);
        r
    }

    /// Elaborate the type and value of a `letIdDecl` in `do` notation.
    fn elab_do_let_id_tv(&mut self, d: &Syntax, nondep: bool) -> R<(Expr, Expr)> {
        self.check_let_id_decl_paren_binder(d)?;
        let binders: Vec<Syntax> = d.arg(1).args().to_vec();
        // `expandOptType id optType`.
        let ty_stx = if d.arg(2).nargs() > 0 { d.arg(2).arg(0).arg(1) } else { self.hole_from(&d.arg(0).arg(0)) };
        let val_stx = d.arg(4);
        let lctx = self.m.lctx();
        let tv = self.elab_binders_then(&binders, |me, xs| {
            let ty = me.with_synthesize_as(super::super::Postpone::Partial, |me| me.elab_type(&ty_stx))?;
            me.register_level_error(ty, &ty_stx, if nondep { crate::meta::LevelErrorSite::Have } else { crate::meta::LevelErrorSite::Let });
            me.register_let_type_error(ty, &ty_stx, nondep);
            let original = me.m.lctx();
            let mut replacements = super::super::goal::FVarSubst::default();
            let mut clean_xs = Vec::with_capacity(xs.len());
            me.m.set_lctx(lctx);
            for &x in &xs {
                let id = me.m.fvar_id(x);
                let d = me.m.fdecl(id);
                let (domain, nondep) = (d.ty, d.nondep);
                let domain = me.cleanup_annotations(domain);
                let local = me.push_do_local_decl(original, id, domain, nondep, &mut replacements);
                clean_xs.push(crate::meta::binding::Bound::FVar(me.m.fvar_id(local)));
            }
            let expected = me.fsub_apply(&replacements, ty);
            let val = me.elab_ensuring(&val_stx, Some(expected))?;
            let opts = crate::meta::binding::BindingOpts {
                lambda: true, used_only: false, used_let_only: false,
                eta_reduce: false, generalize_nondep: true, mvar_bi: BI::Implicit,
            };
            let val = me.m.mk_binding_vars(&clean_xs, val, opts, &[])?;
            me.m.set_lctx(original);
            let ty = me.m.mk_forall(&xs, ty)?;
            Ok((ty, val))
        });
        self.m.set_lctx(lctx);
        tv
    }

    /// Parsed syntactic shape of a plain, non-final `let` / `let mut` / `have` / reassignment element eligible for
    /// batched `mk_let_fvars` closure.
    pub(super) fn batch_do_let_candidate(&mut self, ctx: &DoCtx<C>, stx: &Syntax) -> R<Option<BatchDoLet>> {
        if crate::tactic_dump::enabled() {
            return Ok(None);
        }
        let k = stx.kind();
        let (do_let, do_have, do_reassign, let_id_decl_no_binders, let_id_decl, let_decl) = (
            self.k.do_let,
            self.k.do_have,
            self.k.do_reassign,
            self.k.let_id_decl_no_binders,
            self.k.let_id_decl,
            self.k.let_decl,
        );
        let is_plain_kind = k == do_let || k == do_have || k == do_reassign;
        if !is_plain_kind || self.do_elem_overrides_builtin(k)? || self.syntax_is_deprecated(k)? {
            return Ok(None);
        }
        let (kind, raw_decl) = if k == do_let {
            if stx.arg(2).arg(0).nargs() != 0 {
                return Ok(None);
            }
            let mutable = stx.arg(1).nargs() > 0;
            (LetKind::Let { mutable, erased: false }, stx.arg(3))
        } else if k == do_have {
            if stx.arg(1).arg(0).nargs() != 0 {
                return Ok(None);
            }
            (LetKind::Have, stx.arg(2))
        } else {
            let d = stx.arg(0);
            if d.kind() != let_id_decl_no_binders {
                return Ok(None);
            }
            let id_decl = Syntax::node(let_id_decl, d.args().to_vec());
            (LetKind::Reassign, Syntax::node(let_decl, vec![id_decl]))
        };
        if raw_decl.arg(0).kind() != let_id_decl {
            return Ok(None);
        }
        let vars = self.do_let_decl_vars(&raw_decl)?;
        if Self::is_erased_binding(ctx, kind, &vars) {
            return Ok(None);
        }
        Ok(Some(BatchDoLet { kind, raw_decl, vars }))
    }

    /// Elaborate one [`BatchDoLet`] inside an already-entered `with_do_elem_frame`, pushing its binder and the
    /// following `continueWithUnit` binder into the current local context so consecutive bindings match stock's
    /// local context while still closing in one `mk_let_fvars` pass when no metavariable or reference depends on
    /// the synthetic unit binders.
    pub(super) fn elab_batch_do_let(
        &mut self,
        ctx: &DoCtx<C>,
        stx: &Syntax,
        candidate: &BatchDoLet,
        unit: (Name, Expr, Expr),
        batch_entries: &mut Vec<BatchDoLetEntry>,
    ) -> R<DoCtx<C>> {
        let (ty, val, name, nondep) = self.with_deprecation_context_for_syntax(stx, |me| {
            match candidate.kind {
                LetKind::Reassign => me.check_mut_declared(ctx, &candidate.vars)?,
                _ => me.check_mut_shadowing(ctx, &candidate.vars)?,
            }
            let decl = if candidate.kind == LetKind::Reassign {
                me.push_type_into_reassignment(&candidate.raw_decl)?
            } else {
                candidate.raw_decl.clone()
            };
            let name = candidate.vars.first().and_then(Syntax::ident_name).unwrap_or_else(|| me.macro_scoped("x"));
            let nondep = candidate.kind == LetKind::Have;
            let (ty, val) = me.elab_do_let_id_tv(&decl.arg(0), nondep)?;
            Ok((ty, val, name, nondep))
        })?;
        let x = self.m.push_binder(name, ty, Some(val), BI::Default, nondep);
        if let Some(ident) = candidate.vars.first() {
            self.add_local_var_info(ident, x);
        }
        let next_ctx = self.apply_do_let_ctx(ctx, candidate.kind, &candidate.vars)?;
        let x_id = self.m.fvar_id(x);
        let lctx_with_x = self.m.lctx();
        let r = self.m.push_binder(unit.0, unit.1, Some(unit.2), BI::Default, true);
        let r_id = self.m.fvar_id(r);
        let lctx_with_r = self.m.lctx();
        batch_entries.push(BatchDoLetEntry { x_id, r_id, lctx_with_x, lctx_with_r });
        Ok(next_ctx)
    }

    /// Close a batch of [`BatchDoLetEntry`] bindings around `body`.
    ///
    /// When neither the instantiated `body` nor any instantiated binder type/value has a metavariable (`has_mvar`) or
    /// references any synthetic unit binder `r_id`, one `mk_let_fvars` call over all `x_id`s produces the same
    /// term in linear time. Otherwise we close from innermost to outermost with `replace_fvar_m` + `mk_let_fvars`,
    /// matching stock's metavariable-dependency elimination on each synthetic unit binder.
    pub(super) fn close_batch_do_lets(
        &mut self,
        batch_entries: &[BatchDoLetEntry],
        mut body: Expr,
        punit_unit: Expr,
    ) -> R<Expr> {
        if batch_entries.is_empty() {
            return Ok(body);
        }
        let body_chk = self.m.instantiate_mvars(body);
        let mut any_mvar = self.m.st_ref().ex.has_mvar(body_chk);
        let mut roots = Vec::new();
        if !any_mvar {
            roots.reserve(batch_entries.len() * 2 + 1);
            roots.push(body_chk);
            for e in batch_entries {
                let (ty, val) = {
                    let d = self.m.fdecl(e.x_id);
                    (d.ty, d.val)
                };
                let ty_i = self.m.instantiate_mvars(ty);
                if self.m.st_ref().ex.has_mvar(ty_i) {
                    any_mvar = true;
                    break;
                }
                roots.push(ty_i);
                if let Some(v) = val {
                    let v_i = self.m.instantiate_mvars(v);
                    if self.m.st_ref().ex.has_mvar(v_i) {
                        any_mvar = true;
                        break;
                    }
                    roots.push(v_i);
                }
            }
        }
        if !any_mvar {
            let r_ids: Vec<u32> = batch_entries.iter().map(|e| e.r_id).collect();
            if !self.exprs_use_any_fvar(&roots, &r_ids) {
                let x_ids: Vec<u32> = batch_entries.iter().map(|e| e.x_id).collect();
                return self.m.mk_let_fvars(&x_ids, body_chk, false);
            }
        }
        for e in batch_entries.iter().rev() {
            self.m.set_lctx(e.lctx_with_r);
            let body_inst = self.m.instantiate_mvars(body);
            body = self.replace_fvar_m(e.r_id, punit_unit, body_inst)?;
            self.m.set_lctx(e.lctx_with_x);
            let body_inst = self.m.instantiate_mvars(body);
            body = self.m.mk_let_fvars(&[e.x_id], body_inst, false)?;
        }
        Ok(body)
    }

    /// Parsed syntactic shape of a plain, non-final `let [mut] x [: T] ← e` (`do_id_decl` with a plain
    /// `do_expr` right-hand side) eligible for batched `Bind.bind` abstraction.
    pub(super) fn batch_do_bind_candidate(&mut self, ctx: &DoCtx<C>, stx: &Syntax) -> R<Option<BatchDoBindCandidate>> {
        if crate::tactic_dump::enabled() || ctx.ops.is_some() {
            return Ok(None);
        }
        let (do_let_arrow, do_expr, do_id_decl) = (self.k.do_let_arrow, self.k.do_expr, self.k.do_id_decl);
        if stx.kind() != do_let_arrow
            || self.do_elem_overrides_builtin(do_let_arrow)?
            || self.do_elem_overrides_builtin(do_expr)?
            || self.syntax_is_deprecated(do_let_arrow)?
            || stx.arg(2).arg(0).nargs() != 0
        {
            return Ok(None);
        }
        let decl = stx.arg(3);
        if decl.kind() != do_id_decl {
            return Ok(None);
        }
        let rhs = decl.arg(3);
        if rhs.kind() != do_expr
            || self.match_do_forward(&rhs.arg(0)).is_some()
            || self.syntax_is_deprecated(do_expr)?
            || !self.macro_candidates(do_expr).is_empty()
        {
            return Ok(None);
        }
        let mutable = stx.arg(1).nargs() > 0;
        let id = decl.arg(0);
        let ty = (decl.arg(1).nargs() > 0).then(|| decl.arg(1).arg(0).arg(1));
        Ok(Some(BatchDoBindCandidate { mutable, id, ty, rhs }))
    }

    /// Elaborate one [`BatchDoBindCandidate`] inside an already-entered `with_do_elem_frame`, pushing its
    /// bound variable and the following `continueWithUnit` binder into the local context so consecutive binds
    /// match stock's local context while still abstracting their shared body in one pass when metavariable-free.
    pub(super) fn elab_batch_do_bind(
        &mut self,
        ctx: &DoCtx<C>,
        stx: &Syntax,
        candidate: &BatchDoBindCandidate,
        unit: (Name, Expr, Expr),
    ) -> R<BatchBindStep<C>> {
        let (ety, rhs_res) = self.with_deprecation_context_for_syntax(stx, |me| {
            me.check_mut_shadowing(ctx, std::slice::from_ref(&candidate.id))?;
            let ty_stx = candidate.ty.clone().unwrap_or_else(|| {
                Syntax::with_info(Node::Node(me.k.hole, vec![Syntax::atom("_")]), candidate.id.synth_info())
            });
            let ety = me.elab_type(&ty_stx)?;
            let rhs_res = me.with_do_elem_frame(&candidate.rhs, |me| {
                let rhs_saved = me.save_elab();
                let ma = me.monad_app(ctx, ety)?;
                match me.elab_ensuring(&candidate.rhs.arg(0), Some(ma)) {
                    Ok(e) => Ok(Ok(e)),
                    Err(ex) if ex.is_postpone() => {
                        me.restore_elab(&rhs_saved);
                        Ok(Err(me.command_scope))
                    }
                    Err(ex) => Err(ex),
                }
            })?;
            Ok((ety, rhs_res))
        })?;
        let e = match rhs_res {
            Ok(e) => e,
            Err(rhs_scope) => {
                return Ok(BatchBindStep::RhsPostponed {
                    ety,
                    id: candidate.id.clone(),
                    mutable: candidate.mutable,
                    rhs: candidate.rhs.clone(),
                    rhs_scope,
                });
            }
        };
        let e1 = self.consume_mdata(e);
        let head_is_mvar = matches!(self.m.st_ref().get(self.m.st_ref().app_fn(e1)), E::MVar(_));
        if head_is_mvar || self.is_pure_app(ctx, e1)?.is_some() {
            return Ok(BatchBindStep::PureFallback {
                ety,
                e,
                id: candidate.id.clone(),
                mutable: candidate.mutable,
            });
        }
        let x = candidate.id.get_id();
        let kty = self.fresh_result_type(ctx, "kResultTy");
        let xf = self.m.push_binder(x, ety, None, BI::Default, false);
        let id = self.m.fvar_id(xf);
        let lctx_with_x = self.m.lctx();
        self.add_local_var_info(&candidate.id, xf);
        let next_ctx = if candidate.mutable {
            self.declare_mut_vars(ctx, std::slice::from_ref(&candidate.id), false)?
        } else {
            ctx.clone()
        };
        let r = self.m.push_binder(unit.0, unit.1, Some(unit.2), BI::Default, true);
        let r_id = self.m.fvar_id(r);
        let lctx_with_r = self.m.lctx();
        let num_let_recs = self.let_recs_to_lift.len();
        Ok(BatchBindStep::Batched(
            next_ctx,
            BatchDoBind { id, r_id, name: x, ety, kty, e, lctx_with_x, lctx_with_r, num_let_recs },
        ))
    }

    /// Whether any expression in `roots` contains a free variable whose root is in `fvar_ids`.
    pub(super) fn exprs_use_any_fvar(&self, roots: &[Expr], fvar_ids: &[u32]) -> bool {
        if fvar_ids.is_empty() {
            return false;
        }
        let st = self.m.st_ref();
        let mut set = rustc_hash::FxHashSet::default();
        let mut min_lb = u32::MAX;
        for &id in fvar_ids {
            set.insert(st.fvar_root(id));
            min_lb = min_lb.min(st.fvar_lower_bound(id));
        }
        let mut stack: Vec<Expr> = roots.to_vec();
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(e) = stack.pop() {
            if e.0 < min_lb || !st.ex.has_fvar(e) || !seen.insert(e) {
                continue;
            }
            match st.get(e) {
                E::FVar(id) => {
                    if set.contains(&st.fvar_root(id)) {
                        return true;
                    }
                }
                E::App(a, b) | E::Lam(_, _, a, b) | E::Pi(_, _, a, b) => {
                    stack.push(a);
                    stack.push(b);
                }
                E::Let(_, t, v, b, _) => {
                    stack.push(t);
                    stack.push(v);
                    stack.push(b);
                }
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        false
    }

    /// `pushTypeIntoReassignment`: a reassignment's declaration with the type of the variables it assigns.
    fn push_type_into_reassignment(&mut self, decl: &Syntax) -> R<Syntax> {
        let d = decl.arg(0);
        if d.kind() == self.k.let_id_decl {
            let x = d.arg(0).arg(0);
            let given = if d.arg(2).nargs() > 0 { Some(self.elab_type(&d.arg(2).arg(0).arg(1))?) } else { None };
            self.elab_ensuring(&x, given)?;
            let n = x.get_id();
            let t = self.local_type(n)?;
            let ts = self.expr_to_syntax(t)?;
            let ty = self.null(vec![Syntax::node(self.k.type_spec, vec![Syntax::atom(":"), ts])]);
            return Ok(Syntax::node(self.k.let_decl, vec![Syntax::node(d.kind(), d.set_arg(2, ty).args().to_vec())]));
        }
        let pat = if d.arg(2).nargs() > 0 { self.type_ascription(d.arg(0), d.arg(2).arg(0).arg(1)) } else { d.arg(0) };
        let recover = std::mem::replace(&mut self.err_to_sorry, false);
        let value = self.elab(&pat, None);
        self.err_to_sorry = recover;
        let t = self.m.infer(value?)?;
        let ts = self.expr_to_syntax(t)?;
        let rhs = self.type_ascription(d.arg(4), ts);
        let args = vec![pat, self.null(vec![]), self.null(vec![]), Syntax::atom(":="), rhs];
        Ok(Syntax::node(self.k.let_decl, vec![Syntax::node(self.k.let_pat_decl, args)]))
    }

    /// `elabDoIdDecl`: `rhs` bound to `x`, then `k` in the local context of the element.
    pub(super) fn elab_do_id_decl(&mut self, ctx: &DoCtx<C>, id: Syntax, ty: Option<Syntax>, rhs: &Syntax, k: DoK<C>, dup: bool) -> R<Expr> {
        let x = id.get_id();
        let ty_stx = ty.unwrap_or_else(|| Syntax::with_info(Node::Node(self.k.hole, vec![Syntax::atom("_")]), id.synth_info()));
        let ty = self.elab_type(&ty_stx)?;
        let lctx = self.m.lctx();
        let muts = ctx.muts.clone();
        let reference = self.get_ref().clone();
        let cont: DoK<C> = Rc::new(move |me, cur| me.with_ref(&reference, |me| {
            me.with_lctx_keeping_mut_var_defs(cur, lctx, muts.clone(), x, |me, ctx| {
                let fvar = me.do_local(x)?;
                me.add_local_var_info(&id, fvar);
                k(me, ctx)
            })
        }));
        self.elab_do_elem(ctx, rhs, DoCont { name: x, ty, k: cont, dup }, true)
    }

    /// `elabDoLetArrow`.
    fn elab_do_let_arrow(&mut self, ctx: &DoCtx<C>, mutable: bool, decl: &Syntax, reference: &Syntax, dec: DoCont<C>) -> R<Expr> {
        let ty = |d: &Syntax| (d.arg(1).nargs() > 0).then(|| d.arg(1).arg(0).arg(1));
        if decl.kind() == self.k.do_id_decl {
            let id = decl.arg(0);
            self.check_mut_shadowing(ctx, std::slice::from_ref(&id))?;
            let dec = self.ensure_unit_at(ctx, dec, reference)?;
            let dup = dec.dup;
            let binding = id.clone();
            let k: DoK<C> = Rc::new(move |me: &mut Self, ctx: &DoCtx<C>| {
                let ctx = if mutable { me.declare_mut_vars(ctx, std::slice::from_ref(&binding), false)? } else { ctx.clone() };
                me.continue_with_unit(&ctx, dec.clone())
            });
            return self.elab_do_id_decl(ctx, id, ty(decl), &decl.arg(3), k, dup);
        }
        let pat = decl.arg(0);
        let x = self.fresh_user_name("__x");
        let id = Syntax::with_info(Node::Ident(x, crate::syntax::IdentMeta::EMPTY), pat.synth_info());
        if pat.kind() == self.k.hole {
            let dec = self.ensure_unit_at(ctx, dec, reference)?;
            let dup = dec.dup;
            let k: DoK<C> = Rc::new(move |me: &mut Self, ctx: &DoCtx<C>| me.continue_with_unit(ctx, dec.clone()));
            return self.elab_do_id_decl(ctx, id, ty(decl), &decl.arg(3), k, dup);
        }
        // `let mut? pattern := x | otherwise rest?`, or without the alternative `let mut? pattern := x`.
        let alt = decl.arg(4);
        let mut_tk = if mutable { self.null(vec![Syntax::atom("mut")]) } else { self.null(vec![]) };
        let el = if alt.nargs() > 0 {
            Syntax::node(self.k.do_let_else, vec![
                Syntax::atom("let"),
                mut_tk,
                self.empty_let_config(),
                pat,
                Syntax::atom(":="),
                Syntax::ident(x),
                Syntax::atom("|"),
                alt.arg(1),
                alt.arg(2),
            ])
        } else {
            let d = Syntax::node(self.k.let_pat_decl, vec![pat, self.null(vec![]), self.null(vec![]), Syntax::atom(":="), Syntax::ident(x)]);
            Syntax::node(self.k.do_let, vec![Syntax::atom("let"), mut_tk, self.empty_let_config(), Syntax::node(self.k.let_decl, vec![d])])
        };
        let k: DoK<C> = Rc::new(move |me: &mut Self, ctx: &DoCtx<C>| me.elab_do_elem(ctx, &el, dec.clone(), true));
        self.elab_do_id_decl(ctx, id, ty(decl), &decl.arg(3), k, false)
    }

    /// `elabDoReassignArrow`.
    fn elab_do_reassign_arrow(&mut self, ctx: &DoCtx<C>, decl: &Syntax, dec: DoCont<C>) -> R<Expr> {
        let dup = dec.dup;
        let ty = (decl.arg(1).nargs() > 0).then(|| decl.arg(1).arg(0).arg(1));
        let (y, lhs, ty) = if decl.kind() == self.k.do_id_decl {
            let x = decl.arg(0);
            self.check_mut_declared(ctx, std::slice::from_ref(&x))?;
            let ty = match ty {
                Some(t) => t,
                None => {
                    let t = self.local_type(x.get_id())?;
                    self.expr_to_syntax(t)?
                }
            };
            let y = self.fresh_user_name("__x");
            let id = Syntax::node(self.k.let_id, vec![x]);
            (y, Syntax::node(self.k.let_id_decl_no_binders, vec![id, self.null(vec![]), self.null(vec![]), Syntax::atom(":="), Syntax::ident(y)]), Some(ty))
        } else {
            if decl.arg(4).nargs() > 0 {
                return err("reassignment with `|` (i.e., \"else clause\") is not supported");
            }
            let y = self.fresh_user_name("__x");
            (y, Syntax::node(self.k.let_pat_decl, vec![decl.arg(0), self.null(vec![]), self.null(vec![]), Syntax::atom(":="), Syntax::ident(y)]), ty)
        };
        let el = Syntax::node(self.k.do_reassign, vec![lhs]);
        let k: DoK<C> = Rc::new(move |me: &mut Self, ctx: &DoCtx<C>| me.elab_do_elem(ctx, &el, dec.clone(), true));
        self.elab_do_id_decl(ctx, Syntax::with_info(Node::Ident(y, crate::syntax::IdentMeta::EMPTY), decl.arg(0).synth_info()), ty, &decl.arg(3), k, dup)
    }

    /// `elabDoLetElse`: `match rhs with | pattern => body | _ => otherwise`.
    fn elab_do_let_else(&mut self, ctx: &DoCtx<C>, stx: &Syntax, dec: DoCont<C>) -> R<Expr> {
        let cfg = self.do_let_config(&stx.arg(2), stx.arg(1).nargs() > 0, false)?;
        let pat = stx.arg(3);
        let vars = self.do_pattern_vars(std::slice::from_ref(&pat))?;
        self.check_mut_shadowing(ctx, &vars)?;
        let mut body = if stx.arg(8).nargs() > 0 {
            stx.arg(8).arg(0)
        } else {
            let unit = self.quoted_global("PUnit.unit");
            // `pure`, as the quotation preresolves it: the export alias of `Pure.pure`.
            let p = {
                let alias = self.m.n("pure");
                let alias = self.add_scope(alias, self.command_scope);
                let decl = self.m.n("Pure.pure");
                Syntax::of_node(crate::syntax::Node::Ident(alias, crate::syntax::IdentMeta::from_pre(vec![crate::syntax::Pre::Decl(decl, Vec::new())])))
            };
            let app = Syntax::node(self.k.app, vec![p, self.null(vec![unit])]);
            self.do_seq(vec![Syntax::node(self.k.do_expr, vec![app])])
        };
        if stx.arg(1).nargs() > 0 {
            for v in &vars {
                // `let mut v := v; do body`.
                let id = Syntax::node(self.k.let_id, vec![v.clone()]);
                let d = Syntax::node(self.k.let_id_decl, vec![id, self.null(vec![]), self.null(vec![]), Syntax::atom(":="), v.clone()]);
                let l = Syntax::node(self.k.do_let, vec![Syntax::atom("let"), self.null(vec![Syntax::atom("mut")]), self.empty_let_config(), Syntax::node(self.k.let_decl, vec![d])]);
                let nested = Syntax::node(self.k.do_nested, vec![Syntax::atom("do"), body]);
                body = self.do_seq(vec![l, nested]);
            }
        }
        let hole = Syntax::node(self.k.hole, vec![Syntax::atom("_")]);
        let alt = |me: &Self, p: Syntax, rhs: Syntax| Syntax::node(me.k.match_alt, vec![Syntax::atom("|"), me.null(vec![me.null(vec![p])]), Syntax::atom("=>"), rhs]);
        let alts = Syntax::node(self.k.match_alts, vec![self.null(vec![alt(self, pat, body), alt(self, hole, stx.arg(7))])]);
        let name = self.null(cfg.eq.map(|h| vec![h, Syntax::atom(":")]).unwrap_or_default());
        let discr = Syntax::node(self.k.match_discr, vec![name, stx.arg(5)]);
        let m = Syntax::node(self.k.do_match, vec![Syntax::atom("match"), self.null(vec![]), self.null(vec![]), self.null(vec![]), self.null(vec![discr]), Syntax::atom("with"), alts]);
        self.elab_do_elem(ctx, &m, dec, true)
    }

    /// `elabDoLetRec`: `let rec decls; body`.
    fn elab_do_let_rec(&mut self, ctx: &DoCtx<C>, stx: &Syntax, dec: DoCont<C>) -> R<Expr> {
        let dec = self.ensure_unit_at(ctx, dec, &stx.arg(0).arg(0))?;
        let vars = self.do_let_rec_vars(&stx.arg(1))?;
        self.check_mut_shadowing(ctx, &vars)?;
        let mg = self.monad_app(ctx, ctx.block_ty)?;
        self.with_fixed_scope(|me| {
            let body = me.do_elab_to_syntax(ctx, move |me, ctx, _| me.continue_with_unit(ctx, dec.clone()));
            let t = Syntax::node(me.k.letrec, vec![stx.arg(0), stx.arg(1), Syntax::atom(";"), body]);
            me.elab(&t, Some(mg))
        })
    }

    /// `elabDoIf`: elaborate a term `if` whose branches resume the shared continuation.
    fn elab_do_if(&mut self, ctx: &DoCtx<C>, stx: &Syntax, dec: DoCont<C>) -> R<Expr> {
        let (cond, then, els) = (stx.arg(1), stx.arg(3), stx.arg(5).arg(1));
        if cond.arg(0).nargs() > 0 {
            let h = cond.arg(0).arg(0);
            if h.ident_name().is_some() {
                self.check_mut_shadowing(ctx, std::slice::from_ref(&h))?;
            }
        }
        let ref_info = stx.synth_info();
        let ti = self.control_info_seq(ctx, &then)?;
        let ei = self.control_info_seq(ctx, &els)?;
        let info = ti.alternative(ei);
        let caller = Rc::new(move |me: &mut Self, ctx: &DoCtx<C>, dec: DoCont<C>| {
            let (dt, de) = (dec.clone(), dec);
            let (then2, els2) = (then.clone(), els.clone());
            me.with_fixed_scope(|me| {
                let t = me.do_elab_to_syntax(ctx, move |me, ctx, _| me.elab_do_seq(ctx, &then2, dt.clone(), true));
                let e = me.do_elab_to_syntax(ctx, move |me, ctx, _| me.elab_do_seq(ctx, &els2, de.clone(), true));
                let mg = me.monad_app(ctx, ctx.block_ty)?;
                // `(if $cond then $then_ else $else_)` and `(if $h : $cond then $then_ else $else_)`, elaborated as terms.
                let (h, c) = (cond.arg(0), cond.arg(1));
                let term = if h.nargs() == 0 {
                    Syntax::node(me.k.term_if_then_else, vec![Syntax::atom("if"), c, Syntax::atom("then"), t, Syntax::atom("else"), e])
                } else {
                    // `doIfProp`'s binder is the identifier or hole itself, the term's a `Lean.binderIdent` node.
                    let h = Syntax::node(me.k.binder_ident, vec![h.arg(0)]);
                    let ifs = vec![Syntax::atom("if"), h, Syntax::atom(":"), c, Syntax::atom("then"), t, Syntax::atom("else"), e];
                    Syntax::node(me.k.term_dep_if_then_else, ifs)
                };
                me.elab_ensuring(&Syntax(term.0, ref_info), Some(mg))
            })
        });
        self.with_duplicable_cont(ctx, dec, &info, caller)
    }

    /// `elabDoRepeat`: `for _ in Loop.mk do seq`, then `unreachable!` when the loop has no `break` and the block goes
    /// on with another type than `PUnit`.
    fn elab_do_repeat(&mut self, ctx: &DoCtx<C>, stx: &Syntax, dec: DoCont<C>) -> R<Expr> {
        let seq = stx.arg(3);
        let hole = Syntax::node(self.k.hole, vec![Syntax::atom("_")]);
        let lm = self.quoted_global( "Lean.Loop.mk");
        let d = Syntax::node(self.k.do_for_decl, vec![self.null(vec![]), hole, Syntax::atom("in"), lm]);
        let mut token = Syntax::atom("for");
        token.1 = stx.arg(0).synth_info();
        let mut expanded = Syntax::node(self.k.do_for, vec![token, self.null(vec![d]), stx.arg(1), stx.arg(2), Syntax::atom("do"), seq.clone()]);
        let info = self.control_info_seq(ctx, &seq)?;
        let unit = self.punit(ctx);
        if !info.breaks && !self.do_def_eq_guarded(dec.ty, unit) {
            let mut u_tok = Syntax::atom("unreachable!");
            u_tok.1 = stx.arg(0).synth_info();
            let u = Syntax::node(self.k.unreachable, vec![u_tok]);
            let u = Syntax::node(self.k.do_expr, vec![u]);
            expanded = Syntax::node(self.k.do_nested, vec![Syntax::atom("do"), self.do_seq(vec![expanded, u])]);
        }
        self.with_macro_expansion_info(stx, &expanded, |me| me.elab_do_elem(ctx, &expanded, dec, true))
    }
}
