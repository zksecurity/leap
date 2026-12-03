//! Run source-defined do element handlers with the enclosing term elaborator's state.
use crate::elab::lean_meta::lend::Lend as _;
use super::{Elab, InternalException, Meta, MetaHost, StructuredMessage, boundary, env, frame, handles, register_pending, syntax};
use crate::core::Core;
use crate::elab::do_elab::{CodeLiveness, ContInfo, ControlInfo, DoAction, DoCont, DoCtx, DoK, MonadInfo, MutVar, ReturnCont};
use crate::level::Level;
use crate::name::Name;
use std::rc::Rc;
use crate::expr::Expr;
use crate::meta::{Ex, R};
use crate::syntax::Syntax;
use lean_rt::interp::{R as RuntimeResult, Rt, Trap};
use lean_rt::obj::*;

impl<C: Core> Elab<C> {
    pub(in crate::elab) fn lean_legacy_do(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        self.run_lean_frame(stx, expected.as_slice(), |rt, spec| {
            let f = super::fun(rt, "Leap.runLegacyDo");
            let expected = frame::Owned(expected.map_or(bx(0), |e| {
                syntax::mk(1, &[handles::expr(&mut rt.host, e).into_raw()])
            }));
            rt.call_borrowing(f, &[spec.raw() as u64, expected.0 as u64, bx(0) as u64])
                .map(|o| unsafe { Obj::from_raw(o as O) })
        }, |rt, value| handles::to_expr(&mut rt.host, value))
    }

    pub(in crate::elab) fn registered_do_control_info(&mut self, stx: &Syntax) -> R<ControlInfo> {
        self.run_lean_frame(stx, &[], |rt, spec| {
            let f = rt.find_str("Leap.runDoControlInfo").ok_or_else(|| Trap("missing do control info entry point".into()))?;
            rt.call_borrowing(f, &[spec.raw() as u64, bx(0) as u64])
                .map(|o| unsafe { Obj::from_raw(o as O) })
        }, |rt, value| unsafe {
            let reassigns = boundary::objs(ctor_get(value.raw(), 1)).iter().map(|&n| syntax::native_name(&mut rt.host, n)).collect();
            Ok(ControlInfo {
                num_regular_exits: {
                    let count = ctor_get(value.raw(), 0);
                    if is_scalar(count) { unbx(count).min(2) as u8 } else { 2 }
                },
                reassigns,
                breaks: *ctor_scalar(value.raw(), 2, 0) != 0,
                continues: *ctor_scalar(value.raw(), 2, 1) != 0,
                returns_early: *ctor_scalar(value.raw(), 2, 2) != 0,
                no_fallthrough: *ctor_scalar(value.raw(), 2, 3) != 0,
            })
        })
    }

    /// Run the Lean entry `run` (given the frame spec) in a frame over the elaborator's local context with `roots`, at
    /// `reference`: its value decoded by `decode`, its exception as the native one.
    pub(in crate::elab) fn run_lean_frame<T>(&mut self, reference: &Syntax, roots: &[Expr],
        run: impl FnOnce(&mut Rt<MetaHost<C>>, Ref<'_, lean_rt::views::FrameSpec>) -> RuntimeResult<Obj>,
        decode: impl FnOnce(&mut Rt<MetaHost<C>>, Ref<'_>) -> RuntimeResult<T>,
    ) -> R<T> {
        let ctx = self.m.lctx();
        let transparency = self.m.transparency();
        let mut meta = Meta::enter(self).ok_or_else(|| Ex::error("do element handler requires the Lean runtime"))?;
        let rt = &mut meta.rt;
        let core_state = rt.host.core_state.get();
        if let Some(cell) = core_state { frame::take_macro_scope(cell).map_err(|Trap(s)| Ex::error(s))?; }
        let versions = rt.host.sync.suspend();
        let trap = |Trap(s)| Ex::error(s);
        let result = (|| {
            let stx = syntax::to_lean(&mut rt.host, reference);
            let epoch0 = rt.host.exts.newest_epoch();
            let spec = frame::spec(rt, frame::FrameIn { lctx: ctx, roots, ref_stx: stx, command: false }).map_err(trap)?;
            let mark = rt.host.term_states.roots();
            let out = run(rt, spec.borrow());
            boundary::end_term_state_roots(rt, mark);
            let env0 = env::State::retain(spec.borrow().env().raw());
            let out: Obj<lean_rt::views::EstOut<Any, Any, lean_rt::views::FrameOut<Any>>> =
                unsafe { out.map_err(trap)?.cast() };
            let ran = frame::finish(rt, &env0, out, epoch0).map_err(trap)?;
            let levels = frame::decode_levels(rt, ran.out.borrow().level_names().raw());
            rt.elab().level_names = levels;
            register_pending(rt, ran.out.borrow().pending().raw()).map_err(trap)?;
            match ran.result() {
                Ok(value) => decode(rt, value).map_err(trap),
                Err(ex) => Err(ex.clone()),
            }
        })();
        let el = rt.elab();
        el.m.set_lctx(ctx);
        el.m.set_transparency(transparency);
        if let Some(cell) = core_state { frame::give_macro_scope(cell); }
        rt.host.sync.resume(versions);
        result
    }
}


enum DoElemResult {
    Declined,
    Builtin,
    Value(Expr),
    Postponed(env::State),
}

enum Selection<'a> {
    Registered { index: usize, native_builtin: bool, catch_postpone: bool },
    Selected(&'a env::State),
}

impl<C: Core> Elab<C> {
    pub(in crate::elab) fn do_elem_overrides_builtin(&mut self, kind: Name) -> R<bool> {
        let Some(mut meta) = Meta::enter(self) else { return Ok(false) };
        let rt = &mut meta.rt;
        let result = do_elem_overrides_builtin(rt, kind);
        drop(meta);
        result.map_err(|Trap(s)| Ex::error(s))
    }

    pub(in crate::elab) fn registered_do_elem(&mut self, ctx: &DoCtx<C>, stx: &Syntax, cont: DoCont<C>,
        mut index: usize, native_builtin: bool, catch_postpone: bool,
    ) -> R<Expr> {
        loop {
            let saved = self.save_elab();
            match self.run_do_elem_at(ctx, stx, &cont, Selection::Registered {
                index, native_builtin, catch_postpone,
            })? {
                DoElemResult::Value(value) => return Ok(value),
                DoElemResult::Builtin => return self.elab_native_do_elem(ctx, stx, cont, index, catch_postpone),
                DoElemResult::Declined => {
                    self.restore_elab(&saved);
                    index += 1;
                }
                DoElemResult::Postponed(handler) => {
                    self.restore_elab(&saved);
                    let stx = stx.clone();
                    return self.postpone_do(ctx, move |e, ctx| {
                        let result = e.run_do_elem_at(ctx, &stx, &cont, Selection::Selected(&handler))?;
                        let DoElemResult::Value(value) = result else {
                            unreachable!("a resumed do elaborator returns an expression or propagates its exception");
                        };
                        Ok(value)
                    });
                }
            }
        }
    }

    fn run_do_elem_at(&mut self, ctx: &DoCtx<C>, stx: &Syntax, cont: &DoCont<C>, selection: Selection<'_>) -> R<DoElemResult> {
        self.run_do_frame(ctx, stx, &[cont.ty], |rt, spec, reader| {
            let f = super::fun(rt, "Leap.runDoElem");
            let k = cont.k.clone();
            let action = register_action(&mut rt.host, Rc::new(move |e, ctx, _| k(e, ctx)));
            let name = frame::Owned(syntax::lean_name(&mut rt.host, cont.name));
            let ty = handles::expr(&mut rt.host, cont.ty);
            let (index, selected, native_builtin, catch_postpone) = match selection {
                Selection::Registered { index, native_builtin, catch_postpone } =>
                    (index, bx(0), native_builtin, catch_postpone),
                Selection::Selected(handler) =>
                    (0, env::some(handler.clone().into_object()), false, false),
            };
            let selected = frame::Owned(selected);
            let builtins = rt.host.do_builtins.as_ref().expect("builtin do elaborators").0;
            rt.call_borrowing(f, &[spec.raw() as u64, reader as u64, builtins as u64, name.0 as u64,
                ty.borrow().raw() as u64, action as u64, bx(index) as u64, selected.0 as u64,
                cont.dup as u64, native_builtin as u64, catch_postpone as u64, bx(0) as u64])
                .map(|o| unsafe { Obj::from_raw(o as O) })
        }, |rt, value| {
            if value.is_scalar() {
                return Ok(if value.unbox() == 0 { DoElemResult::Declined } else { DoElemResult::Builtin });
            }
            let field = value.field(0);
            match value.tag() {
                2 => decode_expr(rt, field).map(DoElemResult::Value),
                3 => env::retain_value(rt, field).map(|entry| DoElemResult::Postponed(env::State(entry.into_raw()))),
                _ => unreachable!("invalid registered do elaborator result"),
            }
        })
    }

    pub(in crate::elab) fn lean_do_op(&mut self, ctx: &DoCtx<C>, function: &str, args: &[Expr]) -> R<Expr> {
        let reference = self.get_ref().clone();
        self.run_do_frame(ctx, &reference, args, |rt, spec, reader| {
            let f = super::fun(rt, function);
            let terms: Vec<_> = args.iter().map(|&e| handles::expr(&mut rt.host, e)).collect();
            let args: Vec<_> = [spec.raw() as u64, reader as u64].into_iter()
                .chain(terms.iter().map(|e| e.borrow().raw() as u64)).chain([bx(0) as u64]).collect();
            rt.call_borrowing(f, &args).map(|o| unsafe { Obj::from_raw(o as O) })
        }, decode_expr)
    }

    pub(in crate::elab) fn lean_do_is_pure(&mut self, ops: &Obj, e: Expr) -> R<Option<Expr>> {
        let mut meta = Meta::enter(self).ok_or_else(|| Ex::error("do operations require the Lean runtime"))?;
        let rt = &mut meta.rt;
        let f = super::fun(rt, "Leap.doIsPure");
        let e = handles::expr(&mut rt.host, e);
        let result = rt.call_borrowing(f, &[ops.borrow().raw() as u64, e.borrow().raw() as u64])
            .map_err(|Trap(s)| Ex::error(s))?;
        let result = frame::Owned(result as O);
        if is_scalar(result.0) {
            return Ok(None);
        }
        let value = unsafe { Ref::from_raw(ctor_get(result.0, 0)) };
        handles::to_expr(&mut rt.host, value).map(Some).map_err(|Trap(s)| Ex::error(s))
    }

    fn run_do_frame<T>(&mut self, ctx: &DoCtx<C>, reference: &Syntax, roots: &[Expr],
        run: impl FnOnce(&mut Rt<MetaHost<C>>, Ref<'_, lean_rt::views::FrameSpec>, O) -> RuntimeResult<Obj>,
        decode: impl FnOnce(&mut Rt<MetaHost<C>>, Ref<'_>) -> RuntimeResult<T>,
    ) -> R<T> {
        let u = self.m.st().sort(ctx.mi.u);
        let v = self.m.st().sort(ctx.mi.v);
        let roots: Vec<_> = roots.iter().copied().chain([ctx.mi.m, u, v, ctx.block_ty, ctx.ci.ret.ty]).collect();
        self.run_lean_frame(reference, &roots, |rt, spec| {
            let reader = frame::Owned(encode_reader(rt, ctx)?);
            run(rt, spec, reader.0)
        }, decode)
    }
}

fn do_elem_overrides_builtin<C: Core>(rt: &mut Rt<MetaHost<C>>, kind: Name) -> RuntimeResult<bool> {
    let module = rt.elab().module;
    let env = env::environment(rt, module)?;
    let f = super::fun(rt, "Leap.doElemOverridesBuiltin");
    let name = frame::Owned(syntax::lean_name(&mut rt.host, kind));
    let builtins = rt.host.do_builtins.as_ref().expect("builtin do elaborators").0;
    rt.call_borrowing(f, &[builtins as u64, env.0 as u64, name.0 as u64]).map(|r| r != 0)
}

fn decode_expr<C: Core>(rt: &mut Rt<MetaHost<C>>, value: Ref<'_>) -> RuntimeResult<Expr> {
    handles::to_expr(&mut rt.host, value)
}

fn register_action<C: Core>(host: &mut MetaHost<C>, action: DoAction<C>) -> O {
    let e = host.elab_held();
    let id = e.do_action_base + e.do_actions.len();
    e.do_actions.push(action);
    bx(id)
}

fn register_jump<C: Core>(host: &mut MetaHost<C>, jump: Option<&DoK<C>>) -> O {
    let Some(jump) = jump.cloned() else { return bx(0) };
    syntax::mk(1, &[register_action(host, Rc::new(move |e, ctx, _| jump(e, ctx)))])
}

fn encode_reader<C: Core>(rt: &mut Rt<MetaHost<C>>, ctx: &DoCtx<C>) -> RuntimeResult<O> {
    let f = super::fun(rt, "Leap.nativeDoReader");
    let h = &mut rt.host;
    let ret = ctx.ci.ret.k.clone();
    let return_id = register_action(h, Rc::new(move |e, ctx, x| {
        let x = x.ok_or_else(|| Ex::error("missing do return value"))?;
        ret(e, ctx, x)
    }));
    let break_id = frame::Owned(register_jump(h, ctx.ci.brk.as_ref()));
    let continue_id = frame::Owned(register_jump(h, ctx.ci.cont.as_ref()));
    let muts: Vec<_> = ctx.muts.iter().map(|m| unsafe {
        let value = alloc_ctor(0, 2, 1);
        ctor_set(value, 0, syntax::to_lean(h, &m.ident));
        ctor_set(value, 1, handles::fvar_name(h, m.base).into_raw());
        *ctor_scalar(value, 2, 0) = m.erased as u8;
        value
    }).collect();
    let muts = frame::Owned(lean_rt::prims::array::mk_array(&muts));
    let liveness = match ctx.liveness {
        CodeLiveness::DeadSyntactically => 0,
        CodeLiveness::DeadSemantically => 1,
        CodeLiveness::Alive => 2,
    };
    let ops = frame::Owned(ctx.ops.clone().map_or(bx(0), |ops| syntax::mk(1, &[ops.into_raw()])));
    let m = handles::expr(h, ctx.mi.m);
    let u = handles::level(h, ctx.mi.u);
    let v = handles::level(h, ctx.mi.v);
    let result = handles::expr(h, ctx.block_ty);
    let ret = handles::expr(h, ctx.ci.ret.ty);
    let args = [
        m.borrow().raw() as u64, u.borrow().raw() as u64, v.borrow().raw() as u64, muts.0 as u64,
        result.borrow().raw() as u64, ret.borrow().raw() as u64,
        return_id as u64, break_id.0 as u64, continue_id.0 as u64, liveness, ops.0 as u64,
    ];
    rt.call_borrowing(f, &args).map(|o| o as O)
}

/// Decode the reader after entering the caller's Meta and Term contexts, so local declarations
/// and universe assignments are already synchronized with the native elaborator.
fn decode_reader<C: Core>(rt: &mut Rt<MetaHost<C>>, reader: Ref) -> RuntimeResult<DoCtx<C>> {
    let mi = reader.field(0);
    let m = reader_expr(rt, mi.field(0))?;
    let u: Level = handles::to_level(&mut rt.host, mi.field(1))?;
    let v: Level = handles::to_level(&mut rt.host, mi.field(2))?;
    let muts = boundary::objs(reader.field(1).raw()).iter().map(|&mv| {
        let mv = unsafe { Ref::from_raw(mv) };
        let ident = syntax::of_lean(&mut rt.host, mv.field(0))?;
        let name = ident.ident_name().ok_or_else(|| Trap("do mutable binding is missing its identifier".into()))?;
        let base_id = mv.field(1);
        let base = match rt.host.hs.fvar_of.get(&super::NameKey(base_id.raw())) {
            Some(&id) => id,
            None => {
                let e = handles::undeclared_fvar(&mut rt.host, base_id);
                rt.elab().m.fvar_id(e)
            }
        };
        Ok(MutVar { name, ident, base, erased: mv.scalar_field::<u8>(2, 0) != 0 })
    }).collect::<RuntimeResult<Vec<_>>>()?;
    let block_ty = reader_expr(rt, reader.field(3))?;
    let ci = reader.field(4);
    let ret = ci.field(0);
    let ty = reader_expr(rt, ret.field(0))?;
    let k = ret.field(1).to_owned();
    let ret = ReturnCont { ty, k: Rc::new(move |e, ctx, value| {
        e.lean_do_op_with_action(ctx, "Leap.runDoReturn", &k, Some(value))
    }) };
    let ci = ContInfo { ret, brk: decode_jump(ci.field(1)), cont: decode_jump(ci.field(2)) };
    let liveness = match reader.scalar_field::<u8>(6, 0) {
        0 => CodeLiveness::DeadSyntactically,
        1 => CodeLiveness::DeadSemantically,
        _ => CodeLiveness::Alive,
    };
    Ok(DoCtx { mi: MonadInfo { m, u, v }, liveness, muts: Rc::new(muts), block_ty, ci: Rc::new(ci), ops: Some(reader.field(5).to_owned()) })
}

fn reader_expr<C: Core>(rt: &mut Rt<MetaHost<C>>, value: Ref) -> RuntimeResult<Expr> {
    let value = handles::to_expr(&mut rt.host, value)?;
    Ok(boundary::in_context(rt, value))
}

fn decode_jump<C: Core>(jump: Ref) -> Option<DoK<C>> {
    if jump.is_scalar() {
        return None;
    }
    let action = jump.field(0).to_owned();
    Some(Rc::new(move |e, ctx| e.lean_do_op_with_action(ctx, "Leap.runDoAction", &action, None)))
}

impl<C: Core> Elab<C> {
    fn lean_do_op_with_action(&mut self, ctx: &DoCtx<C>, function: &str, action: &Obj, value: Option<Expr>) -> R<Expr> {
        let reference = self.get_ref().clone();
        self.run_do_frame(ctx, &reference, value.as_slice(), |rt, spec, reader| {
            let f = super::fun(rt, function);
            let value = value.map(|v| handles::expr(&mut rt.host, v));
            let mut args = vec![spec.raw() as u64, reader as u64, action.borrow().raw() as u64];
            args.extend(value.iter().map(|e| e.borrow().raw() as u64));
            args.push(bx(0) as u64);
            rt.call_borrowing(f, &args).map(|o| unsafe { Obj::from_raw(o as O) })
        }, decode_expr)
    }
}

pub(super) fn run_native_action<C: Core>(rt: &mut Rt<MetaHost<C>>, id: usize, reader: Ref, arg: Option<Expr>) -> RuntimeResult<R<Expr>> {
    let ctx = decode_reader(rt, reader)?;
    let arg = arg.map(|arg| boundary::in_context(rt, arg));
    let e = rt.elab();
    let action = id.checked_sub(e.do_action_base).and_then(|i| e.do_actions.get(i)).cloned();
    let Some(action) = action else { return Ok(Err(Ex::error("do continuation belongs to a finished declaration"))) };
    Ok(action(e, &ctx, arg))
}
