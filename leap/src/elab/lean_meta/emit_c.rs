//! Emit C from the producing environment (`lean -c <fname>`). The impure declaration bodies
//! required by EmitC are local to the module and cannot be recovered from an imported IR.
#![forbid(unsafe_code)]
use super::{Core, Elab, Meta, Trap, env, frame, io_value, syntax};
use lean_rt::obj::Obj;
use lean_rt::typed::Erased;
use lean_rt::views::Syntax;

/// Emit C source for the current module (`lean -c <fname>`), matching `Lean.Compiler.LCNF.emitC`
/// in `Lean/Shell.lean`.
pub(crate) fn emit_c_source<C: Core>(e: &mut Elab<C>) -> Result<String, String> {
    let module = e.module;
    let mut meta = Meta::enter(e).ok_or("emitting C requires the compiler")?;
    let rt = &mut meta.rt;
    let mut emit = || -> lean_rt::interp::R<String> {
        let spec = frame::current_scope_spec(
            rt,
            frame::FrameIn {
                lctx: crate::meta::Ctx(0),
                roots: &[],
                ref_stx: Obj::<Syntax>::missing(),
                command: true,
            },
        )?;
        let state = lean_rt::calls::frame_spec_core_state(rt, spec.borrow(), Erased)?;
        let state = rt.new_ref(state);
        let ctx = lean_rt::calls::frame_spec_core_context(rt, spec, Erased)?;
        let ctx = io_value(rt, ctx, "creating the C emitter context")?;
        let name = syntax::lean_name_owned(&mut rt.host, module);
        let f = rt
            .find_str("Lean.Compiler.LCNF.emitC")
            .ok_or_else(|| Trap("missing Lean.Compiler.LCNF.emitC".into()))?;
        let out = env::helper_obj(rt, f, vec![name.erase(), ctx.erase(), state.erase(), Obj::scalar(0)])?;
        if out.borrow().obj_tag() != 0 {
            return Err(Trap("Lean.Compiler.LCNF.emitC failed while emitting C".into()));
        }
        Ok(out.borrow().field(0).str().to_owned())
    };
    emit().map_err(|Trap(message)| message)
}
