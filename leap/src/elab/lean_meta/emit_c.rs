//! Emit C from the producing environment. The impure declaration bodies required
//! by EmitC are local to the module and cannot be recovered from an imported IR.
#![forbid(unsafe_code)]
use super::{Core, Elab, Meta, Trap, env, frame, io_value, syntax};
use lean_rt::obj::{Any, Obj};
use lean_rt::typed::Erased;
use lean_rt::view::{Array, Prod};
use lean_rt::views::{LcnfSignature, Name, PersistentEnvExtension, Syntax, TreeImpl, TreeImplView};

pub(crate) struct Emitted {
    pub source: String,
    pub references: Vec<String>,
}

pub(crate) fn emit_c<C: Core>(e: &mut Elab<C>) -> Result<Option<Emitted>, String> {
    let module = e.module;
    let mut meta = Meta::enter(e).ok_or("emitting C requires the compiler")?;
    let rt = &mut meta.rt;
    let mut emit = || -> lean_rt::interp::R<Option<Emitted>> {
        let spec = frame::current_scope_spec(
            rt,
            frame::FrameIn {
                lctx: crate::meta::Ctx(0),
                roots: &[],
                ref_stx: Obj::<Syntax>::missing(),
                command: true,
            },
        )?;
        let env = spec.borrow().env().erase().to_owned();
        // A scoped set_option may have ended by now. Read the outstanding
        // work, not the persistent entry list: resumeCompilation erases a
        // group from the NameMap but keeps its entry for leanir.
        let ext = rt
            .find_str("Lean.Compiler.LCNF.postponedCompileDeclsExt")
            .ok_or_else(|| Trap("missing postponedCompileDeclsExt".into()))?;
        let ext = rt.call_objs(ext, Vec::new())?;
        let ext = ext
            .borrow()
            .downcast::<PersistentEnvExtension<Any, Any, Any>>()
            .map_err(Trap)?;
        let pending = lean_rt::calls::pext_get_state(
            rt,
            Obj::scalar(0),
            ext,
            env.clone(),
            ext.to_env_extension().async_mode(),
            Obj::<Name>::anonymous_impl(),
            false,
        )?;
        let pending = pending
            .borrow()
            .downcast::<Prod<Any, TreeImpl<Name, Any>>>()
            .map_err(Trap)?;
        if !matches!(pending.snd().view(), TreeImplView::Leaf) {
            return Ok(None);
        }
        let state = lean_rt::calls::frame_spec_core_state(rt, spec.borrow(), Erased)?;
        let state = rt.new_ref(state);
        let ctx = lean_rt::calls::frame_spec_core_context(rt, spec, Erased)?;
        let ctx = io_value(rt, ctx, "creating the C emitter context")?;
        let name = syntax::lean_name_owned(&mut rt.host, module);
        let mut run = |function: &str, mut args: Vec<Obj>| {
            let f = rt
                .find_str(function)
                .ok_or_else(|| Trap(format!("missing {function}")))?;
            args.extend([ctx.clone().erase(), state.clone().erase(), Obj::scalar(0)]);
            let out = env::helper_obj(rt, f, args)?;
            if out.borrow().obj_tag() != 0 {
                return Err(Trap(format!("{function} failed while emitting C")));
            }
            Ok(out.borrow().field(0).to_owned())
        };
        let decls = run("Lean.Compiler.LCNF.getLocalImpureDecls", vec![])?;
        let used = run("Lean.Compiler.LCNF.collectUsedDecls", vec![decls.clone()])?;
        let code = run("Lean.Compiler.LCNF.emitCForDecls", vec![name.erase(), decls])?;
        let signatures = used
            .borrow()
            .field(1)
            .downcast::<Array<LcnfSignature>>()
            .map_err(Trap)?;
        // Match EmitC.toCName, including the C name of an @[export].
        let export = rt
            .find_str("Lean.getExportNameFor?")
            .ok_or_else(|| Trap("missing Lean.getExportNameFor?".into()))?;
        let stem = rt
            .find_str("Lean.getSymbolStem")
            .ok_or_else(|| Trap("missing Lean.getSymbolStem".into()))?;
        let main = Obj::<lean_rt::views::Name>::of_str("main");
        let mut references = Vec::with_capacity(signatures.len());
        for sig in signatures.iter() {
            let args = || vec![env.clone(), sig.name().erase().to_owned()];
            let alias = rt.call_objs(export, args())?;
            let symbol = if alias.borrow().obj_tag() != 0 {
                let name = alias
                    .borrow()
                    .field(0)
                    .downcast::<lean_rt::views::Name>()
                    .map_err(Trap)?;
                lean_rt::name::to_string(name)
            } else if sig.name().eq(main.borrow()) {
                "_lean_main".to_owned()
            } else {
                rt.call_objs(stem, args())?.borrow().str().to_owned()
            };
            references.push(symbol);
        }
        Ok(Some(Emitted {
            source: code.borrow().str().to_owned(),
            references,
        }))
    };
    emit().map_err(|Trap(message)| message)
}
