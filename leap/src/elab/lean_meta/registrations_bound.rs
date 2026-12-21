//! The runtime's primitives and the meta layer's overrides each replace a function of the toolchain.
#![forbid(unsafe_code)]

/// Every name registered as a primitive or override is a function of the toolchain's images or the host's own
/// (`unbound_registrations`; the host's own `leap.macro` and the language server's `LeapServer` aside), and the registrations that name a
/// compiler specialization (a `_at_` or `spec_N` component), which a toolchain's compiler may name otherwise, are those
/// `specialization_overrides.txt` lists.
#[test]
fn registrations_bind_toolchain_functions() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        // The toolchain's library and the meta layer's build, as `lean --print-libdir` and `lake build` place them.
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        let out = std::process::Command::new("lean").arg("--print-libdir").current_dir(root.join("lean-meta")).output().expect("running lean");
        let lib = String::from_utf8(out.stdout).expect("utf-8");
        let path = format!("{}:{}", lib.trim(), root.join("lean-meta/.lake/build/lib/lean").display());
        // Two namespaces have no image here: `leap.macro`, the host's own functions it creates as the image loads
        // (`macro_methods`), and `LeapServer`, the language server's adapter, which leap's language server builds.
        let names: Vec<String> = super::toolchain_images(&path).into_iter().map(|(n, _)| n).collect();
        let (mut rt, mut im) = super::load_rt::<crate::meta::Meta>(super::load_images(&path, names), None);
        let unbound: Vec<&str> = rt.unbound_registrations().into_iter()
            .filter(|n| !n.starts_with("leap.macro.") && !n.starts_with("LeapServer.")).collect();
        assert!(unbound.is_empty(), "registered names that no toolchain function has:\n{}", unbound.join("\n"));
        // `pure_effect_epoch` relies on `unsafeBaseIO` staying bound (covered by `unbound_registrations` above),
        // overridden (so `lean-native` keeps it in `indirect` and native code cannot direct-call it), and marked
        // `@[noinline]` in the toolchain (`Lean.Compiler.inlineAttrs`, `InlineAttributeKind.noinline` = 1).
        let unsafe_base_io = lean_rt::obj::Obj::<lean_rt::views::Name>::of_str("unsafeBaseIO");
        assert!(!rt.runs_from_ir(unsafe_base_io.borrow()), "unsafeBaseIO must stay overridden/indirect for pure_effect_epoch");
        let mut unsafe_base_io_noinline = false;
        for i in 0..im.modules().len() {
            let Ok(parts) = im.olean(i) else { continue };
            for part in parts {
                let Some(entries) = lean_rt::images::Images::entries(part.root(), "Lean.Compiler.inlineAttrs") else { continue };
                for k in 0..entries.array_size() {
                    let entry = entries.array_get(k);
                    if entry.field(0).downcast::<lean_rt::views::Name>().is_ok_and(|n| n.eq(unsafe_base_io.borrow())) {
                        assert_eq!(entry.field(1).unbox(), 1, "unsafeBaseIO inline attribute is no longer @[noinline]");
                        unsafe_base_io_noinline = true;
                    }
                }
            }
        }
        assert!(unsafe_base_io_noinline, "unsafeBaseIO is missing @[noinline] in Lean.Compiler.inlineAttrs");
        let specializations: Vec<&str> = rt.registered_names().into_iter()
            .filter(|n| n.split('.').any(|c| c == "_at_" || c.strip_prefix("spec_").is_some_and(|i| i.parse::<u32>().is_ok())))
            .collect();
        let listed: Vec<&str> = include_str!("specialization_overrides.txt").lines().collect();
        if specializations != listed {
            eprintln!("registrations naming a specialization:\n{}", specializations.join("\n"));
        }
        assert_eq!(specializations, listed, "specialization_overrides.txt is not the list of registrations naming a specialization");
    }).unwrap().join().unwrap();
}
