#![forbid(unsafe_code)]

use lean_native::{compile, emit, link, tools};
use lean_rt::interp::{Host, R, Rt};
use lean_rt::native::{Image, ModuleSource};
use lean_rt::obj::{Obj, Ref};
use lean_rt::view::{Array, Nat, Opt, Str};
use lean_rt::views::{IrArg, IrDecl, IrDeclInfo, IrExpr, IrFnBody, IrLitVal, IrParam, IrType, Name};
use leap_sys::process;
use std::io::{Read, Write};

struct TestHost;
impl Host for TestHost {
    fn can_hold_local_handles(&self) -> bool { false }
    fn ext_tag(_: &mut Rt<Self>, _: Ref<'_>) -> R<usize> { unreachable!() }
    fn ext_proj<'a>(_: &mut Rt<Self>, _: Ref<'a>, _: usize) -> R<Ref<'a>> { unreachable!() }
    fn ext_sproj(_: &mut Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> R<u64> { unreachable!() }
}

fn mk_decl_call(name: &str, callee: &str) -> Obj<IrDecl> {
    let p = Obj::<IrParam>::new(Obj::<Nat>::small(0), true, Obj::<IrType>::object());
    let xs: Obj<Array<IrParam>> = Obj::array([p.erase()].into_iter()).downcast().unwrap();
    let arg = Obj::<IrArg>::var(Obj::<Nat>::small(0));
    let ys: Obj<Array<IrArg>> = Obj::array([arg.erase()].into_iter()).downcast().unwrap();
    let e = Obj::<IrExpr>::fap(Obj::<Name>::of_str(callee), ys);
    let body = Obj::<IrFnBody>::vdecl(
        Obj::<Nat>::small(1),
        Obj::<IrType>::object(),
        e,
        Obj::<IrFnBody>::ret(Obj::<IrArg>::var(Obj::<Nat>::small(1))),
    );
    let none: Obj<Opt<Name>> = Obj::scalar(0).downcast().unwrap();
    let info = Obj::<IrDeclInfo>::new(none, Obj::<Nat>::small(0), Obj::<Nat>::small(1));
    Obj::<IrDecl>::fdecl(Obj::<Name>::of_str(name), xs, Obj::<IrType>::object(), body, info)
}

fn mk_decl_str_lit(name: &str, text: &str) -> Obj<IrDecl> {
    let p = Obj::<IrParam>::new(Obj::<Nat>::small(0), true, Obj::<IrType>::object());
    let xs: Obj<Array<IrParam>> = Obj::array([p.erase()].into_iter()).downcast().unwrap();
    let s = Obj::<Str>::string_of(text);
    let e = Obj::<IrExpr>::lit(Obj::<IrLitVal>::str_(s));
    let body = Obj::<IrFnBody>::vdecl(
        Obj::<Nat>::small(1),
        Obj::<IrType>::object(),
        e,
        Obj::<IrFnBody>::ret(Obj::<IrArg>::var(Obj::<Nat>::small(1))),
    );
    let none: Obj<Opt<Name>> = Obj::scalar(0).downcast().unwrap();
    let info = Obj::<IrDeclInfo>::new(none, Obj::<Nat>::small(0), Obj::<Nat>::small(1));
    Obj::<IrDecl>::fdecl(Obj::<Name>::of_str(name), xs, Obj::<IrType>::object(), body, info)
}

/// Dedicated single-test binary so `fork()` runs with no sibling test threads.
/// Verifies that a forked child lazily initializing inherited native module tables exports
/// inherited slots cleanly to the parent, while filtering out libraries `dlopen`ed after `fork()`.
#[test]
fn fork_child_lazy_table_init_and_parent_slot_absorption() {
    let dir = std::env::temp_dir().join(format!("leap-lazy-native-fork-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("work")).unwrap();

    let decl_a = mk_decl_call("ForkA.entry", "ForkB.leaf");
    let decl_b = mk_decl_str_lit("ForkB.leaf", "fork-lazy-ok");
    let decl_unused = mk_decl_str_lit("ForkUnused.leaf", "unused");
    let decl_post = mk_decl_call("ForkPost.entry", "ForkB.leaf");
    let img_a = (decl_a.borrow().addr(), 64usize, [31u8; 32]);
    let img_b = (decl_b.borrow().addr(), 64usize, [32u8; 32]);
    let img_unused = (decl_unused.borrow().addr(), 64usize, [34u8; 32]);
    let img_post = (decl_post.borrow().addr(), 64usize, [33u8; 32]);

    let layout = emit::Layout {
        profile: false,
        indirect: Default::default(),
        exported: Default::default(),
    };
    let bin = tools();
    let build_so = |name: &str, mods: &[(&str, &str, (usize, usize, [u8; 32]), Ref<'_, IrDecl>)]| {
        let mut objects = Vec::new();
        let mut symbols = Vec::new();
        let mut all_prims = std::collections::BTreeSet::new();
        for &(mname, sym, (begin, size, hash), decl) in mods {
            let emitted = emit::emit_module(
                Obj::<Name>::of_str(mname).borrow(),
                &hash,
                emit::Source::Image(begin, size),
                &[decl],
                sym,
                &layout,
            );
            all_prims.extend(emitted.prims);
            let ll_path = dir.join("work").join(format!("{sym}.ll"));
            let obj_path = dir.join("work").join(format!("{sym}.o"));
            std::fs::write(&ll_path, emitted.ll).unwrap();
            compile(&bin, &ll_path, &obj_path, false).unwrap();
            objects.push(obj_path);
            symbols.push(sym.to_owned());
        }
        let prims: Vec<(String, String)> = all_prims.into_iter().collect();
        let lib = dir.join(name);
        link(&bin, &dir.join("work"), &symbols, &prims, &objects, &lib, false).unwrap();
        lib
    };
    let lib_inherited = build_so("inherited.so", &[
        ("ForkA", "leap_desc_fork_a", img_a, decl_a.borrow()),
        ("ForkB", "leap_desc_fork_b", img_b, decl_b.borrow()),
        ("ForkUnused", "leap_desc_fork_unused", img_unused, decl_unused.borrow()),
    ]);
    let lib_post = build_so("post.so", &[
        ("ForkPost", "leap_desc_fork_post", img_post, decl_post.borrow()),
    ]);

    let mut rt = Rt::new(TestHost);
    rt.add_ir_decl(decl_a.borrow());
    rt.add_ir_decl(decl_b.borrow());
    rt.add_ir_decl(decl_unused.borrow());
    rt.add_ir_decl(decl_post.borrow());
    rt.finish_imports();
    let mut src_inherited = |n: Ref<'_, Name>| match lean_rt::name::to_string(n).as_str() {
        "ForkA" => Some(ModuleSource::Image(Image { hash: img_a.2, begin: img_a.0, size: img_a.1, module_idx: None })),
        "ForkB" => Some(ModuleSource::Image(Image { hash: img_b.2, begin: img_b.0, size: img_b.1, module_idx: None })),
        "ForkUnused" => Some(ModuleSource::Image(Image { hash: img_unused.2, begin: img_unused.0, size: img_unused.1, module_idx: None })),
        _ => None,
    };
    rt.load_native(&lib_inherited, &mut src_inherited).unwrap();
    assert_eq!(rt.initialized_native_tables(), 0, "parent starts with zero initialized tables before fork");

    let (mut rd, mut wr) = std::io::pipe().unwrap();
    if let Some((pid, _pidfd)) = process::fork_child_pidfd("testing lazy native fork slot absorption").unwrap() {
        drop(wr);
        let mut buf = Vec::new();
        rd.read_to_end(&mut buf).unwrap();
        let status = process::wait(pid).unwrap();
        assert_eq!(status, 0, "forked child exited with status {status:#x}");
        let (learned, learned_tables): (Vec<(usize, u32, u32)>, Vec<usize>) =
            bincode::deserialize(&buf).unwrap();
        assert_eq!(learned.len(), 1, "child must export only the inherited module slot, got {learned:?}");
        assert_eq!(
            learned_tables.len(),
            2,
            "child must export both inherited initialized tables (ForkA + ForkB) and exclude post-fork ForkPost, got {learned_tables:?}"
        );
        // Parent absorbs slots (ForkA) and tables (ForkB), initializing both before executing anything.
        assert_eq!(rt.initialized_native_tables(), 0);
        assert_eq!(rt.absorb_slots(&learned), 1);
        assert_eq!(rt.initialized_native_tables(), 1);
        assert_eq!(rt.absorb_tables(&learned_tables), 1);
        assert_eq!(rt.initialized_native_tables(), 2);
        let f_entry = rt.fun_id_of(Obj::<Name>::of_str("ForkA.entry").borrow());
        let res = rt.call_values(f_entry, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))]).unwrap();
        assert_eq!(res.borrow().str(), "fork-lazy-ok");
        assert_eq!(rt.initialized_native_tables(), 2);

        // Exercise `save_resolved_slots` + `warm_native_tables` through a real loader-derived directory
        // over `Init.Prelude` (no artificial directory key).
        let libdir_out = std::process::Command::new("lean")
            .arg("--print-libdir")
            .current_dir(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("lean-meta"))
            .output()
            .expect("running lean --print-libdir");
        assert!(libdir_out.status.success(), "lean --print-libdir failed");
        let libdir = std::path::PathBuf::from(String::from_utf8(libdir_out.stdout).unwrap().trim());
        let decl_real = mk_decl_call("WarmReal.pred", "Nat.pred");
        let decl_real_unused = mk_decl_str_lit("WarmUnused.leaf", "unused");
        let build_decl_so = |name: &str, mods: &[(&str, &str, [u8; 32], Ref<'_, IrDecl>)]| {
            let mut objects = Vec::new();
            let mut symbols = Vec::new();
            let mut all_prims = std::collections::BTreeSet::new();
            for &(mname, sym, content, decl) in mods {
                let emitted = emit::emit_module(
                    Obj::<Name>::of_str(mname).borrow(),
                    &content,
                    emit::Source::Declarations,
                    &[decl],
                    sym,
                    &layout,
                );
                all_prims.extend(emitted.prims);
                let ll_path = dir.join("work").join(format!("{sym}.ll"));
                let obj_path = dir.join("work").join(format!("{sym}.o"));
                std::fs::write(&ll_path, emitted.ll).unwrap();
                compile(&bin, &ll_path, &obj_path, false).unwrap();
                objects.push(obj_path);
                symbols.push(sym.to_owned());
            }
            let prims: Vec<(String, String)> = all_prims.into_iter().collect();
            let lib = dir.join(name);
            link(&bin, &dir.join("work"), &symbols, &prims, &objects, &lib, false).unwrap();
            lib
        };
        let real_hash = [1u8; 32];
        let unused_hash = [2u8; 32];
        let lib_real = build_decl_so("warm_real.so", &[
            ("WarmReal", "leap_desc_warm_real", real_hash, decl_real.borrow()),
            ("WarmUnused", "leap_desc_warm_unused", unused_hash, decl_real_unused.borrow()),
        ]);
        let startup_cache = dir.join("startup").join("ir-functions.bin");
        std::fs::create_dir_all(startup_cache.parent().unwrap()).unwrap();
        let load_real_rt = || {
            let root = Obj::<Name>::of_str("Init.Prelude").persist();
            let mut im = lean_rt::images::Images::imported(vec![libdir.clone()], &[root], &mut |_| None).unwrap();
            let mut h = blake3::Hasher::new();
            for m in im.modules() {
                h.update(&m.ir_fingerprint());
            }
            im.registration_cache = Some(lean_rt::images::RegistrationCache {
                dir_name: "startup".to_string(),
                write_path: Some(startup_cache.clone()),
                identity: h.finalize(),
            });
            let (mut rt_real, im) = lean_rt::load::load(TestHost, im, &[], |_| {}).unwrap();
            let slots_dir = dir.join("slots");
            rt_real.set_slots_cache(lean_rt::native::SlotsCache {
                read_dirs: vec![slots_dir.clone()],
                write_dir: Some(slots_dir),
            });
            rt_real.add_ir_decl(decl_real.borrow());
            rt_real.add_ir_decl(decl_real_unused.borrow());
            let decls_real = [decl_real.borrow()];
            let decls_unused = [decl_real_unused.borrow()];
            let loaded = rt_real.load_native(&lib_real, &mut |n| match lean_rt::name::to_string(n).as_str() {
                "WarmReal" => Some(ModuleSource::Declarations { content: real_hash, decls: &decls_real }),
                "WarmUnused" => Some(ModuleSource::Declarations { content: unused_hash, decls: &decls_unused }),
                _ => None,
            }).unwrap();
            assert_eq!(loaded.modules, 2);
            assert_eq!(loaded.functions, 2);
            (rt_real, im)
        };
        let (mut rt_save, _im_save) = load_real_rt();
        assert!(startup_cache.exists(), "first load must publish ir-functions.bin so second load restores MappedRows");
        assert_eq!(rt_save.initialized_native_tables(), 0);
        let f_pred = rt_save.fun_id_of(Obj::<Name>::of_str("WarmReal.pred").borrow());
        let five = Obj::<Nat>::small(5).erase();
        let four = rt_save.call_values(f_pred, vec![lean_rt::typed::Value::Obj(five)]).unwrap();
        assert_eq!(four.borrow().downcast::<Nat>().unwrap().to_u64_wrapping(), 4);
        assert_eq!(rt_save.initialized_native_tables(), 1);
        rt_save.save_resolved_slots();

        let (mut rt_warm, _im_warm) = load_real_rt();
        assert_eq!(rt_warm.initialized_native_tables(), 0);
        assert_eq!(rt_warm.warm_native_tables(), 1, "only WarmReal has persisted resolved slots");
        assert_eq!(rt_warm.initialized_native_tables(), 1);
        let f_pred2 = rt_warm.fun_id_of(Obj::<Name>::of_str("WarmReal.pred").borrow());
        let six = Obj::<Nat>::small(6).erase();
        let five_res = rt_warm.call_values(f_pred2, vec![lean_rt::typed::Value::Obj(six)]).unwrap();
        assert_eq!(five_res.borrow().downcast::<Nat>().unwrap().to_u64_wrapping(), 5);
        assert_eq!(rt_warm.initialized_native_tables(), 1, "WarmUnused stays uninitialized");

        // Second fork check: a deferred `ProvidedIr::Deferred` module with `l.kind == 2` literal and
        // `SlotName::Image` call starts unmapped in the parent, is mapped by the forked child after
        // `fork()`, and its learned slots/tables are absorbed by the parent.
        let compact_ir = |decl: Obj<IrDecl>, base: usize, path: &std::path::Path| -> ([u8; 32], usize) {
            let empty = Obj::array(std::iter::empty());
            let decls = Obj::array([decl.erase()].into_iter());
            let ext_pair = Obj::ctor(0, [Obj::<Name>::of_str("Lean.IR.declMapExt").erase(), decls], 0);
            let entries = Obj::array([ext_pair].into_iter());
            let mdata = Obj::ctor(
                0,
                [
                    empty.borrow().to_owned(),
                    empty.borrow().to_owned(),
                    empty.borrow().to_owned(),
                    empty,
                    entries,
                    Obj::scalar(0),
                    Obj::scalar(0),
                ],
                1,
            );
            let compacted = lean_rt::region::compact(mdata.borrow(), base, &mut |_| Err("unexpected external".into())).unwrap();
            let hash = *blake3::hash(&compacted.bytes).as_bytes();
            let len = compacted.bytes.len();
            std::fs::write(path, &compacted.bytes).unwrap();
            (hash, len)
        };
        let dp_a = dir.join("fork_def_a.ir");
        let dp_b = dir.join("fork_def_b.ir");
        let (dh_a, dlen_a) = compact_ir(mk_decl_call("ForkDefA.entry", "ForkDefB.leaf"), 0x2100_0000_0000, &dp_a);
        let (dh_b, dlen_b) = compact_ir(mk_decl_str_lit("ForkDefB.leaf", "fork-deferred-lit"), 0x2100_1000_0000, &dp_b);
        let extract_decl = |reg: lean_rt::region::Region| -> Ref<'static, IrDecl> {
            reg.root().field(lean_rt::region::module_data::ENTRIES).array_get(0).field(1).array_get(0).downcast::<IrDecl>().unwrap()
        };
        let c_reg_a = lean_rt::region::map_section(&dp_a, &std::fs::File::open(&dp_a).unwrap(), 0, dlen_a, &dh_a).unwrap();
        let c_reg_b = lean_rt::region::map_section(&dp_b, &std::fs::File::open(&dp_b).unwrap(), 0, dlen_b, &dh_b).unwrap();
        let lib_def = build_so("deferred.so", &[
            ("ForkDefA", "leap_desc_fork_def_a", (c_reg_a.begin, c_reg_a.size, c_reg_a.fingerprint), extract_decl(c_reg_a)),
            ("ForkDefB", "leap_desc_fork_def_b", (c_reg_b.begin, c_reg_b.size, c_reg_b.fingerprint), extract_decl(c_reg_b)),
        ]);
        let def_cache = dir.join("startup_def").join("ir-functions.bin");
        std::fs::create_dir_all(def_cache.parent().unwrap()).unwrap();
        let empty_imports = lean_rt::obj::Persistent::empty_array();
        let make_def_images = || {
            let specs = [("ForkDefA", dp_a.clone(), dlen_a, dh_a), ("ForkDefB", dp_b.clone(), dlen_b, dh_b)];
            let roots = [Obj::<Name>::of_str("ForkDefA").persist(), Obj::<Name>::of_str("ForkDefB").persist()];
            let mut im = lean_rt::images::Images::imported_by_name(Vec::new(), &roots, &mut |n| {
                let text = lean_rt::name::to_string(n);
                let (_, path, len, hash) = specs.iter().find(|s| s.0 == text)?;
                let (path, len, hash) = (path.clone(), *len, *hash);
                let fp = lean_rt::region::section_fingerprint(&hash);
                let olean_path = path.clone();
                Some(lean_rt::images::Provided {
                    ir: Some(lean_rt::images::ProvidedIr::Deferred(lean_rt::images::DeferredIr {
                        fingerprint: fp,
                        imports: empty_imports,
                        map: Box::new(move || {
                            lean_rt::region::map_section(&path, &std::fs::File::open(&path).unwrap(), 0, len, &hash).unwrap()
                        }),
                    })),
                    olean: lean_rt::images::ProvidedOlean::Deferred(lean_rt::images::DeferredOlean {
                        fingerprint: fp,
                        map: Box::new(move || {
                            let r = lean_rt::region::map_section(&olean_path, &std::fs::File::open(&olean_path).unwrap(), 0, len, &hash).unwrap();
                            [r, r, r]
                        }),
                    }),
                    cold_olean: None,
                    is_module: false,
                    path: dp_a.clone(),
                })
            }).unwrap();
            let mut h = blake3::Hasher::new();
            for m in im.modules() { h.update(&m.ir_fingerprint()); }
            im.registration_cache = Some(lean_rt::images::RegistrationCache {
                read_paths: vec![def_cache.clone()],
                write_path: Some(def_cache.clone()),
                identity: h.finalize(),
            });
            im
        };
        {
            let (_rt_c, _im_c) = lean_rt::load::load(TestHost, make_def_images(), &[], |_| {}).unwrap();
            assert!(def_cache.exists());
        }
        let (mut rt_def, im_def) = lean_rt::load::load(TestHost, make_def_images(), &[], |_| {}).unwrap();
        let def_by_name: std::collections::HashMap<String, (usize, [u8; 32])> = im_def
            .modules()
            .iter()
            .enumerate()
            .map(|(i, m)| (lean_rt::name::to_string(m.name), (i, m.ir_fingerprint())))
            .collect();
        rt_def.load_native(&lib_def, &mut |n| {
            let &(idx, fp) = def_by_name.get(&lean_rt::name::to_string(n))?;
            Some(ModuleSource::Image(Image { hash: fp, begin: 0, size: 0, module_idx: Some(idx) }))
        }).unwrap();
        let decl_go = mk_decl_call("ForkDefHarness.go", "ForkDefA.entry");
        let go_hash = [9u8; 32];
        let lib_go = build_decl_so("fork_def_harness.so", &[
            ("ForkDefHarness", "leap_desc_fork_def_harness", go_hash, decl_go.borrow()),
        ]);
        rt_def.add_ir_decl(decl_go.borrow());
        let go_decls = [decl_go.borrow()];
        rt_def.load_native(&lib_go, &mut |n| {
            (lean_rt::name::to_string(n) == "ForkDefHarness").then_some(ModuleSource::Declarations {
                content: go_hash,
                decls: &go_decls,
            })
        }).unwrap();
        assert!(im_def.modules().iter().all(|m| m.mapped_ir().is_none()), "deferred IR must stay unmapped before fork");
        let (mut rd2, mut wr2) = std::io::pipe().unwrap();
        if let Some((pid2, _pidfd2)) = process::fork_child_pidfd("testing deferred native module after fork").unwrap() {
            drop(wr2);
            let mut buf2 = Vec::new();
            rd2.read_to_end(&mut buf2).unwrap();
            let status2 = process::wait(pid2).unwrap();
            assert_eq!(status2, 0, "deferred fork child exited with status {status2:#x}");
            let (learned2, tables2): (Vec<(usize, u32, u32)>, Vec<usize>) = bincode::deserialize(&buf2).unwrap();
            assert_eq!(learned2.len(), 2, "child resolves ForkDefHarness->ForkDefA and ForkDefA->ForkDefB, got {learned2:?}");
            assert_eq!(tables2.len(), 3, "child initializes ForkDefHarness, ForkDefA, and ForkDefB tables, got {tables2:?}");
            assert!(im_def.modules().iter().all(|m| m.mapped_ir().is_none()), "parent stays unmapped until absorption");
            assert_eq!(rt_def.absorb_slots(&learned2), 2);
            assert_eq!(rt_def.absorb_tables(&tables2), 1);
            let f_go = rt_def.fun_id_of(Obj::<Name>::of_str("ForkDefHarness.go").borrow());
            let r_def = rt_def.call_values(f_go, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))]).unwrap();
            assert_eq!(r_def.borrow().str(), "fork-deferred-lit");
            assert!(rt_def.ran_from_ir().is_empty());
        } else {
            drop(rd2);
            rt_def.begin_learning();
            let f_go = rt_def.fun_id_of(Obj::<Name>::of_str("ForkDefHarness.go").borrow());
            let r_def = rt_def.call_values(f_go, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))]);
            if r_def.ok().map(|v| v.borrow().str().to_owned()).as_deref() != Some("fork-deferred-lit")
                || !rt_def.ran_from_ir().is_empty()
                || im_def.modules().iter().any(|m| m.mapped_ir().is_none())
            {
                process::exit_now(21);
            }
            let payload2 = bincode::serialize(&(rt_def.learned_slots(), rt_def.learned_tables())).unwrap();
            if wr2.write_all(&payload2).is_err() {
                process::exit_now(22);
            }
            drop(wr2);
            process::exit_now(0);
        }
        let _ = std::fs::remove_dir_all(&dir);
    } else {
        drop(rd);
        rt.begin_learning();
        let mut src_post = |n: Ref<'_, Name>| match lean_rt::name::to_string(n).as_str() {
            "ForkPost" => Some(ModuleSource::Image(Image { hash: img_post.2, begin: img_post.0, size: img_post.1, module_idx: None })),
            _ => None,
        };
        if rt.load_native(&lib_post, &mut src_post).is_err() {
            process::exit_now(10);
        }
        let f_a = rt.fun_id_of(Obj::<Name>::of_str("ForkA.entry").borrow());
        let f_post = rt.fun_id_of(Obj::<Name>::of_str("ForkPost.entry").borrow());
        let r1 = rt.call_values(f_a, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))]);
        let r2 = rt.call_values(f_post, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))]);
        if r1.ok().map(|v| v.borrow().str().to_owned()).as_deref() != Some("fork-lazy-ok")
            || r2.ok().map(|v| v.borrow().str().to_owned()).as_deref() != Some("fork-lazy-ok")
            || rt.initialized_native_tables() != 3
        {
            process::exit_now(11);
        }
        let payload = bincode::serialize(&(rt.learned_slots(), rt.learned_tables())).unwrap();
        if wr.write_all(&payload).is_err() {
            process::exit_now(12);
        }
        drop(wr);
        process::exit_now(0);
    }
}
