//! Standalone direct-LLVM executable builder (`leap-llvm-exe`).
//!
//! Reads `.ir`/`.olean` closures via `lean_rt::images::Images`, extracts per-module compiler
//! metadata (`ExeMeta`), compiles user modules directly to LLVM IR via `lean_native::exe`,
//! optimizes with bundled `opt -O3` + `llc -O3`, and links a standalone native executable with
//! bundled `rust-lld` against stock Lean's runtime and core archives (`--stock-toolchain <DIR>`).
#![forbid(unsafe_code)]

use lean_native::exe_build::{
    LinkOptions, compile_exe_modules, link_executable, stock_runtime_archives,
};
use lean_native::exe_meta::{
    ExeModuleInfo, ExeName, extract_exe_program, extract_world_deltas_from_images,
    verify_flat_base_parity,
};
use lean_rt::images::Images;
use lean_rt::obj::Obj;
use lean_rt::views::Name;
use rustc_hash::{FxHashMap, FxHashSet};
use std::path::PathBuf;

#[derive(Clone, Copy, PartialEq, Eq)]
enum CoreLayer {
    Init,
    Std,
    Lean,
    Lake,
}

fn core_layer(name: &ExeName) -> Option<CoreLayer> {
    if name.is_in_namespace("Init") {
        Some(CoreLayer::Init)
    } else if name.is_in_namespace("Std") {
        Some(CoreLayer::Std)
    } else if name.is_in_namespace("Lean") {
        Some(CoreLayer::Lean)
    } else if name.is_in_namespace("Lake") {
        Some(CoreLayer::Lake)
    } else {
        None
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut search: Vec<PathBuf> = Vec::new();
    let mut root_mod: Option<String> = None;
    let mut stock_toolchain: Option<PathBuf> = None;
    let mut cache_dir: Option<PathBuf> = None;
    let mut out_bin: Option<PathBuf> = None;
    let mut extra_inputs: Vec<PathBuf> = Vec::new();
    let mut support_interpreter = false;
    let mut verify_flat_base = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--search" => {
                search.push(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--root" => {
                root_mod = Some(args[i + 1].clone());
                i += 2;
            }
            "--stock-toolchain" => {
                stock_toolchain = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--cache" => {
                cache_dir = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--out" => {
                out_bin = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--extra" => {
                extra_inputs.push(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--support-interpreter" => {
                support_interpreter = true;
                i += 1;
            }
            "--verify-flat-base" => {
                verify_flat_base = true;
                i += 1;
            }
            other => {
                eprintln!("unknown argument: {other}");
                std::process::exit(2);
            }
        }
    }

    if verify_flat_base {
        let roots: Vec<lean_rt::obj::Ref<'static, Name>> = ["Init", "Std", "Lean", "Lake"]
            .into_iter()
            .map(|s| Obj::<Name>::of_str(s).persist())
            .collect();
        let images = Images::imported(search, &roots, &mut |_| None)
            .unwrap_or_else(|e| panic!("Images::imported(base): {e}"));
        let entries = extract_world_deltas_from_images(&images);
        match verify_flat_base_parity(&entries) {
            Ok((nm, nd, bytes, dur)) => {
                println!(
                    "PASS [FlatBaseWorld parity] ({nm} modules, {nd} decls, {:.2} MiB, checksum+load {:.2} ms)",
                    bytes as f64 / (1024.0 * 1024.0),
                    dur.as_secs_f64() * 1000.0
                );
                return;
            }
            Err(e) => {
                eprintln!("FAIL [FlatBaseWorld parity]: {e}");
                std::process::exit(1);
            }
        }
    }

    let root_mod_str = root_mod.expect("--root required");
    let stock_toolchain = stock_toolchain.expect("--stock-toolchain required");
    let cache_dir = cache_dir.expect("--cache required");
    let out_bin = out_bin.expect("--out required");

    let t_total = std::time::Instant::now();
    let root_obj = Obj::<Name>::of_str(&root_mod_str).persist();
    let root_name = ExeName::from_lean(root_obj);
    let images = Images::imported(search, &[root_obj], &mut |_| None)
        .unwrap_or_else(|e| panic!("Images::imported({root_mod_str}): {e}"));

    let (mut world, all_mods) = extract_exe_program(&images, &root_name);

    // Compute reachable modules from `root_name`. When `root_name` uses the module system and does
    // not export dynamic symbols (`--support-interpreter`), `main` calls `runtime_initialize_*` so
    // `meta import` edges of `module` files are unreachable at run time (and do not pull `libLean.a`
    // or `libLake.a` into the link). A legacy (non-`module`) root calls `initialize_*` (all phases),
    // which reaches `meta import`s of imported `module` files.
    let by_name: FxHashMap<&ExeName, usize> = all_mods
        .iter()
        .enumerate()
        .map(|(i, m)| (&m.module_name, i))
        .collect();
    let root_is_module = by_name
        .get(&root_name)
        .is_some_and(|&idx| all_mods[idx].is_module);
    let skip_meta = root_is_module && !support_interpreter;
    let mut runtime_reachable: FxHashSet<ExeName> = FxHashSet::default();
    let mut stack = vec![root_name.clone()];
    while let Some(cur) = stack.pop() {
        if !runtime_reachable.insert(cur.clone()) {
            continue;
        }
        if let Some(&idx) = by_name.get(&cur) {
            let m = &all_mods[idx];
            for imp in &m.imports {
                if skip_meta && m.is_module && imp.is_meta {
                    continue;
                }
                stack.push(imp.module.clone());
            }
        }
    }

    let mut has_std = false;
    let mut has_lean = false;
    let mut has_lake = false;
    let mut proj_mods: Vec<ExeModuleInfo<'_>> = Vec::new();

    for info in all_mods {
        let is_rt = runtime_reachable.contains(&info.module_name);
        if info.module_name == root_name {
            proj_mods.push(info);
            continue;
        }
        match core_layer(&info.module_name) {
            Some(CoreLayer::Init) => {
                world.mark_stock_core(&info.module_name);
            }
            Some(CoreLayer::Std) => {
                if is_rt {
                    has_std = true;
                }
                world.mark_stock_core(&info.module_name);
            }
            Some(CoreLayer::Lean) => {
                if is_rt {
                    has_lean = true;
                }
                world.mark_stock_core(&info.module_name);
            }
            Some(CoreLayer::Lake) => {
                if is_rt {
                    has_lake = true;
                }
                world.mark_stock_core(&info.module_name);
            }
            None => {
                if is_rt {
                    proj_mods.push(info);
                }
            }
        }
    }

    let (proj_objs, pstats) = compile_exe_modules(&proj_mods, &world, &cache_dir)
        .unwrap_or_else(|e| panic!("compiling project modules: {e}"));

    let runtime_libs = stock_runtime_archives(&stock_toolchain, has_std, has_lean, has_lake)
        .unwrap_or_else(|e| panic!("stock runtime archives: {e}"));
    let sysroot = stock_toolchain.join("lib");

    let t_link = std::time::Instant::now();
    let link_opts = LinkOptions {
        sysroot: &sysroot,
        export_dynamic: support_interpreter,
    };
    if let Err(e) = link_executable(&proj_objs, &runtime_libs, &extra_inputs, &link_opts, &out_bin) {
        eprintln!("linking {}: {e}", out_bin.display());
        std::process::exit(1);
    }
    let link_ms = t_link.elapsed().as_millis() as u64;
    let exe_bytes = std::fs::metadata(&out_bin).map_or(0, |m| m.len());
    let total_ms = t_total.elapsed().as_millis() as u64;

    println!(
        "{{\"root\":\"{root_mod_str}\",\"project_modules\":{},\"project_compiled\":{},\"emit_ll_ms\":{},\"compile_o_ms\":{},\"link_ms\":{link_ms},\"total_ms\":{total_ms},\"exe_bytes\":{exe_bytes}}}",
        pstats.total_modules,
        pstats.compiled_modules,
        pstats.emit_ll_ms,
        pstats.compile_o_ms,
    );
}
