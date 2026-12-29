//! Build, cache, and link standalone native executables through bundled LLVM (`opt`, `llc`,
//! `rust-lld`) against stock Lean's runtime and core archives (`#![forbid(unsafe_code)]`).
#![forbid(unsafe_code)]

use crate::exe::emit_exe_module_with_refs_in_closure;
use crate::exe_meta::{ExeModuleInfo, ExeWorld};
use lean_rt::native::hex;
use rustc_hash::FxHashMap;
use std::path::{Path, PathBuf};
use std::process::Command;

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
const EXE_OPT: &[&str] = &["-O3", "-mtriple=x86_64-unknown-linux-gnu", "-mcpu=x86-64"];
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
const EXE_LLC: &[&str] = &[
    "-O3",
    "-mtriple=x86_64-unknown-linux-gnu",
    "-mcpu=x86-64",
    "-relocation-model=pic",
    "-function-sections",
    "-data-sections",
    "-filetype=obj",
];

// Floating-point contraction stays off to match stock `LEANC_EXTRA_FLAGS` (`-ffp-contract=off`):
// emitted IR uses plain `fmul`/`fadd` without the `contract` fast-math flag (which x86-64 honors
// directly; passing `-fp-contract` on x86-64 only emits an llc warning), and aarch64 pins
// `-fp-contract=off` explicitly in `EXE_LLC`.
#[cfg(all(target_arch = "aarch64", target_os = "linux"))]
const EXE_OPT: &[&str] = &["-O3", "-mtriple=aarch64-unknown-linux-gnu", "-mcpu=generic"];
#[cfg(all(target_arch = "aarch64", target_os = "linux"))]
const EXE_LLC: &[&str] = &[
    "-O3",
    "-mtriple=aarch64-unknown-linux-gnu",
    "-mcpu=generic",
    "-relocation-model=pic",
    "-fp-contract=off",
    "-function-sections",
    "-data-sections",
    "-filetype=obj",
];

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
const EXE_OPT: &[&str] = &["-O3", "-mtriple=arm64-apple-macosx14.0", "-mcpu=apple-m1"];
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
const EXE_LLC: &[&str] = &[
    "-O3",
    "-mtriple=arm64-apple-macosx14.0",
    "-mcpu=apple-m1",
    "-relocation-model=pic",
    "-function-sections",
    "-data-sections",
    "-filetype=obj",
];

pub fn exe_compiler_id() -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(include_bytes!("exe.rs"));
    h.update(include_bytes!("exe_borrow.rs"));
    h.update(include_bytes!("exe_flat_loop.rs"));
    h.update(include_bytes!("exe_lean_h.rs"));
    h.update(include_bytes!("exe_build.rs"));
    h.update(include_bytes!("exe_meta.rs"));
    h.update(EXE_OPT.join(" ").as_bytes());
    h.update(EXE_LLC.join(" ").as_bytes());
    h.update(env!("LEAP_LLVM_VERSION").as_bytes());
    *h.finalize().as_bytes()
}

pub struct CompileStats {
    pub total_modules: usize,
    pub compiled_modules: usize,
    pub emit_ll_ms: u64,
    pub compile_o_ms: u64,
    pub total_ll_bytes: usize,
}

/// Emit and compile a batch of modules into cached `.o` files under `cache_dir/objects/`.
pub fn compile_exe_modules(
    modules: &[ExeModuleInfo<'_>],
    world: &ExeWorld,
    cache_dir: &Path,
) -> Result<(Vec<PathBuf>, CompileStats), String> {
    let objects_dir = cache_dir.join("objects");
    let work_dir = cache_dir.join("work");
    std::fs::create_dir_all(&objects_dir).map_err(|e| e.to_string())?;
    std::fs::create_dir_all(&work_dir).map_err(|e| e.to_string())?;

    let id = exe_compiler_id();
    let bin = crate::tools();

    let t_emit = std::time::Instant::now();
    let mut objects = Vec::with_capacity(modules.len());
    let mut jobs: Vec<(String, PathBuf, PathBuf)> = Vec::new();
    let mut total_ll_bytes = 0usize;

    let mut world_abi_hasher = blake3::Hasher::new();
    world.hash_global_abi(&mut world_abi_hasher);
    let world_abi_hash = *world_abi_hasher.finalize().as_bytes();

    let mut mod_imports: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    for m in modules {
        if let Some(mid) = world.module_id(&m.module_name) {
            let imps: Vec<u32> = m
                .imports
                .iter()
                .filter_map(|imp| world.module_id(&imp.module))
                .collect();
            mod_imports.insert(mid, imps);
        }
    }

    for m in modules {
        let mut closure = crate::exe_meta::ModSet::default();
        let mut stack: Vec<u32> = m
            .imports
            .iter()
            .filter_map(|imp| world.module_id(&imp.module))
            .collect();
        while let Some(cur) = stack.pop() {
            if !closure.contains(cur) {
                closure.insert(cur);
                if let Some(imps) = mod_imports.get(&cur) {
                    stack.extend(imps.iter().copied());
                }
            }
        }
        let ll = emit_exe_module_with_refs_in_closure(m, world, Some(&closure)).0;
        total_ll_bytes += ll.len();
        let mut h = blake3::Hasher::new();
        h.update(&id);
        h.update(&world_abi_hash);
        m.hash_meta(&mut h);
        h.update(ll.as_bytes());
        let key = hex(&h.finalize().as_bytes()[..16]);
        let obj = objects_dir.join(format!("{key}.o"));
        if !crate::used(&obj) {
            let ll_path = work_dir.join(format!("{key}-{}.ll", leap_sys::fs::unique_name()));
            std::fs::write(&ll_path, &ll).map_err(|e| e.to_string())?;
            jobs.push((m.module_name.to_string(), ll_path, obj.clone()));
        }
        objects.push(obj);
    }
    let emit_ll_ms = t_emit.elapsed().as_millis() as u64;

    let t_comp = std::time::Instant::now();
    let compiled_modules = jobs.len();
    let jobs = std::sync::Mutex::new(jobs);
    let failed = std::sync::Mutex::new(Vec::<String>::new());
    let workers = std::thread::available_parallelism()
        .map_or(4, |n| n.get())
        .min(compiled_modules.max(1));

    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let Some((name, ll_path, obj_path)) = jobs.lock().unwrap().pop() else {
                    break;
                };
                if let Err(e) = compile_ll_to_o(&bin, &ll_path, &obj_path) {
                    failed.lock().unwrap().push(format!("{name}: {e}"));
                }
            });
        }
    });
    let failed = failed.into_inner().unwrap();
    if !failed.is_empty() {
        return Err(failed.join("\n"));
    }
    let compile_o_ms = t_comp.elapsed().as_millis() as u64;

    Ok((
        objects,
        CompileStats {
            total_modules: modules.len(),
            compiled_modules,
            emit_ll_ms,
            compile_o_ms,
            total_ll_bytes,
        },
    ))
}

/// Compile in-memory LLVM IR text directly to a relocatable object file `obj` via bundled `opt`/`llc`,
/// writing atomically through a temporary file next to `obj`.
pub fn compile_ll_str_to_obj(ll_src: &str, obj: &Path) -> Result<(), String> {
    let bin = crate::tools();
    if let Some(parent) = obj.parent() {
        std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    }
    let ll = obj.with_extension(format!("ll.tmp.{}", leap_sys::fs::unique_name()));
    std::fs::write(&ll, ll_src).map_err(|e| format!("{}: {e}", ll.display()))?;
    compile_ll_to_o(&bin, &ll, obj)
}

fn compile_ll_to_o(bin: &Path, ll: &Path, obj: &Path) -> Result<(), String> {
    let bc = ll.with_extension("bc");
    let tmp = obj.with_extension(format!("o.tmp{}", leap_sys::fs::unique_name()));
    let res = crate::run(Command::new(bin.join("opt")).args(EXE_OPT).arg(ll).arg("-o").arg(&bc))
        .and_then(|()| crate::run(Command::new(bin.join("llc")).args(EXE_LLC).arg(&bc).arg("-o").arg(&tmp)))
        .and_then(|()| std::fs::rename(&tmp, obj).map_err(|e| e.to_string()));
    let _ = std::fs::remove_file(&bc);
    let _ = std::fs::remove_file(ll);
    if res.is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
    res
}

fn linux_dyn_linker() -> &'static str {
    #[cfg(target_arch = "x86_64")]
    {
        "/lib64/ld-linux-x86-64.so.2"
    }
    #[cfg(target_arch = "aarch64")]
    {
        "/lib/ld-linux-aarch64.so.1"
    }
}

/// Link options for `link_executable`.
#[derive(Clone, Debug)]
pub struct LinkOptions<'a> {
    /// Stock Lean toolchain `lib/` directory containing glibc stubs, CRT objects, and support archives.
    pub sysroot: &'a Path,
    /// Export dynamic symbols (`--export-dynamic`) for `supportInterpreter`.
    pub export_dynamic: bool,
}

/// Collect stock runtime/support archive paths from a Lean toolchain or executable kit directory.
///
/// Order matches stock `Lean.Compiler.FFI.getBuiltinLinkerFlags (linkStatic := true)`, omitting
/// `libLean.a`, `libLake.a`, `libleancpp.a`, `libStd.a` unless requested.
pub fn stock_runtime_archives(
    stock_root: &Path,
    need_std: bool,
    need_lean: bool,
    need_lake: bool,
) -> Result<Vec<PathBuf>, String> {
    let lib = stock_root.join("lib");
    let lib_lean = lib.join("lean");
    let req = |p: PathBuf| -> Result<PathBuf, String> {
        if p.is_file() {
            Ok(p)
        } else {
            Err(format!("missing stock archive {}", p.display()))
        }
    };
    let mut out = Vec::new();
    if need_lake {
        out.push(req(lib_lean.join("libLake.a"))?);
    }
    if need_lean {
        out.push(req(lib_lean.join("libleancpp.a"))?);
        out.push(req(lib_lean.join("libLean.a"))?);
        let export_a = lib_lean.join("libLeanExport.a");
        if export_a.is_file() {
            out.push(export_a);
        }
    }
    if need_std || need_lean || need_lake {
        out.push(req(lib_lean.join("libStd.a"))?);
    }
    out.push(req(lib_lean.join("libInit.a"))?);
    out.push(req(lib_lean.join("libleanrt.a"))?);
    out.push(req(lib_lean.join("libcadical.a"))?);
    for name in [
        "libgmp.a",
        "libuv.a",
        "libssl.a",
        "libcrypto.a",
        "libc++.a",
        "libc++abi.a",
        "libunwind.a",
    ] {
        out.push(req(lib.join(name))?);
    }
    Ok(out)
}

fn find_sysroot_file(sr: &Path, name: &str) -> Result<PathBuf, String> {
    let direct = sr.join(name);
    if direct.is_file() {
        return Ok(direct);
    }
    let clang_dir = sr.join("clang");
    if let Ok(vers) = std::fs::read_dir(&clang_dir) {
        for v in vers.flatten() {
            let lib_dir = v.path().join("lib");
            if let Ok(triples) = std::fs::read_dir(&lib_dir) {
                for t in triples.flatten() {
                    let cand = t.path().join(name);
                    if cand.is_file() {
                        return Ok(cand);
                    }
                }
            }
        }
    }
    Err(format!("missing {name} under {}", sr.display()))
}

/// Link project `.o` files, stock archives, and optional user `.o`/`.a` inputs into a standalone
/// Linux native executable using bundled `rust-lld` against the stock toolchain sysroot.
pub fn link_executable(
    project_objs: &[PathBuf],
    runtime_libs: &[PathBuf],
    extra_inputs: &[PathBuf],
    opts: &LinkOptions<'_>,
    output: &Path,
) -> Result<(), String> {
    let bin = crate::tools();
    let lld = bin.join("rust-lld");
    let tmp = output.with_extension(format!("tmp.{}", leap_sys::fs::unique_name()));
    if let Some(parent) = output.parent() {
        std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    }

    let sr = opts.sysroot;
    let req = |p: PathBuf| -> Result<PathBuf, String> {
        if p.is_file() {
            Ok(p)
        } else {
            Err(format!("missing sysroot file {}", p.display()))
        }
    };
    let scrt1 = req(sr.join("Scrt1.o"))?;
    let crti = req(sr.join("crti.o"))?;
    let crtbegin = find_sysroot_file(sr, "clang_rt.crtbegin.o")?;
    let crtend = find_sysroot_file(sr, "clang_rt.crtend.o")?;
    let crtn = req(sr.join("crtn.o"))?;
    let builtins = find_sysroot_file(sr, "libclang_rt.builtins.a")?;
    let glibc = sr.join("glibc");
    let libc_nonshared = req(glibc.join("libc_nonshared.a"))?;
    let libpthread_nonshared = req(glibc.join("libpthread_nonshared.a"))?;
    let ld_so = req(glibc.join("ld.so"))?;
    let _ = ld_so;

    let mut cmd = Command::new(&lld);
    cmd.args([
        "-flavor",
        "gnu",
        "-pie",
        "--eh-frame-hdr",
        "--gc-sections",
        "-dynamic-linker",
        linux_dyn_linker(),
    ]);
    if opts.export_dynamic {
        cmd.arg("--export-dynamic");
    }
    cmd.arg("-o")
        .arg(&tmp)
        .arg(&scrt1)
        .arg(&crti)
        .arg(&crtbegin)
        .arg(format!("-L{}", glibc.display()))
        .arg(format!("-L{}", sr.display()))
        .args(project_objs)
        .args(extra_inputs)
        .arg("--start-group")
        .args(runtime_libs)
        .arg(&builtins)
        .arg("--end-group")
        .args([
            "-lm",
            "-lpthread",
            "-ldl",
            "-lrt",
            "-lc",
        ])
        .arg(&libc_nonshared)
        .args(["--as-needed", "-l:ld.so", "--no-as-needed"])
        .arg(&libpthread_nonshared)
        .arg(&crtend)
        .arg(&crtn);

    crate::run(&mut cmd)?;
    std::fs::rename(&tmp, output).map_err(|e| e.to_string())?;
    Ok(())
}
