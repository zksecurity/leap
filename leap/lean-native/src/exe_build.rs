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
    "-fp-contract=off",
    "-function-sections",
    "-data-sections",
    "-filetype=obj",
];

pub fn exe_compiler_id() -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(include_bytes!("exe.rs"));
    h.update(include_bytes!("exe_borrow.rs"));
    h.update(include_bytes!("exe_lean_h.rs"));
    h.update(include_bytes!("exe_build.rs"));
    h.update(include_bytes!("exe_meta.rs"));
    h.update(EXE_OPT.join(" ").as_bytes());
    h.update(EXE_LLC.join(" ").as_bytes());
    h.update(env!("LEAP_LLVM_VERSION").as_bytes());
    *h.finalize().as_bytes()
}

/// Machine-code compilation flags mapped from Lake `moreLeancArgs` / `weakLeancArgs` onto
/// bundled `opt` and `llc`. Harmless C-frontend flags (`-W...`, `-fbracket-depth=...`,
/// `-mstackrealign`, `-DNDEBUG`, etc.) are accepted quietly; other unrecognized flags are
/// recorded in `unapplied_flags` so the caller can warn once per target. Preprocessor flags
/// (`-I`, `-D`, `-U`, `-isystem`, `-include`) are forwarded to `clang` when compiling companion
/// `@[extern c inline]` shims.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ExeCompileFlags {
    pub opt_level: Option<String>,
    pub mcpu: Option<String>,
    pub mattrs: Vec<String>,
    pub debug: bool,
    pub frame_pointer: bool,
    pub c_shim_args: Vec<String>,
    pub unapplied_flags: Vec<String>,
}

fn is_quiet_leanc_flag(arg: &str) -> bool {
    arg == "-w"
        || arg.starts_with("-W")
        || arg == "-DNDEBUG"
        || arg == "-mstackrealign"
        || arg.starts_with("-fbracket-depth=")
        || arg.starts_with("-fvisibility=")
        || arg.starts_with("-fdiagnostics-color")
        || arg.starts_with("-std=")
        || arg.starts_with("-ferror-limit=")
        || arg.starts_with("-ftemplate-depth=")
        || matches!(
            arg,
            "-fPIC"
                | "-fpic"
                | "-fPIE"
                | "-fpie"
                | "-pipe"
                | "-c"
                | "-fno-common"
                | "-fwrapv"
                | "-fno-strict-aliasing"
                | "-ffp-contract=off"
                | "-fdata-sections"
                | "-ffunction-sections"
                | "-m64"
                | "-fcolor-diagnostics"
                | "-fno-color-diagnostics"
                | "-pedantic"
                | "-pedantic-errors"
                | "-fexceptions"
                | "-fno-exceptions"
                | "-frtti"
                | "-fno-rtti"
        )
}

impl ExeCompileFlags {
    /// Parse machine-code flags from Lake `weakLeancArgs` followed by `leancArgs` (later flags win).
    pub fn from_leanc_args<'a>(args: impl IntoIterator<Item = &'a str>) -> Self {
        let mut out = Self::default();
        let mut iter = args.into_iter();
        while let Some(arg) = iter.next() {
            match arg {
                "-O0" | "-O1" | "-O2" | "-O3" | "-Os" | "-Oz" => {
                    out.opt_level = Some(arg.to_owned());
                }
                "-O" => out.opt_level = Some("-O1".to_owned()),
                "-g" | "-g1" | "-g2" | "-g3" | "-ggdb" | "-gdwarf" => out.debug = true,
                "-g0" => out.debug = false,
                "-fno-omit-frame-pointer" => out.frame_pointer = true,
                "-fomit-frame-pointer" => out.frame_pointer = false,
                "-fbracket-depth" => {
                    let _ = iter.next();
                }
                "-I" | "-D" | "-U" | "-isystem" | "-include" => {
                    if let Some(val) = iter.next() {
                        out.c_shim_args.push(arg.to_owned());
                        out.c_shim_args.push(val.to_owned());
                    }
                }
                _ if arg.starts_with("-gdwarf-") => out.debug = true,
                _ if (arg.starts_with("-I")
                    || arg.starts_with("-D")
                    || arg.starts_with("-U"))
                    && arg.len() > 2 =>
                {
                    out.c_shim_args.push(arg.to_owned());
                }
                _ if arg.starts_with("-isystem") && arg.len() > 8 => {
                    out.c_shim_args.push(arg.to_owned());
                }
                _ => {
                    if cfg!(target_arch = "x86_64") {
                        if let Some(arch) = arg.strip_prefix("-march=")
                            && !arch.is_empty()
                        {
                            out.mcpu = Some(arch.to_owned());
                            continue;
                        }
                        if let Some(feat) = arg.strip_prefix("-mno-")
                            && is_x86_mattr(feat)
                        {
                            out.mattrs.push(format!("-{feat}"));
                            continue;
                        }
                        if let Some(feat) = arg.strip_prefix("-m")
                            && is_x86_mattr(feat)
                        {
                            out.mattrs.push(format!("+{feat}"));
                            continue;
                        }
                    } else if cfg!(target_arch = "aarch64") {
                        if let Some(cpu) = arg.strip_prefix("-mcpu=")
                            && !cpu.is_empty()
                        {
                            out.mcpu = Some(cpu.to_owned());
                            continue;
                        }
                    }
                    if !is_quiet_leanc_flag(arg) && !out.unapplied_flags.iter().any(|u| u == arg) {
                        out.unapplied_flags.push(arg.to_owned());
                    }
                }
            }
        }
        out
    }

    pub fn hash_into(&self, h: &mut blake3::Hasher) {
        let opt = self.opt_level.as_deref().unwrap_or("");
        h.update(&(opt.len() as u64).to_le_bytes()).update(opt.as_bytes());
        let cpu = self.mcpu.as_deref().unwrap_or("");
        h.update(&(cpu.len() as u64).to_le_bytes()).update(cpu.as_bytes());
        h.update(&(self.mattrs.len() as u64).to_le_bytes());
        for a in &self.mattrs {
            h.update(&(a.len() as u64).to_le_bytes()).update(a.as_bytes());
        }
        h.update(&[u8::from(self.debug), u8::from(self.frame_pointer)]);
        h.update(&(self.c_shim_args.len() as u64).to_le_bytes());
        for a in &self.c_shim_args {
            h.update(&(a.len() as u64).to_le_bytes()).update(a.as_bytes());
        }
    }

    fn size_opt_attr(&self) -> Option<&'static str> {
        match self.opt_level.as_deref() {
            Some("-Os") => Some("optsize"),
            Some("-Oz") => Some("minsize optsize"),
            _ => None,
        }
    }

    /// Codegen and preprocessor flags to pass to `clang -emit-llvm` when compiling `@[extern c inline]`
    /// shims for bitcode linking into the module's `.llvm.o`. Always passes `-g0` so shim bitcode
    /// has no conflicting DWARF metadata when linked into a `-g` Lean module.
    pub fn shim_clang_args(&self) -> Vec<String> {
        let mut args = Vec::new();
        args.push(self.opt_level.clone().unwrap_or_else(|| "-O3".to_owned()));
        args.push("-g0".to_owned());
        if self.frame_pointer {
            args.push("-fno-omit-frame-pointer".to_owned());
        }
        if let Some(cpu) = &self.mcpu {
            if cfg!(target_arch = "x86_64") {
                args.push(format!("-march={cpu}"));
            } else if cfg!(target_arch = "aarch64") {
                args.push(format!("-mcpu={cpu}"));
            }
        }
        for attr in &self.mattrs {
            if let Some(feat) = attr.strip_prefix('+') {
                args.push(format!("-m{feat}"));
            } else if let Some(feat) = attr.strip_prefix('-') {
                args.push(format!("-mno-{feat}"));
            }
        }
        args.extend(self.c_shim_args.iter().cloned());
        args
    }

    fn opt_args(&self) -> Vec<String> {
        let mut args: Vec<String> = EXE_OPT.iter().map(|s| (*s).to_owned()).collect();
        if let Some(opt) = &self.opt_level {
            // LLVM `opt` dropped `-Os`/`-Oz` in favor of `-O2` + `optsize`/`minsize` function attributes.
            let opt_flag = match opt.as_str() {
                "-Os" | "-Oz" => "-O2",
                other => other,
            };
            if let Some(slot) = args.iter_mut().find(|a| a.starts_with("-O")) {
                *slot = opt_flag.to_owned();
            } else {
                args.push(opt_flag.to_owned());
            }
        }
        if let Some(cpu) = &self.mcpu {
            let flag = format!("-mcpu={cpu}");
            if let Some(slot) = args.iter_mut().find(|a| a.starts_with("-mcpu=")) {
                *slot = flag;
            } else {
                args.push(flag);
            }
        }
        if !self.mattrs.is_empty() {
            args.push(format!("-mattr={}", self.mattrs.join(",")));
        }
        args
    }

    fn llc_args(&self, force_o0: bool) -> Vec<String> {
        let mut args: Vec<String> = EXE_LLC.iter().map(|s| (*s).to_owned()).collect();
        let llc_opt = if force_o0 {
            Some("-O0")
        } else {
            self.opt_level.as_deref().map(|opt| match opt {
                "-Os" | "-Oz" => "-O2",
                other => other,
            })
        };
        if let Some(opt_flag) = llc_opt {
            if let Some(slot) = args.iter_mut().find(|a| a.starts_with("-O")) {
                *slot = opt_flag.to_owned();
            } else {
                args.push(opt_flag.to_owned());
            }
        }
        if let Some(cpu) = &self.mcpu {
            let flag = format!("-mcpu={cpu}");
            if let Some(slot) = args.iter_mut().find(|a| a.starts_with("-mcpu=")) {
                *slot = flag;
            } else {
                args.push(flag);
            }
        }
        if !self.mattrs.is_empty() {
            args.push(format!("-mattr={}", self.mattrs.join(",")));
        }
        if self.debug || self.frame_pointer {
            args.push("-frame-pointer=all".to_owned());
        }
        args
    }
}

fn is_x86_mattr(feat: &str) -> bool {
    matches!(
        feat,
        "sse3"
            | "ssse3"
            | "sse4.1"
            | "sse4.2"
            | "avx"
            | "avx2"
            | "avx512f"
            | "avx512bw"
            | "avx512cd"
            | "avx512dq"
            | "avx512vl"
            | "fma"
            | "bmi"
            | "bmi2"
            | "popcnt"
            | "lzcnt"
            | "aes"
            | "sha"
            | "f16c"
            | "pclmul"
            | "adx"
            | "rdseed"
            | "rdrnd"
    )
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
        let ll = emit_exe_module_with_refs_in_closure(m, world, Some(&closure), false).ll_ir;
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

    let default_flags = ExeCompileFlags::default();
    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let Some((name, ll_path, obj_path)) = jobs.lock().unwrap().pop() else {
                    break;
                };
                if let Err(e) = compile_ll_to_o(&bin, &ll_path, &obj_path, &default_flags) {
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

/// Attach `optsize` or `minsize optsize` function attributes to every `define` line for `-Os`/`-Oz`.
fn apply_size_opt_attrs(ll_src: &str, attr: &str) -> String {
    let mut out = String::with_capacity(ll_src.len() + 1024);
    for line in ll_src.lines() {
        if line.starts_with("define ") && line.ends_with(" {") {
            if let Some(pos) = line.rfind(" !dbg ") {
                out.push_str(&line[..pos]);
                out.push(' ');
                out.push_str(attr);
                out.push_str(&line[pos..]);
            } else {
                out.push_str(&line[..line.len() - 2]);
                out.push(' ');
                out.push_str(attr);
                out.push_str(" {");
            }
        } else {
            out.push_str(line);
        }
        out.push('\n');
    }
    out
}

/// Compile in-memory LLVM IR text directly to a relocatable object file `obj` via bundled `opt`/`llc`,
/// writing atomically through a temporary file next to `obj`.
pub fn compile_ll_str_to_obj(ll_src: &str, obj: &Path, flags: &ExeCompileFlags) -> Result<(), String> {
    compile_cgu_ll_to_obj(ll_src.to_owned(), false, obj, flags)
}

/// Cancellation token that tracks active LLVM subprocess PIDs so a cancelled background
/// compilation can terminate in-flight `opt`/`llc` processes immediately.
#[derive(Default)]
pub struct CancelGroup {
    cancelled: std::sync::atomic::AtomicBool,
    pids: std::sync::Mutex<Vec<u32>>,
}

impl CancelGroup {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn is_cancelled(&self) -> bool {
        self.cancelled.load(std::sync::atomic::Ordering::Acquire)
    }

    /// Mark cancelled and kill every currently registered child process with `SIGKILL`.
    pub fn cancel(&self) {
        let mut pids = self.pids.lock().unwrap_or_else(|e| e.into_inner());
        self.cancelled
            .store(true, std::sync::atomic::Ordering::Release);
        for pid in pids.drain(..) {
            let _ = leap_sys::process::kill_force(pid as i32, false, true);
        }
    }

    /// Register `pid` while the child is live; returns `false` if already cancelled.
    fn register(&self, pid: u32) -> bool {
        let mut pids = self.pids.lock().unwrap_or_else(|e| e.into_inner());
        if self.cancelled.load(std::sync::atomic::Ordering::Acquire) {
            return false;
        }
        pids.push(pid);
        true
    }

    /// Unregister `pid` before `wait()` reaps it so a recycled PID can never be signalled.
    fn unregister(&self, pid: u32) {
        let mut pids = self.pids.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(pos) = pids.iter().position(|&p| p == pid) {
            pids.swap_remove(pos);
        }
    }
}

/// Compile one in-memory LLVM IR CGU to relocatable object `obj` via piped `opt | llc` (zero
/// intermediate `.ll`/`.bc` files on disk), or directly via `llc -O0` when `is_cold` (unless
/// `-Os`/`-Oz` requests size optimization) or when `-O0` was explicitly requested. Takes ownership
/// of `ll_src` so the IR buffer is freed as soon as it is written into the pipe.
pub fn compile_cgu_ll_to_obj(
    ll_src: String,
    is_cold: bool,
    obj: &Path,
    flags: &ExeCompileFlags,
) -> Result<(), String> {
    compile_cgu_ll_to_obj_cancelable(ll_src, is_cold, obj, flags, None)
}

/// Like [`compile_cgu_ll_to_obj`], aborting immediately if `cancel` is triggered before or during
/// `opt`/`llc` execution.
pub fn compile_cgu_ll_to_obj_cancelable(
    ll_src: String,
    is_cold: bool,
    obj: &Path,
    flags: &ExeCompileFlags,
    cancel: Option<&CancelGroup>,
) -> Result<(), String> {
    use std::io::{Read, Write};
    use std::process::Stdio;

    if cancel.is_some_and(CancelGroup::is_cancelled) {
        return Err(String::from("cancelled"));
    }

    let bin = crate::tools();
    if let Some(parent) = obj.parent() {
        std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    }
    let tmp = obj.with_extension(format!("o.tmp{}", leap_sys::fs::unique_name()));
    let want_size_opt = matches!(flags.opt_level.as_deref(), Some("-Os") | Some("-Oz"));
    let direct_o0 = flags.opt_level.as_deref() == Some("-O0") || (is_cold && !want_size_opt);

    let res = if direct_o0 {
        let llc_args = flags.llc_args(true);
        let mut llc = Command::new(bin.join("llc"))
            .args(&llc_args)
            .arg("-")
            .arg("-o")
            .arg(&tmp)
            .stdin(Stdio::piped())
            .stdout(Stdio::null())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| format!("running llc: {e}"))?;
        let llc_pid = llc.id();
        if let Some(cg) = cancel
            && !cg.register(llc_pid)
        {
            let _ = llc.kill();
            let _ = llc.wait();
            let _ = std::fs::remove_file(&tmp);
            return Err(String::from("cancelled"));
        }
        let mut stdin = llc.stdin.take().expect("llc stdin");
        let mut stderr = llc.stderr.take().expect("llc stderr");
        let mut err_buf = Vec::new();
        leap_sys::process::scope(|s| {
            s.spawn(move || {
                let _ = stdin.write_all(ll_src.as_bytes());
                drop(ll_src);
                drop(stdin);
            });
            let _ = stderr.read_to_end(&mut err_buf);
        });
        if let Some(cg) = cancel {
            cg.unregister(llc_pid);
        }
        let status = llc.wait().map_err(|e| format!("waiting for llc: {e}"))?;
        if cancel.is_some_and(CancelGroup::is_cancelled) {
            Err(String::from("cancelled"))
        } else if status.success() {
            std::fs::rename(&tmp, obj).map_err(|e| e.to_string())
        } else {
            Err(format!("llc failed: {}", String::from_utf8_lossy(&err_buf).trim()))
        }
    } else {
        let ir_to_send = if let Some(attr) = flags.size_opt_attr() {
            let patched = apply_size_opt_attrs(&ll_src, attr);
            drop(ll_src);
            patched
        } else {
            ll_src
        };
        let opt_args = flags.opt_args();
        let llc_args = flags.llc_args(false);
        let mut opt = Command::new(bin.join("opt"))
            .args(&opt_args)
            .arg("-")
            .arg("-o")
            .arg("-")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| format!("running opt: {e}"))?;
        let opt_pid = opt.id();
        if let Some(cg) = cancel
            && !cg.register(opt_pid)
        {
            let _ = opt.kill();
            let _ = opt.wait();
            let _ = std::fs::remove_file(&tmp);
            return Err(String::from("cancelled"));
        }
        let opt_stdout = opt.stdout.take().expect("opt stdout");
        let llc_spawn = Command::new(bin.join("llc"))
            .args(&llc_args)
            .arg("-")
            .arg("-o")
            .arg(&tmp)
            .stdin(Stdio::from(opt_stdout))
            .stdout(Stdio::null())
            .stderr(Stdio::piped())
            .spawn();
        let mut llc = match llc_spawn {
            Ok(child) => child,
            Err(e) => {
                if let Some(cg) = cancel {
                    cg.unregister(opt_pid);
                }
                let _ = opt.kill();
                let _ = opt.wait();
                return Err(format!("running llc: {e}"));
            }
        };
        let llc_pid = llc.id();
        if let Some(cg) = cancel
            && !cg.register(llc_pid)
        {
            cg.unregister(opt_pid);
            let _ = llc.kill();
            let _ = opt.kill();
            let _ = llc.wait();
            let _ = opt.wait();
            let _ = std::fs::remove_file(&tmp);
            return Err(String::from("cancelled"));
        }
        let mut opt_stdin = opt.stdin.take().expect("opt stdin");
        let mut opt_stderr = opt.stderr.take().expect("opt stderr");
        let mut llc_stderr = llc.stderr.take().expect("llc stderr");
        let mut opt_err = Vec::new();
        let mut llc_err = Vec::new();
        leap_sys::process::scope(|s| {
            s.spawn(move || {
                let _ = opt_stdin.write_all(ir_to_send.as_bytes());
                drop(ir_to_send);
                drop(opt_stdin);
            });
            s.spawn(|| {
                let _ = opt_stderr.read_to_end(&mut opt_err);
            });
            let _ = llc_stderr.read_to_end(&mut llc_err);
        });
        if let Some(cg) = cancel {
            cg.unregister(llc_pid);
            cg.unregister(opt_pid);
        }
        let llc_status = llc.wait().map_err(|e| format!("waiting for llc: {e}"))?;
        let opt_status = opt.wait().map_err(|e| format!("waiting for opt: {e}"))?;
        if cancel.is_some_and(CancelGroup::is_cancelled) {
            Err(String::from("cancelled"))
        } else if opt_status.success() && llc_status.success() {
            std::fs::rename(&tmp, obj).map_err(|e| e.to_string())
        } else {
            let mut msg = String::new();
            let oe = String::from_utf8_lossy(&opt_err);
            let le = String::from_utf8_lossy(&llc_err);
            if !oe.trim().is_empty() {
                msg.push_str(oe.trim());
            }
            if !le.trim().is_empty() {
                if !msg.is_empty() {
                    msg.push_str(" | ");
                }
                msg.push_str(le.trim());
            }
            Err(format!("opt/llc failed: {msg}"))
        }
    };
    if res.is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
    res
}

/// Strip clang-emitted `"target-cpu"`, `"tune-cpu"`, and `"target-features"` attributes from
/// `attributes #N = { ... }` lines of an inline-C shim's IR (`llvm-link -S <shim.bc> -o -`)
/// before linking it with the Lean module IR into bitcode. Without this, clang's expanded feature
/// set (e.g. `+outline-atomics` on Linux aarch64, `+avx,+sse4.2,...` under `-mavx2` on x86-64, or
/// Apple silicon features on macOS) mismatches the Lean callers' attributes and causes LLVM's
/// `TTI::areInlineCompatible` to refuse inlining the shims.
fn strip_ir_target_cpu_features(ir: &str) -> String {
    let mut out = String::with_capacity(ir.len());
    for line in ir.split_inclusive('\n') {
        if !line.starts_with("attributes #") {
            out.push_str(line);
            continue;
        }
        let Some(open) = line.find('{') else {
            out.push_str(line);
            continue;
        };
        let Some(close) = line.rfind('}') else {
            out.push_str(line);
            continue;
        };
        let body = &line[open + 1..close];
        let mut kept = String::with_capacity(body.len());
        let bytes = body.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                i += 1;
            }
            if i >= bytes.len() {
                break;
            }
            let start = i;
            let mut in_quotes = false;
            while i < bytes.len() {
                let b = bytes[i];
                if b == b'\\' && in_quotes && i + 1 < bytes.len() {
                    i += 2;
                } else if b == b'"' {
                    in_quotes = !in_quotes;
                    i += 1;
                } else if !in_quotes && b.is_ascii_whitespace() {
                    break;
                } else {
                    i += 1;
                }
            }
            let tok = &body[start..i];
            if tok.starts_with("\"target-cpu\"=")
                || tok.starts_with("\"tune-cpu\"=")
                || tok.starts_with("\"target-features\"=")
            {
                continue;
            }
            if !kept.is_empty() {
                kept.push(' ');
            }
            kept.push_str(tok);
        }
        out.push_str(&line[..open + 1]);
        out.push(' ');
        if kept.is_empty() {
            // LLVM rejects empty `attributes #N = { }` groups.
            out.push_str("\"leap-shim\"=\"1\"");
        } else {
            out.push_str(&kept);
        }
        out.push(' ');
        out.push_str(&line[close..]);
    }
    out
}

/// Compile in-memory LLVM IR text, optionally linked with companion LLVM bitcode `extra_bc` via
/// bundled `llvm-link` (so `@[extern c inline]` shims inline directly into their callers), to a
/// relocatable object file `obj` via bundled `opt`/`llc`. Takes ownership of `ll_src` so the IR
/// string is freed as soon as it is written to disk or piped, before `llvm-link`/`opt`/`llc` finish.
pub fn compile_ll_str_with_bc_to_obj(
    ll_src: String,
    extra_bc: Option<&Path>,
    obj: &Path,
    flags: &ExeCompileFlags,
) -> Result<(), String> {
    let Some(shim_bc) = extra_bc else {
        return compile_cgu_ll_to_obj(ll_src, false, obj, flags);
    };
    let bin = crate::tools();
    if let Some(parent) = obj.parent() {
        std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    }
    let ll = obj.with_extension(format!("ll.tmp.{}", leap_sys::fs::unique_name()));
    if let Some(attr) = flags.size_opt_attr() {
        let patched = apply_size_opt_attrs(&ll_src, attr);
        drop(ll_src);
        std::fs::write(&ll, &patched).map_err(|e| format!("{}: {e}", ll.display()))?;
    } else {
        std::fs::write(&ll, &ll_src).map_err(|e| format!("{}: {e}", ll.display()))?;
        drop(ll_src);
    }
    // Normalize only the small inline-C shim bitcode (never the full Lean module) so large
    // modules stay binary bitcode through `llvm-link` and `opt` with no extra memory overhead.
    let mut norm_cmd = Command::new(bin.join("llvm-link"));
    norm_cmd.arg("-S").arg(shim_bc).args(["-o", "-"]);
    let out = norm_cmd.output().map_err(|e| format!("{norm_cmd:?}: {e}"));
    let out = match out {
        Ok(o) => o,
        Err(e) => {
            let _ = std::fs::remove_file(&ll);
            return Err(e);
        }
    };
    if !out.status.success() {
        let _ = std::fs::remove_file(&ll);
        return Err(format!(
            "{norm_cmd:?} failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let shim_text = match String::from_utf8(out.stdout) {
        Ok(s) => s,
        Err(e) => {
            let _ = std::fs::remove_file(&ll);
            return Err(format!("llvm-link output was not valid UTF-8: {e}"));
        }
    };
    let normalized_shim = strip_ir_target_cpu_features(&shim_text);
    drop(shim_text);
    let shim_ll = obj.with_extension(format!("shim.{}.ll", leap_sys::fs::unique_name()));
    if let Err(e) = std::fs::write(&shim_ll, &normalized_shim) {
        let _ = std::fs::remove_file(&ll);
        let _ = std::fs::remove_file(&shim_ll);
        return Err(format!("{}: {e}", shim_ll.display()));
    }
    drop(normalized_shim);

    let linked_bc = obj.with_extension(format!("linked.{}.bc", leap_sys::fs::unique_name()));
    let link_res = crate::run(
        Command::new(bin.join("llvm-link"))
            .arg(&ll)
            .arg(&shim_ll)
            .arg("-o")
            .arg(&linked_bc),
    );
    let _ = std::fs::remove_file(&ll);
    let _ = std::fs::remove_file(&shim_ll);
    if let Err(e) = link_res {
        let _ = std::fs::remove_file(&linked_bc);
        return Err(e);
    }
    compile_ll_to_o(&bin, &linked_bc, obj, flags)
}

fn compile_ll_to_o(bin: &Path, ll: &Path, obj: &Path, flags: &ExeCompileFlags) -> Result<(), String> {
    let bc = obj.with_extension(format!("opt.{}.bc", leap_sys::fs::unique_name()));
    let tmp = obj.with_extension(format!("o.tmp{}", leap_sys::fs::unique_name()));
    let opt_args = flags.opt_args();
    let llc_args = flags.llc_args(false);
    let res = crate::run(Command::new(bin.join("opt")).args(&opt_args).arg(ll).arg("-o").arg(&bc))
        .and_then(|()| crate::run(Command::new(bin.join("llc")).args(&llc_args).arg(&bc).arg("-o").arg(&tmp)))
        .and_then(|()| std::fs::rename(&tmp, obj).map_err(|e| e.to_string()));
    let _ = std::fs::remove_file(&bc);
    let _ = std::fs::remove_file(ll);
    if res.is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
    res
}

/// Merge multiple relocatable object files into a single relocatable object (`-r`)
/// (used when Lake's external-target link helper expects one `.o` per module).
pub fn merge_relocatable_objects(objs: &[PathBuf], output: &Path) -> Result<(), String> {
    let tmp = output.with_extension(format!("merged.o.tmp.{}", leap_sys::fs::unique_name()));
    #[cfg(target_os = "macos")]
    let mut cmd = {
        // lld's Mach-O driver (`rust-lld -flavor darwin`) does not implement `-r`; Apple's
        // `/usr/bin/ld` (from Xcode Command Line Tools, already required for macOS linking) does.
        // `-keep_private_externs` preserves `hidden` (`N_PEXT`) Lean internal symbols (`t_*`) so
        // other modules' `.o` files can still link against them after multi-CGU merging.
        let mut c = Command::new("/usr/bin/ld");
        c.args(["-r", "-keep_private_externs", "-arch", "arm64", "-o"])
            .arg(&tmp)
            .args(objs);
        c
    };
    #[cfg(not(target_os = "macos"))]
    let mut cmd = {
        let bin = crate::tools();
        let mut c = Command::new(bin.join("rust-lld"));
        c.args(["-flavor", "gnu", "-r", "-o"]).arg(&tmp).args(objs);
        c
    };
    let res = crate::run(&mut cmd)
        .and_then(|()| std::fs::rename(&tmp, output).map_err(|e| e.to_string()));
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_leanc_args_maps_machine_code_flags() {
        let f = ExeCompileFlags::from_leanc_args([
            "-O3",
            "-DNDEBUG",
            "-fbracket-depth=512",
            "-mstackrealign",
            "-O1",
            "-g",
            "-Wunused",
        ]);
        assert_eq!(f.opt_level.as_deref(), Some("-O1"));
        assert!(f.debug);
        assert!(f.unapplied_flags.is_empty(), "{:?}", f.unapplied_flags);
        assert!(f.opt_args().iter().any(|a| a == "-O1"));
        assert!(f.llc_args(false).iter().any(|a| a == "-O1"));
        assert!(f.llc_args(true).iter().any(|a| a == "-O0"));
        assert!(f.llc_args(false).iter().any(|a| a == "-frame-pointer=all"));

        let f_warn = ExeCompileFlags::from_leanc_args([
            "-Wall",
            "-fsanitize=address",
            "-fprofile-instr-generate",
            "-fcoverage-mapping",
            "-ffast-math",
            "-fstack-protector-strong",
            "-pg",
            "-fsanitize=address",
            "-fbracket-depth=512",
            "-mstackrealign",
            "-DNDEBUG",
        ]);
        assert_eq!(
            f_warn.unapplied_flags,
            vec![
                "-fsanitize=address",
                "-fprofile-instr-generate",
                "-fcoverage-mapping",
                "-ffast-math",
                "-fstack-protector-strong",
                "-pg",
            ]
        );

        let f_os = ExeCompileFlags::from_leanc_args(["-Os", "-g", "-g0", "-DFOO=1", "-I", "/tmp/inc"]);
        assert_eq!(f_os.opt_level.as_deref(), Some("-Os"));
        assert!(!f_os.debug);
        assert_eq!(f_os.size_opt_attr(), Some("optsize"));
        assert!(f_os.opt_args().iter().any(|a| a == "-O2"));
        assert!(f_os.llc_args(false).iter().any(|a| a == "-O2"));
        assert_eq!(f_os.c_shim_args, vec!["-DFOO=1", "-I", "/tmp/inc"]);
        assert!(f_os.shim_clang_args().iter().any(|a| a == "-Os"));
        assert!(f_os.shim_clang_args().iter().any(|a| a == "-DFOO=1"));

        let f_oz = ExeCompileFlags::from_leanc_args(["-Oz"]);
        assert_eq!(f_oz.size_opt_attr(), Some("minsize optsize"));
        let patched = apply_size_opt_attrs(
            "define dso_local i32 @f(i32 %x) nounwind !dbg !6 {\n  ret i32 %x\n}\n",
            "optsize",
        );
        assert!(
            patched.contains("define dso_local i32 @f(i32 %x) nounwind optsize !dbg !6 {"),
            "{patched}"
        );

        #[cfg(target_arch = "x86_64")]
        {
            let f_arch = ExeCompileFlags::from_leanc_args(["-march=x86-64-v3", "-mavx2", "-mno-fma"]);
            assert_eq!(f_arch.mcpu.as_deref(), Some("x86-64-v3"));
            assert_eq!(f_arch.mattrs, vec!["+avx2", "-fma"]);
            assert!(f_arch.opt_args().iter().any(|a| a == "-mcpu=x86-64-v3"));
            assert!(f_arch.llc_args(false).iter().any(|a| a == "-mattr=+avx2,-fma"));
        }
    }

    #[test]
    fn compile_ll_str_to_obj_handles_opt_levels_and_size_attrs() {
        let dir = std::env::temp_dir().join(format!("leap-opt-flags-{}", leap_sys::fs::unique_name()));
        std::fs::create_dir_all(&dir).unwrap();
        let ll = "define dso_local i32 @f(i32 %x) nounwind {\n  %y = add i32 %x, 1\n  ret i32 %y\n}\n";
        for args in [
            vec!["-O0"],
            vec!["-O1"],
            vec!["-O2"],
            vec!["-O3"],
            vec!["-Os"],
            vec!["-Oz"],
        ] {
            let flags = ExeCompileFlags::from_leanc_args(args.iter().copied());
            let obj = dir.join(format!("out{}.o", args[0]));
            compile_ll_str_to_obj(ll, &obj, &flags).unwrap_or_else(|e| panic!("failed {:?}: {e}", args));
            assert!(obj.is_file());
            let cold_obj = dir.join(format!("cold{}.o", args[0]));
            compile_cgu_ll_to_obj(ll.to_owned(), true, &cold_obj, &flags)
                .unwrap_or_else(|e| panic!("cold failed {:?}: {e}", args));
            assert!(cold_obj.is_file());
        }
        // Malformed IR must fail cleanly without deadlocking on piped stdin/stderr.
        let bad_obj = dir.join("bad.o");
        let err = compile_cgu_ll_to_obj(
            "not valid llvm ir".to_owned(),
            false,
            &bad_obj,
            &ExeCompileFlags::default(),
        );
        assert!(err.is_err());
        assert!(!bad_obj.exists());
        let cold_err = compile_cgu_ll_to_obj(
            "not valid llvm ir".to_owned(),
            true,
            &bad_obj,
            &ExeCompileFlags::default(),
        );
        assert!(cold_err.is_err());
        assert!(!bad_obj.exists());

        // Pre-cancelled CancelGroup aborts immediately without spawning or writing output.
        let cg = CancelGroup::new();
        cg.cancel();
        let cancel_obj = dir.join("cancelled.o");
        let cancel_err = compile_cgu_ll_to_obj_cancelable(
            ll.to_owned(),
            false,
            &cancel_obj,
            &ExeCompileFlags::default(),
            Some(&cg),
        );
        assert!(cancel_err.is_err());
        assert!(!cancel_obj.exists());

        // Cancelling a running child kills it immediately and removes any temp files.
        let live_cg = std::sync::Arc::new(CancelGroup::new());
        let mut big_ll = String::new();
        for i in 0..1200 {
            big_ll.push_str(&format!(
                "define dso_local i64 @g{i}(i64 %x) nounwind {{\n  %a = mul i64 %x, {i}\n  %b = add i64 %a, 7\n  ret i64 %b\n}}\n"
            ));
        }
        let live_obj = dir.join("live-cancel.o");
        let cg_killer = std::sync::Arc::clone(&live_cg);
        let start = std::time::Instant::now();
        let killer = std::thread::spawn(move || {
            for _ in 0..200 {
                if !cg_killer.pids.lock().unwrap().is_empty() {
                    cg_killer.cancel();
                    return true;
                }
                std::thread::sleep(std::time::Duration::from_millis(5));
            }
            cg_killer.cancel();
            false
        });
        let live_res = compile_cgu_ll_to_obj_cancelable(
            big_ll,
            false,
            &live_obj,
            &ExeCompileFlags::default(),
            Some(&live_cg),
        );
        let _ = killer.join();
        assert!(live_res.is_err(), "cancelled compile must return Err");
        assert!(!live_obj.exists(), "cancelled compile must not publish output");
        assert!(start.elapsed() < std::time::Duration::from_secs(5));
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn macho_arm64_aliases_wide_tailcc_shim_and_dwarf_link_with_dead_strip() {
        let bin = crate::tools();
        let dir = std::env::temp_dir().join(format!("leap-macho-arm64-{}", leap_sys::fs::unique_name()));
        std::fs::create_dir_all(&dir).unwrap();

        let mod_a = dir.join("a.ll");
        let shim = dir.join("shim.ll");
        let shim_bc = dir.join("shim.bc");
        let linked_bc = dir.join("linked.bc");
        let mod_b = dir.join("b.ll");
        let a_bc = dir.join("a.opt.bc");
        let b_bc = dir.join("b.opt.bc");
        let a_o = dir.join("a.o");
        let b_o = dir.join("b.o");
        let exe = dir.join("out");

        // Exercise:
        // 1. Exact-ABI aliases (`@l_alive`, `@my_export`) targeting `dso_local hidden` `@t_alive`,
        //    plus an unreferenced aliased sibling (`@l_dead` -> `@t_dead`) stripped by `-dead_strip`.
        // 2. Wide-arity (12-arg) `tailcc` callee + `linkonce_odr dso_local hidden` `@leap.exe.tshim.12`
        //    emitted in two objects and deduplicated by `rust-lld -flavor darwin`.
        // 3. `"probe-stack"="inline-asm"` on a large stack frame.
        // 4. `llvm-link` merging bare LLVM IR with a macOS-triple inline-C bitcode shim.
        // 5. DWARF `-g` (`!dbg` metadata) on `arm64-apple-macosx14.0`.
        std::fs::write(
            &mod_a,
            r#"
declare void @ext_use(ptr) nounwind
declare i64 @inline_shim(i64) nounwind

@l_alive = dso_local alias i8, ptr @t_alive
@my_export = dso_local alias i8, ptr @t_alive
@l_dead = dso_local alias i8, ptr @t_dead

define dso_local hidden i64 @t_alive(i64 %x) nounwind uwtable "probe-stack"="inline-asm" !dbg !8 {
  %s = call i64 @inline_shim(i64 %x)
  %y = add i64 %s, 11
  ret i64 %y
}

define dso_local hidden i64 @t_dead(i64 %x) nounwind uwtable {
  %y = add i64 %x, 22
  ret i64 %y
}

define dso_local i64 @big_stack(i64 %x) nounwind uwtable "probe-stack"="inline-asm" {
  %buf = alloca [4096 x i64], align 8
  store i64 %x, ptr %buf
  call void @ext_use(ptr %buf)
  %v = load i64, ptr %buf
  ret i64 %v
}

define dso_local hidden tailcc i64 @t_wide(i64 %a0, i64 %a1, i64 %a2, i64 %a3, i64 %a4, i64 %a5, i64 %a6, i64 %a7, i64 %a8, i64 %a9, i64 %a10, i64 %a11) nounwind uwtable "probe-stack"="inline-asm" {
  %s0 = add i64 %a0, %a8
  %s1 = add i64 %s0, %a11
  ret i64 %s1
}

define linkonce_odr dso_local hidden i64 @leap.exe.tshim.12(ptr %f, i64 %a0, i64 %a1, i64 %a2, i64 %a3, i64 %a4, i64 %a5, i64 %a6, i64 %a7, i64 %a8, i64 %a9, i64 %a10, i64 %a11) noinline nounwind uwtable "probe-stack"="inline-asm" {
  %r = notail call tailcc i64 %f(i64 %a0, i64 %a1, i64 %a2, i64 %a3, i64 %a4, i64 %a5, i64 %a6, i64 %a7, i64 %a8, i64 %a9, i64 %a10, i64 %a11)
  ret i64 %r
}

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3}
!0 = distinct !DICompileUnit(language: DW_LANG_C99, file: !1, producer: "leap", isOptimized: true, runtimeVersion: 0, emissionKind: LineTablesOnly)
!1 = !DIFile(filename: "MachOTest.lean", directory: ".")
!2 = !{i32 7, !"Dwarf Version", i32 4}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!6 = !DISubroutineType(types: !7)
!7 = !{}
!8 = distinct !DISubprogram(name: "t_alive", linkageName: "t_alive", scope: !1, file: !1, line: 1, type: !6, scopeLine: 1, spFlags: DISPFlagDefinition, unit: !0)
"#,
        )
        .unwrap();
        std::fs::write(
            &shim,
            r#"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx15.0.0"
define dso_local i64 @inline_shim(i64 %x) nounwind {
  %r = add i64 %x, 7
  ret i64 %r
}
"#,
        )
        .unwrap();
        std::fs::write(
            &mod_b,
            r#"
declare dso_local i64 @my_export(i64) nounwind
declare dso_local i64 @big_stack(i64) nounwind
declare dso_local hidden tailcc i64 @t_wide(i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) nounwind

define linkonce_odr dso_local hidden i64 @leap.exe.tshim.12(ptr %f, i64 %a0, i64 %a1, i64 %a2, i64 %a3, i64 %a4, i64 %a5, i64 %a6, i64 %a7, i64 %a8, i64 %a9, i64 %a10, i64 %a11) noinline nounwind uwtable "probe-stack"="inline-asm" {
  %r = notail call tailcc i64 %f(i64 %a0, i64 %a1, i64 %a2, i64 %a3, i64 %a4, i64 %a5, i64 %a6, i64 %a7, i64 %a8, i64 %a9, i64 %a10, i64 %a11)
  ret i64 %r
}

define void @ext_use(ptr %p) nounwind {
  ret void
}

define dso_local i32 @main(i32 %argc, ptr %argv) nounwind uwtable "probe-stack"="inline-asm" {
  %r1 = call i64 @my_export(i64 10)
  %r2 = call i64 @leap.exe.tshim.12(ptr @t_wide, i64 1, i64 2, i64 3, i64 4, i64 5, i64 6, i64 7, i64 8, i64 9, i64 10, i64 11, i64 12)
  %r3 = call i64 @big_stack(i64 %r2)
  %s = add i64 %r1, %r3
  %t = trunc i64 %s to i32
  ret i32 %t
}
"#,
        )
        .unwrap();

        let mac_opt = ["-O3", "-mtriple=arm64-apple-macosx14.0", "-mcpu=apple-m1"];
        let mac_llc = [
            "-O3",
            "-mtriple=arm64-apple-macosx14.0",
            "-mcpu=apple-m1",
            "-relocation-model=pic",
            "-fp-contract=off",
            "-function-sections",
            "-data-sections",
            "-filetype=obj",
        ];
        crate::run(Command::new(bin.join("opt")).args(["-O0"]).arg(&shim).arg("-o").arg(&shim_bc)).unwrap();
        crate::run(Command::new(bin.join("llvm-link")).arg(&mod_a).arg(&shim_bc).arg("-o").arg(&linked_bc)).unwrap();
        crate::run(Command::new(bin.join("opt")).args(mac_opt).arg(&linked_bc).arg("-o").arg(&a_bc)).unwrap();
        crate::run(Command::new(bin.join("llc")).args(mac_llc).arg(&a_bc).arg("-o").arg(&a_o)).unwrap();
        crate::run(Command::new(bin.join("opt")).args(mac_opt).arg(&mod_b).arg("-o").arg(&b_bc)).unwrap();
        crate::run(Command::new(bin.join("llc")).args(mac_llc).arg(&b_bc).arg("-o").arg(&b_o)).unwrap();
        crate::run(
            Command::new(bin.join("rust-lld"))
                .args([
                    "-flavor",
                    "darwin",
                    "-arch",
                    "arm64",
                    "-platform_version",
                    "macos",
                    "14.0",
                    "14.0",
                    "-dead_strip",
                    "-e",
                    "_main",
                ])
                .arg(&a_o)
                .arg(&b_o)
                .arg("-o")
                .arg(&exe),
        )
        .unwrap();

        let nm = Command::new(bin.join("llvm-nm")).arg("-m").arg(&exe).output().unwrap();
        assert!(nm.status.success());
        let syms = String::from_utf8_lossy(&nm.stdout);
        assert!(syms.contains(" _my_export\n"), "{syms}");
        assert!(syms.contains(" _t_alive\n"), "{syms}");
        assert!(syms.contains(" _leap.exe.tshim.12\n"), "{syms}");
        assert!(!syms.contains(" _t_dead\n"), "dead aliasee should be stripped: {syms}");
        assert!(!syms.contains(" _l_dead\n"), "dead alias should be stripped: {syms}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn merge_relocatable_objects_combines_two_objects() {
        let dir = std::env::temp_dir().join(format!("leap-merge-r-{}", leap_sys::fs::unique_name()));
        std::fs::create_dir_all(&dir).unwrap();
        let a_o = dir.join("a.o");
        let b_o = dir.join("b.o");
        let merged_o = dir.join("merged.o");
        let flags = ExeCompileFlags::default();

        compile_cgu_ll_to_obj(
            "define dso_local hidden i64 @merge_test_a(i64 %x) nounwind {\n  %y = add i64 %x, 1\n  ret i64 %y\n}\n"
                .to_owned(),
            false,
            &a_o,
            &flags,
        )
        .unwrap();
        compile_cgu_ll_to_obj(
            "declare i64 @merge_test_a(i64) nounwind\ndefine dso_local i64 @merge_test_b(i64 %x) nounwind {\n  %y = call i64 @merge_test_a(i64 %x)\n  %z = add i64 %y, 2\n  ret i64 %z\n}\n"
                .to_owned(),
            false,
            &b_o,
            &flags,
        )
        .unwrap();

        merge_relocatable_objects(&[a_o.clone(), b_o.clone()], &merged_o).unwrap();
        assert!(merged_o.is_file());

        // Verify both symbols remain external (`T`, not demoted to local `t` by `ld -r`).
        let nm = Command::new(crate::tools().join("llvm-nm"))
            .arg("--defined-only")
            .arg(&merged_o)
            .output()
            .unwrap();
        assert!(nm.status.success(), "{}", String::from_utf8_lossy(&nm.stderr));
        let ext_syms: Vec<&str> = std::str::from_utf8(&nm.stdout)
            .unwrap()
            .lines()
            .filter_map(|l| {
                let mut parts = l.split_whitespace();
                let (_addr, kind, name) = (parts.next()?, parts.next()?, parts.next()?);
                (kind == "T").then(|| name.strip_prefix('_').unwrap_or(name))
            })
            .collect();
        assert!(ext_syms.contains(&"merge_test_a"), "hidden symbol must remain external T: {ext_syms:?}");
        assert!(ext_syms.contains(&"merge_test_b"), "missing merge_test_b in {ext_syms:?}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn strip_ir_target_cpu_features_allows_inlining_clang_shims() {
        let bin = crate::tools();
        let dir = std::env::temp_dir().join(format!("leap-shim-inline-{}", leap_sys::fs::unique_name()));
        std::fs::create_dir_all(&dir).unwrap();
        let caller = dir.join("caller.ll");
        std::fs::write(
            &caller,
            "declare i64 @inline_mix(i64, i64) nounwind\n\
             define dso_local hidden i64 @caller_fn(i64 %a, i64 %b) nounwind {\n\
               %r = call i64 @inline_mix(i64 %a, i64 %b)\n\
               ret i64 %r\n\
             }\n",
        )
        .unwrap();

        let cases: &[(&str, &str, &str, &[&str])] = &[
            (
                "linux-x86_64-avx2",
                "x86_64-unknown-linux-gnu",
                "\"target-cpu\"=\"x86-64\" \"target-features\"=\"+avx,+avx2,+cmov,+crc32,+cx8,+fxsr,+mmx,+popcnt,+sse,+sse2,+sse3,+sse4.1,+sse4.2,+ssse3,+x87,+xsave\" \"tune-cpu\"=\"generic\"",
                &["-O3", "-mtriple=x86_64-unknown-linux-gnu", "-mcpu=x86-64", "-mattr=+avx2"],
            ),
            (
                "linux-aarch64-default",
                "aarch64-unknown-linux-gnu",
                "nounwind \"target-cpu\"=\"generic\" \"target-features\"=\"+fp-armv8,+neon,+outline-atomics,+v8a\"",
                &["-O3", "-mtriple=aarch64-unknown-linux-gnu", "-mcpu=generic"],
            ),
            (
                "macos-arm64-default",
                "arm64-apple-macosx15.0.0",
                "nounwind ssp \"target-cpu\"=\"apple-m1\" \"target-features\"=\"+aes,+altnzcv,+lse,+neon,+v8.4a,+zcm,+zcz\" \"tune-cpu\"=\"apple-m5\"",
                &["-O3", "-mtriple=arm64-apple-macosx14.0", "-mcpu=apple-m1"],
            ),
        ];

        for &(label, shim_triple, shim_attrs, opt_args) in cases {
            let shim = dir.join(format!("shim-{label}.ll"));
            let shim_norm = dir.join(format!("shim-norm-{label}.ll"));
            let raw_bc = dir.join(format!("raw-{label}.bc"));
            let norm_bc = dir.join(format!("norm-{label}.bc"));
            std::fs::write(
                &shim,
                format!(
                    "target triple = \"{shim_triple}\"\n\
                     define dso_local i64 @inline_mix(i64 %a, i64 %b) #0 {{\n\
                       %m = mul i64 %a, 3\n\
                       %x = xor i64 %b, 7\n\
                       %r = add i64 %m, %x\n\
                       ret i64 %r\n\
                     }}\n\
                     attributes #0 = {{ {shim_attrs} }}\n"
                ),
            )
            .unwrap();

            // Control: without stripping the shim's target attributes, `opt` refuses to inline.
            crate::run(
                Command::new(bin.join("llvm-link"))
                    .arg(&caller)
                    .arg(&shim)
                    .arg("-o")
                    .arg(&raw_bc),
            )
            .unwrap();
            let raw_opt = Command::new(bin.join("opt"))
                .args(opt_args)
                .arg("-S")
                .arg(&raw_bc)
                .output()
                .unwrap();
            assert!(
                raw_opt.status.success(),
                "{label} control: {}",
                String::from_utf8_lossy(&raw_opt.stderr)
            );
            let raw_ir = String::from_utf8_lossy(&raw_opt.stdout);
            let raw_body = raw_ir
                .split("define hidden i64 @caller_fn")
                .nth(1)
                .unwrap()
                .split('}')
                .next()
                .unwrap();
            assert!(
                raw_body.contains("@inline_mix"),
                "{label}: control unexpectedly inlined without stripping:\n{raw_ir}"
            );

            // Stripping only the shim before `llvm-link` to bitcode lets `opt` inline it cleanly.
            let out = Command::new(bin.join("llvm-link"))
                .args(["-S"])
                .arg(&shim)
                .args(["-o", "-"])
                .output()
                .unwrap();
            assert!(out.status.success(), "{label}: {}", String::from_utf8_lossy(&out.stderr));
            let normalized = strip_ir_target_cpu_features(&String::from_utf8(out.stdout).unwrap());
            std::fs::write(&shim_norm, &normalized).unwrap();
            crate::run(
                Command::new(bin.join("llvm-link"))
                    .arg(&caller)
                    .arg(&shim_norm)
                    .arg("-o")
                    .arg(&norm_bc),
            )
            .unwrap();
            let opt = Command::new(bin.join("opt"))
                .args(opt_args)
                .arg("-S")
                .arg(&norm_bc)
                .output()
                .unwrap();
            assert!(opt.status.success(), "{label}: {}", String::from_utf8_lossy(&opt.stderr));
            assert!(
                !String::from_utf8_lossy(&opt.stderr).contains("is not a recognized feature"),
                "{label}: unexpected feature warning: {}",
                String::from_utf8_lossy(&opt.stderr)
            );
            let ir = String::from_utf8_lossy(&opt.stdout);
            let caller_body = ir
                .split("define hidden i64 @caller_fn")
                .nth(1)
                .unwrap()
                .split('}')
                .next()
                .unwrap();
            assert!(
                !caller_body.contains("@inline_mix"),
                "{label}: inline-C shim was not inlined:\n{ir}"
            );
        }

        // Also exercise `compile_ll_str_with_bc_to_obj` end-to-end with a real bitcode shim.
        let shim_ll = dir.join("e2e-shim.ll");
        let shim_bc = dir.join("e2e-shim.bc");
        let e2e_o = dir.join("e2e.o");
        std::fs::write(
            &shim_ll,
            "define dso_local i64 @inline_mix(i64 %a, i64 %b) #0 {\n\
               %m = mul i64 %a, 3\n\
               %x = xor i64 %b, 7\n\
               %r = add i64 %m, %x\n\
               ret i64 %r\n\
             }\n\
             attributes #0 = { nounwind \"target-cpu\"=\"x86-64\" \"target-features\"=\"+avx,+avx2,+cmov,+crc32,+cx8,+fxsr,+mmx,+popcnt,+sse,+sse2,+sse3,+sse4.1,+sse4.2,+ssse3,+x87,+xsave\" }\n",
        )
        .unwrap();
        crate::run(Command::new(bin.join("opt")).arg("-O0").arg(&shim_ll).arg("-o").arg(&shim_bc)).unwrap();
        let flags = ExeCompileFlags::from_leanc_args(["-O3", "-mavx2"]);
        compile_ll_str_with_bc_to_obj(
            std::fs::read_to_string(&caller).unwrap(),
            Some(&shim_bc),
            &e2e_o,
            &flags,
        )
        .unwrap();
        assert!(e2e_o.is_file());
        let _ = std::fs::remove_dir_all(&dir);
    }
}
