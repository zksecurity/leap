//! Check Lake's actual native inputs, including objects supplied by external targets,
//! and compile/link pure-Lean native executables directly without spawning Lake.
#![forbid(unsafe_code)]
mod kit;
#[cfg(target_os = "linux")]
pub(super) mod llvm;
#[cfg(target_os = "linux")]
mod pipeline;

#[cfg(target_os = "linux")]
pub(crate) use pipeline::{DirectLlvmPipeline, PipelineHandoff};

#[cfg(not(target_os = "linux"))]
pub(crate) struct PipelineHandoff;

#[cfg(not(target_os = "linux"))]
pub(crate) struct DirectLlvmPipeline;

#[cfg(not(target_os = "linux"))]
impl DirectLlvmPipeline {
    pub(crate) fn needs_module(&self, _module: &str) -> bool {
        false
    }
    pub(crate) fn seed_artifact(&self, _module: &str, _hash: Hash, _path: PathBuf) {}
    pub(crate) fn on_module_built_hex(
        &self,
        _module: &str,
        _hex_hash: &str,
        _run_artifacts: &Path,
        _user_store: &Path,
    ) {
    }
    pub(crate) fn set_spare_cores(&self, _spare: usize) {}
    pub(crate) fn cancel(&mut self) {}
    pub(crate) fn stop_for_link(self) -> Option<PipelineHandoff> {
        None
    }
}

use super::{BuildCfg, Plan, Workspace, fail, load_manifest, lock_file, linked_modules, log_warn};
use crate::artifact::{Hash, hex};
use crate::build::{
    executable::{FileStamp, RecordState, Slot, Slots, file_stamp},
    plan::{Exe, ExeLinkSpec, NativeCompileSpec},
    user_cache::UserCache,
};
use rustc_hash::FxHashMap;

use std::collections::BTreeMap;
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

const LOADERS: &[&str] = &[
    "lean_load_dynlib",
    "lean_load_plugin",
    "lean_dynlib_load",
    "lean_dynlib_get",
    "lean_dynlib_symbol_run_as_init",
    "lean_main",
];

const CORE_STD: u8 = 1 << 0;
const CORE_LEAN: u8 = 1 << 1;
const CORE_LAKE: u8 = 1 << 2;

#[derive(serde::Deserialize)]
struct Inputs {
    objects: Vec<PathBuf>,
    libraries: Vec<PathBuf>,
    args: Vec<String>,
    kit: PathBuf,
}

#[derive(Default)]
struct Differences {
    symbols: BTreeMap<String, String>,
    initializers: FxHashMap<String, String>,
}

fn parse_table(bytes: &[u8], label: &Path, bad: &mut Differences) -> Result<(), String> {
    let records = std::str::from_utf8(bytes).map_err(|e| format!("{}: {e}", label.display()))?;
    for row in records.lines() {
        let mut fields = row.split('\t');
        let (Some(owner), Some(symbol), Some(reason), None) =
            (fields.next(), fields.next(), fields.next(), fields.next())
        else {
            return Err(format!("invalid native ABI record in {}", label.display()));
        };
        if reason == "module-init" {
            bad.initializers.insert(
                owner.to_owned(),
                format!("{owner} has different initializers from stock Lean"),
            );
        }
        let message = if reason == "runtime-loader" {
            format!("{owner}: {symbol} may load modules at run time")
        } else {
            format!("{owner}: {symbol} differs from stock Lean ({reason})")
        };
        bad.symbols.entry(symbol.to_owned()).or_insert(message);
    }
    Ok(())
}

fn parse_mismatches(
    abi_bytes: &[u8],
    abi_label: &Path,
    loaders_bytes: &[u8],
    loaders_label: &Path,
) -> Result<Differences, String> {
    let mut bad = Differences::default();
    parse_table(abi_bytes, abi_label, &mut bad)?;
    parse_table(loaders_bytes, loaders_label, &mut bad)?;
    Ok(bad)
}

fn mismatches(kit: &Path) -> Result<Differences, String> {
    let abi_path = kit.join("abi.tsv");
    let abi_bytes = std::fs::read(&abi_path).map_err(|e| format!("{}: {e}", abi_path.display()))?;
    let loaders_path = kit.join("loaders.tsv");
    let loaders_bytes = std::fs::read(&loaders_path).map_err(|e| format!("{}: {e}", loaders_path.display()))?;
    parse_mismatches(&abi_bytes, &abi_path, &loaders_bytes, &loaders_path)
}

fn check_symbol_name(raw: &str, bad: &BTreeMap<String, String>) -> Option<String> {
    let name = raw.split_once('@').map_or(raw, |(name, _)| name);
    if LOADERS.contains(&name) {
        return Some(format!("external code requires Lean's runtime loader ({name})"));
    }
    if let Some(reason) = bad
        .get(name)
        .or_else(|| name.strip_prefix("_init_").and_then(|s| bad.get(s)))
    {
        return Some(reason.clone());
    }
    None
}
fn check_symbols(output: &str, bad: &BTreeMap<String, String>) -> Option<String> {
    for line in output.lines() {
        if let Some(reason) = check_symbol_name(line, bad) {
            return Some(reason);
        }
    }
    None
}

/// Inspect a 64-bit little-endian ELF relocatable object's undefined symbols in process.
/// Returns `Err(())` when `bytes` is not a standard ELF64 `ET_REL` object so the caller
/// can fall back to `llvm-nm`.
fn check_elf64_rel_undefined(bytes: &[u8], bad: &BTreeMap<String, String>) -> Result<Option<String>, ()> {
    if bytes.len() < 64 || &bytes[0..4] != b"\x7fELF" || bytes[4] != 2 || bytes[5] != 1 {
        return Err(());
    }
    let e_type = u16::from_le_bytes([bytes[16], bytes[17]]);
    if e_type != 1 {
        return Err(());
    }
    let read_u16 = |off: usize| -> Result<u16, ()> {
        let s = bytes.get(off..off + 2).ok_or(())?;
        Ok(u16::from_le_bytes([s[0], s[1]]))
    };
    let read_u32 = |off: usize| -> Result<u32, ()> {
        let s = bytes.get(off..off + 4).ok_or(())?;
        Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    };
    let read_u64 = |off: usize| -> Result<u64, ()> {
        let s = bytes.get(off..off + 8).ok_or(())?;
        Ok(u64::from_le_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]]))
    };

    let e_shoff = usize::try_from(read_u64(40)?).map_err(|_| ())?;
    let e_shentsize = usize::from(read_u16(58)?);
    let e_shnum_raw = usize::from(read_u16(60)?);
    if e_shoff == 0 || e_shentsize < 64 {
        return Err(());
    }
    let e_shnum = if e_shnum_raw == 0 {
        usize::try_from(read_u64(e_shoff.checked_add(32).ok_or(())?)?).map_err(|_| ())?
    } else {
        e_shnum_raw
    };
    let sh_table_end = e_shoff.checked_add(e_shnum.checked_mul(e_shentsize).ok_or(())?).ok_or(())?;
    if sh_table_end > bytes.len() {
        return Err(());
    }

    for i in 0..e_shnum {
        let off = e_shoff + i * e_shentsize;
        let sh_type = read_u32(off + 4)?;
        if sh_type != 2 {
            // SHT_SYMTAB
            continue;
        }
        let sh_offset = usize::try_from(read_u64(off + 24)?).map_err(|_| ())?;
        let sh_size = usize::try_from(read_u64(off + 32)?).map_err(|_| ())?;
        let sh_link = usize::try_from(read_u32(off + 40)?).map_err(|_| ())?;
        let sh_entsize = usize::try_from(read_u64(off + 56)?).map_err(|_| ())?;
        if sh_entsize < 24 || sh_link >= e_shnum {
            return Err(());
        }
        let sym_end = sh_offset.checked_add(sh_size).ok_or(())?;
        if sym_end > bytes.len() {
            return Err(());
        }

        let str_sh = e_shoff + sh_link * e_shentsize;
        let str_off = usize::try_from(read_u64(str_sh + 24)?).map_err(|_| ())?;
        let str_size = usize::try_from(read_u64(str_sh + 32)?).map_err(|_| ())?;
        let strtab = bytes.get(str_off..str_off.checked_add(str_size).ok_or(())?).ok_or(())?;

        let mut sym_off = sh_offset;
        while sym_off + 24 <= sym_end {
            let st_name = usize::try_from(read_u32(sym_off)?).map_err(|_| ())?;
            let st_shndx = read_u16(sym_off + 6)?;
            if st_shndx == 0 && st_name != 0 {
                let tail = strtab.get(st_name..).ok_or(())?;
                let nul = tail.iter().position(|&b| b == 0).ok_or(())?;
                let name = std::str::from_utf8(&tail[..nul]).map_err(|_| ())?;
                if let Some(reason) = check_symbol_name(name, bad) {
                    return Ok(Some(reason));
                }
            }
            sym_off += sh_entsize;
        }
    }
    Ok(None)
}

fn check_link_args(args: &[String], base_dir: Option<&Path>) -> Result<Vec<PathBuf>, String> {
    let mut raw_objects = Vec::new();
    let resolve = |s: &str| -> PathBuf {
        let p = Path::new(s);
        match base_dir {
            Some(dir) if !p.is_absolute() => dir.join(p),
            _ => p.to_path_buf(),
        }
    };
    let opaque = |s: &str| {
        s.starts_with('@')
            || s.starts_with("-T")
            || s.starts_with("-l")
            || s.starts_with("--library")
            || s.starts_with("--script")
    };
    for arg in args {
        // Lake supplies the resolved paths of declared libraries. A raw
        // linker search, script or response file can add arbitrary objects
        // whose undefined symbols are invisible to this check.
        if opaque(arg)
            || arg == "-Xlinker"
            || arg
                .strip_prefix("-Wl,")
                .is_some_and(|options| options.split(',').any(|s| opaque(s) || resolve(s).is_file()))
        {
            return Err(format!("cannot inspect linker inputs from {arg}"));
        }
        if !arg.starts_with('-') {
            let cand = resolve(arg);
            if cand.is_file() {
                raw_objects.push(cand);
            }
        }
    }
    Ok(raw_objects)
}

fn inspect_files_with_llvm_nm(kit: &Path, files: Vec<PathBuf>, bad: &BTreeMap<String, String>) -> Result<Option<String>, String> {
    if files.is_empty() {
        return Ok(None);
    }
    let root = super::exe_root().ok_or("no distribution root")?;
    let lib = root.join(format!("sysroot/lib/rustlib/{}/lib", lean_native::RUST_TARGET));
    // llvm-nm takes response files and options anywhere in its argument
    // list. Absolute paths are unambiguous. For shared objects inspect the
    // dynamic table, which survives stripping.
    let mut objects = Vec::new();
    let mut shared = Vec::new();
    for file in files {
        use std::io::Read;
        let path = std::path::absolute(&file).map_err(|e| e.to_string())?;
        let mut header = [0; 18];
        if let Err(e) = std::fs::File::open(&path).and_then(|mut f| f.read_exact(&mut header)) {
            return Ok(Some(format!("cannot inspect {}: {e}", path.display())));
        }
        if header.starts_with(b"\x7fELF") && header[16..] == [3, 0] {
            shared.push(path);
        } else {
            objects.push(path);
        }
    }
    for (chunk, dynamic) in objects
        .chunks(256)
        .map(|xs| (xs, false))
        .chain(shared.chunks(256).map(|xs| (xs, true)))
    {
        let mut cmd = Command::new(kit.join("bin/llvm-nm"));
        #[cfg(target_os = "macos")]
        cmd.env("DYLD_LIBRARY_PATH", &lib);
        #[cfg(not(target_os = "macos"))]
        cmd.env("LD_LIBRARY_PATH", &lib);
        if dynamic {
            cmd.arg("--dynamic");
        }
        let out = cmd
            .args(["--undefined-only", "--just-symbol-name"])
            .args(chunk)
            .output()
            .map_err(|e| format!("reading undefined symbols: {e}"))?;
        if !out.status.success() || !out.stderr.is_empty() {
            return Ok(Some(format!(
                "cannot inspect link inputs: {}",
                String::from_utf8_lossy(&out.stderr).trim()
            )));
        }
        let Ok(text) = std::str::from_utf8(&out.stdout) else {
            return Ok(Some("cannot read native symbol names".into()));
        };
        #[cfg(target_os = "macos")]
        for line in text.lines() {
            let sym = line.strip_prefix('_').unwrap_or(line);
            if let Some(reason) = check_symbol_name(sym, bad) {
                return Ok(Some(reason));
            }
        }
        #[cfg(not(target_os = "macos"))]
        if let Some(reason) = check_symbols(text, bad) {
            return Ok(Some(reason));
        }
    }
    Ok(None)
}

pub(super) fn inspect_object_file(kit: &Path, path: &Path, bad: &BTreeMap<String, String>) -> Result<Option<String>, String> {
    let bytes = match std::fs::read(path) {
        Ok(b) => b,
        Err(e) => return Ok(Some(format!("cannot inspect {}: {e}", path.display()))),
    };
    match check_elf64_rel_undefined(&bytes, bad) {
        Ok(reason) => Ok(reason),
        Err(()) => inspect_files_with_llvm_nm(kit, vec![path.to_path_buf()], bad),
    }
}

fn inspect(mut inputs: Inputs) -> Result<Option<String>, String> {
    let bad = mismatches(&inputs.kit)?;
    inputs.objects.extend(inputs.libraries);
    match check_link_args(&inputs.args, None) {
        Ok(raw) => inputs.objects.extend(raw),
        Err(reason) => return Ok(Some(reason)),
    }
    inspect_files_with_llvm_nm(&inputs.kit, inputs.objects, &bad.symbols)
}

/// Called by Lake after fetching all the jobs, before invoking the linker.
pub(crate) fn check_inputs(path: &Path) {
    let data = std::fs::read(path).unwrap_or_else(|e| super::fail(&format!("{}: {e}", path.display())));
    let inputs = serde_json::from_slice(&data).unwrap_or_else(|e| super::fail(&format!("{}: {e}", path.display())));
    match inspect(inputs) {
        Ok(Some(reason)) => println!("{reason}"),
        Ok(None) => {}
        Err(reason) => super::fail(&reason),
    }
}

// Both lists are in import order. A module initializer calls the initializers
// of its direct imports, even when no declaration in the import is referenced.
fn propagate_initializers(
    ws: &Workspace,
    plan: &Plan,
    base_set: &mut Option<std::rc::Rc<crate::build::deps::DependencySet>>,
    all_initializers: &mut FxHashMap<String, String>,
    rt_initializers: &mut FxHashMap<String, String>,
) {
    if all_initializers.is_empty() {
        return;
    }
    let loaded = base_set.get_or_insert_with(|| super::load_set(&ws.base));
    for m in &loaded.modules {
        let mut init_all = None;
        let mut init_rt = None;
        for imp in &m.header.direct {
            if init_all.is_none() {
                init_all = all_initializers.get(&imp.module).cloned();
            }
            if !imp.meta && init_rt.is_none() {
                init_rt = rt_initializers.get(&imp.module).cloned();
            }
        }
        if let Some(r) = init_all {
            all_initializers.entry(m.header.module.clone()).or_insert(r);
        }
        if let Some(r) = init_rt {
            rt_initializers.entry(m.header.module.clone()).or_insert(r);
        }
    }
    for m in &plan.modules {
        let mut init_all = None;
        let mut init_rt = None;
        for imp in &m.imports {
            if init_all.is_none() {
                init_all = all_initializers.get(&imp.module).cloned();
            }
            if !imp.is_meta && init_rt.is_none() {
                init_rt = rt_initializers.get(&imp.module).cloned();
            }
        }
        if let Some(r) = init_all {
            all_initializers.entry(m.name.clone()).or_insert(r);
        }
        if let Some(r) = init_rt {
            rt_initializers.entry(m.name.clone()).or_insert(r);
        }
    }
}

/// Workspace modules reachable from `root` at run time (matching `EmitC.emitInitFn`:
/// a `module` root runs `runtime_initialize`, which skips `meta` imports of `module` files).
fn runtime_workspace_closure<'a>(plan: &'a Plan, root: &str) -> rustc_hash::FxHashSet<&'a str> {
    let by_name: FxHashMap<&str, &crate::build::plan::Module> = plan
        .modules
        .iter()
        .map(|m| (m.name.as_str(), m))
        .collect();
    let mut seen = rustc_hash::FxHashSet::default();
    let mut stack = Vec::new();
    if let Some(&m) = by_name.get(root) {
        seen.insert(m.name.as_str());
        stack.push(m);
    }
    while let Some(m) = stack.pop() {
        for imp in &m.imports {
            if m.module && imp.is_meta {
                continue;
            }
            if let Some(&dep) = by_name.get(imp.module.as_str())
                && seen.insert(dep.name.as_str())
            {
                stack.push(dep);
            }
        }
    }
    seen
}

fn base_namespace_bit(name: &str) -> u8 {
    if name == "Std" || name.starts_with("Std.") {
        CORE_STD
    } else if name == "Lean" || name.starts_with("Lean.") {
        CORE_LEAN | CORE_STD
    } else if name == "Lake" || name.starts_with("Lake.") {
        CORE_LAKE | CORE_LEAN | CORE_STD
    } else {
        0
    }
}

#[derive(serde::Serialize, serde::Deserialize)]
struct BaseCache {
    build_id: String,
    base_key: Hash,
    core_mask: Vec<(String, u8)>,
}

fn is_executable_file(path: &Path) -> bool {
    std::fs::symlink_metadata(path).is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0)
}

#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct ObjectMeta {
    pub(super) inputs_hash: Hash,
    pub(super) o_stamp: FileStamp,
    #[serde(default)]
    pub(super) cgu_stamps: Vec<FileStamp>,
    pub(super) refused: Option<String>,
    pub(super) ll_hash: Option<Hash>,
}

#[cfg(target_os = "linux")]
pub(super) fn compute_obj_inputs_hash(
    compiler_id: &[u8; 32],
    base_key: &Hash,
    abi_sha256: &str,
    content_hash: &Hash,
    import_world_hash: &Hash,
    needs_lake: bool,
    flags: &lean_native::exe_build::ExeCompileFlags,
) -> Hash {
    let mut oh = blake3::Hasher::new();
    oh.update(b"direct-llvm-obj-v3\0");
    oh.update(env!("LEAP_BUILD_ID").as_bytes()).update(b"\0");
    oh.update(compiler_id);
    oh.update(base_key);
    oh.update(abi_sha256.as_bytes()).update(b"\0");
    oh.update(content_hash);
    oh.update(import_world_hash);
    oh.update(&[u8::from(needs_lake)]);
    flags.hash_into(&mut oh);
    oh.finalize().into()
}

#[cfg(target_os = "linux")]
pub(super) fn module_cgu_o_path(o_path: &Path, idx: usize) -> PathBuf {
    let fname = o_path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("module.llvm.o");
    let stem = fname.strip_suffix(".llvm.o").unwrap_or(fname);
    o_path.with_file_name(format!("{stem}.cgu{idx}.llvm.o"))
}

#[cfg(target_os = "linux")]
pub(super) fn meta_objects_match(o_path: &Path, meta: &ObjectMeta) -> bool {
    if meta.cgu_stamps.is_empty() {
        file_stamp(o_path) == Some(meta.o_stamp)
    } else {
        meta.cgu_stamps
            .iter()
            .enumerate()
            .all(|(k, &st)| file_stamp(&module_cgu_o_path(o_path, k)) == Some(st))
    }
}

#[cfg(target_os = "linux")]
pub(super) fn remove_stale_module_objects(o_path: &Path, prev_cgu_count: usize, new_cgu_count: usize) {
    if new_cgu_count == 0 {
        for k in 0..prev_cgu_count {
            let _ = std::fs::remove_file(module_cgu_o_path(o_path, k));
        }
    } else {
        let _ = std::fs::remove_file(o_path);
        for k in new_cgu_count..prev_cgu_count {
            let _ = std::fs::remove_file(module_cgu_o_path(o_path, k));
        }
    }
}

pub(crate) enum ProgramReady {
    UpToDate,
    Direct(PathBuf),
    Helper(PathBuf),
}

fn same_executable_inode(a: &Path, b: &Path) -> bool {
    let (Ok(ma), Ok(mb)) = (a.symlink_metadata(), b.symlink_metadata()) else {
        return false;
    };
    ma.is_file()
        && mb.is_file()
        && mb.permissions().mode() & 0o111 != 0
        && ma.dev() == mb.dev()
        && ma.ino() == mb.ino()
}

/// Atomically publish a freshly-linked direct-path program by hard-linking (with copy fallback
/// across filesystems). Keeping `TempPath` armed guarantees cleanup even if POSIX `rename`
/// observes identical inodes. Because `.lake/build/bin/<exe>` shares its inode with leap's
/// internal `program` copy, editing the published binary in place also modifies `program`; the
/// stamp detects size/mtime changes and relinks on the next build, though an in-place edit that
/// preserves both length and mtime would not be detected.
fn publish_direct_program(program: &Path, file: &Path) -> std::io::Result<()> {
    let name = file.file_name().unwrap_or_default().to_string_lossy();
    let staging = super::TempPath::new(file.with_file_name(format!("{name}.tmp-{}", leap_sys::fs::unique_name())));
    if std::fs::hard_link(program, staging.path()).is_err() {
        let mut input = std::fs::File::open(program)?;
        let mut output = std::fs::File::create_new(staging.path())?;
        std::io::copy(&mut input, &mut output)?;
        output.set_permissions(input.metadata()?.permissions())?;
    }
    std::fs::rename(staging.path(), file)
}

#[derive(serde::Serialize, serde::Deserialize)]
struct ExeStamp {
    inputs_hash: Hash,
    program_stamp: FileStamp,
    published_stamp: Option<FileStamp>,
    link_hash: Option<Hash>,
}

fn split_flags(s: &str) -> impl Iterator<Item = &str> {
    s.split(' ').filter(|p| !p.is_empty())
}

fn c_compile_args(kit: &Path, custom_cc: bool, spec: &NativeCompileSpec) -> Vec<String> {
    let kit_str = kit.to_string_lossy();
    let mut args = Vec::with_capacity(20 + spec.weak_leanc_args.len() + spec.leanc_args.len());
    args.push("-I".to_owned());
    args.push(kit.join("include").to_string_lossy().into_owned());
    args.extend(split_flags(lean_rt::prims::sys::LEANC_EXTRA_FLAGS).map(str::to_owned));
    args.push("-Wno-unused-command-line-argument".to_owned());
    if !custom_cc {
        args.extend(
            split_flags(lean_rt::prims::sys::LEANC_INTERNAL_FLAGS).map(|tok| tok.replace("ROOT", &kit_str)),
        );
    }
    args.extend(spec.weak_leanc_args.iter().cloned());
    args.extend(spec.leanc_args.iter().cloned());
    args.push("-DLEAN_EXPORTING".to_owned());
    args
}

/// Core static linker flags matching `Lean.Compiler.FFI.getBuiltinLinkerFlags (linkStatic := true)`,
/// omitting unused Lean core archives (`libLean.a`, `libStd.a`, `libLake.a`, `libleancpp.a`, `libLeanExport.a`)
/// when no raw external objects are passed and the executable's transitive import closure does not reach them.
/// Cuts linking a one-module executable from ~126 ms to ~40 ms (~3.1× faster link, ~86 ms saved per edit).
fn core_static_linker_flags(core_mask: u8, prune: bool) -> Vec<String> {
    let full: Vec<String> = split_flags(lean_rt::prims::sys::LINKER_FLAGS_STATIC)
        .map(str::to_owned)
        .collect();
    if !prune || (core_mask & CORE_LAKE) != 0 {
        return full;
    }
    let keep_lean = (core_mask & CORE_LEAN) != 0;
    let keep_std = keep_lean || (core_mask & CORE_STD) != 0;
    let mut out = Vec::with_capacity(full.len());
    let mut i = 0;
    while i < full.len() {
        if !keep_lean
            && i + 3 < full.len()
            && full[i] == "-Wl,--start-group"
            && full[i + 1] == "-lleancpp"
            && full[i + 2] == "-lLean"
            && full[i + 3] == "-Wl,--end-group"
        {
            i += 4;
            continue;
        }
        #[cfg(target_os = "macos")]
        if !keep_lean && (full[i] == "-lleancpp" || full[i] == "-lLean") {
            i += 1;
            continue;
        }
        if !keep_std && full[i] == "-lStd" {
            i += 1;
            continue;
        }
        if full[i] == "-lLake" {
            i += 1;
            continue;
        }
        if !keep_lean && full[i] == "-lLeanExport" {
            i += 1;
            continue;
        }
        out.push(full[i].clone());
        i += 1;
    }
    out
}

fn write_rsp(path: &Path, args: &[String]) -> std::io::Result<()> {
    let mut out = String::new();
    for arg in args {
        out.push('"');
        for ch in arg.chars() {
            if ch == '\\' || ch == '"' {
                out.push('\\');
            }
            out.push(ch);
        }
        out.push_str("\"\n");
    }
    std::fs::write(path, out)
}

fn module_rel_o_path(name: &str) -> PathBuf {
    module_rel_path_with_ext(name, "c.o.export")
}

#[cfg(target_os = "linux")]
fn module_rel_llvm_o_path(name: &str) -> PathBuf {
    module_rel_path_with_ext(name, "llvm.o")
}

fn module_rel_path_with_ext(name: &str, ext: &str) -> PathBuf {
    let mut path = PathBuf::new();
    let mut parts = name.split('.').peekable();
    while let Some(part) = parts.next() {
        if parts.peek().is_some() {
            path.push(part);
        } else {
            path.push(format!("{part}.{ext}"));
        }
    }
    path
}

/// On Linux, all Lean modules for native executables compile via the direct
/// Hash the transitive world state visible to `module_name` from `direct`. Every direct import
/// must either already appear in `mod_world_hash` (in topological order) or belong to the base
/// toolchain set (`base_modules`, covered by `base_key`); an unknown or out-of-order import fails
/// explicitly instead of being silently omitted from the object cache key.
#[cfg(target_os = "linux")]
pub(super) fn compute_import_world_hash(
    base_key: &Hash,
    module_name: &str,
    direct: &[crate::artifact::DirectImport],
    mod_world_hash: &FxHashMap<&str, Hash>,
    base_modules: &rustc_hash::FxHashSet<&str>,
) -> Result<Hash, String> {
    let mut ih = blake3::Hasher::new();
    ih.update(base_key);
    ih.update(&(direct.len() as u64).to_le_bytes());
    for imp in direct {
        ih.update(&(imp.module.len() as u64).to_le_bytes())
            .update(imp.module.as_bytes());
        ih.update(&[u8::from(imp.meta), u8::from(imp.public), u8::from(imp.all)]);
        if let Some(h) = mod_world_hash.get(imp.module.as_str()) {
            ih.update(&[1u8]);
            ih.update(h);
        } else if base_modules.contains(imp.module.as_str()) {
            ih.update(&[0u8]);
        } else {
            return Err(format!(
                "import {} of {} missing from topological world order",
                imp.module, module_name
            ));
        }
    }
    Ok(ih.finalize().into())
}

fn toolchain_cc(kit: &Path) -> (PathBuf, bool) {
    if let Some(cc) = std::env::var_os("LEAN_CC") {
        (PathBuf::from(cc), true)
    } else {
        (kit.join("bin/clang"), false)
    }
}

#[cfg(target_os = "macos")]
const MACOS_CLT_MISSING: &str =
    "native executable builds on macOS require Xcode Command Line Tools; run `xcode-select --install`";

#[cfg(target_os = "macos")]
fn macos_sdk_lib_from_root(sdk_root: &Path) -> Result<PathBuf, String> {
    let lib = sdk_root.join("usr/lib");
    if lib.join("libSystem.tbd").is_file() {
        Ok(lib)
    } else {
        Err(format!(
            "SDKROOT ({}) has no usr/lib/libSystem.tbd; unset SDKROOT or install Xcode Command Line Tools (`xcode-select --install`)",
            sdk_root.display()
        ))
    }
}

/// Locate `<macOS SDK>/usr/lib` (containing `libSystem.tbd`) via `SDKROOT` or `xcrun`.
/// The macOS executable kit omits Apple's `libSystem.tbd` so Leap does not redistribute
/// SDK files; linking resolves `-lSystem` from the user's installed Command Line Tools.
#[cfg(target_os = "macos")]
fn macos_sdk_lib_dir() -> Result<PathBuf, String> {
    if let Some(sdk_root) = std::env::var_os("SDKROOT").filter(|v| !v.is_empty()) {
        return macos_sdk_lib_from_root(Path::new(&sdk_root));
    }
    // Check `xcode-select -p` before calling `xcrun` so a Mac without Command Line Tools
    // fails cleanly instead of triggering an interactive install dialog.
    let dev = Command::new("/usr/bin/xcode-select")
        .arg("-p")
        .output()
        .map_err(|_| MACOS_CLT_MISSING.to_owned())?;
    if !dev.status.success() {
        return Err(MACOS_CLT_MISSING.to_owned());
    }
    let dev_dir = String::from_utf8_lossy(&dev.stdout).trim().to_owned();
    if dev_dir.is_empty() || !Path::new(&dev_dir).is_dir() {
        return Err(MACOS_CLT_MISSING.to_owned());
    }
    let out = Command::new("/usr/bin/xcrun")
        .arg("--show-sdk-path")
        .output()
        .map_err(|_| MACOS_CLT_MISSING.to_owned())?;
    if !out.status.success() {
        return Err(MACOS_CLT_MISSING.to_owned());
    }
    let sdk = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    if sdk.is_empty() {
        return Err(MACOS_CLT_MISSING.to_owned());
    }
    let lib = PathBuf::from(sdk).join("usr/lib");
    if lib.join("libSystem.tbd").is_file() {
        Ok(lib)
    } else {
        Err(MACOS_CLT_MISSING.to_owned())
    }
}

#[cfg(target_os = "macos")]
fn resolve_sdk_lib_dir(custom_cc: bool) -> Result<Option<PathBuf>, String> {
    if custom_cc {
        return Ok(None);
    }
    macos_sdk_lib_dir().map(Some)
}

#[cfg(not(target_os = "macos"))]
fn resolve_sdk_lib_dir(_custom_cc: bool) -> Result<Option<PathBuf>, String> {
    Ok(None)
}

pub(super) struct Programs {
    _lock: std::fs::File,
    kit: Option<PathBuf>,
    abi_sha256: String,
    #[cfg_attr(not(target_os = "linux"), allow(dead_code))]
    base_key: Hash,
    pub slots: Slots,
    symbols: BTreeMap<String, String>,
    // The CLI releases the plan's modules while its build worker runs.
    // Link set in Lake link order: exe root first, then all transitive workspace imports in topological order.
    closures: FxHashMap<String, Vec<String>>,
    // Modules whose code can run at run time (non-`meta` closure for a `module` root, full link set for a legacy root).
    checked: FxHashMap<String, rustc_hash::FxHashSet<String>>,
    core_masks: FxHashMap<String, u8>,
    native_specs: FxHashMap<String, Option<NativeCompileSpec>>,
    sources: FxHashMap<String, (PathBuf, blake3::Hash, Option<FileStamp>)>,
    refused: FxHashMap<String, String>,
    direct_llvm_roots: rustc_hash::FxHashSet<String>,
}

pub(super) fn program_dir_in(ws_state: &Path, file: &Path) -> PathBuf {
    let id = hex(blake3::hash(file.as_os_str().as_encoded_bytes()).as_bytes());
    // Identical C can still link to a different runtime after a patch change.
    ws_state
        .join("executables")
        .join(lean_rt::patches::active().version)
        .join(id)
}

pub(super) fn program_dir(ws: &Workspace, file: &Path) -> PathBuf {
    program_dir_in(&ws.state, file)
}

fn objects_dir_in(ws_state: &Path) -> PathBuf {
    ws_state
        .join("executables")
        .join(lean_rt::patches::active().version)
        .join("objects")
}

fn objects_dir(ws: &Workspace) -> PathBuf {
    objects_dir_in(&ws.state)
}

#[cfg(target_os = "linux")]
pub(crate) struct DirectLinkPaths {
    pub dir: PathBuf,
    pub state: PathBuf,
    pub base: PathBuf,
}

#[cfg(target_os = "linux")]
pub(crate) enum DirectLinkErr {
    Refused(String),
    Fatal(String),
}

/// Pre-build `exe-base-mask.json` into `out` during `bundle-programs` so cold builds over a
/// fresh user cache do not deserialize `ws.base`'s `set-index.bin`.
pub(crate) fn bundle_base_core_mask(ws_base: &Path, base_key: &Hash, out: &Path) -> Result<(), String> {
    let loaded = super::load_set(ws_base);
    let mut core_mask: FxHashMap<String, u8> = FxHashMap::default();
    for m in &loaded.modules {
        let mut mask = base_namespace_bit(&m.header.module);
        for imp in &m.header.direct {
            mask |= core_mask
                .get(&imp.module)
                .copied()
                .unwrap_or_else(|| base_namespace_bit(&imp.module));
        }
        if mask != 0 {
            core_mask.insert(m.header.module.clone(), mask);
        }
    }
    let bytes = serde_json::to_vec(&BaseCache {
        build_id: env!("LEAP_BUILD_ID").to_owned(),
        base_key: *base_key,
        core_mask: core_mask.into_iter().collect(),
    })
    .map_err(|e| format!("serializing exe-base-mask.json: {e}"))?;
    let path = out.join("exe-base-mask.json");
    super::write_atomic(&path, &bytes).map_err(|e| format!("{}: {e}", path.display()))
}

/// Shared library objects live under `objects_dir` so multi-executable workspaces compile
/// each library module once; the executable's own root stays under its private `ir_dir`
/// so executable-specific `moreLeancArgs` never collide with libraries or other executables.
fn module_o_path(ir_dir: &Path, objects_dir: &Path, exe_root: &str, name: &str) -> PathBuf {
    let base = if name == exe_root { ir_dir } else { objects_dir };
    base.join(module_rel_o_path(name))
}

#[cfg(target_os = "linux")]
fn module_llvm_o_path(ir_dir: &Path, objects_dir: &Path, exe_root: &str, name: &str) -> PathBuf {
    let base = if name == exe_root { ir_dir } else { objects_dir };
    base.join(module_rel_llvm_o_path(name))
}

fn cached_dep_refusal_reason(plan: &Plan, needed: &rustc_hash::FxHashSet<&str>, missing: &[&str]) -> String {
    let missing_set: rustc_hash::FxHashSet<&str> = missing.iter().copied().collect();
    let pkg_of: FxHashMap<&str, Option<&str>> = plan
        .modules
        .iter()
        .map(|m| (m.name.as_str(), m.package.as_deref()))
        .collect();
    let mut direct_pkgs: std::collections::BTreeSet<&str> = std::collections::BTreeSet::new();
    for m in &plan.modules {
        if m.package == plan.root && needed.contains(m.name.as_str()) {
            for imp in &m.imports {
                if missing_set.contains(imp.module.as_str())
                    && let Some(Some(pkg)) = pkg_of.get(imp.module.as_str())
                {
                    direct_pkgs.insert(*pkg);
                }
            }
        }
    }
    let mut other_pkgs: std::collections::BTreeSet<&str> = std::collections::BTreeSet::new();
    for &name in missing {
        if let Some(Some(pkg)) = pkg_of.get(name)
            && !direct_pkgs.contains(pkg)
        {
            other_pkgs.insert(*pkg);
        }
    }
    let mut pkgs: Vec<&str> = direct_pkgs.into_iter().collect();
    pkgs.extend(other_pkgs);
    match pkgs.as_slice() {
        [] => format!("cached dependency {} has no C output", missing[0]),
        [only] => format!("dependency {only} is cached without C output"),
        [a, b] => format!("dependencies {a}, {b} are cached without C output"),
        [a, b, c] => format!("dependencies {a}, {b}, {c} are cached without C output"),
        [a, b, c, rest @ ..] => format!(
            "dependencies {a}, {b}, {c} (+{} more) are cached without C output",
            rest.len()
        ),
    }
}

impl Programs {
    pub fn prepare(
        ws: &Workspace,
        plan: &Plan,
        exes: &[&Exe],
        native_keys: &std::collections::HashMap<String, crate::build::plan::NativeKey>,
        cached_deps: &FxHashMap<String, Hash>,
        cfg: BuildCfg,
        check: bool,
    ) -> Self {
        let dir = ws.state.join("executables");
        let lock =
            lock_file(&dir.join("lock"), true).unwrap_or_else(|e| fail(&format!("locking {}: {e}", dir.display())));
        let mut this = Self {
            _lock: lock,
            slots: Slots::default(),
            symbols: BTreeMap::new(),
            closures: FxHashMap::default(),
            checked: FxHashMap::default(),
            core_masks: FxHashMap::default(),
            native_specs: FxHashMap::default(),
            sources: FxHashMap::default(),
            refused: FxHashMap::default(),
            direct_llvm_roots: rustc_hash::FxHashSet::default(),
            kit: None,
            abi_sha256: String::new(),
            base_key: [0; 32],
        };
        if exes.is_empty() {
            return this;
        }
        let mut roots: Vec<String> = Vec::with_capacity(exes.len());
        let mut seen_roots = rustc_hash::FxHashSet::default();
        for exe in exes {
            if seen_roots.insert(exe.root.as_str()) {
                roots.push(exe.root.clone());
            }
        }
        let sources_dir = dir.join("sources");
        // Never discard cached dependencies to emit C: refuse C-route executables whose closure
        // reaches a cached dependency lacking a matching C slot before touching the native kit or
        // reading dependency sources. Direct-LLVM executables read `.oleap` artifacts directly and
        // need no C output from cached dependencies.
        let mut record_cache: FxHashMap<&str, RecordState> = FxHashMap::default();
        let mut active: Vec<(String, rustc_hash::FxHashSet<&str>, bool)> = Vec::with_capacity(roots.len());
        for root in roots {
            let needed = linked_modules(plan, &root);
            if needed.is_empty() {
                this.refused.insert(root, "no current native build plan".into());
                continue;
            }
            // On Linux, all executables compile Lean modules via the direct LLVM route without
            // emitting C during elaboration.
            let is_llvm = cfg!(target_os = "linux");
            if !is_llvm && !cached_deps.is_empty() {
                let mut missing: Vec<&str> = Vec::new();
                let mut postponed: Option<&str> = None;
                for m in &plan.modules {
                    let name = m.name.as_str();
                    if !needed.contains(name) {
                        continue;
                    }
                    let Some(h) = cached_deps.get(name) else {
                        continue;
                    };
                    let state = *record_cache
                        .entry(name)
                        .or_insert_with(|| Slot::artifact_record_state(&sources_dir, name, h));
                    match state {
                        RecordState::WithC => {}
                        RecordState::Postponed => {
                            if postponed.is_none() {
                                postponed = Some(name);
                            }
                        }
                        RecordState::Missing => missing.push(name),
                    }
                }
                if !missing.is_empty() {
                    this.refused
                        .insert(root, cached_dep_refusal_reason(plan, &needed, &missing));
                    continue;
                }
                if let Some(name) = postponed {
                    this.refused.insert(
                        root,
                        format!("{name} has declarations deferred by compiler.postponeCompile"),
                    );
                    continue;
                }
            }
            active.push((root, needed, is_llvm));
        }
        if active.is_empty() {
            return this;
        }
        // Propagate core static archive usage over `ws.base`, caching the base-set summary
        // by `(LEAP_BUILD_ID, base_key)` so no-op and incremental builds do not deserialize
        // `set-index.bin` for large dependency sets such as Mathlib.
        let base = load_manifest(&ws.base).key();
        this.base_key = base;
        let bundled_mask_path = super::exe_root().map(|r| r.join("programs/exe-base-mask.json"));
        let mask_file = format!(
            "exe-base-mask-{}-{}.json",
            env!("LEAP_BUILD_ID"),
            hex(&base)
        );
        let (base_cache_read, base_cache_write) = crate::elab::lean_meta::trusted_cache_file(&mask_file);
        let mut base_set = None;
        let read_mask_cache = |path: &Path| -> Option<FxHashMap<String, u8>> {
            let bytes = std::fs::read(path).ok()?;
            let cached: BaseCache = serde_json::from_slice(&bytes).ok()?;
            (cached.build_id == env!("LEAP_BUILD_ID") && cached.base_key == base)
                .then(|| cached.core_mask.into_iter().collect())
        };
        let mut core_mask = if let Some(mask) = bundled_mask_path.as_deref().and_then(read_mask_cache) {
            mask
        } else if let Some(mask) = read_mask_cache(&base_cache_read) {
            mask
        } else {
            let loaded = super::load_set(&ws.base);
            let mut core_mask: FxHashMap<String, u8> = FxHashMap::default();
            for m in &loaded.modules {
                let mut mask = base_namespace_bit(&m.header.module);
                for imp in &m.header.direct {
                    mask |= core_mask
                        .get(&imp.module)
                        .copied()
                        .unwrap_or_else(|| base_namespace_bit(&imp.module));
                }
                if mask != 0 {
                    core_mask.insert(m.header.module.clone(), mask);
                }
            }
            if let Some(base_cache_path) = base_cache_write
                && let Ok(bytes) = serde_json::to_vec(&BaseCache {
                    build_id: env!("LEAP_BUILD_ID").to_owned(),
                    base_key: base,
                    core_mask: core_mask.iter().map(|(k, &v)| (k.clone(), v)).collect(),
                })
            {
                let _ = super::write_atomic(&base_cache_path, &bytes);
            }
            base_set = Some(loaded);
            core_mask
        };
        for m in &plan.modules {
            let mut mask = 0u8;
            for imp in &m.imports {
                mask |= core_mask.get(&imp.module).copied().unwrap_or_else(|| base_namespace_bit(&imp.module));
            }
            if mask != 0 {
                core_mask.insert(m.name.clone(), mask);
            }
        }
        let obtained = match kit::obtain(&base, cfg.no_cache || check) {
            Ok(obtained) => obtained,
            Err(reason) => {
                for (root, _, _) in active {
                    this.refused.insert(root.clone(), reason.clone());
                }
                return this;
            }
        };
        let Differences {
            symbols,
            initializers: base_initializers,
        } = parse_mismatches(
            &obtained.abi_bytes,
            &obtained.dir.join("abi.tsv"),
            &obtained.loaders_bytes,
            &obtained.dir.join("loaders.tsv"),
        )
        .unwrap_or_else(|e| fail(&e));
        this.symbols = symbols;
        this.abi_sha256 = format!("{}:{}", obtained.abi_sha256, obtained.loaders_sha256);
        let mut all_initializers = base_initializers.clone();
        let mut rt_initializers = base_initializers;
        propagate_initializers(ws, plan, &mut base_set, &mut all_initializers, &mut rt_initializers);
        drop(base_set);

        let is_module_root: FxHashMap<&str, bool> = plan
            .modules
            .iter()
            .map(|m| (m.name.as_str(), m.module))
            .collect();
        let mut selected = rustc_hash::FxHashSet::default();
        let mut c_selected = rustc_hash::FxHashSet::default();
        for (root, needed, is_llvm) in active {
            let runtime_only = is_module_root.get(root.as_str()).copied().unwrap_or(false);
            let initializers = if runtime_only {
                &rt_initializers
            } else {
                &all_initializers
            };
            if let Some(reason) = initializers.get(&root) {
                this.refused.insert(root, reason.clone());
                continue;
            }
            let checked_mods: rustc_hash::FxHashSet<String> = if runtime_only {
                runtime_workspace_closure(plan, &root)
                    .into_iter()
                    .map(str::to_owned)
                    .collect()
            } else {
                needed.iter().map(|&n| n.to_owned()).collect()
            };
            selected.extend(needed.iter().copied());
            if is_llvm {
                this.direct_llvm_roots.insert(root.clone());
            } else {
                c_selected.extend(needed.iter().copied());
            }
            // Match Lake's `recComputeModuleLinkInfo` order: root first, then transitive imports
            // in topological order.
            let mut ordered = Vec::with_capacity(needed.len());
            ordered.push(root.clone());
            for m in &plan.modules {
                if m.name != root && needed.contains(m.name.as_str()) {
                    ordered.push(m.name.clone());
                }
            }
            this.core_masks.insert(root.clone(), core_mask.get(&root).copied().unwrap_or(0));
            this.checked.insert(root.clone(), checked_mods);
            this.closures.insert(root, ordered);
        }
        if this.closures.is_empty() {
            return this;
        }
        let settings = plan.settings_for(&c_selected);
        for m in plan.modules.iter().filter(|m| selected.contains(m.name.as_str())) {
            let path = ws.dir.join(&m.file);
            let stamp = file_stamp(&path);
            let source = std::fs::read(&path).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
            this.sources.insert(m.name.clone(), (path, blake3::hash(&source), stamp));
            this.native_specs.insert(m.name.clone(), m.native.clone());
            if c_selected.contains(m.name.as_str()) {
                let key = UserCache::module_key_with_natives(
                    &base,
                    &m.name,
                    &source,
                    settings.get(&m.name).map_or("", |v| v.get()),
                    native_keys.get(&m.name).map(|n| n.key.as_str()),
                );
                let imports: Vec<_> = m
                    .imports
                    .iter()
                    .filter_map(|i| this.slots.get(&i.module).map(|s| s.inputs))
                    .collect();
                let inputs = UserCache::key(&key, &imports);
                this.slots
                    .insert(m.name.clone(), Slot::new(&sources_dir, &m.name, inputs));
            }
        }
        // Full cryptographic verification for C-route executables: a cached dependency whose
        // `record.json` named the right artifact hash might still fail input-key or C-content
        // digest validation in `Slot::new`.
        if !cached_deps.is_empty() && !c_selected.is_empty() {
            let mut drop_roots: Vec<(String, String)> = Vec::new();
            for (root, ordered) in &this.closures {
                if this.direct_llvm_roots.contains(root) {
                    continue;
                }
                let missing: Vec<&str> = ordered
                    .iter()
                    .map(String::as_str)
                    .filter(|&name| {
                        cached_deps
                            .get(name)
                            .is_some_and(|h| this.slots.get(name).and_then(|s| s.reusable.as_ref()) != Some(h))
                    })
                    .collect();
                if !missing.is_empty() {
                    let needed: rustc_hash::FxHashSet<&str> = ordered.iter().map(String::as_str).collect();
                    drop_roots.push((root.clone(), cached_dep_refusal_reason(plan, &needed, &missing)));
                }
            }
            if !drop_roots.is_empty() {
                for (root, reason) in drop_roots {
                    this.closures.remove(&root);
                    this.checked.remove(&root);
                    this.core_masks.remove(&root);
                    this.refused.insert(root, reason);
                }
                let still_selected: rustc_hash::FxHashSet<&str> = this
                    .closures
                    .values()
                    .flat_map(|v| v.iter().map(String::as_str))
                    .collect();
                let still_c_selected: rustc_hash::FxHashSet<&str> = this
                    .closures
                    .iter()
                    .filter(|(r, _)| !this.direct_llvm_roots.contains(*r))
                    .flat_map(|(_, v)| v.iter().map(String::as_str))
                    .collect();
                this.slots.retain(|name, _| still_c_selected.contains(name.as_str()));
                this.sources.retain(|name, _| still_selected.contains(name.as_str()));
                this.native_specs.retain(|name, _| still_selected.contains(name.as_str()));
            }
        }
        if !this.closures.is_empty() {
            this.kit = Some(obtained.dir);
        }
        this
    }

    fn verify_sources_unchanged_result(&self, needed: &[String]) -> Result<(), String> {
        // The build driver releases its plan while the lanes run. An edit
        // during elaboration or linking must not publish the old program
        // under the new source, or bind new code to an old cache key.
        for name in needed {
            let (path, hash, stamp) = &self.sources[name];
            if stamp.is_some() && file_stamp(path) == *stamp {
                continue;
            }
            if !std::fs::read(path).is_ok_and(|bytes| blake3::hash(&bytes) == *hash) {
                return Err(format!(
                    "{} changed during the build. Run leap build again",
                    path.display()
                ));
            }
        }
        Ok(())
    }

    fn verify_sources_unchanged(&self, needed: &[String]) {
        if let Err(e) = self.verify_sources_unchanged_result(needed) {
            fail(&e);
        }
    }

    /// Direct Rust native compile + link + stamp path for standard pure-Lean executables
    /// (no `extern_lib`, `moreLinkObjs`, `moreLinkLibs`, or `bootstrap`).
    /// Returns `Some(result)` when handled directly (including immediate refusals),
    /// or `None` when Lake must handle external native targets.
    fn try_direct_program(
        &self,
        ws: &Workspace,
        exe: &Exe,
        kit: &Path,
        needed: &[String],
        checked: &rustc_hash::FxHashSet<String>,
        files: &[(&str, PathBuf, Hash)],
        cfg: BuildCfg,
        check: bool,
    ) -> Option<Result<ProgramReady, String>> {
        let link: &ExeLinkSpec = exe.link.as_ref()?;
        if link.support_interpreter {
            return Some(Err("the target requests interpreter support".into()));
        }
        if link.shared_lean {
            return Some(Err("the target requires shared Lean libraries".into()));
        }
        let mut specs: Vec<(&str, &NativeCompileSpec)> = Vec::with_capacity(needed.len());
        for name in needed {
            let spec = if name == &exe.root {
                &link.root_native
            } else {
                self.native_specs.get(name)?.as_ref()?
            };
            if spec.backend_llvm {
                return Some(Err(format!("{name} uses the LLVM backend")));
            }
            if let Some(facet) = &spec.custom_native_facet {
                return Some(Err(format!("{name} uses the custom native facet {facet}")));
            }
            if spec.has_link_inputs || spec.pkg_bootstrap {
                return None;
            }
            specs.push((name.as_str(), spec));
        }
        if link.has_extern_libs {
            return None;
        }

        let mut user_link_args = Vec::with_capacity(
            link.exe_only_link_args.len() + link.weak_link_args.len() + link.link_args.len(),
        );
        user_link_args.extend(link.exe_only_link_args.iter().cloned());
        user_link_args.extend(link.weak_link_args.iter().cloned());
        user_link_args.extend(link.link_args.iter().cloned());

        let raw_objects = match check_link_args(&user_link_args, Some(&ws.dir)) {
            Ok(raw) => raw,
            Err(reason) => return Some(Err(reason)),
        };

        let (cc, custom_cc) = toolchain_cc(kit);
        let file = ws.exe_path(exe);
        let dir = program_dir(ws, &file);
        let program = dir.join("program");
        let stamp_path = dir.join("stamp.json");

        // Compute deterministic hash over all inputs to `dir/program`.
        let mut h = blake3::Hasher::new();
        h.update(env!("LEAP_BUILD_ID").as_bytes()).update(b"\0");
        h.update(kit.as_os_str().as_encoded_bytes()).update(b"\0");
        h.update(self.abi_sha256.as_bytes()).update(b"\0");
        h.update(lean_rt::patches::active().version.as_bytes()).update(b"\0");
        h.update(cc.as_os_str().as_encoded_bytes()).update(b"\0");
        h.update(&[u8::from(custom_cc)]);
        let core_mask = self.core_masks.get(&exe.root).copied().unwrap_or(0);
        h.update(&[core_mask]);
        h.update(&(user_link_args.len() as u64).to_le_bytes());
        for a in &user_link_args {
            h.update(&(a.len() as u64).to_le_bytes()).update(a.as_bytes());
        }
        for raw in &raw_objects {
            let Ok(bytes) = std::fs::read(raw) else {
                return Some(Err(format!("cannot inspect {}", raw.display())));
            };
            h.update(raw.as_os_str().as_encoded_bytes()).update(b"\0");
            h.update(blake3::hash(&bytes).as_bytes());
        }
        h.update(&(files.len() as u64).to_le_bytes());
        for ((name, _, c_hash), (_, spec)) in files.iter().zip(&specs) {
            h.update(&(name.len() as u64).to_le_bytes()).update(name.as_bytes());
            h.update(&[u8::from(checked.contains(*name))]);
            h.update(c_hash);
            h.update(&(spec.weak_leanc_args.len() as u64).to_le_bytes());
            for a in &spec.weak_leanc_args {
                h.update(&(a.len() as u64).to_le_bytes()).update(a.as_bytes());
            }
            h.update(&(spec.leanc_args.len() as u64).to_le_bytes());
            for a in &spec.leanc_args {
                h.update(&(a.len() as u64).to_le_bytes()).update(a.as_bytes());
            }
        }
        let inputs_hash: Hash = h.finalize().into();

        // Fast no-op stamp check: zero compiler/linker/hash work when inputs and outputs match.
        if let Ok(bytes) = std::fs::read(&stamp_path)
            && let Ok(stamp) = serde_json::from_slice::<ExeStamp>(&bytes)
            && stamp.inputs_hash == inputs_hash
            && file_stamp(&program) == Some(stamp.program_stamp)
            && is_executable_file(&program)
        {
            self.verify_sources_unchanged(needed);
            let already_published = stamp.published_stamp.is_some()
                && file_stamp(&file) == stamp.published_stamp
                && is_executable_file(&file);
            return Some(Ok(if already_published {
                ProgramReady::UpToDate
            } else {
                ProgramReady::Direct(program)
            }));
        }

        if check {
            return Some(Err("native inputs changed".into()));
        }

        let sdk_lib = match resolve_sdk_lib_dir(custom_cc) {
            Ok(dir) => dir,
            Err(reason) => return Some(Err(reason)),
        };

        // Compile dirty C modules to `.c.o.export` in parallel and verify their undefined symbols.
        let ir_dir = dir.join("ir");
        let obj_dir = objects_dir(ws);
        for d in [&ir_dir, &obj_dir] {
            if let Err(e) = std::fs::create_dir_all(d) {
                fail(&format!("{}: {e}", d.display()));
            }
        }
        let jobs = cfg
            .jobs
            .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, usize::from))
            .max(1);

        let tasks: Vec<_> = files
            .iter()
            .zip(&specs)
            .map(|((name, c_path, c_hash), (_, spec))| {
                let o_path = module_o_path(&ir_dir, &obj_dir, &exe.root, name);
                let meta_path = o_path.with_extension("export.meta");
                let cflags = c_compile_args(kit, custom_cc, spec);
                let mut oh = blake3::Hasher::new();
                oh.update(env!("LEAP_BUILD_ID").as_bytes()).update(b"\0");
                oh.update(c_hash);
                oh.update(kit.as_os_str().as_encoded_bytes()).update(b"\0");
                oh.update(self.abi_sha256.as_bytes()).update(b"\0");
                oh.update(cc.as_os_str().as_encoded_bytes()).update(b"\0");
                for a in &cflags {
                    oh.update(&(a.len() as u64).to_le_bytes()).update(a.as_bytes());
                }
                let o_inputs_hash: Hash = oh.finalize().into();
                (checked.contains(*name), c_path, o_path, meta_path, cflags, o_inputs_hash)
            })
            .collect();

        enum CompileOutcome {
            Ok(String),
            Refused(String),
            Failed(String),
        }

        let next_idx = AtomicUsize::new(0);
        let ws_dir: &Path = &ws.dir;
        let symbols = &self.symbols;
        let cc_ref: &Path = &cc;
        let outcomes: Vec<Option<CompileOutcome>> = std::thread::scope(|s| {
            let worker_count = jobs.min(tasks.len()).max(1);
            let mut handles = Vec::with_capacity(worker_count);
            for _ in 0..worker_count {
                handles.push(s.spawn(|| {
                    let mut local: Vec<(usize, CompileOutcome)> = Vec::new();
                    loop {
                        let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                        if idx >= tasks.len() {
                            break;
                        }
                        let (is_checked, c_path, o_path, meta_path, cflags, o_inputs_hash) = &tasks[idx];
                        if let Ok(bytes) = std::fs::read(meta_path)
                            && let Ok(meta) = serde_json::from_slice::<ObjectMeta>(&bytes)
                            && meta.inputs_hash == *o_inputs_hash
                            && file_stamp(o_path) == Some(meta.o_stamp)
                        {
                            local.push((
                                idx,
                                match meta.refused.filter(|_| *is_checked) {
                                    Some(reason) => CompileOutcome::Refused(reason),
                                    None => CompileOutcome::Ok(String::new()),
                                },
                            ));
                            continue;
                        }
                        if let Some(parent) = o_path.parent()
                            && let Err(e) = std::fs::create_dir_all(parent)
                        {
                            local.push((idx, CompileOutcome::Failed(format!("{}: {e}", parent.display()))));
                            continue;
                        }
                        let o_tmp = o_path.with_extension(format!("export.tmp.{}", leap_sys::fs::unique_name()));
                        let out = Command::new(cc_ref)
                            .current_dir(ws_dir)
                            .arg("-c")
                            .arg("-o")
                            .arg(&o_tmp)
                            .arg(c_path)
                            .args(cflags)
                            .output();
                        let out = match out {
                            Ok(o) => o,
                            Err(e) => {
                                let _ = std::fs::remove_file(&o_tmp);
                                local.push((idx, CompileOutcome::Failed(format!("running {}: {e}", cc_ref.display()))));
                                continue;
                            }
                        };
                        let diag = format!(
                            "{}{}",
                            String::from_utf8_lossy(&out.stdout),
                            String::from_utf8_lossy(&out.stderr)
                        );
                        if !out.status.success() {
                            let _ = std::fs::remove_file(&o_tmp);
                            local.push((
                                idx,
                                CompileOutcome::Failed(format!("compiling {}: {}", c_path.display(), diag.trim())),
                            ));
                            continue;
                        }
                        let refused = match inspect_object_file(kit, &o_tmp, symbols) {
                            Ok(r) => r,
                            Err(e) => {
                                let _ = std::fs::remove_file(&o_tmp);
                                local.push((idx, CompileOutcome::Failed(e)));
                                continue;
                            }
                        };
                        if let Err(e) = std::fs::rename(&o_tmp, o_path) {
                            let _ = std::fs::remove_file(&o_tmp);
                            local.push((idx, CompileOutcome::Failed(format!("writing {}: {e}", o_path.display()))));
                            continue;
                        }
                        if let Some(o_stamp) = file_stamp(o_path)
                            && let Ok(meta_bytes) = serde_json::to_vec(&ObjectMeta {
                                inputs_hash: *o_inputs_hash,
                                o_stamp,
                                cgu_stamps: Vec::new(),
                                refused: refused.clone(),
                                ll_hash: None,
                            })
                        {
                            let _ = super::write_atomic(meta_path, &meta_bytes);
                        }
                        local.push((
                            idx,
                            match refused.filter(|_| *is_checked) {
                                Some(reason) => CompileOutcome::Refused(reason),
                                None => CompileOutcome::Ok(diag),
                            },
                        ));
                    }
                    local
                }));
            }
            let mut ordered: Vec<Option<CompileOutcome>> = (0..tasks.len()).map(|_| None).collect();
            for h in handles {
                for (idx, outcome) in h.join().expect("compile worker panicked") {
                    ordered[idx] = Some(outcome);
                }
            }
            ordered
        });

        for outcome in outcomes.into_iter().flatten() {
            match outcome {
                CompileOutcome::Ok(diag) => {
                    let trimmed = diag.trim();
                    if !trimmed.is_empty() {
                        log_warn(cfg, trimmed);
                    }
                }
                CompileOutcome::Refused(reason) => return Some(Err(reason)),
                CompileOutcome::Failed(msg) => fail(&format!("building {}: {msg}", file.display())),
            }
        }

        // Inspect any raw object files supplied directly in link args.
        if !raw_objects.is_empty() {
            match inspect_files_with_llvm_nm(kit, raw_objects.clone(), &self.symbols) {
                Ok(Some(reason)) => return Some(Err(reason)),
                Ok(None) => {}
                Err(e) => fail(&e),
            }
        }

        let object_paths: Vec<&Path> = tasks.iter().map(|(_, _, o_path, _, _, _)| o_path.as_path()).collect();
        self.link_direct_program(
            ws,
            kit,
            &cc,
            custom_cc,
            sdk_lib.as_deref(),
            &file,
            &dir,
            &program,
            &stamp_path,
            inputs_hash,
            None,
            core_mask,
            needed,
            &object_paths,
            &user_link_args,
            raw_objects.is_empty(),
            cfg,
        );
        Some(Ok(ProgramReady::Direct(program)))
    }

    #[allow(clippy::too_many_arguments)]
    fn link_direct_program_result(
        &self,
        ws_dir: &Path,
        kit: &Path,
        cc: &Path,
        custom_cc: bool,
        sdk_lib: Option<&Path>,
        file: &Path,
        dir: &Path,
        program: &Path,
        stamp_path: &Path,
        inputs_hash: Hash,
        link_hash: Option<Hash>,
        core_mask: u8,
        needed: &[String],
        object_paths: &[&Path],
        user_link_args: &[String],
        prune_core: bool,
    ) -> Result<Option<String>, String> {
        let kit_str = kit.to_string_lossy();
        let mut rsp_args = Vec::with_capacity(object_paths.len() + user_link_args.len() + 64);
        for o_path in object_paths {
            rsp_args.push(o_path.to_string_lossy().into_owned());
        }
        rsp_args.extend(user_link_args.iter().cloned());
        rsp_args.push("-L".to_owned());
        rsp_args.push(kit.join("lib/lean").to_string_lossy().into_owned());
        if !custom_cc {
            rsp_args.extend(
                split_flags(lean_rt::prims::sys::INTERNAL_LINKER_FLAGS).map(|tok| tok.replace("ROOT", &kit_str)),
            );
            if let Some(sdk_lib) = sdk_lib {
                rsp_args.push("-L".to_owned());
                rsp_args.push(sdk_lib.to_string_lossy().into_owned());
            }
        }
        rsp_args.extend(core_static_linker_flags(core_mask, prune_core));

        let rsp_path = dir.join("program.rsp");
        if let Err(e) = write_rsp(&rsp_path, &rsp_args) {
            return Err(format!("writing {}: {e}", rsp_path.display()));
        }
        let prog_tmp = dir.join(format!("program.tmp.{}", leap_sys::fs::unique_name()));
        let link_out = Command::new(cc)
            .current_dir(ws_dir)
            .arg("-o")
            .arg(&prog_tmp)
            .arg(format!("@{}", rsp_path.display()))
            .output()
            .map_err(|e| format!("running {}: {e}", cc.display()))?;
        let link_diag = format!(
            "{}{}",
            String::from_utf8_lossy(&link_out.stdout),
            String::from_utf8_lossy(&link_out.stderr)
        );
        if !link_out.status.success() {
            let _ = std::fs::remove_file(&prog_tmp);
            return Err(format!("building {}: {}", file.display(), link_diag.trim()));
        }
        let warning = (!link_diag.trim().is_empty()).then(|| link_diag.trim().to_owned());
        if let Err(e) = std::fs::rename(&prog_tmp, program) {
            let _ = std::fs::remove_file(&prog_tmp);
            return Err(format!("writing {}: {e}", program.display()));
        }

        self.verify_sources_unchanged_result(needed)?;

        if let Some(program_stamp) = file_stamp(program)
            && let Ok(bytes) = serde_json::to_vec(&ExeStamp {
                inputs_hash,
                program_stamp,
                published_stamp: None,
                link_hash,
            })
        {
            let _ = super::write_atomic(stamp_path, &bytes);
        }
        Ok(warning)
    }

    #[allow(clippy::too_many_arguments)]
    fn link_direct_program(
        &self,
        ws: &Workspace,
        kit: &Path,
        cc: &Path,
        custom_cc: bool,
        sdk_lib: Option<&Path>,
        file: &Path,
        dir: &Path,
        program: &Path,
        stamp_path: &Path,
        inputs_hash: Hash,
        link_hash: Option<Hash>,
        core_mask: u8,
        needed: &[String],
        object_paths: &[&Path],
        user_link_args: &[String],
        prune_core: bool,
        cfg: BuildCfg,
    ) {
        match self.link_direct_program_result(
            &ws.dir,
            kit,
            cc,
            custom_cc,
            sdk_lib,
            file,
            dir,
            program,
            stamp_path,
            inputs_hash,
            link_hash,
            core_mask,
            needed,
            object_paths,
            user_link_args,
            prune_core,
        ) {
            Ok(Some(diag)) => log_warn(cfg, &diag),
            Ok(None) => {}
            Err(e) => fail(&e),
        }
    }

    /// Direct `Lean.IR -> LLVM IR -> .o` compile + link + stamp path on Linux, reading checked
    /// `.oleap` artifacts directly without emitting C during elaboration or invoking `clang -c`
    /// on Lean modules. When the executable depends on external native targets (`extern_lib`,
    /// `moreLinkObjs`, `moreLinkLibs`, `pkg_bootstrap`), Lake handles those targets and links the
    /// prebuilt direct-LLVM `.o` files via `LakeOptions.executable`.
    #[cfg(target_os = "linux")]
    fn try_direct_llvm_program(
        &self,
        ws: &Workspace,
        exe: &Exe,
        kit: &Path,
        needed: &[String],
        checked: &rustc_hash::FxHashSet<String>,
        handed_world: Option<PipelineHandoff>,
        cfg: BuildCfg,
        check: bool,
    ) -> Result<ProgramReady, String> {
        let mut warnings = Vec::new();
        let file = ws.exe_path(exe);
        let res = self.try_direct_llvm_program_inner(
            &ws.dir,
            &ws.state,
            &ws.base,
            Some(&ws.prefix),
            Some(ws.set()),
            &file,
            exe,
            kit,
            needed,
            checked,
            None,
            handed_world,
            cfg,
            check,
            &mut warnings,
        );
        for w in warnings {
            log_warn(cfg, &w);
        }
        match res {
            Ok(ready) => Ok(ready),
            Err(DirectLinkErr::Refused(reason)) => Err(reason),
            Err(DirectLinkErr::Fatal(msg)) => fail(&msg),
        }
    }

    /// Whether every module in `root`'s executable closure is present in `artifacts`.
    #[cfg(target_os = "linux")]
    pub(crate) fn closure_covered(
        &self,
        root: &str,
        artifacts: &FxHashMap<String, (Hash, PathBuf)>,
    ) -> bool {
        self.closures
            .get(root)
            .is_some_and(|needed| needed.iter().all(|m| artifacts.contains_key(m.as_str())))
    }

    /// Build and link a pure-Lean direct-LLVM executable from pre-resolved artifacts so linking
    /// can overlap with `DependencySet::update` inside a scoped worker thread without touching
    /// `ws.set()`, stderr, or exiting the process. Returns `None` when the target needs the main
    /// thread (non-direct-LLVM, already refused, missing pre-resolved artifact, or Lake-linked).
    #[cfg(target_os = "linux")]
    pub(crate) fn build_direct_llvm_overlapped(
        &self,
        paths: &DirectLinkPaths,
        exe: &Exe,
        file: &Path,
        pre_artifacts: &FxHashMap<String, (Hash, PathBuf)>,
        handed_world: Option<PipelineHandoff>,
        cfg: BuildCfg,
    ) -> (Option<Result<ProgramReady, DirectLinkErr>>, Vec<String>) {
        let mut warnings = Vec::new();
        if self.refused.contains_key(&exe.root) || !self.direct_llvm_roots.contains(&exe.root) {
            return (None, warnings);
        }
        let Some(kit) = self.kit.as_ref() else {
            return (None, warnings);
        };
        let Some(needed) = self.closures.get(&exe.root) else {
            return (None, warnings);
        };
        let Some(checked) = self.checked.get(&exe.root) else {
            return (None, warnings);
        };
        let Some(link) = exe.link.as_ref() else {
            return (None, warnings);
        };
        if link.support_interpreter || link.shared_lean || link.has_extern_libs {
            return (None, warnings);
        }
        for name in needed {
            let spec = if name == &exe.root {
                Some(&link.root_native)
            } else {
                self.native_specs.get(name).and_then(|s| s.as_ref())
            };
            let Some(spec) = spec else {
                return (None, warnings);
            };
            if spec.backend_llvm
                || spec.custom_native_facet.is_some()
                || spec.has_link_inputs
                || spec.pkg_bootstrap
            {
                return (None, warnings);
            }
            if !pre_artifacts.contains_key(name) {
                return (None, warnings);
            }
        }
        let res = self.try_direct_llvm_program_inner(
            &paths.dir,
            &paths.state,
            &paths.base,
            None,
            None,
            file,
            exe,
            kit,
            needed,
            checked,
            Some(pre_artifacts),
            handed_world,
            cfg,
            false,
            &mut warnings,
        );
        (Some(res), warnings)
    }

    #[cfg(target_os = "linux")]
    #[allow(clippy::too_many_arguments)]
    fn try_direct_llvm_program_inner(
        &self,
        ws_dir: &Path,
        ws_state: &Path,
        ws_base: &Path,
        ws_prefix: Option<&Path>,
        ws_set: Option<PathBuf>,
        file: &Path,
        exe: &Exe,
        kit: &Path,
        needed: &[String],
        checked: &rustc_hash::FxHashSet<String>,
        pre_artifacts: Option<&FxHashMap<String, (Hash, PathBuf)>>,
        handed_world: Option<PipelineHandoff>,
        cfg: BuildCfg,
        check: bool,
        warnings: &mut Vec<String>,
    ) -> Result<ProgramReady, DirectLinkErr> {
        let link: &ExeLinkSpec = exe
            .link
            .as_ref()
            .ok_or_else(|| DirectLinkErr::Refused("no native link plan".into()))?;
        if link.support_interpreter {
            return Err(DirectLinkErr::Refused("the target requests interpreter support".into()));
        }
        if link.shared_lean {
            return Err(DirectLinkErr::Refused("the target requires shared Lean libraries".into()));
        }
        let mut needs_lake = link.has_extern_libs;
        let mut mod_flags: Vec<lean_native::exe_build::ExeCompileFlags> = Vec::with_capacity(needed.len());
        for name in needed {
            let spec = if name == &exe.root {
                &link.root_native
            } else {
                self.native_specs
                    .get(name)
                    .and_then(|s| s.as_ref())
                    .ok_or_else(|| DirectLinkErr::Refused(format!("cannot resolve the native target for {name}")))?
            };
            if spec.backend_llvm {
                return Err(DirectLinkErr::Refused(format!("{name} uses the LLVM backend")));
            }
            if let Some(facet) = &spec.custom_native_facet {
                return Err(DirectLinkErr::Refused(format!("{name} uses the custom native facet {facet}")));
            }
            if spec.has_link_inputs || spec.pkg_bootstrap {
                needs_lake = true;
            }
            mod_flags.push(lean_native::exe_build::ExeCompileFlags::from_leanc_args(
                spec.weak_leanc_args
                    .iter()
                    .chain(&spec.leanc_args)
                    .map(String::as_str),
            ));
        }
        if !check {
            let mut unapplied: Vec<&str> = Vec::new();
            for flags in &mod_flags {
                for flag in &flags.unapplied_flags {
                    if !unapplied.contains(&flag.as_str()) {
                        unapplied.push(flag.as_str());
                    }
                }
            }
            if !unapplied.is_empty() {
                warnings.push(format!(
                    "warning: {}: ignoring unapplied C compiler flag(s) for Lean modules: {}",
                    exe.root,
                    unapplied.join(" ")
                ));
            }
        }

        let mut user_link_args = Vec::with_capacity(
            link.exe_only_link_args.len() + link.weak_link_args.len() + link.link_args.len(),
        );
        user_link_args.extend(link.exe_only_link_args.iter().cloned());
        user_link_args.extend(link.weak_link_args.iter().cloned());
        user_link_args.extend(link.link_args.iter().cloned());

        let raw_objects = if needs_lake {
            Vec::new()
        } else {
            check_link_args(&user_link_args, Some(ws_dir)).map_err(DirectLinkErr::Refused)?
        };

        let mut mod_artifacts: Vec<(&str, Hash, PathBuf)> = Vec::with_capacity(needed.len());
        if let Some(pre) = pre_artifacts {
            for name in needed {
                let Some((hash, path)) = pre.get(name.as_str()) else {
                    return Err(DirectLinkErr::Refused(format!("{name}: no current artifact")));
                };
                if !path.is_file() {
                    return Err(DirectLinkErr::Refused(format!("{name}: missing artifact {}", path.display())));
                }
                mod_artifacts.push((name.as_str(), *hash, path.clone()));
            }
        } else {
            let set_dir = ws_set.expect("ws.set() required when pre_artifacts is None");
            let manifest = crate::build::deps::SetManifest::load(&set_dir);
            let installed: FxHashMap<&str, Hash> = manifest.modules.iter().map(|(n, h)| (n.as_str(), *h)).collect();
            let artifacts_dir = set_dir.join("artifacts");
            for name in needed {
                let Some(&hash) = installed.get(name.as_str()) else {
                    return Err(DirectLinkErr::Refused(format!("{name}: no current artifact")));
                };
                let path = crate::artifact::path(&artifacts_dir, &hash);
                if !path.is_file() {
                    return Err(DirectLinkErr::Refused(format!("{name}: missing artifact {}", path.display())));
                }
                mod_artifacts.push((name.as_str(), hash, path));
            }
        }

        let (cc, custom_cc) = toolchain_cc(kit);
        let dir = program_dir_in(ws_state, file);
        let program = dir.join("program");
        let stamp_path = dir.join("stamp.json");
        let compiler_id = lean_native::exe_build::exe_compiler_id();
        let core_mask = self.core_masks.get(&exe.root).copied().unwrap_or(0);

        let mut h = blake3::Hasher::new();
        h.update(b"direct-llvm-v2\0");
        h.update(env!("LEAP_BUILD_ID").as_bytes()).update(b"\0");
        h.update(&compiler_id);
        h.update(&self.base_key);
        h.update(kit.as_os_str().as_encoded_bytes()).update(b"\0");
        h.update(self.abi_sha256.as_bytes()).update(b"\0");
        h.update(lean_rt::patches::active().version.as_bytes()).update(b"\0");
        h.update(cc.as_os_str().as_encoded_bytes()).update(b"\0");
        h.update(&[u8::from(custom_cc), core_mask]);
        h.update(&(user_link_args.len() as u64).to_le_bytes());
        for a in &user_link_args {
            h.update(&(a.len() as u64).to_le_bytes()).update(a.as_bytes());
        }
        for raw in &raw_objects {
            let Ok(bytes) = std::fs::read(raw) else {
                return Err(DirectLinkErr::Refused(format!("cannot inspect {}", raw.display())));
            };
            h.update(raw.as_os_str().as_encoded_bytes()).update(b"\0");
            h.update(blake3::hash(&bytes).as_bytes());
        }
        let link_base_hash: Hash = h.clone().finalize().into();
        h.update(&(mod_artifacts.len() as u64).to_le_bytes());
        for ((name, art_hash, _), flags) in mod_artifacts.iter().zip(&mod_flags) {
            h.update(&(name.len() as u64).to_le_bytes()).update(name.as_bytes());
            h.update(&[u8::from(checked.contains(*name))]);
            h.update(art_hash);
            flags.hash_into(&mut h);
        }
        let inputs_hash: Hash = h.finalize().into();

        if !needs_lake
            && let Ok(bytes) = std::fs::read(&stamp_path)
            && let Ok(stamp) = serde_json::from_slice::<ExeStamp>(&bytes)
            && stamp.inputs_hash == inputs_hash
            && file_stamp(&program) == Some(stamp.program_stamp)
            && is_executable_file(&program)
        {
            self.verify_sources_unchanged_result(needed)
                .map_err(DirectLinkErr::Fatal)?;
            let already_published = stamp.published_stamp.is_some()
                && file_stamp(file) == stamp.published_stamp
                && is_executable_file(file);
            return Ok(if already_published {
                ProgramReady::UpToDate
            } else {
                ProgramReady::Direct(program)
            });
        }

        if check && (!needs_lake || !program.is_file() || !file.is_file()) {
            return Err(DirectLinkErr::Refused("native inputs changed".into()));
        }

        let ir_dir = dir.join("ir");
        let obj_dir = objects_dir_in(ws_state);
        for d in [&ir_dir, &obj_dir] {
            if let Err(e) = std::fs::create_dir_all(d) {
                return Err(DirectLinkErr::Fatal(format!("{}: {e}", d.display())));
            }
        }
        let jobs = cfg
            .jobs
            .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, usize::from))
            .max(1);

        struct LlvmTask<'a> {
            name: &'a str,
            is_checked: bool,
            art_hash: Hash,
            content_hash: Option<Hash>,
            art_path: PathBuf,
            o_path: PathBuf,
            meta_path: PathBuf,
            world_path: PathBuf,
            flags: lean_native::exe_build::ExeCompileFlags,
            o_inputs_hash: Hash,
            cgu_count: usize,
            cached_refused: Option<Option<String>>,
            prev_meta: Option<ObjectMeta>,
        }

        let mut tasks: Vec<LlvmTask<'_>> = Vec::with_capacity(mod_artifacts.len());
        for ((name, art_hash, art_path), flags) in mod_artifacts.into_iter().zip(mod_flags) {
            let o_path = module_llvm_o_path(&ir_dir, &obj_dir, &exe.root, name);
            let meta_path = o_path.with_extension("o.meta");
            let world_path = o_path.with_extension("o.world");
            tasks.push(LlvmTask {
                name,
                is_checked: checked.contains(name),
                art_hash,
                content_hash: None,
                art_path,
                o_path,
                meta_path,
                world_path,
                flags,
                o_inputs_hash: [0; 32],
                cgu_count: 0,
                cached_refused: None,
                prev_meta: None,
            });
        }

        // Phase 1: probe cached `.o.world` headers (or tiny `.oleap` headers) in parallel without
        // deserializing `ModuleWorldDelta` payloads unless `ExeWorld` is actually needed.
        let next_delta = AtomicUsize::new(0);
        let mut probed: Vec<Option<Result<llvm::ProbedModule, String>>> =
            (0..tasks.len()).map(|_| None).collect();
        std::thread::scope(|s| {
            let worker_count = jobs.min(tasks.len()).max(1);
            let mut handles = Vec::with_capacity(worker_count);
            for _ in 0..worker_count {
                handles.push(s.spawn(|| {
                    let mut local = Vec::new();
                    loop {
                        let idx = next_delta.fetch_add(1, Ordering::Relaxed);
                        if idx >= tasks.len() {
                            break;
                        }
                        let t = &tasks[idx];
                        let res = llvm::probe_module_delta_and_imports(
                            &t.art_path,
                            &t.art_hash,
                            &compiler_id,
                            &t.world_path,
                        );
                        local.push((idx, res));
                    }
                    local
                }));
            }
            for h in handles {
                for (idx, res) in h.join().expect("world delta probe worker panicked") {
                    probed[idx] = Some(res);
                }
            }
        });

        let base_manifest = crate::build::deps::SetManifest::load(ws_base);
        let base_modules: rustc_hash::FxHashSet<&str> = base_manifest
            .modules
            .iter()
            .map(|(n, _)| n.as_str())
            .collect();

        // Phase 2: wave-parallel topological finalization (dependencies `needed[1..]` before root
        // `needed[0]`). Assigns each task a dense module ID (`0..tasks.len()`) so transitive import
        // closures are compact `ModSet` bitsets, groups modules into topological waves so cold
        // `.o.world` misses finalize in parallel across `jobs` threads, and lazily loads
        // `FlatBaseWorld` only on a `.o.world` miss or dirty `.o`.
        let mut topo_indices: Vec<usize> = (1..tasks.len()).collect();
        if !tasks.is_empty() {
            topo_indices.push(0);
        }
        let mut task_idx_by_name: FxHashMap<&str, usize> = FxHashMap::default();
        task_idx_by_name.reserve(tasks.len());
        let mut task_exe_names: Vec<lean_native::exe_meta::ExeName> =
            Vec::with_capacity(tasks.len());
        for (i, t) in tasks.iter().enumerate() {
            task_idx_by_name.insert(t.name, i);
            task_exe_names.push(llvm::parse_module_name(t.name));
        }

        let mut cached_headers: Vec<Option<(llvm::CachedModuleHeader, u64)>> =
            (0..tasks.len()).map(|_| None).collect();
        let mut direct_imports: Vec<Vec<crate::artifact::DirectImport>> =
            (0..tasks.len()).map(|_| Vec::new()).collect();
        let mut import_closures: Vec<lean_native::exe_meta::ModSet> =
            vec![lean_native::exe_meta::ModSet::default(); tasks.len()];
        let mut levels: Vec<usize> = vec![0; tasks.len()];
        let mut max_level = 0usize;

        for &idx in &topo_indices {
            let p = probed[idx]
                .take()
                .expect("probed")
                .map_err(|e| DirectLinkErr::Fatal(format!("building {}: {e}", file.display())))?;
            tasks[idx].content_hash = p.content_hash;
            let mut closure = lean_native::exe_meta::ModSet::default();
            let mut lvl = 0usize;
            for imp in &p.direct {
                if let Some(&dep) = task_idx_by_name.get(imp.module.as_str()) {
                    closure.insert(dep as u32);
                    closure.union_with(&import_closures[dep]);
                    lvl = lvl.max(levels[dep] + 1);
                }
            }
            cached_headers[idx] = p.cached.map(|h| (h, p.delta_offset));
            direct_imports[idx] = p.direct;
            import_closures[idx] = closure;
            levels[idx] = lvl;
            max_level = max_level.max(lvl);
        }

        let mut waves: Vec<Vec<usize>> = vec![Vec::new(); max_level + 1];
        for &idx in &topo_indices {
            waves[levels[idx]].push(idx);
        }

        let mut deltas: Vec<Option<lean_native::exe_meta::ModuleWorldDelta>> =
            (0..tasks.len()).map(|_| None).collect();
        let mut cached_world_info: Vec<Option<(u64, Hash)>> = vec![None; tasks.len()];
        let mut mod_world_hash: FxHashMap<&str, Hash> = FxHashMap::default();
        let mut dirty_indices: Vec<usize> = Vec::new();
        let mut lazy_world: Option<lean_native::exe_meta::ExeWorld> = None;
        let mut applied_to_world: Vec<bool> = vec![false; tasks.len()];
        if let Some(hw) = handed_world
            && hw.root == exe.root
            && hw.applied_art_hashes.len() == tasks.len()
            && hw
                .applied_art_hashes
                .iter()
                .enumerate()
                .all(|(idx, opt)| opt.is_none_or(|h| h == tasks[idx].art_hash))
        {
            for (idx, opt) in hw.applied_art_hashes.iter().enumerate() {
                if opt.is_some() {
                    applied_to_world[idx] = true;
                }
            }
            lazy_world = Some(hw.world);
        }

        let ensure_world = |lazy_world: &mut Option<lean_native::exe_meta::ExeWorld>,
                            deltas: &mut [Option<lean_native::exe_meta::ModuleWorldDelta>],
                            applied_to_world: &mut [bool],
                            cached_world_info: &[Option<(u64, Hash)>],
                            tasks: &[LlvmTask<'_>]| -> Result<(), DirectLinkErr> {
            let to_load: Vec<usize> = topo_indices
                .iter()
                .copied()
                .filter(|&idx| {
                    !applied_to_world[idx]
                        && deltas[idx].is_none()
                        && cached_world_info[idx].is_some()
                })
                .collect();
            if !to_load.is_empty() {
                let next = AtomicUsize::new(0);
                let worker_count = jobs.min(to_load.len()).max(1);
                let results = std::sync::Mutex::new(Vec::with_capacity(to_load.len()));
                leap_sys::process::scope(|s| {
                    for _ in 0..worker_count {
                        s.spawn(|| {
                            let mut local = Vec::new();
                            loop {
                                let p = next.fetch_add(1, Ordering::Relaxed);
                                if p >= to_load.len() {
                                    break;
                                }
                                let idx = to_load[p];
                                let (off, dh) = cached_world_info[idx].expect("cached");
                                let d = llvm::load_cached_module_delta(
                                    &tasks[idx].world_path,
                                    off,
                                    &dh,
                                );
                                local.push((idx, d));
                            }
                            results
                                .lock()
                                .expect("delta load results lock")
                                .extend(local);
                        });
                    }
                });
                for (idx, d) in results.into_inner().expect("delta load results") {
                    deltas[idx] = d;
                }
            }
            if lazy_world.is_none() {
                let mut w = llvm::load_base_world(ws_base, &self.base_key, jobs)
                    .map_err(|e| DirectLinkErr::Fatal(format!("building {}: {e}", file.display())))?;
                // Pre-intern every workspace task in `0..tasks.len()` order so `idx as u32`
                // matches `world.module_id(&task_exe_names[idx])` identically.
                for (i, name) in task_exe_names.iter().enumerate() {
                    let id = w.intern_module(name);
                    debug_assert_eq!(id, i as u32);
                }
                *lazy_world = Some(w);
            }
            let world = lazy_world.as_mut().expect("world initialized");
            for &prev_idx in &topo_indices {
                if !applied_to_world[prev_idx] {
                    if let Some(prev_delta) = deltas[prev_idx].take() {
                        world.apply_delta(&prev_delta, false);
                        applied_to_world[prev_idx] = true;
                    } else if cached_world_info[prev_idx].is_some() {
                        let t = &tasks[prev_idx];
                        let d = llvm::extract_delta_for_world(
                            &t.art_path,
                            &t.art_hash,
                            t.name,
                            world,
                            &import_closures[prev_idx],
                        )
                        .map_err(|e| DirectLinkErr::Fatal(format!("building {}: {e}", file.display())))?;
                        world.apply_delta(&d, false);
                        applied_to_world[prev_idx] = true;
                    }
                }
            }
            Ok(())
        };

        for wave in &waves {
            if wave.is_empty() {
                continue;
            }
            let mut wave_iwh: Vec<Hash> = Vec::with_capacity(wave.len());
            let mut miss_positions: Vec<usize> = Vec::new();
            enum WaveDelta {
                Cached {
                    delta_offset: u64,
                    delta_hash: Hash,
                    content_hash: Hash,
                },
                Fresh {
                    delta: lean_native::exe_meta::ModuleWorldDelta,
                    delta_hash: Hash,
                    content_hash: Hash,
                },
            }
            let mut wave_results: Vec<Option<WaveDelta>> =
                (0..wave.len()).map(|_| None).collect();

            for (pos, &idx) in wave.iter().enumerate() {
                let iwh = compute_import_world_hash(
                    &self.base_key,
                    tasks[idx].name,
                    &direct_imports[idx],
                    &mod_world_hash,
                    &base_modules,
                )
                .map_err(|e| DirectLinkErr::Fatal(format!("building {}: {e}", file.display())))?;
                wave_iwh.push(iwh);
                if let Some((cached, delta_offset)) = cached_headers[idx].take()
                    && cached.import_world_hash == iwh
                {
                    wave_results[pos] = Some(WaveDelta::Cached {
                        delta_offset,
                        delta_hash: cached.delta_hash,
                        content_hash: cached.content_hash,
                    });
                } else {
                    miss_positions.push(pos);
                }
            }

            if !miss_positions.is_empty() {
                ensure_world(
                    &mut lazy_world,
                    &mut deltas,
                    &mut applied_to_world,
                    &cached_world_info,
                    &tasks,
                )?;
                let world_ref = lazy_world.as_ref().expect("world initialized");
                let next_miss = AtomicUsize::new(0);
                let w_workers = jobs.min(miss_positions.len()).max(1);
                let tasks_ref = &tasks;
                let closures_ref = &import_closures;
                let iwh_ref = &wave_iwh;
                let mut miss_err: Option<DirectLinkErr> = None;
                std::thread::scope(|s| {
                    let mut handles = Vec::with_capacity(w_workers);
                    for _ in 0..w_workers {
                        handles.push(s.spawn(|| {
                            let mut local = Vec::new();
                            loop {
                                let mp = next_miss.fetch_add(1, Ordering::Relaxed);
                                if mp >= miss_positions.len() {
                                    break;
                                }
                                let pos = miss_positions[mp];
                                let idx = wave[pos];
                                let t = &tasks_ref[idx];
                                let res = llvm::finalize_and_cache_module_delta(
                                    &t.art_path,
                                    &t.art_hash,
                                    t.content_hash,
                                    t.name,
                                    &compiler_id,
                                    iwh_ref[pos],
                                    world_ref,
                                    &closures_ref[idx],
                                    &t.world_path,
                                );
                                local.push((pos, res));
                            }
                            local
                        }));
                    }
                    for h in handles {
                        for (pos, res) in h.join().expect("delta finalize worker panicked") {
                            match res {
                                Ok((delta, delta_hash, content_hash)) => {
                                    wave_results[pos] = Some(WaveDelta::Fresh {
                                        delta,
                                        delta_hash,
                                        content_hash,
                                    });
                                }
                                Err(e) => {
                                    if miss_err.is_none() {
                                        miss_err = Some(DirectLinkErr::Fatal(format!(
                                            "building {}: {e}",
                                            file.display()
                                        )));
                                    }
                                }
                            }
                        }
                    }
                });
                if let Some(err) = miss_err {
                    return Err(err);
                }
            }

            for (pos, &idx) in wave.iter().enumerate() {
                let (delta_hash, content_hash) = match wave_results[pos].take().expect("wave delta") {
                    WaveDelta::Cached {
                        delta_offset,
                        delta_hash,
                        content_hash,
                    } => {
                        cached_world_info[idx] = Some((delta_offset, delta_hash));
                        (delta_hash, content_hash)
                    }
                    WaveDelta::Fresh {
                        delta,
                        delta_hash,
                        content_hash,
                    } => {
                        deltas[idx] = Some(delta);
                        (delta_hash, content_hash)
                    }
                };
                let import_world_hash = wave_iwh[pos];

                let mut mh = blake3::Hasher::new();
                mh.update(&delta_hash);
                mh.update(&import_world_hash);
                mod_world_hash.insert(tasks[idx].name, mh.finalize().into());

                let t = &mut tasks[idx];
                t.content_hash = Some(content_hash);
                t.o_inputs_hash = compute_obj_inputs_hash(
                    &compiler_id,
                    &self.base_key,
                    &self.abi_sha256,
                    &content_hash,
                    &import_world_hash,
                    needs_lake,
                    &t.flags,
                );

                if let Ok(bytes) = std::fs::read(&t.meta_path)
                    && let Ok(meta) = serde_json::from_slice::<ObjectMeta>(&bytes)
                    && meta_objects_match(&t.o_path, &meta)
                {
                    if meta.inputs_hash == t.o_inputs_hash {
                        t.cgu_count = meta.cgu_stamps.len();
                        t.cached_refused = Some(meta.refused);
                    } else {
                        t.prev_meta = Some(meta);
                        dirty_indices.push(idx);
                    }
                } else {
                    dirty_indices.push(idx);
                }
            }
        }

        for t in &tasks {
            if let Some(Some(reason)) = &t.cached_refused
                && t.is_checked
            {
                return Err(DirectLinkErr::Refused(reason.clone()));
            }
        }

        if !dirty_indices.is_empty() {
            if check && needs_lake {
                return Err(DirectLinkErr::Refused("native inputs changed".into()));
            }
            ensure_world(
                &mut lazy_world,
                &mut deltas,
                &mut applied_to_world,
                &cached_world_info,
                &tasks,
            )?;
            // Release Phase 1/2 scratch structures before parallel emission and `opt`/`llc`.
            drop(deltas);
            drop(cached_world_info);
            drop(cached_headers);
            drop(mod_world_hash);
            drop(waves);
            drop(levels);
            drop(task_idx_by_name);

            // Schedule largest artifacts first (LPT) so heavy modules start immediately instead of
            // forming a serial tail at the end of parallel compilation.
            if dirty_indices.len() > 1 {
                let mut sized: Vec<(u64, usize)> = dirty_indices
                    .iter()
                    .map(|&idx| {
                        let sz = std::fs::metadata(&tasks[idx].art_path)
                            .map_or(0, |m| m.len());
                        (sz, idx)
                    })
                    .collect();
                sized.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
                dirty_indices = sized.into_iter().map(|(_, idx)| idx).collect();
            }

            let world = lazy_world.as_ref().expect("world initialized");
            let mut uses_lean: FxHashMap<lean_native::exe_meta::ExeName, bool> = FxHashMap::default();

            let mut mod_uses_lean: Vec<bool> = vec![false; tasks.len()];
            for &idx in &topo_indices {
                let mname = task_exe_names[idx].clone();
                let ul = direct_imports[idx].iter().any(|imp| {
                    if imp.meta {
                        return false;
                    }
                    let im = llvm::parse_module_name(&imp.module);
                    im.is_in_namespace("Lean")
                        || uses_lean
                            .get(&im)
                            .copied()
                            .unwrap_or_else(|| world.base_uses_lean(&im))
                });
                uses_lean.insert(mname, ul);
                mod_uses_lean[idx] = ul;
            }
            let world_ref: &lean_native::exe_meta::ExeWorld = world;

            enum LlvmOutcome {
                Ok(usize),
                Refused(String),
                Failed(String),
            }

            let dirty_count = dirty_indices.len();

            struct CguWorkItem {
                pos: usize,
                cgu_idx: usize,
                ll_ir: String,
                is_cold: bool,
                c_src: Option<String>,
            }
            struct Phase3Queue {
                pending_modules: std::collections::VecDeque<usize>,
                pending_cgus: Vec<CguWorkItem>,
                emitting: usize,
            }
            struct ModCompileState {
                total_cgus: usize,
                completed_cgus: usize,
                ll_hash: Hash,
                refused: Option<String>,
                error: Option<String>,
                cgu_stamps: Vec<Option<FileStamp>>,
                cgu_tmps: Vec<Option<PathBuf>>,
                outcome: Option<LlvmOutcome>,
            }

            let queue = std::sync::Mutex::new(Phase3Queue {
                pending_modules: (0..dirty_count).collect(),
                pending_cgus: Vec::new(),
                emitting: 0,
            });
            let cv = std::sync::Condvar::new();
            let mod_states: Vec<std::sync::Mutex<ModCompileState>> = (0..dirty_count)
                .map(|_| {
                    std::sync::Mutex::new(ModCompileState {
                        total_cgus: 0,
                        completed_cgus: 0,
                        ll_hash: [0; 32],
                        refused: None,
                        error: None,
                        cgu_stamps: Vec::new(),
                        cgu_tmps: Vec::new(),
                        outcome: None,
                    })
                })
                .collect();

            let symbols = &self.symbols;
            let tasks_ref = &tasks;
            let dirty_ref = &dirty_indices;
            let direct_ref = &direct_imports;
            let closures_ref = &import_closures;
            let uses_lean_ref = &mod_uses_lean;
            let compiler_id_ref = &compiler_id;
            let abi_sha = self.abi_sha256.as_str();

            let compile_cgu_item = |item: CguWorkItem| {
                let idx = dirty_ref[item.pos];
                let t = &tasks_ref[idx];
                let total_cgus = mod_states[item.pos].lock().unwrap().total_cgus;
                let single_target = total_cgus == 1;
                let multi_direct = !single_target && !needs_lake;
                let final_path = if multi_direct {
                    module_cgu_o_path(&t.o_path, item.cgu_idx)
                } else {
                    t.o_path.clone()
                };
                let o_tmp = final_path.with_extension(format!(
                    "cgu{}.o.tmp.{}",
                    item.cgu_idx,
                    leap_sys::fs::unique_name()
                ));

                let compile_res = if let Some(c_src) = item.c_src {
                    let shim_bc = o_tmp.with_file_name(format!(
                        "{}.llvm.shim.bc.tmp.{}",
                        t.name,
                        leap_sys::fs::unique_name()
                    ));
                    let mut shim_c = shim_bc.as_os_str().to_os_string();
                    shim_c.push(".c");
                    let shim_c = PathBuf::from(shim_c);
                    let shim_res = std::fs::write(&shim_c, &c_src)
                        .map_err(|e| format!("writing {}: {e}", shim_c.display()))
                        .and_then(|()| {
                            let shim_cc = kit.join("bin/clang");
                            let kit_str = kit.to_string_lossy();
                            let out = Command::new(&shim_cc)
                                .current_dir(ws_dir)
                                .arg("-I")
                                .arg(kit.join("include"))
                                .args(split_flags(lean_rt::prims::sys::LEANC_EXTRA_FLAGS))
                                .arg("-Wno-unused-command-line-argument")
                                .arg("-Wno-unused-parameter")
                                .args(
                                    split_flags(lean_rt::prims::sys::LEANC_INTERNAL_FLAGS)
                                        .map(|tok| tok.replace("ROOT", &kit_str)),
                                )
                                .args(t.flags.shim_clang_args())
                                .arg("-DLEAN_EXPORTING")
                                .arg("-x")
                                .arg("c")
                                .arg("-emit-llvm")
                                .arg("-c")
                                .arg("-o")
                                .arg(&shim_bc)
                                .arg(&shim_c)
                                .output();
                            let _ = std::fs::remove_file(&shim_c);
                            match out {
                                Ok(o) if o.status.success() => Ok(()),
                                Ok(o) => {
                                    let diag = format!(
                                        "{}{}",
                                        String::from_utf8_lossy(&o.stdout),
                                        String::from_utf8_lossy(&o.stderr)
                                    );
                                    Err(format!("compiling inline C shim: {}", diag.trim()))
                                }
                                Err(e) => Err(format!("running {}: {e}", shim_cc.display())),
                            }
                        })
                        .and_then(|()| {
                            lean_native::exe_build::compile_ll_str_with_bc_to_obj(
                                item.ll_ir,
                                Some(&shim_bc),
                                &o_tmp,
                                &t.flags,
                            )
                        });
                    let _ = std::fs::remove_file(&shim_bc);
                    shim_res
                } else {
                    lean_native::exe_build::compile_cgu_ll_to_obj(
                        item.ll_ir,
                        item.is_cold,
                        &o_tmp,
                        &t.flags,
                    )
                };

                let mut cgu_err: Option<String> = None;
                let mut cgu_refused: Option<String> = None;
                let mut cgu_stamp: Option<FileStamp> = None;
                let mut kept_tmp: Option<PathBuf> = None;
                match compile_res {
                    Err(e) => {
                        let _ = std::fs::remove_file(&o_tmp);
                        cgu_err = Some(format!("compiling {}: {e}", t.name));
                    }
                    Ok(()) => match inspect_object_file(kit, &o_tmp, symbols) {
                        Err(e) => {
                            let _ = std::fs::remove_file(&o_tmp);
                            cgu_err = Some(e);
                        }
                        Ok(r) => {
                            cgu_refused = r;
                            if single_target || multi_direct {
                                if let Err(e) = std::fs::rename(&o_tmp, &final_path) {
                                    let _ = std::fs::remove_file(&o_tmp);
                                    cgu_err = Some(format!("writing {}: {e}", final_path.display()));
                                } else {
                                    cgu_stamp = file_stamp(&final_path);
                                }
                            } else {
                                kept_tmp = Some(o_tmp);
                            }
                        }
                    },
                }

                let mut st = mod_states[item.pos].lock().unwrap();
                if st.error.is_none() && cgu_err.is_some() {
                    st.error = cgu_err;
                }
                if st.refused.is_none() && cgu_refused.is_some() {
                    st.refused = cgu_refused;
                }
                if let Some(stamp) = cgu_stamp {
                    st.cgu_stamps[item.cgu_idx] = Some(stamp);
                }
                if let Some(tmp) = kept_tmp {
                    st.cgu_tmps[item.cgu_idx] = Some(tmp);
                }
                st.completed_cgus += 1;
                if st.completed_cgus < st.total_cgus {
                    return;
                }

                // Final CGU of this module completed: merge if `needs_lake && total_cgus > 1`,
                // clean stale objects, and persist `.o.meta`.
                let prev_cgu_count = t.prev_meta.as_ref().map_or(0, |m| m.cgu_stamps.len());
                if let Some(err) = st.error.take() {
                    for tmp in st.cgu_tmps.iter().flatten() {
                        let _ = std::fs::remove_file(tmp);
                    }
                    st.outcome = Some(LlvmOutcome::Failed(err));
                    return;
                }
                if !single_target && needs_lake {
                    let tmps: Vec<PathBuf> = st.cgu_tmps.iter().filter_map(|p| p.clone()).collect();
                    let merge_res = lean_native::exe_build::merge_relocatable_objects(&tmps, &t.o_path);
                    for tmp in &tmps {
                        let _ = std::fs::remove_file(tmp);
                    }
                    if let Err(e) = merge_res {
                        st.outcome = Some(LlvmOutcome::Failed(format!(
                            "merging CGUs for {}: {e}",
                            t.name
                        )));
                        return;
                    }
                    remove_stale_module_objects(&t.o_path, prev_cgu_count, 0);
                    if let Some(o_stamp) = file_stamp(&t.o_path)
                        && let Ok(meta_bytes) = serde_json::to_vec(&ObjectMeta {
                            inputs_hash: t.o_inputs_hash,
                            o_stamp,
                            cgu_stamps: Vec::new(),
                            refused: st.refused.clone(),
                            ll_hash: Some(st.ll_hash),
                        })
                    {
                        let _ = super::write_atomic(&t.meta_path, &meta_bytes);
                    }
                    st.outcome = Some(match st.refused.clone().filter(|_| t.is_checked) {
                        Some(reason) => LlvmOutcome::Refused(reason),
                        None => LlvmOutcome::Ok(0),
                    });
                } else if single_target {
                    remove_stale_module_objects(&t.o_path, prev_cgu_count, 0);
                    if let Some(o_stamp) = st.cgu_stamps[0]
                        && let Ok(meta_bytes) = serde_json::to_vec(&ObjectMeta {
                            inputs_hash: t.o_inputs_hash,
                            o_stamp,
                            cgu_stamps: Vec::new(),
                            refused: st.refused.clone(),
                            ll_hash: Some(st.ll_hash),
                        })
                    {
                        let _ = super::write_atomic(&t.meta_path, &meta_bytes);
                    }
                    st.outcome = Some(match st.refused.clone().filter(|_| t.is_checked) {
                        Some(reason) => LlvmOutcome::Refused(reason),
                        None => LlvmOutcome::Ok(0),
                    });
                } else {
                    let new_count = st.total_cgus;
                    remove_stale_module_objects(&t.o_path, prev_cgu_count, new_count);
                    if st.cgu_stamps.iter().all(Option::is_some) {
                        let stamps: Vec<FileStamp> = st.cgu_stamps.iter().map(|s| s.unwrap()).collect();
                        if let Ok(meta_bytes) = serde_json::to_vec(&ObjectMeta {
                            inputs_hash: t.o_inputs_hash,
                            o_stamp: stamps[0],
                            cgu_stamps: stamps,
                            refused: st.refused.clone(),
                            ll_hash: Some(st.ll_hash),
                        }) {
                            let _ = super::write_atomic(&t.meta_path, &meta_bytes);
                        }
                    }
                    st.outcome = Some(match st.refused.clone().filter(|_| t.is_checked) {
                        Some(reason) => LlvmOutcome::Refused(reason),
                        None => LlvmOutcome::Ok(new_count),
                    });
                }
            };

            let worker_count = jobs.max(1);
            std::thread::scope(|s| {
                for _ in 0..worker_count {
                    s.spawn(|| loop {
                        let next_work = {
                            let mut q = queue.lock().unwrap();
                            loop {
                                if let Some(item) = q.pending_cgus.pop() {
                                    break Some(Err(item));
                                }
                                if let Some(pos) = q.pending_modules.pop_front() {
                                    q.emitting += 1;
                                    break Some(Ok(pos));
                                }
                                if q.emitting == 0 {
                                    break None;
                                }
                                q = cv.wait(q).unwrap();
                            }
                        };
                        match next_work {
                            None => break,
                            Some(Err(item)) => compile_cgu_item(item),
                            Some(Ok(pos)) => {
                                let idx = dirty_ref[pos];
                                let t = &tasks_ref[idx];
                                let mut first_item: Option<CguWorkItem> = None;
                                let mut rest_items: Vec<CguWorkItem> = Vec::new();
                                if let Some(parent) = t.o_path.parent()
                                    && let Err(e) = std::fs::create_dir_all(parent)
                                {
                                    mod_states[pos].lock().unwrap().outcome =
                                        Some(LlvmOutcome::Failed(format!("{}: {e}", parent.display())));
                                } else {
                                    let prev_ll_hash = t.prev_meta.as_ref().and_then(|m| m.ll_hash);
                                    let split_cfg = lean_native::exe::CguSplitConfig::for_opt_level(
                                        t.flags.opt_level.as_deref(),
                                    );
                                    match llvm::emit_module_from_artifact(
                                        &t.art_path,
                                        &t.art_hash,
                                        t.name,
                                        &direct_ref[idx],
                                        uses_lean_ref[idx],
                                        &closures_ref[idx],
                                        world_ref,
                                        compiler_id_ref,
                                        abi_sha,
                                        &t.flags,
                                        split_cfg,
                                        prev_ll_hash,
                                    ) {
                                        Ok(llvm::EmitArtifact::Ready {
                                            cgus,
                                            c_src,
                                            ir_refs,
                                            ll_hash,
                                        }) => {
                                            let ir_refused = ir_refs.iter().find_map(|sym| {
                                                symbols
                                                    .get(sym)
                                                    .map(|r| format!("{} references {r}", t.name))
                                            });
                                            let n = cgus.len();
                                            {
                                                let mut st = mod_states[pos].lock().unwrap();
                                                st.total_cgus = n;
                                                st.ll_hash = ll_hash;
                                                st.refused = ir_refused;
                                                st.cgu_stamps = vec![None; n];
                                                st.cgu_tmps = vec![None; n];
                                            }
                                            let mut items: Vec<CguWorkItem> = cgus
                                                .into_iter()
                                                .enumerate()
                                                .map(|(cgu_idx, cgu)| CguWorkItem {
                                                    pos,
                                                    cgu_idx,
                                                    ll_ir: cgu.ll_ir,
                                                    is_cold: cgu.is_cold,
                                                    c_src: if cgu_idx == 0 { c_src.clone() } else { None },
                                                })
                                                .collect();
                                            // Compile largest CGU first (LPT): keep largest on this thread.
                                            items.sort_by_key(|it| it.ll_ir.len());
                                            first_item = items.pop();
                                            rest_items = items;
                                        }
                                        Ok(llvm::EmitArtifact::Reused(ll_hash)) => {
                                            let prev = t.prev_meta.as_ref().expect("Reused requires prev_meta");
                                            if let Ok(meta_bytes) = serde_json::to_vec(&ObjectMeta {
                                                inputs_hash: t.o_inputs_hash,
                                                o_stamp: prev.o_stamp,
                                                cgu_stamps: prev.cgu_stamps.clone(),
                                                refused: prev.refused.clone(),
                                                ll_hash: Some(ll_hash),
                                            }) {
                                                let _ = super::write_atomic(&t.meta_path, &meta_bytes);
                                            }
                                            mod_states[pos].lock().unwrap().outcome = Some(
                                                match prev.refused.clone().filter(|_| t.is_checked) {
                                                    Some(reason) => LlvmOutcome::Refused(reason),
                                                    None => LlvmOutcome::Ok(prev.cgu_stamps.len()),
                                                },
                                            );
                                        }
                                        Ok(llvm::EmitArtifact::Refused(reason)) => {
                                            mod_states[pos].lock().unwrap().outcome =
                                                Some(LlvmOutcome::Refused(reason));
                                        }
                                        Err(e) => {
                                            mod_states[pos].lock().unwrap().outcome = Some(
                                                LlvmOutcome::Failed(format!("compiling {}: {e}", t.name)),
                                            );
                                        }
                                    }
                                }
                                {
                                    let mut q = queue.lock().unwrap();
                                    q.emitting -= 1;
                                    if !rest_items.is_empty() {
                                        q.pending_cgus.extend(rest_items);
                                        q.pending_cgus.sort_by_key(|it| it.ll_ir.len());
                                    }
                                    cv.notify_all();
                                }
                                if let Some(item) = first_item {
                                    compile_cgu_item(item);
                                }
                            }
                        }
                    });
                }
            });

            for (pos, ms) in mod_states.into_iter().enumerate() {
                match ms.into_inner().unwrap().outcome.expect("llvm outcome present") {
                    LlvmOutcome::Ok(cgu_count) => {
                        tasks[dirty_indices[pos]].cgu_count = cgu_count;
                    }
                    LlvmOutcome::Refused(reason) => return Err(DirectLinkErr::Refused(reason)),
                    LlvmOutcome::Failed(msg) => {
                        return Err(DirectLinkErr::Fatal(format!("building {}: {msg}", file.display())));
                    }
                }
            }
        }
        drop(lazy_world);
        drop(import_closures);
        drop(direct_imports);
        drop(task_exe_names);
        drop(topo_indices);
        drop(base_modules);
        drop(applied_to_world);

        if needs_lake {
            let ws_prefix = ws_prefix.expect("ws.prefix required for Lake-linked executables");
            let req_objects: Vec<(&str, &Path)> = tasks.iter().map(|t| (t.name, t.o_path.as_path())).collect();
            let req_checked: Vec<&str> = tasks
                .iter()
                .filter_map(|t| t.is_checked.then_some(t.name))
                .collect();
            let input = dir.join("request.json");
            let output = dir.join("result.json");
            let _ = std::fs::remove_file(&stamp_path);
            let me = leap_sys::process::current_exe().expect("this executable");
            let request = serde_json::json!({
                "root": exe.root,
                "file": file,
                "dir": dir,
                "sources": [],
                "objects": req_objects,
                "checked": req_checked,
                "jobs": jobs,
                "checkOnly": check,
                "checker": me,
            });
            super::write_output(&input, request.to_string());
            let _ = std::fs::remove_file(&output);
            let resolver = super::resolver(ws_base);
            let args = [
                "executable".to_owned(),
                input.display().to_string(),
                output.display().to_string(),
                ws_prefix.display().to_string(),
                kit.display().to_string(),
            ];
            let env = super::resolver_given(&resolver, ws_base);
            let (status, _, log) = super::run_resolver(&resolver, &args, &me, ws_dir, &env);
            if status != 0 {
                if check {
                    return Err(DirectLinkErr::Refused("native inputs need rebuilding".into()));
                }
                return Err(DirectLinkErr::Fatal(format!(
                    "building {}: {}",
                    file.display(),
                    String::from_utf8_lossy(&log)
                )));
            }
            let result: serde_json::Value = serde_json::from_slice(
                &std::fs::read(&output)
                    .map_err(|e| DirectLinkErr::Fatal(format!("{}: {e}", output.display())))?,
            )
            .map_err(|e| DirectLinkErr::Fatal(e.to_string()))?;
            if let Some(reason) = result["reason"].as_str() {
                return Err(DirectLinkErr::Refused(reason.to_owned()));
            }
            let Some(built) = result["program"].as_str() else {
                return Err(DirectLinkErr::Fatal(format!("{}: missing program path", output.display())));
            };
            self.verify_sources_unchanged_result(needed)
                .map_err(DirectLinkErr::Fatal)?;
            return Ok(ProgramReady::Helper(PathBuf::from(built)));
        }

        if !raw_objects.is_empty() {
            match inspect_files_with_llvm_nm(kit, raw_objects.clone(), &self.symbols) {
                Ok(Some(reason)) => return Err(DirectLinkErr::Refused(reason)),
                Ok(None) => {}
                Err(e) => return Err(DirectLinkErr::Fatal(e)),
            }
        }

        let mut owned_object_paths: Vec<PathBuf> = Vec::with_capacity(tasks.len());
        let link_hash: Option<Hash> = {
            let mut lh = blake3::Hasher::new();
            lh.update(b"direct-llvm-link-v2\0");
            lh.update(&link_base_hash);
            let mut all_stamped = true;
            for t in &tasks {
                lh.update(&(t.name.len() as u64).to_le_bytes()).update(t.name.as_bytes());
                lh.update(&(t.cgu_count as u64).to_le_bytes());
                if t.cgu_count == 0 {
                    owned_object_paths.push(t.o_path.clone());
                    let Some(st) = file_stamp(&t.o_path) else {
                        all_stamped = false;
                        break;
                    };
                    lh.update(&st.len.to_le_bytes());
                    lh.update(&st.mtime_sec.to_le_bytes());
                    lh.update(&st.mtime_nsec.to_le_bytes());
                    lh.update(&st.ino.to_le_bytes());
                } else {
                    for k in 0..t.cgu_count {
                        let p = module_cgu_o_path(&t.o_path, k);
                        let Some(st) = file_stamp(&p) else {
                            all_stamped = false;
                            break;
                        };
                        lh.update(&st.len.to_le_bytes());
                        lh.update(&st.mtime_sec.to_le_bytes());
                        lh.update(&st.mtime_nsec.to_le_bytes());
                        lh.update(&st.ino.to_le_bytes());
                        owned_object_paths.push(p);
                    }
                    if !all_stamped {
                        break;
                    }
                }
            }
            all_stamped.then(|| lh.finalize().into())
        };

        if link_hash.is_some()
            && let Ok(bytes) = std::fs::read(&stamp_path)
            && let Ok(stamp) = serde_json::from_slice::<ExeStamp>(&bytes)
            && stamp.link_hash == link_hash
            && file_stamp(&program) == Some(stamp.program_stamp)
            && is_executable_file(&program)
        {
            self.verify_sources_unchanged_result(needed)
                .map_err(DirectLinkErr::Fatal)?;
            let already_published = stamp.published_stamp.is_some()
                && file_stamp(file) == stamp.published_stamp
                && is_executable_file(file);
            if let Ok(updated) = serde_json::to_vec(&ExeStamp {
                inputs_hash,
                program_stamp: stamp.program_stamp,
                published_stamp: stamp.published_stamp,
                link_hash,
            }) {
                let _ = super::write_atomic(&stamp_path, &updated);
            }
            return Ok(if already_published {
                ProgramReady::UpToDate
            } else {
                ProgramReady::Direct(program)
            });
        }

        let object_paths: Vec<&Path> = owned_object_paths.iter().map(PathBuf::as_path).collect();
        if let Some(diag) = self
            .link_direct_program_result(
                ws_dir,
                kit,
                &cc,
                custom_cc,
                None,
                file,
                &dir,
                &program,
                &stamp_path,
                inputs_hash,
                link_hash,
                core_mask,
                needed,
                &object_paths,
                &user_link_args,
                raw_objects.is_empty(),
            )
            .map_err(DirectLinkErr::Fatal)?
        {
            warnings.push(diag);
        }
        Ok(ProgramReady::Direct(program))
    }

    fn program(
        &self,
        ws: &Workspace,
        exe: &Exe,
        handed_world: Option<PipelineHandoff>,
        cfg: BuildCfg,
        check: bool,
    ) -> Result<ProgramReady, String> {
        if let Some(reason) = self.refused.get(&exe.root) {
            return Err(reason.clone());
        }
        let kit = self.kit.as_ref().ok_or("no native kit")?;
        let needed = &self.closures[&exe.root];
        let checked = &self.checked[&exe.root];
        #[cfg(target_os = "linux")]
        if self.direct_llvm_roots.contains(&exe.root) {
            return self.try_direct_llvm_program(
                ws,
                exe,
                kit,
                needed,
                checked,
                handed_world,
                cfg,
                check,
            );
        }
        #[cfg(not(target_os = "linux"))]
        let _ = handed_world;
        let manifest = crate::build::deps::SetManifest::load(&ws.set());
        let installed: FxHashMap<_, _> = manifest.modules.iter().map(|(n, h)| (n.as_str(), h)).collect();
        let mut files: Vec<(&str, PathBuf, Hash)> = Vec::with_capacity(needed.len());
        for name in needed {
            let slot = self.slots.get(name).ok_or_else(|| format!("{name}: no C input"))?;
            let installed_hash = installed.get(name.as_str()).copied();
            // Reuse the verified record read during `prepare` when the build did not replace this module's artifact.
            let record = match slot.initial.as_ref().filter(|r| installed_hash == Some(&r.artifact)) {
                Some(rec) => rec.clone(),
                None => match slot.read() {
                    Some(rec) => rec,
                    None => return Err(format!("{name}: no current C output")),
                },
            };
            if installed_hash != Some(&record.artifact) {
                return Err(format!("{name}: the checked artifact changed"));
            }
            let Some(refs) = record.references else {
                return Err(format!("{name} has declarations deferred by compiler.postponeCompile"));
            };
            if checked.contains(name) {
                for symbol in refs {
                    if let Some(reason) = self.symbols.get(&symbol) {
                        return Err(format!("{name} references {reason}"));
                    }
                }
            }
            files.push((name.as_str(), slot.path(), record.source_hash));
        }
        drop(manifest);

        if let Some(direct) = self.try_direct_program(ws, exe, kit, needed, checked, &files, cfg, check) {
            return direct;
        }

        let file = ws.exe_path(exe);
        let dir = program_dir(ws, &file);
        let program = dir.join("program");
        if check && (!program.is_file() || !file.is_file()) {
            return Err("no native build".into());
        }
        let sdk_lib = if check {
            None
        } else {
            resolve_sdk_lib_dir(toolchain_cc(kit).1)?
        };
        let input = dir.join("request.json");
        let output = dir.join("result.json");
        let _ = std::fs::remove_file(dir.join("stamp.json"));
        let me = leap_sys::process::current_exe().expect("this executable");
        let jobs = cfg
            .jobs
            .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, usize::from))
            .max(1);
        let req_files: Vec<(&str, &Path)> = files.iter().map(|(n, p, _)| (*n, p.as_path())).collect();
        let req_checked: Vec<&str> = files
            .iter()
            .filter_map(|(n, _, _)| checked.contains(*n).then_some(*n))
            .collect();
        let mut request = serde_json::json!({"root":exe.root,"file":file,"dir":dir,"sources":req_files,
            "objects":[],"checked":req_checked,"jobs":jobs,"checkOnly":check,"checker":me});
        if let Some(sdk_lib) = sdk_lib {
            request["sdkLibDir"] = serde_json::json!(sdk_lib);
        }
        super::write_output(&input, request.to_string());
        let _ = std::fs::remove_file(&output);
        let resolver = super::resolver(&ws.base);
        let args = [
            "executable".to_owned(),
            input.display().to_string(),
            output.display().to_string(),
            ws.prefix.display().to_string(),
            kit.display().to_string(),
        ];
        let env = super::resolver_given(&resolver, &ws.base);
        let (status, _, log) = super::run_resolver(&resolver, &args, &me, &ws.dir, &env);
        if status != 0 {
            if check {
                return Err("native inputs need rebuilding".into());
            }
            fail(&format!(
                "building {}: {}",
                file.display(),
                String::from_utf8_lossy(&log)
            ));
        }
        let result: serde_json::Value = serde_json::from_slice(
            &std::fs::read(&output).unwrap_or_else(|e| fail(&format!("{}: {e}", output.display()))),
        )
        .unwrap_or_else(|e| fail(&e.to_string()));
        if let Some(reason) = result["reason"].as_str() {
            return Err(reason.to_owned());
        }
        if result["program"].as_str().map(Path::new) != Some(program.as_path()) {
            fail("unexpected Lake executable path");
        }
        self.verify_sources_unchanged(needed);
        Ok(ProgramReady::Helper(program))
    }

    pub fn start_llvm_pipeline(
        &self,
        ws: &Workspace,
        plan: &Plan,
        cfg: BuildCfg,
        uncached_names: &rustc_hash::FxHashSet<&str>,
    ) -> Option<DirectLlvmPipeline> {
        #[cfg(target_os = "linux")]
        {
            DirectLlvmPipeline::start(self, ws, plan, cfg, uncached_names)
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = (ws, plan, cfg, uncached_names);
            None
        }
    }

    pub fn publish(&self, ws: &Workspace, exe: &Exe, cfg: BuildCfg, check: bool) -> bool {
        self.publish_with_handoff(ws, exe, None, cfg, check)
    }

    pub(crate) fn publish_with_handoff(
        &self,
        ws: &Workspace,
        exe: &Exe,
        handed_world: Option<PipelineHandoff>,
        cfg: BuildCfg,
        check: bool,
    ) -> bool {
        let file = ws.exe_path(exe);
        let ready = self.program(ws, exe, handed_world, cfg, check);
        self.publish_ready(ws, exe, &file, ready, cfg, check)
    }

    pub(crate) fn publish_ready(
        &self,
        ws: &Workspace,
        exe: &Exe,
        file: &Path,
        ready: Result<ProgramReady, String>,
        cfg: BuildCfg,
        check: bool,
    ) -> bool {
        match ready {
            Ok(ProgramReady::UpToDate) => true,
            Ok(ProgramReady::Direct(program)) => {
                if !same_executable_inode(&program, file) {
                    if check {
                        if !identical(&program, file) {
                            ws.launcher(exe);
                            return false;
                        }
                    } else {
                        std::fs::create_dir_all(file.parent().expect("executable parent"))
                            .unwrap_or_else(|e| fail(&e.to_string()));
                        publish_direct_program(&program, file)
                            .unwrap_or_else(|e| fail(&format!("{}: {e}", file.display())));
                    }
                }
                // Record the published file's stamp so subsequent no-op builds skip republishing.
                let stamp_path = program_dir(ws, file).join("stamp.json");
                if let Ok(bytes) = std::fs::read(&stamp_path)
                    && let Ok(mut stamp) = serde_json::from_slice::<ExeStamp>(&bytes)
                    && let Some(pub_stamp) = file_stamp(file)
                {
                    stamp.published_stamp = Some(pub_stamp);
                    if let Ok(updated) = serde_json::to_vec(&stamp) {
                        let _ = super::write_atomic(&stamp_path, &updated);
                    }
                }
                true
            }
            Ok(ProgramReady::Helper(program)) => {
                if !identical(&program, file) {
                    if check {
                        ws.launcher(exe);
                        return false;
                    }
                    std::fs::create_dir_all(file.parent().expect("executable parent"))
                        .unwrap_or_else(|e| fail(&e.to_string()));
                    super::publish_file(file, |tmp| {
                        let mut input = std::fs::File::open(&program)?;
                        let mut output = std::fs::File::create_new(tmp)?;
                        std::io::copy(&mut input, &mut output)?;
                        output.set_permissions(input.metadata()?.permissions())
                    })
                    .unwrap_or_else(|e| fail(&format!("{}: {e}", file.display())));
                }
                true
            }
            Err(reason) => {
                if !check {
                    log_warn(
                        cfg,
                        &format!("warning: {}: using the launcher because {reason}", exe.root),
                    );
                }
                ws.launcher(exe);
                false
            }
        }
    }
}

fn identical(a: &Path, b: &Path) -> bool {
    let Ok(meta) = b.symlink_metadata() else {
        return false;
    };
    if !meta.is_file() || meta.permissions().mode() & 0o111 == 0 {
        return false;
    }
    let digest = |file: &Path| -> std::io::Result<Hash> {
        let mut hasher = blake3::Hasher::new();
        std::io::copy(&mut std::fs::File::open(file)?, &mut hasher)?;
        Ok(hasher.finalize().into())
    };
    matches!((digest(a), digest(b)), (Ok(x), Ok(y)) if x == y)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn synthetic_elf64_rel(syms: &[(&str, u16)]) -> Vec<u8> {
        // Minimal ELF64 little-endian ET_REL with sections: [0]=NULL, [1]=.strtab, [2]=.symtab.
        let mut strtab = vec![0u8];
        let mut symtab = Vec::new();
        // Symbol 0 (STN_UNDEF)
        symtab.extend_from_slice(&[0u8; 24]);
        for &(name, shndx) in syms {
            let off = strtab.len() as u32;
            strtab.extend_from_slice(name.as_bytes());
            strtab.push(0);
            let mut ent = [0u8; 24];
            ent[0..4].copy_from_slice(&off.to_le_bytes());
            ent[6..8].copy_from_slice(&shndx.to_le_bytes());
            symtab.extend_from_slice(&ent);
        }
        let str_off = 64usize;
        let sym_off = str_off + strtab.len();
        let sh_off = sym_off + symtab.len();

        let mut buf = vec![0u8; 64];
        buf[0..4].copy_from_slice(b"\x7fELF");
        buf[4] = 2; // ELFCLASS64
        buf[5] = 1; // ELFDATA2LSB
        buf[16..18].copy_from_slice(&1u16.to_le_bytes()); // ET_REL
        buf[40..48].copy_from_slice(&(sh_off as u64).to_le_bytes());
        buf[58..60].copy_from_slice(&64u16.to_le_bytes());
        buf[60..62].copy_from_slice(&3u16.to_le_bytes());
        buf.extend_from_slice(&strtab);
        buf.extend_from_slice(&symtab);

        // Section 0: SHT_NULL
        buf.extend_from_slice(&[0u8; 64]);
        // Section 1: SHT_STRTAB (3)
        let mut sh1 = [0u8; 64];
        sh1[4..8].copy_from_slice(&3u32.to_le_bytes());
        sh1[24..32].copy_from_slice(&(str_off as u64).to_le_bytes());
        sh1[32..40].copy_from_slice(&(strtab.len() as u64).to_le_bytes());
        buf.extend_from_slice(&sh1);
        // Section 2: SHT_SYMTAB (2), sh_link = 1, sh_entsize = 24
        let mut sh2 = [0u8; 64];
        sh2[4..8].copy_from_slice(&2u32.to_le_bytes());
        sh2[24..32].copy_from_slice(&(sym_off as u64).to_le_bytes());
        sh2[32..40].copy_from_slice(&(symtab.len() as u64).to_le_bytes());
        sh2[40..44].copy_from_slice(&1u32.to_le_bytes());
        sh2[56..64].copy_from_slice(&24u64.to_le_bytes());
        buf.extend_from_slice(&sh2);
        buf
    }

    #[test]
    fn undefined_symbols_in_archives_and_initializers() {
        let bad = BTreeMap::from([("l_Lib_f".into(), "signature".into())]);
        assert_eq!(
            check_symbols("lib.a(member.o):\n_init_l_Lib_f\n", &bad).as_deref(),
            Some("signature")
        );
        for name in ["lean_load_dynlib", "lean_load_plugin"] {
            assert!(check_symbols(name, &bad).unwrap().contains(name));
        }
        for name in LOADERS {
            assert!(check_symbols(&format!("{name}@LEAN"), &bad).unwrap().contains(name));
        }
        assert_eq!(check_symbols("l_Lib_f2\nlean_dynlib_get_other\nlean_compacted_region_read\n", &bad), None);
    }

    #[test]
    fn parse_mismatches_merges_abi_and_runtime_loaders() {
        let abi = b"Lean.Foo\tl_Lean_Foo_bar\tsignature\n";
        let loaders = b"Lean.Environment\tl_Lean_importModules\truntime-loader\nLean.Foo\tl_Lean_Foo_bar\truntime-loader\n";
        let diff = parse_mismatches(abi, Path::new("abi.tsv"), loaders, Path::new("loaders.tsv")).unwrap();
        assert_eq!(
            diff.symbols.get("l_Lean_Foo_bar").map(String::as_str),
            Some("Lean.Foo: l_Lean_Foo_bar differs from stock Lean (signature)")
        );
        assert_eq!(
            diff.symbols.get("l_Lean_importModules").map(String::as_str),
            Some("Lean.Environment: l_Lean_importModules may load modules at run time")
        );
    }

    #[test]
    fn elf64_rel_parser_detects_undef_only() {
        let bad = BTreeMap::from([("l_Lib_f".into(), "signature".into())]);
        // Defined symbol (shndx = 1) is ignored; undefined (shndx = 0) is caught.
        let clean = synthetic_elf64_rel(&[("l_Lib_f", 1), ("lean_apply_1", 0)]);
        assert_eq!(check_elf64_rel_undefined(&clean, &bad), Ok(None));

        let undef_bad = synthetic_elf64_rel(&[("_init_l_Lib_f", 0)]);
        assert_eq!(
            check_elf64_rel_undefined(&undef_bad, &bad),
            Ok(Some("signature".into()))
        );

        let undef_loader = synthetic_elf64_rel(&[("lean_load_dynlib", 0)]);
        assert!(
            check_elf64_rel_undefined(&undef_loader, &bad)
                .unwrap()
                .unwrap()
                .contains("lean_load_dynlib")
        );
    }

    #[test]
    fn core_static_linker_flags_prunes_unused_archives() {
        let init_only = core_static_linker_flags(0, true);
        assert!(init_only.iter().any(|s| s == "-lInit"));
        assert!(init_only.iter().any(|s| s == "-lleanrt"));
        assert!(init_only.iter().any(|s| s == "-lcadical"));
        assert!(!init_only.iter().any(|s| s == "-lLean" || s == "-lleancpp" || s == "-lStd" || s == "-lLake" || s == "-lLeanExport"));

        let with_std = core_static_linker_flags(CORE_STD, true);
        assert!(with_std.iter().any(|s| s == "-lStd"));
        assert!(!with_std.iter().any(|s| s == "-lLean" || s == "-lLake"));

        let with_lean = core_static_linker_flags(CORE_LEAN, true);
        assert!(with_lean.iter().any(|s| s == "-lStd"));
        assert!(with_lean.iter().any(|s| s == "-lLean"));
        assert!(with_lean.iter().any(|s| s == "-lleancpp"));
        assert!(with_lean.iter().any(|s| s == "-lLeanExport"));
        assert!(!with_lean.iter().any(|s| s == "-lLake"));

        let with_lake = core_static_linker_flags(CORE_LAKE, true);
        assert!(with_lake.iter().any(|s| s == "-lLake"));
        assert_eq!(with_lake, core_static_linker_flags(0, false));
    }

    #[test]
    fn publish_direct_program_hard_links_and_cleans_staging() {
        let dir = crate::cli::TempDir::new("leap-pub-direct");
        let prog = dir.path().join("program");
        let out = dir.path().join("bin_exe");
        std::fs::write(&prog, b"v1").unwrap();
        std::fs::set_permissions(&prog, std::fs::Permissions::from_mode(0o755)).unwrap();

        publish_direct_program(&prog, &out).unwrap();
        assert!(same_executable_inode(&prog, &out));
        assert_eq!(std::fs::read(&out).unwrap(), b"v1");

        // Re-publishing the same inode leaves no staging file behind despite POSIX rename no-op.
        publish_direct_program(&prog, &out).unwrap();
        let entries: Vec<_> = std::fs::read_dir(dir.path())
            .unwrap()
            .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
            .collect();
        assert_eq!(entries.len(), 2, "unexpected leftover staging files: {entries:?}");

        // Replacing `program` with a new inode atomically updates `out`.
        let prog_tmp = dir.path().join("program.new");
        std::fs::write(&prog_tmp, b"v2").unwrap();
        std::fs::set_permissions(&prog_tmp, std::fs::Permissions::from_mode(0o755)).unwrap();
        std::fs::rename(&prog_tmp, &prog).unwrap();
        assert!(!same_executable_inode(&prog, &out));
        publish_direct_program(&prog, &out).unwrap();
        assert!(same_executable_inode(&prog, &out));
        assert_eq!(std::fs::read(&out).unwrap(), b"v2");
    }

    #[test]
    fn shared_object_path_separates_root_from_library() {
        let ir_a = Path::new("/ws/.lake/leap/executables/4.37.0/aaa/ir");
        let ir_b = Path::new("/ws/.lake/leap/executables/4.37.0/bbb/ir");
        let shared = Path::new("/ws/.lake/leap/executables/4.37.0/objects");
        assert_eq!(
            module_o_path(ir_a, shared, "MainA", "Lib.Sub"),
            module_o_path(ir_b, shared, "MainB", "Lib.Sub")
        );
        assert_eq!(
            module_o_path(ir_a, shared, "MainA", "Lib.Sub"),
            shared.join("Lib/Sub.c.o.export")
        );
        assert_eq!(
            module_o_path(ir_a, shared, "MainA", "MainA"),
            ir_a.join("MainA.c.o.export")
        );
        assert_ne!(
            module_o_path(ir_a, shared, "Main", "Main"),
            module_o_path(ir_b, shared, "Main", "Main")
        );
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn macos_sdk_lib_resolution_checks_libsystem_tbd() {
        let missing = macos_sdk_lib_from_root(Path::new("/nonexistent-leap-sdk"));
        let err = missing.unwrap_err();
        assert!(err.contains("xcode-select --install"), "unexpected error: {err}");

        let dir = crate::cli::TempDir::new("leap-macos-sdk");
        let usr_lib = dir.path().join("usr/lib");
        std::fs::create_dir_all(&usr_lib).unwrap();
        std::fs::write(usr_lib.join("libSystem.tbd"), b"--- !tapi-tbd\n").unwrap();
        assert_eq!(macos_sdk_lib_from_root(dir.path()), Ok(usr_lib));

        let host_lib = macos_sdk_lib_dir().expect("host macOS SDK should provide libSystem.tbd");
        assert!(host_lib.join("libSystem.tbd").is_file());
    }

    #[test]
    fn cached_dep_refusal_prioritizes_direct_packages() {
        let mk_mod = |name: &str, pkg: &str, imports: &[&str]| crate::build::plan::Module {
            name: name.into(),
            file: PathBuf::from(format!("{name}.lean")),
            package: Some(pkg.into()),
            module: false,
            imports: imports
                .iter()
                .map(|m| crate::build::plan::Import {
                    module: (*m).into(),
                    import_all: false,
                    is_exported: true,
                    is_meta: false,
                })
                .collect(),
            settings: serde_json::value::RawValue::from_string("[]".into()).unwrap(),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            olean_as_is: None,
            untraced_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false, given_imports: false, given_module: false,
            plugins: Vec::new(),
            native: None,
        };
        let plan = Plan {
            package_of: Default::default(),
            root: Some("app".into()),
            targets: Vec::new(),
            modules: vec![
                mk_mod("Aesop.A", "aesop", &[]),
                mk_mod("Batteries.B", "batteries", &[]),
                mk_mod("ImportGraph.I", "importGraph", &[]),
                mk_mod("Qq.Q", "Qq", &[]),
                mk_mod("Mathlib.Rat", "mathlib", &["Aesop.A", "Batteries.B", "ImportGraph.I", "Qq.Q"]),
                mk_mod("Main", "app", &["Mathlib.Rat"]),
            ],
            env: Vec::new(),
            natives: Vec::new(),
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            needs: Vec::new(),
            native_files: None,
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            git_checkouts: Vec::new(),
            lean_version: "4.37.0".into(),
            workspace: Default::default(),
            source_hash: None,
        };
        let needed: rustc_hash::FxHashSet<&str> = ["Main", "Mathlib.Rat", "Aesop.A", "Batteries.B", "ImportGraph.I", "Qq.Q"]
            .into_iter()
            .collect();
        assert_eq!(
            cached_dep_refusal_reason(&plan, &needed, &["Mathlib.Rat"]),
            "dependency mathlib is cached without C output"
        );
        assert_eq!(
            cached_dep_refusal_reason(
                &plan,
                &needed,
                &["Aesop.A", "Batteries.B", "ImportGraph.I", "Qq.Q", "Mathlib.Rat"]
            ),
            "dependencies mathlib, Qq, aesop (+2 more) are cached without C output"
        );
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn compute_import_world_hash_rejects_missing_and_separates_base() {
        let base_key: Hash = [0x11; 32];
        let dep_hash: Hash = [0x22; 32];
        let mut mod_hashes: FxHashMap<&str, Hash> = FxHashMap::default();
        mod_hashes.insert("Dep", dep_hash);
        let base_modules: rustc_hash::FxHashSet<&str> = ["Init.Prelude"].into_iter().collect();

        let imp = |name: &str| crate::artifact::DirectImport {
            module: name.into(),
            public: true,
            all: false,
            meta: false,
        };

        let ok_base = compute_import_world_hash(&base_key, "Main", &[imp("Init.Prelude")], &mod_hashes, &base_modules)
            .expect("base-set import should succeed");
        let ok_dep = compute_import_world_hash(&base_key, "Main", &[imp("Dep")], &mod_hashes, &base_modules)
            .expect("known workspace import should succeed");
        assert_ne!(ok_base, ok_dep);

        let err = compute_import_world_hash(&base_key, "Main", &[imp("OutOfOrder")], &mod_hashes, &base_modules)
            .expect_err("unknown or out-of-order import must fail");
        assert!(err.contains("OutOfOrder"), "unexpected error: {err}");
    }
}
