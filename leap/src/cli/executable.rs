//! Check Lake's actual native inputs, including objects supplied by external targets,
//! and compile/link pure-Lean native executables directly without spawning Lake.
#![forbid(unsafe_code)]
mod kit;

use super::{BuildCfg, Plan, Workspace, fail, load_manifest, lock_file, log_warn, transitive_module_closure};
use crate::artifact::{Hash, hex};
use crate::build::{
    executable::{Slot, Slots},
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
    let lib = root.join(format!(
        "sysroot/lib/rustlib/{}-unknown-linux-gnu/lib",
        std::env::consts::ARCH
    ));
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
        if let Some(reason) = check_symbols(text, bad) {
            return Ok(Some(reason));
        }
    }
    Ok(None)
}

fn inspect_object_file(kit: &Path, path: &Path, bad: &BTreeMap<String, String>) -> Result<Option<String>, String> {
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

#[derive(Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
struct FileStamp {
    len: u64,
    mtime_sec: i64,
    mtime_nsec: i64,
    ino: u64,
}

fn file_stamp(path: &Path) -> Option<FileStamp> {
    let meta = std::fs::symlink_metadata(path).ok()?;
    if !meta.is_file() {
        return None;
    }
    Some(FileStamp {
        len: meta.len(),
        mtime_sec: meta.mtime(),
        mtime_nsec: meta.mtime_nsec(),
        ino: meta.ino(),
    })
}

fn is_executable_file(path: &Path) -> bool {
    std::fs::symlink_metadata(path).is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0)
}

#[derive(serde::Serialize, serde::Deserialize)]
struct ObjectMeta {
    inputs_hash: Hash,
    o_stamp: FileStamp,
    refused: Option<String>,
}

#[derive(serde::Serialize, serde::Deserialize)]
struct ExeStamp {
    inputs_hash: Hash,
    program_stamp: FileStamp,
    published_stamp: Option<FileStamp>,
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
    let mut path = PathBuf::new();
    let mut parts = name.split('.').peekable();
    while let Some(part) = parts.next() {
        if parts.peek().is_some() {
            path.push(part);
        } else {
            path.push(format!("{part}.c.o.export"));
        }
    }
    path
}

fn toolchain_cc(kit: &Path) -> (PathBuf, bool) {
    if let Some(cc) = std::env::var_os("LEAN_CC") {
        (PathBuf::from(cc), true)
    } else {
        (kit.join("bin/clang"), false)
    }
}

/// Workspace modules reachable from `root` at runtime: for a `module` root, follow only
/// non-`meta` imports (matching `EmitC.lean`'s runtime initialization phase); for a legacy
/// non-`module` root, follow all imports. Unlike Lake's `Module.recComputeModuleLinkInfo`
/// (which links every `transImports` module and its library's `moreLinkObjs`), omitting
/// `meta`-only project imports from a `module` root's linked closure is deliberate so
/// compile-time-only modules do not inflate the binary or trigger runtime-loader fallbacks.
fn runtime_workspace_closure<'a>(plan: &'a Plan, root: &str, runtime_only: bool) -> rustc_hash::FxHashSet<&'a str> {
    let by_name: FxHashMap<&str, &crate::build::plan::Module> =
        plan.modules.iter().map(|m| (m.name.as_str(), m)).collect();
    let mut needed = rustc_hash::FxHashSet::default();
    let Some(&root_mod) = by_name.get(root) else {
        return needed;
    };
    let mut stack = vec![root_mod];
    needed.insert(root_mod.name.as_str());
    while let Some(m) = stack.pop() {
        for imp in &m.imports {
            if runtime_only && imp.is_meta {
                continue;
            }
            if let Some(&dep) = by_name.get(imp.module.as_str())
                && needed.insert(dep.name.as_str())
            {
                stack.push(dep);
            }
        }
    }
    needed
}

pub(super) struct Programs {
    _lock: std::fs::File,
    kit: Option<PathBuf>,
    abi_sha256: String,
    loaders_sha256: String,
    pub slots: Slots,
    symbols: BTreeMap<String, String>,
    // The CLI releases the plan's modules while its build worker runs.
    // Stored in Lake link order: exe root first, then transitive workspace runtime imports in topological order.
    closures: FxHashMap<String, Vec<String>>,
    core_masks: FxHashMap<String, u8>,
    native_specs: FxHashMap<String, Option<NativeCompileSpec>>,
    sources: FxHashMap<String, (PathBuf, blake3::Hash)>,
    refused: FxHashMap<String, String>,
}

pub(super) fn program_dir(ws: &Workspace, file: &Path) -> PathBuf {
    let id = hex(blake3::hash(file.as_os_str().as_encoded_bytes()).as_bytes());
    // Identical C can still link to a different runtime after a patch change.
    ws.state
        .join("executables")
        .join(lean_rt::patches::active().version)
        .join(id)
}

fn objects_dir(ws: &Workspace) -> PathBuf {
    ws.state
        .join("executables")
        .join(lean_rt::patches::active().version)
        .join("objects")
}

/// Shared library objects live under `objects_dir` so multi-executable workspaces compile
/// each library module once; the executable's own root stays under its private `ir_dir`
/// so executable-specific `moreLeancArgs` never collide with libraries or other executables.
fn module_o_path(ir_dir: &Path, objects_dir: &Path, exe_root: &str, name: &str) -> PathBuf {
    let base = if name == exe_root { ir_dir } else { objects_dir };
    base.join(module_rel_o_path(name))
}

impl Programs {
    pub fn prepare(
        ws: &Workspace,
        plan: &Plan,
        roots: &[String],
        native_keys: &std::collections::HashMap<String, String>,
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
            core_masks: FxHashMap::default(),
            native_specs: FxHashMap::default(),
            sources: FxHashMap::default(),
            refused: FxHashMap::default(),
            kit: None,
            abi_sha256: String::new(),
            loaders_sha256: String::new(),
        };

        if roots.is_empty() {
            return this;
        }
        let base = load_manifest(&ws.base).key();
        let obtained = match kit::obtain(&base, cfg.no_cache || check) {
            Ok(obtained) => obtained,
            Err(reason) => {
                for root in roots {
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
        this.abi_sha256 = obtained.abi_sha256;
        this.loaders_sha256 = obtained.loaders_sha256;

        // Load the base set once to propagate ABI initializer mismatches and core static
        // archive usage for both legacy (all-phase) and module-system (runtime-only) roots.
        let base_set = super::load_set(&ws.base);
        let mut all_core_mask: FxHashMap<String, u8> = FxHashMap::default();
        let mut rt_core_mask: FxHashMap<String, u8> = FxHashMap::default();
        let mut all_initializers = base_initializers.clone();
        let mut rt_initializers = base_initializers;
        let has_init_mismatches = !all_initializers.is_empty();
        for m in &base_set.modules {
            let own = base_namespace_bit(&m.header.module);
            let mut mask_all = own;
            let mut mask_rt = own;
            let mut init_all = None;
            let mut init_rt = None;
            for imp in &m.header.direct {
                let imp_own = base_namespace_bit(&imp.module);
                mask_all |= all_core_mask.get(&imp.module).copied().unwrap_or(imp_own);
                if has_init_mismatches && init_all.is_none() {
                    init_all = all_initializers.get(&imp.module).cloned();
                }
                if !imp.meta {
                    mask_rt |= rt_core_mask.get(&imp.module).copied().unwrap_or(imp_own);
                    if has_init_mismatches && init_rt.is_none() {
                        init_rt = rt_initializers.get(&imp.module).cloned();
                    }
                }
            }
            if mask_all != 0 {
                all_core_mask.insert(m.header.module.clone(), mask_all);
            }
            if mask_rt != 0 {
                rt_core_mask.insert(m.header.module.clone(), mask_rt);
            }
            if let Some(r) = init_all {
                all_initializers.entry(m.header.module.clone()).or_insert(r);
            }
            if let Some(r) = init_rt {
                rt_initializers.entry(m.header.module.clone()).or_insert(r);
            }
        }
        drop(base_set);

        let mut is_module_root: FxHashMap<&str, bool> = FxHashMap::default();
        for m in &plan.modules {
            is_module_root.insert(m.name.as_str(), m.module);
            let mut mask_all = 0u8;
            let mut mask_rt = 0u8;
            let mut init_all = None;
            let mut init_rt = None;
            for imp in &m.imports {
                let imp_own = base_namespace_bit(&imp.module);
                mask_all |= all_core_mask.get(&imp.module).copied().unwrap_or(imp_own);
                if has_init_mismatches && init_all.is_none() {
                    init_all = all_initializers.get(&imp.module).cloned();
                }
                if !imp.is_meta {
                    mask_rt |= rt_core_mask.get(&imp.module).copied().unwrap_or(imp_own);
                    if has_init_mismatches && init_rt.is_none() {
                        init_rt = rt_initializers.get(&imp.module).cloned();
                    }
                }
            }
            if mask_all != 0 {
                all_core_mask.insert(m.name.clone(), mask_all);
            }
            if mask_rt != 0 {
                rt_core_mask.insert(m.name.clone(), mask_rt);
            }
            if let Some(r) = init_all {
                all_initializers.entry(m.name.clone()).or_insert(r);
            }
            if let Some(r) = init_rt {
                rt_initializers.entry(m.name.clone()).or_insert(r);
            }
        }

        let mut selected = rustc_hash::FxHashSet::default();
        let mut eligible_roots = Vec::new();
        for root in roots {
            let runtime_only = is_module_root.get(root.as_str()).copied().unwrap_or(false);
            let initializers = if runtime_only {
                &rt_initializers
            } else {
                &all_initializers
            };
            if let Some(reason) = initializers.get(root) {
                this.refused.insert(root.clone(), reason.clone());
                continue;
            }
            let needed = runtime_workspace_closure(plan, root, runtime_only);
            if needed.is_empty() {
                this.refused.insert(root.clone(), "no current native build plan".into());
                continue;
            }
            selected.extend(needed.iter().copied());
            eligible_roots.push(root.clone());
            // Match Lake's `recComputeModuleLinkInfo` order: root first, then transitive runtime imports
            // in topological order.
            let mut ordered = Vec::with_capacity(needed.len());
            ordered.push(root.clone());
            for m in &plan.modules {
                if m.name != *root && needed.contains(m.name.as_str()) {
                    ordered.push(m.name.clone());
                }
            }
            let mask_map = if runtime_only { &rt_core_mask } else { &all_core_mask };
            this.core_masks.insert(root.clone(), mask_map.get(root).copied().unwrap_or(0));
            this.closures.insert(root.clone(), ordered);
        }
        // Compute compile-input hashes over the full transitive closure (including `meta` imports)
        // so edits to compile-time macro dependencies invalidate C slots for runtime modules.
        let full_closure = transitive_module_closure(plan, &eligible_roots);
        let settings = plan.settings_for(&full_closure);
        let mut all_inputs: FxHashMap<String, Hash> = FxHashMap::default();
        for m in plan.modules.iter().filter(|m| full_closure.contains(m.name.as_str())) {
            let path = ws.dir.join(&m.file);
            let source = std::fs::read(&path).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
            let key = UserCache::module_key_with_natives(
                &base,
                &m.name,
                &source,
                settings.get(&m.name).map_or("", |v| v.get()),
                native_keys.get(&m.name).map(String::as_str),
            );
            let imports: Vec<_> = m
                .imports
                .iter()
                .filter_map(|i| all_inputs.get(&i.module).copied())
                .collect();
            let inputs = UserCache::key(&key, &imports);
            all_inputs.insert(m.name.clone(), inputs);
            if selected.contains(m.name.as_str()) {
                this.sources.insert(m.name.clone(), (path, blake3::hash(&source)));
                this.native_specs.insert(m.name.clone(), m.native.clone());
                this.slots
                    .insert(m.name.clone(), Slot::new(&dir.join("sources"), &m.name, inputs));
            }
        }
        this.kit = Some(obtained.dir);
        this
    }

    fn verify_sources_unchanged(&self, needed: &[String]) {
        // The build driver releases its plan while the lanes run. An edit
        // during elaboration or linking must not publish the old program
        // under the new source, or bind new code to an old cache key.
        for name in needed {
            let (path, hash) = &self.sources[name];
            if !std::fs::read(path).is_ok_and(|bytes| blake3::hash(&bytes) == *hash) {
                fail(&format!(
                    "{} changed during the build. Run leap build again",
                    path.display()
                ));
            }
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
        files: &[(&str, PathBuf, Hash)],
        cfg: BuildCfg,
        check: bool,
    ) -> Option<Result<(PathBuf, bool), String>> {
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
        h.update(b"leap-direct-exe-v1\0");
        h.update(kit.as_os_str().as_encoded_bytes()).update(b"\0");
        h.update(self.abi_sha256.as_bytes()).update(b"\0");
        h.update(self.loaders_sha256.as_bytes()).update(b"\0");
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
            return Some(Ok((program, already_published)));
        }

        if check {
            return Some(Err("native inputs changed".into()));
        }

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
                oh.update(b"leap-direct-o-v1\0");
                oh.update(c_hash);
                oh.update(kit.as_os_str().as_encoded_bytes()).update(b"\0");
                oh.update(self.abi_sha256.as_bytes()).update(b"\0");
                oh.update(self.loaders_sha256.as_bytes()).update(b"\0");
                oh.update(cc.as_os_str().as_encoded_bytes()).update(b"\0");
                for a in &cflags {
                    oh.update(&(a.len() as u64).to_le_bytes()).update(a.as_bytes());
                }
                let o_inputs_hash: Hash = oh.finalize().into();
                (c_path, o_path, meta_path, cflags, o_inputs_hash)
            })
            .collect();

        enum CompileOutcome {
            Ok,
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
                        let (c_path, o_path, meta_path, cflags, o_inputs_hash) = &tasks[idx];
                        if let Ok(bytes) = std::fs::read(meta_path)
                            && let Ok(meta) = serde_json::from_slice::<ObjectMeta>(&bytes)
                            && meta.inputs_hash == *o_inputs_hash
                            && file_stamp(o_path) == Some(meta.o_stamp)
                        {
                            local.push((
                                idx,
                                match meta.refused {
                                    Some(reason) => CompileOutcome::Refused(reason),
                                    None => CompileOutcome::Ok,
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
                        let o_tmp = o_path.with_extension(format!("export.tmp.{}", super::unique_suffix()));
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
                        if !out.status.success() {
                            let _ = std::fs::remove_file(&o_tmp);
                            let msg = format!(
                                "{}{}",
                                String::from_utf8_lossy(&out.stdout),
                                String::from_utf8_lossy(&out.stderr)
                            );
                            local.push((idx, CompileOutcome::Failed(format!("compiling {}: {}", c_path.display(), msg.trim()))));
                            continue;
                        }
                        if let Err(e) = std::fs::rename(&o_tmp, o_path) {
                            let _ = std::fs::remove_file(&o_tmp);
                            local.push((idx, CompileOutcome::Failed(format!("writing {}: {e}", o_path.display()))));
                            continue;
                        }
                        let refused = match inspect_object_file(kit, o_path, symbols) {
                            Ok(r) => r,
                            Err(e) => {
                                local.push((idx, CompileOutcome::Failed(e)));
                                continue;
                            }
                        };
                        if let Some(o_stamp) = file_stamp(o_path)
                            && let Ok(meta_bytes) = serde_json::to_vec(&ObjectMeta {
                                inputs_hash: *o_inputs_hash,
                                o_stamp,
                                refused: refused.clone(),
                            })
                        {
                            let _ = super::write_atomic(meta_path, &meta_bytes);
                        }
                        local.push((
                            idx,
                            match refused {
                                Some(reason) => CompileOutcome::Refused(reason),
                                None => CompileOutcome::Ok,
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
                CompileOutcome::Ok => {}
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

        // Link `dir/program` directly via `cc -o <tmp> @program.rsp`.
        let kit_str = kit.to_string_lossy();
        let mut rsp_args = Vec::with_capacity(tasks.len() + user_link_args.len() + 64);
        for (_, o_path, _, _, _) in &tasks {
            rsp_args.push(o_path.to_string_lossy().into_owned());
        }
        rsp_args.extend(user_link_args);
        rsp_args.push("-L".to_owned());
        rsp_args.push(kit.join("lib/lean").to_string_lossy().into_owned());
        if !custom_cc {
            rsp_args.extend(
                split_flags(lean_rt::prims::sys::INTERNAL_LINKER_FLAGS).map(|tok| tok.replace("ROOT", &kit_str)),
            );
        }
        rsp_args.extend(core_static_linker_flags(core_mask, raw_objects.is_empty()));

        let rsp_path = dir.join("program.rsp");
        if let Err(e) = write_rsp(&rsp_path, &rsp_args) {
            fail(&format!("writing {}: {e}", rsp_path.display()));
        }
        let prog_tmp = dir.join(format!("program.tmp.{}", super::unique_suffix()));
        let link_out = Command::new(&cc)
            .current_dir(&ws.dir)
            .arg("-o")
            .arg(&prog_tmp)
            .arg(format!("@{}", rsp_path.display()))
            .output()
            .unwrap_or_else(|e| fail(&format!("running {}: {e}", cc.display())));
        if !link_out.status.success() {
            let _ = std::fs::remove_file(&prog_tmp);
            let msg = format!(
                "{}{}",
                String::from_utf8_lossy(&link_out.stdout),
                String::from_utf8_lossy(&link_out.stderr)
            );
            fail(&format!("building {}: {}", file.display(), msg.trim()));
        }
        if let Err(e) = std::fs::rename(&prog_tmp, &program) {
            let _ = std::fs::remove_file(&prog_tmp);
            fail(&format!("writing {}: {e}", program.display()));
        }

        self.verify_sources_unchanged(needed);

        if let Some(program_stamp) = file_stamp(&program)
            && let Ok(bytes) = serde_json::to_vec(&ExeStamp {
                inputs_hash,
                program_stamp,
                published_stamp: None,
            })
        {
            let _ = super::write_atomic(&stamp_path, &bytes);
        }
        Some(Ok((program, false)))
    }

    fn program(&self, ws: &Workspace, exe: &Exe, cfg: BuildCfg, check: bool) -> Result<(PathBuf, bool), String> {
        if let Some(reason) = self.refused.get(&exe.root) {
            return Err(reason.clone());
        }
        let kit = self.kit.as_ref().ok_or("no native kit")?;
        let needed = &self.closures[&exe.root];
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
            for symbol in refs {
                if let Some(reason) = self.symbols.get(&symbol) {
                    return Err(format!("{name} references {reason}"));
                }
            }
            files.push((name.as_str(), slot.path(), record.source_hash));
        }
        drop(manifest);

        if let Some(direct) = self.try_direct_program(ws, exe, kit, needed, &files, cfg, check) {
            return direct;
        }

        let file = ws.exe_path(exe);
        let dir = program_dir(ws, &file);
        let program = dir.join("program");
        if check && (!program.is_file() || !file.is_file()) {
            return Err("no native build".into());
        }
        let input = dir.join("request.json");
        let output = dir.join("result.json");
        let _ = std::fs::remove_file(dir.join("stamp.json"));
        let me = std::env::current_exe().expect("this executable");
        let jobs = cfg
            .jobs
            .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, usize::from))
            .max(1);
        let req_files: Vec<(&str, &Path)> = files.iter().map(|(n, p, _)| (*n, p.as_path())).collect();
        let request = serde_json::json!({"root":exe.root,"file":file,"dir":dir,"sources":req_files,
            "jobs":jobs,"checkOnly":check,"checker":me});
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
        Ok((program, false))
    }

    pub fn publish(&self, ws: &Workspace, exe: &Exe, cfg: BuildCfg, check: bool) -> bool {
        let file = ws.exe_path(exe);
        match self.program(ws, exe, cfg, check) {
            Ok((program, already_published)) => {
                if already_published {
                    return true;
                }
                if !identical(&program, &file) {
                    if check {
                        ws.launcher(exe);
                        return false;
                    }
                    std::fs::create_dir_all(file.parent().expect("executable parent"))
                        .unwrap_or_else(|e| fail(&e.to_string()));
                    super::publish_file(&file, |tmp| {
                        let mut input = std::fs::File::open(&program)?;
                        let mut output = std::fs::File::create_new(tmp)?;
                        std::io::copy(&mut input, &mut output)?;
                        output.set_permissions(input.metadata()?.permissions())
                    })
                    .unwrap_or_else(|e| fail(&format!("{}: {e}", file.display())));
                }
                // Record the published file's stamp so subsequent no-op builds skip copying and hashing.
                let stamp_path = program_dir(ws, &file).join("stamp.json");
                if let Ok(bytes) = std::fs::read(&stamp_path)
                    && let Ok(mut stamp) = serde_json::from_slice::<ExeStamp>(&bytes)
                    && let Some(pub_stamp) = file_stamp(&file)
                {
                    stamp.published_stamp = Some(pub_stamp);
                    if let Ok(updated) = serde_json::to_vec(&stamp) {
                        let _ = super::write_atomic(&stamp_path, &updated);
                    }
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
}
