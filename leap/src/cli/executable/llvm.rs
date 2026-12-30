//! Direct `Lean.IR -> LLVM IR -> .o` compilation from Leap `.oleap` module artifacts.
//!
//! Reads `Section::Ir`, `Section::Entries` (and `Section::ColdEntries` when a module mixes
//! `builtin_initialize` and `initialize`), `Section::Module`, and `Section::Constants` directly
//! from checked `.oleap` artifacts — including cached dependency artifacts downloaded via
//! `leap cache get` — without emitting C during elaboration or invoking `clang -c`.
#![forbid(unsafe_code)]

use crate::artifact::{Artifact, DirectImport, Hash, Section, hex};
use crate::build::const_section::ConstSection;
use crate::build::deps::SetManifest;
use crate::expr::E;
use lean_native::exe::emit_exe_module_with_refs_in_closure;
use lean_native::exe_build::compile_ll_str_to_obj;
use lean_native::exe_meta::{
    ExeImport, ExeModuleInfo, ExeName, ExeWorld, FlatBaseWorld, InitEntry, ModSet,
    ModuleWorldDelta, extract_ir_decls_from_entries, extract_world_delta_with_borrow,
    has_postponed_compile_entries, has_self_call_in_mono_entries, merge_init_entries,
    read_decl_positions_from_entries, read_exe_flat_overlays_from_entries,
    read_export_attr_from_entries, read_init_attr_from_entries, read_init_order_from_entries,
    read_meta_ext_from_entries,
};
use lean_rt::ir::decode_head;
use lean_rt::obj::Ref;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::path::Path;

pub(super) fn parse_module_name(name: &str) -> ExeName {
    ExeName::from_strs(&name.split('.').collect::<Vec<_>>())
}

fn read_is_module_from_slice(bytes: &[u8]) -> bool {
    serde_json::from_slice::<serde_json::Value>(bytes)
        .ok()
        .and_then(|val| val["visibility"]["module"].as_bool())
        .unwrap_or(false)
}

fn read_is_module(artifact: &Artifact) -> bool {
    let Ok(bytes) = artifact.section(Section::Module) else {
        return false;
    };
    read_is_module_from_slice(bytes)
}

fn read_is_module_from_file(path: &Path, dir: &crate::artifact::Directory) -> bool {
    use std::os::unix::fs::FileExt;
    let Ok((offset, len, _)) = dir.place(Section::Module) else {
        return false;
    };
    let Ok(file) = std::fs::File::open(path) else {
        return false;
    };
    let mut buf = vec![0u8; len];
    if file.read_exact_at(&mut buf, offset as u64).is_err() {
        return false;
    }
    read_is_module_from_slice(&buf)
}

/// Detect whether `main` in the root module's `Section::Constants` returns `IO UInt32`.
fn main_returns_uint32(artifact: &Artifact) -> bool {
    let Ok(sec) = ConstSection::of_artifact(artifact) else {
        return false;
    };
    for i in 0..sec.const_count() {
        let (name_id, _) = sec.const_name_and_lparams(i);
        let key = sec.name_key(name_id);
        if key.len() == 1 && key[0].0 && key[0].2 == b"main" {
            let (mut ty_id, _) = sec.const_type_and_flags(i);
            loop {
                match sec.expr_view(ty_id) {
                    E::Pi(_, _, _, body) => ty_id = body.0,
                    E::App(_, arg) => {
                        if let E::Const(c_id, _) = sec.expr_view(arg.0) {
                            let ck = sec.name_key(c_id.0);
                            return ck.len() == 1 && ck[0].0 && ck[0].2 == b"UInt32";
                        }
                        return false;
                    }
                    _ => return false,
                }
            }
        }
    }
    false
}

/// Map `Section::Ir` (1 table) and `Section::Entries` (3 tables) from an `.oleap` artifact.
struct MappedSections {
    ir_reg: Option<lean_rt::region::Region>,
    entries_reg: Option<lean_rt::region::Region>,
}

impl MappedSections {
    fn open(artifact: &Artifact) -> Result<Self, String> {
        let ir_reg = if artifact.has_section(Section::Ir) {
            let (offset, len, hash) = artifact.place(Section::Ir)?;
            Some(
                lean_rt::region::map_section(&artifact.path, &artifact.file, offset, len, &hash)
                    .map_err(|e| format!("{}: mapping IR: {e:?}", artifact.path.display()))?,
            )
        } else {
            None
        };
        let entries_reg = if artifact.has_section(Section::Entries) {
            let (offset, len, hash) = artifact.place(Section::Entries)?;
            Some(
                lean_rt::region::map_section(&artifact.path, &artifact.file, offset, len, &hash)
                    .map_err(|e| format!("{}: mapping entries: {e:?}", artifact.path.display()))?,
            )
        } else {
            None
        };
        Ok(Self {
            ir_reg,
            entries_reg,
        })
    }

    fn tables(&self) -> Vec<Ref<'_>> {
        let mut out = Vec::with_capacity(4);
        if let Some(r) = &self.ir_reg {
            out.push(r.root());
        }
        if let Some(r) = &self.entries_reg {
            let root = r.root();
            for part in 0..3 {
                out.push(root.field(part));
            }
        }
        out
    }

    fn ir_decls(&self) -> Vec<Ref<'_, lean_rt::views::IrDecl>> {
        match &self.ir_reg {
            Some(r) => extract_ir_decls_from_entries(r.root()),
            None => Vec::new(),
        }
    }
}

/// Fast pure-Rust pre-filter: whether a module's `.oleap` extension sections (`Section::ColdEntries`
/// where `Lean.Compiler.LCNF.monoExt` lives, or `Section::Entries`) contain at least one
/// `Lean.Compiler.LCNF.monoExt` declaration with a direct self-call (or an unrecognized shape).
pub(super) fn artifact_has_self_call_mono(artifact_path: &Path, hash: &Hash) -> bool {
    let Ok(artifact) = Artifact::map(artifact_path, hash) else {
        return false;
    };
    let file_len = artifact.file.metadata().map(|m| m.len()).unwrap_or(0);
    for section in [Section::ColdEntries, Section::Entries] {
        if !artifact.has_section(section) {
            continue;
        }
        let Ok((offset, len, shash)) = artifact.place(section) else {
            continue;
        };
        if (offset as u64).saturating_add(len as u64) > file_len {
            continue;
        }
        let Ok(reg) = lean_rt::region::map_section(&artifact.path, &artifact.file, offset, len, &shash) else {
            continue;
        };
        let root = reg.root();
        if (0..3).any(|part| has_self_call_in_mono_entries(root.field(part))) {
            return true;
        }
    }
    false
}

/// Register flattened-loop overlay declarations produced by standalone `LeapExeFlatLoop` into
/// `world` and return the set of modules that received at least one replacement.
pub(super) fn register_flat_overlays_in_world(
    overlay_path: &Path,
    overlay_hash: &Hash,
    world: &mut ExeWorld,
) -> Result<FxHashSet<ExeName>, String> {
    let artifact = Artifact::map(overlay_path, overlay_hash)?;
    let mapped = MappedSections::open(&artifact)?;
    let Some(entries_reg) = &mapped.entries_reg else {
        return Ok(FxHashSet::default());
    };
    let mut mods = FxHashSet::default();
    for (mod_name, caller_overlays) in read_exe_flat_overlays_from_entries(entries_reg.root().field(2)) {
        for (_, decls) in &caller_overlays {
            world.register_overlay_decls(&mod_name, decls);
        }
        mods.insert(mod_name);
    }
    Ok(mods)
}

/// Load or build the cached zero-deserialization `FlatBaseWorld` for the toolchain's base set
/// (`Init`, `Std`, `Lean`, `Lake`). Cached globally by `(LEAP_BUILD_ID, exe_compiler_id, base_key)`
/// under `~/.cache/leap/`.
pub(super) fn load_base_world(
    ws_base: &Path,
    base_key: &Hash,
    jobs: usize,
) -> Result<ExeWorld, String> {
    let compiler_id = lean_native::exe_build::exe_compiler_id();
    let mut key_h = blake3::Hasher::new();
    key_h.update(base_key);
    key_h.update(&compiler_id);
    let eff_base_key: [u8; 32] = *key_h.finalize().as_bytes();

    let cache_dir = crate::elab::lean_meta::cache_dir();
    let cache_path = cache_dir.join(format!(
        "exe-world-base-v4-{}-{}.bin",
        env!("LEAP_BUILD_ID"),
        hex(&eff_base_key)
    ));
    if let Ok(bytes) = std::fs::read(&cache_path)
        && let Ok(flat) = FlatBaseWorld::from_bytes(bytes, env!("LEAP_BUILD_ID"), &eff_base_key)
    {
        return Ok(ExeWorld::with_base(flat));
    }

    let manifest = SetManifest::load(ws_base);
    let artifacts_dir = ws_base.join("artifacts");
    let modules = &manifest.modules;
    let nmods = modules.len();

    // Read tiny `.oleap` headers in parallel to build topological waves so `FnExcl` and
    // `closed_pap` propagate identically to sequential topological order while utilizing all cores.
    let next_hdr = std::sync::atomic::AtomicUsize::new(0);
    let workers = jobs.min(nmods).max(1);
    let mut direct_imports: Vec<Option<Result<Vec<DirectImport>, String>>> =
        (0..nmods).map(|_| None).collect();
    std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(workers);
        for _ in 0..workers {
            handles.push(s.spawn(|| {
                let mut local = Vec::new();
                loop {
                    let idx = next_hdr.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if idx >= nmods {
                        break;
                    }
                    let (_, hash) = &modules[idx];
                    let path = crate::artifact::path(&artifacts_dir, hash);
                    let res = Artifact::header(&path, hash).map(|(h, _)| h.direct);
                    local.push((idx, res));
                }
                local
            }));
        }
        for h in handles {
            for (idx, res) in h.join().expect("base header worker panicked") {
                direct_imports[idx] = Some(res);
            }
        }
    });

    let mut idx_by_name: FxHashMap<&str, usize> = FxHashMap::default();
    idx_by_name.reserve(nmods);
    for (i, (name, _)) in modules.iter().enumerate() {
        idx_by_name.insert(name.as_str(), i);
    }
    let mut levels = vec![0usize; nmods];
    let mut uses_lean = vec![false; nmods];
    let mut max_level = 0usize;
    for i in 0..nmods {
        let direct = direct_imports[i].take().expect("header")?;
        let mut lvl = 0usize;
        let mut ul = false;
        for imp in &direct {
            if let Some(&dep) = idx_by_name.get(imp.module.as_str()) {
                if dep < i {
                    lvl = lvl.max(levels[dep] + 1);
                }
                if !imp.meta && (imp.module == "Lean" || imp.module.starts_with("Lean.") || uses_lean[dep]) {
                    ul = true;
                }
            } else if !imp.meta && (imp.module == "Lean" || imp.module.starts_with("Lean.")) {
                ul = true;
            }
        }
        levels[i] = lvl;
        uses_lean[i] = ul;
        max_level = max_level.max(lvl);
    }

    let mut waves: Vec<Vec<usize>> = vec![Vec::new(); max_level + 1];
    for (i, &lvl) in levels.iter().enumerate() {
        waves[lvl].push(i);
    }

    let mut entries: Vec<Option<(ModuleWorldDelta, bool)>> = (0..nmods).map(|_| None).collect();
    let mut world = ExeWorld::default();
    for wave in &waves {
        if wave.is_empty() {
            continue;
        }
        let next_w = std::sync::atomic::AtomicUsize::new(0);
        let w_workers = jobs.min(wave.len()).max(1);
        let world_ref = &world;
        let mut wave_deltas: Vec<Option<Result<ModuleWorldDelta, String>>> =
            (0..wave.len()).map(|_| None).collect();
        std::thread::scope(|s| {
            let mut handles = Vec::with_capacity(w_workers);
            for _ in 0..w_workers {
                handles.push(s.spawn(|| {
                    let mut local = Vec::new();
                    loop {
                        let pos = next_w.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if pos >= wave.len() {
                            break;
                        }
                        let idx = wave[pos];
                        let (name, hash) = &modules[idx];
                        let path = crate::artifact::path(&artifacts_dir, hash);
                        let res = extract_delta_from_artifact(
                            &path,
                            hash,
                            name,
                            world_ref,
                            None,
                            true,
                        )
                        .map(|(d, _)| d);
                        local.push((pos, res));
                    }
                    local
                }));
            }
            for h in handles {
                for (pos, res) in h.join().expect("base world worker panicked") {
                    wave_deltas[pos] = Some(res);
                }
            }
        });
        for (pos, &idx) in wave.iter().enumerate() {
            let delta = wave_deltas[pos].take().expect("wave delta")?;
            world.apply_delta(&delta, true);
            entries[idx] = Some((delta, uses_lean[idx]));
        }
    }
    let entries: Vec<(ModuleWorldDelta, bool)> =
        entries.into_iter().map(|e| e.expect("entry")).collect();

    let flat = FlatBaseWorld::build(env!("LEAP_BUILD_ID"), &eff_base_key, &entries)?;
    let _ = crate::cli::write_atomic(&cache_path, flat.as_bytes());
    Ok(ExeWorld::with_base(flat))
}

const CACHED_DELTA_VERSION: u32 = 5;

#[derive(Serialize, Deserialize)]
pub(super) struct CachedModuleDelta {
    version: u32,
    build_id: String,
    compiler_id: [u8; 32],
    artifact_hash: Hash,
    pub(super) content_hash: Hash,
    pub(super) import_world_hash: Hash,
    pub(super) delta_hash: Hash,
    pub(super) delta: ModuleWorldDelta,
    pub(super) direct: Vec<DirectImport>,
}

/// Content hash of the exact `.oleap` inputs read by direct LLVM emission: `header` fields,
/// `is_module`, and the lengths and blake3 hashes of `Section::{Ir, Entries, ColdEntries,
/// Constants}` (excluding `Manifest` and unrelated `Module`/`Kernel`/`States` metadata that can
/// change when an upstream module's private body is edited without changing this module's code).
fn artifact_content_hash(
    artifact_path: &Path,
    header: &crate::artifact::Header,
    dir: &crate::artifact::Directory,
) -> Hash {
    let mut h = blake3::Hasher::new();
    h.update(b"direct-llvm-content-v2\0");
    h.update(&(header.module.len() as u64).to_le_bytes())
        .update(header.module.as_bytes());
    h.update(&[header.origin as u8, u8::from(read_is_module_from_file(artifact_path, dir))]);
    h.update(&header.base);
    h.update(&(header.direct.len() as u64).to_le_bytes());
    for imp in &header.direct {
        h.update(&(imp.module.len() as u64).to_le_bytes())
            .update(imp.module.as_bytes());
        h.update(&[u8::from(imp.public), u8::from(imp.all), u8::from(imp.meta)]);
    }
    for sec in [
        Section::Ir,
        Section::Entries,
        Section::ColdEntries,
        Section::Constants,
    ] {
        if let Ok((_, len, sec_hash)) = dir.place(sec) {
            h.update(&[1u8, sec as u8]);
            h.update(&(len as u64).to_le_bytes());
            h.update(&sec_hash);
        } else {
            h.update(&[0u8, sec as u8]);
        }
    }
    h.finalize().into()
}

fn extract_delta_from_artifact(
    path: &Path,
    hash: &Hash,
    module_name: &str,
    world: &ExeWorld,
    allowed_mods: Option<&ModSet>,
    is_stock_core: bool,
) -> Result<(ModuleWorldDelta, Vec<DirectImport>), String> {
    let (header, _) = Artifact::header(path, hash)?;
    let artifact = Artifact::map(path, hash)?;
    let is_module = read_is_module(&artifact);
    let mapped = MappedSections::open(&artifact)?;
    let tables = mapped.tables();
    let ir_decls = mapped.ir_decls();
    let delta = extract_world_delta_with_borrow(
        parse_module_name(module_name),
        is_module,
        &tables,
        &ir_decls,
        world,
        allowed_mods,
        is_stock_core,
    );
    Ok((delta, header.direct))
}

/// Fast-path probe of a module's cached sidecar (`<o_path>.o.world`), manifest-independent content
/// hash, and direct imports: returns `(Some(cached), content_hash, direct)` without opening the
/// `.oleap` when `artifact_hash` matches, or after reading only the tiny `.oleap` header when an
/// upstream edit re-keyed the artifact manifest without changing this module's sections (caller
/// still validates `import_world_hash` in topological order).
pub(super) fn probe_module_delta_and_imports(
    artifact_path: &Path,
    hash: &Hash,
    compiler_id: &[u8; 32],
    cache_path: &Path,
) -> Result<(Option<CachedModuleDelta>, Hash, Vec<DirectImport>), String> {
    let valid_cached = std::fs::read(cache_path)
        .ok()
        .and_then(|bytes| bincode::deserialize::<CachedModuleDelta>(&bytes).ok())
        .filter(|c| {
            c.version == CACHED_DELTA_VERSION
                && c.build_id == env!("LEAP_BUILD_ID")
                && c.compiler_id == *compiler_id
        });
    if let Some(cached) = valid_cached.as_ref()
        && cached.artifact_hash == *hash
    {
        let content_hash = cached.content_hash;
        let direct = cached.direct.clone();
        return Ok((valid_cached, content_hash, direct));
    }
    let (header, dir) = Artifact::header(artifact_path, hash)?;
    let content_hash = artifact_content_hash(artifact_path, &header, &dir);
    if let Some(cached) = valid_cached
        && cached.content_hash == content_hash
    {
        return Ok((Some(cached), content_hash, header.direct));
    }
    Ok((None, content_hash, header.direct))
}

/// Extract a finalized `ModuleWorldDelta` (including `ownership::check`-verified borrow workers)
/// against `world` restricted to `allowed_mods`, hash it, and write `<o_path>.o.world` atomically.
#[allow(clippy::too_many_arguments)]
pub(super) fn finalize_and_cache_module_delta(
    artifact_path: &Path,
    hash: &Hash,
    content_hash: Hash,
    module_name: &str,
    compiler_id: &[u8; 32],
    import_world_hash: Hash,
    world: &ExeWorld,
    allowed_mods: &ModSet,
    cache_path: &Path,
) -> Result<(ModuleWorldDelta, Hash), String> {
    let (delta, direct) = extract_delta_from_artifact(
        artifact_path,
        hash,
        module_name,
        world,
        Some(allowed_mods),
        false,
    )?;
    let delta_bytes =
        bincode::serialize(&delta).map_err(|e| format!("serializing world delta: {e}"))?;
    let delta_hash: Hash = blake3::hash(&delta_bytes).into();
    if let Some(parent) = cache_path.parent() {
        let _ = std::fs::create_dir_all(parent);
    }
    if let Ok(bytes) = bincode::serialize(&CachedModuleDelta {
        version: CACHED_DELTA_VERSION,
        build_id: env!("LEAP_BUILD_ID").to_owned(),
        compiler_id: *compiler_id,
        artifact_hash: *hash,
        content_hash,
        import_world_hash,
        delta_hash,
        delta: delta.clone(),
        direct,
    }) {
        let _ = crate::cli::write_atomic(cache_path, &bytes);
    }
    Ok((delta, delta_hash))
}

pub(super) enum CompileArtifact {
    Compiled(Vec<String>),
    Refused(String),
}

/// Emit LLVM IR from a checked `.oleap` artifact, compile it to relocatable object `o_tmp`, and
/// return the external IR symbol names (`world.c_name`) referenced by the module (or a launcher
/// refusal if a non-`module` file left declarations deferred under `compiler.postponeCompile`).
#[allow(clippy::too_many_arguments)]
pub(super) fn compile_module_from_artifact(
    artifact_path: &Path,
    hash: &Hash,
    module_name: &str,
    direct: &[DirectImport],
    uses_lean_pkg: bool,
    allowed_mods: &ModSet,
    world: &ExeWorld,
    o_tmp: &Path,
    overlay_artifact: Option<(&Path, &Hash)>,
) -> Result<CompileArtifact, String> {
    let artifact = Artifact::map(artifact_path, hash)?;
    let is_module = read_is_module(&artifact);
    let mapped = MappedSections::open(&artifact)?;
    let tables = mapped.tables();
    if !is_module && tables.iter().any(|&tbl| has_postponed_compile_entries(tbl)) {
        return Ok(CompileArtifact::Refused(format!(
            "{module_name} has declarations deferred by compiler.postponeCompile"
        )));
    }
    let mname = parse_module_name(module_name);
    let stock_decls = mapped.ir_decls();
    let overlay_art = match overlay_artifact {
        Some((p, h)) => Some(Artifact::map(p, h)?),
        None => None,
    };
    let overlay_mapped = match &overlay_art {
        Some(a) => Some(MappedSections::open(a)?),
        None => None,
    };
    let decls = if let Some(om) = &overlay_mapped
        && let Some(entries_reg) = &om.entries_reg
    {
        let mut by_caller: FxHashMap<ExeName, Vec<Ref<'_, lean_rt::views::IrDecl>>> =
            FxHashMap::default();
        for (mod_name, caller_overlays) in read_exe_flat_overlays_from_entries(entries_reg.root().field(2)) {
            if mod_name == mname {
                for (caller, rdecls) in caller_overlays {
                    by_caller.insert(caller, rdecls);
                }
            }
        }
        if by_caller.is_empty() {
            stock_decls
        } else {
            let mut out = Vec::with_capacity(stock_decls.len() + by_caller.len() * 2);
            let mut emitted_extras: FxHashSet<ExeName> = FxHashSet::default();
            for d in stock_decls {
                let head = decode_head(d);
                let name = ExeName::from_lean(head.name());
                if let Some(repls) = by_caller.get(&name) {
                    for &rd in repls {
                        let rhead = decode_head(rd);
                        let rname = ExeName::from_lean(rhead.name());
                        if rname == name || emitted_extras.insert(rname) {
                            out.push(rd);
                        }
                    }
                } else {
                    out.push(d);
                }
            }
            out
        }
    } else {
        stock_decls
    };

    let pkg = world.module_pkg(&mname).map(str::to_owned);

    // Build ordered direct imports, deduplicating by module with runtime (`!is_meta`) precedence.
    let mut imports: Vec<ExeImport> = Vec::with_capacity(direct.len());
    let mut imp_idx: FxHashMap<ExeName, usize> = FxHashMap::default();
    for imp in direct {
        let im = parse_module_name(&imp.module);
        if !world.has_module(&im) {
            continue;
        }
        if let Some(&pos) = imp_idx.get(&im) {
            if !imp.meta {
                imports[pos].is_meta = false;
            }
            imports[pos].is_exported |= imp.public;
            imports[pos].is_all |= imp.all;
        } else {
            imp_idx.insert(im.clone(), imports.len());
            imports.push(ExeImport {
                pkg: world.module_pkg(&im).map(str::to_owned),
                module: im,
                is_meta: imp.meta,
                is_exported: imp.public,
                is_all: imp.all,
            });
        }
    }

    let mut builtin_inits: Vec<InitEntry> = Vec::new();
    let mut regular_inits: Vec<InitEntry> = Vec::new();
    let mut seen_inits: FxHashSet<(ExeName, Option<ExeName>, bool)> = FxHashSet::default();
    let mut init_order: Vec<ExeName> = Vec::new();
    let mut decl_positions: FxHashMap<ExeName, (usize, usize)> = FxHashMap::default();
    let mut exports: Vec<(ExeName, String)> = Vec::new();
    let mut seen_exports: FxHashSet<(ExeName, String)> = FxHashSet::default();
    let mut meta_decls: FxHashSet<ExeName> = FxHashSet::default();

    for &tbl in &tables {
        let mut btmp = Vec::new();
        read_init_attr_from_entries(tbl, "Lean.builtinInitAttr", true, &mut btmp);
        for item in btmp {
            if seen_inits.insert((item.decl.clone(), item.init_fn.clone(), item.is_builtin)) {
                builtin_inits.push(item);
            }
        }
        let mut rtmp = Vec::new();
        read_init_attr_from_entries(tbl, "Lean.regularInitAttr", false, &mut rtmp);
        for item in rtmp {
            if seen_inits.insert((item.decl.clone(), item.init_fn.clone(), item.is_builtin)) {
                regular_inits.push(item);
            }
        }
        read_init_order_from_entries(tbl, &mut init_order);
        read_decl_positions_from_entries(tbl, &mut decl_positions);
        for item in read_export_attr_from_entries(tbl) {
            if seen_exports.insert(item.clone()) {
                exports.push(item);
            }
        }
        read_meta_ext_from_entries(tbl, &mut meta_decls);
    }

    // Only touch `Section::ColdEntries` (for `Lean.declRangeExt`) when a module mixes both
    // `builtin_initialize` and `initialize` without their order, and the section is present in the artifact file.
    if init_order.is_empty()
        && !builtin_inits.is_empty()
        && !regular_inits.is_empty()
        && artifact.has_section(Section::ColdEntries)
        && let Ok(meta) = artifact.file.metadata()
        && let Ok((offset, len, cold_hash)) = artifact.place(Section::ColdEntries)
        && (offset as u64).saturating_add(len as u64) <= meta.len()
        && let Ok(cold_reg) = lean_rt::region::map_section(
            &artifact.path,
            &artifact.file,
            offset,
            len,
            &cold_hash,
        )
    {
        let cold_root = cold_reg.root();
        for part in 0..3 {
            read_decl_positions_from_entries(cold_root.field(part), &mut decl_positions);
        }
    }

    let inits = merge_init_entries(builtin_inits, regular_inits, &init_order, &decl_positions);

    let mut closed_terms: FxHashSet<ExeName> = FxHashSet::default();
    for &d in &decls {
        let head = decode_head(d);
        if head.ext.is_none() && head.params.is_empty() {
            let fname = ExeName::from_lean(head.name());
            if fname.is_closed_term() {
                closed_terms.insert(fname);
            }
        }
    }

    // Match `EmitC.lean:1091-1102`: any module that locally defines `main` emits `run_main` and `main`.
    let main_info = decls
        .iter()
        .find_map(|&d| {
            let h = decode_head(d);
            (h.ext.is_none() && ExeName::from_lean(h.name()).is_main())
                .then_some(h.params.len() as u32)
        })
        .map(|arity| {
            if arity != 1 && arity != 2 {
                return Err(format!(
                    "{module_name}: invalid main function, incorrect arity ({arity})"
                ));
            }
            Ok((arity, main_returns_uint32(&artifact)))
        })
        .transpose()?;

    let info = ExeModuleInfo {
        module_name: mname,
        pkg,
        is_module,
        uses_lean_pkg,
        imports,
        decls,
        meta_decls,
        inits,
        exports,
        closed_terms,
        main_info,
        fingerprint: *hash,
    };

    let (ll, ir_refs) = emit_exe_module_with_refs_in_closure(&info, world, Some(allowed_mods));
    compile_ll_str_to_obj(&ll, o_tmp)?;
    Ok(CompileArtifact::Compiled(ir_refs))
}
