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
use lean_native::exe::{
    CguSplitConfig, EmittedCgu, EmittedExeCgus, emit_exe_module_cgus, render_inline_c_shims,
};
use lean_native::exe_build::ExeCompileFlags;
use lean_native::exe_meta::{
    ExeImport, ExeModuleInfo, ExeName, ExeWorld, ExternEntryKind, FlatBaseWorld, InitEntry, ModSet,
    ModuleWorldDelta, extract_ir_decls_from_entries, extract_world_delta_from_meta,
    has_postponed_compile_entries, merge_init_entries, read_decl_positions_from_entries,
    read_export_attr_from_entries, read_extern_attr_from_entries, read_init_attr_from_entries,
    read_init_order_from_entries, read_meta_ext_from_entries, read_mod_pkg_from_entries,
};
use lean_rt::ir::decode_head;
use lean_rt::obj::Ref;
use lean_rt::views::IrDeclView;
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

/// Exact non-IR metadata extracted from an `.oleap` artifact (`Section::Module`, `Section::Entries`,
/// `Section::ColdEntries`, `Section::Constants`) that direct LLVM emission and world-delta
/// extraction depend on.
///
/// Both `compute_artifact_content_hash` and `compile_module_from_artifact` consume this struct
/// exclusively, so any change to an `.oleap` that can alter emitted LLVM IR, world summaries, or
/// launcher refusal must change `header`, `Section::Ir`, or a field hashed here.
struct ExeArtifactMeta {
    is_module: bool,
    has_postponed_compile: bool,
    pkg: Option<String>,
    exports: Vec<(ExeName, String)>,
    externs: Vec<(ExeName, ExternEntryKind)>,
    inits: Vec<InitEntry>,
    meta_decls: FxHashSet<ExeName>,
    main_returns_uint32: bool,
}

impl ExeArtifactMeta {
    fn read(artifact: &Artifact, mapped: &MappedSections) -> Self {
        let is_module = read_is_module(artifact);
        let tables = mapped.tables();
        let has_postponed_compile =
            !is_module && tables.iter().any(|&tbl| has_postponed_compile_entries(tbl));

        let mut pkg: Option<String> = None;
        let mut builtin_inits: Vec<InitEntry> = Vec::new();
        let mut regular_inits: Vec<InitEntry> = Vec::new();
        let mut seen_inits: FxHashSet<(ExeName, Option<ExeName>, bool)> = FxHashSet::default();
        let mut init_order: Vec<ExeName> = Vec::new();
        let mut exports: Vec<(ExeName, String)> = Vec::new();
        let mut seen_exports: FxHashSet<(ExeName, String)> = FxHashSet::default();
        let mut extern_map: FxHashMap<ExeName, ExternEntryKind> = FxHashMap::default();
        let mut meta_decls: FxHashSet<ExeName> = FxHashSet::default();

        for &tbl in &tables {
            if pkg.is_none() {
                pkg = read_mod_pkg_from_entries(tbl);
            }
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
            for item in read_export_attr_from_entries(tbl) {
                if seen_exports.insert(item.clone()) {
                    exports.push(item);
                }
            }
            read_extern_attr_from_entries(tbl, &mut extern_map);
            read_meta_ext_from_entries(tbl, &mut meta_decls);
        }

        // Only read `Lean.declRangeExt` (and `Section::ColdEntries`) when a module mixes both
        // `builtin_initialize` and `initialize` without an explicit `Leap.initOrderExt`.
        let mut decl_positions: FxHashMap<ExeName, (usize, usize)> = FxHashMap::default();
        if init_order.is_empty() && !builtin_inits.is_empty() && !regular_inits.is_empty() {
            for &tbl in &tables {
                read_decl_positions_from_entries(tbl, &mut decl_positions);
            }
            if artifact.has_section(Section::ColdEntries)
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
        }

        let inits = merge_init_entries(builtin_inits, regular_inits, &init_order, &decl_positions);
        let mut externs: Vec<(ExeName, ExternEntryKind)> = extern_map.into_iter().collect();
        externs.sort_by(|a, b| a.0.cmp(&b.0));

        // Only scan `Section::Constants` for `main`'s return type when `Section::Ir` locally
        // defines a non-extern `main`.
        let has_main = mapped.ir_reg.as_ref().is_some_and(|r| {
            extract_ir_decls_from_entries(r.root()).iter().any(|&d| {
                matches!(d.view(), IrDeclView::Fdecl(x) if ExeName::from_lean(x.f()).is_main())
            })
        });
        let main_returns_uint32 = has_main && main_returns_uint32(artifact);

        Self {
            is_module,
            has_postponed_compile,
            pkg,
            exports,
            externs,
            inits,
            meta_decls,
            main_returns_uint32,
        }
    }

    fn hash_into(&self, h: &mut blake3::Hasher) {
        h.update(&[
            u8::from(self.is_module),
            u8::from(self.has_postponed_compile),
            u8::from(self.main_returns_uint32),
        ]);
        match &self.pkg {
            Some(p) => {
                h.update(&[1u8]);
                h.update(&(p.len() as u64).to_le_bytes()).update(p.as_bytes());
            }
            None => {
                h.update(&[0u8]);
            }
        }
        h.update(&(self.exports.len() as u64).to_le_bytes());
        for (decl, sym) in &self.exports {
            decl.hash_into(h);
            h.update(&(sym.len() as u64).to_le_bytes()).update(sym.as_bytes());
        }
        h.update(&(self.externs.len() as u64).to_le_bytes());
        for (decl, kind) in &self.externs {
            decl.hash_into(h);
            match kind {
                ExternEntryKind::Opaque => {
                    h.update(&[0u8]);
                }
                ExternEntryKind::Adhoc => {
                    h.update(&[1u8]);
                }
                ExternEntryKind::Inline(pat) => {
                    h.update(&[2u8]);
                    h.update(&(pat.len() as u64).to_le_bytes()).update(pat.as_bytes());
                }
                ExternEntryKind::Standard(sym) => {
                    h.update(&[3u8]);
                    h.update(&(sym.len() as u64).to_le_bytes()).update(sym.as_bytes());
                }
            }
        }
        h.update(&(self.inits.len() as u64).to_le_bytes());
        for init in &self.inits {
            init.decl.hash_into(h);
            match &init.init_fn {
                Some(f) => {
                    h.update(&[1u8]);
                    f.hash_into(h);
                }
                None => {
                    h.update(&[0u8]);
                }
            }
            h.update(&[u8::from(init.is_builtin)]);
        }
        let mut metas: Vec<&ExeName> = self.meta_decls.iter().collect();
        metas.sort();
        h.update(&(metas.len() as u64).to_le_bytes());
        for m in metas {
            m.hash_into(h);
        }
    }
}

/// Detect whether `main` in the root module's `Section::Constants` returns `IO UInt32`.
fn main_returns_uint32(artifact: &Artifact) -> bool {
    let Ok(sec) = ConstSection::of_artifact(artifact) else {
        return false;
    };
    for i in 0..sec.const_count() {
        let (name_id, _) = sec.const_name_and_lparams(i);
        let key = sec.name_key(name_id);
        if key.len() == 1 && !key[0].0 && key[0].2 == b"main" {
            let (mut ty_id, _) = sec.const_type_and_flags(i);
            loop {
                match sec.expr_view(ty_id) {
                    E::Pi(_, _, _, body) => ty_id = body.0,
                    E::MData(_, inner) => ty_id = inner.0,
                    E::App(_, mut arg) => {
                        loop {
                            match sec.expr_view(arg.0) {
                                E::MData(_, inner) => arg = inner,
                                E::Const(c_id, _) => {
                                    let ck = sec.name_key(c_id.0);
                                    return ck.len() == 1 && !ck[0].0 && ck[0].2 == b"UInt32";
                                }
                                _ => return false,
                            }
                        }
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

fn effective_base_key(base_key: &Hash) -> [u8; 32] {
    let compiler_id = lean_native::exe_build::exe_compiler_id();
    let mut key_h = blake3::Hasher::new();
    key_h.update(base_key);
    key_h.update(&compiler_id);
    *key_h.finalize().as_bytes()
}

/// Build the zero-deserialization `FlatBaseWorld` for toolchain base set `ws_base` in wave-parallel
/// topological order, consuming the temporary `ExeWorld` directly without duplicating deltas.
fn build_base_world(
    ws_base: &Path,
    eff_base_key: &[u8; 32],
    jobs: usize,
) -> Result<FlatBaseWorld, String> {
    let manifest = SetManifest::load(ws_base);
    let artifacts_dir = ws_base.join("artifacts");
    let modules = &manifest.modules;
    let nmods = modules.len();

    // Read tiny `.oleap` headers in parallel to build topological waves so `FnExcl` and
    // `closed_pap` propagate identically to sequential topological order while utilizing all cores.
    let next_hdr = std::sync::atomic::AtomicUsize::new(0);
    let workers = jobs.min(nmods).max(1);
    let hdr_results = std::sync::Mutex::new(Vec::with_capacity(nmods));
    leap_sys::process::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| {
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
                hdr_results
                    .lock()
                    .expect("base header results lock")
                    .extend(local);
            });
        }
    });
    let mut direct_imports: Vec<Option<Result<Vec<DirectImport>, String>>> =
        (0..nmods).map(|_| None).collect();
    for (idx, res) in hdr_results.into_inner().expect("base header results") {
        direct_imports[idx] = Some(res);
    }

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
    drop(direct_imports);
    drop(idx_by_name);

    let mut waves: Vec<Vec<usize>> = vec![Vec::new(); max_level + 1];
    for (i, &lvl) in levels.iter().enumerate() {
        waves[lvl].push(i);
    }
    drop(levels);

    let mut world = ExeWorld::default();
    let mut uses_lean_map: FxHashMap<ExeName, bool> = FxHashMap::default();
    uses_lean_map.reserve(nmods);
    for wave in &waves {
        if wave.is_empty() {
            continue;
        }
        let next_w = std::sync::atomic::AtomicUsize::new(0);
        let w_workers = jobs.min(wave.len()).max(1);
        let world_ref = &world;
        let wave_results = std::sync::Mutex::new(Vec::with_capacity(wave.len()));
        leap_sys::process::scope(|s| {
            for _ in 0..w_workers {
                s.spawn(|| {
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
                    wave_results
                        .lock()
                        .expect("base wave results lock")
                        .extend(local);
                });
            }
        });
        let mut wave_deltas: Vec<Option<Result<ModuleWorldDelta, String>>> =
            (0..wave.len()).map(|_| None).collect();
        for (pos, res) in wave_results.into_inner().expect("base wave results") {
            wave_deltas[pos] = Some(res);
        }
        for (pos, &idx) in wave.iter().enumerate() {
            let delta = wave_deltas[pos].take().expect("wave delta")?;
            uses_lean_map.insert(delta.module_name.clone(), uses_lean[idx]);
            world.apply_delta(&delta, true);
        }
    }
    drop(waves);
    drop(uses_lean);

    FlatBaseWorld::from_exe_world(env!("LEAP_BUILD_ID"), eff_base_key, world, &uses_lean_map)
}

/// Pre-build `exe-world-base.bin` into `out` during `bundle-programs` so release installations
/// load the validated base world directly without re-scanning all toolchain `.oleap` artifacts.
pub(crate) fn bundle_base_world(ws_base: &Path, base_key: &Hash, out: &Path) -> Result<(), String> {
    let eff_base_key = effective_base_key(base_key);
    let jobs = std::thread::available_parallelism()
        .map_or(1, usize::from)
        .max(1);
    let flat = build_base_world(ws_base, &eff_base_key, jobs)?;
    let path = out.join("exe-world-base.bin");
    crate::cli::write_atomic(&path, flat.as_bytes())
        .map_err(|e| format!("{}: {e}", path.display()))
}

/// Load or build the cached zero-deserialization `FlatBaseWorld` for the toolchain's base set
/// (`Init`, `Std`, `Lean`, `Lake`). Checks a release-bundled `programs/exe-world-base.bin` first,
/// then the per-user cache file under `~/.cache/leap`, falling back to building from `ws_base`.
pub(super) fn load_base_world(
    ws_base: &Path,
    base_key: &Hash,
    jobs: usize,
) -> Result<ExeWorld, String> {
    let eff_base_key = effective_base_key(base_key);

    if let Some(bundled) = crate::cli::exe_root().map(|r| r.join("programs/exe-world-base.bin"))
        && let Ok(bytes) = std::fs::read(&bundled)
        && let Ok(flat) = FlatBaseWorld::from_bytes(bytes, env!("LEAP_BUILD_ID"), &eff_base_key)
    {
        return Ok(ExeWorld::with_base(flat));
    }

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

    let flat = build_base_world(ws_base, &eff_base_key, jobs)?;
    let _ = crate::cli::write_atomic(&cache_path, flat.as_bytes());
    Ok(ExeWorld::with_base(flat))
}

const CACHED_DELTA_VERSION: u32 = 6;

#[derive(Serialize, Deserialize)]
pub(super) struct CachedModuleHeader {
    version: u32,
    build_id: String,
    compiler_id: [u8; 32],
    artifact_hash: Hash,
    pub(super) content_hash: Hash,
    pub(super) import_world_hash: Hash,
    pub(super) delta_hash: Hash,
    pub(super) direct: Vec<DirectImport>,
}

pub(super) struct ProbedModule {
    pub(super) cached: Option<CachedModuleHeader>,
    pub(super) delta_offset: u64,
    pub(super) content_hash: Option<Hash>,
    pub(super) direct: Vec<DirectImport>,
}

/// Content hash of the exact `.oleap` inputs read by direct LLVM emission and world-delta
/// extraction: `header` fields, `Section::Ir`'s length and blake3 digest, and `ExeArtifactMeta`
/// (the exact subset of `Section::{Module, Entries, ColdEntries, Constants}` consumed by codegen).
/// Edits that touch only proofs, theorems, docstrings, or non-codegen extension entries keep this
/// digest unchanged and skip `ExeWorld` loading, emission, `opt`/`llc`, and relinking.
fn compute_artifact_content_hash(
    header: &crate::artifact::Header,
    dir: &crate::artifact::Directory,
    meta: &ExeArtifactMeta,
) -> Hash {
    let mut h = blake3::Hasher::new();
    h.update(b"direct-llvm-content-v3\0");
    h.update(&(header.module.len() as u64).to_le_bytes())
        .update(header.module.as_bytes());
    h.update(&[header.origin as u8]);
    h.update(&header.base);
    h.update(&(header.direct.len() as u64).to_le_bytes());
    for imp in &header.direct {
        h.update(&(imp.module.len() as u64).to_le_bytes())
            .update(imp.module.as_bytes());
        h.update(&[u8::from(imp.public), u8::from(imp.all), u8::from(imp.meta)]);
    }
    if let Ok((_, len, sec_hash)) = dir.place(Section::Ir) {
        h.update(&[1u8]);
        h.update(&(len as u64).to_le_bytes());
        h.update(&sec_hash);
    } else {
        h.update(&[0u8]);
    }
    meta.hash_into(&mut h);
    h.finalize().into()
}

fn read_cached_module_header(
    cache_path: &Path,
    compiler_id: &[u8; 32],
) -> Option<(CachedModuleHeader, u64)> {
    use std::io::Read;
    let mut file = std::fs::File::open(cache_path).ok()?;
    let mut len_buf = [0u8; 4];
    file.read_exact(&mut len_buf).ok()?;
    let hdr_len = u32::from_le_bytes(len_buf) as usize;
    if hdr_len == 0 || hdr_len > 16 * 1024 * 1024 {
        return None;
    }
    let mut hdr_buf = vec![0u8; hdr_len];
    file.read_exact(&mut hdr_buf).ok()?;
    let hdr: CachedModuleHeader = bincode::deserialize(&hdr_buf).ok()?;
    if hdr.version != CACHED_DELTA_VERSION
        || hdr.build_id != env!("LEAP_BUILD_ID")
        || hdr.compiler_id != *compiler_id
    {
        return None;
    }
    Some((hdr, 4u64 + hdr_len as u64))
}

/// Lazily load and verify the `ModuleWorldDelta` stored after `CachedModuleHeader` in
/// `<o_path>.o.world`. Called only when at least one module in the program actually needs `ExeWorld`.
pub(super) fn load_cached_module_delta(
    cache_path: &Path,
    delta_offset: u64,
    expected_hash: &Hash,
) -> Option<ModuleWorldDelta> {
    use std::io::{Read, Seek, SeekFrom};
    let mut file = std::fs::File::open(cache_path).ok()?;
    file.seek(SeekFrom::Start(delta_offset)).ok()?;
    let mut delta_bytes = Vec::new();
    file.read_to_end(&mut delta_bytes).ok()?;
    let actual_hash: Hash = blake3::hash(&delta_bytes).into();
    if actual_hash != *expected_hash {
        return None;
    }
    bincode::deserialize(&delta_bytes).ok()
}

fn write_cached_module_world(
    cache_path: &Path,
    hdr: &CachedModuleHeader,
    delta_bytes: &[u8],
) -> Option<u64> {
    let hdr_bytes = bincode::serialize(hdr).ok()?;
    let hdr_len = u32::try_from(hdr_bytes.len()).ok()?;
    if let Some(parent) = cache_path.parent() {
        let _ = std::fs::create_dir_all(parent);
    }
    let mut out = Vec::with_capacity(4 + hdr_bytes.len() + delta_bytes.len());
    out.extend_from_slice(&hdr_len.to_le_bytes());
    out.extend_from_slice(&hdr_bytes);
    out.extend_from_slice(delta_bytes);
    crate::cli::write_atomic(cache_path, &out).ok()?;
    Some(4u64 + hdr_bytes.len() as u64)
}

/// Update `artifact_hash` in `<o_path>.o.world` after a `content_hash` hit so subsequent builds
/// match `artifact_hash` directly without re-mapping the `.oleap` or re-reading `Section::Entries`.
fn refresh_cached_header_artifact_hash(
    cache_path: &Path,
    hdr: &mut CachedModuleHeader,
    delta_offset: &mut u64,
    new_artifact_hash: Hash,
) {
    use std::io::{Read, Seek, SeekFrom};
    let Ok(mut file) = std::fs::File::open(cache_path) else {
        return;
    };
    if file.seek(SeekFrom::Start(*delta_offset)).is_err() {
        return;
    }
    let mut delta_bytes = Vec::new();
    if file.read_to_end(&mut delta_bytes).is_err() {
        return;
    }
    let actual_hash: Hash = blake3::hash(&delta_bytes).into();
    if actual_hash != hdr.delta_hash {
        return;
    }
    hdr.artifact_hash = new_artifact_hash;
    if let Some(new_offset) = write_cached_module_world(cache_path, hdr, &delta_bytes) {
        *delta_offset = new_offset;
    }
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
    let mapped = MappedSections::open(&artifact)?;
    let meta = ExeArtifactMeta::read(&artifact, &mapped);
    let ir_decls = mapped.ir_decls();
    let delta = extract_world_delta_from_meta(
        parse_module_name(module_name),
        meta.is_module,
        meta.pkg,
        &meta.exports,
        &meta.externs,
        &ir_decls,
        world,
        allowed_mods,
        is_stock_core,
    );
    Ok((delta, header.direct))
}

pub(super) fn extract_delta_for_world(
    path: &Path,
    hash: &Hash,
    module_name: &str,
    world: &ExeWorld,
    allowed_mods: &ModSet,
) -> Result<ModuleWorldDelta, String> {
    extract_delta_from_artifact(path, hash, module_name, world, Some(allowed_mods), false)
        .map(|(d, _)| d)
}

/// Fast-path probe of a module's cached `<o_path>.o.world` header and direct imports:
/// - When `artifact_hash` matches, returns immediately without opening the `.oleap` or
///   deserializing `ModuleWorldDelta`.
/// - When a cached header exists with a different `artifact_hash` (an edited module), computes
///   `content_hash` from `Header`, `Section::Ir`, and `ExeArtifactMeta` to reuse the cached delta
///   and object on proof/theorem-only edits, refreshing `artifact_hash` in the cached header so
///   later builds hit the fast path without re-reading `.oleap` tables.
/// - When no valid cached header exists (cold build), reads only the `.oleap` header for direct
///   imports and defers `content_hash` to Phase 2 so the `.oleap` is mapped only once.
pub(super) fn probe_module_delta_and_imports(
    artifact_path: &Path,
    hash: &Hash,
    compiler_id: &[u8; 32],
    cache_path: &Path,
) -> Result<ProbedModule, String> {
    let valid_cached = read_cached_module_header(cache_path, compiler_id);
    if let Some((hdr, delta_offset)) = valid_cached.as_ref()
        && hdr.artifact_hash == *hash
    {
        let content_hash = hdr.content_hash;
        let direct = hdr.direct.clone();
        let delta_offset = *delta_offset;
        return Ok(ProbedModule {
            cached: valid_cached.map(|(h, _)| h),
            delta_offset,
            content_hash: Some(content_hash),
            direct,
        });
    }
    let (header, dir) = Artifact::header(artifact_path, hash)?;
    if let Some((mut hdr, mut delta_offset)) = valid_cached {
        let artifact = Artifact::map(artifact_path, hash)?;
        let mapped = MappedSections::open(&artifact)?;
        let meta = ExeArtifactMeta::read(&artifact, &mapped);
        let content_hash = compute_artifact_content_hash(&header, &dir, &meta);
        if hdr.content_hash == content_hash {
            refresh_cached_header_artifact_hash(cache_path, &mut hdr, &mut delta_offset, *hash);
            return Ok(ProbedModule {
                cached: Some(hdr),
                delta_offset,
                content_hash: Some(content_hash),
                direct: header.direct,
            });
        }
        return Ok(ProbedModule {
            cached: None,
            delta_offset: 0,
            content_hash: Some(content_hash),
            direct: header.direct,
        });
    }
    Ok(ProbedModule {
        cached: None,
        delta_offset: 0,
        content_hash: None,
        direct: header.direct,
    })
}

/// Extract a finalized `ModuleWorldDelta` (including `ownership::check`-verified borrow workers)
/// against `world` restricted to `allowed_mods`, compute `content_hash` if not already probed,
/// hash `delta` once, and write `[hdr_len][CachedModuleHeader][delta_bytes]` atomically to
/// `<o_path>.o.world`.
#[allow(clippy::too_many_arguments)]
pub(super) fn finalize_and_cache_module_delta(
    artifact_path: &Path,
    hash: &Hash,
    precomputed_content_hash: Option<Hash>,
    module_name: &str,
    compiler_id: &[u8; 32],
    import_world_hash: Hash,
    world: &ExeWorld,
    allowed_mods: &ModSet,
    cache_path: &Path,
) -> Result<(ModuleWorldDelta, Hash, Hash), String> {
    let (header, dir) = Artifact::header(artifact_path, hash)?;
    let artifact = Artifact::map(artifact_path, hash)?;
    let mapped = MappedSections::open(&artifact)?;
    let meta = ExeArtifactMeta::read(&artifact, &mapped);
    let content_hash = precomputed_content_hash
        .unwrap_or_else(|| compute_artifact_content_hash(&header, &dir, &meta));
    let ir_decls = mapped.ir_decls();
    let delta = extract_world_delta_from_meta(
        parse_module_name(module_name),
        meta.is_module,
        meta.pkg,
        &meta.exports,
        &meta.externs,
        &ir_decls,
        world,
        Some(allowed_mods),
        false,
    );
    let delta_bytes =
        bincode::serialize(&delta).map_err(|e| format!("serializing world delta: {e}"))?;
    let delta_hash: Hash = blake3::hash(&delta_bytes).into();
    let hdr = CachedModuleHeader {
        version: CACHED_DELTA_VERSION,
        build_id: env!("LEAP_BUILD_ID").to_owned(),
        compiler_id: *compiler_id,
        artifact_hash: *hash,
        content_hash,
        import_world_hash,
        delta_hash,
        direct: header.direct,
    };
    let _ = write_cached_module_world(cache_path, &hdr, &delta_bytes);
    Ok((delta, delta_hash, content_hash))
}

pub(super) enum EmitArtifact {
    Ready {
        cgus: Vec<EmittedCgu>,
        c_src: Option<String>,
        ir_refs: Vec<String>,
        ll_hash: Hash,
    },
    Reused(Hash),
    Refused(String),
}

/// Emit LLVM IR codegen units from a checked `.oleap` artifact and return the CGUs, any rendered
/// `@[extern c inline "..."]` C shim source, external IR symbol names (`world.c_name`), and a
/// split-independent canonical IR hash (`ll_hash`). When `prev_ll_hash` matches `ll_hash`, returns
/// `Reused` without compiling any CGUs.
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_module_from_artifact(
    artifact_path: &Path,
    hash: &Hash,
    module_name: &str,
    direct: &[DirectImport],
    uses_lean_pkg: bool,
    allowed_mods: &ModSet,
    runtime_only_core_mask: Option<u8>,
    world: &ExeWorld,
    compiler_id: &[u8; 32],
    abi_sha256: &str,
    flags: &ExeCompileFlags,
    split_cfg: CguSplitConfig,
    prev_ll_hash: Option<Hash>,
) -> Result<EmitArtifact, String> {
    let mut prefix = blake3::Hasher::new();
    prefix.update(compiler_id);
    prefix.update(abi_sha256.as_bytes()).update(b"\0");
    match runtime_only_core_mask {
        None => prefix.update(&[0u8]),
        Some(mask) => prefix.update(&[1u8, mask]),
    };
    flags.hash_into(&mut prefix);
    let prefix_bytes = *prefix.finalize().as_bytes();

    let EmittedExeCgus {
        cgus,
        canonical_ll_hash: ll_hash,
        ir_refs,
        inline_c_shims,
    } = {
        let artifact = Artifact::map(artifact_path, hash)?;
        let mapped = MappedSections::open(&artifact)?;
        let meta = ExeArtifactMeta::read(&artifact, &mapped);
        if meta.has_postponed_compile {
            return Ok(EmitArtifact::Refused(format!(
                "{module_name} has declarations deferred by compiler.postponeCompile"
            )));
        }
        let decls = mapped.ir_decls();

        let mname = parse_module_name(module_name);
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
                Ok((arity, meta.main_returns_uint32))
            })
            .transpose()?;

        let info = ExeModuleInfo {
            module_name: mname,
            pkg,
            is_module: meta.is_module,
            uses_lean_pkg,
            imports,
            decls,
            meta_decls: meta.meta_decls,
            inits: meta.inits,
            exports: meta.exports,
            closed_terms,
            main_info,
            fingerprint: *hash,
        };

        emit_exe_module_cgus(
            &info,
            world,
            Some(allowed_mods),
            runtime_only_core_mask,
            flags.debug,
            split_cfg,
            &prefix_bytes,
        )
    };
    if prev_ll_hash == Some(ll_hash) {
        return Ok(EmitArtifact::Reused(ll_hash));
    }
    let c_src = (!inline_c_shims.is_empty()).then(|| render_inline_c_shims(&inline_c_shims));
    Ok(EmitArtifact::Ready {
        cgus,
        c_src,
        ir_refs,
        ll_hash,
    })
}
