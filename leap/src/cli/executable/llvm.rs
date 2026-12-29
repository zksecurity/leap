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
use lean_native::exe::emit_exe_module_with_refs;
use lean_native::exe_build::compile_ll_str_to_obj;
use lean_native::exe_meta::{
    ExeImport, ExeModuleInfo, ExeName, ExeWorld, FlatBaseWorld, InitEntry, ModuleWorldDelta,
    extract_ir_decls_from_entries, extract_world_delta, has_postponed_compile_entries,
    merge_init_entries, read_decl_positions_from_entries, read_exe_flat_ir_from_entries,
    read_export_attr_from_entries, read_init_order_from_entries, read_init_attr_from_entries,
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

fn read_is_module(artifact: &Artifact) -> bool {
    let Ok(bytes) = artifact.section(Section::Module) else {
        return false;
    };
    let Ok(val) = serde_json::from_slice::<serde_json::Value>(bytes) else {
        return false;
    };
    val["visibility"]["module"].as_bool().unwrap_or(false)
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
        let Some(r) = &self.ir_reg else {
            return Vec::new();
        };
        let stock = extract_ir_decls_from_entries(r.root());
        let Some(entries_reg) = &self.entries_reg else {
            return stock;
        };
        let overlays = read_exe_flat_ir_from_entries(entries_reg.root().field(2));
        if overlays.is_empty() {
            return stock;
        }
        let mut by_caller: FxHashMap<ExeName, Vec<Ref<'_, lean_rt::views::IrDecl>>> =
            FxHashMap::default();
        for (caller, decls) in overlays {
            by_caller.insert(caller, decls);
        }
        // Overlay direct-LLVM flattened-loop replacements before their rewritten callers.
        // Any stock `_closed_*` terms belonging to a rewritten caller remain in the module
        // alongside the caller's newly extracted closed terms (both are lazily initialized via
        // `local_closed_terms` only if referenced).
        let mut out = Vec::with_capacity(stock.len() + by_caller.len() * 2);
        let mut emitted_extras: FxHashSet<ExeName> = FxHashSet::default();
        for d in stock {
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
}

/// Load or build the cached zero-deserialization `FlatBaseWorld` for the toolchain's base set
/// (`Init`, `Std`, `Lean`, `Lake`). Cached globally by `(LEAP_BUILD_ID, base_key)` under
/// `~/.cache/leap/` (~5 MB flat binary, loaded in ~1.5 ms with zero hash-map allocations).
pub(super) fn load_base_world(
    ws_base: &Path,
    base_key: &Hash,
    jobs: usize,
) -> Result<ExeWorld, String> {
    let cache_dir = crate::elab::lean_meta::cache_dir();
    let cache_path = cache_dir.join(format!(
        "exe-world-base-v2-{}-{}.bin",
        env!("LEAP_BUILD_ID"),
        hex(base_key)
    ));
    if let Ok(bytes) = std::fs::read(&cache_path)
        && let Ok(flat) = FlatBaseWorld::from_bytes(bytes, env!("LEAP_BUILD_ID"), base_key)
    {
        return Ok(ExeWorld::with_base(flat));
    }

    let manifest = SetManifest::load(ws_base);
    let artifacts_dir = ws_base.join("artifacts");
    let modules = &manifest.modules;
    let next = std::sync::atomic::AtomicUsize::new(0);
    let workers = jobs.min(modules.len()).max(1);
    let mut per_mod: Vec<Option<Result<(ModuleWorldDelta, Vec<DirectImport>), String>>> =
        (0..modules.len()).map(|_| None).collect();

    std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(workers);
        for _ in 0..workers {
            handles.push(s.spawn(|| {
                let mut local = Vec::new();
                loop {
                    let idx = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if idx >= modules.len() {
                        break;
                    }
                    let (name, hash) = &modules[idx];
                    let path = crate::artifact::path(&artifacts_dir, hash);
                    let res = extract_delta_from_artifact(&path, hash, name);
                    local.push((idx, res));
                }
                local
            }));
        }
        for h in handles {
            for (idx, res) in h.join().expect("base world worker panicked") {
                per_mod[idx] = Some(res);
            }
        }
    });

    let mut entries: Vec<(ModuleWorldDelta, bool)> = Vec::with_capacity(modules.len());
    let mut uses_lean: FxHashMap<ExeName, bool> = FxHashMap::default();
    for item in per_mod.into_iter().flatten() {
        let (delta, direct) = item?;
        let mname = delta.module_name.clone();
        let ul = direct.iter().any(|imp| {
            if imp.meta {
                return false;
            }
            let im = parse_module_name(&imp.module);
            im.is_in_namespace("Lean") || uses_lean.get(&im).copied().unwrap_or(false)
        });
        uses_lean.insert(mname, ul);
        entries.push((delta, ul));
    }

    let flat = FlatBaseWorld::build(env!("LEAP_BUILD_ID"), base_key, &entries)?;
    let _ = crate::cli::write_atomic(&cache_path, flat.as_bytes());
    Ok(ExeWorld::with_base(flat))
}

#[derive(Serialize, Deserialize)]
struct CachedModuleDelta {
    build_id: String,
    artifact_hash: Hash,
    delta_hash: Hash,
    delta: ModuleWorldDelta,
    direct: Vec<DirectImport>,
}

fn extract_delta_from_artifact(
    path: &Path,
    hash: &Hash,
    module_name: &str,
) -> Result<(ModuleWorldDelta, Vec<DirectImport>), String> {
    let (header, _) = Artifact::header(path, hash)?;
    let artifact = Artifact::map(path, hash)?;
    let is_module = read_is_module(&artifact);
    let mapped = MappedSections::open(&artifact)?;
    let tables = mapped.tables();
    let ir_decls = mapped.ir_decls();
    let delta = extract_world_delta(parse_module_name(module_name), is_module, &tables, &ir_decls);
    Ok((delta, header.direct))
}

/// Load a workspace/dependency module's `ModuleWorldDelta`, direct imports, and delta hash from its
/// cached sidecar (`<o_path>.o.world`) when its artifact hash matches, or extract from `.oleap`.
pub(super) fn load_or_extract_module_delta(
    artifact_path: &Path,
    hash: &Hash,
    module_name: &str,
    cache_path: &Path,
) -> Result<(ModuleWorldDelta, Vec<DirectImport>, Hash), String> {
    if let Ok(bytes) = std::fs::read(cache_path)
        && let Ok(cached) = bincode::deserialize::<CachedModuleDelta>(&bytes)
        && cached.build_id == env!("LEAP_BUILD_ID")
        && cached.artifact_hash == *hash
    {
        return Ok((cached.delta, cached.direct, cached.delta_hash));
    }
    let (delta, direct) = extract_delta_from_artifact(artifact_path, hash, module_name)?;
    let delta_bytes = bincode::serialize(&delta).map_err(|e| format!("serializing world delta: {e}"))?;
    let delta_hash: Hash = blake3::hash(&delta_bytes).into();
    if let Some(parent) = cache_path.parent() {
        let _ = std::fs::create_dir_all(parent);
    }
    if let Ok(bytes) = bincode::serialize(&CachedModuleDelta {
        build_id: env!("LEAP_BUILD_ID").to_owned(),
        artifact_hash: *hash,
        delta_hash,
        delta: delta.clone(),
        direct: direct.clone(),
    }) {
        let _ = crate::cli::write_atomic(cache_path, &bytes);
    }
    Ok((delta, direct, delta_hash))
}

pub(super) enum CompileArtifact {
    Compiled(Vec<String>),
    Refused(String),
}

/// Emit LLVM IR from a checked `.oleap` artifact, compile it to relocatable object `o_tmp`, and
/// return the external IR symbol names (`world.c_name`) referenced by the module (or a launcher
/// refusal if a non-`module` file left declarations deferred under `compiler.postponeCompile`).
pub(super) fn compile_module_from_artifact(
    artifact_path: &Path,
    hash: &Hash,
    module_name: &str,
    direct: &[DirectImport],
    uses_lean_pkg: bool,
    world: &ExeWorld,
    o_tmp: &Path,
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

    let (ll, ir_refs) = emit_exe_module_with_refs(&info, world);
    compile_ll_str_to_obj(&ll, o_tmp)?;
    Ok(CompileArtifact::Compiled(ir_refs))
}
