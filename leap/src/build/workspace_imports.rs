//! On-demand loading of already-built workspace modules for `Lean.importModules`.
//!
//! When a module invokes `Lean.importModules` on a workspace module outside its static import closure (whether or not
//! that module was selected by the current build invocation), we resolve its transitive workspace closure from the
//! current build's published modules and `UserCache` (sharing the driver's exact + interface-key lookup), wait via the
//! zygote if an unbuilt selected module of the running build is needed, detect static and cross-lane dynamic cycles,
//! and install any missing modules through the shared artifact validator/installer onto an off-main `Env` revision
//! branch + side record list so the current module's elaboration state, rollbacks, and exported artifact stay
//! untouched.
#![forbid(unsafe_code)]

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use lean_rt::interp::Rt;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::artifact::{Artifact, DirectImport, Hash, Header, Import, Section};
use crate::build::checkpoint::{
    CachedImportEdge, ConstInstallTarget, decode_artifact_consts, import_changed_for_kernel,
    install_const_entries_in, lookup_cached_module_entry, parse_module_parser_entries,
    validate_artifact_for_install,
};
use crate::build::interface::{ImportEdge, ModuleDigests, SelfDigests, TransDigests, compute_import_and_trans};
use crate::build::layout::Layout;
use crate::build::module_data::ModuleData;
use crate::build::plan::{NativeFile, WorkspaceCatalog, resolve_modules_from_catalog};
use crate::build::user_cache::{UserCache, canonical_path, normalize_source};
use crate::core::Core;
use crate::elab::lean_meta::MetaHost;
use crate::elab::lean_meta::lend::Lend as _;
use crate::kernel::worker::{BuildKernel, Limits, NativeModule, Provenance, SectionAt, wire_name};
use crate::meta::OnDemandSync;
use crate::name::Name;

/// Unified error wording for static `importModules` cycles (where a requested module reaches the module currently
/// being built, or names it directly).
pub(crate) fn format_static_cycle_error(target: &str, current: &str) -> String {
    if target == current {
        format!("cannot load `{target}` via `importModules` while building `{current}`")
    } else {
        format!(
            "cannot load `{target}` via `importModules` while building `{current}`: `{target}` depends on `{current}` \
             (cyclic dependency); build `{target}` separately (`leap build {target}`)"
        )
    }
}

fn format_dynamic_cycle_error(target: &str, current: &str) -> String {
    format!(
        "cannot load `{target}` via `importModules` while building `{current}`: `{target}` and `{current}` form an \
         `importModules` cycle"
    )
}

fn format_out_of_date_error(target: &str) -> String {
    format!(
        "`{target}` changed since its last build or has not been built yet; build it first (`leap build {target}`)"
    )
}

fn format_failed_import_error(target: &str) -> String {
    format!("`{target}` failed to build in this run")
}

/// Snapshot of a workspace module already published in the running build's zygote, passed across `fork()`.
#[derive(Clone)]
pub(crate) struct PublishedWorkspaceEntry {
    pub(crate) artifact: Hash,
    pub(crate) store: PathBuf,
    pub(crate) digests: Option<ModuleDigests>,
    pub(crate) from_iface: bool,
    pub(crate) from_user_cache: bool,
}

#[derive(Clone)]
struct ResolvedWorkspaceArtifact {
    artifact: Hash,
    kernel_hash: Hash,
    store: PathBuf,
    digests: ModuleDigests,
    from_iface: bool,
    from_user_cache: bool,
}

struct WorkspaceModule {
    name: String,
    file: PathBuf,
    is_module: bool,
    imports: Vec<(u32, &'static str)>,
    olean: Option<PathBuf>,
    settings: String,
}

#[derive(Clone, Copy)]
enum ImportTarget {
    Existing(u32),
    Pending(usize),
}

struct PendingCatalogModule {
    name: String,
    file: PathBuf,
    imports: Vec<(ImportTarget, &'static str)>,
    is_module: bool,
    olean: Option<PathBuf>,
    settings: String,
    native_key: Option<String>,
}

pub(crate) struct WorkspaceImportResolver {
    cache: UserCache,
    base: Hash,
    set_hashes: Vec<Hash>,
    set_digests: Vec<ModuleDigests>,
    dep_kernel_hashes: Vec<Hash>,
    dep_names: Vec<String>,
    dep_by_name: FxHashMap<String, u32>,
    deps: u32,
    dep_end: u32,
    modules: FxHashMap<u32, WorkspaceModule>,
    by_name: FxHashMap<String, u32>,
    native_keys: HashMap<String, String>,
    native_files: Vec<NativeFile>,
    verified_natives: FxHashSet<(String, String)>,
    leap_only: bool,
    preferred_stand_ins: FxHashMap<String, Hash>,
    workspace: PathBuf,
    canon_ws: PathBuf,
    build_store: PathBuf,
    catalog: Option<WorkspaceCatalog>,
    kept_dir: Option<PathBuf>,
    /// Lane-specific state updated by the zygote immediately before forking each lane.
    published_artifacts: FxHashMap<u32, PublishedWorkspaceEntry>,
    selected: Vec<bool>,
    refused_cycle: FxHashMap<u32, FxHashSet<u32>>,
    refused_failed: FxHashMap<u32, FxHashSet<u32>>,
    wait_file: Option<PathBuf>,
    /// Memoized resolved artifacts for workspace modules in this process.
    resolved: FxHashMap<u32, ResolvedWorkspaceArtifact>,
    /// Maps `(u, original_artifact)` to its repacked artifact hash when repacked on demand in this process.
    repacked_from: FxHashMap<(u32, Hash), Hash>,
}

impl WorkspaceImportResolver {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new(
        cache: UserCache,
        base: Hash,
        set_hashes: Vec<Hash>,
        set_digests: Vec<ModuleDigests>,
        dep_kernel_hashes: Vec<Hash>,
        layout: &Layout,
        selected: &[bool],
        settings: HashMap<String, Arc<serde_json::value::RawValue>>,
        native_keys: HashMap<String, String>,
        native_files: Vec<NativeFile>,
        verified_natives: FxHashSet<(String, String)>,
        leap_only: bool,
        preferred_stand_ins: FxHashMap<String, Hash>,
        workspace: PathBuf,
        build_store: PathBuf,
        catalog: Option<WorkspaceCatalog>,
        kept_dir: Option<PathBuf>,
    ) -> Self {
        let deps = layout.deps as u32;
        let dep_end = layout.dep_end as u32;
        let dep_names: Vec<String> = layout.names[..layout.deps].to_vec();
        let dep_by_name: FxHashMap<String, u32> = dep_names
            .iter()
            .enumerate()
            .map(|(i, n)| (n.clone(), i as u32))
            .collect();
        let mut modules = FxHashMap::default();
        let mut by_name = FxHashMap::default();
        for k in layout.deps..layout.names.len() {
            let u = k as u32;
            let name = layout.names[k].clone();
            let settings_str = settings.get(&name).map(|raw| raw.get().to_owned()).unwrap_or_default();
            by_name.insert(name.clone(), u);
            modules.insert(u, WorkspaceModule {
                name,
                file: layout.files[k].clone(),
                is_module: layout.module[k],
                imports: layout.imports[k].iter().map(|&(j, f)| (j as u32, f)).collect(),
                olean: layout.oleans[k].clone(),
                settings: settings_str,
            });
        }
        let canon_ws = canonical_path(&workspace);
        Self {
            cache,
            base,
            set_hashes,
            set_digests,
            dep_kernel_hashes,
            dep_names,
            dep_by_name,
            deps,
            dep_end,
            modules,
            by_name,
            native_keys,
            native_files,
            verified_natives,
            leap_only,
            preferred_stand_ins,
            workspace,
            canon_ws,
            build_store,
            catalog,
            kept_dir,
            published_artifacts: FxHashMap::default(),
            selected: selected.to_vec(),
            refused_cycle: FxHashMap::default(),
            refused_failed: FxHashMap::default(),
            wait_file: None,
            resolved: FxHashMap::default(),
            repacked_from: FxHashMap::default(),
        }
    }

    /// Update per-lane scheduling and published-artifact state right before `fork()` (or in-process single run).
    pub(crate) fn set_lane_state(
        &mut self,
        published_artifacts: FxHashMap<u32, PublishedWorkspaceEntry>,
        selected: Vec<bool>,
        refused_cycle: FxHashMap<u32, FxHashSet<u32>>,
        refused_failed: FxHashMap<u32, FxHashSet<u32>>,
        wait_file: Option<PathBuf>,
    ) {
        self.published_artifacts = published_artifacts;
        self.selected = selected;
        self.refused_cycle = refused_cycle;
        self.refused_failed = refused_failed;
        self.wait_file = wait_file;
    }

    fn is_refused_cycle(&self, current: Option<u32>, target: u32) -> bool {
        current.is_some_and(|c| self.refused_cycle.get(&c).is_some_and(|s| s.contains(&target)))
    }

    fn is_refused_failed(&self, current: Option<u32>, target: u32) -> bool {
        current.is_some_and(|c| self.refused_failed.get(&c).is_some_and(|s| s.contains(&target)))
    }

    fn module_name(&self, u: u32) -> &str {
        if u < self.deps {
            self.dep_names.get(u as usize).map_or("<dep>", String::as_str)
        } else {
            self.modules.get(&u).map_or("<workspace>", |m| m.name.as_str())
        }
    }

    fn lookup_artifact(
        &self,
        name: &str,
        file: &Path,
        is_module: bool,
        is_dep_package: bool,
        settings_str: &str,
        native_key: Option<&str>,
        olean: Option<&PathBuf>,
        imports: &[CachedImportEdge<'_>],
    ) -> Option<ResolvedWorkspaceArtifact> {
        let source = std::fs::read(file).ok()?;
        let module_key = UserCache::module_key_with_natives(&self.base, name, &source, settings_str, native_key);
        let norm_src = normalize_source(file);
        let real_src = canonical_path(file);
        let reject_stand_in = native_key.is_some_and(|nk| nk.starts_with("u:")) && olean.is_none();
        let pref = (!reject_stand_in).then(|| self.preferred_stand_ins.get(name)).flatten();
        let hit = lookup_cached_module_entry(
            &self.cache,
            &module_key,
            is_module,
            is_dep_package,
            &norm_src,
            &real_src,
            &self.canon_ws,
            self.leap_only,
            reject_stand_in,
            pref,
            imports,
        )?;
        let art_path = crate::artifact::path(self.cache.store(), &hit.entry.artifact);
        let (header, dir) = Artifact::header(&art_path, &hit.entry.artifact).ok()?;
        if header.module != *name {
            return None;
        }
        let (_, _, kernel_hash) = dir.place(Section::Kernel).ok()?;
        Some(ResolvedWorkspaceArtifact {
            artifact: hit.entry.artifact,
            kernel_hash,
            store: self.cache.store().to_path_buf(),
            digests: hit.digests,
            from_iface: hit.from_iface,
            from_user_cache: true,
        })
    }

    fn resolve_published(
        &self,
        u: u32,
        name: &str,
        is_module: bool,
        pub_entry: &PublishedWorkspaceEntry,
        dep_digests: &[(&str, &str, Option<ModuleDigests>)],
    ) -> Option<ResolvedWorkspaceArtifact> {
        let art_path = crate::artifact::path(&pub_entry.store, &pub_entry.artifact);
        let (header, dir) = Artifact::header(&art_path, &pub_entry.artifact).ok()?;
        if header.module != *name {
            return None;
        }
        let (_, _, kernel_hash) = dir.place(Section::Kernel).ok()?;
        let digests = if let Some(d) = pub_entry.digests {
            d
        } else {
            let art = Artifact::open(&pub_entry.store, &pub_entry.artifact).ok()?;
            let data: ModuleData = crate::json::from_slice_deep(art.section(Section::Module).ok()?).ok()?;
            let self_d = if u < self.dep_end {
                SelfDigests::opaque(pub_entry.artifact)
            } else {
                data.self_digests.unwrap_or_else(|| SelfDigests::opaque(pub_entry.artifact))
            };
            let trans_d = dep_digests
                .iter()
                .map(|&(m, flags, md)| {
                    Some((
                        ImportEdge {
                            module: m,
                            public: flags.contains('p'),
                            all: flags.contains('a'),
                            meta: flags.contains('m'),
                        },
                        md?,
                    ))
                })
                .collect::<Option<Vec<_>>>()
                .map(|edges| compute_import_and_trans(is_module, edges).1)
                .unwrap_or(TransDigests {
                    pub_hash: [0; 32],
                    meta_hash: [0; 32],
                    all_hash: [0; 32],
                    legacy_hash: [0; 32],
                });
            ModuleDigests { self_d, trans_d }
        };
        Some(ResolvedWorkspaceArtifact {
            artifact: pub_entry.artifact,
            kernel_hash,
            store: pub_entry.store.clone(),
            digests,
            from_iface: pub_entry.from_iface,
            from_user_cache: pub_entry.from_user_cache,
        })
    }

    fn resolve_module(
        &mut self,
        u: u32,
        installed_workspace: &FxHashMap<u32, Hash>,
        visiting: &mut FxHashSet<u32>,
    ) -> Result<ResolvedWorkspaceArtifact, u32> {
        if let Some(res) = self.resolved.get(&u) {
            return Ok(res.clone());
        }
        if u < self.deps || !visiting.insert(u) {
            return Err(u);
        }
        let Some(info_clone) = self.modules.get(&u).map(|m| (m.name.clone(), m.file.clone(), m.is_module, m.imports.clone(), m.olean.clone(), m.settings.clone())) else {
            visiting.remove(&u);
            return Err(u);
        };
        let (name, file, is_module, direct, olean, settings) = info_clone;

        let mut dep_resolved: Vec<(String, &'static str, Option<Hash>, Option<ModuleDigests>, bool)> =
            Vec::with_capacity(direct.len());
        for (j, flags) in direct {
            if j < self.deps {
                let Some(&h) = self.set_hashes.get(j as usize) else {
                    visiting.remove(&u);
                    return Err(u);
                };
                let d = self.set_digests.get(j as usize).copied();
                dep_resolved.push((self.module_name(j).to_owned(), flags, Some(h), d, false));
            } else {
                match self.resolve_module(j, installed_workspace, visiting) {
                    Ok(dep) => {
                        dep_resolved.push((
                            self.module_name(j).to_owned(),
                            flags,
                            Some(dep.artifact),
                            Some(dep.digests),
                            dep.from_iface,
                        ));
                    }
                    Err(missing) => {
                        visiting.remove(&u);
                        return Err(missing);
                    }
                }
            }
        }
        visiting.remove(&u);

        if let Some(&existing_hash) = installed_workspace.get(&u) {
            let dep_digs: Vec<(&str, &str, Option<ModuleDigests>)> = dep_resolved
                .iter()
                .map(|(m, f, _, d, _)| (m.as_str(), *f, *d))
                .collect();
            for (store, from_uc) in [(self.build_store.as_path(), false), (self.cache.store(), true)] {
                let entry = PublishedWorkspaceEntry {
                    artifact: existing_hash,
                    store: store.to_path_buf(),
                    digests: None,
                    from_iface: false,
                    from_user_cache: from_uc,
                };
                if let Some(res) = self.resolve_published(u, &name, is_module, &entry, &dep_digs) {
                    self.resolved.insert(u, res.clone());
                    return Ok(res);
                }
            }
        }

        if let Some(pub_entry) = self.published_artifacts.get(&u) {
            let dep_digs: Vec<(&str, &str, Option<ModuleDigests>)> = dep_resolved
                .iter()
                .map(|(m, f, _, d, _)| (m.as_str(), *f, *d))
                .collect();
            if let Some(res) = self.resolve_published(u, &name, is_module, pub_entry, &dep_digs) {
                self.resolved.insert(u, res.clone());
                return Ok(res);
            }
        }

        let edges: Vec<CachedImportEdge<'_>> = dep_resolved
            .iter()
            .map(|(m, f, h, d, iface)| CachedImportEdge {
                module: m.as_str(),
                flags: f,
                artifact: *h,
                digests: *d,
                from_iface: *iface,
            })
            .collect();
        let native_key = self.native_keys.get(&name).map(String::as_str);
        let Some(res) = self.lookup_artifact(
            &name,
            &file,
            is_module,
            u < self.dep_end,
            &settings,
            native_key,
            olean.as_ref(),
            &edges,
        ) else {
            return Err(u);
        };
        self.resolved.insert(u, res.clone());
        Ok(res)
    }

    fn kernel_hash_of(&self, meta: &crate::meta::Meta, u: u32) -> Option<Hash> {
        if u < self.deps {
            return self.dep_kernel_hashes.get(u as usize).copied();
        }
        if let Some((_, at, _)) = meta.root_kernels.sources.imported.iter().rev().find(|(m, _, _)| m.index == u) {
            return Some(at.hash);
        }
        if let Some(res) = self.resolved.get(&u) {
            return Some(res.kernel_hash);
        }
        if let Some((_, secs)) = &meta.root_kernels.sources.image {
            let mapped = meta.root_kernels.sources.image_index(u);
            if let Some(&(_, h)) = secs.iter().find(|&&(k, _)| k == mapped) {
                return Some(h);
            }
        }
        None
    }

    fn artifact_hash_of(&self, meta: &crate::meta::Meta, u: u32) -> Option<Hash> {
        if u < self.deps {
            return self.set_hashes.get(u as usize).copied();
        }
        if let Some(&h) = meta.installed_workspace.get(&u) {
            return Some(h);
        }
        self.resolved.get(&u).map(|r| r.artifact)
    }

    /// Resolve and load any built workspace modules in the transitive closure of `imports` that are not statically
    /// imported by the current module. Leaves all state untouched on refusal or deferral.
    pub(crate) fn ensure_loaded<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        imports: &[(Name, bool, bool, bool)],
    ) -> Result<(), String> {
        let (
            mut missing_ws,
            unknown_roots,
            current_idx,
            current_name,
            current_loaded,
            installed_snapshot,
            on_demand_snapshot,
            workspace_start,
            any_unimported_ws,
        ) = {
            let meta = rt.elab().m.engine();
            let Some(workspace_start) = meta.root_kernels.sources.workspace_start else {
                return Ok(());
            };
            let Some(modules) = meta.installed_modules() else {
                return Ok(());
            };
            let current = modules.current;
            let current_name = current.map(|c| meta.st.names.display(modules.name(c)));
            let current_loaded = current.map(|c| modules.loaded(c));
            let mut known_roots = Vec::with_capacity(imports.len());
            let mut unknown_roots = Vec::new();
            for &(m, ..) in imports {
                if let Some(idx) = modules.index(m) {
                    if let Some(cur) = current && modules.loaded(idx).contains(cur) {
                        let target = meta.st.names.display(m);
                        let cur_name = current_name.as_deref().unwrap_or("<current>");
                        return Err(format_static_cycle_error(&target, cur_name));
                    }
                    known_roots.push(idx);
                } else {
                    unknown_roots.push(meta.st.names.display(m));
                }
            }
            let mut missing = Vec::new();
            let mut any_unimported = false;
            for i in known_roots {
                for j in modules.loaded(i).iter() {
                    if j >= workspace_start && !current_loaded.as_ref().is_some_and(|cl| cl.contains(j)) {
                        any_unimported = true;
                        if !meta.on_demand_loaded.contains(&j) {
                            missing.push(j);
                        }
                    }
                }
            }
            (
                missing,
                unknown_roots,
                current,
                current_name,
                current_loaded,
                meta.installed_workspace.clone(),
                meta.on_demand_loaded.clone(),
                workspace_start,
                any_unimported,
            )
        };

        if any_unimported_ws {
            rt.elab().m.engine().on_demand_used = true;
        }

        // Discover any workspace modules not selected by this build invocation via the CLI-validated `WorkspaceCatalog`.
        let mut pending_mods: Vec<PendingCatalogModule> = Vec::new();
        if !unknown_roots.is_empty()
            && let (Some(cat), Some(kept)) = (self.catalog.as_ref(), self.kept_dir.as_ref())
            && let Ok(plan) = resolve_modules_from_catalog(cat, &unknown_roots, kept, &self.workspace)
        {
            let catalog_settings = plan.settings();
            let catalog_native_keys = plan.native_fingerprints(&self.native_files, &self.verified_natives);
            let cur_name = current_name.as_deref().unwrap_or("<current>");
            let mut pending_by_name: FxHashMap<String, usize> = FxHashMap::default();
            let mut valid = true;
            for m in &plan.modules {
                if self.dep_by_name.contains_key(&m.name) {
                    continue;
                }
                if current_name.as_deref() == Some(m.name.as_str()) {
                    let root_target = unknown_roots.first().map_or(m.name.as_str(), String::as_str);
                    return Err(format_static_cycle_error(root_target, cur_name));
                }
                if let Some(&u) = self.by_name.get(&m.name) {
                    if current_idx == Some(u) {
                        let root_target = unknown_roots.first().map_or(m.name.as_str(), String::as_str);
                        return Err(format_static_cycle_error(root_target, cur_name));
                    }
                    if let Some(cur) = current_idx
                        && rt.elab().m.engine().installed_modules().is_some_and(|ms| ms.loaded(u).contains(cur))
                    {
                        let root_target = unknown_roots.first().map_or(m.name.as_str(), String::as_str);
                        return Err(format_static_cycle_error(root_target, cur_name));
                    }
                    if u >= workspace_start
                        && !current_loaded.as_ref().is_some_and(|cl| cl.contains(u))
                        && !on_demand_snapshot.contains(&u)
                    {
                        missing_ws.push(u);
                    }
                    continue;
                }
                let mut mod_imports = Vec::with_capacity(m.imports.len());
                for imp in &m.imports {
                    if let Some(&dep_u) = self.dep_by_name.get(&imp.module) {
                        mod_imports.push((ImportTarget::Existing(dep_u), imp.flags()));
                    } else if let Some(&ws_u) = self.by_name.get(&imp.module) {
                        if current_idx == Some(ws_u)
                            || current_idx.is_some_and(|cur| {
                                rt.elab().m.engine().installed_modules().is_some_and(|ms| ms.loaded(ws_u).contains(cur))
                            })
                        {
                            let root_target = unknown_roots.first().map_or(m.name.as_str(), String::as_str);
                            return Err(format_static_cycle_error(root_target, cur_name));
                        }
                        if ws_u >= workspace_start
                            && !current_loaded.as_ref().is_some_and(|cl| cl.contains(ws_u))
                            && !on_demand_snapshot.contains(&ws_u)
                        {
                            missing_ws.push(ws_u);
                        }
                        mod_imports.push((ImportTarget::Existing(ws_u), imp.flags()));
                    } else if let Some(&p) = pending_by_name.get(&imp.module) {
                        mod_imports.push((ImportTarget::Pending(p), imp.flags()));
                    } else {
                        valid = false;
                        break;
                    }
                }
                if !valid {
                    break;
                }
                let p_idx = pending_mods.len();
                pending_by_name.insert(m.name.clone(), p_idx);
                pending_mods.push(PendingCatalogModule {
                    name: m.name.clone(),
                    file: m.file.clone(),
                    imports: mod_imports,
                    is_module: m.module,
                    olean: m.olean.clone(),
                    settings: catalog_settings.get(&m.name).map(|raw| raw.get().to_owned()).unwrap_or_default(),
                    native_key: catalog_native_keys.get(&m.name).cloned(),
                });
            }
            if !valid {
                pending_mods.clear();
            }
        }

        if !pending_mods.is_empty() {
            rt.elab().m.engine().on_demand_used = true;
        }
        if missing_ws.is_empty() && pending_mods.is_empty() {
            return Ok(());
        }
        missing_ws.sort_unstable();
        missing_ws.dedup();

        // Phase 1: check dynamic cycle/failure refusals and resolve every missing workspace module before mutating
        // runtime state. If any missing module is selected in the running build and not yet published, defer this
        // lane to the zygote so it runs again once that module finishes (with cross-lane cycle detection).
        let cur_name = current_name.as_deref().unwrap_or("<current>");
        for &u in &missing_ws {
            if self.is_refused_cycle(current_idx, u) {
                return Err(format_dynamic_cycle_error(self.module_name(u), cur_name));
            }
            if self.is_refused_failed(current_idx, u) {
                return Err(format_failed_import_error(self.module_name(u)));
            }
        }

        let mut plan: Vec<(u32, ResolvedWorkspaceArtifact)> = Vec::with_capacity(missing_ws.len() + pending_mods.len());
        let mut wait_targets: Vec<usize> = Vec::new();
        let mut out_of_date: Option<String> = None;
        let mut visiting = FxHashSet::default();
        for u in missing_ws {
            match self.resolve_module(u, &installed_snapshot, &mut visiting) {
                Ok(res) => plan.push((u, res)),
                Err(missing_u) => {
                    if self.is_refused_cycle(current_idx, missing_u) {
                        return Err(format_dynamic_cycle_error(self.module_name(missing_u), cur_name));
                    }
                    if self.is_refused_failed(current_idx, missing_u) {
                        return Err(format_failed_import_error(self.module_name(missing_u)));
                    }
                    if self.selected.get(missing_u as usize).copied().unwrap_or(false) {
                        wait_targets.push(missing_u as usize);
                    } else if out_of_date.is_none() {
                        out_of_date = Some(self.module_name(missing_u).to_owned());
                    }
                }
            }
        }

        if let Some(name) = out_of_date {
            return Err(format_out_of_date_error(&name));
        }
        if !wait_targets.is_empty() {
            wait_targets.sort_unstable();
            wait_targets.dedup();
            if let Some(wait_file) = &self.wait_file {
                let bytes = serde_json::to_vec(&wait_targets).expect("serialize wait targets");
                std::fs::write(wait_file, &bytes)
                    .map_err(|e| format!("write {}: {e}", wait_file.display()))?;
                crate::build::recovery::end_lane(crate::build::recovery::WAIT_FOR_IMPORT);
            }
            return Err(format_out_of_date_error(self.module_name(wait_targets[0] as u32)));
        }

        let mut pending_resolved: Vec<ResolvedWorkspaceArtifact> = Vec::with_capacity(pending_mods.len());
        for pm in &pending_mods {
            let mut dep_info: Vec<(String, &'static str, Option<Hash>, Option<ModuleDigests>, bool)> =
                Vec::with_capacity(pm.imports.len());
            for &(target, flags) in &pm.imports {
                match target {
                    ImportTarget::Existing(j) if j < self.deps => {
                        let Some(&h) = self.set_hashes.get(j as usize) else {
                            return Err(format_out_of_date_error(&pm.name));
                        };
                        let d = self.set_digests.get(j as usize).copied();
                        dep_info.push((self.module_name(j).to_owned(), flags, Some(h), d, false));
                    }
                    ImportTarget::Existing(j) => {
                        let dep = match self.resolve_module(j, &installed_snapshot, &mut visiting) {
                            Ok(r) => r,
                            Err(missing_u) => {
                                if self.is_refused_cycle(current_idx, missing_u) {
                                    return Err(format_dynamic_cycle_error(self.module_name(missing_u), cur_name));
                                }
                                if self.is_refused_failed(current_idx, missing_u) {
                                    return Err(format_failed_import_error(self.module_name(missing_u)));
                                }
                                if self.selected.get(missing_u as usize).copied().unwrap_or(false)
                                    && let Some(wait_file) = &self.wait_file
                                {
                                    let bytes = serde_json::to_vec(&[missing_u as usize]).expect("serialize wait targets");
                                    std::fs::write(wait_file, &bytes)
                                        .map_err(|e| format!("write {}: {e}", wait_file.display()))?;
                                    crate::build::recovery::end_lane(crate::build::recovery::WAIT_FOR_IMPORT);
                                }
                                return Err(format_out_of_date_error(self.module_name(missing_u)));
                            }
                        };
                        dep_info.push((
                            self.module_name(j).to_owned(),
                            flags,
                            Some(dep.artifact),
                            Some(dep.digests),
                            dep.from_iface,
                        ));
                    }
                    ImportTarget::Pending(q) => {
                        let dep = &pending_resolved[q];
                        dep_info.push((
                            pending_mods[q].name.clone(),
                            flags,
                            Some(dep.artifact),
                            Some(dep.digests),
                            dep.from_iface,
                        ));
                    }
                }
            }
            let edges: Vec<CachedImportEdge<'_>> = dep_info
                .iter()
                .map(|(m, f, h, d, iface)| CachedImportEdge {
                    module: m.as_str(),
                    flags: f,
                    artifact: *h,
                    digests: *d,
                    from_iface: *iface,
                })
                .collect();
            let Some(res) = self.lookup_artifact(
                &pm.name,
                &pm.file,
                pm.is_module,
                false,
                &pm.settings,
                pm.native_key.as_deref(),
                pm.olean.as_ref(),
                &edges,
            ) else {
                return Err(format_out_of_date_error(&pm.name));
            };
            pending_resolved.push(res);
        }

        // Register catalog-discovered workspace modules into `installed_slot()` only after all lookups succeeded.
        if !pending_mods.is_empty() {
            let mut assigned: Vec<u32> = Vec::with_capacity(pending_mods.len());
            let meta = rt.elab().m.engine();
            for (pm, res) in pending_mods.into_iter().zip(pending_resolved) {
                let resolved_imports: Vec<(u32, &'static str)> = pm.imports
                    .into_iter()
                    .map(|(target, flags)| {
                        let idx = match target {
                            ImportTarget::Existing(j) => j,
                            ImportTarget::Pending(q) => assigned[q],
                        };
                        (idx, flags)
                    })
                    .collect();
                let name = crate::meta::discr::parse_name(&mut meta.st.names, &pm.name);
                let mod_imports: Vec<(u32, bool, bool, bool)> = resolved_imports
                    .iter()
                    .map(|&(j, f)| (j, f.contains('p'), f.contains('a'), f.contains('m')))
                    .collect();
                let u = meta
                    .installed_slot()
                    .as_mut()
                    .expect("installed modules")
                    .add_module(name, &mod_imports, pm.is_module);
                assigned.push(u);
                if let Some(nk) = pm.native_key {
                    self.native_keys.insert(pm.name.clone(), nk);
                }
                self.by_name.insert(pm.name.clone(), u);
                self.modules.insert(u, WorkspaceModule {
                    name: pm.name,
                    file: pm.file,
                    is_module: pm.is_module,
                    imports: resolved_imports,
                    olean: pm.olean,
                    settings: pm.settings,
                });
                self.resolved.insert(u, res.clone());
                plan.push((u, res));
            }
        }

        // Phase 2: validate, prepare, optionally repack, and install each module in topological order.
        for (u, res) in plan {
            let mod_name = self.modules[&u].name.clone();
            let mod_imports = self.modules[&u].imports.clone();
            let is_module = self.modules[&u].is_module;

            if let Some(&existing) = rt.elab().m.engine().installed_workspace.get(&u) {
                let matches = existing == res.artifact
                    || self.repacked_from.get(&(u, res.artifact)) == Some(&existing);
                if matches {
                    let meta = rt.elab().m.engine();
                    meta.on_demand_loaded.insert(u);
                    meta.on_demand_used = true;
                    continue;
                }
                return Err(format!("{mod_name}: already loaded in this process with a different artifact"));
            }

            // All fallible I/O, validation, and decoding happen before mutating `meta.env` or `meta.modules`.
            let raw_artifact = Artifact::open(&res.store, &res.artifact)?;
            let artifact = if raw_artifact.is_partial() {
                super::partial::whole_artifact(raw_artifact).map_err(|e| format!("{e}"))?
            } else {
                raw_artifact
            };
            if artifact.header.module != mod_name {
                return Err(format!(
                    "{mod_name}: artifact header module mismatch (`{}`)",
                    artifact.header.module
                ));
            }
            let output: ModuleData = crate::json::from_slice_deep(
                artifact.section(Section::Module).map_err(|e| format!("{mod_name}: {e}"))?,
            )
            .map_err(|e| format!("{mod_name}: parse module data: {e}"))?;
            let records_bytes = artifact
                .section(Section::Records)
                .map_err(|e| format!("{mod_name}: {e}"))?
                .to_vec();
            let (kernel_off, kernel_len, actual_kernel_hash) = artifact
                .place(Section::Kernel)
                .map_err(|e| format!("{mod_name}: {e}"))?;
            if actual_kernel_hash != res.kernel_hash {
                return Err(format!("{mod_name}: kernel section hash mismatch"));
            }
            let is_stand_in = artifact.header.origin == crate::artifact::Origin::StandIn;
            {
                let meta = rt.elab().m.engine();
                validate_artifact_for_install(meta, &mod_name, &artifact, &output, true, false)?;
            }

            // Check whether the artifact's manifest matches the currently resolved direct imports; an interface-key hit
            // whose import's kernel inputs changed needs a kernel repack before being imported into an import root.
            let was_manifest = artifact.manifest().map_err(|e| format!("{mod_name}: {e}"))?;
            let mut needs_repack = false;
            {
                let meta = rt.elab().m.engine();
                let mut current_by_name: FxHashMap<String, Hash> = FxHashMap::default();
                for &(j, _) in &mod_imports {
                    if let Some(h) = self.artifact_hash_of(meta, j) {
                        current_by_name.insert(self.module_name(j).to_owned(), h);
                    }
                }
                let stores = [self.build_store.as_path(), self.cache.store()];
                for imp in &was_manifest {
                    if let Some(&cur_h) = current_by_name.get(&imp.module)
                        && cur_h != imp.hash
                    {
                        if !res.from_iface {
                            return Err(format!(
                                "{mod_name}: cached artifact manifest does not match current import `{}`",
                                imp.module
                            ));
                        }
                        if import_changed_for_kernel(&stores, &imp.hash, &cur_h).is_some() {
                            needs_repack = true;
                            break;
                        }
                    }
                }
            }

            // Decode constants, records, parser entries, and direct kernel hashes before mutating state.
            let (decoded, decoded_records, parser_module, has_parser_entries, direct_imports, partial_axioms) = {
                let meta = rt.elab().m.engine();
                let decoded = decode_artifact_consts(&mut meta.st, &mod_name, &artifact, &output)?;
                let mut decoded_records = Vec::new();
                crate::record_bin::decode_each(&mut meta.st.names, |n| n, &records_bytes, |_, r| {
                    decoded_records.push(r);
                })
                .map_err(|e| format!("{mod_name}: decode records: {e}"))?;
                let (parser_module, has_parser_entries) =
                    parse_module_parser_entries(&mut meta.st.names, output.imports.clone(), &output.parser)
                        .map_err(|e| format!("{mod_name}: {e}"))?;
                let direct_imports: Vec<(u32, Hash)> = mod_imports
                    .iter()
                    .map(|&(j, _)| {
                        let kh = self.kernel_hash_of(meta, j).ok_or_else(|| {
                            format!("{mod_name}: missing kernel hash for import {}", self.module_name(j))
                        })?;
                        Ok((j, kh))
                    })
                    .collect::<Result<_, String>>()?;
                let partial_axioms: Vec<(u32, crate::kernel::worker::WireName)> = output
                    .partial_axioms
                    .iter()
                    .map(|j| {
                        let n = crate::info::name(&mut meta.st.names, j);
                        (u, wire_name(&meta.st.names, n))
                    })
                    .collect();
                (decoded, decoded_records, parser_module, has_parser_entries, direct_imports, partial_axioms)
            };

            // Install constants on the off-main `env` branch via the shared constant installer.
            let prev_od_indices_len = rt.elab().m.engine().on_demand_const_indices.len();
            let prev_od_rev = rt.elab().m.engine().on_demand_env_revision;
            let (final_artifact, final_kernel_off, final_kernel_len, final_kernel_hash, final_from_user_cache, first_env) = {
                let meta = rt.elab().m.engine();
                let target_rev = meta
                    .on_demand_env_revision
                    .unwrap_or_else(|| meta.import_revision.map_or(meta.env.revision(), |(r, _)| r));
                let walk = meta.env.enter(target_rev);
                let first_env = meta.env.len();
                let mapped = crate::env::MappedModule::deferred(
                    artifact.path.clone(),
                    decoded.const_off,
                    decoded.const_len,
                    artifact.hash,
                );
                let mapped_mod = meta.env.add_mapped_module(mapped);
                let (u_loaded, u_visible) = {
                    let modules = meta.installed_modules().expect("installed modules");
                    (modules.loaded(u), modules.visible(u))
                };
                if let Err(err) = install_const_entries_in(
                    meta,
                    &mod_name,
                    ConstInstallTarget::OnDemand { index: u, loaded: &u_loaded, visible: &u_visible },
                    mapped_mod,
                    &decoded,
                    is_stand_in,
                    needs_repack,
                ) {
                    meta.env.leave(&walk);
                    meta.on_demand_const_indices.truncate(prev_od_indices_len);
                    meta.on_demand_env_revision = prev_od_rev;
                    if let Some(ms) = meta.installed_slot().as_mut() {
                        ms.rollback_module_consts(u, first_env);
                    }
                    return Err(err);
                }

                let repacked = if needs_repack {
                    let (mut added, unsafe_defs): (Vec<_>, Vec<_>) =
                        meta.env.since(&meta.st, first_env).partition(|c| !c.unsafe_);
                    added.extend(unsafe_defs);
                    let (expose_all, expose_private_of) =
                        meta.installed_modules().expect("installed modules").body_visibility(u);
                    let direct_ids: Vec<u32> = direct_imports.iter().map(|&(j, _)| j).collect();
                    let modules_ref = meta.installed_modules().expect("installed modules");
                    let sources = &meta.root_kernels.sources;
                    let closure: Vec<(NativeModule, SectionAt, bool)> = sources
                        .closure(&direct_ids)
                        .into_iter()
                        .map(|(m, at, from_uc)| {
                            let pa = crate::build::artifacts::module_partial_axioms(
                                &sources.partial_axioms,
                                modules_ref,
                                m.index,
                            );
                            (NativeModule { partial_axioms: pa, ..m.clone() }, at.clone(), *from_uc)
                        })
                        .collect();
                    let mod_pa = crate::build::artifacts::module_partial_axioms(
                        &sources.partial_axioms,
                        modules_ref,
                        u,
                    );
                    let native_for_repack = NativeModule {
                        index: u,
                        name: mod_name.clone(),
                        imports: direct_imports.clone(),
                        partial_axioms: mod_pa,
                        expose_all,
                        expose_private_of,
                        unexposed_defs: decoded.unexposed.clone().into(),
                    };
                    let mapped_native = sources.image_module(native_for_repack);
                    let provenance = if is_stand_in { Provenance::StandIn } else { Provenance::Source };
                    let repack_res = (|| -> Result<(Hash, Vec<u8>), String> {
                        let mut k = BuildKernel::open_for_repack(
                            sources,
                            &closure,
                            (mapped_native.index, &mapped_native.name),
                        )?;
                        k.begin_module(mapped_native).map_err(|e| format!("{e:?}"))?;
                        k.check_stand_in(&meta.st, &meta.env, &added, &Limits::NONE)
                            .map_err(|e| e.message)?;
                        k.commit_module(provenance).map_err(|e| format!("{e:?}"))
                    })();
                    let (new_k_hash, new_k_bytes) = match repack_res {
                        Ok(pair) => pair,
                        Err(e) => {
                            meta.env.leave(&walk);
                            meta.on_demand_const_indices.truncate(prev_od_indices_len);
                            meta.on_demand_env_revision = prev_od_rev;
                            if let Some(ms) = meta.installed_slot().as_mut() {
                                ms.rollback_module_consts(u, first_env);
                            }
                            return Err(format!("{mod_name}: kernel repack failed: {e}"));
                        }
                    };
                    let write_res = (|| -> Result<(Artifact, usize, usize, Hash), String> {
                        let manifest = self.update_manifest(meta, &was_manifest);
                        let manifest_refs: Vec<crate::artifact::ImportRef<'_>> = manifest
                            .iter()
                            .map(|imp| crate::artifact::ImportRef {
                                module: imp.module.as_str(),
                                hash: imp.hash,
                                stand_in: imp.stand_in,
                            })
                            .collect();
                        let direct_hdr: Vec<DirectImport> = mod_imports
                            .iter()
                            .map(|&(j, f)| DirectImport {
                                module: self.module_name(j).to_owned(),
                                public: f.contains('p'),
                                all: f.contains('a'),
                                meta: f.contains('m'),
                            })
                            .collect();
                        let header = Header {
                            module: mod_name.clone(),
                            origin: artifact.header.origin,
                            base: self.base,
                            direct: direct_hdr,
                        };
                        let mut sections: Vec<(Section, &[u8])> = vec![
                            (Section::Constants, artifact.section(Section::Constants).map_err(|e| format!("{mod_name}: {e}"))?),
                            (Section::Records, &records_bytes),
                            (Section::Module, artifact.section(Section::Module).map_err(|e| format!("{mod_name}: {e}"))?),
                            (Section::Kernel, &new_k_bytes),
                        ];
                        for sec_kind in [Section::Entries, Section::ColdEntries, Section::Ir] {
                            if let Ok(bytes) = artifact.section(sec_kind) {
                                sections.push((sec_kind, bytes));
                            }
                        }
                        let new_hash = crate::artifact::store_refs(&self.build_store, &header, &manifest_refs, &sections)
                            .map_err(|e| format!("{mod_name}: store repacked artifact: {e}"))?;
                        let new_art = Artifact::open(&self.build_store, &new_hash)
                            .map_err(|e| format!("{mod_name}: open repacked artifact: {e}"))?;
                        let (new_const_off, new_const_len, _) = new_art.place(Section::Constants).map_err(|e| format!("{mod_name}: {e}"))?;
                        let (nk_off, nk_len, nk_hash) = new_art.place(Section::Kernel).map_err(|e| format!("{mod_name}: {e}"))?;
                        if nk_hash != new_k_hash {
                            return Err(format!("{mod_name}: repacked kernel hash mismatch"));
                        }
                        let new_mapped = crate::env::MappedModule::deferred(
                            new_art.path.clone(),
                            new_const_off,
                            new_const_len,
                            new_art.hash,
                        );
                        let new_mapped_mod = meta.env.add_mapped_module(new_mapped);
                        for &(wf_idx, name) in &decoded.wf_names {
                            meta.env.push_lazy_wf(name, new_mapped_mod, wf_idx, u);
                        }
                        for &(struct_idx, name) in &decoded.structural_names {
                            meta.env.push_lazy_structural(name, new_mapped_mod, struct_idx, u);
                        }
                        self.repacked_from.insert((u, res.artifact), new_hash);
                        Ok((new_art, nk_off, nk_len, nk_hash))
                    })();
                    let (new_art, nk_off, nk_len, nk_hash) = match write_res {
                        Ok(tuple) => tuple,
                        Err(e) => {
                            meta.env.leave(&walk);
                            meta.on_demand_const_indices.truncate(prev_od_indices_len);
                            meta.on_demand_env_revision = prev_od_rev;
                            if let Some(ms) = meta.installed_slot().as_mut() {
                                ms.rollback_module_consts(u, first_env);
                            }
                            return Err(e);
                        }
                    };
                    Some((new_art, nk_off, nk_len, nk_hash))
                } else {
                    for &(wf_idx, name) in &decoded.wf_names {
                        meta.env.push_lazy_wf(name, mapped_mod, wf_idx, u);
                    }
                    for &(struct_idx, name) in &decoded.structural_names {
                        meta.env.push_lazy_structural(name, mapped_mod, struct_idx, u);
                    }
                    None
                };

                meta.on_demand_env_revision = Some(meta.env.revision());
                meta.env.leave(&walk);

                match repacked {
                    Some((new_art, nk_off, nk_len, nk_hash)) => (new_art, nk_off, nk_len, nk_hash, false, first_env),
                    None => (artifact, kernel_off, kernel_len, actual_kernel_hash, res.from_user_cache, first_env),
                }
            };

            // Install Lean extension entries and IR before committing metadata; roll back constants on error.
            if let Err(err) = crate::elab::lean_meta::install_module_entries_in_rt(
                rt,
                &mod_name,
                &final_artifact,
                output.entries_immutable,
                output.cold_entries_immutable,
                output.cold_entries_exts,
                output.ir_immutable,
                output.ir_exts,
                output.ir_decls,
            ) {
                let meta = rt.elab().m.engine();
                meta.on_demand_const_indices.truncate(prev_od_indices_len);
                meta.on_demand_env_revision = prev_od_rev;
                if let Some(ms) = meta.installed_slot().as_mut() {
                    ms.rollback_module_consts(u, first_env);
                }
                return Err(err);
            }
            crate::elab::lean_meta::add_build_module(&mod_name);

            // Install recursion & functional induction metadata keyed by `(name, mod_owner_name)` so equations and
            // `.induct` work inside import roots without affecting the current module's own recursion metadata.
            let mod_owner_name = {
                let meta = rt.elab().m.engine();
                meta.installed_modules().expect("installed modules").name(u)
            };
            rt.elab().restore_recursion_for(mod_owner_name, &output.recursion);
            for r in &decoded_records {
                if let crate::record::Record::FunIndInfo { name, fun_name, ref level_mask, ref params } = *r {
                    rt.elab().record_fun_ind_info_for(mod_owner_name, name, fun_name, level_mask.clone(), params);
                }
            }

            // Record side records, kernel section, and driver sync bookkeeping.
            {
                let meta = rt.elab().m.engine();
                if !partial_axioms.is_empty() {
                    meta.root_kernels.sources.partial_axioms.extend_from_slice(&partial_axioms);
                }
                let unexposed_hidden: crate::kernel::worker::HiddenNames = decoded.unexposed.into();
                if !unexposed_hidden.is_empty() {
                    meta.root_kernels.sources.unexposed_defs.insert(u, unexposed_hidden.clone());
                }
                meta.on_demand_records.push((u, Arc::new(decoded_records)));
                crate::elab::lean_meta::drop_records(&mod_name);

                let (expose_all, expose_private_of) =
                    meta.installed_modules().expect("installed modules").body_visibility(u);
                let native = NativeModule {
                    index: u,
                    name: mod_name.clone(),
                    imports: direct_imports,
                    partial_axioms: Vec::new(),
                    expose_all,
                    expose_private_of,
                    unexposed_defs: unexposed_hidden.clone(),
                };
                let at = SectionAt {
                    path: final_artifact.path.clone(),
                    offset: final_kernel_off as u64,
                    len: final_kernel_len as u64,
                    hash: final_kernel_hash,
                };
                let mapped_u = meta.root_kernels.sources.image_index(u);
                if !meta.root_kernels.sources.registered.iter().any(|&(idx, _)| idx == mapped_u) {
                    meta.root_kernels.sources.registered.push((mapped_u, mod_name.clone()));
                }
                meta.root_kernels.sources.imported.push((native.clone(), at.clone(), final_from_user_cache));
                meta.installed_workspace.insert(u, final_artifact.hash);
                meta.on_demand_loaded.insert(u);
                meta.on_demand_used = true;
                let self_d = output
                    .self_digests
                    .unwrap_or_else(|| SelfDigests::opaque(final_artifact.hash));
                meta.on_demand_sync.push(OnDemandSync {
                    index: u,
                    name: mod_name,
                    artifact: final_artifact.hash,
                    origin: final_artifact.header.origin,
                    kernel_hash: final_kernel_hash,
                    kernel_section: at,
                    native,
                    from_user_cache: final_from_user_cache,
                    partial_axioms,
                    unexposed_defs: unexposed_hidden,
                    is_module,
                    self_digests: self_d,
                    parser_module,
                    has_parser_entries,
                });
            }
        }
        Ok(())
    }

    fn update_manifest(&self, meta: &crate::meta::Meta, was_manifest: &[Import]) -> Vec<Import> {
        was_manifest
            .iter()
            .map(|imp| {
                let updated = self
                    .by_name
                    .get(&imp.module)
                    .copied()
                    .or_else(|| self.dep_by_name.get(&imp.module).copied())
                    .and_then(|j| self.artifact_hash_of(meta, j))
                    .unwrap_or(imp.hash);
                Import {
                    module: imp.module.clone(),
                    hash: updated,
                    stand_in: imp.stand_in,
                }
            })
            .collect()
    }
}
