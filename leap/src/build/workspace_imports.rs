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

use crate::artifact::{Artifact, DirectImport, Hash, Section};
use crate::build::checkpoint::{
    CachedImportEdge, ConstInstallTarget, decode_artifact_consts, import_changed_for_kernel,
    install_const_entries_in, lookup_cached_module_entry, parse_module_parser_entries,
    validate_artifact_for_install,
};
use crate::build::deps::{DependencySet, Layers, import_flags_str};
use crate::build::interface::{ImportEdge, ModuleDigests, SelfDigests, TransDigests, compute_import_and_trans};
use crate::build::layout::Layout;
use crate::build::module_data::ModuleData;
use crate::build::plan::{NativeFile, WorkspaceCatalog, WorkspaceLayout, resolve_modules_from_catalog};
use crate::build::user_cache::{UserCache, canonical_path, normalize_source};
use crate::core::Core;
use crate::elab::lean_meta::{MetaHost, OLeanLevel};
use crate::elab::lean_meta::lend::Lend as _;
use crate::kernel::worker::{BuildKernel, NativeModule, Provenance, RecheckModule, SectionAt, wire_name};
use crate::meta::OnDemandSync;
use crate::name::Name;

fn format_in_run_no_wait_error(target: &str) -> String {
    format!(
        "`{target}` is scheduled later in this non-supervised build (`build-worker`) and cannot be awaited without \
         the build supervisor; run via `leap build` or build it first (`leap build {target}`)"
    )
}

fn format_failed_import_error(target: &str) -> String {
    format!("`{target}` failed to build in this run")
}

fn format_unresolvable_import_error(target: &str) -> String {
    format!("`{target}` was built in this run, but its artifact could not be resolved for `importModules`")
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
    from_prior: bool,
}

#[derive(Clone, Copy)]
enum PriorNodeRef {
    Existing(u32),
    Pending(usize),
}

struct PendingPriorModule {
    name: String,
    res: ResolvedWorkspaceArtifact,
    imports: Vec<(PriorNodeRef, &'static str)>,
    is_module: bool,
    required_by_level: bool,
}

enum PriorErr {
    RemovedCurrent(String),
    Missing(String),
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
    cache: Option<UserCache>,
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
    set_dir: PathBuf,
    last_built_path: PathBuf,
    build_store: PathBuf,
    search_path: Vec<String>,
    ws_layout: Option<WorkspaceLayout>,
    catalog: Option<WorkspaceCatalog>,
    kept_dir: Option<PathBuf>,
    /// Lane-specific state updated by the zygote immediately before forking each lane.
    published_artifacts: FxHashMap<u32, PublishedWorkspaceEntry>,
    selected: Vec<bool>,
    refused_cycle: FxHashMap<u32, FxHashSet<u32>>,
    refused_failed: FxHashMap<u32, FxHashSet<u32>>,
    refused_unresolvable: FxHashMap<u32, FxHashSet<u32>>,
    wait_file: Option<PathBuf>,
    /// True during batch `leap build` (matching stock Lake deleting the target module's `.olean` before compiling it);
    /// false in LSP / `leap lean` where the current file's previously built artifact remains on disk.
    current_removed_on_disk: bool,
    /// True in interactive editor sessions (`for_lsp`), where the resolver carries no build-plan settings or native
    /// keys and therefore routes all missing workspace roots through Mode B (re-reading `last-built.json` on each call).
    editor_session: bool,
    /// Memoized resolved artifacts for workspace modules in this process.
    resolved: FxHashMap<u32, ResolvedWorkspaceArtifact>,
    /// Lazily loaded workspace prior-built artifacts from `set_dir` and `last_built_path`.
    prior_artifacts: Option<FxHashMap<String, (Hash, PathBuf)>>,
    /// Side module indices already installed for prior-built workspace artifacts, keyed by
    /// `(module_name, artifact_hash, direct_imports)` so repeated `importModules` calls reuse them.
    prior_side_modules: FxHashMap<(String, Hash, Vec<(u32, &'static str)>), u32>,
}

impl WorkspaceImportResolver {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new(
        cache: Option<UserCache>,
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
        search_path: Vec<String>,
        ws_layout: Option<WorkspaceLayout>,
        catalog: Option<WorkspaceCatalog>,
        kept_dir: Option<PathBuf>,
        current_removed_on_disk: bool,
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
        let set_dir = workspace.join(".lake/leap/set");
        let last_built_path = workspace.join(".lake/leap/last-built.json");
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
            set_dir,
            last_built_path,
            build_store,
            search_path,
            ws_layout,
            catalog,
            kept_dir,
            published_artifacts: FxHashMap::default(),
            selected: selected.to_vec(),
            refused_cycle: FxHashMap::default(),
            refused_failed: FxHashMap::default(),
            refused_unresolvable: FxHashMap::default(),
            wait_file: None,
            current_removed_on_disk,
            editor_session: false,
            resolved: FxHashMap::default(),
            prior_artifacts: None,
            prior_side_modules: FxHashMap::default(),
        }
    }

    /// Construct a workspace resolver for an LSP session, loading previously built workspace artifacts from
    /// `ws_set_dir` and `last_built_path` with `current_removed_on_disk = false` (matching stock `lake serve`,
    /// where the open file's own previous `.olean` stays on disk).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn for_lsp(
        cache: UserCache,
        base: Hash,
        set_hashes: Vec<Hash>,
        dep_kernel_hashes: Vec<Hash>,
        layout: &Layout,
        ws_set_dir: PathBuf,
        last_built_path: PathBuf,
        search_path: Vec<String>,
        ws_layout: Option<WorkspaceLayout>,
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
            by_name.insert(name.clone(), u);
            modules.insert(u, WorkspaceModule {
                name,
                file: layout.files[k].clone(),
                is_module: layout.module[k],
                imports: layout.imports[k].iter().map(|&(j, f)| (j as u32, f)).collect(),
                olean: None,
                settings: String::new(),
            });
        }
        let build_store = ws_set_dir.join("artifacts");
        Self {
            cache: Some(cache),
            base,
            set_hashes,
            set_digests: Vec::new(),
            dep_kernel_hashes,
            dep_names,
            dep_by_name,
            deps,
            dep_end,
            modules,
            by_name,
            native_keys: HashMap::new(),
            native_files: Vec::new(),
            verified_natives: FxHashSet::default(),
            leap_only: false,
            preferred_stand_ins: FxHashMap::default(),
            workspace: PathBuf::new(),
            canon_ws: PathBuf::new(),
            set_dir: ws_set_dir,
            last_built_path,
            build_store,
            search_path,
            ws_layout,
            catalog: None,
            kept_dir: None,
            published_artifacts: FxHashMap::default(),
            selected: Vec::new(),
            refused_cycle: FxHashMap::default(),
            refused_failed: FxHashMap::default(),
            refused_unresolvable: FxHashMap::default(),
            wait_file: None,
            current_removed_on_disk: false,
            editor_session: true,
            resolved: FxHashMap::default(),
            prior_artifacts: None,
            prior_side_modules: FxHashMap::default(),
        }
    }

    /// Record a module finished in a single-process (`lanes.is_none()`) build so later modules in the same run
    /// can load it on demand via `Lean.importModules`.
    pub(crate) fn record_published(&mut self, u: u32, entry: PublishedWorkspaceEntry) {
        self.resolved.remove(&u);
        self.published_artifacts.insert(u, entry);
    }

    /// Format a missing/unbuilt module refusal matching stock Lean's `findOLean` / `readModuleDataPartsOfMod`.
    /// Accounts for leap-built roots (which write no `.olean` files on disk) so a missing submodule under an
    /// already-built root reports `object file '...' of module <M> does not exist`, while an unbuilt root reports
    /// `unknown module prefix '<Root>'`.
    pub(crate) fn format_missing_module(&mut self, module: &str, exclude_current: Option<&str>) -> String {
        self.ensure_prior_artifacts();
        let root = crate::name::module_parts(module).next().unwrap_or(module);
        let matches_root = |m: &str| {
            m == root || m.strip_prefix(root).is_some_and(|rest| rest.starts_with('.'))
        };
        let excluded = if self.current_removed_on_disk { exclude_current } else { None };
        let fallback_ws_dir = (self.search_path.len() > 1).then(|| self.search_path[0].clone());
        let mut built_dirs: Vec<String> = Vec::new();
        let mut push_dir = |dir: String| {
            if !built_dirs.iter().any(|d| d == &dir) {
                built_dirs.push(dir);
            }
        };
        for m in &self.dep_names {
            if matches_root(m)
                && let Some(dir) = self.ws_layout.as_ref().and_then(|l| l.module_lean_lib_dir(m))
            {
                push_dir(dir.to_owned());
            }
        }
        let ws_built_names: Vec<String> = self
            .prior_artifacts
            .iter()
            .flat_map(|map| map.keys().cloned())
            .chain(self.published_artifacts.keys().map(|&u| self.module_name(u).to_owned()))
            .collect();
        for m in ws_built_names {
            if excluded == Some(m.as_str()) || !matches_root(&m) {
                continue;
            }
            if let Some(dir) = self.ws_layout.as_ref().and_then(|l| l.module_lean_lib_dir(&m)) {
                push_dir(dir.to_owned());
            } else if let Some(dir) = &fallback_ws_dir {
                push_dir(dir.clone());
            }
        }
        crate::build::lsp_env::format_import_not_found(module, &self.search_path, &built_dirs)
    }

    /// Update per-lane scheduling and published-artifact state right before `fork()` (or in-process single run).
    pub(crate) fn set_lane_state(
        &mut self,
        published_artifacts: FxHashMap<u32, PublishedWorkspaceEntry>,
        selected: Vec<bool>,
        refused_cycle: FxHashMap<u32, FxHashSet<u32>>,
        refused_failed: FxHashMap<u32, FxHashSet<u32>>,
        refused_unresolvable: FxHashMap<u32, FxHashSet<u32>>,
        wait_file: Option<PathBuf>,
    ) {
        self.published_artifacts = published_artifacts;
        self.selected = selected;
        self.refused_cycle = refused_cycle;
        self.refused_failed = refused_failed;
        self.refused_unresolvable = refused_unresolvable;
        self.wait_file = wait_file;
    }

    /// Check hard refusals (build failure / unresolvable) and return `Ok(true)` if `target` is in a
    /// confirmed dynamic cycle with `current` (allowing fallback to a previously built artifact on disk).
    fn check_hard_refusal(&self, current: Option<u32>, target: u32) -> Result<bool, String> {
        let Some(c) = current else { return Ok(false) };
        if self.refused_failed.get(&c).is_some_and(|s| s.contains(&target)) {
            return Err(format_failed_import_error(self.module_name(target)));
        }
        if self.refused_unresolvable.get(&c).is_some_and(|s| s.contains(&target)) {
            return Err(format_unresolvable_import_error(self.module_name(target)));
        }
        Ok(self.refused_cycle.get(&c).is_some_and(|s| s.contains(&target)))
    }

    /// Defer the current lane to the build supervisor when a requested module is still being built in this run.
    /// Every user command (`leap build` / `leap exe` / `leap test`) with more than one selected module runs through
    /// `recovery::lanes::run`, which supplies `wait_file`; a single-module build cannot defer on another selected
    /// module. `wait_file.is_none()` is only reachable if the internal `build-worker` subcommand is invoked directly.
    fn defer_for_selected(&self, wait_targets: &[usize]) -> Result<(), String> {
        if let Some(wait_file) = &self.wait_file {
            let bytes = serde_json::to_vec(wait_targets).expect("serialize wait targets");
            std::fs::write(wait_file, &bytes)
                .map_err(|e| format!("write {}: {e}", wait_file.display()))?;
            crate::build::recovery::end_lane(crate::build::recovery::WAIT_FOR_IMPORT);
        }
        Err(format_in_run_no_wait_error(self.module_name(wait_targets[0] as u32)))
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
        let cache = self.cache.as_ref()?;
        let source = std::fs::read(file).ok()?;
        let module_key = UserCache::module_key_with_natives(&self.base, name, &source, settings_str, native_key);
        let norm_src = normalize_source(file);
        let real_src = canonical_path(file);
        let reject_stand_in = native_key.is_some_and(|nk| nk.starts_with("u:")) && olean.is_none();
        let pref = (!reject_stand_in).then(|| self.preferred_stand_ins.get(name)).flatten();
        let hit = lookup_cached_module_entry(
            cache,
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
        let art_path = crate::artifact::path(cache.store(), &hit.entry.artifact);
        let (header, dir) = Artifact::header(&art_path, &hit.entry.artifact).ok()?;
        if header.module != *name {
            return None;
        }
        let (_, _, kernel_hash) = dir.place(Section::Kernel).ok()?;
        Some(ResolvedWorkspaceArtifact {
            artifact: hit.entry.artifact,
            kernel_hash,
            store: cache.store().to_path_buf(),
            digests: hit.digests,
            from_iface: hit.from_iface,
            from_user_cache: true,
            from_prior: false,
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
            from_prior: false,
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
            let mut stores: Vec<(&Path, bool)> = vec![(self.build_store.as_path(), false)];
            if let Some(cache) = &self.cache {
                stores.push((cache.store(), true));
            }
            for (store, from_uc) in stores {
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
        if !self.selected.get(u as usize).copied().unwrap_or(false)
            && self.conflicts_with_last_built(&name, res.artifact)
        {
            return Err(u);
        }
        self.resolved.insert(u, res.clone());
        Ok(res)
    }

    /// Whether a cache-key hit `artifact` for an unselected module conflicts with its last build on disk
    /// (`last-built.json`): e.g. built at A, built at B, then edited back to A without rebuilding.
    /// Stock loads B's `.olean`, so Mode A yields to Mode B (`try_prior_root`) to load B.
    fn conflicts_with_last_built(&mut self, mod_name: &str, artifact: Hash) -> bool {
        self.ensure_prior_artifacts();
        self.prior_artifacts
            .as_ref()
            .and_then(|m| m.get(mod_name))
            .is_some_and(|(last_hash, _)| *last_hash != artifact)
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

    fn find_prior_store(&self, hash: &Hash) -> Option<PathBuf> {
        let set_store = self.set_dir.join("artifacts");
        if crate::artifact::path(&set_store, hash).is_file() {
            return Some(set_store);
        }
        if let Some(cache) = &self.cache {
            let user_store = cache.store();
            if crate::artifact::path(user_store, hash).is_file() {
                return Some(user_store.to_path_buf());
            }
        }
        None
    }

    /// Load candidate prior-built workspace artifacts from `.lake/leap/set/modules.txt` and
    /// `.lake/leap/last-built.json`.
    ///
    /// Both files are treated strictly as untrusted workspace hints naming candidate artifact hashes on disk
    /// (analogous to `.olean` files left by previous `lake build` runs). Neither file is trusted for soundness:
    /// `open_prior_artifact` verifies the content hash, `header.module`, and `header.base` against the active
    /// toolchain, and `install_on_demand_module` always checks every prior-built artifact (`res.from_prior`) in
    /// an isolated root kernel session without writing to the build-wide trust log.
    fn ensure_prior_artifacts(&mut self) {
        if self.prior_artifacts.is_some() {
            return;
        }
        let mut map: FxHashMap<String, (Hash, PathBuf)> = FxHashMap::default();
        let set_dir = &self.set_dir;
        if DependencySet::is_complete(set_dir)
            && let Some(layers) = Layers::read(set_dir)
            && let Ok(manifest) = std::fs::read_to_string(set_dir.join("modules.txt"))
        {
            let lines: Vec<(&str, Hash)> = manifest
                .lines()
                .filter_map(|line| {
                    let (m, hex) = line.split_once(' ')?;
                    let h = crate::artifact::of_hex(hex).ok()?;
                    Some((m, h))
                })
                .collect();
            let tc_matches = layers.toolchain <= lines.len()
                && DependencySet::key_of(lines[..layers.toolchain].iter().map(|(_, h)| h)) == self.base;
            if tc_matches && layers.base <= lines.len() {
                for &(m, h) in &lines[layers.base..] {
                    if let Some(store) = self.find_prior_store(&h) {
                        map.insert(m.to_owned(), (h, store));
                    }
                }
            }
        }
        let base_hex = crate::artifact::hex(&self.base);
        if let Ok(bytes) = std::fs::read(&self.last_built_path)
            && let Ok(v) = serde_json::from_slice::<serde_json::Value>(&bytes)
            && v.get("base").and_then(|b| b.as_str()) == Some(base_hex.as_str())
            && let Some(obj) = v.get("modules").and_then(|m| m.as_object())
        {
            for (m, hv) in obj {
                if let Some(hex) = hv.as_str()
                    && let Ok(h) = crate::artifact::of_hex(hex)
                    && let Some(store) = self.find_prior_store(&h)
                {
                    map.insert(m.clone(), (h, store));
                }
            }
        }
        self.prior_artifacts = Some(map);
    }

    fn open_prior_artifact(
        &self,
        mod_name: &str,
        hash: Hash,
        store: &Path,
    ) -> Option<(ResolvedWorkspaceArtifact, Vec<DirectImport>, FxHashMap<String, Hash>, bool)> {
        let art_path = crate::artifact::path(store, &hash);
        let (header, dir) = Artifact::header(&art_path, &hash).ok()?;
        if header.module != mod_name || header.base != self.base {
            return None;
        }
        if self.leap_only && header.origin == crate::artifact::Origin::StandIn {
            return None;
        }
        let (_, _, kernel_hash) = dir.place(Section::Kernel).ok()?;
        let raw = Artifact::open(store, &hash).ok()?;
        let art = if raw.is_partial() {
            super::partial::whole_artifact(raw).ok()?
        } else {
            raw
        };
        let data: ModuleData = crate::json::from_slice_deep(art.section(Section::Module).ok()?).ok()?;
        let manifest_hashes: FxHashMap<String, Hash> = art
            .manifest()
            .ok()?
            .into_iter()
            .map(|imp| (imp.module, imp.hash))
            .collect();
        let self_d = data.self_digests.unwrap_or_else(|| SelfDigests::opaque(hash));
        let digests = ModuleDigests {
            self_d,
            trans_d: TransDigests {
                pub_hash: [0; 32],
                meta_hash: [0; 32],
                all_hash: [0; 32],
                legacy_hash: [0; 32],
            },
        };
        let is_module = data.visibility.get("module").and_then(|v| v.as_bool()).unwrap_or(false);
        Some((
            ResolvedWorkspaceArtifact {
                artifact: hash,
                kernel_hash,
                store: store.to_path_buf(),
                digests,
                from_iface: false,
                from_user_cache: self.cache.as_ref().is_some_and(|c| store == c.store()),
                from_prior: true,
            },
            header.direct,
            manifest_hashes,
            is_module,
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn resolve_prior_node(
        &mut self,
        mod_name: &str,
        required_by_level: bool,
        import_all: bool,
        is_exported: bool,
        needs_data: bool,
        needs_ir_trans: bool,
        private_level: bool,
        above_exported: bool,
        hash_hint: Option<Hash>,
        current_name: Option<&str>,
        installed_snapshot: &FxHashMap<u32, Hash>,
        fresh_plan_seen: &FxHashSet<u32>,
        pending_nodes: &mut Vec<PendingPriorModule>,
        visited: &mut FxHashMap<String, PriorNodeRef>,
        visiting: &mut FxHashSet<String>,
    ) -> Result<PriorNodeRef, PriorErr> {
        if required_by_level && self.current_removed_on_disk && current_name == Some(mod_name) {
            return Err(PriorErr::RemovedCurrent(mod_name.to_owned()));
        }
        if let Some(&dep_u) = self.dep_by_name.get(mod_name) {
            return Ok(PriorNodeRef::Existing(dep_u));
        }
        if let Some(&node) = visited.get(mod_name) {
            if let PriorNodeRef::Pending(p) = node && required_by_level && !pending_nodes[p].required_by_level {
                pending_nodes[p].required_by_level = true;
                let children: Vec<(PriorNodeRef, &'static str)> = pending_nodes[p].imports.clone();
                let mut stack: Vec<(PriorNodeRef, bool, bool, bool, bool)> = Vec::new();
                for (child, flags) in children {
                    let (c_pub, c_all, c_meta) = (flags.contains('p'), flags.contains('a'), flags.contains('m'));
                    let c_needs_data = needs_data && (c_pub || import_all);
                    let c_import_all = private_level || (import_all && c_all);
                    let c_is_exported = is_exported && c_pub;
                    let c_needs_ir_trans = needs_ir_trans || (c_needs_data && c_meta);
                    let c_needs_ir = c_needs_ir_trans || c_import_all || above_exported;
                    if c_needs_data || c_needs_ir {
                        stack.push((child, c_import_all, c_is_exported, c_needs_data, c_needs_ir_trans));
                    }
                }
                while let Some((child, ia, ie, nd, nit)) = stack.pop() {
                    if let PriorNodeRef::Pending(cp) = child {
                        if self.current_removed_on_disk && current_name == Some(pending_nodes[cp].name.as_str()) {
                            return Err(PriorErr::RemovedCurrent(pending_nodes[cp].name.clone()));
                        }
                        if !pending_nodes[cp].required_by_level {
                            pending_nodes[cp].required_by_level = true;
                            for &(gc, flags) in &pending_nodes[cp].imports {
                                let (c_pub, c_all, c_meta) = (flags.contains('p'), flags.contains('a'), flags.contains('m'));
                                let c_needs_data = nd && (c_pub || ia);
                                let c_import_all = private_level || (ia && c_all);
                                let c_is_exported = ie && c_pub;
                                let c_needs_ir_trans = nit || (c_needs_data && c_meta);
                                let c_needs_ir = c_needs_ir_trans || c_import_all || above_exported;
                                if c_needs_data || c_needs_ir {
                                    stack.push((gc, c_import_all, c_is_exported, c_needs_data, c_needs_ir_trans));
                                }
                            }
                        }
                    }
                }
            }
            return Ok(node);
        }
        if !visiting.insert(mod_name.to_owned()) {
            return Err(PriorErr::Missing(mod_name.to_owned()));
        }

        // Reuse any non-current workspace module already installed in this process (e.g., statically imported
        // by the current module) or resolved fresh in this `importModules` call so the prior artifact's kernel
        // check sees the live version and one root pass never imports two indices for the same module name.
        if required_by_level
            && current_name != Some(mod_name)
            && let Some(&u) = self.by_name.get(mod_name)
            && (installed_snapshot.contains_key(&u) || fresh_plan_seen.contains(&u))
        {
            visiting.remove(mod_name);
            visited.insert(mod_name.to_owned(), PriorNodeRef::Existing(u));
            return Ok(PriorNodeRef::Existing(u));
        }

        self.ensure_prior_artifacts();
        let candidate: Option<(Hash, PathBuf)> = if !required_by_level {
            // Skipped private import needed only to keep the parent's kernel section intact: prefer the
            // parent manifest's exact recorded hash first so zero kernel recheck is needed.
            hash_hint
                .and_then(|h| self.find_prior_store(&h).map(|s| (h, s)))
                .or_else(|| self.prior_artifacts.as_ref().and_then(|m| m.get(mod_name).cloned()))
        } else {
            let from_pub = (current_name != Some(mod_name))
                .then(|| self.by_name.get(mod_name).copied())
                .flatten()
                .and_then(|u| self.published_artifacts.get(&u))
                .map(|p| (p.artifact, p.store.clone()));
            from_pub
                .or_else(|| self.prior_artifacts.as_ref().and_then(|m| m.get(mod_name).cloned()))
                .or_else(|| hash_hint.and_then(|h| self.find_prior_store(&h).map(|s| (h, s))))
        };
        let Some((art_hash, art_store)) = candidate else {
            visiting.remove(mod_name);
            return Err(PriorErr::Missing(mod_name.to_owned()));
        };
        let Some((res, direct_imports, manifest_hashes, is_module)) =
            self.open_prior_artifact(mod_name, art_hash, &art_store)
        else {
            visiting.remove(mod_name);
            return Err(PriorErr::Missing(mod_name.to_owned()));
        };

        let mut resolved_edges: Vec<(PriorNodeRef, &'static str)> = Vec::with_capacity(direct_imports.len());
        for d in &direct_imports {
            let c_needs_data = needs_data && (d.public || import_all);
            let c_import_all = private_level || (import_all && d.all);
            let c_is_exported = is_exported && d.public;
            let c_needs_ir_trans = needs_ir_trans || (c_needs_data && d.meta);
            let c_needs_ir = c_needs_ir_trans || c_import_all || above_exported;
            let c_required = required_by_level && (c_needs_data || c_needs_ir);
            let child_hint = manifest_hashes.get(&d.module).copied();
            let child = match self.resolve_prior_node(
                &d.module,
                c_required,
                c_import_all,
                c_is_exported,
                c_needs_data,
                c_needs_ir_trans,
                private_level,
                above_exported,
                child_hint,
                current_name,
                installed_snapshot,
                fresh_plan_seen,
                pending_nodes,
                visited,
                visiting,
            ) {
                Ok(n) => n,
                Err(e) => {
                    visiting.remove(mod_name);
                    return Err(e);
                }
            };
            resolved_edges.push((child, import_flags_str(d.public, d.all, d.meta)));
        }

        visiting.remove(mod_name);
        let p_idx = pending_nodes.len();
        pending_nodes.push(PendingPriorModule {
            name: mod_name.to_owned(),
            res,
            imports: resolved_edges,
            is_module,
            required_by_level,
        });
        let r = PriorNodeRef::Pending(p_idx);
        visited.insert(mod_name.to_owned(), r);
        Ok(r)
    }

    /// Resolve and load any built workspace modules in the transitive closure of `imports` that are not statically
    /// imported by the current module. Leaves all state untouched on refusal or deferral.
    /// Returns `Ok(Some(resolved))` when one or more roots resolved to prior-built side module indices.
    pub(crate) fn ensure_loaded<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        imports: &[(Name, bool, bool, bool)],
        level: OLeanLevel,
    ) -> Result<Option<Vec<(u32, bool, bool, bool)>>, String> {
        if self.editor_session {
            // In interactive LSP sessions, pick up sibling modules built while the worker was open.
            self.prior_artifacts = None;
        }
        let private_level = level == OLeanLevel::Private;
        let above_exported = level != OLeanLevel::Exported;
        let (
            root_entries,
            current_idx,
            current_name,
            current_loaded,
            installed_snapshot,
            on_demand_snapshot,
            workspace_start,
        ) = {
            let meta = rt.elab().m.engine();
            let Some(workspace_start) = meta.root_kernels.sources.workspace_start else {
                return Ok(None);
            };
            let Some(modules) = meta.installed_modules() else {
                return Ok(None);
            };
            let current = modules.current;
            let current_name = current.map(|c| meta.st.names.display(modules.name(c)));
            let current_loaded = current.map(|c| modules.loaded(c));
            let mut entries = Vec::with_capacity(imports.len());
            for &(m, public, all, is_meta) in imports {
                let name = meta.st.names.display(m);
                let idx = modules.index(m);
                let reaches_current = idx.is_some_and(|i| current.is_some_and(|cur| modules.loaded(i).contains(cur)));
                let missing_for_root: Vec<u32> = if let Some(i) = idx && !reaches_current {
                    modules
                        .loaded(i)
                        .iter()
                        .filter(|&j| {
                            j >= workspace_start
                                && !current_loaded.as_ref().is_some_and(|cl| cl.contains(j))
                                && !meta.on_demand_loaded.contains(&j)
                        })
                        .collect()
                } else {
                    Vec::new()
                };
                let any_unimported = idx.is_some_and(|i| {
                    modules.loaded(i).iter().any(|j| {
                        j >= workspace_start && !current_loaded.as_ref().is_some_and(|cl| cl.contains(j))
                    })
                });
                entries.push((name, idx, public, all, is_meta, reaches_current, missing_for_root, any_unimported));
            }
            (
                entries,
                current,
                current_name,
                current_loaded,
                meta.installed_workspace.clone(),
                meta.on_demand_loaded.clone(),
                workspace_start,
            )
        };

        let mut any_unimported_ws = false;
        let mut fresh_plan: Vec<(u32, ResolvedWorkspaceArtifact)> = Vec::new();
        let mut fresh_plan_seen: FxHashSet<u32> = FxHashSet::default();
        let mut pending_catalog: Vec<PendingCatalogModule> = Vec::new();
        let mut pending_catalog_resolved: Vec<ResolvedWorkspaceArtifact> = Vec::new();
        let mut pending_catalog_by_name: FxHashMap<String, usize> = FxHashMap::default();
        let mut prior_nodes: Vec<PendingPriorModule> = Vec::new();
        let mut prior_visited: FxHashMap<String, PriorNodeRef> = FxHashMap::default();
        let mut prior_visiting: FxHashSet<String> = FxHashSet::default();
        let mut wait_targets: Vec<usize> = Vec::new();
        let mut used_prior = false;
        enum RootOutcome {
            Existing(u32),
            Catalog(usize),
            Prior(PriorNodeRef),
            Unknown,
        }
        let mut root_outcomes: Vec<(RootOutcome, bool, bool, bool)> = Vec::with_capacity(root_entries.len());

        let try_prior_root = |this: &mut Self,
                                  root_name: &str,
                                  public: bool,
                                  all: bool,
                                  is_meta: bool,
                                  fresh_plan_seen: &FxHashSet<u32>,
                                  prior_nodes: &mut Vec<PendingPriorModule>,
                                  prior_visited: &mut FxHashMap<String, PriorNodeRef>,
                                  prior_visiting: &mut FxHashSet<String>|
         -> Result<PriorNodeRef, PriorErr> {
            let r_import_all = private_level || all;
            let r_is_exported = !private_level && public;
            let r_needs_data = true;
            let r_needs_ir_trans = is_meta;
            this.resolve_prior_node(
                root_name,
                true,
                r_import_all,
                r_is_exported,
                r_needs_data,
                r_needs_ir_trans,
                private_level,
                above_exported,
                None,
                current_name.as_deref(),
                &installed_snapshot,
                fresh_plan_seen,
                prior_nodes,
                prior_visited,
                prior_visiting,
            )
        };

        for (root_name, idx_opt, public, all, is_meta, reaches_current, missing_for_root, root_unimported) in root_entries {
            if root_unimported {
                any_unimported_ws = true;
            }
            if let Some(idx) = idx_opt {
                if idx < workspace_start {
                    root_outcomes.push((RootOutcome::Existing(idx), public, all, is_meta));
                    continue;
                }
                if reaches_current {
                    // Static cycle with `current` according to the current source graph: try the previously
                    // built artifact on disk (e.g., `module` with private import at `.exported`, prior build
                    // before the import was added, or LSP where `current` is not removed on disk).
                    any_unimported_ws = true;
                    match try_prior_root(
                        self,
                        &root_name,
                        public,
                        all,
                        is_meta,
                        &fresh_plan_seen,
                        &mut prior_nodes,
                        &mut prior_visited,
                        &mut prior_visiting,
                    ) {
                        Ok(node) => {
                            used_prior = true;
                            root_outcomes.push((RootOutcome::Prior(node), public, all, is_meta));
                            continue;
                        }
                        Err(PriorErr::RemovedCurrent(missing)) | Err(PriorErr::Missing(missing)) => {
                            return Err(self.format_missing_module(&missing, current_name.as_deref()));
                        }
                    }
                }
                if missing_for_root.is_empty() {
                    root_outcomes.push((RootOutcome::Existing(idx), public, all, is_meta));
                    continue;
                }

                // Check hard refusals (build failures / unresolvable) and whether any missing dep is in a
                // confirmed dynamic cycle with `current`.
                let mut cycle_target: Option<u32> = None;
                for &u in &missing_for_root {
                    if self.check_hard_refusal(current_idx, u)? {
                        cycle_target = Some(u);
                    }
                }
                if cycle_target.is_some() {
                    match try_prior_root(
                        self,
                        &root_name,
                        public,
                        all,
                        is_meta,
                        &fresh_plan_seen,
                        &mut prior_nodes,
                        &mut prior_visited,
                        &mut prior_visiting,
                    ) {
                        Ok(node) => {
                            used_prior = true;
                            root_outcomes.push((RootOutcome::Prior(node), public, all, is_meta));
                            continue;
                        }
                        Err(PriorErr::RemovedCurrent(missing)) | Err(PriorErr::Missing(missing)) => {
                            return Err(self.format_missing_module(&missing, current_name.as_deref()));
                        }
                    }
                }

                if self.editor_session {
                    // Editor sessions (`for_lsp`) carry no build-plan settings or native keys, so skip Mode A
                    // key lookups and route every missing workspace root through Mode B (prior-built artifact
                    // on disk, rechecked in a root kernel session).
                    match try_prior_root(
                        self,
                        &root_name,
                        public,
                        all,
                        is_meta,
                        &fresh_plan_seen,
                        &mut prior_nodes,
                        &mut prior_visited,
                        &mut prior_visiting,
                    ) {
                        Ok(node) => {
                            used_prior = true;
                            root_outcomes.push((RootOutcome::Prior(node), public, all, is_meta));
                            continue;
                        }
                        Err(PriorErr::RemovedCurrent(missing)) | Err(PriorErr::Missing(missing)) => {
                            return Err(self.format_missing_module(&missing, current_name.as_deref()));
                        }
                    }
                }

                // Try Mode A (fresh resolution) for all missing workspace modules of this root.
                let mut root_fresh: Vec<(u32, ResolvedWorkspaceArtifact)> = Vec::new();
                let mut root_waits: Vec<usize> = Vec::new();
                let mut root_out_of_date: Option<String> = None;
                let mut root_cycle: Option<u32> = None;
                let mut visiting = FxHashSet::default();
                for u in missing_for_root {
                    match self.resolve_module(u, &installed_snapshot, &mut visiting) {
                        Ok(res) => root_fresh.push((u, res)),
                        Err(missing_u) => {
                            if self.check_hard_refusal(current_idx, missing_u)? {
                                root_cycle = Some(missing_u);
                                break;
                            }
                            if self.selected.get(missing_u as usize).copied().unwrap_or(false) {
                                root_waits.push(missing_u as usize);
                            } else if root_out_of_date.is_none() {
                                root_out_of_date = Some(self.module_name(missing_u).to_owned());
                            }
                        }
                    }
                }
                if root_cycle.is_some() {
                    match try_prior_root(
                        self,
                        &root_name,
                        public,
                        all,
                        is_meta,
                        &fresh_plan_seen,
                        &mut prior_nodes,
                        &mut prior_visited,
                        &mut prior_visiting,
                    ) {
                        Ok(node) => {
                            used_prior = true;
                            root_outcomes.push((RootOutcome::Prior(node), public, all, is_meta));
                            continue;
                        }
                        Err(PriorErr::RemovedCurrent(missing)) | Err(PriorErr::Missing(missing)) => {
                            return Err(self.format_missing_module(&missing, current_name.as_deref()));
                        }
                    }
                }
                if root_out_of_date.is_some() {
                    // An unselected workspace module is edited / un-rebuilt: fall back to the previously built
                    // artifact on disk, matching stock Lean loading the last built `.olean`.
                    match try_prior_root(
                        self,
                        &root_name,
                        public,
                        all,
                        is_meta,
                        &fresh_plan_seen,
                        &mut prior_nodes,
                        &mut prior_visited,
                        &mut prior_visiting,
                    ) {
                        Ok(node) => {
                            used_prior = true;
                            root_outcomes.push((RootOutcome::Prior(node), public, all, is_meta));
                            continue;
                        }
                        Err(PriorErr::RemovedCurrent(missing)) | Err(PriorErr::Missing(missing)) => {
                            return Err(self.format_missing_module(&missing, current_name.as_deref()));
                        }
                    }
                }
                if !root_waits.is_empty() {
                    wait_targets.extend(root_waits);
                    root_outcomes.push((RootOutcome::Existing(idx), public, all, is_meta));
                    continue;
                }
                for (u, res) in root_fresh {
                    if fresh_plan_seen.insert(u) {
                        fresh_plan.push((u, res));
                    }
                }
                root_outcomes.push((RootOutcome::Existing(idx), public, all, is_meta));
                continue;
            }

            // Root not in `meta.modules` yet: try Mode A via the CLI-validated `WorkspaceCatalog`,
            // falling back to Mode B (prior-built artifact on disk) if the catalog fails or an unselected
            // module was edited since its last build.
            if let Some(&p) = pending_catalog_by_name.get(&root_name) {
                any_unimported_ws = true;
                root_outcomes.push((RootOutcome::Catalog(p), public, all, is_meta));
                continue;
            }
            let mut cat_static_cycle = false;
            let mut cat_out_of_date: Option<String> = None;
            let mut cat_cycle: Option<u32> = None;
            let mut cat_waits: Vec<usize> = Vec::new();
            let mut cat_ok_idx: Option<usize> = None;
            if let (Some(cat), Some(kept)) = (self.catalog.as_ref(), self.kept_dir.as_ref())
                && let Ok(plan) = resolve_modules_from_catalog(cat, std::slice::from_ref(&root_name), kept, &self.workspace)
            {
                let catalog_settings = plan.settings();
                let catalog_native_keys = plan.native_fingerprints(&self.native_files, &self.verified_natives);
                let mut local_mods: Vec<PendingCatalogModule> = Vec::new();
                let mut local_by_name: FxHashMap<String, usize> = FxHashMap::default();
                let mut local_existing_missing: Vec<u32> = Vec::new();
                let mut valid = true;
                let base_offset = pending_catalog.len();
                for m in &plan.modules {
                    if self.dep_by_name.contains_key(&m.name) {
                        continue;
                    }
                    if current_name.as_deref() == Some(m.name.as_str()) {
                        cat_static_cycle = true;
                        valid = false;
                        break;
                    }
                    if let Some(&u) = self.by_name.get(&m.name) {
                        if current_idx == Some(u)
                            || current_idx.is_some_and(|cur| {
                                rt.elab().m.engine().installed_modules().is_some_and(|ms| ms.loaded(u).contains(cur))
                            })
                        {
                            cat_static_cycle = true;
                            valid = false;
                            break;
                        }
                        if u >= workspace_start
                            && !current_loaded.as_ref().is_some_and(|cl| cl.contains(u))
                            && !on_demand_snapshot.contains(&u)
                        {
                            local_existing_missing.push(u);
                        }
                        continue;
                    }
                    if pending_catalog_by_name.contains_key(&m.name) {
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
                                cat_static_cycle = true;
                                valid = false;
                                break;
                            }
                            if ws_u >= workspace_start
                                && !current_loaded.as_ref().is_some_and(|cl| cl.contains(ws_u))
                                && !on_demand_snapshot.contains(&ws_u)
                            {
                                local_existing_missing.push(ws_u);
                            }
                            mod_imports.push((ImportTarget::Existing(ws_u), imp.flags()));
                        } else if let Some(&p) = pending_catalog_by_name.get(&imp.module) {
                            mod_imports.push((ImportTarget::Pending(p), imp.flags()));
                        } else if let Some(&lp) = local_by_name.get(&imp.module) {
                            mod_imports.push((ImportTarget::Pending(base_offset + lp), imp.flags()));
                        } else {
                            valid = false;
                            break;
                        }
                    }
                    if !valid {
                        break;
                    }
                    let lp = local_mods.len();
                    local_by_name.insert(m.name.clone(), lp);
                    local_mods.push(PendingCatalogModule {
                        name: m.name.clone(),
                        file: m.file.clone(),
                        imports: mod_imports,
                        is_module: m.module,
                        olean: m.olean.clone(),
                        settings: catalog_settings.get(&m.name).map(|raw| raw.get().to_owned()).unwrap_or_default(),
                        native_key: catalog_native_keys.get(&m.name).cloned(),
                    });
                }

                if valid && !local_mods.is_empty() {
                    let mut visiting = FxHashSet::default();
                    let mut local_fresh: Vec<(u32, ResolvedWorkspaceArtifact)> = Vec::new();
                    local_existing_missing.sort_unstable();
                    local_existing_missing.dedup();
                    for u in local_existing_missing {
                        match self.resolve_module(u, &installed_snapshot, &mut visiting) {
                            Ok(res) => local_fresh.push((u, res)),
                            Err(missing_u) => {
                                if self.check_hard_refusal(current_idx, missing_u)? {
                                    cat_cycle = Some(missing_u);
                                    break;
                                }
                                if self.selected.get(missing_u as usize).copied().unwrap_or(false) {
                                    cat_waits.push(missing_u as usize);
                                } else if cat_out_of_date.is_none() {
                                    cat_out_of_date = Some(self.module_name(missing_u).to_owned());
                                }
                            }
                        }
                    }

                    if cat_cycle.is_none() && cat_out_of_date.is_none() && cat_waits.is_empty() {
                        let mut local_resolved: Vec<ResolvedWorkspaceArtifact> = Vec::with_capacity(local_mods.len());
                        for pm in &local_mods {
                            let mut dep_info: Vec<(String, &'static str, Option<Hash>, Option<ModuleDigests>, bool)> =
                                Vec::with_capacity(pm.imports.len());
                            let mut failed_dep = false;
                            for &(target, flags) in &pm.imports {
                                match target {
                                    ImportTarget::Existing(j) if j < self.deps => {
                                        let Some(&h) = self.set_hashes.get(j as usize) else {
                                            cat_out_of_date = Some(pm.name.clone());
                                            failed_dep = true;
                                            break;
                                        };
                                        let d = self.set_digests.get(j as usize).copied();
                                        dep_info.push((self.module_name(j).to_owned(), flags, Some(h), d, false));
                                    }
                                    ImportTarget::Existing(j) => {
                                        let dep = match self.resolve_module(j, &installed_snapshot, &mut visiting) {
                                            Ok(r) => r,
                                            Err(missing_u) => {
                                                if self.check_hard_refusal(current_idx, missing_u)? {
                                                    cat_cycle = Some(missing_u);
                                                    failed_dep = true;
                                                    break;
                                                }
                                                if self.selected.get(missing_u as usize).copied().unwrap_or(false) {
                                                    cat_waits.push(missing_u as usize);
                                                } else {
                                                    cat_out_of_date = Some(self.module_name(missing_u).to_owned());
                                                }
                                                failed_dep = true;
                                                break;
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
                                        let (q_name, dep) = if q < base_offset {
                                            (&pending_catalog[q].name, &pending_catalog_resolved[q])
                                        } else {
                                            (&local_mods[q - base_offset].name, &local_resolved[q - base_offset])
                                        };
                                        dep_info.push((
                                            q_name.clone(),
                                            flags,
                                            Some(dep.artifact),
                                            Some(dep.digests),
                                            dep.from_iface,
                                        ));
                                    }
                                }
                            }
                            if failed_dep {
                                break;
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
                                cat_out_of_date = Some(pm.name.clone());
                                break;
                            };
                            if self.conflicts_with_last_built(&pm.name, res.artifact) {
                                cat_out_of_date = Some(pm.name.clone());
                                break;
                            }
                            local_resolved.push(res);
                        }
                        if cat_cycle.is_none()
                            && cat_out_of_date.is_none()
                            && cat_waits.is_empty()
                            && local_resolved.len() == local_mods.len()
                        {
                            for (u, res) in local_fresh {
                                if fresh_plan_seen.insert(u) {
                                    fresh_plan.push((u, res));
                                }
                            }
                            for (lp, (pm, res)) in local_mods.into_iter().zip(local_resolved).enumerate() {
                                let g_idx = base_offset + lp;
                                pending_catalog_by_name.insert(pm.name.clone(), g_idx);
                                pending_catalog.push(pm);
                                pending_catalog_resolved.push(res);
                            }
                            cat_ok_idx = pending_catalog_by_name.get(&root_name).copied();
                        }
                    }
                }
            }

            if let Some(p) = cat_ok_idx {
                any_unimported_ws = true;
                root_outcomes.push((RootOutcome::Catalog(p), public, all, is_meta));
                continue;
            }
            if !cat_waits.is_empty() && cat_out_of_date.is_none() && cat_cycle.is_none() && !cat_static_cycle {
                any_unimported_ws = true;
                wait_targets.extend(cat_waits);
                root_outcomes.push((RootOutcome::Unknown, public, all, is_meta));
                continue;
            }

            // Mode B fallback for catalog-discovered (or deleted/broken-source) workspace modules.
            match try_prior_root(
                self,
                &root_name,
                public,
                all,
                is_meta,
                &fresh_plan_seen,
                &mut prior_nodes,
                &mut prior_visited,
                &mut prior_visiting,
            ) {
                Ok(node) => {
                    any_unimported_ws = true;
                    used_prior = true;
                    root_outcomes.push((RootOutcome::Prior(node), public, all, is_meta));
                }
                Err(PriorErr::RemovedCurrent(missing)) | Err(PriorErr::Missing(missing)) => {
                    if cat_static_cycle || cat_cycle.is_some() || cat_out_of_date.is_some() {
                        return Err(self.format_missing_module(&missing, current_name.as_deref()));
                    }
                    root_outcomes.push((RootOutcome::Unknown, public, all, is_meta));
                }
            }
        }

        if any_unimported_ws {
            rt.elab().m.engine().on_demand_used = true;
        }
        if !wait_targets.is_empty() {
            wait_targets.sort_unstable();
            wait_targets.dedup();
            self.defer_for_selected(&wait_targets)?;
        }
        if fresh_plan.is_empty() && pending_catalog.is_empty() && prior_nodes.is_empty() && !used_prior {
            return Ok(None);
        }

        // Register fresh catalog-discovered workspace modules into `installed_slot()` after all lookups succeeded.
        let mut catalog_assigned: Vec<u32> = Vec::with_capacity(pending_catalog.len());
        let mut install_plan: Vec<(u32, ResolvedWorkspaceArtifact, bool)> = fresh_plan
            .into_iter()
            .map(|(u, res)| (u, res, true))
            .collect();
        if !pending_catalog.is_empty() {
            let meta = rt.elab().m.engine();
            for (pm, res) in pending_catalog.into_iter().zip(pending_catalog_resolved) {
                let resolved_imports: Vec<(u32, &'static str)> = pm.imports
                    .into_iter()
                    .map(|(target, flags)| {
                        let idx = match target {
                            ImportTarget::Existing(j) => j,
                            ImportTarget::Pending(q) => catalog_assigned[q],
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
                catalog_assigned.push(u);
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
                install_plan.push((u, res, true));
            }
        }

        // Register prior-built workspace modules as side module indices (never colliding with `by_name` / `current`).
        let mut prior_assigned: Vec<u32> = Vec::with_capacity(prior_nodes.len());
        if !prior_nodes.is_empty() {
            let meta = rt.elab().m.engine();
            for pm in prior_nodes {
                let resolved_imports: Vec<(u32, &'static str)> = pm.imports
                    .into_iter()
                    .map(|(target, flags)| {
                        let idx = match target {
                            PriorNodeRef::Existing(j) => j,
                            PriorNodeRef::Pending(q) => prior_assigned[q],
                        };
                        (idx, flags)
                    })
                    .collect();
                let cache_key = (pm.name.clone(), pm.res.artifact, resolved_imports.clone());
                if let Some(&existing_s) = self.prior_side_modules.get(&cache_key)
                    && meta.installed_workspace.get(&existing_s) == Some(&pm.res.artifact)
                {
                    meta.on_demand_loaded.insert(existing_s);
                    meta.on_demand_used = true;
                    prior_assigned.push(existing_s);
                    continue;
                }
                let name = crate::meta::discr::parse_name(&mut meta.st.names, &pm.name);
                let mod_imports: Vec<(u32, bool, bool, bool)> = resolved_imports
                    .iter()
                    .map(|&(j, f)| (j, f.contains('p'), f.contains('a'), f.contains('m')))
                    .collect();
                let s_u = meta
                    .installed_slot()
                    .as_mut()
                    .expect("installed modules")
                    .add_side_module(name, &mod_imports, pm.is_module);
                prior_assigned.push(s_u);
                let install_lean_entries =
                    pm.required_by_level || current_name.as_deref() != Some(pm.name.as_str());
                self.modules.insert(s_u, WorkspaceModule {
                    name: pm.name,
                    file: PathBuf::new(),
                    is_module: pm.is_module,
                    imports: resolved_imports,
                    olean: None,
                    settings: String::new(),
                });
                self.prior_side_modules.insert(cache_key, s_u);
                install_plan.push((s_u, pm.res, install_lean_entries));
            }
        }

        // Phase 2: validate, prepare, verify on-demand rechecks, and install each module in topological order.
        for (u, res, install_lean_entries) in install_plan {
            self.install_on_demand_module(rt, u, res, install_lean_entries)?;
        }

        if !used_prior {
            return Ok(None);
        }
        let mut resolved_roots = Vec::with_capacity(root_outcomes.len());
        for (outcome, public, all, is_meta) in root_outcomes {
            let u = match outcome {
                RootOutcome::Existing(u) => u,
                RootOutcome::Catalog(p) => catalog_assigned[p],
                RootOutcome::Prior(PriorNodeRef::Existing(u)) => u,
                RootOutcome::Prior(PriorNodeRef::Pending(p)) => prior_assigned[p],
                RootOutcome::Unknown => return Ok(None),
            };
            resolved_roots.push((u, public, all, is_meta));
        }
        Ok(Some(resolved_roots))
    }

    fn rollback_on_demand_install(
        meta: &mut crate::meta::Meta,
        prev_od_indices_len: usize,
        prev_od_rev: Option<usize>,
        u: u32,
        first_env: usize,
    ) {
        meta.on_demand_const_indices.truncate(prev_od_indices_len);
        meta.on_demand_env_revision = prev_od_rev;
        if let Some(ms) = meta.installed_slot().as_mut() {
            ms.rollback_module_consts(u, first_env);
        }
    }

    fn install_on_demand_module<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        u: u32,
        res: ResolvedWorkspaceArtifact,
        install_lean_entries: bool,
    ) -> Result<(), String> {
        let mod_name = self.modules[&u].name.clone();
        let mod_imports = self.modules[&u].imports.clone();
        let _is_module = self.modules[&u].is_module;

        if let Some(&existing) = rt.elab().m.engine().installed_workspace.get(&u) {
            if existing == res.artifact {
                let meta = rt.elab().m.engine();
                meta.on_demand_loaded.insert(u);
                meta.on_demand_used = true;
                return Ok(());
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

        // Check whether a prior-build artifact, or any module whose direct import changed for the kernel
        // (or was itself rechecked on demand), must be rechecked in root kernels instead of imported directly
        // as a committed section. Every prior-build artifact (`res.from_prior`) is always checked by the
        // kernel in an isolated root session — never trusted by its hash hint alone, even if found in the
        // user cache store — and never written to the build-wide trust log.
        let mut needs_recheck = res.from_prior || {
            let meta = rt.elab().m.engine();
            mod_imports
                .iter()
                .any(|&(j, _)| meta.root_kernels.sources.on_demand_recheck.contains_key(&j))
        };
        if !needs_recheck {
            let was_manifest = artifact.manifest().map_err(|e| format!("{mod_name}: {e}"))?;
            let meta = rt.elab().m.engine();
            let mut current_by_name: FxHashMap<String, Hash> = FxHashMap::default();
            for &(j, _) in &mod_imports {
                if let Some(h) = self.artifact_hash_of(meta, j) {
                    current_by_name.insert(self.module_name(j).to_owned(), h);
                }
            }
            let set_store = self.set_dir.join("artifacts");
            let mut stores: Vec<&Path> = vec![self.build_store.as_path(), set_store.as_path()];
            if let Some(cache) = &self.cache {
                stores.push(cache.store());
            }
            for imp in &was_manifest {
                if let Some(&cur_h) = current_by_name.get(&imp.module)
                    && cur_h != imp.hash
                {
                    if !res.from_iface && !res.from_prior {
                        return Err(format!(
                            "{mod_name}: cached artifact manifest does not match current import `{}`",
                            imp.module
                        ));
                    }
                    if import_changed_for_kernel(&stores, &imp.hash, &cur_h).is_some() {
                        needs_recheck = true;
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

        // Install constants on the off-main `env` branch and verify any on-demand recheck inside a root session
        // (never writing `begun`/`committed` to the build-wide trust log). All failures go through one rollback path.
        let prev_od_indices_len = rt.elab().m.engine().on_demand_const_indices.len();
        let prev_od_rev = rt.elab().m.engine().on_demand_env_revision;
        let (first_env, recheck_payload) = {
            let meta = rt.elab().m.engine();
            let target_rev = meta
                .on_demand_env_revision
                .unwrap_or_else(|| meta.import_revision.map_or(meta.env.revision(), |(r, _)| r));
            let walk = meta.env.enter(target_rev);
            let first_env = meta.env.len();
            let install_res = (|| -> Result<Option<RecheckModule>, String> {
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
                install_const_entries_in(
                    meta,
                    &mod_name,
                    ConstInstallTarget::OnDemand { index: u, loaded: &u_loaded, visible: &u_visible },
                    mapped_mod,
                    &decoded,
                    is_stand_in,
                    needs_recheck,
                )?;
                let recheck = if needs_recheck {
                    let (mut added, unsafe_defs): (Vec<_>, Vec<_>) =
                        meta.env.since(&meta.st, first_env).partition(|c| !c.unsafe_);
                    added.extend(unsafe_defs);
                    let declarations: Arc<[u8]> = if added.is_empty() {
                        Arc::from([])
                    } else {
                        Arc::from(crate::build::write::Writer::transport_in(&meta.st, &meta.env, &added))
                    };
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
                    let native_for_check = NativeModule {
                        index: u,
                        name: mod_name.clone(),
                        imports: direct_imports.clone(),
                        partial_axioms: mod_pa,
                        expose_all,
                        expose_private_of,
                        unexposed_defs: decoded.unexposed.clone().into(),
                    };
                    let mapped_native = sources.image_module(native_for_check);
                    let provenance = if is_stand_in { Provenance::StandIn } else { Provenance::Source };
                    let parent_pid = meta.kernel.as_ref().and_then(|k| k.worker_pid());
                    BuildKernel::check_on_demand_module(
                        parent_pid,
                        sources,
                        &closure,
                        mapped_native,
                        provenance,
                        &declarations,
                    )
                    .map_err(|e| format!("{mod_name}: on-demand kernel check failed: {e}"))?;
                    Some(RecheckModule { provenance, declarations })
                } else {
                    None
                };
                for &(wf_idx, name) in &decoded.wf_names {
                    meta.env.push_lazy_wf(name, mapped_mod, wf_idx, u);
                }
                for &(struct_idx, name) in &decoded.structural_names {
                    meta.env.push_lazy_structural(name, mapped_mod, struct_idx, u);
                }
                Ok(recheck)
            })();
            match install_res {
                Ok(recheck) => {
                    meta.on_demand_env_revision = Some(meta.env.revision());
                    meta.env.leave(&walk);
                    (first_env, recheck)
                }
                Err(err) => {
                    meta.env.leave(&walk);
                    Self::rollback_on_demand_install(meta, prev_od_indices_len, prev_od_rev, u, first_env);
                    return Err(err);
                }
            }
        };

        // Install Lean extension entries and IR before committing metadata; roll back constants on error.
        if install_lean_entries {
            if let Err(err) = crate::elab::lean_meta::install_module_entries_in_rt(
                rt,
                &mod_name,
                &artifact,
                output.entries_immutable,
                output.cold_entries_immutable,
                output.cold_entries_exts,
                output.ir_immutable,
                output.ir_exts,
                output.ir_decls,
            ) {
                Self::rollback_on_demand_install(rt.elab().m.engine(), prev_od_indices_len, prev_od_rev, u, first_env);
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
                path: artifact.path.clone(),
                offset: kernel_off as u64,
                len: kernel_len as u64,
                hash: actual_kernel_hash,
            };
            let mapped_u = meta.root_kernels.sources.image_index(u);
            if !meta.root_kernels.sources.registered.iter().any(|&(idx, _)| idx == mapped_u) {
                meta.root_kernels.sources.registered.push((mapped_u, mod_name.clone()));
            }
            if let Some(recheck) = recheck_payload {
                meta.root_kernels.sources.on_demand_recheck.insert(u, recheck);
            }
            meta.root_kernels
                .sources
                .imported
                .push((native, at, res.from_user_cache && !res.from_prior));
            meta.installed_workspace.insert(u, artifact.hash);
            meta.on_demand_unadopted.insert(u, crate::build::checkpoint::artifact_non_kernel_digest(&artifact));
            meta.on_demand_loaded.insert(u);
            meta.on_demand_used = true;
            meta.on_demand_sync.push(OnDemandSync {
                index: u,
                name: mod_name,
                partial_axioms,
                unexposed_defs: unexposed_hidden,
                parser_module,
                has_parser_entries,
                is_prior_side: res.from_prior,
            });
        }
        Ok(())
    }
}
