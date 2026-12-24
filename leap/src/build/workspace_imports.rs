//! On-demand loading of already-built workspace modules for `Lean.importModules`.
//!
//! When a module invokes `Lean.importModules` on a workspace module outside its static import closure (whether or not
//! that module was selected by the current build invocation), we resolve its transitive workspace closure from
//! `UserCache` matching current sources and dependency hashes, and install any missing modules on an off-main `Env`
//! revision branch + side record list so the current module's elaboration state, rollbacks, and exported artifact stay
//! untouched.
#![forbid(unsafe_code)]

use std::collections::HashMap;
use std::path::PathBuf;
use std::sync::Arc;

use lean_rt::interp::Rt;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::artifact::{Artifact, Hash, Section};
use crate::build::const_section::{ConstSection, DecodeMemo, MutStoreSink};
use crate::build::layout::Layout;
use crate::build::module_data::ModuleData;
use crate::build::plan::{CatalogResolve, WorkspaceCatalog, resolve_targets_from_catalog};
use crate::build::user_cache::UserCache;
use crate::core::Core;
use crate::elab::lean_meta::MetaHost;
use crate::elab::lean_meta::lend::Lend as _;
use crate::kernel::worker::{NativeModule, SectionAt, wire_name};
use crate::modules::Exported;
use crate::name::Name;

struct WorkspaceModule {
    name: String,
    file: PathBuf,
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
}

pub(crate) struct WorkspaceImportResolver {
    cache: UserCache,
    base: Hash,
    set_hashes: Vec<Hash>,
    dep_kernel_hashes: Vec<Hash>,
    dep_names: Vec<String>,
    dep_by_name: FxHashMap<String, u32>,
    deps: u32,
    modules: FxHashMap<u32, WorkspaceModule>,
    by_name: FxHashMap<String, u32>,
    native_keys: HashMap<String, String>,
    leap_only: bool,
    preferred_stand_ins: FxHashMap<String, Hash>,
    workspace: PathBuf,
    catalog_file: Option<PathBuf>,
    kept_dir: Option<PathBuf>,
    catalog_loaded: bool,
    catalog: Option<WorkspaceCatalog>,
    /// Memoized `(artifact_hash, kernel_hash)` resolved from `UserCache` for workspace modules in this process.
    resolved: FxHashMap<u32, (Hash, Hash)>,
}

impl WorkspaceImportResolver {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new(
        cache: UserCache,
        base: Hash,
        set_hashes: Vec<Hash>,
        dep_kernel_hashes: Vec<Hash>,
        layout: &Layout,
        settings: HashMap<String, Arc<serde_json::value::RawValue>>,
        native_keys: HashMap<String, String>,
        leap_only: bool,
        preferred_stand_ins: FxHashMap<String, Hash>,
        workspace: PathBuf,
        catalog_file: Option<PathBuf>,
        kept_dir: Option<PathBuf>,
    ) -> Self {
        let deps = layout.deps as u32;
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
                imports: layout.imports[k].iter().map(|&(j, f)| (j as u32, f)).collect(),
                olean: layout.oleans[k].clone(),
                settings: settings_str,
            });
        }
        Self {
            cache,
            base,
            set_hashes,
            dep_kernel_hashes,
            dep_names,
            dep_by_name,
            deps,
            modules,
            by_name,
            native_keys,
            leap_only,
            preferred_stand_ins,
            workspace,
            catalog_file,
            kept_dir,
            catalog_loaded: false,
            catalog: None,
            resolved: FxHashMap::default(),
        }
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
        file: &PathBuf,
        settings_str: &str,
        olean: &Option<PathBuf>,
        dep_hashes: &[Hash],
    ) -> Option<(Hash, Hash)> {
        let source = std::fs::read(file).ok()?;
        let native_key = self.native_keys.get(name).map(String::as_str);
        let module_key = UserCache::module_key_with_natives(&self.base, name, &source, settings_str, native_key);
        let key = UserCache::key(&module_key, dep_hashes);
        let reject_stand_in = native_key.is_some_and(|nk| nk.starts_with("u:")) && olean.is_none();
        let pref = (!reject_stand_in).then(|| self.preferred_stand_ins.get(name)).flatten();
        let entry = self.cache.lookup_in_prefer(&key, file, &self.workspace, self.leap_only, pref)?;
        if reject_stand_in && super::user_cache::stand_in(&self.cache, &entry) {
            return None;
        }
        let art_path = crate::artifact::path(self.cache.store(), &entry.artifact);
        let (header, dir) = Artifact::header(&art_path, &entry.artifact).ok()?;
        if header.module != *name {
            return None;
        }
        let (_, _, kernel_hash) = dir.place(Section::Kernel).ok()?;
        Some((entry.artifact, kernel_hash))
    }

    fn resolve_module(
        &mut self,
        u: u32,
        installed_workspace: &FxHashMap<u32, Hash>,
        visiting: &mut FxHashSet<u32>,
    ) -> Option<(Hash, Hash)> {
        if let Some(&pair) = self.resolved.get(&u) {
            return Some(pair);
        }
        if u < self.deps || !visiting.insert(u) {
            return None;
        }
        let direct = self.modules.get(&u)?.imports.clone();
        let mut dep_hashes = Vec::with_capacity(direct.len());
        for (j, _) in direct {
            let h = if j < self.deps {
                *self.set_hashes.get(j as usize)?
            } else if let Some(&h) = installed_workspace.get(&j) {
                h
            } else {
                self.resolve_module(j, installed_workspace, visiting)?.0
            };
            dep_hashes.push(h);
        }
        visiting.remove(&u);

        let info = self.modules.get(&u)?;
        let pair = self.lookup_artifact(&info.name, &info.file, &info.settings, &info.olean, &dep_hashes)?;
        self.resolved.insert(u, pair);
        Some(pair)
    }

    fn load_catalog(&mut self) -> Option<&WorkspaceCatalog> {
        if !self.catalog_loaded {
            self.catalog_loaded = true;
            if let Some(ref path) = self.catalog_file
                && let Ok(bytes) = std::fs::read(path)
                && let Ok(cat) = serde_json::from_slice::<WorkspaceCatalog>(&bytes)
            {
                self.catalog = Some(cat);
            }
        }
        self.catalog.as_ref()
    }

    fn kernel_hash_of(&self, meta: &crate::meta::Meta, u: u32) -> Option<Hash> {
        if u < self.deps {
            return self.dep_kernel_hashes.get(u as usize).copied();
        }
        if let Some(&(_, kh)) = self.resolved.get(&u) {
            return Some(kh);
        }
        if let Some((_, at, _)) = meta.root_kernels.sources.imported.iter().rev().find(|(m, _, _)| m.index == u) {
            return Some(at.hash);
        }
        if let Some((_, secs)) = &meta.root_kernels.sources.image {
            let mapped = meta.root_kernels.sources.image_index(u);
            if let Some(&(_, h)) = secs.iter().find(|&&(k, _)| k == mapped) {
                return Some(h);
            }
        }
        None
    }

    /// Resolve and load any built workspace modules in the transitive closure of `imports` that are not statically
    /// imported by the current module. Leaves all state untouched if any workspace dependency is not built in
    /// `UserCache`.
    pub(crate) fn ensure_loaded<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        imports: &[(Name, bool, bool, bool)],
    ) -> Result<(), String> {
        let (mut missing_ws, unknown_roots, current_idx, current_name, current_loaded, installed_snapshot, on_demand_snapshot, workspace_start) = {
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
                        return Ok(());
                    }
                    known_roots.push(idx);
                } else {
                    unknown_roots.push(meta.st.names.display(m));
                }
            }
            let mut missing = Vec::new();
            for i in known_roots {
                for j in modules.loaded(i).iter() {
                    if j >= workspace_start
                        && !current_loaded.as_ref().is_some_and(|cl| cl.contains(j))
                        && !meta.on_demand_loaded.contains(&j)
                    {
                        missing.push(j);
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
            )
        };

        // Discover any workspace modules not selected by this build invocation via the cached `WorkspaceCatalog`.
        let mut pending_mods: Vec<PendingCatalogModule> = Vec::new();
        if !unknown_roots.is_empty() {
            let kept_dir = self.kept_dir.clone();
            let workspace = self.workspace.clone();
            let target_specs: Vec<String> = unknown_roots.iter().map(|n| format!("+{n}")).collect();
            let catalog_plan = self.load_catalog().and_then(|cat| {
                let kept = kept_dir.as_ref()?;
                match resolve_targets_from_catalog(cat, &target_specs, kept, &workspace) {
                    CatalogResolve::Resolved { plan, .. } => Some(plan),
                    _ => None,
                }
            });
            if let Some(plan) = catalog_plan {
                let catalog_settings = plan.settings();
                let mut pending_by_name: FxHashMap<String, usize> = FxHashMap::default();
                let mut valid = true;
                for m in &plan.modules {
                    if self.dep_by_name.contains_key(&m.name) {
                        continue;
                    }
                    if current_name.as_deref() == Some(m.name.as_str()) {
                        return Err(format!("the imports reach {}, the module the program is", m.name));
                    }
                    if let Some(&u) = self.by_name.get(&m.name) {
                        if current_idx == Some(u) {
                            return Err(format!("the imports reach {}, the module the program is", m.name));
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
                            if current_idx == Some(ws_u) {
                                return Err(format!("the imports reach {}, the module the program is", imp.module));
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
                    });
                }
                if !valid {
                    pending_mods.clear();
                }
            }
        }

        if missing_ws.is_empty() && pending_mods.is_empty() {
            return Ok(());
        }
        missing_ws.sort_unstable();
        missing_ws.dedup();

        // Phase 1: resolve every missing workspace module from `UserCache` before mutating runtime state.
        let mut plan: Vec<(u32, Hash, Hash)> = Vec::with_capacity(missing_ws.len() + pending_mods.len());
        let mut visiting = FxHashSet::default();
        for u in missing_ws {
            let Some((art_hash, kernel_hash)) = self.resolve_module(u, &installed_snapshot, &mut visiting) else {
                if !pending_mods.is_empty() {
                    return Err(format!(
                        "{} is not loaded in this process, which imports only its own modules' dependencies",
                        self.module_name(u),
                    ));
                }
                return Ok(());
            };
            plan.push((u, art_hash, kernel_hash));
        }

        let mut pending_hashes: Vec<(Hash, Hash)> = Vec::with_capacity(pending_mods.len());
        for pm in &pending_mods {
            let mut dep_hashes = Vec::with_capacity(pm.imports.len());
            for &(target, _) in &pm.imports {
                let h = match target {
                    ImportTarget::Existing(j) if j < self.deps => {
                        let Some(&h) = self.set_hashes.get(j as usize) else {
                            return Err(format!(
                                "{} is not loaded in this process, which imports only its own modules' dependencies",
                                pm.name,
                            ));
                        };
                        h
                    }
                    ImportTarget::Existing(j) => {
                        if let Some(&h) = installed_snapshot.get(&j) {
                            h
                        } else if let Some(&(h, _)) = self.resolved.get(&j) {
                            h
                        } else {
                            let Some((h, _)) = self.resolve_module(j, &installed_snapshot, &mut visiting) else {
                                return Err(format!(
                                    "{} is not loaded in this process, which imports only its own modules' dependencies",
                                    self.module_name(j),
                                ));
                            };
                            h
                        }
                    }
                    ImportTarget::Pending(q) => pending_hashes[q].0,
                };
                dep_hashes.push(h);
            }
            let Some(pair) = self.lookup_artifact(&pm.name, &pm.file, &pm.settings, &pm.olean, &dep_hashes) else {
                return Err(format!(
                    "{} is not loaded in this process, which imports only its own modules' dependencies",
                    pm.name,
                ));
            };
            pending_hashes.push(pair);
        }

        // Register catalog-discovered workspace modules into `Modules` only after all cache lookups succeeded.
        if !pending_mods.is_empty() {
            let mut assigned: Vec<u32> = Vec::with_capacity(pending_mods.len());
            let meta = rt.elab().m.engine();
            for (pm, (art_hash, kernel_hash)) in pending_mods.into_iter().zip(pending_hashes) {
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
                let u = meta.modules.as_mut().expect("installed modules").add_module(name, &mod_imports, pm.is_module);
                assigned.push(u);
                self.by_name.insert(pm.name.clone(), u);
                self.modules.insert(u, WorkspaceModule {
                    name: pm.name,
                    file: pm.file,
                    imports: resolved_imports,
                    olean: pm.olean,
                    settings: pm.settings,
                });
                self.resolved.insert(u, (art_hash, kernel_hash));
                plan.push((u, art_hash, kernel_hash));
            }
        }

        // Phase 2: install each module in topological order (skipping modules already installed with the same hash).
        for (u, art_hash, kernel_hash) in plan {
            if rt.elab().m.engine().installed_workspace.get(&u) == Some(&art_hash) {
                rt.elab().m.engine().on_demand_loaded.insert(u);
                continue;
            }
            let raw_artifact = Artifact::open(self.cache.store(), &art_hash)?;
            let artifact = if raw_artifact.is_partial() {
                super::partial::whole_artifact(raw_artifact).map_err(|e| format!("{e}"))?
            } else {
                raw_artifact
            };
            let mod_name = self.modules[&u].name.clone();
            let mod_imports = self.modules[&u].imports.clone();
            let output: ModuleData = serde_json::from_slice(
                artifact.section(Section::Module).map_err(|e| format!("{mod_name}: {e}"))?,
            )
            .map_err(|e| format!("{mod_name}: parse module data: {e}"))?;
            let records_bytes = artifact.section(Section::Records).map_err(|e| format!("{mod_name}: {e}"))?.to_vec();
            let (const_off, const_len, _) = artifact.place(Section::Constants).map_err(|e| format!("{mod_name}: {e}"))?;
            let (kernel_off, kernel_len, actual_kernel_hash) = artifact.place(Section::Kernel).map_err(|e| format!("{mod_name}: {e}"))?;
            debug_assert_eq!(actual_kernel_hash, kernel_hash);
            let sec = ConstSection::of_artifact(&artifact).map_err(|e| format!("{mod_name}: parse constants: {e}"))?;

            // Install constants on the off-main `env` branch so the current module's revision and rollbacks are untouched.
            {
                let meta = rt.elab().m.engine();
                let target_rev = meta.on_demand_env_revision
                    .unwrap_or_else(|| meta.import_revision.map_or(meta.env.revision(), |(r, _)| r));
                let walk = meta.env.enter(target_rev);

                let mut name_memo = DecodeMemo::default();
                let mut const_entries = Vec::with_capacity(sec.const_count());
                let mut wf_names = Vec::with_capacity(sec.wf_count());
                let mut structural_names = Vec::with_capacity(sec.structural_count());
                {
                    let empty = FxHashMap::default();
                    let mut sink = MutStoreSink { st: &mut meta.st, persist: true, renamed: &empty };
                    for i in 0..sec.const_count() {
                        let (name_id, lparams) = sec.const_name_and_lparams(i);
                        let name = sec.decode_name(name_id, &mut sink, &mut name_memo);
                        const_entries.push((i as u32, name, lparams));
                    }
                    for i in 0..sec.wf_count() {
                        let name = sec.decode_name(sec.wf_name_id(i), &mut sink, &mut name_memo);
                        wf_names.push((i as u32, name));
                    }
                    for i in 0..sec.structural_count() {
                        let name = sec.decode_name(sec.structural_name_id(i), &mut sink, &mut name_memo);
                        structural_names.push((i as u32, name));
                    }
                }
                let mapped = crate::env::MappedModule::deferred(artifact.path.clone(), const_off, const_len, artifact.hash);
                let mapped_mod = meta.env.add_mapped_module(mapped);
                for (wf_idx, name) in wf_names {
                    meta.env.push_lazy_wf(name, mapped_mod, wf_idx, u);
                }
                for (struct_idx, name) in structural_names {
                    meta.env.push_lazy_structural(name, mapped_mod, struct_idx, u);
                }

                let mut forms = FxHashMap::default();
                for (key, form) in [("absent", Exported::Absent), ("axioms", Exported::Axiom)] {
                    for n in output.visibility[key].as_array().into_iter().flatten() {
                        forms.insert(crate::info::name(&mut meta.st.names, n), form);
                    }
                }
                for j in &output.partial_axioms {
                    let n = crate::info::name(&mut meta.st.names, j);
                    meta.root_kernels.sources.partial_axioms.push((u, wire_name(&meta.st.names, n)));
                }
                let unexposed: Vec<_> = const_entries.iter().filter_map(|&(idx, name, _)| {
                    (forms.get(&name) == Some(&Exported::Axiom) && sec.is_non_partial_def(idx as usize))
                        .then(|| wire_name(&meta.st.names, name))
                }).collect();
                if !unexposed.is_empty() {
                    meta.root_kernels.sources.unexposed_defs.insert(u, unexposed.clone().into());
                }

                let (u_loaded, u_visible) = {
                    let modules = meta.installed_modules().expect("installed modules");
                    (modules.loaded(u), modules.visible(u))
                };
                for (const_idx, name, lparams) in const_entries {
                    let form = forms.get(&name).copied().unwrap_or(Exported::AsIs);
                    if meta.loaded_copy_in(u, &u_loaded, &u_visible, name).is_some() {
                        let c = meta.env.decode_mapped_const(mapped_mod, const_idx, &meta.st);
                        if meta.adopt_const_for_module(u, &u_loaded, &u_visible, &c, form) {
                            continue;
                        }
                    }
                    meta.add_lazy_const_for_module(u, name, (mapped_mod, const_idx), lparams, form);
                }
                meta.on_demand_env_revision = Some(meta.env.revision());
                meta.env.leave(&walk);

                // Decode records for `import_root_environment` without touching the current module's `self.info`.
                let mut decoded_records = Vec::new();
                crate::record_bin::decode_each(&mut meta.st.names, |n| n, &records_bytes, |_, r| {
                    decoded_records.push(r);
                })
                .map_err(|e| format!("{mod_name}: decode records: {e}"))?;
                meta.on_demand_records.push((u, Arc::new(decoded_records)));
                crate::elab::lean_meta::drop_records(&mod_name);

                // Record kernel section for import-root kernels.
                let (expose_all, expose_private_of) = meta.installed_modules().expect("installed modules").body_visibility(u);
                let direct_imports: Vec<(u32, Hash)> = mod_imports
                    .iter()
                    .map(|&(j, _)| {
                        let kh = self.kernel_hash_of(meta, j)
                            .ok_or_else(|| format!("{mod_name}: missing kernel hash for import {}", self.module_name(j)))?;
                        Ok((j, kh))
                    })
                    .collect::<Result<_, String>>()?;
                let native = NativeModule {
                    index: u,
                    name: mod_name.clone(),
                    imports: direct_imports,
                    partial_axioms: Vec::new(),
                    expose_all,
                    expose_private_of,
                    unexposed_defs: unexposed.into(),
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
                meta.root_kernels.sources.imported.push((native, at, true));
                meta.installed_workspace.insert(u, art_hash);
                meta.on_demand_loaded.insert(u);
            }

            // Install Lean extension entries and IR directly into the active runtime.
            crate::elab::lean_meta::install_module_entries_in_rt(
                rt,
                &mod_name,
                &artifact,
                output.entries_immutable,
                output.cold_entries_immutable,
                output.cold_entries_exts,
                output.ir_immutable,
                output.ir_exts,
                output.ir_decls,
            )?;
            crate::elab::lean_meta::add_build_module(&mod_name);
        }
        Ok(())
    }
}
