//! Watchdog reference index, fuzzy symbol matching, and reference-based LSP handlers
//! (`textDocument/references`, `textDocument/prepareRename`, `textDocument/rename`,
//! `textDocument/prepareCallHierarchy`, `callHierarchy/incomingCalls`,
//! `callHierarchy/outgoingCalls`, `$/lean/prepareModuleHierarchy`,
//! `$/lean/moduleHierarchy/imports`, `$/lean/moduleHierarchy/importedBy`, `workspace/symbol`).
//!
//! Mirrors stock Lean (`Lean/Server/References.lean`, `Lean/Server/Watchdog.lean`,
//! `Lean/Data/FuzzyMatching.lean`) in native Rust, combining live worker `$/leap/moduleRefs`
//! with on-disk `.ilean` v6 indices for unopened modules.
use crate::lsp::protocol::*;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

const SYMBOL_KIND_CONSTANT: u8 = 14;

/// A single explicit import statement (matching `Lean.Lsp.ImportInfo`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct RawImportInfo {
    pub module: String,
    pub is_private: bool,
    pub is_all: bool,
    pub is_meta: bool,
}

/// Workspace module metadata supplied by the Lake `Plan` for unopened modules.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct WorkspaceModuleInfo {
    pub name: String,
    pub uri: String,
    pub direct_imports: Vec<RawImportInfo>,
}

/// Wire identifier inside `$/leap/moduleRefs` (matching `Lean.Lsp.RefIdent`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Deserialize)]
#[serde(tag = "kind")]
pub enum RefIdent {
    #[serde(rename = "c")]
    Const {
        #[serde(rename = "m")]
        module: String,
        #[serde(rename = "n")]
        name: String,
    },
    #[serde(rename = "f")]
    FVar {
        #[serde(rename = "m")]
        module: String,
        #[serde(rename = "i")]
        id: String,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct WireRefLoc {
    pub start_line: u32,
    pub start_char: u32,
    pub end_line: u32,
    pub end_char: u32,
    #[serde(default)]
    pub parent_decl: Option<String>,
}

impl WireRefLoc {
    fn to_ref_loc(&self) -> RefLocation {
        RefLocation {
            range: Range {
                start: Position { line: self.start_line, character: self.start_char },
                end: Position { line: self.end_line, character: self.end_char },
            },
            parent_decl: self.parent_decl.clone().filter(|s| !s.is_empty()),
        }
    }
}

#[derive(Clone, Debug, Deserialize)]
pub struct WireRefEntry {
    pub ident: RefIdent,
    #[serde(default)]
    pub definition: Option<WireRefLoc>,
    #[serde(default)]
    pub usages: Vec<WireRefLoc>,
}

/// Internal worker -> watchdog notification payload (`$/leap/moduleRefs`).
#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ModuleRefsNotification {
    pub version: i64,
    pub module: String,
    #[serde(default)]
    pub is_setup_failure: bool,
    #[serde(default)]
    pub direct_imports: Vec<RawImportInfo>,
    /// One per command, in order. Several can refer to the same identifier.
    pub parts: Vec<ModuleRefsPart>,
}

/// The references and declarations of one command.
#[derive(Clone, Debug, Deserialize)]
pub struct ModuleRefsPart {
    pub references: Vec<WireRefEntry>,
    pub decls: BTreeMap<String, [u32; 8]>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct RefLocation {
    range: Range,
    parent_decl: Option<String>,
}

#[derive(Clone, Debug)]
struct RefInfo {
    definition: Option<RefLocation>,
    usages: Vec<RefLocation>,
}

impl RefInfo {
    fn find_location(&self, pos: Position, include_stop: bool) -> Option<&RefLocation> {
        let contains = |r: Range| {
            r.start <= pos && if include_stop { pos <= r.end } else { pos < r.end }
        };
        if let Some(def) = &self.definition
            && contains(def.range)
        {
            return Some(def);
        }
        self.usages.iter().find(|loc| contains(loc.range))
    }

    fn contains(&self, pos: Position, include_stop: bool) -> bool {
        self.find_location(pos, include_stop).is_some()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct DeclInfo {
    range: Range,
    selection_range: Range,
}

impl DeclInfo {
    fn from_wire(a: [u32; 8]) -> Self {
        Self {
            range: Range {
                start: Position { line: a[0], character: a[1] },
                end: Position { line: a[2], character: a[3] },
            },
            selection_range: Range {
                start: Position { line: a[4], character: a[5] },
                end: Position { line: a[6], character: a[7] },
            },
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
enum ImportMetaKind {
    NonMeta,
    Meta,
    Full,
}

impl ImportMetaKind {
    fn collapse(self, other: Self) -> Self {
        match (self, other) {
            (Self::Full, _) | (_, Self::Full) => Self::Full,
            (Self::NonMeta, Self::Meta) | (Self::Meta, Self::NonMeta) => Self::Full,
            (Self::Meta, Self::Meta) => Self::Meta,
            (Self::NonMeta, Self::NonMeta) => Self::NonMeta,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ModuleImport {
    module: String,
    uri: String,
    is_all: bool,
    is_private: bool,
    meta_kind: ImportMetaKind,
}

fn collapse_identical_imports(imports: &[ModuleImport]) -> Option<ModuleImport> {
    let mut acc = imports.first()?.clone();
    for imp in &imports[1..] {
        if acc.module != imp.module || acc.uri != imp.uri {
            return None;
        }
        acc.is_all = acc.is_all || imp.is_all;
        acc.is_private = acc.is_private && imp.is_private;
        acc.meta_kind = acc.meta_kind.collapse(imp.meta_kind);
    }
    Some(acc)
}

struct WorkerModuleRefs {
    uri: String,
    version: i64,
    is_setup_failure: bool,
    direct_imports: Vec<RawImportInfo>,
    refs: BTreeMap<RefIdent, RefInfo>,
    decls: BTreeMap<String, DeclInfo>,
}

#[derive(Clone, Debug)]
struct ParentDecl {
    name: String,
    range: Range,
    selection_range: Range,
}

#[derive(Clone, Debug)]
struct DocumentRefInfo {
    uri: String,
    range: Range,
    module: String,
    parent_info: Option<ParentDecl>,
}

/// Deduplicated string pool (`u32` IDs; `0` = none, `id >= 1` indexes `strings[id - 1]`).
#[derive(Default)]
struct StrPool {
    strings: Vec<std::sync::Arc<str>>,
    index: FxHashMap<std::sync::Arc<str>, u32>,
}

impl StrPool {
    fn intern(&mut self, s: &str) -> u32 {
        if let Some(&id) = self.index.get(s) {
            return id;
        }
        let id = (self.strings.len() + 1) as u32;
        let arc: std::sync::Arc<str> = std::sync::Arc::from(s);
        self.strings.push(arc.clone());
        self.index.insert(arc, id);
        id
    }

    fn get_id(&self, s: &str) -> Option<u32> {
        self.index.get(s).copied()
    }

    fn get(&self, id: u32) -> Option<&str> {
        id.checked_sub(1).and_then(|i| self.strings.get(i as usize)).map(AsRef::as_ref)
    }
}

#[derive(Clone, Copy, Debug)]
struct CompactRefLoc {
    range: Range,
    /// `0` = no parent declaration, else 1-based ID in `ReferenceIndex::pool`.
    parent_decl: u32,
}

#[derive(Clone, Debug)]
struct CompactRefEntry {
    module: u32,
    name: u32,
    definition: Option<CompactRefLoc>,
    usages: Box<[CompactRefLoc]>,
}

struct CompactIleanModule {
    path: PathBuf,
    direct_imports: Box<[RawImportInfo]>,
    /// Sorted by `(module, name)` for O(log n) lookup without per-entry tree-node overhead.
    refs: Box<[CompactRefEntry]>,
    /// Sorted by `name` ID for O(log n) lookup.
    decls: Box<[(u32, DeclInfo)]>,
}

/// Unopened-module references parsed from an `.ilean` v6 file on disk before interning into
/// [`ReferenceIndex`].
#[derive(Clone, Debug)]
pub struct IleanModule {
    pub module: String,
    pub path: PathBuf,
    direct_imports: Vec<RawImportInfo>,
    refs: Vec<(String, String, RefInfo)>,
    decls: Vec<(String, DeclInfo)>,
}

/// Watchdog-side reference & module-hierarchy index.
#[derive(Default)]
pub struct ReferenceIndex {
    /// Open document URI -> Lean module name (`Watchdog.fileWorkerMods`).
    uri_to_module: FxHashMap<String, String>,
    /// Open file workers' live references, keyed by module name.
    workers: BTreeMap<String, WorkerModuleRefs>,
    /// Interned strings shared across all loaded `.ilean` modules.
    pool: StrPool,
    /// Unopened modules' references, keyed by module name: of the last build of each, stock's or leap's.
    ileans: BTreeMap<String, CompactIleanModule>,
    /// The `.ilean` file of stock's build of each module that has one.
    stock: FxHashMap<String, PathBuf>,
    /// Counts the changes of those files. One can make stock's build the last one of a module, or leap's again.
    stock_epoch: u64,
    /// The `.ilean` files that the client has told of, each with the epoch since then: a scan of the directories that began before has an
    /// earlier state of them.
    notified: FxHashMap<PathBuf, u64>,
    /// Whether the initial background `.ilean` scan has completed.
    ileans_loaded: bool,
    /// Workspace modules learned from Lake `Plan`s, keyed by module name.
    workspace_modules: BTreeMap<String, WorkspaceModuleInfo>,
    /// Cached explicit imports parsed on demand from source files (e.g. Lean core modules).
    source_imports_cache: FxHashMap<String, Vec<RawImportInfo>>,
    /// Source search directories (workspace roots + toolchain `src/lean`), in search order.
    src_search_paths: Vec<PathBuf>,
    /// Search directories holding `.ilean` files (for `workspace/didChangeWatchedFiles`).
    ilean_dirs: Vec<PathBuf>,
    /// Those of them that were not there when they were last read: stock makes one with its first build.
    absent_ilean_dirs: FxHashSet<PathBuf>,
    /// leap's builds of the projects, whose modules' references are in their artifacts.
    builds: Vec<Build>,
    /// Latest finalized document version per open URI (for `$/lean/waitForILeans`).
    finalized_versions: FxHashMap<String, i64>,
}

impl ReferenceIndex {
    pub fn register_worker(
        &mut self,
        uri: &str,
        module_name: &str,
        src_search_path: &str,
        workspace_modules: &[WorkspaceModuleInfo],
    ) {
        self.add_src_search_path(src_search_path);
        self.add_workspace_modules(workspace_modules);
        if let Some(old_mod) = self.uri_to_module.insert(uri.to_owned(), module_name.to_owned())
            && old_mod != module_name
        {
            self.workers.remove(&old_mod);
        }
        self.finalized_versions.remove(uri);
    }

    /// Learn workspace modules from a Lake `Plan` (a worker's, or the whole workspace's).
    pub fn add_workspace_modules(&mut self, workspace_modules: &[WorkspaceModuleInfo]) {
        for wm in workspace_modules {
            self.workspace_modules.insert(wm.name.clone(), wm.clone());
        }
    }

    pub fn add_src_search_dirs(&mut self, dirs: impl IntoIterator<Item = PathBuf>) {
        for p in dirs {
            if !p.as_os_str().is_empty() && !self.src_search_paths.contains(&p) {
                self.src_search_paths.push(p);
            }
        }
    }

    /// Record `.ilean` search directories, and give those of them that the index has yet to read: new ones, and ones that were not there before.
    pub fn add_ilean_dirs(&mut self, dirs: impl IntoIterator<Item = PathBuf>) -> Vec<PathBuf> {
        let mut unread = Vec::new();
        for p in dirs {
            if p.as_os_str().is_empty() { continue; }
            let dir = normalize_ilean_path(&p);
            let is_new = !self.ilean_dirs.contains(&dir);
            if is_new { self.ilean_dirs.push(dir.clone()); }
            if !dir.is_dir() {
                self.absent_ilean_dirs.insert(dir);
            } else if self.absent_ilean_dirs.remove(&dir) || is_new {
                unread.push(dir);
            }
        }
        unread
    }

    /// Whether `path` lies inside one of the known `.ilean` search directories (matching stock's
    /// `searchModuleNameOfFileName path oleanSearchPath` check in `handleDidChangeWatchedFiles`).
    pub fn is_ilean_in_search_path(&self, path: &Path) -> bool {
        let norm = normalize_ilean_path(path);
        self.ilean_dirs.iter().any(|dir| norm.starts_with(dir))
    }

    /// The `.ilean` file `path` has the references `now`, or is gone or not to be read.
    pub fn ilean_changed(&mut self, path: &Path, now: Option<IleanModule>) {
        let norm = normalize_ilean_path(path);
        self.stock.retain(|_, p| *p != norm);
        self.ileans.retain(|_, m| m.path != norm);
        self.add_ileans(now.into_iter().collect());
        self.notified.insert(norm, self.stock_epoch);
    }

    /// What a scan of the directories begins with, which gives it back with what it has read ([`ReferenceIndex::add_scanned`]).
    pub fn begin_scan(&self) -> u64 { self.stock_epoch }

    /// Take the modules of a scan that began at the epoch `began`, but those of files that have changed since.
    pub fn add_scanned(&mut self, began: u64, mut modules: Vec<IleanModule>) {
        modules.retain(|m| self.notified.get(&m.path).is_none_or(|told| *told <= began));
        self.add_ileans(modules);
    }

    /// Know of stock's builds of `modules`, and take the references of those of which it is the last build.
    fn add_ileans(&mut self, modules: Vec<IleanModule>) {
        for m in &modules { self.stock.insert(m.module.clone(), m.path.clone()); }
        self.stock_epoch += 1;
        self.insert(modules.into_iter().filter(|m| !self.builds.iter().any(|b| b.modules.contains_key(&m.module))).collect());
    }

    fn insert(&mut self, modules: Vec<IleanModule>) {
        for m in modules {
            let mut refs: Vec<CompactRefEntry> = Vec::with_capacity(m.refs.len());
            for (ref_mod, ref_name, info) in m.refs {
                let module = self.pool.intern(&ref_mod);
                let name = self.pool.intern(&ref_name);
                let definition = info.definition.map(|loc| CompactRefLoc {
                    range: loc.range,
                    parent_decl: loc.parent_decl.as_deref().map_or(0, |p| self.pool.intern(p)),
                });
                let usages: Box<[CompactRefLoc]> = info
                    .usages
                    .into_iter()
                    .map(|loc| CompactRefLoc {
                        range: loc.range,
                        parent_decl: loc.parent_decl.as_deref().map_or(0, |p| self.pool.intern(p)),
                    })
                    .collect();
                refs.push(CompactRefEntry { module, name, definition, usages });
            }
            refs.sort_unstable_by_key(|e| (e.module, e.name));
            refs.dedup_by_key(|e| (e.module, e.name));
            let mut decls: Vec<(u32, DeclInfo)> = m
                .decls
                .into_iter()
                .map(|(k, v)| (self.pool.intern(&k), v))
                .collect();
            decls.sort_unstable_by_key(|&(id, _)| id);
            self.ileans.insert(
                m.module,
                CompactIleanModule {
                    path: m.path,
                    direct_imports: m.direct_imports.into_boxed_slice(),
                    refs: refs.into_boxed_slice(),
                    decls: decls.into_boxed_slice(),
                },
            );
        }
    }

    /// Know of leap's build in the set directory `set`, whose references [`ReferenceIndex::update_build`] adds. Gives
    /// whether it is new.
    pub fn add_build(&mut self, set: PathBuf) -> bool {
        if self.builds.iter().any(|b| b.set == set) { return false; }
        self.builds.push(Build::new(set));
        true
    }

    /// leap's builds of which more has been downloaded since the index read them, each given once until its
    /// [`ReferenceIndex::update_build`], or again with `is_urgent`.
    pub fn completed_builds(&mut self, is_urgent: bool) -> Vec<Build> {
        let mut completed = Vec::new();
        for build in &mut self.builds {
            if (is_urgent || !build.is_loading) && build.waiting.iter().any(|(hash, len)| stored_len(hash) != *len) {
                build.is_loading = true;
                completed.push(build.clone());
            }
        }
        completed
    }

    /// leap's builds that are others now than those the index has, and all when stock's have changed.
    pub fn changed_builds(&self) -> Vec<Build> {
        self.builds.iter().filter(|b| b.stock_epoch != self.stock_epoch || crate::build::found::stamp(&b.set) != b.stamp)
            .map(|b| Build { stock_epoch: self.stock_epoch, ..b.clone() }).collect()
    }

    /// Take the references of `update`: of the modules that leap built since the index last read the build, and of those that stock did. What
    /// neither has any more goes.
    pub fn update_build(&mut self, update: BuildUpdate) {
        let store = update.build.set.join("artifacts");
        // The index may have taken another read since that one started: what this one left out as known may be known no more.
        let Some(build) = self.builds.iter_mut().find(|b| b.set == update.build.set && b.revision == update.build.revision) else { return };
        let before = std::mem::replace(build, update.build);
        build.revision += 1;
        let mut stock = Vec::new();
        for module in before.modules.iter().filter(|&(module, hash)| build.modules.get(module) != Some(hash)).map(|(module, _)| module) {
            if !self.ileans.get(module).is_some_and(|m| m.path.starts_with(&store)) { continue; }
            self.ileans.remove(module);
            if !build.modules.contains_key(module) && let Some(ilean) = build.later.get(module).or_else(|| self.stock.get(module)) { stock.push(ilean.clone()); }
        }
        // The index may have had no other build of these.
        stock.extend(build.later.iter().filter(|(module, _)| !before.later.contains_key(*module) && !self.ileans.contains_key(*module)).map(|(_, ilean)| ilean.clone()));
        stock.sort_unstable();
        stock.dedup();
        self.insert(update.changed);
        let stock = crate::build::par::map(&stock, |ilean| parse_ilean_file(ilean));
        for m in stock.iter().flatten() { self.stock.insert(m.module.clone(), m.path.clone()); }
        self.insert(stock.into_iter().flatten().collect());
    }

    pub fn mark_ileans_loaded(&mut self) {
        self.ileans_loaded = true;
    }

    pub fn ileans_loaded(&self) -> bool {
        self.ileans_loaded
    }

    pub fn remove_worker(&mut self, uri: &str) {
        self.finalized_versions.remove(uri);
        if let Some(mod_name) = self.uri_to_module.remove(uri) {
            self.workers.remove(&mod_name);
        }
    }

    pub fn clear(&mut self) {
        self.uri_to_module.clear();
        self.workers.clear();
        self.finalized_versions.clear();
    }

    pub fn update_worker_refs(&mut self, uri: &str, payload: ModuleRefsNotification) {
        let mod_name = if !payload.module.is_empty() {
            payload.module
        } else if let Some(m) = self.uri_to_module.get(uri) {
            m.clone()
        } else {
            return;
        };
        if let Some(existing) = self.workers.get(&mod_name)
            && payload.version < existing.version
        {
            return;
        }
        let mut refs = BTreeMap::<RefIdent, RefInfo>::new();
        let mut decls = BTreeMap::new();
        for part in payload.parts {
            for entry in part.references {
                let info = refs.entry(entry.ident).or_insert_with(|| RefInfo { definition: None, usages: Vec::new() });
                if info.definition.is_none() {
                    info.definition = entry.definition.map(|d| d.to_ref_loc());
                }
                info.usages.extend(entry.usages.iter().map(WireRefLoc::to_ref_loc));
            }
            decls.extend(part.decls.into_iter().map(|(k, v)| (k, DeclInfo::from_wire(v))));
        }
        self.uri_to_module.insert(uri.to_owned(), mod_name.clone());
        self.workers.insert(
            mod_name,
            WorkerModuleRefs {
                uri: uri.to_owned(),
                version: payload.version,
                is_setup_failure: payload.is_setup_failure,
                direct_imports: payload.direct_imports,
                refs,
                decls,
            },
        );
        self.finalized_versions.insert(uri.to_owned(), payload.version);
    }

    pub fn finalized_version(&self, uri: &str) -> Option<i64> {
        self.finalized_versions.get(uri).copied()
    }

    pub fn has_open_worker(&self, uri: &str) -> bool {
        self.uri_to_module.contains_key(uri)
    }

    fn add_src_search_path(&mut self, path_list: &str) {
        for raw in path_list.split(':').filter(|s| !s.is_empty()) {
            let p = PathBuf::from(raw);
            if !self.src_search_paths.contains(&p) {
                self.src_search_paths.push(p);
            }
        }
    }

    fn module_for_uri(&self, uri: &str) -> Option<&str> {
        self.uri_to_module.get(uri).map(String::as_str)
    }

    fn document_uri_from_module(&self, mod_name: &str) -> Option<String> {
        if let Some(rest) = mod_name.strip_prefix("external:") {
            return Some(rest.to_owned());
        }
        if let Some(w) = self.workers.get(mod_name) {
            return Some(w.uri.clone());
        }
        if let Some(wm) = self.workspace_modules.get(mod_name) {
            return Some(wm.uri.clone());
        }
        let rel = crate::name::module_file(mod_name, "lean");
        for dir in &self.src_search_paths {
            let candidate = dir.join(&rel);
            if candidate.is_file() {
                let canon = candidate.canonicalize().unwrap_or(candidate);
                return Some(path_to_uri(&canon));
            }
        }
        None
    }

    fn convert_import_infos(&self, infos: &[RawImportInfo]) -> Vec<ModuleImport> {
        infos
            .iter()
            .filter_map(|i| {
                let uri = self.document_uri_from_module(&i.module)?;
                Some(ModuleImport {
                    module: i.module.clone(),
                    uri,
                    is_all: i.is_all,
                    is_private: i.is_private,
                    meta_kind: if i.is_meta { ImportMetaKind::Meta } else { ImportMetaKind::NonMeta },
                })
            })
            .collect()
    }

    fn raw_direct_imports_for(&mut self, mod_name: &str) -> Vec<RawImportInfo> {
        if let Some(w) = self.workers.get(mod_name)
            && !w.is_setup_failure
        {
            return w.direct_imports.clone();
        }
        if let Some(il) = self.ileans.get(mod_name) {
            return il.direct_imports.to_vec();
        }
        if let Some(wm) = self.workspace_modules.get(mod_name) {
            return wm.direct_imports.clone();
        }
        if let Some(cached) = self.source_imports_cache.get(mod_name) {
            return cached.clone();
        }
        let parsed = self
            .document_uri_from_module(mod_name)
            .and_then(|u| uri_to_path(&u))
            .and_then(|p| parse_explicit_imports_from_file(&p))
            .unwrap_or_default();
        self.source_imports_cache.insert(mod_name.to_owned(), parsed.clone());
        parsed
    }

    fn find_at(&self, module: &str, pos: Position, include_stop: bool) -> Vec<RefIdent> {
        let Some(w) = self.workers.get(module) else {
            return Vec::new();
        };
        if w.is_setup_failure {
            return Vec::new();
        }
        w.refs
            .iter()
            .filter_map(|(ident, info)| info.contains(pos, include_stop).then(|| ident.clone()))
            .collect()
    }

    fn find_range(&self, module: &str, pos: Position, include_stop: bool) -> Option<Range> {
        let w = self.workers.get(module)?;
        if w.is_setup_failure {
            return None;
        }
        for info in w.refs.values() {
            if let Some(loc) = info.find_location(pos, include_stop) {
                return Some(loc.range);
            }
        }
        None
    }

    fn has_live_worker(&self, mod_name: &str) -> bool {
        self.workers.get(mod_name).is_some_and(|w| !w.is_setup_failure)
    }

    fn parent_decl_of(decls: &BTreeMap<String, DeclInfo>, parent_name: Option<&str>) -> Option<ParentDecl> {
        let name = parent_name?;
        let d = decls.get(name)?;
        Some(ParentDecl {
            name: name.to_owned(),
            range: d.range,
            selection_range: d.selection_range,
        })
    }

    fn compact_parent_decl_of(&self, decls: &[(u32, DeclInfo)], parent_id: u32) -> Option<ParentDecl> {
        if parent_id == 0 {
            return None;
        }
        let idx = decls.binary_search_by_key(&parent_id, |&(id, _)| id).ok()?;
        let d = decls[idx].1;
        let name = self.pool.get(parent_id)?;
        Some(ParentDecl {
            name: name.to_owned(),
            range: d.range,
            selection_range: d.selection_range,
        })
    }

    fn referring_to(&self, ident: &RefIdent, include_definition: bool) -> Vec<DocumentRefInfo> {
        let mut out = Vec::new();
        match ident {
            RefIdent::Const { module: target_mod, name: target_name } => {
                for (mod_name, w) in &self.workers {
                    if w.is_setup_failure {
                        continue;
                    }
                    if let Some(info) = w.refs.get(ident) {
                        if include_definition
                            && let Some(loc) = &info.definition
                        {
                            out.push(DocumentRefInfo {
                                uri: w.uri.clone(),
                                range: loc.range,
                                module: mod_name.clone(),
                                parent_info: Self::parent_decl_of(&w.decls, loc.parent_decl.as_deref()),
                            });
                        }
                        for loc in &info.usages {
                            out.push(DocumentRefInfo {
                                uri: w.uri.clone(),
                                range: loc.range,
                                module: mod_name.clone(),
                                parent_info: Self::parent_decl_of(&w.decls, loc.parent_decl.as_deref()),
                            });
                        }
                    }
                }
                if let (Some(mod_id), Some(name_id)) =
                    (self.pool.get_id(target_mod), self.pool.get_id(target_name))
                {
                    let key = (mod_id, name_id);
                    for (mod_name, il) in &self.ileans {
                        if self.has_live_worker(mod_name) {
                            continue;
                        }
                        let Ok(idx) = il.refs.binary_search_by_key(&key, |e| (e.module, e.name)) else {
                            continue;
                        };
                        let Some(uri) = self.document_uri_from_module(mod_name) else {
                            continue;
                        };
                        let entry = &il.refs[idx];
                        if include_definition
                            && let Some(loc) = entry.definition
                        {
                            out.push(DocumentRefInfo {
                                uri: uri.clone(),
                                range: loc.range,
                                module: mod_name.clone(),
                                parent_info: self.compact_parent_decl_of(&il.decls, loc.parent_decl),
                            });
                        }
                        for loc in &entry.usages {
                            out.push(DocumentRefInfo {
                                uri: uri.clone(),
                                range: loc.range,
                                module: mod_name.clone(),
                                parent_info: self.compact_parent_decl_of(&il.decls, loc.parent_decl),
                            });
                        }
                    }
                }
            }
            RefIdent::FVar { module, .. } => {
                if let Some((mod_name, w)) = self.workers.get_key_value(module)
                    && !w.is_setup_failure
                    && let Some(info) = w.refs.get(ident)
                {
                    if include_definition
                        && let Some(loc) = &info.definition
                    {
                        out.push(DocumentRefInfo {
                            uri: w.uri.clone(),
                            range: loc.range,
                            module: mod_name.clone(),
                            parent_info: Self::parent_decl_of(&w.decls, loc.parent_decl.as_deref()),
                        });
                    }
                    for loc in &info.usages {
                        out.push(DocumentRefInfo {
                            uri: w.uri.clone(),
                            range: loc.range,
                            module: mod_name.clone(),
                            parent_info: Self::parent_decl_of(&w.decls, loc.parent_decl.as_deref()),
                        });
                    }
                }
            }
        }
        out
    }

    fn definition_of(&self, ident: &RefIdent) -> Option<DocumentRefInfo> {
        match ident {
            RefIdent::Const { module: target_mod, name: target_name } => {
                for (mod_name, w) in &self.workers {
                    if w.is_setup_failure {
                        continue;
                    }
                    if let Some(info) = w.refs.get(ident)
                        && let Some(loc) = &info.definition
                    {
                        return Some(DocumentRefInfo {
                            uri: w.uri.clone(),
                            range: loc.range,
                            module: mod_name.clone(),
                            parent_info: Self::parent_decl_of(&w.decls, loc.parent_decl.as_deref()),
                        });
                    }
                }
                let mod_id = self.pool.get_id(target_mod)?;
                let name_id = self.pool.get_id(target_name)?;
                let key = (mod_id, name_id);
                for (mod_name, il) in &self.ileans {
                    if self.has_live_worker(mod_name) {
                        continue;
                    }
                    let Ok(idx) = il.refs.binary_search_by_key(&key, |e| (e.module, e.name)) else {
                        continue;
                    };
                    let Some(loc) = il.refs[idx].definition else {
                        continue;
                    };
                    let Some(uri) = self.document_uri_from_module(mod_name) else {
                        continue;
                    };
                    return Some(DocumentRefInfo {
                        uri,
                        range: loc.range,
                        module: mod_name.clone(),
                        parent_info: self.compact_parent_decl_of(&il.decls, loc.parent_decl),
                    });
                }
                None
            }
            RefIdent::FVar { module, .. } => {
                let (mod_name, w) = self.workers.get_key_value(module)?;
                if w.is_setup_failure {
                    return None;
                }
                let loc = w.refs.get(ident)?.definition.as_ref()?;
                Some(DocumentRefInfo {
                    uri: w.uri.clone(),
                    range: loc.range,
                    module: mod_name.clone(),
                    parent_info: Self::parent_decl_of(&w.decls, loc.parent_decl.as_deref()),
                })
            }
        }
    }

    fn call_hierarchy_item_of(&self, ident: &RefIdent) -> Option<CallHierarchyItem> {
        let def = self.definition_of(ident)?;
        match ident {
            RefIdent::Const { module, name } => {
                let label = private_to_user_name(name);
                Some(CallHierarchyItem {
                    name: label,
                    kind: SYMBOL_KIND_CONSTANT,
                    uri: def.uri,
                    range: def.range,
                    selection_range: def.range,
                    data: Some(json!({ "module": module, "name": name })),
                })
            }
            RefIdent::FVar { .. } => {
                let parent = def.parent_info?;
                let label = private_to_user_name(&parent.name);
                Some(CallHierarchyItem {
                    name: label,
                    kind: SYMBOL_KIND_CONSTANT,
                    uri: def.uri,
                    range: parent.range,
                    selection_range: parent.selection_range,
                    data: Some(json!({ "module": def.module, "name": parent.name })),
                })
            }
        }
    }

    // -------------------------------------------------------------------------
    // Public LSP Request Handlers (mirroring stock `Watchdog.lean`)
    // -------------------------------------------------------------------------

    /// Port of `Watchdog.bendLocationLinks`: updates `LeanLocationLink` target ranges from the
    /// live reference index, strips internal `ident`/`isDefault` fields, and falls back to
    /// reference-based definition lookup when all links are fallback/default (including empty,
    /// e.g. for `FVarAliasInfo` binders such as `induction ... generalizing`).
    pub fn bend_location_links(&self, uri: &str, pos: Position, links: Value) -> Value {
        let Value::Array(arr) = links else {
            return links;
        };
        let mut all_default = true;
        let mut out = Vec::with_capacity(arr.len());
        for mut item in arr {
            if let Value::Object(ref mut map) = item {
                let is_default = map.remove("isDefault").and_then(|v| v.as_bool()).unwrap_or(false);
                if !is_default {
                    all_default = false;
                }
                if let Some(ident_val) = map.remove("ident")
                    && let Some(ident_obj) = ident_val.as_object()
                    && let (Some(module), Some(decl)) = (
                        ident_obj.get("module").and_then(Value::as_str),
                        ident_obj.get("decl").and_then(Value::as_str),
                    )
                    && let Some(def) = self.definition_of(&RefIdent::Const {
                        module: module.to_owned(),
                        name: decl.to_owned(),
                    })
                {
                    let range_val = serde_json::to_value(def.range).expect("serialize Range");
                    map.insert("targetUri".into(), Value::String(def.uri));
                    map.insert("targetRange".into(), range_val.clone());
                    map.insert("targetSelectionRange".into(), range_val);
                }
            } else {
                all_default = false;
            }
            out.push(item);
        }
        if all_default && let Some(module) = self.module_for_uri(uri) {
            let mut defs = Vec::new();
            for ident in self.find_at(module, pos, true) {
                if let Some(def) = self.definition_of(&ident) {
                    defs.push(Location { uri: def.uri, range: def.range });
                }
            }
            if !defs.is_empty() {
                return json!(defs);
            }
        }
        Value::Array(out)
    }

    pub fn handle_references(&self, params: ReferenceParams) -> Value {
        let Some(module) = self.module_for_uri(&params.text_document.uri) else {
            return json!([]);
        };
        let mut locations = Vec::new();
        for ident in self.find_at(module, params.position, true) {
            for r in self.referring_to(&ident, params.context.include_declaration) {
                locations.push(Location { uri: r.uri, range: r.range });
            }
        }
        serde_json::to_value(locations).expect("serialize Locations")
    }

    pub fn handle_prepare_rename(&self, params: PrepareRenameParams) -> Value {
        let Some(module) = self.module_for_uri(&params.text_document.uri) else {
            return Value::Null;
        };
        match self.find_range(module, params.position, true) {
            Some(range) => serde_json::to_value(range).expect("serialize Range"),
            None => Value::Null,
        }
    }

    pub fn handle_rename(&self, params: RenameParams) -> Result<Value, String> {
        if !is_valid_lean_name(&params.new_name) {
            return Err(format!("Can't rename: `{}` is not an identifier", params.new_name));
        }
        let Some(module) = self.module_for_uri(&params.text_document.uri) else {
            return Ok(json!({ "changes": {} }));
        };
        let mut by_uri: BTreeMap<String, BTreeMap<Position, Position>> = BTreeMap::new();
        for ident in self.find_at(module, params.position, true) {
            for r in self.referring_to(&ident, true) {
                by_uri
                    .entry(r.uri)
                    .or_default()
                    .insert(r.range.start, r.range.end);
            }
        }
        let mut changes: BTreeMap<String, Vec<TextEdit>> = BTreeMap::new();
        for (uri, ranges) in by_uri {
            let mut last = Position { line: 0, character: 0 };
            let mut edits = Vec::new();
            for (start, end) in ranges {
                if last <= start {
                    edits.push(TextEdit {
                        range: Range { start, end },
                        new_text: params.new_name.clone(),
                    });
                    last = end;
                }
            }
            changes.insert(uri, edits);
        }
        Ok(json!({ "changes": changes }))
    }

    pub fn handle_prepare_call_hierarchy(&self, params: CallHierarchyPrepareParams) -> Value {
        let Some(module) = self.module_for_uri(&params.text_document.uri) else {
            return json!([]);
        };
        let mut items: Vec<CallHierarchyItem> = self
            .find_at(module, params.position, true)
            .into_iter()
            .filter_map(|ident| self.call_hierarchy_item_of(&ident))
            .collect();
        items.sort_by(|a, b| a.name.cmp(&b.name));
        serde_json::to_value(items).expect("serialize CallHierarchyItem[]")
    }

    pub fn handle_call_hierarchy_incoming(&self, params: CallHierarchyIncomingCallsParams) -> Value {
        let Some(item_data) = params
            .item
            .data
            .as_ref()
            .and_then(|d| serde_json::from_value::<CallHierarchyItemData>(d.clone()).ok())
        else {
            return json!([]);
        };
        let ident = RefIdent::Const { module: item_data.module, name: item_data.name };
        let mut grouped: Vec<(CallHierarchyItem, Vec<Range>)> = Vec::new();
        for r in self.referring_to(&ident, false) {
            let (parent_name, parent_range, parent_sel) = match r.parent_info {
                Some(p) => (p.name, p.range, p.selection_range),
                None => ("[anonymous]".to_owned(), r.range, r.range),
            };
            let label = private_to_user_name(&parent_name);
            let from = CallHierarchyItem {
                name: label,
                kind: SYMBOL_KIND_CONSTANT,
                uri: r.uri,
                range: parent_range,
                selection_range: parent_sel,
                data: Some(json!({ "module": r.module, "name": parent_name })),
            };
            if let Some((_, ranges)) = grouped.iter_mut().find(|(k, _)| *k == from) {
                ranges.push(r.range);
            } else {
                grouped.push((from, vec![r.range]));
            }
        }
        grouped.sort_by(|(a, _), (b, _)| a.name.cmp(&b.name));
        let calls: Vec<CallHierarchyIncomingCall> = grouped
            .into_iter()
            .map(|(from, from_ranges)| CallHierarchyIncomingCall { from, from_ranges })
            .collect();
        serde_json::to_value(calls).expect("serialize CallHierarchyIncomingCall[]")
    }

    pub fn handle_call_hierarchy_outgoing(&self, params: CallHierarchyOutgoingCallsParams) -> Value {
        let Some(item_data) = params
            .item
            .data
            .as_ref()
            .and_then(|d| serde_json::from_value::<CallHierarchyItemData>(d.clone()).ok())
        else {
            return json!([]);
        };
        let mut grouped: Vec<(CallHierarchyItem, Vec<Range>)> = Vec::new();
        if let Some(w) = self.workers.get(&item_data.module)
            && !w.is_setup_failure
        {
            for (ident, info) in &w.refs {
                let outgoing_ranges: Vec<Range> = info
                    .usages
                    .iter()
                    .filter(|u| u.parent_decl.as_deref() == Some(item_data.name.as_str()))
                    .map(|u| u.range)
                    .collect();
                if outgoing_ranges.is_empty() {
                    continue;
                }
                let Some(target) = self.call_hierarchy_item_of(ident) else {
                    continue;
                };
                if target.name == params.item.name {
                    continue;
                }
                if let Some((_, ranges)) = grouped.iter_mut().find(|(k, _)| *k == target) {
                    ranges.extend(outgoing_ranges);
                } else {
                    grouped.push((target, outgoing_ranges));
                }
            }
        } else if let Some(il) = self.ileans.get(&item_data.module)
            && let Some(parent_id) = self.pool.get_id(&item_data.name)
        {
            for entry in &il.refs {
                let outgoing_ranges: Vec<Range> = entry
                    .usages
                    .iter()
                    .filter(|u| u.parent_decl == parent_id)
                    .map(|u| u.range)
                    .collect();
                if outgoing_ranges.is_empty() {
                    continue;
                }
                let (Some(m), Some(n)) = (self.pool.get(entry.module), self.pool.get(entry.name)) else {
                    continue;
                };
                let ident = RefIdent::Const { module: m.to_owned(), name: n.to_owned() };
                let Some(target) = self.call_hierarchy_item_of(&ident) else {
                    continue;
                };
                if target.name == params.item.name {
                    continue;
                }
                if let Some((_, ranges)) = grouped.iter_mut().find(|(k, _)| *k == target) {
                    ranges.extend(outgoing_ranges);
                } else {
                    grouped.push((target, outgoing_ranges));
                }
            }
        } else {
            return json!([]);
        }
        grouped.sort_by(|(a, _), (b, _)| a.name.cmp(&b.name));
        let calls: Vec<CallHierarchyOutgoingCall> = grouped
            .into_iter()
            .map(|(to, from_ranges)| CallHierarchyOutgoingCall { to, from_ranges })
            .collect();
        serde_json::to_value(calls).expect("serialize CallHierarchyOutgoingCall[]")
    }

    pub fn handle_prepare_module_hierarchy(&self, params: LeanPrepareModuleHierarchyParams) -> Value {
        let uri = params.text_document.uri;
        let Some(module) = self.module_for_uri(&uri) else {
            return Value::Null;
        };
        serde_json::to_value(LeanModule {
            name: module.to_owned(),
            uri,
            data: None,
        })
        .expect("serialize LeanModule")
    }

    pub fn handle_module_hierarchy_imports(&mut self, params: LeanModuleHierarchyImportsParams) -> Value {
        let raw_imports = self.raw_direct_imports_for(&params.module.name);
        let converted = self.convert_import_infos(&raw_imports);
        let mut by_mod: BTreeMap<String, Vec<ModuleImport>> = BTreeMap::new();
        for imp in converted {
            by_mod.entry(imp.module.clone()).or_default().push(imp);
        }
        let mut out: Vec<LeanImport> = by_mod
            .into_values()
            .filter_map(|group| collapse_identical_imports(&group))
            .map(|i| LeanImport {
                module: LeanModule { name: i.module, uri: i.uri, data: None },
                kind: LeanImportKind {
                    is_private: i.is_private,
                    is_all: i.is_all,
                    meta_kind: i.meta_kind,
                },
            })
            .collect();
        out.sort_by(|a, b| a.module.name.cmp(&b.module.name));
        serde_json::to_value(out).expect("serialize LeanImport[]")
    }

    pub fn handle_module_hierarchy_imported_by(&self, params: LeanModuleHierarchyImportedByParams) -> Value {
        let target = params.module.name.as_str();
        let mut seen: FxHashSet<String> = FxHashSet::default();
        let mut out: Vec<LeanImport> = Vec::new();

        // Active workers take precedence over workspace Plan entries.
        for (mod_name, w) in &self.workers {
            if w.is_setup_failure {
                continue;
            }
            seen.insert(mod_name.clone());
            let matching: Vec<ModuleImport> = self
                .convert_import_infos(&w.direct_imports)
                .into_iter()
                .filter(|i| i.module == target)
                .collect();
            if let Some(collapsed) = collapse_identical_imports(&matching) {
                out.push(LeanImport {
                    module: LeanModule { name: mod_name.clone(), uri: w.uri.clone(), data: None },
                    kind: LeanImportKind {
                        is_private: collapsed.is_private,
                        is_all: collapsed.is_all,
                        meta_kind: collapsed.meta_kind,
                    },
                });
            }
        }
        for (mod_name, il) in &self.ileans {
            if seen.contains(mod_name) {
                continue;
            }
            let Some(uri) = self.document_uri_from_module(mod_name) else { continue };
            seen.insert(mod_name.clone());
            let matching: Vec<ModuleImport> = self
                .convert_import_infos(&il.direct_imports)
                .into_iter()
                .filter(|i| i.module == target)
                .collect();
            if let Some(collapsed) = collapse_identical_imports(&matching) {
                out.push(LeanImport {
                    module: LeanModule { name: mod_name.clone(), uri, data: None },
                    kind: LeanImportKind {
                        is_private: collapsed.is_private,
                        is_all: collapsed.is_all,
                        meta_kind: collapsed.meta_kind,
                    },
                });
            }
        }
        for (mod_name, wm) in &self.workspace_modules {
            if seen.contains(mod_name) {
                continue;
            }
            let matching: Vec<ModuleImport> = self
                .convert_import_infos(&wm.direct_imports)
                .into_iter()
                .filter(|i| i.module == target)
                .collect();
            if let Some(collapsed) = collapse_identical_imports(&matching) {
                out.push(LeanImport {
                    module: LeanModule { name: mod_name.clone(), uri: wm.uri.clone(), data: None },
                    kind: LeanImportKind {
                        is_private: collapsed.is_private,
                        is_all: collapsed.is_all,
                        meta_kind: collapsed.meta_kind,
                    },
                });
            }
        }
        out.sort_by(|a, b| a.module.name.cmp(&b.module.name));
        serde_json::to_value(out).expect("serialize LeanImport[]")
    }

    pub fn handle_workspace_symbol(&self, params: WorkspaceSymbolParams) -> Value {
        if params.query.is_empty() {
            return json!([]);
        }
        let mut matched: Vec<(String, f64, Location)> = Vec::new();
        for w in self.workers.values() {
            if w.is_setup_failure {
                continue;
            }
            for (ident, info) in &w.refs {
                let (RefIdent::Const { name, .. }, Some(loc)) = (ident, &info.definition) else {
                    continue;
                };
                let user = private_to_user_name(name);
                if let Some(score) = fuzzy_match_score_with_threshold(&params.query, &user, 0.1) {
                    matched.push((user, score, Location { uri: w.uri.clone(), range: loc.range }));
                }
            }
        }
        for (mod_name, il) in &self.ileans {
            if self.has_live_worker(mod_name) {
                continue;
            }
            let mut cached_uri: Option<Option<String>> = None;
            for entry in &il.refs {
                let Some(loc) = entry.definition else {
                    continue;
                };
                let Some(name) = self.pool.get(entry.name) else {
                    continue;
                };
                let user = private_to_user_name(name);
                if let Some(score) = fuzzy_match_score_with_threshold(&params.query, &user, 0.1) {
                    let uri = cached_uri.get_or_insert_with(|| self.document_uri_from_module(mod_name));
                    if let Some(uri) = uri {
                        matched.push((user, score, Location { uri: uri.clone(), range: loc.range }));
                    }
                }
            }
        }
        matched.sort_by(|(n1, s1, _), (n2, s2, _)| {
            if s1 == s2 {
                n1.len().cmp(&n2.len()).then_with(|| n1.cmp(n2))
            } else {
                s2.total_cmp(s1)
            }
        });
        matched.truncate(1000);
        let symbols: Vec<SymbolInformation> = matched
            .into_iter()
            .map(|(name, _, location)| SymbolInformation {
                name,
                kind: SYMBOL_KIND_CONSTANT,
                tags: Vec::new(),
                location,
            })
            .collect();
        serde_json::to_value(symbols).expect("serialize SymbolInformation[]")
    }

    /// Answer one `$/lean/queryModule` query over live workers and unopened `.ilean` modules
    /// (matching `Lean/Server/Watchdog.lean:546-654` and `References.definitionsMatching`),
    /// returning `None` if `cancel` is signalled while scanning.
    pub fn query_module_one_cancellable(
        &self,
        query: &LeanModuleQuery,
        cancel: &std::sync::atomic::AtomicBool,
    ) -> Option<Vec<LeanIdentifier>> {
        use std::sync::atomic::Ordering;
        if cancel.load(Ordering::Relaxed) {
            return None;
        }
        enum ModSource<'a> {
            Worker(&'a str, &'a WorkerModuleRefs),
            Ilean(&'a str, &'a CompactIleanModule),
        }
        impl ModSource<'_> {
            fn name(&self) -> &str {
                match self {
                    ModSource::Worker(n, _) | ModSource::Ilean(n, _) => n,
                }
            }
        }
        // Stock `References.allRefs` is a `TreeMap Name ... Name.quickCmp` containing live workers
        // (shadowing their `.ilean` entry) and unopened `.ilean` modules in `Name.quickCmp` order.
        let mut modules: Vec<ModSource<'_>> = Vec::with_capacity(self.workers.len() + self.ileans.len());
        for (mod_name, w) in &self.workers {
            if !w.is_setup_failure {
                modules.push(ModSource::Worker(mod_name.as_str(), w));
            }
        }
        for (mod_name, il) in &self.ileans {
            if !self.has_live_worker(mod_name) {
                modules.push(ModSource::Ilean(mod_name.as_str(), il));
            }
        }
        modules.sort_by(|a, b| lean_name_quick_cmp(a.name(), b.name()));

        let mut matches: Vec<(String, ModuleQueryMatch)> = Vec::new();
        for (idx, src) in modules.into_iter().enumerate() {
            if (idx & 31) == 0 && cancel.load(Ordering::Relaxed) {
                return None;
            }
            match src {
                ModSource::Worker(mod_name, w) => {
                    for (ident, info) in &w.refs {
                        let (RefIdent::Const { name, .. }, Some(_)) = (ident, &info.definition) else {
                            continue;
                        };
                        if let Some(m) = match_against_query(query, &name) {
                            matches.push((mod_name.to_owned(), m));
                        }
                    }
                }
                ModSource::Ilean(mod_name, il) => {
                    // Stock `ModuleRefs` is a `TreeMap RefIdent` ordered by `(moduleName, identName)`.
                    // `CompactIleanModule.refs` is ordered by interned pool IDs, so sort this module's
                    // matches in `(module, name)` string order before appending.
                    let mut mod_matches: Vec<(&str, &str, ModuleQueryMatch)> = Vec::new();
                    for entry in &il.refs {
                        if entry.definition.is_none() {
                            continue;
                        }
                        let Some(name) = self.pool.get(entry.name) else {
                            continue;
                        };
                        if let Some(m) = match_against_query(query, name) {
                            let entry_mod = self.pool.get(entry.module).unwrap_or("");
                            mod_matches.push((entry_mod, name, m));
                        }
                    }
                    mod_matches.sort_unstable_by(|(m1, n1, _), (m2, n2, _)| {
                        m1.cmp(m2).then_with(|| n1.cmp(n2))
                    });
                    for (_, _, m) in mod_matches {
                        matches.push((mod_name.to_owned(), m));
                    }
                }
            }
        }
        if cancel.load(Ordering::Relaxed) {
            return None;
        }
        // Stock `Watchdog.lean:635` sorts with `List.mergeSort (·.fastCompare · == .gt)`.
        // Because the comparator is strict (`false` on equal elements), `List.mergeSort` takes
        // the right-hand equal element first at every merge, reversing equal elements relative to
        // input order; reversing before a stable sort produces the exact same order.
        matches.reverse();
        matches.sort_by(|(_, m1), (_, m2)| m2.fast_compare(m1));
        Some(
            matches
                .into_iter()
                .take(10)
                .map(|(module, m)| LeanIdentifier {
                    module,
                    decl: m.decl,
                    is_exact_match: m.is_exact_match,
                })
                .collect(),
        )
    }

    #[cfg(test)]
    pub fn query_module(&self, queries: &[LeanModuleQuery]) -> Vec<Vec<LeanIdentifier>> {
        let cancel = std::sync::atomic::AtomicBool::new(false);
        queries
            .iter()
            .map(|q| {
                self.query_module_one_cancellable(q, &cancel)
                    .expect("uncancelled query_module")
            })
            .collect()
    }
}

/// Parse a printed Lean `Name` (supporting `«...»`-escaped and numeric components) into its raw
/// components in prefix-to-leaf order (`Init.Meta.Defs.splitNameLitAux`).
fn parse_lean_name_components<'a>(name: &'a str) -> smallvec::SmallVec<[crate::parse::chars::NameComponent<'a>; 6]> {
    use crate::parse::chars::{NameComponent, take_name_component};
    if name.is_empty() || name == "[anonymous]" {
        return smallvec::SmallVec::new();
    }
    let mut parts = smallvec::SmallVec::new();
    let mut rest = name;
    loop {
        let Some((part, tail)) = take_name_component(rest) else {
            return name.split('.').map(NameComponent::Str).collect();
        };
        parts.push(part);
        if tail.is_empty() {
            return parts;
        }
        let Some(next) = tail.strip_prefix('.') else {
            return name.split('.').map(NameComponent::Str).collect();
        };
        rest = next;
    }
}

/// Lean's `Name.hash` on a printed module name (`Lean/Data/Name.lean`).
fn lean_name_hash(name: &str) -> u64 {
    use crate::parse::chars::NameComponent;
    parse_lean_name_components(name).into_iter().fold(1723u64, |acc, part| {
        let h = match part {
            NameComponent::Str(s) => lean_rt::name::string_hash(s.as_bytes()),
            NameComponent::Num(n) => n.parse::<u64>().unwrap_or(17),
        };
        lean_rt::name::mix_hash(acc, h)
    })
}

fn cmp_decimal_nat(a: &str, b: &str) -> std::cmp::Ordering {
    let a = a.trim_start_matches('0');
    let b = b.trim_start_matches('0');
    a.len().cmp(&b.len()).then_with(|| a.cmp(b))
}

/// Lean's `Name.quickCmp` on printed module names (`Lean/Data/Name.lean:85-113`):
/// compares `Name.hash` first, then components right-to-left (`num` < `str`, shorter < longer).
fn lean_name_quick_cmp(a: &str, b: &str) -> std::cmp::Ordering {
    use crate::parse::chars::NameComponent;
    lean_name_hash(a).cmp(&lean_name_hash(b)).then_with(|| {
        let pa = parse_lean_name_components(a);
        let pb = parse_lean_name_components(b);
        let mut ia = pa.iter().rev();
        let mut ib = pb.iter().rev();
        loop {
            match (ia.next(), ib.next()) {
                (None, None) => return std::cmp::Ordering::Equal,
                (None, Some(_)) => return std::cmp::Ordering::Less,
                (Some(_), None) => return std::cmp::Ordering::Greater,
                (Some(ca), Some(cb)) => {
                    let ord = match (ca, cb) {
                        (NameComponent::Num(na), NameComponent::Num(nb)) => cmp_decimal_nat(na, nb),
                        (NameComponent::Num(_), NameComponent::Str(_)) => std::cmp::Ordering::Less,
                        (NameComponent::Str(_), NameComponent::Num(_)) => std::cmp::Ordering::Greater,
                        (NameComponent::Str(sa), NameComponent::Str(sb)) => sa.cmp(sb),
                    };
                    if ord != std::cmp::Ordering::Equal {
                        return ord;
                    }
                }
            }
        }
    })
}

/// Answer `$/lean/queryModule` over `queries`, acquiring the `ReferenceIndex` read lock
/// per query so concurrent writers (such as `$/leap/moduleRefs` updates) are not stalled
/// for an entire multi-query scan.
pub fn query_module_with_lock(
    refs: &std::sync::RwLock<ReferenceIndex>,
    queries: &[LeanModuleQuery],
    cancel: &std::sync::atomic::AtomicBool,
) -> Option<Vec<Vec<LeanIdentifier>>> {
    use std::sync::atomic::Ordering;
    let mut results = Vec::with_capacity(queries.len());
    for query in queries {
        if cancel.load(Ordering::Relaxed) {
            return None;
        }
        let guard = refs.read().unwrap();
        results.push(guard.query_module_one_cancellable(query, cancel)?);
    }
    Some(results)
}

/// Wire type matching `Lean.Lsp.OpenNamespace` (`Lean/Data/Lsp/Internal.lean:343`).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum OpenNamespace {
    AllExcept {
        namespace: String,
        #[serde(default)]
        exceptions: Vec<String>,
    },
    Renamed {
        from: String,
        to: String,
    },
}

/// Wire type matching `Lean.Lsp.LeanModuleQuery` (`Lean/Data/Lsp/Internal.lean:351`).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct LeanModuleQuery {
    pub identifier: String,
    #[serde(default)]
    pub open_namespaces: Vec<OpenNamespace>,
}

/// Wire type matching `Lean.Lsp.LeanIdentifier` (`Lean/Data/Lsp/Internal.lean:376`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct LeanIdentifier {
    pub module: String,
    pub decl: String,
    pub is_exact_match: bool,
}

#[derive(Clone, Debug)]
struct ModuleQueryMatch {
    is_exact_match: bool,
    score: f64,
    decl: String,
    decl_char_len: usize,
}

impl ModuleQueryMatch {
    /// Port of `ModuleQueryMatchScore.compare` (`Watchdog.lean:551-565`).
    fn score_compare(&self, other: &Self) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        if self.is_exact_match && !other.is_exact_match {
            Ordering::Greater
        } else if !self.is_exact_match && other.is_exact_match {
            Ordering::Less
        } else {
            let d = self.score - other.score;
            if d >= 0.0001 {
                Ordering::Greater
            } else if d <= -0.0001 {
                Ordering::Less
            } else {
                Ordering::Equal
            }
        }
    }

    /// Port of `ModuleQueryMatch.fastCompare` (`Watchdog.lean:572-579`).
    fn fast_compare(&self, other: &Self) -> std::cmp::Ordering {
        let r = self.score_compare(other);
        if r != std::cmp::Ordering::Equal {
            r
        } else {
            other.decl_char_len.cmp(&self.decl_char_len)
        }
    }

    /// Port of `ModuleQueryMatch.compare` (`Watchdog.lean:581-589`).
    fn compare(&self, other: &Self) -> std::cmp::Ordering {
        if name_is_suffix_of(&other.decl, &self.decl) {
            std::cmp::Ordering::Less
        } else if name_is_suffix_of(&self.decl, &other.decl) {
            std::cmp::Ordering::Greater
        } else {
            self.fast_compare(other)
        }
    }
}

/// Split a printed Lean `Name` into top-level dot-separated components (ignoring dots inside `«...»`).
fn split_name_components(name: &str) -> Vec<&str> {
    if name.is_empty() {
        return Vec::new();
    }
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut in_guillemet = false;
    for (i, ch) in name.char_indices() {
        match ch {
            '«' => in_guillemet = true,
            '»' => in_guillemet = false,
            '.' if !in_guillemet => {
                parts.push(&name[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(&name[start..]);
    parts
}

fn is_private_decl_name(decl: &str) -> bool {
    decl == "_private" || decl.starts_with("_private.")
}

fn name_replace_prefix(decl: &str, ns: &str) -> Option<String> {
    if ns.is_empty() {
        return Some(decl.to_owned());
    }
    let d_parts = split_name_components(decl);
    let n_parts = split_name_components(ns);
    if d_parts.len() < n_parts.len() || d_parts[..n_parts.len()] != n_parts[..] {
        return None;
    }
    Some(d_parts[n_parts.len()..].join("."))
}

fn name_is_suffix_of(a: &str, b: &str) -> bool {
    let a_parts = split_name_components(a);
    let b_parts = split_name_components(b);
    b_parts.len() >= a_parts.len() && b_parts[b_parts.len() - a_parts.len()..] == a_parts[..]
}

/// Port of `Watchdog.matchAgainstQuery?` (`Lean/Server/Watchdog.lean:591-624`).
fn match_against_query(query: &LeanModuleQuery, decl: &str) -> Option<ModuleQueryMatch> {
    if is_private_decl_name(decl) {
        return None;
    }
    let match_decl = |identifier: &str| -> Option<ModuleQueryMatch> {
        if identifier == query.identifier {
            return Some(ModuleQueryMatch {
                is_exact_match: true,
                score: 1.0,
                decl: decl.to_owned(),
                decl_char_len: decl.chars().count(),
            });
        }
        let score = fuzzy_match_score_with_threshold(&query.identifier, identifier, 0.1)?;
        Some(ModuleQueryMatch {
            is_exact_match: false,
            score,
            decl: decl.to_owned(),
            decl_char_len: decl.chars().count(),
        })
    };
    let choose_best = |cur: Option<ModuleQueryMatch>, cand: Option<ModuleQueryMatch>| match (cur, cand) {
        (None, None) => None,
        (None, Some(m)) => Some(m),
        (Some(m), None) => Some(m),
        (Some(m1), Some(m2)) => {
            if m1.compare(&m2) == std::cmp::Ordering::Less {
                Some(m2)
            } else {
                Some(m1)
            }
        }
    };
    let mut best = match_decl(decl);
    for open_ns in &query.open_namespaces {
        match open_ns {
            OpenNamespace::AllExcept { namespace, exceptions } => {
                if exceptions.iter().any(|e| e == decl) {
                    continue;
                }
                let Some(stripped) = name_replace_prefix(decl, namespace) else {
                    continue;
                };
                best = choose_best(best, match_decl(&stripped));
            }
            OpenNamespace::Renamed { from, to } => {
                if decl != from {
                    continue;
                }
                best = choose_best(best, match_decl(to));
            }
        }
    }
    best
}

// =============================================================================
// LSP Request/Response Types
// =============================================================================

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Location {
    pub uri: String,
    pub range: Range,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct TextEdit {
    pub range: Range,
    pub new_text: String,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ReferenceContext {
    #[serde(default)]
    pub include_declaration: bool,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ReferenceParams {
    pub text_document: TextDocumentIdentifier,
    pub position: Position,
    pub context: ReferenceContext,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct PrepareRenameParams {
    pub text_document: TextDocumentIdentifier,
    pub position: Position,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct RenameParams {
    pub text_document: TextDocumentIdentifier,
    pub position: Position,
    pub new_name: String,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct CallHierarchyPrepareParams {
    pub text_document: TextDocumentIdentifier,
    pub position: Position,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct CallHierarchyItem {
    pub name: String,
    pub kind: u8,
    pub uri: String,
    pub range: Range,
    pub selection_range: Range,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub data: Option<Value>,
}

#[derive(Clone, Debug, Deserialize)]
struct CallHierarchyItemData {
    module: String,
    name: String,
}

#[derive(Clone, Debug, Deserialize)]
pub struct CallHierarchyIncomingCallsParams {
    pub item: CallHierarchyItem,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
struct CallHierarchyIncomingCall {
    from: CallHierarchyItem,
    from_ranges: Vec<Range>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct CallHierarchyOutgoingCallsParams {
    pub item: CallHierarchyItem,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
struct CallHierarchyOutgoingCall {
    to: CallHierarchyItem,
    from_ranges: Vec<Range>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LeanModule {
    pub name: String,
    pub uri: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub data: Option<Value>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct LeanPrepareModuleHierarchyParams {
    pub text_document: TextDocumentIdentifier,
}

#[derive(Clone, Debug, Deserialize)]
pub struct LeanModuleHierarchyImportsParams {
    pub module: LeanModule,
}

#[derive(Clone, Debug, Deserialize)]
pub struct LeanModuleHierarchyImportedByParams {
    pub module: LeanModule,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
struct LeanImportKind {
    is_private: bool,
    is_all: bool,
    meta_kind: ImportMetaKind,
}

#[derive(Clone, Debug, Serialize)]
struct LeanImport {
    module: LeanModule,
    kind: LeanImportKind,
}

#[derive(Clone, Debug, Deserialize)]
pub struct WorkspaceSymbolParams {
    #[serde(default)]
    pub query: String,
}

#[derive(Clone, Debug, Serialize)]
struct SymbolInformation {
    name: String,
    kind: u8,
    tags: Vec<u8>,
    location: Location,
}

#[derive(Clone, Debug, Default, Deserialize)]
pub struct WaitForILeansParams {
    #[serde(default)]
    pub uri: Option<String>,
    #[serde(default)]
    pub version: Option<i64>,
}

// =============================================================================
// Helpers (matching Lean's `PrivateName.lean`, `Init/Meta/Defs.lean`, `FuzzyMatching.lean`)
// =============================================================================

/// Strip implicit `Init` imports prepended by `HeaderSyntax.imports (includeInit := true)`
/// when converting `Plan::Module::imports` to explicit `RawImportInfo`s.
pub fn explicit_imports_from_plan(imports: &[crate::build::plan::Import]) -> Vec<RawImportInfo> {
    let slice = if imports.len() >= 2
        && imports[0].module == "Init"
        && !imports[0].import_all
        && imports[0].is_exported
        && !imports[0].is_meta
        && imports[1].module == "Init"
        && !imports[1].import_all
        && imports[1].is_exported
        && imports[1].is_meta
    {
        &imports[2..]
    } else {
        imports
    };
    slice
        .iter()
        .map(|i| RawImportInfo {
            module: i.module.clone(),
            is_private: !i.is_exported,
            is_all: i.import_all,
            is_meta: i.is_meta,
        })
        .collect()
}

fn parse_explicit_imports_from_file(path: &Path) -> Option<Vec<RawImportInfo>> {
    let text = std::fs::read_to_string(path).ok()?;
    let (_, imports) = crate::build::plan::parse_imports(&text).ok()?;
    Some(explicit_imports_from_plan(&imports))
}

/// Port of `Lean.privateToUserName?` (`Lean/PrivateName.lean`).
fn private_to_user_name(name: &str) -> String {
    let Some(rest) = name.strip_prefix("_private.") else {
        return name.to_owned();
    };
    let mut parts = rest.split('.');
    while let Some(part) = parts.next() {
        if part == "0" {
            let rem: Vec<&str> = parts.collect();
            if !rem.is_empty() {
                return rem.join(".");
            }
            return String::new();
        }
    }
    name.to_owned()
}

/// Port of `!(String.toName s).isAnonymous` (`Init/Meta/Defs.lean:splitNameLitAux`).
fn is_valid_lean_name(s: &str) -> bool {
    crate::parse::chars::fold_name_lit(s, (), |(), _| ()).is_some()
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CharType {
    Lower,
    Upper,
    Separator,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CharRole {
    Head,
    Tail,
    Separator,
}

fn char_type(c: char) -> CharType {
    if c.is_alphanumeric() {
        if c.is_uppercase() { CharType::Upper } else { CharType::Lower }
    } else {
        CharType::Separator
    }
}

fn char_role(prev: Option<CharType>, curr: CharType, next: Option<CharType>) -> CharRole {
    if curr == CharType::Separator {
        CharRole::Separator
    } else if prev.is_none() || prev == Some(CharType::Separator) {
        CharRole::Head
    } else if curr == CharType::Lower {
        CharRole::Tail
    } else if prev == Some(CharType::Upper) && next != Some(CharType::Lower) {
        CharRole::Tail
    } else {
        CharRole::Head
    }
}

fn string_roles(chars: &[char]) -> Vec<CharRole> {
    let types: Vec<CharType> = chars.iter().copied().map(char_type).collect();
    (0..types.len())
        .map(|i| {
            let prev = (i > 0).then(|| types[i - 1]);
            let next = (i + 1 < types.len()).then(|| types[i + 1]);
            char_role(prev, types[i], next)
        })
        .collect()
}

/// ASCII-only lowercase matching Lean's `Char.toLower` (`Init/Data/Char/Basic.lean:156`).
fn char_to_lower(c: char) -> char {
    c.to_ascii_lowercase()
}

/// Fast zero-allocation case-insensitive subsequence check (ASCII fast path with Unicode fallback).
fn contains_in_order_lower_str(pattern: &str, word: &str) -> bool {
    if pattern.is_ascii() && word.is_ascii() {
        let pb = pattern.as_bytes();
        let wb = word.as_bytes();
        if pb.len() > wb.len() {
            return false;
        }
        let mut pi = 0;
        for &b in wb {
            if pi == pb.len() {
                return true;
            }
            if pb[pi].to_ascii_lowercase() == b.to_ascii_lowercase() {
                pi += 1;
            }
        }
        return pi == pb.len();
    }
    let mut p_iter = pattern.chars().map(char_to_lower);
    let Some(mut cur) = p_iter.next() else {
        return true;
    };
    for wc in word.chars() {
        if cur == char_to_lower(wc) {
            let Some(next) = p_iter.next() else {
                return true;
            };
            cur = next;
        }
    }
    false
}

/// Port of `Lean.FuzzyMatching.fuzzyMatchScore?` (`Lean/Data/FuzzyMatching.lean`).
fn fuzzy_match_score(pattern: &str, word: &str) -> Option<f64> {
    if pattern.is_empty() {
        return Some(1.0);
    }
    if !contains_in_order_lower_str(pattern, word) {
        return None;
    }
    let p: Vec<char> = pattern.chars().collect();
    let w: Vec<char> = word.chars().collect();
    if p.len() > w.len() {
        return None;
    }
    let p_roles = string_roles(&p);
    let w_roles = string_roles(&w);

    let p_len = p.len();
    let w_len = w.len();
    const AWFUL: i16 = i16::MIN;

    let mut result = vec![AWFUL; p_len * w_len * 2];
    let mut run_lengths = vec![0i16; p_len * w_len];
    let mut start_penalties = vec![0i16; w_len];

    let mut last_sep_idx = 0usize;
    let mut penalty_ns = 0i16;
    let mut penalty_skip = 0i16;
    for wi in 0..w_len {
        if wi != 0 && w_roles[wi] == CharRole::Separator {
            penalty_skip = 0;
            penalty_ns = penalty_ns.wrapping_add(1);
            last_sep_idx = wi;
        }
        let skip = if wi == 0 {
            3
        } else if w_roles[wi] == CharRole::Head {
            1
        } else {
            0
        };
        penalty_skip = penalty_skip.wrapping_add(skip);
        start_penalties[wi] = penalty_skip.wrapping_add(penalty_ns);
    }

    let match_result = |pi: usize, wi: usize, consecutive: Option<i16>| -> i16 {
        let mut score: i16 = 1;
        if p[pi] == w[wi] || (p_roles[pi] == CharRole::Head && w_roles[wi] == CharRole::Head) {
            score = score.wrapping_add(1);
        }
        if wi == w_len - 1 && pi == p_len - 1 {
            score = score.wrapping_add(2);
        }
        if wi == 0 {
            score = score.wrapping_add(3);
        }
        if let Some(bonus) = consecutive {
            score = score.wrapping_add(bonus);
        }
        score
    };

    for pi in 0..p_len {
        let wi_end = w_len - (p_len - pi - 1);
        for wi in pi..wi_end {
            let miss_score = if wi >= 1 {
                let prev_idx = (pi * w_len + (wi - 1)) * 2;
                result[prev_idx].max(result[prev_idx + 1])
            } else {
                AWFUL
            };
            let mut match_score = AWFUL;
            let allowed = char_to_lower(p[pi]) == char_to_lower(w[wi])
                && !(p_roles[pi] == CharRole::Head && w_roles[wi] != CharRole::Head);
            if allowed {
                if pi >= 1 {
                    let run_len = run_lengths[(pi - 1) * w_len + (wi - 1)].wrapping_add(1);
                    run_lengths[pi * w_len + wi] = run_len;
                    let prev_idx = ((pi - 1) * w_len + (wi - 1)) * 2;
                    let from_miss = if result[prev_idx] == AWFUL {
                        AWFUL
                    } else {
                        result[prev_idx]
                            .wrapping_add(match_result(pi, wi, None))
                            .wrapping_sub(start_penalties[wi])
                    };
                    let from_match = if result[prev_idx + 1] == AWFUL {
                        AWFUL
                    } else {
                        result[prev_idx + 1].wrapping_add(match_result(pi, wi, Some(run_len)))
                    };
                    let best_prev = from_miss.max(from_match);
                    match_score = if best_prev == AWFUL {
                        AWFUL
                    } else if wi >= last_sep_idx {
                        best_prev.wrapping_add(1)
                    } else {
                        best_prev
                    };
                } else {
                    run_lengths[pi * w_len + wi] = 1;
                    match_score = match_result(pi, wi, None).wrapping_sub(start_penalties[wi]);
                }
            }
            let idx = (pi * w_len + wi) * 2;
            result[idx] = miss_score;
            result[idx + 1] = match_score;
        }
    }

    let last = ((p_len - 1) * w_len + (w_len - 1)) * 2;
    let best = result[last].max(result[last + 1]);
    if best == AWFUL {
        return None;
    }
    let mut score = best as i64;
    if p_len == w_len {
        score *= 2;
    }
    let perfect_match = (4 * p_len + ((p_len * (p_len + 1) / 2) - 1)) as f64;
    let norm = (score as f64) / perfect_match;
    Some(norm.clamp(0.0, 1.0))
}

pub fn fuzzy_match_score_with_threshold(pattern: &str, word: &str, threshold: f64) -> Option<f64> {
    fuzzy_match_score(pattern, word).filter(|&s| s > threshold)
}

// =============================================================================
// `.ilean` v6 loader (matching stock `Lean.Server.Ilean.load` + `Watchdog.startLoadingReferences`)
// =============================================================================

#[derive(Deserialize)]
struct RawIleanFile {
    version: u32,
    module: String,
    #[serde(default, rename = "directImports")]
    direct_imports: Vec<(String, bool, bool, bool)>,
    #[serde(default, deserialize_with = "deserialize_ilean_refs")]
    references: Vec<(String, String, RefInfo)>,
    #[serde(default)]
    decls: BTreeMap<String, [u32; 8]>,
}

struct IleanLoc(RefLocation);

impl<'de> Deserialize<'de> for IleanLoc {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct LocVisitor;
        impl<'de> serde::de::Visitor<'de> for LocVisitor {
            type Value = IleanLoc;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a 4- or 5-element ilean location array")
            }
            fn visit_seq<A: serde::de::SeqAccess<'de>>(
                self,
                mut seq: A,
            ) -> Result<Self::Value, A::Error> {
                let start_line: u32 = seq
                    .next_element()?
                    .ok_or_else(|| serde::de::Error::invalid_length(0, &self))?;
                let start_char: u32 = seq
                    .next_element()?
                    .ok_or_else(|| serde::de::Error::invalid_length(1, &self))?;
                let end_line: u32 = seq
                    .next_element()?
                    .ok_or_else(|| serde::de::Error::invalid_length(2, &self))?;
                let end_char: u32 = seq
                    .next_element()?
                    .ok_or_else(|| serde::de::Error::invalid_length(3, &self))?;
                let parent_decl: Option<String> = seq
                    .next_element::<String>()?
                    .filter(|s| !s.is_empty());
                if seq.next_element::<serde::de::IgnoredAny>()?.is_some() {
                    return Err(serde::de::Error::invalid_length(6, &self));
                }
                Ok(IleanLoc(RefLocation {
                    range: Range {
                        start: Position { line: start_line, character: start_char },
                        end: Position { line: end_line, character: end_char },
                    },
                    parent_decl,
                }))
            }
        }
        deserializer.deserialize_seq(LocVisitor)
    }
}

#[derive(Deserialize)]
struct RawIleanRefInfo {
    #[serde(default)]
    definition: Option<IleanLoc>,
    #[serde(default)]
    usages: Vec<IleanLoc>,
}

/// Deserialize Lean 4.37 `Lsp.ModuleRefs`: a flat even-length array
/// `[ident0, info0, ident1, info1, ...]`, keeping `const` (`kind == 0`) entries
/// and skipping `fvar` (`kind == 1`) entries without allocating their `RefInfo`.
fn deserialize_ilean_refs<'de, D: serde::Deserializer<'de>>(
    deserializer: D,
) -> Result<Vec<(String, String, RefInfo)>, D::Error> {
    struct RefsVisitor;
    impl<'de> serde::de::Visitor<'de> for RefsVisitor {
        type Value = Vec<(String, String, RefInfo)>;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("an even-length array alternating [kind, module, name] and RefInfo")
        }
        fn visit_seq<A: serde::de::SeqAccess<'de>>(
            self,
            mut seq: A,
        ) -> Result<Self::Value, A::Error> {
            let mut refs = Vec::new();
            while let Some((kind, module, name)) = seq.next_element::<(u8, String, String)>()? {
                if kind == 0 {
                    let info: RawIleanRefInfo = seq
                        .next_element()?
                        .ok_or_else(|| serde::de::Error::custom("odd-length references array"))?;
                    let definition = info.definition.map(|l| l.0);
                    let usages: Vec<RefLocation> = info.usages.into_iter().map(|l| l.0).collect();
                    if definition.is_some() || !usages.is_empty() {
                        refs.push((module, name, RefInfo { definition, usages }));
                    }
                } else if kind == 1 {
                    let _: serde::de::IgnoredAny = seq
                        .next_element()?
                        .ok_or_else(|| serde::de::Error::custom("odd-length references array"))?;
                } else {
                    return Err(serde::de::Error::custom(format!(
                        "unexpected RefIdent kind {kind}"
                    )));
                }
            }
            Ok(refs)
        }
    }
    deserializer.deserialize_seq(RefsVisitor)
}

/// Canonicalize an `.ilean` path even when the file has just been deleted (by canonicalizing its
/// parent directory and reattaching the file name).
pub fn normalize_ilean_path(path: &Path) -> PathBuf {
    // As much of it as is there.
    path.ancestors().find_map(|dir| Some((dir, dir.canonicalize().ok()?))).map_or_else(|| path.to_path_buf(), |(dir, canon)| {
        let rest = path.strip_prefix(dir).expect("an ancestor");
        if rest.as_os_str().is_empty() { canon } else { canon.join(rest) }
    })
}

/// Parse a Lean 4.37 `.ilean` v6 file into an [`IleanModule`], ignoring local `fvar` entries
/// (which never participate in cross-file queries or `workspace/symbol`).
pub fn parse_ilean_file(path: &Path) -> Option<IleanModule> {
    let bytes = std::fs::read(path).ok()?;
    let mut m = parse_ilean_bytes(&bytes)?;
    m.path = normalize_ilean_path(path);
    Some(m)
}

fn parse_ilean_bytes(bytes: &[u8]) -> Option<IleanModule> {
    let raw: RawIleanFile = serde_json::from_slice(bytes).ok()?;
    if raw.version != 6 || raw.module.is_empty() {
        return None;
    }
    let direct_imports = raw
        .direct_imports
        .into_iter()
        .map(|(module, is_private, is_all, is_meta)| RawImportInfo {
            module,
            is_private,
            is_all,
            is_meta,
        })
        .collect();
    let decls = raw
        .decls
        .into_iter()
        .map(|(k, v)| (k, DeclInfo::from_wire(v)))
        .collect();
    Some(IleanModule {
        module: raw.module,
        path: PathBuf::new(),
        direct_imports,
        refs: raw.references,
        decls,
    })
}

/// Extract `.ilean` (`LEAN_PATH`) and source (`LEAN_SRC_PATH`) directories from a resolved Lake
/// `Plan`'s augmented environment (`Workspace.augmentedEnvVars`), covering path dependencies and
/// custom build/package directories.
pub fn collect_ilean_and_src_dirs_from_env(
    workspace_dir: &Path,
    env: &[(String, Option<String>)],
) -> (Vec<PathBuf>, Vec<PathBuf>) {
    let mut ilean_dirs = Vec::new();
    let mut src_dirs = Vec::new();
    for (k, v) in env {
        let Some(val) = v.as_deref() else { continue };
        if k == "LEAN_PATH" {
            for p in std::env::split_paths(val).filter(|p| !p.as_os_str().is_empty()) {
                let dir = normalize_ilean_path(&workspace_dir.join(p));
                if !ilean_dirs.contains(&dir) { ilean_dirs.push(dir); }
            }
        } else if k == "LEAN_SRC_PATH" {
            for p in std::env::split_paths(val) {
                if p.is_dir() {
                    let canon = p.canonicalize().unwrap_or(p);
                    if !src_dirs.contains(&canon) {
                        src_dirs.push(canon);
                    }
                }
            }
        }
    }
    (ilean_dirs, src_dirs)
}

fn collect_ilean_files_in(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect_ilean_files_in(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("ilean") {
            out.push(path);
        }
    }
}

/// Search directories holding `.ilean` files for `workspace_dir` (workspace build, Lake packages,
/// `LEAN_PATH`, and toolchain `lib/lean`), plus matching source roots for URI resolution. One for `.ilean` files is given also when it
/// is not there: stock makes it with its first build.
pub fn collect_ilean_and_src_dirs(workspace_dir: &Path) -> (Vec<PathBuf>, Vec<PathBuf>) {
    let mut ilean_dirs = Vec::new();
    let mut seen_ilean: FxHashSet<PathBuf> = FxHashSet::default();
    let mut push_ilean = |p: PathBuf| {
        let dir = normalize_ilean_path(&std::path::absolute(&p).unwrap_or(p));
        if seen_ilean.insert(dir.clone()) {
            ilean_dirs.push(dir);
        }
    };

    let mut src_dirs = Vec::new();
    let mut seen_src: FxHashSet<PathBuf> = FxHashSet::default();
    let mut push_src = |p: PathBuf| {
        if p.is_dir() {
            let canon = p.canonicalize().unwrap_or(p);
            if seen_src.insert(canon.clone()) {
                src_dirs.push(canon);
            }
        }
    };

    if !workspace_dir.as_os_str().is_empty() {
        push_src(workspace_dir.to_path_buf());
        push_ilean(workspace_dir.join(".lake/build/lib/lean"));
        if let Ok(pkgs) = std::fs::read_dir(workspace_dir.join(".lake/packages")) {
            for entry in pkgs.flatten() {
                let pkg = entry.path();
                if pkg.is_dir() {
                    push_src(pkg.clone());
                    push_src(pkg.join("src"));
                    push_ilean(pkg.join(".lake/build/lib/lean"));
                }
            }
        }
    }
    if let Ok(lean_path) = std::env::var("LEAN_PATH") {
        for p in std::env::split_paths(&lean_path).filter(|p| !p.as_os_str().is_empty()) {
            push_ilean(p);
        }
    }
    if let Ok(prefix) = crate::cli::try_toolchain_prefix() {
        push_ilean(prefix.join("lib/lean"));
    }
    for d in crate::cli::default_lean_src_dirs() {
        push_src(d);
    }
    (ilean_dirs, src_dirs)
}

/// A build of leap's as the index has read it.
#[derive(Clone, Default)]
pub struct Build {
    /// The directory of the project's set.
    set: PathBuf,
    /// The set when it was read ([`crate::build::found::stamp`]).
    stamp: [Option<crate::build::found::Files>; 3],
    /// Counts the updates that the index has taken: a read is one of the state that it started from.
    revision: u64,
    /// The artifact of each module but the toolchain's of which this is the last build, those that `waiting` has left out.
    modules: FxHashMap<String, crate::artifact::Hash>,
    /// The `.ilean` file of each module that stock has built since.
    later: FxHashMap<String, PathBuf>,
    /// The state of stock's builds that this goes by ([`ReferenceIndex::stock_epoch`]).
    stock_epoch: u64,
    /// The artifacts whose references come with the rest of a download, each with the length of its file in the user's store.
    waiting: Vec<(crate::artifact::Hash, Option<u64>)>,
    /// Whether a read for those is under way.
    is_loading: bool,
}

/// A build with the references of the modules that an earlier read of it did not have ([`Build::read`]).
pub struct BuildUpdate {
    build: Build,
    changed: Vec<IleanModule>,
}

/// The directory of the set of leap's build of the Lake project in the directory `project`.
pub fn build_set(project: &Path) -> PathBuf {
    project.canonicalize().unwrap_or_else(|_| project.to_path_buf()).join(".lake/leap/set")
}

/// The length of the file of the artifact `hash` in the user's store, which a completion makes longer.
fn stored_len(hash: &crate::artifact::Hash) -> Option<u64> {
    std::fs::metadata(crate::artifact::path(&crate::artifact::user_cache().join("artifacts"), hash)).ok().map(|m| m.len())
}

impl Build {
    pub fn new(set: PathBuf) -> Self { Self { set, ..Default::default() } }

    /// The build as it is now: an empty one when the set is not there or of another format than this leap's.
    pub fn read(self) -> BuildUpdate {
        // Before the set: a build that ends meanwhile is read again.
        let stamp = crate::build::found::stamp(&self.set);
        let ours = crate::artifact::hex(&crate::artifact::toolchain());
        let readable = stamp[0].is_some() && std::fs::read_to_string(self.set.join("format")).is_ok_and(|format| format.trim() == ours);
        if !readable {
            return BuildUpdate { build: Build { set: self.set, stamp, revision: self.revision, stock_epoch: self.stock_epoch, ..Default::default() }, changed: Vec::new() };
        }
        // The lease keeps the artifacts while they are read.
        let _lease = crate::build::deps::acquire_reader_lease(&self.set);
        // `PROJECT/.lake/leap/set` ([`build_set`]).
        let project = self.set.ancestors().nth(3).expect("a set's project");
        let (mut last, mut later) = (Vec::new(), FxHashMap::default());
        for build in crate::build::found::last_builds(&self.set, project) {
            match build.later {
                Some(ilean) => { later.insert(build.module, normalize_ilean_path(&ilean)); }
                None => last.push((build.module, build.artifact)),
            }
        }
        let store = self.set.join("artifacts");
        let changed: Vec<_> = last.iter().filter(|(module, hash)| self.modules.get(module) != Some(hash)).collect();
        use crate::build::ilean::{Stored, read_section};
        let read = crate::build::par::map(&changed, |(_, hash)| {
            // Before the read: a completion that ends meanwhile is seen as one.
            let len = stored_len(hash);
            match read_section(&store, hash) {
                Stored::Json(json) => Ok(parse_ilean_bytes(&json).map(|module| IleanModule { path: crate::artifact::path(&store, hash), ..module })),
                Stored::None => Ok(None),
                Stored::Deferred => Err((*hash, len)),
            }
        });
        let (mut waiting, mut references) = (Vec::new(), Vec::new());
        for module in read {
            match module {
                Ok(module) => references.extend(module),
                Err(deferred) => waiting.push(deferred),
            }
        }
        let left_out: FxHashSet<_> = waiting.iter().map(|(hash, _)| *hash).collect();
        last.retain(|(_, hash)| !left_out.contains(hash));
        BuildUpdate { build: Build { set: self.set, stamp, revision: self.revision, modules: last.into_iter().collect(), later, stock_epoch: self.stock_epoch, waiting, is_loading: false }, changed: references }
    }
}

/// Load all `.ilean` v6 files under `dirs` in parallel (up to 4 threads), deduplicating canonical paths.
pub fn load_ileans_from_dirs(dirs: &[PathBuf]) -> Vec<IleanModule> {
    let mut paths = Vec::new();
    let mut seen = FxHashSet::default();
    for dir in dirs {
        let mut found = Vec::new();
        collect_ilean_files_in(dir, &mut found);
        for p in found {
            let canon = p.canonicalize().unwrap_or(p);
            if seen.insert(canon.clone()) {
                paths.push(canon);
            }
        }
    }
    if paths.is_empty() {
        return Vec::new();
    }
    let workers = std::thread::available_parallelism().map_or(1, usize::from).min(4).min(paths.len());
    let next = std::sync::atomic::AtomicUsize::new(0);
    let results = std::sync::Mutex::new(Vec::with_capacity(paths.len()));
    leap_sys::process::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| {
                let mut local = Vec::new();
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if i >= paths.len() {
                        break;
                    }
                    if let Some(m) = parse_ilean_file(&paths[i]) {
                        local.push(m);
                    }
                }
                if !local.is_empty() {
                    results.lock().expect("ilean results lock").extend(local);
                }
            });
        }
    });
    results.into_inner().expect("ilean results lock")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A search directory counts before stock's first build has made it, and is read once it is there.
    #[test]
    fn a_search_directory_counts_before_it_is_there() {
        let root = std::env::temp_dir().join(format!("leap-ilean-dirs-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("app")).unwrap();
        std::fs::create_dir_all(root.join("dep")).unwrap();
        let env = [("LEAN_PATH".to_owned(), Some("../dep/custom/lib:.lake/build/lib/lean".to_owned()))];
        let (dirs, _) = collect_ilean_and_src_dirs_from_env(&root.join("app"), &env);
        assert!(collect_ilean_and_src_dirs(&root.join("app")).0.contains(&dirs[1]));
        let mut idx = ReferenceIndex::default();
        assert!(idx.add_ilean_dirs(dirs.clone()).is_empty());
        let file = root.join("dep/custom/lib/M.ilean");
        assert!(idx.is_ilean_in_search_path(&file) && !idx.is_ilean_in_search_path(&root.join("dep/other/M.ilean")));
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        assert!(idx.is_ilean_in_search_path(&file));
        assert_eq!(idx.add_ilean_dirs(dirs.clone()), [root.join("dep/custom/lib").canonicalize().unwrap()]);
        assert!(idx.add_ilean_dirs(dirs).is_empty());
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Of a module's builds, the index has the last one, in whatever order it hears of them. A read of leap's builds that began before the
    /// index took another one changes nothing.
    #[test]
    fn the_last_build_of_a_module_counts_in_any_order() {
        let set = PathBuf::from("/project/.lake/leap/set");
        let module = |path: &str, line: u32| {
            let json = format!(r#"{{"version":6,"module":"M","directImports":[],"references":[[0,"M","def"],{{"definition":[{line},4,{line},7],"usages":[]}}],"decls":{{}}}}"#);
            IleanModule { path: PathBuf::from(path), ..parse_ilean_bytes(json.as_bytes()).expect("parse ilean") }
        };
        let of_leap = |hash: u8, line: u32| module(set.join("artifacts").join(hash.to_string()).to_str().unwrap(), line);
        let line = |idx: &ReferenceIndex| idx.ileans.get("M").map(|m| m.refs[0].definition.as_ref().unwrap().range.start.line);
        let modules = |hash: u8| FxHashMap::from_iter([("M".to_owned(), [hash; 32])]);
        let mut idx = ReferenceIndex::default();
        assert!(idx.add_build(set.clone()));
        let read = Build { modules: modules(1), waiting: vec![([9; 32], Some(1))], ..Build::new(set.clone()) };
        idx.update_build(BuildUpdate { build: read, changed: vec![of_leap(1, 1)] });
        // Stock's file, found later than leap's build but made before it.
        idx.add_ileans(vec![module("/project/.lake/build/lib/lean/M.ilean", 5)]);
        assert_eq!(line(&idx), Some(1));
        // Two reads of one state: the first is taken.
        let [slow] = &idx.completed_builds(false)[..] else { panic!("a finished download") };
        let slow = slow.clone();
        assert!(idx.completed_builds(false).is_empty() && idx.completed_builds(true).len() == 1, "an edit does not wait for the other read");
        let [read] = &idx.changed_builds()[..] else { panic!("stock's files have changed") };
        idx.update_build(BuildUpdate { build: Build { modules: modules(2), ..read.clone() }, changed: vec![of_leap(2, 2)] });
        idx.update_build(BuildUpdate { build: Build { modules: modules(1), ..slow }, changed: Vec::new() });
        assert_eq!(line(&idx), Some(2));
        assert_eq!(idx.builds[0].modules, modules(2));
        // Stock's file goes, and leap's build stays.
        idx.ilean_changed(Path::new("/project/.lake/build/lib/lean/M.ilean"), None);
        assert_eq!(line(&idx), Some(2));
        // The build has the module no more, and neither has stock.
        let [read] = &idx.changed_builds()[..] else { panic!("stock's files have changed") };
        idx.update_build(BuildUpdate { build: Build { modules: Default::default(), ..read.clone() }, changed: Vec::new() });
        assert_eq!(line(&idx), None);
        // A scan that began before the client told of the file has it as it was.
        let began = idx.begin_scan();
        let ilean = "/project/.lake/build/lib/lean/M.ilean";
        idx.ilean_changed(Path::new(ilean), Some(module(ilean, 6)));
        idx.add_scanned(began, vec![module(ilean, 5)]);
        assert_eq!(line(&idx), Some(6));
        idx.ilean_changed(Path::new(ilean), None);
        idx.add_scanned(began, vec![module(ilean, 5)]);
        assert_eq!(line(&idx), None);
        idx.add_scanned(idx.begin_scan(), vec![module(ilean, 7)]);
        assert_eq!(line(&idx), Some(7));
    }

    #[test]
    fn private_name_stripping_matches_lean() {
        assert_eq!(private_to_user_name("_private.Foo.Bar.0.helper"), "helper");
        assert_eq!(private_to_user_name("_private.Main.0.Ns.inner"), "Ns.inner");
        assert_eq!(private_to_user_name("Foo.Bar.baz"), "Foo.Bar.baz");
    }

    #[test]
    fn rename_ident_validation_matches_string_to_name() {
        assert!(is_valid_lean_name("addOne"));
        assert!(is_valid_lean_name("Foo.bar_1'"));
        assert!(is_valid_lean_name("«with space»"));
        assert!(!is_valid_lean_name(""));
        assert!(!is_valid_lean_name("bad name"));
        assert!(!is_valid_lean_name("foo."));
        assert!(!is_valid_lean_name(".foo"));
        assert!(!is_valid_lean_name("a+b"));
    }

    #[test]
    fn fuzzy_match_ranks_exact_and_camel_matches() {
        let exact = fuzzy_match_score_with_threshold("addOne", "addOne", 0.1).unwrap();
        let partial = fuzzy_match_score_with_threshold("addOne", "addOneHelper", 0.1).unwrap();
        assert!(exact >= partial);
        assert!(fuzzy_match_score_with_threshold("xyz", "addOne", 0.1).is_none());
    }

    #[test]
    fn rename_filters_overlapping_ranges_and_references_cross_file() {
        let mut idx = ReferenceIndex::default();
        let uri_a = "file:///ws/Lib.lean";
        let uri_b = "file:///ws/Main.lean";
        idx.register_worker(uri_a, "Lib", "", &[]);
        idx.register_worker(uri_b, "Main", "", &[]);

        idx.update_worker_refs(
            uri_a,
            ModuleRefsNotification {
                version: 1,
                module: "Lib".into(),
                is_setup_failure: false,
                direct_imports: vec![],
                parts: vec![ModuleRefsPart {
                    references: vec![WireRefEntry {
                        ident: RefIdent::Const { module: "Lib".into(), name: "helper".into() },
                        definition: Some(WireRefLoc {
                            start_line: 0,
                            start_char: 4,
                            end_line: 0,
                            end_char: 10,
                            parent_decl: None,
                        }),
                        usages: vec![],
                    }],
                    decls: BTreeMap::from([("helper".into(), [0, 0, 0, 20, 0, 4, 0, 10])]),
                }],
            },
        );
        idx.update_worker_refs(
            uri_b,
            ModuleRefsNotification {
                version: 1,
                module: "Main".into(),
                is_setup_failure: false,
                direct_imports: vec![RawImportInfo {
                    module: "Lib".into(),
                    is_private: false,
                    is_all: false,
                    is_meta: false,
                }],
                parts: vec![ModuleRefsPart {
                    references: vec![
                        WireRefEntry {
                            ident: RefIdent::Const { module: "Lib".into(), name: "helper".into() },
                            definition: None,
                            usages: vec![WireRefLoc {
                                start_line: 2,
                                start_char: 12,
                                end_line: 2,
                                end_char: 18,
                                parent_decl: Some("caller".into()),
                            }],
                        },
                        WireRefEntry {
                            ident: RefIdent::Const { module: "Main".into(), name: "caller".into() },
                            definition: Some(WireRefLoc {
                                start_line: 2,
                                start_char: 4,
                                end_line: 2,
                                end_char: 10,
                                parent_decl: None,
                            }),
                            usages: vec![],
                        },
                    ],
                    decls: BTreeMap::from([("caller".into(), [2, 0, 2, 20, 2, 4, 2, 10])]),
                }],
            },
        );

        let refs = idx.handle_references(ReferenceParams {
            text_document: TextDocumentIdentifier { uri: uri_b.into() },
            position: Position { line: 2, character: 14 },
            context: ReferenceContext { include_declaration: true },
        });
        assert_eq!(refs.as_array().unwrap().len(), 2);

        let rename = idx
            .handle_rename(RenameParams {
                text_document: TextDocumentIdentifier { uri: uri_b.into() },
                position: Position { line: 2, character: 14 },
                new_name: "helper2".into(),
            })
            .unwrap();
        assert_eq!(rename["changes"][uri_a].as_array().unwrap().len(), 1);
        assert_eq!(rename["changes"][uri_b].as_array().unwrap().len(), 1);

        let imp_by = idx.handle_module_hierarchy_imported_by(LeanModuleHierarchyImportedByParams {
            module: LeanModule { name: "Lib".into(), uri: uri_a.into(), data: None },
        });
        assert_eq!(imp_by.as_array().unwrap().len(), 1);
        assert_eq!(imp_by[0]["module"]["name"], "Main");

        let ch_items = idx.handle_prepare_call_hierarchy(CallHierarchyPrepareParams {
            text_document: TextDocumentIdentifier { uri: uri_a.into() },
            position: Position { line: 0, character: 5 },
        });
        let item: CallHierarchyItem = serde_json::from_value(ch_items[0].clone()).unwrap();
        let incoming = idx.handle_call_hierarchy_incoming(CallHierarchyIncomingCallsParams { item });
        assert_eq!(incoming.as_array().unwrap().len(), 1);
        assert_eq!(incoming[0]["from"]["name"], "caller");
    }

    #[test]
    fn references_of_several_commands_to_one_identifier_are_merged() {
        let at = |line: u32| format!(r#"{{"startLine":{line},"startChar":0,"endLine":{line},"endChar":3,"parentDecl":null}}"#);
        let part = |definition: String, usages: String, decls: &str| {
            format!(r#"{{"references":[{{"ident":{{"kind":"c","m":"M","n":"foo"}},"definition":{definition},"usages":[{usages}]}}],"decls":{{{decls}}}}}"#)
        };
        // A use before the definition's command, the definition, and uses after it. Of two definitions the first counts, of two
        // declarations of a name the last.
        let parts = [
            part("null".into(), at(0), ""),
            part(at(1), String::new(), r#""foo":[1,0,1,9,1,0,1,3]"#),
            part(at(4), format!("{},{}", at(2), at(3)), r#""bar":[2,0,3,9,2,0,2,3],"foo":[5,0,5,9,5,0,5,3]"#),
        ];
        let payload = format!(r#"{{"version":1,"module":"M","isSetupFailure":false,"directImports":[],"parts":[{}]}}"#, parts.join(","));
        let mut idx = ReferenceIndex::default();
        idx.update_worker_refs("file:///ws/M.lean", serde_json::from_str(&payload).unwrap());

        let worker = &idx.workers["M"];
        assert_eq!(worker.refs.len(), 1);
        let foo = &worker.refs[&RefIdent::Const { module: "M".into(), name: "foo".into() }];
        assert_eq!(foo.definition.as_ref().map(|d| d.range.start.line), Some(1));
        assert_eq!(foo.usages.iter().map(|u| u.range.start.line).collect::<Vec<_>>(), [0, 2, 3]);
        assert_eq!(worker.decls.keys().map(String::as_str).collect::<Vec<_>>(), ["bar", "foo"]);
        assert_eq!(worker.decls["foo"].range.start.line, 5);
    }

    #[test]
    fn parse_ilean_v6_flat_alternating_references() {
        let json = br#"{
            "version": 6,
            "module": "Demo.Use",
            "directImports": [["Demo.Defs", false, false, false]],
            "references": [
                [0, "Demo.Defs", "helper"],
                {"definition": null, "usages": [[3, 10, 3, 16, "caller"], [4, 2, 4, 8]]},
                [1, "Demo.Use", "_fvar.42"],
                {"definition": [3, 4, 3, 5], "usages": [[3, 17, 3, 18]]},
                [0, "Demo.Use", "caller"],
                {"definition": [3, 4, 3, 10, "caller"], "usages": []}
            ],
            "decls": {"caller": [3, 0, 4, 10, 3, 4, 3, 10]}
        }"#;
        let parsed = parse_ilean_bytes(json).expect("valid v6 ilean");
        assert_eq!(parsed.module, "Demo.Use");
        assert_eq!(parsed.direct_imports.len(), 1);
        assert_eq!(parsed.direct_imports[0].module, "Demo.Defs");
        assert_eq!(parsed.refs.len(), 2);
        let helper = parsed
            .refs
            .iter()
            .find_map(|(m, n, info)| (m == "Demo.Defs" && n == "helper").then_some(info))
            .expect("helper ref");
        assert!(helper.definition.is_none());
        assert_eq!(helper.usages.len(), 2);
        assert_eq!(helper.usages[0].parent_decl.as_deref(), Some("caller"));
        assert_eq!(helper.usages[1].parent_decl, None);
        assert!(parsed.decls.iter().any(|(k, _)| k == "caller"));
    }

    #[test]
    fn ilean_watch_search_path_and_remove_by_path() {
        let dir = std::env::temp_dir().join(format!("leap-ilean-watch-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("Demo.ilean");
        std::fs::write(
            &file,
            r#"{"version":6,"module":"Demo","directImports":[],"references":[[0,"Demo","foo"],{"definition":[0,0,0,3],"usages":[]}],"decls":{}}"#,
        )
        .unwrap();

        let mut idx = ReferenceIndex::default();
        idx.add_ilean_dirs([dir.clone()]);
        assert!(idx.is_ilean_in_search_path(&file));
        assert!(!idx.is_ilean_in_search_path(Path::new("/nonexistent/outside/Demo.ilean")));

        let loaded = parse_ilean_file(&file).expect("parse ilean");
        idx.add_ileans(vec![loaded]);
        assert!(idx.ileans.contains_key("Demo"));

        std::fs::remove_file(&file).unwrap();
        idx.ilean_changed(&file, None);
        assert!(!idx.ileans.contains_key("Demo"));
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn query_module_matches_exact_fuzzy_open_namespaces_and_ileans() {
        let mut idx = ReferenceIndex::default();
        let uri_open = "file:///ws/OpenMod.lean";
        idx.register_worker(uri_open, "OpenMod", "", &[]);
        idx.update_worker_refs(
            uri_open,
            ModuleRefsNotification {
                version: 1,
                module: "OpenMod".into(),
                is_setup_failure: false,
                direct_imports: vec![],
                parts: vec![ModuleRefsPart {
                    references: vec![
                        WireRefEntry {
                            ident: RefIdent::Const { module: "OpenMod".into(), name: "ActionNs.myUniqueHelperFn".into() },
                            definition: Some(WireRefLoc { start_line: 1, start_char: 4, end_line: 1, end_char: 20, parent_decl: None }),
                            usages: vec![],
                        },
                        WireRefEntry {
                            ident: RefIdent::Const { module: "OpenMod".into(), name: "_private.OpenMod.0.secretFn".into() },
                            definition: Some(WireRefLoc { start_line: 2, start_char: 4, end_line: 2, end_char: 12, parent_decl: None }),
                            usages: vec![],
                        },
                        WireRefEntry {
                            ident: RefIdent::Const { module: "OpenMod".into(), name: "Foo.bar".into() },
                            definition: Some(WireRefLoc { start_line: 3, start_char: 4, end_line: 3, end_char: 7, parent_decl: None }),
                            usages: vec![],
                        },
                        WireRefEntry {
                            ident: RefIdent::Const { module: "OpenMod".into(), name: "Foo.excluded".into() },
                            definition: Some(WireRefLoc { start_line: 4, start_char: 4, end_line: 4, end_char: 12, parent_decl: None }),
                            usages: vec![],
                        },
                        WireRefEntry {
                            ident: RefIdent::Const { module: "OpenMod".into(), name: "Long.RenamedTarget".into() },
                            definition: Some(WireRefLoc { start_line: 5, start_char: 4, end_line: 5, end_char: 17, parent_decl: None }),
                            usages: vec![],
                        },
                    ],
                    decls: BTreeMap::new(),
                }],
            },
        );
        let ilean = parse_ilean_bytes(
            br#"{"version":6,"module":"ExtraMod","directImports":[],"references":[[0,"ExtraMod","extraSpecialValue"],{"definition":[0,4,0,21],"usages":[]}],"decls":{}}"#,
        )
        .expect("parse ilean");
        idx.add_ileans(vec![ilean]);

        // 1. Exact match in unopened .ilean + fuzzy match against namespace-prefixed open worker decl.
        let res = idx.query_module(&[
            LeanModuleQuery { identifier: "extraSpecialValue".into(), open_namespaces: vec![] },
            LeanModuleQuery { identifier: "myUniqueHelperFn".into(), open_namespaces: vec![] },
            LeanModuleQuery { identifier: "secretFn".into(), open_namespaces: vec![] },
            LeanModuleQuery {
                identifier: "bar".into(),
                open_namespaces: vec![OpenNamespace::AllExcept {
                    namespace: "Foo".into(),
                    exceptions: vec!["Foo.excluded".into()],
                }],
            },
            LeanModuleQuery {
                identifier: "excluded".into(),
                open_namespaces: vec![OpenNamespace::AllExcept {
                    namespace: "Foo".into(),
                    exceptions: vec!["Foo.excluded".into()],
                }],
            },
            LeanModuleQuery {
                identifier: "shortAlias".into(),
                open_namespaces: vec![OpenNamespace::Renamed {
                    from: "Long.RenamedTarget".into(),
                    to: "shortAlias".into(),
                }],
            },
        ]);
        assert_eq!(res[0], vec![LeanIdentifier { module: "ExtraMod".into(), decl: "extraSpecialValue".into(), is_exact_match: true }]);
        assert_eq!(res[1], vec![LeanIdentifier { module: "OpenMod".into(), decl: "ActionNs.myUniqueHelperFn".into(), is_exact_match: false }]);
        assert!(res[2].is_empty(), "private decl must be skipped: {:?}", res[2]);
        assert_eq!(res[3], vec![LeanIdentifier { module: "OpenMod".into(), decl: "Foo.bar".into(), is_exact_match: true }]);
        // `Foo.excluded` is in `exceptions`, so it is only a fuzzy match against full name `Foo.excluded`, not exact.
        assert_eq!(res[4].len(), 1);
        assert!(!res[4][0].is_exact_match);
        assert_eq!(res[5], vec![LeanIdentifier { module: "OpenMod".into(), decl: "Long.RenamedTarget".into(), is_exact_match: true }]);

        // Cancellation stops the scan immediately, and `query_module_with_lock` runs per-query under the RwLock.
        let lock = std::sync::RwLock::new(idx);
        let uncancelled = std::sync::atomic::AtomicBool::new(false);
        let locked_res = query_module_with_lock(
            &lock,
            &[
                LeanModuleQuery { identifier: "extraSpecialValue".into(), open_namespaces: vec![] },
                LeanModuleQuery { identifier: "renamedHelper".into(), open_namespaces: vec![] },
            ],
            &uncancelled,
        )
        .expect("uncancelled query_module_with_lock");
        assert_eq!(locked_res.len(), 2);
        assert_eq!(locked_res[0][0].decl, "extraSpecialValue");

        let cancelled = std::sync::atomic::AtomicBool::new(true);
        assert!(
            query_module_with_lock(
                &lock,
                &[LeanModuleQuery { identifier: "extraSpecialValue".into(), open_namespaces: vec![] }],
                &cancelled,
            )
            .is_none()
        );

        // `char_to_lower` is ASCII-only, matching Lean's `Char.toLower` (`Init/Data/Char/Basic.lean:156`).
        assert_eq!(char_to_lower('A'), 'a');
        assert_eq!(char_to_lower('É'), 'É');
        assert_eq!(char_to_lower('Ω'), 'Ω');
        assert!(!contains_in_order_lower_str("é", "É"));
        assert!(contains_in_order_lower_str("É", "É"));
    }

    #[test]
    fn query_module_tie_breaking_matches_name_quick_cmp_and_strict_mergesort() {
        let mut idx = ReferenceIndex::default();
        let mods: Vec<String> = (0..12).map(|i| format!("App.Tie{i:02}")).collect();
        // Mix live workers and unopened `.ilean`s to verify both sort together by `Name.quickCmp`.
        for (i, m) in mods.iter().enumerate() {
            if i % 3 == 0 {
                let uri = format!("file:///ws/{}.lean", m.replace('.', "/"));
                idx.register_worker(&uri, m, "", &[]);
                idx.update_worker_refs(
                    &uri,
                    ModuleRefsNotification {
                        version: 1,
                        module: m.clone(),
                        is_setup_failure: false,
                        direct_imports: vec![],
                        parts: vec![ModuleRefsPart {
                            references: vec![WireRefEntry {
                                ident: RefIdent::Const { module: m.clone(), name: "sharedTie".into() },
                                definition: Some(WireRefLoc { start_line: 0, start_char: 4, end_line: 0, end_char: 13, parent_decl: None }),
                                usages: vec![],
                            }],
                            decls: BTreeMap::new(),
                        }],
                    },
                );
            } else {
                let json = format!(
                    r#"{{"version":6,"module":"{m}","directImports":[],"references":[[0,"{m}","sharedTie"],{{"definition":[0,4,0,13],"usages":[]}}],"decls":{{}}}}"#
                );
                let ilean = parse_ilean_bytes(json.as_bytes()).expect("parse ilean");
                idx.add_ileans(vec![ilean]);
            }
        }
        let got: Vec<String> = idx
            .query_module(&[LeanModuleQuery { identifier: "sharedTie".into(), open_namespaces: vec![] }])[0]
            .iter()
            .map(|id| id.module.clone())
            .collect();
        // Stock iterates `allRefs` in `Name.quickCmp` order and applies `List.mergeSort (·.fastCompare · == .gt)`,
        // reversing equal-score elements before taking the first 10.
        let mut expected = mods;
        expected.sort_by(|a, b| lean_name_quick_cmp(a, b));
        expected.reverse();
        expected.truncate(10);
        assert_eq!(got, expected);

        // Within a single unopened `.ilean` module, equal-score ties follow `(module, name)` string
        // order (matching stock `TreeMap RefIdent`) regardless of interned pool order.
        let mut idx2 = ReferenceIndex::default();
        let multi_json = concat!(
            r#"{"version":6,"module":"App.Multi","directImports":[],"references":["#,
            r#"[0,"App.Multi","NsZ.tieSym"],{"definition":[0,0,0,1],"usages":[]},"#,
            r#"[0,"App.Multi","NsA.tieSym"],{"definition":[1,0,1,1],"usages":[]},"#,
            r#"[0,"App.Multi","NsM.tieSym"],{"definition":[2,0,2,1],"usages":[]}"#,
            r#"],"decls":{}}"#,
        );
        idx2.add_ileans(vec![parse_ilean_bytes(multi_json.as_bytes()).expect("parse multi ilean")]);
        let multi_got: Vec<String> = idx2
            .query_module(&[LeanModuleQuery { identifier: "tieSym".into(), open_namespaces: vec![] }])[0]
            .iter()
            .map(|id| id.decl.clone())
            .collect();
        // `TreeMap RefIdent` yields NsA, NsM, NsZ; strict mergeSort reverses equal-score ties.
        assert_eq!(multi_got, vec!["NsZ.tieSym", "NsM.tieSym", "NsA.tieSym"]);

        // Escaped module names strip guillemets and keep embedded dots in a single component.
        let escaped_hash = lean_name_hash("App.«a.b»");
        let manual_hash = lean_rt::name::mix_hash(
            lean_rt::name::mix_hash(1723, lean_rt::name::string_hash(b"App")),
            lean_rt::name::string_hash(b"a.b"),
        );
        assert_eq!(escaped_hash, manual_hash);
        assert_ne!(escaped_hash, lean_name_hash("App.a.b"));
    }
}
