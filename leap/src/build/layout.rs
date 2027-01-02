//! A project's modules for a file build: its dependencies, the modules of its dependency set, and its own modules, and
//! the build order (the dependency set's order, then the project's modules in an import order). The own modules are
//! those of the stock export whose source file is in the project's checkout, in the export's order, or a Lake plan's.
use std::path::{Path, PathBuf};

#[derive(Clone)]
pub struct Layout {
    /// The modules in build order.
    pub names: Vec<String>,
    /// Each module's imports, as build-order indices with `imports.txt`'s flags (`p` public, `a` import all, `m` meta).
    pub imports: Vec<Vec<(usize, &'static str)>>,
    /// The modules of the plugins of a module's library, whose initializers run, as build-order indices in the order in which Lean loads them, for
    /// each module that has any. It does not import them.
    pub plugins: rustc_hash::FxHashMap<usize, Vec<usize>>,
    /// Each project module's index in the stock export (the dependencies and a plan's modules have none: `usize::MAX`).
    pub stock: Vec<usize>,
    /// Each module's source file: a project module's, and in a plan's layout a dependency's the plan lists (the others
    /// have none: empty).
    pub files: Vec<PathBuf>,
    /// Whether each project module is a module of the module system (`module` in its header; the dependencies: false).
    pub module: Vec<bool>,
    /// The number of dependencies, which come first; the project's own modules follow.
    pub deps: usize,
    /// End index (`>= deps`) of non-root dependency modules placed right after `0..deps` in canonical order
    /// (matching [`crate::cli`]`::Workspace::dependency_set`), so a completed dependency build's kernel image
    /// has the exact module indices the project build's dependency set will use.
    pub dep_end: usize,
    /// The project's modules that cannot be built, each with why: it imports a module that is neither a project module
    /// before it nor in the dependency set, or one of these. They are not in the layout; a build that selects one fails.
    pub unbuildable: rustc_hash::FxHashMap<String, String>,
    /// The modules, by build-order index, of a plan that import what no package of the workspace and no toolchain has, each with the
    /// first such import. Each fails with Lean's error on it, and what imports it is blocked.
    pub missing: rustc_hash::FxHashMap<usize, String>,
    /// Whether each module, by build-order index, is one of a probe's modules without source ([`Layout::probe`]).
    pub sourceless: Vec<bool>,
    /// Each module's `.olean` of stock's build that is up to date for it (its plan row's `olean`), which the build
    /// converts into its artifact when the user's cache has none.
    pub oleans: Vec<Option<PathBuf>>,
}

/// What a module's plan does not take from its file's header, as a setup file says it (`lean --setup`).
#[derive(Clone, Copy, Default)]
pub(super) struct Given {
    pub(super) imports: bool,
    pub(super) module: bool,
}

impl Layout {
    /// The layout of a build of the project checked out at `project` over the dependency set `deps`: the set's modules
    /// in its order, then the project's own modules (those of the stock export `export` whose source is in the
    /// checkout and that the set does not have) in the export's order, which is an import order. A project module imports
    /// project modules and the set's modules; one that imports anything else is unbuildable.
    pub fn new(deps: &super::deps::DependencySet, export: &Path, project: &Path) -> Layout {
        Layout::place(deps, export, project, false)
    }

    /// The layout of a probe of one module (a tactic dump), whose checkout holds that module's source alone, over the
    /// dependency set `deps` without that module: the export's other modules outside the set (the stock command prefix
    /// the probe imports, the project's modules it imports) are project modules without source, which stock's stand in
    /// for.
    pub fn probe(deps: &super::deps::DependencySet, export: &Path, project: &Path) -> Layout {
        Layout::place(deps, export, project, true)
    }

    /// Shared builder for [`Layout::new`] and [`Layout::probe`]; expects `imports.txt` flags in canonical `pam` order.
    fn place(deps: &super::deps::DependencySet, export: &Path, project: &Path, probe: bool) -> Layout {
        let read = |f: &str| std::fs::read_to_string(export.join(f)).unwrap_or_else(|e| panic!("{f}: {e}"));
        let stock_names: Vec<String> = read("modules.txt").lines().map(String::from).collect();
        let stock_imports: Vec<Vec<(usize, &'static str)>> = (read("imports.txt").lines())
            .map(|l| {
                (l.split_whitespace())
                    .map(|t| {
                        let k = t.trim_end_matches(['p', 'a', 'm']);
                        let f = &t[k.len()..];
                        let flags = super::deps::import_flags_str(f.contains('p'), f.contains('a'), f.contains('m'));
                        assert_eq!(flags, f, "unexpected import flags in imports.txt: {f:?}");
                        (k.parse().expect("imports.txt"), flags)
                    })
                    .collect()
            })
            .collect();
        #[derive(serde::Deserialize)]
        struct VisibilityHeader { module: bool }
        let visibility = read("visibility.jsonl");
        let visibility: Vec<&str> = visibility.lines().collect();
        let mut names: Vec<String> = deps.names().map(String::from).collect();
        let mut imports = deps.imports();
        let mut stock = vec![usize::MAX; names.len()];
        let mut files = vec![PathBuf::new(); names.len()];
        let mut module = vec![false; names.len()];
        let mut index: rustc_hash::FxHashMap<&str, usize> = deps.names().enumerate().map(|(k, n)| (n, k)).collect();
        let mut unbuildable = rustc_hash::FxHashMap::default();
        let mut sourceless = vec![false; names.len()];
        for (i, name) in stock_names.iter().enumerate() {
            let has_source = source(project, name).is_file();
            if !(has_source || probe) || index.contains_key(name.as_str()) { continue; }
            let k = names.len();
            let own: Result<Vec<_>, String> = stock_imports[i].iter().map(|&(j, f)| {
                let imported = &stock_names[j];
                match (index.get(imported.as_str()), unbuildable.get(imported)) {
                    (Some(&j), _) => Ok((j, f)),
                    (None, Some(why)) => Err(format!("{name} imports {imported}, which cannot be built: {why}")),
                    (None, None) => Err(format!("{name} imports {imported}, which is neither a project module before it nor in its dependency set")),
                }
            }).collect();
            let own = match own {
                Ok(own) => own,
                Err(why) => { unbuildable.insert(name.clone(), why); continue; }
            };
            index.insert(name.as_str(), k);
            names.push(name.clone());
            imports.push(own);
            stock.push(i);
            // Synthetic stock-export checkouts (package graphs and test shards) map module names to real package files
            // with symlinks, so canonicalize here; Lake plans (`Layout::plan`) keep Lake's lexical `mod.leanFile`.
            let src = source(project, name);
            files.push(src.canonicalize().unwrap_or(src));
            let header: VisibilityHeader = serde_json::from_str(visibility[i]).expect("module flag in visibility.jsonl");
            module.push(header.module);
            sourceless.push(!has_source);
        }
        let oleans = vec![None; names.len()];
        let deps_len = deps.modules.len();
        Layout { deps: deps_len, dep_end: deps_len, names, imports, plugins: Default::default(), stock, files, module, unbuildable, missing: Default::default(), sourceless, oleans }
    }

    /// The layout of a build of the Lake plan `plan` over the dependency set `deps`: the set's modules in its order, then
    /// the plan's modules the set does not have in its order, an import order. A plan module imports plan modules before
    /// it and the set's modules; one that imports anything else fails ([`Layout::missing`]).
    pub fn plan(deps: &super::deps::DependencySet, plan: &super::plan::Plan) -> Layout {
        let mut names: Vec<String> = deps.names().map(String::from).collect();
        let mut imports = deps.imports();
        let n = names.len();
        let (mut stock, mut files, mut module, mut sourceless) = (vec![usize::MAX; n], vec![PathBuf::new(); n], vec![false; n], vec![false; n]);
        let mut oleans = vec![None; n];
        let mut index: rustc_hash::FxHashMap<&str, usize> = deps.names().enumerate().map(|(k, n)| (n, k)).collect();
        let mut missing = rustc_hash::FxHashMap::default();
        let mut plugins = rustc_hash::FxHashMap::default();
        // Trimmed workspace run plans omit modules already in `deps`, leaving their `files[k]` empty;
        // trimming is disabled whenever stock `.olean` conversions need set-module source paths.
        for m in &plan.modules {
            if let Some(&k) = index.get(m.name.as_str()) {
                files[k] = m.file.clone();
            }
        }
        // Place non-root dependency modules first in canonical order (matching `Workspace::dependency_set`) when none
        // imports a root module, so the dependency build's kernel image has the exact module indices of the dependency set.
        let remaining: Vec<&super::plan::Module> = plan.modules.iter().filter(|m| !index.contains_key(m.name.as_str())).collect();
        let (canonical_deps, dep_mods_len, ordered): (bool, usize, Vec<&super::plan::Module>) =
            if remaining.iter().any(|m| m.package != plan.root) {
                let dep_set_names: rustc_hash::FxHashSet<&str> = plan.dependencies().iter().map(|m| m.name.as_str()).collect();
                let dep_mods: Vec<&super::plan::Module> =
                    remaining.iter().copied().filter(|m| dep_set_names.contains(m.name.as_str())).collect();
                let root_mods: Vec<&super::plan::Module> =
                    remaining.iter().copied().filter(|m| !dep_set_names.contains(m.name.as_str())).collect();
                let root_names: rustc_hash::FxHashSet<&str> = root_mods.iter().map(|m| m.name.as_str()).collect();
                let canonical_deps = !dep_mods.is_empty()
                    && dep_mods.iter().all(|m| m.dependencies().all(|d| !root_names.contains(d)));
                if canonical_deps {
                    let dep_mods_len = dep_mods.len();
                    let order = super::plan::dependency_order(&dep_mods);
                    (true, dep_mods_len, order.into_iter().map(|k| dep_mods[k]).chain(root_mods).collect())
                } else {
                    (false, 0, remaining)
                }
            } else {
                (false, 0, remaining)
            };
        let mut dep_end = deps.modules.len();
        let mut dep_all_buildable = canonical_deps;
        for (pos, m) in ordered.into_iter().enumerate() {
            let own = m.imports.iter().filter_map(|i| Some((*index.get(i.module.as_str())?, i.flags()))).collect();
            if !m.plugins.is_empty() {
                plugins.insert(names.len(), m.plugins.iter().filter_map(|p| index.get(p.as_str()).copied()).collect());
            }
            if let Some(import) = m.dependencies().find(|d| !index.contains_key(d)) {
                missing.insert(names.len(), import.to_owned());
                if pos < dep_mods_len { dep_all_buildable = false; }
            }
            index.insert(m.name.as_str(), names.len());
            names.push(m.name.clone());
            imports.push(own);
            stock.push(usize::MAX);
            files.push(m.file.clone());
            module.push(m.module);
            sourceless.push(false);
            oleans.push(m.olean.clone());
            if dep_all_buildable && pos < dep_mods_len {
                dep_end = names.len();
            }
        }
        if !dep_all_buildable { dep_end = deps.modules.len(); }
        Layout { deps: deps.modules.len(), dep_end, names, imports, plugins, stock, files, module, unbuildable: Default::default(), missing, sourceless, oleans }
    }

    /// Stock's visibility rows of the project's modules (the stock export's `visibility.jsonl`), by stock index, to
    /// compare built modules and install stand-ins.
    pub fn project_visibility(&self, export: &Path) -> rustc_hash::FxHashMap<usize, String> {
        let visibility = std::fs::read_to_string(export.join("visibility.jsonl")).expect("visibility.jsonl");
        let rows: Vec<_> = visibility.lines().collect();
        self.stock[self.deps..].iter().map(|&stock| (stock, rows[stock].to_owned())).collect()
    }

    /// Which modules, by build-order index, a build of the project modules `only` takes: those and the project
    /// modules they import, directly or not; all project modules when `only` is empty. Selecting an unbuildable module
    /// fails the build.
    pub fn closure(&self, only: &[String]) -> Vec<bool> {
        if only.is_empty() && let Some(why) = self.unbuildable.values().min() {
            panic!("{why}");
        }
        let mut take: Vec<bool> = (0..self.names.len()).map(|k| k >= self.deps && only.is_empty()).collect();
        // For large batches, find the first match of each requested name in one pass over the project.
        let mut wanted = rustc_hash::FxHashMap::default();
        if only.len() > 32 {
            wanted.extend(only.iter().map(|m| (m.as_str(), None)));
            let mut remaining = wanted.len();
            for k in self.deps..self.names.len() {
                if let Some(slot @ None) = wanted.get_mut(self.names[k].as_str()) {
                    *slot = Some(k);
                    remaining -= 1;
                    if remaining == 0 { break; }
                }
            }
        }
        let mut todo: Vec<usize> = only.iter().map(move |m| {
            let target = if wanted.is_empty() {
                (self.deps..self.names.len()).find(|&k| self.names[k] == *m)
            } else {
                wanted[m.as_str()]
            };
            target.unwrap_or_else(|| match self.unbuildable.get(m) {
                Some(why) => panic!("{why}"),
                None => panic!("{m} is not a module of the project"),
            })
        }).collect();
        while let Some(k) = todo.pop() {
            if !take[k] {
                take[k] = true;
                todo.extend(self.dependencies(k).filter(|&j| j >= self.deps));
            }
        }
        take
    }

    /// Align workspace module indices (`self.deps..`) to match a cached workspace-prefix kernel image whose
    /// workspace entries occupy indices `(idx, name)` with `idx >= self.deps` (sparse indices allowed).
    ///
    /// Selected modules present in `ws_entries` are placed at their exact image indices; image entries absent from
    /// this build (or unselected) and any index gaps occupy unselected placeholder slots so kernel indices stay
    /// identical without installing or touching them in the elaborator; remaining modules are appended in their
    /// existing order. Returns the `old_k -> new_k` map on success, or `None` (leaving `self` and `selected`
    /// unchanged) if the mapping would violate uniqueness or topological import order.
    pub fn align_to_ws_kernel(
        &mut self,
        ws_entries: &[(u32, String)],
        selected: &mut Vec<bool>,
    ) -> Option<Vec<Option<usize>>> {
        if self.dep_end != self.deps || ws_entries.is_empty() || selected.len() != self.names.len() {
            return None;
        }
        let dep_names: rustc_hash::FxHashSet<&str> = self.names[..self.deps].iter().map(String::as_str).collect();
        let mut seen_ws = rustc_hash::FxHashSet::with_capacity_and_hasher(ws_entries.len(), Default::default());
        let mut max_idx = self.deps;
        for (idx, w) in ws_entries {
            let idx = *idx as usize;
            if idx < self.deps || dep_names.contains(w.as_str()) || !seen_ws.insert(w.as_str()) {
                return None;
            }
            max_idx = max_idx.max(idx);
        }
        let ws_span = max_idx - self.deps + 1;
        let mut slot_names: Vec<Option<&str>> = vec![None; ws_span];
        for (idx, w) in ws_entries {
            let off = *idx as usize - self.deps;
            if slot_names[off].replace(w.as_str()).is_some() {
                return None;
            }
        }
        let old_n = self.names.len();
        let mut old_by_name: rustc_hash::FxHashMap<&str, usize> =
            rustc_hash::FxHashMap::with_capacity_and_hasher(old_n - self.deps, Default::default());
        for k in self.deps..old_n {
            old_by_name.insert(self.names[k].as_str(), k);
        }
        let mut old_to_new: Vec<Option<usize>> = vec![None; old_n];
        for k in 0..self.deps {
            old_to_new[k] = Some(k);
        }
        let mut placed_old = vec![false; old_n];
        let mut names = self.names[..self.deps].to_vec();
        let mut imports = self.imports[..self.deps].to_vec();
        let mut stock = self.stock[..self.deps].to_vec();
        let mut files = self.files[..self.deps].to_vec();
        let mut module = self.module[..self.deps].to_vec();
        let mut sourceless = self.sourceless[..self.deps].to_vec();
        let mut oleans = self.oleans[..self.deps].to_vec();
        let mut new_selected = selected[..self.deps].to_vec();

        for slot in slot_names {
            let new_k = names.len();
            if let Some(w) = slot {
                if let Some(&old_k) = old_by_name.get(w) {
                    placed_old[old_k] = true;
                    if selected[old_k] {
                        old_to_new[old_k] = Some(new_k);
                        names.push(self.names[old_k].clone());
                        imports.push(Vec::new());
                        stock.push(self.stock[old_k]);
                        files.push(self.files[old_k].clone());
                        module.push(self.module[old_k]);
                        sourceless.push(self.sourceless[old_k]);
                        oleans.push(self.oleans[old_k].clone());
                        new_selected.push(true);
                        continue;
                    }
                }
                names.push(w.to_owned());
            } else {
                names.push(format!("__leap_ws_gap_{new_k}"));
            }
            imports.push(Vec::new());
            stock.push(usize::MAX);
            files.push(PathBuf::new());
            module.push(false);
            sourceless.push(true);
            oleans.push(None);
            new_selected.push(false);
        }
        for old_k in self.deps..old_n {
            if placed_old[old_k] {
                continue;
            }
            let new_k = names.len();
            old_to_new[old_k] = Some(new_k);
            names.push(self.names[old_k].clone());
            imports.push(Vec::new());
            stock.push(self.stock[old_k]);
            files.push(self.files[old_k].clone());
            module.push(self.module[old_k]);
            sourceless.push(self.sourceless[old_k]);
            oleans.push(self.oleans[old_k].clone());
            new_selected.push(selected[old_k]);
        }
        let mut plugins = rustc_hash::FxHashMap::default();
        for old_k in self.deps..old_n {
            let Some(new_k) = old_to_new[old_k] else { continue };
            if !new_selected[new_k] {
                continue;
            }
            let mut remapped = Vec::with_capacity(self.imports[old_k].len());
            for &(j, flags) in &self.imports[old_k] {
                let nj = old_to_new[j]?;
                if nj >= new_k {
                    return None;
                }
                remapped.push((nj, flags));
            }
            imports[new_k] = remapped;
            if let Some(own) = self.plugins.get(&old_k) {
                plugins.insert(new_k, own.iter().map(|&j| old_to_new[j].filter(|&nj| nj < new_k)).collect::<Option<_>>()?);
            }
        }
        self.names = names;
        self.imports = imports;
        self.plugins = plugins;
        self.stock = stock;
        self.files = files;
        self.module = module;
        self.sourceless = sourceless;
        self.oleans = oleans;
        self.missing = std::mem::take(&mut self.missing).into_iter().filter_map(|(k, import)| Some((old_to_new[k]?, import))).collect();
        *selected = new_selected;
        Some(old_to_new)
    }

    /// Why the header of module `k`'s source, as the parser read it (whether it says `module`, and its imports), does not fit the one that the build was planned with, for its
    /// user: none when it has the same imports in the same order, which a program sees, apart from what is `given`. `with_lang` is
    /// the source if it has a `#lang` line, which the parser does not get.
    pub(super) fn header_changed(&self, k: usize, header: &(bool, Vec<super::plan::Import>), with_lang: Option<&str>, given: Given) -> Option<String> {
        use std::collections::BTreeSet;
        if self.sourceless[k] { return None; }
        let planned: Vec<(&str, &str)> = self.imports[k].iter().map(|&(j, flags)| (self.names[j].as_str(), flags)).collect();
        let fits = |(is_module, imports): &(bool, Vec<super::plan::Import>)| (given.module || *is_module == self.module[k])
            && (given.imports || imports.iter().map(|i| (i.module.as_str(), i.flags())).eq(planned.iter().copied()));
        if fits(header) { return None; }
        let now: BTreeSet<&str> = header.1.iter().map(|i| i.module.as_str()).collect();
        let before: BTreeSet<&str> = planned.iter().map(|(m, _)| *m).collect();
        let only_in = |a: &BTreeSet<&str>, b: &BTreeSet<&str>| a.difference(b).map(|m| format!("`{m}`")).collect::<Vec<_>>().join(", ");
        let (added, removed) = (only_in(&now, &before), only_in(&before, &now));
        if with_lang.is_some_and(|s| super::plan::lake_imports(s).is_ok_and(|header| fits(&header))) {
            let imports = if added.is_empty() { String::new() } else { format!(": it imports {added}") };
            return Some(format!("the file's header is below its `#lang` line, where Lake does not read it{imports}"));
        }
        let what = match (added.is_empty(), removed.is_empty()) {
            (false, false) => format!("it imports {added} now, and no longer {removed}"),
            (false, true) => format!("it also imports {added} now"),
            (true, false) => format!("it no longer imports {removed}"),
            (true, true) => "it imports the same modules in another way now".to_owned(),
        };
        Some(format!("the file's header changed after this build began: {what}. Run the build again to build the file as it is now."))
    }

    /// Module `k`'s planned imports as the parser takes them, each module once for its terms and its code.
    pub(super) fn parser_imports(&self, k: usize) -> Vec<crate::parse::state::Import> {
        let mut imports: Vec<crate::parse::state::Import> = Vec::new();
        for &(j, flags) in &self.imports[k] {
            let (module, exported, all) = (&self.names[j], flags.contains('p'), flags.contains('a'));
            if imports.iter().any(|i| i.module == *module && i.exported == exported && i.all == all) { continue; }
            imports.push(crate::parse::state::Import { module: module.clone(), exported, all });
        }
        imports
    }

    /// The modules that are built before module `k`: those it imports, and its library's plugins.
    pub fn dependencies(&self, k: usize) -> impl Iterator<Item = usize> + '_ {
        self.imports[k].iter().map(|&(j, _)| j).chain(self.plugins.get(&k).into_iter().flatten().copied())
    }

    /// The plugins of module `k`'s library with their digests, none while `digests` has not those of one.
    pub(super) fn plugin_digests(&self, k: usize, digests: impl Fn(usize) -> Option<super::interface::ModuleDigests>) -> Option<Vec<(&str, super::interface::ModuleDigests)>> {
        self.plugins.get(&k).into_iter().flatten().map(|&j| Some((self.names[j].as_str(), digests(j)?))).collect()
    }

    /// The dependency modules the selected build imports directly or has as plugins, in build order.
    pub fn roots(&self, order: &[usize]) -> Vec<&str> {
        let mut is_root = vec![false; self.deps];
        for &k in order {
            for j in self.dependencies(k) {
                if j < self.deps {
                    is_root[j] = true;
                }
            }
        }
        (0..self.deps).filter(|&j| is_root[j]).map(|j| self.names[j].as_str()).collect()
    }

    /// Every module in `0..self.names.len()` reachable from `order` (including `order` itself and its
    /// transitive imports across both workspace modules and dependency sets).
    pub fn reachable(&self, order: &[usize]) -> Vec<bool> {
        let mut seen = vec![false; self.names.len()];
        let mut stack = Vec::with_capacity(order.len());
        for &k in order {
            if k < seen.len() && !seen[k] {
                seen[k] = true;
                stack.push(k);
            }
        }
        while let Some(k) = stack.pop() {
            for j in self.dependencies(k) {
                if j < seen.len() && !seen[j] {
                    seen[j] = true;
                    stack.push(j);
                }
            }
        }
        seen
    }

    /// Dependency roots for the meta layer, canonicalizing the external dependency layer
    /// (`toolchain_len..dep_layer_end`) to its own leaf modules whenever `order` reaches that layer.
    /// Every target build over the same external dependency set (or a workspace-prefix set layered
    /// over it) then traverses the same external module prefix in the same order and shares one
    /// `startup/` index and IR function directory cache.
    pub fn canonical_roots(
        &self,
        order: &[usize],
        toolchain_len: usize,
        dep_layer_end: usize,
    ) -> Vec<&str> {
        let dep_layer_end = dep_layer_end.min(self.deps);
        if dep_layer_end <= toolchain_len {
            return self.roots(order);
        }
        let mut is_root = vec![false; self.deps];
        let mut reaches_ext = false;
        let mut seen_ws = Vec::new();
        let mut stack = Vec::new();
        for &k in order {
            for j in self.dependencies(k) {
                if j < self.deps {
                    is_root[j] = true;
                    if j >= toolchain_len && !reaches_ext {
                        if j < dep_layer_end {
                            reaches_ext = true;
                        } else {
                            if seen_ws.is_empty() {
                                seen_ws.resize(self.deps - dep_layer_end, false);
                            }
                            let ws_i = j - dep_layer_end;
                            if !seen_ws[ws_i] {
                                seen_ws[ws_i] = true;
                                stack.push(j);
                            }
                        }
                    }
                }
            }
        }
        while !reaches_ext && let Some(k) = stack.pop() {
            for j in self.dependencies(k) {
                if j >= toolchain_len && j < self.deps {
                    if j < dep_layer_end {
                        reaches_ext = true;
                        break;
                    }
                    let ws_i = j - dep_layer_end;
                    if !seen_ws[ws_i] {
                        seen_ws[ws_i] = true;
                        stack.push(j);
                    }
                }
            }
        }
        if !reaches_ext {
            return (0..self.deps).filter(|&j| is_root[j]).map(|j| self.names[j].as_str()).collect();
        }
        let ext_len = dep_layer_end - toolchain_len;
        let mut imported_in_ext = vec![false; ext_len];
        for k in toolchain_len..dep_layer_end {
            for j in self.dependencies(k) {
                if j >= toolchain_len && j < dep_layer_end {
                    imported_in_ext[j - toolchain_len] = true;
                }
            }
        }
        let mut roots = Vec::new();
        // External dependency layer leaves first so `load_images` produces the exact same ordered
        // prefix for `0..dep_layer_end` across all targets and workspace-prefix sets.
        for j in toolchain_len..dep_layer_end {
            if !imported_in_ext[j - toolchain_len] {
                roots.push(self.names[j].as_str());
            }
        }
        // Directly imported toolchain modules (e.g. `Lake`) and workspace-prefix layer roots
        // (`dep_layer_end..self.deps`) follow after the canonical external prefix so `startup/`
        // prefix reuse hits the full external layer.
        for j in 0..toolchain_len {
            if is_root[j] {
                roots.push(self.names[j].as_str());
            }
        }
        for j in dep_layer_end..self.deps {
            if is_root[j] {
                roots.push(self.names[j].as_str());
            }
        }
        roots
    }
}

/// The source file of module `m` in the stock-export checkout at `project`, whose files are links named as the export
/// names the modules, quotes included (`elab/«1058».lean`).
pub fn source(project: &Path, m: &str) -> PathBuf {
    project.join(m.replace('.', "/") + ".lean")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_layout(deps: usize, ws: &[(&str, &[usize])]) -> Layout {
        let mut names: Vec<String> = (0..deps).map(|i| format!("Dep{i}")).collect();
        let mut imports: Vec<Vec<(usize, &'static str)>> = vec![Vec::new(); deps];
        for (name, imps) in ws {
            names.push((*name).to_string());
            imports.push(imps.iter().map(|&j| (j, "")).collect());
        }
        let n = names.len();
        Layout { plugins: Default::default(),
            deps,
            dep_end: deps,
            names,
            imports,
            stock: vec![usize::MAX; n],
            files: (0..n).map(|i| PathBuf::from(format!("m{i}.lean"))).collect(),
            module: vec![false; n],
            unbuildable: Default::default(), missing: Default::default(),
            sourceless: vec![false; n],
            oleans: vec![None; n],
        }
    }

    #[test]
    fn closure_keeps_the_first_project_match_after_repeated_lookups() {
        let mut layout = test_layout(1, &[("Base", &[0]), ("Plugin", &[1]), ("A", &[]), ("A", &[]), ("B", &[])]);
        layout.plugins.insert(3, vec![2]);
        let mut targets = vec!["B".to_owned(); 64];
        targets.push("A".to_owned());
        assert_eq!(layout.closure(&targets), [false, true, true, true, false, true]);
    }

    #[test]
    fn align_to_ws_kernel_reuses_superset_and_leaves_extras_unselected() {
        // Cached image had [Extra, A, B] at indices [2, 3, 4].
        // Sibling build has [A, B, Target] at indices [2, 3, 4].
        let mut layout = test_layout(2, &[("A", &[0]), ("B", &[2]), ("Target", &[3])]);
        let mut selected = layout.closure(&["Target".into()]);
        layout.missing.insert(4, "Gone".into());
        let ws_entries: Vec<(u32, String)> = [(2, "Extra"), (3, "A"), (4, "B")]
            .into_iter().map(|(i, s)| (i, String::from(s))).collect();
        let remap = layout.align_to_ws_kernel(&ws_entries, &mut selected).expect("superset alignment");
        assert_eq!(layout.missing, [(5, "Gone".into())].into_iter().collect(), "Target's");
        assert_eq!(layout.names, vec!["Dep0", "Dep1", "Extra", "A", "B", "Target"]);
        assert_eq!(selected, vec![false, false, false, true, true, true]);
        assert_eq!(layout.imports[2], vec![]);
        assert_eq!(layout.imports[3], vec![(0, "")]);
        assert_eq!(layout.imports[4], vec![(3, "")]);
        assert_eq!(layout.imports[5], vec![(4, "")]);
        assert_eq!(remap, vec![Some(0), Some(1), Some(3), Some(4), Some(5)]);
    }

    #[test]
    fn align_to_ws_kernel_appends_delta_for_partial_prefix() {
        // Cached image had [A, B] at [2, 3]; build has [Extra, A, B, Delta, Target].
        let mut layout = test_layout(2, &[("Extra", &[0]), ("A", &[1]), ("B", &[3]), ("Delta", &[2, 4]), ("Target", &[5])]);
        let mut selected = layout.closure(&["Target".into()]);
        let ws_entries: Vec<(u32, String)> = [(2, "A"), (3, "B")]
            .into_iter().map(|(i, s)| (i, String::from(s))).collect();
        layout.align_to_ws_kernel(&ws_entries, &mut selected).expect("partial prefix alignment");
        assert_eq!(layout.names, vec!["Dep0", "Dep1", "A", "B", "Extra", "Delta", "Target"]);
        assert_eq!(selected, vec![false, false, true, true, true, true, true]);
        assert_eq!(layout.imports[5], vec![(4, ""), (3, "")]);
        assert_eq!(layout.imports[6], vec![(5, "")]);
    }

    #[test]
    fn align_to_ws_kernel_supports_sparse_indices_with_gaps() {
        // Cached targeted build had A at 2 and B at 4 (index 3 was an unselected gap).
        let mut layout = test_layout(2, &[("A", &[0]), ("B", &[2]), ("Target", &[3])]);
        let mut selected = layout.closure(&["Target".into()]);
        let ws_entries: Vec<(u32, String)> = [(2, "A"), (4, "B")]
            .into_iter().map(|(i, s)| (i, String::from(s))).collect();
        let remap = layout.align_to_ws_kernel(&ws_entries, &mut selected).expect("sparse alignment");
        assert_eq!(layout.names, vec!["Dep0", "Dep1", "A", "__leap_ws_gap_3", "B", "Target"]);
        assert_eq!(selected, vec![false, false, true, false, true, true]);
        assert_eq!(layout.imports[4], vec![(2, "")]);
        assert_eq!(layout.imports[5], vec![(4, "")]);
        assert_eq!(remap, vec![Some(0), Some(1), Some(2), Some(4), Some(5)]);
    }

    #[test]
    fn align_to_ws_kernel_rejects_topological_inversion_without_mutating() {
        // Image order [B, A] conflicts with B importing A.
        let mut layout = test_layout(1, &[("A", &[0]), ("B", &[1])]);
        let orig_names = layout.names.clone();
        let mut selected = layout.closure(&["B".into()]);
        let orig_selected = selected.clone();
        let ws_entries: Vec<(u32, String)> = [(1, "B"), (2, "A")]
            .into_iter().map(|(i, s)| (i, String::from(s))).collect();
        assert!(layout.align_to_ws_kernel(&ws_entries, &mut selected).is_none());
        assert_eq!(layout.names, orig_names);
        assert_eq!(selected, orig_selected);
    }

    #[test]
    fn canonical_roots_unifies_single_target_and_full_builds_over_external_layer() {
        // 0: Init, 1: Lake (toolchain_len = 2)
        // 2: ExtA -> [0], 3: ExtB -> [2], 4: ExtC -> [0] (dep_layer_end = 5)
        // 5: AppA -> [2], 6: AppB -> [4], 7: AppToolchainOnly -> [0, 1], 8: AppWithLake -> [1, 2]
        let mut layout = test_layout(5, &[
            ("AppA", &[2]),
            ("AppB", &[4]),
            ("AppToolchainOnly", &[0, 1]),
            ("AppWithLake", &[1, 2]),
        ]);
        layout.names[0] = "Init".into();
        layout.names[1] = "Lake".into();
        layout.names[2] = "ExtA".into();
        layout.names[3] = "ExtB".into();
        layout.names[4] = "ExtC".into();
        layout.imports[1] = vec![(0, "")];
        layout.imports[2] = vec![(0, "")];
        layout.imports[3] = vec![(2, "")];
        layout.imports[4] = vec![(0, "")];

        // Single targets importing different external modules share identical canonical roots.
        assert_eq!(layout.canonical_roots(&[5], 2, 5), vec!["ExtB", "ExtC"]);
        assert_eq!(layout.canonical_roots(&[6], 2, 5), vec!["ExtB", "ExtC"]);
        assert_eq!(layout.canonical_roots(&[5, 6], 2, 5), vec!["ExtB", "ExtC"]);
        // A pure-toolchain target does not pull in the external dependency layer.
        assert_eq!(layout.canonical_roots(&[7], 2, 5), vec!["Init", "Lake"]);
        // Extra toolchain imports follow the canonical external prefix so startup prefix reuse hits.
        assert_eq!(layout.canonical_roots(&[8], 2, 5), vec!["ExtB", "ExtC", "Lake"]);
    }

    #[test]
    fn canonical_roots_keeps_external_prefix_before_ws_set_layer() {
        // 0: Init (toolchain_len = 1)
        // 1: ExtA -> [0], 2: ExtB -> [1], 3: ExtC -> [0] (dep_layer_end = 4)
        // 4: WsPure -> [0], 5: WsMath -> [1] (ws-set layer 4..6)
        // 6: TargetPure -> [4], 7: TargetMath -> [5]
        let mut layout = test_layout(6, &[("TargetPure", &[4]), ("TargetMath", &[5])]);
        layout.names[0] = "Init".into();
        layout.names[1] = "ExtA".into();
        layout.names[2] = "ExtB".into();
        layout.names[3] = "ExtC".into();
        layout.names[4] = "WsPure".into();
        layout.names[5] = "WsMath".into();
        layout.imports[1] = vec![(0, "")];
        layout.imports[2] = vec![(1, "")];
        layout.imports[3] = vec![(0, "")];
        layout.imports[4] = vec![(0, "")];
        layout.imports[5] = vec![(1, "")];

        // Target reaching external deps through a ws-set module puts canonical external leaves first.
        assert_eq!(layout.canonical_roots(&[7], 1, 4), vec!["ExtB", "ExtC", "WsMath"]);
        // Target reaching only pure-toolchain ws-set modules does not pull in external deps.
        assert_eq!(layout.canonical_roots(&[6], 1, 4), vec!["WsPure"]);
        // A ws-set over a pure toolchain (`dep_layer_end == toolchain_len`) keeps direct roots.
        assert_eq!(layout.canonical_roots(&[7], 1, 1), vec!["WsMath"]);
        // Reachable closure of TargetPure excludes external deps and unrelated ws modules.
        assert_eq!(layout.reachable(&[6]), vec![true, false, false, false, true, false, true, false]);
    }

    #[test]
    fn a_header_fits_its_plan_with_the_same_imports_in_the_same_order() {
        let mut layout = test_layout(1, &[("A", &[0]), ("B", &[0]), ("C", &[0, 0, 1, 2])]);
        layout.names[0] = "Init".into();
        // As Lake reads `import A` and `import B`: Init twice, once for its code.
        layout.imports[3] = vec![(0, "p"), (0, "pm"), (1, "p"), (2, "p")];
        let none = Given::default();
        let read = |text: &str| crate::parse::module::parse_raw_header(text).unwrap();
        let changed = |layout: &Layout, text: &str| layout.header_changed(3, &read(text), None, none);
        for same in ["import A\nimport B\n", "/- x -/ import A\nimport B\n\ntheorem t := x\n", "import A\nimport B\ndef a := 1"] { assert_eq!(changed(&layout, same), None, "{same}"); }
        for (text, what) in [("import A\nimport B\nimport C.D\n", "it also imports `C.D` now"), ("import B\n", "it no longer imports `A`"),
            ("import A\nimport E\nimport F\n", "it imports `E`, `F` now, and no longer `B`"), ("prelude\nimport A\nimport B\n", "it no longer imports `Init`"),
            ("import B\nimport A\n", "it imports the same modules in another way now"), ("import A\nimport B\nimport A\n", "it imports the same modules in another way now"),
            ("module\nimport A\nimport B\n", "it imports the same modules in another way now")]
        {
            assert!(changed(&layout, text).is_some_and(|reason| reason.contains(&format!(": {what}. Run"))), "{text}: {:?}", changed(&layout, text));
        }
        // What a setup file gives is not the header's, and the rest is.
        let (imports, module) = (Given { imports: true, module: false }, Given { imports: false, module: true });
        assert_eq!(layout.header_changed(3, &read("import E\n"), None, imports), None);
        assert!(layout.header_changed(3, &read("module\nimport E\n"), None, imports).is_some());
        layout.module[3] = true;
        assert_eq!(layout.header_changed(3, &read("import A\nimport B\n"), None, module), None);
        assert!(layout.header_changed(3, &read("import A\n"), None, module).is_some());
        layout.module[3] = false;
        // Lake sees no imports below a `#lang` line, and the parser does.
        let (text, with_lang) = ("\nimport A\nimport B\n", "#lang lean4\nimport A\nimport B\n");
        assert_eq!(layout.header_changed(3, &read(text), Some(with_lang), none), None, "planned as `lean` reads it");
        layout.imports[3].truncate(2);
        assert!(layout.header_changed(3, &read(text), Some(with_lang), none).is_some_and(|reason| reason.ends_with("does not read it: it imports `A`, `B`")));
        assert!(layout.header_changed(3, &read("\nmodule\n"), Some("#lang lean4\nmodule\n"), none).is_some_and(|reason| reason.ends_with("does not read it")));
        assert_eq!(layout.header_changed(3, &read("\ndef a := 1\n"), Some("#lang lean4\ndef a := 1\n"), none), None);
        layout.sourceless[3] = true;
        assert_eq!(changed(&layout, "import B\n"), None);
    }

    #[test]
    fn import_flags_str_matches_char_builder() {
        for p in [false, true] {
            for a in [false, true] {
                for m in [false, true] {
                    let expected: String = [(p, 'p'), (a, 'a'), (m, 'm')]
                        .into_iter()
                        .filter(|(on, _)| *on)
                        .map(|(_, c)| c)
                        .collect();
                    assert_eq!(super::super::deps::import_flags_str(p, a, m), expected);
                }
            }
        }
    }
}
