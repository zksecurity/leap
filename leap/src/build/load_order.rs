//! Which shared libraries `lean` loads before it elaborates a module, and in which order: what Lake puts into a module's setup
//! (`Lake.computeModuleDeps`, `Lake/Build/Module.lean`). leap builds no shared library of Lean code. Such a library is
//! a label in the list, with the dependencies that Lake's build of it has.
#![forbid(unsafe_code)]

use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::cell::OnceCell;
use std::path::{Path, PathBuf};

/// A shared library that a target of the project builds (`Lake.Dynlib`).
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub struct Foreign {
    pub name: String,
    pub path: PathBuf,
    pub plugin: bool,
    pub deps: Vec<Foreign>,
    pub runtime_only_deps: Vec<Foreign>,
}

/// What a library's `moreLinkLibs` and `dynlibs` name.
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub enum Linked {
    Foreign(Foreign),
    /// The shared library of a library of Lean code (`LIBRARY:shared`), by its package and name, which can link C code.
    Library(String, String),
    /// That of a module (`+MODULE:dynlib`).
    Module(String),
}

/// What Lake tells of a library for the order (LakeOptions' `loadOrderJ`).
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
pub struct Facts {
    pub shared: String,
    pub plugin: bool,
    pub precompile: bool,
    /// Its modules in the order of Lake's `modules` facet, each with the name of its own shared library.
    pub modules: Vec<(String, String)>,
    /// The libraries of Lean code, by package and name, that its `moreLinkLibs` name, and its `dynlibs`, itself or one of their modules.
    pub links: Vec<(String, String)>,
    pub loads: Vec<(String, String)>,
}

/// A library of Lean modules, as Lake's configuration has it.
#[derive(Deserialize, Serialize, Clone, Debug, Default, PartialEq, Eq)]
pub struct Library {
    pub package: String,
    pub name: String,
    /// The name of its shared library (`LeanLib.libName`), and whether that can be loaded as a plugin.
    pub shared: String,
    pub plugin: bool,
    /// `precompileModules`, its own or its package's.
    pub precompile_modules: bool,
    /// `LeanLib.shouldPrecompile`: `precompileModules` or `precompileLibrary`.
    pub precompile: bool,
    /// `Module.shouldPrecompileImports` of its modules.
    pub precompile_imports: bool,
    /// Whether it takes more than its modules (`Plan::natives`).
    pub natives: bool,
    /// [`Facts::links`] and [`Facts::loads`], by their index.
    pub links: Vec<usize>,
    pub loads: Vec<usize>,
    /// All its modules, in the order of Lake's `modules` facet, by their index.
    pub modules: Vec<usize>,
    /// Once they are built.
    #[serde(skip)]
    pub foreign: ForeignLibraries,
}

/// The shared libraries that a library links or has Lean load, besides those of its imports.
#[derive(Deserialize, Serialize, Clone, Debug, Default, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub struct ForeignLibraries {
    /// Its package's `extern_lib`s.
    pub extern_libs: Vec<Foreign>,
    pub more_link_libs: Vec<Linked>,
    /// Its package's `dynlibs` and its own.
    pub dynlibs: Vec<Linked>,
}

impl ForeignLibraries {
    pub fn is_empty(&self) -> bool { self.extern_libs.is_empty() && self.more_link_libs.is_empty() && self.dynlibs.is_empty() }

    /// Every one of other code, with those that they need.
    pub fn paths(&self) -> Vec<&Path> {
        let mut paths = Vec::new();
        let foreign = |linked| if let Linked::Foreign(foreign) = linked { Some(foreign) } else { None };
        let mut open: Vec<&Foreign> = self.extern_libs.iter().chain(self.more_link_libs.iter().chain(&self.dynlibs).filter_map(foreign)).collect();
        open.reverse();
        while let Some(library) = open.pop() {
            if paths.contains(&library.path.as_path()) { continue; }
            paths.push(&library.path);
            open.extend(library.deps.iter().chain(&library.runtime_only_deps).rev());
        }
        paths
    }
}

#[derive(Deserialize, Serialize, Clone, Debug, Default, PartialEq, Eq)]
pub struct Module {
    pub name: String,
    /// The name of its own shared library (`Module.dynlibName`).
    pub shared: String,
    pub library: usize,
    /// The workspace's modules that its header names, each once.
    pub imports: Vec<usize>,
}

/// What a module's list names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Entry {
    /// The shared library of a library's Lean code, by the library's index.
    Library(usize),
    /// That of one module, by its index.
    Module(usize),
    Foreign(PathBuf),
}

/// A plan's modules and the libraries among them and their imports: for those whose shared library can be in a list, with all
/// their modules.
#[derive(Deserialize, Serialize, Clone, Debug, Default, PartialEq, Eq)]
pub struct Tables {
    pub libraries: Vec<Library>,
    pub modules: Vec<Module>,
}

impl Tables {
    /// The modules that `starts` name, with all that these import, each after its imports: the order in which Lake collects them
    /// (`collectImportsAux`). The imports of a build have no cycle.
    fn closure(&self, starts: impl IntoIterator<Item = usize>) -> Vec<usize> {
        let (mut seen, mut all, mut open) = (vec![false; self.modules.len()], Vec::new(), Vec::new());
        for start in starts {
            if !std::mem::replace(&mut seen[start], true) { open.push((start, 0)); }
            while let Some((module, next)) = open.last_mut() {
                let Some(&import) = self.modules[*module].imports.get(*next) else {
                    all.push(*module);
                    open.pop();
                    continue;
                };
                *next += 1;
                if !std::mem::replace(&mut seen[import], true) { open.push((import, 0)); }
            }
        }
        all
    }

    /// The libraries of what `library`'s modules import, as `LeanLib.recBuildShared` collects them.
    fn imported(&self, library: usize) -> Vec<usize> {
        let mut seen = FxHashSet::from_iter([self.libraries[library].name.as_str()]);
        let imports = self.libraries[library].modules.iter().flat_map(|&m| &self.modules[m].imports).copied();
        self.closure(imports).into_iter().map(|import| self.modules[import].library)
            .filter(|&l| seen.insert(self.libraries[l].name.as_str())).collect()
    }

    /// What decides, besides the C libraries, where the shared library of `library` and of its modules come in a list, and which others come with
    /// them: all that [`Graph`] asks of it.
    pub fn order_text(&self, library: usize) -> String {
        let Library { package, name, shared, plugin, precompile_modules, precompile, precompile_imports, natives: _, links: _, loads: _, modules, foreign: _ } = &self.libraries[library];
        let modules: Vec<&str> = modules.iter().map(|&m| self.modules[m].shared.as_str()).collect();
        let imported: Vec<[&str; 2]> = self.imported(library).into_iter().map(|l| [self.libraries[l].package.as_str(), self.libraries[l].name.as_str()]).collect();
        serde_json::to_string(&(package, name, shared, (plugin, precompile_modules, precompile, precompile_imports), modules, imported)).expect("serialize a library")
    }

    /// The libraries whose shared library is in each module's list ([`Graph::list`]), by module.
    pub fn listed(&self) -> Vec<LibrarySet> {
        let none = LibrarySet(vec![0; self.libraries.len().div_ceil(64)]);
        if !self.libraries.iter().any(|l| l.precompile || l.precompile_imports || !l.loads.is_empty()) { return vec![none; self.modules.len()]; }
        // By module, the libraries of all that it imports, and of the precompiled ones among that.
        let (mut all, mut precompiled) = (vec![none.clone(); self.modules.len()], vec![none.clone(); self.modules.len()]);
        for module in self.closure(0..self.modules.len()) {
            for &import in &self.modules[module].imports {
                let library = self.modules[import].library;
                for (sets, counts) in [(&mut all, true), (&mut precompiled, self.libraries[library].precompile)] {
                    let mut set = std::mem::replace(&mut sets[module], LibrarySet(Vec::new()));
                    set.add(&sets[import]);
                    if counts { set.insert(library); }
                    sets[module] = set;
                }
            }
        }
        // By library, itself and those that its shared library needs.
        let needed: Vec<LibrarySet> = (0..self.libraries.len()).map(|start| {
            let (mut needed, mut open) = (none.clone(), vec![start]);
            while let Some(library) = open.pop() {
                if needed.contains(library) { continue; }
                needed.insert(library);
                let mut imported = none.clone();
                for &m in &self.libraries[library].modules { imported.add(&all[m]); }
                for &linked in &self.libraries[library].links { imported.insert(linked); }
                open.extend(imported.iter());
            }
            needed
        }).collect();
        (0..self.modules.len()).map(|module| {
            let own = &self.libraries[self.modules[module].library];
            let mut listed = none.clone();
            // The shared libraries of a precompiled library's own modules need all that these import.
            let imported = if own.precompile_imports || own.precompile_modules { &all[module] } else { &precompiled[module] };
            for library in imported.iter().filter(|&l| self.libraries[l].name != own.name) { listed.add(&needed[library]); }
            // The shared libraries of its own library's modules link what the library names.
            for &library in own.links.iter().filter(|_| own.precompile_modules) { listed.add(&needed[library]); }
            for &library in &own.loads { listed.insert(library); }
            listed
        }).collect()
    }

    /// Which libraries have C code that Lean loads for the modules `planned`: those in their lists, and with `precompileImports`
    /// the modules' own.
    pub fn linked(&self, planned: &FxHashSet<&str>) -> LibrarySet {
        let mut linked = LibrarySet(vec![0; self.libraries.len().div_ceil(64)]);
        for (module, listed) in self.modules.iter().zip(self.listed()) {
            if !planned.contains(module.name.as_str()) { continue; }
            linked.add(&listed);
            if self.libraries[module.library].precompile_imports { linked.insert(module.library); }
        }
        linked
    }

    /// Have the module `name` import `imports`, as a file's text does that is not the saved one. One that the tables don't have is of
    /// the library `library`, or of none, for which Lean loads what it does for an importer of the modules (`setupExternalModule`).
    pub fn set_imports(&mut self, name: &str, library: Option<usize>, imports: &[String]) {
        let index: FxHashMap<&str, usize> = self.modules.iter().enumerate().map(|(i, m)| (m.name.as_str(), i)).collect();
        let mut found = Vec::new();
        for import in imports {
            if let Some(&i) = index.get(import.as_str()) && import != name && !found.contains(&i) { found.push(i); }
        }
        if let Some(&module) = index.get(name) {
            self.modules[module].imports = found;
            return;
        }
        let library = library.unwrap_or_else(|| {
            self.libraries.push(Library::default());
            self.libraries.len() - 1
        });
        self.modules.push(Module { name: name.to_owned(), shared: name.to_owned(), library, imports: found });
    }

    /// Add what `other`, of the same workspace, has more.
    pub fn merge(&mut self, other: Tables) {
        let key = |l: &Library| (l.package.clone(), l.name.clone());
        let mut libraries: FxHashMap<(String, String), usize> = self.libraries.iter().enumerate().map(|(i, l)| (key(l), i)).collect();
        let library: Vec<usize> = other.libraries.iter().map(|l| *libraries.entry(key(l)).or_insert_with(|| {
            self.libraries.push(Library { modules: Vec::new(), links: Vec::new(), loads: Vec::new(), ..l.clone() });
            self.libraries.len() - 1
        })).collect();
        let known = self.modules.len();
        let mut modules: FxHashMap<String, usize> = self.modules.iter().enumerate().map(|(i, m)| (m.name.clone(), i)).collect();
        let module: Vec<usize> = other.modules.iter().map(|m| *modules.entry(m.name.clone()).or_insert_with(|| {
            self.modules.push(Module { library: library[m.library], imports: Vec::new(), ..m.clone() });
            self.modules.len() - 1
        })).collect();
        for (m, &i) in other.modules.iter().zip(&module) {
            if i >= known { self.modules[i].imports = m.imports.iter().map(|&import| module[import]).collect(); }
        }
        for (l, &i) in other.libraries.iter().zip(&library) {
            let indices = |libraries: &[usize]| libraries.iter().map(|&l| library[l]).collect();
            (self.libraries[i].links, self.libraries[i].loads) = (indices(&l.links), indices(&l.loads));
            if l.modules.len() > self.libraries[i].modules.len() { self.libraries[i].modules = l.modules.iter().map(|&m| module[m]).collect(); }
        }
    }

    /// [`Self::linked`], by package and name.
    pub fn linked_names(&self, planned: &FxHashSet<&str>) -> FxHashSet<(&str, &str)> {
        self.linked(planned).iter().map(|l| (self.libraries[l].package.as_str(), self.libraries[l].name.as_str())).collect()
    }
}

/// A set of a table's libraries, by their indices.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LibrarySet(Vec<u64>);

impl LibrarySet {
    fn insert(&mut self, library: usize) { self.0[library / 64] |= 1 << (library % 64); }
    fn add(&mut self, other: &Self) { self.0.iter_mut().zip(&other.0).for_each(|(a, b)| *a |= b); }
    pub fn contains(&self, library: usize) -> bool { self.0[library / 64] >> (library % 64) & 1 != 0 }
    pub fn iter(&self) -> impl Iterator<Item = usize> + '_ { (0..self.0.len() * 64).filter(|&l| self.contains(l)) }
}

/// The tables with the C libraries, which are known once they are built.
pub struct Graph {
    tables: Tables,
    /// Modules by name.
    index: FxHashMap<String, usize>,
    /// By library, the other libraries whose modules its modules import, in Lake's order.
    imported: Vec<OnceCell<Vec<usize>>>,
}

#[derive(Clone)]
enum Node<'a> {
    Library(usize),
    Module(usize),
    Foreign(&'a Foreign),
}

impl Graph {
    pub fn new(tables: Tables) -> Self {
        let index = tables.modules.iter().enumerate().map(|(i, m)| (m.name.clone(), i)).collect();
        Self { imported: vec![OnceCell::new(); tables.libraries.len()], index, tables }
    }

    fn node<'a>(&'a self, linked: &'a Linked) -> Option<Node<'a>> {
        match linked {
            Linked::Foreign(foreign) => Some(Node::Foreign(foreign)),
            Linked::Library(package, name) => self.tables.libraries.iter().position(|l| l.package == *package && l.name == *name).map(Node::Library),
            Linked::Module(name) => self.index.get(name).copied().map(Node::Module),
        }
    }

    fn entry(&self, node: &Node<'_>) -> Entry {
        match *node {
            Node::Library(i) => Entry::Library(i),
            Node::Module(i) => Entry::Module(i),
            Node::Foreign(f) => Entry::Foreign(f.path.clone()),
        }
    }

    fn library(&self, module: usize) -> &Library { &self.tables.libraries[self.tables.modules[module].library] }

    fn imported(&self, library: usize) -> &[usize] { self.imported[library].get_or_init(|| self.tables.imported(library)) }

    /// `Module.fetchImportLibs` for a module of library `own`: an import of the same library by itself, one of another by its
    /// whole library. Lake tells libraries apart by their names alone.
    fn import_libraries(&self, own: &str, imports: &[usize], modules: bool, all: bool) -> Vec<Node<'_>> {
        let (mut seen, mut nodes) = (FxHashSet::default(), Vec::new());
        for &import in imports {
            let index = self.tables.modules[import].library;
            let library = &self.tables.libraries[index];
            if seen.contains(library.name.as_str()) { continue; }
            if library.name == own {
                if modules { nodes.push(Node::Module(import)); }
            } else if all || library.precompile {
                seen.insert(library.name.as_str());
                nodes.push(Node::Library(index));
            }
        }
        nodes
    }

    fn name(&self, node: &Node<'_>) -> String {
        match *node {
            Node::Library(i) => self.tables.libraries[i].shared.clone(),
            Node::Module(i) => self.tables.modules[i].shared.clone(),
            Node::Foreign(f) => f.name.clone(),
        }
    }

    fn is_plugin(&self, node: &Node<'_>) -> bool {
        match *node {
            Node::Library(i) => self.tables.libraries[i].plugin,
            Node::Module(_) => true,
            Node::Foreign(f) => f.plugin,
        }
    }

    /// The libraries that the shared library `node` needs: those that `LeanLib.recBuildShared` and `Module.recBuildDynlib` link.
    fn dependencies<'a>(&'a self, node: &Node<'a>) -> Vec<Node<'a>> {
        let linked = |library: usize| {
            let library = &self.tables.libraries[library];
            library.foreign.more_link_libs.iter().filter_map(|linked| self.node(linked)).chain(library.foreign.extern_libs.iter().map(Node::Foreign))
        };
        match *node {
            Node::Library(i) => {
                let mut nodes: Vec<_> = self.imported(i).iter().map(|&l| Node::Library(l)).collect();
                nodes.extend(linked(i));
                nodes
            }
            Node::Module(i) => {
                let library = self.tables.modules[i].library;
                let mut nodes = self.import_libraries(&self.tables.libraries[library].name, &self.tables.modules[i].imports, true, true);
                nodes.extend(linked(library));
                nodes
            }
            Node::Foreign(f) => f.deps.iter().chain(&f.runtime_only_deps).map(Node::Foreign).collect(),
        }
    }

    /// What `lean` loads before it elaborates `module`, in order (`computeModuleDeps`).
    pub fn list(&self, module: usize) -> Vec<Entry> {
        let own = self.library(module);
        let mut imports = self.tables.closure(self.tables.modules[module].imports.iter().copied());
        if !own.precompile_imports { imports.retain(|&i| self.library(i).precompile); }
        let libraries = self.import_libraries(&own.name, &imports, own.precompile_modules, own.precompile_imports);
        let externs = own.foreign.extern_libs.iter().filter(|_| own.precompile_imports).map(Node::Foreign);
        let before = externs.chain(own.foreign.dynlibs.iter().filter_map(|linked| self.node(linked))).map(|node| self.entry(&node));
        before.chain(self.ordered(&libraries)).collect()
    }

    /// What `lean` loads with the shared library of `library` alone.
    pub fn list_of_library(&self, library: usize) -> Vec<Entry> { self.ordered(&[Node::Library(library)]) }

    fn ordered(&self, libraries: &[Node<'_>]) -> Vec<Entry> {
        let (mut seen, mut order) = (FxHashSet::default(), Vec::new());
        for node in libraries { self.visit(node, &mut seen, &mut order); }
        let (plugins, others): (Vec<_>, Vec<_>) = order.iter().partition(|node| self.is_plugin(node));
        others.into_iter().chain(plugins).map(|node| self.entry(node)).collect()
    }

    /// `mkLoadOrder`: a library after those it needs, each name once.
    fn visit<'a>(&'a self, node: &Node<'a>, seen: &mut FxHashSet<String>, order: &mut Vec<Node<'a>>) {
        if !seen.insert(self.name(node)) { return; }
        for dependency in self.dependencies(node) { self.visit(&dependency, seen, order); }
        order.push(node.clone());
    }
}

/// What [`Loads`] are of.
#[derive(Deserialize, Serialize, Clone, Debug)]
pub struct LoadInputs {
    pub tables: Tables,
    pub natives: Vec<super::plan::NativeFile>,
}

/// What Lean has loaded while it elaborates each of a build's modules.
pub struct Loads {
    graph: Graph,
    /// By library, the shared library of its `moreLinkObjs`, which Lake links into the library's own.
    objects: Vec<Option<PathBuf>>,
}

impl Load {
    /// The shared library of other code than Lean's in it.
    pub fn file(&self) -> Option<&PathBuf> {
        match self {
            Load::Library { objects, .. } => objects.as_ref(),
            Load::Module(_) => None,
            Load::Foreign(file) => Some(file),
        }
    }
}

/// What a module's list holds, for the lookup of a C function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Load {
    /// The native code of a library's modules, with what it links of its own.
    Library { library: usize, objects: Option<PathBuf> },
    /// The native code of one module.
    Module(String),
    Foreign(PathBuf),
}

impl Loads {
    pub fn new(LoadInputs { mut tables, natives }: LoadInputs) -> Self {
        let objects = tables.libraries.iter_mut().map(|library| {
            let file = natives.iter().find(|f| f.package == library.package && f.library == library.name)?;
            library.foreign = file.foreign.clone();
            file.file.clone()
        }).collect();
        Self { graph: Graph::new(tables), objects }
    }

    /// The library of `module`, when it is one of the project's or its packages'.
    pub fn library(&self, module: &str) -> Option<usize> { Some(self.graph.tables.modules[*self.graph.index.get(module)?].library) }

    /// Whether the library of `module` links or has Lean load other code than Lean's.
    pub fn has_foreign(&self, module: &str) -> bool {
        self.library(module).is_some_and(|l| self.objects[l].is_some() || !self.graph.tables.libraries[l].foreign.paths().is_empty())
    }

    /// What is loaded for `module`.
    pub fn of(&self, module: &str) -> Option<Vec<Load>> { Some(self.loads(self.graph.list(*self.graph.index.get(module)?))) }

    /// What is loaded for a module that imports one of `library`.
    pub fn of_importer(&self, library: usize) -> Vec<Load> { self.loads(self.graph.list_of_library(library)) }

    fn loads(&self, list: Vec<Entry>) -> Vec<Load> {
        list.into_iter().map(|entry| match entry {
            Entry::Library(library) => Load::Library { library, objects: self.objects[library].clone() },
            Entry::Module(module) => Load::Module(self.graph.tables.modules[module].name.clone()),
            Entry::Foreign(path) => Load::Foreign(path),
        }).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn foreign(name: &str) -> Vec<Foreign> {
        vec![Foreign { name: name.into(), path: format!("lib{name}.so").into(), plugin: false, deps: Vec::new(), runtime_only_deps: Vec::new() }]
    }

    fn linked(name: &str) -> ForeignLibraries { ForeignLibraries { more_link_libs: foreign(name).into_iter().map(Linked::Foreign).collect(), ..Default::default() } }

    fn loaded(name: &str) -> ForeignLibraries { ForeignLibraries { dynlibs: foreign(name).into_iter().map(Linked::Foreign).collect(), ..Default::default() } }

    /// The lists in the setups that Lake 4.37 writes for these modules.
    #[test]
    fn modules_load_what_lake_lists() {
        let library = |name: &str, modules: &[usize]| Library {
            package: "p".into(), name: name.into(), shared: format!("p_{name}"), plugin: modules.len() == 1, modules: modules.into(), ..Default::default()
        };
        let libraries = vec![
            Library { foreign: linked("lib1"), ..library("Hidden", &[0]) },
            Library { precompile_modules: true, precompile: true, precompile_imports: true, foreign: linked("lib2"), ..library("A", &[1, 2]) },
            library("Consumer", &[3]),
            Library { foreign: loaded("lib3"), ..library("Own", &[4]) },
            Library { foreign: linked("lib2"), ..library("Plain", &[5]) },
            Library { precompile_imports: true, ..library("PreImp", &[6]) },
            Library { foreign: loaded("lib3"), ..library("PlainUser", &[7]) },
            Library { precompile: true, foreign: linked("lib2"), ..library("LibOnly", &[8]) },
            library("UsesLibOnly", &[9]),
            // `dynlibs := #[`@/Hidden:shared, lib3, `@/+A.Extra:dynlib]`, and `moreLinkLibs := #[`@/Hidden:shared]` of a precompiled library.
            Library {
                loads: vec![0, 1], foreign: ForeignLibraries {
                    dynlibs: vec![Linked::Library("p".into(), "Hidden".into()), Linked::Foreign(foreign("lib3").remove(0)), Linked::Module("A_Extra".into())], ..Default::default()
                }, ..library("Names", &[10])
            },
            Library {
                precompile: true, links: vec![0], foreign: ForeignLibraries { more_link_libs: vec![Linked::Library("p".into(), "Hidden".into())], ..Default::default() },
                ..library("Links", &[11])
            },
            library("UsesLinks", &[12]),
        ];
        let modules = [
            ("Hidden", 0, vec![]), ("A_Focus", 1, vec![]), ("A_Extra", 1, vec![0]), ("Consumer", 2, vec![1]), ("Own", 3, vec![1]),
            ("Plain", 4, vec![]), ("PreImp", 5, vec![5]), ("PlainUser", 6, vec![5]), ("LibOnly", 7, vec![]), ("UsesLibOnly", 8, vec![8]),
            ("Names", 9, vec![]), ("Links", 10, vec![]), ("UsesLinks", 11, vec![11]),
        ].map(|(name, library, imports)| Module { name: name.into(), shared: format!("p_{name}"), library, imports });
        let tables = Tables { libraries, modules: modules.into() };
        let (listed, graph) = (tables.listed(), Graph::new(tables));
        let (library, file) = (Entry::Library, |k: u32| Entry::Foreign(format!("liblib{k}.so").into()));
        for (module, list) in [
            (0, vec![]),
            (1, vec![]),
            (2, vec![file(1), library(0)]),
            (3, vec![file(1), file(2), library(1), library(0)]),
            (4, vec![file(3), file(1), file(2), library(1), library(0)]),
            (6, vec![file(2), library(4)]),
            (7, vec![file(3)]),
            (9, vec![file(2), library(7)]),
            (10, vec![library(0), file(3), Entry::Module(2)]),
            (12, vec![file(1), library(0), library(10)]),
        ] {
            assert_eq!(graph.list(module), list, "{}", graph.tables.modules[module].name);
            let mut libraries: Vec<usize> = list.iter().filter_map(|entry| match entry {
                Entry::Library(l) => Some(*l),
                Entry::Module(m) => Some(graph.tables.modules[*m].library),
                Entry::Foreign(_) => None,
            }).collect();
            libraries.sort_unstable();
            assert_eq!(listed[module].iter().collect::<Vec<_>>(), libraries, "{}", graph.tables.modules[module].name);
        }
    }

    /// A library that another one names is loaded though nothing is precompiled.
    #[test]
    fn a_named_library_needs_no_precompilation() {
        let library = |name: &str, modules: Vec<usize>| Library { package: "p".into(), name: name.into(), shared: name.into(), modules, ..Default::default() };
        let named = ForeignLibraries { dynlibs: vec![Linked::Library("p".into(), "D".into())], ..Default::default() };
        let module = |name: &str, library: usize, imports: Vec<usize>| Module { name: name.into(), shared: name.into(), library, imports };
        let tables = Tables {
            libraries: vec![library("D", vec![0]), Library { loads: vec![0], foreign: named, ..library("UsesD", vec![1]) }],
            modules: vec![module("D", 0, vec![]), module("UsesD", 1, vec![0])],
        };
        assert_eq!(tables.linked(&FxHashSet::from_iter(["UsesD"])).iter().collect::<Vec<_>>(), [0]);
        assert_eq!(Graph::new(tables.clone()).list(1), [Entry::Library(0)]);
        // A plugin comes after the others, and a name that came before doesn't come again.
        for change in [|l: &mut Library| l.plugin = true, |l: &mut Library| l.shared = "other".into(), |l: &mut Library| l.precompile = true] {
            let mut changed = tables.clone();
            change(&mut changed.libraries[0]);
            assert_ne!(changed.order_text(0), tables.order_text(0));
        }
    }
}
