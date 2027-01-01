//! Which shared libraries `lean` loads before it elaborates a module, and in which order: what Lake puts into a module's setup
//! (`Lake.computeModuleDeps`, `Lake/Build/Module.lean`). leap builds no shared library of Lean code. Such a library is
//! a label in the list, with the dependencies that Lake's build of it has.
#![forbid(unsafe_code)]

use rustc_hash::FxHashSet;
use serde::{Deserialize, Serialize};
use std::path::PathBuf;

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

/// What Lake tells of a library for the order (LakeOptions' `loadOrderJ`).
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
pub struct Facts {
    pub shared: String,
    pub plugin: bool,
    pub precompile: bool,
    /// Its modules in the order of Lake's `modules` facet, each with the name of its own shared library.
    pub modules: Vec<(String, String)>,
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
    /// All its modules, in the order of Lake's `modules` facet, by their index.
    pub modules: Vec<usize>,
    /// The `extern_lib`s of its package, its `moreLinkLibs`, and its package's and its own `dynlibs`, once they are built.
    #[serde(skip)]
    pub extern_libs: Vec<Foreign>,
    #[serde(skip)]
    pub more_link_libs: Vec<Foreign>,
    #[serde(skip)]
    pub dynlibs: Vec<Foreign>,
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

pub struct Graph {
    pub libraries: Vec<Library>,
    pub modules: Vec<Module>,
    /// `Module.transImports` and `Module.precompileImports`, by module.
    trans: Vec<Option<Vec<usize>>>,
    precompiled: Vec<Option<Vec<usize>>>,
}

#[derive(Clone)]
enum Node<'a> {
    Library(usize),
    Module(usize),
    Foreign(&'a Foreign),
}

impl Graph {
    pub fn new(Tables { libraries, modules }: Tables) -> Self {
        let none = || vec![None; modules.len()];
        Self { trans: none(), precompiled: none(), libraries, modules }
    }

    fn library(&self, module: usize) -> &Library { &self.libraries[self.modules[module].library] }

    /// `collectImportsAux`: the collected imports of each of `imports`, then it itself when `own` says so. The imports of
    /// a build have no cycle.
    fn collect(&self, imports: &[usize], collected: &[Option<Vec<usize>>], own: impl Fn(usize) -> bool) -> Vec<usize> {
        let (mut seen, mut all) = (FxHashSet::default(), Vec::new());
        for &import in imports {
            let theirs = collected[import].as_deref().expect("an import's own imports");
            for &module in theirs.iter().chain(own(import).then_some(&import)) {
                if seen.insert(module) { all.push(module); }
            }
        }
        all
    }

    /// Work out `trans` and `precompiled` of `module` and its imports.
    fn resolve(&mut self, module: usize) {
        let mut todo = vec![module];
        while let Some(&next) = todo.last() {
            if self.trans[next].is_some() { todo.pop(); continue; }
            let missing: Vec<usize> = self.modules[next].imports.iter().copied().filter(|&i| self.trans[i].is_none()).collect();
            if !missing.is_empty() { todo.extend(missing); continue; }
            let imports = &self.modules[next].imports;
            let trans = self.collect(imports, &self.trans, |_| true);
            let precompiled = self.collect(imports, &self.precompiled, |i| self.library(i).precompile);
            (self.trans[next], self.precompiled[next]) = (Some(trans), Some(precompiled));
            todo.pop();
        }
    }

    /// `Module.fetchImportLibs` for a module of library `own`: an import of the same library by itself, one of another by its
    /// whole library. Lake tells libraries apart by their names alone.
    fn import_libraries(&self, own: &str, imports: &[usize], modules: bool, all: bool) -> Vec<Node<'_>> {
        let (mut seen, mut nodes) = (FxHashSet::default(), Vec::new());
        for &import in imports {
            let index = self.modules[import].library;
            let library = &self.libraries[index];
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
            Node::Library(i) => self.libraries[i].shared.clone(),
            Node::Module(i) => self.modules[i].shared.clone(),
            Node::Foreign(f) => f.name.clone(),
        }
    }

    fn is_plugin(&self, node: &Node<'_>) -> bool {
        match *node {
            Node::Library(i) => self.libraries[i].plugin,
            Node::Module(_) => true,
            Node::Foreign(f) => f.plugin,
        }
    }

    /// The libraries that the shared library `node` needs: those that `LeanLib.recBuildShared` and `Module.recBuildDynlib` link.
    fn dependencies<'a>(&'a self, node: &Node<'a>) -> Vec<Node<'a>> {
        let linked = |library: usize| {
            let library = &self.libraries[library];
            library.more_link_libs.iter().chain(&library.extern_libs).map(Node::Foreign)
        };
        match *node {
            Node::Library(i) => {
                let mut seen = FxHashSet::from_iter([self.libraries[i].name.as_str()]);
                let mut all = FxHashSet::default();
                let mut nodes = Vec::new();
                for import in self.libraries[i].modules.iter().flat_map(|&m| self.trans[m].as_deref().expect("a library's module")) {
                    let library = self.modules[*import].library;
                    if all.insert(*import) && seen.insert(self.libraries[library].name.as_str()) { nodes.push(Node::Library(library)); }
                }
                nodes.extend(linked(i));
                nodes
            }
            Node::Module(i) => {
                let library = self.modules[i].library;
                let mut nodes = self.import_libraries(&self.libraries[library].name, &self.modules[i].imports, true, true);
                nodes.extend(linked(library));
                nodes
            }
            Node::Foreign(f) => f.deps.iter().chain(&f.runtime_only_deps).map(Node::Foreign).collect(),
        }
    }

    /// What `lean` loads before it elaborates `module`, in order (`computeModuleDeps`).
    pub fn list(&mut self, module: usize) -> Vec<Entry> {
        self.resolve(module);
        // The shared library of an import's library needs the imports of all its modules, which reach further libraries.
        let all = self.library(module).precompile_imports;
        let mut todo: Vec<usize> = self.trans[module].as_deref().expect("resolved").iter().map(|&i| self.modules[i].library)
            .filter(|&l| all || self.libraries[l].precompile).collect();
        let mut done = FxHashSet::default();
        while let Some(library) = todo.pop() {
            if !done.insert(library) { continue; }
            for m in self.libraries[library].modules.clone() {
                self.resolve(m);
                todo.extend(self.trans[m].as_deref().expect("resolved").iter().map(|&i| self.modules[i].library));
            }
        }
        let own = self.library(module);
        let imports = if own.precompile_imports { &self.trans } else { &self.precompiled };
        let imports = imports[module].as_deref().expect("resolved");
        let libraries = self.import_libraries(&own.name, imports, own.precompile_modules, own.precompile_imports);
        let (mut seen, mut order) = (FxHashSet::default(), Vec::new());
        for node in &libraries { self.visit(node, &mut seen, &mut order); }
        let (plugins, others): (Vec<_>, Vec<_>) = order.iter().partition(|node| self.is_plugin(node));
        let before = own.extern_libs.iter().filter(|_| own.precompile_imports).chain(&own.dynlibs).map(|f| Entry::Foreign(f.path.clone()));
        before.chain(others.into_iter().chain(plugins).map(|node| match *node {
            Node::Library(i) => Entry::Library(i),
            Node::Module(i) => Entry::Module(i),
            Node::Foreign(f) => Entry::Foreign(f.path.clone()),
        })).collect()
    }

    /// `mkLoadOrder`: a library after those it needs, each name once.
    fn visit<'a>(&'a self, node: &Node<'a>, seen: &mut FxHashSet<String>, order: &mut Vec<Node<'a>>) {
        if !seen.insert(self.name(node)) { return; }
        for dependency in self.dependencies(node) { self.visit(&dependency, seen, order); }
        order.push(node.clone());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn foreign(name: &str) -> Vec<Foreign> {
        vec![Foreign { name: name.into(), path: format!("lib{name}.so").into(), plugin: false, deps: Vec::new(), runtime_only_deps: Vec::new() }]
    }

    /// The lists in the setups that Lake 4.37 writes for these modules.
    #[test]
    fn modules_load_what_lake_lists() {
        let library = |name: &str, modules: &[usize]| Library {
            package: "p".into(), name: name.into(), shared: format!("p_{name}"), plugin: modules.len() == 1, modules: modules.into(), ..Default::default()
        };
        let libraries = vec![
            Library { more_link_libs: foreign("lib1"), ..library("Hidden", &[0]) },
            Library { precompile_modules: true, precompile: true, precompile_imports: true, more_link_libs: foreign("lib2"), ..library("A", &[1, 2]) },
            library("Consumer", &[3]),
            Library { dynlibs: foreign("lib3"), ..library("Own", &[4]) },
            Library { more_link_libs: foreign("lib2"), ..library("Plain", &[5]) },
            Library { precompile_imports: true, ..library("PreImp", &[6]) },
            Library { dynlibs: foreign("lib3"), ..library("PlainUser", &[7]) },
            Library { precompile: true, more_link_libs: foreign("lib2"), ..library("LibOnly", &[8]) },
            library("UsesLibOnly", &[9]),
        ];
        let modules = [
            ("Hidden", 0, vec![]), ("A_Focus", 1, vec![]), ("A_Extra", 1, vec![0]), ("Consumer", 2, vec![1]), ("Own", 3, vec![1]),
            ("Plain", 4, vec![]), ("PreImp", 5, vec![5]), ("PlainUser", 6, vec![5]), ("LibOnly", 7, vec![]), ("UsesLibOnly", 8, vec![8]),
        ].map(|(name, library, imports)| Module { name: name.into(), shared: format!("p_{name}"), library, imports });
        let mut graph = Graph::new(Tables { libraries, modules: modules.into() });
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
        ] {
            assert_eq!(graph.list(module), list, "{}", graph.modules[module].name);
        }
    }
}
