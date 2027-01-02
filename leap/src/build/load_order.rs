//! Which shared libraries `lean` loads before it elaborates a module, and in which order: what Lake puts into a module's setup
//! (`Lake.computeModuleDeps`, `Lake/Build/Module.lean`). leap builds no shared library of Lean code. Such a library is
//! a label in the list, with the dependencies that Lake's build of it has.
//!
//! A module's list is worked out once ([`Graph::list`]), and all else is read off it: whose C code is built ([`Graph::libraries`]), which
//! plugins' initializers run ([`Graph::plugins`]), what the build's process loads and where it looks a C function up, and the module's key in the
//! cache ([`Lists`]).
#![forbid(unsafe_code)]

use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::borrow::Cow;
use std::cell::{OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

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

/// The shared libraries that a library links or has Lean load, besides those of its imports. Before they are built, those of Lean code alone.
#[derive(Deserialize, Serialize, Clone, Debug, Default, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub struct ForeignLibraries {
    /// Its package's `extern_lib`s.
    #[serde(default)]
    pub extern_libs: Vec<Foreign>,
    pub more_link_libs: Vec<Linked>,
    /// Its package's `dynlibs` and its own.
    pub dynlibs: Vec<Linked>,
}

impl ForeignLibraries {
    /// The names by which Lake tells them apart.
    pub fn names(&self) -> Vec<String> { self.all().into_iter().map(|library| library.name.clone()).collect() }

    /// The paths of every one of other code, with those that they need.
    pub fn paths(&self) -> Vec<&Path> { self.all().into_iter().map(|library| library.path.as_path()).collect() }

    fn all(&self) -> Vec<&Foreign> {
        let mut all: Vec<&Foreign> = Vec::new();
        fn foreign(linked: &Linked) -> Option<&Foreign> { if let Linked::Foreign(foreign) = linked { Some(foreign) } else { None } }
        let mut open: Vec<&Foreign> = self.extern_libs.iter().chain(self.more_link_libs.iter().chain(&self.dynlibs).filter_map(foreign)).collect();
        open.reverse();
        while let Some(library) = open.pop() {
            if all.iter().any(|l| l.path == library.path) { continue; }
            all.push(library);
            open.extend(library.deps.iter().chain(&library.runtime_only_deps).rev());
        }
        all
    }
}

/// A library of Lean modules, as Lake's configuration has it.
#[derive(Deserialize, Serialize, Clone, Debug, Default, PartialEq, Eq)]
pub struct Library {
    pub package: String,
    pub name: String,
    /// The name of its shared library (`LeanLib.libName`).
    pub shared: String,
    /// Whether its shared library is loaded as a plugin (`LeanLib.isPlugin`).
    pub plugin: bool,
    /// The root of such a library, whose initializers run then. None where it has no file.
    pub root: Option<String>,
    /// `precompileModules`, its own or its package's.
    pub precompile_modules: bool,
    /// `LeanLib.shouldPrecompile`: `precompileModules` or `precompileLibrary`.
    pub precompile: bool,
    /// `Module.shouldPrecompileImports` of its modules.
    pub precompile_imports: bool,
    /// Whether it takes more than its modules (`Plan::natives`).
    pub natives: bool,
    /// Whether it or its package names `dynlibs`, of whatever code.
    pub has_dynlibs: bool,
    /// Its package's `plugins` and its own, each with the module whose initializers run.
    pub plugins: Vec<(Linked, String)>,
    /// All its modules, in the order of Lake's `modules` facet, by their index. None where they weren't read: no list may need them.
    pub modules: Option<Vec<usize>>,
    pub foreign: ForeignLibraries,
}

#[derive(Deserialize, Serialize, Clone, Debug, Default, PartialEq, Eq)]
pub struct Module {
    pub name: String,
    pub library: usize,
    /// The workspace's modules that its header names, each once.
    pub imports: Vec<usize>,
}

/// A plan's modules and the libraries among them and their imports: for those whose shared library can be in a list, with all
/// their modules.
#[derive(Deserialize, Serialize, Clone, Debug, Default, PartialEq, Eq)]
pub struct Tables {
    pub libraries: Vec<Library>,
    pub modules: Vec<Module>,
    /// The root package's `plugins`, which Lean loads for a file of no library.
    pub root_plugins: Vec<(Linked, String)>,
}

impl Tables {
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
            self.libraries.push(Library { plugins: self.root_plugins.clone(), ..Default::default() });
            self.libraries.len() - 1
        });
        self.modules.push(Module { name: name.to_owned(), library, imports: found });
    }

    /// Add the modules `read`, each with its library and the modules that its header names.
    pub fn add_modules(&mut self, read: Vec<(String, usize, Vec<String>)>) {
        let known = self.modules.len();
        self.modules.extend(read.iter().map(|(name, library, _)| Module { name: name.clone(), library: *library, imports: Vec::new() }));
        let index: FxHashMap<&str, usize> = self.modules.iter().enumerate().map(|(i, m)| (m.name.as_str(), i)).collect();
        let imports: Vec<Vec<usize>> = read.iter().map(|(_, _, names)| {
            let mut imports = Vec::new();
            for &i in names.iter().filter_map(|name| index.get(name.as_str())) { if !imports.contains(&i) { imports.push(i); } }
            imports
        }).collect();
        for (module, imports) in self.modules[known..].iter_mut().zip(imports) { module.imports = imports; }
    }

    /// Let `library`, all of whose modules are there, have those that its globs match, `listed`, each after the library's own modules that it
    /// imports (`LeanLib.recCollectLocalModules`).
    pub fn set_modules(&mut self, library: usize, listed: &[String]) {
        let index: FxHashMap<&str, usize> = self.modules.iter().enumerate().map(|(i, m)| (m.name.as_str(), i)).collect();
        let (mut all, mut seen) = (Vec::new(), FxHashSet::default());
        for &start in listed.iter().filter_map(|name| index.get(name.as_str())) {
            let mut open = vec![(start, 0)];
            if !seen.insert(start) { continue; }
            while let Some((module, next)) = open.last_mut() {
                let Some(&import) = self.modules[*module].imports.get(*next) else {
                    all.push(*module);
                    open.pop();
                    continue;
                };
                *next += 1;
                if self.modules[import].library == library && seen.insert(import) { open.push((import, 0)); }
            }
        }
        self.libraries[library].modules = Some(all);
    }

    /// Add what `other`, of the same workspace, has more.
    pub fn merge(&mut self, other: Tables) {
        let key = |l: &Library| (l.package.clone(), l.name.clone());
        let mut libraries: FxHashMap<(String, String), usize> = self.libraries.iter().enumerate().map(|(i, l)| (key(l), i)).collect();
        let library: Vec<usize> = other.libraries.iter().map(|l| *libraries.entry(key(l)).or_insert_with(|| {
            self.libraries.push(Library { modules: None, ..l.clone() });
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
            if self.libraries[i].modules.is_none() {
                self.libraries[i].modules = l.modules.as_ref().map(|all| all.iter().map(|&m| module[m]).collect());
                self.libraries[i].root = l.root.clone();
            }
        }
    }
}

#[derive(Clone, Copy)]
enum Node<'a> {
    Library(usize),
    Module(usize),
    Foreign(&'a Foreign),
}

/// Works the lists out. What several modules have in common is worked out once.
pub struct Graph<'a> {
    tables: &'a Tables,
    /// Modules by name.
    index: FxHashMap<&'a str, usize>,
    /// By module, the libraries of all that it imports, in the order in which Lake comes to them (`collectImportsAux`), and those among them that
    /// are precompiled.
    all: Vec<OnceCell<Box<[u32]>>>,
    precompiled: Vec<OnceCell<Box<[u32]>>>,
    /// [`Graph::within`], by the library's name and the module.
    within: RefCell<FxHashMap<(&'a str, usize), Rc<[Node<'a>]>>>,
    /// By library, the others whose modules its modules import.
    imported: Vec<OnceCell<Vec<usize>>>,
    /// The libraries that a list needed and whose modules the tables don't have.
    unread: RefCell<BTreeSet<usize>>,
    /// The modules whose shared library is named and that the tables don't have.
    unknown: RefCell<BTreeSet<String>>,
}

impl<'a> Graph<'a> {
    pub fn new(tables: &'a Tables) -> Self {
        let none = || vec![OnceCell::new(); tables.modules.len()];
        Self {
            tables, index: tables.modules.iter().enumerate().map(|(i, m)| (m.name.as_str(), i)).collect(), all: none(), precompiled: none(),
            within: RefCell::default(), imported: vec![OnceCell::new(); tables.libraries.len()], unread: RefCell::default(), unknown: RefCell::default(),
        }
    }

    fn library_of(&self, module: usize) -> &'a Library { &self.tables.libraries[self.tables.modules[module].library] }

    /// The libraries of all that `module` imports, each at its first place among the modules as Lake collects them (`collectImportsAux`): an
    /// import after all that it imports itself. Of `precompiled` ones alone (`Module.precompileImports`) or of all (`Module.transImports`).
    fn collected(&self, module: usize, precompiled: bool) -> &[u32] {
        let memo = if precompiled { &self.precompiled } else { &self.all };
        let (mut open, mut begun) = (vec![module], FxHashSet::default());
        while let Some(&next) = open.last() {
            if memo[next].get().is_some() { open.pop(); continue; }
            let imports = &self.tables.modules[next].imports;
            // An unsaved file can import one that imports it. Lake refuses that.
            if begun.insert(next) {
                let before = open.len();
                open.extend(imports.iter().copied().filter(|i| memo[*i].get().is_none() && !begun.contains(i)));
                if open.len() > before { continue; }
            }
            let mut libraries: Vec<u32> = Vec::new();
            for &import in imports {
                let library = self.tables.modules[import].library;
                let own = (!precompiled || self.tables.libraries[library].precompile).then_some(library as u32);
                for l in memo[import].get().into_iter().flatten().copied().chain(own) { if !libraries.contains(&l) { libraries.push(l); } }
            }
            let _ = memo[next].set(libraries.into());
            open.pop();
        }
        memo[module].get().expect("its libraries")
    }

    /// The shared libraries that `module` has loaded for what it imports (`Module.fetchImportLibs`): of a module of its own library, that module's
    /// when the library's modules are precompiled, and another library's as a whole. Lake tells libraries apart by their names alone.
    fn import_nodes(&self, module: usize) -> Vec<Node<'a>> {
        let own = self.library_of(module);
        if own.precompile_modules { return self.within(&own.name, module).to_vec(); }
        let mut nodes = Nodes::default();
        for &library in self.collected(module, !own.precompile_imports) {
            if self.tables.libraries[library as usize].name != own.name { nodes.add(self.tables, Node::Library(library as usize)); }
        }
        nodes.found
    }

    /// The same of all that `module` imports, with the modules of the library named `own` by themselves.
    fn within(&self, own: &'a str, module: usize) -> Rc<[Node<'a>]> {
        if let Some(nodes) = self.within.borrow().get(&(own, module)) { return nodes.clone(); }
        // What an import cycle comes back to adds nothing.
        self.within.borrow_mut().insert((own, module), Rc::from([]));
        let mut nodes = Nodes::default();
        for &import in &self.tables.modules[module].imports {
            let libraries = self.collected(import, false);
            if libraries.iter().any(|&l| self.tables.libraries[l as usize].name == own) {
                for &node in &*self.within(own, import) { nodes.add(self.tables, node); }
            } else {
                for &l in libraries { nodes.add(self.tables, Node::Library(l as usize)); }
            }
            nodes.add(self.tables, self.import_node(own, import));
        }
        let nodes: Rc<[Node<'a>]> = nodes.found.into();
        self.within.borrow_mut().insert((own, module), nodes.clone());
        nodes
    }

    fn import_node(&self, own: &str, import: usize) -> Node<'a> {
        if self.library_of(import).name == own { Node::Module(import) } else { Node::Library(self.tables.modules[import].library) }
    }

    /// The libraries of what `library`'s modules import, as `LeanLib.recBuildShared` collects them.
    fn imported(&self, library: usize) -> &[usize] {
        self.imported[library].get_or_init(|| {
            let Library { name, modules, .. } = &self.tables.libraries[library];
            let Some(modules) = modules else {
                self.unread.borrow_mut().insert(library);
                return Vec::new();
            };
            let (mut nodes, mut seen) = (Nodes::default(), FxHashSet::default());
            for &l in modules.iter().flat_map(|&m| self.collected(m, false)) {
                if seen.insert(l) && self.tables.libraries[l as usize].name != *name { nodes.add(self.tables, Node::Library(l as usize)); }
            }
            nodes.found.iter().map(|node| if let Node::Library(l) = node { *l } else { unreachable!("a library") }).collect()
        })
    }

    fn node(&self, linked: &'a Linked) -> Option<Node<'a>> {
        match linked {
            Linked::Foreign(foreign) => Some(Node::Foreign(foreign)),
            Linked::Library(package, name) => self.tables.libraries.iter().position(|l| l.package == *package && l.name == *name).map(Node::Library),
            Linked::Module(name) => {
                let module = self.index.get(name.as_str()).copied();
                if module.is_none() { self.unknown.borrow_mut().insert(name.clone()); }
                module.map(Node::Module)
            }
        }
    }

    /// The name by which Lake tells shared libraries apart (`Dynlib.name`). A module's has the package's and its own, which are also its library's
    /// where it is the root that makes that a plugin.
    fn name(&self, node: Node<'a>) -> Cow<'a, str> {
        match node {
            Node::Library(i) => Cow::Borrowed(&self.tables.libraries[i].shared),
            Node::Module(i) => {
                let (module, library) = (&self.tables.modules[i], self.library_of(i));
                if library.root.as_ref() == Some(&module.name) { Cow::Borrowed(&library.shared) } else { Cow::Owned(format!("{}/{}", library.package, module.name)) }
            }
            Node::Foreign(f) => Cow::Borrowed(&f.name),
        }
    }

    fn is_plugin(&self, node: Node<'a>) -> bool {
        match node {
            Node::Library(i) => self.tables.libraries[i].plugin,
            Node::Module(_) => true,
            Node::Foreign(f) => f.plugin,
        }
    }

    /// The libraries that the shared library `node` needs: those that `LeanLib.recBuildShared` and `Module.recBuildDynlib` link.
    fn dependencies(&self, node: Node<'a>) -> Vec<Node<'a>> {
        let linked = |library: usize| {
            let foreign = &self.tables.libraries[library].foreign;
            foreign.more_link_libs.iter().filter_map(|linked| self.node(linked)).chain(foreign.extern_libs.iter().map(Node::Foreign))
        };
        match node {
            Node::Library(i) => self.imported(i).iter().map(|&l| Node::Library(l)).chain(linked(i)).collect(),
            Node::Module(i) => {
                let (own, mut nodes) = (&self.library_of(i).name, Nodes::default());
                for &import in &self.tables.modules[i].imports { nodes.add(self.tables, self.import_node(own, import)); }
                nodes.found.into_iter().chain(linked(self.tables.modules[i].library)).collect()
            }
            Node::Foreign(f) => f.deps.iter().chain(&f.runtime_only_deps).map(Node::Foreign).collect(),
        }
    }

    /// What `lean` loads before it elaborates `module`, in order (`computeModuleDeps`).
    fn list(&self, module: usize) -> List<'a> {
        let own = self.library_of(module);
        let externs = own.foreign.extern_libs.iter().filter(|_| own.precompile_imports).map(Node::Foreign);
        let named: Vec<_> = externs.chain(own.foreign.dynlibs.iter().filter_map(|linked| self.node(linked))).collect();
        for &node in &named { self.need(node); }
        self.ordered(named, &own.plugins, &self.import_nodes(module))
    }

    /// The shared libraries `named`, and after them `libraries` with what they need: the plugins last, the library's own `plugins` first.
    fn ordered(&self, named: Vec<Node<'a>>, plugins: &'a [(Linked, String)], libraries: &[Node<'a>]) -> List<'a> {
        let (mut seen, mut order) = (FxHashSet::default(), Vec::new());
        for &node in libraries { self.visit(node, &mut seen, &mut order); }
        let (of_imports, others): (Vec<_>, Vec<_>) = order.into_iter().partition(|&node| self.is_plugin(node));
        let mut list = List { entries: named.into_iter().chain(others).map(|node| (node, false)).collect(), runs: Vec::new() };
        for (linked, module) in plugins {
            let Some(node) = self.node(linked) else { continue };
            self.need(node);
            list.entries.push((node, true));
            list.runs.push(module);
        }
        for node in of_imports {
            list.entries.push((node, true));
            list.runs.extend(match node {
                Node::Library(i) => self.tables.libraries[i].root.as_deref(),
                Node::Module(i) => Some(self.tables.modules[i].name.as_str()),
                Node::Foreign(_) => None,
            });
        }
        list
    }

    /// `mkLoadOrder`: a library after those it needs, each name once.
    fn visit(&self, node: Node<'a>, seen: &mut FxHashSet<Cow<'a, str>>, order: &mut Vec<Node<'a>>) {
        if !seen.insert(self.name(node)) { return; }
        for dependency in self.dependencies(node) { self.visit(dependency, seen, order); }
        order.push(node);
    }

    /// What a library that is named has linked into it depends on its modules, whether or not what they import is loaded.
    fn need(&self, node: Node<'a>) {
        if let Node::Library(i) = node && self.tables.libraries[i].modules.is_none() { self.unread.borrow_mut().insert(i); }
    }

    /// The libraries whose modules have to be read for the modules' lists, and modules that are needed by themselves.
    pub fn unread(&self) -> (Vec<usize>, Vec<String>) {
        for module in 0..self.tables.modules.len() { self.list(module); }
        (self.unread.borrow().iter().copied().collect(), self.unknown.borrow().iter().cloned().collect())
    }

    /// No list was made without all modules of the libraries in it.
    fn assert_whole(&self) {
        let unread: Vec<String> = self.unread.borrow().iter().map(|&l| format!("{}/{}", self.tables.libraries[l].package, self.tables.libraries[l].name)).collect();
        assert!(unread.is_empty(), "the modules of libraries whose shared library is loaded were not read: {}", unread.join(", "));
        let unknown: Vec<String> = self.unknown.borrow().iter().cloned().collect();
        assert!(unknown.is_empty(), "modules whose shared library a lakefile names can't be read: {}", unknown.join(", "));
    }

    /// The modules whose initializers Lean runs for `module` before it elaborates it: those of its library's plugins, and those that the
    /// plugins that it loads for the imports have.
    pub fn plugins(&self, module: &str) -> Vec<&'a str> {
        let Some(&module) = self.index.get(module) else { return Vec::new() };
        let list = self.list(module);
        self.assert_whole();
        list.runs
    }

    /// The libraries, by their index, whose C code is in a list of `modules`.
    pub fn libraries(&self, modules: impl IntoIterator<Item = &'a str>) -> BTreeSet<usize> {
        let mut libraries = BTreeSet::new();
        for module in modules.into_iter().filter_map(|m| self.index.get(m).copied()) {
            libraries.extend(self.list(module).entries.into_iter().filter_map(|(node, _)| match node {
                Node::Library(i) => Some(i),
                Node::Module(i) => Some(self.tables.modules[i].library),
                Node::Foreign(_) => None,
            }));
            // Its `extern_lib`s, which aren't known before they are built.
            if self.library_of(module).precompile_imports { libraries.insert(self.tables.modules[module].library); }
        }
        self.assert_whole();
        libraries
    }
}

/// Shared libraries in the order in which they come first: another library's once by its name.
#[derive(Default)]
struct Nodes<'a> { found: Vec<Node<'a>>, names: FxHashSet<&'a str>, modules: FxHashSet<usize> }

impl<'a> Nodes<'a> {
    fn add(&mut self, tables: &'a Tables, node: Node<'a>) {
        let is_new = match node {
            Node::Library(i) => self.names.insert(&tables.libraries[i].name),
            Node::Module(i) => self.modules.insert(i),
            Node::Foreign(_) => true,
        };
        if is_new { self.found.push(node); }
    }
}

/// What is loaded, in order, each with whether it is as a plugin, and the modules whose initializers run.
struct List<'a> { entries: Vec<(Node<'a>, bool)>, runs: Vec<&'a str> }

/// A loaded file, with the hash of its content and of the files it needs, which the loader brings.
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq, Hash)]
pub struct File { pub path: PathBuf, pub content: String }

/// An entry of a module's list.
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Load {
    /// The native code of a library's modules, by the library's index, with the shared library of its `moreLinkObjs`, which Lake links into it.
    Library { library: u32, objects: Option<File>, plugin: bool },
    /// The native code of one module.
    Module { module: String, plugin: bool },
    /// A library of other code.
    Foreign { file: File, plugin: bool },
    /// Something of this library's C code that isn't built, or not up to date. Where it would be, and whether it has a function, isn't known.
    Missing(u32),
}

impl Load {
    /// The shared library of other code than Lean's in it.
    pub fn file(&self) -> Option<&File> {
        match self {
            Load::Library { objects, .. } => objects.as_ref(),
            Load::Module { .. } | Load::Missing(_) => None,
            Load::Foreign { file, .. } => Some(file),
        }
    }
}

/// The lists of a build's modules, as its processes get them: what is in no list is not loaded, and not found.
#[derive(Deserialize, Serialize, Clone, Debug, Default, PartialEq, Eq)]
pub struct Lists {
    lists: Vec<Vec<Load>>,
    /// The list of each module that has one, by name.
    of: BTreeMap<String, u32>,
    /// The library of each module.
    library_of: BTreeMap<String, u32>,
    /// By library, what an importer of it has loaded for it, if it is precompiled, the digest of its package, its name and its modules, and its
    /// package and name.
    libraries: Vec<(Option<u32>, String, (String, String))>,
}

impl Lists {
    /// The lists of `tables`' modules, whose C libraries are `natives`: none where it has no C code. Of `needed`, those that `natives` don't have
    /// are missing.
    pub fn new(mut tables: Tables, natives: &[super::plan::NativeFile], needed: &[super::plan::Natives]) -> Self {
        if tables.modules.is_empty() { return Self::default(); }
        let mut contents: FxHashMap<&Path, &str> = FxHashMap::default();
        let objects: Vec<Option<&PathBuf>> = tables.libraries.iter_mut().map(|library| {
            let file = natives.iter().find(|f| f.package == library.package && f.library == library.name)?;
            library.foreign = file.foreign.clone();
            contents.extend(file.contents.iter().map(|(path, content)| (path.as_path(), content.as_str())));
            file.file.as_ref()
        }).collect();
        let graph = Graph::new(&tables);
        let file = |path: &PathBuf| File { path: path.clone(), content: contents.get(path.as_path()).unwrap_or_else(|| panic!("{}: no content", path.display())).to_string() };
        fn whole(library: &Foreign, file: &impl Fn(&PathBuf) -> File) -> File {
            let File { path, content } = file(&library.path);
            let needed = |libraries: &[Foreign]| -> Vec<String> { libraries.iter().map(|l| whole(l, file).content).collect() };
            File { path, content: digest_of(&(content, needed(&library.deps), needed(&library.runtime_only_deps))) }
        }
        let (mut lists, mut known) = (Vec::new(), FxHashMap::default());
        let missing: BTreeSet<usize> = needed.iter().filter(|n| !natives.iter().any(|f| f.package == n.package && f.library == n.library))
            .filter_map(|n| tables.libraries.iter().position(|l| l.package == n.package && l.name == n.library)).collect();
        let mut keep = |list: List<'_>, own: Option<usize>| -> Option<u32> {
            let of = |&(node, _): &(Node<'_>, bool)| match node { Node::Library(i) => Some(i), Node::Module(i) => Some(tables.modules[i].library), Node::Foreign(_) => None };
            let own = own.filter(|&l| tables.libraries[l].has_dynlibs || tables.libraries[l].precompile_imports);
            let lacks: BTreeSet<usize> = list.entries.iter().filter_map(of).chain(own).filter(|l| missing.contains(l)).collect();
            let mut list: Vec<Load> = list.entries.into_iter().map(|(node, plugin)| match node {
                Node::Library(i) => Load::Library { library: i as u32, objects: objects[i].map(file), plugin },
                Node::Module(i) => Load::Module { module: tables.modules[i].name.clone(), plugin },
                Node::Foreign(f) => Load::Foreign { file: whole(f, &file), plugin },
            }).collect();
            list.extend(lacks.into_iter().map(|l| Load::Missing(l as u32)));
            if list.is_empty() { return None; }
            Some(*known.entry(list).or_insert_with_key(|list| {
                lists.push(list.clone());
                lists.len() as u32 - 1
            }))
        };
        let of = (0..tables.modules.len()).filter_map(|m| Some((tables.modules[m].name.clone(), keep(graph.list(m), Some(tables.modules[m].library))?))).collect();
        // One without its modules isn't in the plan.
        let libraries = tables.libraries.iter().enumerate().map(|(i, library)| {
            let modules: Vec<&str> = library.modules.iter().flatten().map(|&m| tables.modules[m].name.as_str()).collect();
            let digest = digest_of(&(&library.package, &library.name, modules));
            ((library.precompile && library.modules.is_some()).then(|| keep(graph.ordered(Vec::new(), &[], &[Node::Library(i)]), None)).flatten(), digest, (library.package.clone(), library.name.clone()))
        }).collect();
        graph.assert_whole();
        let library_of = tables.modules.iter().map(|m| (m.name.clone(), m.library as u32)).collect();
        Self { lists, of, library_of, libraries }
    }

    /// The library of `module`, when it is one of the project's or its packages'.
    pub fn library(&self, module: &str) -> Option<u32> { self.library_of.get(module).copied() }

    /// What is loaded for `module`.
    pub fn of(&self, module: &str) -> &[Load] { self.of.get(module).map_or(&[], |&list| &self.lists[list as usize]) }

    /// Of the libraries `stale`, by package and name, the C code isn't up to date: only the files that `fresh` have stay.
    pub fn forget(&mut self, stale: &[(String, String)], fresh: &[super::plan::NativeFile]) {
        let is_stale = |l: &u32| stale.contains(&self.libraries[*l as usize].2);
        let gone = |file: &File| !fresh.iter().any(|row| row.contents.contains_key(&file.path));
        let Some(any) = (0..self.libraries.len() as u32).find(|l| is_stale(l)) else { return };
        for list in &mut self.lists {
            let lacks: Vec<u32> = list.iter().filter_map(|load| match load {
                Load::Library { library, .. } => Some(*library),
                Load::Module { module, .. } => self.library_of.get(module).copied(),
                Load::Foreign { file, .. } => gone(file).then_some(any),
                Load::Missing(_) => None,
            }).filter(is_stale).collect();
            list.retain(|load| !matches!(load, Load::Foreign { file, .. } if gone(file)));
            for load in &mut *list { if let Load::Library { objects, .. } = load { objects.take_if(|file| gone(file)); } }
            list.extend(lacks.into_iter().collect::<BTreeSet<_>>().into_iter().map(Load::Missing));
        }
    }

    /// Whether something of `module`'s list is missing.
    pub fn is_incomplete(&self, module: &str) -> bool { self.of(module).iter().any(|load| matches!(load, Load::Missing(_))) }

    /// The libraries in any list: what their modules export is found by what loads them.
    pub fn loaded(&self) -> FxHashSet<u32> {
        self.lists.iter().flatten().filter_map(|load| match load {
            Load::Library { library, .. } => Some(*library),
            Load::Module { module, .. } => self.library(module),
            Load::Foreign { .. } | Load::Missing(_) => None,
        }).collect()
    }

    /// What is loaded for a module that imports one of `library`.
    pub fn of_importer(&self, library: u32) -> &[Load] { self.libraries[library as usize].0.map_or(&[], |list| &self.lists[list as usize]) }

    /// What the key of `module` has of its list: all but where the files are, as it is a module's only way to code of the project that isn't in
    /// its imports' files. A library that C code loads and that Lake isn't told of is in no list, and not in the key.
    pub fn digest(&self, module: &str) -> Option<String> {
        let list = self.of(module);
        let library = |l: u32| self.libraries[l as usize].1.as_str();
        // A file that is in the list twice is loaded once.
        let first = |path: &Path| list.iter().position(|load| load.file().is_some_and(|f| f.path == path));
        let entries: Vec<_> = list.iter().map(|load| match load {
            Load::Library { library: l, objects, plugin } => ("library", library(*l), objects.as_ref().map(|f| f.content.as_str()), None, *plugin),
            Load::Module { module, plugin } => (module.as_str(), library(self.library(module).expect("its library")), None, None, *plugin),
            Load::Foreign { file, plugin } => ("foreign", "", Some(file.content.as_str()), first(&file.path), *plugin),
            Load::Missing(l) => ("missing", library(*l), None, None, false),
        }).collect();
        (!entries.is_empty()).then(|| digest_of(&entries))
    }

    /// Whether a list has C code of the library of `module`.
    pub fn has_foreign(&self, module: &str) -> bool { self.library(module).is_some_and(|l| self.of_importer(l).iter().any(|load| load.file().is_some())) }
}

fn digest_of(value: &impl Serialize) -> String { blake3::hash(&serde_json::to_vec(value).expect("serialize a list")).to_hex().to_string() }

#[cfg(test)]
mod tests {
    use super::*;

    fn foreign(name: &str) -> Foreign {
        Foreign { name: name.into(), path: format!("lib{name}.so").into(), plugin: false, deps: Vec::new(), runtime_only_deps: Vec::new() }
    }

    fn linked(names: &[&str]) -> ForeignLibraries { ForeignLibraries { more_link_libs: names.iter().map(|n| Linked::Foreign(foreign(n))).collect(), ..Default::default() } }

    fn loaded(names: &[&str]) -> ForeignLibraries { ForeignLibraries { dynlibs: names.iter().map(|n| Linked::Foreign(foreign(n))).collect(), ..Default::default() } }

    /// A library of package `p` with the modules `modules`, each with its imports. One of a single module is a plugin.
    type Spec<'a> = (Library, &'a [(&'a str, &'a [&'a str])]);

    fn library(name: &str) -> Library { Library { package: "p".into(), name: name.into(), shared: format!("p_{name}"), ..Default::default() } }

    fn precompiled(name: &str) -> Library { Library { precompile_modules: true, precompile: true, precompile_imports: true, ..library(name) } }

    fn tables(specs: Vec<Spec<'_>>) -> Tables {
        let names: Vec<&str> = specs.iter().flat_map(|(_, modules)| modules.iter().map(|(name, _)| *name)).collect();
        let index = |name: &&str| names.iter().position(|n| n == name).expect("a module");
        let (mut libraries, mut modules) = (Vec::new(), Vec::new());
        for (library, own) in specs {
            let root = (own.len() == 1).then(|| own[0].0.to_owned());
            libraries.push(Library { plugin: root.is_some(), root, modules: Some((modules.len()..modules.len() + own.len()).collect()), ..library });
            modules.extend(own.iter().map(|(name, imports)| Module { name: (*name).into(), library: libraries.len() - 1, imports: imports.iter().map(index).collect() }));
        }
        Tables { libraries, modules, root_plugins: Vec::new() }
    }

    /// The list of `module`: libraries by their names, modules with a `+`, and the files of others.
    fn list(tables: &Tables, module: &str) -> Vec<String> {
        let graph = Graph::new(tables);
        graph.list(graph.index[module]).entries.into_iter().map(|(node, _)| match node {
            Node::Library(i) => tables.libraries[i].name.clone(),
            Node::Module(i) => format!("+{}", tables.modules[i].name),
            Node::Foreign(f) => f.path.display().to_string(),
        }).collect()
    }

    /// The lists in the setups that Lake 4.37 writes for these modules.
    #[test]
    fn modules_load_what_lake_lists() {
        let named = |linked: Vec<Linked>| ForeignLibraries { dynlibs: linked, ..Default::default() };
        let hidden = || Linked::Library("p".into(), "Hidden".into());
        let tables = tables(vec![
            (Library { foreign: linked(&["lib1"]), ..library("Hidden") }, &[("Hidden", &[])]),
            (Library { foreign: linked(&["lib2"]), ..precompiled("A") }, &[("A.Focus", &[]), ("A.Extra", &["Hidden"])]),
            (library("Consumer"), &[("Consumer", &["A.Focus"])]),
            (Library { foreign: loaded(&["lib3"]), ..library("Own") }, &[("Own", &["A.Focus"])]),
            (Library { foreign: linked(&["lib2"]), ..library("Plain") }, &[("Plain", &[])]),
            (Library { precompile_imports: true, ..library("PreImp") }, &[("PreImp", &["Plain"])]),
            (Library { foreign: loaded(&["lib3"]), ..library("PlainUser") }, &[("PlainUser", &["Plain"])]),
            (Library { precompile: true, foreign: linked(&["lib2"]), ..library("LibOnly") }, &[("LibOnly", &[])]),
            (library("UsesLibOnly"), &[("UsesLibOnly", &["LibOnly"])]),
            // `dynlibs := #[`@/Hidden:shared, lib3, `@/+A.Extra:dynlib]`, and `moreLinkLibs := #[`@/Hidden:shared]` of a precompiled library.
            (Library { foreign: named(vec![hidden(), Linked::Foreign(foreign("lib3")), Linked::Module("A.Extra".into())]), ..library("Names") }, &[("Names", &[])]),
            (Library { precompile: true, foreign: ForeignLibraries { more_link_libs: vec![hidden()], ..Default::default() }, ..library("Links") }, &[("Links", &[])]),
            (library("UsesLinks"), &[("UsesLinks", &["Links"])]),
        ]);
        let graph = Graph::new(&tables);
        for (module, expected, libraries) in [
            ("Hidden", &[][..], &[][..]),
            ("A.Focus", &[], &["A"]),
            ("A.Extra", &["liblib1.so", "Hidden"], &["Hidden", "A"]),
            ("Consumer", &["liblib1.so", "liblib2.so", "A", "Hidden"], &["Hidden", "A"]),
            ("Own", &["liblib3.so", "liblib1.so", "liblib2.so", "A", "Hidden"], &["Hidden", "A"]),
            ("PreImp", &["liblib2.so", "Plain"], &["Plain", "PreImp"]),
            ("PlainUser", &["liblib3.so"], &[]),
            ("UsesLibOnly", &["liblib2.so", "LibOnly"], &["LibOnly"]),
            ("Names", &["Hidden", "liblib3.so", "+A.Extra"], &["Hidden", "A"]),
            ("UsesLinks", &["liblib1.so", "Hidden", "Links"], &["Hidden", "Links"]),
        ] {
            assert_eq!(list(&tables, module), expected, "{module}");
            let found: Vec<&str> = graph.libraries([module]).into_iter().map(|l| tables.libraries[l].name.as_str()).collect();
            assert_eq!(found, libraries, "{module}");
        }
    }

    /// Which modules' initializers run: of the plugins among the shared libraries that a module's imports bring.
    #[test]
    fn plugins_are_of_the_list() {
        let plain = |name: &str| library(name);
        let tables = tables(vec![
            (precompiled("LibA"), &[("LibA", &[])]),
            (precompiled("LibUse"), &[("LibUse.Attr", &[]), ("LibUse.Use", &["LibUse.Attr"]), ("LibUse.Both", &["LibA", "LibUse.Use"])]),
            (plain("LibB"), &[("LibB", &["LibA"])]),
            (plain("Uses"), &[("Uses", &["LibA"])]),
            (Library { precompile_imports: true, ..library("LibC") }, &[("LibC", &["LibB"])]),
            (plain("LibP"), &[("LibP", &[])]),
            (precompiled("LibMulti"), &[("LibMulti.R1", &[]), ("LibMulti.R2", &["LibMulti.R1", "LibP"])]),
            (plain("UsesMulti"), &[("UsesMulti", &["LibMulti.R1"])]),
            (Library { precompile: true, ..library("LibOnly") }, &[("LibOnly", &[])]),
            (plain("UsesOnly"), &[("UsesOnly", &["LibOnly"])]),
            (plain("UsesMid"), &[("UsesMid", &["LibB"])]),
            // A shared library that the lakefile names is loaded, and not as a plugin.
            (Library { foreign: ForeignLibraries { dynlibs: vec![Linked::Library("p".into(), "LibA".into())], ..Default::default() }, ..library("Loads") }, &[("Loads", &[])]),
            // One that it names as a plugin is loaded before those of the imports, whether or not its name makes it one.
            (Library { plugins: vec![(Linked::Library("p".into(), "LibUse".into()), "LibUse.Attr".into())], ..library("Plugs") }, &[("Plugs", &["LibA"])]),
        ]);
        let graph = Graph::new(&tables);
        for (module, plugins) in [
            ("LibA", &[][..]), ("LibUse.Use", &["LibUse.Attr"]), ("LibUse.Both", &["LibA", "LibUse.Attr", "LibUse.Use"]), ("Uses", &["LibA"]),
            ("LibC", &["LibA", "LibB"]), ("LibMulti.R2", &["LibMulti.R1", "LibP"]), ("UsesMulti", &["LibP"]), ("UsesOnly", &["LibOnly"]), ("UsesMid", &["LibA"]), ("Loads", &[]), ("Plugs", &["LibUse.Attr", "LibA"]),
            ("none", &[]),
        ] { assert_eq!(graph.plugins(module), plugins, "{module}"); }
        // A file of no library, and one whose unsaved text comes back to itself.
        let mut with_file = tables.clone();
        with_file.set_imports("File", None, &["LibB".into(), "LibMulti.R1".into()]);
        assert_eq!(Graph::new(&with_file).plugins("File"), ["LibA", "LibP"]);
        with_file.set_imports("LibA", None, &["LibB".into()]);
        assert_eq!(Graph::new(&with_file).plugins("File"), ["LibB", "LibA", "LibP"]);
    }

    /// Everything that changes what is loaded, or in which order, changes the digest of the list: with the same files, too.
    #[test]
    fn a_digest_is_of_the_whole_list() {
        let hidden = |name: &str| Linked::Library("p".into(), name.into());
        let change = |change: &dyn Fn(&mut Tables)| {
            let mut tables = tables(vec![
                (Library { foreign: linked(&["lib1", "lib2"]), ..precompiled("A") }, &[("A", &[])]),
                (library("H4"), &[("H4", &[])]),
                (library("H5"), &[("H5", &[])]),
                (Library { foreign: ForeignLibraries { more_link_libs: vec![hidden("H4"), hidden("H5")], ..Default::default() }, ..precompiled("D") }, &[("D", &[])]),
                (Library { foreign: ForeignLibraries { dynlibs: vec![hidden("H4"), hidden("H5")], ..Default::default() }, ..library("Uses") }, &[("Uses", &["A"]), ("UsesD", &["D"])]),
                (library("Plain"), &[("Plain", &["H4"])]),
            ]);
            change(&mut tables);
            let natives: Vec<_> = tables.libraries.iter().map(|l| crate::build::plan::NativeFile {
                package: l.package.clone(), library: l.name.clone(), modules: Vec::new(), file: None, foreign: l.foreign.clone(),
                contents: l.foreign.paths().into_iter().map(|p| (p.to_owned(), p.file_name().unwrap().to_str().unwrap().to_owned())).collect(), inputs: Vec::new(), trace: None,
            }).collect();
            let lists = Lists::new(tables, &natives, &[]);
            assert_eq!(lists.digest("Plain"), None);
            (lists.digest("Uses").expect("a list"), lists.digest("UsesD").expect("a list"))
        };
        let (uses, uses_d) = change(&|_| {});
        for (i, (edit, which)) in [
            (&(|t: &mut Tables| t.libraries[0].foreign = linked(&["lib2", "lib1"])) as &dyn Fn(&mut Tables), (true, false)),
            (&|t| t.libraries[0].foreign = linked(&["lib1"]), (true, false)),
            (&|t| t.libraries[4].foreign.dynlibs.reverse(), (true, true)),
            (&|t| t.libraries[3].foreign.more_link_libs.reverse(), (false, true)),
            // No plugin any more, so that it comes before the others. What `dynlibs` name isn't loaded as one.
            (&|t| (t.libraries[2].shared, t.libraries[2].plugin) = ("other5".into(), false), (false, true)),
            (&|t| t.libraries[2].shared = "p_H4".into(), (false, true)),
            (&|t| t.libraries[3].precompile = false, (false, true)),
        ].into_iter().enumerate() {
            let (one, other) = change(edit);
            assert_eq!((one != uses, other != uses_d), which, "{i}");
        }
        // Where the files are changes nothing, nor do the workspace's other libraries.
        let elsewhere = change(&|t| {
            let mut moved = foreign("lib1");
            moved.path = "elsewhere/liblib1.so".into();
            t.libraries[0].foreign.more_link_libs[0] = Linked::Foreign(moved);
            t.libraries.insert(0, library("New"));
            for module in &mut t.modules { module.library += 1; }
        });
        assert_eq!(elsewhere, (uses, uses_d));
        // What a loaded file needs, the loader brings: it isn't in the list.
        let needs = |name: &str| change(&|t| t.libraries[4].foreign.dynlibs.push(Linked::Foreign(Foreign { deps: vec![foreign(name)], ..foreign("lib4") }))).0;
        assert_ne!(needs("lib1"), needs("lib3"));
    }
}
