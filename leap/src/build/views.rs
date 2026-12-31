//! What a module has of the modules below it: which ones, in which order and how, as Lean's `importModules` puts them together
//! ([`Modules::effective_imports`]), and in which order their parsers come. An importer with the same view of two closures gets the
//! same modules in both, and only what is in them can differ. The headers alone don't show it: a module in between can stop passing
//! one on, or import one more that its own importers never get.
//!
//! The view is that of a build. A file whose options set `Elab.inServer` imports at the language server's level, and has another.
use super::changes::{Build, Level};
use crate::artifact::{Artifact, DirectImport, Hash, Section};
use crate::modules::{EffectiveImport, Modules};
use crate::name::{Name, Names};
use rustc_hash::FxHashMap;
use std::path::Path;
use std::rc::Rc;

/// What a view needs to know of a module.
pub(crate) struct Node {
    module: String,
    direct: Vec<DirectImport>,
    /// Whether its file is in the module system.
    is_module: bool,
    /// Whether it adds something to its importers' parsers.
    has_parsers: bool,
}

impl Node {
    fn of(artifact: &Artifact) -> Result<Node, String> {
        #[derive(serde::Deserialize)]
        struct Visibility { #[serde(default)] module: bool }
        #[derive(serde::Deserialize)]
        struct Facts { visibility: Visibility, parser: Vec<serde::de::IgnoredAny> }
        let facts: Facts = crate::json::from_slice_deep(artifact.section(Section::Module)?).map_err(|e| e.to_string())?;
        Ok(Node { module: artifact.header.module.clone(), direct: artifact.header.direct.clone(), is_module: facts.visibility.module, has_parsers: !facts.parser.is_empty() })
    }
}

/// How an importer has a module: Lean's flags of the import, all paths to it taken together.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Flags { import_all: bool, is_exported: bool, is_meta: bool, ir_phases: crate::modules::IrPhases, has_data: bool, needs_ir_trans: bool }

/// The modules that an importer has, the toolchain's among them.
#[derive(PartialEq, Eq, Debug)]
pub(crate) struct View {
    /// In Lean's order.
    modules: Vec<(String, Flags)>,
    /// Those with parsers, in the order in which these are added. It follows all imports, those too that the importer doesn't get.
    parsers: Vec<String>,
}

impl View {
    /// That of the last of `closure`, which has every module of the closure, each after those it imports.
    pub(crate) fn of(closure: &[Rc<Node>]) -> View {
        use crate::parse::state;
        let (mut names, mut modules, mut parsers) = (Names::new(), Modules::without_constants(), state::Export::default());
        let mut at: FxHashMap<&str, u32> = FxHashMap::default();
        for node in closure {
            let imports: Vec<(u32, bool, bool, bool)> = node.direct.iter().map(|i| (at[i.module.as_str()], i.public, i.all, i.meta)).collect();
            let name = crate::name::module_parts(&node.module).fold(Name::ANON, |prefix, part| names.str(prefix, part));
            at.insert(&node.module, modules.add_module(name, &imports, node.is_module));
            // Of the entries only their order matters here: one stands for all.
            let entries = if node.has_parsers { vec![(None, state::Entry::Kind(name))] } else { Vec::new() };
            parsers.add(node.module.clone(), state::Module { imports: parser_imports(node), entries });
        }
        let importer = closure.last().expect("an importer");
        let has_parsers: FxHashMap<&str, bool> = closure.iter().map(|node| (node.module.as_str(), node.has_parsers)).collect();
        View {
            modules: modules.effective_imports(at[importer.module.as_str()]).into_iter()
                .map(|EffectiveImport { module, import_all, is_exported, is_meta, ir_phases, has_data, needs_ir_trans }|
                    (closure[module as usize].module.clone(), Flags { import_all, is_exported, is_meta, ir_phases, has_data, needs_ir_trans })).collect(),
            parsers: parsers.parser_sources(&parser_imports(importer), importer.is_module).into_iter().filter(|module| has_parsers[module]).map(str::to_owned).collect(),
        }
    }

    /// The modules with the level at which the importer has each.
    pub(crate) fn levels(&self) -> impl Iterator<Item = (&str, Level)> {
        self.modules.iter().map(|(module, flags)| (module.as_str(), if flags.import_all { Level::All } else { Level::Exported }))
    }

    /// In what `new` differs from this one, if it does.
    pub(crate) fn difference(&self, new: &View) -> Option<String> {
        if self == new { return None; }
        let flags = |view: &View| view.modules.iter().cloned().collect::<FxHashMap<String, Flags>>();
        let (had, has) = (flags(self), flags(new));
        if let Some((module, _)) = self.modules.iter().find(|(m, _)| !has.contains_key(m)) { return Some(format!("{module} is not there any more")); }
        if let Some((module, _)) = new.modules.iter().find(|(m, _)| !had.contains_key(m)) { return Some(format!("{module} is new")); }
        if let Some((module, _)) = self.modules.iter().find(|(m, f)| has[m] != *f) { return Some(format!("{module} is imported otherwise")); }
        Some(if self.modules != new.modules { "the order" } else { "the order of the parsers" }.into())
    }
}

fn parser_imports(node: &Node) -> Vec<crate::parse::state::Import> {
    node.direct.iter().map(|i| crate::parse::state::Import { module: i.module.clone(), exported: i.public, all: i.all }).collect()
}

/// `import-changes TOOLCHAIN`, the directory of the toolchain's set: for each line `OLD NEW` of the input, two artifacts of a module, each
/// beside those of all it imports, a line of JSON: in what its two views differ, if they do, or else of each module below it that is
/// another artifact now what [`super::changes`] says of it at the importer's level.
pub(crate) fn command(toolchain: &Path) {
    let toolchain = super::deps::DependencySet::load(toolchain);
    let base = toolchain.toolchain_key();
    let node = |artifact: Artifact| Rc::new(Node::of(&artifact).unwrap_or_else(|e| panic!("{}: {e}", artifact.header.module)));
    let own: Vec<Rc<Node>> = toolchain.modules.iter().map(|m| node(m.open())).collect();
    let mut nodes: FxHashMap<Hash, Rc<Node>> = FxHashMap::default();
    for pair in std::io::stdin().lines().map(|l| l.expect("a line")) {
        let (old, new) = pair.split_once(' ').expect("two artifacts");
        let [(old, old_view), (new, new_view)] = [old, new].map(|path| {
            let path = Path::new(path);
            let hash = crate::artifact::of_hex(&path.file_stem().expect("an artifact").to_string_lossy()).expect("an artifact");
            let importer = Artifact::map(path, &hash).expect("an artifact");
            assert_eq!(importer.header.base, base, "{} is over another toolchain", importer.header.module);
            let of = |a: &Artifact| a.imports().unwrap_or_else(|e| panic!("{}: {e}", a.header.module)).direct().iter().rev().cloned().collect::<Vec<_>>();
            // The modules below it, each after its own imports, which are taken in their order.
            let mut below: FxHashMap<String, (std::path::PathBuf, Hash)> = FxHashMap::default();
            let mut closure: Vec<Rc<Node>> = own.clone();
            let mut stack: Vec<(Option<Rc<Node>>, Vec<crate::artifact::Import>)> = vec![(None, of(&importer))];
            while let Some((_, imports)) = stack.last_mut() {
                let Some(import) = imports.pop() else {
                    closure.extend(stack.pop().and_then(|(done, _)| done));
                    continue;
                };
                let path = crate::artifact::path(path.parent().expect("a directory"), &import.hash);
                if let Some((_, had)) = below.get(&import.module) {
                    assert_eq!(*had, import.hash, "{} is over two artifacts of {}", importer.header.module, import.module);
                    continue;
                }
                let artifact = Artifact::map(&path, &import.hash).expect("an artifact");
                stack.push((Some(nodes.entry(import.hash).or_insert_with(|| Rc::new(Node::of(&artifact).unwrap_or_else(|e| panic!("{}: {e}", import.module)))).clone()), of(&artifact)));
                below.insert(import.module, (path, import.hash));
            }
            closure.push(node(importer));
            (below, View::of(&closure))
        });
        if let Some(difference) = old_view.difference(&new_view) { println!("{}", serde_json::json!({"view": difference})); continue; }
        let changed: serde_json::Map<String, serde_json::Value> = old_view.levels().filter_map(|(module, level)| {
            // One of the toolchain's is in neither.
            let ((old_path, old_hash), (new_path, new_hash)) = (old.get(module)?, new.get(module)?);
            if old_hash == new_hash { return None; }
            let [old, new] = [old_path, new_path].map(|path| Build::open(path).expect("an artifact"));
            Some((module.to_owned(), super::changes::shown(&old, &new, level)))
        }).collect();
        println!("{}", serde_json::json!({"below": changed}));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The view that the last module has of a closure, written `Name: import, import` with the words of an import before its name. A name with
    /// `!` is of a file outside the module system, and one with `+` has parsers.
    fn view(closure: &str) -> View {
        let read = closure.lines().map(str::trim).filter(|l| !l.is_empty()).map(|line| {
            let (module, imports) = line.split_once(':').expect("a module");
            let direct = imports.split(',').map(str::trim).filter(|i| !i.is_empty()).map(|import| {
                let words: Vec<&str> = import.split(' ').collect();
                let has = |word| words.contains(&word);
                DirectImport { module: words.last().unwrap().to_string(), public: has("public"), all: has("all"), meta: has("meta") }
            }).collect();
            Rc::new(Node { module: module.trim_end_matches(['!', '+']).into(), direct, is_module: !module.contains('!'), has_parsers: module.contains('+') })
        });
        View::of(&read.collect::<Vec<_>>())
    }

    fn difference(old: &str, new: &str) -> Option<String> { view(old).difference(&view(new)) }

    #[test]
    fn a_private_import_below_changes_the_view_of_importers_that_get_it() {
        let with = |mid: &str, top: &str| format!("Dep:\nNew:\nMid: public Dep{mid}\nTop: {top}");
        assert_eq!(difference(&with("", "public Mid"), &with(", New", "public Mid")), None);
        assert_eq!(difference(&with("", "public Mid"), &with(", public New", "public Mid")).as_deref(), Some("New is new"));
        assert_eq!(difference(&with("", "all Mid"), &with(", New", "all Mid")).as_deref(), Some("New is new"));
        assert_eq!(difference(&with("", "public Mid").replace("Top", "Top!"), &with(", New", "public Mid").replace("Top", "Top!")).as_deref(), Some("New is new"));
    }

    #[test]
    fn a_view_is_of_all_paths_and_in_order() {
        let base = "A:\nB:\nMid: public A, public B\nTop: Mid";
        assert_eq!(difference(base, "A:\nB:\nMid: public B, public A\nTop: Mid").as_deref(), Some("the order"));
        assert_eq!(difference(base, "A:\nB:\nMid: public A, public meta B\nTop: Mid").as_deref(), Some("B is imported otherwise"));
        assert_eq!(difference(base, "A:\nB:\nMid: public A, public B\nTop: Mid, all A").as_deref(), Some("A is imported otherwise"));
        assert_eq!(difference(base, "A:\nB:\nMid: public A\nTop: Mid").as_deref(), Some("B is not there any more"));
        // One that comes by another path as well stays.
        assert_eq!(difference("A:\nMid: public A\nTop: A, Mid", "A:\nMid:\nTop: A, Mid"), None);
    }

    #[test]
    fn parsers_follow_imports_that_the_importer_does_not_get() {
        let with = |mid: &str| format!("A+:\nB+:\nMid: {mid}\nTop: Mid, A, B");
        assert_eq!(view(&with("")).modules, view(&with("B")).modules);
        assert_eq!((view(&with("")).parsers, view(&with("B")).parsers), (vec!["A".to_owned(), "B".into()], vec!["B".to_owned(), "A".into()]));
        assert_eq!(difference(&with(""), &with("B")).as_deref(), Some("the order of the parsers"));
        // Without parsers there is nothing to order.
        assert_eq!(difference(&with("").replace('+', ""), &with("B").replace('+', "")), None);
        assert_eq!(difference(&with(""), &with("A")), None);
    }

    #[test]
    fn the_order_follows_what_the_toolchains_modules_import() {
        // `T` is imported for compile time by another module first, and only then comes what it imports for itself.
        let with = |low: &str, mid: &str| format!("{low}\nMid: public {mid}T\nEnd: public meta T\nTop: T, Mid, End");
        let order = |view: View| view.modules.into_iter().map(|(module, _)| module).collect::<Vec<_>>();
        let whole = "Q:\nT: Q";
        assert_eq!((order(view(&with(whole, ""))), order(view(&with(whole, "meta ")))), (["T", "Mid", "Q", "End"].map(String::from).to_vec(), ["T", "Q", "Mid", "End"].map(String::from).to_vec()));
        assert_eq!(difference(&with(whole, ""), &with(whole, "meta ")).as_deref(), Some("the order"));
        // Without what `T` imports the two would look the same.
        assert_eq!(difference(&with("T:", ""), &with("T:", "meta ")), None);
    }

    #[test]
    fn levels_follow_import_all() {
        let view = view("Low:\nA: public Low\nB: all A\nC: public A\nTop: all B, C");
        let level = |module: &str| view.levels().find(|(m, _)| *m == module).map(|(_, level)| level);
        assert_eq!([level("A"), level("B"), level("C"), level("Low")], [Some(Level::All), Some(Level::All), Some(Level::Exported), Some(Level::Exported)]);
    }
}
