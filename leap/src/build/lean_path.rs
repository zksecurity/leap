//! Lean's search of `LEAN_PATH` for the modules that a file imports (`SearchPath.findRootWithExt`): each comes from the first
//! directory that has its top-level name, as do the modules that it imports, and the search ends there also when that
//! directory lacks the module. The language server has the modules of one project at a time, so the search tells the project
//! in which Lake has every module in the directory where Lean finds it.
#![forbid(unsafe_code)]
use super::plan::{self, WorkspaceLayout};
use rustc_hash::{FxHashMap, FxHashSet};
use std::path::{Path, PathBuf};

/// A Lake workspace that the search has opened.
pub(crate) struct Project {
    pub dir: PathBuf,
    layout: WorkspaceLayout,
    /// The `leanLibDir` of each of its packages.
    lib_dirs: Vec<PathBuf>,
}

impl Project {
    pub(crate) fn new(dir: PathBuf, layout: WorkspaceLayout) -> Self {
        let lib_dirs = layout.packages.iter().map(|p| real_path(Path::new(&p.lean_lib_dir))).collect();
        Self { dir, layout, lib_dirs }
    }

    fn covers(&self, dir: &Path) -> bool { self.lib_dirs.iter().any(|d| d == dir) }

    /// The directory from which Lake takes `module` in this workspace.
    fn dir_of(&self, module: &str) -> Option<&Path> {
        self.layout.module_places(module).next().map(|(package, _)| self.lib_dirs[package].as_path())
    }

    /// The source of `module` for the directory `dir`, when a package of the workspace builds it there.
    fn source_in(&self, dir: &Path, module: &str) -> Option<PathBuf> {
        self.layout.module_places(module).find(|(package, _)| self.lib_dirs[*package] == dir).map(|(_, source)| source).filter(|s| s.is_file())
    }
}

/// What leap says of a project that it finds by `LEAN_PATH` and that is no longer what was built. Lean reads the build.
pub(crate) fn changed_since_built(project: &Path) -> String {
    format!("{}, a Lake project on `LEAN_PATH`, has changed since it was built, or its build isn't complete. leap's language \
        server can't use such a build: run `lake build` there", project.display())
}

/// The names that `modules` are below.
pub(super) fn roots<'a>(modules: impl Iterator<Item = &'a str>) -> FxHashSet<&'a str> {
    modules.map(|module| crate::name::module_parts(module).next().unwrap_or(module)).collect()
}

/// Whether one of the directories `dirs` has files below a name of the toolchain's, which Lean's search then takes there.
fn first_with<'a>(dirs: impl IntoIterator<Item = &'a PathBuf>, root: &str) -> Option<usize> {
    dirs.into_iter().position(|dir| dir.join(root).is_dir() || dir.join(format!("{root}.olean")).exists())
}

/// The directories of the entries `entries` of `LEAN_PATH`.
pub(crate) fn directories(entries: &[String]) -> Vec<PathBuf> {
    entries.iter().map(|e| real_path(Path::new(if e.is_empty() { "." } else { e }))).collect()
}

/// The directory of `dirs` from which the search takes the toolchain's name `root` in place of the toolchain's own,
/// one of `libs`. `lake env` has that one in `LEAN_PATH` too, and the directories after it have no say in the name.
fn shadow(dirs: &[PathBuf], libs: &[PathBuf], root: &str) -> Option<usize> {
    first_with(dirs, root).filter(|&at| !libs.contains(&dirs[at]))
}

/// Whether the search finds one of the names of Lean's own modules `toolchain` in one of `dirs` before the toolchain's directory, one
/// of `libs`.
pub(crate) fn shadows_toolchain(dirs: &[PathBuf], libs: &[PathBuf], toolchain: &FxHashSet<String>) -> bool {
    roots(toolchain.iter().map(String::as_str)).iter().any(|root| shadow(dirs, libs, root).is_some())
}

pub(crate) struct Search<'a> {
    /// The modules that every file can import, and what each imports.
    toolchain: &'a FxHashSet<String>,
    toolchain_imports: &'a dyn Fn() -> FxHashMap<String, Vec<String>>,
    /// The search path as Lean tells it: the entries of `LEAN_PATH`, then the toolchain's directory.
    shown: &'a [String],
    /// The directories of the entries of `LEAN_PATH`.
    dirs: Vec<PathBuf>,
    /// The toolchain's directory, in each of its installations.
    libs: Vec<PathBuf>,
    open: &'a mut dyn FnMut(&Path) -> Result<WorkspaceLayout, String>,
    pub projects: Vec<Project>,
    /// The project of each directory that the search has reached.
    covering: FxHashMap<usize, Option<usize>>,
    /// The directory of each top-level name.
    roots: FxHashMap<String, Option<usize>>,
    /// The modules that leap has built for each project ([`Search::built_by_leap`]).
    built: FxHashMap<PathBuf, std::rc::Rc<FxHashSet<String>>>,
}

impl<'a> Search<'a> {
    /// A search of `dirs`, the first entries of `shown`, after the modules of the project `own`.
    pub(crate) fn new(
        toolchain: &'a FxHashSet<String>, toolchain_imports: &'a dyn Fn() -> FxHashMap<String, Vec<String>>, shown: &'a [String], dirs: Vec<PathBuf>, libs: Vec<PathBuf>, own: Option<Project>,
        open: &'a mut dyn FnMut(&Path) -> Result<WorkspaceLayout, String>,
    ) -> Self {
        Self { toolchain, toolchain_imports, shown, dirs, libs, open, projects: own.into_iter().collect(), covering: Default::default(), roots: Default::default(), built: Default::default() }
    }

    /// The index in `projects` of the one that has `imports`, and all that they import, where Lean finds them; none when
    /// they are all Lean's own. `own` tells whether the first one is the server's own, whose modules come before
    /// `LEAN_PATH`.
    pub(crate) fn project_of(&mut self, imports: &[String], own: bool) -> Result<Option<usize>, String> {
        let mut found: Vec<(String, PathBuf)> = Vec::new();
        let mut seen: FxHashSet<String> = Default::default();
        // Lean reads each import with all that it imports before the next one.
        let mut todo: Vec<String> = imports.iter().rev().cloned().collect();
        let mut changed = None;
        // Lean's own modules import only each other, and need no look where the search finds them all with the toolchain.
        let toolchain_imports = shadows_toolchain(&self.dirs, &self.libs, self.toolchain).then(self.toolchain_imports);
        while let Some(module) = todo.pop() {
            if !seen.insert(module.clone()) { continue; }
            if self.toolchain.contains(&module) {
                if let Some(with) = &toolchain_imports {
                    self.check_toolchain_module(&module)?;
                    todo.extend(with.get(&module).into_iter().flatten().rev().cloned());
                }
                continue;
            }
            // Lake gives the modules of its workspace with all that they import.
            if own && let Some(dir) = self.projects[0].dir_of(&module) {
                found.push((module, dir.to_owned()));
                continue;
            }
            // `LEAN_PATH` has a say in a module that leap brings along when one of its directories has the name.
            if own && self.projects[0].layout.lacks_brought(&module) && self.root_of(&module)?.is_none() { continue; }
            let (dir, project, source) = match self.place(&module) {
                Ok(place) => place,
                // The source can import what the build doesn't.
                Err(missing) => return Err(changed.filter(|_| !imports.contains(&module)).unwrap_or(missing)),
            };
            if let Some(source) = source {
                if changed.is_none() && self.seems_changed(dir, project, &module, &source) {
                    changed = Some(changed_since_built(&self.projects[project].dir));
                }
                todo.extend(plan::import_names(&std::fs::read_to_string(source).unwrap_or_default()).into_iter().rev());
            }
            found.push((module, self.dirs[dir].clone()));
        }
        if found.is_empty() { return Ok(None); }
        if let Some(i) = self.projects.iter().position(|p| found.iter().all(|(module, dir)| p.dir_of(module) == Some(dir))) {
            return Ok(Some(i));
        }
        let mut places: Vec<(String, PathBuf)> = Vec::new();
        for (module, dir) in found {
            if !places.iter().any(|(_, known)| *known == dir) { places.push((module, dir)); }
        }
        let places: Vec<String> = places.iter().map(|(module, dir)| format!("`{module}` from {}", dir.display())).collect();
        Err(format!("the imports of this file come from several Lake projects, and leap's language server takes them from one:\n  {}", places.join("\n  ")))
    }

    /// Lean's own `module` comes from the toolchain, unless another directory of `LEAN_PATH` has its top-level name before.
    fn check_toolchain_module(&self, module: &str) -> Result<(), String> {
        let root = crate::name::module_parts(module).next().unwrap_or(module);
        if let Some(at) = shadow(&self.dirs, &self.libs, root) {
            if !plan::mod_to_file_path(&self.dirs[at], module, "olean").is_file() {
                return Err(super::lsp_env::format_import_not_found(module, self.shown, &[]));
            }
            return Err(format!("{} has a `{module}` before Lean's own, and leap's language server has only Lean's own", self.dirs[at].display()));
        }
        Ok(())
    }

    /// Whether the source of `module` looks like another one than it was built of, which chooses between two errors: by Lake's
    /// record of its build, or by the times for one of leap's.
    fn seems_changed(&self, dir: usize, project: usize, module: &str, source: &Path) -> bool {
        let olean = plan::mod_to_file_path(&self.dirs[dir], module, "olean");
        if olean.is_file() { return !plan::source_traced(module, source, &olean); }
        let time = |file: &Path| std::fs::metadata(file).and_then(|m| m.modified()).ok();
        time(source) > time(&crate::cli::workspace_set(&self.projects[project].dir.join(".lake/leap")).join("modules.txt"))
    }

    /// The index of the first directory that has the top-level name of `module`.
    fn root_of(&mut self, module: &str) -> Result<Option<usize>, String> {
        let root = crate::name::module_parts(module).next().unwrap_or(module).to_owned();
        if let Some(&at) = self.roots.get(&root) { return Ok(at); }
        let mut at = None;
        for i in 0..self.dirs.len() {
            if self.has_root(i, &root)? { at = Some(i); break; }
        }
        self.roots.insert(root, at);
        Ok(at)
    }

    /// The index of the directory of `module`, its project, and its source; Lean's error when it isn't there.
    fn place(&mut self, module: &str) -> Result<(usize, usize, Option<PathBuf>), String> {
        let at = self.root_of(module)?;
        let not_found = |built: &[String]| super::lsp_env::format_import_not_found(module, self.shown, built);
        let Some(at) = at else { return Err(not_found(&[])) };
        let missing = not_found(std::slice::from_ref(&self.shown[at]));
        let file = plan::mod_to_file_path(&self.dirs[at], module, "olean").is_file();
        let Some(project) = self.covering(at)? else {
            if !file { return Err(missing); }
            return Err(format!("`{module}` is in {}, which belongs to no Lake project; leap's language server takes modules from projects", self.dirs[at].display()));
        };
        let dir = self.projects[project].dir.clone();
        if !file && !(self.projects[project].dir_of(module) == Some(&self.dirs[at]) && self.built_by_leap(&dir).contains(module)) { return Err(missing); }
        let source = self.projects[project].source_in(&self.dirs[at], module);
        Ok((at, project, source))
    }

    /// Whether the directory `at` has a module below the top-level name `root`: a file of stock's build, or a module that
    /// leap built for it, which has no file there.
    fn has_root(&mut self, at: usize, root: &str) -> Result<bool, String> {
        let dir = &self.dirs[at];
        if dir.join(root).is_dir() || dir.join(format!("{root}.olean")).exists() { return Ok(true); }
        let below = |module: &&String| crate::name::module_parts(module).next() == Some(root);
        let candidates = self.candidates(dir);
        if !candidates.iter().any(|project| self.built_by_leap(project).iter().any(|module| below(&module))) { return Ok(false); }
        let Some(project) = self.covering(at)? else { return Ok(false) };
        let project_dir = self.projects[project].dir.clone();
        let built = self.built_by_leap(&project_dir);
        Ok(built.iter().filter(below).any(|module| self.projects[project].dir_of(module) == Some(&self.dirs[at])))
    }

    /// The modules that leap has built for the project `project`, its packages' among them.
    fn built_by_leap(&mut self, project: &Path) -> std::rc::Rc<FxHashSet<String>> {
        self.built.entry(project.to_owned()).or_insert_with(|| {
            let set = std::fs::read_to_string(crate::cli::workspace_set(&project.join(".lake/leap")).join("modules.txt")).unwrap_or_default();
            std::rc::Rc::new(set.lines().filter_map(|line| line.rsplit_once(' ')).map(|(module, _)| module.to_owned()).collect())
        }).clone()
    }

    /// The projects that can have the package of the directory `dir`: those that require it, then its own.
    fn candidates(&self, dir: &Path) -> Vec<PathBuf> {
        let Some(package) = lake_project(dir) else { return Vec::new() };
        let around = package.ancestors().skip(1).filter(|dir| crate::cli::has_lakefile(dir)).map(Path::to_owned);
        let mut candidates: Vec<PathBuf> = Vec::new();
        for project in self.dirs.iter().filter_map(|dir| lake_project(dir)).chain(around).filter(|other| requires(other, &package)).chain([package.clone()]) {
            if !candidates.contains(&project) { candidates.push(project); }
        }
        candidates
    }

    /// The project whose package builds into the directory `at`.
    fn covering(&mut self, at: usize) -> Result<Option<usize>, String> {
        if let Some(&known) = self.covering.get(&at) { return Ok(known); }
        let dir = self.dirs[at].clone();
        let mut project = self.projects.iter().position(|p| p.covers(&dir));
        if project.is_none() {
            for candidate in self.candidates(&dir) {
                if self.projects.iter().any(|p| p.dir == candidate) { continue; }
                let plan = (self.open)(&candidate).map_err(|e| format!("{}: {e}", candidate.display()))?;
                self.projects.push(Project::new(candidate, plan));
                if self.projects.last().is_some_and(|p| p.covers(&dir)) { project = Some(self.projects.len() - 1); break; }
            }
        }
        self.covering.insert(at, project);
        Ok(project)
    }
}

/// The Lake project that the directory `dir` is in.
fn lake_project(dir: &Path) -> Option<PathBuf> {
    dir.ancestors().find(|dir| crate::cli::has_lakefile(dir)).map(Path::to_owned)
}

/// Whether the manifest of the project `project` has the package in the directory `package`.
fn requires(project: &Path, package: &Path) -> bool {
    let manifest = std::fs::read_to_string(project.join("lake-manifest.json")).ok().and_then(|text| serde_json::from_str::<serde_json::Value>(&text).ok());
    let Some(manifest) = manifest else { return false };
    let packages_dir = manifest["packagesDir"].as_str().unwrap_or(".lake/packages");
    manifest["packages"].as_array().is_some_and(|packages| packages.iter().any(|p| {
        let dir = match (p["type"].as_str(), p["dir"].as_str(), p["name"].as_str()) {
            (Some("path"), Some(dir), _) => project.join(dir),
            (_, _, Some(name)) => project.join(packages_dir).join(name).join(p["subDir"].as_str().unwrap_or("")),
            _ => return false,
        };
        real_path(&dir) == package
    }))
}

/// `path` without symbolic links and `..`, also when only its first directories exist.
pub(crate) fn real_path(path: &Path) -> PathBuf {
    let path = std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf());
    let mut rest = Vec::new();
    for dir in path.ancestors() {
        if let Ok(real) = std::fs::canonicalize(dir) {
            return rest.iter().rev().fold(real, |path, name| path.join(name));
        }
        let Some(name) = dir.file_name() else { break };
        rest.push(name.to_owned());
    }
    path
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_directory_shadows_leans_modules_only_before_the_toolchains() {
        let root = crate::cli::TempDir::new("leap-shadow");
        let at = std::fs::canonicalize(root.path()).unwrap();
        for dir in ["lib/lean/Init", "lib/lean/Lean", "own/Lib", "copy/Lean"] { std::fs::create_dir_all(at.join(dir)).unwrap(); }
        std::os::unix::fs::symlink(at.join("lib"), at.join("link")).unwrap();
        let shadows = |entries: &[&str]| {
            let entries: Vec<String> = entries.iter().map(|e| at.join(e).display().to_string()).collect();
            shadows_toolchain(&directories(&entries), &[at.join("lib/lean")], &["Init.Core", "Lean"].map(String::from).into_iter().collect())
        };
        for entries in [&["own"][..], &["own", "lib/lean"], &["own", "link/lean"], &["lib/lean", "copy"]] { assert!(!shadows(entries), "{entries:?}"); }
        for entries in [&["copy"][..], &["own", "copy", "lib/lean"]] { assert!(shadows(entries), "{entries:?}"); }
    }

    /// What leap brings along comes after what `LEAN_PATH` has, and does not hide what is wrong there.
    #[test]
    fn a_module_that_leap_brings_along_is_taken_when_no_directory_has_its_name() {
        let root = crate::cli::TempDir::new("leap-brought");
        let at = std::fs::canonicalize(root.path()).unwrap();
        for dir in ["empty", "file", "folder/VLean"] { std::fs::create_dir_all(at.join(dir)).unwrap(); }
        std::fs::write(at.join("file/VLean.olean"), "no olean").unwrap();
        let project = |imports: &[&str], entry: &str| {
            let entries = [at.join(entry).display().to_string()];
            let mut open = |dir: &Path| Err(format!("{}: opened", dir.display()));
            let (toolchain, of_toolchain) = (FxHashSet::default(), || FxHashMap::default());
            let own = Project::new(at.join("own"), WorkspaceLayout::default());
            let mut search = Search::new(&toolchain, &of_toolchain, &entries, directories(&entries), Vec::new(), Some(own), &mut open);
            search.project_of(&imports.iter().map(|m| m.to_string()).collect::<Vec<_>>(), true)
        };
        assert_eq!(project(&["VLean", "VLean.Core"], "empty"), Ok(None));
        assert!(project(&["VLean"], "file").unwrap_err().contains("belongs to no Lake project"));
        assert!(project(&["VLean"], "folder").is_err());
        assert!(project(&["Other"], "empty").is_err());
    }

    #[test]
    fn a_real_path_can_end_in_directories_that_are_not_there() {
        let root = crate::cli::TempDir::new("leap-real-path");
        let at = std::fs::canonicalize(root.path()).unwrap();
        for dir in ["a", "b"] { std::fs::create_dir(at.join(dir)).unwrap(); }
        std::os::unix::fs::symlink(at.join("a"), at.join("link")).unwrap();
        assert_eq!(real_path(&at.join("b/../a/lib/lean")), at.join("a/lib/lean"));
        assert_eq!(real_path(&at.join("link/./lib")), at.join("a/lib"));
        assert_eq!(real_path(&at.join("a")), at.join("a"));
    }

    #[test]
    fn a_manifest_tells_the_packages_of_a_project() {
        let root = crate::cli::TempDir::new("leap-manifest");
        let at = std::fs::canonicalize(root.path()).unwrap();
        for dir in ["app/deps/git/sub", "beside", "app/nested"] { std::fs::create_dir_all(at.join(dir)).unwrap(); }
        let app = at.join("app");
        assert!(!requires(&app, &at.join("beside")));
        std::fs::write(app.join("lake-manifest.json"), r#"{"packagesDir": "deps", "packages": [
            {"type": "path", "name": "beside", "dir": "../beside"}, {"type": "git", "name": "git", "subDir": "sub", "url": "u", "rev": "r"},
            {"type": "git", "name": "plain", "subDir": null, "url": "u", "rev": "r"}]}"#).unwrap();
        for (package, required) in [("beside", true), ("app/deps/git/sub", true), ("app/deps/plain", true), ("app/deps/git", false), ("app/nested", false)] {
            assert_eq!(requires(&app, &at.join(package)), required, "{package}");
        }
    }
}
