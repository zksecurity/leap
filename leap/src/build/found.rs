//! Which builds of a workspace's set `lean` finds under `lake env`.
//!
//! Stock has a module's build in the directory of its package, where it goes with that directory and the next build takes its place.
//! leap has the last one that it made of each module name in the workspace's set, wherever the package was. The set's builds are for
//! `lean` what they would be had leap written them where stock does. One of a module counts when
//!
//! - the package directory it was made in is that of a package of the workspace, at the same place ([`Package`]);
//! - stock has not built the module there since: its files are as they were before leap's build ([`files_of`]);
//! - `lean` looks for the module there: no directory before it on the search path has anything of the module's root;
//! - all this holds for each module that it imports, outside the toolchain ([`super::deps::DependencySet::closure_over`]).
//!
//! `lean` goes on to stock's build else. What a build was made in is recorded beside the set that has it ([`Places`]), and
//! [`FoundBuilds`] alone decides by it.
#![forbid(unsafe_code)]

use super::plan::{Module, WorkspaceLayout, WorkspacePkg};
use crate::artifact::Hash;
use rustc_hash::FxHashMap;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

/// The record's file in a set.
const PLACES: &str = "places.bin";

/// The file by which leap knows a package's directory again, relative to it. It is not in Lake's build directory, whose presence
/// keeps Lake from fetching a release's build.
const PACKAGE_ID: &str = ".lake/leap/package-id";

/// The endings of a module's files in stock's build that `lean` reads (`readModuleDataPartsOfMod`, `readIRPartsOfMod`).
const PARTS: [&str; 5] = ["olean", "olean.server", "olean.private", "ir.sig", "ir"];

/// A digest of which of a module's files are there, and which files they are: zero when there are none.
type Files = [u8; 16];

/// A package's directory that a build was made in: by the ID that it holds, and its `leanLibDir`, relative to the workspace when it is
/// in there, as the workspace may move.
#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, PartialEq, Eq)]
struct Package {
    id: String,
    lib: PathBuf,
}

/// Where a module was built.
#[derive(serde::Serialize, serde::Deserialize, Clone, Copy, PartialEq, Eq, Debug)]
struct Row {
    /// The index of its package.
    package: u32,
    /// Stock's files of it there before.
    files: Files,
    /// Its source then.
    source: Files,
}

/// Where the modules of a set were built.
#[derive(serde::Serialize, serde::Deserialize, Default, PartialEq, Eq, Debug)]
struct Places {
    /// The hash of the `modules.txt` that has these modules.
    manifest: Hash,
    packages: Vec<Package>,
    /// Of each module of the set, in its order.
    rows: Vec<Option<Row>>,
}

impl Places {
    /// The record of the set `dir`, which has the manifest `manifest`: none when there is none or it is of another manifest, as where
    /// a command was killed between writing the two.
    fn load(dir: &Path, manifest: &str) -> Option<Places> {
        let places: Places = bincode::deserialize(&std::fs::read(dir.join(PLACES)).ok()?).ok()?;
        (places.manifest == *blake3::hash(manifest.as_bytes()).as_bytes()).then_some(places)
    }
}

/// The names and artifacts of the manifest `manifest` (`modules.txt`).
fn modules_of(manifest: &str) -> impl Iterator<Item = (&str, &str)> {
    manifest.lines().filter_map(|line| line.rsplit_once(' '))
}

fn relative<'a>(workspace: &Path, dir: &'a str) -> &'a Path {
    let dir = Path::new(dir);
    dir.strip_prefix(workspace).unwrap_or(dir)
}

/// The ID in the package directory `dir`: none when there is none.
fn package_id(dir: &Path) -> Option<String> {
    std::fs::read_to_string(dir.join(PACKAGE_ID)).ok().filter(|id| id.len() == 32)
}

/// [`package_id`], which the first build makes: none when the directory cannot be written.
fn make_package_id(dir: &Path) -> Option<String> {
    if let Some(id) = package_id(dir) { return Some(id); }
    let mut bytes = [0u8; 16];
    std::io::Read::read_exact(&mut std::fs::File::open("/dev/urandom").ok()?, &mut bytes).ok()?;
    let id: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
    let file = dir.join(PACKAGE_ID);
    std::fs::create_dir_all(file.parent()?).ok()?;
    let staged = super::deps::sibling_temp(&file, "tmp");
    std::fs::write(&staged, &id).ok()?;
    // Another build may have made it meanwhile.
    let _ = std::fs::hard_link(&staged, &file);
    let _ = std::fs::remove_file(&staged);
    package_id(dir)
}

/// Which files those at `paths` are: none when one cannot be looked at, or has changed after `before`.
fn identity(paths: impl IntoIterator<Item = impl AsRef<Path>>, before: Option<SystemTime>) -> Option<Files> {
    use std::os::unix::fs::MetadataExt;
    let (mut hash, mut any) = (blake3::Hasher::new(), false);
    for (k, path) in paths.into_iter().enumerate() {
        match std::fs::metadata(path) {
            Ok(m) => {
                let changed = SystemTime::UNIX_EPOCH + Duration::new(u64::try_from(m.ctime()).ok()?, u32::try_from(m.ctime_nsec()).ok()?);
                if before.is_some_and(|before| changed >= before) { return None; }
                any = true;
                hash.update(&[k as u8]);
                for n in [m.dev() as i64, m.ino() as i64, m.ctime(), m.ctime_nsec(), m.mtime(), m.mtime_nsec(), m.size() as i64] { hash.update(&n.to_le_bytes()); }
            }
            Err(e) if matches!(e.kind(), std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory) => {}
            Err(_) => return None,
        }
    }
    Some(if any { hash.finalize().as_bytes()[..16].try_into().expect("16 bytes") } else { Files::default() })
}

/// Stock's files of `module` in the directory `lib` ([`identity`]).
fn files_of(lib: &Path, module: &str, before: Option<SystemTime>) -> Option<Files> {
    let olean = lib.join(crate::name::module_file(module, "olean")).into_os_string().into_string().ok()?;
    let stem = olean.strip_suffix("olean")?;
    identity(PARTS.iter().map(|part| format!("{stem}{part}")), before)
}

/// [`files_of`] each of `modules`, which are given with their directory.
fn files_of_all(modules: &[(&str, &Path)], before: Option<SystemTime>) -> Vec<Option<Files>> {
    // leap makes none of these directories, so a project that stock never built has nothing to look at.
    let mut there: FxHashMap<&Path, bool> = FxHashMap::default();
    for (_, lib) in modules { there.entry(lib).or_insert_with(|| !matches!(std::fs::metadata(lib), Err(e) if e.kind() == std::io::ErrorKind::NotFound)); }
    if !there.values().any(|there| *there) { return vec![Some(Files::default()); modules.len()]; }
    super::par::map(modules, |(module, lib)| if there[lib] { files_of(lib, module, before) } else { Some(Files::default()) })
}

/// Where a build makes the modules of its plan, looked at while it runs.
pub(crate) struct Making {
    packages: Vec<Package>,
    rows: FxHashMap<String, Row>,
}

impl Making {
    /// [`Making::new`] beside what the command does.
    pub fn start(dir: &Path, workspace: &WorkspaceLayout, modules: &[Module], begun: SystemTime) -> std::thread::JoinHandle<Making> {
        let (dir, workspace) = (dir.to_path_buf(), workspace.clone());
        let modules: Vec<(String, PathBuf)> = modules.iter().map(|m| (m.name.clone(), m.file.clone())).collect();
        std::thread::spawn(move || Making::new(&dir, &workspace, &modules, begun))
    }

    /// The places of the plan's modules `modules`, each with its source, in the workspace `dir` with the packages `workspace`. A module of
    /// which a file has changed since `begun`, when the command began to read the sources, gets none: the build may have read another
    /// source, and stock may have built it. So it does not matter when they are looked at.
    fn new(dir: &Path, workspace: &WorkspaceLayout, modules: &[(String, PathBuf)], begun: SystemTime) -> Making {
        // Of each package of the workspace, its index in `packages`.
        let (mut packages, mut libs, mut index) = (Vec::new(), Vec::new(), Vec::new());
        for p in &workspace.packages {
            let id = make_package_id(&dir.join(&p.dir));
            index.push(id.is_some().then_some(packages.len() as u32));
            let Some(id) = id else { continue };
            packages.push(Package { id, lib: relative(dir, &p.lean_lib_dir).to_path_buf() });
            libs.push(dir.join(&p.lean_lib_dir));
        }
        let owners = workspace.owners(modules.iter().map(|(m, file)| (m.as_str(), Some(file.as_path()))));
        let owned: Vec<(&(String, PathBuf), u32)> = modules.iter().zip(owners).filter_map(|(m, k)| Some((m, index[k?]?))).collect();
        let files = files_of_all(&owned.iter().map(|((m, _), k)| (m.as_str(), libs[*k as usize].as_path())).collect::<Vec<_>>(), Some(begun));
        let sources = super::par::map(&owned, |((_, file), _)| identity([file], Some(begun)));
        let rows = owned.into_iter().zip(files.into_iter().zip(sources))
            .filter_map(|(((m, _), package), (files, source))| Some((m.clone(), Row { package, files: files?, source: source? }))).collect();
        Making { packages, rows }
    }
}

/// The record of a set before an update: its modules' artifacts and places.
pub(crate) struct Earlier {
    packages: Vec<Package>,
    rows: FxHashMap<String, (String, Row)>,
}

impl Earlier {
    pub fn read(set: &Path) -> Earlier {
        let manifest = std::fs::read_to_string(set.join("modules.txt")).unwrap_or_default();
        let Places { packages, rows, .. } = Places::load(set, &manifest).unwrap_or_default();
        let rows = modules_of(&manifest).zip(rows).filter_map(|((m, hash), row)| Some((m.to_owned(), (hash.to_owned(), row?)))).collect();
        Earlier { packages, rows }
    }
}

/// Record where the modules of the set `set` were built, which a build has updated: those that `is_made` says it made or found up to
/// date, where `making` has them; the others as `earlier` has them, if their artifacts are the same.
pub(crate) fn record(set: &Path, making: &Making, is_made: impl Fn(&str) -> bool, earlier: &Earlier) -> Result<(), String> {
    let manifest = std::fs::read_to_string(set.join("modules.txt")).map_err(|e| format!("{}: {e}", set.join("modules.txt").display()))?;
    let mut packages: Vec<Package> = Vec::new();
    let mut place = |row: Row, of: &[Package]| {
        let package = &of[row.package as usize];
        let k = packages.iter().position(|p| p == package).unwrap_or_else(|| { packages.push(package.clone()); packages.len() - 1 });
        Row { package: k as u32, ..row }
    };
    let rows = modules_of(&manifest).map(|(m, hash)| {
        if is_made(m) { return making.rows.get(m).map(|row| place(*row, &making.packages)); }
        earlier.rows.get(m).filter(|(had, _)| had == hash).map(|(_, row)| place(*row, &earlier.packages))
    }).collect();
    let places = Places { manifest: *blake3::hash(manifest.as_bytes()).as_bytes(), packages, rows };
    let (file, bytes) = (set.join(PLACES), bincode::serialize(&places).expect("a set's places"));
    if std::fs::read(&file).is_ok_and(|had| had == bytes) { return Ok(()); }
    crate::cli::write_atomic(&file, &bytes).map_err(|e| format!("{}: {e}", file.display()))
}

/// The builds of a workspace's set as `lean` finds them, on the search path of a plan.
pub(crate) struct FoundBuilds {
    /// The directory of the search path that has the build, of each module whose build counts by itself, and the source it was made of.
    builds: FxHashMap<String, (String, Files)>,
    /// Those directories, of each module root.
    roots: FxHashMap<String, Vec<String>>,
    search_path: Vec<String>,
}

impl FoundBuilds {
    /// Of the set `set` with the manifest `manifest`, for the workspace `dir` with the packages `workspace` and Lean's search path
    /// `search_path`.
    pub fn read(set: &Path, manifest: &str, dir: &Path, workspace: &WorkspaceLayout, search_path: Vec<String>) -> FoundBuilds {
        let places = Places::load(set, manifest).unwrap_or_default();
        let now: Vec<Option<&WorkspacePkg>> = places.packages.iter().map(|package| {
            workspace.packages.iter().find(|p| relative(dir, &p.lean_lib_dir) == package.lib && package_id(&dir.join(&p.dir)).as_ref() == Some(&package.id))
        }).collect();
        let libs: Vec<PathBuf> = now.iter().map(|p| p.map_or_else(PathBuf::new, |p| dir.join(&p.lean_lib_dir))).collect();
        let rows: Vec<(&str, Row)> = modules_of(manifest).zip(&places.rows).filter_map(|((m, _), row)| Some((m, (*row)?)))
            .filter(|(_, row)| now[row.package as usize].is_some()).collect();
        let files = files_of_all(&rows.iter().map(|(m, row)| (*m, libs[row.package as usize].as_path())).collect::<Vec<_>>(), None);
        let (mut builds, mut roots): (FxHashMap<String, (String, Files)>, FxHashMap<String, Vec<String>>) = Default::default();
        for ((module, row), files) in rows.into_iter().zip(files) {
            if files != Some(row.files) { continue; }
            let lib = &now[row.package as usize].expect("a package of the workspace").lean_lib_dir;
            builds.insert(module.to_owned(), (lib.clone(), row.source));
            let of_root = roots.entry(root_of(module).to_owned()).or_default();
            if !of_root.contains(lib) { of_root.push(lib.clone()); }
        }
        // The one directory where `lean` looks for the modules of a root.
        let looks: FxHashMap<String, Option<String>> = roots.iter()
            .map(|(root, built)| (root.clone(), super::lsp_env::find_root(root, &search_path, built).map(str::to_owned))).collect();
        builds.retain(|module, (lib, _)| looks[root_of(module)].as_ref() == Some(lib));
        FoundBuilds { builds, roots, search_path }
    }

    /// Whether `lean` finds none of the set's builds.
    pub fn is_empty(&self) -> bool {
        self.builds.is_empty()
    }

    /// Whether `lean` finds the set's build of `module`, were those of its imports to count.
    pub fn has(&self, module: &str) -> bool {
        self.builds.contains_key(module)
    }

    /// Whether `source` is what the set's build of `module` was made of, as it was.
    pub fn is_of_source(&self, module: &str, source: &Path) -> bool {
        self.builds.get(module).is_some_and(|(_, of)| *of != Files::default() && identity([source], None).as_ref() == Some(of))
    }

    /// Where `lean` looks for stock's build of `module`, which the set has not: there may be none.
    pub fn stock(&self, module: &str) -> Option<PathBuf> {
        super::lsp_env::find_olean(module, &self.search_path, self.dirs_with_root_of(module))
    }

    /// The directories of the search path that have builds of the set of the root of `module`.
    pub fn dirs_with_root_of(&self, module: &str) -> &[String] {
        self.roots.get(root_of(module)).map_or(&[], Vec::as_slice)
    }
}

fn root_of(module: &str) -> &str {
    crate::name::module_parts(module).next().unwrap_or(module)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::build::plan::{GlobMeta, WorkspaceLib};

    /// A workspace with the packages and libraries given, over directories in `dir`, and a set that has `modules`.
    struct Fixture { dir: PathBuf }

    impl Fixture {
        fn new(name: &str) -> Fixture {
            let dir = std::env::temp_dir().join(format!("leap-found-{name}-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            for d in ["ws/set", "a", "b"] { std::fs::create_dir_all(dir.join(d)).unwrap(); }
            Fixture { dir }
        }

        fn lib(&self, package: &str) -> PathBuf { self.dir.join(package).join(".lake/build/lib/lean") }

        fn layout(&self, packages: &[(&str, &[&str])]) -> WorkspaceLayout {
            WorkspaceLayout {
                packages: packages.iter().map(|(p, _)| WorkspacePkg { key_name: p.to_string(), dir: self.dir.join(p),
                    lean_lib_dir: self.lib(p).display().to_string(), ir_dir: String::new() }).collect(),
                libraries: packages.iter().flat_map(|(p, roots)| roots.iter().map(move |root| WorkspaceLib { pkg_key_name: p.to_string(), src_dir: self.dir.join(p),
                    roots: vec![root.to_string()], globs: vec![GlobMeta { kind: "one".into(), name: root.to_string() }], should_precompile_imports: false })).collect(),
                exe_roots: Vec::new(),
            }
        }

        /// leap's build of `modules` with the packages `layout`: their artifacts are `version`.
        fn build(&self, layout: &WorkspaceLayout, modules: &[&str], version: u8) {
            let set = self.dir.join("ws/set");
            let earlier = Earlier::read(&set);
            let plan: Vec<_> = modules.iter().map(|m| module(m)).collect();
            let making = Making::new(&self.dir.join("ws"), layout, &plan, SystemTime::now() + Duration::from_secs(1));
            self.manifest(modules, version);
            record(&set, &making, |m| modules.contains(&m), &earlier).unwrap();
        }

        /// The set has artifacts `version` of `modules` in the place of those it had.
        fn manifest(&self, modules: &[&str], version: u8) {
            let file = self.dir.join("ws/set/modules.txt");
            let had = std::fs::read_to_string(&file).unwrap_or_default();
            let kept = had.lines().filter(|l| !modules.contains(&l.split(' ').next().unwrap()));
            let text: String = kept.map(|l| format!("{l}\n")).chain(modules.iter().map(|m| format!("{m} {version}\n"))).collect();
            std::fs::write(file, text).unwrap();
        }

        fn has(&self, layout: &WorkspaceLayout, module: &str) -> bool {
            let path: Vec<String> = layout.packages.iter().map(|p| p.lean_lib_dir.clone()).collect();
            let set = self.dir.join("ws/set");
            FoundBuilds::read(&set, &std::fs::read_to_string(set.join("modules.txt")).unwrap(), &self.dir.join("ws"), layout, path).has(module)
        }

        fn stock(&self, package: &str, file: &str, text: &str) {
            let file = self.lib(package).join(file);
            std::fs::create_dir_all(file.parent().unwrap()).unwrap();
            std::fs::write(file, text).unwrap();
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.dir); }
    }

    fn module(name: &str) -> (String, PathBuf) {
        (name.to_owned(), format!("{name}.lean").into())
    }

    #[test]
    fn a_build_counts_in_the_package_directory_it_was_made_in() {
        let f = Fixture::new("package");
        let (a, b) = (f.layout(&[("ws", &["Lib"]), ("a", &["Dep"])]), f.layout(&[("ws", &["Lib"]), ("b", &["Dep"])]));
        f.build(&a, &["Lib", "Dep"], 1);
        assert!(f.has(&a, "Lib") && f.has(&a, "Dep") && !f.has(&a, "Other"));
        assert!(f.has(&b, "Lib") && !f.has(&b, "Dep"), "another package has the module");
        assert!(!f.has(&f.layout(&[("ws", &["Lib"])]), "Dep"), "no package has it");
        assert!(f.has(&f.layout(&[("ws", &["Lib"]), ("a", &[])]), "Dep"), "the package is there, without the library");
        // What a later build has from before keeps its place, and counts again when the package is there again.
        f.build(&b, &["Lib"], 2);
        assert!(f.has(&a, "Dep") && !f.has(&b, "Dep"));
        f.build(&b, &["Dep"], 2);
        assert!(!f.has(&a, "Dep") && f.has(&b, "Dep"));
        // Another directory at the place of the package.
        std::fs::rename(f.dir.join("b"), f.dir.join("old")).unwrap();
        std::fs::create_dir(f.dir.join("b")).unwrap();
        assert!(!f.has(&b, "Dep"));
        f.build(&b, &["Lib"], 3);
        assert!(!f.has(&b, "Dep"), "a build of other modules does not make it one of the new directory");
        // The workspace moves with what is in it.
        std::fs::rename(f.dir.join("ws"), f.dir.join("moved")).unwrap();
        let mut moved = f.layout(&[("moved", &["Lib"])]);
        moved.packages[0].key_name = "ws".into();
        let path = vec![moved.packages[0].lean_lib_dir.clone()];
        let manifest = std::fs::read_to_string(f.dir.join("moved/set/modules.txt")).unwrap();
        assert!(FoundBuilds::read(&f.dir.join("moved/set"), &manifest, &f.dir.join("moved"), &moved, path).has("Lib"));
    }

    #[test]
    fn a_build_is_of_the_package_that_has_its_source() {
        let f = Fixture::new("source");
        let both = f.layout(&[("a", &["Dep"]), ("b", &["Dep"])]);
        for (package, there) in [("a", [true, false]), ("b", [false, true])] {
            let plan = [("Dep".to_owned(), f.dir.join(package).join("Dep.lean"))];
            f.manifest(&["Dep"], 1);
            let making = Making::new(&f.dir.join("ws"), &both, &plan, SystemTime::now() + Duration::from_secs(1));
            record(&f.dir.join("ws/set"), &making, |_| true, &Earlier::read(&f.dir.join("ws/set"))).unwrap();
            assert_eq!([("a", "Dep"), ("b", "Dep")].map(|(p, m)| f.has(&f.layout(&[(p, &[m])]), "Dep")), there, "of {package}");
        }
    }

    #[test]
    fn a_build_counts_until_stock_builds_the_module() {
        let f = Fixture::new("stock");
        let ws = f.layout(&[("ws", &["Lib"])]);
        f.build(&ws, &["Lib"], 1);
        for (k, part) in PARTS.iter().enumerate() {
            f.stock("ws", &format!("Lib.{part}"), "one");
            assert!(!f.has(&ws, "Lib"), "{part}");
            f.build(&ws, &["Lib"], k as u8);
            assert!(f.has(&ws, "Lib"), "leap has built it again after {part}");
        }
        // One of the same size and time in its place.
        let private = f.lib("ws").join("Lib.olean.private");
        let time = std::fs::metadata(&private).unwrap().modified().unwrap();
        std::fs::write(&private, "two").unwrap();
        std::fs::File::options().write(true).open(&private).unwrap().set_modified(time).unwrap();
        assert!(!f.has(&ws, "Lib"));
        f.build(&ws, &["Lib"], 1);
        std::fs::remove_file(&private).unwrap();
        assert!(!f.has(&ws, "Lib"));
        // Stock's build of it while leap builds: what leap read may be older.
        let making = Making::new(&f.dir.join("ws"), &ws, &[module("Lib")], SystemTime::now() - Duration::from_secs(60));
        record(&f.dir.join("ws/set"), &making, |_| true, &Earlier::read(&f.dir.join("ws/set"))).unwrap();
        assert!(!f.has(&ws, "Lib"));
    }

    #[test]
    fn a_build_counts_where_lean_looks_for_its_root() {
        let f = Fixture::new("root");
        let ws = f.layout(&[("a", &["Other"]), ("b", &["R.Sub"])]);
        f.build(&ws, &["R.Sub"], 1);
        assert!(f.has(&ws, "R.Sub"));
        std::fs::create_dir_all(f.lib("a").join("R")).unwrap();
        assert!(!f.has(&ws, "R.Sub"), "a directory before it has the root");
        std::fs::remove_dir(f.lib("a").join("R")).unwrap();
        f.stock("a", "R.olean", "");
        assert!(!f.has(&ws, "R.Sub"));
        std::fs::remove_file(f.lib("a").join("R.olean")).unwrap();
        assert!(f.has(&ws, "R.Sub"));
        // leap's own build of a module of the root there.
        let both = f.layout(&[("a", &["R.First"]), ("b", &["R.Sub"])]);
        f.build(&both, &["R.First"], 1);
        assert!(f.has(&both, "R.First") && !f.has(&both, "R.Sub"));
        assert!(f.has(&f.layout(&[("b", &["R.Sub"]), ("a", &["R.First"])]), "R.Sub"), "the other order");
    }

    #[test]
    fn a_set_updated_without_its_places_has_none() {
        let f = Fixture::new("killed");
        let ws = f.layout(&[("ws", &["Lib"]), ("a", &["Dep"])]);
        f.build(&ws, &["Lib", "Dep"], 1);
        f.manifest(&["Dep"], 2);
        assert!(!f.has(&ws, "Dep") && !f.has(&ws, "Lib"));
        f.build(&ws, &["Lib"], 2);
        assert!(f.has(&ws, "Lib") && !f.has(&ws, "Dep"), "what the next build did not make has no place");
    }
}
