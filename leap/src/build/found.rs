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
//! `lean` goes on to stock's build else. One that leap has built the module after is not what `lean` would find, though, when the set has
//! lost leap's, as it does once an import of the module, or another package's module of its name, is built ([`FoundBuilds::is_superseded`]).
//! That a module was built counts all the same ([`FoundBuilds::has_lost`]), and which artifact that was is recorded ([`FoundBuilds::lost`]).
//!
//! What a build was made in is recorded beside the set that has it ([`Places`]), and [`FoundBuilds`] alone decides by it.
#![forbid(unsafe_code)]

use super::plan::{WorkspaceLayout, WorkspacePkg};
use crate::artifact::Hash;
use crate::modules::{Broken, OLeanLevel, Presence};
use rustc_hash::FxHashMap;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

/// The record's files in a set: of its base, the dependencies, which most builds leave as they are, and of its other modules.
const BASE_PLACES: &str = "base-places.bin";
const PLACES: &str = "places.bin";
/// What the files hold, a part of what they are tied to: a leap that writes other ones doesn't read these, nor this one those.
const FORM: &[u8] = b"places, and the artifacts of the lost";

/// The file by which leap knows a package's directory again, relative to it. It is not in Lake's build directory, whose presence
/// keeps Lake from fetching a release's build.
const PACKAGE_ID: &str = ".lake/leap/package-id";

/// The endings of a module's files in stock's build that `lean` reads (`readModuleDataPartsOfMod`, `readIRPartsOfMod`).
const PARTS: [&str; 5] = ["olean", "olean.server", "olean.private", "ir.sig", "ir"];

/// A digest of which of a module's files are there, and which files they are: zero when there are none.
pub(crate) type Files = [u8; 16];

/// A package's directory that a build was made in: by the ID that it holds, and its `leanLibDir`, relative to the workspace when it is
/// in there, as the workspace may move.
#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, PartialEq, Eq)]
struct Package {
    id: String,
    lib: PathBuf,
}

impl Package {
    /// The package of the workspace `dir` with the packages `workspace` whose directory this is.
    fn find<'a>(&self, dir: &Path, workspace: &'a WorkspaceLayout) -> Option<&'a WorkspacePkg> {
        workspace.packages.iter().find(|p| relative(dir, &p.lean_lib_dir) == self.lib && package_id(&dir.join(&p.dir)).as_ref() == Some(&self.id))
    }
}

/// Where a module was built.
#[derive(serde::Serialize, serde::Deserialize, Clone, Copy, PartialEq, Eq, Debug)]
struct Row {
    /// The index of its package.
    package: u32,
    /// Stock's files of it there before.
    files: Files,
}

/// One of the record's files.
#[derive(serde::Serialize, serde::Deserialize, Default, PartialEq, Eq, Debug)]
struct Part {
    /// The hash of what it is about in the set's `modules.txt` ([`Manifest::keys`]).
    manifest: Hash,
    packages: Vec<Package>,
    /// Of each of its modules, in their order.
    rows: Vec<Option<Row>>,
    /// Modules that the set had once and has no more as the package's, or that a build found up to date and left out.
    lost: Vec<Lost>,
}

/// A build that a set had.
#[derive(serde::Serialize, serde::Deserialize, Clone, PartialEq, Eq, Debug)]
struct Lost {
    module: String,
    row: Row,
    artifact: Hash,
}

impl Part {
    /// The file `name` of the set `dir`: empty when there is none or it is of another manifest, as where a command was killed between
    /// writing the two.
    fn load(dir: &Path, name: &str, manifest: Hash) -> Part {
        let part: Option<Part> = std::fs::read(dir.join(name)).ok().and_then(|bytes| bincode::deserialize(&bytes).ok());
        part.filter(|part| part.manifest == manifest).unwrap_or_default()
    }

    /// With those of `packages` that its rows are of.
    fn new(manifest: Hash, packages: &[Package], mut rows: Vec<Option<Row>>, mut lost: Vec<Lost>) -> Part {
        let mut index = vec![None; packages.len()];
        let mut used = Vec::new();
        for row in rows.iter_mut().flatten().chain(lost.iter_mut().map(|lost| &mut lost.row)) {
            let k = row.package as usize;
            row.package = *index[k].get_or_insert_with(|| { used.push(packages[k].clone()); used.len() as u32 - 1 });
        }
        Part { manifest, packages: used, rows, lost }
    }

    fn write(&self, dir: &Path, name: &str) -> Result<(), String> {
        let file = dir.join(name);
        crate::cli::write_atomic(&file, &bincode::serialize(self).expect("a set's places")).map_err(|e| format!("{}: {e}", file.display()))
    }
}

/// Where the modules of a set were built.
#[derive(Default)]
struct Places {
    packages: Vec<Package>,
    /// Of the modules of the set's base, in its order, and of the others.
    base: Vec<Option<Row>>,
    own: Vec<Option<Row>>,
    lost: Vec<Lost>,
}

impl Places {
    /// The record of the set `dir`, which has the manifest `manifest`.
    fn load(dir: &Path, manifest: &Manifest) -> Places {
        let (base, own) = manifest.keys();
        let (base, mut own) = (Part::load(dir, BASE_PLACES, base), Part::load(dir, PLACES, own));
        let mut packages = base.packages;
        let index: Vec<u32> = own.packages.into_iter().map(|package| position(&mut packages, package)).collect();
        for row in own.rows.iter_mut().flatten().chain(own.lost.iter_mut().map(|lost| &mut lost.row)) { row.package = index[row.package as usize]; }
        // The other rows keep their places where the base's file is missing or of another manifest.
        let mut base = base.rows;
        base.resize(manifest.base, None);
        Places { packages, base, own: own.rows, lost: own.lost }
    }
}

/// The index of `package` in `packages`, which has it then.
fn position(packages: &mut Vec<Package>, package: Package) -> u32 {
    packages.iter().position(|had| *had == package).unwrap_or_else(|| { packages.push(package); packages.len() - 1 }) as u32
}

/// Where a build was made of a module that the set does not have: a root that waits for the kernel ([`super::Waits`]).
#[derive(serde::Serialize, serde::Deserialize, Clone)]
pub(crate) struct Place {
    package: Package,
    files: Files,
}

impl Place {
    /// That of `module`, which has the source `file` and which a build of the workspace `dir` with the packages `workspace` has made. As
    /// [`record`] of the set's modules, it has none when stock's files of it have changed since the command began (`begun`).
    pub fn of(dir: &Path, workspace: &WorkspaceLayout, module: &str, file: &Path, begun: SystemTime) -> Option<Place> {
        let p = &workspace.packages[workspace.owners([(module, Some(file))])[0]?];
        let package = Package { id: make_package_id(&dir.join(&p.dir))?, lib: relative(dir, &p.lean_lib_dir).to_path_buf() };
        Some(Place { package, files: files_of(&dir.join(&p.lean_lib_dir), module, Some(begun))? })
    }
}

/// A set's `modules.txt`, and which of its lines are those of its base.
#[derive(Default)]
struct Manifest {
    text: String,
    /// The lines of the toolchain's modules, those of the base, which they begin, and the length of these.
    toolchain: usize,
    base: usize,
    base_len: usize,
}

impl Manifest {
    fn of(set: &Path, text: String) -> Manifest {
        Manifest::with(super::deps::Layers::read(set), text)
    }

    fn with(layers: Option<super::deps::Layers>, text: String) -> Manifest {
        let (toolchain, base) = layers.map_or((0, 0), |layers| (layers.toolchain, layers.base));
        let base_len = base.checked_sub(1).map_or(0, |last| text.match_indices('\n').nth(last).map_or(text.len(), |(at, _)| at + 1));
        Manifest { text, toolchain, base, base_len }
    }

    /// The lines of its base, and the others.
    fn parts(&self) -> (&str, &str) { self.text.split_at(self.base_len) }

    /// What the record's files are tied to, besides their form: the base's to its lines, the other to all.
    fn keys(&self) -> (Hash, Hash) {
        let (base, own) = self.parts();
        let base = *blake3::Hasher::new().update(FORM).update(base.as_bytes()).finalize().as_bytes();
        (base, *blake3::Hasher::new().update(&base).update(own.as_bytes()).finalize().as_bytes())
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

/// The record of a set before an update, with its manifest.
pub(crate) struct Earlier {
    manifest: Manifest,
    places: Places,
}

impl Earlier {
    pub fn read(set: &Path) -> Earlier {
        let manifest = Manifest::of(set, std::fs::read_to_string(set.join("modules.txt")).unwrap_or_default());
        let places = Places::load(set, &manifest);
        Earlier { manifest, places }
    }
}

/// Modules of plans with their sources, in one piece of memory: a build lets go of its plan before it starts its lanes, and small
/// pieces left of it would keep most of its pages.
#[derive(Default)]
pub(crate) struct Sources(Vec<u8>);

impl Sources {
    pub fn add<'a>(&mut self, modules: impl Iterator<Item = (&'a str, &'a Path)> + Clone) {
        self.0.reserve_exact(modules.clone().map(|(module, file)| module.len() + file.as_os_str().len() + 2).sum());
        for (module, file) in modules {
            for text in [module.as_bytes(), file.as_os_str().as_encoded_bytes()] { self.0.extend_from_slice(text); self.0.push(0); }
        }
    }

    pub fn iter(&self) -> impl Iterator<Item = (&str, &Path)> {
        use std::os::unix::ffi::OsStrExt;
        let mut texts = self.0.split(|b| *b == 0);
        std::iter::from_fn(move || Some((std::str::from_utf8(texts.next()?).ok()?, Path::new(std::ffi::OsStr::from_bytes(texts.next()?)))))
    }
}

/// What a build has made, or found up to date.
pub(crate) struct Made<'a> {
    /// The workspace, with its packages.
    pub dir: &'a Path,
    pub workspace: &'a WorkspaceLayout,
    /// The modules of its plan.
    pub sources: &'a Sources,
    /// Those of the set that it made, beside the set's base.
    pub names: &'a rustc_hash::FxHashSet<String>,
    /// Those that it made or found up to date over an earlier build of an import, to which the later one is the same. The set has none of them.
    pub left_out: &'a FxHashMap<String, Hash>,
    /// When the command began to read the sources.
    pub begun: SystemTime,
}

/// Record where the modules of the set `set` were built, which the build `made` has updated.
///
/// Those that it made are looked at now, and one of which stock's files have changed since the command began gets no place: stock may
/// have built it of other sources. The others have their place as before (`earlier`) while they have the same artifact, and so do the
/// modules of the set's base, the dependencies, which a build that finds them up to date does not look at again.
pub(crate) fn record(set: &Path, earlier: &Earlier, made: &Made<'_>) -> Result<(), String> {
    let manifest = set.join("modules.txt");
    let manifest = Manifest::of(set, std::fs::read_to_string(&manifest).map_err(|e| format!("{}: {e}", manifest.display()))?);
    let (had, places) = (&earlier.manifest, &earlier.places);
    let mut packages = places.packages.clone();
    let is_there: Vec<bool> = packages.iter().map(|package| package.find(made.dir, made.workspace).is_some()).collect();
    let stands = |row: Option<Row>| row.is_some_and(|row| is_there[row.package as usize]);
    // Most builds leave the base as it is, with all its places: only the other modules are looked at then.
    let is_base_same = manifest.parts().0 == had.parts().0 && places.base.len() == manifest.base && places.base[manifest.toolchain..].iter().all(|row| stands(*row));
    let (first, now, before) = if is_base_same { (manifest.base, manifest.parts().1, had.parts().1) } else { (0, manifest.text.as_str(), had.text.as_str()) };
    let was = |k: usize| k.checked_sub(had.base).map_or_else(|| places.base.get(k), |k| places.own.get(k)).copied().flatten();
    // Most lines are where they were.
    let mut lines = before.lines();
    let elsewhere = std::cell::OnceCell::<FxHashMap<&str, usize>>::new();
    let mut rows: Vec<Option<Row>> = Vec::new();
    let mut new: FxHashMap<&str, usize> = FxHashMap::default();
    for (at, line) in now.lines().enumerate() {
        let k = first + at;
        let is_same = lines.next() == Some(line);
        if k < manifest.toolchain { rows.push(None); continue; }
        let row = if is_same { was(k) } else {
            elsewhere.get_or_init(|| before.lines().enumerate().map(|(at, line)| (line, first + at)).collect()).get(line).and_then(|k| was(*k))
        };
        let module = line.rsplit_once(' ').map_or(line, |(module, _)| module);
        let is_new = if k < manifest.base { !stands(row) } else { made.names.contains(module) };
        if is_new { new.insert(module, at); }
        rows.push(row.filter(|_| !is_new));
    }
    if !new.is_empty() {
        let modules: Vec<(&str, &Path, usize)> = made.sources.iter().filter_map(|(m, file)| Some((m, file, new.remove(m)?))).collect();
        let owners = made.workspace.owners(modules.iter().map(|(m, file, _)| (*m, Some(*file))));
        // Of each package of the workspace, its index in `packages`.
        let index: Vec<Option<u32>> = made.workspace.packages.iter().enumerate().map(|(k, p)| {
            if !owners.contains(&Some(k)) { return None; }
            Some(position(&mut packages, Package { id: make_package_id(&made.dir.join(&p.dir))?, lib: relative(made.dir, &p.lean_lib_dir).to_path_buf() }))
        }).collect();
        let libs: Vec<PathBuf> = made.workspace.packages.iter().map(|p| made.dir.join(&p.lean_lib_dir)).collect();
        let owned: Vec<(&str, usize, usize)> = modules.iter().zip(owners).filter_map(|((m, _, row), k)| Some((*m, *row, k?))).collect();
        let files = files_of_all(&owned.iter().map(|(m, _, k)| (*m, libs[*k].as_path())).collect::<Vec<_>>(), Some(made.begun));
        for ((_, row, k), files) in owned.into_iter().zip(files) {
            rows[row] = index[k].zip(files).map(|(package, files)| Row { package, files });
        }
    }
    // A build that the set has no more, or has of another package's module of the name. Most are where they were.
    let of = |row: &Option<Row>| row.map(|row| row.package);
    let mut after = modules_of(now).map(|(m, _)| m).zip(&rows);
    let mut lost: Vec<Lost> = modules_of(before).enumerate().filter_map(|(at, (module, artifact))| {
        let row = was(first + at);
        if after.next().is_some_and(|(m, now)| m == module && of(now) == of(&row)) { return None; }
        Some(Lost { module: module.to_owned(), row: row?, artifact: crate::artifact::of_hex(artifact).expect("an artifact hash") })
    }).collect();
    if !lost.is_empty() || !places.lost.is_empty() {
        let mut has: rustc_hash::FxHashSet<(&str, u32)> = modules_of(now).zip(&rows).filter_map(|((m, _), row)| Some((m, of(row)?))).collect();
        lost.retain(|lost| !has.contains(&(lost.module.as_str(), lost.row.package)));
        let first = lost.clone();
        has.extend(first.iter().map(|lost| (lost.module.as_str(), lost.row.package)));
        lost.extend(places.lost.iter().filter(|lost| !has.contains(&(lost.module.as_str(), lost.row.package))).cloned());
    }
    // One that is left out has a place as well, unless stock has files of it, which may be its last build.
    let in_set: rustc_hash::FxHashSet<&str> = if made.left_out.is_empty() { Default::default() } else { modules_of(&manifest.text).map(|(m, _)| m).collect() };
    let left_out: Vec<(&str, &Path)> = made.sources.iter().filter(|(m, _)| made.left_out.contains_key(*m) && !in_set.contains(m)).collect();
    if !left_out.is_empty() {
        let owners = made.workspace.owners(left_out.iter().map(|(m, file)| (*m, Some(*file))));
        let libs: Vec<PathBuf> = made.workspace.packages.iter().map(|p| made.dir.join(&p.lean_lib_dir)).collect();
        let owned: Vec<(&str, usize)> = left_out.iter().zip(owners).filter_map(|((m, _), k)| Some((*m, k?))).collect();
        let files = files_of_all(&owned.iter().map(|(m, k)| (*m, libs[*k].as_path())).collect::<Vec<_>>(), None);
        let mut index: FxHashMap<usize, Option<u32>> = FxHashMap::default();
        let had: FxHashMap<(&str, u32), usize> = lost.iter().enumerate().map(|(k, lost)| ((lost.module.as_str(), lost.row.package), k)).collect();
        let mut now: Vec<(Option<usize>, &str, u32)> = Vec::new();
        for ((module, k), files) in owned.into_iter().zip(files) {
            if files != Some(Files::default()) { continue; }
            let package = *index.entry(k).or_insert_with(|| {
                let p = &made.workspace.packages[k];
                Some(position(&mut packages, Package { id: make_package_id(&made.dir.join(&p.dir))?, lib: relative(made.dir, &p.lean_lib_dir).to_path_buf() }))
            });
            let Some(package) = package else { continue };
            now.push((had.get(&(module, package)).copied(), module, package));
        }
        for (k, module, package) in now {
            let one = Lost { module: module.to_owned(), row: Row { package, files: Files::default() }, artifact: made.left_out[module] };
            match k {
                Some(k) => lost[k] = one,
                None => lost.push(one),
            }
        }
    }
    let (base_key, key) = manifest.keys();
    let own = rows.split_off(if is_base_same { 0 } else { manifest.base });
    if !is_base_same { Part::new(base_key, &packages, rows, Vec::new()).write(set, BASE_PLACES)?; }
    if manifest.text == had.text && own == places.own && lost == places.lost { return Ok(()); }
    Part::new(key, &packages, own, lost).write(set, PLACES)
}

/// Whether what `dir` has of the module root `root` is Lean's own: the files in one of `libs`, the directories of the toolchain's installations, or `dir` is where another installation of
/// the same Lean has its modules.
fn has_root_of_lean(dir: &Path, root: &str, libs: &[PathBuf]) -> bool {
    let real = |path: PathBuf| path.canonicalize().ok();
    let olean = format!("{root}.olean");
    libs.iter().any(|lib| [root, &olean].iter().all(|file| real(dir.join(file)) == real(lib.join(file))))
        || real(dir.to_path_buf()).is_some_and(|dir| dir.ends_with("lib/lean") && dir.join("../../bin/lean").is_file()) && crate::cli::is_stock_build(&dir.join("Init.olean"))
}

/// Which files a set's builds and the record of their places are in: others after each change of one.
pub(crate) fn stamp(set: &Path) -> [Option<Files>; 3] {
    ["modules.txt", BASE_PLACES, PLACES].map(|name| identity([set.join(name)], None).filter(|files| *files != Files::default()))
}

/// leap's last build of a module ([`last_builds`]).
pub(crate) struct LastBuild {
    pub module: String,
    pub artifact: Hash,
    /// The `.ilean` file of stock's build, when stock has built the module since.
    pub later: Option<PathBuf>,
}

/// leap's last build of each module of the set `set` of the workspace `dir` but the toolchain's, and of those that the set has lost. This is
/// for a reader that has no plan: whether the workspace still has a build's package is not asked. Another process may be writing the set or
/// removing it: a file that is not there or not whole makes no build of what it is about.
pub(crate) fn last_builds(set: &Path, dir: &Path) -> Vec<LastBuild> {
    let Some(layers) = super::deps::Layers::read_meanwhile(set) else { return Vec::new() };
    let manifest = Manifest::with(Some(layers), std::fs::read_to_string(set.join("modules.txt")).unwrap_or_default());
    let places = Places::load(set, &manifest);
    let rows = places.base.iter().chain(&places.own).copied().chain(std::iter::repeat(None));
    let mut builds: Vec<(&str, Hash, Option<Row>)> = modules_of(&manifest.text).zip(rows).skip(manifest.toolchain)
        .filter_map(|((module, artifact), row)| Some((module, crate::artifact::of_hex(artifact).ok()?, row))).collect();
    let in_set: rustc_hash::FxHashSet<&str> = if places.lost.is_empty() { Default::default() } else { builds.iter().map(|(module, ..)| *module).collect() };
    builds.extend(places.lost.iter().filter(|l| !in_set.contains(l.module.as_str())).map(|l| (l.module.as_str(), l.artifact, Some(l.row))));
    let libs: Vec<PathBuf> = places.packages.iter().map(|package| dir.join(&package.lib)).collect();
    let placed: Vec<(usize, Row)> = builds.iter().enumerate().filter_map(|(k, (_, _, row))| Some((k, (*row)?))).collect();
    let files = files_of_all(&placed.iter().map(|(k, row)| (builds[*k].0, libs[row.package as usize].as_path())).collect::<Vec<_>>(), None);
    let mut later: FxHashMap<usize, PathBuf> = placed.into_iter().zip(files).filter(|((_, row), files)| files.is_some_and(|files| files != row.files))
        .map(|((k, row), _)| (k, libs[row.package as usize].join(crate::name::module_file(builds[k].0, "ilean")))).filter(|(_, ilean)| ilean.is_file()).collect();
    builds.iter().enumerate().map(|(k, (module, artifact, _))| LastBuild { module: (*module).to_owned(), artifact: *artifact, later: later.remove(&k) }).collect()
}

/// The builds of a workspace's set as `lean` finds them, on the search path of a plan.
pub(crate) struct FoundBuilds {
    /// The directory of the search path that has the build, of each module whose build counts by itself.
    builds: FxHashMap<String, String>,
    /// Those directories, of each module root.
    roots: FxHashMap<String, Vec<String>>,
    /// The same with the directories of the builds that are lost.
    made: FxHashMap<String, Vec<String>>,
    /// The roots that wait for the kernel over the set's builds, where `lean` looks for them.
    waiting: Vec<super::Waits>,
    /// The modules that leap has built after stock did and whose build the set has lost, each with stock's directory.
    superseded: rustc_hash::FxHashSet<(String, PathBuf)>,
    /// The modules that leap was the last to build and whose build the set has lost, each with the directory of the search path where that
    /// would be, if `lean` looks for the module there, and its artifact: none of a root that waited for the kernel.
    lost: FxHashMap<String, (String, Option<Hash>)>,
    search_path: Vec<String>,
}

impl FoundBuilds {
    /// Of the set `set` with the manifest `manifest`, for the workspace `dir` with the packages `workspace` and Lean's search path
    /// `search_path`. Of the roots `waiting` for the kernel ([`super::Waits`]), one over builds that the set has counts as a build in the set, and
    /// another as one that the set has lost.
    pub fn read(set: &Path, manifest: &str, dir: &Path, workspace: &WorkspaceLayout, search_path: Vec<String>, waiting: Vec<super::Waits>) -> FoundBuilds {
        let places = Places::load(set, &Manifest::of(set, manifest.to_owned()));
        let now: Vec<Option<&WorkspacePkg>> = places.packages.iter().map(|package| package.find(dir, workspace)).collect();
        let libs: Vec<PathBuf> = now.iter().map(|p| p.map_or_else(PathBuf::new, |p| dir.join(&p.lean_lib_dir))).collect();
        let rows: Vec<(&str, Row)> = modules_of(manifest).zip(places.base.iter().chain(&places.own)).filter_map(|((m, _), row)| Some((m, (*row)?)))
            .filter(|(_, row)| now[row.package as usize].is_some()).collect();
        let files = files_of_all(&rows.iter().map(|(m, row)| (*m, libs[row.package as usize].as_path())).collect::<Vec<_>>(), None);
        let (mut builds, mut roots): (FxHashMap<String, String>, FxHashMap<String, Vec<String>>) = Default::default();
        for ((module, row), files) in rows.into_iter().zip(files) {
            if files != Some(row.files) { continue; }
            let lib = &now[row.package as usize].expect("a package of the workspace").lean_lib_dir;
            builds.insert(module.to_owned(), lib.clone());
            let of_root = roots.entry(root_of(module).to_owned()).or_default();
            if !of_root.contains(lib) { of_root.push(lib.clone()); }
        }
        let placed: Vec<(super::Waits, String)> = waiting.into_iter().filter_map(|root| {
            let place = root.place.as_ref()?;
            let lib = place.package.find(dir, workspace)?.lean_lib_dir.clone();
            (files_of(&dir.join(&lib), &root.module, None) == Some(place.files)).then_some((root, lib))
        }).collect();
        let artifacts: FxHashMap<&str, &str> = if placed.is_empty() { Default::default() } else { modules_of(manifest).collect() };
        let (waiting, gone): (Vec<_>, Vec<_>) = placed.into_iter().partition(|(root, _)| root.is_over(|module| crate::artifact::of_hex(artifacts.get(module)?).ok()));
        for (root, lib) in &waiting {
            let of_root = roots.entry(root_of(&root.module).to_owned()).or_default();
            if !of_root.contains(lib) { of_root.push(lib.clone()); }
        }
        // The one directory where `lean` looks for the modules of a root.
        let looks: FxHashMap<String, Option<String>> = roots.iter()
            .map(|(root, built)| (root.clone(), super::lsp_env::find_root(root, &search_path, built).map(str::to_owned))).collect();
        builds.retain(|module, lib| looks[root_of(module)].as_ref() == Some(lib));
        let waiting = waiting.into_iter().filter(|(root, lib)| looks[root_of(&root.module)].as_ref() == Some(lib)).map(|(root, _)| root).collect();
        let last: Vec<Lost> = places.lost.into_iter().filter(|lost| now[lost.row.package as usize].is_some()).collect();
        let files = files_of_all(&last.iter().map(|lost| (lost.module.as_str(), libs[lost.row.package as usize].as_path())).collect::<Vec<_>>(), None);
        let lib = |row: &Row| now[row.package as usize].expect("a package of the workspace").lean_lib_dir.clone();
        let last = last.into_iter().zip(files).filter(|(lost, files)| *files == Some(lost.row.files)).map(|(lost, _)| (lost.module, lib(&lost.row), lost.row.files, Some(lost.artifact)));
        let gone = gone.into_iter().map(|(root, lib)| (root.module, lib, root.place.expect("a place").files, None));
        let last: Vec<(String, String, Files, Option<Hash>)> = last.chain(gone).collect();
        let superseded = last.iter().filter(|(_, _, files, _)| *files != Files::default()).map(|(module, lib, ..)| (module.clone(), dir.join(lib))).collect();
        // In stock's place these would be files too, by which `lean` finds the directory of a root.
        let mut made = roots.clone();
        for (module, lib, ..) in &last {
            let of_root = made.entry(root_of(module).to_owned()).or_default();
            if !of_root.contains(lib) { of_root.push(lib.clone()); }
        }
        let mut looks: FxHashMap<&str, Option<&str>> = FxHashMap::default();
        for (module, ..) in &last { looks.entry(root_of(module)).or_insert_with_key(|root| super::lsp_env::find_root(root, &search_path, &made[*root])); }
        let lost = last.iter().filter(|(module, lib, ..)| looks[root_of(module)] == Some(lib.as_str()))
            .map(|(module, lib, _, artifact)| (module.clone(), (lib.clone(), *artifact))).collect();
        FoundBuilds { builds, roots, made, waiting, superseded, lost, search_path }
    }

    /// Whether `lean` finds none of the set's builds.
    pub fn is_empty(&self) -> bool {
        self.builds.is_empty()
    }

    /// Whether `lean` finds the set's build of `module`, were those of its imports to count.
    pub fn has(&self, module: &str) -> bool {
        self.builds.contains_key(module)
    }

    /// The roots that wait for the kernel and that `lean` finds, were those of their imports to count. The set has none of them.
    pub fn waiting(&self) -> &[super::Waits] {
        &self.waiting
    }

    /// Where `lean` looks for stock's build of `module`, which the set has not: there may be none. A build that the set has lost was made where it
    /// would be, and no other directory after that has the module's root.
    pub fn stock(&self, module: &str) -> Option<PathBuf> {
        super::lsp_env::find_olean(module, &self.search_path, self.dirs_made_with_root_of(module))
    }

    /// Whether leap has built `module` since stock made its build `olean` ([`Self::stock`]), and the set has that one no more.
    pub fn is_superseded(&self, module: &str, olean: &Path) -> bool {
        self.superseded.iter().any(|(m, lib)| m == module && olean == lib.join(crate::name::module_file(module, "olean")))
    }

    /// Whether `lean` would find leap's build of `module` in the package with the directory `lib` (`leanLibDir`), had the set not lost it.
    pub fn has_lost(&self, module: &str, lib: &str) -> bool {
        self.lost.get(module).is_some_and(|(l, _)| l == lib)
    }

    /// Leap's build of `module` that `lean` would find, had the set not lost it: its artifact, which a root that waited for the kernel has not.
    pub fn lost(&self, module: &str) -> Option<Option<Hash>> {
        self.lost.get(module).map(|(_, artifact)| *artifact)
    }

    /// Lean's own modules, of the toolchain's set `toolchain`, that `lean` does not find ([`Elsewhere`]), and those over them. `libs` are
    /// the directories of the toolchain's installations.
    pub fn hidden_of_toolchain<'a>(&self, toolchain: &'a super::deps::DependencySet, libs: &[PathBuf]) -> Hidden<'a> {
        let elsewhere = Elsewhere::new(self.search_path.clone(), |root| self.dirs_with_root_of(root), libs, toolchain.names());
        let mut modules = rustc_hash::FxHashSet::default();
        if let Some(elsewhere) = &elsewhere {
            // Each comes after what it imports.
            for m in &toolchain.modules {
                let name = m.header.module.as_str();
                if !matches!(elsewhere.presence(name), None | Some(Presence::Found)) || m.header.direct.iter().any(|i| modules.contains(i.module.as_str())) { modules.insert(name); }
            }
        }
        Hidden { elsewhere, modules }
    }

    /// The directories of the search path that have builds of the set of the root of `module`.
    pub fn dirs_with_root_of(&self, module: &str) -> &[String] {
        self.roots.get(root_of(module)).map_or(&[], Vec::as_slice)
    }

    /// The directories of the search path that have builds of the root of `module`, those that the set has lost among them.
    pub fn dirs_made_with_root_of(&self, module: &str) -> &[String] {
        self.made.get(root_of(module)).map_or(&[], Vec::as_slice)
    }
}

/// Lean's own modules that `lean` does not find ([`FoundBuilds::hidden_of_toolchain`]), and those over them.
pub(crate) struct Hidden<'a> {
    pub elsewhere: Option<Elsewhere>,
    pub modules: rustc_hash::FxHashSet<&'a str>,
}

/// An import of a module: which, and whether it is public, `import all` and `meta`.
pub(crate) type ImportEdge = (String, bool, bool, bool);

/// The imports of a header as those edges.
pub(crate) fn edges(imports: &[super::plan::Import]) -> Vec<ImportEdge> {
    imports.iter().map(|i| (i.module.clone(), i.is_exported, i.import_all, i.is_meta)).collect()
}

/// The same of an artifact's header.
pub(crate) fn edges_of(header: &crate::artifact::Header) -> Vec<ImportEdge> {
    header.direct.iter().map(|i| (i.module.clone(), i.public, i.all, i.meta)).collect()
}

/// Lean's own module roots that `lean` looks for in another directory than the toolchain's: it looks for a root in one directory, the
/// first of the search path that has anything of it.
pub(crate) struct Elsewhere {
    /// Each root with that directory.
    roots: FxHashMap<String, String>,
    /// Lean's own modules.
    own: rustc_hash::FxHashSet<String>,
    /// The directories of the toolchain's installations.
    libs: Vec<PathBuf>,
    search_path: Vec<String>,
}

impl Elsewhere {
    /// Those on `search_path`, where a directory can have a root in files or in builds of leap's (`built`): none when it finds all in the
    /// toolchain, whose modules are `own` and which is installed in `libs`, if anywhere.
    pub fn new<'a>(
        search_path: Vec<String>, built: impl Fn(&str) -> &'a [String], libs: &[PathBuf], own: impl Iterator<Item = &'a str> + Clone,
    ) -> Option<Elsewhere> {
        let roots: FxHashMap<String, String> = super::lean_path::roots(own.clone()).into_iter().filter_map(|root| {
            let dir = super::lsp_env::find_root(root, &search_path, built(root)).filter(|dir| !has_root_of_lean(Path::new(dir), root, libs))?;
            Some((root.to_owned(), dir.to_owned()))
        }).collect();
        (!roots.is_empty()).then(|| Elsewhere { roots, own: own.map(str::to_owned).collect(), libs: libs.to_vec(), search_path })
    }

    /// What `lean` has of `module` when it is one of Lean's own and `lean` looks for its root in another directory. A project can have
    /// modules of its own below such a root.
    pub fn presence(&self, module: &str) -> Option<Presence> {
        let dir = self.roots.get(root_of(module)).filter(|_| self.own.contains(module))?;
        // Lean's `/` on paths, as in [`super::lsp_env::find_olean`].
        let file = |extension: &str| PathBuf::from(format!("{dir}/{}", crate::name::module_file(module, extension).display()));
        let olean = file("olean");
        if !olean.exists() {
            let has_ir = ["ir.sig", "ir"].iter().all(|extension| file(extension).exists());
            return Some(if has_ir { Presence::NoData(super::lsp_env::format_unknown_import(module, &self.search_path, None)) } else { Presence::Missing });
        }
        let Some(own) = self.file_of_lean(&olean, module) else { return Some(Presence::Replaced) };
        // Lean reads all files of a `module`'s data.
        for extension in ["olean.server", "olean.private"] {
            let (file, own) = (file(extension), own.with_extension(extension));
            if !own.exists() || is_same_file(&file, &own) { continue; }
            return Some(if file.exists() { Presence::Replaced } else { Presence::NoData(format!("failed to open file '{}': No such file or directory", file.display())) });
        }
        Some(Presence::Found)
    }

    /// The `.olean` file of `module` in an installation of Lean that `file` is a link to or a copy of.
    fn file_of_lean(&self, file: &Path, module: &str) -> Option<PathBuf> {
        let name = crate::name::module_file(module, "olean");
        let is_installed = |file: &PathBuf| {
            file.ancestors().nth(name.components().count()).is_some_and(|lib|
                lib.join(&name) == *file && lib.ends_with("lib/lean") && lib.join("../../bin/lean").is_file()) && crate::cli::is_stock_build(file)
        };
        file.canonicalize().ok().filter(is_installed).or_else(|| self.libs.iter().map(|lib| lib.join(&name)).find(|own| is_same_file(file, own)))
    }

    /// `lean`'s import of `imports` at `level`: the modules that they lead to, or why it fails. `toolchain` has Lean's own modules, and
    /// `project` gives the imports of the project's that are known.
    pub fn walk(
        &self, toolchain: &super::deps::DependencySet, level: OLeanLevel, imports: Vec<ImportEdge>, project: impl Fn(&str) -> Option<Vec<ImportEdge>>,
    ) -> Result<Vec<String>, Broken<String>> {
        let headers: FxHashMap<&str, &crate::artifact::Header> = toolchain.modules.iter().map(|m| (m.header.module.as_str(), &m.header)).collect();
        let look = |module: &String| {
            let imports = headers.get(module.as_str()).map(|header| edges_of(header)).or_else(|| project(module));
            let presence = self.presence(module).unwrap_or(if imports.is_some() { Presence::Found } else { Presence::Unknown });
            (presence, imports.unwrap_or_default())
        };
        crate::modules::walk_imports(level, imports, look)
    }

    /// Lean's error for the import that is `broken` at one of its own modules, whose name `text` gives, or leap's for a project's module of
    /// such a name.
    pub fn message<M>(&self, broken: Broken<M>, text: impl Fn(M) -> String) -> Option<String> {
        match broken {
            Broken::Data(module) => Some(super::lsp_env::format_unknown_import(&text(module), &self.search_path, None)),
            Broken::Ir(module) => Some(format!("missing data file for module {}", text(module))),
            Broken::NoData(error) => Some(error),
            Broken::Replaced(module) => {
                let module = text(module);
                Some(format!("{} has a `{module}` before Lean's own, and leap has only Lean's own", self.roots[root_of(&module)]))
            }
            Broken::Unknown => None,
        }
    }
}

/// Whether the files `a` and `b` are there and are one, or have the same bytes.
fn is_same_file(a: &Path, b: &Path) -> bool {
    a.canonicalize().is_ok_and(|a| b.canonicalize().is_ok_and(|b| a == b)) || std::fs::read(a).is_ok_and(|a| std::fs::read(b).is_ok_and(|b| a == b))
}

fn root_of(module: &str) -> &str {
    crate::name::module_parts(module).next().unwrap_or(module)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::build::plan::{GlobMeta, WorkspaceLib};

    #[test]
    fn a_copy_of_leans_file_is_leans_wherever_it_is() {
        let root = crate::cli::TempDir::new("leap-copy");
        let at = std::fs::canonicalize(root.path()).unwrap();
        // More directories than the path of any temporary file has.
        let module = format!("Std.{}", vec!["A"; at.components().count() + 5].join("."));
        let file = crate::name::module_file(&module, "olean");
        let (lib, own) = (at.join("lib"), at.join("own"));
        for dir in [&lib, &own] { std::fs::create_dir_all(dir.join(&file).parent().unwrap()).unwrap(); }
        std::fs::write(lib.join(&file), "Lean's").unwrap();
        let presence = |text: &str| {
            std::fs::write(at.join("copy"), text).unwrap();
            Elsewhere::new(vec![own.display().to_string()], |_| &[], &[lib.clone()], [module.as_str()].into_iter()).unwrap().presence(&module).unwrap()
        };
        assert!(matches!(presence("Lean's"), Presence::Missing));
        std::os::unix::fs::symlink(at.join("copy"), own.join(&file)).unwrap();
        assert!(matches!(presence("Lean's"), Presence::Found));
        assert!(matches!(presence("another"), Presence::Replaced));
        // A `module` has more files, each of which counts.
        for extension in ["olean.server", "olean.private"] { std::fs::write(lib.join(&file).with_extension(extension), extension).unwrap(); }
        for extension in ["olean.server", "olean.private"] {
            let part = own.join(&file).with_extension(extension);
            assert!(matches!(presence("Lean's"), Presence::NoData(error) if error.contains(&*part.to_string_lossy())));
            std::fs::write(&part, extension).unwrap();
        }
        assert!(matches!(presence("Lean's"), Presence::Found));
    }

    /// The root `module` that waits, built at `place` over `imports`.
    fn waits(module: &str, place: &Place, imports: &[(&str, &str)]) -> crate::build::Waits {
        crate::build::Waits { module: module.into(), imports: imports.iter().map(|(m, a)| (m.to_string(), a.to_string())).collect(), source: String::new(),
            interface: None, planned: None, place: Some(place.clone()) }
    }

    /// The name of the artifact of a fixture's build `version`.
    fn artifact(version: u8) -> String { crate::artifact::hex(&[version; 32]) }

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
                libraries: packages.iter().flat_map(|(p, roots)| roots.iter().map(move |root| WorkspaceLib { pkg_key_name: p.to_string(), name: root.to_string(), src_dir: self.dir.join(p),
                    roots: vec![root.to_string()], globs: vec![GlobMeta { kind: "one".into(), name: root.to_string() }], precompile_modules: false, should_precompile: false, should_precompile_imports: false, is_plugin: true, plugins: Vec::new() })).collect(),
                exe_roots: Vec::new(),
                root_plugins: Vec::new(),
            }
        }

        /// leap's build of `modules` with the packages `layout`: their artifacts are `version`.
        fn build(&self, layout: &WorkspaceLayout, modules: &[&str], version: u8) {
            self.build_plan(layout, modules.iter().map(|m| (*m, Path::new(m))).collect(), version, SystemTime::now() + Duration::from_secs(1));
        }

        fn build_plan(&self, workspace: &WorkspaceLayout, modules: Vec<(&str, &Path)>, version: u8, begun: SystemTime) {
            let set = self.dir.join("ws/set");
            let earlier = Earlier::read(&set);
            let names: Vec<&str> = modules.iter().map(|(m, _)| *m).collect();
            self.manifest(&names, version);
            let names = names.into_iter().map(String::from).collect();
            let mut sources = Sources::default();
            sources.add(modules.into_iter());
            record(&set, &earlier, &Made { dir: &self.dir.join("ws"), workspace, sources: &sources, names: &names, left_out: &Default::default(), begun }).unwrap();
        }

        /// The set has artifacts `version` of `modules` in the place of those it had.
        fn manifest(&self, modules: &[&str], version: u8) {
            let file = self.dir.join("ws/set/modules.txt");
            let had = std::fs::read_to_string(&file).unwrap_or_default();
            let kept = had.lines().filter(|l| !modules.contains(&l.split(' ').next().unwrap()));
            let text: String = kept.map(|l| format!("{l}\n")).chain(modules.iter().map(|m| format!("{m} {}\n", artifact(version)))).collect();
            std::fs::write(file, text).unwrap();
        }

        fn has(&self, layout: &WorkspaceLayout, module: &str) -> bool {
            let path: Vec<String> = layout.packages.iter().map(|p| p.lean_lib_dir.clone()).collect();
            let set = self.dir.join("ws/set");
            FoundBuilds::read(&set, &std::fs::read_to_string(set.join("modules.txt")).unwrap(), &self.dir.join("ws"), layout, path, Vec::new()).has(module)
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
        assert!(FoundBuilds::read(&f.dir.join("moved/set"), &manifest, &f.dir.join("moved"), &moved, path, Vec::new()).has("Lib"));
    }

    #[test]
    fn a_build_is_of_the_package_that_has_its_source() {
        let f = Fixture::new("source");
        let both = f.layout(&[("a", &["Dep"]), ("b", &["Dep"])]);
        for (package, there) in [("a", [true, false]), ("b", [false, true])] {
            f.build_plan(&both, vec![("Dep", &f.dir.join(package).join("Dep.lean"))], 1, SystemTime::now() + Duration::from_secs(1));
            assert_eq!([("a", "Dep"), ("b", "Dep")].map(|(p, m)| f.has(&f.layout(&[(p, &[m])]), "Dep")), there, "of {package}");
        }
    }

    /// Of each module, leap's last build, also of one that the set has lost, and whether stock has built the module since.
    #[test]
    fn the_last_build_of_a_module_is_known_without_a_plan() {
        let f = Fixture::new("last");
        let ws = f.layout(&[("ws", &["Lib"])]);
        let set = f.dir.join("ws/set");
        let last = || {
            let mut last: Vec<_> = last_builds(&set, &f.dir.join("ws")).into_iter().map(|b| (b.module, b.artifact[31], b.later.is_some())).collect();
            last.sort();
            last
        };
        let is = |rows: &[(&str, u8, bool)]| assert_eq!(last(), rows.iter().map(|(m, version, later)| ((*m).to_owned(), *version, *later)).collect::<Vec<_>>());
        is(&[]);
        std::fs::write(set.join("layers"), "toolchain 0\nbase 0\n").unwrap();
        f.build(&ws, &["Lib", "Lib.A"], 1);
        is(&[("Lib", 1, false), ("Lib.A", 1, false)]);
        // A build of stock's without references can't stand in for leap's.
        f.stock("ws", "Lib/A.olean", "1");
        is(&[("Lib", 1, false), ("Lib.A", 1, false)]);
        f.stock("ws", "Lib/A.ilean", "1");
        is(&[("Lib", 1, false), ("Lib.A", 1, true)]);
        // The same build of leap's once more, as from the cache.
        f.build(&ws, &["Lib.A"], 1);
        is(&[("Lib", 1, false), ("Lib.A", 1, false)]);
        f.stock("ws", "Lib/A.olean", "2, and later");
        is(&[("Lib", 1, false), ("Lib.A", 1, true)]);
        std::fs::remove_dir_all(f.lib("ws")).unwrap();
        is(&[("Lib", 1, false), ("Lib.A", 1, false)]);
        // The set has it no more, as after a build that kept it over another build of an import.
        let earlier = Earlier::read(&set);
        std::fs::write(set.join("modules.txt"), format!("Lib {}\n", artifact(2))).unwrap();
        record(&set, &earlier, &Made { dir: &f.dir.join("ws"), workspace: &ws, sources: &Sources::default(), names: &Default::default(), left_out: &Default::default(), begun: SystemTime::now() }).unwrap();
        is(&[("Lib", 2, false), ("Lib.A", 1, false)]);
        // A set that is being written or removed.
        for layers in ["toolchain 0\nba", ""] {
            std::fs::write(set.join("layers"), layers).unwrap();
            is(&[]);
        }
    }

    #[test]
    fn a_build_that_the_set_has_lost_was_made() {
        let f = Fixture::new("lost-made");
        let ws = f.layout(&[("ws", &["Lib", "Other"])]);
        let set = f.dir.join("ws/set");
        let left_out = |modules: &[&str]| {
            let earlier = Earlier::read(&set);
            let mut sources = Sources::default();
            sources.add(modules.iter().map(|m| (*m, Path::new(*m))));
            let left_out = modules.iter().map(|m| ((*m).to_owned(), [1; 32])).collect();
            record(&set, &earlier, &Made { dir: &f.dir.join("ws"), workspace: &ws, sources: &sources, names: &Default::default(), left_out: &left_out, begun: SystemTime::now() }).unwrap();
        };
        let lost = |module: &str| {
            let manifest = std::fs::read_to_string(set.join("modules.txt")).unwrap();
            FoundBuilds::read(&set, &manifest, &f.dir.join("ws"), &ws, vec![f.lib("ws").display().to_string()], Vec::new()).has_lost(module, &ws.packages[0].lean_lib_dir)
        };
        f.build(&ws, &["Lib", "Lib.A", "Lib.B"], 1);
        assert!(!lost("Lib.A") && !lost("Lib.C"));
        // Another build of an import takes them out of the set, also when nothing has looked at them since.
        let drop = |module: &str| {
            let earlier = Earlier::read(&set);
            let manifest = std::fs::read_to_string(set.join("modules.txt")).unwrap();
            std::fs::write(set.join("modules.txt"), manifest.lines().filter(|l| !l.starts_with(&format!("{module} "))).map(|l| format!("{l}\n")).collect::<String>()).unwrap();
            record(&set, &earlier, &Made { dir: &f.dir.join("ws"), workspace: &ws, sources: &Sources::default(), names: &Default::default(), left_out: &Default::default(), begun: SystemTime::now() }).unwrap();
        };
        drop("Lib.A");
        assert!(lost("Lib.A") && !f.has(&ws, "Lib.A") && !lost("Lib.B"));
        // Which artifact it was stays known, in later records too.
        let artifact_of = |module: &str| {
            let manifest = std::fs::read_to_string(set.join("modules.txt")).unwrap();
            FoundBuilds::read(&set, &manifest, &f.dir.join("ws"), &ws, vec![f.lib("ws").display().to_string()], Vec::new()).lost(module)
        };
        assert_eq!((artifact_of("Lib.A"), artifact_of("Lib.B")), (Some(Some([1; 32])), None));
        // One that no set of the workspace ever had.
        assert!(!lost("Lib.C"));
        left_out(&["Lib.C"]);
        assert!(lost("Lib.C") && lost("Lib.A"));
        let places = std::fs::read(set.join(PLACES)).unwrap();
        left_out(&["Lib.A", "Lib.C"]);
        assert_eq!(std::fs::read(set.join(PLACES)).unwrap(), places, "nothing new");
        // The set has it again.
        f.build(&ws, &["Lib.C"], 2);
        assert!(f.has(&ws, "Lib.C") && !lost("Lib.C") && lost("Lib.A"));
        // Stock's build since is the one that counts, and one of before may be the last of a module that is left out.
        f.stock("ws", "Lib/A.olean", "one");
        assert!(!lost("Lib.A"));
        f.stock("ws", "Lib/D.olean", "one");
        left_out(&["Lib.D"]);
        assert!(!lost("Lib.D"));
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
        f.build_plan(&ws, vec![("Lib", Path::new("Lib.lean"))], 1, SystemTime::now() - Duration::from_secs(60));
        assert!(!f.has(&ws, "Lib"));
    }

    #[test]
    fn a_build_beside_the_set_counts_as_one_in_it() {
        let f = Fixture::new("beside");
        let (ws, dep) = (f.layout(&[("ws", &["Lib"]), ("a", &[])]), f.layout(&[("a", &["Lib"]), ("ws", &[])]));
        f.build(&ws, &["Lib.M"], 1);
        let made = |layout: &WorkspaceLayout, begun: SystemTime| Place::of(&f.dir.join("ws"), layout, "Lib", Path::new("Lib.lean"), begun);
        let later = || SystemTime::now() + Duration::from_secs(1);
        let has = |layout: &WorkspaceLayout, place: &Place| {
            let path: Vec<String> = layout.packages.iter().map(|p| p.lean_lib_dir.clone()).collect();
            let set = f.dir.join("ws/set");
            let found = FoundBuilds::read(&set, &std::fs::read_to_string(set.join("modules.txt")).unwrap(), &f.dir.join("ws"), layout, path, vec![waits("Lib", place, &[])]);
            found.waiting().len() == 1
        };
        let place = made(&ws, later()).unwrap();
        assert!(has(&ws, &place) && !has(&f.layout(&[("a", &["Lib"])]), &place), "no package is in its directory");
        // `lean` looks for the root in the directory before.
        let place_in_dep = made(&dep, later()).unwrap();
        assert!(!has(&ws, &place_in_dep));
        f.stock("ws", "Lib.olean", "stock");
        assert!(!has(&ws, &place), "stock has built it since");
        assert!(has(&ws, &made(&ws, later()).unwrap()) && made(&ws, SystemTime::now() - Duration::from_secs(60)).is_none(), "stock built it meanwhile");
    }

    #[test]
    fn dependencies_keep_their_places_while_they_are_what_they_were() {
        let f = Fixture::new("base");
        let ws = f.layout(&[("ws", &["Lib"]), ("a", &["Dep"])]);
        // The set's first module is its base.
        f.manifest(&["Dep", "Lib"], 0);
        std::fs::write(f.dir.join("ws/set/layers"), "toolchain 0\nbase 1\n").unwrap();
        f.build(&ws, &["Dep", "Lib"], 1);
        assert!(f.has(&ws, "Dep") && f.has(&ws, "Lib"));
        // Stock builds both. A build of leap's looks again at its own module, and at the dependency when that is another one.
        for module in ["Lib.olean", "Dep.olean"] { f.stock(if module == "Lib.olean" { "ws" } else { "a" }, module, "stock"); }
        f.build(&ws, &["Dep", "Lib"], 1);
        assert!(!f.has(&ws, "Dep") && f.has(&ws, "Lib"));
        f.build(&ws, &["Dep", "Lib"], 2);
        assert!(f.has(&ws, "Dep") && f.has(&ws, "Lib"));
        // Its package is another one with the same artifact.
        let other = f.layout(&[("ws", &["Lib"]), ("b", &["Dep"])]);
        f.build(&other, &["Dep", "Lib"], 2);
        assert!(f.has(&other, "Dep") && !f.has(&ws, "Dep"));
    }

    #[test]
    fn an_edit_leaves_the_dependencies_record_as_it_is() {
        let f = Fixture::new("parts");
        let ws = f.layout(&[("ws", &["Lib", "New"]), ("a", &["Dep"])]);
        f.stock("a", "Dep.olean", "stock");
        f.manifest(&["Dep", "Lib"], 0);
        let layers = f.dir.join("ws/set/layers");
        std::fs::write(&layers, "toolchain 0\nbase 1\n").unwrap();
        let base = || std::os::unix::fs::MetadataExt::ino(&std::fs::metadata(f.dir.join("ws/set").join(BASE_PLACES)).unwrap());
        f.build(&ws, &["Dep", "Lib"], 1);
        let first = base();
        let own = |modules: &[&str], version: u8| {
            let set = f.dir.join("ws/set");
            let earlier = Earlier::read(&set);
            std::fs::write(set.join("modules.txt"), format!("Dep {}\n{}", artifact(1), modules.iter().map(|m| format!("{m} {}\n", artifact(version))).collect::<String>())).unwrap();
            let names = modules.iter().map(|m| m.to_string()).collect();
            let mut sources = Sources::default();
            sources.add(modules.iter().map(|m| (*m, Path::new(*m))));
            record(&set, &earlier, &Made { dir: &f.dir.join("ws"), workspace: &ws, sources: &sources, names: &names, left_out: &Default::default(), begun: SystemTime::now() + Duration::from_secs(1) }).unwrap();
        };
        own(&["Lib"], 2);
        own(&["New", "Lib"], 3);
        assert!(base() == first && f.has(&ws, "Dep") && f.has(&ws, "Lib") && f.has(&ws, "New"));
        // The dependency leaves the set, and stock's older build of it is not leap's.
        let set = f.dir.join("ws/set");
        let earlier = Earlier::read(&set);
        std::fs::write(set.join("modules.txt"), format!("Lib {}\n", artifact(3))).unwrap();
        std::fs::write(&layers, "toolchain 0\nbase 0\n").unwrap();
        record(&set, &earlier, &Made { dir: &f.dir.join("ws"), workspace: &ws, sources: &Sources::default(), names: &Default::default(), left_out: &Default::default(), begun: SystemTime::now() }).unwrap();
        let found = FoundBuilds::read(&set, &format!("Lib {}\n", artifact(3)), &f.dir.join("ws"), &ws, ws.packages.iter().map(|p| p.lean_lib_dir.clone()).collect(), Vec::new());
        assert!(found.has("Lib") && !found.has("Dep") && found.is_superseded("Dep", &f.lib("a").join("Dep.olean")));
    }

    #[test]
    fn one_file_of_the_record_counts_without_the_other() {
        let f = Fixture::new("alone");
        let ws = f.layout(&[("ws", &["Lib"]), ("a", &["Dep"])]);
        let set = f.dir.join("ws/set");
        f.manifest(&["Dep", "Lib"], 0);
        std::fs::write(set.join("layers"), "toolchain 0\nbase 1\n").unwrap();
        for stale in [false, true] {
            for (gone, stands, other) in [(BASE_PLACES, "Lib", "Dep"), (PLACES, "Dep", "Lib")] {
                f.build(&ws, &["Dep", "Lib"], 1);
                assert!(f.has(&ws, "Dep") && f.has(&ws, "Lib"));
                if stale { Part::new([7; 32], &[], vec![None], Vec::new()).write(&set, gone).unwrap(); } else { std::fs::remove_file(set.join(gone)).unwrap(); }
                assert!(f.has(&ws, stands) && !f.has(&ws, other), "without {gone}");
                // The next build makes the file again, and the other stays right.
                f.build(&ws, &["Dep", "Lib"], 1);
                let places = Places::load(&set, &Manifest::of(&set, std::fs::read_to_string(set.join("modules.txt")).unwrap()));
                let lib = |rows: &[Option<Row>]| { let [Some(row)] = rows else { panic!("one row") }; places.packages[row.package as usize].lib.clone() };
                assert_eq!((lib(&places.base), lib(&places.own)), (f.lib("a"), PathBuf::from(".lake/build/lib/lean")));
            }
        }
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
    fn a_lost_build_counts_where_lean_looks_for_its_root() {
        let f = Fixture::new("lost-root");
        let ws = f.layout(&[("a", &["Other"]), ("b", &["R.Sub"])]);
        let set = f.dir.join("ws/set");
        f.build(&ws, &["R.Sub", "Other"], 1);
        let lose = |layout: &WorkspaceLayout, module: &str| {
            let earlier = Earlier::read(&set);
            let manifest = std::fs::read_to_string(set.join("modules.txt")).unwrap();
            std::fs::write(set.join("modules.txt"), manifest.lines().filter(|l| !l.starts_with(&format!("{module} "))).map(|l| format!("{l}\n")).collect::<String>()).unwrap();
            record(&set, &earlier, &Made { dir: &f.dir.join("ws"), workspace: layout, sources: &Sources::default(), names: &Default::default(), left_out: &Default::default(), begun: SystemTime::now() }).unwrap();
        };
        let read_with = |layout: &WorkspaceLayout, more: &[PathBuf], waiting: Vec<crate::build::Waits>| {
            let path = layout.packages.iter().map(|p| p.lean_lib_dir.clone()).chain(more.iter().map(|p| p.display().to_string())).collect();
            FoundBuilds::read(&set, &std::fs::read_to_string(set.join("modules.txt")).unwrap(), &f.dir.join("ws"), layout, path, waiting)
        };
        let read = |layout: &WorkspaceLayout, more: &[PathBuf]| read_with(layout, more, Vec::new());
        let lib = |package: &str| f.lib(package).display().to_string();
        let lost = |layout: &WorkspaceLayout, module: &str, package: &str| read(layout, &[]).has_lost(module, &lib(package));
        lose(&ws, "R.Sub");
        assert!(lost(&ws, "R.Sub", "b") && !lost(&ws, "R.Sub", "a"), "of its own package");
        std::fs::create_dir_all(f.lib("a").join("R")).unwrap();
        assert!(!lost(&ws, "R.Sub", "b"), "a directory before it has the root");
        std::fs::remove_dir(f.lib("a").join("R")).unwrap();
        assert!(lost(&ws, "R.Sub", "b"));
        // Leap's own builds there hide it too, one that the set has and one that it has lost.
        let both = f.layout(&[("a", &["R.First"]), ("b", &["R.Sub"])]);
        f.build(&both, &["R.First"], 1);
        assert!(!lost(&both, "R.Sub", "b"));
        lose(&both, "R.First");
        assert!(lost(&both, "R.First", "a") && !lost(&both, "R.Sub", "b"));
        // The same holds for a root that waited over builds that are gone, and one that waits is as a build in the set.
        let at = |module: &str| Place::of(&f.dir.join("ws"), &both, module, Path::new(module), SystemTime::now() + Duration::from_secs(1)).unwrap();
        let gone = [("Gone", "00")];
        let found = read_with(&both, &[], vec![waits("R.Sub", &at("R.Sub"), &gone)]);
        assert!(!found.has_lost("R.Sub", &lib("b")) && found.waiting().is_empty());
        assert_eq!((found.dirs_with_root_of("R.Sub"), found.dirs_made_with_root_of("R.None").len()), (&[][..], 2));
        // Of a root that the set never had.
        let new = f.layout(&[("a", &["S"])]);
        let place = Place::of(&f.dir.join("ws"), &new, "S", Path::new("S"), SystemTime::now() + Duration::from_secs(1)).unwrap();
        assert!(!lost(&new, "S", "a") && read_with(&new, &[], vec![waits("S", &place, &gone)]).has_lost("S", &lib("a")));
        // Stock's build in a directory after its own is another module, and so is one in a directory below.
        f.stock("b", "S.olean", "");
        let found = read_with(&new, &[f.lib("b")], vec![waits("S", &place, &gone)]);
        assert_eq!(found.stock("S"), Some(f.lib("a").join("S.olean")));
        assert_eq!(read(&new, &[f.lib("b")]).stock("S"), Some(f.lib("b").join("S.olean")), "one that never waited");
        f.stock("a", "S.olean", "");
        f.stock("a", "other/S.olean", "");
        let place = Place::of(&f.dir.join("ws"), &new, "S", Path::new("S"), SystemTime::now() + Duration::from_secs(1)).unwrap();
        let found = read_with(&new, &[], vec![waits("S", &place, &gone)]);
        assert!(found.is_superseded("S", &f.lib("a").join("S.olean")) && !found.is_superseded("S", &f.lib("a").join("other/S.olean")));
        let found = read_with(&both, &[], vec![waits("R.First", &at("R.First"), &[]), waits("R.Sub", &at("R.Sub"), &[])]);
        assert_eq!((found.waiting().iter().map(|root| root.module.as_str()).collect::<Vec<_>>(), found.dirs_with_root_of("R").len()), (vec!["R.First"], 2));
        f.build(&both, &["R.Sub"], 1);
        assert!(read(&both, &[]).has("R.Sub") && !read_with(&both, &[], vec![waits("R.First", &at("R.First"), &[])]).has("R.Sub"), "a root that waits hides it");
        // Stock's build in a directory below is not one that leap has built after.
        f.stock("b", "other/R/Sub.olean", "");
        let below = f.lib("b").join("other");
        assert!(!read(&ws, &[below.clone()]).is_superseded("R.Sub", &below.join("R/Sub.olean")));
    }

    #[test]
    fn stocks_build_is_superseded_while_leaps_later_one_is_lost() {
        let f = Fixture::new("lost");
        let ws = f.layout(&[("ws", &["Lib", "Other"])]);
        let olean = f.lib("ws").join("Lib.olean");
        let superseded = || {
            let set = f.dir.join("ws/set");
            let manifest = std::fs::read_to_string(set.join("modules.txt")).unwrap();
            FoundBuilds::read(&set, &manifest, &f.dir.join("ws"), &ws, vec![ws.packages[0].lean_lib_dir.clone()], Vec::new()).is_superseded("Lib", &olean)
        };
        let lose = |version: u8| {
            let set = f.dir.join("ws/set");
            let earlier = Earlier::read(&set);
            std::fs::write(set.join("modules.txt"), format!("Other {}\n", artifact(version))).unwrap();
            let names = std::iter::once("Other".to_owned()).collect();
            let mut sources = Sources::default();
            sources.add([("Other", Path::new("Other"))].into_iter());
            record(&set, &earlier, &Made { dir: &f.dir.join("ws"), workspace: &ws, sources: &sources, names: &names, left_out: &Default::default(), begun: SystemTime::now() + Duration::from_secs(1) }).unwrap();
        };
        f.build(&ws, &["Lib"], 1);
        lose(1);
        f.stock("ws", "Lib.olean", "later than leap's");
        assert!(!superseded());
        f.build(&ws, &["Lib"], 2);
        assert!(!superseded(), "the set has leap's");
        lose(2);
        assert!(superseded());
        lose(3);
        assert!(superseded(), "a later build of others leaves it so");
        // Another package's module of the name, of the same artifact, is not that one.
        let both = f.layout(&[("ws", &["Lib", "Other"]), ("a", &["Lib"])]);
        f.build(&ws, &["Lib"], 4);
        assert!(!superseded());
        f.build_plan(&both, vec![("Lib", &f.dir.join("a/Lib.lean"))], 4, SystemTime::now() + Duration::from_secs(1));
        assert!(superseded());
        f.build(&ws, &["Other"], 5);
        assert!(superseded());
        f.stock("ws", "Lib.olean", "stock's next");
        assert!(!superseded());
        f.build(&ws, &["Lib"], 6);
        assert!(!superseded());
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
