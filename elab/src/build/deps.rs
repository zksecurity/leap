//! A dependency set: the artifacts of the modules a build takes as its dependencies, in `artifacts/`, with
//! `modules.txt`, one line per module in build order (its name and artifact hash), `head.jsonl`, the toolchain's
//! builtin elaboration entries (Lean's builtin simprocs), which every declaration sees, `builtin-parser.jsonl`
//! ([`BUILTIN_PARSER`]), the toolchain's builtin parser state, and `format`, the artifact
//! toolchain identity (`artifact::toolchain`) of the binary that made it, which a binary reading the set must share. A build reads its
//! dependencies from their artifacts alone: their constants, elaboration data, parser entries, visibility and import
//! graph, and their kernel sections.
use super::module_data::ModuleData;
use crate::artifact::{Artifact, Hash, Header, Section};
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};

/// The set's file of the toolchain's builtin parser state, as a parser export's first line has it (`ParseExport.lean`):
/// the parser initializers of Lean's own initialization and the tokens, node kinds and categories they register, named
/// as stock's toolchain names them.
pub const BUILTIN_PARSER: &str = "builtin-parser.jsonl";

pub struct DependencySet {
    pub dir: PathBuf,
    /// The set's modules in build order. An artifact is open only while its sections are read, so a set of any size
    /// holds no files open.
    pub modules: Vec<Module>,
}

pub struct Module {
    pub header: Header,
    pub hash: Hash,
    pub path: PathBuf,
    pub directory: crate::artifact::Directory,
}

impl Module {
    pub fn open(&self) -> Artifact {
        Artifact::remap(&self.path, &self.hash, &self.header, &self.directory).unwrap_or_else(|e| panic!("{}: {e}", self.header.module))
    }
}

const SET_INDEX: &str = "set-index.bin";
const SET_INDEX_VERSION: u32 = 1;

#[derive(serde::Serialize, serde::Deserialize)]
struct SetIndexEntry {
    hash: Hash,
    header: Header,
    directory: crate::artifact::Directory,
}

#[derive(serde::Serialize, serde::Deserialize)]
struct SetIndex {
    version: u32,
    toolchain: Hash,
    manifest_hash: Hash,
    modules: Vec<SetIndexEntry>,
}

fn cache_index_path(manifest_hash: &Hash) -> PathBuf {
    crate::elab::lean_meta::cache_dir()
        .join("set-indices")
        .join(format!("{}.bin", crate::artifact::hex(manifest_hash)))
}

fn try_read_set_index(path: &Path, toolchain: &Hash, manifest_hash: &Hash, expected_len: usize) -> Option<SetIndex> {
    let bytes = std::fs::read(path).ok()?;
    let idx: SetIndex = bincode::deserialize(&bytes).ok()?;
    if idx.version == SET_INDEX_VERSION
        && idx.toolchain == *toolchain
        && idx.manifest_hash == *manifest_hash
        && idx.modules.len() == expected_len
    {
        Some(idx)
    } else {
        None
    }
}

fn try_write_set_index(path: &Path, idx: &SetIndex) -> bool {
    let Some(parent) = path.parent() else { return false };
    if std::fs::create_dir_all(parent).is_err() {
        return false;
    }
    let Ok(bytes) = bincode::serialize(idx) else { return false };
    let staging = path.with_extension(format!("bin.tmp.{}", std::process::id()));
    if std::fs::write(&staging, &bytes).is_err() {
        let _ = std::fs::remove_file(&staging);
        return false;
    }
    if std::fs::rename(&staging, path).is_err() {
        let _ = std::fs::remove_file(&staging);
        return false;
    }
    true
}

impl DependencySet {
    pub fn load(dir: &Path) -> DependencySet {
        Self::load_with_cache(dir, true)
    }

    fn load_uncached(dir: &Path) -> DependencySet {
        Self::load_with_cache(dir, false)
    }

    fn load_with_cache(dir: &Path, use_cache: bool) -> DependencySet {
        let format = std::fs::read_to_string(dir.join("format")).unwrap_or_else(|e| panic!("{}: {e}", dir.join("format").display()));
        let toolchain = crate::artifact::toolchain();
        let ours = crate::artifact::hex(&toolchain);
        assert_eq!(format.trim(), ours, "{}: a dependency set of another artifact format than this binary's", dir.display());
        let manifest = std::fs::read_to_string(dir.join("modules.txt")).unwrap_or_else(|e| panic!("{}: {e}", dir.join("modules.txt").display()));
        let manifest_hash = *blake3::hash(manifest.as_bytes()).as_bytes();
        let store = dir.join("artifacts");
        let lines: Vec<&str> = manifest.lines().collect();
        if use_cache {
            let local = dir.join(SET_INDEX);
            let cached = try_read_set_index(&local, &toolchain, &manifest_hash, lines.len())
                .or_else(|| try_read_set_index(&cache_index_path(&manifest_hash), &toolchain, &manifest_hash, lines.len()));
            if let Some(idx) = cached {
                let first_ok = idx.modules.first().is_none_or(|m| crate::artifact::path(&store, &m.hash).is_file());
                let last_ok = idx.modules.last().is_none_or(|m| crate::artifact::path(&store, &m.hash).is_file());
                if first_ok && last_ok {
                    let modules = idx.modules.into_iter().map(|m| {
                        let path = crate::artifact::path(&store, &m.hash);
                        Module { directory: m.directory, header: m.header, hash: m.hash, path }
                    }).collect();
                    return DependencySet { dir: dir.to_path_buf(), modules };
                }
            }
        }
        let modules = super::par::map(&lines, |line| {
            let (module, hash) = line.split_once(' ').unwrap_or_else(|| panic!("{}: a line is a module and its artifact hash", dir.display()));
            let hash = crate::artifact::of_hex(hash).unwrap_or_else(|e| panic!("{module}: an artifact hash: {e}"));
            let path = crate::artifact::path(&store, &hash);
            let (header, directory) = Artifact::header(&path).unwrap_or_else(|e| panic!("{module}: {e}"));
            assert_eq!(header.module, module, "{}: modules.txt names {module} for artifact {}", dir.display(), crate::artifact::hex(&hash));
            Module { directory, header, hash, path }
        });
        if modules.len() >= 16 {
            let idx = SetIndex {
                version: SET_INDEX_VERSION,
                toolchain,
                manifest_hash,
                modules: modules.iter().map(|m| SetIndexEntry {
                    hash: m.hash,
                    header: m.header.clone(),
                    directory: m.directory.clone(),
                }).collect(),
            };
            if !try_write_set_index(&dir.join(SET_INDEX), &idx) {
                let _ = try_write_set_index(&cache_index_path(&manifest_hash), &idx);
            }
        }
        DependencySet { dir: dir.to_path_buf(), modules }
    }

    /// The set's modules that the stock export `export` lists (its `modules.txt`): a project's pinned export is the
    /// project's import closure, so a build of the project loads its own dependencies of a set that several projects
    /// share. They are closed under imports.
    pub fn within(self, export: &Path) -> DependencySet {
        let listed = std::fs::read_to_string(export.join("modules.txt")).unwrap_or_else(|e| panic!("{}: {e}", export.join("modules.txt").display()));
        let listed: rustc_hash::FxHashSet<&str> = listed.lines().collect();
        let modules: Vec<Module> = self.modules.into_iter().filter(|m| listed.contains(m.header.module.as_str())).collect();
        let kept: rustc_hash::FxHashSet<&str> = modules.iter().map(|m| m.header.module.as_str()).collect();
        for m in &modules {
            if let Some(d) = m.header.direct.iter().find(|d| !kept.contains(d.module.as_str())) {
                panic!("{}: {} imports {}, which {} does not list", self.dir.display(), m.header.module, d.module, export.display());
            }
        }
        DependencySet { dir: self.dir, modules }
    }

    /// The set without `module`, which none of its other modules imports: a probe builds it ([`super::layout::Layout::probe`]).
    pub fn without(self, module: &str) -> DependencySet {
        let modules: Vec<Module> = self.modules.into_iter().filter(|m| m.header.module != module).collect();
        if let Some(m) = modules.iter().find(|m| m.header.direct.iter().any(|d| d.module == module)) {
            panic!("{}: {} imports {module}, which a probe builds", self.dir.display(), m.header.module);
        }
        DependencySet { dir: self.dir, modules }
    }

    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.modules.iter().map(|m| m.header.module.as_str())
    }

    /// The set's identity: its modules' artifact hashes in build order.
    pub fn key(&self) -> Hash {
        Self::key_of(self.modules.iter().map(|m| &m.hash))
    }

    /// The identity of a set of the modules whose artifacts are `hashes`, in build order ([`DependencySet::key`]).
    pub fn key_of<'a>(hashes: impl IntoIterator<Item = &'a Hash>) -> Hash {
        let mut h = blake3::Hasher::new();
        for hash in hashes { h.update(hash); }
        *h.finalize().as_bytes()
    }

    /// Each module's imports, as build-order indices with `imports.txt`'s flags: its header's direct imports.
    pub fn imports(&self) -> Vec<Vec<(usize, String)>> {
        let index: rustc_hash::FxHashMap<&str, usize> = self.names().enumerate().map(|(k, n)| (n, k)).collect();
        self.modules.iter().enumerate().map(|(k, a)| a.header.direct.iter().map(|d| {
            let j = *index.get(d.module.as_str()).unwrap_or_else(|| panic!("{} imports {}, which its dependency set lacks", a.header.module, d.module));
            assert!(j < k, "{} imports {}, which comes later in its dependency set", a.header.module, d.module);
            let flags = [(d.public, 'p'), (d.all, 'a'), (d.meta, 'm')].into_iter().filter(|(on, _)| *on).map(|(_, c)| c).collect();
            (j, flags)
        }).collect()).collect()
    }

    /// The dependencies' export and elaboration data under `dir` (`export/`, `meta/`) in build order, as the snapshot
    /// reads them: each module's constants section as `k.bin` and its records section as `k.jsonl`, with
    /// `modules.txt`, `imports.txt`, `visibility.jsonl` (each module's visibility, from its module data) and
    /// `head.jsonl`.
    pub fn view(&self, dir: &Path) -> (PathBuf, PathBuf) {
        let (e, m) = (dir.join("export"), dir.join("meta"));
        for d in [&e, &m] {
            let _ = std::fs::remove_dir_all(d);
            std::fs::create_dir_all(d).expect("create");
        }
        fn section(a: &Artifact, s: Section) -> &[u8] { a.section(s).unwrap_or_else(|err| panic!("{}: {err}", a.header.module)) }
        let mut visibility = BufWriter::new(std::fs::File::create(e.join("visibility.jsonl")).expect("create dependency visibility"));
        for (k, module) in self.modules.iter().enumerate() {
            let a = &module.open();
            std::fs::write(e.join(format!("{k}.bin")), section(a, Section::Constants)).expect("write constants");
            std::fs::write(m.join(format!("{k}.jsonl")), section(a, Section::Records)).expect("write records");
            let data: serde_json::Value = crate::json::from_slice_deep(section(a, Section::Module)).expect("module data");
            writeln!(visibility, "{}", data["visibility"]).expect("write dependency visibility");
        }
        visibility.flush().expect("write dependency visibility");
        let modules: String = self.names().map(|n| format!("{n}\n")).collect();
        for d in [&e, &m] {
            std::fs::write(d.join("modules.txt"), &modules).expect("write");
        }
        let imports: String = self.imports().iter()
            .map(|is| is.iter().map(|(j, f)| format!("{j}{f}")).collect::<Vec<_>>().join(" ") + "\n").collect();
        std::fs::write(e.join("imports.txt"), imports).expect("write");
        std::fs::write(e.join("export-format"), format!("leap-artifact-{}\n", crate::artifact::hex(&crate::artifact::toolchain()))).expect("write export format");
        let renaming = self.renaming(&mut crate::name::Names::new());
        let head = std::fs::read_to_string(self.dir.join("head.jsonl")).expect("the set's head.jsonl");
        let head: String = head.lines().filter(|l| !l.is_empty())
            .map(|l| renaming.apply(crate::json::from_str_deep(l).expect("a head.jsonl record")).to_string() + "\n").collect();
        std::fs::write(m.join("head.jsonl"), head).expect("write head.jsonl");
        (e, m)
    }

    /// What a build takes of each module's data (its artifact's module section) besides its parser entries, in build
    /// order.
    pub(crate) fn module_data(&self) -> Vec<SetModuleData> {
        super::par::map(&self.modules, |module| {
            let a = module.open();
            crate::json::from_slice_deep(a.section(Section::Module).unwrap_or_else(|e| panic!("{}: {e}", a.header.module))).expect("module data")
        })
    }

    /// Read `Section::Module` once in parallel for [`super::driver::deps_snapshot`]: skips `parser` while returning
    /// `SetModuleData`, the raw `visibility` JSON line, and `partial_axioms` for each module in build order.
    pub(crate) fn snapshot_module_data(&self) -> (Vec<SetModuleData>, Vec<String>, Vec<Vec<serde_json::Value>>) {
        #[derive(serde::Deserialize)]
        struct Raw {
            renames: Vec<(serde_json::Value, serde_json::Value)>,
            recursion: serde_json::Value,
            visibility: serde_json::Value,
            #[serde(default)]
            partial_axioms: Vec<serde_json::Value>,
        }
        let rows = super::par::map(&self.modules, |module| {
            let a = module.open();
            let raw: Raw = crate::json::from_slice_deep(a.section(Section::Module).unwrap_or_else(|e| panic!("{}: {e}", a.header.module)))
                .expect("module data");
            let is_module = raw.visibility["module"].as_bool().expect("module visibility flag");
            let vis_line = raw.visibility.to_string();
            let set_data = SetModuleData { renames: raw.renames, recursion: raw.recursion, visibility: SetVisibility { module: is_module } };
            (set_data, vis_line, raw.partial_axioms)
        });
        let mut set_data = Vec::with_capacity(rows.len());
        let mut visibility = Vec::with_capacity(rows.len());
        let mut partial_axioms = Vec::with_capacity(rows.len());
        for (d, v, p) in rows {
            set_data.push(d);
            visibility.push(v);
            partial_axioms.push(p);
        }
        (set_data, visibility, partial_axioms)
    }

    /// The renaming of stock's auxiliary declarations to the set's modules' own ([`renames`]).
    pub fn renaming(&self, names: &mut crate::name::Names) -> super::equiv::RecordRenaming {
        let pairs: Vec<_> = renames(&self.module_data(), names).into_iter().flatten().collect();
        super::equiv::RecordRenaming::new(names, &pairs)
    }

    /// The parser entries of the set's modules, as the parser export has a module's.
    pub fn parser_modules(&self, names: &mut crate::name::Names) -> Vec<(String, crate::parse::state::Module)> {
        #[derive(serde::Deserialize)]
        struct ParserOnly {
            imports: Vec<crate::parse::state::Import>,
            parser: serde_json::Value,
        }
        let mut out = Vec::with_capacity(self.modules.len());
        for chunk in self.modules.chunks(256) {
            let parsed = super::par::map(chunk, |module| {
                let a = module.open();
                let data: ParserOnly = crate::json::from_slice_deep(
                    a.section(Section::Module).unwrap_or_else(|e| panic!("{}: {e}", module.header.module)),
                )
                .expect("module parser data");
                (a.header.module.clone(), data.imports, data.parser)
            });
            for (name, imports, parser) in parsed {
                let entries = parser.as_array().expect("parser entries").iter()
                    .map(|entry| crate::parse::state::entry_of(names, entry).expect("parser entry")).collect();
                out.push((name, crate::parse::state::Module { imports, entries }));
            }
        }
        out
    }

    /// Write the dependency set `dir`: the set `base` followed by `modules`, each a module and its artifact in `store`,
    /// with `head` as its `head.jsonl` and the base's builtin parser state. An artifact is a hard link to its source on the same filesystem, a copy across
    /// filesystems (a set built in a job's scratch over one in the shared data).
    pub fn write(dir: &Path, base: &DependencySet, store: &Path, modules: &[(String, Hash)], head: &Path) {
        // Written beside its place and renamed into it, so that a set exists only complete.
        let staging = dir.with_file_name(format!("{}.tmp", dir.file_name().expect("a set directory").to_string_lossy()));
        let _ = std::fs::remove_dir_all(&staging);
        let artifacts = staging.join("artifacts");
        std::fs::create_dir_all(&artifacts).expect("create the dependency set");
        let mut manifest = String::new();
        let mut links: Vec<(PathBuf, Hash)> = Vec::with_capacity(base.modules.len() + modules.len());
        for a in &base.modules {
            links.push((a.path.clone(), a.hash));
            manifest.push_str(&format!("{} {}\n", a.header.module, crate::artifact::hex(&a.hash)));
        }
        for (module, hash) in modules {
            links.push((crate::artifact::path(store, hash), *hash));
            manifest.push_str(&format!("{module} {}\n", crate::artifact::hex(hash)));
        }
        // A set names an artifact once: the store's entry of a hash that recurs is its first link.
        let mut seen = rustc_hash::FxHashSet::default();
        links.retain(|(_, hash)| seen.insert(*hash));
        super::par::map(&links, |(from, hash)| link_artifact(from, &crate::artifact::path(&artifacts, hash)));
        std::fs::copy(head, staging.join("head.jsonl")).expect("copy head.jsonl");
        std::fs::copy(base.dir.join(BUILTIN_PARSER), staging.join(BUILTIN_PARSER)).expect("copy the builtin parser state");
        std::fs::write(staging.join("format"), format!("{}\n", crate::artifact::hex(&crate::artifact::toolchain()))).expect("write the dependency set's format");
        std::fs::write(staging.join("modules.txt"), manifest).expect("write the dependency set's modules.txt");
        DependencySet::load_uncached(&staging);
        // The artifacts enter the set's store here; the base's entered its own.
        super::par::map(modules, |(module, hash)| {
            Artifact::open(&artifacts, hash).and_then(|a| a.verify()).unwrap_or_else(|e| panic!("{module}: {e}"));
        });
        std::fs::rename(&staging, dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
    }

    /// Make the dependency set `dir` the one [`DependencySet::write`] would write, from the set already there: the
    /// artifacts it has that the new set names stay, those it lacks are linked (and the new ones of `modules` verified,
    /// as `write` verifies them), then its files are replaced, each written beside its place and renamed into it,
    /// `modules.txt` last, and the artifacts it no longer names go. At each step, the artifacts its `modules.txt` names
    /// are there. A set of another artifact format, or none, is written afresh.
    pub fn update(dir: &Path, base: &DependencySet, store: &Path, modules: &[(String, Hash)], head: &Path) {
        let format = format!("{}\n", crate::artifact::hex(&crate::artifact::toolchain()));
        if !dir.join("modules.txt").is_file() || std::fs::read_to_string(dir.join("format")).ok().as_deref() != Some(format.as_str()) {
            if dir.exists() { super::par::remove_dir_all(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display())); }
            return DependencySet::write(dir, base, store, modules, head);
        }
        let artifacts = dir.join("artifacts");
        let present: rustc_hash::FxHashSet<PathBuf> = std::fs::read_dir(&artifacts).unwrap_or_else(|e| panic!("{}: {e}", artifacts.display()))
            .map(|e| e.expect("a set's artifact").path()).collect();
        let (mut manifest, mut named, mut links, mut entering) = (String::new(), rustc_hash::FxHashSet::default(), Vec::new(), Vec::new());
        for a in &base.modules {
            manifest.push_str(&format!("{} {}\n", a.header.module, crate::artifact::hex(&a.hash)));
            let to = crate::artifact::path(&artifacts, &a.hash);
            if named.insert(to.clone()) && !present.contains(&to) { links.push((a.path.clone(), to)); }
        }
        for (module, hash) in modules {
            manifest.push_str(&format!("{module} {}\n", crate::artifact::hex(hash)));
            let to = crate::artifact::path(&artifacts, hash);
            if named.insert(to.clone()) && !present.contains(&to) {
                links.push((crate::artifact::path(store, hash), to));
                entering.push((module, hash));
            }
        }
        super::par::map(&links, |(from, to)| link_artifact(from, to));
        // The artifacts enter the set's store here; those it had entered before.
        super::par::map(&entering, |&(module, hash)| {
            Artifact::open(&artifacts, hash).and_then(|a| a.verify()).unwrap_or_else(|e| panic!("{module}: {e}"));
        });
        let replace = |name: &str, bytes: &[u8]| {
            let staging = dir.join(format!("{name}.tmp"));
            std::fs::write(&staging, bytes).unwrap_or_else(|e| panic!("{}: {e}", staging.display()));
            std::fs::rename(&staging, dir.join(name)).unwrap_or_else(|e| panic!("{}: {e}", dir.join(name).display()));
        };
        let total = base.modules.len() + modules.len();
        if total >= 16 {
            let extra = super::par::map(modules, |(module, hash)| {
                let path = crate::artifact::path(&artifacts, hash);
                let (header, directory) = Artifact::header(&path).unwrap_or_else(|e| panic!("{module}: {e}"));
                assert_eq!(header.module, *module, "{}: modules.txt names {module} for artifact {}", dir.display(), crate::artifact::hex(hash));
                SetIndexEntry { hash: *hash, header, directory }
            });
            let mut entries = Vec::with_capacity(total);
            for m in &base.modules {
                entries.push(SetIndexEntry { hash: m.hash, header: m.header.clone(), directory: m.directory.clone() });
            }
            entries.extend(extra);
            let idx = SetIndex {
                version: SET_INDEX_VERSION,
                toolchain: crate::artifact::toolchain(),
                manifest_hash: *blake3::hash(manifest.as_bytes()).as_bytes(),
                modules: entries,
            };
            let _ = try_write_set_index(&dir.join(SET_INDEX), &idx);
        }
        replace("head.jsonl", &std::fs::read(head).unwrap_or_else(|e| panic!("{}: {e}", head.display())));
        replace(BUILTIN_PARSER, &std::fs::read(base.dir.join(BUILTIN_PARSER)).expect("the base's builtin parser state"));
        replace("format", format.as_bytes());
        replace("modules.txt", manifest.as_bytes());
        let stale: Vec<&PathBuf> = present.iter().filter(|p| !named.contains(*p)).collect();
        super::par::map(&stale, |p| std::fs::remove_file(p).unwrap_or_else(|e| panic!("{}: {e}", p.display())));
    }
}

/// The artifact `from` at `to` in a set's store: a hard link on the same filesystem, a copy across filesystems (a set
/// built in a job's scratch over one in the shared data).
fn link_artifact(from: &Path, to: &Path) {
    match std::fs::hard_link(from, to) {
        Ok(()) => {}
        Err(e) if e.kind() == std::io::ErrorKind::CrossesDevices => {
            std::fs::copy(from, to).unwrap_or_else(|e| panic!("{}: {e}", to.display()));
        }
        Err(e) => panic!("{}: {e}", to.display()),
    }
}

/// `deps-set OUT BASE SET`: the dependency set SET of the build in OUT and its own dependency set BASE: BASE's modules,
/// then each module the build made (built or stood in) in build order, with BASE's `head.jsonl`. Every module of the
/// build has an artifact; one without (a blocked module) fails, naming it.
/// Whether `dir`, a complete toolchain set, has the programs it ships beside its artifacts (its bin/, the layout
/// bench/remote/cadical.sh makes and `leapmeta-key.py dir` keys): bin/cadical, which bv_decide runs beside the
/// runtime's `IO.appPath` (bin/lean). `Err`: what to do about a set without them.
pub fn toolchain_programs(dir: &Path) -> Result<(), String> {
    if dir.join("bin/cadical").is_file() { return Ok(()); }
    Err(format!("{}: the toolchain set has no bin/cadical: refresh it (bench/remote/leap-refresh.sh), or add its programs \
        with bench/remote/cadical.sh SET PREVIOUS", dir.display()))
}

pub fn from_build(out: &Path, base: &Path, set: &Path) {
    let base = DependencySet::load(base);
    let rows = std::fs::read_to_string(out.join("status.jsonl")).unwrap_or_else(|e| panic!("{}: {e}", out.join("status.jsonl").display()));
    let mut modules = Vec::new();
    let mut missing = Vec::new();
    for line in rows.lines() {
        let row: serde_json::Value = serde_json::from_str(line).expect("a status row");
        let module = row["module"].as_str().expect("a status row's module").to_string();
        match row["artifact"].as_str() {
            Some(hash) => modules.push((module, crate::artifact::of_hex(hash).unwrap_or_else(|e| panic!("{e}")))),
            None => missing.push(module),
        }
    }
    assert!(missing.is_empty(), "{} has no artifact for {} module(s): {}", out.display(), missing.len(), missing.join(", "));
    DependencySet::write(set, &base, &out.join("artifacts"), &modules, &base.dir.join("head.jsonl"));
}

/// `deps-empty HEAD PARSE SET`: the empty dependency set SET, of a build whose modules import nothing outside it (Lean
/// core's first), with HEAD as its `head.jsonl` and the builtin state of the parser export PARSE.
pub fn empty(head: &Path, parse: &Path, set: &Path) {
    std::fs::create_dir_all(set.join("artifacts")).expect("create the dependency set");
    std::fs::write(set.join("modules.txt"), "").expect("write the dependency set's modules.txt");
    std::fs::copy(head, set.join("head.jsonl")).expect("copy head.jsonl");
    let export = std::fs::read_to_string(parse).unwrap_or_else(|e| panic!("{}: {e}", parse.display()));
    let builtin = export.lines().next().filter(|l| l.starts_with(r#"{"builtin":"#)).unwrap_or_else(|| panic!("{}: no builtin state", parse.display()));
    std::fs::write(set.join(BUILTIN_PARSER), format!("{builtin}\n")).expect("write the builtin parser state");
    std::fs::write(set.join("format"), format!("{}\n", crate::artifact::hex(&crate::artifact::toolchain()))).expect("write the dependency set's format");
}

/// The part of a set module's data ([`ModuleData`]) a build reads at startup: its auxiliary renaming, its recursion
/// metadata and whether it is a module of the module system. The rest of its JSON is skipped, not built.
#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct SetModuleData {
    pub(crate) renames: Vec<(serde_json::Value, serde_json::Value)>,
    pub(crate) recursion: serde_json::Value,
    visibility: SetVisibility,
}

#[derive(serde::Serialize, serde::Deserialize)]
struct SetVisibility {
    module: bool,
}

impl SetModuleData {
    pub(crate) fn is_module(&self) -> bool {
        self.visibility.module
    }
}

/// Each module's renames of stock's auxiliary declarations to its own (`data`, its module data's checked pairs), in build
/// order: stock data that names a set module's declarations (the parser export's builtin state, `head.jsonl`, stock's
/// terms and records of the modules over the set) names stock's.
pub(crate) fn renames(data: &[SetModuleData], names: &mut crate::name::Names) -> Vec<Vec<(crate::name::Name, crate::name::Name)>> {
    data.iter().map(|d| d.renames.iter().map(|(stock, ours)| (crate::info::name(names, stock), crate::info::name(names, ours))).collect()).collect()
}

pub(super) fn is_toolchain_module(name: &str) -> bool {
    matches!(name, "Init" | "Std" | "Lean" | "Lake")
        || name.starts_with("Init.")
        || name.starts_with("Std.")
        || name.starts_with("Lean.")
        || name.starts_with("Lake.")
}

/// Find the largest non-toolchain prefix length `i` (after `Lean`) where a subsequent module was
/// built over `modules[..i]` (its `base` equals the BLAKE3 hash of `0..i`), stopping at
/// `stop_at` (inclusive of checking `stop_at`'s own `base`, if provided).
pub(super) fn find_base_split<'a>(
    modules: impl IntoIterator<Item = (&'a str, Hash, Hash)>,
    stop_at: Option<&str>,
) -> Option<usize> {
    let mut split: Option<usize> = None;
    let mut seen_lean = false;
    let mut hasher = blake3::Hasher::new();
    for (i, (module, hash, base)) in modules.into_iter().enumerate() {
        let prefix_hash: Hash = *hasher.finalize().as_bytes();
        if i > 0 && seen_lean && !is_toolchain_module(module) && base == prefix_hash {
            split = Some(i);
        }
        if stop_at.is_some_and(|t| module == t) {
            break;
        }
        if module == "Lean" {
            seen_lean = true;
        }
        hasher.update(&hash);
    }
    split
}
