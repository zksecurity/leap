//! A workspace's build plans (`leap build`'s resolver run, `LakeOptions`' `plan`), cached in `.lake/leap/plans` with
//! what the resolver observed outside its process (`lean_rt::prims::io::Observed`): the files it read, the directories
//! it listed, the paths whose metadata it read or resolved, the environment variables it read and the processes it
//! started. An entry serves a later run of the same [`key`] while each of those observations gives what it gave right
//! after the run that made the entry ([`Snapshot`]); the key covers what the resolver is given: its build, the
//! binary that runs it (its build identity and path), the workspace's directory, the toolchain's installation and the
//! targets.
//!
//! The resolver reads a workspace module's source for its header alone (`LakeOptions`' `visit`, `Lean.parseImports'`),
//! which the plan records: the snapshot holds that header, so that an edit below a module's header keeps the plan. A
//! process's output is the resolver's input too: the snapshot holds the exit status and output of Git's queries of a
//! repository ([`is_query`]), which a lookup runs again; a run that started any other process is not cached.
//!
//! A read file whose size, modification time and inode are those the snapshot recorded ([`Stamp`]) holds what it held
//! then, as Lake's and Git's checks of a file take it, unless it was modified within [`RACY`] of the snapshot, when a
//! later write in the same clock tick could keep its time: a lookup reads only the files whose stamps differ.
use super::plan::Plan;
use lean_rt::prims::io::{Observed, Spawn};
use serde::{Deserialize, Serialize};
use std::collections::HashSet;
use std::path::{Path, PathBuf};

/// How many entries a workspace keeps: the most recently used.
const KEEP: usize = 8;

/// The key of the plan of `targets` the resolver `resolver` (its set's directory, named by its key) makes run by this
/// binary as `app` in the workspace `dir` with the toolchain installed at `prefix`.
pub fn key(resolver: &Path, app: &Path, dir: &Path, prefix: &Path, targets: &[String]) -> String {
    let mut h = blake3::Hasher::new();
    h.update(env!("LEAP_BUILD_ID").as_bytes());
    for part in [resolver.as_os_str(), app.as_os_str(), dir.as_os_str(), prefix.as_os_str()] {
        h.update(part.as_encoded_bytes()).update(b"\0");
    }
    for t in targets {
        h.update(t.as_bytes()).update(b"\0");
    }
    h.finalize().to_hex()[..32].to_owned()
}

/// How long before a snapshot a file's modification makes its stamp ([`Stamp`]) no evidence of its contents, in
/// nanoseconds.
const RACY: i64 = 2_000_000_000;

/// A file's size, modification time (nanoseconds since the epoch) and device and inode numbers.
#[derive(Serialize, Deserialize, PartialEq, Debug, Clone, Copy)]
pub(crate) struct Stamp {
    len: u64,
    modified: i64,
    dev: u64,
    ino: u64,
}

impl Stamp {
    /// Whether the stamp, taken at `taken` (nanoseconds since the epoch), is evidence of its file's contents: the file
    /// was modified before [`RACY`] of it.
    pub(crate) fn settled(&self, taken: i64) -> bool {
        self.modified < taken - RACY
    }
}

pub(crate) fn stamp(path: &Path) -> Option<Stamp> {
    use std::os::unix::fs::MetadataExt;
    let m = std::fs::metadata(path).ok()?;
    Some(Stamp { len: m.len(), modified: m.mtime() * 1_000_000_000 + m.mtime_nsec(), dev: m.dev(), ino: m.ino() })
}

/// The current time in nanoseconds since the epoch.
pub(crate) fn now() -> i64 {
    let t = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).expect("a time after the epoch");
    i64::try_from(t.as_nanos()).expect("a time before 2262")
}

/// What each observation of a resolver's run gives, in the order of its [`Observed`], with the read files' stamps
/// when it was taken (`taken`), which the comparison of two snapshots ([`Snapshot::same`]) leaves out.
#[derive(Serialize, Deserialize, Debug)]
pub struct Snapshot {
    taken: i64,
    stamps: Vec<Option<Stamp>>,
    read: Vec<Content>,
    /// The directory's entries, hashed in order of name, or none when it lists nothing.
    listed: Vec<Option<String>>,
    stat: Vec<Kind>,
    lstat: Vec<Kind>,
    real: Vec<Option<PathBuf>>,
    env: Vec<Option<String>>,
    /// Each query's exit status (none when it did not start or a signal ended it) and the hash of its output.
    spawned: Vec<(Option<i32>, String)>,
}

impl Snapshot {
    /// Whether each read file's stamp, the files there were, is evidence of its contents: modified before [`RACY`] of
    /// the snapshot.
    fn settled(&self) -> bool {
        self.stamps.iter().flatten().all(|s| s.settled(self.taken))
    }

    /// Whether the observations give the same in both.
    fn same(&self, other: &Snapshot) -> bool {
        self.read == other.read && self.listed == other.listed && self.stat == other.stat && self.lstat == other.lstat
            && self.real == other.real && self.env == other.env && self.spawned == other.spawned
    }
}

/// What a read file holds: its bytes' hash, the header of a workspace module's source, or no file's contents.
#[derive(Serialize, Deserialize, PartialEq, Debug, Clone)]
enum Content {
    Hash(String),
    Header(String),
    Kind(Kind),
}

#[derive(Serialize, Deserialize, PartialEq, Debug, Clone, Copy)]
enum Kind {
    Missing,
    File,
    Dir,
    Symlink,
    Other,
}

fn kind(m: std::io::Result<std::fs::Metadata>) -> Kind {
    match m {
        Err(_) => Kind::Missing,
        Ok(m) if m.is_file() => Kind::File,
        Ok(m) if m.is_dir() => Kind::Dir,
        Ok(m) if m.is_symlink() => Kind::Symlink,
        Ok(_) => Kind::Other,
    }
}

/// Whether the process `s` is a query of Git's that reads a repository and changes nothing: what the resolver runs
/// to compare a dependency's checkout with the manifest (Lake's `GitRepo`: its revision, its remote and whether its
/// working tree differs from it).
fn is_query(s: &Spawn) -> bool {
    let args: Vec<&str> = s.args.iter().map(String::as_str).collect();
    s.cmd == "git" && match args.as_slice() {
        ["rev-parse", ..] | ["remote", "get-url", ..] => true,
        ["diff", "--exit-code", rest @ ..] => !rest.iter().any(|a| a.starts_with("--output")),
        _ => false,
    }
}

/// Query `s` run again as the resolver ran it: its exit status and the hash of its output.
fn run_query(s: &Spawn) -> (Option<i32>, String) {
    let mut c = std::process::Command::new(&s.cmd);
    c.args(&s.args).current_dir(&s.cwd).stdin(std::process::Stdio::null()).stderr(std::process::Stdio::null());
    if !s.inherit_env {
        c.env_clear();
    }
    for (name, value) in &s.env {
        match value {
            Some(v) => c.env(name, v),
            None => c.env_remove(name),
        };
    }
    match c.output() {
        Ok(out) => (out.status.code(), blake3::hash(&out.stdout).to_hex().to_string()),
        Err(_) => (None, String::new()),
    }
}

/// What the observations `o` of a run that made `plan` give now, the environment variables of `given` (those the run
/// is given, not this process's) by their value there; none when the run started a process other than a query
/// ([`is_query`]).
pub fn snapshot(o: &Observed, plan: &Plan, recorded: Option<&Snapshot>, given: &[(&str, String)]) -> Option<Snapshot> {
    snapshot_with(o, &plan.modules.iter().map(|m| m.file.as_path()).collect(), recorded, given)
}

/// What the observations `o` give now, the files of `sources` by their headers; none when the run started a process
/// other than a query. A read file whose stamp is the one `recorded` holds, from before [`RACY`] of it, holds what
/// `recorded` says.
fn snapshot_with(o: &Observed, sources: &HashSet<&Path>, recorded: Option<&Snapshot>, given: &[(&str, String)]) -> Option<Snapshot> {
    if !o.spawned.iter().all(is_query) {
        return None;
    }
    let taken = now();
    let reads: Vec<(usize, &PathBuf)> = o.read.iter().enumerate().collect();
    let (stamps, read): (Vec<_>, Vec<_>) = super::par::map(&reads, |&(i, path)| {
        let stamp = stamp(path);
        let kept = recorded.zip(stamp).and_then(|(r, s)| {
            (r.stamps.get(i) == Some(&Some(s)) && s.settled(r.taken)).then(|| r.read[i].clone())
        });
        let content = kept.unwrap_or_else(|| match std::fs::read(path) {
            Ok(bytes) if std::fs::canonicalize(path).is_ok_and(|c| sources.contains(c.as_path())) =>
                Content::Header(format!("{:?}", std::str::from_utf8(&bytes).map(super::plan::parse_imports))),
            Ok(bytes) => Content::Hash(blake3::hash(&bytes).to_hex().to_string()),
            Err(_) => Content::Kind(kind(std::fs::metadata(path))),
        });
        (stamp, content)
    }).into_iter().unzip();
    let listed = o.listed.iter().map(|dir| {
        let mut names: Vec<_> = std::fs::read_dir(dir).ok()?.map(|e| e.map(|e| e.file_name())).collect::<Result<_, _>>().ok()?;
        names.sort();
        let mut h = blake3::Hasher::new();
        for n in names {
            h.update(n.as_encoded_bytes()).update(b"\0");
        }
        Some(h.finalize().to_hex().to_string())
    }).collect();
    Some(Snapshot {
        taken,
        stamps,
        read,
        listed,
        stat: super::par::map(&o.stat.iter().collect::<Vec<_>>(), |p| kind(std::fs::metadata(p))),
        lstat: super::par::map(&o.lstat.iter().collect::<Vec<_>>(), |p| kind(std::fs::symlink_metadata(p))),
        real: super::par::map(&o.real.iter().collect::<Vec<_>>(), |p| std::fs::canonicalize(p).ok()),
        env: o.env.iter().map(|n| given.iter().find(|(k, _)| k == n).map(|(_, v)| v.clone()).or_else(|| std::env::var(n).ok())).collect(),
        spawned: super::par::map(&o.spawned, run_query),
    })
}

/// The plan of entry `entry` (`plans/KEY`), when each of its observations still gives what it gave: written to the
/// file `plan`, as a run of the resolver writes it; `given` as for [`snapshot`].
pub fn lookup(entry: &Path, plan: &Path, given: &[(&str, String)]) -> Option<Plan> {
    let read = |name: &str| std::fs::read(entry.join(name)).ok();
    let observed: Observed = serde_json::from_slice(&read("observed.json")?).ok()?;
    let recorded: Snapshot = serde_json::from_slice(&read("snapshot.json")?).ok()?;
    let p = Plan::load(&entry.join("plan.json"));
    let now = snapshot(&observed, &p, Some(&recorded), given)?;
    if !now.same(&recorded) {
        return None;
    }
    // A snapshot with files modified close to it is read again until a later one's stamps hold.
    if !recorded.settled() {
        let staging = entry.join(format!("snapshot.json.tmp{}", std::process::id()));
        std::fs::write(&staging, serde_json::to_vec(&now).expect("a snapshot as JSON")).expect("write a plan's entry");
        std::fs::rename(&staging, entry.join("snapshot.json")).expect("write a plan's entry");
    }
    std::fs::copy(entry.join("plan.json"), plan).expect("copy the cached plan");
    // The entry's modification time is its last use.
    let _ = std::fs::File::open(entry).and_then(|f| f.set_modified(std::time::SystemTime::now()));
    Some(p)
}

/// Keep `plan`, which the file `file` holds, made by a run that observed `observed`, as the entry `entry`, unless the
/// run started a process other than a query; the entries beyond the [`KEEP`] most recently used go. Whether it kept it.
pub fn store(entry: &Path, file: &Path, plan: &Plan, observed: &Observed, given: &[(&str, String)]) -> bool {
    let Some(snapshot) = snapshot(observed, plan, None, given) else { return false };
    let plans = entry.parent().expect("the plans' directory");
    // Written beside its place and renamed into it, so that an entry exists only complete.
    let work = entry.with_extension(format!("tmp{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&work);
    std::fs::create_dir_all(&work).expect("create a plan's entry");
    std::fs::copy(file, work.join("plan.json")).expect("write a plan's entry");
    std::fs::write(work.join("observed.json"), serde_json::to_vec(observed).expect("observations as JSON")).expect("write a plan's entry");
    std::fs::write(work.join("snapshot.json"), serde_json::to_vec(&snapshot).expect("a snapshot as JSON")).expect("write a plan's entry");
    let _ = std::fs::remove_dir_all(entry);
    std::fs::rename(&work, entry).expect("place a plan's entry");
    let mut entries: Vec<(std::time::SystemTime, PathBuf)> = std::fs::read_dir(plans).expect("the plans' directory")
        .filter_map(|e| { let e = e.ok()?; Some((e.metadata().ok()?.modified().ok()?, e.path())) }).collect();
    entries.sort_by(|a, b| b.0.cmp(&a.0));
    for (_, old) in entries.into_iter().skip(KEEP) {
        let _ = std::fs::remove_dir_all(old);
    }
    true
}

/// Take what the observations of entry `entry` give now as what its plan was made from: after a file its run read
/// changed in a way that leaves its plan the same.
pub fn refresh(entry: &Path, given: &[(&str, String)]) {
    let read = |name: &str| std::fs::read(entry.join(name)).ok();
    let Some(observed) = read("observed.json").and_then(|b| serde_json::from_slice::<Observed>(&b).ok()) else { return };
    let Some(snapshot) = snapshot(&observed, &Plan::load(&entry.join("plan.json")), None, given) else { return };
    let staging = entry.join(format!("snapshot.json.tmp{}", std::process::id()));
    std::fs::write(&staging, serde_json::to_vec(&snapshot).expect("a snapshot as JSON")).expect("write a plan's entry");
    std::fs::rename(&staging, entry.join("snapshot.json")).expect("write a plan's entry");
}

/// The rows (a JSON object by module) of an entry `entry` of the resolver's `options` (`cli::lake_options`), and what
/// the runs that made them observed, when each observation still gives what it gave.
pub fn lookup_rows(entry: &Path, given: &[(&str, String)]) -> Option<(serde_json::Map<String, serde_json::Value>, Observed)> {
    let read = |name: &str| std::fs::read(entry.join(name)).ok();
    let observed: Observed = serde_json::from_slice(&read("observed.json")?).ok()?;
    let recorded: Snapshot = serde_json::from_slice(&read("snapshot.json")?).ok()?;
    if !snapshot_with(&observed, &HashSet::new(), Some(&recorded), given)?.same(&recorded) {
        return None;
    }
    Some((serde_json::from_slice(&read("rows.json")?).ok()?, observed))
}

/// Keep `rows`, made by runs that observed `observed`, as the entry `entry`, unless a run started a process other than
/// a query.
pub fn store_rows(entry: &Path, rows: &serde_json::Map<String, serde_json::Value>, observed: &Observed, given: &[(&str, String)]) {
    let Some(snapshot) = snapshot_with(observed, &HashSet::new(), None, given) else { return };
    // Written beside its place and renamed into it, so that an entry exists only complete.
    let work = entry.with_extension(format!("tmp{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&work);
    std::fs::create_dir_all(&work).expect("create an options entry");
    std::fs::write(work.join("rows.json"), serde_json::to_vec(rows).expect("rows as JSON")).expect("write an options entry");
    std::fs::write(work.join("observed.json"), serde_json::to_vec(observed).expect("observations as JSON")).expect("write an options entry");
    std::fs::write(work.join("snapshot.json"), serde_json::to_vec(&snapshot).expect("a snapshot as JSON")).expect("write an options entry");
    let _ = std::fs::remove_dir_all(entry);
    std::fs::rename(&work, entry).expect("place an options entry");
}

/// Add what `more` observed to `o`: its observations, and the processes it started that `o` has not.
pub fn merge(o: &mut Observed, more: Observed) {
    o.read.extend(more.read);
    o.listed.extend(more.listed);
    o.stat.extend(more.stat);
    o.lstat.extend(more.lstat);
    o.real.extend(more.real);
    o.env.extend(more.env);
    for s in more.spawned {
        if !o.spawned.contains(&s) { o.spawned.push(s); }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A directory of its own for test `name`, removed when dropped.
    struct Dir(PathBuf);
    impl Dir {
        fn new(name: &str) -> Dir {
            let d = std::env::temp_dir().join(format!("leap-plan-cache-{name}-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&d);
            std::fs::create_dir_all(&d).unwrap();
            Dir(d)
        }
        fn path(&self) -> &Path { &self.0 }
    }
    impl Drop for Dir {
        fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
    }

    fn plan(dir: &Path) -> Plan {
        let file = std::fs::canonicalize(dir.join("A.lean")).unwrap();
        let json = serde_json::json!({"root": "r", "targets": [], "env": [], "natives": [], "modules": [{"name": "A", "file": file, "package": "r",
            "module": false, "imports": [], "settings": [], "precompile": false}]});
        serde_json::from_str(&json.to_string()).unwrap()
    }

    /// A variable the run is given is observed by the value it is given, not this process's: a build, which sets the
    /// resolver's githash in its own environment, and the language server, which gives it to the run, read one entry.
    #[test]
    fn snapshot_reads_a_given_variable_by_its_given_value() {
        let dir = Dir::new("given");
        let d = dir.path();
        std::fs::write(d.join("A.lean"), "def a := 1\n").unwrap();
        let mut o = Observed::default();
        o.env.insert("LEAP_PLAN_CACHE_TEST_GIVEN".into());
        let p = plan(d);
        let given = |v: &str| [("LEAP_PLAN_CACHE_TEST_GIVEN", v.to_string())];
        let base = snapshot(&o, &p, None, &given("leap-1")).unwrap();
        assert!(snapshot(&o, &p, Some(&base), &given("leap-1")).unwrap().same(&base), "the same given value");
        assert!(!snapshot(&o, &p, Some(&base), &given("leap-2")).unwrap().same(&base), "another given value");
        assert!(!snapshot(&o, &p, Some(&base), &[]).unwrap().same(&base), "not given, and unset in this process");
    }

    /// Each kind of observation of the file system and of processes, changed, changes the snapshot; an edit below a
    /// module's header does not. (Variables, which a test cannot set beside other threads, are plan-cache.sh's.)
    #[test]
    fn snapshot_follows_each_observation() {
        let dir = Dir::new("snapshot");
        let d = dir.path();
        std::fs::write(d.join("lakefile.lean"), "package r\n").unwrap();
        std::fs::write(d.join("A.lean"), "import B\ndef a := 1\n").unwrap();
        std::fs::create_dir(d.join("src")).unwrap();
        let mut o = Observed::default();
        o.read.extend([d.join("lakefile.lean"), d.join("A.lean"), d.join("manifest.json")]);
        o.listed.insert(d.join("src"));
        o.stat.insert(d.join("B.lean"));
        o.lstat.insert(d.join("link"));
        o.real.insert(d.join("C.lean"));
        o.spawned.push(Spawn { cmd: "git".into(), args: vec!["rev-parse".into(), "--is-inside-work-tree".into()], cwd: d.to_owned(),
            env: Vec::new(), inherit_env: true });
        let p = plan(d);
        let base = snapshot(&o, &p, None, &[]).unwrap();
        let same = |what: &str| assert!(snapshot(&o, &p, Some(&base), &[]).unwrap().same(&base), "{what}");
        let differs = |what: &str| assert!(!snapshot(&o, &p, Some(&base), &[]).unwrap().same(&base), "{what}");
        std::fs::write(d.join("A.lean"), "import B\ndef a := 2\n").unwrap();
        same("an edit below the header");
        let steps: Vec<(&str, Box<dyn Fn() + '_>, Box<dyn Fn() + '_>)> = vec![
            ("the lakefile", Box::new(|| std::fs::write(d.join("lakefile.lean"), "package s\n").unwrap()),
                Box::new(|| std::fs::write(d.join("lakefile.lean"), "package r\n").unwrap())),
            ("a module's header", Box::new(|| std::fs::write(d.join("A.lean"), "import B\nimport C\ndef a := 2\n").unwrap()),
                Box::new(|| std::fs::write(d.join("A.lean"), "import B\ndef a := 2\n").unwrap())),
            ("a missing file read", Box::new(|| std::fs::write(d.join("manifest.json"), "{}").unwrap()),
                Box::new(|| std::fs::remove_file(d.join("manifest.json")).unwrap())),
            ("a listing", Box::new(|| std::fs::write(d.join("src/New.lean"), "").unwrap()),
                Box::new(|| std::fs::remove_file(d.join("src/New.lean")).unwrap())),
            ("a stat", Box::new(|| std::fs::create_dir(d.join("B.lean")).unwrap()),
                Box::new(|| std::fs::remove_dir(d.join("B.lean")).unwrap())),
            ("an lstat", Box::new(|| std::os::unix::fs::symlink("A.lean", d.join("link")).unwrap()),
                Box::new(|| std::fs::remove_file(d.join("link")).unwrap())),
            ("a resolved path", Box::new(|| std::fs::write(d.join("C.lean"), "").unwrap()),
                Box::new(|| std::fs::remove_file(d.join("C.lean")).unwrap())),
            ("a query's output", Box::new(|| { std::process::Command::new("git").arg("init").arg("-q").arg(d).status().unwrap(); }),
                Box::new(|| std::fs::remove_dir_all(d.join(".git")).unwrap())),
        ];
        for (what, change, undo) in steps {
            change();
            differs(what);
            undo();
            same(what);
        }
        o.spawned.push(Spawn { cmd: "git".into(), args: vec!["fetch".into()], cwd: d.to_owned(), env: Vec::new(), inherit_env: true });
        assert!(snapshot(&o, &p, None, &[]).is_none(), "a run that starts a process other than a query");
    }

    /// The processes Lake starts to compare a dependency's checkout with the manifest are queries; others are not.
    #[test]
    fn lakes_git_queries() {
        let git = |args: &[&str]| Spawn { cmd: "git".into(), args: args.iter().map(|a| a.to_string()).collect(), cwd: "/".into(),
            env: Vec::new(), inherit_env: true };
        for args in [&["rev-parse", "--verify", "--end-of-options", "HEAD"][..], &["remote", "get-url", "origin"], &["diff", "--exit-code", "HEAD"]] {
            assert!(is_query(&git(args)), "{args:?}");
        }
        for args in [&["diff", "--exit-code", "--output=x", "HEAD"][..], &["fetch"], &["checkout", "--detach", "HEAD"], &["clone", "a", "b"]] {
            assert!(!is_query(&git(args)), "{args:?}");
        }
    }

    #[test]
    fn lookup_serves_an_entry_while_its_observations_hold() {
        let dir = Dir::new("lookup");
        let d = dir.path();
        std::fs::write(d.join("A.lean"), "def a := 1\n").unwrap();
        std::fs::write(d.join("lakefile.lean"), "package r\n").unwrap();
        let file = d.join("plan.json");
        let p = plan(d);
        std::fs::write(&file, serde_json::json!({"root": "r", "targets": [], "env": [], "natives": [], "modules": [{"name": "A",
            "file": p.modules[0].file, "package": "r", "module": false, "imports": [], "settings": [], "precompile": false}]}).to_string()).unwrap();
        let mut o = Observed::default();
        o.read.insert(d.join("lakefile.lean"));
        let entry = d.join("plans").join(key(d, d, d, d, &[]));
        std::fs::create_dir_all(entry.parent().unwrap()).unwrap();
        store(&entry, &file, &p, &o, &[]);
        std::fs::remove_file(&file).unwrap();
        assert!(lookup(&entry, &file, &[]).is_some());
        assert!(file.is_file(), "a hit writes the plan");
        std::fs::write(d.join("lakefile.lean"), "package s\n").unwrap();
        assert!(lookup(&entry, &file, &[]).is_none());
        assert_ne!(key(d, d, d, d, &[]), key(d, d, d, d, &["T".into()]), "the targets");
        assert_ne!(key(d, d, d, d, &[]), key(&d.join("other"), d, d, d, &[]), "the resolver, named by its set's key");
    }

    /// A read file whose stamp is the recorded one, from before the racy window, holds what the snapshot recorded
    /// without being read; one whose stamp differs is read.
    #[test]
    fn stamps_spare_unchanged_files() {
        let dir = Dir::new("stamps");
        let d = dir.path();
        std::fs::write(d.join("lakefile.lean"), "package r\n").unwrap();
        std::fs::write(d.join("A.lean"), "def a := 1\n").unwrap();
        let mut o = Observed::default();
        o.read.insert(d.join("lakefile.lean"));
        let p = plan(d);
        let mut recorded = snapshot(&o, &p, None, &[]).unwrap();
        recorded.read[0] = Content::Hash(String::from("recorded"));
        assert!(!snapshot(&o, &p, Some(&recorded), &[]).unwrap().same(&recorded), "a file modified within the racy window is read");
        recorded.taken += 2 * RACY;
        assert!(snapshot(&o, &p, Some(&recorded), &[]).unwrap().same(&recorded), "an unchanged stamp keeps what was recorded");
        std::fs::write(d.join("lakefile.lean"), "package rs\n").unwrap();
        assert!(!snapshot(&o, &p, Some(&recorded), &[]).unwrap().same(&recorded), "a changed stamp is read");
    }
}
