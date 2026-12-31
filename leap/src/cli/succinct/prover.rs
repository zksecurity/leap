//! Running vlean, and the proofs that a project keeps in `.lake/succinct`:
//!
//! - `proofs/NNNN.vlean`: what finished runs proved. Each file goes on from the one before it, and the first from the
//!   library, so that all of them are needed. The last one is the proof of everything.
//! - `proofs/hidden`: there once a zero-knowledge claim was made from them.
//! - `runs/NNNN.json`: what each run proved, from which sources and claims, without absolute paths.
//! - `unfinished/HEAD-EXPORT`: the work of a run that did not finish, which goes on when the same is proved again on top of
//!   the same proofs. Once there is a later proof, nobody can use it.
use super::graph::Found;
use super::machine::Machine;
use super::source::{Selection, of_vlean};
use super::{Refusal, Workspace, at, count, refuse, write_atomic};
use crate::elab::decl_places::{Component, FullName};
use serde::Deserialize;
use serde_json::Value;
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// The folder of leap's cache with vlean and the library.
pub(in crate::cli) const TOOLS: &str = "succinct";
/// The memory that vlean's largest step takes.
const MEMORY: u64 = 10 << 30;

pub(super) struct Tools {
    vlean: PathBuf,
    /// A published proof of Lean's and Mathlib's declarations, on which every project's proofs build.
    library: PathBuf,
    dir: PathBuf,
}

impl Tools {
    pub fn find() -> Result<Self, Refusal> {
        let dir = crate::elab::lean_meta::home_cache_dir().join(TOOLS).join(format!("v{}", lean_rt::patches::active().version));
        let tools = Tools { vlean: dir.join("vlean"), library: dir.join("Mathlib.vlean"), dir };
        for file in [&tools.vlean, &tools.library] {
            if !file.is_file() { return refuse("setup", format!("{} is missing. `leap succinct` needs vlean and its proof of Mathlib there, for this version of Lean.", file.display())); }
        }
        Ok(tools)
    }

    /// Run vlean with `args`, and give what it prints on stdout. Its messages go to `log`.
    fn run(&self, what: &str, args: &[&OsStr], log: &Path) -> Result<(bool, String), Refusal> {
        let out = log.with_extension("out");
        let create = |path: &Path| std::fs::File::create(path).map_err(at(path));
        let mut vlean = Command::new(&self.vlean);
        vlean.arg("--json").args(args).env("XDG_CACHE_HOME", self.dir.join("cache")).stdin(Stdio::null()).stdout(create(&out)?).stderr(create(log)?);
        super::super::prepare_managed_child(&mut vlean);
        let status = watch(vlean.spawn().map_err(at(&self.vlean))?, what).map_err(at(&self.vlean))?;
        Ok((status.success(), std::fs::read_to_string(&out).map_err(at(&out))?))
    }

    /// [`Self::run`] of something that has to succeed.
    fn must(&self, what: &str, args: &[&OsStr], log: &Path) -> Result<String, Refusal> {
        let (is_done, out) = self.run(what, args, log)?;
        if is_done { Ok(out) } else { Err(failure(what, log)) }
    }
}

/// Wait for `child`, which is doing `what`, and end it with this command. It has been prepared for that.
pub(super) fn watch(mut child: std::process::Child, what: &str) -> std::io::Result<std::process::ExitStatus> {
    let mut guard = super::super::ActiveChildGuard::arm(child.id());
    let (since, mut told) = (Instant::now(), 0);
    let status = loop {
        super::super::check_received_signal();
        if let Some(status) = child.try_wait()? { break status; }
        std::thread::sleep(Duration::from_millis(20));
        let minutes = since.elapsed().as_secs() / 60;
        if minutes > told { told = minutes; eprintln!("Still {what}, for {}.", count(minutes as usize, "minute")); }
    };
    guard.disarm();
    Ok(status)
}

/// What vlean says when an export has another definition of something that vlean has built in. It does so before it proves anything.
const OTHER_DEFINITION: &str = "reserved kernel name at another address";

pub(super) fn failure(what: &str, log: &Path) -> Refusal {
    let text = std::fs::read_to_string(log).unwrap_or_default();
    if text.contains(OTHER_DEFINITION) {
        return Refusal { code: "leanVersion", message: format!("vlean cannot prove this with Lean {}. The theorems, or their proofs, rest on a \
            definition that vlean has built in as it is in Lean 4.36, such as `Nat.gcd`, `String` or `autoParam`, and that is another one here. \
            Proofs by `omega` often do. If you selected several theorems, a dry run of each one shows which of them it is.", lean_rt::patches::active().version), names: Vec::new() };
    }
    let tail: Vec<&str> = text.lines().filter(|l| !l.trim().is_empty()).collect();
    let tail = tail[tail.len().saturating_sub(12)..].join("\n");
    Refusal { code: "prover", message: format!("vlean failed while {what}. The end of {}:\n{tail}", log.display()), names: Vec::new() }
}

/// A claim's text and what it says it proves. Only [`Claim::verified`] shows that it does.
pub(super) struct Claim {
    pub text: String,
    /// The theorems that it proves, in its order: vlean takes them by their places.
    pub openings: Vec<Opening>,
    /// Of a zero-knowledge claim: the theorems of the other claims in it, on which its proof builds.
    pub cited: Option<Vec<String>>,
}

#[derive(Clone)]
pub(super) struct Opening { pub name: String, pub address: String, pub axioms: Vec<String> }

/// The lines of vlean's files that leap reads.
#[derive(Deserialize)]
#[serde(tag = "k", rename_all = "lowercase")]
enum Line {
    Header { kind: String, after: Option<String> },
    Base { root: String },
    Opening { name: String, address: String },
    /// The start of a claim in a zero-knowledge claim. The last one is what that claims.
    Node {},
    Statement { name: String, address: String },
    Leaf { name: String, address: String, decl: Vec<(u32, Value, Value)> },
    #[serde(other)]
    Other,
}

/// The name of a theorem that vlean writes `text`.
fn full_name(text: &str) -> Result<FullName, Refusal> {
    of_vlean(text).ok_or_else(|| Refusal { code: "state", message: format!("`{text}` is not a name that vlean writes"), names: Vec::new() })
}

impl Claim {
    /// The names of its theorems.
    pub fn names(&self) -> Result<Vec<FullName>, Refusal> { self.openings.iter().map(|o| full_name(&o.name)).collect() }

    pub fn parse(text: String) -> Result<Claim, String> {
        let (mut openings, mut cited) = (Vec::new(), None);
        let mut is_claim = false;
        for line in text.lines() {
            match serde_json::from_str(line).map_err(|e| e.to_string())? {
                Line::Header { kind, .. } => is_claim = kind == "claim",
                Line::Opening { name, address } | Line::Statement { name, address } => openings.push(Opening { name, address, axioms: Vec::new() }),
                Line::Node {} => cited.get_or_insert_with(Vec::new).extend(std::mem::take(&mut openings).into_iter().map(|o| o.name)),
                _ => {}
            }
        }
        if is_claim { Ok(Claim { text, openings, cited }) } else { Err("it is no claim".into()) }
    }

    /// The claim `text`, once leap's own verifier has checked that it proves the theorems `names` with the hashes
    /// `addresses`, in this order, from Lean's standard axioms, and that it is a zero-knowledge claim if `is_sealed` and no other one.
    fn verified(text: String, names: &[String], addresses: &[String], is_sealed: bool) -> Result<Claim, Refusal> {
        use crate::claims::verifier::{Answer, check};
        let wrong = |why: String| Refusal { code: "prover", message: format!("vlean wrote a claim that leap does not accept: {why}"), names: Vec::new() };
        if text.len() as u64 > crate::claims::verifier::LONGEST { return refuse("prover", "the claim would be larger than leap reads. Select fewer theorems for one claim."); }
        let mut claim = Claim::parse(text).map_err(wrong)?;
        if claim.cited.is_some() != is_sealed { return Err(wrong(format!("it is {} zero-knowledge claim", if is_sealed { "no" } else { "a" }))); }
        let answer = check(claim.text.as_bytes(), &|| false).map_err(|e| wrong(format!("{e:?}")))?;
        let Answer::Openings(checked) = &*answer else { return Err(wrong(format!("{answer:?}"))) };
        if claim.openings.len() != names.len() || checked.len() != names.len() { return Err(wrong("it proves something else".into())); }
        for (k, (opening, checked)) in claim.openings.iter_mut().zip(checked).enumerate() {
            if checked.name != names[k] || opening.name != names[k] || opening.address != addresses[k] || checked.theorem.is_none() {
                return Err(wrong(format!("it is not for the theorem {}", names[k])));
            }
            if let Some(other) = checked.axioms.iter().find(|a| !crate::claims::STANDARD_AXIOMS.contains(&a.as_str())) { return Err(wrong(format!("{} uses the axiom {other}", names[k]))); }
            // In the order of a certificate.
            opening.axioms = crate::claims::STANDARD_AXIOMS.iter().filter(|a| checked.axioms.iter().any(|c| c == *a)).map(|a| (*a).to_owned()).collect();
            // Fewer would tell something about the proof.
            if is_sealed && opening.axioms.len() != crate::claims::STANDARD_AXIOMS.len() { return Err(wrong(format!("it does not permit all standard axioms for {}", names[k]))); }
        }
        Ok(claim)
    }
}

/// A project's proofs, which one command at a time works on.
pub(super) struct State {
    dir: PathBuf,
    /// The files of the finished proofs, from the first.
    layers: std::cell::RefCell<Vec<PathBuf>>,
    /// The root of the library, from which the first of them goes on.
    library: String,
    _lock: std::fs::File,
}

/// A declaration of the project's proofs, by what vlean shows for its name.
struct Leaf { label: String, address: String, is_theorem: bool }

/// A theorem that a run proved.
#[derive(Clone)]
pub(super) struct Proved { pub name: FullName, pub address: String }

impl Proved {
    /// Its name as vlean writes it.
    pub fn spelled(&self) -> Option<String> {
        let mut names = crate::name::Names::new();
        let n = self.name.0.iter().fold(crate::name::Name::ANON, |n, c| match c { Component::Str(s) => names.str(n, s), Component::Num(k) => names.num(n, *k) });
        crate::claims::spelled(&names, n)
    }
}

/// The roots that the publication `path` goes on from, if it goes on from another one, and ends at.
fn roots(path: &Path) -> Result<(Option<String>, String), Refusal> {
    use std::io::BufRead;
    let mut lines = std::io::BufReader::new(std::fs::File::open(path).map_err(at(path))?).lines();
    let mut next = || lines.next().and_then(Result::ok).and_then(|l| serde_json::from_str::<Line>(&l).ok());
    match (next(), next()) {
        (Some(Line::Header { kind, after: Some(after) }), second) if kind == "publication" => Ok((if let Some(Line::Base { root }) = second { Some(root) } else { None }, after)),
        _ => refuse("state", format!("{} is damaged.{AWAY}", path.display())),
    }
}

/// What helps when the state is broken.
const AWAY: &str = " Move `.lake/succinct` away. The next run takes in the project's claims and proves the rest again.";

impl State {
    pub fn lock(workspace: &Path, tools: &Tools) -> Result<State, Refusal> {
        use std::io::{Read, Seek, Write};
        let dir = workspace.join(".lake/succinct");
        // Files are replaced and deleted in these, so they must not be somewhere else.
        for part in ["", "proofs", "runs", "unfinished", "lock"] {
            let path = if part.is_empty() { dir.clone() } else { dir.join(part) };
            if path.is_symlink() { return refuse("state", format!("{} is a link. It has to be in the project's `.lake`. Remove the link.", path.display())); }
        }
        std::fs::create_dir_all(dir.join("proofs")).map_err(at(&dir))?;
        let path = dir.join("lock");
        let mut lock = std::fs::File::options().read(true).write(true).create(true).truncate(false).open(&path).map_err(at(&path))?;
        if lock.try_lock().is_err() {
            let mut pid = String::new();
            let _ = lock.read_to_string(&mut pid);
            return refuse("busy", format!("another `leap succinct` is running in this project (process {}). Wait for it to finish.", pid.trim()));
        }
        let written = lock.set_len(0).and_then(|()| lock.rewind()).and_then(|()| write!(lock, "{}", std::process::id()));
        written.map_err(at(&path))?;
        let layers = Self::finished(&dir.join("proofs"), tools)?;
        Ok(State { dir, layers: layers.into(), library: roots(&tools.library)?.1, _lock: lock })
    }

    /// The finished proofs in `folder`, each of which has to go on from the one before.
    fn finished(folder: &Path, tools: &Tools) -> Result<Vec<PathBuf>, Refusal> {
        let mut layers = Vec::new();
        for entry in std::fs::read_dir(folder).map_err(at(folder))? {
            let path = entry.map_err(at(folder))?.path();
            if path.extension().is_some_and(|e| e == "vlean") { layers.push(path); }
        }
        layers.sort();
        if layers.is_empty() { return Ok(layers); }
        let mut before = roots(&tools.library)?.1;
        for (k, layer) in layers.iter().enumerate() {
            let expected = Self::layer(folder, k + 1);
            if *layer != expected { return refuse("state", format!("{} is missing, and later proofs need it.{AWAY}", expected.display())); }
            let (base, after) = roots(layer)?;
            if base.as_ref() != Some(&before) {
                let from = if k == 0 { &tools.library } else { &layers[k - 1] };
                return refuse("state", format!("{} does not go on from {}.{AWAY}", layer.display(), from.display()));
            }
            before = after;
        }
        Ok(layers)
    }

    fn layer(folder: &Path, number: usize) -> PathBuf { folder.join(format!("{number:04}.vlean")) }

    /// The proof of everything proved so far, where the next one goes on.
    fn head(&self) -> Option<PathBuf> { self.layers.borrow().last().cloned() }

    /// Keep the finished proof `from` as the last one.
    fn add(&self, from: &Path) -> Result<PathBuf, Refusal> {
        let to = Self::layer(&self.dir.join("proofs"), self.layers.borrow().len() + 1);
        std::fs::rename(from, &to).map_err(at(&to))?;
        self.layers.borrow_mut().push(to.clone());
        Ok(to)
    }

    /// The declarations of the finished proofs and of `more`.
    fn leaves(&self, more: Option<&Path>) -> Result<Vec<Leaf>, Refusal> {
        /// Of the hash of a theorem, in `decl`.
        const THEOREM: u32 = 50;
        let mut leaves = Vec::new();
        for layer in self.layers.borrow().iter().map(PathBuf::as_path).chain(more) {
            for line in std::fs::read_to_string(layer).map_err(at(layer))?.lines().filter(|l| l.starts_with("{\"k\":\"leaf\"")) {
                let Ok(Line::Leaf { name, address, decl }) = serde_json::from_str(line) else { return refuse("state", format!("{} is damaged.{AWAY}", layer.display())) };
                leaves.push(Leaf { label: name, address, is_theorem: decl.first().is_some_and(|d| d.0 == THEOREM) });
            }
        }
        Ok(leaves)
    }

    /// Whether a zero-knowledge claim was made from the finished proofs. An ordinary claim has a hash of all of them, and would show
    /// something of what that one hides.
    pub fn is_hidden(&self) -> Result<bool, Refusal> {
        let path = self.dir.join("proofs").join(HIDDEN);
        match path.symlink_metadata() {
            Ok(_) => Ok(true),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
            Err(e) => Err(at(&path)(e)),
        }
    }

    /// From now on, make no ordinary claim from the finished proofs, nor from any that go on from them. This is on the disk before
    /// anything that relies on it.
    pub fn hide(&self) -> Result<(), Refusal> {
        use std::io::Write;
        if self.is_hidden()? { return Ok(()); }
        let folder = self.dir.join("proofs");
        let path = folder.join(HIDDEN);
        let written = super::super::publish_file(&path, |new| {
            let mut file = std::fs::File::create_new(new)?;
            writeln!(file, "{}", self.layers.borrow().len())?;
            file.sync_all()
        });
        written.and_then(|()| std::fs::File::open(&folder)?.sync_all()).map_err(at(&path))
    }

    /// Whether there are finished proofs that ordinary claims could be made from, now or before they were hidden.
    pub fn was_open(&self) -> Result<bool, Refusal> {
        if !self.is_hidden()? { return Ok(!self.layers.borrow().is_empty()); }
        let path = self.dir.join("proofs").join(HIDDEN);
        Ok(std::fs::read_to_string(&path).map_err(at(&path))?.trim() != "0")
    }

    /// The records of the runs, from the last.
    fn records(&self) -> Result<Vec<Record>, Refusal> {
        let folder = self.dir.join("runs");
        let mut paths: Vec<PathBuf> = std::fs::read_dir(&folder).into_iter().flatten().flatten().map(|e| e.path()).filter(|p| p.extension().is_some_and(|e| e == "json")).collect();
        paths.sort();
        paths.iter().rev().map(|path| {
            let text = std::fs::read_to_string(path).map_err(at(path))?;
            serde_json::from_str(&text).ok().filter(|r: &Record| r.version == RECORD_VERSION)
                .ok_or_else(|| Refusal { code: "state", message: format!("{} is damaged, or of another version of leap.{AWAY}", path.display()), names: Vec::new() })
        }).collect()
    }

    /// The theorems that go by the name `wanted`, whole or as in a source: each with the statement that was proved last, and
    /// how many statements the project has proved under it. Selected theorems are in the records of the runs. Others are only
    /// in the proofs, where a claim of them tells the whole name.
    pub fn proved(&self, tools: &Tools, wanted: &FullName) -> Result<Vec<(Proved, usize)>, Refusal> {
        let mut all: Vec<Proved> = Vec::new();
        for record in self.records()? {
            for t in record.theorems { all.push(Proved { name: full_name(&t.name)?, address: t.statement }); }
        }
        // A theorem that was proved with hypotheses goes by the name of the one that it is for.
        let given = FullName([&*wanted.0, &[Component::Str(super::implication::GIVEN.into())]].concat());
        let is_wanted = |name: &FullName| [wanted, &given].into_iter().any(|w| name == w || name.user() == *w);
        all.retain(|t| is_wanted(&t.name));
        if all.is_empty() {
            let labels = [wanted, &given].map(|w| (w.unquoted(), format!(".{}", w.unquoted())));
            let mut candidates: Vec<String> = self.leaves(None)?.into_iter().rev().filter(|l| l.is_theorem && labels.iter().any(|(label, end)| l.label == *label || l.label.ends_with(end))).map(|l| l.address).collect();
            let mut seen = std::collections::HashSet::new();
            candidates.retain(|a| seen.insert(a.clone()));
            if let Some(head) = self.head().filter(|_| !candidates.is_empty()) {
                for o in Claim::parse(self.raw_claim(tools, &head, &[], &candidates, None)?).unwrap_or(Claim { text: String::new(), openings: Vec::new(), cited: None }).openings {
                    let name = full_name(&o.name)?;
                    if is_wanted(&name) { all.push(Proved { name, address: o.address }); }
                }
            }
        }
        let mut found: Vec<(Proved, usize)> = Vec::new();
        for t in &all {
            if found.iter().any(|(f, _)| f.name == t.name) { continue; }
            let statements: std::collections::HashSet<&String> = all.iter().filter(|o| o.name == t.name).map(|o| &o.address).collect();
            found.push((t.clone(), statements.len()));
        }
        if found.iter().any(|(t, _)| t.name == *wanted || t.name.user() == *wanted) { found.retain(|(t, _)| t.name != given && t.name.user() != given); }
        Ok(found)
    }

    /// The root of the library.
    pub fn library(&self) -> &str { &self.library }

    fn unfinished(&self) -> PathBuf { self.dir.join("unfinished") }

    /// Where the kernel export of a run goes.
    pub fn export_file(&self) -> PathBuf {
        let dir = self.unfinished();
        let _ = std::fs::create_dir_all(&dir);
        dir.join(EXPORT)
    }

    /// The options that tell vlean of the proofs that others go on from.
    fn bases(&self, tools: &Tools) -> Vec<PathBuf> { std::iter::once(tools.library.clone()).chain(self.layers.borrow().iter().cloned()).collect() }

    /// The text of the claim that vlean makes of the statements `addresses` in `publication`, which goes on from the finished
    /// proofs and `more`. With `sealed`, it is a zero-knowledge claim, with the claims of those files that its proof assumes.
    fn raw_claim(&self, tools: &Tools, publication: &Path, more: &[PathBuf], addresses: &[String], sealed: Option<&[Taken]>) -> Result<String, Refusal> {
        let dir = self.unfinished().join(OPEN);
        std::fs::create_dir_all(&dir).map_err(at(&dir))?;
        let (file, log) = (dir.join("new.vclaim"), dir.join("open.log"));
        let selectors: Vec<String> = addresses.iter().map(|a| format!("address={a}")).collect();
        let mut args = vec![if sealed.is_some() { "seal" } else { "open" }.as_ref(), publication.as_os_str()];
        args.extend(selectors.iter().map(|s| s.as_ref() as &OsStr));
        // The claim permits all of them, and so does not tell which ones the proofs use.
        let axioms = crate::claims::STANDARD_AXIOMS.join(",");
        if let Some(taken) = sealed {
            args.extend::<[&OsStr; 2]>(["--axioms".as_ref(), axioms.as_ref()]);
            for claim in taken.iter().filter(|t| t.is_sealed) { args.extend(["--with".as_ref(), claim.file.as_os_str()]); }
        }
        let bases = self.bases(tools);
        for base in bases.iter().chain(more) { args.extend(["--base".as_ref(), base.as_os_str()]); }
        args.extend(["-o".as_ref(), file.as_os_str()]);
        tools.must("writing the claim", &args, &log)?;
        let text = std::fs::read_to_string(&file).map_err(at(&file))?;
        std::fs::remove_dir_all(&dir).map_err(at(&dir))?;
        Ok(text)
    }

    /// The claim of the theorems `names`, whose statements have the hashes `addresses`, from the last proof. With
    /// `is_sealed`, it is a zero-knowledge claim.
    pub fn open(&self, tools: &Tools, names: &[String], addresses: &[String], is_sealed: bool) -> Result<Claim, Refusal> {
        let Some(head) = self.head() else { return refuse("state", format!("the project's proofs are gone.{AWAY}")) };
        Claim::verified(self.raw_claim(tools, &head, &[], addresses, is_sealed.then_some(&[]))?, names, addresses, is_sealed)
    }

    /// The work of proving what `export` leaves to prove, whose theorems without proofs `claims` prove.
    pub fn job<'a>(&'a self, tools: &'a Tools, export: &'a Path, claims: &'a [(String, String)]) -> Result<Job<'a>, Refusal> {
        // Another export, claim or proof to go on from is another job.
        let mut hasher = blake3::Hasher::new();
        for (name, text) in claims { hasher.update(name.as_bytes()).update(&[0]).update(blake3::hash(text.as_bytes()).as_bytes()); }
        hasher.update(key(&[export, &tools.vlean])?.as_bytes());
        let dir = self.unfinished().join(format!("{}-{}", self.head_key()?, &hasher.finalize().to_hex()[..12]));
        std::fs::create_dir_all(&dir).map_err(at(&dir))?;
        Ok(Job { state: self, tools, export, claims, dir })
    }

    /// Record a run, whose proofs are finished.
    pub fn record(&self, publication: &Path, selection: &Selection, picked: &[(usize, usize)], found: &Found, addresses: &[String]) -> Result<(), Refusal> {
        let theorems = picked.iter().zip(&found.names).zip(addresses).map(|((&(file, _), name), address)| {
            let file = &selection.files[file];
            Selected { name: name.clone(), statement: address.clone(), module: file.module.clone(), source_sha256: file.sha256.clone() }
        }).collect();
        let claims = found.claims.iter().map(|(_, text)| blake3::hash(text.as_bytes()).to_hex().to_string()).collect();
        let proof = publication.strip_prefix(&self.dir).ok().map(|p| p.display().to_string());
        let record = Record { version: RECORD_VERSION, lean: lean_rt::patches::active().version.into(), proof, theorems, claims_blake3: claims };
        let last = self.dir.join("runs");
        let number = std::fs::read_dir(&last).into_iter().flatten().flatten().filter_map(|e| e.path().file_stem()?.to_str()?.parse::<u64>().ok()).max().unwrap_or(0) + 1;
        let path = last.join(format!("{number:04}.json"));
        write_atomic(&path, (serde_json::to_string_pretty(&record).expect("a record as JSON") + "\n").as_bytes()).map_err(at(&path))
    }

    /// Drop the work that no run can go on with: that of the job in `done`, and what is not on top of the last proof. Only what
    /// has a name that leap gives is dropped.
    fn drop_work(&self, done: &Path) -> Result<(), Refusal> {
        let (unfinished, head) = (self.unfinished(), self.head_key()?);
        for entry in std::fs::read_dir(&unfinished).map_err(at(&unfinished))? {
            let path = entry.map_err(at(&unfinished))?.path();
            let name = path.file_name().unwrap_or_default().to_string_lossy();
            let is_part = |part: &str| part.len() == 12 && part.bytes().all(|b| b.is_ascii_hexdigit());
            let job = name.split_once('-').filter(|(head, export)| is_part(head) && is_part(export));
            let is_done = path == done || job.is_some_and(|(of, _)| of != head) || name == EXPORT || name == OPEN;
            if !is_done { continue; }
            for line in super::machine::left_on_machines(&path) { eprintln!("{line}"); }
            if path.is_dir() && !path.is_symlink() { std::fs::remove_dir_all(&path) } else { std::fs::remove_file(&path) }.map_err(at(&path))?;
        }
        Ok(())
    }

    /// The proof to go on from in the name of a folder: the last one, or the library.
    fn head_key(&self) -> Result<String, Refusal> { self.head().map_or_else(|| Ok(self.library.chars().take(12).collect()), |head| key(&[&head])) }
}

/// The start of the hash of `files`.
fn key(files: &[&Path]) -> Result<String, Refusal> {
    let mut hasher = blake3::Hasher::new();
    for file in files { std::fs::File::open(file).and_then(|f| hasher.update_reader(f).map(|_| ())).map_err(at(file))?; }
    Ok(hasher.finalize().to_hex()[..12].to_owned())
}

/// In the folder of unfinished work: the last export, and where a claim is made.
const EXPORT: &str = "export.ndjson";
const OPEN: &str = "open";

/// The file among the finished proofs that says that they are hidden ([`State::is_hidden`]), and how many there were before. It goes
/// where they go.
const HIDDEN: &str = "hidden";

/// Of the records of runs.
const RECORD_VERSION: u32 = 1;

/// What a run proved, from which sources and claims.
#[derive(serde::Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Record {
    version: u32,
    lean: String,
    /// The proof of its theorems, in `.lake/succinct`. None when the library has them all.
    proof: Option<String>,
    theorems: Vec<Selected>,
    claims_blake3: Vec<String>,
}

#[derive(serde::Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Selected { name: String, statement: String, module: String, source_sha256: String }

pub(super) struct Job<'a> {
    state: &'a State,
    tools: &'a Tools,
    export: &'a Path,
    claims: &'a [(String, String)],
    /// Where its work is. Nothing of it is among the finished proofs before all is proved.
    dir: PathBuf,
}

/// A claim of the project, as it is, and the places in it of the theorems that a proof takes from it.
struct Taken {
    file: PathBuf,
    places: Vec<usize>,
    /// Their names.
    names: Vec<String>,
    /// Whether it is a zero-knowledge claim. Its proof cannot become a part of another one: that one assumes its theorems, and
    /// the claim made of that proves them by this one.
    is_sealed: bool,
}

/// What there is to prove.
pub(super) struct Plan {
    pub counts: super::Counts,
    /// The proof to go on from.
    from: PathBuf,
    /// The claims taken in for it. If there are any, it is not among the finished proofs yet.
    taken: Vec<Taken>,
}

impl Plan {
    /// Whether the proof assumes theorems of other claims.
    fn is_conditional(&self) -> bool { self.taken.iter().any(|t| t.is_sealed) }

    /// The theorems of zero-knowledge claims that the proof builds on.
    pub fn builds_on(&self) -> Vec<String> { self.taken.iter().filter(|t| t.is_sealed).flat_map(|t| t.names.iter().cloned()).collect() }
}

/// The proof of everything that a run is for.
pub(super) struct Proof {
    publication: PathBuf,
    /// The files that are not among the finished proofs yet, in their order.
    new: Vec<PathBuf>,
    /// If a machine made the extension: what to do when it is wrong.
    advice: Option<String>,
    /// Whether it assumes theorems of other claims. Then no later run goes on from it: what is proved there would assume them too.
    is_conditional: bool,
}

impl Proof {
    fn advise(&self, refusal: Refusal) -> Refusal {
        match &self.advice { Some(advice) => Refusal { message: format!("{}\n{advice}", refusal.message), ..refusal }, None => refusal }
    }
}

/// What vlean says about a plan.
#[derive(Deserialize)]
struct Inventory { covered: Vec<String>, skipped: Vec<String>, excluded: Vec<Exclusion> }
#[derive(Deserialize)]
struct Exclusion { members: Vec<String>, reason: String }

impl Job<'_> {
    fn log(&self, name: &str) -> PathBuf { self.dir.join(format!("{name}.log")) }

    /// The file with the names of the theorems that unfinished work is for.
    const FOR: &str = "theorems.txt";

    /// Tell of work that cannot go on once this run has a proof.
    fn tell_of_others(&self) {
        for entry in std::fs::read_dir(self.state.unfinished()).into_iter().flatten().flatten() {
            let Ok(theorems) = std::fs::read_to_string(entry.path().join(Self::FOR)) else { continue };
            if entry.path() != self.dir { eprintln!("An earlier run did not finish: {}. Its work is lost when this run has finished first.", theorems.trim_end().replace('\n', ", ")); }
        }
    }

    fn options(&self) -> Vec<std::ffi::OsString> {
        self.state.bases(self.tools).into_iter().flat_map(|b| ["--base".into(), b.into_os_string()]).collect()
    }

    /// The hashes of the statements of the theorems `names`, as the export has them.
    pub fn addresses(&self, names: &[String]) -> Result<Vec<String>, Refusal> {
        names.iter().map(|name| {
            #[derive(Deserialize)]
            struct Hashed { address: String }
            let args = ["hash".as_ref(), "--export".as_ref(), self.export.as_os_str(), "--".as_ref(), name.as_ref()];
            let out = self.tools.must(&format!("hashing the statement of {name}"), &args, &self.log("hash"))?;
            serde_json::from_str::<Hashed>(&out).map(|h| h.address).map_err(|e| Refusal { code: "prover", message: format!("vlean hash: {e}"), names: Vec::new() })
        }).collect()
    }

    /// Claims of the theorems without a proof that no finished proof has. Each theorem is taken from one of them, once: from one whose
    /// proof can become a part of the new one if there is such, and then from the one that permits the fewest axioms.
    fn new_claims(&self) -> Result<Vec<Taken>, Refusal> {
        let known: std::collections::HashSet<String> = self.state.leaves(None)?.into_iter().map(|leaf| leaf.address).collect();
        // The rank, the claim and the place in it, by address.
        let mut best: std::collections::BTreeMap<String, ((bool, usize), usize, usize)> = Default::default();
        let mut texts: Vec<&str> = self.claims.iter().map(|c| &*c.1).collect();
        texts.sort_unstable();
        texts.dedup();
        let (mut is_sealed, mut stated_names) = (Vec::new(), Vec::new());
        for (k, text) in texts.iter().enumerate() {
            let names: Vec<&String> = self.claims.iter().filter(|c| c.1 == *text).map(|c| &c.0).collect();
            let wrong = |why: String| Refusal { code: "claim", message: format!("the claim for {}: {why}", names[0]), names: names.iter().map(|n| (*n).clone()).collect() };
            let claim = Claim::parse((*text).to_owned()).map_err(wrong)?;
            let checked = crate::claims::verifier::check(text.as_bytes(), &|| false).map_err(|e| wrong(format!("{e:?}")))?;
            let crate::claims::verifier::Answer::Openings(checked) = &*checked else { return Err(wrong(format!("{checked:?}"))) };
            if checked.len() != claim.openings.len() { return Err(wrong("leap reads it otherwise than its verifier".into())); }
            is_sealed.push(claim.cited.is_some());
            stated_names.push(claim.openings.iter().map(|o| o.name.clone()).collect::<Vec<_>>());
            // A claim can prove several statements under one name. The export has one of them.
            let mut stated: std::collections::HashMap<&str, String> = Default::default();
            for &name in &names {
                if claim.openings.iter().filter(|o| o.name == *name).count() < 2 { continue; }
                stated.insert(name, self.addresses(std::slice::from_ref(name))?.swap_remove(0));
            }
            let is_meant = |o: &Opening| names.contains(&&o.name) && stated.get(&*o.name).is_none_or(|address| *address == o.address);
            for (place, (o, checked)) in claim.openings.iter().zip(checked).enumerate().filter(|(_, (o, _))| is_meant(o) && !known.contains(&o.address)) {
                let rank = (claim.cited.is_some(), checked.axioms.len());
                if best.get(&o.address).is_none_or(|b| rank < b.0) { best.insert(o.address.clone(), (rank, k, place)); }
            }
        }
        let mut taken = Vec::new();
        for (k, text) in texts.into_iter().enumerate() {
            let mut places: Vec<usize> = best.values().filter(|b| b.1 == k).map(|b| b.2).collect();
            if places.is_empty() { continue; }
            places.sort_unstable();
            let file = self.dir.join(format!("claim-{}.vclaim", k + 1));
            write_atomic(&file, text.as_bytes()).map_err(at(&file))?;
            let names = places.iter().map(|&place| stated_names[k][place].clone()).collect();
            taken.push(Taken { file, places, names, is_sealed: is_sealed[k] });
        }
        Ok(taken)
    }

    /// Find out what is new, and refuse what vlean cannot prove. Theorems that claims prove are put next to the finished
    /// proofs first.
    /// `needing` tells which of the selected theorems need some declarations, by what vlean shows for their names.
    pub fn plan(&self, shown: &[&str], needing: &dyn Fn(&std::collections::HashSet<&str>) -> Result<Vec<usize>, Refusal>) -> Result<Plan, Refusal> {
        // vlean's steps run in systemd scopes of their own, which this process's limits do not hold.
        let available = leap_sys::memory::machine_available_memory();
        if available < MEMORY {
            return refuse("memory", format!("vlean needs {} of available memory, also to plan, and this machine has {}.", super::format_bytes(MEMORY), super::format_bytes(available)));
        }
        let claims = self.new_claims()?;
        let mut from = self.state.head().unwrap_or_else(|| self.tools.library.clone());
        let attached = self.dir.join("attached.vlean");
        if !claims.is_empty() {
            if !attached.is_file() {
                eprintln!("Taking in {} for theorems that this project proves by claims.", count(claims.len(), "claim"));
                let mut args = vec!["attach".as_ref(), from.as_os_str()];
                let places: Vec<String> = claims.iter().map(|c| c.places.iter().map(usize::to_string).collect::<Vec<_>>().join(",")).collect();
                for (claim, places) in claims.iter().zip(&places) { args.extend(["--take".as_ref(), claim.file.as_os_str(), places.as_ref()]); }
                let work = self.dir.join("attach");
                args.extend(["--export".as_ref(), self.export.as_os_str(), "-o".as_ref(), attached.as_os_str(), "--work-dir".as_ref(), work.as_os_str()]);
                let options = self.options();
                args.extend(options.iter().map(|o| o.as_os_str()));
                self.tools.must("taking in claims", &args, &self.log("attach"))?;
            }
            from.clone_from(&attached);
        }
        let known: std::collections::HashSet<String> = self.state.leaves((!claims.is_empty()).then_some(&*attached))?.into_iter().map(|leaf| leaf.label).collect();
        let (work, options) = (self.dir.join("work"), self.options());
        let mut args = vec!["plan".as_ref(), self.export.as_os_str(), "--initial".as_ref(), from.as_os_str(), "--work-dir".as_ref(), work.as_os_str()];
        args.extend(options.iter().map(|o| o.as_os_str()));
        let log = self.log("plan");
        // vlean fails when there is nothing new, too, and says so in its report.
        let (_, out) = self.tools.run("planning", &args, &log)?;
        let Ok(plan) = serde_json::from_str::<Inventory>(&out) else { return Err(failure("planning", &log)) };
        if !plan.excluded.is_empty() {
            let members = plan.excluded.iter().flat_map(|e| e.members.iter().map(String::as_str)).collect();
            let needed: Vec<String> = needing(&members)?.into_iter().map(|k| shown[k].to_owned()).collect();
            let lines: Vec<String> = plan.excluded.iter().map(|e| format!("  {}: {}", e.members.join(", "), e.reason)).collect();
            return Err(Refusal { code: "unprovable", message: format!("vlean cannot prove these declarations:\n{}\nNeeded by: {}.", lines.join("\n"), needed.join(", ")), names: needed });
        }
        let earlier = plan.skipped.iter().filter(|n| known.contains(*n)).count();
        Ok(Plan { counts: super::Counts { library: plan.skipped.len() - earlier, earlier, new: plan.covered.len() }, from, taken: claims })
    }

    /// Prove what is new for the theorems `shown`, on `machine` if there is one.
    pub fn prove(&self, plan: &Plan, shown: &[&str], machine: Option<&Machine>) -> Result<Proof, Refusal> {
        let mut proof = Proof { publication: plan.from.clone(), new: Vec::new(), advice: None, is_conditional: plan.is_conditional() };
        if !plan.taken.is_empty() { proof.new.push(plan.from.clone()); }
        if plan.counts.new == 0 && plan.taken.is_empty() { return Ok(proof); }
        self.tell_of_others();
        let list = self.dir.join(Self::FOR);
        write_atomic(&list, (shown.join("\n") + "\n").as_bytes()).map_err(at(&list))?;
        if plan.counts.new == 0 { return Ok(proof); }
        let options = self.options();
        let extension = match machine {
            Some(machine) => {
                let extension = self.prove_on(machine, &plan.from)?;
                // It can have taken long, so it stays when a later step fails for another reason. Without the folder, the job also
                // has a new name on the machine, and gets nothing that is still there.
                let mut advice = vec![format!("The proof that came from the machine is kept. To have it proved again, delete {}.", self.dir.display())];
                advice.extend(super::machine::left_on_machines(&self.dir));
                proof.advice = Some(advice.join("\n"));
                extension
            }
            None => {
                let (work, extension) = (self.dir.join("work"), self.dir.join("new.vlean"));
                let mut args = vec!["prove".as_ref(), self.export.as_os_str(), "--initial".as_ref(), plan.from.as_os_str(), "--work-dir".as_ref(), work.as_os_str(), "-o".as_ref(), extension.as_os_str()];
                args.extend(options.iter().map(|o| o.as_os_str()));
                self.tools.must("proving", &args, &self.log("prove"))?;
                extension
            }
        };
        let (all, compose) = (self.dir.join("all.vlean"), self.dir.join("compose"));
        // vlean writes no file over another. There is one if an earlier run got no further than this.
        if all.exists() { std::fs::remove_file(&all).map_err(at(&all))?; }
        let mut args = vec!["aggregate".as_ref(), plan.from.as_os_str(), extension.as_os_str(), "-o".as_ref(), all.as_os_str(), "--work-dir".as_ref(), compose.as_os_str()];
        args.extend(options.iter().map(|o| o.as_os_str()));
        self.tools.must("putting the proofs together", &args, &self.log("aggregate")).map_err(|e| proof.advise(e))?;
        proof.new.push(all.clone());
        proof.publication = all;
        Ok(proof)
    }

    /// Have `machine` prove what is new on top of `from`. The extension, which is here once all of it has arrived. If it is here
    /// already, from whatever machine, none is asked, and work that one still has stays.
    fn prove_on(&self, machine: &Machine, from: &Path) -> Result<PathBuf, Refusal> {
        let extension = self.dir.join("gpu.vlean");
        if !extension.is_file() {
            let layers = self.state.layers.borrow();
            let bases: Vec<&Path> = layers.iter().map(PathBuf::as_path).filter(|layer| *layer != from).collect();
            machine.prove(&self.dir, self.export, Some(from).filter(|from| *from != self.tools.library), &bases, &extension)?;
            machine.forget(&self.dir)?;
        }
        Ok(extension)
    }

    /// The claim of the theorems `found` of `modules`, whose statements have the hashes `addresses`, from `proof`. leap's verifier
    /// and kernel have checked it. With `is_sealed`, it is a zero-knowledge claim.
    pub fn claim(&self, ws: &Workspace, modules: &[String], plan: &Plan, proof: &Proof, found: &Found, addresses: &[String], is_sealed: bool) -> Result<Claim, Refusal> {
        let text = self.state.raw_claim(self.tools, &proof.publication, &proof.new, addresses, is_sealed.then_some(&*plan.taken));
        let checked = text.and_then(|text| Claim::verified(text, &found.names, addresses, is_sealed)).and_then(|claim| self.check(ws, modules, &claim, &found.hypotheses).map(|()| claim));
        checked.map_err(|e| proof.advise(e))
    }

    /// Put `proof` among the finished ones, once its claim is checked: later runs go on from it. Where it is now. None when it stays
    /// where it is, because it assumes something. With `is_sealed`, they are hidden from then on.
    pub fn keep(&self, proof: Proof, is_sealed: bool) -> Result<Option<PathBuf>, Refusal> {
        if proof.is_conditional { return Ok(None); }
        if is_sealed { self.state.hide()?; }
        let mut last = proof.publication;
        for file in &proof.new { last = self.state.add(file)?; }
        Ok(Some(last))
    }

    /// Drop the work, once nobody needs it.
    pub fn finish(&self) -> Result<(), Refusal> { self.state.drop_work(&self.dir) }

    /// Have leap's kernel take `claim` for proofs of its theorems as the build has them, or of what they state from their
    /// `hypotheses`. What vlean says about their statements is not enough: a claim of another statement is as valid.
    fn check(&self, ws: &Workspace, modules: &[String], claim: &Claim, hypotheses: &[Vec<FullName>]) -> Result<(), Refusal> {
        use std::fmt::Write;
        use std::os::unix::process::CommandExt;
        let (source, file, log) = (self.dir.join("Check.lean"), self.dir.join("check.vclaim"), self.dir.join("check.log"));
        write_atomic(&file, claim.text.as_bytes()).map_err(at(&file))?;
        let mut text: String = modules.iter().map(|m| format!("import {m}\n")).collect();
        // Each theorem is stated again, with the claim for its proof. Nothing here may clash with a name of the project.
        let _ = write!(text, "import VLean\n#eval show Lean.CoreM Unit from do\n  \
            let claim ← IO.FS.readFile {}\n  \
            let check (k : Nat) (name : Lean.Name) (hypotheses : Array Lean.Name) (opening : String) (axioms : Array Lean.Name) : Lean.CoreM Unit := do\n    \
            let .thmInfo thm ← Lean.getConstInfo name | throwError \"{{name}} is not a theorem\"\n    \
            let sig ← VLean.given {{ name := .num `_leapSuccinctCheck k, levelParams := thm.levelParams.toArray, type := thm.type }} hypotheses\n    \
            let value ← VLean.certificate sig opening claim axioms\n    \
            Lean.addDecl (.thmDecl {{ name := sig.name, levelParams := thm.levelParams, type := sig.type, value }})\n",
            super::lean_string(&file.display().to_string()));
        let literal = |name: &FullName| name.0.iter().fold("Lean.Name.anonymous".to_owned(), |n, c| match c {
            Component::Str(s) => format!("(Lean.Name.str {n} {})", super::lean_string(s)),
            Component::Num(k) => format!("(Lean.Name.num {n} {k})"),
        });
        for (k, ((opening, mut name), hypotheses)) in claim.openings.iter().zip(claim.names()?).zip(hypotheses).enumerate() {
            if !hypotheses.is_empty() { name.0.pop(); }
            let (name, hypotheses) = (literal(&name), hypotheses.iter().map(literal).collect::<Vec<_>>().join(", "));
            let axioms = opening.axioms.iter().map(|a| format!("`{a}")).collect::<Vec<_>>().join(", ");
            let _ = write!(text, "  check {k} {name} #[{hypotheses}] {} #[{axioms}]\n", super::lean_string(&opening.name));
        }
        std::fs::write(&source, text).map_err(at(&source))?;
        let output = std::fs::File::create(&log).map_err(at(&log))?;
        let mut leap = Command::new(std::env::current_exe().map_err(at(Path::new("leap")))?);
        leap.arg0("leap").arg("-d").arg(&ws.dir).args(["-q", "lean"]).arg(&source).stdin(Stdio::null()).stdout(output.try_clone().map_err(at(&log))?).stderr(output);
        let status = leap.status().map_err(at(&source))?;
        super::super::check_received_signal();
        if status.success() { return Ok(()); }
        let said = std::fs::read_to_string(&log).unwrap_or_default();
        refuse("prover", format!("leap's kernel does not take the new claim for the project's theorems. Nothing was written. It says:\n{}", said.trim_end()))
    }
}
