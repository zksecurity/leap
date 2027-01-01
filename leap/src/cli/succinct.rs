//! `leap succinct`: claims for a project's theorems, and what to write in the sources for them.
//!
//! `prove` builds the modules of the theorems it is told, exports what those rest on ([`crate::build::export`]) and has
//! vlean prove what no earlier proof covers ([`prover`]). `open` takes a claim from what is proved already. The design is
//! in `lab/ideas/vlean/succinct.md`.
#![forbid(unsafe_code)]
mod graph;
mod implication;
mod machine;
mod prover;
mod source;

use super::{BuildCfg, CliOptions, LogStream, PlanError, Verbosity, Workspace, fail, fail_usage, format_bytes, format_resolver_output, waiting_dir, workspace_at, write_atomic};
use crate::elab::decl_places::{ByHand, FullName};
use machine::Machine;
use prover::{Claim, State, Tools};
use serde_json::{Value, json};
use source::File;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

pub(super) use prover::TOOLS;

/// Of the reports as JSON.
const VERSION: u32 = 1;

/// Why there is no claim.
#[derive(Debug)]
struct Refusal {
    /// For programs. It stays the same when the message changes.
    code: &'static str,
    message: String,
    /// The theorems, modules or files it is about.
    names: Vec<String>,
}

fn refuse<T>(code: &'static str, message: impl Into<String>) -> Result<T, Refusal> {
    Err(Refusal { code, message: message.into(), names: Vec::new() })
}

impl Refusal {
    fn about(self, names: impl IntoIterator<Item = impl Into<String>>) -> Self {
        Refusal { names: names.into_iter().map(Into::into).collect(), ..self }
    }
}

/// `s` as a string literal of Lean.
fn lean_string(s: &str) -> String { format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', "\\n")) }

/// Where a file is that is written to `path`: its folder without links, whether all of it is there yet or not. None when the
/// links lead in a circle.
fn resolved(path: &Path) -> Option<PathBuf> {
    use std::collections::VecDeque;
    use std::path::Component;
    let absolute = std::path::absolute(path).ok()?;
    let name = absolute.file_name()?;
    let mut left: VecDeque<PathBuf> = absolute.parent()?.components().map(|c| c.as_os_str().into()).collect();
    let (mut at, mut links) = (PathBuf::new(), 0);
    while let Some(part) = left.pop_front() {
        match part.components().next()? {
            Component::ParentDir => { at.pop(); }
            Component::CurDir => {}
            _ => {
                let next = at.join(&part);
                // The target can be missing, and appear before the file is written.
                let Ok(target) = std::fs::read_link(&next) else { at = next; continue };
                links += 1;
                if links > 40 { return None; }
                for part in target.components().rev() { left.push_front(part.as_os_str().into()); }
            }
        }
    }
    // The file itself is replaced, not what it links to.
    Some(at.join(name))
}

/// Refuse to write to `output` when it is below the project's `.lake`, which is not kept, or not any more where it was at the
/// start.
fn is_kept(ws: &Workspace, output: &Output) -> Result<(), Refusal> {
    let lake = resolved(&ws.dir.join(".lake/x"));
    let is_below = |path: &Path| lake.as_deref().and_then(Path::parent).is_none_or(|lake| path.starts_with(lake));
    match resolved(&output.given) {
        Some(path) if path == output.path && !is_below(&path) => Ok(()),
        _ => refuse("output", format!("{} is in `.lake`, which is not kept, or its folder is not the same as when this command started. \
            Put the claim next to the sources, and commit it.", output.shown)),
    }
}

/// An error of the file system at `path`.
fn at(path: &Path) -> impl Fn(std::io::Error) -> Refusal {
    let path = path.display().to_string();
    move |e| Refusal { code: "file", message: format!("{path}: {e}"), names: Vec::new() }
}

fn print_help() {
    println!(
        "\
Usage: leap succinct prove SELECTION... [--exclude NAME]... [--assume NAME]... -o FILE.vclaim [--zk] [--gpu HOST]
                           [--dry-run] [--json]
       leap succinct open --theorem NAME... -o FILE.vclaim [--zk] [--json]

A claim is a small file that shows that theorems have proofs that Lean's kernel accepts, without the proofs. In the source
it stands in for them: `theorem name : statement := by vlean_verify \"FILE.vclaim\"`.

`prove` builds the modules, proves what is not proved yet, writes one claim for the selected theorems and says what to
change in the sources. It changes no source. Theorems whose proofs are claims already can be selected and used too.
`open` writes a claim for theorems that `prove` has proved in this project before, for example when the file was lost. It
verifies the claim, and builds and proves nothing.

SELECTION, each of which can be repeated:
  --theorem NAME    A theorem, by its full name. Private theorems of one name in several modules are told apart by their
                    whole names, as the error about them shows
  --module MODULE   Every theorem written in the module, private ones too
  --file FILE       Every theorem written in the file

Options:
  --exclude NAME    Leave out this theorem, or every theorem of this module. If a selected theorem uses it, it is still
                    proved
  --assume NAME     Prove what the selected theorems say from this theorem, not the theorem itself. The claim then does not
                    depend on how this one is proved, and names it nowhere. It says what this one states. In the source,
                    `vlean_verify \"FILE.vclaim\" using NAME` puts the two together. Can be repeated
  -o FILE.vclaim    Where to write the claim. A claim that is there is replaced if the new one has all of its theorems
  --zk              Write a claim that is made to tell nothing about the proofs but that they are there. It has the
                    statements, and permits all of Lean's standard axioms whichever the proofs use. The report says
                    which other such claims the proofs build on, and whether the file shows that
  --gpu HOST        Prove on the GPU of the machine that `ssh HOST` reaches. For large jobs: everything else still
                    happens here. If the machine is not set up yet, the command says how. The kernel export of the
                    theorems, with everything they rest on, and the project's proofs go there. If the connection is
                    lost, the same command goes on
  --dry-run         Say what would be proved and what to change, and write no claim. With --gpu, also say whether the
                    machine is ready
  --json            Print one JSON object instead of text. Progress goes to stderr

Proofs are kept in .lake/succinct, and later runs use them. Proving, and a dry run too, need Linux with systemd and 10 GB
of available memory.
Exit status: 0 when done, 1 when refused, 2 for wrong arguments."
    );
}

struct Arguments {
    theorems: Vec<String>,
    modules: Vec<String>,
    files: Vec<PathBuf>,
    excluded: Vec<String>,
    assumed: Vec<String>,
    output: Output,
    is_dry: bool,
    /// Whether the claim is a zero-knowledge one.
    is_sealed: bool,
    machine: Option<Machine>,
}

/// Where the claim goes.
#[derive(Clone)]
struct Output {
    /// The path that the caller gave, from the root, with its links.
    given: PathBuf,
    /// Where that led at the start.
    path: PathBuf,
    /// As the caller wrote it.
    shown: String,
}

pub(super) fn command(args: &[String], mut opts: CliOptions) -> i32 {
    let (mut theorems, mut modules, mut files, mut excluded, mut output) = (Vec::new(), Vec::new(), Vec::new(), Vec::new(), None);
    let (mut assumed, mut is_sealed) = (Vec::new(), false);
    let (mut is_dry, mut is_json, mut verb, mut machine, mut i) = (false, false, None, None, 0);
    while i < args.len() {
        let (flag, value) = match args[i].split_once('=') {
            Some((flag, value)) if flag.starts_with("--") => (flag, Some(value.to_owned())),
            _ => (args[i].as_str(), None),
        };
        let mut take = || {
            i += 1;
            value.clone().or_else(|| { i += 1; args.get(i - 1).cloned() }).unwrap_or_else(|| fail_usage(&format!("`{flag}` needs a value")))
        };
        match flag {
            "--theorem" => theorems.push(take()),
            "--module" => modules.push(take()),
            "--file" => files.push(PathBuf::from(take())),
            "--exclude" => excluded.push(take()),
            "--assume" => assumed.push(take()),
            "-o" | "--output" => if output.replace(PathBuf::from(take())).is_some() { fail_usage("one run writes one claim: give `-o` once") },
            "--gpu" => {
                let host = take();
                let new = Machine::new(&host).unwrap_or_else(|| fail_usage(&format!("`{host}` is no name of a machine for ssh")));
                if machine.replace(new).is_some() { fail_usage("one run proves on one machine: give `--gpu` once"); }
            }
            "--dry-run" => { is_dry = true; i += 1; }
            "--zk" => { is_sealed = true; i += 1; }
            "--json" => { is_json = true; i += 1; }
            _ => {
                if opts.parse_one(args, &mut i).unwrap_or_else(|e| fail_usage(&e)) { continue; }
                if verb.replace(flag).is_some() {
                    fail_usage(&format!("unexpected argument `{flag}`: name what to prove by --theorem, --module or --file"));
                }
                i += 1;
            }
        }
    }
    if opts.wants_help { print_help(); return 0; }
    let Some(verb @ ("prove" | "open")) = verb else { fail_usage("expected `leap succinct prove` or `leap succinct open` (run `leap succinct --help` for usage)") };
    let output = output.unwrap_or_else(|| fail_usage("where should the claim go? Add `-o FILE.vclaim`"));
    if output.extension().is_none_or(|e| e != "vclaim") { fail_usage("the claim's file name has to end in `.vclaim`"); }
    if theorems.is_empty() && modules.is_empty() && files.is_empty() { fail_usage("select something by --theorem, --module or --file"); }
    if verb == "open" && !(modules.is_empty() && files.is_empty() && excluded.is_empty() && assumed.is_empty() && !is_dry && machine.is_none()) {
        fail_usage("`leap succinct open` only takes `--theorem`, `-o`, `--zk` and `--json`: it does not look into the sources");
    }
    if !crate::claims::enabled() { fail_usage("`--no-vlean` refuses claims, and this command makes them"); }
    let shown = output.display().to_string();
    let given = std::path::absolute(&output).unwrap_or(output);
    let output = Output { path: resolved(&given).unwrap_or_else(|| fail_usage(&format!("{shown}: too many links"))), given, shown };
    let args = Arguments { theorems, modules, files, excluded, assumed, output, is_dry, is_sealed, machine };
    if let Some(refusal) = refused_on(std::env::consts::OS) { return report(Err(refusal), is_json); }
    let ws = workspace_at(&opts.workspace_dir().0);
    if let Err(refusal) = is_kept(&ws, &args.output) { fail_usage(&refusal.message); }
    report(if verb == "prove" { prove(&ws, &args, &opts) } else { open(&ws, &args) }, is_json)
}

/// The refusal of the command on the system `os` ([`std::env::consts::OS`]), where its claims could not be checked.
fn refused_on(os: &str) -> Option<Refusal> {
    crate::claims::verifier::unsupported(os).map(|why| Refusal { code: "system", message: format!("{why}, so `leap succinct` makes none there."), names: Vec::new() })
}

/// Tell what the command came to: the exit status.
fn report(done: Result<Report, Refusal>, is_json: bool) -> i32 {
    let status = if done.is_ok() { 0 } else { 1 };
    match done {
        Ok(report) if is_json => println!("{}", report.json()),
        Ok(report) => print!("{}", report.text()),
        Err(refusal) if is_json => {
            println!("{}", json!({"version": VERSION, "error": {"code": refusal.code, "message": refusal.message, "names": refusal.names}}));
        }
        Err(refusal) => eprintln!("error: {}", refusal.message),
    }
    status
}

/// What becomes of the proof of a selected theorem in its source.
enum Change {
    /// The bytes from the first to before the second are replaced.
    Edit(u32, u32),
    /// The caller has to see how, for this reason.
    ByHand(&'static str),
    /// Its proof is a claim already.
    Claimed,
}

struct Theorem {
    name: String,
    file: usize,
    /// Where its command starts.
    start: u32,
    line: usize,
    change: Change,
    /// The theorems that its new proof uses for hypotheses of the claim's.
    hypotheses: Vec<FullName>,
    /// None in a dry run, where they are not known.
    axioms: Option<Vec<String>>,
}

impl Theorem {
    /// The lines of the text that the claim replaces, or the line of the theorem.
    fn lines(&self, file: &File) -> String {
        match self.change {
            Change::Edit(start, end) => {
                let (first, last) = (file.line(start), file.line(end));
                if first == last { format!("line {first}") } else { format!("lines {first}-{last}") }
            }
            _ => format!("line {}", self.line),
        }
    }
}

#[derive(Default)]
struct Counts { library: usize, earlier: usize, new: usize }

impl Counts {
    fn text(&self) -> String {
        format!("Reused: {} from the library, {} from earlier proofs. New: {}.", count(self.library, "declaration"), self.earlier, self.new)
    }
}

/// The claim that a command wrote, with the whole names of its theorems.
struct Written {
    is_new: bool,
    bytes: usize,
    axioms: BTreeSet<String>,
    theorems: Vec<String>,
    /// Of a zero-knowledge claim: the theorems whose claims are in it for everybody to see.
    cited: Option<Vec<String>>,
    /// The theorems of zero-knowledge claims that a new one builds on, whether it shows that or not.
    builds_on: Vec<String>,
}

struct Report {
    files: Vec<File>,
    theorems: Vec<Theorem>,
    /// Declarations that only the replaced proofs use: a file, a line and a name.
    unused: Vec<(usize, usize, String)>,
    /// Of a run of `prove`.
    counts: Option<Counts>,
    /// None in a dry run.
    written: Option<Written>,
    output: Output,
    seconds: f64,
    notes: Vec<String>,
    /// Of a dry run with a machine: which one, and its GPU or why it is not ready.
    machine: Option<(String, Result<String, String>)>,
}

impl Report {
    /// The claim as the source `file` names it.
    fn path_from(&self, file: &File) -> String {
        source::relative(file.path.parent().unwrap_or(Path::new("/")), &self.output.path)
    }

    /// What replaces the proof of `theorem` in `file`, with `between` after `by`.
    fn proof(&self, file: &File, theorem: &Theorem, between: &str) -> String {
        // From the root: in a namespace, a shorter name can be another theorem.
        let names: Vec<String> = theorem.hypotheses.iter().map(|n| format!("_root_.{n}")).collect();
        let using = if names.is_empty() { String::new() } else { format!(" using {}", names.join(", ")) };
        format!(":= by{between}vlean_verify {}{using}", lean_string(&self.path_from(file)))
    }

    /// The changes to the sources: file, start and end in its text, the new text and the theorem. Each file's come from its end
    /// to its start.
    fn edits(&self) -> Vec<(usize, u32, u32, String, Option<&str>)> {
        let mut edits = Vec::new();
        for (i, file) in self.files.iter().enumerate() {
            let own: Vec<_> = self.theorems.iter().filter(|t| t.file == i).collect();
            for t in &own {
                if let Change::Edit(start, end) = t.change { edits.push((i, start, end, self.proof(file, t, &format!("\n{}  ", file.indentation(t.start))), Some(t.name.as_str()))); }
            }
            let needs_import = own.iter().any(|t| !matches!(t.change, Change::Claimed));
            if needs_import && let Some((at, text)) = &file.import { edits.push((i, *at, *at, text.clone(), None)); }
        }
        edits.sort_by_key(|e| (e.0, std::cmp::Reverse(e.1)));
        edits
    }

    fn json(&self) -> Value {
        let theorems: Vec<Value> = self.theorems.iter().map(|t| {
            let (status, reason) = match t.change {
                Change::Edit(..) => ("edit", None),
                Change::ByHand(why) => ("byHand", Some(why)),
                Change::Claimed => ("alreadyClaimed", None),
            };
            json!({"name": t.name, "file": self.files[t.file].relative, "line": t.line, "status": status, "reason": reason, "using": t.hypotheses.iter().map(FullName::to_string).collect::<Vec<_>>(), "axioms": t.axioms})
        }).collect();
        let edits: Vec<Value> = self.edits().into_iter().map(|(file, start, end, text, theorem)| {
            let file = &self.files[file];
            json!({"file": file.relative, "sha256": file.sha256, "start": file.in_file(start), "end": file.in_file(end), "replacement": file.with_endings(&text), "theorem": theorem})
        }).collect();
        let unused: Vec<Value> = self.unused.iter().map(|(file, line, name)| json!({"name": name, "file": self.files[*file].relative, "line": line})).collect();
        let claim = self.written.as_ref().map(|w| json!({"file": self.output.shown, "bytes": w.bytes, "theorems": w.theorems, "axioms": w.axioms, "cites": w.cited, "buildsOn": w.builds_on}));
        let counts = self.counts.as_ref().map(|c| json!({"library": c.library, "earlier": c.earlier, "new": c.new}));
        let mut report = json!({"version": VERSION, "claim": claim, "theorems": theorems, "edits": edits, "possiblyUnused": unused, "declarations": counts,
            "notes": self.notes, "seconds": (self.seconds * 10.0).round() / 10.0});
        if let Some((host, state)) = &self.machine {
            report["gpu"] = json!({"host": host, "ready": state.is_ok(), "device": state.as_ref().ok(), "problem": state.as_ref().err()});
        }
        report
    }

    fn text(&self) -> String {
        use std::fmt::Write;
        let mut out = String::new();
        if let Some(w) = &self.written {
            let axioms = if w.axioms.is_empty() { "no axioms".to_owned() } else { format!("axioms {}", w.axioms.iter().cloned().collect::<Vec<_>>().join(", ")) };
            let _ = writeln!(out, "{} {} ({}) in {:.0} s. Verified: {}, {axioms}.", if w.is_new { "Wrote" } else { "Replaced" }, self.output.shown, format_bytes(w.bytes as u64), self.seconds, count(w.theorems.len(), "theorem"));
            match w.cited.as_deref() {
                Some([]) if w.builds_on.is_empty() => { let _ = writeln!(out, "It is a zero-knowledge claim, and builds on no other."); }
                Some([]) => { let _ = writeln!(out, "It is a zero-knowledge claim. The proofs build on the claims of: {}. The file does not show that.", w.builds_on.join(", ")); }
                Some(cited) => { let _ = writeln!(out, "It is a zero-knowledge claim. Whoever has it can see that the proofs build on the claims of: {}.", cited.join(", ")); }
                None => {}
            }
        } else {
            let _ = writeln!(out, "{} {}\nNo claim was written (--dry-run).", to_prove(&self.theorems), self.counts.as_ref().map(Counts::text).unwrap_or_default());
        }
        for note in &self.notes { let _ = writeln!(out, "{note}"); }
        match &self.machine {
            Some((host, Ok(device))) => { let _ = writeln!(out, "{host} is ready to prove this, on its {device}."); }
            Some((_, Err(problem))) => { let _ = writeln!(out, "The machine cannot prove this now: {problem}"); }
            None => {}
        }
        let edits = self.edits();
        let width = self.theorems.iter().map(|t| t.name.chars().count()).max().unwrap_or(0);
        let mut is_first = true;
        for (i, file) in self.files.iter().enumerate() {
            let replaced: Vec<_> = self.theorems.iter().filter(|t| t.file == i && matches!(t.change, Change::Edit(..))).collect();
            if replaced.is_empty() { continue; }
            let head = if std::mem::take(&mut is_first) { "With the original proofs in version control, replace everything after these statements in" } else { "And in" };
            let _ = writeln!(out, "\n{head} {}:", file.relative);
            for t in replaced { let _ = writeln!(out, "  {:<14} {:<width$}  {}", t.lines(file), t.name, self.proof(file, t, " ")); }
            if let Some(e) = edits.iter().find(|e| e.0 == i && e.4.is_none()) {
                let place = if e.1 == 0 { "at the top".to_owned() } else { format!("after line {}", file.line(e.1)) };
                let _ = writeln!(out, "  {place:<14} {:<width$}  import VLean", "");
            }
        }
        let mut list = |head: &str, rows: Vec<(usize, usize, &str, String)>| list_rows(&mut out, &self.files, head, rows);
        list("Edit by hand:", self.theorems.iter().filter_map(|t| match t.change { Change::ByHand(why) => Some((t.file, t.line, t.name.as_str(), why.to_owned())), _ => None }).collect());
        list("Claims already:", self.theorems.iter().filter(|t| matches!(t.change, Change::Claimed)).map(|t| (t.file, t.line, t.name.as_str(), String::new())).collect());
        if self.written.is_some() && !edits.is_empty() { let _ = writeln!(out, "\nThen run `leap build`, and commit the claim with the sources."); }
        let mut list = |head: &str, rows: Vec<(usize, usize, &str, String)>| list_rows(&mut out, &self.files, head, rows);
        list("Perhaps unused once the proofs are replaced: nothing else in the project's sources names them. Remove one at a time and build everything:",
            self.unused.iter().map(|(file, line, name)| (*file, *line, name.as_str(), String::new())).collect());
        if self.unused.is_empty() && !edits.is_empty() { let _ = writeln!(out, "\nNothing else seems to become unused."); }
        out
    }
}

/// A part of the report as text: rows of a file, a line, a name and a remark under `head`.
fn list_rows(out: &mut String, files: &[File], head: &str, rows: Vec<(usize, usize, &str, String)>) {
    use std::fmt::Write;
    if rows.is_empty() { return; }
    let _ = writeln!(out, "\n{head}");
    let places: Vec<String> = rows.iter().map(|r| format!("{}:{}", files[r.0].relative, r.1)).collect();
    let width = |lengths: &mut dyn Iterator<Item = usize>| lengths.max().unwrap_or(0);
    let (at, name) = (width(&mut places.iter().map(|p| p.chars().count())), width(&mut rows.iter().map(|r| r.2.chars().count())));
    for (place, row) in places.iter().zip(&rows) { let _ = writeln!(out, "{}", format!("  {place:<at$}  {:<name$}  {}", row.2, row.3).trim_end()); }
}

/// How many of the selected theorems a run is for.
fn to_prove(theorems: &[Theorem]) -> String {
    let claimed = theorems.iter().filter(|t| matches!(t.change, Change::Claimed)).count();
    let already = match claimed { 0 => String::new(), 1 => " One more is a claim already.".into(), n => format!(" {n} more are claims already.") };
    format!("Proving {}.{already}", count(theorems.len() - claimed, "theorem"))
}

fn count(n: usize, what: &str) -> String { format!("{n} {what}{}", if n == 1 { "" } else { "s" }) }

/// What to say about the zero-knowledge claim that `args` ask for, if they do. Refused when leap could not check it.
fn sealing(args: &Arguments) -> Result<Vec<String>, Refusal> {
    use crate::claims::verifier::{STAND_IN, releases};
    if !args.is_sealed { return Ok(Vec::new()); }
    match *releases().map_err(|message| Refusal { code: "setup", message, names: Vec::new() })? {
        [] => refuse("setup", "this version of leap cannot check zero-knowledge claims yet, so it makes none. Leave out `--zk`."),
        [STAND_IN] => Ok(vec!["This leap is built for tests: its zero-knowledge claims hide nothing.".to_owned()]),
        [.., last] if crate::claims::is_released(last) => Ok(Vec::new()),
        _ => Ok(vec!["The proof system of these zero-knowledge claims is not reviewed. Do not rely on it to hide anything, and no released leap takes them.".to_owned()]),
    }
}

/// The most theorems that vlean takes into one zero-knowledge claim.
const MOST_SEALED: usize = 64;

/// Refuse a zero-knowledge claim of `count` theorems when that is too many, before anything is proved for it.
fn fits(args: &Arguments, count: usize) -> Result<(), Refusal> {
    if !args.is_sealed || count <= MOST_SEALED { return Ok(()); }
    refuse("selection", format!("a zero-knowledge claim has at most {MOST_SEALED} theorems, and these are {count}. Make several claims. What they have in common is \
        proved once."))
}

/// Refuse an ordinary claim where it would show something of what zero-knowledge claims are for: in the place `old` of one, or in a
/// project whose proofs one was made from, whatever it is for itself.
fn stays_sealed(args: &Arguments, state: &State, old: Option<&Claim>) -> Result<(), Refusal> {
    if args.is_sealed { return Ok(()); }
    if old.is_some_and(|old| old.cited.is_some()) {
        return refuse("sealed", format!("{} is a zero-knowledge claim, and the new one would not be. Add `--zk`, or give another path.", args.output.shown));
    }
    if state.is_hidden()? {
        return refuse("sealed", "a zero-knowledge claim was made from this project's proofs, and an ordinary claim has a hash of all of them, by which a guess of \
            what is hidden can be checked. Add `--zk`.");
    }
    Ok(())
}

/// What to say with every zero-knowledge claim from proofs that ordinary claims could once be made from.
fn seen_before(state: &State) -> Result<Option<String>, Refusal> {
    Ok(state.was_open()?.then(|| "This project had proofs before its first zero-knowledge claim. An ordinary claim that was made from them \
        has a hash of those: if it is public, a guess of what they use can be checked by it.".to_owned()))
}

/// Refuse an ordinary claim on top of the zero-knowledge ones among `claims`, whether this project has a proof of the same or not.
fn builds_on_none_sealed(claims: &[(String, String)]) -> Result<(), Refusal> {
    let names: Vec<String> = claims.iter().filter(|(_, text)| Claim::parse(text.clone()).is_ok_and(|c| c.cited.is_some())).map(|(name, _)| name.clone()).collect();
    if names.is_empty() { return Ok(()); }
    Err(Refusal { code: "sealed", message: format!("these theorems are proved by zero-knowledge claims, on which only another one can build: {}. \
        Add `--zk`, or take them for hypotheses by `--assume`.", names.join(", ")), names })
}

/// `leap succinct prove`.
fn prove(ws: &Workspace, args: &Arguments, opts: &CliOptions) -> Result<Report, Refusal> {
    let since = std::time::Instant::now();
    let tools = Tools::find()?;
    let mut notes = sealing(args)?;
    let state = State::lock(&ws.dir, &tools)?;
    let ready = args.machine.as_ref().map(|machine| machine.ready(state.library()));
    let machine = match ready {
        Some(Err(refusal)) if !args.is_dry => return Err(refusal),
        ready => args.machine.as_ref().map(|m| m.host().to_owned()).zip(ready.map(|r| r.map(|r| r.device).map_err(|r| r.message))).filter(|_| args.is_dry),
    };
    let old = existing(&args.output)?;
    stays_sealed(args, &state, old.as_ref())?;
    let mut selection = source::select(ws, args, BuildCfg { verbosity: Verbosity::Quiet, ..BuildCfg::new(LogStream::Other, opts) })?;
    build(ws, &selection.modules(), opts)?;
    selection.read_places(ws)?;
    let (picked, excluded) = selection.pick(args)?;
    fits(args, picked.len())?;

    // The set stays as it is while it is read.
    let set = ws.read_set();
    let export = state.export_file();
    let assumed = args.assumed.iter().map(|name| source::name(name)).collect::<Result<Vec<_>, _>>()?;
    let found = graph::read(ws, &selection, &picked, &excluded, &assumed, &export)?;
    drop(set);
    if !args.is_sealed { builds_on_none_sealed(&found.claims)?; }
    let bad = &found.other_axioms;
    if !bad.is_empty() {
        let lines: Vec<String> = bad.iter().map(|path| format!("  {}", path.join(" -> "))).collect();
        return Err(Refusal { code: "axiom", names: bad.iter().map(|path| path[0].clone()).collect(), message: format!(
            "claims permit only Lean's standard axioms (propext, Classical.choice, Quot.sound), and these use another:\n{}\n\
            `sorryAx` is an unfinished proof. `Lean.ofReduceBool` and `Lean.trustCompiler` come from `native_decide`.", lines.join("\n")) });
    }
    let user_names: Vec<FullName> = picked.iter().map(|&(file, place)| selection.files[file].places[place].name.user()).collect();
    let mut theorems = Vec::new();
    for (k, &(file, place)) in picked.iter().enumerate() {
        let p = &selection.files[file].places[place];
        let change = match p.proof {
            _ if found.is_claimed[k] => Change::Claimed,
            Ok((start, end)) => Change::Edit(start, end),
            Err(ByHand::Mutual) => Change::ByHand("is in a `mutual` block: state it outside of one"),
            Err(ByHand::Macro) => Change::ByHand("is written by a macro, which can use the proof for something else too: state it as a `theorem`"),
            Err(ByHand::Copied) => Change::ByHand("has an attribute that translates its proof: state the translated theorem too, and give each a claim"),
        };
        let has_namesake = user_names.iter().filter(|n| **n == user_names[k]).count() > 1;
        let name = if has_namesake { p.name.to_string() } else { user_names[k].to_string() };
        theorems.push(Theorem { name, file, start: p.start, line: selection.files[file].line(p.name_start), change,
            hypotheses: found.hypotheses[k].iter().map(FullName::user).collect(), axioms: None });
    }

    let job = state.job(&tools, &export, &found.claims)?;
    let addresses = job.addresses(&found.names)?;
    loses_nothing(&args.output, old.as_ref(), &found.names)?;
    let shown: Vec<String> = theorems.iter().map(|t| t.name.clone()).collect();
    let shown: Vec<&str> = shown.iter().map(String::as_str).collect();
    let plan = job.plan(&shown, &|labels| graph::needing(ws, &selection, &picked, labels))?;
    let written = if args.is_dry {
        for file in &selection.files { file.is_unchanged()?; }
        None
    } else {
        eprintln!("{} {}", to_prove(&theorems), plan.counts.text());
        if plan.counts.new > 0 { eprintln!("This can take a while. If it is interrupted, the same command goes on from there."); }
        let proof = job.prove(&plan, &shown, args.machine.as_ref())?;
        let claim = job.claim(ws, &selection.modules(), &plan, &proof, &found, &addresses, args.is_sealed)?;
        // The proofs are finished, whatever becomes of the claim's file.
        let publication = job.keep(proof, args.is_sealed)?;
        if args.is_sealed { notes.extend(seen_before(&state)?); }
        for file in &selection.files { file.is_unchanged()?; }
        if let Some(publication) = publication { state.record(&publication, &selection, &picked, &found, &addresses)?; }
        publish(ws, &args.output, old.as_ref(), &claim)?;
        job.finish()?;
        for (t, o) in theorems.iter_mut().zip(&claim.openings) { t.axioms = Some(o.axioms.clone()); }
        Some(Written { builds_on: plan.builds_on(), ..written(&claim, old.is_none()) })
    };
    notes.extend(found.still_proved.iter().map(|(name, by)| format!("{name} is not in the claim, but it is proved too, because {by} uses it.")));
    let unused = found.unused.iter().map(|&(file, place)| {
        let (file_, p) = (&selection.files[file], &selection.files[file].places[place]);
        (file, file_.line(p.name_start), p.name.user().to_string())
    }).collect();
    Ok(Report { files: selection.files, theorems, unused, counts: Some(plan.counts), written, output: args.output.clone(), seconds: since.elapsed().as_secs_f64(), notes, machine })
}

fn written(claim: &Claim, is_new: bool) -> Written {
    Written { is_new, bytes: claim.text.len(), cited: claim.cited.clone(), builds_on: Vec::new(), axioms: claim.openings.iter().flat_map(|o| o.axioms.iter().cloned()).collect(),
        theorems: claim.openings.iter().map(|o| source::of_vlean(&o.name).map_or_else(|| o.name.clone(), |n| n.to_string())).collect() }
}

/// The claim that is where the new one goes.
fn existing(Output { path: output, shown, .. }: &Output) -> Result<Option<Claim>, Refusal> {
    let text = match std::fs::read(output) {
        Ok(text) => text,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(at(output)(e)),
    };
    match String::from_utf8(text).map_err(|e| e.to_string()).and_then(Claim::parse) {
        Ok(claim) => Ok(Some(claim)),
        Err(_) => refuse("output", format!("{shown} is there and is not a claim that this leap can read. Give another path, or remove it.")),
    }
}

/// Write `claim`, unless there is something else now than `old`, which was there at the start.
fn publish(ws: &Workspace, output: &Output, old: Option<&Claim>, claim: &Claim) -> Result<(), Refusal> {
    is_kept(ws, output)?;
    if existing(output)?.map(|c| c.text) != old.map(|c| c.text.clone()) {
        return refuse("output", format!("{} has changed since this command started, and was left alone. The proofs are kept, so run the command again.", output.shown));
    }
    write_atomic(&output.path, claim.text.as_bytes()).map_err(at(&output.path))
}

/// Refuse a claim of the theorems `new` in the place of `old`, when that has another theorem. Private theorems of one name in
/// different modules are different ones. A statement can have changed.
fn loses_nothing(output: &Output, old: Option<&Claim>, new: &[String]) -> Result<(), Refusal> {
    let new: BTreeSet<Option<FullName>> = new.iter().map(|n| source::of_vlean(n)).collect();
    let Some(old) = old else { return Ok(()) };
    let lost: Vec<String> = old.names()?.into_iter().filter(|n| !new.contains(&Some(n.clone()))).map(|n| n.to_string()).collect();
    if lost.is_empty() { return Ok(()); }
    Err(Refusal { code: "wouldLoseTheorems", message: format!("{} also proves {}. The new claim would not, and a claim can be the only proof left of a theorem. \
        Give another path, or select these too.", output.shown, lost.join(", ")), names: lost })
}

/// Build `modules` with what they import, as `leap build` does, so that the workspace's set has them all.
fn build(ws: &Workspace, modules: &[String], opts: &CliOptions) -> Result<(), Refusal> {
    use std::os::unix::process::CommandExt;
    let stderr = std::os::fd::AsFd::as_fd(&std::io::stderr()).try_clone_to_owned().expect("stderr");
    let mut leap = std::process::Command::new(std::env::current_exe().expect("this executable"));
    leap.arg0("leap").arg("-d").arg(&ws.dir).arg("build").args(["-q", "--log-level=error"]).args(modules.iter().map(|m| format!("+{m}"))).stdout(stderr).env("LEAP_EXACT_SET", "1");
    if opts.offline || opts.no_cache { leap.arg("--no-cache"); }
    eprintln!("Building {}.", if modules.len() == 1 { modules[0].clone() } else { count(modules.len(), "module") });
    let status = leap.status().unwrap_or_else(|e| fail(&format!("run leap: {e}")));
    super::check_received_signal();
    if status.success() { return Ok(()); }
    refuse("build", "the project does not build, for the reasons above. If a claim is missing or does not match, run `leap succinct open` for its theorems, \
        or bring back their proofs from version control and run `leap succinct prove` again.").map_err(|r: Refusal| r.about(modules.to_vec()))
}

/// `leap succinct open`.
fn open(ws: &Workspace, args: &Arguments) -> Result<Report, Refusal> {
    let since = std::time::Instant::now();
    let tools = Tools::find()?;
    let mut notes = sealing(args)?;
    let state = State::lock(&ws.dir, &tools)?;
    let old = existing(&args.output)?;
    stays_sealed(args, &state, old.as_ref())?;
    let (mut names, mut addresses, mut missing) = (Vec::new(), Vec::new(), Vec::new());
    for wanted in &args.theorems {
        let wanted = source::name(wanted)?;
        let found = state.proved(&tools, &wanted)?;
        if found.len() > 1 {
            let whole: Vec<String> = found.iter().map(|(t, _)| t.name.to_string()).collect();
            return refuse("selection", format!("the project has proved {} theorems `{wanted}`. Select one by its whole name: {}.", whole.len(), whole.join(", "))).map_err(|r: Refusal| r.about(whole));
        }
        let Some((theorem, statements)) = found.into_iter().next() else { missing.push(wanted.to_string()); continue };
        let Some(name) = theorem.spelled() else { missing.push(wanted.to_string()); continue };
        if names.contains(&name) { continue; }
        if statements > 1 { notes.push(format!("{statements} statements were proved under the name {wanted}. The claim is for the one proved last.")); }
        names.push(name);
        addresses.push(theorem.address);
    }
    if !missing.is_empty() {
        let selectors: Vec<String> = missing.iter().map(|n| format!("--theorem {n}")).collect();
        return Err(Refusal { code: "notProved", message: format!("not proved in this project so far: {}. With the original proof in the source, this proves it:\n  \
            leap succinct prove {} -o {}", missing.join(", "), selectors.join(" "), args.output.shown), names: missing });
    }
    fits(args, names.len())?;
    loses_nothing(&args.output, old.as_ref(), &names)?;
    let claim = state.open(&tools, &names, &addresses, args.is_sealed)?;
    if args.is_sealed {
        state.hide()?;
        notes.extend(seen_before(&state)?);
    }
    publish(ws, &args.output, old.as_ref(), &claim)?;
    notes.push("The proof is verified. `leap build` compares the statements with the sources.".into());
    Ok(Report { files: Vec::new(), theorems: Vec::new(), unused: Vec::new(), counts: None, written: Some(written(&claim, old.is_none())),
        output: args.output.clone(), seconds: since.elapsed().as_secs_f64(), notes, machine: None })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_command_says_at_once_where_claims_are_not_checked() {
        assert!(refused_on("linux").is_none());
        let refusal = refused_on("macos").expect("a refusal");
        assert_eq!((refusal.code, &*refusal.message), ("system", "leap cannot check claims on macOS yet, so `leap succinct` makes none there."));
    }
}
