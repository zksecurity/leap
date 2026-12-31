//! The sources of a project's theorems: which theorems are selected, and where they are written.
use super::{Arguments, BuildCfg, PlanError, Refusal, Workspace, at, format_resolver_output, refuse, waiting_dir};
use crate::build::plan::{Module, Plan};
use crate::elab::decl_places::{ByHand, END, FILE, FullName, Place};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// A source file. Positions in it are those of `text`, unless they are said to be of the file.
pub(super) struct File {
    pub path: PathBuf,
    /// From the workspace.
    pub relative: String,
    pub module: String,
    /// The text as Lean elaborates it, with line endings of one byte.
    pub text: String,
    /// Of the file.
    pub sha256: String,
    pub places: Vec<Place>,
    /// Where `import VLean` goes and the text for it, unless the file has it.
    pub import: Option<(u32, String)>,
    /// Whether the file starts with a line `#lang`, which `text` does not have.
    has_lang: bool,
    /// The line endings that have two bytes in the file, by where they are in the text.
    long_endings: Vec<usize>,
    row: Module,
}

fn sha256(bytes: &[u8]) -> String {
    use sha2::Digest;
    sha2::Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

impl File {
    fn read(workspace: &Path, row: Module) -> Result<File, Refusal> {
        let bytes = std::fs::read(&row.file).map_err(at(&row.file))?;
        let relative = row.file.strip_prefix(workspace).unwrap_or(&row.file).display().to_string();
        let Ok(raw) = std::str::from_utf8(&bytes) else { return refuse("file", format!("{relative} is not UTF-8 text")).map_err(|r: Refusal| r.about([relative])) };
        let text = crate::build::driver::source_text(&bytes);
        let long_endings: Vec<usize> = raw.match_indices("\r\n").enumerate().map(|(k, (i, _))| i - k).collect();
        let has_import = row.imports.iter().any(|i| i.module == "VLean");
        let import = crate::build::plan::header_end(&text).filter(|_| !has_import)
            .map(|end| (end as u32, if end == 0 { "import VLean\n".to_owned() } else { "\nimport VLean".to_owned() }));
        Ok(File { path: row.file.clone(), relative, module: row.name.clone(), text, sha256: sha256(&bytes), places: Vec::new(), import, has_lang: raw.starts_with("#lang"), long_endings, row })
    }

    /// The byte of the file that is at `at` in the text.
    pub fn in_file(&self, at: u32) -> usize {
        let at = at as usize;
        at + self.long_endings.partition_point(|&ending| ending < at)
    }

    /// `text` with the line endings of the file.
    pub fn with_endings(&self, text: &str) -> String { if self.long_endings.is_empty() { text.to_owned() } else { text.replace('\n', "\r\n") } }

    /// Refuse a file that is not any more what was read.
    pub fn is_unchanged(&self) -> Result<(), Refusal> {
        if std::fs::read(&self.path).is_ok_and(|bytes| sha256(&bytes) == self.sha256) { return Ok(()); }
        refuse("changed", format!("{} has changed since this command started. Run it again.", self.relative)).map_err(|r: Refusal| r.about([self.relative.clone()]))
    }

    pub fn line(&self, at: u32) -> usize { 1 + self.text.as_bytes()[..at as usize].iter().filter(|&&b| b == b'\n').count() }

    /// The spaces that the line of the byte `at` starts with.
    pub fn indentation(&self, at: u32) -> &str {
        let line = self.text[..at as usize].rfind('\n').map_or(0, |end| end + 1);
        let rest = &self.text[line..];
        &rest[..rest.len() - rest.trim_start_matches(' ').len()]
    }

    /// Where the name `word` is in the text, as an identifier or a part of one.
    pub fn mentions(&self, word: &str) -> Vec<u32> { mentions(&self.text, word) }
}

pub(super) fn mentions(text: &str, word: &str) -> Vec<u32> {
    if word.is_empty() { return Vec::new(); }
    let is_name = |c: char| c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?');
    text.match_indices(word).filter(|(i, _)| !text[..*i].ends_with(is_name) && !text[i + word.len()..].starts_with(is_name)).map(|(i, _)| i as u32).collect()
}

/// The modules with selected theorems.
pub(super) struct Selection {
    pub files: Vec<File>,
    /// Of `files`, those selected as a whole.
    whole: BTreeSet<usize>,
    /// The texts of the other sources in the project's folder.
    pub others: Vec<String>,
}

/// The name that the literal `text` is for.
pub(super) fn name(text: &str) -> Result<FullName, Refusal> {
    let mut names = crate::name::Names::new();
    match crate::build::export::decode_name_lit(&mut names, text) {
        Ok(Some(name)) => Ok(FullName::of(&names, name)),
        _ => refuse("selection", format!("`{text}` is not a name")).map_err(|r: Refusal| r.about([text])),
    }
}

/// The name that vlean writes `text`.
pub(super) fn of_vlean(text: &str) -> Option<FullName> {
    let mut names = crate::name::Names::new();
    crate::claims::named(&mut names, text).map(|n| FullName::of(&names, n))
}

/// The path of the file `to` from the folder `from`. Both are absolute.
pub(super) fn relative(from: &Path, to: &Path) -> String {
    let resolved = |p: &Path| std::fs::canonicalize(p).unwrap_or_else(|_| p.to_owned());
    let from = resolved(from);
    let to = to.parent().map(resolved).unwrap_or_default().join(to.file_name().unwrap_or_default());
    let shared = from.components().zip(to.components()).take_while(|(a, b)| a == b).count();
    let mut path: PathBuf = std::iter::repeat_n("..", from.components().count() - shared).collect();
    path.extend(to.components().skip(shared));
    path.display().to_string()
}

/// The names closest to `wanted`, for an error: those with the same last part, then those that differ in few letters.
fn closest<'a>(wanted: &str, names: impl Iterator<Item = &'a str>) -> Vec<&'a str> {
    let last = |n: &str| n.rsplit('.').next().unwrap_or(n).to_owned();
    let distance = |a: &str, b: &str| {
        let b: Vec<char> = b.chars().collect();
        let mut row: Vec<usize> = (0..=b.len()).collect();
        for (i, x) in a.chars().enumerate() {
            let mut before = std::mem::replace(&mut row[0], i + 1);
            for (j, y) in b.iter().enumerate() {
                let next = (before + usize::from(x != *y)).min(row[j] + 1).min(row[j + 1] + 1);
                before = std::mem::replace(&mut row[j + 1], next);
            }
        }
        row[b.len()]
    };
    let mut names: Vec<(usize, &str)> = names.map(|n| (if last(n) == last(wanted) { 0 } else { distance(n, wanted) }, n)).collect();
    names.sort();
    names.dedup();
    names.into_iter().filter(|(d, _)| *d * 2 <= wanted.chars().count().max(4)).take(3).map(|(_, n)| n).collect()
}

fn no_such(what: &str, wanted: &str, names: Vec<&str>) -> Refusal {
    let near = if names.is_empty() { String::new() } else { format!(" The closest: {}.", names.join(", ")) };
    Refusal { code: "selection", message: format!("this project has no {what} `{wanted}`.{near}"), names: vec![wanted.to_owned()] }
}

fn plan(ws: &Workspace, targets: &[String], cfg: BuildCfg) -> Result<Option<Plan>, Refusal> {
    match ws.try_plan_inner(targets, cfg, &mut false, false) {
        Ok(plan) => Ok(Some(plan)),
        Err(PlanError::UnknownTarget) => Ok(None),
        Err(PlanError::Failed(output)) => refuse("build", format!("the project's configuration does not load:\n{}", format_resolver_output(&output).trim_end())),
        // Lake has said why already when there is no output.
        Err(PlanError::Update(output)) => refuse("build", format!("the project's dependencies could not be fetched. {}", format_resolver_output(&output).trim_end()).trim_end()),
    }
}

/// Find the modules that `args` selects or may select theorems of.
pub(super) fn select(ws: &Workspace, args: &Arguments, cfg: BuildCfg) -> Result<Selection, Refusal> {
    let Some(mut all) = plan(ws, &[], cfg)? else { return refuse("build", "the project has no default targets") };
    let own = |plan: &Plan| plan.modules.iter().filter(|m| m.package == plan.root).cloned().collect::<Vec<Module>>();
    let mut rows = own(&all);
    let mut whole: Vec<String> = Vec::new();
    // A module or file can be outside of the default targets.
    let mut add = |target: String, is_it: &dyn Fn(&Module) -> bool, rows: &mut Vec<Module>| -> Result<Option<String>, Refusal> {
        if let Some(m) = rows.iter().find(|m| is_it(m)) { return Ok(Some(m.name.clone())); }
        // The configuration has loaded already, so what fails is to find the target.
        let Ok(Some(plan)) = plan(ws, &[target], cfg) else { return Ok(None) };
        let more = own(&plan);
        let name = more.iter().find(|m| is_it(m)).map(|m| m.name.clone());
        if name.is_some() {
            let known: BTreeSet<String> = all.modules.iter().map(|m| m.name.clone()).collect();
            rows.extend(more.into_iter().filter(|m| !known.contains(&m.name)));
            all.modules.extend(plan.modules.into_iter().filter(|m| !known.contains(&m.name)));
        }
        Ok(name)
    };
    for module in &args.modules {
        match add(format!("+{module}"), &|m| m.name == *module, &mut rows)? {
            Some(name) => whole.push(name),
            None => return Err(no_such("module", module, closest(module, rows.iter().map(|m| m.name.as_str())))),
        }
    }
    for file in &args.files {
        let resolved = std::fs::canonicalize(file).map_err(at(file))?;
        let is_it = |m: &Module| std::fs::canonicalize(&m.file).is_ok_and(|f| f == resolved);
        match add(resolved.display().to_string(), &is_it, &mut rows)? {
            Some(name) => whole.push(name),
            None => return refuse("selection", format!("{} is not a module of this project", file.display())).map_err(|r: Refusal| r.about([file.display().to_string()])),
        }
    }
    let sources = rows.into_iter().map(|row| File::read(&ws.dir, row)).collect::<Result<Vec<_>, _>>()?;
    let mut chosen: BTreeSet<usize> = sources.iter().enumerate().filter(|(_, f)| whole.contains(&f.module)).map(|(i, _)| i).collect();
    for wanted in &args.theorems {
        // The last part of a declaration's name is in its source, wherever its namespace comes from.
        let name = name(wanted)?.user();
        let last = name.last();
        let having: Vec<usize> = sources.iter().enumerate().filter(|(_, f)| !f.mentions(&last).is_empty()).map(|(i, _)| i).collect();
        if having.is_empty() {
            let names: Vec<String> = sources.iter().flat_map(|f| declared(&f.text)).collect();
            return Err(no_such("theorem", wanted, closest(&name.to_string(), names.iter().map(String::as_str))));
        }
        chosen.extend(having);
    }
    let mut selection = Selection { files: Vec::new(), whole: BTreeSet::new(), others: Vec::new() };
    for (i, file) in sources.into_iter().enumerate() {
        if !chosen.contains(&i) { continue; }
        if whole.contains(&file.module) { selection.whole.insert(selection.files.len()); }
        selection.files.push(file);
    }
    other_sources(&ws.dir, &selection.files, &mut selection.others);
    Ok(selection)
}

/// The Lean sources in `folder` besides `files`, whether a target of the project has them or not.
fn other_sources(folder: &Path, files: &[File], others: &mut Vec<String>) {
    for entry in std::fs::read_dir(folder).into_iter().flatten().flatten() {
        let (path, kind) = (entry.path(), entry.file_type());
        if entry.file_name().to_string_lossy().starts_with('.') { continue; }
        if kind.is_ok_and(|k| k.is_dir()) { other_sources(&path, files, others); }
        else if path.extension().is_some_and(|e| e == "lean") && !files.iter().any(|f| f.path == path) {
            others.extend(std::fs::read(&path).ok().map(|bytes| String::from_utf8_lossy(&bytes).into_owned()));
        }
    }
}

/// The names of the theorems that `text` seems to declare, for an error before anything is built.
fn declared(text: &str) -> Vec<String> {
    let mut words = text.split(|c: char| c.is_whitespace() || matches!(c, '(' | '{' | '[' | ':')).filter(|w| !w.is_empty()).peekable();
    let (mut namespaces, mut names) = (Vec::new(), Vec::new());
    while let Some(word) = words.next() {
        match word {
            "namespace" => namespaces.extend(words.next()),
            "end" => { let _ = namespaces.pop_if(|n| words.peek() == Some(n)); }
            "theorem" | "lemma" => names.extend(words.next().map(|name| namespaces.iter().copied().chain([name]).collect::<Vec<_>>().join("."))),
            _ => {}
        }
    }
    names
}

impl Selection {
    pub fn modules(&self) -> Vec<String> { self.files.iter().map(|f| f.module.clone()).collect() }

    /// Have the elaborator tell where the files' declarations are. It takes the files with proofs by tactics left out, over
    /// the builds of what they import.
    pub fn read_places(&mut self, ws: &Workspace) -> Result<(), Refusal> {
        const AT_ONCE: usize = 2;
        let temp = super::super::TempDir::new("leap-succinct");
        let (ws_dir, set) = (&ws.dir, &ws.set());
        for files in self.files.chunks_mut(AT_ONCE) {
            let read = std::thread::scope(|scope| {
                let running: Vec<_> = files.iter().map(|file| { let dir = temp.path().join(&file.module); scope.spawn(move || places(ws_dir, set, file, &dir)) }).collect();
                running.into_iter().map(|r| r.join().expect("a file's elaboration")).collect::<Vec<_>>()
            });
            for (file, places) in files.iter_mut().zip(read) {
                file.places = places?;
                file.is_unchanged()?;
                keep_apart(&mut file.places);
            }
        }
        Ok(())
    }

    /// The selected theorems, as a file and a place in it, in the order of the sources, and those that `--exclude` took out.
    pub fn pick(&self, args: &Arguments) -> Result<(Vec<(usize, usize)>, Vec<(usize, usize)>), Refusal> {
        let all = || self.files.iter().enumerate().flat_map(|(i, f)| f.places.iter().enumerate().map(move |(j, p)| (i, j, p)));
        let theorems = || all().filter(|(.., p)| p.theorem);
        let mut picked: BTreeSet<(usize, usize)> = theorems().filter(|(i, ..)| self.whole.contains(i)).map(|(i, j, _)| (i, j)).collect();
        let named = |text: &str| -> Result<Option<(usize, usize)>, Refusal> {
            let name = name(text)?;
            let found: Vec<_> = theorems().filter(|(.., p)| p.name == name || p.name.user() == name).collect();
            if found.len() > 1 {
                let names: Vec<String> = found.iter().map(|(.., p)| p.name.to_string()).collect();
                return refuse("selection", format!("the project has {} theorems `{name}`. Select one by its whole name: {}.", names.len(), names.join(", "))).map_err(|r: Refusal| r.about(names));
            }
            if found.is_empty() && all().any(|(.., p)| p.name.user() == name) {
                return refuse("selection", format!("`{name}` is not a theorem. Claims stand in for proofs, and definitions stay in the source.")).map_err(|r: Refusal| r.about([name.to_string()]));
            }
            Ok(found.first().map(|&(i, j, _)| (i, j)))
        };
        let missing = |wanted: &str| {
            let names: Vec<String> = theorems().map(|(.., p)| p.name.user().to_string()).collect();
            no_such("theorem", wanted, closest(wanted, names.iter().map(String::as_str)))
        };
        // Every selector has to do something, whatever the others do.
        for &i in &self.whole {
            let file = &self.files[i];
            if !file.places.iter().any(|p| p.theorem) { return refuse("selection", format!("{} has no theorem", file.module)).map_err(|r: Refusal| r.about([file.module.clone()])); }
        }
        for wanted in &args.theorems { picked.insert(named(wanted)?.ok_or_else(|| missing(wanted))?); }
        let before = picked.clone();
        for wanted in &args.excluded {
            if let Some(i) = self.files.iter().position(|f| f.module == *wanted) {
                if !before.iter().any(|p| p.0 == i) { return refuse("selection", format!("`--exclude {wanted}` takes nothing out of the selection.")).map_err(|r: Refusal| r.about([wanted])); }
                picked.retain(|p| p.0 != i);
                continue;
            }
            if !named(wanted)?.is_some_and(|p| picked.remove(&p) || before.contains(&p)) {
                return Err(Refusal { message: format!("`--exclude {wanted}` takes nothing out of the selection."), ..missing(wanted) });
            }
        }
        if picked.is_empty() { return refuse("selection", "the selection has no theorem"); }
        if let Some(file) = picked.iter().map(|p| &self.files[p.0]).find(|f| f.has_lang) {
            return refuse("selection", format!("{} starts with a line `#lang`. A build does not see the imports after such a line, and a claim needs `import VLean`. \
                Remove the line: `#lang lean4` is the default.", file.relative)).map_err(|r: Refusal| r.about([file.module.clone()]));
        }
        let excluded = before.difference(&picked).copied().collect();
        Ok((picked.into_iter().collect(), excluded))
    }
}

/// Leave the proofs whose places meet to the caller: no edit is of one of them alone.
fn keep_apart(places: &mut [Place]) {
    let ranges: Vec<Option<(u32, u32)>> = places.iter().map(|p| p.proof.ok()).collect();
    for (i, place) in places.iter_mut().enumerate() {
        let Some((start, end)) = ranges[i] else { continue };
        if ranges.iter().enumerate().any(|(j, r)| j != i && r.is_some_and(|(from, to)| from < end && start < to)) { place.proof = Err(ByHand::Macro); }
    }
}

/// Elaborate `file` in `dir`, which is made for it, and read what it told.
fn places(workspace: &Path, set: &Path, file: &File, dir: &Path) -> Result<Vec<Place>, Refusal> {
    std::fs::create_dir_all(dir).map_err(at(dir))?;
    let name = {
        let set = super::super::load_manifest(set);
        super::super::free_module_name(&[super::super::EXTERNAL_MODULE], |name| set.names().any(|n| n == name))
    };
    let mut row = Module { name: name.clone(), package: None, olean: None, native: None, ..file.row.clone() };
    crate::build::plan::apply_cli_defines(&mut row, &[("debug.byAsSorry".into(), "true".into())]);
    let alone = super::super::file_plan(row, false, false);
    let (plan_file, told, log) = (dir.join("plan.json"), dir.join("places"), dir.join("log"));
    std::fs::write(&plan_file, serde_json::to_string(&alone).expect("a plan as JSON")).map_err(at(&plan_file))?;
    let output = std::fs::File::create(&log).map_err(at(&log))?;
    let mut build = Command::new(std::env::current_exe().expect("this executable"));
    super::super::own_build(&mut build);
    build.arg("build").arg("--plan").arg(&plan_file).arg(set).arg(dir.join("build")).arg("--lean-file").arg(&file.path)
        .args(["--no-user-cache", "--check-only", &name]).env(FILE, &told).env("LEAP_BUILD_LANES", "1").current_dir(workspace)
        .stdin(Stdio::null()).stdout(output.try_clone().map_err(at(&log))?).stderr(output);
    let status = build.status().map_err(at(Path::new("leap-elab")))?;
    let text = std::fs::read_to_string(&told).unwrap_or_default();
    // The elaborator can find errors where proofs are left out, but it has to reach the end.
    let Some(text) = text.strip_suffix(&format!("{END}\n")) else {
        let log = std::fs::read_to_string(&log).unwrap_or_default();
        return refuse("internal", format!("{}: leap could not read where its theorems are ({status}):\n{}", file.relative, log.trim_end()));
    };
    let mut places: Vec<Place> = text.lines().map(|l| serde_json::from_str(l).expect("a place as leap writes it")).collect();
    if places.iter().any(|p| [p.start, p.end, p.name_start].iter().any(|&at| !file.text.is_char_boundary(at as usize))) { file.is_unchanged()?; }
    // The file was elaborated as a module of another name.
    let module = self::name(&file.module)?;
    for p in &mut places { p.name = p.name.in_module(&module); }
    places.sort_by_key(|p| p.start);
    places.dedup_by(|a, b| a.name == b.name);
    Ok(places)
}

/// Where the workspace's builds keep the modules that wait for the kernel.
pub(super) fn waiting(ws: &Workspace) -> PathBuf { waiting_dir(&ws.state) }

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_claims_path_starts_at_the_folder_of_the_source() {
        let path = |from: &str, to: &str| relative(Path::new(from), Path::new(to));
        assert_eq!(path("/nowhere/p/My", "/nowhere/p/proofs/a.vclaim"), "../proofs/a.vclaim");
        assert_eq!(path("/nowhere/p", "/nowhere/p/a.vclaim"), "a.vclaim");
        assert_eq!(path("/nowhere/p/a/b", "/nowhere/q.vclaim"), "../../../q.vclaim");
    }

    #[test]
    fn a_word_is_a_mention_where_it_is_a_whole_part_of_a_name() {
        assert_eq!(mentions("aux A.aux aux.b aux' xaux (aux) aux_1 «aux»", "aux"), [0, 6, 10, 27, 40]);
    }

    #[test]
    fn names_that_are_close_are_suggested() {
        let names = ["Even.double_even", "Even.double_odd", "other"];
        assert_eq!(closest("double_even", names.into_iter()), ["Even.double_even"]);
        assert_eq!(closest("Even.double_evn", names.into_iter()), ["Even.double_even", "Even.double_odd"]);
        assert!(closest("zzzz", names.into_iter()).is_empty());
    }

    #[test]
    fn names_are_guessed_with_their_namespaces() {
        let text = "namespace A.B\ntheorem x : T := by\nsection\nlemma y(n : Nat) : T\nend\nend A.B\ntheorem z {a} : T";
        assert_eq!(declared(text), ["A.B.x", "A.B.y", "z"]);
    }

    #[test]
    fn an_import_goes_after_the_header() {
        let added = |text: &str| { let end = crate::build::plan::header_end(text).unwrap(); format!("{}|{}", &text[..end], &text[end..]) };
        assert_eq!(added("module\nimport A\npublic import B -- why\n\n/-! doc -/\ndef x := 1"), "module\nimport A\npublic import B -- why|\n\n/-! doc -/\ndef x := 1");
        assert_eq!(added("/- license -/\nmodule\n\ntheorem x : T := y"), "/- license -/\nmodule|\n\ntheorem x : T := y");
        assert_eq!(added("/-! doc -/\n"), "|/-! doc -/\n");
    }

    #[test]
    fn positions_are_translated_to_the_file() {
        let dir = std::env::temp_dir().join(format!("leap-succinct-text-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        for raw in ["/- é -/\r\n\r\ntheorem x : True :=\r\n  trivial\r\n", "theorem x : True :=\n  trivial\n"] {
            let path = dir.join("X.lean");
            std::fs::write(&path, raw).unwrap();
            let file = File::read(&dir, super::super::super::file_module("X", &path, false, Vec::new())).unwrap();
            let at = |text: &str, part: &str| text.find(part).unwrap();
            let (start, end) = (at(&file.text, ":="), at(&file.text, "trivial") + "trivial".len());
            assert_eq!([file.in_file(start as u32), file.in_file(end as u32)], [at(raw, ":="), at(raw, "trivial") + "trivial".len()], "{raw:?}");
            let (at_import, import) = file.import.as_ref().unwrap();
            let mut edited = raw.to_owned();
            edited.replace_range(at(raw, ":=")..at(raw, "trivial") + 7, ":= p");
            edited.insert_str(file.in_file(*at_import), &file.with_endings(import));
            let expected = ["/- é -/\r\nimport VLean\r\n\r\ntheorem x : True := p\r\n", "import VLean\ntheorem x : True := p\n"];
            assert!(expected.contains(&edited.as_str()), "{edited:?}");
            assert_eq!(file.with_endings("a\nb"), if raw.contains("\r\n") { "a\r\nb" } else { "a\nb" });
            assert!(file.is_unchanged().is_ok());
            std::fs::write(&path, format!("{raw} ")).unwrap();
            assert_eq!(file.is_unchanged().unwrap_err().code, "changed");
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn proofs_that_meet_are_left_to_the_caller() {
        let place = |start, end| Place { name: FullName(Vec::new()), theorem: true, start: 0, end: 9, name_start: 0, proof: Ok((start, end)), is_registered: false };
        let mut places = [place(1, 3), place(5, 9), place(3, 5), place(6, 7)];
        keep_apart(&mut places);
        assert_eq!(places.map(|p| p.proof), [Ok((1, 3)), Err(ByHand::Macro), Ok((3, 5)), Err(ByHand::Macro)]);
    }
}
