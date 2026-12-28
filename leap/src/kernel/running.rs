//! What a build's kernel processes are checking, for those who wait for it: the terminal, the build's log, and the
//! supervisor of a module whose kernel process ended.
//!
//! A kernel process keeps a record of each check that has run for [`LONG`], a file in the build's directory for them
//! ([`DIRECTORY`]), until the check ends. The records of a process that ended tell what it was checking, not what ended
//! it. Only a panic of the process tells that, where a single check can have panicked: the record of that is written
//! once and stays ([`panicked`]). None of them says anything about what the kernel accepted.
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

/// The directory of the records of the build's kernel processes, which its supervisor names to all its processes.
pub(crate) const DIRECTORY: &str = "LEAP_KERNEL_CHECKS";
/// Notes for the terminal beside the records, a JSON string a line ([`note`]).
const NOTES: &str = "notes.jsonl";
/// A check is recorded from here on. Those shorter are most of a build's, and cost little to run again.
const LONG: Duration = Duration::from_secs(5);
const TICK: Duration = Duration::from_secs(1);
/// When a check is first told of; again each time it has taken twice as long.
const NOTICE: u64 = 60;
/// How many of a check's declarations are named.
const NAMED: usize = 3;

struct Running {
    slot: u32,
    module: String,
    declarations: String,
    since: Instant,
}

/// The checks of a process, and its records of them.
struct Checks {
    running: Vec<Running>,
    /// Where the records are, once [`watch`] runs.
    dir: Option<PathBuf>,
}

static CHECKS: Mutex<Checks> = Mutex::new(Checks { running: Vec::new(), dir: None });
/// The endpoints that serve a request now, a check or another one.
static BUSY: AtomicUsize = AtomicUsize::new(0);

/// One check, as its record has it.
#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, PartialEq)]
pub(crate) struct Record {
    slot: u32,
    module: String,
    /// Its declarations, as they are shown.
    declarations: String,
    seconds: u64,
    /// The process's resident memory, in MiB.
    memory: u64,
    /// The message of its panic, which ended the process.
    panic: Option<String>,
}

impl Record {
    fn of(check: &Running, seconds: u64, memory: u64) -> Self {
        Self { slot: check.slot, module: check.module.clone(), declarations: check.declarations.clone(), seconds, memory, panic: None }
    }

    fn shown(&self) -> String { format!("{}, for {} and at {}", self.declarations, duration(self.seconds), gib(self.memory)) }
}

impl Checks {
    /// Record the checks that are long at `now`, and return their records.
    fn sample(&self, now: Instant, memory: impl FnOnce() -> u64) -> Vec<Record> {
        let long: Vec<(&Running, Duration)> = self.running.iter().map(|check| (check, now.saturating_duration_since(check.since))).filter(|&(_, time)| time >= LONG).collect();
        if long.is_empty() { return Vec::new(); }
        let memory = memory();
        let records: Vec<Record> = long.into_iter().map(|(check, time)| Record::of(check, time.as_secs(), memory)).collect();
        if let Some(dir) = &self.dir {
            for record in &records { write(dir, &name(std::process::id(), record.slot), record); }
        }
        records
    }

    fn end(&mut self, slot: u32, now: Instant) {
        let Some(at) = self.running.iter().position(|check| check.slot == slot) else { return };
        let check = self.running.swap_remove(at);
        if now.saturating_duration_since(check.since) >= LONG && let Some(dir) = &self.dir {
            let _ = std::fs::remove_file(dir.join(name(std::process::id(), slot)));
        }
    }

    /// The long check that panicked in a thread that works for `at`, while `busy` endpoints serve a request: none where
    /// it can have been another request.
    fn panicked(&self, at: At, busy: usize, now: Instant) -> Option<(&Running, Duration)> {
        let check = match at {
            At::Endpoint(slot) => self.running.iter().find(|check| check.slot == slot)?,
            At::Checks if busy == 1 => self.running.first()?,
            At::Checks | At::Process => return None,
        };
        let time = now.saturating_duration_since(check.since);
        (time >= LONG).then_some((check, time))
    }

    /// Record that check, if there is one, with the panic's `message`.
    fn record_panic(&self, message: &str, at: At, busy: usize, now: Instant, memory: impl FnOnce() -> u64) {
        let Some(dir) = &self.dir else { return };
        let Some((check, time)) = self.panicked(at, busy, now) else { return };
        let record = Record { panic: Some(message.to_owned()), ..Record::of(check, time.as_secs(), memory()) };
        write(dir, &verdict(std::process::id()), &record);
    }
}

/// The file of the record of the check that the endpoint of `slot` of process `pid` runs.
fn name(pid: u32, slot: u32) -> String { format!("{pid}-{slot}.json") }

/// The file of the record of the check whose panic ended process `pid`.
fn verdict(pid: u32) -> String { format!("{pid}-panic.json") }

/// Write a record, which readers see whole. A build doesn't fail for want of it.
fn write(dir: &Path, name: &str, record: &Record) {
    let new = dir.join(name).with_extension("new");
    let _ = std::fs::write(&new, serde_json::to_vec(record).expect("a record of a check")).and_then(|()| std::fs::rename(&new, dir.join(name)));
}

/// An endpoint serves a request until this is dropped.
pub(super) struct Busy(());

impl Drop for Busy {
    fn drop(&mut self) { BUSY.fetch_sub(1, Ordering::SeqCst); }
}

pub(super) fn busy() -> Busy {
    BUSY.fetch_add(1, Ordering::SeqCst);
    Busy(())
}

/// A check that runs until this is dropped.
pub(super) struct Guard(u32);

impl Drop for Guard {
    fn drop(&mut self) { CHECKS.lock().unwrap().end(self.0, Instant::now()); }
}

/// The endpoint of `slot` checks `declarations`, of `module`.
pub(super) fn begin<'a>(slot: u32, module: &str, declarations: impl ExactSizeIterator<Item = &'a crate::env::Const>, names: &crate::name::Names) -> Guard {
    let count = declarations.len();
    begin_names(slot, module, count, declarations.take(NAMED).map(|c| names.display(c.name).to_string()))
}

/// The endpoint of `slot` checks `count` declarations of `module`, the first few named by `first_names`.
pub(super) fn begin_names(slot: u32, module: &str, count: usize, first_names: impl Iterator<Item = String>) -> Guard {
    let mut shown: Vec<String> = first_names.take(NAMED).map(|n| format!("`{n}`")).collect();
    if count > NAMED { shown.push(format!("{} more", count - NAMED)); }
    let last = shown.pop().unwrap_or_else(|| "a term".into());
    let declarations = if shown.is_empty() { last } else { format!("{} and {last}", shown.join(", ")) };
    CHECKS.lock().unwrap().running.push(Running { slot, module: module.to_owned(), declarations, since: Instant::now() });
    Guard(slot)
}

/// The resident memory of this process, in MiB.
fn resident() -> u64 {
    #[cfg(target_os = "linux")]
    {
        let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
        status.lines().find_map(|line| line.strip_prefix("VmRSS:")?.trim().strip_suffix("kB")?.trim().parse::<u64>().ok()).unwrap_or(0) / 1024
    }
    #[cfg(target_os = "macos")]
    {
        leap_sys::memory::process_memory(std::process::id()).map(|m| m.rss / (1024 * 1024)).unwrap_or(0)
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        0
    }
}

/// Keep this process's records in the build's directory for them, if it has one, and tell the build's log of long checks.
pub(super) fn watch() -> Result<(), String> {
    let Some(dir) = directory() else { return Ok(()) };
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    // Those of an earlier process with this number.
    for (file, pid, _) in records(&dir) {
        if pid == std::process::id() { std::fs::remove_file(&file).map_err(|e| format!("{}: {e}", file.display()))?; }
    }
    CHECKS.lock().unwrap().dir = Some(dir);
    std::thread::Builder::new().name("kernel-watch".into()).spawn(|| {
        let mut notices = Notices::default();
        loop {
            std::thread::sleep(TICK);
            // Under the lock, so that a check that ends now removes its record after it is written.
            let records = CHECKS.lock().unwrap().sample(Instant::now(), resident);
            for told in records.iter().filter_map(|record| notices.of(std::process::id(), record)) { eprintln!("{told}"); }
        }
    }).map(drop).map_err(|e| format!("start the kernel's watch thread: {e}"))
}

/// What a kernel thread works for.
#[derive(Clone, Copy)]
pub(super) enum At {
    /// The endpoint of a slot, for the request it serves.
    Endpoint(u32),
    /// The requests of every endpoint: each waits for its work before it ends.
    Checks,
    /// None of them.
    Process,
}

/// The process panics with `message` in a thread that works for `at`, which ends it: record the check that panicked, if
/// that can only be one.
pub(super) fn panicked(message: &str, at: At) {
    let now = Instant::now();
    // The panicking thread can hold the lock. Without a record the module builds again.
    let deadline = now + TICK;
    let checks = loop {
        match CHECKS.try_lock() {
            Ok(checks) => break checks,
            Err(_) if Instant::now() < deadline => std::thread::sleep(Duration::from_millis(1)),
            Err(_) => return,
        }
    };
    checks.record_panic(message, at, BUSY.load(Ordering::SeqCst), now, resident);
}

/// The directory of the records of a build with the output directory `out`.
pub(crate) fn beside(out: &Path) -> PathBuf { out.join("kernel") }

pub(crate) fn directory() -> Option<PathBuf> {
    std::env::var_os(DIRECTORY).map(PathBuf::from)
}

/// The records in `dir`, with their files and the processes they are of.
fn records(dir: &Path) -> Vec<(PathBuf, u32, Record)> {
    let Ok(files) = std::fs::read_dir(dir) else { return Vec::new() };
    let mut records: Vec<(PathBuf, u32, Record)> = files.flatten().filter_map(|file| {
        let pid = file.file_name().to_str()?.strip_suffix(".json")?.split_once('-')?.0.parse().ok()?;
        Some((file.path(), pid, serde_json::from_slice(&std::fs::read(file.path()).ok()?).ok()?))
    }).collect();
    records.sort_by(|a, b| a.0.cmp(&b.0));
    records
}

fn duration(seconds: u64) -> String {
    match seconds {
        ..60 => format!("{seconds} s"),
        60..3600 => format!("{} min", seconds / 60),
        _ => format!("{} h {} min", seconds / 3600, seconds % 3600 / 60),
    }
}

fn gib(mib: u64) -> String { format!("{:.1} GiB", mib as f64 / 1024.0) }

/// How a module's kernel process ended.
#[derive(Debug, PartialEq)]
pub(crate) enum Ended {
    /// The module's own check panicked, and would again, after as much work: which, and the panic's message.
    ByCheck(String),
    /// While it ran this check of the module, which needn't have ended it.
    During(String),
}

/// How the kernel process `pid` ended, which `module` lost with its session `slot`, by the records in `dir`: none if it ran
/// no long check of the module's.
pub(crate) fn ended(dir: &Path, (pid, slot): (u32, u32), module: &str) -> Option<Ended> {
    // Each is the module's to use up. What isn't its own is another's.
    let take = |name: String| {
        let file = dir.join(name);
        let record: Record = serde_json::from_slice(&std::fs::read(&file).ok()?).ok()?;
        (record.slot == slot && record.module == module).then(|| { let _ = std::fs::remove_file(&file); record })
    };
    let (ran, panicked) = (take(name(pid, slot)), take(verdict(pid)));
    if let Some(Record { panic: Some(message), .. }) = &panicked {
        return Some(Ended::ByCheck(format!("{}: {message}", panicked.as_ref()?.shown())));
    }
    Some(Ended::During(ran?.shown()))
}

/// Which long checks were told of, and when each is next.
#[derive(Default)]
struct Notices(rustc_hash::FxHashMap<(u32, u32, String, String), u64>);

impl Notices {
    /// What to tell now of the check in `record`, of process `pid`.
    fn of(&mut self, pid: u32, record: &Record) -> Option<String> {
        let next = self.0.entry((pid, record.slot, record.module.clone(), record.declarations.clone())).or_insert(NOTICE);
        // The same declarations checked again start over.
        if record.seconds < *next / 2 { *next = NOTICE; }
        if record.seconds < *next { return None; }
        while *next <= record.seconds { *next *= 2; }
        Some(format!("{}: the kernel has been checking {} for {} ({})", record.module, record.declarations, duration(record.seconds), gib(record.memory)))
    }

    /// What to tell now of the checks that have a record in `dir`.
    fn now(&mut self, dir: &Path) -> Vec<String> {
        records(dir).into_iter().filter(|(_, _, record)| record.panic.is_none()).filter_map(|(_, pid, record)| self.of(pid, &record)).collect()
    }
}

/// What the terminal is told of the checks of a build while it runs.
pub(crate) struct Told { dir: PathBuf, notices: Notices, notes: usize, at: Instant }

impl Told {
    /// Of the build with the output directory `out`.
    pub(crate) fn of(out: &Path) -> Self { Self { dir: beside(out), notices: Notices::default(), notes: 0, at: Instant::now() } }

    /// What is new, looked for once a second: which modules start again, and what has been checked for long.
    pub(crate) fn news(&mut self) -> Vec<String> {
        if self.at.elapsed() < TICK { return Vec::new(); }
        self.at = Instant::now();
        let mut news = self.rest();
        news.extend(self.notices.now(&self.dir));
        news
    }

    /// Which modules started again since, for a build that ended.
    pub(crate) fn rest(&mut self) -> Vec<String> { notes(&self.dir, &mut self.notes) }
}

/// Every check that has a record in `dir`, for the log of a build that is interrupted.
pub(crate) fn unfinished(dir: &Path) -> Vec<String> {
    records(dir).into_iter().filter(|(_, _, record)| record.panic.is_none())
        .map(|(_, _, record)| format!("{}: the kernel was checking {}", record.module, record.shown())).collect()
}

/// Have the terminal say `text`.
pub(crate) fn note(dir: &Path, text: &str) {
    use std::io::Write;
    let line = format!("{}\n", serde_json::json!(text));
    let _ = std::fs::create_dir_all(dir).and_then(|()| std::fs::File::options().create(true).append(true).open(dir.join(NOTES))).and_then(|mut file| file.write_all(line.as_bytes()));
}

/// The notes in `dir` after the first `seen` bytes, which grows by them.
pub(crate) fn notes(dir: &Path, seen: &mut usize) -> Vec<String> {
    let all = std::fs::read(dir.join(NOTES)).unwrap_or_default();
    let new = &all[(*seen).min(all.len())..];
    let end = new.iter().rposition(|&b| b == b'\n').map_or(0, |i| i + 1);
    *seen += end;
    new[..end].split(|&b| b == b'\n').filter_map(|line| serde_json::from_slice(line).ok()).collect()
}

/// The process and session of the records that [`write_ended`] leaves.
#[cfg(test)]
pub(crate) const WRITTEN: (u32, u32) = (7, 1);

/// Leave the record in `dir` of a check of `module`, as the process leaves it that `panic` ended, or something else.
#[cfg(test)]
pub(crate) fn write_ended(dir: &Path, module: &str, seconds: u64, panic: Option<&str>) {
    std::fs::create_dir_all(dir).unwrap();
    let record = Record { slot: WRITTEN.1, module: module.into(), declarations: format!("`{module}.t`"), seconds, memory: 1536, panic: None };
    write(dir, &name(WRITTEN.0, WRITTEN.1), &record);
    if let Some(message) = panic { write(dir, &verdict(WRITTEN.0), &Record { panic: Some(message.into()), ..record }); }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Checks of the slots 1, 2, … that began so many tenths of a second before `now`, in a directory of the test's.
    fn checks(test: &str, now: Instant, running: &[(&str, u64)]) -> Checks {
        let dir = std::env::temp_dir().join(format!("leap-kernel-checks-{test}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let running = (1..).zip(running).map(|(slot, &(module, tenths))| Running {
            slot, module: module.into(), declarations: format!("`{module}.t`"), since: now - Duration::from_millis(100 * tenths),
        }).collect();
        Checks { running, dir: Some(dir) }
    }

    fn recorded(checks: &Checks) -> Vec<(String, u64)> {
        records(checks.dir.as_ref().unwrap()).into_iter().map(|(_, _, record)| (record.module, record.seconds)).collect()
    }

    #[test]
    fn a_panic_is_a_checks_only_where_no_other_request_can_have_panicked() {
        let now = Instant::now();
        let blamed = |running: &[(&str, u64)], at: At, busy: usize| {
            let checks = checks("panic", now, running);
            checks.panicked(at, busy, now).map(|(check, _)| check.module.clone())
        };
        let a = Some("A".to_owned());
        assert_eq!(blamed(&[("A", 60)], At::Checks, 1), a);
        // Another endpoint's request, with a check however short or with none.
        assert_eq!(blamed(&[("A", 60), ("B", 10)], At::Checks, 2), None);
        assert_eq!(blamed(&[("A", 60)], At::Checks, 2), None);
        // An endpoint's own thread panics for its own request.
        assert_eq!(blamed(&[("A", 60), ("B", 60)], At::Endpoint(1), 2), a);
        assert_eq!(blamed(&[("A", 60)], At::Endpoint(2), 2), None);
        assert_eq!(blamed(&[("A", 60)], At::Process, 1), None);
        // A short check runs again.
        assert_eq!(blamed(&[("A", 49)], At::Checks, 1), None);
        assert_eq!(blamed(&[], At::Checks, 1), None);
    }

    #[test]
    fn a_check_that_ended_has_no_record() {
        let now = Instant::now();
        let mut checks = checks("ends", now, &[("A", 60), ("B", 49)]);
        assert_eq!(checks.sample(now, || 1536).len(), 1);
        assert_eq!(recorded(&checks), [("A".to_owned(), 6)]);
        // `B` is long by the time `A` ends, before the next sample. `A` then makes another request.
        let later = now + Duration::from_millis(200);
        checks.end(1, later);
        assert_eq!(recorded(&checks), []);
        checks.running.push(Running { slot: 1, module: "A".into(), declarations: "`A.u`".into(), since: later });
        let dir = checks.dir.clone().unwrap();
        let pid = std::process::id();
        assert_eq!([ended(&dir, (pid, 1), "A"), ended(&dir, (pid, 2), "B")], [None, None]);
        checks.sample(later, || 1536);
        assert_eq!(recorded(&checks), [("B".to_owned(), 5)]);
        // One that turned long since the last sample has none to remove.
        checks.end(1, later + LONG);
        checks.end(2, later + LONG);
        assert_eq!(recorded(&checks), []);
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn the_record_of_a_panic_stays() {
        let now = Instant::now();
        let mut checks = checks("stays", now, &[("A", 60)]);
        let dir = checks.dir.clone().unwrap();
        checks.sample(now, || 1536);
        checks.record_panic("frame store exhausted (nbe.rs:1)", At::Checks, 1, now, || 1536);
        // The threads that still run while the process ends.
        checks.sample(now, || 1536);
        checks.end(1, now);
        let pid = std::process::id();
        // It is of one process, session and module.
        assert_eq!([ended(&dir, (pid + 1, 1), "A"), ended(&dir, (pid, 2), "A"), ended(&dir, (pid, 1), "B")], [None, None, None]);
        assert_eq!(ended(&dir, (pid, 1), "A"), Some(Ended::ByCheck("`A.t`, for 6 s and at 1.5 GiB: frame store exhausted (nbe.rs:1)".into())));
        assert_eq!(ended(&dir, (pid, 1), "A"), None);
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_process_that_ended_tells_what_it_checked() {
        let dir = checks("tells", Instant::now(), &[]).dir.unwrap();
        write_ended(&dir, "A", 5880, None);
        assert_eq!(Notices::default().now(&dir), ["A: the kernel has been checking `A.t` for 1 h 38 min (1.5 GiB)"]);
        assert_eq!(unfinished(&dir), ["A: the kernel was checking `A.t`, for 1 h 38 min and at 1.5 GiB"]);
        assert_eq!(["B", "A", "A"].map(|module| ended(&dir, WRITTEN, module)), [None, Some(Ended::During("`A.t`, for 1 h 38 min and at 1.5 GiB".into())), None]);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn a_note_written_as_the_build_ends_is_told() {
        let out = checks("notes", Instant::now(), &[]).dir.unwrap();
        let mut told = Told::of(&out);
        assert!(told.news().is_empty());
        // Between two looks, the last thing the build does.
        assert!(std::process::Command::new("sh").args(["-c", r#"mkdir "$0"; echo '"M: again"' > "$0/notes.jsonl""#]).arg(beside(&out)).status().unwrap().success());
        assert_eq!(told.rest(), ["M: again"]);
        assert_eq!(told.rest(), [""; 0]);
        std::fs::remove_dir_all(&out).unwrap();
    }

    #[test]
    fn notes_are_told_once() {
        let dir = checks("once", Instant::now(), &[]).dir.unwrap();
        let mut seen = 0;
        assert!(notes(&dir, &mut seen).is_empty());
        note(&dir, "one\nline");
        note(&dir, "two");
        assert_eq!(notes(&dir, &mut seen), ["one\nline", "two"]);
        assert!(notes(&dir, &mut seen).is_empty());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn a_long_check_is_told_of_at_growing_intervals() {
        let mut notices = Notices::default();
        let mut told = |seconds| notices.of(7, &Record { slot: 1, module: "A".into(), declarations: "`A.t`".into(), seconds, memory: 0, panic: None }).is_some();
        assert_eq!((5..1000).filter(|&seconds| told(seconds)).collect::<Vec<_>>(), [60, 120, 240, 480, 960]);
        // Checked again, from the start.
        assert_eq!((5..130).filter(|&seconds| told(seconds)).collect::<Vec<_>>(), [60, 120]);
    }

    #[test]
    fn a_checks_first_declarations_are_named() {
        let mut names = crate::name::Names::new();
        let mut st = crate::env::Store::empty();
        let ty = st.prop();
        let constants: Vec<crate::env::Const> = (0..5).map(|i| crate::env::Const { name: names.of(&format!("c{i}")), lparams: vec![], ty, kind: crate::env::Kind::Axiom, unsafe_: false }).collect();
        // Slots no other test's checks have.
        let shown = |n: usize| {
            let slot = u32::MAX - 1 - n as u32;
            let _running = begin(slot, "M", constants[..n].iter(), &names);
            CHECKS.lock().unwrap().running.iter().find(|check| check.slot == slot).unwrap().declarations.clone()
        };
        assert_eq!([1, 2, 3, 5].map(shown), ["`c0`", "`c0` and `c1`", "`c0`, `c1` and `c2`", "`c0`, `c1`, `c2` and 2 more"]);
        assert!(!CHECKS.lock().unwrap().running.iter().any(|check| check.module == "M"));
    }
}
