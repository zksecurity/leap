//! What a build's kernel processes are checking, for those who wait for it: the terminal, the build's log, and the
//! supervisor of a module whose kernel process ended.
//!
//! A kernel process keeps a record of its checks in a file of its own in the build's directory for them ([`DIRECTORY`]),
//! while one of them has run for [`LONG`]. The record outlives the process, so it tells which check ended it. It says
//! nothing about what the kernel accepted.
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::{Duration, Instant};

/// The directory of the records of the build's kernel processes, which its supervisor names to all its processes.
pub(crate) const DIRECTORY: &str = "LEAP_KERNEL_CHECKS";
/// Notes for the terminal beside the records, a JSON string a line ([`note`]).
const NOTES: &str = "notes.jsonl";
/// A check is recorded from here on. Those shorter are most of a build's, and none of them takes much memory.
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

static RUNNING: Mutex<Vec<Running>> = Mutex::new(Vec::new());
/// The file of this process's record, once [`watch`] runs, and whether it is there.
static RECORD: Mutex<Option<(PathBuf, bool)>> = Mutex::new(None);

/// One check of a process, as its record has it.
#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, PartialEq)]
pub(crate) struct Check {
    slot: u32,
    pub(crate) module: String,
    /// Its declarations, as they are shown.
    pub(crate) declarations: String,
    pub(crate) seconds: u64,
}

#[derive(serde::Serialize, serde::Deserialize, Default, Debug, PartialEq)]
pub(crate) struct Record {
    pub(crate) checks: Vec<Check>,
    /// The process's resident memory, in MiB.
    memory: u64,
    /// The message of the panic that ends the process.
    panic: Option<String>,
}

/// A check that runs until this is dropped.
pub(super) struct Guard(u32);

impl Drop for Guard {
    fn drop(&mut self) {
        let mut running = RUNNING.lock().unwrap();
        running.retain(|check| check.slot != self.0);
        if !running.iter().any(|check| check.since.elapsed() >= LONG) { withdraw(); }
    }
}

/// The endpoint of `slot` checks `declarations`, of `module`.
pub(super) fn begin<'a>(slot: u32, module: &str, declarations: impl ExactSizeIterator<Item = &'a crate::env::Const>, names: &crate::name::Names) -> Guard {
    let count = declarations.len();
    let mut shown: Vec<String> = declarations.take(NAMED).map(|c| format!("`{}`", names.display(c.name))).collect();
    if count > NAMED { shown.push(format!("{} more", count - NAMED)); }
    let last = shown.pop().unwrap_or_else(|| "a term".into());
    let declarations = if shown.is_empty() { last } else { format!("{} and {last}", shown.join(", ")) };
    RUNNING.lock().unwrap().push(Running { slot, module: module.to_owned(), declarations, since: Instant::now() });
    Guard(slot)
}

fn record(running: &[Running], panic: Option<String>) -> Record {
    let checks = running.iter().map(|check| Check {
        slot: check.slot, module: check.module.clone(), declarations: check.declarations.clone(), seconds: check.since.elapsed().as_secs(),
    }).collect();
    Record { checks, memory: resident(std::process::id()), panic }
}

/// The resident memory of process `pid`, in MiB.
fn resident(pid: u32) -> u64 {
    let status = std::fs::read_to_string(format!("/proc/{pid}/status")).unwrap_or_default();
    status.lines().find_map(|line| line.strip_prefix("VmRSS:")?.trim().strip_suffix("kB")?.trim().parse::<u64>().ok()).unwrap_or(0) / 1024
}

/// Write the record, which readers see whole. A build doesn't fail for want of it.
fn publish(record: &Record) {
    let mut file = RECORD.lock().unwrap_or_else(|e| e.into_inner());
    let Some((path, there)) = file.as_mut() else { return };
    let new = path.with_extension("new");
    *there |= std::fs::write(&new, serde_json::to_vec(record).expect("a record of checks")).and_then(|()| std::fs::rename(&new, &*path)).is_ok();
}

fn withdraw() {
    if let Some((path, there)) = RECORD.lock().unwrap_or_else(|e| e.into_inner()).as_mut() && *there {
        let _ = std::fs::remove_file(path);
        *there = false;
    }
}

/// Keep this process's record in the build's directory for them, if it has one, and tell the build's log of long checks.
pub(super) fn watch() -> Result<(), String> {
    let Some(dir) = directory() else { return Ok(()) };
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    *RECORD.lock().unwrap() = Some((dir.join(format!("{}.json", std::process::id())), false));
    std::thread::Builder::new().name("kernel-watch".into()).spawn(|| {
        let mut notices = Notices::default();
        loop {
            std::thread::sleep(TICK);
            let running = RUNNING.lock().unwrap();
            if !running.iter().any(|check| check.since.elapsed() >= LONG) { continue; }
            // Under the lock, so that a check that ends now withdraws the record after it is written.
            let record = record(&running, None);
            publish(&record);
            drop(running);
            for told in notices.of(std::process::id(), &record) { eprintln!("{told}"); }
        }
    }).map(drop).map_err(|e| format!("start the kernel's watch thread: {e}"))
}

/// The process panics with `message` in a thread that works for `at`, which ends it: its record says so, and has the
/// checks that can be the one that panicked, short ones too.
pub(super) fn panicked(message: &str, at: At) {
    // The panic can be that of a thread that holds the lock.
    let Ok(running) = RUNNING.try_lock() else { return };
    publish(&at.record(&running, message));
}

/// What a kernel thread works for.
pub(super) enum At {
    /// The endpoint of a slot: its check, if it has one, or its requests beside one.
    Endpoint(u32),
    /// The checks of every endpoint.
    Checks,
    /// None of them.
    Process,
}

impl At {
    fn record(&self, running: &[Running], message: &str) -> Record {
        let mut record = record(running, Some(message.to_owned()));
        record.checks.retain(|check| match self {
            Self::Endpoint(slot) => check.slot == *slot,
            Self::Checks => true,
            Self::Process => false,
        });
        record
    }
}

/// The directory of the records of a build with the output directory `out`.
pub(crate) fn beside(out: &Path) -> PathBuf { out.join("kernel") }

pub(crate) fn directory() -> Option<PathBuf> {
    std::env::var_os(DIRECTORY).map(PathBuf::from)
}

/// The records in `dir`, with the processes they are of.
fn records(dir: &Path) -> Vec<(u32, Record)> {
    let Ok(files) = std::fs::read_dir(dir) else { return Vec::new() };
    let mut records: Vec<(u32, Record)> = files.flatten().filter_map(|file| {
        let pid = file.file_name().to_str()?.strip_suffix(".json")?.parse().ok()?;
        Some((pid, serde_json::from_slice(&std::fs::read(file.path()).ok()?).ok()?))
    }).collect();
    records.sort_by_key(|&(pid, _)| pid);
    records
}

/// Whether process `pid` runs: one that ended and wasn't waited for yet does not.
fn runs(pid: u32) -> bool {
    std::fs::read_to_string(format!("/proc/{pid}/stat")).is_ok_and(|stat| !stat.rsplit_once(") ").is_none_or(|(_, state)| state.starts_with(['Z', 'X'])))
}

fn duration(seconds: u64) -> String {
    match seconds {
        ..60 => format!("{seconds} s"),
        60..3600 => format!("{} min", seconds / 60),
        _ => format!("{} h {} min", seconds / 3600, seconds % 3600 / 60),
    }
}

fn gib(mib: u64) -> String { format!("{:.1} GiB", mib as f64 / 1024.0) }

/// The check of `module` that ended its kernel process, where a record in `dir` tells that it did: how it is described.
///
/// It did when nothing else can have: it is the only check that can have panicked, or the only long one when the process
/// ran out of its own room, or ended without a panic, as one does that the system ends for its memory. Of several, the
/// record doesn't tell which it was.
pub(crate) fn ended_by(dir: &Path, module: &str) -> Option<String> {
    records(dir).into_iter().filter(|&(pid, _)| !runs(pid)).find_map(|(_, record)| {
        let long = |check: &&Check| check.seconds >= LONG.as_secs();
        let full = record.panic.as_ref().is_none_or(|message| message.contains("exhausted"));
        let mut checks: Vec<&Check> = if full { record.checks.iter().filter(long).collect() } else { record.checks.iter().collect() };
        let check = checks.pop().filter(|check| checks.is_empty() && check.module == module)?;
        let how = match &record.panic {
            Some(message) => format!(": {message}"),
            None => ". The system ends a process like this when memory runs out".into(),
        };
        Some(format!("the kernel process ended while it checked {}, after {} and at {}{how}", check.declarations, duration(check.seconds), gib(record.memory)))
    })
}

/// Which long checks were told of, and when each is next.
#[derive(Default)]
pub(crate) struct Notices(rustc_hash::FxHashMap<(u32, u32, String, String), u64>);

impl Notices {
    /// What to tell now of the checks in `record`, of process `pid`.
    fn of(&mut self, pid: u32, record: &Record) -> Vec<String> {
        record.checks.iter().filter_map(|check| {
            let next = self.0.entry((pid, check.slot, check.module.clone(), check.declarations.clone())).or_insert(NOTICE);
            // The same declarations checked again start over.
            if check.seconds < *next / 2 { *next = NOTICE; }
            if check.seconds < *next { return None; }
            while *next <= check.seconds { *next *= 2; }
            Some(format!("{}: the kernel has been checking {} for {} ({})", check.module, check.declarations, duration(check.seconds), gib(record.memory)))
        }).collect()
    }

    /// What to tell now of the processes that have a record in `dir`.
    pub(crate) fn now(&mut self, dir: &Path) -> Vec<String> {
        records(dir).into_iter().filter(|&(pid, _)| runs(pid)).flat_map(|(pid, record)| self.of(pid, &record)).collect()
    }
}

/// Every long check that has a record in `dir`, for the log of a build that is interrupted.
pub(crate) fn unfinished(dir: &Path) -> Vec<String> {
    records(dir).into_iter().flat_map(|(_, record)| {
        let memory = gib(record.memory);
        record.checks.into_iter().map(move |check| format!("{}: the kernel was checking {}, for {} ({memory})", check.module, check.declarations, duration(check.seconds)))
    }).collect()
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

/// The record in `dir` of a process that ended without a panic, with the checks `checks`, each of a module for so many seconds.
#[cfg(test)]
pub(crate) fn write_ended(dir: &Path, checks: &[(&str, u64)]) {
    let checks = checks.iter().map(|&(module, seconds)| Check { slot: 1, module: module.into(), declarations: format!("`{module}.t`"), seconds }).collect();
    std::fs::create_dir_all(dir).unwrap();
    // No process has this number: `/proc/sys/kernel/pid_max` is at most 2^22.
    std::fs::write(dir.join(format!("{}.json", u32::MAX)), serde_json::to_vec(&Record { checks, memory: 1536, panic: None }).unwrap()).unwrap();
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check(slot: u32, module: &str, seconds: u64) -> Check {
        Check { slot, module: module.into(), declarations: format!("`{module}.t`"), seconds }
    }

    #[test]
    fn only_a_check_that_nothing_else_ran_beside_ended_its_process() {
        let dir = std::env::temp_dir().join(format!("leap-kernel-checks-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        // No process has this number: `/proc/sys/kernel/pid_max` is at most 2^22.
        const ENDED: u32 = u32::MAX;
        let write = |pid: u32, checks: &[Check], panic: Option<&str>| {
            let record = Record { checks: checks.to_vec(), memory: 1536, panic: panic.map(Into::into) };
            std::fs::write(dir.join(format!("{pid}.json")), serde_json::to_vec(&record).unwrap()).unwrap();
        };
        assert_eq!(ended_by(&dir, "A"), None);
        let (long, short) = (check(1, "A", 5880), check(2, "B", 1));
        write(ENDED, &[long.clone()], None);
        assert_eq!(ended_by(&dir, "A").unwrap(), "the kernel process ended while it checked `A.t`, after 1 h 38 min and at 1.5 GiB. The system ends a process like this when memory runs out");
        assert_eq!(ended_by(&dir, "B"), None);
        // Beside a short check, the long one ended a process that ran full, and either can have panicked.
        write(ENDED, &[long.clone(), short.clone()], Some("frame store exhausted (nbe.rs:1)"));
        assert_eq!(ended_by(&dir, "A").unwrap(), "the kernel process ended while it checked `A.t`, after 1 h 38 min and at 1.5 GiB: frame store exhausted (nbe.rs:1)");
        assert_eq!(ended_by(&dir, "B"), None);
        write(ENDED, &[long.clone(), short.clone()], Some("index out of bounds"));
        assert_eq!([ended_by(&dir, "A"), ended_by(&dir, "B")], [None, None]);
        write(ENDED, &[short.clone()], Some("index out of bounds"));
        assert!(ended_by(&dir, "B").unwrap().ends_with(": index out of bounds"));
        // Of two long ones either can have, whatever ended it.
        for panic in [None, Some("frame store exhausted")] {
            write(ENDED, &[long.clone(), check(3, "C", 7)], panic);
            assert_eq!([ended_by(&dir, "A"), ended_by(&dir, "C")], [None, None]);
        }
        write(ENDED, &[], Some("index out of bounds"));
        assert_eq!(ended_by(&dir, "A"), None);
        // A process that runs ended by none.
        std::fs::remove_file(dir.join(format!("{ENDED}.json"))).unwrap();
        write(std::process::id(), &[long.clone()], None);
        assert_eq!(ended_by(&dir, "A"), None);
        assert_eq!(Notices::default().now(&dir), ["A: the kernel has been checking `A.t` for 1 h 38 min (1.5 GiB)"]);
        assert_eq!(unfinished(&dir), ["A: the kernel was checking `A.t`, for 1 h 38 min (1.5 GiB)"]);
        let mut seen = 0;
        assert!(notes(&dir, &mut seen).is_empty());
        note(&dir, "one\nline");
        note(&dir, "two");
        assert_eq!(notes(&dir, &mut seen), ["one\nline", "two"]);
        assert!(notes(&dir, &mut seen).is_empty());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn a_panic_is_that_of_the_checks_its_thread_works_for() {
        let running = |slot, module: &str| Running { slot, module: module.into(), declarations: String::new(), since: Instant::now() };
        let running = [running(1, "A"), running(2, "B")];
        let modules = |at: At| at.record(&running, "no").checks.into_iter().map(|check| check.module).collect::<Vec<_>>();
        assert_eq!([At::Endpoint(2), At::Endpoint(3), At::Checks, At::Process].map(modules), [vec!["B"], vec![], vec!["A", "B"], vec![]]);
    }

    #[test]
    fn a_long_check_is_told_of_at_growing_intervals() {
        let mut notices = Notices::default();
        let mut told = |seconds| notices.of(7, &Record { checks: vec![check(1, "A", seconds)], memory: 0, panic: None }).len();
        let times: Vec<u64> = (5..1000).filter(|&seconds| told(seconds) == 1).collect();
        assert_eq!(times, [60, 120, 240, 480, 960]);
        // Checked again, from the start.
        assert_eq!((5..130).filter(|&seconds| told(seconds) == 1).collect::<Vec<_>>(), [60, 120]);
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
            RUNNING.lock().unwrap().iter().find(|check| check.slot == slot).unwrap().declarations.clone()
        };
        assert_eq!([1, 2, 3, 5].map(shown), ["`c0`", "`c0` and `c1`", "`c0`, `c1` and `c2`", "`c0`, `c1`, `c2` and 2 more"]);
        assert!(!RUNNING.lock().unwrap().iter().any(|check| check.module == "M"));
    }
}
