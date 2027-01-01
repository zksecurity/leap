//! The first errors of a module whose build goes on, for those who wait for it. A command further down can take long, and
//! the module's messages come only with its end.
//!
//! The process that builds the module keeps them in a file beside the records of the kernel's checks
//! ([`crate::kernel::running`]) until the module ends. A process that dies leaves the file, which goes with the module's
//! other incomplete outputs ([`retire`]) and before the module is built again. The terminal is told of the errors that are
//! [`LATE`] old by then, of each once.
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

/// How old an error is when the terminal is told of it.
const LATE: Duration = Duration::from_secs(5);
/// How many errors of a module are kept: those after the first few often follow from them.
pub(super) const KEPT: usize = 3;

#[derive(serde::Serialize, serde::Deserialize)]
struct Record { module: String, errors: Vec<String> }

/// The first errors of the module that this process builds, kept until this is dropped.
pub(super) struct Errors {
    file: Option<PathBuf>,
    module: String,
    /// Those of the finished commands.
    errors: Vec<String>,
    /// Those of the command that isn't finished, which it can still lose: others than the finished commands', each once.
    running: Vec<String>,
    /// How many errors the module's log had when it was last read.
    logged: usize,
}

/// The file of the errors of `module` in `dir`.
fn file(dir: &Path, module: &str) -> PathBuf { dir.join(format!("{module}.errors")) }

/// Remove the errors of an attempt to build `module` that ended before the module did.
pub(super) fn retire(module: &str) {
    if let Some(dir) = crate::kernel::running::directory() { let _ = std::fs::remove_file(file(&dir, module)); }
}

impl Errors {
    /// Those of an attempt to build `module` that begins now.
    pub(super) fn of(module: &str) -> Self { Self::kept_in(crate::kernel::running::directory().as_deref(), module) }

    fn kept_in(dir: Option<&Path>, module: &str) -> Self {
        let file = dir.map(|dir| file(dir, module));
        if let Some(file) = &file { let _ = std::fs::remove_file(file); }
        Self { file, module: module.to_owned(), errors: Vec::new(), running: Vec::new(), logged: 0 }
    }

    /// Whether errors that are found now are kept.
    pub(super) fn wants(&self) -> bool { self.file.is_some() && self.errors.len() < KEPT }

    /// Whether the module's log, which has `errors` errors, has new ones to keep: a long log is read again only then.
    pub(super) fn has_new(&mut self, errors: usize) -> bool { self.wants() && std::mem::replace(&mut self.logged, errors) != errors }

    /// The module has `errors` by now, some of which are kept already.
    pub(super) fn found(&mut self, errors: Vec<String>) {
        let before = self.errors.len();
        for error in errors {
            if self.wants() && !self.errors.contains(&error) { self.errors.push(error); }
        }
        if self.errors.len() > before { self.write(); }
    }

    /// Those to tell of: the running command's after the others. A command that has just finished has its errors in both.
    fn all(&self) -> impl Iterator<Item = &String> {
        let running = self.running.iter().filter(|e| !self.errors.contains(e));
        self.errors.iter().chain(running).take(KEPT)
    }

    /// A build doesn't fail for want of the file.
    fn write(&self) {
        let Some(file) = &self.file else { return };
        let errors: Vec<String> = self.all().cloned().collect();
        if errors.is_empty() { let _ = std::fs::remove_file(file); return; }
        let new = file.with_extension("errors.new");
        let bytes = serde_json::to_vec(&Record { module: self.module.clone(), errors }).expect("a module's errors");
        let _ = std::fs::create_dir_all(file.parent().expect("a file in a directory")).and_then(|()| std::fs::write(&new, bytes)).and_then(|()| std::fs::rename(&new, file));
    }
}

/// Keeps the errors of a command that isn't finished with those of the finished ones. They go with the module's build, whoever is told of errors.
pub(super) struct OfRunningCommand(pub(super) std::rc::Weak<std::cell::RefCell<Errors>>);

impl crate::elab::log::RunningErrors for OfRunningCommand {
    fn room(&self, _told: usize) -> usize {
        let Some(errors) = self.0.upgrade() else { return 0 };
        let errors = errors.borrow();
        if errors.file.is_none() { 0 } else { KEPT.saturating_sub(errors.errors.len() + errors.running.len()) }
    }
    fn tell(&mut self, new: Vec<std::rc::Rc<crate::elab::log::Message>>) {
        let Some(errors) = self.0.upgrade() else { return };
        let mut errors = errors.borrow_mut();
        let before = errors.running.len();
        for error in new.iter().map(|m| m.shown_line()) {
            if !errors.errors.contains(&error) && !errors.running.contains(&error) { errors.running.push(error); }
        }
        if errors.running.len() > before { errors.write(); }
    }
    fn begin(&mut self) {
        let Some(errors) = self.0.upgrade() else { return };
        let mut errors = errors.borrow_mut();
        let running = std::mem::take(&mut errors.running);
        if running.iter().any(|e| !errors.errors.contains(e)) { errors.write(); }
    }
}

impl Drop for Errors {
    fn drop(&mut self) {
        if let Some(file) = self.file.as_ref().filter(|_| self.all().next().is_some()) { let _ = std::fs::remove_file(file); }
    }
}

/// Which errors of the modules that are built now were seen, since when, and whether the terminal was told.
#[derive(Default)]
pub(crate) struct Seen(BTreeMap<(String, String), (Instant, bool)>);

impl Seen {
    /// What to tell at `now` of the errors kept in `dir`.
    pub(crate) fn late(&mut self, dir: &Path, now: Instant) -> Vec<String> {
        let records = records(dir);
        self.0.retain(|(module, error), (_, told)| *told || records.iter().any(|r| r.module == *module && r.errors.contains(error)));
        let mut late = Vec::new();
        for Record { module, errors } in records {
            for error in errors {
                let (since, told) = self.0.entry((module.clone(), error.clone())).or_insert((now, false));
                if !*told && now.saturating_duration_since(*since) >= LATE {
                    *told = true;
                    late.push(shown(&module, &error));
                }
            }
        }
        late
    }

    /// The errors kept in `dir`, each with whether the terminal was told of it. A build that is interrupted removes them on
    /// its way out, so this is asked before it is stopped.
    pub(crate) fn unfinished(&self, dir: &Path) -> Vec<(String, bool)> {
        records(dir).into_iter().flat_map(|Record { module, errors }| errors.into_iter().map(move |error| (module.clone(), error)))
            .map(|key| (shown(&key.0, &key.1), self.0.get(&key).is_some_and(|&(_, told)| told))).collect()
    }
}

fn shown(module: &str, error: &str) -> String { format!("{module} (not finished): {error}") }

fn records(dir: &Path) -> Vec<Record> {
    let Ok(files) = std::fs::read_dir(dir) else { return Vec::new() };
    let mut records: Vec<Record> = files.flatten().filter(|file| file.path().extension().is_some_and(|e| e == "errors"))
        .filter_map(|file| serde_json::from_slice(&std::fs::read(file.path()).ok()?).ok()).collect();
    records.sort_by(|a, b| a.module.cmp(&b.module));
    records
}

#[cfg(test)]
mod tests {
    use super::*;

    fn directory(test: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("leap-early-errors-{test}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        dir
    }

    fn error(i: usize) -> String { format!("{i}:0: error: wrong") }

    const NONE: [&str; 0] = [];

    #[test]
    fn an_error_is_told_once_when_its_module_goes_on() {
        let (dir, start) = (directory("told"), Instant::now());
        let (mut errors, mut seen) = (Errors::kept_in(Some(&dir), "A"), Seen::default());
        assert_eq!(seen.late(&dir, start), NONE);
        errors.found(vec![error(1)]);
        assert_eq!(seen.late(&dir, start), NONE);
        assert_eq!(seen.unfinished(&dir), [(shown("A", &error(1)), false)]);
        errors.found(vec![error(1), error(2)]);
        assert_eq!(seen.late(&dir, start + LATE), ["A (not finished): 1:0: error: wrong"]);
        assert_eq!(seen.unfinished(&dir), [(shown("A", &error(1)), true), (shown("A", &error(2)), false)]);
        assert_eq!(seen.late(&dir, start + 2 * LATE), ["A (not finished): 2:0: error: wrong"]);
        assert_eq!(seen.late(&dir, start + 3 * LATE), NONE);
        errors.found((1..9).map(error).collect());
        assert!(!errors.wants());
        assert_eq!(records(&dir)[0].errors.len(), KEPT);
        assert_eq!(seen.late(&dir, start + 4 * LATE), NONE);
        drop(errors);
        assert_eq!(seen.late(&dir, start + 9 * LATE), NONE);
        assert_eq!(seen.unfinished(&dir), []);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn an_error_that_its_command_loses_goes_when_the_next_one_begins() {
        use crate::elab::log::RunningErrors;
        let (dir, start) = (directory("lost"), Instant::now());
        let errors = std::rc::Rc::new(std::cell::RefCell::new(Errors::kept_in(Some(&dir), "A")));
        let (mut running, mut seen) = (OfRunningCommand(std::rc::Rc::downgrade(&errors)), Seen::default());
        errors.borrow_mut().running = vec![error(1), error(2)];
        errors.borrow().write();
        assert_eq!(running.room(2), KEPT - 2);
        assert_eq!(seen.unfinished(&dir), [(shown("A", &error(1)), false), (shown("A", &error(2)), false)]);
        // The command ends with the second one alone, before the next one begins.
        errors.borrow_mut().found(vec![error(2)]);
        running.begin();
        assert_eq!(seen.late(&dir, start), NONE);
        assert_eq!(seen.late(&dir, start + LATE), ["A (not finished): 2:0: error: wrong"]);
        errors.borrow_mut().running = (3..5).map(error).collect();
        errors.borrow().write();
        assert_eq!(running.room(2), 0);
        assert_eq!(records(&dir)[0].errors, [error(2), error(3), error(4)]);
        running.begin();
        assert_eq!(records(&dir)[0].errors, [error(2)]);
        drop(errors);
        assert_eq!(records(&dir).len(), 0);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// The process of the first attempt dies, which leaves its file.
    fn dead_attempt(dir: &Path, errors: Vec<String>) {
        let mut attempt = Errors::kept_in(Some(dir), "A");
        attempt.found(errors);
        std::mem::forget(attempt);
    }

    #[test]
    fn a_dead_attempt_is_forgotten() {
        let (dir, start) = (directory("dead"), Instant::now());
        // The module is built again without an error, while another one goes on.
        let mut seen = Seen::default();
        dead_attempt(&dir, vec![error(1)]);
        assert_eq!(seen.late(&dir, start), NONE);
        let mut other = Errors::kept_in(Some(&dir), "B");
        other.found(vec![error(3)]);
        let retry = Errors::kept_in(Some(&dir), "A");
        assert_eq!(seen.unfinished(&dir), [(shown("B", &error(3)), false)]);
        assert_eq!(seen.late(&dir, start + LATE), NONE);
        drop(retry);
        assert_eq!(seen.late(&dir, start + 2 * LATE), ["B (not finished): 3:0: error: wrong"]);
        assert_eq!(seen.unfinished(&dir), [(shown("B", &error(3)), true)]);
        // Built again with the same error, it is told once, whether before or after the first attempt died.
        let mut seen = Seen::default();
        dead_attempt(&dir, vec![error(1)]);
        assert_eq!(seen.late(&dir, start), NONE);
        assert_eq!(seen.late(&dir, start + LATE), ["A (not finished): 1:0: error: wrong", "B (not finished): 3:0: error: wrong"]);
        let mut retry = Errors::kept_in(Some(&dir), "A");
        assert_eq!(seen.late(&dir, start + 2 * LATE), NONE);
        retry.found(vec![error(1), error(2)]);
        assert_eq!(seen.late(&dir, start + 3 * LATE), NONE);
        assert_eq!(seen.unfinished(&dir), [(shown("A", &error(1)), true), (shown("A", &error(2)), false), (shown("B", &error(3)), true)]);
        drop((retry, other));
        let _ = std::fs::remove_dir_all(&dir);
    }
}
