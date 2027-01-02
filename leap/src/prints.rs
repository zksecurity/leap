//! `print!` and its like in place of the standard library's, which panic when the output can't be written, as on a full disk.
//! What goes to standard error is a notice, or a line of a build's log, which leap does without. Output that a user asked for
//! ends the command with an error.
#![forbid(unsafe_code)]

macro_rules! eprint {
    ($($arg:tt)*) => {{ use std::io::Write as _; let _ = write!(std::io::stderr().lock(), $($arg)*); }};
}
macro_rules! eprintln {
    () => {{ use std::io::Write as _; let _ = writeln!(std::io::stderr().lock()); }};
    ($($arg:tt)*) => {{ use std::io::Write as _; let _ = writeln!(std::io::stderr().lock(), $($arg)*); }};
}
macro_rules! print {
    ($($arg:tt)*) => { crate::prints::output(format!($($arg)*).as_bytes()) };
}
macro_rules! println {
    () => {{ use std::io::Write as _; crate::prints::Printed::printed(writeln!(std::io::stdout().lock())); }};
    ($($arg:tt)*) => {{ use std::io::Write as _; crate::prints::Printed::printed(writeln!(std::io::stdout().lock(), $($arg)*)); }};
}

/// Write `bytes` to standard output, all of it now.
pub(crate) fn output(bytes: &[u8]) {
    use std::io::Write;
    let mut out = std::io::stdout().lock();
    out.write_all(bytes).and_then(|()| out.flush()).printed();
}

/// Standard error, where what can't be written is dropped.
pub(crate) struct Notices(std::io::StderrLock<'static>);

pub(crate) fn notices() -> Notices { Notices(std::io::stderr().lock()) }

impl std::io::Write for Notices {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        let _ = self.0.write_all(bytes);
        Ok(bytes.len())
    }
    fn flush(&mut self) -> std::io::Result<()> { Ok(()) }
}

/// The result of writing output that a user asked for.
pub(crate) trait Printed {
    /// End the command with an error if the output could not be written. A build's own standard output is its log, which it does
    /// without.
    fn printed(self);
}

impl Printed for std::io::Result<()> {
    fn printed(self) {
        if let Err(error) = self && !crate::build::output::writes_a_log() {
            crate::cli::fail_output(error);
        }
    }
}
