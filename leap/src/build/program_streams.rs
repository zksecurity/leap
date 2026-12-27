//! The standard streams of a program that a build runs for the user (`--run-main`): the build's own output goes to a log,
//! and the program reads and writes the streams of the process that asked for the run. The build's processes inherit the
//! standard input as it is, and copies of the two others under numbers that a variable names.
#![forbid(unsafe_code)]
use std::io::{Error, Result, Write};
use std::os::fd::{AsFd, AsRawFd, BorrowedFd, OwnedFd};

const VARIABLE: &str = "LEAP_PROGRAM_STREAMS";

/// This process's standard output and error, for a build that it starts.
pub(crate) struct Passed([OwnedFd; 2]);

impl Passed {
    /// Copies of them, which the processes started from now on inherit.
    pub(crate) fn take() -> Result<Self> {
        // `dup2` leaves its copy open in a started process, unlike `try_clone_to_owned`.
        let copy = |fd: BorrowedFd<'_>| -> Result<OwnedFd> {
            let copy = fd.try_clone_to_owned()?;
            leap_sys::process::dup2(fd.as_raw_fd(), copy.as_raw_fd()).map_err(Error::from_raw_os_error)?;
            Ok(copy)
        };
        std::io::stdout().flush()?;
        Ok(Self([copy(std::io::stdout().as_fd())?, copy(std::io::stderr().as_fd())?]))
    }

    /// Have the build `cmd` give them to the program that it runs.
    pub(crate) fn name_to(&self, cmd: &mut std::process::Command) {
        cmd.env(VARIABLE, format!("{} {}", self.0[0].as_raw_fd(), self.0[1].as_raw_fd()));
    }
}

/// In the process of the program: make the standard output and error those that the build's caller passed on, if it did. The
/// program sees nothing of the copies.
pub(super) fn attach() -> bool {
    let Ok(named) = std::env::var(VARIABLE) else { return false };
    leap_sys::process::remove_env_var(VARIABLE);
    let nothing = std::fs::OpenOptions::new().write(true).open("/dev/null").expect("open /dev/null");
    for (copy, stream) in named.split(' ').zip([1, 2]) {
        let copy: i32 = copy.parse().expect("the number of a stream");
        leap_sys::process::dup2(copy, stream).expect("attach the program's output");
        // A process that the program starts must not have the copy, by which it would hold the caller's stream open.
        leap_sys::process::dup2_cloexec(nothing.as_raw_fd(), copy).expect("drop the copy of a stream");
    }
    true
}
