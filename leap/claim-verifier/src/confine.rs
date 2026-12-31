//! What the verifier may do once it reads a claim: compute, and use the streams it was started with. The proof system is
//! a large body of code that reads input nobody vouches for.
use landlock::{ABI, Access, AccessFs, Ruleset, RulesetAttr};
use seccompiler::{BpfProgram, SeccompAction, SeccompFilter};

/// The system calls of a computation on one thread: its streams, memory, locks and end. None of them opens a file, a
/// socket or a process. A crash needs signals.
const ALLOWED: &[libc::c_long] = &[
    libc::SYS_read, libc::SYS_write, libc::SYS_writev,
    libc::SYS_mmap, libc::SYS_munmap, libc::SYS_mremap, libc::SYS_mprotect, libc::SYS_madvise, libc::SYS_brk,
    libc::SYS_futex, libc::SYS_sched_yield, libc::SYS_getrandom, libc::SYS_clock_gettime,
    libc::SYS_rt_sigreturn, libc::SYS_rt_sigprocmask, libc::SYS_rt_sigaction, libc::SYS_sigaltstack,
    libc::SYS_getpid, libc::SYS_gettid, libc::SYS_tgkill, libc::SYS_exit, libc::SYS_exit_group,
];

/// Give up everything but the three standard streams and [`ALLOWED`], for the rest of the process. An error means that it has
/// not, and that it must not read a claim. The filter of system calls is what this rests on. Landlock, which denies the file
/// system once more, is best effort: a system without it is as good.
pub fn confine() -> Result<(), Box<dyn std::error::Error>> {
    close_inherited()?;
    // One thread, the caller's: the pool's would need `clone`.
    rayon::ThreadPoolBuilder::new().num_threads(1).use_current_thread().build_global()?;
    Ruleset::default().handle_access(AccessFs::from_all(ABI::V5))?.create()?.restrict_self()?;
    let rules = ALLOWED.iter().map(|&call| (call, Vec::new())).collect();
    let filter: BpfProgram =
        SeccompFilter::new(rules, SeccompAction::KillProcess, SeccompAction::Allow, std::env::consts::ARCH.try_into()?)?.try_into()?;
    Ok(seccompiler::apply_filter(&filter)?)
}

/// Close what else the parent left open for this process, by accident: it is not the verifier's to use.
fn close_inherited() -> Result<(), Box<dyn std::error::Error>> {
    let open: Vec<i32> = std::fs::read_dir("/proc/self/fd")?.map(|fd| Ok(fd?.file_name().to_str().ok_or("a number")?.parse()?))
        .collect::<Result<_, Box<dyn std::error::Error>>>()?;
    for fd in open.into_iter().filter(|&fd| fd > 2) {
        match nix::unistd::close(fd) {
            // That of the listing itself.
            Ok(()) | Err(nix::errno::Errno::EBADF) => {}
            Err(e) => return Err(e.into()),
        }
    }
    Ok(())
}
