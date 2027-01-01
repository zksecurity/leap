//! Linux process sandbox backed by Landlock LSM, seccomp-BPF, and a subreaper supervisor.
//!
//! Used by `leap check` / `lake check` to confine untrusted project builds and isolated decoders
//! without requiring `bwrap` or unprivileged user namespaces.
//!
//! Security floor and boundaries:
//! - Requires Linux Landlock ABI >= 3 (Linux >= 6.2) so `LANDLOCK_ACCESS_FS_TRUNCATE` is always
//!   mediated; fails closed on older kernels or when Landlock is disabled.
//! - On Landlock ABI >= 6 (Linux >= 6.12), `LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET` and
//!   `LANDLOCK_SCOPE_SIGNAL` are additionally enabled. Below ABI 6, Landlock does not scope signals
//!   to other same-UID processes; pathname and abstract `AF_UNIX` socket connections are blocked at
//!   every ABI by the seccomp filter (only anonymous connected `(AF_UNIX, SOCK_STREAM | SOCK_SEQPACKET, 0)`
//!   socketpairs are allowed).
//! - At every ABI, metadata changes (`chmod`, `chown`, `utime`, extended attributes) on reachable
//!   paths are outside Landlock's access model.
//! - Every child of `run_sandboxed` runs inside a dedicated supervisor (`PR_SET_CHILD_SUBREAPER`,
//!   `PR_SET_DUMPABLE = 0`) that kills the child's process group and loops until `waitpid(-1)`
//!   returns `ECHILD`, guaranteeing zero surviving descendants before `run_sandboxed` returns.
#![deny(unsafe_op_in_unsafe_fn)]

use std::ffi::{CString, OsString};
use std::io::Read;
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};

/// Minimum Linux Landlock ABI required by the sandbox (ABI 3 = Linux >= 6.2, covering `TRUNCATE`).
pub const MIN_LANDLOCK_ABI: u32 = 3;

/// Maximum bytes retained per captured stream (`stdout` / `stderr`) from an untrusted child process.
/// Excess output is drained and discarded until EOF so the child never deadlocks on a full pipe while
/// the unsandboxed parent stays bounded in memory.
pub const MAX_CAPTURE_BYTES: usize = 16 * 1024 * 1024;

/// Read up to `max` bytes from `reader`, draining and discarding any excess until EOF.
pub fn read_bounded(mut reader: impl Read, max: usize) -> Vec<u8> {
    let mut out = Vec::new();
    let mut buf = [0u8; 8192];
    let mut truncated = false;
    loop {
        match reader.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => {
                if !truncated {
                    let rem = max.saturating_sub(out.len());
                    if n <= rem {
                        out.extend_from_slice(&buf[..n]);
                    } else {
                        out.extend_from_slice(&buf[..rem]);
                        out.extend_from_slice(b"\n... (output truncated)\n");
                        truncated = true;
                    }
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(_) => break,
        }
    }
    out
}

/// Filesystem and syscall confinement policy for a single sandboxed command or current process.
#[derive(Clone, Debug)]
pub struct SandboxPolicy {
    /// Additional directories or files granted read-only access on top of minimal system paths.
    pub ro_paths: Vec<PathBuf>,
    /// Directories or files granted read-write access (e.g. `.lake`, private `$TMPDIR`).
    pub rw_paths: Vec<PathBuf>,
    /// Whether network syscalls (`AF_INET`/`AF_INET6`/`AF_NETLINK`) are permitted (e.g. Phase 1
    /// dependency resolution). In every phase, seccomp still blocks non-native/x32 syscalls,
    /// `io_uring_setup`, SysV IPC, `mq_open`, `ptrace`, `process_vm_{readv,writev}`, non-allowlisted
    /// `socket` domains (including `AF_UNIX`), and every `socketpair` except
    /// `(AF_UNIX, SOCK_STREAM | SOCK_SEQPACKET [| NONBLOCK | CLOEXEC], 0)`.
    /// When `false`, `socket`, `connect`, `bind`, `listen`, `accept`, and `accept4` are all denied.
    pub allow_network: bool,
    /// Whether `/proc` is granted read-only as a whole (for multi-process build phases whose forked
    /// workers/lanes inspect `/proc/self/task`, `/proc/self/status`, and child `/proc/<pid>` stats).
    /// When `true`, world-readable files such as `/proc/<pid>/{cmdline,status,stat}` of other processes
    /// stay readable while Landlock's ptrace restriction denies ptrace-gated files (`/proc/<pid>/{environ,maps,mem}`)
    /// of processes outside the sandbox domain. When `false` (single-process phases such as the decoder
    /// child), `/proc` is narrowed to `/proc/self` plus fixed system pseudo-files.
    pub allow_whole_proc: bool,
}

/// Captured exit status and standard streams of a sandboxed command.
#[derive(Debug)]
pub struct SandboxOutput {
    pub exit_code: i32,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

impl SandboxOutput {
    pub fn success(&self) -> bool {
        self.exit_code == 0
    }
}

/// Probe whether this kernel supports the sandbox (Linux Landlock ABI >= `MIN_LANDLOCK_ABI`).
/// Fails closed if Landlock is unavailable, disabled, or below the minimum ABI floor.
pub fn probe_available() -> Result<u32, String> {
    #[cfg(target_os = "linux")]
    {
        // SAFETY: `landlock_create_ruleset(NULL, 0, LANDLOCK_CREATE_RULESET_VERSION)` is a
        // read-only kernel ABI query that takes no pointers and mutates no process state.
        let abi = unsafe {
            libc::syscall(
                NR_LANDLOCK_CREATE_RULESET,
                std::ptr::null::<libc::c_void>(),
                0usize,
                LANDLOCK_CREATE_RULESET_VERSION,
            )
        };
        if abi < MIN_LANDLOCK_ABI as libc::c_long {
            let err = std::io::Error::last_os_error();
            return Err(format!(
                "Landlock sandbox requires ABI >= {MIN_LANDLOCK_ABI} (Linux >= 6.2 with CONFIG_SECURITY_LANDLOCK; got abi={abi}, {err})"
            ));
        }
        Ok(abi as u32)
    }
    #[cfg(not(target_os = "linux"))]
    {
        Err("sandbox is currently supported on Linux (Landlock + seccomp) only".into())
    }
}

/// Permanently confine the current process (and any threads/children it spawns afterward) with
/// Landlock + seccomp according to `policy`. Must be called before spawning worker threads or
/// opening untrusted files (e.g. at the start of `--leanchecker-decode-child`).
#[cfg(target_os = "linux")]
pub fn confine_current_process(policy: &SandboxPolicy) -> Result<(), String> {
    let abi = probe_available()?;
    // Landlock and seccomp without TSYNC confine the calling thread and threads spawned afterwards;
    // require a single-threaded process so no pre-existing thread can remain unconfined.
    let tasks = std::fs::read_dir("/proc/self/task")
        .map_err(|e| format!("read /proc/self/task before confinement: {e}"))?
        .filter_map(Result::ok)
        .count();
    if tasks != 1 {
        return Err(format!(
            "confine_current_process requires a single-threaded process (found {tasks} threads)"
        ));
    }
    let ro_c: Vec<CString> = policy.ro_paths.iter().map(|p| path_to_cstring(p)).collect::<Result<_, _>>()?;
    let rw_c: Vec<CString> = policy.rw_paths.iter().map(|p| path_to_cstring(p)).collect::<Result<_, _>>()?;
    let ro_ptrs: Vec<*const libc::c_char> = ro_c.iter().map(|s| s.as_ptr()).collect();
    let rw_ptrs: Vec<*const libc::c_char> = rw_c.iter().map(|s| s.as_ptr()).collect();
    // SAFETY: `ro_ptrs` and `rw_ptrs` point to valid NUL-terminated `CString`s kept alive across
    // both calls; `apply_landlock` and `apply_seccomp` only invoke Linux confinement syscalls.
    unsafe {
        let _ = libc::prctl(libc::PR_SET_DUMPABLE, 0, 0, 0, 0);
        if apply_landlock(abi, &ro_ptrs, &rw_ptrs, policy.allow_whole_proc) < 0 {
            return Err(format!("Landlock confinement failed: {}", std::io::Error::last_os_error()));
        }
        if apply_seccomp(policy.allow_network) < 0 {
            return Err(format!("seccomp confinement failed: {}", std::io::Error::last_os_error()));
        }
    }
    let _ = (&ro_c, &rw_c);
    Ok(())
}

#[cfg(not(target_os = "linux"))]
pub fn confine_current_process(_policy: &SandboxPolicy) -> Result<(), String> {
    Err("sandbox is currently supported on Linux (Landlock + seccomp) only".into())
}

/// Execute `program` with `args`, exact environment `envs`, and working directory `cwd` inside
/// a Landlock + seccomp + subreaper sandbox.
#[cfg(target_os = "linux")]
pub fn run_sandboxed(
    program: &Path,
    args: &[OsString],
    envs: &[(OsString, OsString)],
    cwd: &Path,
    policy: &SandboxPolicy,
) -> Result<SandboxOutput, String> {
    let abi = probe_available()?;

    let prog_c = path_to_cstring(program)?;
    let cwd_c = path_to_cstring(cwd)?;

    let mut argv_c: Vec<CString> = Vec::with_capacity(args.len() + 1);
    argv_c.push(prog_c.clone());
    for a in args {
        argv_c.push(os_to_cstring(a)?);
    }
    let argv_ptrs: Vec<*const libc::c_char> =
        argv_c.iter().map(|s| s.as_ptr()).chain(std::iter::once(std::ptr::null())).collect();

    let mut env_c: Vec<CString> = Vec::with_capacity(envs.len());
    for (k, v) in envs {
        let mut bytes = Vec::with_capacity(k.len() + 1 + v.len());
        bytes.extend_from_slice(k.as_bytes());
        bytes.push(b'=');
        bytes.extend_from_slice(v.as_bytes());
        env_c.push(CString::new(bytes).map_err(|_| "environment variable contains NUL byte".to_string())?);
    }
    let env_ptrs: Vec<*const libc::c_char> =
        env_c.iter().map(|s| s.as_ptr()).chain(std::iter::once(std::ptr::null())).collect();

    let ro_c: Vec<CString> = policy.ro_paths.iter().map(|p| path_to_cstring(p)).collect::<Result<_, _>>()?;
    let rw_c: Vec<CString> = policy.rw_paths.iter().map(|p| path_to_cstring(p)).collect::<Result<_, _>>()?;
    let ro_ptrs: Vec<*const libc::c_char> = ro_c.iter().map(|s| s.as_ptr()).collect();
    let rw_ptrs: Vec<*const libc::c_char> = rw_c.iter().map(|s| s.as_ptr()).collect();

    let (out_r, out_w) = make_cloexec_pipe()?;
    let (err_r, err_w) = make_cloexec_pipe()?;

    let out_w_fd = out_w.as_raw_fd();
    let err_w_fd = err_w.as_raw_fd();

    // SAFETY: All strings, pointer arrays, and BPF filter instructions are prebuilt before `fork()`.
    // Both the supervisor child and the sandboxed grandchild perform only async-signal-safe raw
    // syscalls (no Rust allocator, `opendir`/`readdir`, stdio locks, or panics) before `execve`/`_exit`.
    let sup_pid = unsafe { libc::fork() };
    if sup_pid < 0 {
        return Err(format!("sandbox fork failed: {}", std::io::Error::last_os_error()));
    }
    if sup_pid == 0 {
        // Supervisor process: drop parent read ends, become subreaper, fork the sandboxed target.
        // SAFETY: We are in the freshly forked supervisor; all calls below are async-signal-safe syscalls.
        unsafe {
            libc::close(out_r.as_raw_fd());
            libc::close(err_r.as_raw_fd());
            let _ = libc::prctl(libc::PR_SET_DUMPABLE, 0, 0, 0, 0);
            let _ = libc::prctl(libc::PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0);

            let child_pid = libc::fork();
            if child_pid < 0 {
                libc::_exit(123);
            }
            if child_pid == 0 {
                let _ = libc::setsid();
                let devnull = libc::open(c"/dev/null".as_ptr(), libc::O_RDONLY | libc::O_CLOEXEC);
                if devnull >= 0 {
                    let _ = libc::dup2(devnull, 0);
                    if devnull > 2 {
                        libc::close(devnull);
                    }
                }
                if libc::dup2(out_w_fd, 1) < 0 || libc::dup2(err_w_fd, 2) < 0 {
                    libc::_exit(126);
                }
                close_non_stdio_fds();
                if libc::chdir(cwd_c.as_ptr()) != 0 {
                    libc::_exit(126);
                }
                if apply_landlock(abi, &ro_ptrs, &rw_ptrs, policy.allow_whole_proc) < 0 {
                    libc::_exit(125);
                }
                if apply_seccomp(policy.allow_network) < 0 {
                    libc::_exit(124);
                }
                libc::execve(prog_c.as_ptr(), argv_ptrs.as_ptr(), env_ptrs.as_ptr());
                libc::_exit(127);
            }

            libc::close(out_w_fd);
            libc::close(err_w_fd);
            // Wait without reaping (`WNOWAIT`) so `child_pid` still holds its PGID while we
            // SIGKILL its process group, eliminating any PGID-recycling window before reaping it.
            let mut si: libc::siginfo_t = std::mem::zeroed();
            loop {
                let r = libc::waitid(libc::P_PID, child_pid as libc::id_t, &mut si, libc::WEXITED | libc::WNOWAIT);
                if r == 0 {
                    break;
                }
                if std::io::Error::last_os_error().raw_os_error() != Some(libc::EINTR) {
                    break;
                }
            }
            let _ = libc::kill(-child_pid, libc::SIGKILL);
            let mut st: libc::c_int = 0;
            loop {
                let r = libc::waitpid(child_pid, &mut st, 0);
                if r >= 0 {
                    break;
                }
                if std::io::Error::last_os_error().raw_os_error() != Some(libc::EINTR) {
                    st = 1 << 8;
                    break;
                }
            }
            reap_all_descendants(libc::getpid());
            if libc::WIFEXITED(st) {
                libc::_exit(libc::WEXITSTATUS(st));
            }
            if libc::WIFSIGNALED(st) {
                libc::_exit(128 + libc::WTERMSIG(st));
            }
            libc::_exit(1);
        }
    }

    // Parent process: close write ends so EOF arrives once the target and all descendants are reaped.
    drop(out_w);
    drop(err_w);

    let out_file = std::fs::File::from(out_r);
    let err_file = std::fs::File::from(err_r);
    let err_thread = std::thread::spawn(move || read_bounded(err_file, MAX_CAPTURE_BYTES));
    let stdout = read_bounded(out_file, MAX_CAPTURE_BYTES);
    let stderr = err_thread.join().unwrap_or_default();

    let mut st: libc::c_int = 0;
    loop {
        // SAFETY: `sup_pid` is our direct child process from `fork()` above.
        let r = unsafe { libc::waitpid(sup_pid, &mut st, 0) };
        if r >= 0 {
            break;
        }
        let err = std::io::Error::last_os_error();
        if err.raw_os_error() != Some(libc::EINTR) {
            return Err(format!("waitpid on sandbox supervisor failed: {err}"));
        }
    }

    // Keep pre-fork backing buffers alive past the fork/wait.
    let _ = (&argv_c, &env_c, &ro_c, &rw_c);

    let exit_code = if libc::WIFEXITED(st) {
        libc::WEXITSTATUS(st)
    } else if libc::WIFSIGNALED(st) {
        128 + libc::WTERMSIG(st)
    } else {
        1
    };

    Ok(SandboxOutput { exit_code, stdout, stderr })
}

#[cfg(not(target_os = "linux"))]
pub fn run_sandboxed(
    _program: &Path,
    _args: &[OsString],
    _envs: &[(OsString, OsString)],
    _cwd: &Path,
    _policy: &SandboxPolicy,
) -> Result<SandboxOutput, String> {
    Err("sandbox is currently supported on Linux (Landlock + seccomp) only".into())
}

// ---------------------------------------------------------------------------
// Linux syscall numbers, Landlock ABI, and BPF seccomp implementation
// ---------------------------------------------------------------------------

#[cfg(target_os = "linux")]
const NR_LANDLOCK_CREATE_RULESET: libc::c_long = 444;
#[cfg(target_os = "linux")]
const NR_LANDLOCK_ADD_RULE: libc::c_long = 445;
#[cfg(target_os = "linux")]
const NR_LANDLOCK_RESTRICT_SELF: libc::c_long = 446;
#[cfg(target_os = "linux")]
const NR_CLOSE_RANGE: libc::c_long = 436;
#[cfg(target_os = "linux")]
const NR_IO_URING_SETUP: u32 = 425;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod arch {
    pub const EXPECTED_AUDIT_ARCH: u32 = 0xC000_003E; // AUDIT_ARCH_X86_64
    pub const HAS_X32_GUARD: bool = true;
    pub const X32_SYSCALL_BIT: u32 = 0x4000_0000;
    pub const NR_SOCKET: u32 = 41;
    pub const NR_CONNECT: u32 = 42;
    pub const NR_ACCEPT: u32 = 43;
    pub const NR_BIND: u32 = 49;
    pub const NR_LISTEN: u32 = 50;
    pub const NR_SOCKETPAIR: u32 = 53;
    pub const NR_ACCEPT4: u32 = 288;
    pub const NR_SHMGET: u32 = 29;
    pub const NR_SHMAT: u32 = 30;
    pub const NR_SEMGET: u32 = 64;
    pub const NR_MSGGET: u32 = 68;
    pub const NR_MQ_OPEN: u32 = 240;
    pub const NR_PTRACE: u32 = 101;
    pub const NR_PROCESS_VM_READV: u32 = 310;
    pub const NR_PROCESS_VM_WRITEV: u32 = 311;
    pub const NR_GETDENTS64: libc::c_long = 217;
    pub const NR_SECCOMP: libc::c_long = 317;
}

#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
mod arch {
    pub const EXPECTED_AUDIT_ARCH: u32 = 0xC000_00B7; // AUDIT_ARCH_AARCH64
    pub const HAS_X32_GUARD: bool = false;
    pub const X32_SYSCALL_BIT: u32 = 0;
    pub const NR_SOCKET: u32 = 198;
    pub const NR_SOCKETPAIR: u32 = 199;
    pub const NR_BIND: u32 = 200;
    pub const NR_LISTEN: u32 = 201;
    pub const NR_ACCEPT: u32 = 202;
    pub const NR_CONNECT: u32 = 203;
    pub const NR_ACCEPT4: u32 = 242;
    pub const NR_SHMGET: u32 = 194;
    pub const NR_SHMAT: u32 = 196;
    pub const NR_SEMGET: u32 = 190;
    pub const NR_MSGGET: u32 = 186;
    pub const NR_MQ_OPEN: u32 = 180;
    pub const NR_PTRACE: u32 = 117;
    pub const NR_PROCESS_VM_READV: u32 = 270;
    pub const NR_PROCESS_VM_WRITEV: u32 = 271;
    pub const NR_GETDENTS64: libc::c_long = 61;
    pub const NR_SECCOMP: libc::c_long = 277;
}

#[cfg(target_os = "linux")]
const LANDLOCK_CREATE_RULESET_VERSION: u32 = 1 << 0;
#[cfg(target_os = "linux")]
const LANDLOCK_RULE_PATH_BENEATH: u32 = 1;

#[cfg(target_os = "linux")]
const LL_FS_EXECUTE: u64 = 1 << 0;
#[cfg(target_os = "linux")]
const LL_FS_WRITE_FILE: u64 = 1 << 1;
#[cfg(target_os = "linux")]
const LL_FS_READ_FILE: u64 = 1 << 2;
#[cfg(target_os = "linux")]
const LL_FS_READ_DIR: u64 = 1 << 3;
#[cfg(target_os = "linux")]
const LL_FS_REMOVE_DIR: u64 = 1 << 4;
#[cfg(target_os = "linux")]
const LL_FS_REMOVE_FILE: u64 = 1 << 5;
#[cfg(target_os = "linux")]
const LL_FS_MAKE_CHAR: u64 = 1 << 6;
#[cfg(target_os = "linux")]
const LL_FS_MAKE_DIR: u64 = 1 << 7;
#[cfg(target_os = "linux")]
const LL_FS_MAKE_REG: u64 = 1 << 8;
#[cfg(target_os = "linux")]
const LL_FS_MAKE_SOCK: u64 = 1 << 9;
#[cfg(target_os = "linux")]
const LL_FS_MAKE_FIFO: u64 = 1 << 10;
#[cfg(target_os = "linux")]
const LL_FS_MAKE_BLOCK: u64 = 1 << 11;
#[cfg(target_os = "linux")]
const LL_FS_MAKE_SYM: u64 = 1 << 12;
#[cfg(target_os = "linux")]
const LL_FS_REFER: u64 = 1 << 13;
#[cfg(target_os = "linux")]
const LL_FS_TRUNCATE: u64 = 1 << 14;
#[cfg(target_os = "linux")]
const LL_FS_IOCTL_DEV: u64 = 1 << 15;
#[cfg(target_os = "linux")]
const LL_SCOPE_ABSTRACT_UNIX_SOCKET: u64 = 1 << 0;
#[cfg(target_os = "linux")]
const LL_SCOPE_SIGNAL: u64 = 1 << 1;

#[cfg(target_os = "linux")]
#[repr(C)]
struct LandlockRulesetAttr {
    handled_access_fs: u64,
    handled_access_net: u64,
    scoped: u64,
}

#[cfg(target_os = "linux")]
#[repr(C, packed)]
struct LandlockPathBeneathAttr {
    allowed_access: u64,
    parent_fd: i32,
}

#[cfg(target_os = "linux")]
fn path_to_cstring(p: &Path) -> Result<CString, String> {
    CString::new(p.as_os_str().as_bytes())
        .map_err(|_| format!("path contains NUL byte: {}", p.display()))
}

#[cfg(target_os = "linux")]
fn os_to_cstring(s: &OsString) -> Result<CString, String> {
    CString::new(s.as_bytes()).map_err(|_| "argument contains NUL byte".to_string())
}

#[cfg(target_os = "linux")]
fn make_cloexec_pipe() -> Result<(OwnedFd, OwnedFd), String> {
    let mut fds = [-1i32; 2];
    // SAFETY: `fds` is a valid 2-element `i32` array; on success Linux initializes both fds with `O_CLOEXEC`.
    if unsafe { libc::pipe2(fds.as_mut_ptr(), libc::O_CLOEXEC) } != 0 {
        return Err(format!("pipe2 failed: {}", std::io::Error::last_os_error()));
    }
    // SAFETY: Both fds are newly created open pipe descriptors owned exclusively by us.
    unsafe { Ok((OwnedFd::from_raw_fd(fds[0]), OwnedFd::from_raw_fd(fds[1]))) }
}

/// Directory-only Landlock filesystem rights (passing these on a non-directory fd yields `EINVAL`).
#[cfg(target_os = "linux")]
const LL_FS_DIR_ONLY: u64 = LL_FS_READ_DIR
    | LL_FS_REMOVE_DIR
    | LL_FS_REMOVE_FILE
    | LL_FS_MAKE_CHAR
    | LL_FS_MAKE_DIR
    | LL_FS_MAKE_REG
    | LL_FS_MAKE_SOCK
    | LL_FS_MAKE_FIFO
    | LL_FS_MAKE_BLOCK
    | LL_FS_MAKE_SYM
    | LL_FS_REFER;

/// Add a single Landlock `PATH_BENEATH` rule for a NUL-terminated path (no-op if path doesn't exist).
/// Automatically strips directory-only rights when the target is not a directory (`fstat`), because
/// Linux `landlock_add_rule` rejects directory rights on regular files/devices with `EINVAL`.
#[cfg(target_os = "linux")]
unsafe fn add_path_rule(rfd: libc::c_int, path: *const libc::c_char, access: u64) {
    // SAFETY: `path` is a valid NUL-terminated C string; `rfd` is a valid Landlock ruleset fd.
    unsafe {
        let fd = libc::open(path, libc::O_PATH | libc::O_CLOEXEC);
        if fd < 0 {
            return;
        }
        let mut st: libc::stat = std::mem::zeroed();
        let allowed = if libc::fstat(fd, &mut st) == 0 && (st.st_mode & libc::S_IFMT) != libc::S_IFDIR {
            access & !LL_FS_DIR_ONLY
        } else {
            access
        };
        if allowed != 0 {
            let attr = LandlockPathBeneathAttr { allowed_access: allowed, parent_fd: fd };
            let _ = libc::syscall(
                NR_LANDLOCK_ADD_RULE,
                rfd,
                LANDLOCK_RULE_PATH_BENEATH,
                std::ptr::addr_of!(attr),
                0u32,
            );
        }
        libc::close(fd);
    }
}

#[cfg(target_os = "linux")]
unsafe fn apply_landlock(
    abi: u32,
    ro_ptrs: &[*const libc::c_char],
    rw_ptrs: &[*const libc::c_char],
    allow_whole_proc: bool,
) -> i32 {
    if abi < MIN_LANDLOCK_ABI {
        return -1;
    }
    let fs_read = LL_FS_EXECUTE | LL_FS_READ_FILE | LL_FS_READ_DIR;
    let fs_read_file = LL_FS_EXECUTE | LL_FS_READ_FILE;
    let mut fs_write = LL_FS_WRITE_FILE
        | LL_FS_REMOVE_DIR
        | LL_FS_REMOVE_FILE
        | LL_FS_MAKE_CHAR
        | LL_FS_MAKE_DIR
        | LL_FS_MAKE_REG
        | LL_FS_MAKE_SOCK
        | LL_FS_MAKE_FIFO
        | LL_FS_MAKE_BLOCK
        | LL_FS_MAKE_SYM
        | LL_FS_REFER
        | LL_FS_TRUNCATE;
    if abi >= 5 {
        fs_write |= LL_FS_IOCTL_DEV;
    }

    let attr = LandlockRulesetAttr {
        handled_access_fs: fs_read | fs_write,
        handled_access_net: 0,
        scoped: if abi >= 6 { LL_SCOPE_ABSTRACT_UNIX_SOCKET | LL_SCOPE_SIGNAL } else { 0 },
    };
    let attr_sz = if abi >= 6 {
        std::mem::size_of::<LandlockRulesetAttr>()
    } else {
        std::mem::size_of::<u64>()
    };
    // SAFETY: `attr` matches Linux's `struct landlock_ruleset_attr` layout for the queried ABI size;
    // all path pointers in `SYS_RO_DIRS`, `SYS_RO_FILES`, `ro_ptrs`, and `rw_ptrs` are valid NUL-terminated C strings.
    unsafe {
        let rfd = libc::syscall(NR_LANDLOCK_CREATE_RULESET, &attr as *const _, attr_sz, 0u32) as libc::c_int;
        if rfd < 0 {
            return -1;
        }
        // System directories needed for dynamic linking, compilers, git, and CPU topology.
        // Never grant `/dev` whole (avoids exposing `/dev/shm` and user terminals).
        // Under single-process confinement (`allow_whole_proc == false`, used by the decoder
        // child), `/proc` is narrowed to `/proc/self` + fixed system
        // pseudo-files. Multi-process build phases (`allow_whole_proc == true`) need `/proc`
        // read-only so forked build workers/lanes can inspect their own `/proc/self/task` and
        // `/proc/self/status` without a PID namespace; world-readable `/proc/<pid>/{cmdline,status,stat}`
        // remain readable there while Landlock's ptrace restriction denies ptrace-gated files
        // (`/proc/<pid>/{environ,maps,mem}`) of processes outside the sandbox domain.
        const SYS_RO_DIRS: &[&std::ffi::CStr] = &[
            c"/usr",
            c"/lib",
            c"/lib64",
            c"/bin",
            c"/sbin",
            c"/etc",
            c"/sys/devices/system/cpu",
        ];
        for p in SYS_RO_DIRS {
            add_path_rule(rfd, p.as_ptr(), fs_read);
        }
        if allow_whole_proc {
            add_path_rule(rfd, c"/proc".as_ptr(), fs_read);
        } else {
            add_path_rule(rfd, c"/proc/self".as_ptr(), fs_read);
        }
        const SYS_RO_FILES: &[&std::ffi::CStr] = &[
            c"/dev/zero",
            c"/dev/urandom",
            c"/dev/random",
            c"/proc/stat",
            c"/proc/meminfo",
            c"/proc/cpuinfo",
            c"/proc/vmstat",
            c"/proc/sys/vm/overcommit_memory",
            c"/proc/sys/kernel/random/uuid",
        ];
        for p in SYS_RO_FILES {
            add_path_rule(rfd, p.as_ptr(), fs_read_file);
        }
        // Allow reading/writing `/dev/null` (common in scripts, git, clang, and compilers).
        add_path_rule(rfd, c"/dev/null".as_ptr(), LL_FS_READ_FILE | LL_FS_WRITE_FILE);
        for &p in ro_ptrs {
            add_path_rule(rfd, p, fs_read);
        }
        for &p in rw_ptrs {
            add_path_rule(rfd, p, fs_read | fs_write);
        }
        if libc::prctl(libc::PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0 {
            libc::close(rfd);
            return -1;
        }
        let rc = libc::syscall(NR_LANDLOCK_RESTRICT_SELF, rfd, 0u32) as i32;
        libc::close(rfd);
        rc
    }
}

#[cfg(target_os = "linux")]
const SECCOMP_SET_MODE_FILTER: u32 = 1;
#[cfg(target_os = "linux")]
const SECCOMP_RET_KILL_PROCESS: u32 = 0x8000_0000;
#[cfg(target_os = "linux")]
const SECCOMP_RET_ERRNO: u32 = 0x0005_0000;
#[cfg(target_os = "linux")]
const SECCOMP_RET_ALLOW: u32 = 0x7FFF_0000;

#[cfg(target_os = "linux")]
const BPF_LD: u16 = 0x00;
#[cfg(target_os = "linux")]
const BPF_W: u16 = 0x00;
#[cfg(target_os = "linux")]
const BPF_ABS: u16 = 0x20;
#[cfg(target_os = "linux")]
const BPF_ALU: u16 = 0x04;
#[cfg(target_os = "linux")]
const BPF_AND: u16 = 0x50;
#[cfg(target_os = "linux")]
const BPF_JMP: u16 = 0x05;
#[cfg(target_os = "linux")]
const BPF_JEQ: u16 = 0x10;
#[cfg(target_os = "linux")]
const BPF_JGE: u16 = 0x30;
#[cfg(target_os = "linux")]
const BPF_K: u16 = 0x00;
#[cfg(target_os = "linux")]
const BPF_RET: u16 = 0x06;

// Offsets inside Linux `struct seccomp_data { int nr; __u32 arch; __u64 instruction_pointer; __u64 args[6]; }`.
#[cfg(target_os = "linux")]
const OFF_NR: u32 = 0;
#[cfg(target_os = "linux")]
const OFF_ARCH: u32 = 4;
#[cfg(target_os = "linux")]
const OFF_ARG0_LO: u32 = 16;
#[cfg(target_os = "linux")]
const OFF_ARG1_LO: u32 = 24;
#[cfg(target_os = "linux")]
const OFF_ARG2_LO: u32 = 32;
#[cfg(target_os = "linux")]
const OFF_ARG2_HI: u32 = 36;

#[cfg(target_os = "linux")]
#[inline]
const fn bpf_stmt(code: u16, k: u32) -> libc::sock_filter {
    libc::sock_filter { code, jt: 0, jf: 0, k }
}

#[cfg(target_os = "linux")]
#[inline]
const fn bpf_jump(code: u16, k: u32, jt: u8, jf: u8) -> libc::sock_filter {
    libc::sock_filter { code, jt, jf, k }
}

/// Install the BPF seccomp filter in the sandboxed process (async-signal-safe, stack-allocated).
/// Always enforces native arch + x32 guard + base IPC/ptrace/io_uring denials + `AF_UNIX` blocking
/// (only anonymous connected `(AF_UNIX, SOCK_STREAM | SOCK_SEQPACKET [| NONBLOCK | CLOEXEC], 0)` socketpairs are allowed).
/// When `allow_network` is `true`, `socket` is restricted to `AF_INET`, `AF_INET6`, and `AF_NETLINK`.
/// When `allow_network` is `false`, all `socket`/`connect`/`bind`/`listen`/`accept`/`accept4` calls are denied.
#[cfg(target_os = "linux")]
unsafe fn apply_seccomp(allow_network: bool) -> i32 {
    let mut prog = [bpf_stmt(0, 0); 96];
    let mut n = 0usize;
    let eacces = SECCOMP_RET_ERRNO | (libc::EACCES as u32);

    // 1. Architecture check (blocks 32-bit int 0x80 / compat syscalls).
    prog[n] = bpf_stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARCH);
    n += 1;
    prog[n] = bpf_jump(BPF_JMP | BPF_JEQ | BPF_K, arch::EXPECTED_AUDIT_ARCH, 1, 0);
    n += 1;
    prog[n] = bpf_stmt(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS);
    n += 1;

    // 2. Load syscall number (+ x32 bit guard on x86-64).
    prog[n] = bpf_stmt(BPF_LD | BPF_W | BPF_ABS, OFF_NR);
    n += 1;
    if arch::HAS_X32_GUARD {
        prog[n] = bpf_jump(BPF_JMP | BPF_JGE | BPF_K, arch::X32_SYSCALL_BIT, 0, 1);
        n += 1;
        prog[n] = bpf_stmt(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS);
        n += 1;
    }

    // 3. Unconditionally blocked syscalls -> EACCES (active in both network and offline phases).
    let base_deny = [
        NR_IO_URING_SETUP,
        arch::NR_SHMGET,
        arch::NR_SHMAT,
        arch::NR_MSGGET,
        arch::NR_SEMGET,
        arch::NR_MQ_OPEN,
        arch::NR_PTRACE,
        arch::NR_PROCESS_VM_READV,
        arch::NR_PROCESS_VM_WRITEV,
    ];
    for nr in base_deny {
        prog[n] = bpf_jump(BPF_JMP | BPF_JEQ | BPF_K, nr, 0, 1);
        n += 1;
        prog[n] = bpf_stmt(BPF_RET | BPF_K, eacces);
        n += 1;
    }

    if !allow_network {
        let sock_deny = [
            arch::NR_SOCKET,
            arch::NR_CONNECT,
            arch::NR_BIND,
            arch::NR_LISTEN,
            arch::NR_ACCEPT,
            arch::NR_ACCEPT4,
        ];
        for nr in sock_deny {
            prog[n] = bpf_jump(BPF_JMP | BPF_JEQ | BPF_K, nr, 0, 1);
            n += 1;
            prog[n] = bpf_stmt(BPF_RET | BPF_K, eacces);
            n += 1;
        }
    } else {
        // Network phase (Phase 1): allow-list ONLY AF_INET, AF_INET6, and AF_NETLINK for HTTPS/DNS/git,
        // denying AF_UNIX and all other socket domains (AF_VSOCK, AF_PACKET, AF_ALG, etc.) with EACCES.
        prog[n] = bpf_jump(BPF_JMP | BPF_JEQ | BPF_K, arch::NR_SOCKET, 0, 6);
        n += 1;
        prog[n] = bpf_stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARG0_LO);
        n += 1;
        prog[n] = bpf_jump(BPF_JMP | BPF_JEQ | BPF_K, libc::AF_INET as u32, 3, 0);
        n += 1;
        prog[n] = bpf_jump(BPF_JMP | BPF_JEQ | BPF_K, libc::AF_INET6 as u32, 2, 0);
        n += 1;
        prog[n] = bpf_jump(BPF_JMP | BPF_JEQ | BPF_K, libc::AF_NETLINK as u32, 1, 0);
        n += 1;
        prog[n] = bpf_stmt(BPF_RET | BPF_K, eacces);
        n += 1;
        prog[n] = bpf_stmt(BPF_LD | BPF_W | BPF_ABS, OFF_NR);
        n += 1;
    }

    // In all phases, socketpair allows ONLY anonymous connected (AF_UNIX, SOCK_STREAM | SOCK_SEQPACKET [| NONBLOCK | CLOEXEC], 0)
    // pairs (neither can be retargeted to pathname or abstract sockets; Rust `Command::spawn` with `pre_exec` uses
    // `SOCK_SEQPACKET | SOCK_CLOEXEC` on Linux). `SOCK_DGRAM` socketpairs remain denied because `sendto` can target paths.
    let type_mask = !(libc::SOCK_NONBLOCK | libc::SOCK_CLOEXEC) as u32;
    prog[n] = bpf_jump(BPF_JMP | BPF_JEQ | BPF_K, arch::NR_SOCKETPAIR, 0, 12);
    n += 1;
    prog[n] = bpf_stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARG0_LO);
    n += 1;
    prog[n] = bpf_jump(BPF_JMP | BPF_JEQ | BPF_K, libc::AF_UNIX as u32, 0, 9);
    n += 1;
    prog[n] = bpf_stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARG1_LO);
    n += 1;
    prog[n] = bpf_stmt(BPF_ALU | BPF_AND | BPF_K, type_mask);
    n += 1;
    prog[n] = bpf_jump(BPF_JMP | BPF_JEQ | BPF_K, libc::SOCK_STREAM as u32, 1, 0);
    n += 1;
    prog[n] = bpf_jump(BPF_JMP | BPF_JEQ | BPF_K, libc::SOCK_SEQPACKET as u32, 0, 5);
    n += 1;
    prog[n] = bpf_stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARG2_LO);
    n += 1;
    prog[n] = bpf_jump(BPF_JMP | BPF_JEQ | BPF_K, 0, 0, 3);
    n += 1;
    prog[n] = bpf_stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARG2_HI);
    n += 1;
    prog[n] = bpf_jump(BPF_JMP | BPF_JEQ | BPF_K, 0, 0, 1);
    n += 1;
    prog[n] = bpf_stmt(BPF_RET | BPF_K, SECCOMP_RET_ALLOW);
    n += 1;
    prog[n] = bpf_stmt(BPF_RET | BPF_K, eacces);
    n += 1;

    prog[n] = bpf_stmt(BPF_RET | BPF_K, SECCOMP_RET_ALLOW);
    n += 1;

    let fprog = libc::sock_fprog { len: n as libc::c_ushort, filter: prog.as_mut_ptr() };
    // SAFETY: `fprog` points to `n <= prog.len()` valid BPF instructions on the stack,
    // and `PR_SET_NO_NEW_PRIVS` is set before installing the filter.
    unsafe {
        if libc::prctl(libc::PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0 {
            return -1;
        }
        libc::syscall(arch::NR_SECCOMP, SECCOMP_SET_MODE_FILTER, 0u32, &fprog as *const _) as i32
    }
}

/// Async-signal-safe directory entry iteration over numeric entry names using raw `SYS_getdents64`
/// on a stack buffer (no heap allocation, no `opendir`/`readdir`).
#[cfg(target_os = "linux")]
unsafe fn for_each_numeric_dirent(dir_path: *const libc::c_char, mut f: impl FnMut(u32, libc::c_int)) {
    // SAFETY: Uses only raw `open`, `SYS_getdents64`, `close`, and stack-allocated `[u8; 4096]`.
    unsafe {
        let dfd = libc::open(dir_path, libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC);
        if dfd < 0 {
            return;
        }
        let mut buf = [0u8; 4096];
        loop {
            let nread = libc::syscall(arch::NR_GETDENTS64, dfd, buf.as_mut_ptr(), buf.len());
            if nread <= 0 {
                break;
            }
            let nread = nread as usize;
            let mut off = 0usize;
            // Linux `struct linux_dirent64`: d_ino(8) + d_off(8) + d_reclen(2) + d_type(1) + d_name(...)
            while off + 19 <= nread {
                let reclen = u16::from_ne_bytes([buf[off + 16], buf[off + 17]]) as usize;
                if reclen < 19 || off + reclen > nread {
                    break;
                }
                let name_slice = &buf[off + 19..off + reclen];
                if let Some(val) = parse_ascii_u32_nul(name_slice) {
                    f(val, dfd);
                }
                off += reclen;
            }
        }
        libc::close(dfd);
    }
}

/// Close all file descriptors >= 3 (async-signal-safe: `close_range`, with raw `SYS_getdents64` fallback).
#[cfg(target_os = "linux")]
unsafe fn close_non_stdio_fds() {
    // SAFETY: `close_range(3, u32::MAX, 0)` safely closes every open fd >= 3 in this child process;
    // the fallback iterates `/proc/self/fd` with raw `SYS_getdents64` on a stack buffer.
    unsafe {
        if libc::syscall(NR_CLOSE_RANGE, 3u32, u32::MAX, 0u32) == 0 {
            return;
        }
        for_each_numeric_dirent(c"/proc/self/fd".as_ptr(), |fd_u32, dfd| {
            let fd = fd_u32 as libc::c_int;
            if fd > 2 && fd != dfd {
                libc::close(fd);
            }
        });
    }
}

/// Reap and terminate every surviving descendant in the subreaper supervisor (async-signal-safe).
/// Uses the `waitpid(-1, ..., WNOHANG) == -1/ECHILD` fast path (0 `/proc` reads on normal exit)
/// and loops until `ECHILD` so no detached descendant can survive to hold output pipes or access
/// writable sandbox paths.
#[cfg(target_os = "linux")]
unsafe fn reap_all_descendants(self_pid: libc::pid_t) {
    // SAFETY: Called only in the dedicated subreaper supervisor child after its direct child exited;
    // uses only raw async-signal-safe syscalls (`kill`, `waitpid`, `open`, `getdents64`, `read`, `close`, `nanosleep`).
    unsafe {
        let pause = libc::timespec { tv_sec: 0, tv_nsec: 2_000_000 };
        loop {
            loop {
                let r = libc::waitpid(-1, std::ptr::null_mut(), libc::WNOHANG);
                if r > 0 {
                    continue;
                }
                if r == -1 && std::io::Error::last_os_error().raw_os_error() == Some(libc::ECHILD) {
                    return;
                }
                break;
            }
            for_each_numeric_dirent(c"/proc".as_ptr(), |p_u32, _| {
                let p = p_u32 as libc::pid_t;
                if p <= 1 || p == self_pid {
                    return;
                }
                if proc_ppid(p) == Some(self_pid) {
                    let _ = libc::kill(-p, libc::SIGKILL);
                    let _ = libc::kill(p, libc::SIGKILL);
                }
            });
            loop {
                let r = libc::waitpid(-1, std::ptr::null_mut(), libc::WNOHANG);
                if r > 0 {
                    continue;
                }
                if r == -1 && std::io::Error::last_os_error().raw_os_error() == Some(libc::ECHILD) {
                    return;
                }
                break;
            }
            let _ = libc::nanosleep(&pause, std::ptr::null_mut());
        }
    }
}

#[cfg(target_os = "linux")]
fn parse_ascii_u32_nul(bytes: &[u8]) -> Option<u32> {
    let mut val = 0u32;
    let mut len = 0usize;
    for &b in bytes {
        if b == 0 {
            return (len > 0).then_some(val);
        }
        if !b.is_ascii_digit() {
            return None;
        }
        val = val.checked_mul(10)?.checked_add((b - b'0') as u32)?;
        len += 1;
    }
    None
}

/// Read PPID from `/proc/<pid>/stat` using stack buffers only (async-signal-safe).
#[cfg(target_os = "linux")]
unsafe fn proc_ppid(pid: libc::pid_t) -> Option<libc::pid_t> {
    let mut path_buf = [0u8; 48];
    let prefix = b"/proc/";
    let suffix = b"/stat\0";
    let mut pos = 0usize;
    path_buf[pos..pos + prefix.len()].copy_from_slice(prefix);
    pos += prefix.len();
    let mut digits = [0u8; 12];
    let mut dlen = 0usize;
    let mut x = pid as u32;
    if x == 0 {
        digits[0] = b'0';
        dlen = 1;
    } else {
        while x > 0 {
            digits[dlen] = b'0' + (x % 10) as u8;
            x /= 10;
            dlen += 1;
        }
        digits[..dlen].reverse();
    }
    path_buf[pos..pos + dlen].copy_from_slice(&digits[..dlen]);
    pos += dlen;
    path_buf[pos..pos + suffix.len()].copy_from_slice(suffix);

    let mut stat_buf = [0u8; 512];
    // SAFETY: `path_buf` is NUL-terminated; `stat_buf` is stack-allocated.
    let n = unsafe {
        let fd = libc::open(path_buf.as_ptr().cast(), libc::O_RDONLY | libc::O_CLOEXEC);
        if fd < 0 {
            return None;
        }
        let n = libc::read(fd, stat_buf.as_mut_ptr().cast(), stat_buf.len());
        libc::close(fd);
        n
    };
    if n <= 0 {
        return None;
    }
    let slice = &stat_buf[..n as usize];
    let rp = slice.iter().rposition(|&b| b == b')')?;
    // After `") "`, field 3 is state (1 char), then space, then field 4 is ppid.
    let rest = slice.get(rp + 2..)?;
    let sp = rest.iter().position(|&b| b == b' ')?;
    let ppid_bytes = rest.get(sp + 1..)?;
    let mut ppid: i32 = 0;
    let mut any = false;
    for &b in ppid_bytes {
        if !b.is_ascii_digit() {
            break;
        }
        ppid = ppid.checked_mul(10)?.checked_add((b - b'0') as i32)?;
        any = true;
    }
    any.then_some(ppid)
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;
    use std::fs;

    fn test_env(tmp: &Path) -> Vec<(OsString, OsString)> {
        vec![
            (OsString::from("PATH"), OsString::from("/usr/bin:/bin")),
            (OsString::from("HOME"), tmp.as_os_str().to_os_string()),
            (OsString::from("TMPDIR"), tmp.as_os_str().to_os_string()),
        ]
    }

    #[test]
    fn landlock_ro_rw_and_network_confinement() {
        let abi = probe_available().expect("Landlock available on Linux test host");
        assert!(abi >= MIN_LANDLOCK_ABI);

        let root = std::env::temp_dir().join(format!("leap-sandbox-test-{}", std::process::id()));
        let ro_dir = root.join("ro");
        let rw_dir = root.join("rw");
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&ro_dir).unwrap();
        fs::create_dir_all(&rw_dir).unwrap();
        fs::write(ro_dir.join("data.txt"), "hello").unwrap();

        let py = Path::new("/usr/bin/python3");
        if !py.is_file() {
            let _ = fs::remove_dir_all(&root);
            return;
        }

        let policy = SandboxPolicy {
            ro_paths: vec![ro_dir.clone()],
            rw_paths: vec![rw_dir.clone()],
            allow_network: false,
            allow_whole_proc: false,
        };

        let script = r#"
import errno, os, socket, sys
ro, rw = sys.argv[1], sys.argv[2]
assert open(os.path.join(ro, "data.txt")).read() == "hello"
try:
    open(os.path.join(ro, "pwn"), "w").write("x")
    sys.exit(10)
except PermissionError:
    pass
# /proc/1/cmdline and /dev/shm must not be readable.
for forbidden in ("/proc/1/cmdline", "/dev/shm"):
    if os.path.exists(forbidden):
        try:
            if os.path.isdir(forbidden):
                os.listdir(forbidden)
            else:
                open(forbidden, "rb").read(1)
            sys.exit(13)
        except PermissionError:
            pass
open(os.path.join(rw, "ok.txt"), "w").write("ok")
for fam, ty in [(socket.AF_INET, socket.SOCK_DGRAM), (socket.AF_INET6, socket.SOCK_STREAM), (socket.AF_UNIX, socket.SOCK_STREAM)]:
    try:
        socket.socket(fam, ty)
        sys.exit(11)
    except OSError as e:
        assert e.errno == errno.EACCES, e
for ty in (socket.SOCK_STREAM, socket.SOCK_SEQPACKET):
    a, b = socket.socketpair(socket.AF_UNIX, ty)
    a.close(); b.close()
try:
    socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)
    sys.exit(12)
except OSError as e:
    assert e.errno == errno.EACCES, e
print("ALL_OK")
"#;
        let out = run_sandboxed(
            py,
            &[OsString::from("-c"), OsString::from(script), ro_dir.as_os_str().into(), rw_dir.as_os_str().into()],
            &test_env(&rw_dir),
            &rw_dir,
            &policy,
        )
        .expect("run_sandboxed");
        assert!(
            out.success(),
            "strict sandbox test failed: exit={} stdout={} stderr={}",
            out.exit_code,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "ALL_OK");
        assert_eq!(fs::read_to_string(rw_dir.join("ok.txt")).unwrap(), "ok");

        // Verify allow_network=true still enforces base seccomp (io_uring_setup / non-allowlisted socket
        // domains like AF_UNIX and AF_VSOCK -> EACCES) while allowing AF_INET/AF_INET6/AF_NETLINK sockets,
        // and that allow_whole_proc=true still denies reading `/proc/<parent_pid>/environ`.
        let parent_pid = std::process::id();
        let policy_net = SandboxPolicy { allow_network: true, allow_whole_proc: true, ..policy.clone() };
        let script_net = r#"
import ctypes, errno, socket, sys
parent_pid = sys.argv[1]
libc = ctypes.CDLL(None, use_errno=True)
rc = libc.syscall(425, 1, 0) # SYS_io_uring_setup
err = ctypes.get_errno()
assert rc == -1 and err == errno.EACCES, (rc, err)
for fam in (socket.AF_UNIX, 40): # AF_UNIX, AF_VSOCK
    try:
        socket.socket(fam, socket.SOCK_STREAM)
        sys.exit(21)
    except OSError as e:
        assert e.errno == errno.EACCES, (fam, e)
for fam, ty, proto in (
    (socket.AF_INET, socket.SOCK_DGRAM, 0),
    (socket.AF_INET6, socket.SOCK_DGRAM, 0),
    (socket.AF_NETLINK, socket.SOCK_RAW, 0),
):
    s = socket.socket(fam, ty, proto)
    s.close()
try:
    open(f"/proc/{parent_pid}/environ", "rb").read(1)
    sys.exit(22)
except PermissionError:
    pass
print("NET_BASE_OK")
"#;
        let out_net = run_sandboxed(
            py,
            &[OsString::from("-c"), OsString::from(script_net), OsString::from(parent_pid.to_string())],
            &test_env(&rw_dir),
            &rw_dir,
            &policy_net,
        )
        .expect("run_sandboxed net");
        assert!(out_net.success(), "stderr={}", String::from_utf8_lossy(&out_net.stderr));
        assert_eq!(String::from_utf8_lossy(&out_net.stdout).trim(), "NET_BASE_OK");

        // Verify offline multi-process policy (allow_whole_proc=true, allow_network=false) denies
        // both network and AF_UNIX socket creation while allowing anonymous SOCK_STREAM socketpairs
        // and still denying `/proc/<parent_pid>/environ`.
        let policy_build = SandboxPolicy { allow_whole_proc: true, ..policy };
        let script_build = r#"
import errno, socket, sys
parent_pid = sys.argv[1]
for fam, ty in [(socket.AF_INET, socket.SOCK_DGRAM), (socket.AF_UNIX, socket.SOCK_STREAM)]:
    try:
        socket.socket(fam, ty)
        sys.exit(20)
    except OSError as e:
        assert e.errno == errno.EACCES, e
for ty in (socket.SOCK_STREAM, socket.SOCK_SEQPACKET):
    a, b = socket.socketpair(socket.AF_UNIX, ty)
    a.close(); b.close()
try:
    open(f"/proc/{parent_pid}/environ", "rb").read(1)
    sys.exit(23)
except PermissionError:
    pass
print("BUILD_OK")
"#;
        let out2 = run_sandboxed(
            py,
            &[OsString::from("-c"), OsString::from(script_build), OsString::from(parent_pid.to_string())],
            &test_env(&rw_dir),
            &rw_dir,
            &policy_build,
        )
        .expect("run_sandboxed build");
        assert!(out2.success(), "stderr={}", String::from_utf8_lossy(&out2.stderr));
        assert_eq!(String::from_utf8_lossy(&out2.stdout).trim(), "BUILD_OK");

        // Verify a 25-deep chain of detached `setsid` descendants is completely reaped before return.
        let pid_file = rw_dir.join("survivors.pids");
        let script_daemon = r#"
import os, sys, time
pid_path = sys.argv[1]
def spawn_chain(depth):
    if depth == 0:
        with open(pid_path, "a") as f:
            f.write(f"{os.getpid()}\n")
        time.sleep(30)
        return
    if os.fork() == 0:
        os.setsid()
        with open(pid_path, "a") as f:
            f.write(f"{os.getpid()}\n")
        spawn_chain(depth - 1)
        os._exit(0)
spawn_chain(25)
time.sleep(0.2)
"#;
        let out3 = run_sandboxed(
            py,
            &[OsString::from("-c"), OsString::from(script_daemon), pid_file.as_os_str().into()],
            &test_env(&rw_dir),
            &rw_dir,
            &policy_build,
        )
        .expect("run_sandboxed daemon");
        assert!(out3.success());
        let pids: Vec<i32> = fs::read_to_string(&pid_file)
            .unwrap()
            .lines()
            .filter_map(|l| l.trim().parse().ok())
            .collect();
        assert!(!pids.is_empty(), "expected detached chain pids");
        for pid in pids {
            // SAFETY: `kill(pid, 0)` only probes process existence.
            let alive = unsafe { libc::kill(pid, 0) } == 0;
            assert!(!alive, "detached setsid survivor pid {pid} still alive after sandbox exit");
        }

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn read_bounded_caps_output_and_drains_excess() {
        let input = vec![b'x'; 20_000];
        let capped = read_bounded(input.as_slice(), 1024);
        assert!(capped.starts_with(&vec![b'x'; 1024]));
        assert!(capped.ends_with(b"\n... (output truncated)\n"));
        assert_eq!(read_bounded(&b"short"[..], 1024), b"short");
    }
}
