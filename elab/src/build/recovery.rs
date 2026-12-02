//! Restart a file build after a module crashes. Replaying in a fresh process reconstructs the
//! kernel, parser and elaborator state before installing the failed module's checked stand-in.
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::process::ExitStatus;
use std::time::Duration;

const RECOVERY: &str = "LEAP_BUILD_RECOVERY";

/// The environment variables that make a build process a lane of another build (its stripe, the shared checkpoint
/// store, its recovery directory and its kernel worker), which a lane sets for itself and its Lean code reads, and a
/// dependency run sets for its build (the checkpoint store).
pub(crate) const LANE_VARIABLES: [&str; 4] = ["LEAP_BUILD_STRIPE", "LEAP_BUILD_CHECKPOINTS", RECOVERY, "LEAP_BUILD_KERNEL"];
type Failures = BTreeMap<String, Failure>;

#[derive(Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub(super) enum Phase {
    Build,
    Restore,
    StandIn,
    /// Converting stock's `.olean` of the module (`driver::from_olean`): a fault there builds the module from source.
    Olean,
}

#[derive(PartialEq, Eq, Serialize, Deserialize)]
struct Position {
    module: String,
    phase: Phase,
}

#[derive(Serialize, Deserialize)]
pub(super) enum Cause {
    Panic(String),
    Signal(i32),
    Timeout,
    OutOfMemory,
}

impl Cause {
    pub fn stage(&self) -> &'static str {
        match self { Self::Panic(_) => "panic", Self::Signal(_) => "crash", Self::Timeout => "timeout", Self::OutOfMemory => "oom" }
    }

    pub fn reason(&self) -> String {
        match self {
            Self::Panic(message) => message.clone(),
            Self::Signal(sig) => format!("build worker terminated by {}", ExitStatus::from_raw(*sig)),
            Self::OutOfMemory => "build worker ran out of memory".into(),
            Self::Timeout => format!("module exceeded {} CPU seconds", MODULE_CPU_LIMIT.as_secs()),
        }
    }
}

#[derive(Default, Serialize, Deserialize)]
pub(super) struct Failure {
    pub build: Option<Cause>,
    pub restore: Option<Cause>,
    pub stand_in: Option<Cause>,
    pub olean: Option<Cause>,
}

fn remove_if_present(path: &Path) -> std::io::Result<()> {
    match fs::remove_file(path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        result => result,
    }
}

pub(crate) fn supervise(args: &[String]) -> i32 {
    let out = Path::new(&super::Inputs::parse(args).1[0]);
    fs::create_dir_all(out).expect("create OUT");
    if std::env::var_os("LEAP_BUILD_STRIPE").is_some() {
        return supervise_worker(args, out);
    }
    // A build of more than one module runs in lanes, however many there are, so that each module's process starts from
    // the dependencies alone, as a `lean` process does: no module sees another's initializers or global state. A
    // dependency run's checkpoint store (`LEAP_BUILD_CHECKPOINTS`) is the lanes' too.
    let (inputs, rest) = super::Inputs::parse(args);
    let targets = super::targets(&rest[1..]);
    let (set, layout) = inputs.layout();
    let (lanes, modules) = lanes::plan(&layout, &targets);
    if modules > 1 || std::env::var_os("LEAP_BUILD_CHECKPOINTS").is_some() {
        lanes::run(inputs, targets, set, layout, out, lanes)
    } else {
        drop((set, layout));
        supervise_worker(args, out)
    }
}

/// Build in a worker process the supervisor restarts after a crash.
fn supervise_worker(args: &[String], out: &Path) -> i32 {
    let work = out.join(format!(".recovery-{}", std::process::id()));
    fs::create_dir(&work).expect("create build recovery directory");
    let work = WorkDir(work.canonicalize().expect("build recovery directory"));
    run(args, out, &work.0).unwrap_or_else(|err| {
        eprintln!("build recovery: {err}");
        1
    })
}

struct WorkDir(PathBuf);

impl Drop for WorkDir {
    fn drop(&mut self) {
        if let Err(err) = fs::remove_dir_all(&self.0) {
            eprintln!("remove build recovery directory {}: {err}", self.0.display());
        }
    }
}

/// The CPU time the worker may spend between two module boundaries (entering or leaving a module's build, restore or
/// stand-in), over its whole process tree: its threads and the kernel process it owns. About twice the heaviest module
/// of the dependency lane (Mathlib's `Tactic.Inclusion.Extension.Interval`, 3 T instructions). Waiting for another
/// lane's checkpoint takes no CPU time; a worker that computes without reaching a boundary is stopped wherever it is.
const MODULE_CPU_LIMIT: Duration = Duration::from_secs(1800);

/// Wait for the worker; whether it was stopped for exceeding [`MODULE_CPU_LIMIT`].
fn wait_for_worker(worker: &mut Command, active: &Path) -> std::io::Result<(ExitStatus, bool)> {
    let mut child = worker.spawn()?;
    let mut previous = None;
    let mut since = tree_cpu(child.id());
    let mut last_check = std::time::Instant::now();
    loop {
        if let Some(status) = child.try_wait()? { return Ok((status, false)); }
        if last_check.elapsed() >= Duration::from_secs(1) {
            last_check = std::time::Instant::now();
            let position = fs::read(active).ok().and_then(|bytes| serde_json::from_slice::<Position>(&bytes).ok());
            let cpu = tree_cpu(child.id());
            if position != previous || cpu < since {
                // A process of the tree that exits takes its time out of the sum.
                previous = position;
                since = cpu;
            } else if cpu - since >= MODULE_CPU_LIMIT {
                child.kill()?;
                return Ok((child.wait()?, true));
            }
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}

/// The CPU time (user and system) of process `pid` and its descendants.
fn tree_cpu(pid: u32) -> Duration {
    let ticks = unsafe { libc::sysconf(libc::_SC_CLK_TCK) } as u64;
    let mut total = 0u64;
    let mut todo = vec![pid];
    while let Some(p) = todo.pop() {
        // `utime` and `stime`: fields 14 and 15 of `stat`, the 12th and 13th after the parenthesized command name.
        if let Some(stat) = fs::read_to_string(format!("/proc/{p}/stat")).ok()
            && let Some((_, rest)) = stat.rsplit_once(')')
        {
            let fields: Vec<&str> = rest.split_whitespace().collect();
            total += fields.get(11).and_then(|f| f.parse::<u64>().ok()).unwrap_or(0)
                + fields.get(12).and_then(|f| f.parse::<u64>().ok()).unwrap_or(0);
        }
        for task in fs::read_dir(format!("/proc/{p}/task")).into_iter().flatten().flatten() {
            if let Ok(children) = fs::read_to_string(task.path().join("children")) {
                todo.extend(children.split_whitespace().filter_map(|c| c.parse::<u32>().ok()));
            }
        }
    }
    Duration::from_millis(total * 1000 / ticks)
}

fn oom_kills() -> Option<u64> {
    fs::read_to_string("/proc/vmstat").ok()?.lines()
        .find_map(|line| line.strip_prefix("oom_kill ")?.parse().ok())
}

fn run(args: &[String], out: &Path, work: &Path) -> std::io::Result<i32> {
    let mut failures = Failures::new();
    let active_file = work.join("active.json");
    let panic_file = work.join("panic.txt");
    let mut worker = Command::new(std::env::current_exe()?);
    worker.arg("build-worker").args(args).env(RECOVERY, work);
    let parent = std::process::id() as libc::pid_t;
    // The worker owns a live kernel process, so it must stop when its supervisor dies.
    unsafe { worker.pre_exec(move || {
        if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) != 0 {
            return Err(std::io::Error::last_os_error());
        }
        if libc::getppid() != parent { libc::_exit(1); }
        Ok(())
    }); }
    let striped = std::env::var_os("LEAP_BUILD_STRIPE").is_some();
    loop {
        remove_if_present(&active_file)?;
        remove_if_present(&panic_file)?;
        fs::write(work.join("skips.json"), serde_json::to_vec(&failures)?)?;
        let oom_before = if striped { oom_kills() } else { None };
        let (result, timed_out) = wait_for_worker(&mut worker, &active_file)?;
        if let Some(code) = replay_after(result, timed_out, oom_before, &panic_file, &active_file, &mut failures, out)? {
            if code != 0 && let Some(stripe) = super::checkpoint::Stripe::from_env() {
                let (_, layout) = super::Inputs::parse(args).0.layout();
                abandon_lane(&stripe, &layout.names, &active_file, code);
            }
            return Ok(code);
        }
    }
}

/// The status row of `module`, which no lane built, for `reason`.
fn unbuilt_row(module: &str, reason: String) -> serde_json::Value {
    serde_json::json!({"module": module, "status": "failed", "stage": "lane", "command": null, "line": null, "kind": null,
        "reason": reason, "onStandIns": false})
}

/// A lane's supervisor, once the lane ended for good with `code`: it abandons its work ([`Stripe::abandon`]), the module
/// it was in (`active_file`'s position, by its index in `names`) failing, so that no lane waits for it.
fn abandon_lane(stripe: &super::checkpoint::Stripe, names: &[String], active_file: &Path, code: i32) {
    let i = stripe.index();
    let position = fs::read(active_file).ok().and_then(|bytes| serde_json::from_slice::<Position>(&bytes).ok());
    let failed = position.and_then(|Position { module, .. }| {
        let k = names.iter().position(|n| *n == module)?;
        Some((k, unbuilt_row(&module, format!("lane {i} ended for good in this module, with exit code {code}"))))
    });
    eprintln!("lane {i} ended for good with exit code {code}: the other lanes take its modules");
    stripe.abandon(failed);
}

/// After a build process ended: its exit code when the build ends with it, or none when the module it faulted in is
/// recorded and the build replays without it.
fn replay_after(result: ExitStatus, timed_out: bool, oom_before: Option<u64>, panic_file: &Path, active_file: &Path,
    failures: &mut Failures, out: &Path) -> std::io::Result<Option<i32>> {
    let code = result.code().unwrap_or_else(|| 128 + result.signal().unwrap_or(0));
    // A cancellation or an external kill still terminates the entire build.
    let cause = if timed_out { Cause::Timeout } else { match (result.signal(), result.code()) {
        (Some(libc::SIGKILL), _) if oom_before.zip(oom_kills()).is_some_and(|(a, b)| b > a) => Cause::OutOfMemory,
        (Some(libc::SIGABRT), _) | (None, Some(101)) if panic_file.exists() => Cause::Panic(fs::read_to_string(panic_file)?),
        (Some(sig @ (libc::SIGSEGV | libc::SIGBUS | libc::SIGABRT | libc::SIGFPE | libc::SIGILL)), _) => Cause::Signal(sig),
        _ => {
            if !result.success() && code != NEXT_MODULE { eprintln!("file build worker terminated: {result}"); }
            return Ok(Some(code));
        }
    }};
    let bytes = match fs::read(active_file) {
        Ok(bytes) => bytes,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
            if timed_out {
                eprintln!("file build worker exceeded {} CPU seconds outside a module", MODULE_CPU_LIMIT.as_secs());
            } else {
                eprintln!("file build worker crashed outside an active module: {}", cause.reason());
            }
            return Ok(Some(code));
        }
        Err(err) => return Err(err),
    };
    let Position { module, phase } = serde_json::from_slice(&bytes)?;
    let failure = failures.entry(module.clone()).or_default();
    let (slot, stage) = match phase {
        Phase::Build => (&mut failure.build, "build"),
        Phase::Restore => (&mut failure.restore, "checkpoint restore"),
        Phase::StandIn => (&mut failure.stand_in, "stand-in"),
        Phase::Olean => (&mut failure.olean, "stock .olean conversion"),
    };
    if slot.is_some() {
        eprintln!("module {module}: repeated fault during {stage}: {}", cause.reason());
        return Ok(Some(code));
    }
    eprintln!("module {module}: {} during {stage}, replaying file build: {}", cause.stage(), cause.reason());
    *slot = Some(cause);
    remove_outputs(out, &module)?;
    Ok(None)
}

/// A build's lanes: their number, the directory of their outputs, the checkpoints they share, and the build's module
/// names by build index.
pub(super) struct Lanes {
    pub count: usize,
    pub root: PathBuf,
    pub checkpoints: PathBuf,
    pub names: Vec<String>,
}

/// What the lanes' parent watches of a lane (see [`fork_lanes`]).
#[derive(Default)]
struct Watch {
    /// The lane's module position.
    position: Option<Position>,
    /// Its process tree's CPU time at its last module boundary.
    since: Duration,
    /// Whether it was stopped for exceeding [`MODULE_CPU_LIMIT`].
    stopped: bool,
    /// The kernel's OOM kills when it was forked.
    oom_before: Option<u64>,
    /// The pid of the kernel worker the zygote's forked for it, whose time counts with the lane's, and a pidfd of it,
    /// which signals that worker and never a process that reuses its pid once it has ended.
    kernel: Option<u32>,
    kernel_fd: Option<std::os::fd::OwnedFd>,
}

impl Watch {
    /// End the lane's kernel worker: one whose lane ended before connecting to it would wait for that connection
    /// forever, and keep the worker it was forked from from ending.
    fn kill_kernel(&mut self) {
        if let Some(fd) = self.kernel_fd.take() {
            unsafe { libc::syscall(libc::SYS_pidfd_send_signal, std::os::fd::AsRawFd::as_raw_fd(&fd), libc::SIGKILL,
                std::ptr::null::<libc::siginfo_t>(), 0) };
        }
    }
}

/// A pidfd of process `pid`, if it still runs.
fn pidfd(pid: u32) -> Option<std::os::fd::OwnedFd> {
    let fd = unsafe { libc::syscall(libc::SYS_pidfd_open, pid as libc::pid_t, 0) };
    (fd >= 0).then(|| unsafe { std::os::fd::FromRawFd::from_raw_fd(fd as std::os::fd::RawFd) })
}

/// A lane process's exit status after the module it built: the zygote forks the lane again for its next one.
pub(super) const NEXT_MODULE: i32 = 75;

/// End a lane's process with `code`, its output flushed: without the thread-local destructors and exit handlers that
/// `std::process::exit` runs, which would free the state the process shares with its zygote and so copy its pages.
pub(super) fn end_lane(code: i32) -> ! {
    use std::io::Write;
    let _ = (std::io::stdout().flush(), std::io::stderr().flush());
    unsafe { libc::_exit(code) }
}

pub(super) enum Fork {
    /// The lanes' parent, once every lane ended: the build's exit code.
    Parent(i32),
    /// A lane process, with its index.
    Lane(usize),
}

/// Lower the calling thread's scheduling priority below the zygote's and its kernel zygote's, once forked as a lane or a
/// lane's kernel worker, while single-threaded (the threads it starts inherit it): the zygote installs, releases and
/// forks serially for every lane, and a lane that shares its CPU otherwise holds up every lane waiting to be forked.
pub(crate) fn yield_to_zygote() {
    if unsafe { libc::setpriority(libc::PRIO_PROCESS, 0, 10) } != 0 {
        panic!("lower a lane's priority: {}", std::io::Error::last_os_error());
    }
}

static IN_LANE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Whether this process is a lane forked by [`fork_lanes`].
pub(crate) fn in_lane() -> bool { IN_LANE.load(std::sync::atomic::Ordering::Relaxed) }

/// Fork the lanes from this process, which holds the loaded dependencies they share, and supervise them: a lane's process
/// builds one module, which `zygote` claims for it after installing the modules it imports, and ends; the lane is forked
/// again for its next, and afresh to replay without a module it faulted in. The parent stays single-threaded and
/// samples the memory of the whole build into OUT. `startup` is the shared load's instructions and cycles, the build's
/// first unit.
pub(super) fn fork_lanes(lanes: &Lanes, out: &Path, startup: (u64, u64), zygote: &mut super::checkpoint::Zygote) -> Fork {
    let me = unsafe { libc::gettid() };
    let main = std::process::id() as libc::pid_t;
    let unit = serde_json::json!({"unit": "startup", "module": null, "stage": "startup", "instructions": startup.0,
        "cycles": startup.1, "after": [], "resource": null});
    fs::write(lanes.root.join("startup.jsonl"), format!("{unit}\n")).expect("write the lanes' startup unit");
    let mut recorder = super::memory::Recorder::new(out, false);
    let works: Vec<PathBuf> = (0..lanes.count).map(|i| {
        let work = lanes.root.join(format!(".recovery-{i}"));
        fs::create_dir_all(&work).expect("create a lane's recovery directory");
        work
    }).collect();
    let mut failures: Vec<Failures> = (0..lanes.count).map(|_| Failures::new()).collect();
    // The lanes' processes, by pid: each lane's index and a pidfd that turns readable when it exits.
    let mut running: rustc_hash::FxHashMap<libc::pid_t, (usize, std::os::fd::OwnedFd)> = Default::default();
    let mut watch: Vec<Watch> = (0..lanes.count).map(|_| Watch::default()).collect();
    let mut codes = vec![None; lanes.count];
    // The lanes between two processes, lowest index first.
    let mut idle: std::collections::BTreeSet<usize> = (0..lanes.count).collect();
    // In the lane: its index; in the parent: none, with the lane running.
    let fork = |i: usize, kernel: Option<(String, u32)>, failures: &Failures,
                running: &mut rustc_hash::FxHashMap<libc::pid_t, (usize, std::os::fd::OwnedFd)>, watch: &mut Watch| -> Option<usize> {
        // fork() copies only the calling thread, so no other may run: the process's main thread waits for this one (the
        // stack thread, `crate::stack::run`) to end and holds no lock meanwhile, and the event loop of Lean's tasks,
        // whose file descriptors the lanes would share, does not exist.
        let threads: Vec<libc::pid_t> = fs::read_dir("/proc/self/task").expect("this process's threads").flatten()
            .filter_map(|t| t.file_name().to_str()?.parse().ok()).collect();
        assert!(threads.iter().all(|&t| t == me || t == main), "threads besides the main one when forking a lane: {threads:?}");
        assert!(!lean_rt::prims::uv::used(), "the event loop exists when forking a lane");
        let work = &works[i];
        for f in ["active.json", "panic.txt"] { remove_if_present(&work.join(f)).expect("clear a lane's position"); }
        fs::write(work.join("skips.json"), serde_json::to_vec(failures).expect("serialize skips")).expect("write a lane's skips");
        *watch = Watch { oom_before: oom_kills(), kernel: kernel.as_ref().map(|k| k.1), kernel_fd: kernel.as_ref().and_then(|k| pidfd(k.1)),
            ..Watch::default() };
        super::memory::collapse_heap();
        match unsafe { libc::fork() } {
            -1 => panic!("fork a lane: {}", std::io::Error::last_os_error()),
            0 => {
                // A lane must not outlive the build.
                if unsafe { libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) } != 0 || unsafe { libc::getppid() } != main {
                    unsafe { libc::_exit(1) };
                }
                IN_LANE.store(true, std::sync::atomic::Ordering::Relaxed);
                yield_to_zygote();
                // Each lane writes its own log, which the build's log takes whole once the lanes end: lanes writing to
                // one log interleave within lines.
                let log = fs::File::options().create(true).append(true).open(lanes.root.join(format!("{i}.log"))).expect("open a lane's log");
                if unsafe { libc::dup2(std::os::fd::AsRawFd::as_raw_fd(&log), libc::STDERR_FILENO) } < 0 {
                    panic!("redirect a lane's log: {}", std::io::Error::last_os_error());
                }
                // SAFETY: the lane is single-threaded.
                unsafe {
                    std::env::set_var("LEAP_BUILD_STRIPE", format!("{i}/{}", lanes.count));
                    std::env::set_var("LEAP_BUILD_CHECKPOINTS", &lanes.checkpoints);
                    std::env::set_var(RECOVERY, work);
                    if let Some((name, _)) = &kernel { std::env::set_var("LEAP_BUILD_KERNEL", name); }
                }
                Some(i)
            }
            pid => {
                let fd = unsafe { libc::syscall(libc::SYS_pidfd_open, pid, 0) };
                assert!(fd >= 0, "pidfd_open: {}", std::io::Error::last_os_error());
                running.insert(pid, (i, unsafe { std::os::fd::FromRawFd::from_raw_fd(fd as i32) }));
                None
            }
        }
    };
    let mut held_back = false;
    let mut first_lane_finished = false;
    let mut next_sample = std::time::Instant::now();
    loop {
        // Between processes: install what the lanes published, then fork a lane for each ready module the memory admits.
        zygote.drain();
        zygote.emit_progress();
        zygote.install();
        // The modules the user's cache has, the zygote publishes itself: only the modules to build fork a lane.
        while zygote.publish_cached() {
            zygote.emit_progress();
            zygote.install();
        }
        while let Some(&i) = idle.first() {
            if !first_lane_finished && !zygote.kernel_warmed() && !running.is_empty() {
                break;
            }
            if !super::checkpoint::admits_another(running.len()) {
                if !held_back { eprintln!("the build holds lanes back: memory is short"); }
                held_back = true;
                break;
            }
            held_back = false;
            if !zygote.claim(i) { break; }
            idle.remove(&i);
            if let Some(i) = fork(i, zygote.fork_kernel(i), &failures[i], &mut running, &mut watch[i]) { return Fork::Lane(i); }
        }
        // Every lane between processes with none ready, or ended for good: what is left unpublished, no lane can build.
        if running.is_empty() {
            zygote.emit_progress();
            zygote.save_warm_kernel_mods();
            assert!(idle.is_empty() || zygote.done(), "no lane running and no module ready while some are unpublished");
            for i in idle { codes[i].get_or_insert(0); }
            recorder.save(None);
            return Fork::Parent(codes.into_iter().flatten().find(|&c| c != 0).unwrap_or(0));
        }
        if std::time::Instant::now() >= next_sample {
            next_sample += super::memory::SAMPLE_INTERVAL;
            recorder.sample(main as u32);
            // A lane that computes past the limit between two module boundaries is stopped and replays without the
            // module it was in.
            for (&pid, &(i, _)) in &running {
                let active = fs::read(works[i].join("active.json")).ok().and_then(|bytes| serde_json::from_slice::<Position>(&bytes).ok());
                let w = &mut watch[i];
                let cpu = tree_cpu(pid as u32) + w.kernel.map_or(Duration::ZERO, tree_cpu);
                if active != w.position || cpu < w.since {
                    // A process of the tree that exits takes its time out of the sum.
                    w.position = active;
                    w.since = cpu;
                } else if !w.stopped && cpu - w.since >= MODULE_CPU_LIMIT {
                    unsafe { libc::kill(pid, libc::SIGKILL) };
                    w.kill_kernel();
                    w.stopped = true;
                }
            }
        }
        // Wait for a lane to publish or end, or for the next sample, whichever comes first.
        let mut fds: Vec<libc::pollfd> = std::iter::once(zygote.watch()).chain(running.values().map(|(_, fd)| std::os::fd::AsRawFd::as_raw_fd(fd)))
            .map(|fd| libc::pollfd { fd, events: libc::POLLIN, revents: 0 }).collect();
        let timeout = next_sample.saturating_duration_since(std::time::Instant::now()).as_millis() as libc::c_int;
        if unsafe { libc::poll(fds.as_mut_ptr(), fds.len() as libc::nfds_t, timeout) } < 0 {
            let err = std::io::Error::last_os_error();
            assert_eq!(err.kind(), std::io::ErrorKind::Interrupted, "wait for the lanes: {err}");
        }
        // Each lane by its pid: the zygote's other children (kernel workers it replaced) are their owner's to reap.
        let ended: Vec<(libc::pid_t, libc::c_int)> = running.keys().filter_map(|&pid| {
            let mut status = 0;
            match unsafe { libc::waitpid(pid, &mut status, libc::WNOHANG) } {
                0 => None,
                p if p < 0 => panic!("wait for lane {pid}: {}", std::io::Error::last_os_error()),
                _ => Some((pid, status)),
            }
        }).collect();
        for (pid, status) in ended {
            first_lane_finished = true;
            let (i, _) = running.remove(&pid).expect("a lane process");
            watch[i].kill_kernel();
            let result = <ExitStatus as ExitStatusExt>::from_raw(status);
            let replay = replay_after(result, watch[i].stopped, watch[i].oom_before, &works[i].join("panic.txt"), &works[i].join("active.json"),
                &mut failures[i], &lanes.root.join(i.to_string())).expect("supervise a lane");
            match replay {
                Some(NEXT_MODULE) => { idle.insert(i); }
                Some(code) => {
                    if code != 0 {
                        let stripe = super::checkpoint::Stripe::lane(lanes.checkpoints.clone(), i, lanes.count);
                        abandon_lane(&stripe, &lanes.names, &works[i].join("active.json"), code);
                    }
                    codes[i] = Some(code);
                }
                // The lane replays the module it claimed, without what it faulted in.
                None => if let Some(i) = fork(i, zygote.fork_kernel(i), &failures[i], &mut running, &mut watch[i]) { return Fork::Lane(i); },
            }
        }
    }
}

pub(super) fn remove_outputs(out: &Path, module: &str) -> std::io::Result<()> {
    for suffix in ["bin", "jsonl", "diff.json"] {
        remove_if_present(&out.join(format!("{module}.{suffix}")))?;
    }
    Ok(())
}

#[derive(Default)]
pub(super) struct Recovery {
    dir: Option<PathBuf>,
    failures: Failures,
}

impl Recovery {
    pub fn start() -> Self {
        let Some(dir) = std::env::var_os(RECOVERY).map(PathBuf::from) else { return Self::default() };
        let failures = serde_json::from_slice(&fs::read(dir.join("skips.json")).expect("read build recovery plan"))
            .expect("parse build recovery plan");
        let panic_file = dir.join("panic.txt");
        let report = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            let _ = fs::write(&panic_file, info.to_string());
            report(info);
        }));
        Self { dir: Some(dir), failures }
    }

    pub fn failure(&self, module: &str) -> Option<&Failure> {
        self.failures.get(module)
    }

    pub fn replaying(&self) -> bool { !self.failures.is_empty() }

    pub fn enter(&self, module: &str, phase: Phase) {
        if let Some(dir) = &self.dir {
            remove_if_present(&dir.join("panic.txt")).expect("clear previous panic");
            let tmp = dir.join("next.json");
            fs::write(&tmp, serde_json::to_vec(&Position { module: module.into(), phase }).unwrap()).expect("record build position");
            fs::rename(tmp, dir.join("active.json")).expect("publish build position");
        }
    }

    pub fn leave(&self) {
        if let Some(dir) = &self.dir {
            remove_if_present(&dir.join("active.json")).expect("clear build position");
        }
    }
}

/// A build split over lanes, processes forked from the one that loaded the dependencies ([`super::fork_lanes`]), each
/// building the modules it claims and restoring the others from the lanes' shared checkpoints (`checkpoint::Lane`).
/// OUT gets the modules' outputs and their status rows in build order.
mod lanes {
    use std::{fs, path::Path};

    const MAX_LANES: usize = 8;
    /// The memory a lane needs: the largest of the three projects' full builds at 8 lanes, CompStark's, peaks at 9.5 GiB
    /// of Pss with a process per module, 1.2 GiB a lane, and its heaviest module's working set is 2.3 GiB more.
    const LANE_MEMORY: u64 = 1536 << 20;

    /// How many lanes build and how many modules: `LEAP_BUILD_LANES` lanes when set, otherwise as many as the cores, the
    /// available memory and the modules to build allow, up to [`MAX_LANES`].
    pub(super) fn plan(layout: &super::super::layout::Layout, targets: &super::super::Targets<'_>) -> (usize, usize) {
        let modules = layout.closure(&targets.only).into_iter().filter(|&taken| taken).count();
        if let Ok(lanes) = std::env::var("LEAP_BUILD_LANES") {
            return (lanes.parse().expect("LEAP_BUILD_LANES: a number of lanes"), modules);
        }
        let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
        let meminfo = fs::read_to_string("/proc/meminfo").expect("read /proc/meminfo");
        let available = meminfo.lines().find_map(|l| l.strip_prefix("MemAvailable:")?.split_whitespace().next()?.parse::<u64>().ok())
            .expect("MemAvailable") * 1024;
        (MAX_LANES.min(cores).min((available / LANE_MEMORY) as usize).min(modules).max(1), modules)
    }

    /// Returns the build's exit code.
    pub(super) fn run(
        inputs: super::super::Inputs,
        targets: super::super::Targets<'_>,
        set: super::super::deps::DependencySet,
        layout: super::super::layout::Layout,
        out: &Path,
        lanes: usize,
    ) -> i32 {
        let root = out.join("lanes");
        if root.exists() { fs::remove_dir_all(&root).expect("discard earlier lanes"); }
        fs::create_dir_all(&root).expect("create the lanes' directory");
        let checkpoints = match std::env::var_os("LEAP_BUILD_CHECKPOINTS") {
            // A dependency run's store, which it resumes from: its published modules and their artifacts stay, the
            // claims and retirements of the lanes that left it go.
            Some(dir) => {
                let dir = std::path::PathBuf::from(dir);
                fs::create_dir_all(dir.join("artifacts")).expect("create the checkpoints' artifact store");
                for e in fs::read_dir(&dir).expect("the checkpoint store").flatten() {
                    let name = e.file_name();
                    let name = name.to_string_lossy();
                    if name.starts_with("claim-") || name.starts_with("gone-") {
                        fs::remove_file(e.path()).expect("remove an earlier lane's claim");
                    }
                }
                if !out.join("artifacts").exists() {
                    std::os::unix::fs::symlink(dir.join("artifacts"), out.join("artifacts")).expect("link the build's artifact store");
                }
                dir
            }
            None => {
                let checkpoints = root.join("checkpoints");
                fs::create_dir_all(&checkpoints).expect("create lane checkpoints");
                fs::create_dir_all(out.join("artifacts")).expect("create the build's artifact store");
                std::os::unix::fs::symlink("../../artifacts", checkpoints.join("artifacts")).expect("link the lanes' artifact store");
                checkpoints
            }
        };
        // The lanes elaborate in this process's file-build allocator, set up before any Lean object.
        lean_rt::obj::prepare_file_build_allocator();
        let selected = layout.closure(&targets.only);
        let lane_set = super::Lanes { count: lanes, root: root.clone(), checkpoints, names: layout.names.clone() };
        let code = super::super::driver::build_lanes(&inputs, out, &targets, &lane_set, (set, layout));
        // A startup-only build forks no lane: there are no rows, outputs or traces to collect.
        if targets.startup_only { return code; }
        let super::Lanes { checkpoints, names, .. } = lane_set;
        // Every lane ended: a module none published (every lane that could build it ended for good) still gets its row.
        super::super::checkpoint::publish_unbuilt(&checkpoints, &names, &selected,
            |module| super::unbuilt_row(module, "every lane ended before building it".into()));
        let mut stderr = std::io::stderr().lock();
        for i in 0..lanes {
            let Ok(mut log) = fs::File::open(root.join(format!("{i}.log"))) else { continue };
            std::io::copy(&mut log, &mut stderr).expect("copy a lane's log");
        }
        drop(stderr);
        // Status rows in build order, from the checkpoints every lane published.
        let mut rows: Vec<(usize, String)> = fs::read_dir(&checkpoints).expect("lane checkpoints").filter_map(|e| {
            let e = e.ok()?;
            let k: usize = e.file_name().to_str()?.parse().ok()?;
            Some((k, fs::read_to_string(e.path().join("status.json")).ok()?))
        }).collect();
        rows.sort_by_key(|r| r.0);
        fs::write(out.join("status.jsonl"), rows.into_iter().map(|r| r.1).collect::<String>()).expect("write status.jsonl");
        // Each module's outputs, from the lane that built it.
        for i in 0..lanes {
            let Ok(dir) = fs::read_dir(root.join(i.to_string())) else { continue };
            for e in dir.flatten() {
                let name = e.file_name();
                if !e.path().is_file() || !name.to_string_lossy().contains('.') || name == "status.jsonl" || name == "trace.jsonl" { continue; }
                let target = out.join(&name);
                if !target.exists() { let _ = fs::hard_link(e.path(), &target); }
            }
        }
        merge_traces(&root, out, lanes);
        code
    }

    /// The lanes' `trace.jsonl` as one: the shared load the lanes are forked after, first, as `startup`; a lane process's
    /// own setup, the median of theirs, charged to every module as `lane-startup`; each module's units from the lane that
    /// built it, the last it wrote of each (a lane that faulted after writing a module's units writes them again when it
    /// replays), and the zygote's restore of each module it installed (`zygote.jsonl`); and a unit without cost for each
    /// that another waits on and none wrote (a module whose lane ended for good in it).
    fn merge_traces(root: &Path, out: &Path, lanes: usize) {
        use serde_json::Value;
        let mut startups: Vec<(u64, u64)> = Vec::new();
        let mut units = Vec::new();
        for i in 0..lanes {
            let Ok(text) = fs::read_to_string(root.join(i.to_string()).join("trace.jsonl")) else { continue };
            for line in text.lines() {
                let unit: Value = serde_json::from_str(line).expect("lane trace unit");
                match unit["stage"].as_str() {
                    Some("startup") => startups.push((unit["instructions"].as_u64().expect("startup instructions"),
                        unit["cycles"].as_u64().expect("startup cycles"))),
                    _ => units.push(unit),
                }
            }
        }
        for line in fs::read_to_string(root.join("zygote.jsonl")).expect("the zygote's trace").lines() {
            units.push(serde_json::from_str(line).expect("zygote trace unit"));
        }
        let mut text = fs::read_to_string(root.join("startup.jsonl")).expect("the lanes' shared startup unit");
        let last: std::collections::HashMap<String, usize> = units.iter().enumerate()
            .map(|(i, u)| (u["unit"].as_str().expect("a unit's name").to_owned(), i)).collect();
        let mut units: Vec<Value> = units.iter().enumerate().filter(|(i, u)| last[u["unit"].as_str().expect("a unit's name")] == *i)
            .map(|(_, u)| u.clone()).collect();
        let mut written: std::collections::HashSet<String> = units.iter().map(|u| u["unit"].as_str().expect("a unit's name").to_owned()).collect();
        written.insert("startup".into());
        let awaited: Vec<String> = units.iter().flat_map(|u| u["after"].as_array().into_iter().flatten())
            .map(|a| a.as_str().expect("a unit's name").to_owned()).collect();
        for name in awaited {
            if !written.insert(name.clone()) { continue; }
            let (module, stage) = name.rsplit_once('/').expect("a unit MODULE/STAGE");
            units.push(serde_json::json!({"unit": name, "module": module, "stage": stage, "instructions": 0, "cycles": 0,
                "after": [], "resource": null}));
        }
        startups.sort_unstable();
        let startup = startups.get(startups.len() / 2).map(|&(instructions, cycles)| serde_json::json!({"unit": "lane-startup",
            "module": null, "stage": "startup", "instructions": instructions, "cycles": cycles, "after": [], "resource": null,
            "perModule": true}));
        for unit in startup.into_iter().chain(units) { text += &format!("{unit}\n"); }
        fs::write(out.join("trace.jsonl"), text).expect("write trace.jsonl");
    }
}
