//! The memory this process can take: the system's, within the limits of the cgroups it runs in.
#![cfg_attr(not(target_os = "macos"), forbid(unsafe_code))]
#[cfg(any(target_os = "linux", test))]
use std::fs;
#[cfg(any(target_os = "linux", test))]
use std::path::Path;
use std::path::PathBuf;

/// Parse the cgroup v2 relative path (`0::/...`) from `/proc/self/cgroup`.
#[cfg(any(target_os = "linux", test))]
fn cgroup_v2_rel(proc_cgroup: &str) -> Option<&str> {
    proc_cgroup.lines().find_map(|l| l.strip_prefix("0::"))
}

/// The calling process's cgroup v2 directory under `/sys/fs/cgroup`, if available.
pub fn self_cgroup_v2_dir() -> Option<PathBuf> {
    #[cfg(not(target_os = "linux"))]
    {
        None
    }
    #[cfg(target_os = "linux")]
    {
        let cgroup = fs::read_to_string("/proc/self/cgroup").ok()?;
        let rel = cgroup_v2_rel(&cgroup)?;
        Some(Path::new("/sys/fs/cgroup").join(rel.trim_start_matches('/')))
    }
}

/// Tighten `available` by every bounded cgroup v2 directory from `dir` up to and including `root` (which may itself
/// carry `memory.max`/`memory.high` inside a cgroup namespace `0::/`), respecting both `memory.max` and `memory.high`
/// and crediting reclaimable `inactive_file` pages bounded by `memory.current`.
#[cfg(any(target_os = "linux", test))]
fn cgroup_available_in(mut dir: PathBuf, root: &Path, mut available: u64) -> u64 {
    loop {
        let read = |f: &str| fs::read_to_string(dir.join(f)).ok();
        let parse_limit = |f: &str| read(f).and_then(|s| s.trim().parse::<u64>().ok());
        let limit = match (parse_limit("memory.max"), parse_limit("memory.high")) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        };
        if let (Some(limit), Some(current)) = (limit, parse_limit("memory.current")) {
            let inactive_file = read("memory.stat")
                .and_then(|stat| stat.lines().find_map(|l| l.strip_prefix("inactive_file ")?.parse::<u64>().ok()))
                .unwrap_or(0)
                .min(current);
            available = available.min(limit.saturating_add(inactive_file).saturating_sub(current));
        }
        if dir == root || !dir.starts_with(root) || !dir.pop() { return available; }
    }
}

/// Tighten `limit` by every bounded cgroup v2 directory's `memory.max`/`memory.high` from `dir` up to `root`.
#[cfg(any(target_os = "linux", test))]
fn cgroup_limit_in(mut dir: PathBuf, root: &Path, mut limit: u64) -> u64 {
    loop {
        let parse_limit = |f: &str| fs::read_to_string(dir.join(f)).ok().and_then(|s| s.trim().parse::<u64>().ok());
        if let Some(m) = parse_limit("memory.max") { limit = limit.min(m); }
        if let Some(h) = parse_limit("memory.high") { limit = limit.min(h); }
        if dir == root || !dir.starts_with(root) || !dir.pop() { return limit; }
    }
}

#[cfg(target_os = "macos")]
fn macos_total_memory() -> Option<u64> {
    let mut total = 0u64;
    let mut size = size_of::<u64>();
    // SAFETY: `sysctlbyname` writes at most `size` (8) bytes into `total`.
    let rc = unsafe {
        libc::sysctlbyname(c"hw.memsize".as_ptr(), (&raw mut total).cast(), &mut size, std::ptr::null_mut(), 0)
    };
    (rc == 0 && total > 0).then_some(total)
}

#[cfg(target_os = "macos")]
#[allow(deprecated)]
fn macos_host_port() -> libc::mach_port_t {
    // Keyed by PID so forked children re-acquire their own host port (Mach ports are not
    // inherited across `fork()`), and protected by `Mutex` (POSIX `pthread_mutex` on macOS)
    // instead of `OnceLock` (`queue::Once`) so concurrent pre-fork callers never call `Thread::park()`.
    static PORT: std::sync::Mutex<(u32, libc::mach_port_t)> = std::sync::Mutex::new((0, 0));
    let pid = std::process::id();
    let mut cached = PORT.lock().unwrap_or_else(|e| e.into_inner());
    if cached.0 != pid {
        // SAFETY: `mach_host_self` returns a send right to the host port; caching it per PID
        // acquires the port reference once per process instead of leaking a reference per call.
        cached.1 = unsafe { libc::mach_host_self() };
        cached.0 = pid;
    }
    cached.1
}

#[cfg(target_os = "macos")]
#[allow(deprecated)]
fn macos_available_memory() -> Option<u64> {
    let total = macos_total_memory()?;
    let mut count = libc::HOST_VM_INFO64_COUNT;
    // SAFETY: `host_statistics64` fills the plain C struct `vm_statistics64` on the cached host port.
    let (rc, vm) = unsafe {
        let mut vm: libc::vm_statistics64 = std::mem::zeroed();
        let rc = libc::host_statistics64(macos_host_port(), libc::HOST_VM_INFO64, (&raw mut vm).cast(), &mut count);
        (rc, vm)
    };
    if rc != 0 {
        return None;
    }
    let page = crate::mmap::page_size() as u64;
    let used = u64::from(vm.internal_page_count).saturating_sub(u64::from(vm.purgeable_count))
        + u64::from(vm.wire_count)
        + u64::from(vm.compressor_page_count);
    Some(total.saturating_sub(used.saturating_mul(page)))
}

/// Resident memory and physical footprint of one process on macOS, in bytes (`proc_pid_rusage`).
#[cfg(target_os = "macos")]
#[derive(Clone, Copy, Debug)]
pub struct ProcessMemory {
    pub rss: u64,
    pub phys_footprint: u64,
}

/// Resident memory and physical footprint of `pid` on macOS, via `proc_pid_rusage(RUSAGE_INFO_V4)`.
#[cfg(target_os = "macos")]
pub fn process_memory(pid: u32) -> std::io::Result<ProcessMemory> {
    let pid = libc::c_int::try_from(pid).map_err(|_| std::io::Error::from_raw_os_error(libc::EINVAL))?;
    // SAFETY: `proc_pid_rusage` fills the plain C struct `rusage_info_v4` for `RUSAGE_INFO_V4`.
    let (rc, info) = unsafe {
        let mut info: libc::rusage_info_v4 = std::mem::zeroed();
        let rc = libc::proc_pid_rusage(pid, libc::RUSAGE_INFO_V4, (&raw mut info).cast());
        (rc, info)
    };
    if rc != 0 {
        return Err(std::io::Error::last_os_error());
    }
    Ok(ProcessMemory { rss: info.ri_resident_size, phys_footprint: info.ri_phys_footprint })
}

/// Direct child process IDs of `pid` on macOS, via `proc_listchildpids`.
#[cfg(target_os = "macos")]
pub fn child_pids(pid: u32) -> std::io::Result<Vec<u32>> {
    let ppid = libc::pid_t::try_from(pid).map_err(|_| std::io::Error::from_raw_os_error(libc::EINVAL))?;
    let mut buf: Vec<libc::pid_t> = vec![0; 64];
    loop {
        let cap_bytes = libc::c_int::try_from(buf.len().saturating_mul(size_of::<libc::pid_t>()))
            .unwrap_or(libc::c_int::MAX);
        // SAFETY: `buf` is a live writable buffer of `cap_bytes` bytes; `proc_listchildpids` writes at most
        // `cap_bytes / sizeof(pid_t)` entries and returns the count of PIDs written (0 when there are no
        // children or the kernel call fails; `< 0` guarded defensively).
        let count = unsafe { libc::proc_listchildpids(ppid, buf.as_mut_ptr().cast(), cap_bytes) };
        if count < 0 {
            return Err(std::io::Error::last_os_error());
        }
        let count = count as usize;
        let max_entries = (cap_bytes as usize) / size_of::<libc::pid_t>();
        if count < max_entries || buf.len() >= (libc::c_int::MAX as usize) / size_of::<libc::pid_t>() {
            let n = count.min(buf.len());
            return Ok(buf[..n].iter().filter_map(|&p| (p > 0).then_some(p as u32)).collect());
        }
        buf.resize(buf.len().saturating_mul(2), 0);
    }
}

/// Short command name of `pid` on macOS, via `proc_name`.
#[cfg(target_os = "macos")]
pub fn process_name(pid: u32) -> Option<String> {
    let pid = libc::c_int::try_from(pid).ok()?;
    let mut buf = [0u8; 64];
    // SAFETY: `buf` is a live writable buffer of `buf.len()` bytes; `proc_name` writes at most `buf.len()` bytes
    // and returns the length written, or `<= 0` on error.
    let n = unsafe { libc::proc_name(pid, buf.as_mut_ptr().cast(), buf.len() as u32) };
    if n <= 0 {
        return None;
    }
    let slice = &buf[..(n as usize).min(buf.len())];
    let text = slice.split(|&b| b == 0).next().unwrap_or_default();
    let name = String::from_utf8_lossy(text).into_owned();
    (!name.is_empty()).then_some(name)
}

/// The total memory budget of this machine or cgroup: `MemTotal`, bounded by any enclosing cgroup v2 limit.
pub fn total_memory() -> u64 {
    #[cfg(target_os = "macos")]
    {
        macos_total_memory().expect("hw.memsize")
    }
    #[cfg(not(target_os = "macos"))]
    {
        let meminfo = fs::read_to_string("/proc/meminfo").expect("read /proc/meminfo");
        let total = meminfo.lines().find_map(|l| l.strip_prefix("MemTotal:")?.split_whitespace().next()?.parse::<u64>().ok())
            .expect("MemTotal") * 1024;
        match self_cgroup_v2_dir() {
            Some(dir) => cgroup_limit_in(dir, Path::new("/sys/fs/cgroup"), total),
            None => total,
        }
    }
}

/// The memory this process can still take: the system's available memory, within the limit of each cgroup it runs in (its
/// headroom there counts the inactive file pages, which the kernel reclaims first).
pub fn available_memory() -> u64 {
    #[cfg(target_os = "macos")]
    {
        try_available_memory().expect("available memory from host_statistics64")
    }
    #[cfg(not(target_os = "macos"))]
    {
        try_available_memory().expect("MemAvailable in /proc/meminfo")
    }
}

/// [`available_memory`], or `None` where the system does not tell: `/proc/meminfo` cannot be read or lacks the figure.
pub fn try_available_memory() -> Option<u64> {
    #[cfg(target_os = "macos")]
    {
        macos_available_memory()
    }
    #[cfg(not(target_os = "macos"))]
    {
        let available = mem_available(&fs::read_to_string("/proc/meminfo").ok()?)?;
        Some(match self_cgroup_v2_dir() {
            Some(dir) => cgroup_available_in(dir, Path::new("/sys/fs/cgroup"), available),
            None => available,
        })
    }
}

/// The bytes of the `MemAvailable` line of `/proc/meminfo`'s text.
#[cfg(any(target_os = "linux", test))]
fn mem_available(meminfo: &str) -> Option<u64> {
    meminfo.lines().find_map(|l| l.strip_prefix("MemAvailable:")?.split_whitespace().next()?.parse::<u64>().ok())?.checked_mul(1024)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mem_available_reads_its_line_or_nothing() {
        assert_eq!(mem_available("MemTotal:       131072 kB\nMemAvailable:    2048 kB\n"), Some(2 << 20));
        assert_eq!(mem_available("MemTotal:       131072 kB\nMemFree:         2048 kB\n"), None);
        assert_eq!(mem_available("MemAvailable:\n"), None);
        assert_eq!(mem_available(""), None);
    }

    #[test]
    fn cgroup_v2_rel_parses_single_and_mixed_cgroup_files() {
        assert_eq!(cgroup_v2_rel("0::/user.slice/user-1000.slice/session-1.scope\n"), Some("/user.slice/user-1000.slice/session-1.scope"));
        assert_eq!(cgroup_v2_rel("1:name=systemd:/foo\n0::/app.slice/run.scope\n"), Some("/app.slice/run.scope"));
        assert_eq!(cgroup_v2_rel("1:memory:/legacy\n"), None);
    }

    #[test]
    fn cgroup_available_respects_tightest_ancestor_max_high_and_clamps_reclaimable() {
        let root = std::env::temp_dir().join(format!("leap-cgroup-avail-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let user_slice = root.join("user.slice/user-1000.slice");
        let leaf = user_slice.join("session-1.scope");
        fs::create_dir_all(&leaf).unwrap();

        let gib = 1u64 << 30;
        // Unbounded cgroup returns host MemAvailable unchanged.
        fs::write(user_slice.join("memory.max"), "max\n").unwrap();
        fs::write(user_slice.join("memory.high"), "max\n").unwrap();
        fs::write(user_slice.join("memory.current"), format!("{}\n", 2 * gib)).unwrap();
        assert_eq!(cgroup_available_in(leaf.clone(), &root, 30 * gib), 30 * gib);

        // Ancestor memory.max tighter than host MemAvailable, crediting inactive_file.
        fs::write(user_slice.join("memory.max"), format!("{}\n", 12 * gib)).unwrap();
        fs::write(user_slice.join("memory.current"), format!("{}\n", 5 * gib)).unwrap();
        fs::write(user_slice.join("memory.stat"), format!("anon {}\ninactive_file {}\n", 4 * gib, gib)).unwrap();
        assert_eq!(cgroup_available_in(leaf.clone(), &root, 30 * gib), 8 * gib);

        // memory.high tighter than memory.max also bounds available memory.
        fs::write(user_slice.join("memory.high"), format!("{}\n", 10 * gib)).unwrap();
        assert_eq!(cgroup_available_in(leaf.clone(), &root, 30 * gib), 6 * gib);

        // Racy inactive_file > current is clamped so headroom never exceeds the cgroup limit.
        fs::write(user_slice.join("memory.high"), "max\n").unwrap();
        fs::write(user_slice.join("memory.current"), format!("{}\n", gib)).unwrap();
        fs::write(user_slice.join("memory.stat"), format!("inactive_file {}\n", 4 * gib)).unwrap();
        assert_eq!(cgroup_available_in(leaf.clone(), &root, 30 * gib), 12 * gib);

        // Tighter leaf limit wins over ancestor.
        fs::write(leaf.join("memory.max"), format!("{}\n", 4 * gib)).unwrap();
        fs::write(leaf.join("memory.current"), format!("{}\n", gib)).unwrap();
        fs::write(leaf.join("memory.stat"), "inactive_file 0\n").unwrap();
        assert_eq!(cgroup_available_in(leaf.clone(), &root, 30 * gib), 3 * gib);

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn cgroup_available_inspects_bounded_root_for_nested_and_root_only_paths() {
        let root = std::env::temp_dir().join(format!("leap-cgroup-root-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let nested = root.join("user.slice/session-1.scope");
        fs::create_dir_all(&nested).unwrap();

        let gib = 1u64 << 30;
        // Root-only cgroup namespace path (`0::/` resolves to `root` itself).
        assert_eq!(cgroup_v2_rel("0::/\n").map(|rel| root.join(rel.trim_start_matches('/'))), Some(root.clone()));
        fs::write(root.join("memory.max"), format!("{}\n", 8 * gib)).unwrap();
        fs::write(root.join("memory.high"), "max\n").unwrap();
        fs::write(root.join("memory.current"), format!("{}\n", 3 * gib)).unwrap();
        fs::write(root.join("memory.stat"), format!("inactive_file {}\n", gib)).unwrap();
        assert_eq!(cgroup_available_in(root.clone(), &root, 30 * gib), 6 * gib);

        // Tighter root memory.high bounds both root-only and nested paths when children are unbounded/looser.
        fs::write(nested.join("memory.max"), "max\n").unwrap();
        fs::write(nested.join("memory.current"), format!("{}\n", 2 * gib)).unwrap();
        fs::write(root.join("memory.high"), format!("{}\n", 6 * gib)).unwrap();
        assert_eq!(cgroup_available_in(root.clone(), &root, 30 * gib), 4 * gib);
        assert_eq!(cgroup_available_in(nested.clone(), &root, 30 * gib), 4 * gib);

        // Tighter nested limit still overrides a looser bounded root.
        fs::write(nested.join("memory.max"), format!("{}\n", 3 * gib)).unwrap();
        fs::write(nested.join("memory.stat"), "inactive_file 0\n").unwrap();
        assert_eq!(cgroup_available_in(nested.clone(), &root, 30 * gib), gib);

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn cgroup_limit_in_bounds_nested_limits() {
        let root = std::env::temp_dir().join(format!("leap-cgroup-limit-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let parent = root.join("slice");
        let child = parent.join("unit");
        fs::create_dir_all(&child).unwrap();
        let gib = 1u64 << 30;
        // Unbounded ("max") leaves host MemTotal intact.
        fs::write(parent.join("memory.max"), "max\n").unwrap();
        fs::write(child.join("memory.max"), "max\n").unwrap();
        assert_eq!(cgroup_limit_in(child.clone(), &root, 64 * gib), 64 * gib);
        // Enclosing memory.max and child memory.high both tighten the limit.
        fs::write(parent.join("memory.max"), format!("{}\n", 32 * gib)).unwrap();
        assert_eq!(cgroup_limit_in(child.clone(), &root, 64 * gib), 32 * gib);
        fs::write(child.join("memory.high"), format!("{}\n", 24 * gib)).unwrap();
        assert_eq!(cgroup_limit_in(child.clone(), &root, 64 * gib), 24 * gib);
        let _ = fs::remove_dir_all(&root);
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn macos_process_memory_name_and_children_report_live_tree() {
        let me = std::process::id();
        let mem = process_memory(me).expect("process_memory(self)");
        assert!(mem.rss > 0, "expected positive RSS, got {mem:?}");
        assert!(mem.phys_footprint > 0, "expected positive phys_footprint, got {mem:?}");
        assert!(process_name(me).is_some(), "expected process_name(self)");

        let mut child = std::process::Command::new("/bin/sleep")
            .arg("30")
            .spawn()
            .expect("spawn sleep");
        let child_pid = child.id();
        let kids = child_pids(me).expect("child_pids(self)");
        let child_mem = process_memory(child_pid);
        let _ = child.kill();
        let _ = child.wait();
        assert!(kids.contains(&child_pid), "expected {child_pid} in {kids:?}");
        let child_mem = child_mem.expect("process_memory(child)");
        assert!(child_mem.rss > 0, "expected positive child RSS, got {child_mem:?}");
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn macos_available_memory_works_in_forked_child() {
        assert!(try_available_memory().is_some(), "parent try_available_memory");
        match crate::process::fork_process().unwrap() {
            None => {
                let ok = try_available_memory().is_some();
                crate::process::exit_now(if ok { 0 } else { 1 });
            }
            Some(pid) => {
                let st = crate::process::wait(pid).unwrap();
                assert!(
                    libc::WIFEXITED(st) && libc::WEXITSTATUS(st) == 0,
                    "forked child must re-acquire macos host port after fork, status={st:#x}"
                );
            }
        }
    }
}
