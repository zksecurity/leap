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
/// carry `memory.max`/`memory.high` inside a cgroup namespace `0::/`), respecting both `memory.max` and `memory.high`:
/// what the limit leaves of `memory.current`, without the part of it that the kernel can take back ([`reclaimable`]), but for what a
/// child keeps ([`protected_from`]). An estimate: a build that uses all of it makes the kernel reclaim, and read what it dropped again.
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
            let reclaimable = read("memory.stat").map_or(0, |stat| reclaimable(&stat));
            let used = current.saturating_sub(reclaimable.saturating_sub(protected_from(&dir)));
            available = available.min(limit.saturating_sub(used));
        }
        if dir == root || !dir.starts_with(root) || !dir.pop() { return available; }
    }
}

/// What the kernel can take back of the memory of a cgroup with the `memory.stat` text `stat`, as it estimates `MemAvailable` for the
/// whole system: its [`caches`], each less a reserve.
#[cfg(any(target_os = "linux", test))]
fn reclaimable(stat: &str) -> u64 {
    const RESERVE: u64 = 128 << 20;
    caches(stat).into_iter().map(|n| n - RESERVE.min(n / 2)).fold(0, u64::saturating_add)
}

/// The caches in the `memory.stat` text `stat` that can go without being written: the file cache, whether used once or often, but for what
/// has still to be written, and the kernel's caches of names and inodes. Shared memory is in neither: it is no `active_file` or
/// `inactive_file`.
#[cfg(any(target_os = "linux", test))]
fn caches(stat: &str) -> [u64; 2] {
    let bytes = |name: &str| stat.lines().find_map(|l| l.strip_prefix(name)?.strip_prefix(' ')?.parse::<u64>().ok()).unwrap_or(0);
    let unwritten = bytes("file_dirty").saturating_add(bytes("file_writeback"));
    [bytes("active_file").saturating_add(bytes("inactive_file")).saturating_sub(unwritten), bytes("slab_reclaimable")]
}

/// At most how much of the caches below cgroup `dir` the kernel keeps when `dir` is at its limit: of each child that has a `memory.min`, that
/// much. Only the children's own `memory.min` counts there (`mem_cgroup_calculate_protection`): not `dir`'s, which holds against the limits
/// above `dir`, and the cgroups below a child share the child's. They can have all of it for their caches, so it is not split between the
/// child's caches and its other memory. What can't be read counts as kept.
#[cfg(any(target_os = "linux", test))]
fn protected_from(dir: &Path) -> u64 {
    let kept = || -> std::io::Result<u64> {
        let mut kept = 0u64;
        for child in fs::read_dir(dir)? {
            let child = child?;
            if !child.file_type()?.is_dir() { continue; }
            let min = match fs::read_to_string(child.path().join("memory.min")) {
                Ok(min) => min.trim().parse().unwrap_or(u64::MAX),
                // A cgroup that is gone or without the memory controller.
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => 0,
                Err(_) => u64::MAX,
            };
            if min == 0 { continue; }
            let caches = fs::read_to_string(child.path().join("memory.stat")).map_or(u64::MAX, |stat| caches(&stat).into_iter().fold(0, u64::saturating_add));
            kept = kept.saturating_add(caches.min(min));
        }
        Ok(kept)
    };
    kept().unwrap_or(u64::MAX)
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
fn macos_sysctl(mib: &mut [libc::c_int], buf: &mut [u8]) -> Option<usize> {
    let mut size = buf.len();
    let out = if buf.is_empty() { std::ptr::null_mut() } else { buf.as_mut_ptr().cast() };
    // SAFETY: the MIB and output slices are live for the call. A null output requests only the size;
    // otherwise sysctl writes at most `size` bytes to the buffer.
    let rc = unsafe {
        libc::sysctl(mib.as_mut_ptr(), mib.len().try_into().ok()?, out, &mut size, std::ptr::null_mut(), 0)
    };
    (rc == 0).then_some(size)
}

#[cfg(target_os = "macos")]
fn macos_total_memory() -> Option<u64> {
    let mut buf = [0; size_of::<u64>()];
    let n = macos_sysctl(&mut [libc::CTL_HW, libc::HW_MEMSIZE], &mut buf)?;
    let total = u64::from_ne_bytes(buf);
    (n == buf.len() && total > 0).then_some(total)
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

#[cfg(any(target_os = "macos", test))]
fn macos_available_from_pages(total: u64, page: u64, internal: u32, purgeable: u32, wire: u32, compressor: u32) -> u64 {
    let used = u64::from(internal).saturating_sub(u64::from(purgeable))
        + u64::from(wire)
        + u64::from(compressor);
    total.saturating_sub(used.saturating_mul(page))
}

/// Cap on how much uncompressed anonymous memory (`internal_page_count - purgeable_count`) we assume
/// macOS can compress in RAM without swapping when sizing the initial lane upper bound. Idle macOS
/// background services typically hold ~2–3 GiB uncompressed at boot and compress ~3:1 in RAM once a
/// build allocates; subtracting `total_uncompressed_pages_in_compressor` avoids double-counting pages
/// macOS has already compressed or paged to swap, and caps credit when user applications hold large
/// active working sets (e.g. browser + editor on a 16 GiB Mac).
#[cfg(any(target_os = "macos", test))]
const MACOS_IDLE_COMPRESSIBLE_CAP: u64 = 3 << 30;

#[cfg(any(target_os = "macos", test))]
fn macos_plan_memory_from_pages(
    total: u64,
    page: u64,
    internal: u32,
    purgeable: u32,
    wire: u32,
    compressor: u32,
    uncompressed_in_compressor: u64,
) -> u64 {
    let avail = macos_available_from_pages(total, page, internal, purgeable, wire, compressor);
    let internal_net = u64::from(internal).saturating_sub(u64::from(purgeable)).saturating_mul(page);
    let already_compressed = uncompressed_in_compressor.saturating_mul(page);
    let idle_credit = MACOS_IDLE_COMPRESSIBLE_CAP
        .saturating_sub(already_compressed)
        .min(internal_net);
    let fixed = (u64::from(wire) + u64::from(compressor)).saturating_mul(page);
    avail.saturating_add(idle_credit).min(total.saturating_sub(fixed))
}

#[cfg(target_os = "macos")]
#[allow(deprecated)]
fn macos_vm_statistics() -> Option<libc::vm_statistics64> {
    let mut count = libc::HOST_VM_INFO64_COUNT;
    // SAFETY: `host_statistics64` fills the plain C struct `vm_statistics64` on the cached host port.
    let (rc, vm) = unsafe {
        let mut vm: libc::vm_statistics64 = std::mem::zeroed();
        let rc = libc::host_statistics64(macos_host_port(), libc::HOST_VM_INFO64, (&raw mut vm).cast(), &mut count);
        (rc, vm)
    };
    (rc == 0).then_some(vm)
}

#[cfg(target_os = "macos")]
fn macos_available_memory() -> Option<u64> {
    let total = macos_total_memory()?;
    let vm = macos_vm_statistics()?;
    let page = crate::mmap::page_size() as u64;
    Some(macos_available_from_pages(total, page, vm.internal_page_count, vm.purgeable_count, vm.wire_count, vm.compressor_page_count))
}

#[cfg(target_os = "macos")]
fn macos_plan_available_memory() -> Option<u64> {
    let total = macos_total_memory()?;
    let vm = macos_vm_statistics()?;
    let page = crate::mmap::page_size() as u64;
    Some(macos_plan_memory_from_pages(
        total,
        page,
        vm.internal_page_count,
        vm.purgeable_count,
        vm.wire_count,
        vm.compressor_page_count,
        vm.total_uncompressed_pages_in_compressor,
    ))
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

/// The known worker subcommand of a sampled `leap-elab` process, when available.
#[cfg(target_os = "macos")]
pub fn worker_role(pid: u32) -> Option<&'static str> {
    let mut mib = [libc::CTL_KERN, libc::KERN_PROCARGS2, pid.try_into().ok()?];
    let size = macos_sysctl(&mut mib, &mut [])?;
    // A short buffer can return the tail of the argument block. Leave a byte to detect a truncated read.
    let mut buf = vec![0; size.checked_add(1)?];
    let n = macos_sysctl(&mut mib, &mut buf)?;
    if n >= buf.len() { return None; }
    worker_role_from_args(&buf[..n])
}

#[cfg(any(target_os = "macos", test))]
fn worker_role_from_args(buf: &[u8]) -> Option<&'static str> {
    // KERN_PROCARGS2 returns argc, the executable path, NUL padding and argv. Only inspect argv[1].
    let (argc, strings) = buf.split_first_chunk::<4>()?;
    if i32::from_ne_bytes(*argc) < 2 { return None; }
    let path = std::ffi::CStr::from_bytes_until_nul(strings).ok()?;
    let rest = &strings[path.to_bytes_with_nul().len()..];
    let argv = &rest[rest.iter().position(|&b| b != 0)?..];
    match argv.split_inclusive(|&b| b == 0).nth(1)? {
        b"build-worker\0" => Some("build-worker"),
        b"kernel-worker\0" => Some("kernel-worker"),
        b"native-env\0" => Some("native-env"),
        _ => None,
    }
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

/// The memory this process can still take, an estimate: the system's available memory, within the limit of each cgroup it runs in, where
/// the caches that the kernel can take back count as available too.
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

/// The memory that a process elsewhere on this machine can still take: the system's available memory, whatever limits this
/// process has.
pub fn machine_available_memory() -> u64 {
    #[cfg(target_os = "macos")]
    {
        macos_available_memory().expect("available memory from host_statistics64")
    }
    #[cfg(not(target_os = "macos"))]
    {
        fs::read_to_string("/proc/meminfo").ok().and_then(|text| mem_available(&text)).expect("MemAvailable in /proc/meminfo")
    }
}

/// Memory budget for sizing a build's initial upper lane cap.
///
/// On Linux this is [`available_memory`]. On macOS, idle background services often hold ~2–3 GiB of
/// uncompressed anonymous pages (`internal_page_count`) that the macOS memory compressor shrinks in RAM
/// without swapping once a build allocates; crediting up to 3 GiB of not-yet-compressed anonymous pages
/// (minus `total_uncompressed_pages_in_compressor`, bounded by wired + compressed RAM) avoids capping
/// idle 7–8 GiB Macs to one lane without treating large active user working sets as free. Live fork
/// admission still gates every concurrent fork on [`available_memory`].
pub fn plan_available_memory() -> u64 {
    #[cfg(target_os = "macos")]
    {
        macos_plan_available_memory().expect("plan memory from host_statistics64")
    }
    #[cfg(not(target_os = "macos"))]
    {
        available_memory()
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
        let reserve = 128u64 << 20;
        // Unbounded cgroup returns host MemAvailable unchanged.
        fs::write(user_slice.join("memory.max"), "max\n").unwrap();
        fs::write(user_slice.join("memory.high"), "max\n").unwrap();
        fs::write(user_slice.join("memory.current"), format!("{}\n", 2 * gib)).unwrap();
        assert_eq!(cgroup_available_in(leaf.clone(), &root, 30 * gib), 30 * gib);

        // Ancestor memory.max tighter than host MemAvailable. The file cache counts as available, less a reserve.
        fs::write(user_slice.join("memory.max"), format!("{}\n", 12 * gib)).unwrap();
        fs::write(user_slice.join("memory.current"), format!("{}\n", 5 * gib)).unwrap();
        fs::write(user_slice.join("memory.stat"), format!("anon {}\nactive_file {}\ninactive_file {}\n", 4 * gib, gib / 2, gib / 2)).unwrap();
        assert_eq!(cgroup_available_in(leaf.clone(), &root, 30 * gib), 8 * gib - reserve);

        // memory.high tighter than memory.max also bounds available memory.
        fs::write(user_slice.join("memory.high"), format!("{}\n", 10 * gib)).unwrap();
        assert_eq!(cgroup_available_in(leaf.clone(), &root, 30 * gib), 6 * gib - reserve);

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
    fn reclaimable_is_what_the_kernel_takes_back() {
        let (mib, reserve) = (1u64 << 20, 128u64 << 20);
        // Shared memory is in `file` and not in the two lists.
        let stat = format!("anon {}\nfile {}\nshmem {}\nfile_mapped {}\nfile_dirty {}\nfile_writeback {}\ninactive_file {}\nactive_file {}\nslab_reclaimable {}\nslab {}\n",
            400 * mib, 9000 * mib, 200 * mib, 3000 * mib, 70 * mib, 30 * mib, 1700 * mib, 7100 * mib, 500 * mib, 700 * mib);
        assert_eq!(reclaimable(&stat), (1700 + 7100 - 70 - 30 + 500) * mib - 2 * reserve);
        // At most half of a small cache is kept back.
        assert_eq!(reclaimable(&format!("inactive_file {}\nactive_file 0\n", 100 * mib)), 50 * mib);
        assert_eq!(reclaimable(&format!("file_dirty {}\ninactive_file {}\n", 100 * mib, 40 * mib)), 0);
        assert_eq!(reclaimable(""), 0);
    }

    #[test]
    fn caches_that_a_child_keeps_are_not_available() {
        let root = std::env::temp_dir().join(format!("leap-cgroup-min-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let (gib, reserve) = (1u64 << 30, 128u64 << 20);
        let cgroup = |name: &str, current: u64, anon: u64, cache: u64, min: &str| {
            let dir = root.join(name);
            fs::create_dir_all(&dir).unwrap();
            fs::write(dir.join("memory.current"), format!("{current}\n")).unwrap();
            fs::write(dir.join("memory.stat"), format!("anon {anon}\nactive_file {cache}\n")).unwrap();
            fs::write(dir.join("memory.min"), format!("{min}\n")).unwrap();
            dir
        };
        // A slice of 10 GiB with the build (1 GiB of its own) and a service with 8 GiB of file cache.
        let slice = cgroup("slice", 9 * gib, gib, 8 * gib, "0");
        fs::write(slice.join("memory.max"), format!("{}\n", 10 * gib)).unwrap();
        let build = cgroup("slice/build", gib, gib, 0, "0");
        let available = || cgroup_available_in(build.clone(), &root, 64 * gib);
        cgroup("slice/service", 8 * gib, 0, 8 * gib, "0");
        assert_eq!(available(), 9 * gib - reserve);
        // The service keeps all of its cache, or the part within its `memory.min`.
        for min in ["max".to_string(), (9 * gib).to_string(), (8 * gib).to_string()] {
            cgroup("slice/service", 8 * gib, 0, 8 * gib, &min);
            assert_eq!(available(), gib, "{min}");
        }
        cgroup("slice/service", 8 * gib, 0, 8 * gib, &(3 * gib).to_string());
        assert_eq!(available(), 6 * gib - reserve);
        // A service whose own `memory.min` a part of it can have for its caches alone, while the rest holds memory that can't be dropped.
        cgroup("slice", 9 * gib, 5 * gib, 4 * gib, "0");
        cgroup("slice/service", 8 * gib, 4 * gib, 4 * gib, &(5 * gib).to_string());
        assert_eq!(available(), gib);
        // The same when its `memory.stat` can't be read.
        fs::remove_file(root.join("slice/service/memory.stat")).unwrap();
        assert_eq!(available(), gib);
        // A `memory.min` that is there but can't be read, and none.
        let service = cgroup("slice/service", 8 * gib, 0, 8 * gib, "0");
        cgroup("slice", 9 * gib, gib, 8 * gib, "0");
        fs::remove_file(service.join("memory.min")).unwrap();
        assert_eq!(available(), 9 * gib - reserve);
        fs::create_dir(service.join("memory.min")).unwrap();
        assert_eq!(available(), gib);
        // Many small services: the reserve is the slice's, once.
        cgroup("slice", 9 * gib, gib, 8 * gib, "0");
        fs::remove_dir_all(root.join("slice/service")).unwrap();
        for i in 0..32 { cgroup(&format!("slice/small{i}"), gib / 4, 0, gib / 4, &(gib / 2).to_string()); }
        assert_eq!(available(), gib);
        for i in 0..32 { fs::remove_dir_all(root.join(format!("slice/small{i}"))).unwrap(); }
        // What the slice keeps from the limits above it doesn't matter at its own.
        cgroup("slice/service", 8 * gib, 0, 8 * gib, "0");
        fs::write(slice.join("memory.min"), format!("{}\n", 10 * gib)).unwrap();
        assert_eq!(available(), 9 * gib - reserve);
        // `memory.high` leaves as much less.
        cgroup("slice/service", 8 * gib, 0, 8 * gib, "max");
        fs::write(slice.join("memory.high"), format!("{}\n", 8 * gib)).unwrap();
        assert_eq!(available(), 0);
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn cgroup_available_inspects_bounded_root_for_nested_and_root_only_paths() {
        let root = std::env::temp_dir().join(format!("leap-cgroup-root-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let nested = root.join("user.slice/session-1.scope");
        fs::create_dir_all(&nested).unwrap();

        let gib = 1u64 << 30;
        let reserve = 128u64 << 20;
        // Root-only cgroup namespace path (`0::/` resolves to `root` itself).
        assert_eq!(cgroup_v2_rel("0::/\n").map(|rel| root.join(rel.trim_start_matches('/'))), Some(root.clone()));
        fs::write(root.join("memory.max"), format!("{}\n", 8 * gib)).unwrap();
        fs::write(root.join("memory.high"), "max\n").unwrap();
        fs::write(root.join("memory.current"), format!("{}\n", 3 * gib)).unwrap();
        fs::write(root.join("memory.stat"), format!("inactive_file {}\n", gib)).unwrap();
        assert_eq!(cgroup_available_in(root.clone(), &root, 30 * gib), 6 * gib - reserve);

        // Tighter root memory.high bounds both root-only and nested paths when children are unbounded/looser.
        fs::write(nested.join("memory.max"), "max\n").unwrap();
        fs::write(nested.join("memory.current"), format!("{}\n", 2 * gib)).unwrap();
        fs::write(root.join("memory.high"), format!("{}\n", 6 * gib)).unwrap();
        assert_eq!(cgroup_available_in(root.clone(), &root, 30 * gib), 4 * gib - reserve);
        assert_eq!(cgroup_available_in(nested.clone(), &root, 30 * gib), 4 * gib - reserve);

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

    #[test]
    fn macos_plan_memory_credits_idle_compressible_pool_and_bounds_active_and_swapping_loads() {
        let gib = 1u64 << 30;
        let page = 16384u64;
        let pages = |mib: u64| ((mib << 20) / page) as u32;
        let pages64 = |mib: u64| (mib << 20) / page;

        // Idle 7 GiB Mac at startup with ~3 GiB uncompressed idle internal pages: live available is
        // ~3.3 GiB (< 4 GiB, which would cap at 1 lane), while plan memory (~6.15 GiB) reflects headroom
        // once macOS compresses idle daemons in RAM.
        let total_7g = 7 * gib;
        let avail = macos_available_from_pages(total_7g, page, pages(3089), pages(43), pages(724), pages(37));
        let plan = macos_plan_memory_from_pages(total_7g, page, pages(3089), pages(43), pages(724), pages(37), pages64(137));
        assert!(avail < 4 * gib, "expected live avail < 4 GiB, got {avail}");
        assert!(plan >= 6 * gib, "expected plan memory >= 6 GiB, got {plan}");
        assert!(plan >= avail && plan <= total_7g);

        // 7 GiB Mac with 2.5 GiB active incompressible pages (~1.4 GiB already compressed): plan steps
        // down to ~4.0 GiB (2 lanes, not 3).
        let busy_2560 = macos_plan_memory_from_pages(total_7g, page, pages(3544), pages(1), pages(746), pages(417), pages64(1398));
        assert!(busy_2560 >= 4 * gib && busy_2560 < 5 * gib, "expected 4-5 GiB for 2.5 GiB active load, got {busy_2560}");

        // 7 GiB Mac with 3.5 GiB active incompressible pages, or already swapping (compressor flushed to
        // disk so comp=99 MiB while uncomp=1839 MiB): plan stays < 3 GiB (1 lane).
        let busy_3584 = macos_plan_memory_from_pages(total_7g, page, pages(4340), pages(2), pages(759), pages(512), pages64(1668));
        assert!(busy_3584 < 3 * gib, "expected < 3 GiB for 3.5 GiB active load, got {busy_3584}");
        let swapping = macos_plan_memory_from_pages(total_7g, page, pages(5227), pages(2), pages(759), pages(99), pages64(1839));
        assert!(swapping < 3 * gib, "expected < 3 GiB when actively swapping, got {swapping}");

        // 16 GiB Mac with 10 GiB in active use (browser + editor): even if nothing is compressed yet,
        // credit is capped at 3 GiB so plan stays ~7.5 GiB (4 lanes, never 8), and with 1.5 GiB already
        // compressed it stays ~6.0 GiB (3 lanes).
        let total_16g = 16 * gib;
        let busy_16g_fresh = macos_plan_memory_from_pages(total_16g, page, pages(9728), pages(0), pages(1536), pages(512), 0);
        assert!(busy_16g_fresh < 8 * gib, "expected < 8 GiB on busy 16 GiB Mac, got {busy_16g_fresh}");
        let busy_16g_warm = macos_plan_memory_from_pages(total_16g, page, pages(9728), pages(0), pages(1536), pages(512), pages64(1536));
        assert!(busy_16g_warm <= 6 * gib, "expected <= 6 GiB on busy 16 GiB Mac with compressed pool, got {busy_16g_warm}");
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn macos_plan_memory_bounds_live_available() {
        let total = total_memory();
        let avail = try_available_memory().expect("live macos available memory");
        let plan = plan_available_memory();
        assert!(plan >= avail, "plan memory ({plan}) must be at least live available ({avail})");
        assert!(plan <= total, "plan memory ({plan}) must not exceed total ({total})");
    }

    #[test]
    fn worker_role_reads_only_a_complete_second_argument() {
        let args = |argc: i32, tail: &[u8]| {
            worker_role_from_args(&[&argc.to_ne_bytes()[..], b"/path with spaces/leap-elab\0\0\0", tail].concat())
        };
        assert_eq!(args(2, b"leap-elab\0build-worker\0"), Some("build-worker"));
        assert_eq!(args(2, b"/path with spaces/\xff\0kernel-worker\0"), Some("kernel-worker"));
        assert_eq!(args(3, b"leap-elab\0native-env\0\xff\0"), Some("native-env"));
        assert_eq!(args(3, b"leap-elab\0build\0build-worker\0"), None);
        assert_eq!(args(2, b"leap-elab\0--kernel-worker\0"), None);
        assert_eq!(args(2, b"leap-elab\0native-env\xff\0"), None);
        assert_eq!(args(1, b"leap-elab\0native-env\0"), None);
        assert_eq!(args(2, b"leap-elab\0\0native-env\0"), None);
        assert_eq!(args(2, b"leap-elab\0build-worker"), None);
        assert_eq!(args(2, b"leap-elab\0"), None);
        assert_eq!(args(2, b""), None);
        assert_eq!(worker_role_from_args(&[2, 0]), None);
        assert_eq!(worker_role_from_args(&2i32.to_ne_bytes()), None);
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
        assert_eq!(worker_role(child_pid), None);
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
