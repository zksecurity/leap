#![forbid(unsafe_code)]
//! The template of file workers over one dependency set (`leap-elab lsp-template`): a process that loads what every
//! file over the set loads before its own modules ([`LspBase`]) once, then forks a worker for each file opened over
//! it, which shares those pages with the template and its other workers copy-on-write, as the build's zygote forks
//! its lanes. A file's `lsp-worker` resolves its workspace, ensures the template of its base is listening
//! ([`ensure`]), hands the session metadata to the watchdog, and exits so the watchdog connects directly to the
//! template without keeping a per-file relay process alive.
use crate::build::deps::{SetText, acquire_reader_lease};
use crate::build::lsp_env::{BaseSpec, LspBase};
use std::io::{Read, Write};
#[cfg(target_os = "linux")]
use std::os::linux::net::SocketAddrExt;
use std::os::unix::net::{SocketAddr, UnixListener, UnixStream};
use std::time::{Duration, Instant};

/// The environment variable the watchdog gives its workers its pid in: a template ends with the watchdog.
pub(crate) const WATCHDOG: &str = "LEAP_LSP_WATCHDOG";

/// The private (`0700`) state directory the watchdog creates for per-worker/template cache-failure and
/// eviction files, inherited by workers and templates.
pub(crate) const STATE_DIR: &str = "LEAP_LSP_STATE_DIR";

static WATCHDOG_STATE_DIR: std::sync::OnceLock<std::path::PathBuf> = std::sync::OnceLock::new();
#[cfg(test)]
static FALLBACK_STATE_DIR: std::sync::OnceLock<crate::cli::TempDir> = std::sync::OnceLock::new();

/// Register the watchdog's private state directory for this process.
pub(crate) fn set_state_dir(dir: std::path::PathBuf) {
    let _ = WATCHDOG_STATE_DIR.set(dir);
}

fn resolve_state_dir(
    watchdog_dir: Option<&std::path::Path>,
    env_dir: Option<std::ffi::OsString>,
) -> Result<std::path::PathBuf, String> {
    if let Some(dir) = watchdog_dir {
        return Ok(dir.to_path_buf());
    }
    if let Some(dir) = env_dir.filter(|v| !v.is_empty()) {
        return Ok(std::path::PathBuf::from(dir));
    }
    Err(format!("{STATE_DIR} is not set"))
}

/// The private (`0700`) directory holding LSP cache-failure and eviction files, or an error if neither
/// the watchdog registered one nor [`STATE_DIR`] was inherited.
pub(crate) fn try_state_dir() -> Result<std::path::PathBuf, String> {
    resolve_state_dir(WATCHDOG_STATE_DIR.get().map(std::path::PathBuf::as_path), std::env::var_os(STATE_DIR))
}

/// The private (`0700`) directory holding LSP cache-failure and eviction files.
///
/// Outside tests, the watchdog registers its directory at startup and workers/templates inherit it via
/// [`STATE_DIR`]. Unit tests that exercise watchdog helpers without starting `watchdog::run` get a
/// test-only temporary directory.
pub(crate) fn state_dir() -> std::path::PathBuf {
    match try_state_dir() {
        Ok(dir) => dir,
        #[cfg(test)]
        Err(_) => FALLBACK_STATE_DIR
            .get_or_init(|| {
                let dir = crate::cli::TempDir::new("leap-lsp");
                leap_sys::process::remove_dir_at_exit(dir.path().to_path_buf());
                dir
            })
            .path()
            .to_path_buf(),
        #[cfg(not(test))]
        Err(e) => panic!("leap-lsp: {e}"),
    }
}

/// How long a template whose workers all ended waits for another before it ends.
const IDLE: Duration = Duration::from_secs(60);

/// Single-byte connection header: probe (confirm the listener is up, do not fork) vs fork a file worker.
pub(crate) const CMD_PROBE: u8 = b'P';
pub(crate) const CMD_FORK: u8 = b'F';

/// Which template it is: the base it loads, and the environment its workers elaborate in (the one the `lsp-worker`
/// that starts it has, which the template inherits).
#[derive(serde::Serialize, serde::Deserialize)]
struct Template {
    spec: BaseSpec,
    toolchain: Option<String>,
    src_search_path: Option<String>,
    watchdog: u32,
    lean_version: String,
}

impl Template {
    /// The abstract socket the template listens at: one per watchdog and template. The watchdog's PID is not its alone, as the processes of
    /// two PID namespaces may share a network namespace, which these names are of: its state directory, of a random name, is.
    fn socket(&self) -> String {
        let mut key = blake3::Hasher::new();
        key.update(&serde_json::to_vec(self).expect("serialize a template")).update(state_dir().as_os_str().as_encoded_bytes());
        format!("leap-lsp-template-{}-{}", self.watchdog, &key.finalize().to_hex()[..32])
    }
}

fn failure_file_in(dir: &std::path::Path, name: &str) -> std::path::PathBuf {
    dir.join(format!("{name}.cache-failure"))
}

fn evict_file_in(dir: &std::path::Path, name: &str) -> std::path::PathBuf {
    dir.join(format!("{name}.cache-evict"))
}

fn cache_failure_in(dir: &std::path::Path, name: &str) -> Option<String> {
    let message = std::fs::read_to_string(failure_file_in(dir, name)).ok()?;
    Some(message.trim().strip_prefix("error: ").unwrap_or(message.trim()).to_owned())
}

/// Where the template at socket `name`, or a worker it forked before the worker took its session, leaves the message
/// of the cache failure it ended on (`build::partial::fatal`): a failure that the watchdog's readers of the template
/// find by its socket.
pub(crate) fn failure_file(name: &str) -> std::path::PathBuf {
    failure_file_in(&state_dir(), name)
}

/// Where the template at socket `name` records the artifact of the cache failure it ended on, which the watchdog
/// evicts before it starts the file's worker again (`build::partial::EVICT_VAR`).
pub(crate) fn evict_file(name: &str) -> std::path::PathBuf {
    evict_file_in(&state_dir(), name)
}

/// The message of the cache failure the template at socket `name` ended on, if it did ([`failure_file`]).
pub(crate) fn cache_failure(name: &str) -> Option<String> {
    cache_failure_in(&state_dir(), name)
}

#[cfg(not(target_os = "linux"))]
fn socket_tag(name: &str) -> String {
    blake3::hash(name.as_bytes()).to_hex()[..16].to_owned()
}

#[cfg(not(target_os = "linux"))]
fn socket_path_in(dir: &std::path::Path, name: &str) -> std::path::PathBuf {
    dir.join(format!("{}.s", socket_tag(name)))
}

#[cfg(not(target_os = "linux"))]
fn socket_lock_in(dir: &std::path::Path, name: &str) -> std::io::Result<std::fs::File> {
    std::fs::create_dir_all(dir)?;
    let lock_path = dir.join(format!("{}.l", socket_tag(name)));
    let file = std::fs::OpenOptions::new().create(true).read(true).write(true).open(&lock_path)?;
    file.lock()?;
    Ok(file)
}

fn address_in(dir: &std::path::Path, name: &str) -> Result<SocketAddr, String> {
    #[cfg(target_os = "linux")]
    {
        let _ = dir;
        SocketAddr::from_abstract_name(name).map_err(|e| format!("template socket {name}: {e}"))
    }
    #[cfg(not(target_os = "linux"))]
    {
        let path = socket_path_in(dir, name);
        SocketAddr::from_pathname(&path).map_err(|e| format!("template socket {}: {e}", path.display()))
    }
}

pub(crate) fn address(name: &str) -> Result<SocketAddr, String> {
    address_in(&state_dir(), name)
}

fn probe_addr(addr: &SocketAddr) -> bool {
    let Ok(mut stream) = UnixStream::connect_addr(addr) else { return false };
    let _ = stream.write_all(&[CMD_PROBE]);
    true
}

/// Probe whether the template at socket `name` is already bound and listening.
fn probe(name: &str) -> bool {
    let Ok(addr) = address(name) else { return false };
    probe_addr(&addr)
}

/// Bind the template listener for `name` inside `dir`. Returns `Ok(None)` when another template is
/// already listening on the same socket. On non-Linux, takes a per-socket lock so a stale pathname
/// socket left by an ended or killed template is removed without racing a concurrent starter.
fn bind_socket_in(dir: &std::path::Path, name: &str) -> Result<Option<UnixListener>, String> {
    #[cfg(target_os = "linux")]
    {
        let addr = address_in(dir, name)?;
        match UnixListener::bind_addr(&addr) {
            Ok(listener) => Ok(Some(listener)),
            Err(_) => Ok(None),
        }
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _lock = socket_lock_in(dir, name).map_err(|e| format!("lock template socket: {e}"))?;
        let addr = address_in(dir, name)?;
        if probe_addr(&addr) {
            return Ok(None);
        }
        let path = socket_path_in(dir, name);
        if let Err(e) = std::fs::remove_file(&path) && e.kind() != std::io::ErrorKind::NotFound {
            return Err(format!("remove stale template socket {}: {e}", path.display()));
        }
        UnixListener::bind_addr(&addr)
            .map(Some)
            .map_err(|e| format!("bind template socket {}: {e}", path.display()))
    }
}

fn cleanup_socket_in(dir: &std::path::Path, name: &str) {
    #[cfg(target_os = "linux")]
    let _ = (dir, name);
    #[cfg(not(target_os = "linux"))]
    {
        if let Ok(_lock) = socket_lock_in(dir, name)
            && let Ok(addr) = address_in(dir, name)
            && !probe_addr(&addr)
        {
            let _ = std::fs::remove_file(socket_path_in(dir, name));
        }
    }
}

/// Ensure the template of the base `spec` of the set `set` with the given toolchain and source search path overrides is bound and
/// listening, starting it when none runs (`on_start` tells, before it loads). Returns the abstract socket name for
/// the watchdog to connect to.
pub(crate) fn ensure(
    spec: BaseSpec,
    set: SetText,
    toolchain_override: Option<&std::path::Path>,
    src_search_override: Option<&str>,
    on_start: &mut dyn FnMut(),
) -> Result<String, String> {
    let watchdog: u32 = std::env::var(WATCHDOG).map_err(|_| format!("{WATCHDOG} is not set"))?.parse()
        .map_err(|e| format!("{WATCHDOG}: {e}"))?;
    let state_dir = try_state_dir()?;
    let template = Template {
        spec,
        toolchain: toolchain_override.map(|p| p.to_string_lossy().into_owned()).or_else(|| std::env::var("LEAP_TOOLCHAIN").ok()),
        src_search_path: src_search_override.map(str::to_owned).or_else(|| std::env::var("LEAN_SRC_PATH").ok()),
        watchdog,
        lean_version: lean_rt::patches::active().version.to_owned(),
    };
    let name = template.socket();
    // Validate the socket address up front so an overlong TMPDIR fails with a clear error rather than
    // spawning a template that immediately exits.
    let _ = address_in(&state_dir, &name)?;
    if probe(&name) {
        return Ok(name);
    }
    on_start();
    let exe = leap_sys::process::current_exe().map_err(|e| e.to_string())?;
    let mut cmd = std::process::Command::new(exe);
    let fail_path = failure_file_in(&state_dir, &name);
    let evict_path = evict_file_in(&state_dir, &name);
    // The template's cache failure is its own, not the failure file of the worker that starts it.
    let _ = std::fs::remove_file(&fail_path);
    let _ = std::fs::remove_file(&evict_path);
    cmd.arg("lsp-template")
        .env(crate::build::partial::FAILURE_VAR, &fail_path)
        .env(crate::build::partial::EVICT_VAR, &evict_path)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::inherit());
    if let Some(tc) = toolchain_override {
        cmd.env("LEAP_TOOLCHAIN", tc).env_remove("LEAP_LEAN_PATH");
    }
    if let Some(src) = src_search_override {
        cmd.env("LEAN_SRC_PATH", src);
    }
    if crate::cli::is_verbose() {
        cmd.env("LEAP_VERBOSE", "1");
    }
    let mut child = cmd
        .spawn()
        .map_err(|e| format!("start the language server's template: {e}"))?;
    child.stdin.take().expect("the template's input").write_all(&serde_json::to_vec(&(&template, &set)).expect("serialize a template"))
        .map_err(|e| format!("start the language server's template: {e}"))?;
    // The template listens before it loads; one that finds its socket taken leaves it to the template there.
    loop {
        if probe(&name) {
            // Reaped once it ends, by the process that inherits it.
            std::mem::forget(child);
            return Ok(name);
        }
        if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
            if probe(&name) {
                return Ok(name);
            }
            if status.code() == Some(crate::build::partial::EXIT) {
                // Its artifacts, this worker's own: the watchdog evicts them and starts the file's worker again.
                if crate::build::partial::forward_failures(&evict_path) {
                    leap_sys::process::exit_now(crate::build::partial::EXIT);
                }
                return Err(cache_failure_in(&state_dir, &name)
                    .unwrap_or_else(|| "the leap cache: the language server's template ended on a cache failure".into()));
            }
            return Err(format!("the language server's template ended ({status}) before it listened"));
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}

/// `lsp-template`: the template its input specifies. It listens at its socket first, so that the workers of its
/// base wait for it while it loads, then loads the base and forks a worker for each connection, until the watchdog
/// ends or no worker has run for [`IDLE`]. A base that does not load fails each connection with its error.
pub fn serve() -> i32 {
    lean_rt::obj::prepare_file_build_allocator();
    let mut input = Vec::new();
    if let Err(e) = std::io::stdin().read_to_end(&mut input) {
        eprintln!("leap-lsp-template: read the template: {e}");
        return 1;
    }
    let (template, set): (Template, SetText) = match serde_json::from_slice(&input) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("leap-lsp-template: invalid template: {e}");
            return 1;
        }
    };
    drop(input);
    if let Err(e) = lean_rt::patches::set_active_version(&template.lean_version) {
        eprintln!("leap-lsp-template: {e}");
        return 1;
    }
    let name = template.socket();
    let evict_path = match std::env::var_os(crate::build::partial::EVICT_VAR).filter(|p| !p.is_empty()) {
        Some(p) => std::path::PathBuf::from(p),
        None => {
            eprintln!("leap-lsp-template: {} is not set", crate::build::partial::EVICT_VAR);
            return 1;
        }
    };
    let state_dir = match try_state_dir() {
        Ok(dir) => dir,
        Err(e) => {
            eprintln!("leap-lsp-template: {e}");
            return 1;
        }
    };
    // Before it listens: the `lsp-worker` that waits for it holds a lease on the set until then.
    let lease = acquire_reader_lease(&template.spec.set_dir);
    let listener = match bind_socket_in(&state_dir, &name) {
        Ok(Some(listener)) => listener,
        Ok(None) => return 0,
        Err(e) => {
            eprintln!("leap-lsp-template: {e}");
            return 1;
        }
    };
    let watchdog = leap_sys::process::pidfd_open(template.watchdog as libc::pid_t);
    if watchdog.as_ref().map_or(true, leap_sys::process::pidfd_ended) {
        drop(listener);
        cleanup_socket_in(&state_dir, &name);
        return 0;
    }
    // Watch the editor's watchdog while `LspBase::load` runs (including any nested `LeapServer` build) so a
    // closing editor never leaves an orphaned template, kernel worker, or build subprocess behind. Join the
    // monitor thread before returning so `base.prepare_forks()` / `fork_child` stays single-threaded.
    let load_result = {
        use std::os::fd::AsRawFd;
        let (stop_rd, stop_wr) = std::io::pipe().expect("template watchdog stop pipe");
        let watchdog_ref = watchdog.as_ref().expect("open watchdog pidfd");
        leap_sys::process::scope(|s| {
            s.spawn(|| {
                let mut pfds = [
                    libc::pollfd { fd: watchdog_ref.as_raw_fd(), events: libc::POLLIN, revents: 0 },
                    libc::pollfd { fd: stop_rd.as_raw_fd(), events: libc::POLLIN, revents: 0 },
                ];
                if leap_sys::process::poll_fds(&mut pfds, -1).is_ok()
                    && pfds[0].revents != 0
                    && leap_sys::process::pidfd_ended(watchdog_ref)
                {
                    cleanup_socket_in(&state_dir, &name);
                    leap_sys::process::kill_active_children();
                    leap_sys::process::exit_now(0);
                }
            });
            let res = LspBase::load(template.spec, set, &mut |_| {});
            drop(stop_wr);
            res
        })
    };
    let mut base = match load_result {
        Ok(base) => base,
        Err((_, error)) => {
            fail_connections(listener, &state_dir, &name, &error, evict_path.is_file(), watchdog.as_ref().ok());
            return 1;
        }
    };
    // The base's set holds one of its own.
    drop(lease);
    base.prepare_forks();
    listener.set_nonblocking(true).expect("a nonblocking listener");
    let mut workers: Vec<leap_sys::process::PidFd> = Vec::new();
    let mut idle_since = Instant::now();
    let mut forks = 0usize;
    loop {
        match listener.accept() {
            Ok((mut stream, _)) => {
                let _ = stream.set_nonblocking(false);
                let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
                let mut cmd = [0u8; 1];
                if stream.read_exact(&mut cmd).is_err() || cmd[0] != CMD_FORK {
                    continue;
                }
                let _ = stream.set_read_timeout(None);
                forks += 1;
                let kernel = match base.fork_kernel() {
                    Ok(kernel) => kernel,
                    Err(e) => {
                        fail(stream, &format!("open a kernel session: {e}"));
                        continue;
                    }
                };
                match crate::build::recovery::fork_child("a file worker") {
                    crate::build::recovery::Forked::Child => {
                        drop(listener);
                        let code = match base.after_fork(kernel) {
                            Ok(()) => super::worker::run_forked(base, stream),
                            Err(e) => {
                                fail(stream, &format!("connect to the kernel: {e}"));
                                1
                            }
                        };
                        std::process::exit(code);
                    }
                    crate::build::recovery::Forked::Parent(_, pidfd) => {
                        drop(kernel);
                        workers.push(pidfd);
                    }
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                if forks >= 1 {
                    base.absorb_learned();
                }
            }
            Err(e) => {
                eprintln!("leap-lsp-template: accept: {e}");
                return 1;
            }
        }
        workers.retain(|w| !crate::build::recovery::exited(w));
        if !workers.is_empty() {
            idle_since = Instant::now();
        }
        if watchdog.as_ref().map_or(true, leap_sys::process::pidfd_ended) || idle_since.elapsed() > IDLE {
            drop(listener);
            cleanup_socket_in(&state_dir, &name);
            base.absorb_learned();
            crate::elab::lean_meta::finish_run::<crate::meta::Meta>();
            return 0;
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}

/// Fail the waiting connections. When the watchdog can evict a failed artifact it will immediately
/// start a fresh template, so release the name before notifying it. Otherwise keep serving the error
/// until the watchdog exits or [`IDLE`] elapses.
fn fail_connections(
    listener: UnixListener,
    state_dir: &std::path::Path,
    name: &str,
    error: &str,
    retry: bool,
    watchdog: Option<&leap_sys::process::PidFd>,
) {
    listener.set_nonblocking(true).expect("a nonblocking listener");
    if retry {
        let mut waiting = Vec::new();
        while let Ok((stream, _)) = listener.accept() { waiting.push(stream); }
        close(listener);
        cleanup_socket_in(state_dir, name);
        for stream in waiting { fail_waiting(stream, error); }
        return;
    }
    let start = Instant::now();
    while start.elapsed() < IDLE {
        if watchdog.is_none_or(leap_sys::process::pidfd_ended) {
            break;
        }
        match listener.accept() {
            Ok((stream, _)) => fail_waiting(stream, error),
            Err(_) => std::thread::sleep(Duration::from_millis(20)),
        }
    }
    close(listener);
    cleanup_socket_in(state_dir, name);
}

/// Take no more connections. A process that was started meanwhile can have a copy of the listener for a moment, which would take them too.
fn close(listener: UnixListener) {
    let _ = UnixStream::from(std::os::fd::OwnedFd::from(listener)).shutdown(std::net::Shutdown::Both);
}

/// Tell the watchdog its session cannot open: `error`, as the first message of its stream.
fn fail_waiting(mut stream: UnixStream, error: &str) {
    let _ = stream.set_nonblocking(false);
    let _ = stream.set_read_timeout(Some(Duration::from_secs(2)));
    let mut cmd = [0u8; 1];
    if stream.read_exact(&mut cmd).is_ok() && cmd[0] == CMD_FORK { fail(stream, error); }
}

fn fail(mut stream: UnixStream, error: &str) {
    let _ = crate::lsp::jsonrpc::write_message(&mut stream, &super::jsonrpc::Message::notification(
        "$/leap/templateFailed",
        serde_json::json!({ "message": error }),
    ));
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A template is its base's: specifications equal but for their base's identity, as of a dependency set whose base
    /// changed in place at the same size, are two templates; equal ones, as before and after a change of the set past
    /// the base, are one.
    #[test]
    fn a_template_is_of_its_base_identity() {
        let template = |key: u8| Template {
            spec: BaseSpec {
                set_dir: "/set".into(),
                base: crate::build::lsp_env::BaseOf::Layer(3),
                base_key: [key; 32],
                roots: vec!["A".into()],
                build_modules: vec![],
                natives: Default::default(),
                precompiled: vec![],
            },
            toolchain: None,
            src_search_path: None,
            watchdog: 1,
            lean_version: lean_rt::patches::base().version.to_owned(),
        };
        assert_eq!(template(1).socket(), template(1).socket());
        assert_ne!(template(1).socket(), template(2).socket());
    }

    #[test]
    fn resolve_state_dir_requires_watchdog_or_env() {
        let wd = std::path::Path::new("/tmp/watchdog-dir");
        assert_eq!(resolve_state_dir(Some(wd), None).unwrap(), wd);
        assert_eq!(
            resolve_state_dir(Some(wd), Some(std::ffi::OsString::from("/tmp/env-dir"))).unwrap(),
            wd
        );
        assert_eq!(
            resolve_state_dir(None, Some(std::ffi::OsString::from("/tmp/env-dir"))).unwrap(),
            std::path::Path::new("/tmp/env-dir")
        );
        assert!(resolve_state_dir(None, None).is_err());
        assert!(resolve_state_dir(None, Some(std::ffi::OsString::new())).is_err());
    }

    #[test]
    fn template_socket_rebinds_after_stale_listener_ends() {
        let dir = crate::cli::TempDir::new("leap-lsp");
        let name = format!("leap-lsp-template-{}-0123456789abcdef0123456789abcdef", std::process::id());
        let first = bind_socket_in(dir.path(), &name).unwrap().expect("first template binds");
        // While the first listener is live, a concurrent second starter sees it and yields.
        assert!(bind_socket_in(dir.path(), &name).unwrap().is_none(), "concurrent starter must yield to live listener");
        let addr = address_in(dir.path(), &name).unwrap();
        assert!(probe_addr(&addr));
        // Simulate an ended or SIGKILL'd template: drop the listener without cleaning up the file.
        drop(first);
        // A process that another test starts has the listener too, until it runs its program. It accepts nothing, so each
        // probe takes a place of the listener's queue, and one that finds it full would wait: the probes get rarer.
        let (dropped, mut pause) = (std::time::Instant::now(), std::time::Duration::from_millis(5));
        loop {
            assert!(dropped.elapsed() < std::time::Duration::from_secs(30), "the dropped listener still answers");
            if !probe_addr(&addr) { break; }
            std::thread::sleep(pause);
            pause = (pause * 2).min(std::time::Duration::from_secs(1));
        }
        // A second template for the same watchdog and base must remove the stale socket and rebind.
        let second = bind_socket_in(dir.path(), &name).unwrap().expect("second template must rebind over stale socket");
        assert!(probe_addr(&addr));
        drop(second);
        cleanup_socket_in(dir.path(), &name);
    }

    #[cfg(not(target_os = "linux"))]
    #[test]
    fn template_socket_fits_normal_macos_tmpdir_and_rejects_overlong() {
        // Mirror a normal logged-in macOS TMPDIR: `/var/folders/xx/<30 chars>/T/` (49 bytes).
        let base = std::path::PathBuf::from(format!("/tmp/l-{}", std::process::id()));
        let pad_len = 49usize.saturating_sub(base.to_str().unwrap().len() + 3);
        let parent = base.join("a".repeat(pad_len)).join("T");
        std::fs::create_dir_all(&parent).unwrap();
        assert_eq!(parent.to_str().unwrap().len(), 49);
        let prefix = format!("leap-lsp-{}", std::process::id());
        let state = leap_sys::fs::create_private_dir(&parent, &prefix).unwrap();
        let name = format!("leap-lsp-template-{}-0123456789abcdef0123456789abcdef", std::process::id());
        let sock = socket_path_in(&state, &name);
        assert!(sock.to_str().unwrap().len() < 104, "socket path too long ({}): {}", sock.to_str().unwrap().len(), sock.display());
        let listener = bind_socket_in(&state, &name).unwrap().expect("bind under 49-byte TMPDIR");
        let addr = address_in(&state, &name).unwrap();
        assert!(probe_addr(&addr));
        drop(listener);
        cleanup_socket_in(&state, &name);
        // Also verify the host's own std::env::temp_dir() works directly.
        let host_state = crate::cli::TempDir::new("leap-lsp");
        let host_listener = bind_socket_in(host_state.path(), &name).unwrap().expect("bind under host temp_dir");
        assert!(probe_addr(&address_in(host_state.path(), &name).unwrap()));
        drop(host_listener);
        cleanup_socket_in(host_state.path(), &name);
        // An absurdly long parent directory must return Err rather than panicking.
        let too_long = parent.join("x".repeat(80));
        assert!(address_in(&too_long, &name).is_err());
        let _ = std::fs::remove_dir_all(&base);
    }

    #[test]
    fn fail_connections_exits_promptly_when_watchdog_ends() {
        let dir = crate::cli::TempDir::new("leap-lsp-fail-wd");
        let name = format!("leap-lsp-template-{}-fedcba9876543210fedcba9876543210", std::process::id());
        let listener = bind_socket_in(dir.path(), &name).unwrap().expect("bind listener");
        // As a process has it that another test starts now. macOS doesn't shut a listener down.
        #[cfg(target_os = "linux")]
        let _copy = listener.try_clone().unwrap();
        let mut child = std::process::Command::new("sleep").arg("10").spawn().unwrap();
        let pidfd = leap_sys::process::pidfd_open(child.id() as libc::pid_t).unwrap();
        let _ = child.kill();
        let _ = child.wait();
        let start = Instant::now();
        fail_connections(listener, dir.path(), &name, "boom", false, Some(&pidfd));
        assert!(start.elapsed() < Duration::from_secs(2), "fail_connections must exit promptly after watchdog exits");
        let addr = address_in(dir.path(), &name).unwrap();
        assert!(!probe_addr(&addr), "socket must be cleaned up on watchdog exit");
    }
}
