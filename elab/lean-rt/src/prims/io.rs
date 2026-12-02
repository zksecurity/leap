//! Files, directories and processes: Lean's `runtime/io.cpp` and `runtime/process.cpp`, their Linux paths.
//!
//! A handle is an external object of kind [`K_HANDLE`] owning a C stream (`FILE`), closed when the handle is
//! released; the process's standard output and error are Rust's, so that what Lean code writes to them keeps its
//! order with what the host writes. A child process is Lean's `Child`: its three handles (`Unit` when not piped), the
//! pid as a `UInt32` and whether it leads a session of its own as a `UInt8`. Failures are `IO.Error`s decoded from
//! `errno` as Lean's runtime decodes them ([`io_error`]).
//!
//! The instructions of child processes (the SAT solver of `bv_decide`) are counted apart from the interpreter's (a
//! counter that follows children, from spawn to exit), so that they can be reported beside the in-process count, as
//! stock's baseline counts in-process only.
use super::string::{byte_array, mk_byte_array, mk_string_from_bytes};
use super::sys::{io_error_msg, io_ok};
use crate::interp::{Host, R, Rt};
use crate::obj::*;
use crate::typed::Erased;
use std::ffi::{CStr, CString};
use std::io::Write;
use std::sync::Arc;

pub const K_HANDLE: usize = 200;

/// What a handle reads or writes.
enum Handle {
    /// The process's standard output or error (file descriptor 1 or 2), written through Rust's.
    Std(i32),
    /// A C stream: a file, a pipe to or from a child, or the process's standard input.
    File(Arc<FileStream>),
}

/// Owned C stdio stream. libc serializes access to a FILE, and each I/O worker holds the stream
/// alive until its call returns. Whether it is a regular file's opened by path, whose calls cannot block indefinitely
/// ([`on_stream`]); the standard input and a child's pipes count as not.
struct FileStream {
    fp: *mut libc::FILE,
    regular: bool,
}

unsafe impl Send for FileStream {}
unsafe impl Sync for FileStream {}

impl FileStream {
    fn new(fp: *mut libc::FILE, regular: bool) -> FileStream {
        FileStream { fp, regular }
    }

    fn as_ptr(&self) -> *mut libc::FILE {
        self.fp
    }
}

/// Run `f`, a call on stream `fp`: on this thread for a regular file, which a call blocks only briefly (stock runs it on
/// its task's thread), and for any other (a pipe, a terminal, a socket) on a worker while the other tasks run
/// ([`crate::tasks::blocking`]): starting one costs far more than a regular file's call.
fn on_stream<H: Host, T: Send + 'static>(rt: &mut Rt<H>, fp: &FileStream, f: impl FnOnce() -> T + Send + 'static) -> R<T> {
    if fp.regular { Ok(f()) } else { crate::tasks::blocking(rt, f) }
}

impl Drop for FileStream {
    fn drop(&mut self) {
        if !self.fp.is_null() && self.fp != unsafe { stdin } {
            unsafe { libc::fclose(self.fp) };
        }
    }
}

fn file_handle(fp: *mut libc::FILE) -> Handle {
    Handle::File(Arc::new(FileStream::new(fp, false)))
}

unsafe extern "C" {
    static mut stdin: *mut libc::FILE;
}

#[derive(Default)]
pub struct Io {
    /// The current standard input, output and error streams (`IO.FS.Stream`s), once Lean code has asked for or
    /// replaced one (`IO.getStdout`, `IO.setStdout`, …).
    streams: [Option<Obj>; 3],
    /// The children not yet waited for, by pid, with their instruction counters.
    pub children: Vec<(u32, Counter)>,
    /// The path `IO.appPath` reports: the `lean` executable of the toolchain, next to its `cadical`.
    pub app_path: String,
    /// Instructions of child processes (the SAT solver) since the last [`Io::take_child_instructions`], and
    /// the number of runs.
    pub child_instructions: u64,
    pub child_runs: u64,
    /// Whether a panic ends the process (`Lean.Internal.setExitOnPanic`).
    pub exit_on_panic: bool,
    /// While recording, what Lean code observed of the file system, the environment and other processes: a module's
    /// build records the files its elaboration reads (`include_str` and the like), on which its cached artifact
    /// depends, and a program run what its result depends on.
    pub observed: Option<Observed>,
}

/// What Lean code observed of the world outside the process, through the primitives that read it: each path made
/// absolute against the current directory as Lean code passed it, not resolved further.
#[derive(Default, serde::Serialize, serde::Deserialize)]
pub struct Observed {
    /// Files opened for reading (`IO.FS.Handle.mk`), whether they opened or not.
    pub read: std::collections::BTreeSet<std::path::PathBuf>,
    /// Directories listed (`System.FilePath.readDir`).
    pub listed: std::collections::BTreeSet<std::path::PathBuf>,
    /// Paths whose metadata was read following a final symbolic link (`System.FilePath.metadata`), or not
    /// (`symlinkMetadata`).
    pub stat: std::collections::BTreeSet<std::path::PathBuf>,
    pub lstat: std::collections::BTreeSet<std::path::PathBuf>,
    /// Paths resolved (`IO.FS.realPath`).
    pub real: std::collections::BTreeSet<std::path::PathBuf>,
    /// Environment variables read (`IO.getEnv`).
    pub env: std::collections::BTreeSet<String>,
    /// Processes started (`IO.Process.spawn`), in order.
    pub spawned: Vec<Spawn>,
}

/// A process Lean code started: its program, arguments, absolute working directory and the variables it set or unset
/// over the environment, inherited or not.
#[derive(serde::Serialize, serde::Deserialize, PartialEq, Debug)]
pub struct Spawn {
    pub cmd: String,
    pub args: Vec<String>,
    pub cwd: std::path::PathBuf,
    pub env: Vec<(String, Option<String>)>,
    pub inherit_env: bool,
}

/// Path `path`, absolute against the current directory.
fn absolute(path: &str) -> std::path::PathBuf {
    std::path::absolute(path).unwrap_or_else(|_| path.into())
}

/// Record with `f` what Lean code observes, while recording.
fn observe<H: Host>(rt: &mut Rt<H>, f: impl FnOnce(&mut Observed)) {
    if let Some(o) = &mut rt.io.observed {
        f(o);
    }
}

impl Io {
    /// The current standard streams, which revert to the process's.
    pub fn take_streams(&mut self) -> [Option<Obj>; 3] {
        std::mem::take(&mut self.streams)
    }
    /// Make `streams` the current standard streams.
    pub fn set_streams(&mut self, streams: [Option<Obj>; 3]) {
        self.streams = streams;
    }
    /// End the processes a declaration started and did not wait for.
    pub fn end_declaration(&mut self) {
        for (pid, counter) in self.children.drain(..) {
            unsafe {
                libc::kill(pid as i32, libc::SIGKILL);
                libc::waitpid(pid as i32, std::ptr::null_mut(), 0);
            }
            counter.close();
        }
    }
    pub fn take_child_instructions(&mut self) -> (u64, u64) {
        let r = (self.child_instructions, self.child_runs);
        self.child_instructions = 0;
        self.child_runs = 0;
        r
    }
}

/// A user-mode instruction counter of this thread and the processes it spawns after opening it, with this
/// thread's own count at the start, to tell the children's apart.
pub struct Counter {
    fd: i32,
    own_start: u64,
}

fn perf_open(inherit: bool) -> i32 {
    let mut attr = [0u8; 128];
    attr[4..8].copy_from_slice(&128u32.to_ne_bytes());
    attr[8..16].copy_from_slice(&1u64.to_ne_bytes()); // PERF_COUNT_HW_INSTRUCTIONS
    // exclude_kernel, exclude_hv, and inherit.
    let mut flags = (1u64 << 5) | (1u64 << 6);
    if inherit {
        flags |= 1 << 1;
    }
    attr[40..48].copy_from_slice(&flags.to_ne_bytes());
    unsafe { libc::syscall(libc::SYS_perf_event_open, attr.as_ptr(), 0, -1, -1, 0) as i32 }
}
fn perf_read(fd: i32) -> u64 {
    let mut v: u64 = 0;
    if fd >= 0 {
        unsafe { libc::read(fd, &mut v as *mut u64 as *mut libc::c_void, 8) };
    }
    v
}
thread_local! {
    static OWN: i32 = perf_open(false);
}
fn own_count() -> u64 {
    OWN.with(|fd| perf_read(*fd))
}
impl Counter {
    fn start() -> Counter {
        Counter { fd: perf_open(true), own_start: own_count() }
    }
    /// The children's instructions so far.
    fn children(&self) -> u64 {
        let all = perf_read(self.fd);
        let own = own_count() - self.own_start;
        all.saturating_sub(own)
    }
    fn close(self) -> u64 {
        let n = self.children();
        if self.fd >= 0 {
            unsafe { libc::close(self.fd) };
        }
        n
    }
}

// Errors.

/// `IO.Error`'s constructors for operating-system errors, by tag.
#[derive(Clone, Copy, PartialEq)]
enum Kind {
    AlreadyExists = 0,
    Other = 1,
    ResourceBusy = 2,
    ResourceVanished = 3,
    UnsupportedOperation = 4,
    HardwareFault = 5,
    UnsatisfiedConstraints = 6,
    IllegalOperation = 7,
    ProtocolError = 8,
    TimeExpired = 9,
    Interrupted = 10,
    NoFileOrDirectory = 11,
    InvalidArgument = 12,
    PermissionDenied = 13,
    ResourceExhausted = 14,
    InappropriateType = 15,
    NoSuchThing = 16,
}

/// The constructor `decode_uv_error_impl` picks for libuv error `code` (a negated `errno` on Linux).
fn kind(code: i32) -> Kind {
    use libc::*;
    use Kind::*;
    match -code {
        EINTR => Interrupted,
        ELOOP | ENAMETOOLONG | EDESTADDRREQ | EBADF | EINVAL | EILSEQ | ENOTCONN | ENOTSOCK => InvalidArgument,
        ENOENT => NoFileOrDirectory,
        EACCES | EROFS | ECONNABORTED | EFBIG | EPERM => PermissionDenied,
        EMFILE | ENFILE | ENOSPC | E2BIG | EAGAIN | EMLINK | EMSGSIZE | ENOBUFS | ENOMEM => ResourceExhausted,
        EISDIR | ENOTDIR => InappropriateType,
        ENXIO | EHOSTUNREACH | ENETUNREACH | ECONNREFUSED | ENODATA | ESRCH => NoSuchThing,
        EEXIST | EISCONN => AlreadyExists,
        EIO => HardwareFault,
        ENOTEMPTY => UnsatisfiedConstraints,
        ENOTTY => IllegalOperation,
        ECONNRESET | ENETDOWN | EPIPE => ResourceVanished,
        EPROTO | EPROTONOSUPPORT | EPROTOTYPE => ProtocolError,
        ETIMEDOUT => TimeExpired,
        EADDRINUSE | EBUSY | ETXTBSY => ResourceBusy,
        EADDRNOTAVAIL | EAFNOSUPPORT | ENODEV | ENOPROTOOPT | ENOSYS | ENOTSUP | ERANGE | ESPIPE | EXDEV => UnsupportedOperation,
        _ => Other,
    }
}

/// libuv's message for error `code`.
pub fn uv_strerror(code: i32) -> String {
    unsafe { CStr::from_ptr(super::uv::ffi::uv_strerror(code)) }.to_string_lossy().into_owned()
}

/// `lean_crt_to_uv_err`: the libuv error for `errno` value `e`, approximated where libuv has none.
fn crt_to_uv(e: i32) -> i32 {
    use libc::*;
    -match e {
        EDEADLK => EBUSY,
        EDOM => EINVAL,
        EIDRM => EPIPE,
        EINPROGRESS => EISCONN,
        ENETRESET | ENOLINK => ECONNRESET,
        ENOLCK => EAGAIN,
        ENOSR => ENOBUFS,
        ENOSTR | ENOEXEC => EINVAL,
        ETIME => ETIMEDOUT,
        EBADMSG => EPROTO,
        ECHILD => ESRCH,
        ENOMSG => ENODATA,
        e => e,
    }
}

/// `decode_uv_error_impl`: the `IO.Error` of libuv error `code`, with `posix` as its OS code and `file` as its file
/// name where the constructor has one.
pub fn uv_error(code: i32, posix: i32, file: Option<Ref>) -> O {
    let k = kind(code);
    let details = mk_string(&uv_strerror(code));
    let name = file.map(|f| f.to_owned().into_raw());
    unsafe {
        let e = match k {
            Kind::Interrupted | Kind::NoFileOrDirectory => {
                let e = alloc_ctor(k as u8, 2, 4);
                ctor_set(e, 0, name.unwrap_or_else(|| mk_string("")));
                ctor_set(e, 1, details);
                e
            }
            Kind::AlreadyExists | Kind::InvalidArgument | Kind::PermissionDenied | Kind::ResourceExhausted | Kind::InappropriateType | Kind::NoSuchThing => {
                let e = alloc_ctor(k as u8, 2, 4);
                ctor_set(e, 0, name.map_or(bx(0), some));
                ctor_set(e, 1, details);
                e
            }
            _ => {
                if let Some(n) = name {
                    dec(n);
                }
                let e = alloc_ctor(k as u8, 1, 4);
                ctor_set(e, 0, details);
                e
            }
        };
        let n = if matches!(k, Kind::AlreadyExists | Kind::InvalidArgument | Kind::PermissionDenied | Kind::ResourceExhausted | Kind::InappropriateType | Kind::NoSuchThing | Kind::Interrupted | Kind::NoFileOrDirectory) { 2 } else { 1 };
        *(ctor_scalar(e, n, 0) as *mut u32) = posix as u32;
        e
    }
}

/// `decode_io_error`: the `IO.Error` of `errno` value `e`.
pub fn io_error(e: i32, file: Option<Ref>) -> O {
    uv_error(crt_to_uv(e), e, file)
}

pub(crate) fn some(v: O) -> O {
    unsafe {
        let s = alloc_ctor(1, 1, 0);
        ctor_set(s, 0, v);
        s
    }
}
fn errno() -> i32 {
    std::io::Error::last_os_error().raw_os_error().unwrap_or(0)
}
/// `EST.Out.ok v`.
pub(crate) fn ok(v: O) -> R<Obj> {
    Ok(unsafe { Obj::from_raw(io_ok(v)) })
}
pub(crate) fn unit() -> R<Obj> {
    ok(bx(0))
}
/// `EST.Out.error e`.
pub(crate) fn fail(e: O) -> R<Obj> {
    unsafe {
        let r = alloc_ctor(1, 1, 0);
        ctor_set(r, 0, e);
        Ok(Obj::from_raw(r))
    }
}
/// The error of `errno` now, about file `file`.
fn os_fail(file: Option<Ref>) -> R<Obj> {
    fail(io_error(errno(), file))
}
/// `EST.Out.error` of a user error with message `msg`.
fn user_fail(msg: &str) -> R<Obj> {
    Ok(unsafe { Obj::from_raw(io_error_msg(msg)) })
}
/// `0` as success, otherwise the error of `errno` about `file`.
fn status(r: i32, file: Option<Ref>) -> R<Obj> {
    if r == 0 { unit() } else { os_fail(file) }
}

/// `s` as a C string, or the error `mk_embedded_nul_error` gives when it has a NUL byte.
fn c_str(s: Ref) -> Result<CString, R<Obj>> {
    CString::new(unsafe { str_bytes(s.raw()) }).map_err(|_| fail(embedded_nul_error(s)))
}
/// `mk_embedded_nul_error`: the error of string `s`, which has a NUL byte, as a C string.
pub(crate) fn embedded_nul_error(s: Ref) -> O {
    unsafe {
        let e = alloc_ctor(Kind::InvalidArgument as u8, 2, 4);
        ctor_set(e, 0, some(s.to_owned().into_raw()));
        ctor_set(e, 1, mk_string("string contains NUL bytes"));
        *(ctor_scalar(e, 2, 0) as *mut u32) = libc::EINVAL as u32;
        e
    }
}
macro_rules! c_str {
    ($s:expr) => {
        match c_str($s) {
            Ok(c) => c,
            Err(e) => return e,
        }
    };
}

// Handles.

fn wrap(h: Handle) -> O {
    unsafe fn finalize(data: usize) {
        drop(unsafe { Box::from_raw(data as *mut Handle) });
    }
    unsafe { alloc_external_owned(K_HANDLE, Box::into_raw(Box::new(h)) as usize, finalize) }
}
fn handle<'a>(h: Ref<'a>) -> &'a Handle {
    unsafe { &*(external_data(h.raw()) as *const Handle) }
}
/// The C stream of handle `h`, or the error of a handle that has none (the standard output and error).
fn stream(h: Ref) -> Result<Arc<FileStream>, R<Obj>> {
    match handle(h) {
        Handle::File(fp) => Ok(Arc::clone(fp)),
        Handle::Std(_) => Err(fail(io_error(libc::EBADF, None))),
    }
}
macro_rules! stream {
    ($h:expr) => {
        match stream($h) {
            Ok(fp) => fp,
            Err(e) => return e,
        }
    };
}

crate::prim! {
    pub(crate) fn app_path(rt, _w: Erased) -> Obj {
        let p = rt.io.app_path.clone();
        ok(mk_string(&p))
    }
}
crate::prim! {
    /// `IO.FS.Handle.mk (path : @&) (mode : FS.Mode) (world)`.
    pub(crate) fn handle_mk(rt, path: Ref, mode: u8, _w: Erased) -> Obj {
        let p = c_str!(path);
        let (flags, fmode) = match mode {
            0 => (libc::O_RDONLY, c"r"),
            1 => (libc::O_WRONLY | libc::O_CREAT | libc::O_TRUNC, c"w"),
            2 => (libc::O_WRONLY | libc::O_CREAT | libc::O_TRUNC | libc::O_EXCL, c"w"),
            3 => (libc::O_RDWR, c"r+"),
            _ => (libc::O_WRONLY | libc::O_CREAT | libc::O_APPEND, c"a"),
        };
        if matches!(mode, 0 | 3) {
            observe(rt, |o| { o.read.insert(absolute(path.str())); });
        }
        // Opening a regular file, or creating one, does not wait for another process (a FIFO's open does).
        let regular = std::fs::metadata(path.str()).map_or(true, |m| m.is_file());
        let open = move || {
            let fd = unsafe { libc::open(p.as_ptr(), flags | libc::O_CLOEXEC, 0o666) };
            if fd == -1 {
                return Err(errno());
            }
            let fp = unsafe { libc::fdopen(fd, fmode.as_ptr()) };
            if fp.is_null() {
                let error = errno();
                unsafe { libc::close(fd) };
                return Err(error);
            }
            Ok(FileStream::new(fp, regular))
        };
        let stream = if regular { open() } else { crate::tasks::blocking(rt, open)? };
        match stream {
            Ok(stream) => ok(wrap(Handle::File(Arc::new(stream)))),
            Err(error) => fail(io_error(error, Some(path))),
        }
    }
}
/// Write `b` to handle `h`.
fn write_bytes<H: Host>(rt: &mut Rt<H>, h: Ref, b: &[u8]) -> R<Obj> {
    match handle(h) {
        Handle::Std(fd) => {
            let fd = *fd;
            let r = H::console(rt, fd, b);
            match r {
                Ok(()) => unit(),
                Err(e) => fail(io_error(e.raw_os_error().unwrap_or(libc::EIO), None)),
            }
        }
        Handle::File(fp) => {
            let (fp, b) = (Arc::clone(fp), b.to_vec());
            let (m, n, e) = on_stream(rt, &Arc::clone(&fp), move || {
                let m = unsafe { libc::fwrite(b.as_ptr() as *const libc::c_void, 1, b.len(), fp.as_ptr()) };
                (m, b.len(), errno())
            })?;
            if m == n { unit() } else { fail(io_error(e, None)) }
        }
    }
}
/// Write to the process's own standard output (`fd` 1) or error (2).
pub fn write_process<H: Host>(rt: &mut Rt<H>, fd: i32, b: &[u8]) -> std::io::Result<()> {
    let b = b.to_vec();
    crate::tasks::blocking(rt, move || {
        if fd == 1 { std::io::stdout().write_all(&b) } else { std::io::stderr().write_all(&b) }
    }).map_err(|error| std::io::Error::other(error.0))?
}
crate::prim! {
    /// `IO.FS.Handle.putStr (h : @&) (s : @&)`.
    pub(crate) fn put_str(rt, h: Ref, s: Ref, _w: Erased) -> Obj {
        write_bytes(rt, h, unsafe { str_bytes(s.raw()) })
    }
}
crate::prim! {
    /// `IO.FS.Handle.write (h : @&) (b : @&)`.
    pub(crate) fn write(rt, h: Ref, b: Ref, _w: Erased) -> Obj {
        write_bytes(rt, h, unsafe { byte_array(b.raw()) })
    }
}
crate::prim! {
    pub(crate) fn flush(rt, h: Ref, _w: Erased) -> Obj {
        match handle(h) {
            Handle::Std(fd) => {
                let fd = *fd;
                let r = crate::tasks::blocking(rt, move || {
                    if fd == 1 { std::io::stdout().flush() } else { std::io::stderr().flush() }
                })?;
                match r {
                    Ok(()) => unit(),
                    Err(e) => fail(io_error(e.raw_os_error().unwrap_or(libc::EIO), None)),
                }
            }
            Handle::File(fp) => {
                let fp = Arc::clone(fp);
                let (r, e) = on_stream(rt, &Arc::clone(&fp), move || (unsafe { libc::fflush(fp.as_ptr()) }, errno()))?;
                if r == 0 { unit() } else { fail(io_error(e, None)) }
            }
        }
    }
}
crate::prim! {
    /// `IO.FS.Handle.read (h : @&) (n : USize)`: at most `n` bytes, none at the end.
    pub(crate) fn read(rt, h: Ref, n: usize, _w: Erased) -> Obj {
        let fp = stream!(h);
        if n == 0 {
            return ok(mk_byte_array(&[]));
        }
        // A buffer of `n` bytes that cannot be had is an out-of-memory error, as stock's allocation reports it.
        let mut buf: Vec<u8> = Vec::new();
        if buf.try_reserve_exact(n).is_err() {
            return fail(io_error(libc::ENOMEM, None));
        }
        let (buf, eof, e) = on_stream(rt, &Arc::clone(&fp), move || {
            let fp = fp.as_ptr();
            buf.resize(n, 0);
            let m = unsafe { libc::fread(buf.as_mut_ptr() as *mut libc::c_void, 1, n, fp) };
            buf.truncate(m);
            let eof = m == 0 && unsafe { libc::feof(fp) } != 0;
            if eof {
                unsafe { libc::clearerr(fp) };
            }
            (buf, eof, errno())
        })?;
        if !buf.is_empty() || eof {
            return ok(mk_byte_array(&buf));
        }
        fail(io_error(e, None))
    }
}
crate::prim! {
    /// `IO.FS.Handle.getLine (h : @&)`: the next line with its newline, empty at the end.
    pub(crate) fn get_line(rt, h: Ref, _w: Erased) -> Obj {
        let fp = stream!(h);
        let (bytes, failed) = on_stream(rt, &Arc::clone(&fp), move || {
            let fp = fp.as_ptr();
            let mut line: *mut libc::c_char = std::ptr::null_mut();
            let mut cap = 0usize;
            let n = unsafe { libc::getline(&mut line, &mut cap, fp) };
            let bytes = if n > 0 { unsafe { std::slice::from_raw_parts(line as *const u8, n as usize) }.to_vec() } else { Vec::new() };
            unsafe { libc::free(line as *mut libc::c_void) };
            let failed = (unsafe { libc::ferror(fp) } != 0).then(errno);
            if failed.is_none() && unsafe { libc::feof(fp) } != 0 {
                unsafe { libc::clearerr(fp) };
            }
            (bytes, failed)
        })?;
        if let Some(e) = failed {
            return fail(io_error(e, None));
        }
        ok(mk_string_from_bytes(&bytes))
    }
}
crate::prim! {
    pub(crate) fn is_tty(rt, h: Ref, _w: Erased) -> bool {
        let fd = match handle(h) {
            Handle::Std(fd) => *fd,
            Handle::File(fp) => unsafe { libc::fileno(fp.as_ptr()) },
        };
        Ok(unsafe { libc::isatty(fd) } == 1)
    }
}
crate::prim! {
    /// `IO.FS.Handle.rewind (h : @&)`.
    pub(crate) fn rewind(rt, h: Ref, _w: Erased) -> Obj {
        let fp = stream!(h);
        let (result, error) = on_stream(rt, &Arc::clone(&fp), move || {
            (unsafe { libc::fseek(fp.as_ptr(), 0, libc::SEEK_SET) }, errno())
        })?;
        if result == 0 { unit() } else { fail(io_error(error, None)) }
    }
}
crate::prim! {
    /// `IO.FS.Handle.truncate (h : @&)`: cut the file at the current position.
    pub(crate) fn truncate(rt, h: Ref, _w: Erased) -> Obj {
        let fp = stream!(h);
        let (result, error) = on_stream(rt, &Arc::clone(&fp), move || {
            let fp = fp.as_ptr();
            (unsafe { libc::ftruncate(libc::fileno(fp), libc::ftello(fp)) }, errno())
        })?;
        if result == 0 { unit() } else { fail(io_error(error, None)) }
    }
}
/// `flock` of handle `h`'s file with operation `op`: its result and `errno`.
fn flock<H: Host>(rt: &mut Rt<H>, h: Ref, op: i32) -> Result<(i32, i32), R<Obj>> {
    let fp = stream(h)?;
    let apply = move || {
        let fd = unsafe { libc::fileno(fp.as_ptr()) };
        (unsafe { libc::flock(fd, op) }, errno())
    };
    if op & libc::LOCK_NB != 0 || op == libc::LOCK_UN {
        return Ok(apply());
    }
    crate::tasks::blocking(rt, apply).map_err(Err)
}
crate::prim! {
    /// `IO.FS.Handle.lock (h : @&) (exclusive)`.
    pub(crate) fn handle_lock(rt, h: Ref, exclusive: u8, _w: Erased) -> Obj {
        match flock(rt, h, if exclusive != 0 { libc::LOCK_EX } else { libc::LOCK_SH }) {
            Ok((0, _)) => unit(),
            Ok((_, e)) => fail(io_error(e, None)),
            Err(e) => e,
        }
    }
}
crate::prim! {
    /// `IO.FS.Handle.tryLock (h : @&) (exclusive)`: whether the lock was taken.
    pub(crate) fn handle_try_lock(rt, h: Ref, exclusive: u8, _w: Erased) -> Obj {
        match flock(rt, h, (if exclusive != 0 { libc::LOCK_EX } else { libc::LOCK_SH }) | libc::LOCK_NB) {
            Ok((0, _)) => ok(bx(1)),
            Ok((_, e)) if e == libc::EWOULDBLOCK => ok(bx(0)),
            Ok((_, e)) => fail(io_error(e, None)),
            Err(e) => e,
        }
    }
}
crate::prim! {
    pub(crate) fn handle_unlock(rt, h: Ref, _w: Erased) -> Obj {
        match flock(rt, h, libc::LOCK_UN) {
            Ok((0, _)) => unit(),
            Ok((_, e)) => fail(io_error(e, None)),
            Err(e) => e,
        }
    }
}

/// The current standard stream `fd` (0 input, 1 output, 2 error): at first Lean's `IO.FS.Stream.ofHandle` of the
/// process's own, as the runtime's initial streams are.
fn std_stream<H: Host>(rt: &mut Rt<H>, fd: i32) -> R<Obj> {
    if let Some(s) = &rt.io.streams[fd as usize] {
        return Ok(s.clone());
    }
    let h = wrap(if fd == 0 { file_handle(unsafe { stdin }) } else { Handle::Std(fd) });
    let of_handle = rt.find_str("IO.FS.Stream.ofHandle").ok_or_else(|| crate::interp::Trap("IO.FS.Stream.ofHandle is not loaded".into()))?;
    let s = unsafe { Obj::from_raw(rt.call(of_handle, &[h as u64])? as O) };
    rt.io.streams[fd as usize] = Some(s.clone());
    Ok(s)
}

/// `IO.eprintln s`: the runtime's own messages (panics, `dbgTrace`) go to the current standard error stream, as
/// stock's `io_eprintln` sends them, so that `#eval` and `IO.FS.withIsolatedStreams` capture them.
pub fn eprintln<H: Host>(rt: &mut Rt<H>, s: &str) -> R<()> {
    let err = std_stream(rt, 2)?;
    // `IO.FS.Stream.putStr`, the stream's field 4.
    let put = err.borrow().field(4).to_owned();
    let line = mk_string(&format!("{s}\n"));
    drop(unsafe { Obj::from_raw(rt.apply(put.into_raw(), &[line, bx(0)])?) });
    Ok(())
}

/// Make `s` the standard stream `fd`; the one it replaces.
fn set_std_stream<H: Host>(rt: &mut Rt<H>, fd: i32, s: Obj) -> R<Obj> {
    let previous = std_stream(rt, fd)?;
    rt.io.streams[fd as usize] = Some(s);
    Ok(previous)
}

crate::prim! {
    pub(crate) fn get_stdin(rt, _w: Erased) -> Obj {
        std_stream(rt, 0)
    }
}
crate::prim! {
    pub(crate) fn get_stdout(rt, _w: Erased) -> Obj {
        std_stream(rt, 1)
    }
}
crate::prim! {
    pub(crate) fn get_stderr(rt, _w: Erased) -> Obj {
        std_stream(rt, 2)
    }
}
crate::prim! {
    pub(crate) fn set_stdin(rt, s: Obj, _w: Erased) -> Obj {
        set_std_stream(rt, 0, s)
    }
}
crate::prim! {
    pub(crate) fn set_stdout(rt, s: Obj, _w: Erased) -> Obj {
        set_std_stream(rt, 1, s)
    }
}
crate::prim! {
    pub(crate) fn set_stderr(rt, s: Obj, _w: Erased) -> Obj {
        set_std_stream(rt, 2, s)
    }
}

// Files and directories.

crate::prim! {
    /// `IO.Prim.setAccessRights (path : @&) (mode : UInt32)`.
    pub(crate) fn chmod(rt, path: Ref, mode: u32, _w: Erased) -> Obj {
        let p = c_str!(path);
        status(unsafe { libc::chmod(p.as_ptr(), mode) }, Some(path))
    }
}
crate::prim! {
    /// `IO.FS.realPath (path)`: the canonical path, or "no such file" with no details.
    pub(crate) fn real_path(rt, path: Obj, _w: Erased) -> Obj {
        observe(rt, |o| { o.real.insert(absolute(path.borrow().str())); });
        let p = c_str!(path.borrow());
        let r = unsafe { libc::realpath(p.as_ptr(), std::ptr::null_mut()) };
        if r.is_null() {
            unsafe {
                let e = alloc_ctor(Kind::NoFileOrDirectory as u8, 2, 4);
                ctor_set(e, 0, path.into_raw());
                ctor_set(e, 1, mk_string(""));
                *(ctor_scalar(e, 2, 0) as *mut u32) = libc::ENOENT as u32;
                return fail(e);
            }
        }
        let s = mk_string_from_bytes(unsafe { CStr::from_ptr(r) }.to_bytes());
        unsafe { libc::free(r as *mut libc::c_void) };
        ok(s)
    }
}
crate::prim! {
    /// `System.FilePath.readDir (path : @&)`: `IO.FS.DirEntry` { root, fileName } of every entry but `.` and `..`.
    pub(crate) fn read_dir(rt, path: Ref, _w: Erased) -> Obj {
        observe(rt, |o| { o.listed.insert(absolute(path.str())); });
        let p = c_str!(path);
        let dp = unsafe { libc::opendir(p.as_ptr()) };
        if dp.is_null() {
            return os_fail(Some(path));
        }
        let mut entries = Vec::new();
        loop {
            let e = unsafe { libc::readdir(dp) };
            if e.is_null() {
                break;
            }
            let name = unsafe { CStr::from_ptr((*e).d_name.as_ptr()) }.to_bytes();
            if name == b"." || name == b".." {
                continue;
            }
            unsafe {
                let entry = alloc_ctor(0, 2, 0);
                ctor_set(entry, 0, path.to_owned().into_raw());
                ctor_set(entry, 1, mk_string_from_bytes(name));
                entries.push(entry);
            }
        }
        unsafe { libc::closedir(dp) };
        ok(super::array::mk_array(&entries))
    }
}
/// `IO.FS.SystemTime` { sec : Int, nsec : UInt32 }.
fn system_time(sec: i64, nsec: i64) -> O {
    unsafe {
        let t = alloc_ctor(0, 1, 4);
        ctor_set(t, 0, super::num::mk_int_i64(sec));
        *(ctor_scalar(t, 1, 0) as *mut u32) = nsec as u32;
        t
    }
}
/// `IO.FS.Metadata` { accessed, modified : SystemTime; byteSize, numLinks : UInt64; type : FileType } of `path`,
/// following a final symbolic link or not.
fn metadata_of(path: Ref, follow: bool) -> R<Obj> {
    let p = c_str!(path);
    let mut st: libc::stat = unsafe { std::mem::zeroed() };
    let r = unsafe { if follow { libc::stat(p.as_ptr(), &mut st) } else { libc::lstat(p.as_ptr(), &mut st) } };
    if r != 0 {
        let e = errno();
        return fail(uv_error(-e, e, Some(path)));
    }
    let ty = match st.st_mode & libc::S_IFMT {
        libc::S_IFDIR => 0,
        libc::S_IFREG => 1,
        libc::S_IFLNK => 2,
        _ => 3,
    };
    unsafe {
        let md = alloc_ctor(0, 2, 17);
        ctor_set(md, 0, system_time(st.st_atime, st.st_atime_nsec));
        ctor_set(md, 1, system_time(st.st_mtime, st.st_mtime_nsec));
        *(ctor_scalar(md, 2, 0) as *mut u64) = st.st_size as u64;
        *(ctor_scalar(md, 2, 8) as *mut u64) = st.st_nlink as u64;
        *ctor_scalar(md, 2, 16) = ty;
        ok(md)
    }
}
crate::prim! {
    /// `System.FilePath.metadata (path : @&)`.
    pub(crate) fn metadata(rt, path: Ref, _w: Erased) -> Obj {
        observe(rt, |o| { o.stat.insert(absolute(path.str())); });
        metadata_of(path, true)
    }
}
crate::prim! {
    /// `System.FilePath.symlinkMetadata (path : @&)`.
    pub(crate) fn symlink_metadata(rt, path: Ref, _w: Erased) -> Obj {
        observe(rt, |o| { o.lstat.insert(absolute(path.str())); });
        metadata_of(path, false)
    }
}
crate::prim! {
    pub(crate) fn create_dir(rt, path: Ref, _w: Erased) -> Obj {
        let p = c_str!(path);
        status(unsafe { libc::mkdir(p.as_ptr(), 0o777) }, Some(path))
    }
}
crate::prim! {
    pub(crate) fn remove_dir(rt, path: Ref, _w: Erased) -> Obj {
        let p = c_str!(path);
        status(unsafe { libc::rmdir(p.as_ptr()) }, Some(path))
    }
}
crate::prim! {
    /// `IO.FS.rename (old new : @&)`.
    pub(crate) fn rename(rt, from: Ref, to: Ref, _w: Erased) -> Obj {
        let (f, t) = (c_str!(from), c_str!(to));
        if unsafe { libc::rename(f.as_ptr(), t.as_ptr()) } == 0 {
            return unit();
        }
        let e = errno();
        let both = unsafe { Obj::from_raw(mk_string(&format!("{} and/or {}", from.str(), to.str()))) };
        fail(io_error(e, Some(both.borrow())))
    }
}
crate::prim! {
    /// `IO.FS.hardLink (orig link : @&)`.
    pub(crate) fn hard_link(rt, orig: Ref, link: Ref, _w: Erased) -> Obj {
        let (o, l) = (c_str!(orig), c_str!(link));
        if unsafe { libc::link(o.as_ptr(), l.as_ptr()) } == 0 {
            return unit();
        }
        let e = errno();
        fail(uv_error(-e, e, Some(orig)))
    }
}
crate::prim! {
    pub(crate) fn remove_file(rt, path: Ref, _w: Erased) -> Obj {
        let p = c_str!(path);
        if unsafe { libc::unlink(p.as_ptr()) } == 0 {
            return unit();
        }
        let e = errno();
        fail(uv_error(-e, e, Some(path)))
    }
}
/// `uv_os_tmpdir` joined with libuv's pattern for temporary names: `$TMPDIR/tmp.XXXXXX`, or under `TMP`, `TEMP`,
/// `TEMPDIR` or `/tmp`.
fn temp_template() -> CString {
    let dir = ["TMPDIR", "TMP", "TEMP", "TEMPDIR"].iter().find_map(|v| std::env::var_os(v).filter(|d| !d.is_empty())).unwrap_or_else(|| "/tmp".into());
    let mut dir = std::os::unix::ffi::OsStrExt::as_bytes(dir.as_os_str()).to_vec();
    if dir.len() > 1 && dir.ends_with(b"/") {
        dir.pop();
    }
    if !dir.ends_with(b"/") {
        dir.push(b'/');
    }
    dir.extend_from_slice(b"tmp.XXXXXXXX");
    CString::new(dir).unwrap_or_else(|_| c"/tmp/tmp.XXXXXXXX".to_owned())
}
crate::prim! {
    /// `IO.FS.createTempFile`: a new file, open for reading and writing, and its path.
    pub(crate) fn create_temp_file(rt, _w: Erased) -> Obj {
        let t = temp_template().into_raw();
        let fd = unsafe { libc::mkostemp(t, libc::O_CLOEXEC) };
        let t = unsafe { CString::from_raw(t) };
        if fd < 0 {
            let e = errno();
            return fail(uv_error(-e, e, None));
        }
        let fp = unsafe { libc::fdopen(fd, c"r+".as_ptr()) };
        unsafe {
            let pair = alloc_ctor(0, 2, 0);
            ctor_set(pair, 0, wrap(file_handle(fp)));
            ctor_set(pair, 1, mk_string_from_bytes(t.as_bytes()));
            ok(pair)
        }
    }
}
crate::prim! {
    /// `IO.FS.createTempDir`: a new directory's path.
    pub(crate) fn create_temp_dir(rt, _w: Erased) -> Obj {
        let t = temp_template().into_raw();
        let r = unsafe { libc::mkdtemp(t) };
        let t = unsafe { CString::from_raw(t) };
        if r.is_null() {
            let e = errno();
            return fail(uv_error(-e, e, None));
        }
        ok(mk_string_from_bytes(t.as_bytes()))
    }
}
/// The working directory, if it has one.
fn cwd() -> Option<Vec<u8>> {
    std::env::current_dir().ok().map(|p| std::os::unix::ffi::OsStrExt::as_bytes(p.as_os_str()).to_vec())
}
crate::prim! {
    /// `IO.currentDir`.
    pub(crate) fn current_dir(rt, _w: Erased) -> Obj {
        match cwd() {
            Some(d) => ok(mk_string_from_bytes(&d)),
            None => user_fail("failed to retrieve current working directory"),
        }
    }
}
crate::prim! {
    /// `IO.Process.getCurrentDir`.
    pub(crate) fn process_current_dir(rt, _w: Erased) -> Obj {
        match cwd() {
            Some(d) => ok(mk_string_from_bytes(&d)),
            None => os_fail(None),
        }
    }
}
crate::prim! {
    /// `IO.Process.setCurrentDir (path : @&)`.
    pub(crate) fn set_current_dir(rt, path: Ref, _w: Erased) -> Obj {
        let p = c_str!(path);
        status(unsafe { libc::chdir(p.as_ptr()) }, Some(path))
    }
}
crate::prim! {
    pub(crate) fn get_env(rt, name: Ref, _w: Erased) -> Obj {
        let n = unsafe { str_bytes(name.raw()) };
        if n.contains(&0) {
            return Ok(Obj::scalar(0));
        }
        observe(rt, |o| { o.env.insert(name.str().to_owned()); });
        match std::env::var_os(name.str()) {
            Some(v) => Ok(unsafe { Obj::from_raw(some(mk_string_from_bytes(std::os::unix::ffi::OsStrExt::as_bytes(v.as_os_str())))) }),
            None => Ok(Obj::scalar(0)),
        }
    }
}

// Processes.

crate::prim! {
    pub(crate) fn get_pid(rt, _w: Erased) -> u32 {
        Ok(std::process::id())
    }
}
crate::prim! {
    /// `IO.Process.exit (code)`: the process ends, its output flushed.
    pub(crate) fn exit(rt, _t: Erased, code: u8, _w: Erased) -> Obj {
        let _ = std::io::stdout().flush();
        unsafe { libc::exit(code as i32) }
    }
}
crate::prim! {
    /// `IO.Process.forceExit (code)`: the process ends at once.
    pub(crate) fn force_exit(rt, _t: Erased, code: u8, _w: Erased) -> Obj {
        unsafe { libc::_exit(code as i32) }
    }
}

/// How a child's standard stream is set up: `IO.Process.Stdio`.
#[derive(Clone, Copy, PartialEq)]
enum Stdio {
    Piped = 0,
    Inherit = 1,
    Null = 2,
}
fn stdio(m: u8) -> Stdio {
    match m {
        0 => Stdio::Piped,
        1 => Stdio::Inherit,
        _ => Stdio::Null,
    }
}
fn c_bytes(s: O) -> CString {
    let b = unsafe { str_bytes(s) };
    CString::new(&b[..b.iter().position(|&c| c == 0).unwrap_or(b.len())]).unwrap()
}
/// The environment a child starts with: the process's when `inherit`, then `env`'s entries set (`some v`) or
/// removed (`none`).
fn child_env(inherit: bool, env: O) -> Vec<CString> {
    use std::os::unix::ffi::OsStrExt;
    let mut vars: Vec<(Vec<u8>, Vec<u8>)> = if inherit { std::env::vars_os().map(|(k, v)| (k.as_bytes().to_vec(), v.as_bytes().to_vec())).collect() } else { Vec::new() };
    unsafe {
        for i in 0..array_size(env) {
            let entry = array_get(env, i);
            let key = c_bytes(ctor_get(entry, 0)).into_bytes();
            let value = ctor_get(entry, 1);
            vars.retain(|(k, _)| *k != key);
            if !is_scalar(value) {
                vars.push((key, c_bytes(ctor_get(value, 0)).into_bytes()));
            }
        }
    }
    vars.into_iter().map(|(mut k, v)| {
        k.push(b'=');
        k.extend_from_slice(&v);
        CString::new(k).unwrap()
    }).collect()
}
/// The paths `execvp` tries for `program` under `env`: `program` itself when it names a path, otherwise each
/// directory of the environment's `PATH` (by default `/bin:/usr/bin`) joined with it.
fn exec_candidates(program: &CString, env: &[CString]) -> Vec<CString> {
    let p = program.as_bytes();
    if p.contains(&b'/') {
        return vec![program.clone()];
    }
    let path = env.iter().find_map(|e| e.as_bytes().strip_prefix(b"PATH=")).unwrap_or(b"/bin:/usr/bin");
    path.split(|&c| c == b':').map(|d| {
        let mut c = if d.is_empty() { Vec::new() } else { d.to_vec() };
        if !c.is_empty() {
            c.push(b'/');
        }
        c.extend_from_slice(p);
        CString::new(c).unwrap()
    }).collect()
}
/// A pipe whose ends close on `exec`.
fn pipe() -> Result<[i32; 2], i32> {
    let mut fds = [0i32; 2];
    if unsafe { libc::pipe2(fds.as_mut_ptr(), libc::O_CLOEXEC) } == -1 { Err(errno()) } else { Ok(fds) }
}
/// Write `parts` to the standard error of a forked child, which must not allocate.
unsafe fn child_message(parts: &[&[u8]]) {
    for p in parts {
        unsafe { libc::write(2, p.as_ptr() as *const libc::c_void, p.len()) };
    }
}
crate::prim! {
    /// `IO.Process.spawn (args)`: `SpawnArgs` { stdio config; cmd, args, cwd, env; inheritEnv, setsid }.
    pub(crate) fn spawn(rt, spawn_args: Obj, _w: Erased) -> Obj {
        let sa = spawn_args.borrow().raw();
        unsafe {
            let cfg = ctor_get(sa, 0);
            let modes = [stdio(*ctor_scalar(cfg, 0, 0)), stdio(*ctor_scalar(cfg, 0, 1)), stdio(*ctor_scalar(cfg, 0, 2))];
            if modes[0] == Stdio::Inherit {
                let _ = std::io::stdout().flush();
            }
            let program = c_bytes(ctor_get(sa, 1));
            let args_arr = ctor_get(sa, 2);
            let mut argv: Vec<CString> = vec![program.clone()];
            argv.extend((0..array_size(args_arr)).map(|i| c_bytes(array_get(args_arr, i))));
            let mut argv_p: Vec<*const libc::c_char> = argv.iter().map(|a| a.as_ptr()).collect();
            argv_p.push(std::ptr::null());
            let cwd = ctor_get(sa, 3);
            let cwd = if is_scalar(cwd) { None } else { Some(c_bytes(ctor_get(cwd, 0))) };
            let inherit_env = *ctor_scalar(sa, 5, 0) != 0;
            let setsid = *ctor_scalar(sa, 5, 1) != 0;
            if rt.io.observed.is_some() {
                let string = |o: O| String::from_utf8_lossy(&c_bytes(o).into_bytes()).into_owned();
                let vars = ctor_get(sa, 4);
                let spawn = Spawn {
                    cmd: string(ctor_get(sa, 1)),
                    args: (0..array_size(args_arr)).map(|i| string(array_get(args_arr, i))).collect(),
                    cwd: cwd.as_ref().map_or_else(|| std::env::current_dir().unwrap_or_default(), |c| absolute(&String::from_utf8_lossy(c.as_bytes()))),
                    env: (0..array_size(vars)).map(|i| {
                        let entry = array_get(vars, i);
                        let value = ctor_get(entry, 1);
                        (string(ctor_get(entry, 0)), (!is_scalar(value)).then(|| string(ctor_get(value, 0))))
                    }).collect(),
                    inherit_env,
                };
                observe(rt, |o| o.spawned.push(spawn));
            }
            let env = child_env(inherit_env, ctor_get(sa, 4));
            let mut env_p: Vec<*const libc::c_char> = env.iter().map(|e| e.as_ptr()).collect();
            env_p.push(std::ptr::null());
            let candidates = exec_candidates(&program, &env);
            let mut pipes: [Option<[i32; 2]>; 3] = [None; 3];
            for (i, m) in modes.iter().enumerate() {
                if *m == Stdio::Piped {
                    match pipe() {
                        Ok(p) => pipes[i] = Some(p),
                        Err(e) => {
                            pipes.iter().flatten().for_each(|p| { libc::close(p[0]); libc::close(p[1]); });
                            return fail(io_error(e, None));
                        }
                    }
                }
            }
            let counter = Counter::start();
            let pid = libc::fork();
            if pid == 0 {
                for (fd, m) in modes.iter().enumerate() {
                    let fd = fd as i32;
                    let ours_read = fd == 0;
                    if let Some(p) = pipes[fd as usize] {
                        libc::dup2(if ours_read { p[0] } else { p[1] }, fd);
                    } else if *m == Stdio::Null {
                        let n = libc::open(c"/dev/null".as_ptr(), if ours_read { libc::O_RDONLY } else { libc::O_WRONLY });
                        libc::dup2(n, fd);
                    }
                }
                if let Some(d) = &cwd {
                    if libc::chdir(d.as_ptr()) < 0 {
                        child_message(&[b"could not change directory to ", d.as_bytes(), b"\n"]);
                        libc::_exit(255);
                    }
                }
                if setsid {
                    libc::setsid();
                }
                for c in &candidates {
                    libc::execve(c.as_ptr(), argv_p.as_ptr(), env_p.as_ptr());
                }
                child_message(&[b"could not execute external process '", program.as_bytes(), b"'\n"]);
                libc::_exit(255);
            }
            if pid == -1 {
                let e = errno();
                counter.close();
                pipes.iter().flatten().for_each(|p| { libc::close(p[0]); libc::close(p[1]); });
                return fail(io_error(e, None));
            }
            let mut ours = [bx(0); 3];
            for (fd, p) in pipes.iter().enumerate() {
                if let Some(p) = p {
                    let (theirs, mine, mode) = if fd == 0 { (p[0], p[1], c"w") } else { (p[1], p[0], c"r") };
                    libc::close(theirs);
                    ours[fd] = wrap(file_handle(libc::fdopen(mine, mode.as_ptr())));
                }
            }
            rt.io.children.push((pid as u32, counter));
            let ch = alloc_ctor(0, 3, 5);
            for (i, h) in ours.into_iter().enumerate() {
                ctor_set(ch, i, h);
            }
            *(ctor_scalar(ch, 3, 0) as *mut u32) = pid as u32;
            *ctor_scalar(ch, 3, 4) = setsid as u8;
            ok(ch)
        }
    }
}
fn child_pid(ch: Ref) -> u32 {
    unsafe { *(ctor_scalar(ch.raw(), 3, 0) as *const u32) }
}
/// Count the instructions of child `pid`, which has ended.
fn reaped<H: Host>(rt: &mut Rt<H>, pid: u32) {
    if let Some(i) = rt.io.children.iter().position(|c| c.0 == pid) {
        let (_, counter) = rt.io.children.swap_remove(i);
        rt.io.child_instructions += counter.close();
        rt.io.child_runs += 1;
    }
}
/// The exit code Lean reports for wait status `s`: the status, or 128 plus the signal.
fn exit_code(s: i32) -> u32 {
    if libc::WIFEXITED(s) { libc::WEXITSTATUS(s) as u32 } else { 128 + libc::WTERMSIG(s) as u32 }
}
crate::prim! {
    /// `Child.wait (cfg : @&) (child : @&)`.
    pub(crate) fn child_wait(rt, _cfg: Ref, child: Ref, _w: Erased) -> Obj {
        let pid = child_pid(child);
        let (r, s, e) = crate::tasks::blocking(rt, move || {
            let mut s = 0;
            let r = unsafe { libc::waitpid(pid as i32, &mut s, 0) };
            (r, s, errno())
        })?;
        if r == -1 {
            return fail(io_error(e, None));
        }
        reaped(rt, pid);
        ok(bx(exit_code(s) as usize))
    }
}
crate::prim! {
    /// `Child.tryWait (cfg : @&) (child : @&)`: `Option UInt32`.
    pub(crate) fn child_try_wait(rt, _cfg: Ref, child: Ref, _w: Erased) -> Obj {
        let pid = child_pid(child);
        let mut s = 0;
        match unsafe { libc::waitpid(pid as i32, &mut s, libc::WNOHANG) } {
            -1 => os_fail(None),
            0 => ok(bx(0)),
            _ => {
                reaped(rt, pid);
                ok(some(bx(exit_code(s) as usize)))
            }
        }
    }
}
crate::prim! {
    /// `Child.kill (cfg : @&) (child : @&)`: `SIGKILL` to the child, or to its session when it leads one.
    pub(crate) fn child_kill(rt, _cfg: Ref, child: Ref, _w: Erased) -> Obj {
        let pid = child_pid(child) as i32;
        let setsid = unsafe { *ctor_scalar(child.raw(), 3, 4) } != 0;
        let r = unsafe { if setsid { libc::killpg(pid, libc::SIGKILL) } else { libc::kill(pid, libc::SIGKILL) } };
        if r == -1 { os_fail(None) } else { unit() }
    }
}
crate::prim! {
    /// `Child.pid (cfg : @&) (child)`.
    pub(crate) fn child_pid_prim(rt, _cfg: Ref, child: Obj) -> u32 {
        Ok(child_pid(child.borrow()))
    }
}
crate::prim! {
    /// `Child.takeStdin (cfg : @&) (child)`: the child's standard input and the child without it.
    pub(crate) fn take_stdin(rt, _cfg: Ref, child: Obj, _w: Erased) -> Obj {
        let c = child.borrow();
        unsafe {
            let rest = alloc_ctor(0, 3, 5);
            ctor_set(rest, 0, bx(0));
            ctor_set(rest, 1, c.field(1).to_owned().into_raw());
            ctor_set(rest, 2, c.field(2).to_owned().into_raw());
            *(ctor_scalar(rest, 3, 0) as *mut u32) = child_pid(c);
            *ctor_scalar(rest, 3, 4) = *ctor_scalar(c.raw(), 3, 4);
            let pair = alloc_ctor(0, 2, 0);
            ctor_set(pair, 0, c.field(0).to_owned().into_raw());
            ctor_set(pair, 1, rest);
            ok(pair)
        }
    }
}

// Time and profiling.

crate::prim! {
    /// `Std.Time.Timestamp.now`: { second, nano : Int } since the epoch.
    pub(crate) fn current_time(rt, _w: Erased) -> Obj {
        let d = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap_or_default();
        unsafe {
            let t = alloc_ctor(0, 2, 0);
            ctor_set(t, 0, super::num::mk_int_i64(d.as_secs() as i64));
            ctor_set(t, 1, super::num::mk_int_i64(d.subsec_nanos() as i64));
            ok(t)
        }
    }
}
crate::prim! {
    /// `Std.Time.Database.Windows.getNextTransition`: Windows only.
    pub(crate) fn windows_next_transition(rt, _tz: Ref, _t: u64, _default: u8, _w: Erased) -> Obj {
        invalid_argument("failed to get timezone, its windows only.")
    }
}
crate::prim! {
    /// `Std.Time.Database.Windows.getLocalTimeZoneIdentifierAt`: Windows only.
    pub(crate) fn windows_local_timezone(rt, _t: u64, _w: Erased) -> Obj {
        invalid_argument("timezone retrieval is Windows-only")
    }
}
/// `IO.Error.invalidArgument none EINVAL details`.
pub(crate) fn invalid_argument(details: &str) -> R<Obj> {
    unsafe {
        let e = alloc_ctor(Kind::InvalidArgument as u8, 2, 4);
        ctor_set(e, 0, bx(0));
        ctor_set(e, 1, mk_string(details));
        *(ctor_scalar(e, 2, 0) as *mut u32) = libc::EINVAL as u32;
        fail(e)
    }
}
/// `x` with three significant digits, as C++ streams print it with `setprecision(3)` (`%.3g`).
fn three_digits(x: f64) -> String {
    let sci = format!("{:.2e}", x);
    let (m, exp) = sci.split_once('e').unwrap();
    let exp: i32 = exp.parse().unwrap();
    let trim = |s: &str| if s.contains('.') { s.trim_end_matches('0').trim_end_matches('.').to_string() } else { s.to_string() };
    if !(-4..3).contains(&exp) {
        return format!("{}e{}{:02}", trim(m), if exp < 0 { '-' } else { '+' }, exp.abs());
    }
    trim(&format!("{:.*}", (2 - exp) as usize, x))
}
crate::prim! {
    /// `timeit (msg : @&) (f : IO α)`: `f`, its time printed after `msg` on the standard error stream.
    pub(crate) fn timeit(rt, _t: Erased, msg: Ref, f: Obj, _w: Erased) -> Obj {
        let start = std::time::Instant::now();
        let r = rt.apply(f.into_raw(), &[bx(0)])?;
        let d = start.elapsed().as_secs_f64();
        let line = if d < 1.0 { format!("{} {}ms", msg.str(), three_digits(d * 1000.0)) } else { format!("{} {}s", msg.str(), three_digits(d)) };
        eprintln(rt, &line)?;
        Ok(unsafe { Obj::from_raw(r) })
    }
}
crate::prim! {
    /// `allocprof (msg : @&) (f : IO α)`: `f`, then `msg` and, as from a runtime built without allocation statistics,
    /// that there are none.
    pub(crate) fn allocprof(rt, _t: Erased, msg: Ref, f: Obj, _w: Erased) -> Obj {
        let r = rt.apply(f.into_raw(), &[bx(0)])?;
        eprintln(rt, &format!("{}\nAllocation profiling data is not available, compile lean using `-D RUNTIME_STATS=ON`\n", msg.str()))?;
        Ok(unsafe { Obj::from_raw(r) })
    }
}
