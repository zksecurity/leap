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
use super::string::{mk_byte_array, mk_string_from_bytes};
use super::sys::{io_error_msg, io_ok};
use crate::interp::{Host, R, Rt};
use crate::obj::*;
use crate::containers::{External, ExternalKind};
use crate::typed::Erased;
use crate::view::Opt;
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

// SAFETY (each block of this impl): `fp` is an open stream this value owns (or the process's standard input, never
// closed), and the buffers passed are as large as the lengths given with them.
impl FileStream {
    /// The file at `path`, opened with `open(2)` flags `flags` (close-on-exec), as a stream of mode `mode`; else
    /// `errno`.
    fn open(path: &CStr, flags: i32, mode: &CStr, regular: bool) -> Result<FileStream, i32> {
        unsafe {
            let fd = libc::open(path.as_ptr(), flags | libc::O_CLOEXEC, 0o666);
            if fd == -1 {
                return Err(errno());
            }
            let fp = libc::fdopen(fd, mode.as_ptr());
            if fp.is_null() {
                let error = errno();
                libc::close(fd);
                return Err(error);
            }
            Ok(FileStream { fp, regular })
        }
    }
    /// The stream of descriptor `fd`, which it takes, in mode `mode`; not a regular file's.
    fn of_fd(fd: i32, mode: &CStr) -> FileStream {
        FileStream { fp: unsafe { libc::fdopen(fd, mode.as_ptr()) }, regular: false }
    }
    /// The process's standard input.
    fn stdin() -> FileStream {
        FileStream { fp: unsafe { stdin }, regular: false }
    }
    /// Write `b`: whether all of it was written, and `errno`.
    fn write(&self, b: &[u8]) -> (bool, i32) {
        let m = unsafe { libc::fwrite(b.as_ptr() as *const libc::c_void, 1, b.len(), self.fp) };
        (m == b.len(), errno())
    }
    /// `fflush`: its result and `errno`.
    fn flush(&self) -> (i32, i32) {
        (unsafe { libc::fflush(self.fp) }, errno())
    }
    /// Read at most `n` bytes into `buf`: whether the stream is at its end (which is cleared), and `errno`.
    fn read(&self, buf: &mut Vec<u8>, n: usize) -> (bool, i32) {
        buf.resize(n, 0);
        unsafe {
            let m = libc::fread(buf.as_mut_ptr() as *mut libc::c_void, 1, n, self.fp);
            buf.truncate(m);
            let eof = m == 0 && libc::feof(self.fp) != 0;
            if eof {
                libc::clearerr(self.fp);
            }
            (eof, errno())
        }
    }
    /// The next line with its newline, empty at the end (which is cleared), or `errno` of a failed read.
    fn get_line(&self) -> (Vec<u8>, Option<i32>) {
        unsafe {
            let mut line: *mut libc::c_char = std::ptr::null_mut();
            let mut cap = 0usize;
            let n = libc::getline(&mut line, &mut cap, self.fp);
            let bytes = if n > 0 { std::slice::from_raw_parts(line as *const u8, n as usize).to_vec() } else { Vec::new() };
            libc::free(line as *mut libc::c_void);
            let failed = (libc::ferror(self.fp) != 0).then(errno);
            if failed.is_none() && libc::feof(self.fp) != 0 {
                libc::clearerr(self.fp);
            }
            (bytes, failed)
        }
    }
    /// The stream's file descriptor.
    fn fileno(&self) -> i32 {
        unsafe { libc::fileno(self.fp) }
    }
    /// Seek to the start: the result and `errno`.
    fn rewind(&self) -> (i32, i32) {
        (unsafe { libc::fseek(self.fp, 0, libc::SEEK_SET) }, errno())
    }
    /// Cut the file at the current position: the result and `errno`.
    fn truncate(&self) -> (i32, i32) {
        (unsafe { libc::ftruncate(libc::fileno(self.fp), libc::ftello(self.fp)) }, errno())
    }
    /// `flock` of the file with operation `op`: the result and `errno`.
    fn flock(&self, op: i32) -> (i32, i32) {
        (unsafe { libc::flock(libc::fileno(self.fp), op) }, errno())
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
        // SAFETY: the stream this value owns, closed once; the standard input stays open.
        unsafe {
            if !self.fp.is_null() && self.fp != stdin {
                libc::fclose(self.fp);
            }
        }
    }
}

fn file_handle(stream: FileStream) -> Handle {
    Handle::File(Arc::new(stream))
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
    super::uv::ffi::strerror(code)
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
pub fn uv_error(code: i32, posix: i32, file: Option<Ref>) -> Obj {
    let k = kind(code);
    let details = Obj::string(&uv_strerror(code));
    let name = file.map(Ref::to_owned);
    let mut e = match k {
        Kind::Interrupted | Kind::NoFileOrDirectory => Obj::ctor(k as u8, [name.unwrap_or_else(|| Obj::string("")), details], 4),
        Kind::AlreadyExists | Kind::InvalidArgument | Kind::PermissionDenied | Kind::ResourceExhausted | Kind::InappropriateType | Kind::NoSuchThing => {
            let name = name.map_or_else(|| Obj::<Opt<Any>>::none(), Obj::some);
            Obj::ctor(k as u8, [name.erase(), details], 4)
        }
        _ => Obj::ctor(k as u8, [details], 4),
    };
    let n = if matches!(k, Kind::AlreadyExists | Kind::InvalidArgument | Kind::PermissionDenied | Kind::ResourceExhausted | Kind::InappropriateType | Kind::NoSuchThing | Kind::Interrupted | Kind::NoFileOrDirectory) { 2 } else { 1 };
    e.set_scalar_field(n, 0, posix as u32);
    e
}

/// `decode_io_error`: the `IO.Error` of `errno` value `e`.
pub fn io_error(e: i32, file: Option<Ref>) -> O {
    uv_error(crt_to_uv(e), e, file).into_raw()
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

/// `s` as a C string, or the error `mk_embedded_nul_error` gives when it has a NUL byte.
fn c_str(s: Ref) -> Result<CString, R<Obj>> {
    CString::new(s.str()).map_err(|_| fail(embedded_nul_error(s)))
}
/// `mk_embedded_nul_error`: the error of string `s`, which has a NUL byte, as a C string.
pub(crate) fn embedded_nul_error(s: Ref) -> O {
    let mut e = Obj::ctor(Kind::InvalidArgument as u8, [Obj::<Opt<Any>>::some(s.to_owned()).erase(), Obj::string("string contains NUL bytes")], 4);
    e.set_scalar_field(2, 0, libc::EINVAL as u32);
    e.into_raw()
}
macro_rules! c_str {
    ($s:expr) => {
        match c_str($s) {
            Ok(c) => c,
            Err(e) => return e,
        }
    };
}

/// `s` as a file-system path, or the error `mk_embedded_nul_error` gives when it has a NUL byte.
fn fs_path(s: Ref<'_>) -> Result<&std::path::Path, R<Obj>> {
    let text = s.str();
    if text.as_bytes().contains(&0) { Err(fail(embedded_nul_error(s))) } else { Ok(std::path::Path::new(text)) }
}
macro_rules! fs_path {
    ($s:expr) => {
        match fs_path($s) {
            Ok(p) => p,
            Err(e) => return e,
        }
    };
}
/// The `errno` value of `e`.
fn os_code(e: &std::io::Error) -> i32 {
    e.raw_os_error().unwrap_or(libc::EIO)
}
/// Success, or the error of `r`'s `errno` (as `decode_io_error` gives it) about `file`.
fn io_status(r: std::io::Result<()>, file: Option<Ref>) -> R<Obj> {
    match r {
        Ok(()) => unit(),
        Err(e) => fail(io_error(os_code(&e), file)),
    }
}
/// Success, or the error of `r`'s `errno` (as `decode_uv_error` gives it) about `file`.
fn uv_status(r: std::io::Result<()>, file: Option<Ref>) -> R<Obj> {
    match r {
        Ok(()) => unit(),
        Err(e) => {
            let e = os_code(&e);
            fail(uv_error(-e, e, file).into_raw())
        }
    }
}

// Handles.

impl ExternalKind for Handle {
    const KIND: usize = K_HANDLE;
}
/// An `IO.FS.Handle`.
type HandleObj = External<Handle>;

fn wrap(h: Handle) -> Obj<HandleObj> {
    Obj::<HandleObj>::new(h)
}
fn handle<'a>(h: Ref<'a, HandleObj>) -> &'a Handle {
    h.get()
}
/// The C stream of handle `h`, or the error of a handle that has none (the standard output and error).
fn stream(h: Ref<HandleObj>) -> Result<Arc<FileStream>, R<Obj>> {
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
        let open = move || FileStream::open(&p, flags, fmode, regular);
        let stream = if regular { open() } else { crate::tasks::blocking(rt, open)? };
        match stream {
            Ok(stream) => ok(wrap(Handle::File(Arc::new(stream))).into_raw()),
            Err(error) => fail(io_error(error, Some(path))),
        }
    }
}
/// Write `b` to handle `h`.
fn write_bytes<H: Host>(rt: &mut Rt<H>, h: Ref<HandleObj>, b: &[u8]) -> R<Obj> {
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
            let (all, e) = on_stream(rt, &Arc::clone(&fp), move || fp.write(&b))?;
            if all { unit() } else { fail(io_error(e, None)) }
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
    pub(crate) fn put_str(rt, h: Ref<HandleObj>, s: Ref<crate::view::Str>, _w: Erased) -> Obj {
        write_bytes(rt, h, s.bytes())
    }
}
crate::prim! {
    /// `IO.FS.Handle.write (h : @&) (b : @&)`.
    pub(crate) fn write(rt, h: Ref<HandleObj>, b: Ref<crate::containers::ByteArray>, _w: Erased) -> Obj {
        write_bytes(rt, h, b.as_slice())
    }
}
crate::prim! {
    pub(crate) fn flush(rt, h: Ref<HandleObj>, _w: Erased) -> Obj {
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
                let (r, e) = on_stream(rt, &Arc::clone(&fp), move || fp.flush())?;
                if r == 0 { unit() } else { fail(io_error(e, None)) }
            }
        }
    }
}
crate::prim! {
    /// `IO.FS.Handle.read (h : @&) (n : USize)`: at most `n` bytes, none at the end.
    pub(crate) fn read(rt, h: Ref<HandleObj>, n: usize, _w: Erased) -> Obj {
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
            let (eof, e) = fp.read(&mut buf, n);
            (buf, eof, e)
        })?;
        if !buf.is_empty() || eof {
            return ok(mk_byte_array(&buf));
        }
        fail(io_error(e, None))
    }
}
crate::prim! {
    /// `IO.FS.Handle.getLine (h : @&)`: the next line with its newline, empty at the end.
    pub(crate) fn get_line(rt, h: Ref<HandleObj>, _w: Erased) -> Obj {
        let fp = stream!(h);
        let (bytes, failed) = on_stream(rt, &Arc::clone(&fp), move || fp.get_line())?;
        if let Some(e) = failed {
            return fail(io_error(e, None));
        }
        ok(mk_string_from_bytes(&bytes))
    }
}
crate::prim! {
    pub(crate) fn is_tty(rt, h: Ref<HandleObj>, _w: Erased) -> bool {
        let fd = match handle(h) {
            Handle::Std(fd) => *fd,
            Handle::File(fp) => fp.fileno(),
        };
        Ok(unsafe { libc::isatty(fd) } == 1)
    }
}
crate::prim! {
    /// `IO.FS.Handle.rewind (h : @&)`.
    pub(crate) fn rewind(rt, h: Ref<HandleObj>, _w: Erased) -> Obj {
        let fp = stream!(h);
        let (result, error) = on_stream(rt, &Arc::clone(&fp), move || fp.rewind())?;
        if result == 0 { unit() } else { fail(io_error(error, None)) }
    }
}
crate::prim! {
    /// `IO.FS.Handle.truncate (h : @&)`: cut the file at the current position.
    pub(crate) fn truncate(rt, h: Ref<HandleObj>, _w: Erased) -> Obj {
        let fp = stream!(h);
        let (result, error) = on_stream(rt, &Arc::clone(&fp), move || fp.truncate())?;
        if result == 0 { unit() } else { fail(io_error(error, None)) }
    }
}
/// `flock` of handle `h`'s file with operation `op`: its result and `errno`.
fn flock<H: Host>(rt: &mut Rt<H>, h: Ref<HandleObj>, op: i32) -> Result<(i32, i32), R<Obj>> {
    let fp = stream(h)?;
    let apply = move || fp.flock(op);
    if op & libc::LOCK_NB != 0 || op == libc::LOCK_UN {
        return Ok(apply());
    }
    crate::tasks::blocking(rt, apply).map_err(Err)
}
crate::prim! {
    /// `IO.FS.Handle.lock (h : @&) (exclusive)`.
    pub(crate) fn handle_lock(rt, h: Ref<HandleObj>, exclusive: u8, _w: Erased) -> Obj {
        match flock(rt, h, if exclusive != 0 { libc::LOCK_EX } else { libc::LOCK_SH }) {
            Ok((0, _)) => unit(),
            Ok((_, e)) => fail(io_error(e, None)),
            Err(e) => e,
        }
    }
}
crate::prim! {
    /// `IO.FS.Handle.tryLock (h : @&) (exclusive)`: whether the lock was taken.
    pub(crate) fn handle_try_lock(rt, h: Ref<HandleObj>, exclusive: u8, _w: Erased) -> Obj {
        match flock(rt, h, (if exclusive != 0 { libc::LOCK_EX } else { libc::LOCK_SH }) | libc::LOCK_NB) {
            Ok((0, _)) => ok(bx(1)),
            Ok((_, e)) if e == libc::EWOULDBLOCK => ok(bx(0)),
            Ok((_, e)) => fail(io_error(e, None)),
            Err(e) => e,
        }
    }
}
crate::prim! {
    pub(crate) fn handle_unlock(rt, h: Ref<HandleObj>, _w: Erased) -> Obj {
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
    let h = wrap(if fd == 0 { file_handle(FileStream::stdin()) } else { Handle::Std(fd) }).into_raw();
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
    let _: Obj = rt.apply_obj(put, [Obj::string(&format!("{s}\n")), Obj::scalar(0)])?;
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
        use std::os::unix::fs::PermissionsExt;
        io_status(std::fs::set_permissions(fs_path!(path), std::fs::Permissions::from_mode(mode)), Some(path))
    }
}
crate::prim! {
    /// `IO.FS.realPath (path)`: the canonical path, or "no such file" with no details.
    pub(crate) fn real_path(rt, path: Obj, _w: Erased) -> Obj {
        observe(rt, |o| { o.real.insert(absolute(path.borrow().str())); });
        let r = std::fs::canonicalize(fs_path!(path.borrow()));
        let Ok(r) = r else {
            let mut e = Obj::ctor(Kind::NoFileOrDirectory as u8, [path, Obj::string("")], 4);
            e.set_scalar_field(2, 0, libc::ENOENT as u32);
            return fail(e.into_raw());
        };
        ok(mk_string_from_bytes(std::os::unix::ffi::OsStrExt::as_bytes(r.as_os_str())))
    }
}
crate::prim! {
    /// `System.FilePath.readDir (path : @&)`: `IO.FS.DirEntry` { root, fileName } of every entry but `.` and `..`.
    pub(crate) fn read_dir(rt, path: Ref, _w: Erased) -> Obj {
        observe(rt, |o| { o.listed.insert(absolute(path.str())); });
        let dir = match std::fs::read_dir(fs_path!(path)) {
            Ok(dir) => dir,
            Err(e) => return fail(io_error(os_code(&e), Some(path))),
        };
        // The entries `readdir` gives until its first failure, `.` and `..` left out.
        let entries = dir.map_while(Result::ok).map(|e| {
            let name = super::string::string_from_bytes(std::os::unix::ffi::OsStrExt::as_bytes(e.file_name().as_os_str()));
            Obj::ctor(0, [path.to_owned(), name.erase()], 0)
        }).collect::<Vec<_>>();
        ok(Obj::<crate::view::Array<Any>>::array_of(entries.into_iter()).into_raw())
    }
}
/// `IO.FS.SystemTime` { sec : Int, nsec : UInt32 }.
fn system_time(sec: i64, nsec: i64) -> Obj {
    let mut t = Obj::ctor(0, [Obj::<crate::containers::Int>::of_i64(sec).erase()], 4);
    t.set_scalar_field(1, 0, nsec as u32);
    t
}
/// `IO.FS.Metadata` { accessed, modified : SystemTime; byteSize, numLinks : UInt64; type : FileType } of `path`,
/// following a final symbolic link or not.
fn metadata_of(path: Ref, follow: bool) -> R<Obj> {
    use std::os::unix::fs::MetadataExt;
    let p = fs_path!(path);
    let st = match if follow { std::fs::metadata(p) } else { std::fs::symlink_metadata(p) } {
        Ok(st) => st,
        Err(e) => {
            let e = os_code(&e);
            return fail(uv_error(-e, e, Some(path)).into_raw());
        }
    };
    let t = st.file_type();
    let ty: u8 = if t.is_dir() { 0 } else if t.is_file() { 1 } else if t.is_symlink() { 2 } else { 3 };
    let times = [system_time(st.atime(), st.atime_nsec()), system_time(st.mtime(), st.mtime_nsec())];
    let mut md = Obj::ctor(0, times, 17);
    md.set_scalar_field(2, 0, st.size());
    md.set_scalar_field(2, 8, st.nlink());
    md.set_scalar_field(2, 16, ty);
    ok(md.into_raw())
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
        io_status(std::fs::create_dir(fs_path!(path)), Some(path))
    }
}
crate::prim! {
    pub(crate) fn remove_dir(rt, path: Ref, _w: Erased) -> Obj {
        io_status(std::fs::remove_dir(fs_path!(path)), Some(path))
    }
}
crate::prim! {
    /// `IO.FS.rename (old new : @&)`.
    pub(crate) fn rename(rt, from: Ref, to: Ref, _w: Erased) -> Obj {
        let Err(e) = std::fs::rename(fs_path!(from), fs_path!(to)) else { return unit() };
        let both = Obj::string(&format!("{} and/or {}", from.str(), to.str()));
        fail(io_error(os_code(&e), Some(both.borrow())))
    }
}
crate::prim! {
    /// `IO.FS.hardLink (orig link : @&)`.
    pub(crate) fn hard_link(rt, orig: Ref, link: Ref, _w: Erased) -> Obj {
        uv_status(std::fs::hard_link(fs_path!(orig), fs_path!(link)), Some(orig))
    }
}
crate::prim! {
    pub(crate) fn remove_file(rt, path: Ref, _w: Erased) -> Obj {
        uv_status(std::fs::remove_file(fs_path!(path)), Some(path))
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
            return fail(uv_error(-e, e, None).into_raw());
        }
        let stream = FileStream::of_fd(fd, c"r+");
        ok(Obj::ctor(0, [wrap(file_handle(stream)).erase(), crate::prims::string::string_from_bytes(t.as_bytes()).erase()], 0).into_raw())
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
            return fail(uv_error(-e, e, None).into_raw());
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
        io_status(std::env::set_current_dir(fs_path!(path)), Some(path))
    }
}
crate::prim! {
    pub(crate) fn get_env(rt, name: Ref, _w: Erased) -> Obj {
        if name.str().as_bytes().contains(&0) {
            return Ok(Obj::scalar(0));
        }
        observe(rt, |o| { o.env.insert(name.str().to_owned()); });
        match std::env::var_os(name.str()) {
            Some(v) => Ok(Obj::<crate::view::Opt<Any>>::some(super::string::string_from_bytes(std::os::unix::ffi::OsStrExt::as_bytes(v.as_os_str())).erase()).erase()),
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
        std::process::exit(code as i32)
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
/// String `s` as a C string, up to its first NUL byte.
fn c_text(s: Ref) -> CString {
    let b = s.str().as_bytes();
    CString::new(&b[..b.iter().position(|&c| c == 0).unwrap_or(b.len())]).unwrap()
}
/// The environment a child starts with: the process's when `inherit`, then `env`'s entries set (`some v`) or
/// removed (`none`).
fn child_env(inherit: bool, env: Ref) -> Vec<CString> {
    use std::os::unix::ffi::OsStrExt;
    let mut vars: Vec<(Vec<u8>, Vec<u8>)> = if inherit { std::env::vars_os().map(|(k, v)| (k.as_bytes().to_vec(), v.as_bytes().to_vec())).collect() } else { Vec::new() };
    for i in 0..env.array_size() {
        let entry = env.array_get(i);
        let key = c_text(entry.field(0)).into_bytes();
        let value = entry.field(1);
        vars.retain(|(k, _)| *k != key);
        if !value.is_scalar() {
            vars.push((key, c_text(value.field(0)).into_bytes()));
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
        let sa = spawn_args.borrow();
        let cfg = sa.field(0);
        let modes = [0, 1, 2].map(|k| stdio(cfg.scalar_field::<u8>(0, k)));
        if modes[0] == Stdio::Inherit {
            let _ = std::io::stdout().flush();
        }
        let program = c_text(sa.field(1));
        let args_arr = sa.field(2);
        let mut argv: Vec<CString> = vec![program.clone()];
        argv.extend((0..args_arr.array_size()).map(|i| c_text(args_arr.array_get(i))));
        let mut argv_p: Vec<*const libc::c_char> = argv.iter().map(|a| a.as_ptr()).collect();
        argv_p.push(std::ptr::null());
        let cwd = sa.field(3);
        let cwd = if cwd.is_scalar() { None } else { Some(c_text(cwd.field(0))) };
        let inherit_env = sa.scalar_field::<u8>(5, 0) != 0;
        let setsid = sa.scalar_field::<u8>(5, 1) != 0;
        if rt.io.observed.is_some() {
            let string = |o: Ref| String::from_utf8_lossy(c_text(o).as_bytes()).into_owned();
            let vars = sa.field(4);
            let spawn = Spawn {
                cmd: string(sa.field(1)),
                args: (0..args_arr.array_size()).map(|i| string(args_arr.array_get(i))).collect(),
                cwd: cwd.as_ref().map_or_else(|| std::env::current_dir().unwrap_or_default(), |c| absolute(&String::from_utf8_lossy(c.as_bytes()))),
                env: (0..vars.array_size()).map(|i| {
                    let entry = vars.array_get(i);
                    let value = entry.field(1);
                    (string(entry.field(0)), (!value.is_scalar()).then(|| string(value.field(0))))
                }).collect(),
                inherit_env,
            };
            observe(rt, |o| o.spawned.push(spawn));
        }
        let env = child_env(inherit_env, sa.field(4));
        let mut env_p: Vec<*const libc::c_char> = env.iter().map(|e| e.as_ptr()).collect();
        env_p.push(std::ptr::null());
        let candidates = exec_candidates(&program, &env);
        let mut pipes: [Option<[i32; 2]>; 3] = [None; 3];
        // SAFETY: file descriptors this function made, and a fork whose child calls only async-signal-safe functions
        // on C strings made before it.
        let (pid, counter, ours) = unsafe {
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
            let mut ours = [Obj::scalar(0), Obj::scalar(0), Obj::scalar(0)];
            for (fd, p) in pipes.iter().enumerate() {
                if let Some(p) = p {
                    let (theirs, mine, mode) = if fd == 0 { (p[0], p[1], c"w") } else { (p[1], p[0], c"r") };
                    libc::close(theirs);
                    ours[fd] = wrap(file_handle(FileStream::of_fd(mine, mode))).erase();
                }
            }
            (pid, counter, ours)
        };
        rt.io.children.push((pid as u32, counter));
        let mut ch = Obj::ctor(0, ours, 5);
        ch.set_scalar_field(3, 0, pid as u32);
        ch.set_scalar_field(3, 4, setsid as u8);
        ok(ch.into_raw())
    }
}
fn child_pid(ch: Ref) -> u32 {
    ch.scalar_field::<u32>(3, 0)
}
/// Whether child `ch` leads a session of its own.
fn child_setsid(ch: Ref) -> u8 {
    ch.scalar_field::<u8>(3, 4)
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
        let setsid = child_setsid(child) != 0;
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
        let mut rest = Obj::ctor(0, [Obj::scalar(0), c.field(1).to_owned(), c.field(2).to_owned()], 5);
        rest.set_scalar_field(3, 0, child_pid(c));
        rest.set_scalar_field(3, 4, child_setsid(c));
        ok(Obj::ctor(0, [c.field(0).to_owned(), rest], 0).into_raw())
    }
}

// Time and profiling.

crate::prim! {
    /// `Std.Time.Timestamp.now`: { second, nano : Int } since the epoch.
    pub(crate) fn current_time(rt, _w: Erased) -> Obj {
        let d = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap_or_default();
        let int = |x: i64| Obj::<crate::containers::Int>::of_i64(x).erase();
        ok(Obj::ctor(0, [int(d.as_secs() as i64), int(d.subsec_nanos() as i64)], 0).into_raw())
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
    let mut e = Obj::ctor(Kind::InvalidArgument as u8, [Obj::scalar(0), Obj::string(details)], 4);
    e.set_scalar_field(2, 0, libc::EINVAL as u32);
    fail(e.into_raw())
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
        let r: Obj = rt.apply_obj(f, [Obj::scalar(0)])?;
        let d = start.elapsed().as_secs_f64();
        let line = if d < 1.0 { format!("{} {}ms", msg.str(), three_digits(d * 1000.0)) } else { format!("{} {}s", msg.str(), three_digits(d)) };
        eprintln(rt, &line)?;
        Ok(r)
    }
}
crate::prim! {
    /// `allocprof (msg : @&) (f : IO α)`: `f`, then `msg` and, as from a runtime built without allocation statistics,
    /// that there are none.
    pub(crate) fn allocprof(rt, _t: Erased, msg: Ref, f: Obj, _w: Erased) -> Obj {
        let r: Obj = rt.apply_obj(f, [Obj::scalar(0)])?;
        eprintln(rt, &format!("{}\nAllocation profiling data is not available, compile lean using `-D RUNTIME_STATS=ON`\n", msg.str()))?;
        Ok(r)
    }
}
