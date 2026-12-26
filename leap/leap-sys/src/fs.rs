//! Temporary files and directories as libuv makes them (`mkostemp`, `mkdtemp`), and directory watches (`inotify` on
//! Linux, `kqueue` on macOS).
use crate::stdio::errno;
use std::ffi::CString;
use std::fs::File;
use std::io;
use std::os::fd::{AsRawFd, FromRawFd, RawFd};
use std::os::unix::ffi::OsStrExt;
use std::path::Path;

fn mktemp(template: CString, dir: bool) -> Result<(i32, CString), i32> {
    let mut buf = template.into_bytes_with_nul();
    // SAFETY: `mkostemp`/`mkstemp`/`mkdtemp` rewrite the template's trailing `X`s in place, preserving length and NUL
    // termination. On macOS, `mkstemp` lacks `O_CLOEXEC`, so `fcntl(F_SETFD, FD_CLOEXEC)` sets it immediately.
    let fd = unsafe {
        if dir {
            if libc::mkdtemp(buf.as_mut_ptr().cast()).is_null() {
                return Err(errno());
            }
            -1
        } else {
            #[cfg(target_os = "linux")]
            let fd = libc::mkostemp(buf.as_mut_ptr().cast(), libc::O_CLOEXEC);
            #[cfg(not(target_os = "linux"))]
            let fd = {
                let fd = libc::mkstemp(buf.as_mut_ptr().cast());
                if fd >= 0 {
                    let _ = libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC);
                }
                fd
            };
            if fd < 0 {
                return Err(errno());
            }
            fd
        }
    };
    let path = CString::from_vec_with_nul(buf).expect("mktemp preserves NUL termination");
    Ok((fd, path))
}

/// A new file from `template` (ending in `XXXXXX`), open for reading and writing, close-on-exec: its descriptor and
/// path, or `errno`.
pub fn temp_file(template: CString) -> Result<(i32, CString), i32> {
    mktemp(template, false)
}

/// A new directory from `template` (ending in `XXXXXX`): its path, or `errno`.
pub fn temp_dir(template: CString) -> Result<CString, i32> {
    mktemp(template, true).map(|(_, path)| path)
}

/// A directory watch whose descriptor polls readable when entries are created or moved in.
/// On macOS, `kqueue` descriptors are closed by the kernel across `fork()`, so `Drop` only closes the
/// kqueue fd in the creating process (preventing a forked child from closing a newly reused fd number).
pub struct DirWatch {
    fd: Option<File>,
    #[cfg(target_os = "macos")]
    _dir: File,
    #[cfg(target_os = "macos")]
    owner_pid: u32,
}

impl AsRawFd for DirWatch {
    fn as_raw_fd(&self) -> RawFd {
        self.fd.as_ref().expect("DirWatch live").as_raw_fd()
    }
}

impl Drop for DirWatch {
    fn drop(&mut self) {
        #[cfg(target_os = "macos")]
        if self.owner_pid != std::process::id() {
            std::mem::forget(self.fd.take());
        }
    }
}

impl DirWatch {
    #[cfg(target_os = "linux")]
    pub fn as_file(&self) -> &File {
        self.fd.as_ref().expect("DirWatch live")
    }

    /// Drain pending kqueue events on macOS (returns `Ok(())`).
    #[cfg(target_os = "macos")]
    pub fn drain_kqueue(&self) -> io::Result<()> {
        // SAFETY: `self.fd` is a live kqueue descriptor; `kevent` writes at most `events.len()` entries with zero timeout.
        unsafe {
            let mut events: [libc::kevent; 16] = std::mem::zeroed();
            let zero = libc::timespec { tv_sec: 0, tv_nsec: 0 };
            loop {
                let n = libc::kevent(
                    self.as_raw_fd(),
                    std::ptr::null(),
                    0,
                    events.as_mut_ptr(),
                    events.len() as libc::c_int,
                    &zero,
                );
                if n <= 0 {
                    break;
                }
            }
        }
        Ok(())
    }
}

/// Open a non-blocking, close-on-exec directory watch on `dir` for created and moved-in entries.
pub fn watch_dir_created(dir: &Path) -> io::Result<DirWatch> {
    let path = CString::new(dir.as_os_str().as_bytes())
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidInput, e))?;
    // SAFETY: Linux `inotify_init1`/`inotify_add_watch` and macOS `kqueue`/`open(O_EVTONLY)`/`kevent` return fresh
    // owned descriptors when >= 0 and borrow `path` only during the call.
    unsafe {
        #[cfg(target_os = "linux")]
        {
            let fd = libc::inotify_init1(libc::IN_NONBLOCK | libc::IN_CLOEXEC);
            if fd < 0 {
                return Err(io::Error::last_os_error());
            }
            let file = File::from_raw_fd(fd);
            let wd = libc::inotify_add_watch(file.as_raw_fd(), path.as_ptr(), libc::IN_CREATE | libc::IN_MOVED_TO);
            if wd < 0 {
                return Err(io::Error::last_os_error());
            }
            Ok(DirWatch { fd: Some(file) })
        }
        #[cfg(target_os = "macos")]
        {
            let kq = libc::kqueue();
            if kq < 0 {
                return Err(io::Error::last_os_error());
            }
            let fd = File::from_raw_fd(kq);
            if libc::fcntl(fd.as_raw_fd(), libc::F_SETFD, libc::FD_CLOEXEC) < 0 {
                return Err(io::Error::last_os_error());
            }
            let dir_fd = libc::open(path.as_ptr(), libc::O_EVTONLY | libc::O_CLOEXEC);
            if dir_fd < 0 {
                return Err(io::Error::last_os_error());
            }
            let dir_file = File::from_raw_fd(dir_fd);
            let ev = libc::kevent {
                ident: dir_file.as_raw_fd() as libc::uintptr_t,
                filter: libc::EVFILT_VNODE,
                flags: libc::EV_ADD | libc::EV_CLEAR,
                fflags: libc::NOTE_WRITE,
                data: 0,
                udata: std::ptr::null_mut(),
            };
            if libc::kevent(fd.as_raw_fd(), &ev, 1, std::ptr::null_mut(), 0, std::ptr::null()) < 0 {
                return Err(io::Error::last_os_error());
            }
            Ok(DirWatch { fd: Some(fd), _dir: dir_file, owner_pid: std::process::id() })
        }
    }
}

/// Atomically rename `from` to `to` only if `to` does not already exist (`renameat2` with `RENAME_NOREPLACE` on Linux,
/// `renamex_np` with `RENAME_EXCL` on macOS).
pub fn rename_if_new(from: &Path, to: &Path) -> Result<(), i32> {
    rustix::fs::renameat_with(rustix::fs::CWD, from, rustix::fs::CWD, to, rustix::fs::RenameFlags::NOREPLACE)
        .map_err(|e| e.raw_os_error())
}
