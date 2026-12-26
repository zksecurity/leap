#![forbid(unsafe_code)]
//! Local Unix-domain IPC sockets: abstract namespace sockets on Linux, and path-backed sockets inside a verified
//! `0700` per-user directory (`confstr(_CS_DARWIN_USER_TEMP_DIR)/leap-s`) on macOS.
use std::io;
use std::ops::Deref;
use std::os::unix::net::{SocketAddr, UnixDatagram, UnixListener, UnixStream};

#[cfg(not(target_os = "linux"))]
fn socket_path(name: &str) -> io::Result<std::path::PathBuf> {
    use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt};
    let base = leap_sys::process::user_temp_dir()?;
    let dir = base.join("leap-s");
    match std::fs::DirBuilder::new().mode(0o700).create(&dir) {
        Ok(()) => {}
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
        Err(e) => return Err(e),
    }
    // Verify the directory through an opened descriptor (`O_DIRECTORY | O_NOFOLLOW`), never chmod-ing a directory
    // we did not create.
    let fd = std::fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
        .open(&dir)?;
    let meta = fd.metadata()?;
    if !meta.is_dir() || meta.uid() != leap_sys::process::effective_uid() || (meta.mode() & 0o777) != 0o700 {
        return Err(io::Error::new(
            io::ErrorKind::PermissionDenied,
            format!("socket directory {} does not have owner-only 0700 permissions", dir.display()),
        ));
    }
    let hash = blake3::hash(name.as_bytes()).to_hex();
    Ok(dir.join(format!("{}.s", &hash[..24])))
}

/// The socket address for logical IPC name `name`.
pub(crate) fn address(name: &str) -> io::Result<SocketAddr> {
    #[cfg(target_os = "linux")]
    {
        use std::os::linux::net::SocketAddrExt;
        SocketAddr::from_abstract_name(name)
    }
    #[cfg(not(target_os = "linux"))]
    {
        SocketAddr::from_pathname(socket_path(name)?)
    }
}

/// Connect a Unix stream socket to logical IPC name `name`.
pub(crate) fn connect_stream(name: &str) -> io::Result<UnixStream> {
    UnixStream::connect_addr(&address(name)?)
}

/// Send a single non-blocking datagram to logical IPC name `name`.
pub(crate) fn send_dgram(name: &str, bytes: &[u8]) -> io::Result<usize> {
    let socket = UnixDatagram::unbound()?;
    socket.set_nonblocking(true)?;
    socket.send_to_addr(bytes, &address(name)?)
}

/// A bound Unix stream listener that cleans up its path on drop on path-backed platforms (only in the owning PID, so
/// forked children dropping inherited descriptors never unlink the parent's socket).
pub(crate) struct OwnedListener {
    inner: UnixListener,
    #[cfg(not(target_os = "linux"))]
    path: std::path::PathBuf,
    #[cfg(not(target_os = "linux"))]
    owner_pid: u32,
}

impl OwnedListener {
    pub(crate) fn bind(name: &str) -> io::Result<Self> {
        #[cfg(target_os = "linux")]
        {
            Ok(Self { inner: UnixListener::bind_addr(&address(name)?)? })
        }
        #[cfg(not(target_os = "linux"))]
        {
            let path = socket_path(name)?;
            match UnixListener::bind(&path) {
                Ok(inner) => Ok(Self { inner, path, owner_pid: std::process::id() }),
                Err(e) if matches!(e.kind(), io::ErrorKind::AddrInUse | io::ErrorKind::AlreadyExists) => {
                    // Only unlink a stale path after confirming a connect is refused, never removing a live socket.
                    match UnixStream::connect(&path) {
                        Ok(_) => Err(io::Error::new(io::ErrorKind::AddrInUse, format!("{name} already bound"))),
                        Err(ce) if ce.kind() == io::ErrorKind::ConnectionRefused => {
                            let _ = std::fs::remove_file(&path);
                            let inner = UnixListener::bind(&path)?;
                            Ok(Self { inner, path, owner_pid: std::process::id() })
                        }
                        Err(_) => Err(e),
                    }
                }
                Err(e) => Err(e),
            }
        }
    }
}

impl Deref for OwnedListener {
    type Target = UnixListener;
    fn deref(&self) -> &UnixListener {
        &self.inner
    }
}

#[cfg(not(target_os = "linux"))]
impl Drop for OwnedListener {
    fn drop(&mut self) {
        if self.owner_pid == std::process::id() {
            let _ = std::fs::remove_file(&self.path);
        }
    }
}

/// A bound Unix datagram socket that cleans up its path on drop on path-backed platforms (only in the owning PID).
pub(crate) struct OwnedDatagram {
    inner: UnixDatagram,
    #[cfg(not(target_os = "linux"))]
    path: std::path::PathBuf,
    #[cfg(not(target_os = "linux"))]
    owner_pid: u32,
}

impl OwnedDatagram {
    pub(crate) fn bind(name: &str) -> io::Result<Self> {
        #[cfg(target_os = "linux")]
        {
            Ok(Self { inner: UnixDatagram::bind_addr(&address(name)?)? })
        }
        #[cfg(not(target_os = "linux"))]
        {
            let path = socket_path(name)?;
            match UnixDatagram::bind(&path) {
                Ok(inner) => Ok(Self { inner, path, owner_pid: std::process::id() }),
                Err(e) if matches!(e.kind(), io::ErrorKind::AddrInUse | io::ErrorKind::AlreadyExists) => {
                    // Datagram sockets have no accept queue; `connect` checks whether a receiver is bound.
                    let probe = UnixDatagram::unbound()?;
                    match probe.connect(&path) {
                        Ok(()) => Err(io::Error::new(io::ErrorKind::AddrInUse, format!("{name} already bound"))),
                        Err(ce) if ce.kind() == io::ErrorKind::ConnectionRefused => {
                            let _ = std::fs::remove_file(&path);
                            let inner = UnixDatagram::bind(&path)?;
                            Ok(Self { inner, path, owner_pid: std::process::id() })
                        }
                        Err(_) => Err(e),
                    }
                }
                Err(e) => Err(e),
            }
        }
    }
}

impl Deref for OwnedDatagram {
    type Target = UnixDatagram;
    fn deref(&self) -> &UnixDatagram {
        &self.inner
    }
}

#[cfg(not(target_os = "linux"))]
impl Drop for OwnedDatagram {
    fn drop(&mut self) {
        if self.owner_pid == std::process::id() {
            let _ = std::fs::remove_file(&self.path);
        }
    }
}
