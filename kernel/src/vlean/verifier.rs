//! External vlean claim verifier boundary: pure wire framing, request-ID pairing,
//! and minimal host-side persistent sandboxed subprocess transport.
//!
//! All wire encoding (`VLV1`), response header decoding (`VLR1`), UTF-8 validation, and
//! request-ID / status / reason-code checks execute in extracted safe Rust inside [`verify_claim`].
//! Only exclusive session acquisition (including strictly increasing per-process request-ID
//! allocation), raw framed socket I/O, and connection retirement/release sit in the opaque
//! `transport` module.
//!
//! Because `transport::acquire()` allocates the next `u64` request ID under the `HELPER` mutex
//! only while holding exclusive ownership of the helper session, wire request IDs are strictly
//! increasing (possibly gapped if a spawn or deadline fails after reservation) and never wrap.

use super::encoding::HashError;
use super::hasher::StatementHash;
use super::poseidon2::Digest;

/// Version of the release-pinned embedded verifying keys (`K/L/J0/J`).
/// The authoritative SHA-256 of `verifying_keys.bin` is folded into `KERNEL_BASE_ABI` in `kernel/build.rs`.
pub const PINNED_VK_VERSION: u32 = 1;

/// Wire magic bytes for request and response frames.
pub const REQUEST_MAGIC: [u8; 4] = *b"VLV1";
pub const RESPONSE_MAGIC: [u8; 4] = *b"VLR1";

/// Fixed response header length: magic (4) + req_id (8) + status (1) + reason (1) + detail_len (4).
pub const RESPONSE_HEADER_LEN: usize = 18;

/// Maximum UTF-8 diagnostic detail length accepted from the helper process.
pub const MAX_DETAIL_BYTES: u32 = 64 * 1024;

/// Maximum serialized `.vclaim` byte length accepted by the kernel and verifier helper (64 MiB).
pub const MAX_CLAIM_BYTES: u32 = 64 * 1024 * 1024;

/// Structured reason for refusing a vlean certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RefusalReason {
    Disabled,
    InvalidCertificate,
    HashError,
    NotAClaim,
    OtherKind,
    OtherVersion,
    Damaged,
    Conditional,
    Unproven,
    OpeningMismatch,
    HelperUnavailable,
}

impl RefusalReason {
    /// Decode a wire refusal code (`1..=7`); any other code is a protocol error.
    pub fn from_wire_code_strict(code: u8) -> Option<Self> {
        match code {
            1 => Some(Self::NotAClaim),
            2 => Some(Self::OtherKind),
            3 => Some(Self::OtherVersion),
            4 => Some(Self::Damaged),
            5 => Some(Self::Conditional),
            6 => Some(Self::Unproven),
            7 => Some(Self::OpeningMismatch),
            _ => None,
        }
    }

    pub fn to_wire_code(self) -> u8 {
        match self {
            Self::NotAClaim => 1,
            Self::OtherKind => 2,
            Self::OtherVersion => 3,
            Self::Damaged => 4,
            Self::Conditional => 5,
            Self::Unproven => 6,
            Self::OpeningMismatch => 7,
            Self::Disabled
            | Self::InvalidCertificate
            | Self::HashError
            | Self::HelperUnavailable => 0,
        }
    }
}

/// Non-authoritative refusal diagnostic attached to kernel `Error` on certificate rejection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefusalDiagnostic {
    /// Kernel handle of the theorem declaration that was refused.
    pub decl_name: crate::term::Name,
    pub reason: RefusalReason,
    pub detail: String,
    /// Populated when `reason == RefusalReason::HashError`.
    pub hash_error: Option<HashError>,
    /// Populated only if statement hashing completed before refusal.
    pub hashes: Option<StatementHash>,
}

/// Verdict returned by the modeled external call `verify_claim`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerifyVerdict {
    Accepted,
    Refused(RefusalReason, String),
    TransportError(String),
}

/// Pure wire encoder for one `verify_claim` request frame.
///
/// Layout (all integers little-endian):
/// `[VLV1: 4][req_id: u64][vk_version: u32][allowed_mask: u8][address: 8×u32][info: 8×u32][claim_len: u32][claim_bytes]`
pub fn encode_request(
    req_id: u64,
    vk_version: u32,
    allowed_mask: u8,
    address: &Digest,
    info: &Digest,
    claim_bytes: &[u8],
) -> Option<Vec<u8>> {
    if allowed_mask > 0b111 || claim_bytes.len() > MAX_CLAIM_BYTES as usize {
        return None;
    }
    let claim_len = u32::try_from(claim_bytes.len()).ok()?;
    let total = 4usize
        .checked_add(8)?
        .checked_add(4)?
        .checked_add(1)?
        .checked_add(32)?
        .checked_add(32)?
        .checked_add(4)?
        .checked_add(claim_bytes.len())?;
    let mut out = Vec::with_capacity(total);
    out.extend_from_slice(&REQUEST_MAGIC);
    out.extend_from_slice(&req_id.to_le_bytes());
    out.extend_from_slice(&vk_version.to_le_bytes());
    out.push(allowed_mask);
    let mut i = 0;
    while i < 8 {
        out.extend_from_slice(&address[i].to_le_bytes());
        i += 1;
    }
    let mut i = 0;
    while i < 8 {
        out.extend_from_slice(&info[i].to_le_bytes());
        i += 1;
    }
    out.extend_from_slice(&claim_len.to_le_bytes());
    out.extend_from_slice(claim_bytes);
    Some(out)
}

/// Pure wire decoder for the fixed 18-byte response header.
///
/// Returns `(req_id, status, reason_code, detail_len)` when valid.
pub fn decode_response_header(buf: &[u8; RESPONSE_HEADER_LEN]) -> Option<(u64, u8, u8, u32)> {
    if buf[0] != RESPONSE_MAGIC[0]
        || buf[1] != RESPONSE_MAGIC[1]
        || buf[2] != RESPONSE_MAGIC[2]
        || buf[3] != RESPONSE_MAGIC[3]
    {
        return None;
    }
    let req_id = u64::from_le_bytes([
        buf[4], buf[5], buf[6], buf[7], buf[8], buf[9], buf[10], buf[11],
    ]);
    let status = buf[12];
    let reason_code = buf[13];
    let detail_len = u32::from_le_bytes([buf[14], buf[15], buf[16], buf[17]]);
    if detail_len > MAX_DETAIL_BYTES {
        return None;
    }
    Some((req_id, status, reason_code, detail_len))
}

/// Pair and validate a decoded response strictly against `expected_req_id`.
///
/// - Status `0` is accepted ONLY when `reason_code == 0` and `detail` is empty.
/// - Status `1` is a normal refusal ONLY when `reason_code` is a defined wire code (`1..=7`).
/// - Every other combination (including request-ID mismatch) is a protocol `TransportError`
///   that retires the helper connection.
pub fn check_response(
    expected_req_id: u64,
    got_req_id: u64,
    status: u8,
    reason_code: u8,
    detail: String,
) -> VerifyVerdict {
    if got_req_id != expected_req_id {
        return VerifyVerdict::TransportError("verifier helper request ID mismatch".into());
    }
    match status {
        0 => {
            if reason_code == 0 && detail.is_empty() {
                VerifyVerdict::Accepted
            } else {
                VerifyVerdict::TransportError(
                    "verifier helper returned malformed accept response".into(),
                )
            }
        }
        1 => match RefusalReason::from_wire_code_strict(reason_code) {
            Some(reason) => VerifyVerdict::Refused(reason, detail),
            None => VerifyVerdict::TransportError(
                "verifier helper returned undefined refusal code".into(),
            ),
        },
        _ => VerifyVerdict::TransportError("verifier helper returned unknown status".into()),
    }
}

/// Verify a vlean claim against `(address, info, allowed_mask)` under `PINNED_VK_VERSION`.
///
/// The helper connection stays exclusively reserved (`transport::Session`) across request
/// numbering, wire encoding, raw I/O, response header decoding, UTF-8 validation, and strict
/// request-ID/status/reason validation until either validation succeeds (`finish(..., true)`)
/// or that exact connection is retired (`finish(..., false)`).
pub fn verify_claim(
    address: Digest,
    info: Digest,
    allowed_mask: u8,
    claim_bytes: &[u8],
) -> VerifyVerdict {
    #[cfg(test)]
    if let Some(verdict) = test_hook::try_verify(address, info, allowed_mask, claim_bytes) {
        return verdict;
    }
    let (mut session, req_id) = match transport::acquire() {
        Ok(pair) => pair,
        Err(msg) => return VerifyVerdict::TransportError(msg),
    };
    let Some(frame) = encode_request(
        req_id,
        PINNED_VK_VERSION,
        allowed_mask,
        &address,
        &info,
        claim_bytes,
    ) else {
        transport::finish(session, true);
        return VerifyVerdict::TransportError("failed to encode verifier request".into());
    };
    let (hdr, detail_bytes) = match transport::exchange(&mut session, &frame) {
        Ok(resp) => resp,
        Err(msg) => {
            transport::finish(session, false);
            return VerifyVerdict::TransportError(msg);
        }
    };
    let Some((got_req_id, status, reason_code, detail_len)) = decode_response_header(&hdr) else {
        transport::finish(session, false);
        return VerifyVerdict::TransportError("malformed verifier response header".into());
    };
    if detail_bytes.len() != detail_len as usize {
        transport::finish(session, false);
        return VerifyVerdict::TransportError("verifier detail length mismatch".into());
    }
    let detail = match String::from_utf8(detail_bytes) {
        Ok(s) => s,
        Err(_) => {
            transport::finish(session, false);
            return VerifyVerdict::TransportError("verifier returned non-UTF-8 detail".into());
        }
    };
    let verdict = check_response(req_id, got_req_id, status, reason_code, detail);
    let keep = !matches!(verdict, VerifyVerdict::TransportError(_));
    transport::finish(session, keep);
    verdict
}

/// Host-side persistent sandboxed subprocess transport (minimal opaque OS I/O boundary).
///
/// **Trusted-installation contract (`vlean/kernel.md` §3.4):** `leap-claim-verifier` ships in
/// the same release archive and `bin/` directory as `leap-elab`, verified at install time under
/// the release `SHA256SUMS`; whoever can replace `leap-claim-verifier` can already replace
/// `leap-elab`, so the kernel does not re-hash the helper binary before launch.
///
/// **Confinement and descriptors:** `leap-claim-verifier --serve-socket` enforces a mandatory
/// default-deny seccomp filter before reading any claim (refusing to serve on failure) and
/// applies Landlock on a best-effort basis. The kernel wires only the anonymous socketpair ends
/// on `stdin`/`stdout` and `/dev/null` on `stderr` (so Rust std's own `CLOEXEC` descriptors are
/// not inherited); closing or refusing any unexpected inheritable descriptors left open by the
/// host process is enforced fail-closed by `leap-claim-verifier --serve-socket` before serving.
///
/// **Deadline semantics:** `acquire()` records one absolute deadline (`REQUEST_DEADLINE`) that
/// rejects late waiter wakeups and late I/O results (including after the final read completes).
/// Blocking OS calls (`Mutex::lock`, `Command::spawn`, and `child.kill()`/`child.wait()` cleanup)
/// are checked against the deadline once they return and are not interrupted mid-syscall.
///
/// **Fork quiescence:** Callers must only `fork` while quiescent (no thread inside `verify_claim`
/// or holding `HELPER`); `HelperConn.pid` additionally drops any parent connection after `fork`.
pub(super) mod transport {
    use super::*;
    use std::io::{Read, Write};
    use std::os::fd::OwnedFd;
    use std::os::unix::net::UnixStream;
    use std::process::{Child, Command, Stdio};
    use std::sync::mpsc::{self, RecvTimeoutError, Sender};
    use std::sync::{Mutex, PoisonError};
    use std::time::{Duration, Instant};

    const REQUEST_DEADLINE: Duration = Duration::from_secs(30);
    const HELPER_NAME: &str = "leap-claim-verifier";

    pub(in crate::vlean) struct HelperConn {
        pub(in crate::vlean) pid: u32,
        pub(in crate::vlean) child: Option<Child>,
        pub(in crate::vlean) stream: UnixStream,
    }

    impl HelperConn {
        fn close(mut self) {
            drop(self.stream);
            if let Some(mut child) = self.child.take() {
                let _ = child.kill();
                let _ = child.wait();
            }
        }
    }

    struct HelperState {
        busy: bool,
        conn: Option<HelperConn>,
        next_req_id: u64,
        next_waiter_id: u64,
        waiters: Vec<(u64, Sender<()>)>,
    }

    static HELPER: Mutex<HelperState> = Mutex::new(HelperState {
        busy: false,
        conn: None,
        next_req_id: 0,
        next_waiter_id: 0,
        waiters: Vec::new(),
    });

    /// Exclusive reservation of the helper connection spanning one full request/response validation.
    pub(super) struct Session {
        conn: Option<HelperConn>,
        deadline: Instant,
        active: bool,
    }

    impl Drop for Session {
        fn drop(&mut self) {
            if !self.active {
                return;
            }
            self.active = false;
            if let Some(conn) = self.conn.take() {
                conn.close();
            }
            let mut guard = HELPER.lock().unwrap_or_else(PoisonError::into_inner);
            guard.busy = false;
            let waiters = std::mem::take(&mut guard.waiters);
            crate::storage::page_cache::unlock(guard);
            for (_, tx) in waiters {
                let _ = tx.send(());
            }
        }
    }

    pub(in crate::vlean) fn spawn_helper_program(
        program: &std::path::Path,
        args: &[&str],
    ) -> Result<HelperConn, String> {
        let (parent, child_end) = UnixStream::pair()
            .map_err(|e| format!("cannot create verifier socketpair: {e}"))?;
        let child_out = child_end
            .try_clone()
            .map_err(|e| format!("cannot duplicate verifier socket end: {e}"))?;
        let child = Command::new(program)
            .args(args)
            .stdin(Stdio::from(OwnedFd::from(child_end)))
            .stdout(Stdio::from(OwnedFd::from(child_out)))
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| format!("cannot spawn {}: {e}", program.display()))?;
        Ok(HelperConn {
            pid: std::process::id(),
            child: Some(child),
            stream: parent,
        })
    }

    fn spawn_helper() -> Result<HelperConn, String> {
        #[cfg(test)]
        if let Some(conn) = test_transport::try_spawn() {
            return conn;
        }
        let exe = std::env::current_exe()
            .map_err(|e| format!("cannot locate current executable: {e}"))?;
        let program = exe.with_file_name(HELPER_NAME);
        spawn_helper_program(&program, &["--serve-socket"])
    }

    fn request_deadline() -> Duration {
        #[cfg(test)]
        if let Some(d) = test_transport::deadline_override() {
            return d;
        }
        REQUEST_DEADLINE
    }

    fn remaining_deadline(deadline: Instant) -> Result<Duration, String> {
        let rem = deadline.saturating_duration_since(Instant::now());
        if rem.is_zero() {
            return Err("vlean verifier request timed out".into());
        }
        Ok(rem)
    }

    fn write_all_deadline(
        stream: &mut UnixStream,
        mut buf: &[u8],
        deadline: Instant,
    ) -> Result<(), String> {
        while !buf.is_empty() {
            let rem = remaining_deadline(deadline)?;
            stream
                .set_write_timeout(Some(rem))
                .map_err(|e| format!("cannot set verifier write timeout: {e}"))?;
            match stream.write(buf) {
                Ok(0) => return Err("verifier socket closed during write".into()),
                Ok(n) => buf = &buf[n..],
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(e) => return Err(format!("verifier write failed: {e}")),
            }
        }
        Ok(())
    }

    fn read_exact_deadline(
        stream: &mut UnixStream,
        mut buf: &mut [u8],
        deadline: Instant,
    ) -> Result<(), String> {
        while !buf.is_empty() {
            let rem = remaining_deadline(deadline)?;
            stream
                .set_read_timeout(Some(rem))
                .map_err(|e| format!("cannot set verifier read timeout: {e}"))?;
            match stream.read(buf) {
                Ok(0) => return Err("verifier socket closed during read".into()),
                Ok(n) => buf = &mut buf[n..],
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(e) => return Err(format!("verifier read failed: {e}")),
            }
        }
        Ok(())
    }

    /// Acquire exclusive access to the helper connection and allocate the next non-wrapping
    /// per-process `u64` request ID under an absolute request deadline.
    ///
    /// Checks the deadline under `HELPER` first; when `!busy`, allocates via `checked_add(1)`
    /// before taking `conn` or setting `busy` (failing closed on exhaustion without touching
    /// `busy` or `conn`, and never resetting `next_req_id` on reconnect, `finish`, or `Drop`).
    /// Failed spawns or timeouts after reservation consume the allocated ID, so wire request IDs
    /// are strictly increasing (possibly gapped) per process.
    pub(super) fn acquire() -> Result<(Session, u64), String> {
        use crate::storage::page_cache::unlock;
        let deadline = Instant::now() + request_deadline();
        let (conn, req_id) = loop {
            let mut guard = HELPER.lock().unwrap_or_else(PoisonError::into_inner);
            let rem = match remaining_deadline(deadline) {
                Ok(r) => r,
                Err(msg) => {
                    unlock(guard);
                    return Err(msg);
                }
            };
            if !guard.busy {
                let Some(req_id) = guard.next_req_id.checked_add(1) else {
                    unlock(guard);
                    return Err("verifier request ID counter exhausted".into());
                };
                guard.next_req_id = req_id;
                let current_pid = std::process::id();
                let mut taken = guard.conn.take();
                if let Some(existing) = taken.take() {
                    if existing.pid == current_pid {
                        taken = Some(existing);
                    } else {
                        drop(existing.stream);
                        drop(existing.child);
                    }
                }
                guard.busy = true;
                unlock(guard);
                break (taken, req_id);
            }
            let waiter_id = guard.next_waiter_id;
            guard.next_waiter_id = guard.next_waiter_id.wrapping_add(1);
            let (tx, rx) = mpsc::channel();
            guard.waiters.push((waiter_id, tx));
            unlock(guard);

            match rx.recv_timeout(rem) {
                Ok(()) | Err(RecvTimeoutError::Disconnected) => continue,
                Err(RecvTimeoutError::Timeout) => {
                    let mut guard = HELPER.lock().unwrap_or_else(PoisonError::into_inner);
                    guard.waiters.retain(|(wid, _)| *wid != waiter_id);
                    unlock(guard);
                    return Err("vlean verifier request timed out".into());
                }
            }
        };

        let mut session = Session {
            conn: None,
            deadline,
            active: true,
        };
        let conn = match conn {
            Some(c) => c,
            None => {
                if let Err(msg) = remaining_deadline(deadline) {
                    drop(session);
                    return Err(msg);
                }
                let spawned = match spawn_helper() {
                    Ok(c) => c,
                    Err(msg) => {
                        drop(session);
                        return Err(msg);
                    }
                };
                if let Err(msg) = remaining_deadline(deadline) {
                    spawned.close();
                    drop(session);
                    return Err(msg);
                }
                spawned
            }
        };
        session.conn = Some(conn);
        Ok((session, req_id))
    }

    /// Perform one framed request/response exchange on the exclusively held `session`.
    /// Checks the total request deadline before every I/O step AND after the final read completes.
    pub(super) fn exchange(
        session: &mut Session,
        frame: &[u8],
    ) -> Result<([u8; RESPONSE_HEADER_LEN], Vec<u8>), String> {
        let Some(conn) = session.conn.as_mut() else {
            return Err("verifier helper connection missing".into());
        };
        let deadline = session.deadline;
        write_all_deadline(&mut conn.stream, frame, deadline)?;
        let mut hdr = [0u8; RESPONSE_HEADER_LEN];
        read_exact_deadline(&mut conn.stream, &mut hdr, deadline)?;
        let detail_len = u32::from_le_bytes([hdr[14], hdr[15], hdr[16], hdr[17]]);
        if detail_len > MAX_DETAIL_BYTES {
            return Err("verifier response detail exceeds maximum length".into());
        }
        let mut detail_bytes = vec![0u8; detail_len as usize];
        if detail_len > 0 {
            read_exact_deadline(&mut conn.stream, &mut detail_bytes, deadline)?;
        }
        remaining_deadline(deadline)?;
        Ok((hdr, detail_bytes))
    }

    /// Complete the exclusive session: return this exact connection to the pool when `keep` is
    /// true, or close and retire it when `keep` is false, then wake the next waiter.
    pub(super) fn finish(mut session: Session, keep: bool) {
        use crate::storage::page_cache::unlock;
        session.active = false;
        let conn = session.conn.take();
        let current_pid = std::process::id();
        let reusable = if keep {
            match conn {
                Some(c) if c.pid == current_pid => Some(c),
                Some(c) => {
                    drop(c.stream);
                    drop(c.child);
                    None
                }
                None => None,
            }
        } else {
            if let Some(c) = conn {
                c.close();
            }
            None
        };
        let mut guard = HELPER.lock().unwrap_or_else(PoisonError::into_inner);
        guard.conn = reusable;
        guard.busy = false;
        let waiters = std::mem::take(&mut guard.waiters);
        unlock(guard);
        for (_, tx) in waiters {
            let _ = tx.send(());
        }
    }

    #[cfg(test)]
    pub(crate) mod test_transport {
        use super::*;
        use std::sync::{Arc, Mutex, MutexGuard};

        type SpawnFn = dyn Fn() -> Result<HelperConn, String> + Send + Sync;

        static SERIAL: Mutex<()> = Mutex::new(());
        static SPAWN: Mutex<Option<Arc<SpawnFn>>> = Mutex::new(None);
        static DEADLINE: Mutex<Option<Duration>> = Mutex::new(None);

        pub(crate) struct Guard {
            _serial: MutexGuard<'static, ()>,
            _hook_guard: super::super::test_hook::Guard,
        }

        impl Drop for Guard {
            fn drop(&mut self) {
                *SPAWN.lock().unwrap_or_else(|p| p.into_inner()) = None;
                *DEADLINE.lock().unwrap_or_else(|p| p.into_inner()) = None;
                let mut g = HELPER.lock().unwrap_or_else(PoisonError::into_inner);
                if let Some(c) = g.conn.take() {
                    c.close();
                }
                g.busy = false;
                let waiters: Vec<_> = g.waiters.drain(..).collect();
                crate::storage::page_cache::unlock(g);
                for (_, tx) in waiters {
                    let _ = tx.send(());
                }
            }
        }

        pub(crate) fn set_deadline(deadline: Option<Duration>) {
            *DEADLINE.lock().unwrap_or_else(|p| p.into_inner()) = deadline;
        }

        pub(crate) fn waiter_count() -> usize {
            let g = HELPER.lock().unwrap_or_else(PoisonError::into_inner);
            let n = g.waiters.len();
            crate::storage::page_cache::unlock(g);
            n
        }

        pub(crate) fn set_next_req_id(val: u64) -> u64 {
            let mut g = HELPER.lock().unwrap_or_else(PoisonError::into_inner);
            let prev = g.next_req_id;
            g.next_req_id = val;
            crate::storage::page_cache::unlock(g);
            prev
        }

        pub(crate) fn state_snapshot() -> (bool, bool, u64) {
            let g = HELPER.lock().unwrap_or_else(PoisonError::into_inner);
            let snap = (g.busy, g.conn.is_some(), g.next_req_id);
            crate::storage::page_cache::unlock(g);
            snap
        }

        pub(crate) fn install<F>(deadline: Option<Duration>, f: F) -> Guard
        where
            F: Fn() -> Result<HelperConn, String> + Send + Sync + 'static,
        {
            let hook_guard = super::super::test_hook::disable();
            let serial = SERIAL.lock().unwrap_or_else(|p| p.into_inner());
            let mut g = HELPER.lock().unwrap_or_else(|p| p.into_inner());
            if let Some(c) = g.conn.take() {
                c.close();
            }
            g.busy = false;
            crate::storage::page_cache::unlock(g);
            *SPAWN.lock().unwrap_or_else(|p| p.into_inner()) = Some(Arc::new(f));
            *DEADLINE.lock().unwrap_or_else(|p| p.into_inner()) = deadline;
            Guard { _serial: serial, _hook_guard: hook_guard }
        }

        pub(super) fn try_spawn() -> Option<Result<HelperConn, String>> {
            let f = SPAWN.lock().unwrap_or_else(|p| p.into_inner()).clone();
            f.map(|cb| cb())
        }

        pub(super) fn deadline_override() -> Option<Duration> {
            *DEADLINE.lock().unwrap_or_else(|p| p.into_inner())
        }
    }
}

#[cfg(test)]
pub(crate) mod test_hook {
    use super::*;
    use std::sync::{Arc, Mutex, MutexGuard};

    type HookFn = dyn Fn(Digest, Digest, u8, &[u8]) -> VerifyVerdict + Send + Sync;

    static HOOK_SERIAL: Mutex<()> = Mutex::new(());
    static HOOK: Mutex<Option<Arc<HookFn>>> = Mutex::new(None);

    pub(crate) struct Guard {
        _serial: MutexGuard<'static, ()>,
    }

    impl Drop for Guard {
        fn drop(&mut self) {
            let mut g = HOOK.lock().unwrap_or_else(|p| p.into_inner());
            *g = None;
        }
    }

    pub(crate) fn disable() -> Guard {
        let serial = HOOK_SERIAL.lock().unwrap_or_else(|p| p.into_inner());
        let mut g = HOOK.lock().unwrap_or_else(|p| p.into_inner());
        *g = None;
        drop(g);
        Guard { _serial: serial }
    }

    pub(crate) fn install<F>(f: F) -> Guard
    where
        F: Fn(Digest, Digest, u8, &[u8]) -> VerifyVerdict + Send + Sync + 'static,
    {
        let serial = HOOK_SERIAL.lock().unwrap_or_else(|p| p.into_inner());
        let mut g = HOOK.lock().unwrap_or_else(|p| p.into_inner());
        *g = Some(Arc::new(f));
        drop(g);
        Guard { _serial: serial }
    }

    pub(super) fn try_verify(
        address: Digest,
        info: Digest,
        allowed_mask: u8,
        claim_bytes: &[u8],
    ) -> Option<VerifyVerdict> {
        let hook = {
            let g = HOOK.lock().unwrap_or_else(|p| p.into_inner());
            g.clone()
        };
        hook.map(|f| f(address, info, allowed_mask, claim_bytes))
    }
}
