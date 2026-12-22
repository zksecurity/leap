//! Borrow spare CPUs for the current source module. A supervisor owns
//! the slots of forked lanes. A standalone build registers directly.
#![forbid(unsafe_code)]

use super::{AdmissionController, MachineLanePool, PoolSlot, POOL_BUILD_POLL};
use super::super::completion::{READERS_PER_MODULE, READER_RESERVE};
use std::io::{self, ErrorKind, Read, Write};
use std::os::fd::{AsRawFd, RawFd};
use std::os::unix::net::UnixStream;
use std::time::Instant;

// Each fork gets a private stream and at most one loan. The stream
// identifies the loan, including when a lane index or PID is reused.
// Child -> parent: REQUEST, then RELEASE after joining all readers.
// Parent -> child: a reader count, then RECALL. Each frame is one byte.
const REQUEST: u8 = 1;
const RELEASE: u8 = 0;
const RECALL: u8 = 0;
pub(super) const MIN_READERS: usize = 2;

fn send(mut stream: &UnixStream, byte: u8) -> io::Result<bool> {
    loop {
        match stream.write(&[byte]) {
            Ok(1) => return Ok(true),
            Ok(_) => return Err(ErrorKind::WriteZero.into()),
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(e) if e.kind() == ErrorKind::WouldBlock => return Ok(false),
            Err(e) => return Err(e),
        }
    }
}

fn receive(mut stream: &UnixStream) -> io::Result<Option<u8>> {
    let mut byte = [0];
    loop {
        match stream.read(&mut byte) {
            Ok(1) => return Ok(Some(byte[0])),
            Ok(_) => return Err(ErrorKind::UnexpectedEof.into()),
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(e) if e.kind() == ErrorKind::WouldBlock => return Ok(None),
            Err(e) => return Err(e),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum State {
    Idle,
    Waiting,
    Active(usize),
    Recalling,
    Closed,
}

static LANE: std::sync::Mutex<Option<Loan>> = std::sync::Mutex::new(None);

pub(in crate::build) struct Loan {
    source: Source,
    state: State,
}

enum Source {
    Supervisor(UnixStream),
    Standalone(Standalone),
}

/// A standalone build has no zygote. Reserve the frontend and account
/// for its bootstrap kernel before granting any reader slots.
struct Standalone {
    pool: MachineLanePool,
    width: usize,
    kernel: usize,
    oom: super::OomTracker,
    frontend: Option<PoolSlot>,
    readers: Vec<PoolSlot>,
}

impl Standalone {
    fn new(mut pool: MachineLanePool, width: usize, kernel: usize) -> Self {
        let frontend = pool.try_acquire_slot(width);
        Self { pool, width, kernel, oom: super::OomTracker::new(), frontend, readers: Vec::new() }
    }

    fn acquire(&mut self, now: Instant, available: u64) -> usize {
        if self.width < 1 + self.kernel + MIN_READERS { return 0; }
        self.oom.refresh();
        if self.oom.lending_disabled() || self.frontend.is_none() || self.pool.build_lock.is_none()
            || self.pool.active_builds(now) != 1
        {
            return 0;
        }
        let count = self.width.saturating_sub(1 + self.kernel).min(READERS_PER_MODULE)
            .min((available.saturating_sub(super::ADMISSION_MARGIN) / READER_RESERVE) as usize);
        if count < MIN_READERS { return 0; }
        self.readers = (0..count).map_while(|_| self.pool.try_acquire_slot(self.width)).collect();
        if self.readers.len() < MIN_READERS { self.readers.clear(); }
        self.readers.len()
    }

    fn recalled(&mut self, now: Instant, available: impl FnOnce() -> u64) -> bool {
        if self.pool.cached_builds.is_some_and(|(at, _)| now.duration_since(at) < POOL_BUILD_POLL) {
            return false;
        }
        self.oom.refresh();
        self.oom.lending_disabled() || self.pool.active_builds(now) > 1 || available() < super::ADMISSION_MARGIN
    }
}

impl Loan {
    pub(super) fn install(self) {
        *LANE.lock().unwrap() = Some(self);
    }

    pub(in crate::build) fn take(standalone: bool) -> Option<Self> {
        if super::in_lane() {
            return LANE.lock().unwrap().take();
        }
        if !standalone || std::env::var_os(super::HELPER_BUILD).is_some() { return None; }
        let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
        let width = super::task_width(cores);
        let dir = crate::elab::lean_meta::cache_dir().join("lane-slots");
        let pool = MachineLanePool::open(dir, width, cores, super::super::checkpoint::total_memory());
        let kernel = crate::kernel::worker::bootstrap_threads().get();
        Some(Self { source: Source::Standalone(Standalone::new(pool, width, kernel)), state: State::Idle })
    }

    /// The owner continues to elaborate while the supervisor decides.
    pub(in crate::build) fn request(&mut self) -> Option<usize> {
        if self.state == State::Idle {
            match &mut self.source {
                Source::Supervisor(socket) => match send(socket, REQUEST) {
                    Ok(true) => self.state = State::Waiting,
                    Ok(false) => return None,
                    Err(_) => self.state = State::Closed,
                },
                Source::Standalone(edit) => {
                    let count = edit.acquire(Instant::now(), super::super::checkpoint::available_memory());
                    if count == 0 { return Some(0); }
                    self.state = State::Active(count);
                }
            }
        }
        match self.state {
            State::Waiting => None,
            State::Active(width) => Some(width),
            _ => Some(0),
        }
    }

    pub(in crate::build) fn recalled(&mut self, needed: bool) -> bool {
        match self.state {
            State::Idle => return false,
            State::Recalling | State::Closed => return true,
            _ if !needed => return true,
            _ => {}
        }
        match &mut self.source {
            Source::Supervisor(socket) => loop {
                match receive(socket) {
                    Ok(None) => return false,
                    Ok(Some(n)) if self.state == State::Waiting && (MIN_READERS..=READERS_PER_MODULE).contains(&(n as usize)) => {
                        self.state = State::Active(n as usize);
                    }
                    // A recall can already be waiting behind the grant.
                    _ => {
                        self.state = State::Recalling;
                        return true;
                    }
                }
            },
            Source::Standalone(edit) => edit.recalled(Instant::now(), super::super::checkpoint::available_memory),
        }
    }

    pub(in crate::build) fn release(&mut self) {
        if matches!(self.state, State::Closed | State::Idle) { return; }
        match &mut self.source {
            // If the release cannot be sent the parent keeps the charge
            // through reap. Never block a lane on its supervisor.
            Source::Supervisor(socket) => { let _ = send(socket, RELEASE); }
            Source::Standalone(edit) => edit.readers.clear(),
        }
        self.state = State::Closed;
    }
}

impl Drop for Loan {
    fn drop(&mut self) { self.release(); }
}

/// One offer lives with its lane process. Losing contact never counts as
/// joining its readers. Only a release frame or reaping frees the slots.
pub(super) struct Offer {
    socket: UnixStream,
    state: State,
    slots: Vec<PoolSlot>,
    granted: Option<Instant>,
}

impl Offer {
    pub(super) fn pair() -> io::Result<(Self, Loan)> {
        let (parent, child) = UnixStream::pair()?;
        parent.set_nonblocking(true)?;
        child.set_nonblocking(true)?;
        let offer = Self { socket: parent, state: State::Idle, slots: Vec::new(), granted: None };
        Ok((offer, Loan { source: Source::Supervisor(child), state: State::Idle }))
    }

    pub(super) fn reserved(&self) -> usize { self.slots.len() }

    pub(super) fn granted(&self) -> bool { self.granted.is_some() }

    pub(super) fn pending(&self) -> bool {
        matches!(self.state, State::Waiting | State::Active(_))
    }

    pub(super) fn fd(&self) -> Option<RawFd> {
        (self.state != State::Closed).then(|| self.socket.as_raw_fd())
    }

    pub(super) fn disarm(&mut self) {
        for slot in &mut self.slots { slot.disarm(); }
    }

    pub(super) fn update(&mut self) {
        loop {
            match receive(&self.socket) {
                Ok(None) => break,
                Ok(Some(REQUEST)) if self.state == State::Idle => self.state = State::Waiting,
                Ok(Some(RELEASE)) => {
                    self.slots.clear();
                    self.state = State::Closed;
                    break;
                }
                _ => {
                    self.state = State::Closed;
                    break;
                }
            }
        }
    }

    fn grant(&mut self, pool: &MachineLanePool, limit: usize, count: usize, now: Instant) {
        debug_assert_eq!(self.state, State::Waiting);
        // Preserve the low-numbered slots used by narrow source builds.
        self.slots = (0..limit.min(pool.max_slots)).rev()
            .filter_map(|idx| PoolSlot::try_at(&pool.dir, idx))
            .take(count.min(READERS_PER_MODULE)).collect();
        let n = self.slots.len();
        if n >= MIN_READERS {
            match send(&self.socket, n as u8) {
                Ok(true) => {
                    self.granted = Some(now);
                    self.state = State::Active(n);
                    return;
                }
                Ok(false) => {}
                Err(_) => self.state = State::Closed,
            }
        }
        self.slots.clear();
    }

    pub(super) fn recall(&mut self) {
        if !matches!(self.state, State::Active(_)) { return; }
        self.state = match send(&self.socket, RECALL) {
            Ok(true) => State::Recalling,
            Ok(false) => self.state,
            Err(_) => State::Closed,
        }
    }

    pub(super) fn reserve(&self, now: Instant, admission: &AdmissionController) -> u64 {
        self.granted.map_or(0, |at| admission.ramp(now, at, self.reserved() as u64 * READER_RESERVE))
    }
}

/// A free lock alone is insufficient. Every live frontend and its
/// checker threads, and ready work that can use those CPUs, come first.
#[derive(Clone, Copy)]
pub(super) struct Capacity {
    pub(super) width: usize,
    pub(super) busy: usize,
    /// CPUs in `busy` belonging to lanes whose batches have been published.
    pub(super) exiting: usize,
    pub(super) ready: usize,
    pub(super) steady: bool,
    /// None means past the reserve. Some(0) covers existing reservations.
    pub(super) headroom: Option<u64>,
    pub(super) now: Instant,
}

pub(super) fn schedule(pool: &MachineLanePool, capacity: Capacity, mut offers: Vec<(u64, usize, &mut Offer)>) {
    let Capacity { width, busy, exiting, ready, steady, headroom, now } = capacity;
    // A disconnected lane cannot acknowledge a recall. Until reap,
    // free capacity for a ready module by recalling other live loans.
    let disconnected = offers.iter().filter(|(_, _, o)| o.state == State::Closed)
        .map(|(_, _, o)| o.reserved()).sum::<usize>();
    // Each ready module needs a frontend and a checker. Count published
    // lanes against that demand until they exit. The fork loop still
    // waits for the actual CPUs, including during this handoff.
    let extra = ready.saturating_mul(2).saturating_sub(exiting);
    let mut room = width.saturating_sub(busy + disconnected).saturating_sub(extra);
    if pool.build_lock.is_none() || headroom.is_none() { room = 0; }
    // Never preempt a module for a reader. Use the chain estimate only
    // to choose between simultaneous requests for otherwise idle CPUs.
    offers.sort_unstable_by_key(|&(chain, k, _)| (std::cmp::Reverse(chain), k));
    let mut recalling = false;
    for (_, _, offer) in &mut offers {
        if let State::Active(n) = offer.state {
            if n > room {
                offer.recall();
                recalling = true;
            } else {
                room -= n;
            }
        }
    }
    if ready != 0 || recalling || !steady { return; }
    if offers.iter().any(|(_, _, o)| o.reserved() != 0 && !matches!(o.state, State::Active(_))) { return; }
    room = room.min((headroom.unwrap_or(0) / READER_RESERVE) as usize);
    // A grant lasts until recall. Keep space for whole teams on other
    // source lanes, including those still measuring their first proofs.
    // A spare CPU on its own cannot serve the next request.
    let mut candidates = offers.iter()
        .filter(|(_, _, o)| matches!(o.state, State::Idle | State::Waiting)).count();
    for (_, _, offer) in offers {
        if room < MIN_READERS { break; }
        if offer.state == State::Waiting {
            let teams = candidates.min(room / MIN_READERS);
            offer.grant(pool, width, room - (teams - 1) * MIN_READERS, now);
            room -= offer.reserved();
            candidates -= 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    struct TestPool(MachineLanePool);

    impl TestPool {
        fn new(case: &str) -> Self {
            let path = std::env::temp_dir().join(format!("leap-loan-{}-{case}", std::process::id()));
            Self(MachineLanePool::open(path, 8, 8, 32 << 30))
        }
    }

    impl Drop for TestPool {
        fn drop(&mut self) { fs::remove_dir_all(&self.0.dir).unwrap(); }
    }

    fn capacity(now: Instant) -> Capacity {
        Capacity { width: 8, busy: 2, exiting: 0, ready: 0, steady: true, headroom: Some(u64::MAX), now }
    }

    fn request() -> (Offer, Loan) {
        let (mut offer, mut child) = Offer::pair().unwrap();
        assert_eq!(child.request(), None);
        offer.update();
        assert_eq!(offer.state, State::Waiting);
        (offer, child)
    }

    #[test]
    fn registered_edits_observe_peer_and_memory_pressure() {
        let dir = std::env::temp_dir().join(format!("leap-standalone-{}", std::process::id()));
        let open = || MachineLanePool::open(dir.clone(), 8, 8, 32 << 30);
        let mut edit = Standalone::new(open(), 4, 1);
        let now = Instant::now();
        assert_eq!(edit.acquire(now, super::super::ADMISSION_MARGIN + READER_RESERVE), 0);
        assert_eq!(edit.acquire(now, u64::MAX), 2);
        assert!(!edit.recalled(now, || panic!("duplicate poll")));
        assert!(edit.recalled(now + POOL_BUILD_POLL, || 0));
        let mut peer = open();
        assert!(edit.recalled(now + 2 * POOL_BUILD_POLL, || u64::MAX));
        let mut loan = Loan { state: State::Active(2), source: Source::Standalone(edit) };
        loan.release();
        let others: Vec<_> = (0..4).map_while(|_| peer.try_acquire_slot(4)).collect();
        assert_eq!(others.len(), 3);
        drop(loan);
        assert!(peer.try_acquire_slot(4).is_some());
        drop((others, peer));
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn an_explicit_single_lane_edit_registers_but_never_borrows() {
        let mut test = TestPool::new("one");
        let now = Instant::now();
        let mut edit = Standalone::new(MachineLanePool::open(test.0.dir.clone(), 1, 8, 32 << 30), 1, 1);
        assert!(edit.frontend.is_some());
        assert_eq!(edit.acquire(now, u64::MAX), 0);
        assert_eq!(test.0.active_builds(now), 2);
        drop(edit);
        assert_eq!(test.0.active_builds(now + POOL_BUILD_POLL), 1);
    }

    #[test]
    fn transient_slack_delays_grants_but_never_recall() {
        let test = TestPool::new("transient");
        let (mut offer, mut child) = request();
        let cap = capacity(Instant::now());
        let mut tick = |capacity| schedule(&test.0, capacity, vec![(3, 5, &mut offer)]);
        tick(Capacity { steady: false, ..cap });
        assert!(!child.recalled(true));
        assert_eq!(child.request(), None);
        tick(cap);
        assert!(!child.recalled(true));
        assert_eq!(child.request(), Some(3));
        tick(Capacity { steady: false, ready: 2, ..cap });
        assert!(child.recalled(true));
    }

    #[test]
    fn exiting_frontends_and_their_replacements_share_a_reservation() {
        let test = TestPool::new("leaving");
        let (mut offer, mut child) = request();
        let cap = Capacity { busy: 5, width: 16, ..capacity(Instant::now()) };
        let mut tick = |capacity| schedule(&test.0, capacity, vec![(3, 5, &mut offer)]);
        tick(cap);
        assert!(!child.recalled(true));
        assert_eq!(child.request(), Some(3));
        tick(Capacity { busy: 10, exiting: 5, ready: 4, ..cap });
        assert!(!child.recalled(true));
        tick(Capacity { busy: 10, exiting: 5, ready: 5, ..cap });
        assert!(child.recalled(true));
    }

    #[test]
    fn successive_requests_can_use_all_four_spare_cpus() {
        let test = TestPool::new("share");
        let (mut first, mut a) = request();
        let (mut second, mut b) = Offer::pair().unwrap();
        let cap = Capacity { busy: 4, ..capacity(Instant::now()) };
        let assign = |first: &mut Offer, second: &mut Offer| {
            schedule(&test.0, cap, vec![(3, 5, first), (5, 6, second)]);
        };
        assign(&mut first, &mut second);
        assert!(!a.recalled(true));
        assert_eq!(a.request(), Some(2));
        assert_eq!(second.reserved(), 0);
        assert_eq!(b.request(), None);
        second.update();
        assign(&mut first, &mut second);
        assert!(!b.recalled(true));
        assert_eq!(b.request(), Some(2));
        assert_eq!(first.reserved() + second.reserved(), 4);
    }

    #[test]
    fn two_proving_lanes_return_capacity_as_the_graph_widens() {
        let test = TestPool::new("widen");
        let (mut first, mut a) = request();
        let (mut second, mut b) = request();
        let now = Instant::now();
        let checkers = super::super::kernel_share(16, 2, true);
        let cap = Capacity { width: 16, busy: 2 * (1 + checkers), ..capacity(now) };
        let schedule_pair = |ready, x: &mut Offer, y: &mut Offer| {
            schedule(&test.0, Capacity { ready, ..cap }, vec![(3, 5, y), (5, 6, x)]);
        };
        schedule_pair(0, &mut first, &mut second);
        assert!(!a.recalled(true) && !b.recalled(true));
        assert_eq!((a.request(), b.request()), (Some(3), Some(3)));
        schedule_pair(1, &mut first, &mut second);
        assert!(!a.recalled(true) && b.recalled(true));
        assert_eq!(first.reserved() + second.reserved(), 6);
        b.release();
        second.update();
        assert_eq!(first.reserved() + second.reserved(), 3);
        schedule_pair(2, &mut first, &mut second);
        assert!(a.recalled(true));
        a.release();
        first.update();
        assert_eq!(first.reserved() + second.reserved(), 0);
    }

    #[test]
    fn an_oom_during_an_edit_reclaims_readers_and_prevents_reopening() {
        let test = TestPool::new("oom");
        let events = test.0.dir.join("memory.events");
        fs::write(&events, "oom_kill 4\n").unwrap();
        let now = Instant::now();
        let path = test.0.dir.join("standalone");
        let mut edit = Standalone::new(MachineLanePool::open(path, 8, 8, 32 << 30), 8, 4);
        edit.oom = super::super::OomTracker::from_path(events.clone());
        assert_eq!(edit.acquire(now, u64::MAX), 3);
        fs::write(&events, "oom_kill 5\n").unwrap();
        assert!(edit.recalled(now + POOL_BUILD_POLL, || u64::MAX));
        let mut loan = Loan { state: State::Active(3), source: Source::Standalone(edit) };
        loan.release();
        let Source::Standalone(edit) = &mut loan.source else { unreachable!() };
        assert!(edit.readers.is_empty());
        assert_eq!(edit.acquire(now + 2 * POOL_BUILD_POLL, u64::MAX), 0);
    }

    #[test]
    fn an_unread_grant_followed_by_recall_never_starts_workers() {
        let mut test = TestPool::new("late");
        let (mut offer, mut child) = request();
        let now = Instant::now();
        schedule(&test.0, capacity(now), vec![(99, 1, &mut offer)]);
        assert_eq!(offer.reserved(), 3);
        schedule(&test.0, Capacity { ready: 8, ..capacity(now) }, vec![(99, 1, &mut offer)]);
        assert_eq!(offer.state, State::Recalling);
        assert!(child.recalled(true));
        assert_eq!(child.request(), Some(0));
        let held: Vec<_> = (0..8).map_while(|_| test.0.try_acquire_slot(8)).collect();
        assert_eq!(held.len(), 5);
        child.release();
        offer.update();
        assert_eq!(offer.reserved(), 0);
        assert!(offer.fd().is_none());
        assert_eq!((0..8).map_while(|_| test.0.try_acquire_slot(8)).collect::<Vec<_>>().len(), 3);
    }

    #[test]
    fn reserves_memory_once_then_decays_alongside_fork_reservations() {
        let test = TestPool::new("memory");
        let (mut first, mut a) = request();
        let (mut second, _b) = request();
        let admission = AdmissionController::new(8);
        let now = Instant::now();
        let headroom = Some(3 * READER_RESERVE);
        schedule(&test.0, Capacity { headroom, ..capacity(now) }, vec![(1, 2, &mut second), (2, 1, &mut first)]);
        assert_eq!((first.reserved(), second.reserved()), (3, 0));
        assert_eq!(first.reserve(now, &admission), 3 * READER_RESERVE);
        let half = first.reserve(now + admission.ramp_window / 2, &admission);
        assert!(0 < half && half < 3 * READER_RESERVE);
        assert_eq!(first.reserve(now + admission.ramp_window, &admission), 0);
        schedule(&test.0, Capacity { headroom: Some(0), ..capacity(now) }, vec![(2, 1, &mut first), (1, 2, &mut second)]);
        assert!(!a.recalled(true));
        assert_eq!(a.request(), Some(3));
        schedule(&test.0, Capacity { headroom: None, ..capacity(now) }, vec![(2, 1, &mut first)]);
        assert!(a.recalled(true));
        assert_eq!(first.reserved(), 3);
        a.release();
        first.update();
        assert_eq!(first.reserve(now, &admission), 0);
    }

    #[test]
    fn occupied_cores_ready_modules_and_recovery_preempt_readers() {
        let test = TestPool::new("cpu");
        let (mut offer, mut child) = request();
        let now = Instant::now();
        for cap in [Capacity { ready: 1, ..capacity(now) }, Capacity { busy: 7, ..capacity(now) }] {
            schedule(&test.0, cap, vec![(500, 1, &mut offer)]);
            assert_eq!(offer.reserved(), 0);
        }
        schedule(&test.0, Capacity { width: 4, ..capacity(now) }, vec![(500, 1, &mut offer)]);
        assert_eq!(offer.reserved(), 2);
        assert!(!child.recalled(true));
        assert_eq!(child.request(), Some(2));
        // A killed sibling disables all lending, even after retries.
        schedule(&test.0, Capacity { width: 0, ..capacity(now) }, vec![(500, 1, &mut offer)]);
        assert!(child.recalled(true));
        assert_eq!(offer.reserved(), 2);
        drop(child);
        offer.update();
        assert_eq!(offer.reserved(), 0);
    }

    #[test]
    fn disconnect_keeps_the_charge_until_reap() {
        let mut test = TestPool::new("crash");
        let (mut offer, mut child) = request();
        schedule(&test.0, capacity(Instant::now()), vec![(1, 1, &mut offer)]);
        assert!(offer.granted());
        // Socket shutdown without an acknowledgement, as on abrupt exit.
        let Source::Supervisor(socket) = &mut child.source else { unreachable!() };
        socket.shutdown(std::net::Shutdown::Both).unwrap();
        offer.update();
        assert_eq!(offer.fd(), None);
        assert_eq!(offer.reserved(), 3);
        assert!(child.recalled(true));
        let held: Vec<_> = (0..8).map_while(|_| test.0.try_acquire_slot(8)).collect();
        assert_eq!(held.len(), 5);
        drop(offer);
        assert!(test.0.try_acquire_slot(8).is_some());
    }

    #[test]
    fn a_disconnected_reader_cannot_delay_a_ready_module_when_another_can_yield() {
        let test = TestPool::new("other");
        let (mut lost, a) = request();
        let (mut live, mut b) = request();
        let cap = Capacity { width: 16, busy: 10, ..capacity(Instant::now()) };
        schedule(&test.0, cap, vec![(3, 0, &mut lost), (5, 1, &mut live)]);
        assert_eq!(lost.reserved() + live.reserved(), 6);
        let Source::Supervisor(socket) = &a.source else { unreachable!() };
        socket.shutdown(std::net::Shutdown::Both).unwrap();
        lost.update();
        assert!(!b.recalled(true));
        schedule(&test.0, Capacity { ready: 1, ..cap },
            vec![(3, 0, &mut lost), (5, 1, &mut live)]);
        assert!(b.recalled(true));
        b.release();
        live.update();
        assert_eq!(lost.reserved() + live.reserved(), 3);
    }

    #[test]
    fn closing_inherited_descriptors_preserves_the_supervisors_slot_locks() {
        let test = TestPool::new("inherited");
        let (mut owner, _lane) = request();
        schedule(&test.0, capacity(Instant::now()), vec![(1, 1, &mut owner)]);
        assert_eq!(owner.reserved(), 3);
        // A fork duplicates the open file descriptions just as try_clone
        // does. The child must close them without an explicit unlock.
        let mut inherited = Offer {
            socket: owner.socket.try_clone().unwrap(),
            state: owner.state,
            slots: owner.slots.iter().map(|slot| {
                PoolSlot(Some(slot.0.as_ref().unwrap().try_clone().unwrap()))
            }).collect(),
            granted: owner.granted,
        };
        inherited.disarm();
        drop(inherited);
        for i in 5..8 { assert!(PoolSlot::try_at(&test.0.dir, i).is_none()); }
        drop(owner);
        for i in 5..8 { assert!(PoolSlot::try_at(&test.0.dir, i).is_some()); }
    }

    #[test]
    fn closed_streams_cannot_release_another_process_s_loan() {
        let test = TestPool::new("stale");
        let (mut old, mut previous) = request();
        let (mut next, _child) = request();
        previous.release();
        schedule(&test.0, capacity(Instant::now()), vec![(1, 9, &mut next)]);
        old.update();
        next.update();
        assert_eq!(next.reserved(), 3);
        assert_eq!(old.reserved(), 0);
    }
}
