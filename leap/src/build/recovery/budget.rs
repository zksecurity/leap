//! Lend unused source slots to work inside a module. A supervisor holds
//! the machine locks for its children. A standalone file owns its slots.
//! The frontend continues while a request is pending and returns the
//! slots after joining its readers.
#![forbid(unsafe_code)]

use super::{MachineLanePool, POOL_BUILD_POLL, PoolSlot};
use super::super::completion::{reader_budget, READERS_PER_MODULE};
use std::io::ErrorKind;
use std::os::unix::net::UnixDatagram;
use std::time::Instant;

// Each direction sends at most two one-byte datagrams per fork. A lane
// requests a pool once and acknowledges release once. The supervisor
// grants a width and can recall it at a later command boundary.
const RELEASE: u8 = 0;
const REQUEST: u8 = 1;

fn receive(socket: &UnixDatagram) -> Option<u8> {
    let mut byte = [0];
    loop {
        match socket.recv(&mut byte) {
            Ok(1) => return Some(byte[0]),
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(e) if e.kind() == ErrorKind::WouldBlock => return None,
            _ => return None,
        }
    }
}

#[derive(Default, Debug, PartialEq, Eq)]
enum State {
    #[default]
    Idle,
    Waiting,
    Active(usize),
    Released,
}

static LANE: std::sync::Mutex<Option<Loan>> = std::sync::Mutex::new(None);

pub(in crate::build) struct Loan {
    source: Source,
    state: State,
}

enum Source {
    Supervisor(UnixDatagram),
    Standalone { width: usize, holding: Option<Reservation> },
}

/// An edit with just one file to build has no supervisor. Include its
/// source lane in the machine-wide budget when it asks for readers.
struct Reservation {
    slots: Vec<PoolSlot>,
    pool: MachineLanePool,
}

impl Reservation {
    fn acquire(mut pool: MachineLanePool, width: usize, available: u64) -> Option<Self> {
        if pool.build_lock.is_none() || pool.active_builds(Instant::now()) > 1 { return None; }
        let count = reader_budget(width, available).min(READERS_PER_MODULE);
        if count < 2 { return None; }
        let slots: Vec<_> = (0..=count).map_while(|_| pool.try_acquire_slot(width)).collect();
        (slots.len() >= 3).then_some(Self { slots, pool })
    }

    fn width(&self) -> usize { self.slots.len() - 1 }

    fn recalled(&mut self, now: Instant, available: impl FnOnce() -> u64) -> bool {
        // Poll peer registrations and memory together, off the hot path
        // of a command in the middle of a long series of proofs.
        if self.pool.cached_builds.is_some_and(|(at, _)| now.duration_since(at) < POOL_BUILD_POLL) {
            return false;
        }
        self.pool.active_builds(now) > 1 || reader_budget(self.pool.cores, available()) < self.width()
    }
}

impl Loan {
    pub(super) fn install(self) {
        *LANE.lock().unwrap() = Some(self);
    }

    pub(in crate::build) fn take() -> Option<Self> {
        if super::in_lane() {
            LANE.lock().unwrap().take()
        } else {
            let width = super::task_width(std::thread::available_parallelism().map_or(1, |n| n.get()));
            (width >= 3).then_some(Self { source: Source::Standalone { width, holding: None }, state: State::Idle })
        }
    }

    /// The frontend never waits for a slot. The next command can use an
    /// offer if there is still enough work to justify opening a pool.
    pub(in crate::build) fn request(&mut self) -> Option<usize> {
        if self.state == State::Idle {
            match &mut self.source {
                Source::Supervisor(socket) => {
                    self.state = if socket.send(&[REQUEST]).is_ok() { State::Waiting } else { State::Released };
                }
                Source::Standalone { width, holding } => {
                    let width = *width;
                    let dir = crate::elab::lean_meta::cache_dir().join("lane-slots");
                    let pool = MachineLanePool::open(dir, width, width, super::super::checkpoint::total_memory());
                    let Some(reservation) = Reservation::acquire(pool, width, super::super::checkpoint::available_memory()) else {
                        return Some(0);
                    };
                    self.state = State::Active(reservation.width());
                    *holding = Some(reservation);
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
        if self.state == State::Idle { return false; }
        if !needed { return true; }
        match &mut self.source {
            Source::Supervisor(socket) => {
                while let Some(width) = receive(socket) {
                    if width < 2 { self.state = State::Released; break; }
                    self.state = State::Active(width as usize);
                }
                self.state == State::Released
            }
            Source::Standalone { holding: Some(held), .. } => held.recalled(Instant::now(), super::super::checkpoint::available_memory),
            Source::Standalone { holding: None, .. } => false,
        }
    }
}

impl Drop for Loan {
    fn drop(&mut self) {
        if self.state != State::Idle && let Source::Supervisor(socket) = &self.source {
            let _ = socket.send(&[RELEASE]);
        }
    }
}

/// A recalled loan still holds its locks until the reader threads exit
/// and the lane acknowledges, or the lane process itself is reaped.
pub(super) struct Offer {
    socket: UnixDatagram,
    state: State,
    slots: Vec<PoolSlot>,
}

impl Offer {
    pub(super) fn pair() -> (Self, Loan) {
        let (parent, child) = UnixDatagram::pair().expect("a lane's work budget");
        parent.set_nonblocking(true).expect("nonblocking work requests");
        child.set_nonblocking(true).expect("nonblocking work offers");
        let offer = Self { socket: parent, state: State::Idle, slots: Vec::new() };
        (offer, Loan { source: Source::Supervisor(child), state: State::Idle })
    }

    pub(super) fn reserved(&self) -> usize { self.slots.len() }

    pub(super) fn pending(&self) -> bool {
        matches!(self.state, State::Waiting | State::Active(_))
    }

    pub(super) fn fd(&self) -> std::os::fd::RawFd {
        std::os::fd::AsRawFd::as_raw_fd(&self.socket)
    }

    pub(super) fn disarm(&mut self) {
        for slot in &mut self.slots { slot.disarm(); }
    }

    pub(super) fn update(&mut self) {
        while let Some(message) = receive(&self.socket) {
            if message == REQUEST && self.state == State::Idle {
                self.state = State::Waiting;
            } else {
                self.slots.clear();
                self.state = State::Released;
                break;
            }
        }
    }

    fn grant(&mut self, pool: &mut MachineLanePool, limit: usize, count: usize) {
        debug_assert_eq!(self.state, State::Waiting);
        // Source lanes may be limited to a narrower prefix by memory.
        // Leave that prefix free while higher slots are unoccupied.
        self.slots = (0..limit.min(pool.max_slots)).rev()
            .filter_map(|idx| PoolSlot::try_at(&pool.dir, idx))
            .take(count.min(READERS_PER_MODULE)).collect();
        let n = self.slots.len();
        if n < 2 || self.socket.send(&[n as u8]).is_err() {
            self.slots.clear();
            return;
        }
        self.state = State::Active(n);
    }

    fn recall(&mut self) {
        if self.socket.send(&[RELEASE]).is_ok() {
            self.state = State::Released;
        }
    }
}

/// The source weights are the scheduler's estimates, including the
/// heaviest importer after each module. Spend spare slots on a chain
/// whose serial length can dominate the aggregate work per lane.
#[derive(Clone, Copy)]
pub(super) struct Work {
    pub(super) remaining: u64,
    pub(super) longest: u64,
    pub(super) ready: usize,
}

impl Work {
    fn critical(self, chain: u64, width: usize) -> bool {
        chain != 0 && chain.saturating_mul(width as u64) >= self.remaining
            && chain.saturating_add(chain / 32) >= self.longest
    }
}

pub(super) fn schedule(
    pool: &mut MachineLanePool, width: usize, available: u64, busy: usize, work: Work,
    mut offers: Vec<(u64, usize, &mut Offer)>,
) {
    // A burst of ready modules need not take a core off the longest
    // chain. Estimate how many lanes can finish all remaining work in
    // the time that chain takes. Keep every busy lane and give the
    // rest to modules when no reader can shorten the critical path.
    let mut sources = busy.saturating_add(work.ready);
    if work.longest != 0 && offers.iter().any(|(chain, _, o)| o.pending() && work.critical(*chain, width)) {
        sources = sources.min(busy.max(work.remaining.div_ceil(work.longest) as usize));
    }
    let mut room = width.saturating_sub(sources).min(reader_budget(width, available));
    if pool.build_lock.is_none() { room = 0; }
    offers.sort_unstable_by_key(|&(chain, k, _)| (std::cmp::Reverse(chain), k));
    for (_, _, offer) in &mut offers {
        if let State::Active(n) = offer.state {
            if n > room { offer.recall(); }
            else { room -= n; }
        }
    }
    // A recall is not itself a release. The same lock cannot fund a
    // second job until the first has been joined.
    if offers.iter().any(|(_, _, o)| o.state == State::Released && !o.slots.is_empty()) { return; }
    for (chain, _, offer) in offers {
        if room < 2 { break; }
        if offer.state == State::Waiting && work.critical(chain, width) {
            offer.grant(pool, width, room);
            room -= offer.reserved();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lend_only_when_the_chain_can_dominate_the_remaining_work() {
        let work = Work { remaining: 784, longest: 100, ready: 0 };
        assert!(!work.critical(100, 4));
        assert!(!work.critical(94, 16));
        assert!(work.critical(98, 8));
        assert!(work.critical(100, 8));
    }

    #[test]
    fn one_file_reserves_its_frontend_and_leaves_peers_room() {
        let dir = std::env::temp_dir().join(format!("leap-edit-budget-{}", std::process::id()));
        let open = || MachineLanePool::open(dir.clone(), 4, 4, 32 << 30);
        let mut held = Reservation::acquire(open(), 4, u64::MAX).unwrap();
        assert_eq!(held.width(), 3);
        assert!(held.pool.try_acquire_slot(4).is_none());
        let registered = held.pool.cached_builds.unwrap().0;
        assert!(!held.recalled(registered, || panic!("polled again")));
        assert!(held.recalled(registered + POOL_BUILD_POLL, || super::super::ADMISSION_MARGIN));
        let peer = open();
        held.pool.cached_builds = None;
        let mut job = Loan { state: State::Active(3), source: Source::Standalone { width: 4, holding: Some(held) } };
        assert!(job.recalled(true));
        drop(job);
        assert!(Reservation::acquire(open(), 4, u64::MAX).is_none());
        drop(peer);
        assert!(Reservation::acquire(open(), 4, super::super::ADMISSION_MARGIN).is_none());
        assert_eq!(Reservation::acquire(open(), 4, u64::MAX).unwrap().width(), 3);
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn unused_grants_and_recalls_return_their_slots_in_order() {
        let dir = std::env::temp_dir().join(format!("leap-late-grant-{}", std::process::id()));
        let mut pool = MachineLanePool::open(dir.clone(), 5, 5, 32 << 30);
        let owners = [pool.try_acquire_slot(5).unwrap(), pool.try_acquire_slot(5).unwrap()];
        let (mut first, mut a) = Offer::pair();
        let (mut second, mut b) = Offer::pair();
        let work = Work { remaining: 198, longest: 100, ready: 0 };
        assert_eq!(a.request(), None);
        assert_eq!(b.request(), None);
        first.update();
        second.update();
        let step = |pool: &mut MachineLanePool, first: &mut Offer, second: &mut Offer, available| {
            schedule(pool, 5, available, 2, work, vec![(98, 1, second), (100, 2, first)]);
        };
        step(&mut pool, &mut first, &mut second, u64::MAX);
        assert_eq!(first.slots.len(), 3);
        assert!(second.slots.is_empty());
        // The grant overtook the final eligible command.
        assert!(a.recalled(false));
        drop(a);
        first.update();
        step(&mut pool, &mut first, &mut second, u64::MAX);
        assert_eq!(second.slots.len(), 3);
        // Both grant and recall have arrived before the next command.
        step(&mut pool, &mut first, &mut second, 0);
        assert!(b.recalled(true));
        assert!(pool.try_acquire_slot(5).is_none());
        drop(b);
        second.update();
        assert!(second.slots.is_empty());
        assert_eq!((0..4).map_while(|_| pool.try_acquire_slot(5)).collect::<Vec<_>>().len(), 3);
        drop((owners, pool));
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_critical_module_keeps_its_readers_across_a_burst_of_ready_work() {
        let dir = std::env::temp_dir().join(format!("leap-work-share-{}", std::process::id()));
        let mut pool = MachineLanePool::open(dir.clone(), 5, 8, 32 << 30);
        let owner = pool.try_acquire_slot(5).unwrap();
        let (mut offer, mut child) = Offer::pair();
        assert_eq!(child.request(), None);
        offer.update();
        let work = Work { remaining: 470, longest: 100, ready: 20 };
        schedule(&mut pool, 8, u64::MAX, 1, work, vec![(98, 1, &mut offer)]);
        assert!(!child.recalled(true));
        assert_eq!(child.request(), Some(3));
        let peers: Vec<_> = (0..4).map(|_| pool.try_acquire_slot(5).unwrap()).collect();
        assert!(pool.try_acquire_slot(8).is_none());
        schedule(&mut pool, 8, u64::MAX, 5, work, vec![(98, 1, &mut offer)]);
        assert!(!child.recalled(true));
        // A drop in headroom recalls the threads before admitting a new lane.
        schedule(&mut pool, 8, super::super::ADMISSION_MARGIN, 5, work, vec![(98, 1, &mut offer)]);
        assert!(child.recalled(true));
        assert_eq!(offer.reserved(), 3);
        drop(child);
        offer.update();
        assert_eq!(offer.reserved(), 0);
        drop((owner, peers, pool));
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn memory_budgets_are_shared_across_grants_and_polls() {
        let dir = std::env::temp_dir().join(format!("leap-heap-budget-{}", std::process::id()));
        let mut pool = MachineLanePool::open(dir.clone(), 8, 8, 32 << 30);
        let (mut first, mut a) = Offer::pair();
        let (mut second, mut b) = Offer::pair();
        assert_eq!(a.request(), None);
        assert_eq!(b.request(), None);
        first.update();
        second.update();
        let work = Work { remaining: 200, longest: 100, ready: 0 };
        let available = super::super::ADMISSION_MARGIN + 4 * super::super::super::completion::READER_RESERVE;
        for _ in 0..2 {
            schedule(&mut pool, 8, available, 2, work, vec![(100, 1, &mut first), (100, 2, &mut second)]);
            assert_eq!(first.reserved(), 3);
            assert_eq!(second.reserved(), 0);
        }
        schedule(&mut pool, 8, u64::MAX, 2, work, vec![(100, 1, &mut first), (100, 2, &mut second)]);
        assert_eq!(second.reserved(), 3);
        drop((a, b, first, second, pool));
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_loan_returns_after_the_owner_joins_the_pool() {
        let dir = std::env::temp_dir().join(format!("leap-proof-loan-{}", std::process::id()));
        let mut pool = MachineLanePool::open(dir.clone(), 4, 8, 32 << 30);
        let owner = pool.try_acquire_slot(4).unwrap();
        let other = pool.try_acquire_slot(4).unwrap();
        let (mut offer, mut child) = Offer::pair();
        let mut work = Work { remaining: 200, longest: 100, ready: 0 };
        assert_eq!(child.request(), None);
        offer.update();
        schedule(&mut pool, 4, u64::MAX, 2, work, vec![(100, 1, &mut offer)]);
        assert!(!child.recalled(true));
        assert_eq!(child.request(), Some(2));
        assert!(pool.try_acquire_slot(4).is_none());
        work.ready = 1;
        schedule(&mut pool, 4, u64::MAX, 2, work, vec![(100, 1, &mut offer)]);
        assert!(!child.recalled(true));
        work.remaining = 300;
        schedule(&mut pool, 4, u64::MAX, 2, work, vec![(100, 1, &mut offer)]);
        assert!(child.recalled(true));
        assert!(pool.try_acquire_slot(4).is_none());
        drop(child);
        offer.update();
        let first = pool.try_acquire_slot(4).unwrap();
        let second = pool.try_acquire_slot(4).unwrap();
        drop((first, second, owner, other, pool));
        std::fs::remove_dir_all(dir).unwrap();
    }
}
