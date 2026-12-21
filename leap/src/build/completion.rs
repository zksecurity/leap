//! Command completions are published in source order. The kernel checks their
//! declarations in that order while the next commands elaborate.
#![forbid(unsafe_code)]

use crate::kernel::worker::{BuildKernel, CHECK_WINDOW, CheckId};
use std::collections::VecDeque;

struct Pending<T> {
    through: CheckId,
    heap_start: usize,
    command: T,
}

pub(super) struct CommandQueue<T> {
    pending: VecDeque<Pending<T>>,
}

impl<T> Default for CommandQueue<T> {
    fn default() -> Self { Self { pending: VecDeque::new() } }
}

impl<T> CommandQueue<T> {
    pub(super) fn is_empty(&self) -> bool { self.pending.is_empty() }

    pub(super) fn front(&self) -> Option<&T> { self.pending.front().map(|p| &p.command) }

    /// The new command has been parsed, so its overlap requirements are
    /// known while its predecessor is still the live command version.
    pub(super) fn last_mut(&mut self) -> Option<&mut T> { self.pending.back_mut().map(|p| &mut p.command) }

    pub(super) fn clear(&mut self) { self.pending.clear(); }

    pub(super) fn push(&mut self, kernel: Option<&BuildKernel>, heap_start: usize, command: T) {
        let through = kernel.map_or_else(CheckId::default, BuildKernel::submitted);
        self.pending.push_back(Pending { through, heap_start, command });
    }

    /// Release completed prefixes promptly and bound how far elaboration can run ahead.
    /// A large command can dominate several small ones. Use the allocator's constant-time
    /// reserved-byte counter to bound growth without walking the retained Lean trees.
    pub(super) fn pop_due(&mut self, kernel: Option<&BuildKernel>, barrier: bool) -> Option<(CheckId, T)> {
        const WINDOW_GROWTH: usize = 4 << 20;
        let head = self.pending.front()?;
        if !barrier && self.pending.len() < CHECK_WINDOW
            && kernel.is_some_and(|k| !k.completed(head.through))
            && lean_rt::obj::small_object_reserved().saturating_sub(head.heap_start) < WINDOW_GROWTH
        {
            return None;
        }
        self.pending.pop_front().map(|p| (p.through, p.command))
    }
}

/// Opening a reader links the module's imports and publishes their first
/// extension versions. A small or mostly serial file rarely recovers that
/// cost. Estimate work from the source span of commands with independent
/// tasks. A kernel reply arriving during info conversion must not affect
/// the decision.
#[derive(Default)]
pub(super) struct ReaderAdmission {
    local: usize,
    admitted: bool,
    pub(super) attempts: Attempts,
}

impl ReaderAdmission {
    pub(super) fn observe(&mut self, work: usize) {
        self.local += work;
    }

    /// Require a substantial eligible prefix and at least as much
    /// projected work in the rest of the module.
    pub(super) fn worth_starting(&self, consumed: usize, total: usize) -> bool {
        if self.admitted { return true; }
        const WORK: usize = 32 << 10;
        self.local >= WORK && consumed != 0
            && self.local as u128 * total.saturating_sub(consumed) as u128 >= WORK as u128 * consumed as u128
    }

    pub(super) fn admit(&mut self, consumed: usize, total: usize) -> bool {
        self.admitted = self.worth_starting(consumed, total);
        self.admitted
    }

}

/// Logical publication stays in source order at the same distance
/// from the signature on all executors.
pub(super) const PROOF_WINDOW: usize = 4;

/// Estimate the work two readers (the smallest loan) could overlap in
/// this file. Only a run of independent theorem bodies can overlap.
#[derive(Default)]
pub(super) struct ProofAdmission {
    bodies: usize,
    next_command: usize,
    outstanding: usize,
    publish_at: usize,
    overlaps: usize,
    overlap: usize,
    largest: usize,
    lend_until: usize,
    pub(super) attempts: Attempts,
}

impl ProofAdmission {
    pub(super) fn observe(&mut self, command: usize, nodes: usize) {
        // At the next free reader, the other reader has 'outstanding'
        // work left. A short proof can still leave room alongside a long
        // one. A barrier or publication of that long proof ends the overlap.
        if command != self.next_command || command >= self.publish_at || nodes == 0 {
            self.outstanding = 0;
        }
        // Discount per-job projection and collection. Limit the influence
        // of a single tactic on the estimated density of the remaining file.
        const TRANSPORT: usize = 512;
        const CAP: usize = 64 << 10;
        let work = nodes.min(CAP).saturating_sub(TRANSPORT);
        let useful = work.min(self.outstanding);
        if work > self.outstanding { self.publish_at = command + PROOF_WINDOW; }
        self.outstanding = work.abs_diff(self.outstanding);
        self.overlaps += usize::from(useful > 0);
        self.overlap += useful;
        self.largest = self.largest.max(useful);
        self.bodies += 1;
        self.next_command = command + 1;
    }

    /// Decide once from completed inline bodies. Exclude the largest
    /// overlap. Require twice the opening cost so a supervisor can reply
    /// after more commands run. Once proofs detach, the sample ends:
    /// keep its measured density fixed while the remaining span shrinks.
    pub(super) fn admit(&mut self, consumed: usize, total: usize) -> bool {
        const OPEN: u128 = 1 << 19;
        if self.overlaps < 16 || self.overlaps * 4 < self.bodies || consumed == 0 { return false; }
        let useful = (self.overlap - self.largest) as u128;
        let remaining = total.saturating_sub(consumed) as u128;
        if useful * remaining < 2 * OPEN * consumed as u128 { return false; }
        self.lend_until = total - (OPEN * consumed as u128).div_ceil(useful) as usize;
        true
    }

    pub(super) fn can_open(&self, consumed: usize) -> bool {
        self.lend_until != 0 && consumed <= self.lend_until
    }
}

#[derive(Default)]
pub(super) struct Attempts {
    retry: usize,
    skipped: usize,
}

impl Attempts {
    /// An owner-only resource can persist across many commands. Grow the
    /// interval between probes until a version can be read independently.
    pub(super) fn probe(&mut self) -> bool {
        if self.skipped == self.retry { return true; }
        self.skipped += 1;
        false
    }

    pub(super) fn published(&mut self, accepted: bool) {
        self.skipped = 0;
        self.retry = if accepted { 0 } else { self.retry.saturating_mul(2).max(1) };
    }
}

/// Budget every private heap, including ones whose first job has not
/// started. Keep at least one source lane's working set in reserve.
pub(super) const READER_RESERVE: u64 = 256 << 20;
pub(super) const READERS_PER_MODULE: usize = 3;

/// Test overrides exercise inline elaboration, detached owner execution
/// and exact reader widths. Ordinary builds request spare capacity.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ProofMode {
    Auto,
    Local,
    Fixed(usize),
}

impl ProofMode {
    pub(super) fn configured() -> Self {
        match std::env::var("LEAP_TEST_PROOF_WORKERS").as_deref() {
            Ok("auto") => Self::Auto,
            Ok("local") => Self::Local,
            Ok(n) => Self::Fixed(n.parse().expect("LEAP_TEST_PROOF_WORKERS is auto, local or a reader count")),
            // The linter and compiler tests can force just the ordered reader.
            Err(_) if std::env::var_os("LEAP_TEST_LINT_MODE").is_some() => Self::Fixed(0),
            Err(_) => Self::Auto,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn opening_a_reader_needs_work_on_both_sides_of_the_boundary() {
        let mut admission = ReaderAdmission::default();
        admission.observe(1024);
        assert!(!admission.admit(1024, 1 << 20));
        admission.observe(32 << 10);
        assert!(!admission.admit(100_000, 101_000));
        let mut long = ReaderAdmission::default();
        long.observe(64 << 10);
        assert!(long.admit(80_000, 200_000));
        assert!(long.admit(199_999, 200_000));
    }

    #[test]
    fn proof_admission_retries_while_enough_work_remains() {
        let mut a = ProofAdmission::default();
        for k in 0..31 { a.observe(k, 8192); }
        assert!(!a.admit(1000, 16000));
        a.observe(31, 8192);
        assert!(a.admit(1000, 16000));
        assert!(a.can_open(1000));
        assert!(a.can_open(2400));
        assert!(!a.can_open(15999));
    }

    #[test]
    fn a_grant_is_still_useful_a_command_after_crossing_the_threshold() {
        let mut a = ProofAdmission::default();
        for k in 0..32 { a.observe(k, 4608); }
        // Fifteen retained pairs of 4096. At this exact density a
        // one-byte advance would invalidate a fresh sample.
        assert!(a.admit(15, 271));
        assert!(a.can_open(16));
        assert!(a.can_open(143));
        assert!(!a.can_open(144));
    }

    #[test]
    fn large_isolated_bodies_and_one_expensive_pair_do_not_open_a_pool() {
        let mut a = ProofAdmission::default();
        for i in 0..256 { a.observe(2 * i, 1 << 22); }
        assert!(!a.admit(1000, 1 << 20));
        let mut a = ProofAdmission::default();
        for i in 0..256 { a.observe(i, if i % PROOF_WINDOW == 0 { 1 << 22 } else { 128 }); }
        assert!(!a.admit(1000, 1 << 20));
        let mut a = ProofAdmission::default();
        for i in 0..34 { a.observe(i, if i < 2 { 1 << 22 } else { 513 }); }
        assert!(!a.admit(1000, 1 << 20));
    }

    #[test]
    fn estimated_overlap_matches_two_readers_with_ordered_publication() {
        // Compare the constant-space estimate with a clock for each
        // reader and a completion time for each pending command.
        for mut code in 0..4usize.pow(8) {
            let mut a = ProofAdmission::default();
            let mut free = [0; 2];
            let mut finished = [0; 8];
            let mut serial = 0;
            for k in 0..finished.len() {
                let nodes = [0, 128, 1536, 8704][code % 4];
                code /= 4;
                a.observe(k, nodes);
                let mut start = free[0];
                if k >= PROOF_WINDOW { start = start.max(finished[k - PROOF_WINDOW]); }
                if nodes == 0 { start = free[1]; }
                let work = nodes.saturating_sub(512);
                serial += work;
                finished[k] = start + work;
                free[0] = finished[k];
                free.sort_unstable();
                assert_eq!(a.overlap, serial - free[1]);
            }
        }
    }

    #[test]
    fn repeated_unpublishable_versions_back_off_until_the_next_success() {
        let mut admission = Attempts::default();
        for delay in [1, 2, 4, 8] {
            assert!(admission.probe());
            admission.published(false);
            for _ in 0..delay { assert!(!admission.probe()); }
        }
        assert!(admission.probe());
        admission.published(true);
        assert!(admission.probe());
    }
}
