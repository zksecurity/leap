//! Optional instrumentation for reproducing a deep-recursion failure.
//! Compiled out of ordinary builds; it never authorizes acceptance.
use std::cell::RefCell;
thread_local! {
    static CALLS: RefCell<Vec<(&'static str, u32)>> = const { RefCell::new(Vec::new()) };
}
pub(crate) struct Guard;
impl Drop for Guard {
    fn drop(&mut self) {
        CALLS.with(|calls| {
            calls.borrow_mut().pop();
        });
    }
}
pub(crate) fn enter(operation: &'static str, expression: u32) -> Guard {
    let limit = std::env::var("KERNEL_STACK_LIMIT")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(5000);
    let deep = CALLS.with(|calls| {
        let mut calls = calls.borrow_mut();
        calls.push((operation, expression));
        if calls.len() > limit {
            eprintln!(
                "deep recursion: {:?}",
                &calls[calls.len().saturating_sub(64)..]
            );
            true
        } else {
            false
        }
    });
    if deep {
        eprintln!("{}", std::backtrace::Backtrace::force_capture());
        panic!("diagnostic recursion limit");
    }
    Guard
}

/// Eligible owner inserts into a leased interner, which went to the tail: while a fork still held the base, and after
/// the last fork had gone but before its lease was retired (the routing the lease changed).
static HELD_INSERTS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static RELEASED_INSERTS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
/// Tail entries the freezes of public owners folded into their bases.
static MERGED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

pub(crate) fn leased_insert(physically_held: bool) {
    let counter = if physically_held { &HELD_INSERTS } else { &RELEASED_INSERTS };
    counter.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
}

pub(crate) fn merged(entries: usize) {
    MERGED.fetch_add(entries as u64, std::sync::atomic::Ordering::Relaxed);
}

/// The lease counts so far: held inserts, released inserts, merged entries.
pub(crate) fn lease_counts() -> (u64, u64, u64) {
    let load = |c: &std::sync::atomic::AtomicU64| c.load(std::sync::atomic::Ordering::Relaxed);
    (load(&HELD_INSERTS), load(&RELEASED_INSERTS), load(&MERGED))
}
