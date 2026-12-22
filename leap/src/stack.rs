//! The stack every command runs on, and the limit that turns recursion past it into the failure of
//! the declaration being elaborated rather than an abort of the process.
use std::cell::Cell;

/// The stack of the thread every command runs on, as leap-kernel's workers have.
pub const STACK_BYTES: usize = 1 << 30;
/// The stack an elaboration may use; the rest is headroom for the recursion between two checks.
const LIMIT: usize = STACK_BYTES - (128 << 20);

thread_local! {
    static BASE: Cell<usize> = const { Cell::new(0) };
    /// The thread's own stack's base, for when its own fiber runs again.
    static THREAD_BASE: Cell<usize> = const { Cell::new(0) };
    static EXCEEDED: Cell<bool> = const { Cell::new(false) };
}

fn here() -> usize {
    let x = 0u8;
    std::hint::black_box(&x) as *const u8 as usize
}

/// Install the same guard on the command owner and its readers.
pub fn spawn<T: Send + 'static>(builder: std::thread::Builder, f: impl FnOnce() -> T + Send + 'static) -> std::io::Result<std::thread::JoinHandle<T>> {
    builder.stack_size(STACK_BYTES).spawn(move || {
        let top = here();
        BASE.set(top);
        THREAD_BASE.set(top);
        f()
    })
}

/// Runs `f` on a thread with a `STACK_BYTES` stack, whose start is the base the limit counts from.
pub fn run<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    spawn(std::thread::Builder::new(), f)
        .expect("worker thread")
        .join()
        .unwrap_or_else(|_| std::process::exit(101))
}

/// Whether the stack is within the limit; past it, records that it was exceeded.
pub fn ok() -> bool {
    let base = BASE.with(|b| b.get());
    if base == 0 || base.saturating_sub(here()) <= LIMIT {
        return true;
    }
    EXCEEDED.with(|e| e.set(true));
    false
}

/// Whether the limit was exceeded since the last `take_exceeded`.
pub fn exceeded() -> bool {
    EXCEEDED.with(|e| e.get())
}

/// Whether the limit was exceeded since the last call, which clears the record.
pub fn take_exceeded() -> bool {
    EXCEEDED.with(|e| e.replace(false))
}

/// A demand can run inside another command. Attribute any overflow
/// to the demanded declaration without clearing its caller's failure.
pub fn isolated<T>(f: impl FnOnce() -> Result<T, String>) -> Result<T, String> {
    let caller = take_exceeded();
    let result = f();
    if EXCEEDED.replace(caller) { Err("declined: recursion depth".into()) } else { result }
}

/// Save the outgoing fiber's active budget, including a proof entered
/// inside a callback. A new task starts at the top of its own stack.
pub fn switch(top: Option<usize>) -> usize {
    BASE.replace(top.unwrap_or_else(|| THREAD_BASE.get()))
}

pub struct Budget(usize);

impl Drop for Budget {
    fn drop(&mut self) { BASE.set(self.0); }
}

/// Count from the same body entry on all executors, excluding the
/// different work to prepare or resume a command. Keep at least half
/// the usual headroom even if an enclosing command is already deep.
#[must_use]
pub fn proof_budget() -> Budget {
    let base = BASE.get();
    let start = here();
    if base != 0 && base.saturating_sub(start) < (STACK_BYTES - LIMIT) / 2 {
        BASE.set(start);
    }
    Budget(base)
}

/// A proof demanded from another command can have a suspended Lean
/// caller, or be deep on a native stack. Give it its own stacks before
/// entering the saved command context.
pub fn on_owner<H: lean_rt::interp::Host, T>(rt: &mut lean_rt::interp::Rt<H>, f: impl FnOnce(&mut lean_rt::interp::Rt<H>) -> T) -> T {
    let thread = THREAD_BASE.get();
    if thread != 0 && BASE.get() == thread && thread.saturating_sub(here()) < (STACK_BYTES - LIMIT) / 2 && !rt.stack_in_use() {
        f(rt)
    } else {
        lean_rt::tasks::with_fresh_stack(rt, |rt| {
            let _restore = Budget(BASE.replace(here()));
            f(rt)
        })
    }
}
