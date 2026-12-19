//! Lean's task manager (`runtime/object.cpp`'s `task_manager`): tasks, promises, their dependents, waits,
//! cancellation, and the blocking primitives (sleep, mutexes, condition variables, blocking system calls).
//!
//! Every task runs on one OS thread. Shared tasks can be awaited and resolved by another runtime. An asynchronous task runs on a fiber of its own, a stack and a saved context, so that it can block
//! without stalling the others: a wait on a task without its value, a contended mutex, a condition variable, a sleep
//! or a blocking system call suspends the running fiber and runs another that can run, and when none can, runs the
//! event loop ([`crate::prims::uv`]), whose callbacks (timers, sockets, finished system calls) make fibers runnable
//! again. Dedicated tasks start immediately. Regular tasks start at the next scheduling point, highest priority
//! first and in arrival order within each priority.
//!
//! A `TASK` cell holds its result (null until resolved) and a scalar status. A failed task publishes
//! its error string as the result. The owning scheduler keeps the action, its source and host context.
//! An unobserved result stays local to its scheduler. Before a completed task crosses runtimes, its host value is
//! converted to a lasting one; a task already observed by another runtime converts its result before completion.
//! A pending task waiting on another is one of its dependents ([`Tasks::dependents`]); resolving a task
//! runs its `sync` dependents at once and queues the others, as stock's `resolve` does.
pub(crate) mod fiber;
mod sync;
mod blocking;

pub use blocking::{WorkReceiver, WorkSender, background_task, background_work, blocking};
pub(crate) use blocking::Completion;

use crate::interp::{Host, R, Rt, Trap, trap};
use crate::obj::*;
use crate::prims::sys::stored;
use crate::typed::Erased;
use std::collections::VecDeque;
use std::ffi::c_void;
use std::sync::{Condvar, LazyLock, Mutex};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

static COMPLETION_GENERATION: AtomicU64 = AtomicU64::new(0);
static COMPLETION_WAIT: LazyLock<(Mutex<()>, Condvar)> = LazyLock::new(|| (Mutex::new(()), Condvar::new()));
static NEXT_RUNTIME_ID: AtomicUsize = AtomicUsize::new(1);
/// Cross-runtime state tracked per process: live runtimes by identity, and active [`PublishedObj::new`] handoffs per
/// process ID (which may carry a pending promise to a thread whose runtime has not been created yet). A task or
/// handoff of another process (one a lane was forked from, whose threads the fork did not copy) completes in no thread
/// of this process.
#[derive(Default)]
struct SharedState {
    runtimes: rustc_hash::FxHashMap<usize, u32>,
    in_transit: rustc_hash::FxHashMap<u32, usize>,
}

static SHARED_STATE: LazyLock<Mutex<SharedState>> = LazyLock::new(Default::default);

pub(crate) fn transit_enter(pid: u32) {
    *SHARED_STATE.lock().unwrap().in_transit.entry(pid).or_insert(0) += 1;
}

pub(crate) fn transit_leave(pid: u32) {
    {
        let mut state = SHARED_STATE.lock().unwrap();
        if let Some(count) = state.in_transit.get_mut(&pid) {
            *count -= 1;
            if *count == 0 {
                state.in_transit.remove(&pid);
            }
        }
    }
    notify_shared_completion();
}

/// Wake schedulers that have a waiter or dependent of a task completed on another runtime.
pub fn notify_shared_completion() {
    let (waiting, changed) = &*COMPLETION_WAIT;
    let _guard = waiting.lock().unwrap();
    COMPLETION_GENERATION.fetch_add(1, Ordering::Release);
    changed.notify_all();
}

/// The host's own state of a task (see [`Host::switch_task`]).
#[derive(Default)]
pub struct HostState(pub Option<Box<dyn std::any::Any>>);

/// The runtime state a fiber runs with, kept here while it is suspended: the interpreter's frames and stack, the
/// heartbeat count, the standard streams (thread-local in stock) and the host's state.
struct Context {
    stack: crate::interp::Stack,
    frames: Vec<u32>,
    beats: u64,
    streams: [Option<Obj>; 3],
    host: HostState,
    // A native call can yield to an older call which then returns before it.
    // The callbacks must resume with the innermost call of their own fiber.
    native_rt: *mut (),
    native_cell_context: *const usize,
}

impl Context {
    fn new(stack: crate::interp::Stack) -> Context {
        Context {
            stack, frames: Vec::new(), beats: 0, streams: [None, None, None], host: HostState::default(),
            native_rt: std::ptr::null_mut(), native_cell_context: &ESCAPED_CONTEXT,
        }
    }
}

struct Fiber {
    /// Its machine stack; the first fiber is the thread itself.
    stack: Option<fiber::Stack>,
    sp: fiber::Sp,
    ctx: Context,
    /// Whether it waits to be woken.
    blocked: bool,
    /// Whether it is in [`Scheduler::runnable`].
    queued: bool,
    /// The event-loop notice of this fiber's background work, if it waits for one.
    io_request: Option<std::rc::Rc<std::cell::Cell<bool>>>,
    /// What it runs first, taking the runtime.
    start: Option<Box<dyn FnOnce(*mut c_void)>>,
    /// The task whose value this fiber computes, if it is not the original thread.
    task: Option<Obj>,
}

/// The fibers: the thread's own, then one per dedicated task that has not finished.
#[derive(Default)]
struct Scheduler {
    fibers: Vec<Option<Fiber>>,
    current: usize,
    /// The fibers that can run, in the order they became runnable, each once.
    runnable: VecDeque<usize>,
    /// Stacks of finished fibers, for new ones.
    pool: Vec<(fiber::Stack, crate::interp::Stack)>,
    /// A finished fiber, whose stacks go to the pool once another runs.
    finished: Option<usize>,
    /// A panic of a fiber, raised again in the fiber that runs next.
    panic: Option<Box<dyn std::any::Any + Send>>,
}

/// A pure result supplied by another executor. Only the owning runtime
/// touches the Lean values captured by the resolver.
struct Deferred {
    task: Obj,
    poll: Box<dyn Fn() -> Option<R<Obj>>>,
}

/// A queued callback can refer to runtime-local objects, including a
/// completed source whose value has never crossed a thread boundary.
/// Only the result cell is reachable from a Lean `Task` handle.
struct Action {
    kind: u8,
    source: Obj,
    function: Obj,
    priority: usize,
}

struct Scheduled {
    task: Obj,
    action: Action,
    host: HostState,
}

/// The task manager's state.
#[derive(Default)]
pub struct Tasks {
    id: usize,
    /// The tasks (owned) waiting on each pending task, by its address (with the source task kept alive).
    dependents: rustc_hash::FxHashMap<usize, (Obj, Vec<Scheduled>)>,
    /// Tasks that can start, owned by the scheduler.
    ready: [VecDeque<Scheduled>; DEDICATED],
    deferred: rustc_hash::FxHashMap<usize, Deferred>,
    /// Promise results published by the event loop. Their dependents can run once the callbacks return.
    event_completions: VecDeque<Obj>,
    /// The fibers waiting on each pending task, by its address (with the waited-on task kept alive).
    waiters: rustc_hash::FxHashMap<usize, (Obj, Vec<usize>)>,
    seen_completion: u64,
    /// The tasks `IO.cancel` cancelled (owned), by address.
    canceled: rustc_hash::FxHashMap<usize, Obj>,
    sched: Scheduler,
    pub(crate) sync: sync::Waits,
}

impl Tasks {
    pub(crate) fn new() -> Self {
        let mut tasks = Self::default();
        tasks.id = NEXT_RUNTIME_ID.fetch_add(1, Ordering::Relaxed);
        assert!(tasks.id <= MAX_RUNTIME_ID, "runtime identity exhausted");
        tasks.register_in_process();
        tasks
    }

    /// The one scheduler a forked lane retains can service tasks in that
    /// process. Other runtimes copied from the parent stay unreachable.
    pub fn register_in_process(&self) {
        SHARED_STATE.lock().unwrap().runtimes.insert(self.id, std::process::id());
    }

    /// Actions placed in a shared cell still belong to this scheduler.
    /// A private handle to an earlier proof does not require a join.
    pub fn has_published_work(&self) -> bool {
        fn observed(w: &Scheduled) -> bool { w.task.borrow().task_has_foreign_observer() }
        self.ready.iter().flatten().any(observed)
            || self.sched.fibers.iter().flatten().filter_map(|f| f.task.as_ref()).any(|t| t.borrow().task_has_foreign_observer())
            || self.deferred.values().any(|d| d.task.borrow().task_has_foreign_observer())
            || self.dependents.values().any(|(_, deps)| deps.iter().any(observed))
    }

    pub fn owner_id(&self) -> usize { self.id }
    pub(crate) fn current_fiber(&self) -> usize { self.sched.current }
    /// Discard queued tasks and suspended fibers whose elaboration context is ending.
    pub fn end_declaration(&mut self) {
        for queue in &mut self.ready { queue.clear(); }
        self.deferred.clear();
        self.event_completions.clear();
        let s = &mut self.sched;
        for (i, f) in s.fibers.iter_mut().enumerate() {
            if i != s.current && i != 0 && f.is_some() {
                // Its frames hold references that are never released: the fiber never runs again.
                let f = f.take().unwrap();
                if let Some(stack) = f.stack {
                    stack.release();
                    let mut interp = f.ctx.stack;
                    interp.release();
                    s.pool.push((stack, interp));
                }
            }
        }
        s.runnable.clear();
        self.waiters.clear();
        self.sync.clear();
        self.canceled.clear();
    }
}

// Fibers.

impl Scheduler {
    /// Queue fiber `f` to run, at the back or (`front`) the front, unless it is queued already.
    fn queue(&mut self, f: usize, front: bool) {
        let fb = self.fibers[f].as_mut().unwrap();
        if fb.queued {
            return;
        }
        fb.queued = true;
        if front { self.runnable.push_front(f) } else { self.runnable.push_back(f) }
    }
    /// The next fiber to run other than the running one.
    fn next(&mut self) -> Option<usize> {
        while let Some(f) = self.runnable.pop_front() {
            if let Some(fb) = self.fibers[f].as_mut() {
                fb.queued = false;
                if f != self.current {
                    return Some(f);
                }
            }
        }
        None
    }
}

/// The running fiber's index, making the thread's own fiber the first when none has run yet.
fn current<H: Host>(rt: &mut Rt<H>) -> usize {
    let s = &mut rt.tasks.sched;
    if s.fibers.is_empty() {
        s.fibers.push(Some(Fiber { stack: None, sp: std::ptr::null_mut(), ctx: Context::new(crate::interp::Stack::none()), blocked: false, queued: false, io_request: None, start: None, task: None }));
    }
    s.current
}

/// Exchange the runtime's state with context `ctx`.
fn swap_context<H: Host>(rt: &mut Rt<H>, ctx: &mut Context) {
    std::mem::swap(&mut rt.stack, &mut ctx.stack);
    std::mem::swap(&mut rt.frames, &mut ctx.frames);
    if let Some(state) = &rt.native {
        ctx.native_rt = state.ctx.rt.replace(ctx.native_rt);
        ctx.native_cell_context = state.ctx.cell_context.replace(ctx.native_cell_context);
    }
    let beats = H::heartbeats(rt);
    H::set_heartbeats(rt, ctx.beats);
    ctx.beats = beats;
    let streams = rt.io.take_streams();
    rt.io.set_streams(std::mem::replace(&mut ctx.streams, streams));
}

/// Suspend the running fiber and run fiber `next`; return when the running fiber runs again.
fn switch_to<H: Host>(rt: &mut Rt<H>, next: usize) {
    let cur = rt.tasks.sched.current;
    debug_assert_ne!(cur, next);
    // The running fiber's state goes to its context, then the next one's comes out of its own.
    let mut ctx = std::mem::replace(&mut rt.tasks.sched.fibers[cur].as_mut().unwrap().ctx, Context::new(crate::interp::Stack::none()));
    let next_top = rt.tasks.sched.fibers[next].as_ref().unwrap().stack.as_ref().map(|s| s.top());
    let mut next_ctx = std::mem::replace(&mut rt.tasks.sched.fibers[next].as_mut().unwrap().ctx, Context::new(crate::interp::Stack::none()));
    // `ctx` holds an empty state; exchanging it takes the running fiber's out of the runtime, and exchanging the next
    // fiber's puts it in.
    swap_context(rt, &mut ctx);
    let finished = rt.tasks.sched.finished == Some(cur);
    H::switch_task(rt, &mut ctx.host, &mut next_ctx.host, finished, next_top);
    std::mem::swap(&mut ctx, &mut next_ctx);
    swap_context(rt, &mut ctx);
    // `next_ctx` is the running fiber's state now; `ctx` is the empty one the next fiber's took the place of.
    rt.tasks.sched.fibers[cur].as_mut().unwrap().ctx = next_ctx;
    drop(ctx);
    rt.tasks.sched.current = next;
    let save: *mut fiber::Sp = &mut rt.tasks.sched.fibers[cur].as_mut().unwrap().sp;
    let to = rt.tasks.sched.fibers[next].as_ref().unwrap().sp;
    crate::segv::run_on(rt.tasks.sched.fibers[next].as_ref().unwrap().stack.as_ref().map(|s| s.guard()));
    unsafe { fiber::switch(save, to) };
    resumed(rt);
}

/// After a fiber resumes: the stacks of a finished one go to the pool, and a panic of another is raised here.
fn resumed<H: Host>(rt: &mut Rt<H>) {
    let s = &mut rt.tasks.sched;
    if let Some(i) = s.finished.take() {
        s.runnable.retain(|&x| x != i);
        if let Some(f) = s.fibers[i].take() {
            let stack = f.stack.expect("a finished fiber's own stack");
            stack.release();
            let mut interp = f.ctx.stack;
            interp.release();
            s.pool.push((stack, interp));
        }
    }
    if let Some(p) = s.panic.take() {
        std::panic::resume_unwind(p);
    }
}

extern "C" fn fiber_entry<H: Host>(arg: usize) -> ! {
    let rt = unsafe { &mut *(arg as *mut Rt<H>) };
    resumed(rt);
    let cur = rt.tasks.sched.current;
    let start = rt.tasks.sched.fibers[cur].as_mut().unwrap().start.take().expect("a fiber's start");
    if let Err(p) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| start(arg as *mut c_void))) {
        rt.tasks.sched.panic = Some(p);
    }
    // Finished: the fiber that runs next frees this one's stacks.
    let s = &mut rt.tasks.sched;
    s.finished = Some(cur);
    let next = s.next().unwrap_or_else(|| {
        // None can run: a blocked fiber runs, to find that out itself (the thread's own, which a wait always reaches).
        (0..s.fibers.len()).find(|&i| i != cur && s.fibers[i].is_some()).expect("a fiber besides a finished one")
    });
    switch_to(rt, next);
    unreachable!("a finished fiber resumed")
}

/// Start a fiber running `run` for task `t` (owned by the fiber) from the host's state `host`, before the running
/// fiber continues. A failure of `run` is the task's: the waits on it fail with it.
fn spawn<H: Host>(rt: &mut Rt<H>, task: Obj, host: HostState, run: impl FnOnce(&mut Rt<H>) -> R<()> + 'static) {
    let failed_task = task.clone();
    let cur = current(rt);
    let (stack, interp) = rt.tasks.sched.pool.pop().unwrap_or_else(|| (fiber::Stack::new(), crate::interp::Stack::new()));
    let sp = fiber::prepare(&stack, fiber_entry::<H>, rt as *mut Rt<H> as usize);
    let start: Box<dyn FnOnce(*mut c_void)> = Box::new(move |rt: *mut c_void| {
        let rt = unsafe { &mut *(rt as *mut Rt<H>) };
        if let Err(e) = run(rt) {
            fail_task(rt, failed_task.borrow(), e);
        }
    });
    let s = &mut rt.tasks.sched;
    let mut ctx = Context::new(interp);
    ctx.host = host;
    let fiber = Fiber { stack: Some(stack), sp, ctx, blocked: false, queued: false, io_request: None, start: Some(start), task: Some(task) };
    let id = match s.fibers.iter().position(|f| f.is_none()) {
        Some(i) => {
            s.fibers[i] = Some(fiber);
            i
        }
        None => {
            s.fibers.push(Some(fiber));
            s.fibers.len() - 1
        }
    };
    s.queue(cur, true);
    switch_to(rt, id);
}

/// Give task `t` (borrowed) value `v` (consumed) and run what waits on it.
fn complete<H: Host>(rt: &mut Rt<H>, t: Ref<'_>, v: Obj) -> R<()> {
    let lasting = lasting_without_conversion(rt, v.borrow());
    match t.task_try_publish_local(v) {
        TaskLocalPublish::Published => {
            if lasting { t.task_mark_result_converted(); }
        }
        TaskLocalPublish::Observed(v) => {
            let v = stored(rt, t, v)?;
            v.mark_mt();
            t.task_mark_result_converted();
            if t.task_publish(v) { notify_shared_completion(); }
        }
        TaskLocalPublish::AlreadyResolved => panic!("a task resolves once"),
    }
    run_dependents(rt, t)
}

fn lasting_without_conversion<H: Host>(rt: &Rt<H>, value: Ref<'_>) -> bool {
    !rt.host.can_hold_local_handles() || value.is_scalar() || value.is_persistent()
}

/// Suspend the running fiber until something wakes it, running the others meanwhile and the event loop when none can
/// run. Fails when nothing can wake it: no fiber can run and the loop has nothing to wait for.
pub(crate) fn block<H: Host>(rt: &mut Rt<H>) -> R<()> {
    let cur = current(rt);
    rt.tasks.sched.fibers[cur].as_mut().unwrap().blocked = true;
    let result = (|| {
        while rt.tasks.sched.fibers[cur].as_ref().unwrap().blocked {
            if let Some(next) = rt.tasks.sched.next() {
                switch_to(rt, next);
            } else if !run_ready(rt)? {
                if !rt.tasks.sched.fibers[cur].as_ref().unwrap().blocked { continue; }
                if !wait_for_event(rt, false)? {
                    return trap("waiting on something no running task or event can bring about");
                }
            }
        }
        Ok(())
    })();
    rt.tasks.sched.fibers[cur].as_mut().unwrap().blocked = false;
    result
}

/// Poll local events and shared completions after the ready queue drains.
/// The drain can wake a fiber without starting a task. Publication can also
/// replace OBSERVED_PENDING_TASK before the owner sends its notification, so
/// inspect the pending flag before scanning for completed tasks.
fn wait_for_event<H: Host>(rt: &mut Rt<H>, finishing: bool) -> R<bool> {
    if !rt.tasks.sched.runnable.is_empty() { return Ok(true); }
    // Only finalization itself needs all retained results. During an ordinary
    // wait a live handle alone says nothing about what can wake a blocked fiber.
    let pending = (finishing && !rt.tasks.deferred.is_empty()) || shared_pending(rt);
    if process_shared_completions(rt, true)? { return Ok(true); }
    if !pending { return crate::prims::uv::run_once(rt); }
    H::service_shared_wait(rt)?;
    let before = COMPLETION_GENERATION.load(Ordering::Acquire);
    crate::prims::uv::poll_nowait(rt)?;
    if !rt.tasks.sched.runnable.is_empty() || process_shared_completions(rt, true)? { return Ok(true); }
    let (waiting, changed) = &*COMPLETION_WAIT;
    let guard = waiting.lock().unwrap();
    if COMPLETION_GENERATION.load(Ordering::Acquire) == before {
        drop(changed.wait_timeout(guard, std::time::Duration::from_millis(10)).unwrap());
    }
    Ok(true)
}

/// Run a fiber or ready action, leaving the caller runnable while it executes.
fn dispatch<H: Host>(rt: &mut Rt<H>, cur: usize) -> R<bool> {
    let s = &mut rt.tasks.sched;
    s.queue(cur, false);
    if let Some(next) = s.next() {
        switch_to(rt, next);
        Ok(true)
    } else {
        run_ready(rt)
    }
}

/// Service published actions while a concurrent consumer can be waiting
/// for them. The consumer may itself resolve the promise enabling an
/// action, so it must have started before this scheduler waits.
pub fn run_published<H: Host, T>(rt: &mut Rt<H>, mut poll: impl FnMut() -> Option<T>) -> R<Option<T>> {
    let cur = current(rt);
    while rt.tasks.has_published_work() {
        if !dispatch(rt, cur)? {
            if let Some(result) = poll() { return Ok(Some(result)); }
            if !wait_for_event(rt, false)? { break; }
        }
    }
    Ok(None)
}

/// The tasks still running or queued when a program's `main` returns, run to their end, as stock's task manager
/// finalization (`lean_finalize_task_manager`, after `main`) waits for them: the other fibers, the queued tasks and the
/// event loop, until none is left or nothing can make progress.
pub fn finish<H: Host>(rt: &mut Rt<H>) -> R<()> {
    drain(rt, Drain::Program)
}

/// Between jobs the same scheduler remains alive. A shared promise's
/// resolver can run in a later job, including the proof's own linter.
pub fn finish_stage<H: Host>(rt: &mut Rt<H>) -> R<()> {
    drain(rt, Drain::Stage)
}

enum Drain { Program, Stage }

fn drain<H: Host>(rt: &mut Rt<H>, until: Drain) -> R<()> {
    let cur = current(rt);
    loop {
        let s = &mut rt.tasks.sched;
        let others = s.fibers.iter().enumerate().any(|(i, f)| i != cur && f.is_some());
        if !others && rt.tasks.ready.iter().all(VecDeque::is_empty) {
            rt.tasks.deferred.retain(|_, d| !d.task.borrow().is_sole_reference());
            if rt.tasks.deferred.is_empty() { return Ok(()); }
        }
        if !dispatch(rt, cur)? {
            if matches!(until, Drain::Stage) && rt.tasks.waiters.values().any(|(t, _)| {
                t.borrow().task_has_shared_resolver() && t.borrow().task_result().is_none()
            }) {
                return Ok(());
            }
            // Let the event loop serve blocked fibers first. Even when nothing can wake
            // them, finalization still owes the retained tasks their external results.
            if others && wait_for_event(rt, false)? { continue; }
            if rt.tasks.deferred.is_empty() { return Ok(()); }
            wait_for_event(rt, true)?;
        }
    }
}

/// Make fiber `f` runnable if it waits.
pub(crate) fn wake<H: Host>(rt: &mut Rt<H>, f: usize) {
    let s = &mut rt.tasks.sched;
    if let Some(Some(fb)) = s.fibers.get_mut(f) {
        if fb.blocked {
            fb.blocked = false;
            if f != s.current {
                s.queue(f, false);
            }
        }
    }
}

/// The running fiber, for waits to register.
pub(crate) fn running<H: Host>(rt: &mut Rt<H>) -> usize {
    current(rt)
}

fn wake_waiters<H: Host>(rt: &mut Rt<H>, t: Ref<'_>) {
    if let Some((_, ws)) = rt.tasks.waiters.remove(&t.addr()) {
        for w in ws {
            wake(rt, w);
        }
    }
}

/// Deliver a shared task's completion to the dependents and fibers owned by this scheduler.
fn process_shared_completions<H: Host>(rt: &mut Rt<H>, force: bool) -> R<bool> {
    let generation = COMPLETION_GENERATION.load(Ordering::Acquire);
    if !force && rt.tasks.seen_completion == generation { return Ok(false); }
    rt.tasks.seen_completion = generation;
    // A native producer publishes only its source data. The runtime owning the Lean task builds
    // the result and runs its continuations here, outside the producer's thread and locks.
    let mut changed = false;
    if !rt.tasks.deferred.is_empty() {
        let pending: smallvec::SmallVec<[usize; 4]> = rt.tasks.deferred.keys().copied().collect();
        for key in pending {
            changed |= poll_deferred(rt, key)?;
        }
    }
    let sources: Vec<Obj> = rt.tasks.dependents.values().map(|(t, _)| t.clone()).collect();
    for task in sources {
        match value(rt, task.borrow()) {
            Ok(Some(_)) => {
                run_dependents(rt, task.borrow())?;
                changed = true;
            }
            Err(error) => {
                wake_waiters(rt, task.borrow());
                for dependent in rt.tasks.dependents.remove(&task.borrow().addr()).map_or_else(Vec::new, |(_, deps)| deps) {
                    fail_task(rt, dependent.task.borrow(), Trap(error.0.clone()));
                }
                changed = true;
            }
            Ok(None) => {}
        }
    }
    let waiters: Vec<Obj> = rt.tasks.waiters.values().map(|(t, _)| t.clone()).collect();
    for task in waiters {
        if !matches!(value(rt, task.borrow()), Ok(None)) {
            wake_waiters(rt, task.borrow());
            changed = true;
        }
    }
    Ok(changed)
}

impl Drop for Tasks {
    fn drop(&mut self) {
        SHARED_STATE.lock().unwrap().runtimes.remove(&self.id);
        notify_shared_completion();
    }
}

fn task_may_complete_remotely(task: Ref<'_>, my_id: usize, here: u32, state: &SharedState) -> bool {
    if !task.task_has_foreign_observer() {
        return false;
    }
    let owner = task.task_owner();
    let has_other_thread = || {
        state.runtimes.iter().any(|(&id, &pid)| id != my_id && pid == here)
            || state.in_transit.get(&here).copied().unwrap_or(0) > 0
    };
    if owner == my_id {
        task.task_has_shared_resolver() && has_other_thread()
    } else if owner == ESCAPED_CONTEXT {
        has_other_thread()
    } else {
        state.runtimes.get(&owner) == Some(&here)
    }
}

/// Whether a task this runtime waits on is pending on another thread of this process, which may complete it: one of
/// another runtime made in this process, or a promise of this runtime whose resolver (`PROMISE`) was shared across
/// threads while another runtime or handoff lives in this process. Storing only a promise's read-only `Task` handle in
/// a shared cell sets foreign observation without sharing its resolver, so a leaked local promise fails instead of
/// waiting forever.
fn shared_pending<H: Host>(rt: &Rt<H>) -> bool {
    if rt.tasks.deferred.iter().any(|(key, d)| {
        rt.tasks.waiters.contains_key(key) || rt.tasks.dependents.contains_key(key)
            || d.task.borrow().task_has_foreign_observer()
    }) {
        return true;
    }
    let state = SHARED_STATE.lock().unwrap();
    let here = std::process::id();
    rt.tasks.waiters.values().map(|(t, _)| t.borrow())
        .chain(rt.tasks.dependents.values().map(|(t, _)| t.borrow()))
        .any(|task| task_may_complete_remotely(task, rt.tasks.id, here, &state))
}

// Tasks.

/// A scheduled task has its own heartbeat count and, as a thread of its own in stock would, the process's standard
/// streams. Synchronous continuations keep the caller's.
pub(crate) fn with_task<H: Host, T>(rt: &mut Rt<H>, isolated: bool, action: impl FnOnce(&mut Rt<H>) -> R<T>) -> R<T> {
    H::task_begin(rt, isolated);
    let saved = isolated.then(|| {
        let saved = crate::obj::heartbeats();
        crate::obj::set_heartbeats(0);
        (saved, rt.io.take_streams())
    });
    let result = action(rt);
    H::task_end(rt);
    if let Some((heartbeats, streams)) = saved {
        crate::obj::set_heartbeats(heartbeats);
        rt.io.set_streams(streams);
    }
    result
}

// Task action tags. An action carries its source (Unit for START), its function and its scheduling priority.
const BIND: u8 = 1;
const IO: u8 = 2;
const FORWARD: u8 = 4;
const SYNC: u8 = 8;
const START: u8 = 16;

/// Lean's priorities 0–8 use the worker pool. Larger priorities request a dedicated worker.
const DEDICATED: usize = 9;

fn priority(value: Obj) -> usize {
    // Lean passes the unboxed priority to an unsigned C argument.
    (value.borrow().unbox() as u32).min(DEDICATED as u32) as usize
}

/// A promise or external producer starts without a queued callback.
pub(super) fn pending_task<H: Host>(rt: &Rt<H>) -> Obj {
    Obj::pending_task(rt.tasks.id, TaskStatus::Active)
}

/// A task whose independently running producer calls [`notify_shared_completion`] after publication,
/// including on failure. Only the owner runs `poll`, which must never block. A reader can also observe the
/// published data directly, before its notification arrives.
pub fn deferred_task<H: Host>(rt: &mut Rt<H>, poll: impl Fn() -> Option<R<Obj>> + 'static) -> Obj {
    let task = pending_task(rt);
    rt.tasks.deferred.insert(task.borrow().addr(), Deferred { task: task.clone(), poll: Box::new(poll) });
    task
}

fn poll_deferred<H: Host>(rt: &mut Rt<H>, key: usize) -> R<bool> {
    let Some(source) = rt.tasks.deferred.get(&key) else { return Ok(false) };
    if source.task.borrow().is_sole_reference() {
        rt.tasks.deferred.remove(&key);
        return Ok(true);
    }
    let Some(result) = (source.poll)() else { return Ok(false) };
    let source = rt.tasks.deferred.remove(&key).expect("polled by its owner");
    match result {
        Ok(v) => complete(rt, source.task.borrow(), v)?,
        Err(error) => fail_task(rt, source.task.borrow(), error),
    }
    Ok(true)
}

/// A completed task whose result needs a different representation on
/// another runtime. Reserve its identity before walking the result: the
/// result can refer back to the task, directly or through its promise.
pub struct ResultCopy(Obj);

impl ResultCopy {
    pub fn reserve(source: Ref<'_>, owner: usize) -> Self {
        assert!(source.task_state().completed, "a pending task keeps its resolver");
        Self(Obj::pending_task(owner, source.task_status()))
    }

    pub fn task(&self) -> Obj { self.0.clone() }

    pub fn finish(self, value: Obj) {
        let task = self.0.borrow();
        task.task_mark_result_converted();
        assert!(!task.task_publish(value), "the copied result is private until published");
    }
}

/// A resolved promise whose completed task is being copied. Readers of
/// the promise and direct readers of the task must get the same value.
pub fn copy_resolved_promise(task: Obj) -> Obj {
    Obj::promise_in(task, crate::obj::ESCAPED_CONTEXT).erase()
}

/// Create a completed task in this runtime for an already computed result.
pub fn pure_task<H: Host>(rt: &mut Rt<H>, result: Obj) -> Obj {
    let lasting = lasting_without_conversion(rt, result.borrow());
    let task = Obj::completed_task(result, rt.tasks.id);
    if lasting { task.borrow().task_mark_result_converted(); }
    task
}

fn value<H: Host>(_rt: &Rt<H>, task: Ref<'_>) -> R<Option<Obj>> {
    if let Some(val) = task.task_result_owned() {
        if task.task_status() == TaskStatus::Failed {
            return Err(Trap(val.borrow().str().to_owned()));
        }
        return Ok(Some(val));
    }
    Ok(None)
}

/// Execute a ready action. For a bind whose resulting task is pending, the next action forwards its value.
fn advance<H: Host>(rt: &mut Rt<H>, task: Ref<'_>, action: Action) -> R<()> {
    task.set_task_status(TaskStatus::Active);
    let Action { kind, source, function, priority } = action;
    let argument = if kind & START != 0 {
        Obj::scalar(0)
    } else {
        let input = source.borrow().task_result_owned().expect("completed source task");
        H::acquire_shared_value(rt, input)
    };
    let result = if kind & FORWARD != 0 {
        argument
    } else {
        with_task(rt, kind & SYNC == 0, |rt| {
            if kind & (START | IO) == IO { rt.apply_obj(function, [argument, Obj::scalar(0)]) } else { rt.apply_obj(function, [argument]) }
        })?
    };
    flush_dropped_promises(rt)?;
    if kind & BIND == 0 {
        return complete(rt, task, result);
    }
    if let Some(res) = value(rt, result.borrow())? {
        let local = H::acquire_shared_value(rt, res);
        return complete(rt, task, local);
    }
    task.set_task_status(TaskStatus::Queued);
    let action = Action { kind: FORWARD | (kind & (SYNC | IO)), source: result, function: Obj::scalar(0), priority };
    wait_on(rt, Scheduled { task: task.to_owned(), action, host: HostState::default() });
    process_shared_completions(rt, false)?;
    Ok(())
}

/// Keep the pending task until its source completes. The action holds the source alive.
fn wait_on<H: Host>(rt: &mut Rt<H>, work: Scheduled) {
    let source = work.action.source.borrow();
    if source.task_result().is_none() && source.task_owner() != rt.tasks.id {
        source.task_observe();
    }
    rt.tasks.dependents.entry(source.addr()).or_insert_with(|| (source.to_owned(), Vec::new())).1.push(work);
    rt.tasks.seen_completion = u64::MAX;
}

fn fail_task<H: Host>(rt: &mut Rt<H>, task: Ref<'_>, error: Trap) {
    let mut failed = vec![task.to_owned()];
    while let Some(task) = failed.pop() {
        let t = task.borrow();
        let message = Obj::string(&error.0);
        message.mark_mt();
        t.set_task_status(TaskStatus::Failed);
        t.task_mark_result_converted();
        t.task_mark_result_stable();
        let observed = t.task_publish(message);
        wake_waiters(rt, t);
        if let Some((_, deps)) = rt.tasks.dependents.remove(&t.addr()) {
            failed.extend(deps.into_iter().map(|d| d.task));
        }
        if observed { notify_shared_completion(); }
    }
}

/// Schedule a dependent after its source gets its value. Synchronous continuations, and a bind's step forwarding
/// the value of the task its function returned (which runs no Lean code), run in the resolver.
fn schedule<H: Host>(rt: &mut Rt<H>, work: Scheduled) -> R<()> {
    let kind = work.action.kind;
    if kind & IO == 0 && work.task.borrow().is_sole_reference() {
        return Ok(());
    }
    if kind & (SYNC | FORWARD) == 0 {
        let priority = work.action.priority;
        if priority == DEDICATED {
            start_task(rt, work);
        } else {
            rt.tasks.ready[priority].push_back(work);
        }
        return Ok(());
    }
    if let Err(error) = advance(rt, work.task.borrow(), work.action) {
        fail_task(rt, work.task.borrow(), Trap(error.0.clone()));
        return Err(error);
    }
    Ok(())
}

fn run_dependents<H: Host>(rt: &mut Rt<H>, task: Ref<'_>) -> R<()> {
    wake_waiters(rt, task);
    let ready = rt.tasks.dependents.remove(&task.addr()).map_or_else(Vec::new, |(_, deps)| deps);
    let cancelled = rt.tasks.canceled.remove(&task.addr()).is_some();
    let mut error = None;
    // Stock links dependents at the head of each task's list.
    for t in ready.into_iter().rev() {
        if cancelled {
            cancel(rt, t.task.borrow());
        }
        if let Err(e) = schedule(rt, t) {
            error.get_or_insert(e);
        }
    }
    error.map_or(Ok(()), Err)
}

/// Dispatch dependents of promises dropped on this fiber, when not inside a libuv callback.
pub(crate) fn flush_dropped_promises<H: Host>(rt: &mut Rt<H>) -> R<()> {
    if crate::prims::uv::inside_run() {
        return Ok(());
    }
    run_dropped_promises(rt)
}

fn run_dropped_promises<H: Host>(rt: &mut Rt<H>) -> R<()> {
    for address in take_dropped_promises() {
        // A waiter or dependent owns the task. The address alone may refer to a freed cell.
        let task = rt.tasks.dependents.get(&address).map(|(t, _)| t.clone())
            .or_else(|| rt.tasks.waiters.get(&address).map(|(t, _)| t.clone()));
        if let Some(task) = task && task.borrow().task_result().is_some() {
            run_dependents(rt, task.borrow())?;
        }
    }
    Ok(())
}

/// A pure task whose only reference is the queue entry can be dropped.
fn start_task<H: Host>(rt: &mut Rt<H>, work: Scheduled) -> bool {
    let Scheduled { task, action, host } = work;
    if task.borrow().is_sole_reference() && action.kind & IO == 0 { return false; }
    let running = task.clone();
    spawn(rt, task, host, move |rt| advance(rt, running.borrow(), action));
    true
}

/// Dispatch dependents of promises published by libuv. A continuation can suspend and dispatch further completions.
pub(crate) fn run_event_completions<H: Host>(rt: &mut Rt<H>) -> R<bool> {
    let mut dispatched = blocking::run_completed(rt) | process_shared_completions(rt, false)?;
    for i in 0..rt.tasks.sched.fibers.len() {
        if let Some(fiber) = &mut rt.tasks.sched.fibers[i]
            && fiber.io_request.as_ref().is_some_and(|notice| notice.get())
        {
            fiber.io_request = None;
            wake(rt, i);
            dispatched = true;
        }
    }
    while let Some(task) = rt.tasks.event_completions.pop_front() {
        dispatched = true;
        run_dependents(rt, task.borrow())?;
    }
    Ok(dispatched)
}

/// Report completion as progress even if every action it queued was cancelled.
fn run_ready<H: Host>(rt: &mut Rt<H>) -> R<bool> {
    let mut progressed = false;
    loop {
        run_dropped_promises(rt)?;
        progressed |= process_shared_completions(rt, false)?;
        let Some(task) = rt.tasks.ready.iter_mut().rev().find_map(VecDeque::pop_front) else {
            return Ok(progressed);
        };
        if start_task(rt, task) {
            return Ok(true);
        }
    }
}

pub fn task_value<H: Host>(rt: &mut Rt<H>, task: Obj) -> R<Obj> {
    loop {
        if let Some(result) = value(rt, task.borrow())? {
            return Ok(H::acquire_shared_value(rt, result));
        }
        if !rt.tasks.deferred.is_empty() && poll_deferred(rt, task.borrow().addr())? {
            continue;
        }
        if run_ready(rt)? {
            continue;
        }
        let me = running(rt);
        let t = task.borrow();
        rt.tasks.waiters.entry(t.addr()).or_insert_with(|| (task.clone(), Vec::new())).1.push(me);
        if t.task_owner() != rt.tasks.id { t.task_observe(); }
        if !matches!(value(rt, t), Ok(None)) {
            unwatch(rt, t, me);
            continue;
        }
        let result = block(rt);
        unwatch(rt, t, me);
        result?;
    }
}

fn unwatch<H: Host>(rt: &mut Rt<H>, task: Ref<'_>, fiber: usize) {
    let key = task.addr();
    if let Some((_, waiters)) = rt.tasks.waiters.get_mut(&key) {
        waiters.retain(|&w| w != fiber);
        if waiters.is_empty() {
            rt.tasks.waiters.remove(&key);
        }
    }
}

/// Queue an action, or attach it to its source until that task completes.
fn submit<H: Host>(rt: &mut Rt<H>, kind: u8, source: Obj, f: Obj, priority: usize) -> R<Obj> {
    let ready = kind & START != 0 || value(rt, source.borrow())?.is_some();
    let task = Obj::pending_task(rt.tasks.id, TaskStatus::Queued);
    // A scheduled task starts from what its creator has now, whenever it runs; a synchronous continuation runs in
    // the task that resolves its source.
    let host = if kind & SYNC == 0 { H::task_context(rt) } else { HostState::default() };
    let action = Action { kind, source, function: f, priority };
    let work = Scheduled { task: task.clone(), action, host };
    if ready {
        schedule(rt, work)?;
    } else {
        wait_on(rt, work);
        process_shared_completions(rt, false)?;
    }
    Ok(task)
}

fn map_or_bind<H: Host>(rt: &mut Rt<H>, kind: u8, source: Obj, f: Obj, prio: Obj, sync: u8) -> R<Obj> {
    if !rt.tasks.deferred.is_empty() { poll_deferred(rt, source.borrow().addr())?; }
    if sync != 0 && let Some(val) = value(rt, source.borrow())? {
        let val = H::acquire_shared_value(rt, val);
        let result = if kind & IO == 0 {
            rt.apply_obj(f, [val])?
        } else {
            with_task(rt, false, |rt| rt.apply_obj(f, [val, Obj::scalar(0)]))?
        };
        return Ok(if kind & BIND == 0 { pure_task(rt, result) } else { result });
    }
    submit(rt, kind | if sync == 0 { 0 } else { SYNC }, source, f, priority(prio))
}

crate::prim! {
    pub(crate) fn task_pure(rt, _t: Erased, v: Obj) -> Obj {
        Ok(pure_task(rt, v))
    }
}
crate::prim! {
    /// `Task.get (t)`, consuming `t`.
    pub(crate) fn task_get_own(rt, _t: Erased, t: Obj) -> Obj {
        crate::obj::mark_impure();
        task_value(rt, t)
    }
}
crate::prim! {
    /// `Task.map (f) (t) (prio) (sync)`.
    pub(crate) fn task_map(rt, _a: Erased, _b: Erased, f: Obj, t: Obj, prio: Obj, sync: u8) -> Obj {
        map_or_bind(rt, 0, t, f, prio, sync)
    }
}
crate::prim! {
    /// `Task.bind (t) (f) (prio) (sync)`.
    pub(crate) fn task_bind(rt, _a: Erased, _b: Erased, t: Obj, f: Obj, prio: Obj, sync: u8) -> Obj {
        map_or_bind(rt, BIND, t, f, prio, sync)
    }
}
crate::prim! {
    /// `Task.spawn (fn) (prio)`: the task of `fn ()`.
    pub(crate) fn task_spawn(rt, _t: Erased, f: Obj, prio: Obj) -> Obj {
        submit(rt, START, Obj::scalar(0), f, priority(prio))
    }
}
crate::prim! {
    /// `BaseIO.asTask (act) (prio) (world)`: the task of `act`'s result (a `BaseIO` action returns its value).
    pub(crate) fn io_as_task(rt, _t: Erased, act: Obj, prio: Obj, _w: Erased) -> Obj {
        submit(rt, START | IO, Obj::scalar(0), act, priority(prio))
    }
}
crate::prim! {
    /// `BaseIO.mapTask (f) (t) (prio) (sync) (world)`.
    pub(crate) fn io_map_task(rt, _a: Erased, _b: Erased, f: Obj, t: Obj, prio: Obj, sync: u8, _w: Erased) -> Obj {
        map_or_bind(rt, IO, t, f, prio, sync)
    }
}
crate::prim! {
    /// `BaseIO.bindTask (t) (f) (prio) (sync) (world)`.
    pub(crate) fn io_bind_task(rt, _a: Erased, _b: Erased, t: Obj, f: Obj, prio: Obj, sync: u8, _w: Erased) -> Obj {
        map_or_bind(rt, BIND | IO, t, f, prio, sync)
    }
}
crate::prim! {
    pub(crate) fn io_wait(rt, _t: Erased, t: Obj, _w: Erased) -> Obj {
        task_value(rt, t)
    }
}
fn wait_any<H: Host>(rt: &mut Rt<H>, tasks: Ref<'_>) -> R<Obj> {
    loop {
        let mut l = tasks;
        while !l.is_scalar() {
            if !rt.tasks.deferred.is_empty() { poll_deferred(rt, l.field(0).addr())?; }
            if let Some(v) = value(rt, l.field(0))? {
                return Ok(H::acquire_shared_value(rt, v));
            }
            l = l.field(1);
        }
        if run_ready(rt)? {
            continue;
        }
        let me = running(rt);
        let mut l = tasks;
        while !l.is_scalar() {
            let t = l.field(0);
            rt.tasks.waiters.entry(t.addr()).or_insert_with(|| (t.to_owned(), Vec::new())).1.push(me);
            if t.task_owner() != rt.tasks.id { t.task_observe(); }
            l = l.field(1);
        }
        let mut complete = false;
        l = tasks;
        while !l.is_scalar() {
            complete |= !matches!(value(rt, l.field(0)), Ok(None));
            l = l.field(1);
        }
        if complete {
            l = tasks;
            while !l.is_scalar() {
                unwatch(rt, l.field(0), me);
                l = l.field(1);
            }
            continue;
        }
        let result = block(rt);
        l = tasks;
        while !l.is_scalar() {
            unwatch(rt, l.field(0), me);
            l = l.field(1);
        }
        result?;
    }
}

crate::prim! {
    /// `IO.waitAny (tasks : @& List (Task α)) (h)`: the value of the first task of `tasks` to finish.
    pub(crate) fn io_wait_any(rt, _t: Erased, tasks: Ref, _h: Erased, _w: Erased) -> Obj {
        wait_any(rt, tasks)
    }
}
fn task_state<H: Host>(rt: &mut Rt<H>, t: Ref<'_>) -> R<u8> {
    if !rt.tasks.deferred.is_empty() { poll_deferred(rt, t.addr())?; }
    if value(rt, t)?.is_some() {
        return Ok(2);
    }
    Ok(if t.task_status() == TaskStatus::Queued { 0 } else { 1 })
}

crate::prim! {
    /// `IO.getTaskState (t : @&)`: waiting (0), running (1) or finished (2).
    pub(crate) fn io_task_state(rt, _t: Erased, t: Ref, _w: Erased) -> u8 {
        task_state(rt, t)
    }
}
/// Mark task `t` cancelled.
fn cancel<H: Host>(rt: &mut Rt<H>, t: Ref<'_>) {
    rt.tasks.canceled.entry(t.addr()).or_insert_with(|| t.to_owned());
}
crate::prim! {
    /// `IO.cancel (t : @&)`: the task, and the tasks that come to depend on it, see `IO.checkCanceled` true.
    pub(crate) fn io_cancel(rt, _t: Erased, t: Ref, _w: Erased) -> Obj {
        if value(rt, t)?.is_none() {
            cancel(rt, t);
        }
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `IO.checkCanceled`: whether the running task was cancelled.
    pub(crate) fn io_check_canceled(rt, _w: Erased) -> bool {
        let cur = current(rt);
        let t = rt.tasks.sched.fibers[cur].as_ref().unwrap().task.as_ref();
        Ok(t.is_some_and(|task| rt.tasks.canceled.contains_key(&(task.borrow().addr()))))
    }
}

// Promises.

/// `IO.Promise α`: a cell holding its pending result task.
pub enum Promise {}

/// A new promise. A promise owns its pending result task. Dropping the promise resolves an unfulfilled result to
/// `none`.
pub fn new_promise<H: Host>(rt: &mut Rt<H>) -> Obj<Promise> {
    let task = pending_task(rt);
    Obj::promise_in(task, *H::cell_context(rt))
}

/// A promise argument of a plain primitive: a promise cell, which holds its result task.
impl<'a> crate::typed::Plain for Ref<'a, Promise> {
    #[inline(always)]
    fn decode(w: u64) -> R<Self> { crate::typed::lent_as(w, |o| !o.is_scalar() && o.tag() == PROMISE, "a promise") }
}

impl<'a> Ref<'a, Promise> {
    /// The promise's result task.
    pub fn task(self) -> Ref<'a> {
        self.erase().promise_task_ref()
    }
    /// Whether the promise is resolved.
    pub fn is_resolved(self) -> bool {
        self.task().task_result().is_some()
    }
}

/// Resolve promise `p` with `v`, unless it is resolved already, and run the tasks waiting on it.
pub fn resolve<H: Host>(rt: &mut Rt<H>, p: Ref<'_, Promise>, v: Obj) -> R<()> {
    let task = p.task();
    if task.task_owner() != rt.tasks.id { task.task_observe(); }
    if task.task_result().is_some() {
        return Ok(());
    }
    let lasting = lasting_without_conversion(rt, v.borrow());
    let r = Obj::ctor(1, [v], 0);
    match task.task_try_publish_local(r) {
        TaskLocalPublish::Published => {
            if lasting { task.task_mark_result_converted(); }
        }
        TaskLocalPublish::Observed(r) => {
            let result = stored(rt, task, r)?;
            result.mark_mt();
            task.task_mark_result_converted();
            let Some(observed) = task.task_try_publish(result) else {
                return Ok(());
            };
            if observed { notify_shared_completion(); }
        }
        TaskLocalPublish::AlreadyResolved => return Ok(()),
    }
    if crate::prims::uv::inside_run() {
        // Keep Lean code outside the callback's foreign stack and its borrows of libuv objects.
        rt.tasks.event_completions.push_back(task.to_owned());
        Ok(())
    } else {
        run_dependents(rt, task)
    }
}
crate::prim! {
    pub(crate) fn promise_new(rt, _t: Erased, _h: Erased, _w: Erased) -> Obj<Promise> {
        let p = new_promise(rt);
        rt.note_ref_created(p.borrow().addr());
        Ok(p)
    }
}
crate::prim! {
    /// `IO.Promise.resolve (v) (p : @&) (world)`: the first resolution wins.
    pub(crate) fn promise_resolve(rt, _t: Erased, v: Obj, p: Ref<Promise>, _w: Erased) -> Obj {
        rt.note_promise_resolve(p.erase());
        resolve(rt, p, v)?;
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `IO.Promise.result? (p : @&)`.
    pub(crate) fn promise_result_opt(rt, _t: Erased, p: Ref<Promise>) -> Obj {
        Ok(p.task().to_owned())
    }
}
crate::prim! {
    /// `IO.Option.getOrBlock! [Nonempty α] (promise? : Option α)`.
    pub(crate) fn option_get_or_block(rt, _t: Erased, _h: Erased, option: Obj) -> Obj {
        let option = option.borrow();
        if option.is_scalar() { return trap("waiting on a dropped promise"); }
        Ok(option.field(0).to_owned())
    }
}

// Sleeping.

thread_local! {
    /// Active sleep timers on this thread: `(fiber, fired)` keyed by libuv timer handle address.
    static ALARMS: std::cell::RefCell<rustc_hash::FxHashMap<usize, (usize, std::rc::Rc<std::cell::Cell<bool>>)>> = std::cell::RefCell::new(Default::default());
}

extern "C" fn on_alarm<H: Host>(h: *mut c_void) {
    let addr = crate::prims::uv::UvHandle::of_callback(h).addr();
    let Some((f, fired)) = ALARMS.with(|a| a.borrow_mut().remove(&addr)) else { return };
    fired.set(true);
    crate::prims::uv::in_callback::<H>(|rt| {
        wake(rt, f);
        Ok(())
    });
}
/// Suspend the running task for `ms` milliseconds, the others running meanwhile.
pub fn sleep<H: Host>(rt: &mut Rt<H>, ms: u64) -> R<()> {
    let h = match crate::prims::uv::UvHandle::timer() {
        Ok(h) => h,
        Err(initialized) => return trap(format!("initializing sleep timer: {initialized}")),
    };
    let fired = std::rc::Rc::new(std::cell::Cell::new(false));
    ALARMS.with(|a| a.borrow_mut().insert(h.addr(), (running(rt), std::rc::Rc::clone(&fired))));
    let started = h.timer_start(on_alarm::<H>, ms, 0);
    if started != 0 {
        ALARMS.with(|a| a.borrow_mut().remove(&h.addr()));
        h.close();
        return trap(format!("starting sleep timer: {started}"));
    }
    let mut r = Ok(());
    while !fired.get() && r.is_ok() {
        r = block(rt);
    }
    ALARMS.with(|a| a.borrow_mut().remove(&h.addr()));
    h.timer_stop();
    h.close();
    r
}
crate::prim! {
    /// `dbgSleep (ms) (f)`: `IO.sleep`'s implementation; the task sleeps, the others run.
    pub(crate) fn dbg_sleep(rt, _t: Erased, ms: u32, f: Obj) -> Obj {
        sleep(rt, ms as u64)?;
        rt.apply_obj(f, [Obj::scalar(0)])
    }
}

pub(crate) use sync::{condvar_new, condvar_notify_all, condvar_notify_one, condvar_wait, mutex_lock, mutex_new, mutex_try_lock, mutex_unlock, recmutex_lock, recmutex_try_lock, recmutex_unlock, shared_read, shared_try_read, shared_try_write, shared_unlock_read, shared_unlock_write, shared_write};

#[cfg(test)]
mod tests {
    use super::*;

    struct NoHost;
    impl Host for NoHost {
        fn can_hold_local_handles(&self) -> bool { false }
        fn ext_tag(_: &mut Rt<Self>, _: Ref<'_>) -> R<usize> { unreachable!() }
        fn ext_proj<'a>(_: &mut Rt<Self>, _: Ref<'a>, _: usize) -> R<Ref<'a>> { unreachable!() }
        fn ext_sproj(_: &mut Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> R<u64> { unreachable!() }
    }

    #[test]
    fn native_callbacks_follow_the_suspended_fiber() {
        static PARENT: usize = 7;
        static CHILD: usize = 9;
        let mut rt = Rt::new(NoHost);
        rt.native = Some(crate::native::State::new::<NoHost>());
        let native = rt.native.as_ref().unwrap().ctx.clone();
        let pointer = std::ptr::from_mut(&mut rt).cast();
        native.rt.set(pointer);
        native.cell_context.set(&PARENT);
        let task = pending_task(&rt);
        let child = task.clone();
        spawn(&mut rt, task.clone(), HostState::default(), move |rt| {
            let native = rt.native.as_ref().unwrap().ctx.clone();
            assert!(native.rt.get().is_null());
            native.rt.set(pointer);
            native.cell_context.set(&CHILD);
            let me = current(rt);
            rt.tasks.sched.queue(me, false);
            let parent = rt.tasks.sched.next().unwrap();
            switch_to(rt, parent);
            assert_eq!(native.rt.get(), pointer);
            assert_eq!(native.cell_context.get(), std::ptr::from_ref(&CHILD));
            complete(rt, child.borrow(), Obj::scalar(1))
        });
        assert_eq!(native.cell_context.get(), std::ptr::from_ref(&PARENT));
        native.rt.set(std::ptr::null_mut());
        finish(&mut rt).unwrap();
        assert!(native.rt.get().is_null());
        assert_eq!(task.borrow().task_result().unwrap().unbox(), 1);
    }

    #[test]
    fn getting_one_external_result_leaves_other_producers_alone() {
        let mut rt = Rt::new(NoHost);
        let other = deferred_task(&mut rt, || None);
        let wanted = deferred_task(&mut rt, || Some(Ok(Obj::scalar(37))));
        assert!(wanted.borrow().task_result().is_none());
        assert_eq!(task_value(&mut rt, wanted.clone()).unwrap().borrow().unbox(), 37);
        assert_eq!(task_value(&mut rt, wanted).unwrap().borrow().unbox(), 37);
        assert!(other.borrow().task_result().is_none());
        drop(other);
        finish(&mut rt).unwrap();
    }

    #[test]
    fn a_deferred_failure_reaches_its_reader() {
        let mut rt = Rt::new(NoHost);
        let t = deferred_task(&mut rt, || Some(Err(Trap("failed producer".into()))));
        let Err(error) = task_value(&mut rt, t) else { panic!("unexpected task value") };
        assert_eq!(error.0, "failed producer");
    }

    #[test]
    fn finishing_discards_unobserved_external_results_before_the_event_loop() {
        let mut rt = Rt::new(NoHost);
        let timer = crate::prims::uv::UvHandle::timer().unwrap();
        let fired = std::rc::Rc::new(std::cell::Cell::new(false));
        ALARMS.with(|a| a.borrow_mut().insert(timer.addr(), (running(&mut rt), fired.clone())));
        assert_eq!(timer.timer_start(on_alarm::<NoHost>, 0, 0), 0);
        drop(deferred_task(&mut rt, || panic!("no reader")));
        finish(&mut rt).unwrap();
        ALARMS.with(|a| a.borrow_mut().remove(&timer.addr()));
        timer.timer_stop();
        timer.close();
        assert!(!fired.get());
        assert!(rt.tasks.deferred.is_empty());
    }

    #[test]
    fn finishing_resolves_retained_results_even_with_a_stalled_fiber() {
        let mut rt = Rt::new(NoHost);
        let gate = pending_task(&rt);
        let input = gate.clone();
        let response = pending_task(&rt);
        let target = response.clone();
        spawn(&mut rt, response.clone(), HostState::default(), move |rt| {
            let v = task_value(rt, input)?;
            complete(rt, target.borrow(), v)
        });
        let polls = std::cell::Cell::new(0);
        let external = deferred_task(&mut rt, move || {
            polls.set(polls.get() + 1);
            (polls.get() == 3).then(|| Ok(Obj::scalar(37)))
        });
        finish(&mut rt).unwrap();
        assert_eq!(external.borrow().task_result().unwrap().unbox(), 37);
        assert!(response.borrow().task_result().is_none());
        complete(&mut rt, gate.borrow(), Obj::scalar(42)).unwrap();
        finish(&mut rt).unwrap();
        assert_eq!(response.borrow().task_result().unwrap().unbox(), 42);
    }

    #[test]
    fn publishing_a_continuation_keeps_its_source_and_callback_on_the_scheduler() {
        let mut rt = Rt::new(NoHost);
        let source = Obj::completed_task(Obj::string("private"), rt.tasks.id);
        let function = Obj::closure(0, 1);
        let mapped = submit(&mut rt, 0, source.clone(), function.clone(), 0).unwrap();
        mapped.mark_mt();
        assert!(rt.tasks.has_published_work());
        assert_eq!(source.borrow().ref_count(), 2);
        assert_eq!(function.borrow().ref_count(), 2);
        rt.tasks.end_declaration();
        assert_eq!(source.borrow().ref_count(), 1);
        assert_eq!(function.borrow().ref_count(), 1);
    }

    #[test]
    fn handoff_runs_published_producers_without_joining_private_results() {
        let mut rt = Rt::new(NoHost);
        let private = deferred_task(&mut rt, || None);
        let public = deferred_task(&mut rt, || Some(Ok(Obj::scalar(91))));
        public.mark_mt();
        assert_eq!(run_published(&mut rt, || None::<()>).unwrap(), None);
        assert_eq!(public.borrow().task_result().unwrap().unbox(), 91);
        assert!(private.borrow().task_result().is_none());
        assert!(!rt.tasks.has_published_work());
    }

    #[test]
    fn a_later_job_can_resolve_a_shared_input_of_a_suspended_task() {
        let mut rt = Rt::new(NoHost);
        let _consumer = Rt::new(NoHost);
        let gate = new_promise(&mut rt);
        gate.mark_mt();
        let input = gate.borrow().task().to_owned();
        let response = pending_task(&rt);
        response.mark_mt();
        let target = response.clone();
        spawn(&mut rt, response.clone(), HostState::default(), move |rt| {
            let v = task_value(rt, input)?;
            complete(rt, target.borrow(), v)
        });
        finish_stage(&mut rt).unwrap();
        assert_eq!(run_published(&mut rt, || Some(9)).unwrap(), Some(9));
        assert!(response.borrow().task_result().is_none());
        resolve(&mut rt, gate.borrow(), Obj::scalar(42)).unwrap();
        finish_stage(&mut rt).unwrap();
        assert_eq!(response.borrow().task_result().unwrap().field(0).unbox(), 42);
        assert!(!rt.tasks.has_published_work());
    }

    #[test]
    fn retaining_a_deferred_result_does_not_keep_an_unrelated_wait_alive() {
        let mut rt = Rt::new(NoHost);
        let t = deferred_task(&mut rt, || None);
        assert!(!shared_pending(&rt));
        let local = pending_task(&rt);
        assert!(task_value(&mut rt, local).is_err());
        assert!(t.borrow().task_result().is_none());
        t.borrow().task_observe();
        assert!(shared_pending(&rt));
    }

    #[test]
    fn an_external_result_does_not_block_an_unrelated_wait() {
        let mut rt = Rt::new(NoHost);
        let gate = std::rc::Rc::new(std::cell::Cell::new(false));
        let ready = gate.clone();
        let other = deferred_task(&mut rt, move || ready.get().then(|| Ok(Obj::scalar(19))));
        let wanted = deferred_task(&mut rt, || Some(Ok(Obj::scalar(37))));
        let list = Obj::ctor(1, [other.clone(), Obj::ctor(1, [wanted, Obj::scalar(0)], 0)], 0);
        let result = wait_any(&mut rt, list.borrow()).unwrap();
        assert_eq!(result.borrow().unbox(), 37);
        assert_eq!(task_state(&mut rt, other.borrow()).unwrap(), 1);
        gate.set(true);
        assert_eq!(task_state(&mut rt, other.borrow()).unwrap(), 2);
        assert_eq!(task_value(&mut rt, other).unwrap().borrow().unbox(), 19);
    }

    #[test]
    fn external_publication_wakes_a_waiter_without_blocking_a_ready_fiber() {
        let mut rt = Rt::new(NoHost);
        let published = std::sync::Arc::new(std::sync::OnceLock::new());
        let observed = published.clone();
        let task = deferred_task(&mut rt, move || observed.get().map(|&v| Ok(Obj::scalar(v))));
        let response = pending_task(&rt);
        let target = response.clone();
        spawn(&mut rt, response.clone(), HostState::default(), move |rt| {
            let v = task_value(rt, task)?;
            complete(rt, target.borrow(), v)
        });
        assert!(response.borrow().task_result().is_none());
        published.set(71).unwrap();
        notify_shared_completion();
        finish(&mut rt).unwrap();
        assert_eq!(response.borrow().task_result().unwrap().unbox(), 71);
    }

    #[test]
    fn a_ready_queue_drain_can_wake_a_suspended_fiber() {
        let mut rt = Rt::new(NoHost);
        let mut other = Rt::new(NoHost);
        let source = pending_task(&other);
        let task = pending_task(&rt);
        let child = task.clone();
        let input = source.clone();
        spawn(&mut rt, task.clone(), HostState::default(), move |rt| {
            let result = task_value(rt, input)?;
            complete(rt, child.borrow(), result)
        });
        complete(&mut other, source.borrow(), Obj::scalar(42)).unwrap();
        assert!(run_ready(&mut rt).unwrap());
        assert!(!rt.tasks.sched.runnable.is_empty());
        assert!(wait_for_event(&mut rt, false).unwrap());
        finish(&mut rt).unwrap();
        assert_eq!(task.borrow().task_result().unwrap().unbox(), 42);
    }

    /// A lane forked from the zygote waits on a task of a runtime whose thread the fork did not copy; a runtime that
    /// ended stands in for it.
    #[test]
    fn waiting_on_a_task_no_thread_can_complete_fails() {
        let task = {
            let mut ended = Rt::new(NoHost);
            // The promise stays unresolved: it is never released.
            let promise = new_promise(&mut ended);
            let task = promise.borrow().task().to_owned();
            std::mem::forget(promise);
            task
        };
        let mut rt = Rt::new(NoHost);
        assert!(task_value(&mut rt, task).is_err());
    }

    /// A pending task of the waiting runtime that has an action and that another runtime observes completes only
    /// when its source does: with nothing else waited on, nothing completes it.
    #[test]
    fn waiting_on_an_observed_task_of_this_runtime_with_an_action_fails() {
        let mut rt = Rt::new(NoHost);
        let task = Obj::pending_task(rt.tasks.id, TaskStatus::Queued);
        task.borrow().task_observe();
        assert!(task_value(&mut rt, task).is_err());
    }

    /// Storing only a promise's read-only `Task` handle in a persistent `IO.Ref` marks the task shared and observed
    /// without sharing the `Promise` resolver itself. If the promise is never resolved (e.g. a trapped async fiber
    /// leaks it), awaiting the task must fail immediately even when other runtimes live in the same process.
    #[test]
    fn waiting_on_observed_promise_task_with_unshared_promise_fails() {
        let _other_rt = Rt::new(NoHost);
        let mut rt = Rt::new(NoHost);
        let promise = new_promise(&mut rt);
        let task = promise.borrow().task().to_owned();
        let shared_ref = Obj::new_cell(Obj::scalar(0));
        shared_ref.mark_persistent();
        shared_ref.borrow().swap_shared_ref(task.clone());
        assert!(task.borrow().task_has_foreign_observer());
        assert!(!task.borrow().task_has_shared_resolver());
        std::mem::forget(promise);
        let err = match task_value(&mut rt, task) {
            Err(err) => err,
            Ok(_) => panic!("expected deadlock on unshared leaked promise"),
        };
        assert!(err.0.contains("waiting on something no running task"), "{}", err.0);
    }

    #[test]
    fn published_task_wakes_a_waiter_before_the_owner_notifies() {
        let owner = Rt::new(NoHost);
        let mut waiter = Rt::new(NoHost);
        let task = pending_task(&owner);
        task.mark_mt();
        let me = current(&mut waiter);
        waiter.tasks.waiters.insert(task.borrow().addr(), (task.clone(), vec![me]));
        assert!(shared_pending(&waiter));
        assert!(task.borrow().task_publish(Obj::scalar(42)));
        assert!(!shared_pending(&waiter));
        waiter.tasks.seen_completion = COMPLETION_GENERATION.load(Ordering::Acquire);
        block(&mut waiter).unwrap();
        assert!(waiter.tasks.waiters.is_empty());
    }

    /// A shared promise owned by this runtime may complete remotely only while another runtime or a `PublishedObj`
    /// handoff lives in this same process (never in a single-runtime process or a forked child of another pid).
    #[test]
    fn shared_promise_waits_only_while_another_thread_or_handoff_lives() {
        let mut rt = Rt::new(NoHost);
        let my_id = rt.tasks.id;
        let here = std::process::id();
        let promise = new_promise(&mut rt);
        let task = promise.borrow().task().to_owned();
        promise.mark_mt();
        assert!(task.borrow().task_has_foreign_observer());
        assert!(task.borrow().task_has_shared_resolver());

        let mut state = SharedState::default();
        state.runtimes.insert(my_id, here);
        assert!(!task_may_complete_remotely(task.borrow(), my_id, here, &state));

        // Another runtime or handoff from a parent process before fork() cannot complete in this child.
        state.runtimes.insert(my_id + 1, here.wrapping_add(1));
        state.in_transit.insert(here.wrapping_add(1), 1);
        assert!(!task_may_complete_remotely(task.borrow(), my_id, here, &state));

        // An in-transit handoff in this process keeps waiting until the receiver starts its runtime.
        state.in_transit.insert(here, 1);
        assert!(task_may_complete_remotely(task.borrow(), my_id, here, &state));

        // Once the handoff is consumed, another live runtime in this process still keeps waiting.
        state.in_transit.remove(&here);
        state.runtimes.insert(my_id + 2, here);
        assert!(task_may_complete_remotely(task.borrow(), my_id, here, &state));
        drop(promise);
    }
}
