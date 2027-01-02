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
//! A `TASK` cell holds a value (null until resolved) and an action (its source, function and priority). A failed task
//! publishes its error string as the value with a scalar failure marker in the action field.
//! An unobserved result stays local to its scheduler. Before a completed task crosses runtimes, its host value is
//! converted to a lasting one; a task already observed by another runtime converts its result before completion.
//! While its action runs, or while its promise is unresolved, the action field holds `Unit`. A pending task waiting on another is one of its dependents ([`Tasks::dependents`]); resolving a task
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
    runtimes: rustc_hash::FxHashMap<usize, (u32, bool)>,
    in_transit: rustc_hash::FxHashMap<u32, usize>,
}

static SHARED_STATE: LazyLock<Mutex<SharedState>> = LazyLock::new(Default::default);
const FAILED_ACTION: usize = 1;
/// How long a fiber that can run lets the commands of others go first ([`Tasks::begin_command`]). One of them can wait for
/// what this fiber does next, a cancellation for example, in a loop that never lets the scheduler run out of work.
const COMMAND_TURN: std::time::Duration = std::time::Duration::from_secs(10);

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
pub(crate) fn notify_shared_completion() {
    let (waiting, changed) = &*COMPLETION_WAIT;
    let _guard = waiting.lock().unwrap();
    COMPLETION_GENERATION.fetch_add(1, Ordering::Release);
    changed.notify_all();
}

/// The host's own state of a task (see [`Host::switch_task`]).
#[derive(Default)]
pub struct HostState(pub Option<Box<dyn std::any::Any>>);

/// Where a task that isn't running can go on: in the scope the host has open now, such as a realization's, which the task
/// belongs to (`Here`) or doesn't need (`Anywhere`), or only once the scopes opened since the task's own have ended.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Place {
    Here,
    Anywhere,
    Elsewhere,
}

/// The runtime state a fiber runs with, kept here while it is suspended: the interpreter's frames and stack, the
/// heartbeat count, the standard streams (thread-local in stock), the native context's active runtime, cell context
/// and trap state, and the host's state.
struct Context {
    stack: crate::interp::Stack,
    frames: Vec<u32>,
    trapped_frames: Vec<u32>,
    beats: u64,
    import_thunks: bool,
    streams: [Option<Obj>; 3],
    native_rt: *mut (),
    native_cell_context: *const usize,
    native_trapped: u64,
    native_trap: Option<Trap>,
    capi: crate::capi::FiberState,
    host: HostState,
}

impl Context {
    fn new(stack: crate::interp::Stack) -> Context {
        Context {
            stack,
            frames: Vec::new(),
            trapped_frames: Vec::new(),
            beats: 0,
            import_thunks: false,
            streams: [None, None, None],
            native_rt: std::ptr::null_mut(),
            native_cell_context: &ESCAPED_CONTEXT,
            native_trapped: 0,
            native_trap: None,
            capi: crate::capi::FiberState::default(),
            host: HostState::default(),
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
    /// How many commands had begun when it was suspended.
    suspended_at: Option<u64>,
    /// Since when it can run again.
    ready_since: Option<std::time::Instant>,
    /// Running synchronous dependents of a promise resolved by the event loop, holding the child reap epoch
    /// captured when the outermost callback dispatch began.
    event_callback: Option<u64>,
    /// The event-loop notice of this fiber's background work, if it waits for one.
    io_request: Option<std::rc::Rc<std::cell::Cell<bool>>>,
    /// Whether it waits for a timer of its own ([`sleep`]).
    sleeping: bool,
    /// Whether the scope its task belongs to is closing ([`finish_scope`]): it can't wait any more.
    ended: bool,
    /// Its wait fails: what it waits for comes only after the open scope, to which it belongs ([`waits_in_vain`]).
    in_vain: bool,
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
    /// How many commands have begun, and those running: the fiber of each and its number.
    commands_begun: u64,
    commands: Vec<(usize, u64)>,
    /// Stacks of finished fibers, for new ones.
    pool: Vec<(fiber::Stack, crate::interp::Stack)>,
    /// A finished fiber, whose stacks go to the pool once another runs.
    finished: Option<usize>,
    /// A panic of a fiber, raised again in the fiber that runs next.
    panic: Option<Box<dyn std::any::Any + Send>>,
}

/// The task manager's state.
#[derive(Default)]
pub struct Tasks {
    pub(crate) id: usize,
    /// The tasks (owned) waiting on each pending task, by its address (with the source task kept alive).
    dependents: rustc_hash::FxHashMap<usize, (Obj, Vec<Obj>)>,
    /// Tasks that can start, owned by the scheduler.
    ready: [VecDeque<Obj>; DEDICATED],
    /// Promise results published by the event loop. Their dependents can run once the callbacks return.
    event_completions: VecDeque<Obj>,
    /// The fibers waiting on each pending task, by its address (with the waited-on task kept alive).
    waiters: rustc_hash::FxHashMap<usize, (Obj, Vec<usize>)>,
    seen_completion: u64,
    /// The tasks `IO.cancel` cancelled (owned), by address.
    canceled: rustc_hash::FxHashMap<usize, Obj>,
    /// The host's state of each scheduled task that has not started ([`Host::task_context`]), by address: the task
    /// is owned by a queue, a source's dependents or a fiber while its entry lasts.
    contexts: rustc_hash::FxHashMap<usize, HostState>,
    /// The scope that made each synchronous continuation whose source has no result yet ([`Host::task_scope`]), by address. It has
    /// no state of its own: it runs in the task that completes its source.
    scopes: rustc_hash::FxHashMap<usize, u64>,
    /// The fiber that closes a scope ([`finish_scope`]): what waits there can't be ended, so continuations run on fibers of their own.
    closing: Option<usize>,
    sched: Scheduler,
    pub(crate) sync: sync::Waits,
}

/// Only the thread running a command can park its runtime. Nested
/// waits and a command entered without a runtime have nothing to undo.
pub(crate) fn while_parked<T>(id: usize, wait: impl FnOnce() -> T) -> T {
    struct Resume(usize);
    impl Drop for Resume {
        fn drop(&mut self) {
            if let Some((_, active)) = SHARED_STATE.lock().unwrap().runtimes.get_mut(&self.0) {
                *active = true;
            }
        }
    }

    let parked = id != 0 && SHARED_STATE.lock().unwrap().runtimes.get_mut(&id)
        .is_some_and(|(_, active)| std::mem::take(active));
    let _resume = parked.then(|| {
        notify_shared_completion();
        Resume(id)
    });
    wait()
}

impl Tasks {
    pub(crate) fn new() -> Self {
        let mut tasks = Self::default();
        tasks.id = NEXT_RUNTIME_ID.fetch_add(1, Ordering::Relaxed);
        assert!(tasks.id <= MAX_RUNTIME_ID, "runtime identity exhausted");
        SHARED_STATE.lock().unwrap().runtimes.insert(tasks.id, (std::process::id(), true));
        tasks
    }
    pub fn owner_id(&self) -> usize { self.id }
    pub fn is_active(&self) -> bool {
        SHARED_STATE.lock().unwrap().runtimes.get(&self.id).is_some_and(|(_, running)| *running)
    }
    /// A runtime parked outside its command jobs cannot resolve a promise.
    /// Keep its identity registered so shared tasks still name their owner.
    pub fn set_active(&mut self, active: bool) {
        if let Some((_, running)) = SHARED_STATE.lock().unwrap().runtimes.get_mut(&self.id) {
            *running = active;
        }
        if !active { notify_shared_completion(); }
    }
    /// Whether every other suspended fiber and every unstarted scheduled task's host context satisfies `f`.
    pub fn all_other_task_states(&self, mut f: impl FnMut(&Option<Box<dyn std::any::Any>>) -> bool) -> bool {
        self.sched.fibers.iter().enumerate().all(|(i, fb)| {
            i == self.sched.current || fb.as_ref().is_none_or(|fb| f(&fb.ctx.host.0))
        }) && self.contexts.values().all(|hs| f(&hs.0))
    }
    /// Whether the scheduler still has queued, dependent, waiting, or suspended cooperative tasks.
    pub fn has_pending(&self) -> bool {
        self.ready.iter().any(|q| !q.is_empty())
            || !self.dependents.is_empty()
            || !self.event_completions.is_empty()
            || !self.waiters.is_empty()
            || !self.sched.runnable.is_empty()
            || self.sched.fibers.iter().enumerate().any(|(i, f)| i != self.sched.current && i != 0 && f.is_some())
    }
    /// Whether the scheduler has any queued, dependent, waiting, suspended, non-root, or
    /// host-context-retaining tasks.
    pub fn has_any_work(&self) -> bool {
        self.has_pending()
            || !self.contexts.is_empty()
            || self.sched.current != 0
            || self.sched.fibers.iter().enumerate().any(|(i, f)| i != 0 && f.is_some())
    }
    /// Give up a task that never runs. Another thread can hold it longer, but its action is this one's.
    fn forget(task: Obj) { drop(task.borrow().task_replace_action(Obj::scalar(0))); }
    /// Discard queued tasks and suspended fibers whose elaboration context is ending.
    pub fn end_declaration(&mut self) {
        for queue in &mut self.ready {
            for task in queue.drain(..) {
                self.contexts.remove(&(task.borrow().addr()));
                self.scopes.remove(&(task.borrow().addr()));
                Self::forget(task);
            }
        }
        self.event_completions.clear();
        let s = &mut self.sched;
        for i in 1..s.fibers.len() {
            // Its frames hold references that are never released: the fiber never runs again.
            if i != s.current && let Some(f) = s.fibers[i].take() && let Some(stack) = f.stack {
                s.recycle(stack, f.ctx.stack);
            }
        }
        s.runnable.clear();
        s.commands.retain(|&(f, _)| f == s.current);
        self.waiters.clear();
        self.sync.clear();
        self.canceled.clear();
    }
}

// Fibers.

impl Scheduler {
    /// Only the stack the next spawn will pop keeps any pages, even after a burst of tasks.
    fn recycle(&mut self, stack: fiber::Stack, mut interp: crate::interp::Stack) {
        if let Some((idle, _)) = self.pool.last() {
            idle.release(false);
        }
        stack.release(true);
        interp.release();
        self.pool.push((stack, interp));
    }

    /// Queue fiber `f` to run, at the back or (`front`) the front, unless it is queued already.
    fn queue(&mut self, f: usize, front: bool) {
        let fb = self.fibers[f].as_mut().unwrap();
        if fb.queued {
            return;
        }
        fb.queued = true;
        fb.ready_since.get_or_insert_with(std::time::Instant::now);
        if front { self.runnable.push_front(f) } else { self.runnable.push_back(f) }
    }
}

impl Tasks {
    /// The running fiber begins a command, which the host elaborates in state that all fibers share: those suspended now go
    /// on after it. Returns its number, for `end_command`.
    pub fn begin_command(&mut self) -> u64 {
        let s = &mut self.sched;
        s.commands_begun += 1;
        s.commands.push((s.current, s.commands_begun));
        s.commands_begun
    }
    pub fn end_command(&mut self, number: u64) { self.sched.commands.retain(|&(_, n)| n != number); }
}

/// Whether fiber `f` can go on in the open scope. One that works for a scope around it can't: the open one has the host's
/// state it would go on with.
fn in_place<H: Host>(rt: &Rt<H>, f: usize) -> bool {
    let s = &rt.tasks.sched;
    s.fibers[f].as_ref().is_some_and(|fb| f == s.current || H::task_place(rt, &fb.ctx.host) != Place::Elsewhere)
}

/// Whether a command of another fiber that began while `f` was suspended is still running, for which `f` waits. Not for one
/// that goes on only after the open scope.
fn waits_for_command<H: Host>(rt: &Rt<H>, f: usize) -> bool {
    let s = &rt.tasks.sched;
    let fb = s.fibers[f].as_ref().unwrap();
    let Some(at) = fb.suspended_at else { return false };
    s.commands.iter().any(|&(other, number)| other != f && number > at && in_place(rt, other))
        && fb.ready_since.is_none_or(|t| t.elapsed() < COMMAND_TURN)
}

/// The next fiber to run other than the running one, which no other's command goes before.
fn next_fiber<H: Host>(rt: &mut Rt<H>) -> Option<usize> { take_next(rt, |rt, f| !waits_for_command(rt, f)) }
/// The next fiber to run other than the running one, when nothing else can go on.
fn next_of_any<H: Host>(rt: &mut Rt<H>) -> Option<usize> { take_next(rt, |_, _| true) }

fn take_next<H: Host>(rt: &mut Rt<H>, may_run: impl Fn(&Rt<H>, usize) -> bool) -> Option<usize> {
    let mut i = 0;
    while let Some(&f) = rt.tasks.sched.runnable.get(i) {
        let gone = rt.tasks.sched.fibers[f].is_none() || f == rt.tasks.sched.current;
        if !gone && !(in_place(rt, f) && may_run(rt, f)) {
            i += 1;
            continue;
        }
        let s = &mut rt.tasks.sched;
        s.runnable.remove(i);
        if let Some(fb) = s.fibers[f].as_mut() { fb.queued = false; }
        if !gone { return Some(f); }
    }
    None
}

/// Whether fiber `f`, which is in [`block`], goes on.
fn goes_on<H: Host>(rt: &Rt<H>, f: usize) -> bool { !rt.tasks.sched.fibers[f].as_ref().unwrap().blocked && !waits_for_command(rt, f) }

/// The fibers other than the running one that can run in the open scope, if commands let them.
fn runnable<H: Host>(rt: &Rt<H>) -> impl Iterator<Item = usize> + '_ {
    let s = &rt.tasks.sched;
    s.runnable.iter().copied().filter(move |&f| f != s.current && in_place(rt, f))
}

/// Whether [`next_fiber`] has one.
fn can_go_on<H: Host>(rt: &Rt<H>) -> bool { runnable(rt).any(|f| !waits_for_command(rt, f)) }

/// Whether `task` has no result before the open scope ends, whatever event comes: a task around the scope computes it, or what
/// it waits for. Who resolves a promise isn't known, so one can have its result any time.
pub fn completes_after_scope<H: Host>(rt: &Rt<H>, task: Ref<'_>) -> bool { completes_after(rt, task, &mut Default::default()) }

/// `known` has the answers so far, by the tasks' addresses. Tasks that wait for each other don't wait for the scope's end, so a
/// task has the answer no while its own is looked for.
fn completes_after<H: Host>(rt: &Rt<H>, task: Ref<'_>, known: &mut rustc_hash::FxHashMap<usize, bool>) -> bool {
    if !matches!(value(rt, task), Ok(None)) { return false; }
    if let Some(&answer) = known.get(&task.addr()) { return answer; }
    known.insert(task.addr(), false);
    let is_task = |other: &Obj| other.borrow().addr() == task.addr();
    let computes = |f: &Option<Fiber>| f.as_ref().is_some_and(|f| f.task.as_ref().is_some_and(is_task));
    let dependent = || rt.tasks.dependents.values().find_map(|(source, waiting)| Some((source, waiting.iter().find(|t| is_task(t))?)));
    let answer = if let Some(i) = rt.tasks.sched.fibers.iter().position(computes) {
        !in_place(rt, i) || waits_after(rt, i, known)
    } else if let Some(work) = rt.background_tasks.iter().find(|work| is_task(&work.task)) {
        work.place(rt) == Place::Elsewhere
    } else if let Some(queued) = rt.tasks.ready.iter().flatten().find(|t| is_task(t)) {
        !can_start(rt, queued)
    } else if let Some((source, task)) = dependent() {
        !can_start(rt, task) || completes_after(rt, source.borrow(), known)
    } else { false };
    known.insert(task.addr(), answer);
    answer
}

/// Whether fiber `f` waits only for tasks that have no result before the open scope ends.
fn waits_after<H: Host>(rt: &Rt<H>, f: usize, known: &mut rustc_hash::FxHashMap<usize, bool>) -> bool {
    if !rt.tasks.sched.fibers[f].as_ref().is_some_and(|f| f.blocked) { return false; }
    let mut awaited = rt.tasks.waiters.values().filter(|(_, waiting)| waiting.contains(&f)).peekable();
    awaited.peek().is_some() && awaited.all(|(task, _)| completes_after(rt, task.borrow(), known))
}

/// A fiber of the open scope whose wait can't end before the scope does, which ends only after the fiber.
fn waits_in_vain<H: Host>(rt: &Rt<H>) -> Option<usize> {
    let s = &rt.tasks.sched;
    let is_here = |i: usize| match &s.fibers[i] {
        Some(_) if i == s.current => H::task_scope(rt).is_some_and(|scope| H::scope_place(rt, scope) == Place::Here),
        Some(f) => H::task_place(rt, &f.ctx.host) == Place::Here,
        None => false,
    };
    (0..s.fibers.len()).find(|&i| is_here(i) && waits_after(rt, i, &mut Default::default()))
}

/// End the wait of a fiber that [`waits_in_vain`]: whether there was one.
fn end_vain_wait<H: Host>(rt: &mut Rt<H>) -> bool {
    let Some(i) = waits_in_vain(rt) else { return false };
    rt.tasks.sched.fibers[i].as_mut().unwrap().in_vain = true;
    wake(rt, i);
    true
}

/// Whether [`next_of_any`] has one.
fn can_run<H: Host>(rt: &Rt<H>) -> bool { runnable(rt).next().is_some() }

/// The running fiber's index, making the thread's own fiber the first when none has run yet.
fn current<H: Host>(rt: &mut Rt<H>) -> usize {
    let s = &mut rt.tasks.sched;
    if s.fibers.is_empty() {
        s.fibers.push(Some(Fiber { stack: None, sp: std::ptr::null_mut(), ctx: Context::new(crate::interp::Stack::none()), blocked: false, queued: false, suspended_at: None, ready_since: None, event_callback: None, io_request: None, sleeping: false, ended: false, in_vain: false, start: None, task: None }));
    }
    s.current
}

/// Exchange the runtime's state with context `ctx`.
fn swap_context<H: Host>(rt: &mut Rt<H>, ctx: &mut Context, saving: bool) {
    std::mem::swap(&mut rt.stack, &mut ctx.stack);
    std::mem::swap(&mut rt.frames, &mut ctx.frames);
    std::mem::swap(&mut rt.trapped_frames, &mut ctx.trapped_frames);
    std::mem::swap(&mut rt.import_thunks, &mut ctx.import_thunks);
    // `file_name_ptr` and `file_name_observed` are intentionally shared across fibers of the module:
    // any task observing the module's `fileName` marks it observed for the module.
    if let Some(st) = rt.native.as_mut() {
        ctx.native_rt = st.ctx.rt.replace(ctx.native_rt);
        ctx.native_cell_context = st.ctx.cell_context.replace(ctx.native_cell_context);
        ctx.native_trapped = st.ctx.trapped.replace(ctx.native_trapped);
        std::mem::swap(&mut st.trap, &mut ctx.native_trap);
    }
    crate::capi::swap_fiber_state(&mut ctx.capi);
    let beats = if saving { H::heartbeats(rt) } else { 0 };
    // The host swaps each fiber's fractional work with its registers.
    // Only the whole counter is thread-local. IO.setNumHeartbeats would
    // also discard the fraction of the task that is about to resume.
    crate::obj::set_heartbeats(ctx.beats);
    ctx.beats = beats;
    let streams = rt.io.take_streams();
    rt.io.set_streams(std::mem::replace(&mut ctx.streams, streams));
}

/// Suspend the running fiber and run fiber `next`; return when the running fiber runs again.
fn switch_to<H: Host>(rt: &mut Rt<H>, next: usize) {
    let cur = rt.tasks.sched.current;
    debug_assert_ne!(cur, next);
    let begun = rt.tasks.sched.commands_begun;
    let fiber = rt.tasks.sched.fibers[cur].as_mut().unwrap();
    let suspended_here = fiber.suspended_at.is_none();
    fiber.suspended_at.get_or_insert(begun);
    // The running fiber's state goes to its context, then the next one's comes out of its own.
    let mut ctx = std::mem::replace(&mut rt.tasks.sched.fibers[cur].as_mut().unwrap().ctx, Context::new(crate::interp::Stack::none()));
    let next_top = rt.tasks.sched.fibers[next].as_ref().unwrap().stack.as_ref().map(|s| s.top());
    let mut next_ctx = std::mem::replace(&mut rt.tasks.sched.fibers[next].as_mut().unwrap().ctx, Context::new(crate::interp::Stack::none()));
    // `ctx` holds an empty state; exchanging it takes the running fiber's out of the runtime, and exchanging the next
    // fiber's puts it in.
    swap_context(rt, &mut ctx, true);
    let finished = rt.tasks.sched.finished == Some(cur);
    H::switch_task(rt, &mut ctx.host, &mut next_ctx.host, finished, next_top);
    std::mem::swap(&mut ctx, &mut next_ctx);
    swap_context(rt, &mut ctx, false);
    // `next_ctx` is the running fiber's state now; `ctx` is the empty one the next fiber's took the place of.
    rt.tasks.sched.fibers[cur].as_mut().unwrap().ctx = next_ctx;
    drop(ctx);
    rt.tasks.sched.current = next;
    let save: *mut fiber::Sp = &mut rt.tasks.sched.fibers[cur].as_mut().unwrap().sp;
    let to = rt.tasks.sched.fibers[next].as_ref().unwrap().sp;
    crate::segv::run_on(rt.tasks.sched.fibers[next].as_ref().unwrap().stack.as_ref().map(|s| s.guard()));
    unsafe { fiber::switch(save, to) };
    if suspended_here {
        let fiber = rt.tasks.sched.fibers[cur].as_mut().unwrap();
        (fiber.suspended_at, fiber.ready_since) = (None, None);
    }
    resumed(rt);
}

/// After a fiber resumes: the stacks of a finished one go to the pool, and a panic of another is raised here.
fn resumed<H: Host>(rt: &mut Rt<H>) {
    let s = &mut rt.tasks.sched;
    if let Some(i) = s.finished.take() {
        s.runnable.retain(|&x| x != i);
        if let Some(f) = s.fibers[i].take() {
            let stack = f.stack.expect("a finished fiber's own stack");
            s.recycle(stack, f.ctx.stack);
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
    rt.tasks.sched.finished = Some(cur);
    let next = next_fiber(rt).or_else(|| {
        rt.tasks.sched.commands.iter().rev().map(|&(f, _)| f).find(|&f| f != cur && in_place(rt, f))
    }).unwrap_or_else(|| {
        // None can run: a blocked fiber of the open scope runs, to find that out itself (the one that opened it, or
        // outside of any the thread's own, which a wait always reaches).
        let place = |i: usize| rt.tasks.sched.fibers[i].as_ref().filter(|_| i != cur).map(|fb| H::task_place(rt, &fb.ctx.host));
        let fibers = 0..rt.tasks.sched.fibers.len();
        fibers.clone().find(|&i| place(i) == Some(Place::Here)).or_else(|| fibers.clone().find(|&i| place(i).is_some()))
            .expect("a fiber besides a finished one")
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
            let trail = rt.trap_frames();
            fail_task(rt, failed_task.borrow(), with_trail(e, &trail));
        }
    });
    let s = &mut rt.tasks.sched;
    let mut ctx = Context::new(interp);
    ctx.host = host;
    let fiber = Fiber { stack: Some(stack), sp, ctx, blocked: false, queued: false, suspended_at: None, ready_since: None, event_callback: None, io_request: None, sleeping: false, ended: false, in_vain: false, start: Some(start), task: Some(task) };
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
        TaskLocalPublish::Escaped(v) => {
            let v = stored(rt, t, v)?;
            t.task_mark_result_converted();
            match t.task_try_publish_escaped(v) {
                TaskLocalPublish::Published => {}
                TaskLocalPublish::Observed(v) => {
                    v.mark_mt();
                    if t.task_publish(v) { notify_shared_completion(); }
                }
                TaskLocalPublish::Escaped(_) | TaskLocalPublish::AlreadyResolved => panic!("a task resolves once"),
            }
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
/// run. Fails when nothing can wake it: no fiber can run and the loop has nothing to wait for. Once woken, it lets the
/// commands that others began meanwhile end first ([`Tasks::begin_command`]).
pub(crate) fn block<H: Host>(rt: &mut Rt<H>) -> R<()> {
    let cur = current(rt);
    let ended = |rt: &Rt<H>| rt.tasks.sched.fibers[cur].as_ref().unwrap().ended;
    let blocked = |rt: &Rt<H>| rt.tasks.sched.fibers[cur].as_ref().unwrap().blocked;
    if ended(rt) { return trap(SCOPE_ENDED); }
    let begun = rt.tasks.sched.commands_begun;
    let fiber = rt.tasks.sched.fibers[cur].as_mut().unwrap();
    fiber.blocked = true;
    fiber.suspended_at = Some(begun);
    let result = (|| {
        let in_vain = |rt: &Rt<H>| rt.tasks.sched.fibers[cur].as_ref().unwrap().in_vain;
        while !ended(rt) && !in_vain(rt) && !goes_on(rt, cur) {
            if let Some(next) = next_fiber(rt) {
                // Woken already, and only letting a command go first: no other event wakes it.
                if !blocked(rt) { rt.tasks.sched.queue(cur, false); }
                switch_to(rt, next);
            } else if !run_ready(rt)? {
                // Both can wake a fiber without starting one.
                let goes_on = |rt: &Rt<H>| goes_on(rt, cur) || can_go_on(rt);
                if process_shared_completions(rt, true)? || goes_on(rt) || end_vain_wait(rt) { continue; }
                if wait_for_threads(rt, |rt| !goes_on(rt))? { continue; }
                if !blocked(rt) || can_run(rt) {
                    if crate::prims::uv::poll_nowait(rt)? {
                        // What the events made ready goes first. Else an event of the command's comes, or the end of the turn.
                        std::thread::sleep(std::time::Duration::from_millis(1));
                    } else if !blocked(rt) {
                        // The command waits for a fiber that lets it go first.
                        break;
                    } else if let Some(next) = next_of_any(rt) {
                        switch_to(rt, next);
                    }
                } else if !crate::prims::uv::run_once(rt)? {
                    return trap(if rt.tasks.sched.runnable.is_empty() && rt.tasks.ready.iter().all(VecDeque::is_empty) {
                        "waiting on something no running task or event can bring about"
                    } else { IN_VAIN });
                }
            }
        }
        if ended(rt) { trap(SCOPE_ENDED) } else if in_vain(rt) { trap(IN_VAIN) } else { Ok(()) }
    })();
    let fiber = rt.tasks.sched.fibers[cur].as_mut().unwrap();
    (fiber.blocked, fiber.in_vain) = (false, false);
    (fiber.suspended_at, fiber.ready_since) = (None, None);
    result
}

/// How a task fails that waits when the scope it belongs to closes.
const SCOPE_ENDED: &str = "a task ends with the realization it was started in";

/// How a wait fails that can't end before the scope it is in does.
const IN_VAIN: &str = "waiting inside a realization or a command's linters on a task of the elaboration around them, which goes on only after them";

/// If a task waits for another thread, wait a moment for one of those to complete it, unless something else happened that
/// `idle` no longer holds after.
fn wait_for_threads<H: Host>(rt: &mut Rt<H>, idle: impl Fn(&Rt<H>) -> bool) -> R<bool> {
    if !shared_pending(rt) { return Ok(false); }
    poll(rt, idle, std::time::Duration::from_millis(10))?;
    Ok(true)
}

/// Deliver the events and other threads' results that are there. With none, and while `idle` holds, wait up to `time` for a
/// thread's: whether it waited.
fn poll<H: Host>(rt: &mut Rt<H>, idle: impl Fn(&Rt<H>) -> bool, time: std::time::Duration) -> R<bool> {
    let before = COMPLETION_GENERATION.load(Ordering::Acquire);
    crate::prims::uv::poll_nowait(rt)?;
    if !idle(rt) || can_go_on(rt) || process_shared_completions(rt, true)? { return Ok(false); }
    let (waiting, changed) = &*COMPLETION_WAIT;
    let guard = waiting.lock().unwrap();
    if COMPLETION_GENERATION.load(Ordering::Acquire) == before {
        drop(changed.wait_timeout(guard, time).unwrap());
    }
    Ok(true)
}

/// The tasks still running or queued when a program's `main` returns, run to their end, as stock's task manager
/// finalization (`lean_finalize_task_manager`, after `main`) waits for them: the other fibers, the queued tasks and the
/// event loop, until none is left or nothing can make progress.
pub fn finish<H: Host>(rt: &mut Rt<H>) -> R<()> {
    let cur = current(rt);
    loop {
        let others = rt.tasks.sched.fibers.iter().enumerate().any(|(i, f)| i != cur && f.is_some());
        if !others && rt.tasks.ready.iter().all(VecDeque::is_empty) {
            return Ok(());
        }
        if !step(rt, cur)? && !crate::prims::uv::run_once(rt)? {
            return Ok(());
        }
    }
}

/// Let another task make a step; whether any could. The running fiber runs again once the others wait or finish.
fn step<H: Host>(rt: &mut Rt<H>, cur: usize) -> R<bool> {
    rt.tasks.sched.queue(cur, false);
    if let Some(next) = next_fiber(rt) {
        switch_to(rt, next);
        return Ok(true);
    }
    // A task can have been woken without that one was started.
    if run_ready(rt)? || can_go_on(rt) { return Ok(true); }
    // The running fiber waits for all of them. One lets another fiber's command go first while an event can bring that on.
    if !can_run(rt) { return Ok(false); }
    let others = |rt: &Rt<H>| rt.tasks.sched.commands.iter().any(|&(f, _)| f != cur && in_place(rt, f));
    if others(rt) && crate::prims::uv::poll_nowait(rt)? {
        std::thread::sleep(std::time::Duration::from_millis(1));
    } else {
        rt.tasks.sched.queue(cur, false);
        if let Some(next) = next_of_any(rt) { switch_to(rt, next); }
    }
    Ok(true)
}

/// Let the other tasks run until `done`, or until none of them, no event and no other thread can bring them on. What can't be done
/// before the open scope ends ([`completes_after_scope`]) is `done`'s to leave out: an unrelated event can go on for long.
pub fn run_until<H: Host>(rt: &mut Rt<H>, done: impl Fn(&Rt<H>) -> bool) -> R<()> {
    let cur = current(rt);
    while !done(rt) && (step(rt, cur)? || done(rt) || end_vain_wait(rt) || wait_for_threads(rt, |rt| !done(rt) && !can_go_on(rt))? || crate::prims::uv::run_once(rt)?) {}
    Ok(())
}

/// How many milliseconds a scope waits at its end for the sleeps, blocking calls and other threads that its tasks wait for: only
/// those in which nothing could run count. So a task that sleeps for no time again and again isn't stopped, like one that never waits.
const SCOPE_END: u32 = if cfg!(test) { 300 } else { 10_000 };

/// Run the tasks that belong to the open scope to their end, before the running fiber closes it. A task that waits for
/// something else, or longer than [`SCOPE_END`], which is told on the standard error stream, fails in its wait, and with it what
/// waits on it: stock's go on, until the process ends. So does a continuation whose source has no result yet: it would run with
/// the state of whoever completes that. Nothing else keeps the scope open, such as an event that a task around it waits for.
pub fn finish_scope<H: Host>(rt: &mut Rt<H>) {
    let cur = current(rt);
    let is_own = |rt: &Rt<H>, i: usize| i != cur
        && rt.tasks.sched.fibers[i].as_ref().is_some_and(|f| H::task_place(rt, &f.ctx.host) == Place::Here);
    let started = |rt: &Rt<H>| (0..rt.tasks.sched.fibers.len()).find(|&i| is_own(rt, i));
    let supplied = |rt: &Rt<H>| rt.background_tasks.iter().any(|work| work.place(rt) == Place::Here);
    let unfinished = |rt: &Rt<H>| started(rt).is_some() || supplied(rt)
        || rt.tasks.ready.iter().flatten().any(|t| start_place(rt, t) == Place::Here);
    let continuations = |rt: &Rt<H>| rt.tasks.dependents.values().any(|(_, waiting)| waiting.iter().any(|t| start_place(rt, t) == Place::Here));
    // Whether something that only its own tasks started can bring one of them on.
    let can_wait = |rt: &Rt<H>| supplied(rt)
        || rt.tasks.sched.fibers.iter().enumerate().any(|(i, f)| is_own(rt, i) && f.as_ref().is_some_and(|f| f.sleeping || f.io_request.is_some()))
        || {
            let state = SHARED_STATE.lock().unwrap();
            rt.tasks.waiters.values().any(|(task, waiting)| waiting.iter().any(|&i| is_own(rt, i))
                && task_may_complete_remotely(task.borrow(), rt.tasks.id, std::process::id(), &state))
        };
    let outer = rt.tasks.closing.replace(cur);
    let (mut waits, mut is_late, mut is_polled) = (0, false, false);
    loop {
        // What is complete already is delivered first, also when only a continuation is left to run.
        let stepped = loop {
            let stepped = step(rt, cur);
            if !matches!(stepped, Ok(true)) || !unfinished(rt) { break stepped; }
        };
        if stepped.is_ok() && crate::obj::has_dropped_promises() { continue; }
        if !std::mem::replace(&mut is_polled, true) && (unfinished(rt) || continuations(rt)) && crate::prims::uv::poll_nowait(rt).is_ok() { continue; }
        if !unfinished(rt) { break; }
        if can_wait(rt) {
            is_late |= waits >= SCOPE_END;
            if !is_late && let Ok(waited) = poll(rt, unfinished, std::time::Duration::from_millis(1)) {
                waits += u32::from(waited);
                continue;
            }
        }
        let Some(i) = started(rt) else { break };
        rt.tasks.sched.fibers[i].as_mut().expect("a task of the scope").ended = true;
        wake(rt, i);
        // It runs until it has failed, as every further wait fails too.
        while rt.tasks.sched.fibers[i].as_ref().is_some_and(|f| f.ended) {
            let s = &mut rt.tasks.sched;
            s.runnable.retain(|&f| f != i);
            s.fibers[i].as_mut().expect("a task of the scope").queued = false;
            s.queue(cur, true);
            switch_to(rt, i);
        }
    }
    let mut left = Vec::new();
    while let Some(i) = rt.background_tasks.iter().position(|work| work.place(rt) == Place::Here) {
        left.push(rt.background_tasks.remove(i).task);
    }
    let mut dependents = std::mem::take(&mut rt.tasks.dependents);
    for (_, waiting) in dependents.values_mut() {
        left.extend(waiting.extract_if(.., |t| start_place(rt, t) == Place::Here));
    }
    dependents.retain(|_, (_, waiting)| !waiting.is_empty());
    rt.tasks.dependents = dependents;
    for task in left { fail_task(rt, task.borrow(), Trap(SCOPE_ENDED.into())); }
    rt.tasks.closing = outer;
    if is_late {
        let _ = crate::prims::io::eprintln(rt, &format!("warning: a task still ran {} s after the elaboration that started it, and was ended", SCOPE_END / 1000));
    }
}

/// Make fiber `f` runnable if it waits.
pub(crate) fn wake<H: Host>(rt: &mut Rt<H>, f: usize) {
    let s = &mut rt.tasks.sched;
    if let Some(Some(fb)) = s.fibers.get_mut(f) {
        if fb.blocked {
            fb.blocked = false;
            fb.ready_since = Some(std::time::Instant::now());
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
    let mut changed = false;
    let sources: Vec<Obj> = rt.tasks.dependents.values()
        .filter(|(t, _)| t.borrow().task_result().is_some())
        .map(|(t, _)| t.clone())
        .collect();
    for task in sources {
        match value(rt, task.borrow()) {
            Ok(Some(_)) => {
                run_dependents(rt, task.borrow())?;
                changed = true;
            }
            Err(error) => {
                wake_waiters(rt, task.borrow());
                for dependent in rt.tasks.dependents.remove(&task.borrow().addr()).map_or_else(Vec::new, |(_, deps)| deps) {
                    fail_task(rt, dependent.borrow(), Trap(error.0.clone()));
                }
                changed = true;
            }
            Ok(None) => {}
        }
    }
    let waiters: Vec<Obj> = rt.tasks.waiters.values()
        .filter(|(t, _)| t.borrow().task_result().is_some())
        .map(|(t, _)| t.clone())
        .collect();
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
        for task in self.ready.iter_mut().flat_map(|q| q.drain(..)) { Self::forget(task); }
        for task in self.dependents.drain().flat_map(|(_, (_, waiting))| waiting) { Self::forget(task); }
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
        state.runtimes.iter().any(|(&id, &(pid, active))| id != my_id && pid == here && active)
            || state.in_transit.get(&here).copied().unwrap_or(0) > 0
    };
    if owner == my_id {
        task.task_action_scalar().is_some() && task.task_has_shared_resolver() && has_other_thread()
    } else if owner == ESCAPED_CONTEXT {
        has_other_thread()
    } else {
        state.runtimes.get(&owner) == Some(&(here, true))
    }
}

/// Whether a task this runtime waits on is pending on another thread of this process, which may complete it: one of
/// another runtime made in this process, or a promise of this runtime whose resolver (`PROMISE`) was shared across
/// threads while another runtime or handoff lives in this process. Storing only a promise's read-only `Task` handle in
/// a shared cell sets foreign observation without sharing its resolver, so a leaked local promise fails instead of
/// waiting forever.
fn shared_pending<H: Host>(rt: &Rt<H>) -> bool {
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

fn action(kind: u8, source: Obj, function: Obj, priority: usize) -> Obj {
    Obj::ctor(kind, [source, function, Obj::scalar(priority)], 0)
}

/// A pending task stays single-threaded until published across runtimes by `mark_mt` or `mark_persistent`.
pub(super) fn pending_task<H: Host>(rt: &mut Rt<H>, action: Obj) -> Obj {
    Obj::pending_task(action, rt.tasks.id)
}

fn pure_task<H: Host>(rt: &mut Rt<H>, result: Obj) -> Obj {
    let lasting = lasting_without_conversion(rt, result.borrow());
    let task = Obj::completed_task(result, rt.tasks.id);
    if lasting { task.borrow().task_mark_result_converted(); }
    task
}

/// A completed task's value, without running any work. The payload
/// of a failed task is its trap text, never a value of the result type.
pub fn try_result(task: Ref<'_>) -> R<Option<Ref<'_>>> {
    let Some(value) = task.task_result() else { return Ok(None) };
    if task.task_action_scalar() == Some(FAILED_ACTION) {
        return Err(Trap(value.str().to_owned()));
    }
    Ok(Some(value))
}

fn value<H: Host>(_rt: &Rt<H>, task: Ref<'_>) -> R<Option<Obj>> {
    Ok(try_result(task)?.map(Ref::to_owned))
}

/// Execute a ready action. For a bind whose resulting task is pending, the next action forwards its value.
fn advance<H: Host>(rt: &mut Rt<H>, task: Ref<'_>) -> R<()> {
    let state = task.task_replace_action(Obj::scalar(0));
    let a = state.borrow();
    let kind = a.tag();
    let argument = if kind & START != 0 {
        Obj::scalar(0)
    } else {
        a.field(0).task_result_owned().expect("completed source task")
    };
    let result = if kind & FORWARD != 0 {
        argument
    } else {
        let f = a.field(1).to_owned();
        with_task(rt, kind & SYNC == 0, |rt| {
            if kind & (START | IO) == IO { rt.apply_obj(f, [argument, Obj::scalar(0)]) } else { rt.apply_obj(f, [argument]) }
        })?
    };
    flush_dropped_promises(rt)?;
    if kind & BIND == 0 {
        return complete(rt, task, result);
    }
    let inner = result;
    if let Some(res) = value(rt, inner.borrow())? {
        return complete(rt, task, res);
    }
    let forward = action(FORWARD | (kind & (SYNC | IO)), inner.clone(), Obj::scalar(0), a.field(2).unbox());
    let rc = task.ref_count();
    if rc < 0 {
        forward.mark_mt();
    } else if rc == 0 {
        forward.borrow().lasting();
    }
    drop(task.task_replace_action(forward));
    wait_on(rt, inner.borrow(), task);
    process_shared_completions(rt, false)?;
    Ok(())
}

/// Keep the pending task until its source completes. The action holds the source alive.
fn wait_on<H: Host>(rt: &mut Rt<H>, source: Ref<'_>, task: Ref<'_>) {
    if source.task_result().is_none() && source.task_owner() != rt.tasks.id {
        source.task_observe();
    }
    rt.tasks.dependents.entry(source.addr()).or_insert_with(|| (source.to_owned(), Vec::new())).1.push(task.to_owned());
    // An incomplete source needs no forced scan: `task_publish` stores the result before
    // `notify_shared_completion` bumps the completion counter, and the dependent is already
    // registered above, so any concurrent completion is either visible here or bumps the counter.
    if source.task_result().is_some() {
        rt.tasks.seen_completion = u64::MAX;
    }
}

fn with_trail(error: Trap, trail: &str) -> Trap {
    if trail.is_empty() || error.is_missing_extern() {
        error
    } else {
        Trap(format!("{} (in {trail})", error.0))
    }
}

fn fail_task<H: Host>(rt: &mut Rt<H>, task: Ref<'_>, error: Trap) {
    let mut failed = vec![task.to_owned()];
    while let Some(task) = failed.pop() {
        let t = task.borrow();
        rt.tasks.contexts.remove(&t.addr());
        rt.tasks.scopes.remove(&t.addr());
        // One of its synchronous continuations failed after it had its result.
        if t.task_result().is_some() { continue; }
        let message = Obj::string(&error.0);
        message.mark_mt();
        drop(t.task_replace_action(Obj::scalar(FAILED_ACTION)));
        t.task_mark_result_converted();
        t.task_mark_result_stable();
        let observed = t.task_publish(message);
        wake_waiters(rt, t);
        if let Some((_, deps)) = rt.tasks.dependents.remove(&t.addr()) {
            failed.extend(deps);
        }
        if observed { notify_shared_completion(); }
    }
}

/// Schedule a dependent after its source gets its value. Synchronous continuations, and a bind's step forwarding
/// the value of the task its function returned (which runs no Lean code), run in the resolver. A continuation from a scope
/// around the open one waits for its own, as a task that is queued there.
fn schedule<H: Host>(rt: &mut Rt<H>, task: Obj) -> R<()> {
    let action = task.borrow().task_action_owned();
    let kind = action.borrow().tag();
    if kind & IO == 0 && task.borrow().is_sole_reference() {
        rt.tasks.contexts.remove(&task.borrow().addr());
        rt.tasks.scopes.remove(&task.borrow().addr());
        return Ok(());
    }
    if kind & (SYNC | FORWARD) == 0 || !can_start(rt, &task) {
        let priority = action.borrow().field(2).unbox();
        if priority == DEDICATED && can_start(rt, &task) {
            start_task(rt, task);
        } else {
            rt.tasks.ready[priority.min(DEDICATED - 1)].push_back(task);
        }
        return Ok(());
    }
    if kind & (SYNC | FORWARD) == SYNC && rt.tasks.closing == Some(rt.tasks.sched.current) {
        start_task(rt, task);
        return Ok(());
    }
    rt.tasks.scopes.remove(&task.borrow().addr());
    if let Err(error) = advance(rt, task.borrow()) {
        let trail = rt.peek_trap_frames();
        fail_task(rt, task.borrow(), with_trail(Trap(error.0.clone()), &trail));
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
            cancel(rt, t.borrow());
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
    let mut error = None;
    for address in take_dropped_promises() {
        // A waiter or dependent owns the task. The address alone may refer to a freed cell.
        let task = rt.tasks.dependents.get(&address).map(|(t, _)| t.clone())
            .or_else(|| rt.tasks.waiters.get(&address).map(|(t, _)| t.clone()));
        if let Some(task) = task && task.borrow().task_result().is_some() && let Err(e) = run_dependents(rt, task.borrow()) {
            error.get_or_insert(e);
        }
    }
    error.map_or(Ok(()), Err)
}

/// A pure task whose only reference is the queue entry can be dropped.
fn start_task<H: Host>(rt: &mut Rt<H>, task: Obj) -> bool {
    let address = task.borrow().addr();
    let host = match rt.tasks.contexts.remove(&address) {
        Some(host) => host,
        // A synchronous continuation has none.
        None => {
            rt.tasks.scopes.remove(&address);
            H::task_context(rt)
        }
    };
    if task.borrow().is_sole_reference() && task.borrow().task_action_owned().borrow().tag() & IO == 0 {
        return false;
    }
    let running = task.clone();
    spawn(rt, task, host, move |rt| advance(rt, running.borrow()));
    true
}

/// A synchronous continuation runs as part of the callback that published its source task,
/// even though the interpreter dispatches it after the foreign callback returns. Returns the
/// process-wide child reap epoch captured when the callback dispatch began.
pub(crate) fn event_callback_epoch<H: Host>(rt: &mut Rt<H>) -> Option<u64> {
    let i = current(rt);
    rt.tasks.sched.fibers[i].as_ref().unwrap().event_callback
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
        let i = current(rt);
        let prev = rt.tasks.sched.fibers[i].as_ref().unwrap().event_callback;
        let epoch = prev.unwrap_or_else(leap_sys::process::reap_epoch);
        rt.tasks.sched.fibers[i].as_mut().unwrap().event_callback = Some(epoch);
        let result = run_dependents(rt, task.borrow());
        rt.tasks.sched.fibers[i].as_mut().unwrap().event_callback = prev;
        result?;
    }
    Ok(dispatched)
}

/// Start every queued task, each until it ends or first waits, before the running fiber opens a scope of the host: none of
/// them goes on in that scope.
pub fn start_queued<H: Host>(rt: &mut Rt<H>) -> R<()> {
    while run_ready(rt)? {}
    Ok(())
}

fn run_ready<H: Host>(rt: &mut Rt<H>) -> R<bool> {
    loop {
        run_dropped_promises(rt)?;
        process_shared_completions(rt, false)?;
        match start_next(rt) {
            Some(false) => {}
            started => return Ok(started.is_some()),
        }
    }
}

/// Where a task that hasn't started can.
fn start_place<H: Host>(rt: &Rt<H>, task: &Obj) -> Place {
    let address = task.borrow().addr();
    match (rt.tasks.contexts.get(&address), rt.tasks.scopes.get(&address)) {
        (Some(state), _) => H::task_place(rt, state),
        (None, Some(&scope)) => H::scope_place(rt, scope),
        (None, None) => Place::Anywhere,
    }
}

/// Whether task `task`, which hasn't started, can start in the open scope.
fn can_start<H: Host>(rt: &Rt<H>, task: &Obj) -> bool { start_place(rt, task) != Place::Elsewhere }

/// Start the next queued task, if there is one that can start in the open scope: whether it started, or had no one left to run
/// for.
fn start_next<H: Host>(rt: &mut Rt<H>) -> Option<bool> {
    let (q, i) = (0..DEDICATED).rev().find_map(|q| {
        let i = rt.tasks.ready[q].iter().position(|task| can_start(rt, task))?;
        Some((q, i))
    })?;
    let task = rt.tasks.ready[q].remove(i).expect("a queued task");
    Some(start_task(rt, task))
}

fn task_value<H: Host>(rt: &mut Rt<H>, task: Obj) -> R<Obj> {
    loop {
        if let Some(result) = value(rt, task.borrow())? {
            return Ok(result);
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
    let wait_source = (!ready).then(|| source.clone());
    // Lean's alloc_task shares the whole action, including a pure source task and a
    // synchronous continuation that had to wait for its source.
    let action = action(kind, source, f, priority);
    action.borrow().mark_task_shared();
    let task = pending_task(rt, action);
    // A scheduled task starts from what its creator has now, whenever it runs; a synchronous continuation runs in
    // the task that resolves its source.
    if kind & SYNC == 0 {
        let host = H::task_context(rt);
        rt.tasks.contexts.insert(task.borrow().addr(), host);
    }
    if let Some(src) = wait_source {
        if kind & SYNC != 0 && let Some(scope) = H::task_scope(rt) { rt.tasks.scopes.insert(task.borrow().addr(), scope); }
        wait_on(rt, src.borrow(), task.borrow());
        process_shared_completions(rt, false)?;
    } else {
        schedule(rt, task.clone())?;
    }
    Ok(task)
}

fn map_or_bind<H: Host>(rt: &mut Rt<H>, kind: u8, source: Obj, f: Obj, prio: Obj, sync: u8) -> R<Obj> {
    if sync != 0 && let Some(val) = value(rt, source.borrow())? {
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
/// Wait for the first task in `tasks` (`List (Task α)`) to complete, returning `(task_addr, value)`.
fn io_wait_any_task<H: Host>(rt: &mut Rt<H>, tasks: Ref<'_>) -> R<(usize, Obj)> {
    loop {
        let mut l = tasks;
        while !l.is_scalar() {
            let t = l.field(0);
            if let Some(v) = value(rt, t)? {
                return Ok((t.addr(), v));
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
        io_wait_any_task(rt, tasks).map(|(_, v)| v)
    }
}
crate::prim! {
    /// `IO.getTaskState (t : @&)`: waiting (0), running (1) or finished (2).
    pub(crate) fn io_task_state(rt, _t: Erased, t: Ref, _w: Erased) -> u8 {
        capi_io_task_state(rt, t)
    }
}
/// Mark task `t` cancelled.
fn cancel<H: Host>(rt: &mut Rt<H>, t: Ref<'_>) {
    rt.tasks.canceled.entry(t.addr()).or_insert_with(|| t.to_owned());
}
crate::prim! {
    /// `IO.cancel (t : @&)`: the task, and the tasks that come to depend on it, see `IO.checkCanceled` true.
    pub(crate) fn io_cancel(rt, _t: Erased, t: Ref, _w: Erased) -> Obj {
        capi_io_cancel(rt, t)?;
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `IO.checkCanceled`: whether the running task was cancelled.
    pub(crate) fn io_check_canceled(rt, _w: Erased) -> bool {
        capi_io_check_canceled(rt)
    }
}

// Promises.

/// `IO.Promise α`: a cell holding its pending result task.
pub enum Promise {}

impl crate::obj::Erasable for Promise {}

/// A new promise. A promise owns its pending result task. Dropping the promise resolves an unfulfilled result to
/// `none`.
pub fn new_promise<H: Host>(rt: &mut Rt<H>) -> Obj<Promise> {
    let task = pending_task(rt, Obj::scalar(0));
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
        TaskLocalPublish::Escaped(r) => {
            let result = stored(rt, task, r)?;
            task.task_mark_result_converted();
            match task.task_try_publish_escaped(result) {
                TaskLocalPublish::Published => {}
                TaskLocalPublish::Observed(result) => {
                    result.mark_mt();
                    let Some(observed) = task.task_try_publish(result) else {
                        return Ok(());
                    };
                    if observed { notify_shared_completion(); }
                }
                TaskLocalPublish::AlreadyResolved => return Ok(()),
                TaskLocalPublish::Escaped(_) => unreachable!(),
            }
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
        Ok(new_promise(rt))
    }
}
crate::prim! {
    /// `IO.Promise.resolve (v) (p : @&) (world)`: the first resolution wins.
    pub(crate) fn promise_resolve(rt, _t: Erased, v: Obj, p: Ref<Promise>, _w: Erased) -> Obj {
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
    let me = running(rt);
    rt.tasks.sched.fibers[me].as_mut().unwrap().sleeping = true;
    while !fired.get() && r.is_ok() {
        r = block(rt);
    }
    rt.tasks.sched.fibers[me].as_mut().unwrap().sleeping = false;
    ALARMS.with(|a| a.borrow_mut().remove(&h.addr()));
    h.timer_stop();
    h.close();
    r
}
crate::prim! {
    /// `dbgSleep (ms) (f)`: `IO.sleep`'s implementation; the task sleeps, the others run.
    pub(crate) fn dbg_sleep(rt, _t: Erased, ms: u32, f: Obj) -> Obj {
        capi_dbg_sleep(rt, ms, f)
    }
}

/// C ABI task helpers (`lean_task_*`, `lean_io_*_core`, `lean_dbg_sleep`), shared with the primitives above.
pub(crate) fn capi_task_pure<H: Host>(rt: &mut Rt<H>, v: Obj) -> R<Obj> {
    Ok(pure_task(rt, v))
}
pub(crate) fn capi_task_spawn<H: Host>(rt: &mut Rt<H>, c: Obj, prio: u32) -> R<Obj> {
    submit(rt, START, Obj::scalar(0), c, (prio.min(DEDICATED as u32)) as usize)
}
pub(crate) fn capi_task_map<H: Host>(rt: &mut Rt<H>, f: Obj, t: Obj, prio: u32, sync: bool) -> R<Obj> {
    map_or_bind(rt, 0, t, f, Obj::scalar(prio.min(DEDICATED as u32) as usize), u8::from(sync))
}
pub(crate) fn capi_task_bind<H: Host>(rt: &mut Rt<H>, x: Obj, f: Obj, prio: u32, sync: bool) -> R<Obj> {
    map_or_bind(rt, BIND, x, f, Obj::scalar(prio.min(DEDICATED as u32) as usize), u8::from(sync))
}
pub(crate) fn capi_task_get<H: Host>(rt: &mut Rt<H>, t: Ref<'_>) -> R<usize> {
    crate::obj::mark_impure();
    let owned = task_value(rt, t.to_owned())?;
    let addr = match try_result(t)? {
        Some(r) => r.addr(),
        None => {
            // When the task cell did not cache the value, marking persistent intentionally leaks one value per such
            // call so the borrowed pointer stays valid for the C caller.
            owned.mark_persistent();
            owned.clone().into_raw() as usize
        }
    };
    drop(owned);
    Ok(addr)
}
pub(crate) fn capi_io_cancel<H: Host>(rt: &mut Rt<H>, t: Ref<'_>) -> R<()> {
    if value(rt, t)?.is_none() {
        cancel(rt, t);
    }
    Ok(())
}
pub(crate) fn capi_io_check_canceled<H: Host>(rt: &mut Rt<H>) -> R<bool> {
    let cur = current(rt);
    let t = rt.tasks.sched.fibers[cur].as_ref().unwrap().task.as_ref();
    Ok(t.is_some_and(|task| rt.tasks.canceled.contains_key(&(task.borrow().addr()))))
}
pub(crate) fn capi_io_task_state<H: Host>(rt: &mut Rt<H>, t: Ref<'_>) -> R<u8> {
    if value(rt, t)?.is_some() {
        return Ok(2);
    }
    Ok(if t.task_action_scalar().is_none() { 0 } else { 1 })
}
/// `lean_io_wait_any_core (task_list : @& List (Task α))`: returns the borrowed address of the first finished task.
pub(crate) fn capi_io_wait_any<H: Host>(rt: &mut Rt<H>, tasks: Ref<'_>) -> R<usize> {
    io_wait_any_task(rt, tasks).map(|(addr, _)| addr)
}
pub(crate) fn capi_dbg_sleep<H: Host>(rt: &mut Rt<H>, ms: u32, f: Obj) -> R<Obj> {
    sleep(rt, ms as u64)?;
    rt.apply_obj(f, [Obj::scalar(0)])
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
    fn import_thunk_ownership_is_local_to_the_constructing_fiber() {
        let mut rt = Rt::new(NoHost);
        rt.with_imported_thunks(|rt| {
            let task = pending_task(rt, Obj::scalar(0));
            let handle = task.clone();
            spawn(rt, task.clone(), HostState::default(), move |rt| {
                let inherited = rt.import_thunks;
                complete(rt, handle.borrow(), Obj::scalar(inherited as usize))
            });
            assert_eq!(task_value(rt, task).unwrap().borrow().unbox(), 0);
            assert!(rt.import_thunks);
        });
        assert!(!rt.import_thunks);
    }

    /// A fiber that is suspended when another begins a command goes on after it, however soon it can run again.
    #[test]
    fn suspended_fibers_let_a_command_go_first() {
        let mut rt = Rt::new(NoHost);
        let order = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
        let [command, other] = [(); 2].map(|()| pending_task(&mut rt, Obj::scalar(0)));
        let promise = new_promise(&mut rt);
        let begun = promise.borrow().task().to_owned();
        let (handle, awaited, of_other) = (other.clone(), begun.clone(), order.clone());
        spawn(&mut rt, other.clone(), HostState::default(), move |rt| {
            task_value(rt, awaited)?;
            of_other.borrow_mut().push("other");
            complete(rt, handle.borrow(), Obj::scalar(0))
        });
        let (handle, of_command) = (command.clone(), order.clone());
        spawn(&mut rt, command.clone(), HostState::default(), move |rt| {
            // No event is dispatched before the caller waits, too.
            sleep(rt, 0)?;
            let number = rt.tasks.begin_command();
            // The caller and the other can run from here on.
            resolve(rt, promise.borrow(), Obj::scalar(7))?;
            sleep(rt, 20)?;
            of_command.borrow_mut().push("command");
            rt.tasks.end_command(number);
            complete(rt, handle.borrow(), Obj::scalar(0))
        });
        task_value(&mut rt, begun).unwrap();
        order.borrow_mut().push("main");
        for task in [other, command] { task_value(&mut rt, task).unwrap(); }
        assert_eq!(order.borrow()[0], "command");
        assert_eq!(order.borrow().len(), 3);
    }

    /// The last event of all wakes the command, which then goes on before its caller.
    #[test]
    fn last_event_resumes_the_command_before_its_caller() {
        let mut rt = Rt::new(NoHost);
        let command = pending_task(&mut rt, Obj::scalar(0));
        let handle = command.clone();
        spawn(&mut rt, command.clone(), HostState::default(), move |rt| {
            let number = rt.tasks.begin_command();
            let gate = new_promise(rt);
            let start = gate.borrow().task().to_owned();
            let done = handle.clone();
            let child = pending_task(rt, Obj::scalar(0));
            spawn(rt, child, HostState::default(), move |rt| {
                task_value(rt, start)?;
                task_value(rt, done)?;
                Ok(())
            });
            resolve(rt, gate.borrow(), Obj::scalar(7))?;
            sleep(rt, 20)?;
            rt.tasks.end_command(number);
            complete(rt, handle.borrow(), Obj::scalar(0))
        });
        assert!(rt.tasks.sched.commands.is_empty(), "caller ran with the command still open");
        task_value(&mut rt, command).unwrap();
    }

    /// A dropped promise wakes the command, without starting a fiber or an event: it goes on before its caller.
    #[test]
    fn dropped_promise_resumes_command_before_caller() {
        let mut rt = Rt::new(NoHost);
        let command = pending_task(&mut rt, Obj::scalar(0));
        let handle = command.clone();
        spawn(&mut rt, command.clone(), HostState::default(), move |rt| {
            let number = rt.tasks.begin_command();
            let gate = new_promise(rt);
            let start = gate.borrow().task().to_owned();
            let promise = new_promise(rt);
            let dropped = promise.borrow().task().to_owned();
            let child = pending_task(rt, Obj::scalar(0));
            let id = std::rc::Rc::new(std::cell::Cell::new(0));
            let of_child = id.clone();
            spawn(rt, child, HostState::default(), move |rt| {
                task_value(rt, start)?;
                drop(promise);
                of_child.set(running(rt));
                block(rt)
            });
            resolve(rt, gate.borrow(), Obj::scalar(7))?;
            task_value(rt, dropped)?;
            wake(rt, id.get());
            rt.tasks.end_command(number);
            complete(rt, handle.borrow(), Obj::scalar(0))
        });
        assert!(rt.tasks.sched.commands.is_empty(), "caller ran with the command still open");
        task_value(&mut rt, command).unwrap();
    }

    /// At the end of a program, a dropped promise wakes a fiber before the event loop waits for an event.
    #[test]
    fn finish_delivers_a_dropped_promise_before_waiting_for_io() {
        use std::sync::atomic::AtomicBool;
        static FIRED: AtomicBool = AtomicBool::new(false);
        extern "C" fn tick(_: *mut c_void) { FIRED.store(true, Ordering::Relaxed); }
        let mut rt = Rt::new(NoHost);
        let timer = crate::prims::uv::UvHandle::timer().unwrap();
        let promise = new_promise(&mut rt);
        let dropped = promise.borrow().task().to_owned();
        let child = pending_task(&mut rt, Obj::scalar(0));
        spawn(&mut rt, child, HostState::default(), move |rt| {
            task_value(rt, dropped)?;
            timer.timer_stop();
            timer.close();
            Ok(())
        });
        assert_eq!(timer.timer_start(tick, 100, 0), 0);
        drop(promise);
        finish(&mut rt).unwrap();
        assert!(!FIRED.load(Ordering::Relaxed));
    }

    /// The turn of a command starts when the fiber is woken, not when the fiber gave way to another while it was blocked.
    #[test]
    fn blocked_time_does_not_spend_a_command_turn() {
        let mut rt = Rt::new(NoHost);
        let command = pending_task(&mut rt, Obj::scalar(0));
        let handle = command.clone();
        let promise = new_promise(&mut rt);
        let begun = promise.borrow().task().to_owned();
        spawn(&mut rt, command.clone(), HostState::default(), move |rt| {
            // No event is dispatched before the caller waits.
            sleep(rt, 0)?;
            let caller = rt.tasks.sched.fibers[0].as_mut().unwrap();
            caller.ready_since = std::time::Instant::now().checked_sub(COMMAND_TURN);
            let number = rt.tasks.begin_command();
            resolve(rt, promise.borrow(), Obj::scalar(7))?;
            sleep(rt, 20)?;
            rt.tasks.end_command(number);
            complete(rt, handle.borrow(), Obj::scalar(0))
        });
        task_value(&mut rt, begun).unwrap();
        assert!(rt.tasks.sched.commands.is_empty(), "the caller did not give the new command its turn");
        task_value(&mut rt, command).unwrap();
    }

    /// A fiber that was woken and then let a command go first goes on when the command waits for it.
    #[test]
    fn woken_caller_can_resolve_a_promise() {
        let mut rt = Rt::new(NoHost);
        let command = pending_task(&mut rt, Obj::scalar(0));
        let handle = command.clone();
        let reply = new_promise(&mut rt);
        let response = reply.borrow().task().to_owned();
        let promise = new_promise(&mut rt);
        let begun = promise.borrow().task().to_owned();
        spawn(&mut rt, command.clone(), HostState::default(), move |rt| {
            // No event is dispatched before the caller waits.
            sleep(rt, 0)?;
            let number = rt.tasks.begin_command();
            resolve(rt, promise.borrow(), Obj::scalar(7))?;
            let gate = new_promise(rt);
            let start = gate.borrow().task().to_owned();
            let done = handle.clone();
            let child = pending_task(rt, Obj::scalar(0));
            spawn(rt, child, HostState::default(), move |rt| {
                task_value(rt, start)?;
                task_value(rt, done)?;
                Ok(())
            });
            resolve(rt, gate.borrow(), Obj::scalar(7))?;
            sleep(rt, 20)?;
            assert!(value(rt, response.borrow())?.is_none(), "the caller went on before the command waited");
            task_value(rt, response)?;
            rt.tasks.end_command(number);
            complete(rt, handle.borrow(), Obj::scalar(0))
        });
        let start = std::time::Instant::now();
        task_value(&mut rt, begun).unwrap();
        resolve(&mut rt, reply.borrow(), Obj::scalar(3)).unwrap();
        task_value(&mut rt, command).unwrap();
        assert!(start.elapsed() < COMMAND_TURN / 2);
    }

    /// A command that waits for what a suspended fiber does next doesn't keep it from going on.
    #[test]
    fn a_command_can_wait_for_a_suspended_fiber() {
        let mut rt = Rt::new(NoHost);
        let start = std::time::Instant::now();
        let (promise, command) = (new_promise(&mut rt), pending_task(&mut rt, Obj::scalar(0)));
        let (handle, awaited) = (command.clone(), promise.borrow().task().to_owned());
        spawn(&mut rt, command.clone(), HostState::default(), move |rt| {
            let number = rt.tasks.begin_command();
            let value = task_value(rt, awaited)?;
            rt.tasks.end_command(number);
            complete(rt, handle.borrow(), value)
        });
        sleep(&mut rt, 5).unwrap();
        resolve(&mut rt, promise.borrow(), Obj::scalar(7)).unwrap();
        let value = task_value(&mut rt, command).unwrap();
        assert!(start.elapsed() < COMMAND_TURN / 2);
        drop(value);
    }

    /// Sharing a task that hasn't run leaves its action, which can hold results of this runtime's, to its scheduler. Another
    /// thread can be the last to hold a task whose scheduler has ended.
    #[test]
    fn a_shared_task_leaves_its_action_to_its_scheduler() {
        let mut rt = Rt::new(NoHost);
        let local = Obj::completed_task(Obj::ctor(0, [Obj::scalar(1)], 0), rt.tasks.id);
        assert!(!local.borrow().task_state().converted);
        for persistent in [false, true] {
            let task = pending_task(&mut rt, action(START, Obj::scalar(0), local.clone(), 0));
            if persistent { task.clone().mark_persistent() } else { task.mark_mt() }
            assert!(local.borrow().ref_count() > 0);
            rt.tasks.ready[0].push_back(task.clone());
            if persistent { rt.tasks.end_declaration() } else {
                let ended = std::mem::replace(&mut rt.tasks, Tasks::new());
                drop(ended);
            }
            assert_eq!(task.borrow().task_action_scalar(), Some(0));
        }
        assert_eq!(local.borrow().ref_count(), 1);
    }

    #[test]
    fn only_the_outer_command_wait_reactivates_the_runtime() {
        let mut tasks = Tasks::new();
        let id = tasks.owner_id();
        while_parked(id, || {
            assert!(!tasks.is_active());
            while_parked(id, || assert!(!tasks.is_active()));
            assert!(!tasks.is_active());
        });
        assert!(tasks.is_active());
        tasks.set_active(false);
        while_parked(id, || assert!(!tasks.is_active()));
        assert!(!tasks.is_active());
    }

    #[test]
    fn an_interpreter_failure_is_never_published_as_a_successful_task() {
        use crate::containers::transfer::{Access, Heap};
        let mut rt = Rt::new(NoHost);
        let task = pending_task(&mut rt, Obj::scalar(0));
        assert!(try_result(task.borrow()).unwrap().is_none());
        fail_task(&mut rt, task.borrow(), Trap("failed to evaluate".into()));
        let publish = Heap::<()>::publish(&[task.borrow()], |_| Ok(Access::Inspect));
        assert_eq!(publish.err().as_deref(), Some("failed to evaluate"));
        assert_eq!(task_value(&mut rt, task).err().unwrap().0, "failed to evaluate");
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
        let task = pending_task(&mut rt, Obj::string("action"));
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
        state.runtimes.insert(my_id, (here, true));
        assert!(!task_may_complete_remotely(task.borrow(), my_id, here, &state));

        // Another runtime or handoff from a parent process before fork() cannot complete in this child.
        state.runtimes.insert(my_id + 1, (here.wrapping_add(1), true));
        state.in_transit.insert(here.wrapping_add(1), 1);
        assert!(!task_may_complete_remotely(task.borrow(), my_id, here, &state));

        // An in-transit handoff in this process keeps waiting until the receiver starts its runtime.
        state.in_transit.insert(here, 1);
        assert!(task_may_complete_remotely(task.borrow(), my_id, here, &state));

        // Once the handoff is consumed, another live runtime in this process still keeps waiting.
        state.in_transit.remove(&here);
        state.runtimes.insert(my_id + 2, (here, true));
        assert!(task_may_complete_remotely(task.borrow(), my_id, here, &state));
        state.runtimes.insert(my_id + 2, (here, false));
        assert!(!task_may_complete_remotely(task.borrow(), my_id, here, &state));
        drop(promise);
    }

    /// Two concurrent fibers entering and exiting native code must each keep their own `NativeCtx.rt` and
    /// `NativeCtx.cell_context`: when the first fiber exits its outermost native frame and restores null /
    /// `ESCAPED_CONTEXT`, the second fiber resuming inside native code still sees its own active runtime pointer and
    /// cell context.
    #[test]
    fn native_ctx_rt_and_cell_context_are_saved_per_fiber() {
        static CELL_CTX_1: usize = 101;
        static CELL_CTX_2: usize = 202;
        let mut rt = Rt::new(NoHost);
        rt.native = Some(crate::native::State::new_for_test::<NoHost>());

        let p1 = new_promise(&mut rt);
        let p2 = new_promise(&mut rt);
        let p1_wait = p1.borrow().task().to_owned();
        let p2_wait = p2.borrow().task().to_owned();

        let t1 = pending_task(&mut rt, Obj::scalar(0));
        let t1_handle = t1.clone();
        let t2 = pending_task(&mut rt, Obj::scalar(0));
        let t2_handle = t2.clone();

        spawn(&mut rt, t1.clone(), HostState::default(), move |rt| {
            let me = rt as *mut Rt<NoHost> as *mut ();
            let (outer_rt, outer_ctx) = {
                let st = rt.native.as_ref().unwrap();
                assert!(st.ctx.rt.get().is_null());
                assert_eq!(st.ctx.cell_context.get(), &ESCAPED_CONTEXT as *const usize);
                (st.ctx.rt.replace(me), st.ctx.cell_context.replace(&CELL_CTX_1))
            };
            // Suspend while inside an active native frame so fiber 2 enters native code.
            let _ = task_value(rt, p1_wait)?;
            {
                let st = rt.native.as_ref().unwrap();
                assert_eq!(st.ctx.rt.get(), me);
                assert_eq!(st.ctx.cell_context.get(), &CELL_CTX_1 as *const usize);
                st.ctx.rt.set(outer_rt);
                st.ctx.cell_context.set(outer_ctx);
            }
            resolve(rt, p2.borrow(), Obj::scalar(0))?;
            complete(rt, t1_handle.borrow(), Obj::scalar(1))
        });

        spawn(&mut rt, t2.clone(), HostState::default(), move |rt| {
            let me = rt as *mut Rt<NoHost> as *mut ();
            let (outer_rt, outer_ctx) = {
                let st = rt.native.as_ref().unwrap();
                assert!(st.ctx.rt.get().is_null());
                assert_eq!(st.ctx.cell_context.get(), &ESCAPED_CONTEXT as *const usize);
                (st.ctx.rt.replace(me), st.ctx.cell_context.replace(&CELL_CTX_2))
            };
            // Wake fiber 1 so it exits its native frame (restoring null / ESCAPED_CONTEXT), then resume here.
            resolve(rt, p1.borrow(), Obj::scalar(0))?;
            let _ = task_value(rt, p2_wait)?;
            {
                let st = rt.native.as_ref().unwrap();
                assert_eq!(st.ctx.rt.get(), me);
                assert_eq!(st.ctx.cell_context.get(), &CELL_CTX_2 as *const usize);
                st.ctx.rt.set(outer_rt);
                st.ctx.cell_context.set(outer_ctx);
            }
            complete(rt, t2_handle.borrow(), Obj::scalar(2))
        });

        assert_eq!(task_value(&mut rt, t1).unwrap().borrow().unbox(), 1);
        assert_eq!(task_value(&mut rt, t2).unwrap().borrow().unbox(), 2);
        let st = rt.native.as_ref().unwrap();
        assert!(st.ctx.rt.get().is_null());
        assert_eq!(st.ctx.cell_context.get(), &ESCAPED_CONTEXT as *const usize);
    }

    /// Pending native trap state (`NativeCtx.trapped` and `native::State.trap`) belongs to the fiber that raised it
    /// and never leaks across fiber switches or outlives a finished fiber.
    #[test]
    fn native_trap_state_is_isolated_per_fiber() {
        let mut rt = Rt::new(NoHost);
        rt.native = Some(crate::native::State::new_for_test::<NoHost>());

        let p1 = new_promise(&mut rt);
        let p1_wait = p1.borrow().task().to_owned();
        let t1 = pending_task(&mut rt, Obj::scalar(0));
        let t1_handle = t1.clone();
        let t2 = pending_task(&mut rt, Obj::scalar(0));
        let t2_handle = t2.clone();

        spawn(&mut rt, t1.clone(), HostState::default(), move |rt| {
            {
                let st = rt.native.as_mut().unwrap();
                st.ctx.trapped.set(1);
                st.trap = Some(Trap("fiber 1 trap".into()));
            }
            let _ = task_value(rt, p1_wait)?;
            {
                let st = rt.native.as_mut().unwrap();
                assert_eq!(st.ctx.trapped.get(), 1);
                assert_eq!(st.trap.as_ref().map(|t| t.0.as_str()), Some("fiber 1 trap"));
                st.ctx.trapped.set(0);
                st.trap = None;
            }
            complete(rt, t1_handle.borrow(), Obj::scalar(1))
        });

        spawn(&mut rt, t2.clone(), HostState::default(), move |rt| {
            {
                let st = rt.native.as_mut().unwrap();
                assert_eq!(st.ctx.trapped.get(), 0);
                assert!(st.trap.is_none());
                st.ctx.trapped.set(1);
                st.trap = Some(Trap("fiber 2 trap".into()));
            }
            resolve(rt, p1.borrow(), Obj::scalar(0))?;
            // Leave fiber 2's trap state set when it finishes; it must be discarded rather than leaking to fiber 0/1.
            complete(rt, t2_handle.borrow(), Obj::scalar(2))
        });

        assert_eq!(task_value(&mut rt, t1).unwrap().borrow().unbox(), 1);
        assert_eq!(task_value(&mut rt, t2).unwrap().borrow().unbox(), 2);
        let st = rt.native.as_ref().unwrap();
        assert_eq!(st.ctx.trapped.get(), 0);
        assert!(st.trap.is_none());
    }

    fn test_named(rt: &mut Rt<NoHost>, s: &str) -> u32 {
        rt.fun_id_of(crate::name::mk_str(Obj::<crate::views::Name>::anonymous_impl(), s).borrow())
    }

    fn test_ir(rt: &mut Rt<NoHost>, name: &str, np: u32, ops: Vec<crate::prog::Op>, args: Vec<u32>) -> u32 {
        use crate::interp::Kind;
        use crate::ir::{DeclHead, Param, Ty};
        use crate::prog::{Op, Prog};
        let f = test_named(rt, name);
        let nvars = ops.iter().map(|op| match *op {
            Op::Fap { x, .. } | Op::Val { x, .. } => x as u32 + 1,
            Op::Ret { y } => y as u32 + 1,
            _ => 0,
        }).max().unwrap_or(0).max(np).max(2);
        let p = Box::leak(Box::new(Prog { ops, args, tables: Vec::new(), wide: Vec::new(), nvars, np, erased: false }));
        rt.fns[f as usize].head = Some(DeclHead::new(
            rt.fns[f as usize].name(),
            (0..np).map(|x| Param { x, borrow: false, ty: Ty::Object }).collect(),
            Ty::Object,
            None,
        ).into());
        rt.fns[f as usize].kind = Kind::Ir;
        rt.fns[f as usize].code = Some(p);
        f
    }

    #[test]
    fn unawaited_failing_task_does_not_leave_stale_trapped_frames() {
        use crate::interp::{Kind, Own};
        use crate::prog::Op;
        fn boom(_rt: &mut Rt<NoHost>, _a: &[u64]) -> R<u64> { trap("boom") }
        let mut rt = Rt::new(NoHost);
        let prim_boom = test_named(&mut rt, "prim_boom");
        rt.fns[prim_boom as usize].kind = Kind::prim(boom, Own::Borrow);
        let task_boom = test_ir(&mut rt, "task_boom", 0,
            vec![Op::Fap { x: 0, f: prim_boom, a: 0, n: 0 }, Op::Ret { y: 0 }], vec![]);
        let later_boom = test_ir(&mut rt, "later_boom", 0,
            vec![Op::Fap { x: 0, f: prim_boom, a: 0, n: 0 }, Op::Ret { y: 0 }], vec![]);

        let unawaited = pending_task(&mut rt, Obj::scalar(0));
        spawn(&mut rt, unawaited.clone(), HostState::default(), move |rt| {
            let _ = rt.call(task_boom, &[])?;
            Ok(())
        });
        // The spawned fiber failed and published its trap with its trail, without polluting the caller's frames.
        assert!(rt.trapped_frames.is_empty());
        assert_eq!(try_result(unawaited.borrow()).err().unwrap().0, "boom (in prim_boom < task_boom)");
        drop(unawaited);

        // A later unrelated trap on the main fiber reports its own frames, never `task_boom`.
        assert_eq!(rt.call(later_boom, &[]).unwrap_err().0, "boom");
        assert_eq!(rt.trap_frames(), "prim_boom < later_boom");
        assert!(rt.trapped_frames.is_empty());
    }

    #[test]
    fn awaited_failing_task_preserves_task_and_waiter_trap_frames() {
        use crate::interp::{Kind, Own};
        use crate::prog::Op;
        fn boom(_rt: &mut Rt<NoHost>, _a: &[u64]) -> R<u64> { trap("boom") }
        let mut rt = Rt::new(NoHost);
        rt.over_typed("prim_wait", task_get_own());
        let prim_wait = test_named(&mut rt, "prim_wait");
        let prim_boom = test_named(&mut rt, "prim_boom");
        rt.fns[prim_boom as usize].kind = Kind::prim(boom, Own::Borrow);
        let task_inner = test_ir(&mut rt, "task_inner", 0,
            vec![Op::Fap { x: 0, f: prim_boom, a: 0, n: 0 }, Op::Ret { y: 0 }], vec![]);
        let waiter_outer = test_ir(&mut rt, "waiter_outer", 1,
            vec![Op::Val { x: 1, v: 0 }, Op::Fap { x: 2, f: prim_wait, a: 0, n: 2 }, Op::Ret { y: 2 }], vec![1, 0]);

        let failing = pending_task(&mut rt, Obj::scalar(0));
        spawn(&mut rt, failing.clone(), HostState::default(), move |rt| {
            let _ = rt.call(task_inner, &[])?;
            Ok(())
        });
        let err = rt.call(waiter_outer, &[failing.into_raw() as u64]).unwrap_err();
        assert_eq!(err.0, "boom (in prim_boom < task_inner)");
        assert_eq!(rt.trap_frames(), "prim_wait < waiter_outer");
        assert!(rt.trapped_frames.is_empty());
    }

    /// A host with scopes that lend out the state of the ones around them, as the meta layer's realizations do.
    struct Scoped {
        /// The scope that is open.
        open: usize,
        /// The running task's.
        running: usize,
    }
    impl Host for Scoped {
        fn can_hold_local_handles(&self) -> bool { false }
        fn ext_tag(_: &mut Rt<Self>, _: Ref<'_>) -> R<usize> { unreachable!() }
        fn ext_proj<'a>(_: &mut Rt<Self>, _: Ref<'a>, _: usize) -> R<Ref<'a>> { unreachable!() }
        fn ext_sproj(_: &mut Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> R<u64> { unreachable!() }
        fn task_context(rt: &mut Rt<Self>) -> HostState { HostState(Some(Box::new(rt.host.running))) }
        fn task_scope(rt: &Rt<Self>) -> Option<u64> { Some(rt.host.running as u64) }
        fn scope_place(rt: &Rt<Self>, scope: u64) -> Place { if scope == rt.host.open as u64 { Place::Here } else { Place::Elsewhere } }
        fn switch_task(rt: &mut Rt<Self>, out: &mut HostState, into: &mut HostState, _finished: bool, _stack_top: Option<usize>) {
            out.0 = Some(Box::new(rt.host.running));
            rt.host.running = into.0.take().map_or(rt.host.open, |scope| *scope.downcast().unwrap());
            assert_eq!(rt.host.running, rt.host.open, "a task runs in a scope that is not its own");
        }
        fn task_place(rt: &Rt<Self>, state: &HostState) -> Place {
            match &state.0 {
                Some(scope) if scope.downcast_ref() == Some(&rt.host.open) => Place::Here,
                Some(_) => Place::Elsewhere,
                None => Place::Anywhere,
            }
        }
    }
    impl Scoped {
        fn enter(rt: &mut Rt<Self>, scope: usize) {
            rt.host.open = scope;
            rt.host.running = scope;
        }
    }

    /// Start a task of the open scope that waits for a promise and then gives `value`: the promise and the task.
    fn waiting_task(rt: &mut Rt<Scoped>, value: usize) -> (Obj<Promise>, Obj) {
        let promise = new_promise(rt);
        let source = promise.borrow().task().to_owned();
        let task = pending_task(rt, Obj::scalar(0));
        let handle = task.clone();
        spawn(rt, task.clone(), HostState::default(), move |rt| {
            task_value(rt, source)?;
            complete(rt, handle.borrow(), Obj::scalar(value))
        });
        (promise, task)
    }

    /// A task that could go on while a scope inside of its own is open does so when that has ended.
    #[test]
    fn a_task_waits_for_the_end_of_a_scope_inside_of_its_own() {
        let mut rt = Rt::new(Scoped { open: 0, running: 0 });
        let (promise, outer) = waiting_task(&mut rt, 5);
        Scoped::enter(&mut rt, 1);
        let (own_promise, own) = waiting_task(&mut rt, 7);
        resolve(&mut rt, promise.borrow(), Obj::scalar(0)).unwrap();
        resolve(&mut rt, own_promise.borrow(), Obj::scalar(0)).unwrap();
        run_until(&mut rt, |_| false).unwrap();
        assert!(outer.borrow().task_result().is_none());
        assert_eq!(own.borrow().task_result().unwrap().unbox(), 7);
        finish_scope(&mut rt);
        assert!(outer.borrow().task_result().is_none());
        Scoped::enter(&mut rt, 0);
        assert_eq!(task_value(&mut rt, outer).unwrap().borrow().unbox(), 5);
    }

    /// A command that goes on only after the open scope doesn't go before the scope's tasks: they would wait for it while an
    /// event can still come.
    #[test]
    fn a_scopes_tasks_go_before_a_command_around_it() {
        let mut rt = Rt::new(Scoped { open: 0, running: 0 });
        Scoped::enter(&mut rt, 1);
        let (promise, own) = waiting_task(&mut rt, 7);
        Scoped::enter(&mut rt, 0);
        let gate = new_promise(&mut rt);
        let opened = gate.borrow().task().to_owned();
        let command = pending_task(&mut rt, Obj::scalar(0));
        let handle = command.clone();
        spawn(&mut rt, command.clone(), HostState::default(), move |rt| {
            let number = rt.tasks.begin_command();
            task_value(rt, opened)?;
            rt.tasks.end_command(number);
            complete(rt, handle.borrow(), Obj::scalar(5))
        });
        Scoped::enter(&mut rt, 1);
        let sleeper = pending_task(&mut rt, Obj::scalar(0));
        let handle = sleeper.clone();
        spawn(&mut rt, sleeper.clone(), HostState::default(), move |rt| {
            sleep(rt, 200)?;
            complete(rt, handle.borrow(), Obj::scalar(3))
        });
        resolve(&mut rt, gate.borrow(), Obj::scalar(0)).unwrap();
        resolve(&mut rt, promise.borrow(), Obj::scalar(0)).unwrap();
        assert_eq!(task_value(&mut rt, own).unwrap().borrow().unbox(), 7);
        assert!(sleeper.borrow().task_result().is_none(), "the scope's task waited for the command");
        finish_scope(&mut rt);
        assert!(command.borrow().task_result().is_none());
        Scoped::enter(&mut rt, 0);
        assert_eq!(task_value(&mut rt, command).unwrap().borrow().unbox(), 5);
    }

    /// Waiting inside a scope for a task of the one around it can't end, and says why.
    #[test]
    fn waiting_in_a_scope_for_a_task_around_it_fails() {
        let mut rt = Rt::new(Scoped { open: 0, running: 0 });
        let (promise, outer) = waiting_task(&mut rt, 5);
        Scoped::enter(&mut rt, 1);
        resolve(&mut rt, promise.borrow(), Obj::scalar(0)).unwrap();
        let error = task_value(&mut rt, outer.clone()).err().expect("the task can't go on");
        assert!(error.0.contains("goes on only after them"), "{}", error.0);
        finish_scope(&mut rt);
        Scoped::enter(&mut rt, 0);
        assert_eq!(task_value(&mut rt, outer).unwrap().borrow().unbox(), 5);
    }

    /// It fails at once, also while an event from around the scope can still come, whoever of the scope waits, and however far
    /// away the tasks are that the scope holds up. So does a wait for a logged task ([`run_until`]).
    #[test]
    fn a_vain_wait_in_a_scope_does_not_wait_for_unrelated_events() {
        let _event_loop = crate::interp::tests::TASK_UV_TEST.lock().unwrap();
        for case in 0..5 {
            let mut rt = Rt::new(Scoped { open: 0, running: 0 });
            let (sender, receiver) = background_work::<usize>().unwrap();
            // It ends the test if the wait goes on with the event.
            let (caller, returned) = std::sync::mpsc::channel::<()>();
            let watchdog = std::thread::spawn(move || {
                let in_time = returned.recv_timeout(std::time::Duration::from_secs(20)).is_ok();
                sender.finish(3);
                in_time
            });
            let (promise, outer) = waiting_task(&mut rt, 5);
            let identity = identity(&mut rt);
            let after = submit(&mut rt, BIND, outer.clone(), identity, 0).unwrap();
            Scoped::enter(&mut rt, 1);
            resolve(&mut rt, promise.borrow(), Obj::scalar(0)).unwrap();
            match case {
                0 | 1 => {
                    let error = task_value(&mut rt, if case == 0 { outer.clone() } else { after.clone() }).err().expect("the task can't go on");
                    assert_eq!(error.0, IN_VAIN);
                }
                2 => {
                    let own = pending_task(&mut rt, Obj::scalar(0));
                    let awaited = outer.clone();
                    spawn(&mut rt, own.clone(), HostState::default(), move |rt| task_value(rt, awaited).map(drop));
                    let error = task_value(&mut rt, own).err().expect("the task of the scope can't either");
                    assert!(error.0.contains(IN_VAIN), "{}", error.0);
                }
                3 => run_until(&mut rt, |rt| completes_after_scope(rt, after.borrow())).unwrap(),
                // Two that have the same source aren't a cycle.
                _ => {
                    let both = [(); 2].map(|()| {
                        let f = named(&mut rt, "prim_pure", 2, vec![Obj::scalar(0)]);
                        submit(&mut rt, BIND, outer.clone(), f, 0).unwrap()
                    });
                    let both = both.into_iter().rev().fold(Obj::scalar(0), |rest, task| Obj::ctor(1, [task, rest], 0));
                    assert_eq!(io_wait_any_task(&mut rt, both.borrow()).err().expect("neither can go on").0, IN_VAIN);
                }
            }
            finish_scope(&mut rt);
            Scoped::enter(&mut rt, 0);
            assert_eq!(task_value(&mut rt, outer).unwrap().borrow().unbox(), 5);
            assert_eq!(task_value(&mut rt, after).unwrap().borrow().unbox(), 5);
            let _ = caller.send(());
            assert!(watchdog.join().unwrap(), "case {case} waited for the event");
            assert_eq!(receiver.wait(&mut rt).unwrap(), 3);
        }
    }

    /// The end of a scope finishes the scope's tasks, and fails the ones that nothing can make go on.
    #[test]
    fn a_scope_ends_with_its_tasks() {
        let mut rt = Rt::new(Scoped { open: 0, running: 0 });
        Scoped::enter(&mut rt, 1);
        let (promise, finishes) = waiting_task(&mut rt, 7);
        let (never, waits) = waiting_task(&mut rt, 5);
        resolve(&mut rt, promise.borrow(), Obj::scalar(0)).unwrap();
        finish_scope(&mut rt);
        Scoped::enter(&mut rt, 0);
        assert_eq!(task_value(&mut rt, finishes).unwrap().borrow().unbox(), 7);
        assert_eq!(task_value(&mut rt, waits).err().unwrap().0, "a task ends with the realization it was started in");
        drop(never);
        run_until(&mut rt, |_| false).unwrap();
    }

    /// A closure of the named function `name`, which takes `arity` arguments, over `args`.
    fn named(rt: &mut Rt<Scoped>, name: &str, arity: u32, args: Vec<Obj>) -> Obj {
        let f = rt.fun_id_of(crate::name::mk_str(Obj::<crate::views::Name>::anonymous_impl(), name).borrow());
        Obj::closure_of(f, arity as _, args)
    }

    /// The continuation of a task around the scope doesn't start in it, also when its source completes there and a task waits
    /// for something else.
    #[test]
    fn a_continuation_from_around_a_scope_stays_queued_in_it() {
        let mut rt = Rt::new(Scoped { open: 0, running: 0 });
        let (promise, other) = (new_promise(&mut rt), new_promise(&mut rt));
        let source = promise.borrow().task().to_owned();
        let f = named(&mut rt, "outer", 2, vec![]);
        let outer = submit(&mut rt, IO, source, f, 0).unwrap();
        start_queued(&mut rt).unwrap();
        Scoped::enter(&mut rt, 1);
        resolve(&mut rt, promise.borrow(), Obj::scalar(0)).unwrap();
        assert!(!can_start(&rt, &outer));
        assert!(task_value(&mut rt, other.borrow().task().to_owned()).is_err());
        assert_eq!(rt.tasks.ready[0].len(), 1);
    }

    /// A task that failed with its scope is no waiter of a condition variable any more.
    #[test]
    fn a_task_that_ended_with_its_scope_takes_no_notification() {
        let mut rt = Rt::new(Scoped { open: 1, running: 1 });
        let condition = Obj::string("condition");
        let start = |rt: &mut Rt<Scoped>| {
            let c = condition.clone();
            let task = pending_task(rt, Obj::scalar(0));
            let handle = task.clone();
            spawn(rt, task.clone(), HostState::default(), move |rt| {
                sync::wait_on(rt, c.borrow())?;
                complete(rt, handle.borrow(), Obj::scalar(3))
            });
            task
        };
        let ended = start(&mut rt);
        finish_scope(&mut rt);
        assert!(try_result(ended.borrow()).is_err());
        Scoped::enter(&mut rt, 0);
        let (_promise, other) = waiting_task(&mut rt, 7);
        let live = start(&mut rt);
        sync::wake_waiting(&mut rt, condition.borrow(), false);
        run_until(&mut rt, |_| false).unwrap();
        assert!(other.borrow().task_result().is_none());
        assert!(live.borrow().task_result().is_some());
    }

    /// Where a synchronous continuation waits when its scope ends, it fails, and the task that it runs in keeps its result.
    #[test]
    fn a_task_keeps_its_result_when_its_continuation_fails() {
        let mut rt = Rt::new(Scoped { open: 1, running: 1 });
        rt.over_typed("prim_wait", task_get_own());
        let promise = new_promise(&mut rt);
        let pending = promise.borrow().task().to_owned();
        let source = pending_task(&mut rt, Obj::scalar(0));
        let f = named(&mut rt, "prim_wait", 2, vec![Obj::scalar(0)]);
        let first = submit(&mut rt, SYNC, source.clone(), f.clone(), 0).unwrap();
        let second = submit(&mut rt, SYNC, source.clone(), f, 0).unwrap();
        let handle = source.clone();
        spawn(&mut rt, source.clone(), HostState::default(), move |rt| complete(rt, handle.borrow(), pending));
        assert!(try_result(source.borrow()).unwrap().is_some());
        finish_scope(&mut rt);
        assert!(try_result(source.borrow()).unwrap().is_some());
        assert!(try_result(first.borrow()).is_err() && try_result(second.borrow()).is_err());
    }

    /// A promise that was dropped wakes its waiters, which then finish.
    #[test]
    fn a_task_that_waits_for_a_dropped_promise_finishes_with_its_scope() {
        let mut rt = Rt::new(Scoped { open: 1, running: 1 });
        let (promise, waiting) = waiting_task(&mut rt, 7);
        drop(promise);
        finish_scope(&mut rt);
        assert_eq!(try_result(waiting.borrow()).unwrap().unwrap().unbox(), 7);
    }

    /// The end of a scope waits for the threads that its tasks wait for.
    #[test]
    fn a_scope_waits_for_other_threads() {
        let _event_loop = crate::interp::tests::TASK_UV_TEST.lock().unwrap();
        let mut rt = Rt::new(Scoped { open: 1, running: 1 });
        let (sender, receiver) = background_work::<usize>().unwrap();
        let task = pending_task(&mut rt, Obj::scalar(0));
        let handle = task.clone();
        spawn(&mut rt, task.clone(), HostState::default(), move |rt| {
            let value = receiver.wait(rt)?;
            complete(rt, handle.borrow(), Obj::scalar(value))
        });
        let thread = std::thread::spawn(move || {
            std::thread::sleep(std::time::Duration::from_millis(60));
            sender.finish(7);
        });
        finish_scope(&mut rt);
        assert_eq!(try_result(task.borrow()).unwrap().unwrap().unbox(), 7);
        thread.join().unwrap();
    }

    /// A continuation still without its source's result fails with its scope, and one from around the scope stays.
    #[test]
    fn a_scope_ends_with_its_continuations() {
        let mut rt = Rt::new(Scoped { open: 0, running: 0 });
        let promise = new_promise(&mut rt);
        let attach = |rt: &mut Rt<Scoped>| {
            let f = named(rt, "after", 2, vec![]);
            submit(rt, IO, promise.borrow().task().to_owned(), f, 0).unwrap()
        };
        let outer = attach(&mut rt);
        Scoped::enter(&mut rt, 1);
        let own = attach(&mut rt);
        finish_scope(&mut rt);
        assert!(try_result(own.borrow()).is_err());
        assert!(try_result(outer.borrow()).unwrap().is_none());
        Scoped::enter(&mut rt, 0);
        resolve(&mut rt, promise.borrow(), Obj::scalar(0)).unwrap();
        assert_eq!(rt.tasks.ready[0].len(), 1);
    }

    /// A task's sleep keeps its scope open, but nothing that belongs to a task around it does.
    #[test]
    fn a_scope_waits_for_its_own_events_only() {
        let _event_loop = crate::interp::tests::TASK_UV_TEST.lock().unwrap();
        let mut rt = Rt::new(Scoped { open: 0, running: 0 });
        let (sender, receiver) = background_work::<usize>().unwrap();
        Scoped::enter(&mut rt, 1);
        let slept = pending_task(&mut rt, Obj::scalar(0));
        let handle = slept.clone();
        spawn(&mut rt, slept.clone(), HostState::default(), move |rt| {
            sleep(rt, 30)?;
            complete(rt, handle.borrow(), Obj::scalar(5))
        });
        let (_promise, waits) = waiting_task(&mut rt, 7);
        finish_scope(&mut rt);
        assert_eq!(try_result(slept.borrow()).unwrap().unwrap().unbox(), 5);
        assert!(try_result(waits.borrow()).is_err());
        Scoped::enter(&mut rt, 0);
        sender.finish(3);
        assert_eq!(receiver.wait(&mut rt).unwrap(), 3);
    }

    /// A task that never ends doesn't keep its scope open for good.
    #[test]
    fn a_scope_ends_a_task_that_sleeps_again_and_again() {
        let _event_loop = crate::interp::tests::TASK_UV_TEST.lock().unwrap();
        let mut rt = Rt::new(Scoped { open: 1, running: 1 });
        let endless = pending_task(&mut rt, Obj::scalar(0));
        spawn(&mut rt, endless.clone(), HostState::default(), move |rt| loop { sleep(rt, 5)?; });
        finish_scope(&mut rt);
        assert_eq!(try_result(endless.borrow()).err().unwrap().0, SCOPE_ENDED);
    }

    /// What another thread gives a task starts in the scope that the task belongs to, and ends with it.
    #[test]
    fn a_background_task_belongs_to_a_scope() {
        let _event_loop = crate::interp::tests::TASK_UV_TEST.lock().unwrap();
        let mut rt = Rt::new(Scoped { open: 0, running: 0 });
        let (sender, task) = background_task(&mut rt, |_, v: usize| Ok(Obj::scalar(v))).unwrap();
        Scoped::enter(&mut rt, 1);
        let (own_sender, own) = background_task(&mut rt, |_, v: usize| Ok(Obj::scalar(v))).unwrap();
        sender.finish(7);
        own_sender.finish(8);
        crate::prims::uv::poll_nowait(&mut rt).unwrap();
        finish_scope(&mut rt);
        assert_eq!(try_result(own.borrow()).unwrap().unwrap().unbox(), 8);
        assert!(try_result(task.borrow()).unwrap().is_none());
        Scoped::enter(&mut rt, 0);
        assert_eq!(task_value(&mut rt, task).unwrap().borrow().unbox(), 7);
    }

    /// A closure for [`submit`] that gives its argument back.
    fn identity(rt: &mut Rt<Scoped>) -> Obj {
        rt.over_typed("prim_pure", task_pure());
        named(rt, "prim_pure", 2, vec![Obj::scalar(0)])
    }

    /// A synchronous continuation runs in the task that completes its source, but only in its own scope: one from around the
    /// open scope waits for that one's end, and one that is left when its scope ends fails.
    #[test]
    fn a_synchronous_continuation_runs_in_its_own_scope() {
        let mut rt = Rt::new(Scoped { open: 0, running: 0 });
        let f = identity(&mut rt);
        let (outer_promise, own_promise, late_promise) = (new_promise(&mut rt), new_promise(&mut rt), new_promise(&mut rt));
        let attach = |rt: &mut Rt<Scoped>, promise: &Obj<Promise>| submit(rt, SYNC, promise.borrow().task().to_owned(), f.clone(), 0).unwrap();
        let outer = attach(&mut rt, &outer_promise);
        Scoped::enter(&mut rt, 1);
        let (own, late) = (attach(&mut rt, &own_promise), attach(&mut rt, &late_promise));
        resolve(&mut rt, own_promise.borrow(), Obj::scalar(1)).unwrap();
        assert!(try_result(own.borrow()).unwrap().is_some());
        resolve(&mut rt, outer_promise.borrow(), Obj::scalar(2)).unwrap();
        run_until(&mut rt, |_| false).unwrap();
        assert!(try_result(outer.borrow()).unwrap().is_none());
        finish_scope(&mut rt);
        assert!(try_result(outer.borrow()).unwrap().is_none());
        assert!(try_result(late.borrow()).is_err());
        Scoped::enter(&mut rt, 0);
        resolve(&mut rt, late_promise.borrow(), Obj::scalar(3)).unwrap();
        assert!(try_result(late.borrow()).is_err());
        run_until(&mut rt, |_| false).unwrap();
        assert!(try_result(outer.borrow()).unwrap().is_some());
        assert!(rt.tasks.scopes.is_empty() && rt.tasks.contexts.is_empty());
    }

    /// The end of a scope delivers a promise that was dropped just before, when only a continuation is left to run.
    #[test]
    fn a_scope_ends_after_what_is_complete() {
        for kind in [0, SYNC] {
            let mut rt = Rt::new(Scoped { open: 1, running: 1 });
            let f = identity(&mut rt);
            let promise = new_promise(&mut rt);
            let source = promise.borrow().task().to_owned();
            let after = submit(&mut rt, kind, source.clone(), f, 0).unwrap();
            drop(promise);
            assert!(source.borrow().task_result().is_some());
            finish_scope(&mut rt);
            assert!(try_result(after.borrow()).unwrap().is_some(), "{kind}");
        }
    }

    /// A synchronous continuation that a closing scope still runs can be ended like any other task.
    #[test]
    fn a_closing_scope_ends_a_continuation_that_sleeps() {
        fn long_sleep(rt: &mut Rt<Scoped>, _args: &[u64]) -> R<u64> {
            loop { sleep(rt, 5)?; }
        }
        let _event_loop = crate::interp::tests::TASK_UV_TEST.lock().unwrap();
        let mut rt = Rt::new(Scoped { open: 1, running: 1 });
        rt.over("long_sleep", long_sleep, crate::interp::Own::Borrow);
        let f = named(&mut rt, "long_sleep", 1, vec![]);
        let promise = new_promise(&mut rt);
        let task = submit(&mut rt, SYNC, promise.borrow().task().to_owned(), f, 0).unwrap();
        drop(promise);
        finish_scope(&mut rt);
        assert!(try_result(task.borrow()).err().unwrap().0.contains(SCOPE_ENDED));
    }

    /// Of several dropped promises, one whose continuation fails doesn't keep the others from their own.
    #[test]
    fn every_dropped_promise_is_delivered() {
        for closes in [true, false] {
            let mut rt = Rt::new(Scoped { open: 1, running: 1 });
            rt.over_typed("prim_get", option_get_or_block());
            let good = identity(&mut rt);
            let bad = named(&mut rt, "prim_get", 3, vec![Obj::scalar(0), Obj::scalar(0)]);
            let (p, q) = (new_promise(&mut rt), new_promise(&mut rt));
            let fails = submit(&mut rt, SYNC, p.borrow().task().to_owned(), bad, 0).unwrap();
            let runs = submit(&mut rt, SYNC, q.borrow().task().to_owned(), good, 0).unwrap();
            drop(p);
            drop(q);
            if closes { finish_scope(&mut rt) } else { assert!(run_until(&mut rt, |_| false).is_err()) }
            assert!(try_result(fails.borrow()).is_err_and(|e| !e.0.contains(SCOPE_ENDED)), "{closes}");
            assert!(try_result(runs.borrow()).unwrap().is_some(), "{closes}");
        }
    }
    /// Two fibers inside C calls concurrently that leave in the opposite order keep their own `CURRENT` and `TRAPPED`
    /// state: neither loses its active runtime on a later callback nor steals the other fiber's trap (#1752).
    #[test]
    fn capi_current_and_trapped_are_isolated_per_fiber() {
        let mut rt = Rt::new(NoHost);
        let p1 = new_promise(&mut rt);
        let p1_wait = p1.borrow().task().to_owned();
        let p2 = new_promise(&mut rt);
        let p2_wait = p2.borrow().task().to_owned();
        let t1 = pending_task(&mut rt, Obj::scalar(0));
        let t1_handle = t1.clone();
        let t2 = pending_task(&mut rt, Obj::scalar(0));
        let t2_handle = t2.clone();

        spawn(&mut rt, t1.clone(), HostState::default(), move |rt| {
            let rt_ptr = rt as *mut Rt<NoHost> as *mut ();
            let guard = crate::capi::Current::enter(rt_ptr, crate::interp::dispatch_from_c::<NoHost>);
            // Suspend inside C while fiber 2 enters C, traps, and wakes us.
            let _ = task_value(rt, p1_wait)?;
            // Fiber 1's own C callback must still see its runtime and no trap from fiber 2.
            let _ = crate::capi::test_run_callback(|got| {
                assert_eq!(got, rt_ptr);
                Ok(Obj::scalar(1).into_raw() as u64)
            });
            assert!(guard.leave().is_ok(), "fiber 1 must not steal fiber 2's trap");
            resolve(rt, p2.borrow(), Obj::scalar(0))?;
            complete(rt, t1_handle.borrow(), Obj::scalar(1))
        });

        spawn(&mut rt, t2.clone(), HostState::default(), move |rt| {
            let rt_ptr = rt as *mut Rt<NoHost> as *mut ();
            let guard = crate::capi::Current::enter(rt_ptr, crate::interp::dispatch_from_c::<NoHost>);
            // Record a trap on fiber 2, then wake fiber 1 so fiber 1 leaves C first.
            let _ = crate::capi::test_run_callback(|got| {
                assert_eq!(got, rt_ptr);
                trap("fiber 2 capi trap")
            });
            resolve(rt, p1.borrow(), Obj::scalar(0))?;
            let _ = task_value(rt, p2_wait)?;
            // After fiber 1 has left C, fiber 2 must still have its active runtime for another callback and its own trap.
            let _ = crate::capi::test_run_callback(|got| {
                assert_eq!(got, rt_ptr);
                Ok(Obj::scalar(2).into_raw() as u64)
            });
            let err = guard.leave().expect_err("fiber 2 must keep its own trap");
            assert_eq!(err.0, "fiber 2 capi trap");
            complete(rt, t2_handle.borrow(), Obj::scalar(2))
        });

        assert_eq!(task_value(&mut rt, t1).unwrap().borrow().unbox(), 1);
        assert_eq!(task_value(&mut rt, t2).unwrap().borrow().unbox(), 2);
    }

    /// A fiber that finishes while leaving `CURRENT`/`TRAPPED` set does not leak either into another fiber (#1752).
    #[test]
    fn capi_state_of_finished_fiber_does_not_leak() {
        let mut rt = Rt::new(NoHost);
        let p1 = new_promise(&mut rt);
        let p1_wait = p1.borrow().task().to_owned();
        let t1 = pending_task(&mut rt, Obj::scalar(0));
        let t1_handle = t1.clone();
        let t2 = pending_task(&mut rt, Obj::scalar(0));
        let t2_handle = t2.clone();

        spawn(&mut rt, t1.clone(), HostState::default(), move |rt| {
            let rt_ptr = rt as *mut Rt<NoHost> as *mut ();
            let guard = crate::capi::Current::enter(rt_ptr, crate::interp::dispatch_from_c::<NoHost>);
            let _ = task_value(rt, p1_wait)?;
            assert!(guard.leave().is_ok(), "finished fiber 2 must not leak its trap into fiber 1");
            complete(rt, t1_handle.borrow(), Obj::scalar(1))
        });

        spawn(&mut rt, t2.clone(), HostState::default(), move |rt| {
            let rt_ptr = rt as *mut Rt<NoHost> as *mut ();
            let _guard = crate::capi::Current::enter(rt_ptr, crate::interp::dispatch_from_c::<NoHost>);
            let _ = crate::capi::test_run_callback(|_| trap("leaked fiber 2 trap"));
            resolve(rt, p1.borrow(), Obj::scalar(0))?;
            // Exit without calling `leave()`; fiber 2's C ABI state must be discarded with the fiber.
            complete(rt, t2_handle.borrow(), Obj::scalar(2))
        });

        assert_eq!(task_value(&mut rt, t1).unwrap().borrow().unbox(), 1);
        assert_eq!(task_value(&mut rt, t2).unwrap().borrow().unbox(), 2);
    }
}

#[cfg(test)]
pub(crate) fn failed_task_for_test<H: Host>(rt: &mut Rt<H>, msg: &str) -> Obj {
    let t = pending_task(rt, Obj::scalar(0));
    fail_task(rt, t.borrow(), Trap(msg.to_owned()));
    t
}
