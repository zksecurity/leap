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
use crate::prims::sys::{cell, stored};
use crate::typed::Erased;
use std::collections::VecDeque;
use std::ffi::c_void;
use std::sync::{Condvar, LazyLock, Mutex};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

static COMPLETION_GENERATION: AtomicU64 = AtomicU64::new(0);
static COMPLETION_WAIT: LazyLock<(Mutex<()>, Condvar)> = LazyLock::new(|| (Mutex::new(()), Condvar::new()));
static NEXT_RUNTIME_ID: AtomicUsize = AtomicUsize::new(1);
/// The process each runtime runs in, by identity, while it lives. A task of a runtime of another process (the one a
/// lane was forked from, whose threads the fork did not copy) or of one that ended completes in no thread of this
/// process.
static RUNTIMES: LazyLock<Mutex<rustc_hash::FxHashMap<usize, u32>>> = LazyLock::new(Default::default);
const FAILED_ACTION: usize = 1;

/// Wake schedulers that have a waiter or dependent of a task completed on another runtime.
pub(crate) fn notify_shared_completion() {
    let (waiting, changed) = &*COMPLETION_WAIT;
    let _guard = waiting.lock().unwrap();
    COMPLETION_GENERATION.fetch_add(1, Ordering::Release);
    changed.notify_all();
}

/// A new value, owned by the caller.
fn o(x: O) -> R<Obj> {
    Ok(unsafe { Obj::from_raw(x) })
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
}

impl Context {
    fn new(stack: crate::interp::Stack) -> Context {
        Context { stack, frames: Vec::new(), beats: 0, streams: [None, None, None], host: HostState::default() }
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

/// The task manager's state.
#[derive(Default)]
pub struct Tasks {
    id: usize,
    /// The tasks (owned) waiting on each pending task, by its address.
    dependents: rustc_hash::FxHashMap<usize, Vec<Obj>>,
    /// Tasks that can start, owned by the scheduler.
    ready: [VecDeque<Obj>; DEDICATED],
    /// Promise results published by the event loop. Their dependents can run once the callbacks return.
    event_completions: VecDeque<Obj>,
    /// The fibers waiting on each pending task, by its address.
    waiters: rustc_hash::FxHashMap<usize, Vec<usize>>,
    seen_completion: u64,
    /// The tasks `IO.cancel` cancelled (owned), by address.
    canceled: rustc_hash::FxHashMap<usize, Obj>,
    /// The host's state of each scheduled task that has not started ([`Host::task_context`]), by address: the task
    /// is owned by a queue, a source's dependents or a fiber while its entry lasts.
    contexts: rustc_hash::FxHashMap<usize, HostState>,
    sched: Scheduler,
    pub(crate) sync: sync::Waits,
}

impl Tasks {
    pub(crate) fn new() -> Self {
        let mut tasks = Self::default();
        tasks.id = NEXT_RUNTIME_ID.fetch_add(1, Ordering::Relaxed);
        assert!(tasks.id < usize::MAX / 4, "runtime identity exhausted");
        RUNTIMES.lock().unwrap().insert(tasks.id, std::process::id());
        tasks
    }
    pub fn owner_id(&self) -> usize { self.id }
    /// Discard queued tasks and suspended fibers whose elaboration context is ending.
    pub fn end_declaration(&mut self) {
        for queue in &mut self.ready {
            for task in queue.drain(..) {
                self.contexts.remove(&(task.borrow().addr()));
            }
        }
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
    let beats = crate::obj::heartbeats();
    crate::obj::set_heartbeats(ctx.beats);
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
    let t = task.borrow().raw();
    let cur = current(rt);
    let (stack, interp) = rt.tasks.sched.pool.pop().unwrap_or_else(|| (fiber::Stack::new(), crate::interp::Stack::new()));
    let sp = fiber::prepare(&stack, fiber_entry::<H>, rt as *mut Rt<H> as usize);
    let start: Box<dyn FnOnce(*mut c_void)> = Box::new(move |rt: *mut c_void| {
        let rt = unsafe { &mut *(rt as *mut Rt<H>) };
        if let Err(e) = run(rt) {
            fail_task(rt, t, e);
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
fn complete<H: Host>(rt: &mut Rt<H>, t: O, v: O) -> R<()> {
    unsafe {
        let lasting = lasting_without_conversion(rt, v);
        if task_try_publish_local(t, v).expect("a task resolves once") {
            if lasting { task_mark_result_converted(t); }
        } else {
            let v = stored(rt, t, v)?;
            mark_mt(v);
            task_mark_result_converted(t);
            if task_publish(t, v) { notify_shared_completion(); }
        }
    }
    run_dependents(rt, t)
}

fn lasting_without_conversion<H: Host>(rt: &Rt<H>, value: O) -> bool {
    !rt.host.can_hold_local_handles() || is_scalar(value) || (!value.is_null() && unsafe { is_persistent(value) })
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
                if process_shared_completions(rt, true)? { continue; }
                if shared_pending(rt) {
                    let before = COMPLETION_GENERATION.load(Ordering::Acquire);
                    crate::prims::uv::poll_nowait(rt)?;
                    if !rt.tasks.sched.fibers[cur].as_ref().unwrap().blocked { continue; }
                    if process_shared_completions(rt, true)? { continue; }
                    let (waiting, changed) = &*COMPLETION_WAIT;
                    let guard = waiting.lock().unwrap();
                    if COMPLETION_GENERATION.load(Ordering::Acquire) == before {
                        drop(changed.wait_timeout(guard, std::time::Duration::from_millis(10)).unwrap());
                    }
                } else if !crate::prims::uv::run_once(rt)? {
                    return trap("waiting on something no running task or event can bring about");
                }
            }
        }
        Ok(())
    })();
    rt.tasks.sched.fibers[cur].as_mut().unwrap().blocked = false;
    result
}

/// The tasks still running or queued when a program's `main` returns, run to their end, as stock's task manager
/// finalization (`lean_finalize_task_manager`, after `main`) waits for them: the other fibers, the queued tasks and the
/// event loop, until none is left or nothing can make progress.
pub fn finish<H: Host>(rt: &mut Rt<H>) -> R<()> {
    let cur = current(rt);
    loop {
        let s = &mut rt.tasks.sched;
        let others = s.fibers.iter().enumerate().any(|(i, f)| i != cur && f.is_some());
        if !others && rt.tasks.ready.iter().all(VecDeque::is_empty) {
            return Ok(());
        }
        // The running fiber runs again once the others wait or finish.
        s.queue(cur, false);
        if let Some(next) = s.next() {
            switch_to(rt, next);
        } else if !run_ready(rt)? && !crate::prims::uv::run_once(rt)? {
            return Ok(());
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

fn wake_waiters<H: Host>(rt: &mut Rt<H>, t: O) {
    if let Some(ws) = rt.tasks.waiters.remove(&(t as usize)) {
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
    let sources: Vec<usize> = rt.tasks.dependents.keys().copied().collect();
    for address in sources {
        let task = address as O;
        match value(rt, task) {
            Ok(Some(_)) => {
                run_dependents(rt, task)?;
                changed = true;
            }
            Err(error) => {
                wake_waiters(rt, task);
                for dependent in rt.tasks.dependents.remove(&address).unwrap_or_default() {
                    fail_task(rt, dependent.borrow().raw(), Trap(error.0.clone()));
                }
                changed = true;
            }
            Ok(None) => {}
        }
    }
    let waiters: Vec<usize> = rt.tasks.waiters.keys().copied().collect();
    for address in waiters {
        if !matches!(value(rt, address as O), Ok(None)) {
            wake_waiters(rt, address as O);
            changed = true;
        }
    }
    Ok(changed)
}

impl Drop for Tasks {
    fn drop(&mut self) {
        RUNTIMES.lock().unwrap().remove(&self.id);
    }
}

/// Whether a task this runtime waits on is pending on another thread of this process, which may complete it: one of
/// another runtime made in this process, or one of this runtime without an action, a promise another thread may
/// resolve. A task of this runtime with an action waits on its source, which is among the tasks waited on: in a lane
/// forked from the zygote, that source can be a task of another of the zygote's runtimes, whose thread the fork did
/// not copy.
fn shared_pending<H: Host>(rt: &Rt<H>) -> bool {
    let runtimes = RUNTIMES.lock().unwrap();
    let here = std::process::id();
    rt.tasks.waiters.keys().chain(rt.tasks.dependents.keys()).any(|&address| unsafe {
        let task = address as O;
        let owner = task_owner(task);
        task_has_foreign_observer(task)
            && if owner == rt.tasks.id {
                is_scalar(task_action(task))
            } else {
                owner == ESCAPED_CONTEXT || runtimes.get(&owner) == Some(&here)
            }
    })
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
    unsafe {
        let a = alloc_ctor(kind, 3, 0);
        ctor_set(a, 0, source.into_raw());
        ctor_set(a, 1, function.into_raw());
        ctor_set(a, 2, bx(priority));
        Obj::from_raw(a)
    }
}

/// A pending task is shared from creation, as its result may be awaited or resolved by another runtime.
pub(super) fn pending_task<H: Host>(rt: &mut Rt<H>, action: Obj) -> Obj {
    mark_mt_task_action(action.borrow().raw());
    let task = cell(rt, TASK, std::ptr::null_mut(), action.into_raw());
    unsafe {
        (*task).rc = -1;
        set_cell_context(task, rt.tasks.id << 2);
        Obj::from_raw(task)
    }
}

fn pure_task<H: Host>(rt: &mut Rt<H>, result: O) -> O {
    let task = unsafe { completed_task(result, rt.tasks.id) };
    unsafe {
        if lasting_without_conversion(rt, result) { task_mark_result_converted(task); }
    }
    task
}

fn value<H: Host>(_rt: &Rt<H>, task: O) -> R<Option<O>> {
    let value = unsafe { task_result(task) };
    if !value.is_null() {
        if unsafe { task_action(task) } == bx(FAILED_ACTION) {
            return Err(Trap(unsafe { str_ref(value) }.to_owned()));
        }
        return Ok(Some(value));
    }
    Ok(None)
}

/// Execute a ready action. For a bind whose resulting task is pending, the next action forwards its value.
fn advance<H: Host>(rt: &mut Rt<H>, task: O) -> R<()> {
    let raw = unsafe { task_replace_action(task, bx(0)) };
    let state = unsafe { Obj::from_raw(raw) };
    let a = state.borrow();
    let kind = a.tag();
    let argument = if kind & START != 0 {
        bx(0)
    } else {
        let value = unsafe { task_result(a.field(0).raw()) };
        inc(value);
        value
    };
    let result = if kind & FORWARD != 0 {
        argument
    } else {
        let f = a.field(1).to_owned().into_raw();
        with_task(rt, kind & SYNC == 0, |rt| {
            if kind & (START | IO) == IO { rt.apply(f, &[argument, bx(0)]) } else { rt.apply(f, &[argument]) }
        })?
    };
    if kind & BIND == 0 {
        return complete(rt, task, result);
    }
    let inner = unsafe { Obj::from_raw(result) };
    let source = inner.borrow().raw();
    if let Some(result) = value(rt, source)? {
        inc(result);
        return complete(rt, task, result);
    }
    let forward = action(FORWARD | (kind & (SYNC | IO)), inner, Obj::scalar(0), a.field(2).unbox());
    unsafe { dec(task_replace_action(task, forward.into_raw())); }
    wait_on(rt, source, task);
    process_shared_completions(rt, false)?;
    Ok(())
}

/// Keep the pending task until its source completes. The action holds the source alive.
fn wait_on<H: Host>(rt: &mut Rt<H>, source: O, task: O) {
    if unsafe { task_result(source).is_null() && task_owner(source) != rt.tasks.id } {
        unsafe { task_observe(source); }
    }
    let task = unsafe { Ref::from_raw(task) }.to_owned();
    rt.tasks.dependents.entry(source as usize).or_default().push(task);
    rt.tasks.seen_completion = u64::MAX;
}

fn fail_task<H: Host>(rt: &mut Rt<H>, task: O, error: Trap) {
    let mut failed = vec![unsafe { Ref::from_raw(task) }.to_owned()];
    while let Some(task) = failed.pop() {
        let t = task.borrow().raw();
        rt.tasks.contexts.remove(&(t as usize));
        let message = mk_string(&error.0);
        mark_mt(message);
        let old = unsafe { task_replace_action(t, bx(FAILED_ACTION)) };
        unsafe { task_mark_result_converted(t); }
        let observed = unsafe { task_publish(t, message) };
        dec(old);
        wake_waiters(rt, t);
        failed.extend(rt.tasks.dependents.remove(&(t as usize)).unwrap_or_default());
        if observed { notify_shared_completion(); }
    }
}

/// Schedule a dependent after its source gets its value. Synchronous continuations, and a bind's step forwarding
/// the value of the task its function returned (which runs no Lean code), run in the resolver.
fn schedule<H: Host>(rt: &mut Rt<H>, task: Obj) -> R<()> {
    let t = task.borrow().raw();
    let action = unsafe { Ref::from_raw(task_action(t)) };
    let kind = action.tag();
    if kind & IO == 0 && unsafe { sole_reference(t) } {
        rt.tasks.contexts.remove(&(t as usize));
        return Ok(());
    }
    if kind & (SYNC | FORWARD) == 0 {
        let priority = action.field(2).unbox();
        if priority == DEDICATED {
            start_task(rt, task);
        } else {
            rt.tasks.ready[priority].push_back(task);
        }
        return Ok(());
    }
    if let Err(error) = advance(rt, t) {
        fail_task(rt, t, Trap(error.0.clone()));
        return Err(error);
    }
    Ok(())
}

fn run_dependents<H: Host>(rt: &mut Rt<H>, task: O) -> R<()> {
    wake_waiters(rt, task);
    let ready = rt.tasks.dependents.remove(&(task as usize)).unwrap_or_default();
    let cancelled = rt.tasks.canceled.remove(&(task as usize)).is_some();
    let mut error = None;
    // Stock links dependents at the head of each task's list.
    for t in ready.into_iter().rev() {
        if cancelled {
            cancel(rt, t.borrow().raw());
        }
        if let Err(e) = schedule(rt, t) {
            error.get_or_insert(e);
        }
    }
    error.map_or(Ok(()), Err)
}

fn run_dropped_promises<H: Host>(rt: &mut Rt<H>) -> R<()> {
    for address in take_dropped_promises() {
        // A waiter or dependent owns the task. The address alone may refer to a freed cell.
        if (rt.tasks.dependents.contains_key(&address) || rt.tasks.waiters.contains_key(&address))
            && unsafe { !task_result(address as O).is_null() }
        {
            run_dependents(rt, address as O)?;
        }
    }
    Ok(())
}

/// A pure task whose only reference is the queue entry can be dropped.
fn start_task<H: Host>(rt: &mut Rt<H>, task: Obj) -> bool {
    let t = task.borrow().raw();
    let host = rt.tasks.contexts.remove(&(t as usize)).expect("a scheduled task's host state");
    if unsafe { sole_reference(t) && tag(task_action(t)) & IO == 0 } {
        return false;
    }
    spawn(rt, task, host, move |rt| advance(rt, t));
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
        run_dependents(rt, task.borrow().raw())?;
    }
    Ok(dispatched)
}

fn run_ready<H: Host>(rt: &mut Rt<H>) -> R<bool> {
    loop {
        run_dropped_promises(rt)?;
        process_shared_completions(rt, false)?;
        let Some(task) = rt.tasks.ready.iter_mut().rev().find_map(VecDeque::pop_front) else {
            return Ok(false);
        };
        if start_task(rt, task) {
            return Ok(true);
        }
    }
}

fn task_value<H: Host>(rt: &mut Rt<H>, task: Obj) -> R<Obj> {
    let t = task.borrow().raw();
    loop {
        if let Some(result) = value(rt, t)? {
            return Ok(unsafe { Ref::from_raw(result) }.to_owned());
        }
        if run_ready(rt)? {
            continue;
        }
        let me = running(rt);
        rt.tasks.waiters.entry(t as usize).or_default().push(me);
        if unsafe { task_owner(t) != rt.tasks.id } { unsafe { task_observe(t); } }
        if !matches!(value(rt, t), Ok(None)) {
            unwatch(rt, t, me);
            continue;
        }
        let result = block(rt);
        unwatch(rt, t, me);
        result?;
    }
}

fn unwatch<H: Host>(rt: &mut Rt<H>, task: O, fiber: usize) {
    let key = task as usize;
    if let Some(waiters) = rt.tasks.waiters.get_mut(&key) {
        waiters.retain(|&w| w != fiber);
        if waiters.is_empty() {
            rt.tasks.waiters.remove(&key);
        }
    }
}

/// Queue an action, or attach it to its source until that task completes.
fn submit<H: Host>(rt: &mut Rt<H>, kind: u8, source: Obj, f: Obj, priority: usize) -> R<Obj> {
    let source_raw = source.borrow().raw();
    let ready = kind & START != 0 || value(rt, source_raw)?.is_some();
    let action = action(kind, source, f, priority);
    let task = pending_task(rt, action);
    // A scheduled task starts from what its creator has now, whenever it runs; a synchronous continuation runs in
    // the task that resolves its source.
    if kind & SYNC == 0 {
        let host = H::task_context(rt);
        rt.tasks.contexts.insert(task.borrow().addr(), host);
    }
    if ready {
        schedule(rt, task.clone())?;
    } else {
        wait_on(rt, source_raw, task.borrow().raw());
        process_shared_completions(rt, false)?;
    }
    Ok(task)
}

fn map_or_bind<H: Host>(rt: &mut Rt<H>, kind: u8, source: Obj, f: Obj, prio: Obj, sync: u8) -> R<Obj> {
    if sync != 0 && let Some(value) = value(rt, source.borrow().raw())? {
        inc(value);
        let f = f.into_raw();
        let result = if kind & IO == 0 {
            rt.apply(f, &[value])?
        } else {
            with_task(rt, false, |rt| rt.apply(f, &[value, bx(0)]))?
        };
        return if kind & BIND == 0 { o(pure_task(rt, result)) } else { o(result) };
    }
    submit(rt, kind | if sync == 0 { 0 } else { SYNC }, source, f, priority(prio))
}

crate::prim! {
    pub(crate) fn task_pure(rt, _t: Erased, v: Obj) -> Obj {
        o(pure_task(rt, v.into_raw()))
    }
}
crate::prim! {
    /// `Task.get (t)`, consuming `t`.
    pub(crate) fn task_get_own(rt, _t: Erased, t: Obj) -> Obj {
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
crate::prim! {
    /// `IO.waitAny (tasks : @& List (Task α)) (h)`: the value of the first task of `tasks` to finish.
    pub(crate) fn io_wait_any(rt, _t: Erased, tasks: Ref, _h: Erased, _w: Erased) -> Obj {
        loop {
            let mut l = tasks;
            while !l.is_scalar() {
                let t = l.field(0).raw();
                if let Some(v) = value(rt, t)? {
                    return Ok(unsafe { Ref::from_raw(v) }.to_owned());
                }
                l = l.field(1);
            }
            if run_ready(rt)? {
                continue;
            }
            let me = running(rt);
            let mut l = tasks;
            while !l.is_scalar() {
                rt.tasks.waiters.entry(l.field(0).addr()).or_default().push(me);
                if unsafe { task_owner(l.field(0).raw()) != rt.tasks.id } {
                    unsafe { task_observe(l.field(0).raw()); }
                }
                l = l.field(1);
            }
            let mut complete = false;
            l = tasks;
            while !l.is_scalar() {
                complete |= !matches!(value(rt, l.field(0).raw()), Ok(None));
                l = l.field(1);
            }
            if complete {
                l = tasks;
                while !l.is_scalar() {
                    unwatch(rt, l.field(0).raw(), me);
                    l = l.field(1);
                }
                continue;
            }
            let result = block(rt);
            l = tasks;
            while !l.is_scalar() {
                unwatch(rt, l.field(0).raw(), me);
                l = l.field(1);
            }
            result?;
        }
    }
}
crate::prim! {
    /// `IO.getTaskState (t : @&)`: waiting (0), running (1) or finished (2).
    pub(crate) fn io_task_state(rt, _t: Erased, t: Ref, _w: Erased) -> u8 {
        if value(rt, t.raw())?.is_some() {
            return Ok(2);
        }
        let has_action = unsafe { !is_scalar(task_action(t.raw())) };
        Ok(if has_action { 0 } else { 1 })
    }
}
/// Mark task `t` cancelled.
fn cancel<H: Host>(rt: &mut Rt<H>, t: O) {
    rt.tasks.canceled.entry(t as usize).or_insert_with(|| unsafe { Ref::from_raw(t) }.to_owned());
}
crate::prim! {
    /// `IO.cancel (t : @&)`: the task, and the tasks that come to depend on it, see `IO.checkCanceled` true.
    pub(crate) fn io_cancel(rt, _t: Erased, t: Ref, _w: Erased) -> Obj {
        if value(rt, t.raw())?.is_none() {
            cancel(rt, t.raw());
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
    let task = pending_task(rt, Obj::scalar(0)).into_raw();
    // SAFETY: a promise cell holding its result task.
    unsafe { Obj::from_raw(cell(rt, PROMISE, task, bx(0))).cast() }
}

/// A promise argument of a plain primitive: a promise cell, which holds its result task.
impl<'a> crate::typed::Plain for Ref<'a, Promise> {
    #[inline(always)]
    fn decode(w: u64) -> R<Self> { crate::typed::lent_as(w, |o| !o.is_scalar() && o.tag() == PROMISE, "a promise") }
}

impl<'a> Ref<'a, Promise> {
    /// The promise's result task.
    pub fn task(self) -> Ref<'a> {
        debug_assert_eq!(self.object_kind(), ObjKind::Promise, "a promise");
        // SAFETY: a promise cell holds its result task for as long as it lives.
        unsafe { Ref::from_raw(*cell_val(self.raw())) }
    }
    /// Whether the promise is resolved.
    pub fn is_resolved(self) -> bool {
        // SAFETY: a task's result slot, null while it is pending.
        unsafe { !task_result(self.task().raw()).is_null() }
    }
}

/// Resolve promise `p` with `v`, unless it is resolved already, and run the tasks waiting on it.
pub fn resolve<H: Host>(rt: &mut Rt<H>, p: Ref<'_, Promise>, v: Obj) -> R<()> {
    let v = v.into_raw();
    unsafe {
        let task = p.task().raw();
        if task_owner(task) != rt.tasks.id { task_observe(task); }
        if !task_result(task).is_null() {
            dec(v);
            return Ok(());
        }
        let r = alloc_ctor(1, 1, 0);
        let lasting = lasting_without_conversion(rt, v);
        ctor_set(r, 0, v);
        match task_try_publish_local(task, r) {
            Some(true) => {
                if lasting { task_mark_result_converted(task); }
            }
            Some(false) => {
                let result = stored(rt, task, r)?;
                mark_mt(result);
                task_mark_result_converted(task);
                let Some(observed) = task_try_publish(task, result) else {
                    dec(result);
                    return Ok(());
                };
                if observed { notify_shared_completion(); }
            }
            None => { dec(r); return Ok(()); }
        }
        if crate::prims::uv::inside_run() {
            // Keep Lean code outside the callback's foreign stack and its borrows of libuv objects.
            rt.tasks.event_completions.push_back(Ref::from_raw(task).to_owned());
            Ok(())
        } else {
            run_dependents(rt, task)
        }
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

/// A sleeping fiber's wake-up: the fiber and whether its timer fired.
struct Alarm {
    fiber: usize,
    fired: bool,
}
extern "C" fn on_alarm<H: Host>(h: *mut c_void) {
    // SAFETY: `sleep` gave the timer its alarm, which outlives the timer.
    let alarm = unsafe { &mut *(crate::prims::uv::UvHandle::of_callback(h).data() as *mut Alarm) };
    alarm.fired = true;
    let f = alarm.fiber;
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
    let mut alarm = Box::new(Alarm { fiber: running(rt), fired: false });
    h.set_data(&mut *alarm as *mut Alarm as *mut c_void);
    let started = h.timer_start(on_alarm::<H>, ms, 0);
    if started != 0 {
        h.close();
        return trap(format!("starting sleep timer: {started}"));
    }
    let mut r = Ok(());
    while !alarm.fired && r.is_ok() {
        r = block(rt);
    }
    h.timer_stop();
    h.close();
    r
}
crate::prim! {
    /// `dbgSleep (ms) (f)`: `IO.sleep`'s implementation; the task sleeps, the others run.
    pub(crate) fn dbg_sleep(rt, _t: Erased, ms: u32, f: Obj) -> Obj {
        sleep(rt, ms as u64)?;
        o(rt.apply(f.into_raw(), &[bx(0)])?)
    }
}

pub(crate) use sync::{condvar_new, condvar_notify_all, condvar_notify_one, condvar_wait, mutex_lock, mutex_new, mutex_try_lock, mutex_unlock, recmutex_lock, recmutex_try_lock, recmutex_unlock, shared_read, shared_try_read, shared_try_write, shared_unlock_read, shared_unlock_write, shared_write};

#[cfg(test)]
mod tests {
    use super::*;

    struct NoHost;
    impl Host for NoHost {
        fn can_hold_local_handles(&self) -> bool { false }
        fn ext_tag(_: &mut Rt<Self>, _: O) -> R<usize> { unreachable!() }
        fn ext_proj(_: &mut Rt<Self>, _: O, _: usize) -> R<O> { unreachable!() }
        fn ext_sproj(_: &mut Rt<Self>, _: O, _: usize, _: usize) -> R<u64> { unreachable!() }
    }

    /// A lane forked from the zygote waits on a task of a runtime whose thread the fork did not copy; a runtime that
    /// ended stands in for it.
    #[test]
    fn waiting_on_a_task_no_thread_can_complete_fails() {
        let task = {
            let mut ended = Rt::new(NoHost);
            // The promise stays unresolved: it is never released.
            let promise = new_promise(&mut ended);
            let task = promise.borrow().task().to_owned().into_raw();
            std::mem::forget(promise);
            task
        };
        let mut rt = Rt::new(NoHost);
        assert!(task_value(&mut rt, unsafe { Obj::from_raw(task) }).is_err());
    }

    /// A pending task of the waiting runtime that has an action and that another runtime observes completes only
    /// when its source does: with nothing else waited on, nothing completes it.
    #[test]
    fn waiting_on_an_observed_task_of_this_runtime_with_an_action_fails() {
        let mut rt = Rt::new(NoHost);
        let task = pending_task(&mut rt, unsafe { Obj::from_raw(mk_string("action")) }).into_raw();
        unsafe { task_observe(task) };
        assert!(task_value(&mut rt, unsafe { Obj::from_raw(task) }).is_err());
    }
}
