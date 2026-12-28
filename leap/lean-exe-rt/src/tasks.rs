//! Multi-threaded OS task pool, promises, and OS synchronization primitives (`Std.BaseMutex`,
//! `Std.BaseRecursiveMutex`, `Std.BaseSharedMutex`, `Std.Condvar`) for standalone direct-LLVM
//! executables (`libleap_exe_rt.a`).
//!
//! Matches stock Lean 4.37.0 `task_manager` (`src/runtime/object.cpp:755-1110,1280-1335`):
//! - Lazy OS worker pool bounded by `max_std_workers` (`LEAN_NUM_THREADS` or
//!   `available_parallelism()`), priority queues `0..=8` (higher priority first, spawning a worker
//!   when no worker is idle and `num_std_workers < max_std_workers`), and dedicated OS threads for
//!   priority `>= 9` (`Task.Priority.dedicated`).
//! - When a pool worker blocks in `wait_task_borrowed` / `wait_task_owned` (and also
//!   `wait_any_task`, to avoid worker starvation), it parks on a condvar and raises
//!   `max_std_workers` (spawning a replacement worker if none is idle), matching stock
//!   `task_manager::wait_for`. Waiters never run unrelated queued jobs on their own stack.
//! - `finalize` sets `shutting_down` (which `IO.checkCanceled` observes inside tasks, matching
//!   `object.cpp:1284`), wakes workers to drain ready queues and exit, joins them, and waits for
//!   dedicated threads (matching stock `~task_manager`: unresolved promises with dependent
//!   `IO.mapTask` continuations do not block process exit).
//! - Task results live in `TaskNode::result: OnceLock<SendObj>`, eliminating raw back-pointers
//!   into Lean `TASK` cells and any destruction race with `lean-rt`'s `destroy`.

use crate::{StandaloneHost, apply_standalone};
use lean_rt::capi::lean_register_external_class;
use lean_rt::interp::Prim;
use lean_rt::obj::{O, Obj, PROMISE, Ref, TASK, mark_mt};
use lean_rt::typed::Erased;
use rustc_hash::FxHashMap;
use std::cell::{Cell, UnsafeCell};
use std::collections::VecDeque;
use std::ffi::c_void;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, LazyLock, Mutex, OnceLock};
use std::thread::{self, JoinHandle};

pub(crate) const STATE_WAITING: u8 = 0;
pub(crate) const STATE_RUNNING: u8 = 1;
pub(crate) const STATE_FINISHED: u8 = 2;

/// Lean priorities `0..=8` run on the worker pool; `>= 9` (`Task.Priority.dedicated`) spawns a
/// dedicated OS thread.
const DEDICATED_PRIO: usize = 9;
/// Worker / dedicated thread virtual stack size (64 MiB; Linux commits pages lazily so physical
/// RSS is unaffected, while deep recursive `Async`/`Monad` chains match stock's large worker stacks).
const WORKER_STACK_BYTES: usize = 64 * 1024 * 1024;

/// Owned Lean object pointer promoted via `mark_mt` so it is safe to transfer across OS threads.
#[repr(transparent)]
struct SendObj(O);

// SAFETY: Every `SendObj` is created through `SendObj::from_obj`, which runs `mark_mt` before
// sharing across OS threads, so its reference count and reachable children use atomic MT counts.
unsafe impl Send for SendObj {}
unsafe impl Sync for SendObj {}

impl SendObj {
    #[inline]
    fn from_obj(o: Obj) -> Self {
        let raw = o.into_raw();
        mark_mt(raw);
        Self(raw)
    }

    #[inline]
    fn clone_obj(&self) -> Obj {
        // SAFETY: `self.0` is a live MT/persistent/scalar Lean value.
        unsafe { Ref::from_word(self.0 as u64).to_owned() }
    }

    #[inline]
    fn into_obj(self) -> Obj {
        let p = self.0;
        std::mem::forget(self);
        // SAFETY: `SendObj` owned one reference to `p`, now transferred to `Obj`.
        unsafe { Obj::from_word(p as u64) }
    }
}

impl Drop for SendObj {
    fn drop(&mut self) {
        // SAFETY: `SendObj` owns one reference to `self.0`.
        drop(unsafe { Obj::from_word(self.0 as u64) });
    }
}

// ============================================================================
// Current-task TLS for `IO.checkCanceled` & pool membership
// ============================================================================

thread_local! {
    /// Raw pointer to the currently executing `TaskNode`'s `canceled: AtomicBool` on this OS thread.
    static CURRENT_CANCELED: Cell<*const AtomicBool> = const { Cell::new(std::ptr::null()) };
    /// True on standard worker threads owned by `TaskManager`, so blocking waits raise
    /// `max_std_workers` and spawn a replacement worker if needed (stock `task_manager::wait_for`).
    static IS_POOL_WORKER: Cell<bool> = const { Cell::new(false) };
    /// True while running a `(sync := true)` task continuation (stock `LEAN_SYNC_PRIO`).
    static IN_SYNC_TASK: Cell<bool> = const { Cell::new(false) };
}

/// Process-wide shutdown flag observed by `IO.checkCanceled` inside running tasks (`object.cpp:1284`).
static SHUTTING_DOWN: AtomicBool = AtomicBool::new(false);

struct SyncTaskGuard {
    prev: bool,
}

impl SyncTaskGuard {
    fn enter() -> Self {
        Self { prev: IN_SYNC_TASK.with(|c| c.replace(true)) }
    }
}

impl Drop for SyncTaskGuard {
    fn drop(&mut self) {
        IN_SYNC_TASK.with(|c| c.set(self.prev));
    }
}

struct CurrentTaskGuard {
    prev: *const AtomicBool,
}

impl CurrentTaskGuard {
    fn enter(node: &TaskNode) -> Self {
        let ptr: *const AtomicBool = &node.canceled;
        let prev = CURRENT_CANCELED.with(|c| c.replace(ptr));
        Self { prev }
    }
}

impl Drop for CurrentTaskGuard {
    fn drop(&mut self) {
        CURRENT_CANCELED.with(|c| c.set(self.prev));
    }
}

// ============================================================================
// Task node state machine & external drop guard
// ============================================================================

struct WaitAnyGate {
    mu: Mutex<Option<usize>>,
    cv: Condvar,
}

enum TaskWork {
    Spawn { f: SendObj },
    Map { f: SendObj, is_io: bool, sync: bool, prio: usize },
    Bind { f: SendObj, is_io: bool, sync: bool, prio: usize },
}

enum Dependent {
    Continue(Arc<TaskNode>),
    Forward(Arc<TaskNode>),
}

struct TaskInner {
    state: u8,
    /// Set by `task_node_finalize` when the Lean `TASK` cell's references drop to zero.
    task_dropped: bool,
    /// Keeps the Lean `TASK` cell alive until completion when `keep_alive == true`.
    keep_alive_ref: Option<SendObj>,
    /// Pending closure/metadata, taken when the task begins executing or is deactivated.
    work: Option<TaskWork>,
    /// Owned reference to the upstream source / forwarded task so it stays alive while this
    /// dependent task is alive (matching stock `task_manager` dependency ref-counting).
    source_ref: Option<SendObj>,
    /// Dependent tasks to trigger on finish.
    deps: Vec<Dependent>,
    /// `IO.waitAny` listeners waiting for this task to finish.
    wait_any: Vec<(Arc<WaitAnyGate>, usize)>,
}

struct TaskNode {
    canceled: AtomicBool,
    keep_alive: bool,
    /// Completed MT-safe result owned by the `TaskNode` itself (lock-free read once set).
    /// Storing the result here avoids any raw back-pointer into the Lean `TASK` cell.
    result: OnceLock<SendObj>,
    mu: Mutex<TaskInner>,
    cv: Condvar,
}

impl TaskNode {
    fn new(keep_alive: bool, work: Option<TaskWork>) -> Arc<Self> {
        Arc::new(Self {
            canceled: AtomicBool::new(false),
            keep_alive,
            result: OnceLock::new(),
            mu: Mutex::new(TaskInner {
                state: STATE_WAITING,
                task_dropped: false,
                keep_alive_ref: None,
                work,
                source_ref: None,
                deps: Vec::new(),
                wait_any: Vec::new(),
            }),
            cv: Condvar::new(),
        })
    }

    fn is_deactivated_locked(&self, inner: &TaskInner) -> bool {
        inner.task_dropped && !self.keep_alive
    }
}

unsafe extern "C" fn task_node_finalize(data: *mut c_void) {
    if data.is_null() {
        return;
    }
    // SAFETY: `data` was created via `Arc::into_raw` when building the Lean `TASK` cell.
    let node = unsafe { Arc::from_raw(data as *const TaskNode) };
    let (dropped_work, dropped_src, dropped_deps) = {
        let mut inner = node.mu.lock().unwrap();
        inner.task_dropped = true;
        if !node.keep_alive && inner.state != STATE_FINISHED {
            node.canceled.store(true, Ordering::Release);
            let w = inner.work.take();
            let s = inner.source_ref.take();
            let d = std::mem::take(&mut inner.deps);
            (w, s, d)
        } else {
            (None, None, Vec::new())
        }
    };
    drop(dropped_work);
    drop(dropped_src);
    drop(dropped_deps);
}

unsafe extern "C" fn task_node_foreach(data: *mut c_void, f: O) {
    if data.is_null() {
        return;
    }
    // SAFETY: `mark_mt`/`mark_persistent` traverses a live `TASK` cell whose `m_fun` owns `data`
    // and passes `f` borrowed (`b_lean_obj_arg`); `apply_owned` consumes one owned reference to `f`.
    let node = unsafe { &*(data as *const TaskNode) };
    if let Some(res) = node.result.get() {
        let f_owned = unsafe { Ref::from_word(f as u64).to_owned() };
        let _ = apply_owned(f_owned, res.clone_obj(), None);
    }
}

unsafe extern "C" fn noop_foreach(_data: *mut c_void, _f: O) {}

static TASK_NODE_CLASS: LazyLock<usize> = LazyLock::new(|| {
    lean_register_external_class(task_node_finalize, task_node_foreach) as usize
});

/// Extract the `Arc<TaskNode>` attached to a standalone Lean `TASK` cell, if any.
fn task_node_of(t: Ref<'_>) -> Option<Arc<TaskNode>> {
    if t.is_scalar() || t.tag() != TASK {
        return None;
    }
    let act = t.task_action_owned();
    let (kind, data) = act.borrow().external_word()?;
    if kind != *TASK_NODE_CLASS || data == 0 {
        return None;
    }
    let ptr = data as *const TaskNode;
    // SAFETY: `act` owns a live reference to the external object holding `Arc<TaskNode>`,
    // so incrementing the strong count while `act` is live is sound.
    let node = unsafe {
        Arc::increment_strong_count(ptr);
        Arc::from_raw(ptr)
    };
    drop(act);
    Some(node)
}

#[inline]
fn ptr_of<T>(r: Ref<'_, T>) -> O {
    r.addr() as O
}

/// Fast-path result check for a Lean `TASK` returning an owned clone of the finished value
/// (checks `TaskNode::result` first for standalone tasks, falling back to `t.task_result()` for
/// `Task.pure` and libuv promise tasks).
fn task_finished_owned(t: Ref<'_>) -> Option<Obj> {
    if let Some(node) = task_node_of(t) {
        return node.result.get().map(SendObj::clone_obj);
    }
    t.task_result().map(Ref::to_owned)
}

#[inline]
fn task_is_finished(t: Ref<'_>) -> bool {
    if let Some(node) = task_node_of(t) {
        return node.result.get().is_some();
    }
    t.task_result().is_some()
}

/// Allocate a Lean `TASK` object wired to `node`, marking it MT-safe immediately.
fn make_task_obj(node: &Arc<TaskNode>) -> Obj {
    let raw_node = Arc::into_raw(Arc::clone(node)) as usize;
    let ext = Obj::external_word(*TASK_NODE_CLASS, raw_node);
    ext.mark_mt();
    let task = Obj::pending_task(ext, 1);
    task.mark_mt();
    if node.keep_alive {
        let mut inner = node.mu.lock().unwrap();
        inner.keep_alive_ref = Some(SendObj::from_obj(task.clone()));
    }
    task
}

// ============================================================================
// Worker thread pool (`TaskManager`, matching stock `object.cpp:755-1085`)
// ============================================================================

struct ReadyJob {
    node: Arc<TaskNode>,
    arg: Option<SendObj>,
}

struct PoolState {
    queues: [VecDeque<ReadyJob>; DEDICATED_PRIO],
    queues_size: usize,
    max_std_workers: usize,
    idle_std_workers: usize,
    num_std_workers: usize,
    workers: Vec<JoinHandle<()>>,
    active_dedicated: usize,
    shutting_down: bool,
}

struct TaskManager {
    state: Mutex<PoolState>,
    cv: Condvar,
    dedicated_cv: Condvar,
}

impl TaskManager {
    fn new(num_workers: usize) -> Arc<Self> {
        Arc::new(Self {
            state: Mutex::new(PoolState {
                queues: std::array::from_fn(|_| VecDeque::new()),
                queues_size: 0,
                max_std_workers: num_workers.max(1),
                idle_std_workers: 0,
                num_std_workers: 0,
                workers: Vec::new(),
                active_dedicated: 0,
                shutting_down: false,
            }),
            cv: Condvar::new(),
            dedicated_cv: Condvar::new(),
        })
    }

    fn spawn_worker_locked(mgr: &Arc<Self>, st: &mut PoolState) {
        if st.shutting_down {
            return;
        }
        let idx = st.num_std_workers;
        st.num_std_workers += 1;
        let m = Arc::clone(mgr);
        let stack_bytes = crate::configured_stack_size(WORKER_STACK_BYTES);
        let h = thread::Builder::new()
            .name(format!("leap-worker-{idx}"))
            .stack_size(stack_bytes)
            .spawn(move || {
                crate::install_stack_overflow_handler();
                crate::with_rt(|_| Ok(()));
                worker_loop(m);
            })
            .expect("spawn leap task worker thread");
        st.workers.push(h);
    }

    fn enter_blocking(mgr: &Arc<Self>) {
        let mut st = mgr.state.lock().unwrap();
        st.max_std_workers += 1;
        if st.idle_std_workers == 0 {
            Self::spawn_worker_locked(mgr, &mut st);
        } else {
            mgr.cv.notify_one();
        }
    }

    fn leave_blocking(&self) {
        let mut st = self.state.lock().unwrap();
        st.max_std_workers = st.max_std_workers.saturating_sub(1);
    }

    fn enqueue(mgr: &Arc<Self>, prio: usize, job: ReadyJob) {
        if prio >= DEDICATED_PRIO {
            {
                let mut st = mgr.state.lock().unwrap();
                st.active_dedicated += 1;
            }
            let m = Arc::clone(mgr);
            let stack_bytes = crate::configured_stack_size(WORKER_STACK_BYTES);
            thread::Builder::new()
                .name("leap-dedicated".to_owned())
                .stack_size(stack_bytes)
                .spawn(move || {
                    crate::install_stack_overflow_handler();
                    crate::with_rt(|_| Ok(()));
                    run_ready_job(job);
                    let mut st = m.state.lock().unwrap();
                    st.active_dedicated = st.active_dedicated.saturating_sub(1);
                    if st.active_dedicated == 0 {
                        m.dedicated_cv.notify_all();
                    }
                })
                .expect("spawn dedicated leap task thread");
            return;
        }
        let p = prio.min(DEDICATED_PRIO - 1);
        let mut st = mgr.state.lock().unwrap();
        st.queues[p].push_back(job);
        st.queues_size += 1;
        if st.idle_std_workers == 0 && st.num_std_workers < st.max_std_workers {
            Self::spawn_worker_locked(mgr, &mut st);
        } else {
            mgr.cv.notify_one();
        }
    }

    /// Match stock `~task_manager()` (`object.cpp:967-983`): mark shutting down, wake workers to
    /// drain ready queues and exit, join them, and wait for dedicated threads.
    fn finalize(&self) {
        SHUTTING_DOWN.store(true, Ordering::Release);
        let handles = {
            let mut st = self.state.lock().unwrap();
            st.shutting_down = true;
            std::mem::take(&mut st.workers)
        };
        self.cv.notify_all();
        for h in handles {
            let _ = h.join();
        }
        let mut st = self.state.lock().unwrap();
        while st.active_dedicated > 0 {
            st = self.dedicated_cv.wait(st).unwrap();
        }
    }
}

struct BlockingGuard<'a> {
    mgr: &'a Arc<TaskManager>,
    in_pool: bool,
}

impl<'a> BlockingGuard<'a> {
    fn enter(mgr: &'a Arc<TaskManager>) -> Self {
        let in_pool = IS_POOL_WORKER.with(Cell::get);
        if in_pool {
            TaskManager::enter_blocking(mgr);
        }
        Self { mgr, in_pool }
    }
}

impl Drop for BlockingGuard<'_> {
    fn drop(&mut self) {
        if self.in_pool {
            self.mgr.leave_blocking();
        }
    }
}

static MANAGER: OnceLock<Arc<TaskManager>> = OnceLock::new();

fn default_num_workers() -> usize {
    if let Ok(v) = std::env::var("LEAN_NUM_THREADS")
        && let Ok(n) = v.trim().parse::<usize>()
        && n > 0
    {
        return n;
    }
    thread::available_parallelism().map_or(1, |n| n.get()).max(1)
}

pub(crate) fn init_task_manager() {
    let _ = MANAGER.get_or_init(|| TaskManager::new(default_num_workers()));
}

pub(crate) fn init_task_manager_using(num_workers: u32) {
    let n = if num_workers == 0 { default_num_workers() } else { num_workers as usize };
    let _ = MANAGER.get_or_init(|| TaskManager::new(n));
}

pub(crate) fn finalize_task_manager() {
    if let Some(mgr) = MANAGER.get() {
        mgr.finalize();
    }
}

#[inline]
fn manager() -> &'static Arc<TaskManager> {
    MANAGER.get_or_init(|| TaskManager::new(default_num_workers()))
}

fn worker_loop(mgr: Arc<TaskManager>) {
    IS_POOL_WORKER.with(|w| w.set(true));
    let mut st = mgr.state.lock().unwrap();
    st.idle_std_workers += 1;
    loop {
        if st.queues_size == 0 {
            if st.shutting_down {
                break;
            }
            st = mgr.cv.wait(st).unwrap();
            continue;
        }
        // Throttle excess workers created during blocking waits once waiters resume, matching
        // stock `object.cpp:852` (skipping throttling during shutdown so queues always drain).
        if !st.shutting_down
            && st.num_std_workers.saturating_sub(st.idle_std_workers) >= st.max_std_workers
        {
            st = mgr.cv.wait(st).unwrap();
            continue;
        }
        let job = st
            .queues
            .iter_mut()
            .rev()
            .find_map(VecDeque::pop_front)
            .expect("queues_size > 0");
        st.queues_size -= 1;
        st.idle_std_workers -= 1;
        drop(st);
        run_ready_job(job);
        lean_rt::obj::set_heartbeats(0);
        st = mgr.state.lock().unwrap();
        st.idle_std_workers += 1;
    }
    st.idle_std_workers -= 1;
}

// ============================================================================
// Task execution & resolution
// ============================================================================

thread_local! {
    /// Iterative trampoline queue for nested `sync` (`Task.bind` / `Task.map`) continuations,
    /// keeping arbitrarily deep synchronous `Async` chains (such as `cb-select`) in O(1) stack.
    static SYNC_QUEUE: std::cell::RefCell<Option<VecDeque<ReadyJob>>> = const { std::cell::RefCell::new(None) };
}

fn drain_sync_queue() {
    loop {
        let next = SYNC_QUEUE.with(|q| q.borrow_mut().as_mut().and_then(VecDeque::pop_front));
        match next {
            Some(j) => {
                let _sync = SyncTaskGuard::enter();
                run_ready_job(j);
            }
            None => break,
        }
    }
}

fn run_sync_job(job: ReadyJob) {
    let first = SYNC_QUEUE.with(|q| {
        let mut b = q.borrow_mut();
        if let Some(deque) = b.as_mut() {
            deque.push_back(job);
            None
        } else {
            *b = Some(VecDeque::new());
            Some(job)
        }
    });
    let Some(first) = first else {
        return;
    };
    {
        let _sync = SyncTaskGuard::enter();
        run_ready_job(first);
    }
    drain_sync_queue();
    SYNC_QUEUE.with(|q| *q.borrow_mut() = None);
}

fn finish_node(node: &Arc<TaskNode>, val: Obj) {
    let mut pending = vec![(Arc::clone(node), SendObj::from_obj(val))];
    while let Some((cur, val_send)) = pending.pop() {
        let (keep_ref, src_ref, deps, wait_any) = {
            let mut inner = cur.mu.lock().unwrap();
            if inner.state == STATE_FINISHED {
                continue;
            }
            inner.state = STATE_FINISHED;
            if !inner.task_dropped {
                let _ = cur.result.set(SendObj::from_obj(val_send.clone_obj()));
            }
            let keep_ref = inner.keep_alive_ref.take();
            let src_ref = inner.source_ref.take();
            let deps = std::mem::take(&mut inner.deps);
            let wait_any = std::mem::take(&mut inner.wait_any);
            cur.cv.notify_all();
            (keep_ref, src_ref, deps, wait_any)
        };
        // Drop `keep_alive_ref` / `source_ref` outside `cur.mu` to avoid re-entering `task_node_finalize` under the lock.
        drop(keep_ref);
        drop(src_ref);

        for (gate, idx) in wait_any {
            let mut w = gate.mu.lock().unwrap();
            if w.is_none() {
                *w = Some(idx);
                gate.cv.notify_all();
            }
        }

        let was_canceled = cur.canceled.load(Ordering::Acquire);
        for dep in deps {
            match dep {
                Dependent::Forward(target) => {
                    if was_canceled {
                        target.canceled.store(true, Ordering::Release);
                    }
                    pending.push((target, SendObj::from_obj(val_send.clone_obj())));
                }
                Dependent::Continue(dep_node) => {
                    if was_canceled {
                        dep_node.canceled.store(true, Ordering::Release);
                    }
                    let schedule_info = {
                        let inner = dep_node.mu.lock().unwrap();
                        if dep_node.is_deactivated_locked(&inner) || inner.state == STATE_FINISHED {
                            None
                        } else {
                            match &inner.work {
                                Some(TaskWork::Map { sync, prio, .. } | TaskWork::Bind { sync, prio, .. }) => {
                                    Some((*sync, *prio))
                                }
                                _ => None,
                            }
                        }
                    };
                    if let Some((sync, prio)) = schedule_info {
                        let job = ReadyJob { node: dep_node, arg: Some(SendObj::from_obj(val_send.clone_obj())) };
                        if sync {
                            run_sync_job(job);
                        } else {
                            TaskManager::enqueue(manager(), prio, job);
                        }
                    }
                }
            }
        }
    }
}

#[inline]
fn apply_owned(f: Obj, a0: Obj, a1: Option<Obj>) -> Obj {
    // SAFETY: `f`, `a0`, and optional `a1` transfer ownership to `apply_standalone`.
    unsafe {
        let f_word = f.into_raw() as u64;
        let res = match a1 {
            Some(b) => apply_standalone(f_word, &[a0.into_raw() as u64, b.into_raw() as u64]),
            None => apply_standalone(f_word, &[a0.into_raw() as u64]),
        };
        Obj::from_word(res)
    }
}

fn run_ready_job(job: ReadyJob) {
    let node = job.node;
    let (work, src_ref) = {
        let mut inner = node.mu.lock().unwrap();
        if inner.state == STATE_FINISHED || node.is_deactivated_locked(&inner) {
            let s = inner.source_ref.take();
            drop(inner);
            drop(s);
            return;
        }
        inner.state = STATE_RUNNING;
        (inner.work.take(), inner.source_ref.take())
    };
    drop(src_ref);
    let Some(work) = work else {
        return;
    };

    let _guard = CurrentTaskGuard::enter(&node);
    lean_rt::obj::set_heartbeats(0);
    match work {
        TaskWork::Spawn { f } => {
            let res = apply_owned(f.into_obj(), Obj::scalar(0), None);
            finish_node(&node, res);
        }
        TaskWork::Map { f, is_io, .. } => {
            let arg = job.arg.expect("map source value").into_obj();
            let res = apply_owned(f.into_obj(), arg, is_io.then(|| Obj::scalar(0)));
            finish_node(&node, res);
        }
        TaskWork::Bind { f, is_io, .. } => {
            let arg = job.arg.expect("bind source value").into_obj();
            let inner_task = apply_owned(f.into_obj(), arg, is_io.then(|| Obj::scalar(0)));
            attach_forward(&inner_task, node);
        }
    }
}

/// Forward the result of `inner_task` into `target` once `inner_task` finishes.
fn attach_forward(inner_task: &Obj, target: Arc<TaskNode>) {
    if let Some(val) = task_finished_owned(inner_task.borrow()) {
        finish_node(&target, val);
        return;
    }
    if let Some(src_node) = task_node_of(inner_task.borrow()) {
        if target.canceled.load(Ordering::Acquire) {
            src_node.canceled.store(true, Ordering::Release);
        }
        // Keep `inner_task` alive while `target` waits for it to finish.
        {
            let mut t_inner = target.mu.lock().unwrap();
            if t_inner.state == STATE_FINISHED || target.is_deactivated_locked(&t_inner) {
                return;
            }
            t_inner.source_ref = Some(SendObj::from_obj(inner_task.clone()));
        }
        let already = {
            let mut s_inner = src_node.mu.lock().unwrap();
            if s_inner.state == STATE_FINISHED {
                true
            } else {
                s_inner.deps.push(Dependent::Forward(Arc::clone(&target)));
                false
            }
        };
        if already
            && let Some(val) = src_node.result.get()
        {
            finish_node(&target, val.clone_obj());
        }
    } else {
        // Fallback: foreign/completed task without a TaskNode.
        let val = wait_task_owned(inner_task.borrow());
        finish_node(&target, val);
    }
}

// ============================================================================
// Public task API (called from both `PRIM_INDEX` and `c_abi.rs`)
// ============================================================================

#[inline]
fn prio_from_nat(p: Obj) -> usize {
    let r = p.borrow();
    if r.is_scalar() {
        r.unbox().min(DEDICATED_PRIO)
    } else {
        DEDICATED_PRIO
    }
}

pub(crate) fn task_pure(v: Obj) -> Obj {
    let t = Obj::completed_task(v, 1);
    t.borrow().task_mark_result_converted();
    t
}

pub(crate) fn task_spawn(c: Obj, prio: usize, _is_io: bool, keep_alive: bool) -> Obj {
    let f = SendObj::from_obj(c);
    let node = TaskNode::new(keep_alive, Some(TaskWork::Spawn { f }));
    let task = make_task_obj(&node);
    TaskManager::enqueue(manager(), prio, ReadyJob { node, arg: None });
    task
}

pub(crate) fn task_map_or_bind(
    source: Obj,
    f: Obj,
    prio: usize,
    sync: bool,
    is_io: bool,
    is_bind: bool,
    keep_alive: bool,
) -> Obj {
    // Fast path for synchronous continuations on an already-finished source task.
    if sync && let Some(val) = task_finished_owned(source.borrow()) {
        let res = apply_owned(f, val, is_io.then(|| Obj::scalar(0)));
        return if is_bind { res } else { task_pure(res) };
    }

    let f_send = SendObj::from_obj(f);
    let work = if is_bind {
        TaskWork::Bind { f: f_send, is_io, sync, prio }
    } else {
        TaskWork::Map { f: f_send, is_io, sync, prio }
    };
    let node = TaskNode::new(keep_alive, Some(work));
    let task = make_task_obj(&node);

    // Check if `source` already completed.
    if let Some(val) = task_finished_owned(source.borrow()) {
        let job = ReadyJob { node, arg: Some(SendObj::from_obj(val)) };
        if sync {
            run_sync_job(job);
        } else {
            TaskManager::enqueue(manager(), prio, job);
        }
        return task;
    }

    if let Some(src_node) = task_node_of(source.borrow()) {
        // Keep `source` alive until `node` starts or is deactivated (so `Task.spawn` -> `Task.map`
        // chains do not prematurely cancel `source` when the caller drops its handle to `source`).
        {
            let mut n_inner = node.mu.lock().unwrap();
            n_inner.source_ref = Some(SendObj::from_obj(source.clone()));
        }
        let already = {
            let mut s_inner = src_node.mu.lock().unwrap();
            if s_inner.state == STATE_FINISHED {
                true
            } else {
                s_inner.deps.push(Dependent::Continue(Arc::clone(&node)));
                false
            }
        };
        if already {
            let val = wait_task_owned(source.borrow());
            let job = ReadyJob { node, arg: Some(SendObj::from_obj(val)) };
            if sync {
                run_sync_job(job);
            } else {
                TaskManager::enqueue(manager(), prio, job);
            }
        }
    } else {
        let val = wait_task_owned(source.borrow());
        let job = ReadyJob { node, arg: Some(SendObj::from_obj(val)) };
        if sync {
            run_sync_job(job);
        } else {
            TaskManager::enqueue(manager(), prio, job);
        }
    }
    task
}

fn check_not_in_sync_task() {
    if IN_SYNC_TASK.with(Cell::get) {
        // SAFETY: NUL-terminated C string literal; matches stock `object.cpp:1028`.
        unsafe { crate::c_abi::lean_panic(c"`Task.get` called from a `(sync := true)` task".as_ptr(), false) };
    }
}

/// Block the current OS thread until `t` finishes and return a borrowed pointer to its result.
pub(crate) fn wait_task_borrowed(t: Ref<'_>) -> O {
    drain_sync_queue();
    if let Some(node) = task_node_of(t) {
        if let Some(res) = node.result.get() {
            return res.0;
        }
        check_not_in_sync_task();
        let _blocking = BlockingGuard::enter(manager());
        let mut inner = node.mu.lock().unwrap();
        while inner.state != STATE_FINISHED {
            inner = node.cv.wait(inner).unwrap();
        }
        drop(inner);
        return node.result.get().expect("live finished task has result").0;
    }
    if let Some(val) = t.task_result() {
        return ptr_of(val);
    }
    check_not_in_sync_task();
    // Fallback for any non-TaskNode pending task (e.g. a libuv promise): spin-yield until published.
    let _blocking = BlockingGuard::enter(manager());
    loop {
        if let Some(val) = t.task_result() {
            return ptr_of(val);
        }
        thread::yield_now();
    }
}

pub(crate) fn wait_task_owned(t: Ref<'_>) -> Obj {
    drain_sync_queue();
    if let Some(node) = task_node_of(t) {
        if let Some(res) = node.result.get() {
            return res.clone_obj();
        }
        check_not_in_sync_task();
        let _blocking = BlockingGuard::enter(manager());
        let mut inner = node.mu.lock().unwrap();
        while inner.state != STATE_FINISHED {
            inner = node.cv.wait(inner).unwrap();
        }
        drop(inner);
        return node.result.get().expect("live finished task has result").clone_obj();
    }
    if let Some(val) = t.task_result() {
        return val.to_owned();
    }
    check_not_in_sync_task();
    let _blocking = BlockingGuard::enter(manager());
    loop {
        if let Some(val) = t.task_result() {
            return val.to_owned();
        }
        thread::yield_now();
    }
}

pub(crate) fn task_cancel(t: Ref<'_>) {
    if let Some(node) = task_node_of(t) {
        if node.result.get().is_none() {
            node.canceled.store(true, Ordering::Release);
        }
    }
}

pub(crate) fn task_check_canceled() -> bool {
    CURRENT_CANCELED.with(|c| {
        let ptr = c.get();
        if ptr.is_null() {
            false
        } else {
            // SAFETY: `CurrentTaskGuard` guarantees `ptr` points to the live `Arc<TaskNode>` on stack.
            SHUTTING_DOWN.load(Ordering::Acquire) || unsafe { (*ptr).load(Ordering::Acquire) }
        }
    })
}

pub(crate) fn task_state(t: Ref<'_>) -> u8 {
    if let Some(node) = task_node_of(t) {
        if node.result.get().is_some() {
            return STATE_FINISHED;
        }
        node.mu.lock().unwrap().state
    } else if t.task_result().is_some() {
        STATE_FINISHED
    } else {
        STATE_WAITING
    }
}

/// Wait for the first task in `task_list` to finish and return that winning `Task` (borrowed).
pub(crate) fn wait_any_task<'a>(task_list: Ref<'a>) -> Ref<'a> {
    drain_sync_queue();
    let mut tasks: Vec<Ref<'a>> = Vec::new();
    let mut cur = task_list;
    while !cur.is_scalar() {
        let head = cur.field(0);
        if task_is_finished(head) {
            return head;
        }
        tasks.push(head);
        cur = cur.field(1);
    }
    assert!(!tasks.is_empty(), "IO.waitAny called with empty task list");

    let gate = Arc::new(WaitAnyGate {
        mu: Mutex::new(None),
        cv: Condvar::new(),
    });
    for (idx, &t_ref) in tasks.iter().enumerate() {
        if task_is_finished(t_ref) {
            return t_ref;
        }
        if let Some(node) = task_node_of(t_ref) {
            let mut inner = node.mu.lock().unwrap();
            if inner.state == STATE_FINISHED {
                return t_ref;
            }
            inner.wait_any.push((Arc::clone(&gate), idx));
        }
    }
    let _blocking = BlockingGuard::enter(manager());
    let winner = {
        let mut w = gate.mu.lock().unwrap();
        while w.is_none() {
            w = gate.cv.wait(w).unwrap();
        }
        w.unwrap()
    };
    tasks[winner]
}

// ============================================================================
// Promises (`IO.Promise`)
// ============================================================================

unsafe extern "C" fn promise_drop_finalize(data: *mut c_void) {
    if data.is_null() {
        return;
    }
    // SAFETY: `data` was created via `Arc::into_raw` in `promise_new`.
    let node = unsafe { Arc::from_raw(data as *const TaskNode) };
    // Dropping an unresolved promise resolves its result task to `Option.none` (`scalar(0)`).
    let finished = node.mu.lock().unwrap().state == STATE_FINISHED;
    if !finished {
        finish_node(&node, Obj::scalar(0));
    }
}

static PROMISE_DROP_CLASS: LazyLock<usize> = LazyLock::new(|| {
    lean_register_external_class(promise_drop_finalize, noop_foreach) as usize
});

fn promise_new_obj() -> Obj {
    let node = TaskNode::new(false, None);
    let result_task = make_task_obj(&node);
    let drop_guard = Obj::external_word(*PROMISE_DROP_CLASS, Arc::into_raw(node) as usize);
    drop_guard.mark_mt();
    let p = Obj::new_cell_in(PROMISE, result_task, drop_guard, 0);
    p.mark_mt();
    p
}

fn promise_resolve_obj(v: Obj, p: Ref<'_>) {
    let res_task = p.promise_task_ref();
    if let Some(node) = task_node_of(res_task) {
        let some_v = Obj::ctor(1, [v], 0);
        finish_node(&node, some_v);
    }
}

fn option_get_or_block_obj(opt: Obj) -> Obj {
    let r = opt.borrow();
    if !r.is_scalar() {
        return r.field(0).to_owned();
    }
    // `Option.none` means the promise was dropped without ever being resolved; stock blocks forever.
    static FOREVER: LazyLock<(Mutex<bool>, Condvar)> =
        LazyLock::new(|| (Mutex::new(false), Condvar::new()));
    let mut g = FOREVER.0.lock().unwrap();
    while !*g {
        g = FOREVER.1.wait(g).unwrap();
    }
    unreachable!()
}

// ============================================================================
// OS Synchronization Primitives (`pthread_mutex_t`, `pthread_rwlock_t`, `pthread_cond_t`)
// ============================================================================

struct RawMutex {
    mu: UnsafeCell<libc::pthread_mutex_t>,
}

unsafe extern "C" fn raw_mutex_finalize(data: *mut c_void) {
    if data.is_null() {
        return;
    }
    // SAFETY: `data` was allocated by `Box::into_raw` in `new_pthread_mutex` and no live reference remains.
    unsafe {
        let boxed = Box::from_raw(data as *mut RawMutex);
        libc::pthread_mutex_destroy(boxed.mu.get());
    }
}

static MUTEX_CLASS: LazyLock<usize> = LazyLock::new(|| {
    lean_register_external_class(raw_mutex_finalize, noop_foreach) as usize
});

fn new_pthread_mutex(recursive: bool) -> Obj {
    let boxed = Box::new(RawMutex {
        mu: UnsafeCell::new(libc::PTHREAD_MUTEX_INITIALIZER),
    });
    // SAFETY: `boxed.mu` is owned and initialized once before publishing.
    unsafe {
        if recursive {
            let mut attr: libc::pthread_mutexattr_t = std::mem::zeroed();
            libc::pthread_mutexattr_init(&mut attr);
            libc::pthread_mutexattr_settype(&mut attr, libc::PTHREAD_MUTEX_RECURSIVE);
            libc::pthread_mutex_init(boxed.mu.get(), &attr);
            libc::pthread_mutexattr_destroy(&mut attr);
        } else {
            libc::pthread_mutex_init(boxed.mu.get(), std::ptr::null());
        }
    }
    let ptr = Box::into_raw(boxed) as usize;
    let ext = Obj::external_word(*MUTEX_CLASS, ptr);
    ext.mark_mt();
    ext
}

#[inline]
fn mutex_ptr(r: Ref<'_>) -> *mut libc::pthread_mutex_t {
    let (kind, data) = r.external_word().expect("pthread mutex external");
    assert!(kind == *MUTEX_CLASS && data != 0, "expected RawMutex external");
    // SAFETY: `kind == *MUTEX_CLASS` ensures `data` is a live `RawMutex` kept alive by borrowed `r`;
    // `UnsafeCell::get()` returns a raw pointer without asserting exclusive `&mut` access.
    unsafe { (*(data as *const RawMutex)).mu.get() }
}

struct RawRwLock {
    rw: UnsafeCell<libc::pthread_rwlock_t>,
}

unsafe extern "C" fn raw_rwlock_finalize(data: *mut c_void) {
    if data.is_null() {
        return;
    }
    // SAFETY: `data` was allocated by `Box::into_raw` in `new_pthread_rwlock` and no live reference remains.
    unsafe {
        let boxed = Box::from_raw(data as *mut RawRwLock);
        libc::pthread_rwlock_destroy(boxed.rw.get());
    }
}

static RWLOCK_CLASS: LazyLock<usize> = LazyLock::new(|| {
    lean_register_external_class(raw_rwlock_finalize, noop_foreach) as usize
});

fn new_pthread_rwlock() -> Obj {
    let boxed = Box::new(RawRwLock {
        rw: UnsafeCell::new(libc::PTHREAD_RWLOCK_INITIALIZER),
    });
    // SAFETY: `boxed.rw` is owned and initialized once before publishing.
    unsafe {
        libc::pthread_rwlock_init(boxed.rw.get(), std::ptr::null());
    }
    let ptr = Box::into_raw(boxed) as usize;
    let ext = Obj::external_word(*RWLOCK_CLASS, ptr);
    ext.mark_mt();
    ext
}

#[inline]
fn rwlock_ptr(r: Ref<'_>) -> *mut libc::pthread_rwlock_t {
    let (kind, data) = r.external_word().expect("pthread rwlock external");
    assert!(kind == *RWLOCK_CLASS && data != 0, "expected RawRwLock external");
    // SAFETY: `kind == *RWLOCK_CLASS` ensures `data` is a live `RawRwLock` kept alive by borrowed `r`;
    // `UnsafeCell::get()` returns a raw pointer without asserting exclusive `&mut` access.
    unsafe { (*(data as *const RawRwLock)).rw.get() }
}

struct RawCondvar {
    cv: UnsafeCell<libc::pthread_cond_t>,
}

unsafe extern "C" fn raw_condvar_finalize(data: *mut c_void) {
    if data.is_null() {
        return;
    }
    // SAFETY: `data` was allocated by `Box::into_raw` in `new_pthread_condvar` and no live reference remains.
    unsafe {
        let boxed = Box::from_raw(data as *mut RawCondvar);
        libc::pthread_cond_destroy(boxed.cv.get());
    }
}

static CONDVAR_CLASS: LazyLock<usize> = LazyLock::new(|| {
    lean_register_external_class(raw_condvar_finalize, noop_foreach) as usize
});

fn new_pthread_condvar() -> Obj {
    let boxed = Box::new(RawCondvar {
        cv: UnsafeCell::new(libc::PTHREAD_COND_INITIALIZER),
    });
    // SAFETY: `boxed.cv` is owned and initialized once before publishing.
    unsafe {
        libc::pthread_cond_init(boxed.cv.get(), std::ptr::null());
    }
    let ptr = Box::into_raw(boxed) as usize;
    let ext = Obj::external_word(*CONDVAR_CLASS, ptr);
    ext.mark_mt();
    ext
}

#[inline]
fn condvar_ptr(r: Ref<'_>) -> *mut libc::pthread_cond_t {
    let (kind, data) = r.external_word().expect("pthread condvar external");
    assert!(kind == *CONDVAR_CLASS && data != 0, "expected RawCondvar external");
    // SAFETY: `kind == *CONDVAR_CLASS` ensures `data` is a live `RawCondvar` kept alive by borrowed `r`;
    // `UnsafeCell::get()` returns a raw pointer without asserting exclusive `&mut` access.
    unsafe { (*(data as *const RawCondvar)).cv.get() }
}

// ============================================================================
// Typed primitive overrides for `PRIM_INDEX` (`lean_rt::prim!`)
// ============================================================================

lean_rt::prim! {
    fn prim_task_pure[](_rt: StandaloneHost, _t: Erased, v: Obj) -> Obj {
        Ok(task_pure(v))
    }
}

lean_rt::prim! {
    fn prim_task_get_own[](_rt: StandaloneHost, _t: Erased, t: Obj) -> Obj {
        let val = wait_task_owned(t.borrow());
        drop(t);
        Ok(val)
    }
}

lean_rt::prim! {
    fn prim_task_spawn[](_rt: StandaloneHost, _t: Erased, f: Obj, prio: Obj) -> Obj {
        Ok(task_spawn(f, prio_from_nat(prio), false, false))
    }
}

lean_rt::prim! {
    fn prim_task_map[](_rt: StandaloneHost, _a: Erased, _b: Erased, f: Obj, t: Obj, prio: Obj, sync: bool) -> Obj {
        Ok(task_map_or_bind(t, f, prio_from_nat(prio), sync, false, false, false))
    }
}

lean_rt::prim! {
    fn prim_task_bind[](_rt: StandaloneHost, _a: Erased, _b: Erased, t: Obj, f: Obj, prio: Obj, sync: bool) -> Obj {
        Ok(task_map_or_bind(t, f, prio_from_nat(prio), sync, false, true, false))
    }
}

lean_rt::prim! {
    fn prim_io_as_task[](_rt: StandaloneHost, _t: Erased, act: Obj, prio: Obj, _w: Erased) -> Obj {
        Ok(task_spawn(act, prio_from_nat(prio), true, true))
    }
}

lean_rt::prim! {
    fn prim_io_map_task[](_rt: StandaloneHost, _a: Erased, _b: Erased, f: Obj, t: Obj, prio: Obj, sync: bool, _w: Erased) -> Obj {
        Ok(task_map_or_bind(t, f, prio_from_nat(prio), sync, true, false, true))
    }
}

lean_rt::prim! {
    fn prim_io_bind_task[](_rt: StandaloneHost, _a: Erased, _b: Erased, t: Obj, f: Obj, prio: Obj, sync: bool, _w: Erased) -> Obj {
        Ok(task_map_or_bind(t, f, prio_from_nat(prio), sync, true, true, true))
    }
}

lean_rt::prim! {
    fn prim_io_wait[](_rt: StandaloneHost, _t: Erased, t: Obj, _w: Erased) -> Obj {
        let val = wait_task_owned(t.borrow());
        drop(t);
        Ok(val)
    }
}

lean_rt::prim! {
    fn prim_io_wait_any[](_rt: StandaloneHost, _t: Erased, tasks: Ref, _w: Erased) -> Obj {
        Ok(wait_task_owned(wait_any_task(tasks)))
    }
}

lean_rt::prim! {
    fn prim_io_cancel[](_rt: StandaloneHost, _t: Erased, t: Ref, _w: Erased) -> Obj {
        task_cancel(t);
        Ok(Obj::scalar(0))
    }
}

lean_rt::prim! {
    fn prim_io_check_canceled[](_rt: StandaloneHost, _w: Erased) -> bool {
        Ok(task_check_canceled())
    }
}

lean_rt::prim! {
    fn prim_io_task_state[](_rt: StandaloneHost, _t: Erased, t: Ref, _w: Erased) -> u8 {
        Ok(task_state(t))
    }
}

lean_rt::prim! {
    fn prim_dbg_sleep[](_rt: StandaloneHost, _t: Erased, ms: u32, f: Obj) -> Obj {
        thread::sleep(std::time::Duration::from_millis(ms as u64));
        Ok(apply_owned(f, Obj::scalar(0), None))
    }
}

lean_rt::prim! {
    fn prim_promise_new[](_rt: StandaloneHost, _t: Erased, _w: Erased) -> Obj {
        Ok(promise_new_obj())
    }
}

lean_rt::prim! {
    fn prim_promise_resolve[](_rt: StandaloneHost, _t: Erased, v: Obj, p: Ref, _w: Erased) -> Obj {
        promise_resolve_obj(v, p);
        Ok(Obj::scalar(0))
    }
}

lean_rt::prim! {
    fn prim_promise_result_opt[](_rt: StandaloneHost, _t: Erased, p: Ref) -> Obj {
        Ok(p.promise_task_ref().to_owned())
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_io_promise_result_opt(p: O) -> O {
    // SAFETY: `p` is a borrowed `IO.Promise`.
    let p_ref = unsafe { Ref::from_word(p as u64) };
    p_ref.promise_task_ref().to_owned().into_raw()
}

lean_rt::prim! {
    fn prim_option_get_or_block[](_rt: StandaloneHost, _a: Erased, _i: Erased, opt: Obj) -> Obj {
        Ok(option_get_or_block_obj(opt))
    }
}

lean_rt::prim! {
    fn prim_mutex_new[](_rt: StandaloneHost, _w: Erased) -> Obj {
        Ok(new_pthread_mutex(false))
    }
}

lean_rt::prim! {
    fn prim_recmutex_new[](_rt: StandaloneHost, _w: Erased) -> Obj {
        Ok(new_pthread_mutex(true))
    }
}

lean_rt::prim! {
    fn prim_mutex_lock[](_rt: StandaloneHost, m: Ref, _w: Erased) -> Obj {
        // SAFETY: `m` is a live `RawMutex` external object.
        unsafe { libc::pthread_mutex_lock(mutex_ptr(m)) };
        Ok(Obj::scalar(0))
    }
}

lean_rt::prim! {
    fn prim_mutex_try_lock[](_rt: StandaloneHost, m: Ref, _w: Erased) -> bool {
        // SAFETY: `m` is a live `RawMutex` external object.
        let rc = unsafe { libc::pthread_mutex_trylock(mutex_ptr(m)) };
        Ok(rc == 0)
    }
}

lean_rt::prim! {
    fn prim_mutex_unlock[](_rt: StandaloneHost, m: Ref, _w: Erased) -> Obj {
        // SAFETY: `m` is a live `RawMutex` external object.
        unsafe { libc::pthread_mutex_unlock(mutex_ptr(m)) };
        Ok(Obj::scalar(0))
    }
}

lean_rt::prim! {
    fn prim_rwlock_new[](_rt: StandaloneHost, _w: Erased) -> Obj {
        Ok(new_pthread_rwlock())
    }
}

lean_rt::prim! {
    fn prim_rwlock_read[](_rt: StandaloneHost, rw: Ref, _w: Erased) -> Obj {
        // SAFETY: `rw` is a live `RawRwLock` external object.
        unsafe { libc::pthread_rwlock_rdlock(rwlock_ptr(rw)) };
        Ok(Obj::scalar(0))
    }
}

lean_rt::prim! {
    fn prim_rwlock_try_read[](_rt: StandaloneHost, rw: Ref, _w: Erased) -> bool {
        // SAFETY: `rw` is a live `RawRwLock` external object.
        let rc = unsafe { libc::pthread_rwlock_tryrdlock(rwlock_ptr(rw)) };
        Ok(rc == 0)
    }
}

lean_rt::prim! {
    fn prim_rwlock_write[](_rt: StandaloneHost, rw: Ref, _w: Erased) -> Obj {
        // SAFETY: `rw` is a live `RawRwLock` external object.
        unsafe { libc::pthread_rwlock_wrlock(rwlock_ptr(rw)) };
        Ok(Obj::scalar(0))
    }
}

lean_rt::prim! {
    fn prim_rwlock_try_write[](_rt: StandaloneHost, rw: Ref, _w: Erased) -> bool {
        // SAFETY: `rw` is a live `RawRwLock` external object.
        let rc = unsafe { libc::pthread_rwlock_trywrlock(rwlock_ptr(rw)) };
        Ok(rc == 0)
    }
}

lean_rt::prim! {
    fn prim_rwlock_unlock[](_rt: StandaloneHost, rw: Ref, _w: Erased) -> Obj {
        // SAFETY: `rw` is a live `RawRwLock` external object.
        unsafe { libc::pthread_rwlock_unlock(rwlock_ptr(rw)) };
        Ok(Obj::scalar(0))
    }
}

lean_rt::prim! {
    fn prim_condvar_new[](_rt: StandaloneHost, _w: Erased) -> Obj {
        Ok(new_pthread_condvar())
    }
}

lean_rt::prim! {
    fn prim_condvar_wait[](_rt: StandaloneHost, cv: Ref, m: Ref, _w: Erased) -> Obj {
        // SAFETY: `cv` and `m` are live `RawCondvar` and `RawMutex` external objects.
        unsafe { libc::pthread_cond_wait(condvar_ptr(cv), mutex_ptr(m)) };
        Ok(Obj::scalar(0))
    }
}

lean_rt::prim! {
    fn prim_condvar_notify_one[](_rt: StandaloneHost, cv: Ref, _w: Erased) -> Obj {
        // SAFETY: `cv` is a live `RawCondvar` external object.
        unsafe { libc::pthread_cond_signal(condvar_ptr(cv)) };
        Ok(Obj::scalar(0))
    }
}

lean_rt::prim! {
    fn prim_condvar_notify_all[](_rt: StandaloneHost, cv: Ref, _w: Erased) -> Obj {
        // SAFETY: `cv` is a live `RawCondvar` external object.
        unsafe { libc::pthread_cond_broadcast(condvar_ptr(cv)) };
        Ok(Obj::scalar(0))
    }
}

/// Replace `lean-rt`'s single-threaded fiber task/promise/sync primitives in `PRIM_INDEX` with
/// the standalone multi-threaded OS pool and OS synchronization primitives.
pub(crate) fn install_overrides(
    prims: &mut [Prim<StandaloneHost>],
    by_lean: &FxHashMap<&'static str, u32>,
    by_sym: &FxHashMap<&'static str, u32>,
) {
    let overrides: &[(&str, &str, Prim<StandaloneHost>)] = &[
        ("lean_task_pure", "Task.pure", prim_task_pure().imp),
        ("lean_task_get_own", "Task.get", prim_task_get_own().imp),
        ("lean_task_spawn", "Task.spawn", prim_task_spawn().imp),
        ("lean_task_map", "Task.map", prim_task_map().imp),
        ("lean_task_bind", "Task.bind", prim_task_bind().imp),
        ("lean_io_as_task", "BaseIO.asTask", prim_io_as_task().imp),
        ("lean_io_map_task", "BaseIO.mapTask", prim_io_map_task().imp),
        ("lean_io_bind_task", "BaseIO.bindTask", prim_io_bind_task().imp),
        ("lean_io_wait", "IO.wait", prim_io_wait().imp),
        ("lean_io_wait_any", "IO.waitAny", prim_io_wait_any().imp),
        ("lean_io_cancel", "IO.cancel", prim_io_cancel().imp),
        ("lean_io_check_canceled", "IO.checkCanceled", prim_io_check_canceled().imp),
        ("lean_io_get_task_state", "IO.getTaskState", prim_io_task_state().imp),
        ("lean_dbg_sleep", "dbgSleep", prim_dbg_sleep().imp),
        ("lean_io_promise_new", "IO.Promise.new", prim_promise_new().imp),
        ("lean_io_promise_resolve", "IO.Promise.resolve", prim_promise_resolve().imp),
        ("lean_io_promise_result_opt", "IO.Promise.result?", prim_promise_result_opt().imp),
        ("lean_option_get_or_block", "_private.Init.System.Promise.0.IO.Option.getOrBlock!", prim_option_get_or_block().imp),
        ("lean_io_basemutex_new", "Std.BaseMutex.new", prim_mutex_new().imp),
        ("lean_io_basemutex_lock", "Std.BaseMutex.lock", prim_mutex_lock().imp),
        ("lean_io_basemutex_try_lock", "Std.BaseMutex.tryLock", prim_mutex_try_lock().imp),
        ("lean_io_basemutex_unlock", "Std.BaseMutex.unlock", prim_mutex_unlock().imp),
        ("lean_io_baserecmutex_new", "Std.BaseRecursiveMutex.new", prim_recmutex_new().imp),
        ("lean_io_baserecmutex_lock", "Std.BaseRecursiveMutex.lock", prim_mutex_lock().imp),
        ("lean_io_baserecmutex_try_lock", "Std.BaseRecursiveMutex.tryLock", prim_mutex_try_lock().imp),
        ("lean_io_baserecmutex_unlock", "Std.BaseRecursiveMutex.unlock", prim_mutex_unlock().imp),
        ("lean_io_basesharedmutex_new", "Std.BaseSharedMutex.new", prim_rwlock_new().imp),
        ("lean_io_basesharedmutex_read", "Std.BaseSharedMutex.read", prim_rwlock_read().imp),
        ("lean_io_basesharedmutex_try_read", "Std.BaseSharedMutex.tryRead", prim_rwlock_try_read().imp),
        ("lean_io_basesharedmutex_unlock_read", "Std.BaseSharedMutex.unlockRead", prim_rwlock_unlock().imp),
        ("lean_io_basesharedmutex_write", "Std.BaseSharedMutex.write", prim_rwlock_write().imp),
        ("lean_io_basesharedmutex_try_write", "Std.BaseSharedMutex.tryWrite", prim_rwlock_try_write().imp),
        ("lean_io_basesharedmutex_unlock_write", "Std.BaseSharedMutex.unlockWrite", prim_rwlock_unlock().imp),
        ("lean_io_condvar_new", "Std.Condvar.new", prim_condvar_new().imp),
        ("lean_io_condvar_wait", "Std.Condvar.wait", prim_condvar_wait().imp),
        ("lean_io_condvar_notify_one", "Std.Condvar.notifyOne", prim_condvar_notify_one().imp),
        ("lean_io_condvar_notify_all", "Std.Condvar.notifyAll", prim_condvar_notify_all().imp),
    ];
    for &(sym, lean, imp) in overrides {
        if let Some(&id) = by_lean.get(lean) {
            prims[id as usize] = imp;
        }
        if let Some(&id) = by_sym.get(sym) {
            prims[id as usize] = imp;
        }
    }
}

// ============================================================================
// `lean.h` task C ABI exports
// ============================================================================

macro_rules! def_safe_task_c_exports {
    ($( $name:ident ( $($arg:ident : $ty:ty),* ) -> $ret:ty => $body:expr );* $(;)?) => {
        $(
            #[unsafe(no_mangle)]
            pub extern "C" fn $name($($arg : $ty),*) -> $ret {
                $body
            }
        )*
    };
}

macro_rules! task_arg_ty {
    (b) => { O };
    (own) => { O };
    ($ty:ty) => { $ty };
}

macro_rules! task_arg_conv {
    (b, $arg:ident) => { unsafe { Ref::from_word($arg as u64) } };
    (own, $arg:ident) => { unsafe { Obj::from_word($arg as u64) } };
    ($ty:ty, $arg:ident) => { $arg };
}

macro_rules! def_task_c_abi {
    ($( $name:ident ( $($arg:ident : $kind:tt),* ) -> $ret:ty => $body:expr );* $(;)?) => {
        $(
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $name($($arg : task_arg_ty!($kind)),*) -> $ret {
                $( let $arg = task_arg_conv!($kind, $arg); )*
                $body
            }
        )*
    };
}

def_safe_task_c_exports! {
    lean_init_task_manager() -> () => init_task_manager();
    lean_init_task_manager_using(num_workers: u32) -> () => init_task_manager_using(num_workers);
    lean_finalize_task_manager() -> () => {
        finalize_task_manager();
        crate::with_rt(|rt| lean_rt::tasks::finish(rt));
    };
    lean_io_check_canceled_core() -> bool => task_check_canceled();
    lean_io_promise_new() -> O => promise_new_obj().into_raw();
}

def_task_c_abi! {
    lean_task_spawn_core(c: own, prio: u32, keep_alive: bool) -> O => {
        task_spawn(c, prio as usize, false, keep_alive).into_raw()
    };
    lean_task_pure(a: own) -> O => task_pure(a).into_raw();
    lean_task_bind_core(x: own, f: own, prio: u32, sync: bool, keep_alive: bool) -> O => {
        task_map_or_bind(x, f, prio as usize, sync, false, true, keep_alive).into_raw()
    };
    lean_task_map_core(f: own, t: own, prio: u32, sync: bool, keep_alive: bool) -> O => {
        task_map_or_bind(t, f, prio as usize, sync, false, false, keep_alive).into_raw()
    };
    lean_task_get(t: b) -> O => wait_task_borrowed(t);
    lean_io_cancel_core(t: b) -> () => task_cancel(t);
    lean_io_get_task_state_core(t: b) -> u8 => task_state(t);
    lean_io_wait_any_core(task_list: b) -> O => ptr_of(wait_any_task(task_list));
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicUsize;

    unsafe extern "C" fn ret_const_fn(val: O, _unit: O) -> O {
        val
    }

    unsafe extern "C" fn add_one_fn(x: O) -> O {
        let n = unsafe { Ref::from_word(x as u64) }.unbox();
        Obj::scalar(n + 1).into_raw()
    }

    unsafe extern "C" fn bind_pure_add_fn(x: O) -> O {
        let n = unsafe { Ref::from_word(x as u64) }.unbox();
        task_pure(Obj::scalar(n + 1)).into_raw()
    }

    unsafe extern "C" fn spin_until_canceled_fn(counter_box: O, _unit: O) -> O {
        let ptr = unsafe { Ref::from_word(counter_box as u64) }.unbox() as *const AtomicUsize;
        unsafe { (*ptr).fetch_add(1, Ordering::Relaxed) };
        while !task_check_canceled() {
            thread::yield_now();
        }
        Obj::scalar(99).into_raw()
    }

    unsafe extern "C" fn contender_lock_fn(mu_obj: O, _unit: O) -> O {
        let mu = unsafe { Ref::from_word(mu_obj as u64) };
        unsafe {
            libc::pthread_mutex_lock(mutex_ptr(mu));
            libc::pthread_mutex_unlock(mutex_ptr(mu));
        }
        drop(unsafe { Obj::from_word(mu_obj as u64) });
        Obj::scalar(1).into_raw()
    }

    unsafe extern "C" fn sleep_ret_41_fn(_unit: O) -> O {
        thread::sleep(std::time::Duration::from_millis(15));
        Obj::scalar(41).into_raw()
    }

    unsafe extern "C" fn holder_mutex_wait_fn(mu_obj: O, _unit: O) -> O {
        let mu = unsafe { Obj::from_word(mu_obj as u64) };
        unsafe { libc::pthread_mutex_lock(mutex_ptr(mu.borrow())) };
        let c1 = Obj::closure_from_ptr(contender_lock_fn as *const () as usize, 2, 1, |_| mu.clone());
        let contender = task_spawn(c1, 0, false, true);
        let c2 = Obj::closure_from_ptr(sleep_ret_41_fn as *const () as usize, 1, 0, |_| unreachable!());
        let helper = task_spawn(c2, DEDICATED_PRIO, false, true);
        let res = wait_task_owned(helper.borrow());
        unsafe { libc::pthread_mutex_unlock(mutex_ptr(mu.borrow())) };
        let _ = wait_task_owned(contender.borrow());
        res.into_raw()
    }

    #[test]
    fn blocking_wait_while_holding_mutex_does_not_self_deadlock() {
        init_task_manager();
        let mu = new_pthread_mutex(false);
        let c = Obj::closure_from_ptr(holder_mutex_wait_fn as *const () as usize, 2, 1, |_| mu.clone());
        let holder = task_spawn(c, 0, false, true);
        assert_eq!(wait_task_owned(holder.borrow()).borrow().unbox(), 41);
    }

    unsafe extern "C" fn check_canceled_after_map_fn(_x: O) -> O {
        Obj::scalar(task_check_canceled() as usize).into_raw()
    }

    unsafe extern "C" fn allocate_and_report_heartbeats_fn(_unit: O) -> O {
        // Call the real `IO.getNumHeartbeats` primitive (`lean_io_get_num_heartbeats`) before and
        // after allocating 200 constructors so each task on a worker observes 0 at start and exact
        // stock allocation count (200) inside the task.
        let before = unsafe { Obj::from_word(crate::invoke_prim_by_sym("lean_io_get_num_heartbeats", &[0])) }
            .borrow()
            .unbox();
        let mut acc = Obj::scalar(0);
        for i in 0..200usize {
            acc = Obj::ctor(1, [Obj::scalar(i), acc], 0);
        }
        let after = unsafe { Obj::from_word(crate::invoke_prim_by_sym("lean_io_get_num_heartbeats", &[0])) }
            .borrow()
            .unbox();
        drop(acc);
        assert_eq!(before, 0, "worker must reset heartbeats to 0 before each task");
        assert_eq!(after, 200, "200 constructor allocations must charge 200 heartbeats");
        Obj::scalar(after).into_raw()
    }

    #[test]
    fn canceled_task_propagates_cancel_to_dependents() {
        init_task_manager();
        let started = Box::new(AtomicUsize::new(0));
        let ptr_val = (&*started as *const AtomicUsize) as usize;
        let c = Obj::closure_from_ptr(spin_until_canceled_fn as *const () as usize, 2, 1, |_| Obj::scalar(ptr_val));
        let src = task_spawn(c, 0, false, true);
        let cont = Obj::closure_from_ptr(check_canceled_after_map_fn as *const () as usize, 1, 0, |_| unreachable!());
        let dep = task_map_or_bind(src.clone(), cont, 0, false, false, false, true);
        task_cancel(src.borrow());
        // Dependent must observe `task_check_canceled() == true` propagated on `src` finish.
        assert_eq!(wait_task_owned(dep.borrow()).borrow().unbox(), 1);
    }

    #[test]
    fn worker_resets_heartbeats_between_tasks() {
        init_task_manager();
        for _ in 0..16 {
            let c = Obj::closure_from_ptr(allocate_and_report_heartbeats_fn as *const () as usize, 1, 0, |_| unreachable!());
            let t = task_spawn(c, 0, false, true);
            assert_eq!(wait_task_owned(t.borrow()).borrow().unbox(), 200);
        }
    }

    #[test]
    fn stress_drop_cancel_forward_and_wait_any() {
        // Stress concurrent drops while finishing, cancellations while running, long forward chains,
        // and `wait_any_task` under the global task manager (exercised under TSan at 1, 2, 16 threads).
        init_task_manager();
        for round in 0..40usize {
            // 1. Drop while finishing: spawn tasks and drop half before awaiting.
            let mut live = Vec::new();
            for i in 0..16usize {
                let v = Obj::scalar(round * 100 + i);
                let c = Obj::closure_from_ptr(ret_const_fn as *const () as usize, 2, 1, |_| v.clone());
                let t = task_spawn(c, i % 4, false, false);
                if i % 2 == 0 {
                    live.push((i, t));
                } else {
                    drop(t);
                }
            }
            for (i, t) in live {
                let out = wait_task_owned(t.borrow());
                assert_eq!(out.borrow().unbox(), round * 100 + i);
            }

            // 2. Cancel while running.
            let started = Box::new(AtomicUsize::new(0));
            let ptr_val = (&*started as *const AtomicUsize) as usize;
            let c = Obj::closure_from_ptr(spin_until_canceled_fn as *const () as usize, 2, 1, |_| Obj::scalar(ptr_val));
            let t = task_spawn(c, 0, false, false);
            task_cancel(t.borrow());
            let out = wait_task_owned(t.borrow());
            assert_eq!(out.borrow().unbox(), 99);

            // 3. Long bind/forward chain (depth 64).
            let mut cur = task_pure(Obj::scalar(0));
            for _ in 0..64 {
                let f = Obj::closure_from_ptr(bind_pure_add_fn as *const () as usize, 1, 0, |_| unreachable!());
                cur = task_map_or_bind(cur, f, 0, false, false, true, false);
            }
            assert_eq!(wait_task_owned(cur.borrow()).borrow().unbox(), 64);

            // 4. `wait_any_task` over a list of tasks.
            let mut list = Obj::scalar(0);
            for i in 0..8usize {
                let v = Obj::scalar(i + 10);
                let c = Obj::closure_from_ptr(ret_const_fn as *const () as usize, 2, 1, |_| v.clone());
                let t = task_spawn(c, i % 4, false, false);
                list = Obj::ctor(1, [t, list], 0);
            }
            let winner = wait_any_task(list.borrow());
            let val = wait_task_owned(winner);
            assert!((10..18).contains(&val.borrow().unbox()));
        }
    }
}
