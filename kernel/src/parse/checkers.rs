//! The checking threads. Each is a long-lived thread with a stack of
//! [`super::STACK_BYTES`] that runs one batch worker at a time and then waits
//! for the next, so a thread and its allocator heap serve batch after batch.

use std::sync::mpsc::{channel, Receiver, RecvError, Sender};
use std::sync::{Mutex, PoisonError};

/// The value of work handed to a checking thread, received once the work is
/// done.
pub(crate) struct Handle<T>(Mutex<Receiver<T>>);

impl<T> Handle<T> {
    /// Wait for the value; an error when the work panicked.
    pub(super) fn wait(self) -> Result<T, RecvError> {
        self.0.into_inner().unwrap_or_else(PoisonError::into_inner).recv()
    }
    /// The value if it was sent, without waiting.
    #[cfg(test)]
    fn try_value(&self) -> Result<T, std::sync::mpsc::TryRecvError> {
        self.0.lock().unwrap().try_recv()
    }
}

/// Work for a checking thread, run on the thread it was sent to; it yields whether the thread may run later work.
struct Task(Box<dyn Deliver>);

/// Work and the channel its value goes to. The work is declared first, so a delivery dropped without being run drops
/// the work's captures before its sender, and so before the receiver can see a disconnect.
struct Delivery<W, T> {
    work: W,
    sender: Sender<T>,
}

trait Deliver: Send {
    /// Run the work on `thread` of `pool`, then send its value.
    fn deliver(self: Box<Self>, pool: &'static Pool, thread: &Thread) -> bool;
}

impl<W: FnOnce() -> (T, bool) + Send, T: Send> Deliver for Delivery<W, T> {
    fn deliver(self: Box<Self>, pool: &'static Pool, thread: &Thread) -> bool {
        let Delivery { work, sender } = *self;
        // The work's captures are gone when it returns, or when its unwind has left it, while `sender` still holds
        // the channel open: whoever receives the value or the disconnect finds them disposed of.
        let (value, reusable) = work();
        // Idle before the value is sent, so that whoever receives it finds
        // this thread available for its next batch.
        if reusable {
            pool.idle(thread);
        }
        let _ = sender.send(value);
        reusable
    }
}

/// A checking thread, addressed by the channel of its tasks.
#[derive(Clone)]
struct Thread(Sender<Task>);

/// Checking threads that serve one work after another.
pub struct Pool {
    /// The idle threads, the most recently idle last.
    idle: Mutex<Vec<Thread>>,
    /// What each thread the pool starts runs first.
    start: Option<Box<dyn Fn() + Send + Sync>>,
}

/// The checking threads of the process.
static CHECKERS: Pool = Pool::new();

thread_local! {
    /// The pool this thread's checks run on, when not the process's ([`bind`]).
    static BOUND: std::cell::Cell<Option<&'static Pool>> = const { std::cell::Cell::new(None) };
}

/// A pool of checking threads of its own, which lives as long as the process: each of its threads runs `start` before
/// any work. The checks of a thread bound to it ([`bind`]) run on it, and no others do.
pub fn pool(start: impl Fn() + Send + Sync + 'static) -> &'static Pool {
    Box::leak(Box::new(Pool { idle: Mutex::new(Vec::new()), start: Some(Box::new(start)) }))
}

/// Run the calling thread's checks on `pool` from now on.
pub fn bind(pool: &'static Pool) {
    BOUND.set(Some(pool));
}

/// Run `work` on a checking thread of the calling thread's pool (`Pool::run`): the one it is bound to, or the
/// process's.
pub(super) fn run<T: Send + 'static>(
    work: impl FnOnce() -> (T, bool) + Send + 'static,
) -> std::io::Result<Handle<T>> {
    BOUND.get().unwrap_or(&CHECKERS).run(work)
}

impl Pool {
    const fn new() -> Self {
        Self { idle: Mutex::new(Vec::new()), start: None }
    }

    fn idle(&self, thread: &Thread) {
        self.idle.lock().unwrap_or_else(PoisonError::into_inner).push(thread.clone());
    }

    /// Run `work` on the most recently idle thread of the pool, or on a new one
    /// when none is idle. `work` yields its value and whether its thread may run
    /// later work; a thread that may not ends after it. The handle yields the
    /// value, or an error when `work` panicked, which also ends the thread.
    ///
    /// `work`'s captures are disposed of before its handle can observe anything: on return and on unwind before the
    /// value is sent or the sender drops, and when the work is never run, before the sender drops. An error to
    /// start a thread is returned only after the work, never run, has been dropped. A capture `work` returns in its
    /// value lives on in it: the kernel's workers return none of their forks (`worker_run`, `recheck_run`).
    fn run<T: Send + 'static>(
        &'static self,
        work: impl FnOnce() -> (T, bool) + Send + 'static,
    ) -> std::io::Result<Handle<T>> {
        let (sender, receiver) = channel();
        let mut task = Task(Box::new(Delivery { work, sender }));
        // Under a test's spawn plan the pool is empty: every work starts a thread.
        #[cfg(test)]
        let idle = !tests::planned();
        #[cfg(not(test))]
        let idle = true;
        while idle {
            let idle = self.idle.lock().unwrap_or_else(PoisonError::into_inner).pop();
            let Some(thread) = idle else { break };
            // An idle thread waits for tasks until the process ends. A send fails
            // only to a thread that has ended, and hands the task back, to be tried on the next.
            match thread.0.send(task) {
                Ok(()) => return Ok(Handle(Mutex::new(receiver))),
                Err(returned) => task = returned.0,
            }
        }
        let (tasks, queue) = channel::<Task>();
        let thread = Thread(tasks);
        // The queue is alive, so the send succeeds.
        let _ = thread.0.send(task);
        // A thread that does not start drops its closure, with the queue and the task in it, before the error returns.
        spawn(self, move |pool| {
            while let Ok(Task(task)) = queue.recv() {
                if !task.deliver(pool, &thread) {
                    break;
                }
            }
        })?;
        Ok(Handle(Mutex::new(receiver)))
    }
}

/// Start a checking thread running `body` for `pool`.
fn spawn(pool: &'static Pool, body: impl FnOnce(&'static Pool) + Send + 'static) -> std::io::Result<()> {
    #[cfg(test)]
    if !tests::spawn_allowed() {
        drop(body);
        return Err(std::io::Error::other("checking thread start refused by the test"));
    }
    std::thread::Builder::new().name("check".into()).stack_size(super::STACK_BYTES).spawn(move || {
        if let Some(start) = &pool.start {
            start();
        }
        body(pool)
    }).map(drop)
}

#[cfg(test)]
pub(super) mod tests {
    use std::cell::Cell;
    use std::sync::mpsc::{channel, Receiver, Sender, TryRecvError};

    thread_local! {
        /// The thread starts this thread's runs may still make, under a test's plan.
        static PLAN: Cell<Option<usize>> = const { Cell::new(None) };
    }

    /// Under a plan, this thread's runs start a thread each, `starts` of them, then fail to start one.
    pub(in crate::parse) fn plan_starts(starts: usize) {
        PLAN.set(Some(starts));
    }

    /// End this thread's plan.
    pub(in crate::parse) fn end_plan() {
        PLAN.set(None);
    }

    pub(super) fn planned() -> bool {
        PLAN.get().is_some()
    }

    /// Whether a thread may start now; under a plan, one start of it.
    pub(super) fn spawn_allowed() -> bool {
        match PLAN.get() {
            None => true,
            Some(0) => false,
            Some(n) => {
                PLAN.set(Some(n - 1));
                true
            }
        }
    }

    /// A capture whose drop signals that it began, then waits until the test lets it finish.
    struct Sentinel {
        entered: Sender<()>,
        gate: Receiver<()>,
    }
    impl Drop for Sentinel {
        fn drop(&mut self) {
            let _ = self.entered.send(());
            let _ = self.gate.recv();
        }
    }
    /// A sentinel, the receiver of its signal and the sender of its gate.
    fn sentinel() -> (Sentinel, Receiver<()>, Sender<()>) {
        let (entered, signal) = channel();
        let (open, gate) = channel();
        (Sentinel { entered, gate }, signal, open)
    }

    #[test]
    fn work_runs_on_a_checking_thread_and_panics_disconnect() {
        let name = super::run(|| (std::thread::current().name().map(str::to_owned), true)).unwrap();
        assert_eq!(name.wait().unwrap().as_deref(), Some("check"));
        let panicked = super::run(|| -> (u32, bool) { panic!("checking thread test") }).unwrap();
        assert!(panicked.wait().is_err());
        let value = super::run(|| (7, true)).unwrap();
        assert_eq!(value.wait().unwrap(), 7);
    }

    /// A thread is idle once its work's value is received, so the next work of
    /// its pool runs on it; a thread whose work may not be followed ends.
    #[test]
    fn an_idle_thread_runs_the_next_work() {
        static POOL: super::Pool = super::Pool::new();
        let id = || std::thread::current().id();
        let first = POOL.run(move || (id(), true)).unwrap().wait().unwrap();
        assert_eq!(POOL.run(move || (id(), false)).unwrap().wait().unwrap(), first);
        assert_ne!(POOL.run(move || (id(), true)).unwrap().wait().unwrap(), first);
    }

    /// A work's captures are disposed of before its handle sees its value: while their drop is held, nothing has
    /// arrived.
    #[test]
    fn a_works_captures_are_gone_before_its_value_is_sent() {
        static POOL: super::Pool = super::Pool::new();
        let (capture, entered, open) = sentinel();
        let handle = POOL.run(move || {
            drop(capture);
            (5, true)
        }).unwrap();
        entered.recv().unwrap();
        assert!(matches!(handle.try_value(), Err(TryRecvError::Empty)));
        open.send(()).unwrap();
        assert_eq!(handle.wait().unwrap(), 5);
    }

    /// A work that catches a panic of its own returns normally, its captures gone before its value.
    #[test]
    fn a_caught_panic_disposes_of_the_captures_before_the_value() {
        static POOL: super::Pool = super::Pool::new();
        let (capture, entered, open) = sentinel();
        let handle = POOL.run(move || {
            let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
                let _held = capture;
                panic!("caught in the work");
            }));
            (caught.is_err(), true)
        }).unwrap();
        entered.recv().unwrap();
        assert!(matches!(handle.try_value(), Err(TryRecvError::Empty)));
        open.send(()).unwrap();
        assert!(handle.wait().unwrap());
    }

    /// A work whose panic escapes disposes of its captures during the unwind, before its sender disconnects.
    #[test]
    fn an_escaping_panic_disposes_of_the_captures_before_the_disconnect() {
        static POOL: super::Pool = super::Pool::new();
        let (capture, entered, open) = sentinel();
        let handle = POOL.run(move || -> (u32, bool) {
            let _held = capture;
            panic!("escaping the work");
        }).unwrap();
        entered.recv().unwrap();
        assert!(matches!(handle.try_value(), Err(TryRecvError::Empty)));
        open.send(()).unwrap();
        assert!(handle.wait().is_err());
    }

    /// A delivery dropped without being run drops its work before its sender.
    #[test]
    fn an_unrun_delivery_drops_its_work_before_its_sender() {
        let (capture, entered, open) = sentinel();
        let (sender, receiver) = channel::<u32>();
        let task = super::Task(Box::new(super::Delivery { work: move || { drop(capture); (1u32, true) }, sender }));
        let dropping = std::thread::spawn(move || drop(task));
        entered.recv().unwrap();
        assert!(matches!(receiver.try_recv(), Err(TryRecvError::Empty)));
        open.send(()).unwrap();
        dropping.join().unwrap();
        assert!(matches!(receiver.try_recv(), Err(TryRecvError::Disconnected)));
    }

    /// A thread that cannot start returns its error only once the work, never run, is dropped.
    #[test]
    fn a_failed_start_returns_after_the_work_is_dropped() {
        static POOL: super::Pool = super::Pool::new();
        let (capture, entered, open) = sentinel();
        let (returned, outcome) = channel();
        let running = std::thread::spawn(move || {
            plan_starts(0);
            let r = POOL.run(move || {
                drop(capture);
                (1u32, true)
            });
            end_plan();
            returned.send(r.is_err()).unwrap();
        });
        entered.recv().unwrap();
        assert!(matches!(outcome.try_recv(), Err(TryRecvError::Empty)));
        open.send(()).unwrap();
        assert!(outcome.recv().unwrap());
        running.join().unwrap();
    }

    #[test]
    fn a_bound_thread_s_work_runs_on_its_pool_s_threads_only() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static STARTED: AtomicUsize = AtomicUsize::new(0);
        thread_local! { static OWN: std::cell::Cell<bool> = const { std::cell::Cell::new(false) }; }
        let pool = super::pool(|| {
            STARTED.fetch_add(1, Ordering::Relaxed);
            OWN.set(true);
        });
        let bound = std::thread::spawn(move || {
            super::bind(pool);
            (0..3).map(|_| super::run(|| (OWN.get(), true)).unwrap().wait().unwrap()).collect::<Vec<_>>()
        });
        assert_eq!(bound.join().unwrap(), [true; 3]);
        // The pool's thread served all three, one after another.
        assert_eq!(STARTED.load(Ordering::Relaxed), 1);
        assert!(!super::run(|| (OWN.get(), true)).unwrap().wait().unwrap());
    }
}
