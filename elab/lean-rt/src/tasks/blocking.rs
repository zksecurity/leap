//! Completion of work on another thread is delivered by the owner's event loop.
use super::{block, complete, pending_task, running, spawn};
use crate::interp::{Host, R, Rt, trap};
use crate::prims::uv::{UvHandle, ffi};
use crate::obj::Obj;
use std::cell::Cell;
use std::ffi::c_void;
use std::rc::Rc;
use std::sync::{Arc, Mutex};

enum Outcome<T> {
    Finished(std::thread::Result<T>),
    Abandoned,
}

/// Publish the worker's result to the runtime that submitted it.
pub struct WorkSender<T> {
    outcome: Arc<Mutex<Option<Outcome<T>>>>,
    handle: Option<usize>,
}

impl<T> WorkSender<T> {
    /// Complete the work once and notify the receiver's event loop.
    pub fn finish(mut self, value: T) {
        self.send(Outcome::Finished(Ok(value)));
    }

    fn send(&mut self, outcome: Outcome<T>) {
        let address = self.handle.take().expect("a work result is sent once");
        *self.outcome.lock().unwrap() = Some(outcome);
        // The receiver's loop keeps this handle until its notification is delivered.
        ffi::async_send(address);
    }
}

impl<T> Drop for WorkSender<T> {
    fn drop(&mut self) {
        if self.handle.is_some() {
            self.send(Outcome::Abandoned);
        }
    }
}

/// Work submitted to another thread. The runtime blocks only when it needs the result.
pub struct WorkReceiver<T> {
    outcome: Arc<Mutex<Option<Outcome<T>>>>,
    delivered: Rc<Cell<bool>>,
}

impl<T> WorkReceiver<T> {
    pub fn wait<H: Host>(self, rt: &mut Rt<H>) -> R<T> {
        if !self.delivered.get() {
            let fiber = running(rt);
            let active = &mut rt.tasks.sched.fibers[fiber].as_mut().unwrap().io_request;
            if active.is_some() {
                return trap("a synchronous callback started a second blocking I/O request");
            }
            *active = Some(Rc::clone(&self.delivered));
            let waited = block(rt);
            rt.tasks.sched.fibers[fiber].as_mut().unwrap().io_request = None;
            waited?;
        }
        let outcome = self.outcome.lock().unwrap().take().expect("the event loop delivered the work result");
        match outcome {
            Outcome::Finished(Ok(value)) => Ok(value),
            Outcome::Finished(Err(panic)) => std::panic::resume_unwind(panic),
            Outcome::Abandoned => trap("background worker dropped its result"),
        }
    }
}

extern "C" fn on_ended(handle: *mut c_void) {
    let handle = UvHandle::of_callback(handle);
    // SAFETY: `background_work` gave the handle its reference to the flag, taken back once.
    let delivered = unsafe { Rc::from_raw(handle.data().cast::<Cell<bool>>()) };
    delivered.set(true);
    handle.close();
}

/// Create a result channel whose sender can be moved to a worker. The event loop owns the notification until
/// the worker publishes or drops the sender.
pub fn background_work<T: Send + 'static>() -> R<(WorkSender<T>, WorkReceiver<T>)> {
    let handle = match UvHandle::async_handle(on_ended) {
        Ok(h) => h,
        Err(status) => return trap(format!("initializing blocking I/O notification: {status}")),
    };
    let outcome = Arc::new(Mutex::new(None));
    let delivered = Rc::new(Cell::new(false));
    let sent = Rc::into_raw(Rc::clone(&delivered));
    handle.set_data(sent.cast_mut().cast());
    Ok((
        WorkSender { outcome: Arc::clone(&outcome), handle: Some(handle.addr()) },
        WorkReceiver { outcome, delivered },
    ))
}

pub(crate) struct Completion<H: Host> {
    delivered: Rc<Cell<bool>>,
    publish: Box<dyn FnOnce(&mut Rt<H>)>,
}

/// A Lean task supplied by another thread. Publishing its result runs in the creator's host context.
pub fn background_task<H: Host, T: Send + 'static>(
    rt: &mut Rt<H>, value: impl FnOnce(&mut Rt<H>, T) -> R<Obj> + 'static,
) -> R<(WorkSender<T>, Obj)> {
    let (send, receive) = background_work::<T>()?;
    let task = pending_task(rt, Obj::scalar(0));
    let host = H::task_context(rt);
    let holding = task.borrow().to_owned();
    rt.background_tasks.push(Completion {
        delivered: Rc::clone(&receive.delivered),
        publish: Box::new(move |rt| {
            let task = holding.borrow().raw();
            spawn(rt, holding, host, move |rt| {
                let result = receive.wait(rt)?;
                let value = value(rt, result)?;
                complete(rt, task, value.into_raw())
            });
        }),
    });
    Ok((send, task))
}

pub(super) fn run_completed<H: Host>(rt: &mut Rt<H>) -> bool {
    let mut ran = false;
    while let Some(i) = rt.background_tasks.iter().position(|work| work.delivered.get()) {
        let work = rt.background_tasks.remove(i);
        (work.publish)(rt);
        ran = true;
    }
    ran
}

/// Run a blocking call while the event loop and other tasks can make progress.
pub fn blocking<H: Host, T: Send + 'static>(rt: &mut Rt<H>, f: impl FnOnce() -> T + Send + 'static) -> R<T> {
    let fiber = running(rt);
    if rt.tasks.sched.fibers[fiber].as_ref().unwrap().io_request.is_some() {
        return trap("a synchronous callback started a second blocking I/O request");
    }
    let (mut sender, receiver) = background_work::<T>()?;
    if let Err(error) = std::thread::Builder::new().spawn(move || {
        sender.send(Outcome::Finished(std::panic::catch_unwind(std::panic::AssertUnwindSafe(f))));
    }) {
        return trap(format!("starting blocking I/O worker: {error}"));
    }
    receiver.wait(rt)
}
