//! Lean's `runtime/uv`: the timers, signals, name resolution, TCP and UDP sockets and system queries of
//! `Std.Internal.UV` and `Std.Net`, over libuv 1.48 as stock links it.
//!
//! Each runtime thread has an event loop of its own, and one task runs at a time on a thread, so the loop needs no lock
//! and no thread of its own: it runs while a task waits on a promise ([`run_once`]), and its callbacks resolve the
//! promises of the operations they complete. A handle's Lean
//! object is an external object owning the handle's state; the loop keeps it alive (a reference) while the handle is
//! active, as stock's does.
#![deny(unsafe_code)]
pub mod addr;
pub mod dns;
mod handles;
use leap_sys::uv as ffi;
pub mod signal;
pub mod system;
pub mod tcp;
pub mod timer;
pub mod udp;

use crate::interp::{Host, R, Rt};
use crate::obj::*;
use crate::tasks::Promise;
pub(crate) use handles::{Handle, UvState, handle_ref, in_callback, inside_run, new_handle};
pub(crate) use leap_sys::uv::UvHandle;
pub use leap_sys::uv::{used, uv_loop};

/// Dispatch pending completions, or run the event loop once if it can make progress.
pub fn run_once<H: Host>(rt: &mut Rt<H>) -> R<bool> {
    if inside_run() {
        // libuv's loop does not run inside its own callbacks.
        return crate::interp::trap("a task blocked inside an event callback");
    }
    if crate::tasks::run_event_completions(rt)? {
        return Ok(true);
    }
    if !ffi::loop_alive() {
        return Ok(false);
    }
    handles::run(rt, ffi::UV_RUN_ONCE)?;
    crate::tasks::run_event_completions(rt)?;
    Ok(true)
}

/// Dispatch ready I/O callbacks without sleeping while another runtime may complete a task.
pub(crate) fn poll_nowait<H: Host>(rt: &mut Rt<H>) -> R<()> {
    if inside_run() {
        return crate::interp::trap("a task blocked inside an event callback");
    }
    crate::tasks::run_event_completions(rt)?;
    if ffi::loop_alive() {
        handles::run(rt, ffi::UV_RUN_NOWAIT)?;
        crate::tasks::run_event_completions(rt)?;
    }
    Ok(())
}

/// `EST.Out.ok v`.
pub(crate) fn ok_value<T>(v: Obj<T>) -> R<Obj> {
    Ok(Obj::<crate::view::IoResult<T>>::ok(v).erase())
}
/// `Except.ok v`.
pub(crate) fn except_ok(v: Obj) -> Obj {
    Obj::ctor(1, [v], 0)
}
/// `Except.error e`.
pub(crate) fn except_error(e: Obj) -> Obj {
    Obj::ctor(0, [e], 0)
}
/// `IO.Error` of libuv error `code`.
pub(crate) fn uv_error(code: i32) -> Obj {
    super::io::uv_error(code, -code, None)
}
/// `EST.Out.error` of libuv error `code`.
pub(crate) fn uv_fail(code: i32) -> R<crate::obj::Obj> {
    super::io::fail(uv_error(code))
}
/// `0` as success (`Unit`), otherwise the error of libuv error `code`.
pub(crate) fn uv_status(code: i32) -> R<crate::obj::Obj> {
    if code == 0 { super::io::unit() } else { uv_fail(code) }
}
/// `lean_promise_resolve_with_code`: resolve `promise` with `Except.ok ()` for status `0`, else with the error.
pub(crate) fn resolve_with_code<H: Host>(rt: &mut Rt<H>, promise: Ref<'_, Promise>, status: i32) -> R<()> {
    let v = if status == 0 { except_ok(Obj::scalar(0)) } else { except_error(uv_error(status)) };
    crate::tasks::resolve(rt, promise, v)
}

crate::prim! {
    /// `Std.Internal.UV.Loop.configure (options)`: { accumulateIdleTime, blockSigProfSignal : Bool }.
    pub(crate) fn loop_configure(rt, options: crate::obj::Obj, _w: crate::typed::Erased) -> crate::obj::Obj {
        let o = options.borrow();
        let r = ffi::loop_configure(o.scalar_field::<u8>(0, 0) != 0, o.scalar_field::<u8>(0, 1) != 0);
        if r != 0 { return uv_fail(r); }
        Ok(crate::obj::Obj::scalar(0))
    }
}
crate::prim! {
    /// `Std.Internal.UV.Loop.alive`.
    pub(crate) fn loop_alive(rt, _w: crate::typed::Erased) -> bool {
        Ok(ffi::loop_alive())
    }
}
