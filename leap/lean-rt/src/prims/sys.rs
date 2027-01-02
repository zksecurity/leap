//! References, thunks, tasks, `IO` and the rest of the runtime the meta code reaches.
//!
//! `IO` actions take the world token (an erased argument) and return `EST.Out.ok a` (tag 0) or
//! `EST.Out.error e` (tag 1);
//! `BaseIO` actions, which cannot fail, return their value directly.
#![forbid(unsafe_code)]
use crate::interp::{Host, R, Rt};
use crate::obj::*;
use crate::containers::{ByteArray, External, ExternalKind};
use crate::typed::Erased;
use crate::view::{Nat, Opt, Str};

#[path = "sharecommon.rs"]
mod sharecommon;

/// `EST.Out.ok v`, the result of an `IO`, `EIO` or `CoreM` primitive. A `BaseIO` primitive returns `v` itself (`Unit`
/// as `Obj::scalar(0)`): Lean would take the wrapper for its value.
pub fn io_ok(v: Obj) -> Obj {
    Obj::ctor(0, [v], 0)
}
pub fn io_error_msg(msg: &str) -> Obj {
    // `IO.Error.userError (msg : String)` is constructor 18 of `IO.Error`.
    Obj::ctor(1, [Obj::ctor(18, [Obj::string(msg)], 0)], 0)
}

/// Allocate a cell owned by this native invocation. Images and escaped cells have no owner.
pub(crate) fn cell<H: Host>(rt: &mut Rt<H>, tag: u8, value: Obj, function: Obj) -> Obj {
    Obj::new_cell_in(tag, value, function, *H::cell_context(rt))
}

/// A forced `Thunk` holding `value`, in no native context.
pub fn pure_thunk(value: Obj) -> Obj {
    Obj::new_cell_in(THUNK, value, Obj::scalar(0), 0)
}

/// Consume a value for storage in a cell that can outlive this native invocation.
pub(crate) fn stored<H: Host>(rt: &mut Rt<H>, target: Ref<'_>, value: Obj) -> R<Obj> {
    if target.object_kind() == ObjKind::Task { return retain_stored(rt, target.addr(), value, bx(0) as usize); }
    // A cell reachable from a cached global constant outlives every native invocation.
    if !target.is_persistent() && target.cell_context() == *H::cell_context(rt) { return Ok(value); }
    let previous = target.cell_value_addr();
    // An emptied cell (`ST.Ref.take`) replaces what was taken from it.
    let previous = if previous == 0 { rt.taken.remove(&target.addr()).unwrap_or(bx(0) as usize) } else { previous };
    let result = retain_stored(rt, target.addr(), value, previous);
    target.set_cell_context(ESCAPED_CONTEXT);
    result
}

/// Convert an owned value for storage outside its current native context.
fn retain_stored<H: Host>(rt: &mut Rt<H>, target: usize, value: Obj, previous: usize) -> R<Obj> {
    H::retain_cell_value(rt, target, value.borrow(), previous)
}

// `ST.Ref`: `(σ α : erased) (r : @& Ref) ... (world)`.
crate::prim! {
    pub(crate) fn ref_mk(rt, _s: Erased, _t: Erased, v: Obj, _w: Erased) -> Obj {
        st_mk_ref(rt, v)
    }
}
crate::prim! {
    pub(crate) fn ref_get(rt, _s: Erased, _t: Erased, r: Ref, _w: Erased) -> Obj {
        st_ref_get(rt, r)
    }
}
crate::prim! {
    pub(crate) fn ref_put(rt, _s: Erased, _t: Erased, r: Ref, v: Obj, _w: Erased) -> Obj {
        st_ref_put(rt, r, v)
    }
}

/// Store an owned value with the same escaped-cell handling as `ST.Prim.Ref.put`.
pub fn ref_set<H: Host>(rt: &mut Rt<H>, reference: Ref<'_>, value: Obj) -> R<()> {
    rt.check_shared_ref_write(reference)?;
    mark_impure();
    if reference.is_shared_cell() {
        let previous = rt.taken.remove(&reference.addr()).unwrap_or(bx(0) as usize);
        let value = retain_stored(rt, reference.addr(), value, previous)?;
        reference.put_shared_ref(value);
        return Ok(());
    }
    let value = stored(rt, reference, value)?;
    reference.set_local_ref(value);
    Ok(())
}
/// Replace a cell's value, transferring its previous reference to the caller.
pub fn swap_ref<H: Host>(rt: &mut Rt<H>, reference: Ref<'_>, value: Obj) -> R<Obj> {
    rt.check_shared_ref_write(reference)?;
    mark_impure();
    if reference.is_shared_cell() {
        let previous = reference.read_ref_cell(false);
        let value = retain_stored(rt, reference.addr(), value, previous.borrow().addr())?;
        return Ok(reference.swap_shared_ref(value));
    }
    let value = stored(rt, reference, value)?;
    Ok(reference.swap_local_ref(value))
}

crate::prim! {
    pub(crate) fn ref_swap(rt, _s: Erased, _t: Erased, r: Ref, v: Obj, _w: Erased) -> Obj {
        swap_ref(rt, r, v)
    }
}
crate::prim! {
    pub(crate) fn ref_take(rt, _s: Erased, _t: Erased, r: Ref, _w: Erased) -> Obj {
        st_ref_take(rt, r)
    }
}
crate::prim! {
    pub(crate) fn ref_ptr_eq(rt, _s: Erased, _t: Erased, r1: Ref, r2: Ref, _w: Erased) -> bool {
        Ok(r1.same(r2))
    }
}

// Thunks: the value, or null while the closure (taking `Unit`) has not run.
crate::prim! {
    pub(crate) fn thunk_mk(rt, _t: Erased, f: Obj) -> Obj {
        let context = *H::cell_context(rt);
        Ok(if rt.import_thunks { Obj::new_imported_thunk(f, context) } else { Obj::new_thunk_in(f, context) })
    }
}
crate::prim! {
    pub(crate) fn thunk_pure(rt, _t: Erased, v: Obj) -> Obj {
        Ok(cell(rt, THUNK, v, Obj::scalar(0)))
    }
}
pub fn thunk_force<H: Host>(rt: &mut Rt<H>, t: Ref<'_>) -> R<Obj> {
    mark_impure();
    if let Some(v) = t.thunk_value_owned() { return Ok(v); }
    if t.is_shared_cell() || t.is_task_shared_cell() || t.is_imported_thunk() {
        return force_shared_thunk(rt, t);
    }
    let f = t.thunk_take_local_closure();
    let v = rt.apply_obj::<Obj>(f, [Obj::scalar(0)])?;
    let v = stored(rt, t, v)?;
    Ok(t.thunk_set_local_value(v))
}

#[cold]
fn force_shared_thunk<H: Host>(rt: &mut Rt<H>, thunk: Ref<'_>) -> R<Obj> {
    loop {
        if let Some(v) = thunk.thunk_value_owned() { return Ok(v); }
        let shared = thunk.is_shared_cell();
        let local = shared && rt.reader_forces_locally(thunk)?;
        let function = if shared {
            let Some(f) = thunk.thunk_take_shared_closure() else {
                std::thread::yield_now();
                continue;
            };
            if local {
                // Release the slot before calling Lean. A nested force or
                // reference operation must never wait for this evaluation.
                thunk.thunk_restore_closure(f.clone());
                let apply = |rt: &mut Rt<H>| rt.apply_obj::<Obj>(f, [Obj::scalar(0)]);
                return if thunk.is_imported_thunk() { rt.with_imported_thunks(apply) } else { apply(rt) };
            }
            f
        } else {
            thunk.thunk_take_local_closure()
        };
        // A shared thunk can be forced by any reader (Lean's lean_thunk_get_core).
        // Keep the closure for a retry if the application traps.
        let result = rt.initialize_shared(|rt| {
            let apply = |rt: &mut Rt<H>| rt.apply_obj::<Obj>(function.clone(), [Obj::scalar(0)]);
            let value = if thunk.is_imported_thunk() { rt.with_imported_thunks(apply) } else { apply(rt) }?;
            if shared { retain_stored(rt, thunk.addr(), value, bx(0) as usize) } else { stored(rt, thunk, value) }
        });
        let now_shared = thunk.is_shared_cell();
        match result {
            Ok(value) => return Ok(if now_shared {
                thunk.thunk_publish_shared_value(value)
            } else {
                thunk.thunk_set_local_value(value)
            }),
            Err(error) => {
                thunk.thunk_restore_closure(function);
                return Err(error);
            }
        }
    }
}
crate::prim! {
    pub(crate) fn thunk_get(rt, _t: Erased, t: Ref) -> Obj {
        thunk_force(rt, t)
    }
}

// Watched cell variants swapped into `Rt` only while recording or replaying kept initializers,
// keeping the hot `ref_*`/`thunk_get` primitives untouched outside `run_inits`.
crate::prim! {
    pub(crate) fn watched_ref_get(rt, _s: Erased, _t: Erased, r: Ref, _w: Erased) -> Obj {
        rt.on_watched_cell(r, false)?;
        if r.is_persistent() || r.is_shared_cell() {
            mark_impure();
        }
        Ok(r.read_ref_cell(false))
    }
}
crate::prim! {
    pub(crate) fn watched_ref_put(rt, _s: Erased, _t: Erased, r: Ref, v: Obj, _w: Erased) -> Obj {
        rt.on_watched_cell(r, false)?;
        ref_set(rt, r, v)?;
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    pub(crate) fn watched_ref_swap(rt, _s: Erased, _t: Erased, r: Ref, v: Obj, _w: Erased) -> Obj {
        rt.on_watched_cell(r, false)?;
        swap_ref(rt, r, v)
    }
}
crate::prim! {
    pub(crate) fn watched_ref_take(rt, _s: Erased, _t: Erased, r: Ref, _w: Erased) -> Obj {
        rt.on_watched_cell(r, false)?;
        rt.check_shared_ref_write(r)?;
        mark_impure();
        let value = r.read_ref_cell(true);
        if r.is_shared_cell() || r.cell_context() != *H::cell_context(rt) {
            rt.taken.insert(r.addr(), value.borrow().addr());
        }
        Ok(value)
    }
}
crate::prim! {
    pub(crate) fn watched_thunk_get(rt, _t: Erased, t: Ref) -> Obj {
        rt.on_watched_cell(t, true)?;
        thunk_force(rt, t)
    }
}

crate::prim! {
    /// `IO.getRandomBytes (n)`: bytes from the system's random source.
    pub(crate) fn random_bytes(rt, n: usize, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        differs_between_processes(rt)?;
        super::io::observe(rt, |o| o.clock = true);
        let mut bytes = vec![0u8; n];
        match system_random(&mut bytes) {
            Ok(()) => Ok(io_ok(Obj::<ByteArray>::of_slice(&bytes).erase())),
            Err(e) => super::io::fail(super::io::io_error(e.raw_os_error().unwrap_or(libc::EIO), None)),
        }
    }
}
/// The running function gives what is another in each process or at each call: random bytes, a time, an id. A constant made from it
/// is not computed ahead for the processes forked later, which would all have the one value.
pub(crate) fn differs_between_processes<H: Host>(rt: &mut Rt<H>) -> R<()> {
    crate::obj::mark_impure();
    rt.on_differs_between_processes()
}
/// Fill `bytes` from the system's random source, `/dev/urandom` as in stock Lean.
fn system_random(bytes: &mut [u8]) -> std::io::Result<()> {
    std::io::Read::read_exact(&mut std::fs::File::open("/dev/urandom")?, bytes)
}
/// A new seed for `IO.rand`'s generator, from the system's random source.
pub fn random_seed() -> std::io::Result<u64> {
    let mut seed = [0u8; 8];
    system_random(&mut seed)?;
    Ok(u64::from_le_bytes(seed))
}
/// `f (u : Unit) : Nat`, a constant.
macro_rules! konst {
    ($(#[$m:meta])* $name:ident, $n:expr) => {
        crate::prim! {
            $(#[$m])*
            pub(crate) fn $name(rt, _u: Obj) -> Obj {
                Ok(Obj::<Nat>::of_u64($n).erase())
            }
        }
    };
}
konst!(
    /// The Lean version's major and minor numbers (`leap/lean-meta/lean-toolchain`).
    version_major, number(env!("LEAN_VERSION_MAJOR"))
);
konst!(version_minor, number(env!("LEAN_VERSION_MINOR")));
crate::prim! {
    /// The active Lean patch version (`leap/lean-meta/lean-patches.tsv`).
    pub(crate) fn version_patch(rt, _u: Obj) -> Obj {
        Ok(Obj::<Nat>::of_u64(crate::patches::active().patch).erase())
    }
}
crate::prim! {
    /// Whether the active Lean toolchain is a release build (`LEAN_VERSION_IS_RELEASE`).
    pub(crate) fn version_is_release(rt, _u: Obj) -> bool {
        Ok(crate::patches::active().is_release)
    }
}
crate::prim! {
    /// Additional version description of the active Lean toolchain (`LEAN_SPECIAL_VERSION_DESC`, e.g. `""` or `"rc2"`).
    pub(crate) fn version_special_desc(rt, _u: Obj) -> Obj {
        Ok(Obj::string(crate::patches::active().special_desc))
    }
}
konst!(
    /// Zero, the default of a Lean built without memory or heartbeat limits.
    zero_nat, 0
);

/// The decimal number `s`, at compile time.
const fn number(s: &str) -> u64 {
    let (b, mut i, mut n) = (s.as_bytes(), 0, 0);
    while i < b.len() {
        n = n * 10 + (b[i] - b'0') as u64;
        i += 1;
    }
    n
}
konst!(closure_max_args, 16);
konst!(max_ctor_num_objs, 255);
konst!(max_ctor_scalars_size, 1023);
konst!(max_ctor_tag, 243);
konst!(
    /// `USize`'s and the platform's number of bits.
    word_bits, 64
);
crate::prim! {
    /// The default of a verbose Lean.
    pub(crate) fn true_(rt, _u: Obj) -> bool {
        Ok(true)
    }
}
// `IO`.
crate::prim! {
    pub(crate) fn heartbeats(rt, _w: Erased) -> Obj {
        Ok(Obj::<Nat>::of_u64(H::heartbeats(rt)).erase())
    }
}
crate::prim! {
    pub(crate) fn set_heartbeats(rt, n: Obj, _w: Erased) -> Obj {
        let n = n.borrow();
        H::set_heartbeats(rt, if n.is_scalar() { n.unbox() as u64 } else { u64::MAX });
        Ok(Obj::scalar(0))
    }
}
/// The system's monotonic clock, which `IO.monoNanosNow` reads: the same one in every process.
pub fn nanos() -> u64 {
    leap_sys::uv::hrtime()
}
crate::prim! {
    pub(crate) fn mono_nanos(rt, _w: Erased) -> Obj {
        differs_between_processes(rt)?;
        super::io::observe(rt, |o| o.clock = true);
        Ok(Obj::<Nat>::of_u64(nanos()).erase())
    }
}
crate::prim! {
    pub(crate) fn mono_ms(rt, _w: Erased) -> Obj {
        differs_between_processes(rt)?;
        super::io::observe(rt, |o| o.clock = true);
        Ok(Obj::<Nat>::of_u64(nanos() / 1_000_000).erase())
    }
}
crate::prim! {
    /// `IO.getTID`: the system's id of the thread that runs the code.
    pub(crate) fn get_tid(rt, _w: Erased) -> u64 {
        differs_between_processes(rt)?;
        Ok(leap_sys::process::thread_id())
    }
}
crate::prim! {
    /// `panicCore [@& Inhabited α] (msg)`: `msg` on the standard error stream, the default value; with
    /// `setExitOnPanic`, `msg` on the process's standard error and the process ends.
    pub(crate) fn panic_fn(rt, _t: Erased, default: Ref, msg: Obj) -> Obj {
        rt.observe_str(msg.borrow().addr());
        if rt.io.exit_on_panic || exit_on_panic_enabled() {
            if panic_messages_enabled() {
                eprintln!("{}", msg.borrow().str());
            }
            std::process::exit(1);
        }
        if panic_messages_enabled() {
            super::io::eprintln(rt, msg.borrow().str())?;
        }
        Ok(default.to_owned())
    }
}
crate::prim! {
    /// `dbgTrace (msg) (f)`: `msg` on the standard error stream, then `f ()`.
    pub(crate) fn dbg_trace(rt, _t: Erased, msg: Obj, f: Obj) -> Obj {
        dbg_trace_in(rt, msg, f)
    }
}
crate::prim! {
    /// `dbgTraceIfShared (s : @&) (a)`: `a`, after a message when it is shared.
    pub(crate) fn dbg_trace_if_shared(rt, _t: Erased, s: Ref, a: Obj) -> Obj {
        dbg_trace_if_shared_in(rt, s, a)
    }
}
crate::prim! {
    pub(crate) fn dbg_stack_trace(rt, _t: Erased, f: Obj) -> Obj {
        rt.check_reader_side_effect()?;
        rt.apply_obj(f, [Obj::scalar(0)])
    }
}
crate::prim! {
    pub(crate) fn ptr_addr(rt, _t: Erased, a: Ref) -> usize {
        crate::obj::note_addr_use();
        Ok(a.addr())
    }
}
crate::prim! {
    pub(crate) fn share_common_quick(rt, _t: Erased, a: Ref) -> Obj {
        sharecommon::quick(a)
    }
}
crate::prim! {
    /// `ShareCommon.State.shareCommon (factory : @&) (s) (a)`.
    pub(crate) fn share_common_state(rt, _t: Erased, factory: Ref, s: Obj, a: Obj) -> Obj {
        sharecommon::state(rt, factory, s, a)
    }
}
crate::prim! {
    pub(crate) fn share_common_eq(rt, a: Ref, b: Ref) -> bool {
        rt.observe_str(a.addr());
        rt.observe_str(b.addr());
        Ok(a.share_eq(b))
    }
}
crate::prim! {
    pub(crate) fn share_common_hash(rt, a: Ref) -> u64 {
        rt.observe_str(a.addr());
        Ok(a.share_hash())
    }
}
crate::prim! {
    /// `Void.mk (x : Empty)`, which no value reaches.
    pub(crate) fn void_mk(rt, _t: Erased, _x: Obj) -> Erased {
        Ok(Erased)
    }
}
crate::prim! {
    pub(crate) fn name_eq(rt) for crate::overrides::NameBeq => (a, b) -> bool {
        Ok(crate::name::eq(a, b))
    }
}
crate::prim! {
    pub(crate) fn initializing(rt, _w: Erased) -> bool {
        Ok(rt.initializing > 0)
    }
}
crate::prim! {
    /// `false` (`isStage0`, the platform tests).
    pub(crate) fn konst_false(rt, _u: Obj) -> bool {
        Ok(false)
    }
}
crate::prim! {
    pub(crate) fn githash(rt, _u: Obj) -> Obj {
        Ok(Obj::string(crate::patches::active().githash))
    }
}
crate::prim! {
    pub(crate) fn empty_string(rt, _u: Obj) -> Obj {
        Ok(Obj::string(""))
    }
}
crate::prim! {
    pub(crate) fn max_small_nat(rt, _u: Obj) -> Obj {
        Ok(Obj::scalar(super::num::MAX_SMALL_NAT as usize))
    }
}
crate::prim! {
    /// `Lean.profileit (category : @&) (opts : @&) (fn : Unit → α) (decl)`: run `fn`.
    pub(crate) fn profileit(rt, _t: Erased, category: Ref, _opts: Ref, f: Obj, _decl: Obj) -> Obj {
        let start = rt.categories.as_ref().map(|p| {
            let name = category.str().to_owned();
            (name, (p.clock)(), rt.meter.as_ref().map_or([0; 2], |m| m.totals()))
        });
        let result = rt.apply_obj(f, [Obj::scalar(0)]);
        if let Some((name, start, before)) = start {
            let after = rt.meter.as_ref().map_or([0; 2], |m| m.totals());
            let profile = rt.categories.as_mut().expect("category profile");
            let elapsed = (profile.clock)() - start;
            let total = profile.totals.entry(name).or_default();
            total[0] += 1;
            total[1] += elapsed;
            for i in 0..2 { total[i + 2] += after[i] - before[i]; }
        }
        result
    }
}
crate::prim! {
    /// `sorryAx`, which no run reaches.
    pub(crate) fn sorry(rt, _t: Erased, _synthetic: u8) -> Obj {
        crate::interp::trap("executed 'sorry'")
    }
}
crate::prim! {
    /// `isExclusiveUnsafe (a : @& α)`: whether `a` is a scalar or an object with a single reference (Lean 4.37 `lean.h`).
    pub(crate) fn is_exclusive_obj(rt, _t: Erased, a: Ref) -> bool {
        Ok(a.is_scalar() || !a.is_shared())
    }
}
crate::prim! {
    /// `isScalarObj (a : α)`: whether `a` is a boxed scalar.
    pub(crate) fn is_scalar_obj(rt, _t: Erased, a: Obj) -> bool {
        Ok(a.borrow().is_scalar())
    }
}

// `Runtime`: marks that tell Lean's runtime how a value is shared; one thread runs here.
crate::prim! {
    /// `Runtime.markMultiThreaded (a)`: share the value as for a scheduled task.
    pub(crate) fn mark_multi_threaded(rt, _t: Erased, a: Obj, _w: Erased) -> Obj {
        a.borrow().mark_task_shared();
        Ok(a)
    }
}
crate::prim! {
    /// `Runtime.markPersistent (a)`: `a`, never released.
    pub(crate) fn runtime_mark_persistent(rt, _t: Erased, a: Obj, _w: Erased) -> Obj {
        a.mark_persistent();
        Ok(a)
    }
}
crate::prim! {
    /// `Runtime.forget (a)`: `a` is never released.
    pub(crate) fn forget(rt, _t: Erased, a: Obj, _w: Erased) -> Obj {
        std::mem::forget(a);
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `Runtime.hold (a : @&)`: keeps `a` alive until here.
    pub(crate) fn hold(rt, _t: Erased, _a: Ref, _w: Erased) -> Obj {
        Ok(Obj::scalar(0))
    }
}

// `Lean.Shell` and `System.Platform`: stock's build (Lean 4.35.0, release, x86-64 Linux, multi-threaded).
crate::prim! {
    pub(crate) fn konst_true(rt, _u: Obj) -> bool {
        Ok(true)
    }
}
crate::prim! {
    /// `Lean.Internal.enableDebug (tag : @&)`: the C++ code's debug tags, which a release build ignores.
    pub(crate) fn enable_debug(rt, _tag: Ref, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `Lean.Internal.setExitOnPanic (exit)`.
    pub(crate) fn set_exit_on_panic(rt, exit: u8, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        rt.io.exit_on_panic = exit != 0;
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `Lean.Internal.setMaxHeartbeat`, `setMaxMemory` and `setThreadStackSize`: limits of stock's C++ kernel,
    /// allocator and threads, none of which runs here.
    pub(crate) fn set_runtime_limit(rt, _n: usize, _w: Erased) -> Obj {
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `Lean.Internal.getBelieverTrustLevel`.
    pub(crate) fn believer_trust_level(rt, _u: Obj) -> u32 {
        Ok(1024)
    }
}
crate::prim! {
    /// `Lean.Internal.getOptionOverrides`: the options given on the command line, none.
    pub(crate) fn option_overrides(rt, _u: Obj) -> Obj {
        let empty = rt.find_str("Lean.Options.empty").ok_or_else(|| crate::interp::Trap("Lean.Options.empty is not loaded".into()))?;
        rt.call_values(empty, vec![])
    }
}
crate::prim! {
    /// `System.Platform.Internal.getHardwareConcurrency`: the processors online.
    pub(crate) fn hardware_concurrency(rt, _u: Obj) -> u32 {
        Ok(std::thread::available_parallelism().map_or(1, |n| n.get()) as u32)
    }
}
crate::prim! {
    /// `Lean.libUVVersionFn`.
    pub(crate) fn libuv_version(rt, _u: Obj) -> Obj {
        Ok(Obj::<Nat>::of_u64(leap_sys::uv::version() as u64).erase())
    }
}
crate::prim! {
    /// `getObjTagNat (x : @& α) : Nat`.
    pub(crate) fn obj_tag_nat(rt, _a: Erased, x: Ref) -> Obj<Nat> {
        Ok(Obj::of_u64(if x.is_scalar() { x.unbox() as u64 } else { x.tag() as u64 }))
    }
}
crate::prim! {
    /// `Lean.displayCumulativeProfilingTimes`: the times stock's C++ code accumulates, none here.
    pub(crate) fn display_cumulative_profiling_times(rt, _w: Erased) -> Obj {
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `Lean.runModInitCore (sym : @&)`: whether the executable has module initializer `sym`, which runs; none here,
    /// so the initializers are interpreted.
    pub(crate) fn run_mod_init_core(rt, _sym: Ref, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        Ok(io_ok(Obj::scalar(0)))
    }
}
/// `f (u : Unit) : String`, a constant of stock's build.
macro_rules! konst_str {
    ($(#[$m:meta])* $name:ident, $s:expr) => {
        crate::prim! {
            $(#[$m])*
            pub(crate) fn $name(rt, _u: Obj) -> Obj {
                Ok(Obj::string($s))
            }
        }
    };
}
konst_str!(
    /// `System.Platform.getTarget`.
    platform_target, crate::TARGET_TRIPLE
);
konst_str!(
    /// `Lean.Internal.getBuildType`.
    build_type, "Release"
);
#[cfg(not(target_os = "macos"))]
pub const LEANC_EXTRA_FLAGS: &str =
    " -fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fPIC -fvisibility=hidden";
#[cfg(target_os = "macos")]
pub const LEANC_EXTRA_FLAGS: &str =
    " -fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fvisibility=hidden";
pub const LEANC_INTERNAL_FLAGS: &str = "--sysroot ROOT -nostdinc -isystem ROOT/include/clang";
#[cfg(not(target_os = "macos"))]
pub const INTERNAL_LINKER_FLAGS: &str = "--sysroot ROOT -L ROOT/lib -L ROOT/lib/glibc -lc -lc_nonshared -Wl,--as-needed -l:ld.so -Wl,--no-as-needed -lpthread_nonshared -Wl,--as-needed -Wl,-Bstatic -lgmp -lunwind -luv -lssl -lcrypto -Wl,-Bdynamic -Wl,--no-as-needed -fuse-ld=lld";
#[cfg(target_os = "macos")]
pub const INTERNAL_LINKER_FLAGS: &str = "--sysroot ROOT -L ROOT/lib -L ROOT/lib/libc -fuse-ld=lld";
#[cfg(not(target_os = "macos"))]
pub const LINKER_FLAGS_STATIC: &str = "  -Wl,--start-group -lleancpp -lLean -Wl,--end-group -lStd -Wl,--start-group -lInit -lleanrt -Wl,--end-group -lcadical -Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic -lLake -lLeanExport -Wl,--as-needed -lgmp -luv -lssl -lcrypto -lpthread -ldl -lrt -Wl,--no-as-needed -Wl,--gc-sections -lm -ldl -pthread";
#[cfg(target_os = "macos")]
pub const LINKER_FLAGS_STATIC: &str = "  -lleancpp -lInit -lStd -lLean -lleanrt -lcadical -lc++ -lLake -lLeanExport -lgmp -luv -lssl -lcrypto -Wl,-dead_strip";
#[cfg(not(target_os = "macos"))]
pub const LINKER_FLAGS_SHARED: &str = "  -lcadical -Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic -Wl,--as-needed -lLake_shared -Wl,--no-as-needed -Wl,-Bsymbolic -Wl,--as-needed -lgmp -luv -lssl -lcrypto -lpthread -ldl -lrt -Wl,--no-as-needed -Wl,--gc-sections -lm -ldl -pthread";
#[cfg(target_os = "macos")]
pub const LINKER_FLAGS_SHARED: &str = "  -lcadical -lc++ -lLake_shared -Wl,-undefined,dynamic_lookup -Wl,-no_fixup_chains -lgmp -luv -lssl -lcrypto -Wl,-dead_strip";

konst_str!(
    /// `Lean.Compiler.FFI.getLeancExtraFlags`.
    leanc_extra_flags, LEANC_EXTRA_FLAGS
);
konst_str!(
    /// `Lean.Compiler.FFI.getLeancInternalFlags`.
    leanc_internal_flags, LEANC_INTERNAL_FLAGS
);
konst_str!(
    /// `Lean.Compiler.FFI.getBuiltinInternalLinkerFlags`.
    internal_linker_flags, INTERNAL_LINKER_FLAGS
);
crate::prim! {
    /// `Lean.Compiler.FFI.getBuiltinLinkerFlags (linkStatic)`.
    pub(crate) fn linker_flags(rt, link_static: u8) -> Obj {
        Ok(Obj::string(if link_static != 0 {
            LINKER_FLAGS_STATIC
        } else {
            LINKER_FLAGS_SHARED
        }))
    }
}
crate::prim! {
    /// `Lean.openSSLVersionFn`: the active patch's `OPENSSL_VERSION_NUMBER` (`leap/lean-meta/lean-patches.tsv`).
    pub(crate) fn openssl_version(rt, _u: Obj) -> Obj {
        Ok(Obj::<Nat>::of_u64(crate::patches::active().openssl_version).erase())
    }
}
crate::prim! {
    /// `Lean.openSSLLinkedVersionFn`: the active patch's `OpenSSL_version_num()` (`leap/lean-meta/lean-patches.tsv`).
    pub(crate) fn openssl_linked_version(rt, _u: Obj) -> Obj {
        Ok(Obj::<Nat>::of_u64(crate::patches::active().openssl_version).erase())
    }
}

// `Lean.Dynlib`: shared libraries, loaded with `RTLD_GLOBAL` as stock loads them.
pub const K_DYNLIB: usize = 206;
pub const K_DYNLIB_SYMBOL: usize = 207;
pub(crate) use crate::capi::{Dynlib, DynlibSymbol};
impl ExternalKind for Dynlib {
    const KIND: usize = K_DYNLIB;
}
impl ExternalKind for DynlibSymbol {
    const KIND: usize = K_DYNLIB_SYMBOL;
}
crate::prim! {
    /// `Dynlib.load (path : @&)`.
    pub(crate) fn dynlib_load(rt, path: Ref<Str>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        match Dynlib::load(path.as_str()) {
            Ok(lib) => Ok(io_ok(Obj::<External<Dynlib>>::new(lib).erase())),
            Err(e) => Ok(io_error_msg(&format!("error loading library, {e}"))),
        }
    }
}
crate::prim! {
    /// `Dynlib.get? (dynlib name : @&)`: the symbol, if the library has it.
    pub(crate) fn dynlib_get(rt, lib: Ref<External<Dynlib>>, name: Ref<Str>) -> Obj<Opt<Any>> {
        Ok(match lib.get().get(name.as_str()) {
            Some(sym) => Obj::some(Obj::<External<DynlibSymbol>>::new(sym).erase()),
            None => Obj::none(),
        })
    }
}
crate::prim! {
    /// `Dynlib.Symbol.runAsInit (sym : @&)`: a module initializer compiled against stock's C runtime, whose objects
    /// are not this runtime's.
    pub(crate) fn dynlib_run_as_init(rt, _lib: Ref, _sym: Ref, _w: Erased) -> Obj {
        crate::interp::trap("running a native module initializer of a shared library: it is compiled against stock Lean's C runtime")
    }
}

static PANIC_MESSAGES: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);
static EXIT_ON_PANIC: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

pub(crate) fn set_panic_messages(flag: bool) {
    PANIC_MESSAGES.store(flag, std::sync::atomic::Ordering::Relaxed);
}
pub(crate) fn set_exit_on_panic_flag(flag: bool) {
    EXIT_ON_PANIC.store(flag, std::sync::atomic::Ordering::Relaxed);
}
pub(crate) fn panic_messages_enabled() -> bool {
    PANIC_MESSAGES.load(std::sync::atomic::Ordering::Relaxed)
}
pub(crate) fn exit_on_panic_enabled() -> bool {
    EXIT_ON_PANIC.load(std::sync::atomic::Ordering::Relaxed)
}
/// `lean_panic(msg, force_stderr)`: prints when `force_stderr` or panic messages are enabled, exits on `exit_on_panic`.
pub(crate) fn capi_panic(msg: &str, force_stderr: bool) {
    if force_stderr || panic_messages_enabled() {
        eprintln!("{msg}");
    }
    if exit_on_panic_enabled() {
        std::process::exit(1);
    }
}
/// `lean_thunk_get_core` from C inside an active `Rt`: forces `t` and returns its borrowed value address.
pub(crate) fn capi_thunk_get<H: Host>(rt: &mut Rt<H>, t: Ref<'_>) -> R<usize> {
    let v = thunk_force(rt, t)?;
    if let Some(cached) = t.thunk_value_ref() {
        drop(v);
        Ok(cached.addr())
    } else {
        // Local read-only force did not store into `t`; marking persistent intentionally leaks one value per such call
        // so the borrowed pointer stays valid for the C caller.
        v.mark_persistent();
        Ok(v.into_raw() as usize)
    }
}
/// `dbgTrace` / `lean_dbg_trace`.
pub(crate) fn dbg_trace_in<H: Host>(rt: &mut Rt<H>, msg: Obj, f: Obj) -> R<Obj> {
    rt.check_reader_side_effect()?;
    rt.observe_str(msg.borrow().addr());
    super::io::eprintln(rt, msg.borrow().str())?;
    rt.apply_obj(f, [Obj::scalar(0)])
}
/// `dbgTraceIfShared` / `lean_dbg_trace_if_shared`.
pub(crate) fn dbg_trace_if_shared_in<H: Host>(rt: &mut Rt<H>, s: Ref<'_>, a: Obj) -> R<Obj> {
    rt.check_reader_side_effect()?;
    if !a.borrow().is_scalar() && a.borrow().is_shared() {
        rt.observe_str(s.addr());
        super::io::eprintln(rt, &format!("shared RC {}", s.str()))?;
    }
    Ok(a)
}
/// `ST.Prim.mkRef` / `lean_st_mk_ref`.
#[inline(always)]
pub(crate) fn st_mk_ref<H: Host>(rt: &mut Rt<H>, v: Obj) -> R<Obj> {
    Ok(cell(rt, REF, v, Obj::scalar(0)))
}
/// `ST.Prim.Ref.get` / `lean_st_ref_get`.
#[inline(always)]
pub(crate) fn st_ref_get<H: Host>(_rt: &mut Rt<H>, r: Ref<'_>) -> R<Obj> {
    if r.is_persistent() || r.is_shared_cell() {
        mark_impure();
    }
    Ok(r.read_ref_cell(false))
}
/// `ST.Prim.Ref.set` / `lean_st_ref_put`.
#[inline(always)]
pub(crate) fn st_ref_put<H: Host>(rt: &mut Rt<H>, r: Ref<'_>, v: Obj) -> R<Obj> {
    ref_set(rt, r, v)?;
    Ok(Obj::scalar(0))
}
/// `ST.Prim.Ref.take` / `lean_st_ref_take`.
#[inline(always)]
pub(crate) fn st_ref_take<H: Host>(rt: &mut Rt<H>, r: Ref<'_>) -> R<Obj> {
    rt.check_shared_ref_write(r)?;
    mark_impure();
    let value = r.read_ref_cell(true);
    if r.is_shared_cell() || r.cell_context() != *H::cell_context(rt) {
        rt.taken.insert(r.addr(), value.borrow().addr());
    }
    Ok(value)
}
/// `ST.Prim.Ref.swap` / `lean_st_ref_swap`.
#[inline(always)]
pub(crate) fn st_ref_swap<H: Host>(rt: &mut Rt<H>, r: Ref<'_>, v: Obj) -> R<Obj> {
    swap_ref(rt, r, v)
}
/// `lean_io_result_show_error` from C inside an active `Rt`.
pub(crate) fn capi_io_result_show_error<H: Host>(rt: &mut Rt<H>, r: Ref<'_>) -> R<()> {
    if r.is_scalar() || r.tag() != 1 {
        return Ok(());
    }
    let err = r.field(0).to_owned();
    let msg = crate::calls::io_error_to_string(rt, err)?;
    super::io::eprintln(rt, &format!("uncaught exception: {}", msg.borrow().as_str()))
}
