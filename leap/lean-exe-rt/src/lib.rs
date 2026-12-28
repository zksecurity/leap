//! Standalone runtime static library (`libleap_exe_rt.a`) for direct-LLVM leap executables.
//!
//! Uses one unified mimalloc allocation contract across Rust (`lean-rt` with `direct-alloc`),
//! LLVM-emitted executable code, and external C code (`lean.h`), with direct C-ABI closure
//! dispatch (`lean_apply_1..16`, `lean_apply_n`, `lean_apply_m`) and thread-local access to
//! `lean-rt`'s runtime primitives (`Init`/`Std`/`IO`/`UV`).

extern crate leap_exe_kernel;
extern crate leap_exe_lean;

mod c_abi;
mod tasks;

use lean_rt::externs::{self, Extern};
use lean_rt::interp::{Host, Prim, R, Rt, trap};
use lean_rt::obj::{O, Obj, Ref, alloc_ctor, mark_mt, mark_persistent};
use lean_rt::prims::string;
use lean_rt::view::{Array, Str};
use rustc_hash::FxHashMap;
use std::cell::RefCell;
use std::ffi::{CStr, c_char, c_void};
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};
use std::sync::{LazyLock, Mutex};

#[cfg(not(test))]
#[global_allocator]
static ALLOC: mimalloc::MiMalloc = mimalloc::MiMalloc;

/// Configured thread stack size from `LEAN_STACK_SIZE_KB` (in bytes), falling back to `default_bytes`.
pub(crate) fn configured_stack_size(default_bytes: usize) -> usize {
    std::env::var("LEAN_STACK_SIZE_KB")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&kb| kb > 0)
        .map(|kb| kb.saturating_mul(1024))
        .unwrap_or(default_bytes)
}

/// Install a stock-compatible stack-overflow SIGSEGV handler and alternate signal stack on the
/// calling thread, matching stock `src/runtime/stack_overflow.cpp`: prints
/// `\nStack overflow detected. Aborting.\n` and calls `abort()` (`SIGABRT`) on guard-page faults,
/// while letting other `SIGSEGV` faults take their default action.
pub(crate) fn install_stack_overflow_handler() {
    use std::cell::Cell;

    const ALT_STACK_BYTES: usize = 64 * 1024;
    const MSG: &[u8] = b"\nStack overflow detected. Aborting.\n";

    thread_local! {
        static INSTALLED: Cell<bool> = const { Cell::new(false) };
        static STACK_GUARD: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
    }

    extern "C" fn segv_handler(sig: libc::c_int, info: *mut libc::siginfo_t, _ctx: *mut c_void) {
        // SAFETY: POSIX signal handler invoked by the kernel with valid `siginfo_t`.
        unsafe {
            if (*info).si_code > 0 {
                let addr = (*info).si_addr() as usize;
                let (low, high) = STACK_GUARD.get();
                if low <= addr && addr < high {
                    let _ = libc::write(libc::STDERR_FILENO, MSG.as_ptr() as *const c_void, MSG.len());
                    libc::abort();
                }
            }
            libc::signal(sig, libc::SIG_DFL);
            libc::raise(sig);
        }
    }

    static HANDLER: std::sync::Once = std::sync::Once::new();
    HANDLER.call_once(|| unsafe {
        let mut action: libc::sigaction = std::mem::zeroed();
        action.sa_sigaction = segv_handler as *const () as usize;
        action.sa_flags = libc::SA_SIGINFO | libc::SA_ONSTACK;
        libc::sigemptyset(&mut action.sa_mask);
        let _ = libc::sigaction(libc::SIGSEGV, &action, std::ptr::null_mut());
        #[cfg(target_os = "macos")]
        let _ = libc::sigaction(libc::SIGBUS, &action, std::ptr::null_mut());
    });

    if !INSTALLED.replace(true) {
        unsafe {
            let alt = libc::mmap(
                std::ptr::null_mut(),
                ALT_STACK_BYTES,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                -1,
                0,
            );
            if alt != libc::MAP_FAILED {
                let st = libc::stack_t { ss_sp: alt, ss_flags: 0, ss_size: ALT_STACK_BYTES };
                let _ = libc::sigaltstack(&st, std::ptr::null_mut());
            }
            #[cfg(not(target_os = "macos"))]
            let bounds = {
                let mut attr: libc::pthread_attr_t = std::mem::zeroed();
                if libc::pthread_getattr_np(libc::pthread_self(), &mut attr) == 0 {
                    let (mut low, mut size, mut guard) = (std::ptr::null_mut::<c_void>(), 0usize, 0usize);
                    libc::pthread_attr_getstack(&attr, &mut low, &mut size);
                    libc::pthread_attr_getguardsize(&attr, &mut guard);
                    libc::pthread_attr_destroy(&mut attr);
                    let g = guard.max(64 * 1024);
                    let lo = low as usize;
                    (lo.saturating_sub(g), lo.saturating_add(g))
                } else {
                    (0, 0)
                }
            };
            #[cfg(target_os = "macos")]
            let bounds = {
                let me = libc::pthread_self();
                let top = libc::pthread_get_stackaddr_np(me) as usize;
                let size = libc::pthread_get_stacksize_np(me);
                let lo = top.saturating_sub(size);
                let g = (libc::sysconf(libc::_SC_PAGESIZE) as usize).max(64 * 1024);
                (lo.saturating_sub(g), lo.saturating_add(g))
            };
            STACK_GUARD.set(bounds);
        }
    }
}

/// Standalone executable host: no elaborator local handles; closure pointers invoke direct C-ABI
/// function entries (`ccc` for 0..=16 args, or `extern "C" fn(*const u64) -> u64` for >16 args).
pub struct StandaloneHost;

/// Invoke a native `ccc` closure entry point with `args`.
#[inline]
unsafe fn invoke_closure_c(fun: usize, args: &[u64]) -> u64 {
    // SAFETY: `fun` is a `ccc` entry point accepting `args.len()` words (or `*const u64` for >16).
    unsafe {
        if args.len() <= 16 {
            lean_rt::capi::call_c(fun, args).expect("arity <= 16")
        } else {
            let f: extern "C" fn(*const u64) -> u64 = std::mem::transmute(fun);
            f(args.as_ptr())
        }
    }
}

fn new_standalone_rt() -> Box<Rt<StandaloneHost>> {
    let mut rt = Box::new(Rt::new(StandaloneHost));
    rt.register_standalone_prim(
        "IO.FS.Stream.ofHandle",
        vec![lean_rt::ir::Param { x: 0, borrow: false, ty: lean_rt::ir::Ty::Object }],
        lean_rt::ir::Ty::Object,
        stream_of_handle_prim,
        lean_rt::interp::Own::Decl,
    );
    rt
}

/// Run `f` while temporarily moving `rt.io` into `EXE_RT` so any re-entrant runtime primitive
/// invoked by native LLVM/C code (such as `IO.FS.withIsolatedStreams` -> `panic!` -> `IO.eprintln`,
/// or `stream_of_handle_prim`) sees the live `Io` streams without borrowing `EXE_RT` twice.
fn with_reentrant_io<T>(rt: &mut Rt<StandaloneHost>, f: impl FnOnce() -> T) -> T {
    struct Guard<'a> {
        outer: &'a mut Rt<StandaloneHost>,
        prev: Option<Box<Rt<StandaloneHost>>>,
    }
    impl Drop for Guard<'_> {
        fn drop(&mut self) {
            let returned = EXE_RT.with(|cell| std::mem::replace(&mut *cell.borrow_mut(), self.prev.take()));
            if let Some(mut inner) = returned {
                self.outer.io = std::mem::take(&mut inner.io);
            }
        }
    }
    let mut nested = new_standalone_rt();
    nested.io = std::mem::take(&mut rt.io);
    let prev = EXE_RT.with(|cell| std::mem::replace(&mut *cell.borrow_mut(), Some(nested)));
    let _guard = Guard { outer: rt, prev };
    f()
}

impl Host for StandaloneHost {
    fn can_hold_local_handles(&self) -> bool {
        false
    }
    fn ext_tag(_: &mut Rt<Self>, _: Ref<'_>) -> R<usize> {
        trap("unexpected host external object tag in standalone executable")
    }
    fn ext_proj<'a>(_: &mut Rt<Self>, _: Ref<'a>, _: usize) -> R<Ref<'a>> {
        trap("unexpected host external object projection in standalone executable")
    }
    fn ext_sproj(_: &mut Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> R<u64> {
        trap("unexpected host external object scalar projection in standalone executable")
    }
    unsafe fn call_closure_ptr(rt: &mut Rt<Self>, fun: usize, args: &[u64]) -> Option<R<u64>> {
        // SAFETY: caller upholds `Host::call_closure_ptr` (`fun` is a valid `ccc` closure entry for `args`).
        Some(Ok(with_reentrant_io(rt, || unsafe { invoke_closure_c(fun, args) })))
    }
}

struct PrimIndex {
    prims: Vec<Prim<StandaloneHost>>,
    by_lean: FxHashMap<&'static str, u32>,
    by_sym: FxHashMap<&'static str, u32>,
}

static PRIM_INDEX: LazyLock<PrimIndex> = LazyLock::new(|| {
    let entries: Vec<Extern<StandaloneHost>> = externs::table::<StandaloneHost>();
    let mut prims = Vec::with_capacity(entries.len());
    let mut by_lean = FxHashMap::default();
    let mut by_sym = FxHashMap::default();
    for ext in entries {
        let id = prims.len() as u32;
        prims.push(ext.imp);
        by_lean.insert(ext.lean, id);
        by_sym.entry(ext.symbol).or_insert(id);
    }
    tasks::install_overrides(&mut prims, &by_lean, &by_sym);
    if let Some(&id) = by_sym.get("lean_io_initializing") {
        prims[id as usize] = |_, _| Ok(c_abi::is_initializing() as u64);
    }
    PrimIndex { prims, by_lean, by_sym }
});

static STREAM_OF_HANDLE: AtomicU64 = AtomicU64::new(0);

fn stream_of_handle_prim(rt: &mut Rt<StandaloneHost>, args: &[u64]) -> R<u64> {
    let p = STREAM_OF_HANDLE.load(Ordering::Acquire) as usize;
    if p == 0 {
        return trap("IO.FS.Stream.ofHandle not registered in standalone executable");
    }
    // SAFETY: `p` is the `ccc` wrapper `@c_IO.FS.Stream.ofHandle(h: u64) -> u64`.
    let f: extern "C" fn(u64) -> u64 = unsafe { std::mem::transmute(p) };
    Ok(with_reentrant_io(rt, || f(args[0])))
}

thread_local! {
    // Wrapped in `ManuallyDrop` so process/thread-exit TLS teardown never drops Lean `Obj` handles
    // after `lean_rt::obj`'s own TLS slots (`RELEASES`) have already been destroyed.
    // Stored as `Option<Box<Rt>>` taken out during `with_rt` so nested re-entrant callbacks (e.g.
    // `IO.FS.withIsolatedStreams` or C `EXTERNAL` finalizers) never trigger a `RefCell` panic.
    static EXE_RT: std::mem::ManuallyDrop<RefCell<Option<Box<Rt<StandaloneHost>>>>> =
        std::mem::ManuallyDrop::new(RefCell::new(None));
}

#[cold]
fn fatal(msg: &str) -> ! {
    eprintln!("INTERNAL PANIC: {msg}");
    std::process::exit(1)
}

#[inline]
pub(crate) fn with_rt<T>(f: impl FnOnce(&mut Rt<StandaloneHost>) -> R<T>) -> T {
    struct RestoreGuard(Option<Box<Rt<StandaloneHost>>>);
    impl Drop for RestoreGuard {
        fn drop(&mut self) {
            if let Some(rt) = self.0.take() {
                EXE_RT.with(|cell| {
                    let mut slot = cell.borrow_mut();
                    if slot.is_none() {
                        *slot = Some(rt);
                    }
                });
            }
        }
    }
    let rt = EXE_RT.with(|cell| cell.borrow_mut().take()).unwrap_or_else(new_standalone_rt);
    let mut guard = RestoreGuard(Some(rt));
    match f(guard.0.as_mut().expect("active standalone Rt")) {
        Ok(v) => v,
        Err(t) => fatal(&t.0),
    }
}

/// Dispatch `sym` into `lean-rt`'s runtime extern table.
///
/// # Safety
/// `args` must match `sym`'s Lean ABI parameter types and ownership conventions.
pub(crate) unsafe fn invoke_prim_by_sym(sym: &str, args: &[u64]) -> u64 {
    let table = &*PRIM_INDEX;
    let idx = table
        .by_sym
        .get(sym)
        .or_else(|| table.by_lean.get(sym))
        .copied()
        .unwrap_or_else(|| fatal(&format!("missing standalone runtime extern symbol: {sym}"))) as usize;
    let imp = table.prims[idx];
    with_rt(|rt| imp(rt, args))
}

/// Apply closure `f` (owned) to owned `args`, handling scalar proofs, under-application, exact
/// saturation, over-application, and exclusive closure reuse.
#[inline]
pub(crate) unsafe fn apply_standalone(f: u64, args: &[u64]) -> u64 {
    // SAFETY: caller transferred ownership of `f` and every word in `args`.
    unsafe {
        if (f & 1) == 1 {
            for &a in args {
                drop(Obj::from_word(a));
            }
            return f;
        }
        let c = Obj::from_word(f);
        let Some((fun, arity, fixed)) = c.borrow().closure_info_ptr() else {
            fatal("application of a value that is not a closure");
        };
        let n = args.len();
        if fixed + n < arity {
            let ext = c.extend_closure(args.iter().map(|&a| Obj::from_word(a)));
            return ext.into_raw() as u64;
        }
        let take = arity - fixed;
        let res = if fixed == 0 {
            drop(c);
            invoke_closure_c(fun, &args[..take])
        } else if arity <= 16 {
            let mut buf = [0u64; 16];
            c.take_closure_captures(&mut buf[..fixed]);
            buf[fixed..arity].copy_from_slice(&args[..take]);
            invoke_closure_c(fun, &buf[..arity])
        } else {
            let mut buf = vec![0u64; arity];
            c.take_closure_captures(&mut buf[..fixed]);
            buf[fixed..arity].copy_from_slice(&args[..take]);
            invoke_closure_c(fun, &buf[..arity])
        };
        if take < n {
            apply_standalone(res, &args[take..])
        } else {
            res
        }
    }
}

#[inline(never)]
unsafe fn apply_standalone_cold_1(f: u64, a1: u64) -> u64 {
    unsafe { apply_standalone(f, &[a1]) }
}

#[inline(never)]
unsafe fn apply_standalone_cold_2(f: u64, a1: u64, a2: u64) -> u64 {
    unsafe { apply_standalone(f, &[a1, a2]) }
}

/// Inline closure header read so `lean_apply_1` and `lean_apply_2` pass no sret stack pointer to
/// any cross-crate callee (which would otherwise suppress LLVM sibling tail-call optimization).
#[inline(always)]
unsafe fn closure_header_fast(f: u64) -> Option<(usize, usize, usize)> {
    // SAFETY: `f` is a non-scalar Lean heap object pointer; `CLOSURE_*` offsets match `lean.h`.
    unsafe {
        let p = f as *const u8;
        if *p.add(lean_rt::layout::TAG as usize) != lean_rt::obj::CLOSURE {
            return None;
        }
        let fun = *p.add(lean_rt::layout::CLOSURE_FUN as usize).cast::<usize>();
        let arity = *p.add(lean_rt::layout::CLOSURE_ARITY as usize).cast::<u16>() as usize;
        let fixed = *p.add(lean_rt::layout::CLOSURE_FIXED as usize).cast::<u16>() as usize;
        Some((fun, arity, fixed))
    }
}

/// Extract `N` captured closure arguments by value (in registers, never escaping a stack pointer)
/// and consume `c` before the caller tail-jumps to the target `ccc` function pointer.
#[inline(always)]
fn take_closure_captures_val<const N: usize>(c: Obj) -> [u64; N] {
    let mut out = [0u64; N];
    let excl = c.is_exclusive();
    {
        let cv = c.borrow().closure().expect("a closure");
        for (i, slot) in out.iter_mut().enumerate() {
            let arg = cv.arg(i).expect("closure arg");
            if !excl {
                let _ = arg.to_owned().into_raw();
            }
            *slot = arg.addr() as u64;
        }
    }
    if excl {
        c.del();
    } else {
        drop(c);
    }
    out
}

macro_rules! tail_call_c {
    ($fun:expr, $($arg:ident),+) => {{
        let fp: extern "C" fn($($arg: u64),+) -> u64 = std::mem::transmute($fun);
        fp($($arg),+)
    }};
}

/// Tail-call-eligible fast path for `lean_apply_1` (exact saturation up to arity 6), matching
/// stock `src/runtime/apply.cpp` so mutually recursive `Async`/`Monad` closure chains run in O(1) stack.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_apply_1(f: u64, a1: u64) -> u64 {
    // SAFETY: caller transfers owned `f` and owned `a1`.
    unsafe {
        if (f & 1) == 0
            && let Some((fun, arity, fixed)) = closure_header_fast(f)
            && fixed + 1 == arity
            && arity <= 6
        {
            let c = Obj::from_word(f);
            return match fixed {
                0 => { drop(c); tail_call_c!(fun, a1) }
                1 => { let [c0] = take_closure_captures_val::<1>(c); tail_call_c!(fun, c0, a1) }
                2 => { let [c0, c1] = take_closure_captures_val::<2>(c); tail_call_c!(fun, c0, c1, a1) }
                3 => { let [c0, c1, c2] = take_closure_captures_val::<3>(c); tail_call_c!(fun, c0, c1, c2, a1) }
                4 => { let [c0, c1, c2, c3] = take_closure_captures_val::<4>(c); tail_call_c!(fun, c0, c1, c2, c3, a1) }
                5 => { let [c0, c1, c2, c3, c4] = take_closure_captures_val::<5>(c); tail_call_c!(fun, c0, c1, c2, c3, c4, a1) }
                _ => unreachable!(),
            };
        }
        apply_standalone_cold_1(f, a1)
    }
}

/// Tail-call-eligible fast path for `lean_apply_2` (exact saturation up to arity 6).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_apply_2(f: u64, a1: u64, a2: u64) -> u64 {
    // SAFETY: caller transfers owned `f`, `a1`, and `a2`.
    unsafe {
        if (f & 1) == 0
            && let Some((fun, arity, fixed)) = closure_header_fast(f)
            && fixed + 2 == arity
            && arity <= 6
        {
            let c = Obj::from_word(f);
            return match fixed {
                0 => { drop(c); tail_call_c!(fun, a1, a2) }
                1 => { let [c0] = take_closure_captures_val::<1>(c); tail_call_c!(fun, c0, a1, a2) }
                2 => { let [c0, c1] = take_closure_captures_val::<2>(c); tail_call_c!(fun, c0, c1, a1, a2) }
                3 => { let [c0, c1, c2] = take_closure_captures_val::<3>(c); tail_call_c!(fun, c0, c1, c2, a1, a2) }
                4 => { let [c0, c1, c2, c3] = take_closure_captures_val::<4>(c); tail_call_c!(fun, c0, c1, c2, c3, a1, a2) }
                _ => unreachable!(),
            };
        }
        apply_standalone_cold_2(f, a1, a2)
    }
}

macro_rules! def_lean_apply {
    ($( $name:ident ( $($arg:ident),+ ) );* $(;)?) => {
        $(
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $name(f: u64, $($arg: u64),+) -> u64 {
                // SAFETY: caller transfers owned `f` and owned arguments.
                unsafe { apply_standalone(f, &[$($arg),+]) }
            }
        )*
    };
}

def_lean_apply! {
    lean_apply_3(a1, a2, a3);
    lean_apply_4(a1, a2, a3, a4);
    lean_apply_5(a1, a2, a3, a4, a5);
    lean_apply_6(a1, a2, a3, a4, a5, a6);
    lean_apply_7(a1, a2, a3, a4, a5, a6, a7);
    lean_apply_8(a1, a2, a3, a4, a5, a6, a7, a8);
    lean_apply_9(a1, a2, a3, a4, a5, a6, a7, a8, a9);
    lean_apply_10(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10);
    lean_apply_11(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11);
    lean_apply_12(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12);
    lean_apply_13(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13);
    lean_apply_14(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14);
    lean_apply_15(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15);
    lean_apply_16(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16);
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_apply_n(f: u64, n: u32, args: *const u64) -> u64 {
    // SAFETY: `args` points to `n` owned Lean words transferred with `f`.
    unsafe {
        let slice = if n == 0 { &[][..] } else { std::slice::from_raw_parts(args, n as usize) };
        apply_standalone(f, slice)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_apply_m(f: u64, n: u32, args: *const u64) -> u64 {
    // SAFETY: `lean_apply_m` has identical ownership semantics to `lean_apply_n`.
    unsafe { lean_apply_n(f, n, args) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn leap_exe_alloc_ctor(tag: u32, objs: u32, scalars: u32) -> u64 {
    // SAFETY: caller initializes all `objs` object slots before releasing the cell.
    unsafe { alloc_ctor(tag as u8, objs as usize, scalars as usize) as u64 }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn leap_exe_mark_persistent(o: u64) {
    mark_persistent(o as O);
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_mark_persistent(o: O) {
    mark_persistent(o);
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_mark_mt(o: O) {
    mark_mt(o);
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn leap_exe_pap(fun: *const c_void, arity: u16, fixed: u16, args: *const u64) -> u64 {
    // SAFETY: `args` holds `fixed` owned Lean words transferred into the new closure.
    unsafe {
        let slice = if fixed == 0 { &[][..] } else { std::slice::from_raw_parts(args, fixed as usize) };
        Obj::closure_from_ptr(fun as usize, arity, fixed, |i| Obj::from_word(slice[i])).into_raw() as u64
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn leap_exe_nat_lit(ptr: *const u8, len: usize) -> u64 {
    // SAFETY: `ptr..ptr+len` is a static decimal string literal emitted by `lean-native`.
    let bytes = unsafe { std::slice::from_raw_parts(ptr, len) };
    let cstr = std::ffi::CString::new(bytes).unwrap_or_else(|_| fatal("invalid nat literal"));
    let o = unsafe { lean_rt::capi::lean_cstr_to_nat(cstr.as_ptr()) };
    mark_persistent(o);
    o as u64
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn leap_exe_panic(ptr: *const u8, len: usize) -> ! {
    // SAFETY: `ptr..ptr+len` is a static UTF-8 panic message.
    let bytes = unsafe { std::slice::from_raw_parts(ptr, len) };
    fatal(&String::from_utf8_lossy(bytes))
}

/// Safe-body runtime helpers whose Lean object parameters are converted at the FFI boundary.
macro_rules! rt_arg_ty {
    (own) => { u64 };
    (own_arr) => { u64 };
    (own_str) => { u64 };
    (b_str) => { u64 };
    ($ty:ty) => { $ty };
}

macro_rules! rt_arg_conv {
    (own, $arg:ident) => { unsafe { Obj::from_word($arg) } };
    (own_arr, $arg:ident) => { unsafe { Obj::from_word($arg).cast::<Array<lean_rt::obj::Any>>() } };
    (own_str, $arg:ident) => { unsafe { Obj::from_word($arg).cast::<Str>() } };
    (b_str, $arg:ident) => { unsafe { Ref::from_word($arg).cast::<Str>() } };
    ($ty:ty, $arg:ident) => { $arg };
}

macro_rules! def_rt_typed {
    ($( $name:ident ( $($arg:ident : $kind:tt),* ) -> $ret:ty => $body:expr );* $(;)?) => {
        $(
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $name($($arg : rt_arg_ty!($kind)),*) -> $ret {
                $( let $arg = rt_arg_conv!($kind, $arg); )*
                $body
            }
        )*
    };
}

def_rt_typed! {
    leap_exe_free(o: own) -> () => drop(o);
    leap_exe_array_push(a: own_arr, v: own) -> u64 => a.push(v).into_raw() as u64;
    leap_exe_str_append(s: own_str, t: b_str) -> u64 => s.push_str(t).into_raw() as u64;
    leap_exe_str_push(s: own_str, c: u32) -> u64 => s.push_char(char::from_u32(c).unwrap_or('\u{fffd}')).into_raw() as u64;
    leap_exe_str_eq(a: b_str, b: b_str) -> u64 => (a.as_str() == b.as_str()) as u64;
    leap_exe_str_lt(a: b_str, b: b_str) -> u64 => (a.as_str() < b.as_str()) as u64;
}

/// Per-callsite cached dispatch into `lean-rt`'s runtime extern table (`externs::table`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn leap_exe_prim(
    slot: *mut AtomicU32,
    name_ptr: *const u8,
    name_len: usize,
    args: *const u64,
    n: u32,
) -> u64 {
    let table = &*PRIM_INDEX;
    // SAFETY: `slot` is a static `AtomicU32`, `name_ptr..+name_len` is a static UTF-8 name, `args` holds `n` words.
    let (idx, slice) = unsafe {
        let slot_ref = &*slot;
        let cached = slot_ref.load(Ordering::Relaxed);
        let idx = if cached != 0 {
            (cached - 1) as usize
        } else {
            let bytes = std::slice::from_raw_parts(name_ptr, name_len);
            let name = std::str::from_utf8(bytes).unwrap_or_else(|_| fatal("invalid utf-8 prim name"));
            let found = table
                .by_lean
                .get(name)
                .or_else(|| table.by_sym.get(name))
                .copied()
                .unwrap_or_else(|| fatal(&format!("missing standalone runtime extern: {name}")));
            slot_ref.store(found + 1, Ordering::Relaxed);
            found as usize
        };
        let slice = if n == 0 { &[][..] } else { std::slice::from_raw_parts(args, n as usize) };
        (idx, slice)
    };
    let imp = table.prims[idx];
    with_rt(|rt| imp(rt, slice))
}

static ONCE_LOCK: LazyLock<Mutex<()>> = LazyLock::new(|| Mutex::new(()));

/// Thread-safe once-cell for non-reentrant leaf literals (such as big-number literals).
///
/// Holds one process-wide mutex across `init_fn`, so `init_fn` MUST NOT re-enter `leap_exe_once`
/// (general closed terms use per-cell `lean_obj_once` / `lean_obj_once_cold` instead).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn leap_exe_once(slot: *mut AtomicU64, init_fn: extern "C" fn() -> u64) -> u64 {
    // SAFETY: `slot` is a static global initialized to 0.
    let cell = unsafe { &*slot };
    let v = cell.load(Ordering::Acquire);
    if v != 0 {
        return v;
    }
    let _g = ONCE_LOCK.lock().unwrap();
    let v = cell.load(Ordering::Acquire);
    if v != 0 {
        return v;
    }
    let res = init_fn();
    mark_persistent(res as O);
    cell.store(res, Ordering::Release);
    res
}

/// Standalone `main` entry point called from LLVM-emitted `int main(int argc, char **argv)`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn leap_exe_run_main(
    argc: i32,
    argv: *const *const c_char,
    init_root: extern "C" fn(u8) -> u64,
    main_fn: *const c_void,
    main_arity: u32,
    main_ret_u32: u8,
    stream_of_handle: *const c_void,
) -> i32 {
    STREAM_OF_HANDLE.store(stream_of_handle as u64, Ordering::Release);
    let mut raw_args: Vec<String> = Vec::with_capacity(argc.max(0) as usize);
    // SAFETY: `argv` has `argc` NUL-terminated C strings.
    unsafe {
        for i in 0..argc.max(0) as usize {
            let p = *argv.add(i);
            let s = if p.is_null() {
                String::new()
            } else {
                CStr::from_ptr(p).to_string_lossy().into_owned()
            };
            raw_args.push(s);
        }
    }
    let app_path = raw_args.first().cloned().unwrap_or_default();
    // Run initializers + `main` on a thread with a 1 GiB stack (matching stock Lean's `lean_run_main`
    // on 64-bit platforms so deeply recursive Lean functions do not hit Linux's 8 MiB default stack limit).
    let init_addr = init_root as usize;
    let main_addr = main_fn as usize;
    let stack_bytes = configured_stack_size(1 << 30);
    let handle = std::thread::Builder::new()
        .name("lean-main".into())
        .stack_size(stack_bytes)
        .spawn(move || -> i32 {
            install_stack_overflow_handler();
            with_rt(|rt| {
                rt.io.app_path = app_path;
                Ok(())
            });

            // SAFETY: `init_addr` and `main_addr` are valid emitted `ccc` entries returning owned `EStateM.Result`.
            unsafe {
                let init_fn: extern "C" fn(u8) -> u64 = std::mem::transmute(init_addr);
                let init_obj = Obj::from_word(init_fn(1));
                if init_obj.borrow().tag() != 0 {
                    eprintln!("uncaught exception: {}", c_abi::format_io_error(init_obj.borrow().field(0)));
                    return 1;
                }
                drop(init_obj);
                c_abi::lean_io_mark_end_initialization();
                tasks::init_task_manager();

                let res_word = match main_arity {
                    1 => {
                        let f: extern "C" fn() -> u64 = std::mem::transmute(main_addr);
                        f()
                    }
                    2 => {
                        let mut list = Obj::scalar(0);
                        for arg in raw_args.iter().skip(1).rev() {
                            let s = Obj::from_word(string::mk_string_from_bytes(arg.as_bytes()) as u64);
                            list = Obj::ctor::<2>(1, [s, list], 0);
                        }
                        let f: extern "C" fn(u64) -> u64 = std::mem::transmute(main_addr);
                        f(list.into_raw() as u64)
                    }
                    _ => fatal("invalid main arity"),
                };

                tasks::finalize_task_manager();
                with_rt(|rt| lean_rt::tasks::finish(rt));

                let res = Obj::from_word(res_word);
                if res.borrow().tag() != 0 {
                    eprintln!("uncaught exception: {}", c_abi::format_io_error(res.borrow().field(0)));
                    return 1;
                }
                if main_ret_u32 != 0 {
                    let v = res.borrow().field(0);
                    if v.is_scalar() { v.unbox() as i32 } else { 0 }
                } else {
                    0
                }
            }
        });
    match handle {
        Ok(h) => h.join().unwrap_or(1),
        Err(e) => fatal(&format!("failed to spawn main thread: {e}")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::c_abi::*;
    use lean_rt::obj::{bx, unbx};
    use std::sync::atomic::{AtomicI32, AtomicUsize};

    // Test-only stand-ins for the two `Init/System/IOError.lean` exports that `libInit.a` provides
    // in linked Lean executables (not compiled into `libleap_exe_rt.a`).
    #[unsafe(no_mangle)]
    unsafe extern "C" fn lean_io_error_to_string(err: O) -> O {
        let obj = unsafe { Obj::from_word(err as u64) };
        let s = if !obj.borrow().is_scalar() && obj.borrow().tag() == 7 {
            obj.borrow().field(0).str().to_owned()
        } else {
            format!("io_error(tag={})", obj.borrow().tag())
        };
        drop(obj);
        string::mk_string_from_bytes(s.as_bytes())
    }

    #[unsafe(no_mangle)]
    unsafe extern "C" fn lean_mk_io_user_error(s: O) -> O {
        Obj::ctor(7, [unsafe { Obj::from_word(s as u64) }], 0).into_raw()
    }

    extern "C" fn add3_fn(a: O, b: O, c: O) -> O {
        bx(unbx(a) + unbx(b) + unbx(c))
    }

    extern "C" fn sum17_wide(args: *const O) -> O {
        let slice = unsafe { std::slice::from_raw_parts(args, 17) };
        let mut total = 0usize;
        for &w in slice {
            total += unbx(w);
        }
        bx(total)
    }

    extern "C" fn countdown_step(n: u64) -> u64 {
        let v = unbx(n as O);
        if v == 0 {
            return bx(77) as u64;
        }
        let next = Obj::closure_from_ptr(countdown_step as *const () as usize, 1, 0, |_| unreachable!());
        unsafe { lean_apply_1(next.into_raw() as u64, bx(v - 1) as u64) }
    }

    #[test]
    fn closure_apply_under_exact_over_wide_and_tail_call() {
        unsafe {
            // Under-application + exact saturation through `lean_apply_1` and `lean_apply_2`.
            let c0 = leap_exe_pap(add3_fn as *const c_void, 3, 0, std::ptr::null());
            let c1 = lean_apply_1(c0, bx(10) as u64);
            let res = lean_apply_2(c1, bx(20) as u64, bx(12) as u64);
            assert_eq!(res, bx(42) as u64);

            // Over-application returning a closure consumed by trailing args.
            extern "C" fn mk_adder(x: u64) -> u64 {
                let captured = [x];
                unsafe { leap_exe_pap(add3_fn as *const c_void, 3, 1, captured.as_ptr()) }
            }
            let f = leap_exe_pap(mk_adder as *const c_void, 1, 0, std::ptr::null());
            let over = lean_apply_3(f, bx(5) as u64, bx(6) as u64, bx(7) as u64);
            assert_eq!(over, bx(18) as u64);

            // Wide >16-argument closure via `lean_apply_n`.
            let wide = leap_exe_pap(sum17_wide as *const c_void, 17, 0, std::ptr::null());
            let args: Vec<u64> = (1..=17).map(|i| bx(i) as u64).collect();
            let sum = lean_apply_n(wide, 17, args.as_ptr());
            assert_eq!(sum, bx(153) as u64);

            // Deep recursive `lean_apply_1` chain on a small thread stack verifies tail-call codegen.
            let deep = std::thread::Builder::new()
                .stack_size(512 * 1024)
                .spawn(|| {
                    let f = leap_exe_pap(countdown_step as *const c_void, 1, 0, std::ptr::null());
                    lean_apply_1(f, bx(200_000) as u64)
                })
                .unwrap()
                .join()
                .unwrap();
            assert_eq!(deep, bx(77) as u64);
        }
    }

    #[test]
    fn once_cells_run_init_once_across_threads() {
        static CALLS: AtomicUsize = AtomicUsize::new(0);
        static mut OBJ_LOC: O = std::ptr::null_mut();
        static mut OBJ_TOK: LeanOnceCell = LeanOnceCell {
            state: AtomicI32::new(0),
            lock: AtomicI32::new(0),
        };
        extern "C" fn init_obj() -> O {
            CALLS.fetch_add(1, Ordering::SeqCst);
            string::mk_string_from_bytes(b"once-persistent")
        }

        let handles: Vec<_> = (0..8)
            .map(|_| {
                std::thread::spawn(|| unsafe {
                    let o = lean_obj_once_cold(&raw mut OBJ_LOC, &raw mut OBJ_TOK, init_obj);
                    assert_eq!(Ref::from_word(o as u64).str(), "once-persistent");
                    o as usize
                })
            })
            .collect();
        let addrs: Vec<usize> = handles.into_iter().map(|h| h.join().unwrap()).collect();
        assert_eq!(CALLS.load(Ordering::SeqCst), 1);
        assert!(addrs.iter().all(|&a| a == addrs[0]));

        static mut U64_LOC: u64 = 0;
        static mut U64_TOK: LeanOnceCell = LeanOnceCell {
            state: AtomicI32::new(0),
            lock: AtomicI32::new(0),
        };
        extern "C" fn init_u64() -> u64 { 0xdead_beef_cafe_1234 }
        assert_eq!(unsafe { lean_uint64_once_cold(&raw mut U64_LOC, &raw mut U64_TOK, init_u64) }, 0xdead_beef_cafe_1234);
    }

    #[test]
    fn arrays_strings_bigints_and_floats_match_stock_abi() {
        unsafe {
            // List <-> Array roundtrip and copy/expand.
            let mut list = Obj::scalar(0);
            for i in (0..4).rev() {
                list = Obj::ctor::<2>(1, [Obj::scalar(i), list], 0);
            }
            let arr = lean_array_mk(list.into_raw());
            assert_eq!(lean_object_data_byte_size(arr), 24 + 4 * size_of::<usize>());
            let arr2 = lean_copy_expand_array(arr, true);
            assert!(lean_object_byte_size(arr2) > lean_object_data_byte_size(arr2));
            let back_obj = Obj::from_word(lean_array_to_list(arr2) as u64);
            let mut cur = back_obj.borrow();
            for i in 0..4 {
                assert_eq!(cur.field(0).unbox(), i);
                cur = cur.field(1);
            }
            assert!(cur.is_scalar());

            // Strings, UTF-8 counting, memcmp, and comparisons.
            let hello = string::mk_string_from_bytes("héllo".as_bytes());
            let world = string::mk_string_from_bytes(b"world");
            assert_eq!(lean_utf8_n_strlen("héllo".as_ptr().cast(), "héllo".len()), 5);
            assert!(!lean_string_eq_cold(hello, world));
            assert!(!lean_string_lt(world, hello));
            assert_eq!(lean_string_compare(hello, hello), 1);
            assert_eq!(lean_string_memcmp(hello, hello, bx(0), bx(0), bx(4)), 1);
            drop(Obj::from_word(hello as u64));
            drop(Obj::from_word(world as u64));

            // BigInt Nat/Int arithmetic and narrowing.
            let big = leap_exe_nat_lit(b"340282366920938463463374607431768211456".as_ptr(), 39);
            let big_o = big as O;
            let succ = lean_nat_big_succ(big_o);
            assert!(lean_nat_big_lt(big_o, succ));
            assert_eq!(lean_uint8_of_big_nat(succ), 1);
            let neg = lean_int_big_neg(succ);
            assert!(!lean_int_big_nonneg(neg));
            assert_eq!(lean_int8_of_big_int(neg), -1);
            assert_eq!(lean_int64_of_big_int(neg), -1);
            drop(Obj::from_word(succ as u64));
            drop(Obj::from_word(neg as u64));

            // Float scaleb & predicates.
            assert_eq!(lean_float_scaleb(1.5, bx(3)), 12.0);
            assert_eq!(lean_float32_scaleb(1.5, bx(2)), 6.0);
            assert_eq!(lean_float_isnan(f64::NAN), 1);
            assert_eq!(lean_float_isinf(f64::INFINITY), 1);
            assert_eq!(lean_float_isfinite(1.0), 1);
        }
    }

    #[test]
    fn compacted_region_roundtrips_pure_value_and_refuses_unknown_closure_lib() {
        let dir = std::env::temp_dir().join(format!("leap-exe-rt-region-{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        let path = dir.join("test.olean");
        let path_s = path.to_str().unwrap();
        let fname = string::mk_string_from_bytes(path_s.as_bytes());
        let key = lean_rt::name::mk_str(lean_rt::name::anonymous().to_owned(), "TestRegion");
        unsafe {
            let payload = Obj::ctor(0, [Obj::scalar(123), Obj::from_word(string::mk_string_from_bytes(b"payload") as u64)], 0);
            let empty_deps = Obj::<Array<lean_rt::obj::Any>>::array_of(std::iter::empty());

            let save_obj = Obj::from_word(lean_compacted_region_save(
                fname,
                key.borrow().addr() as O,
                payload.borrow().addr() as O,
                empty_deps.borrow().addr() as O,
                bx(0),
                0,
            ) as u64);
            assert_eq!(save_obj.borrow().tag(), 0, "compacted save failed");
            drop(save_obj);

            let read_obj = Obj::from_word(lean_compacted_region_read(fname, empty_deps.borrow().addr() as O) as u64);
            assert_eq!(read_obj.borrow().tag(), 0, "compacted read failed");
            let pair = read_obj.borrow().field(0);
            let root = pair.field(0);
            assert_eq!(root.field(0).unbox(), 123);
            assert_eq!(root.field(1).str(), "payload");
            let region = pair.field(1).to_owned();
            drop(read_obj);

            let free_obj = Obj::from_word(lean_compacted_region_free(region.into_raw()) as u64);
            assert_eq!(free_obj.borrow().tag(), 0);
            drop(free_obj);

            // Unknown library in closure metadata must be refused rather than falling back to `self_base`.
            let bogus_parent = lean_rt::name::mk_str(lean_rt::name::anonymous().to_owned(), "/no/such/other-build.bin");
            let bogus_name = lean_rt::name::mk_num(bogus_parent, 0x1000);
            assert!(c_abi::name_to_closure_ptr(bogus_name.borrow()).is_err());

            drop(Obj::from_word(fname as u64));
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}
