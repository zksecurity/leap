//! The IR interpreter.
//!
//! Every function of the loaded IR has an id. A function runs from its IR, decoded on first call, or as a
//! primitive: a Rust function registered under the Lean name, which replaces externs (Lean's C runtime)
//! and any function the host takes over (the engine's boundary). Values are pointer-sized words in a
//! frame per call: objects, or scalars of the IR's unboxed types. Reference counting follows the IR's
//! explicit `inc`/`dec`; a primitive receives its arguments with the ownership its declaration states.
use crate::ir::*;
use crate::prog::*;
use crate::name::{NameKey, name_string};
use crate::obj::*;
use crate::views::NameView;
use rustc_hash::FxHashMap;
use std::rc::Rc;

/// A failure of interpretation itself (a missing function or primitive), as opposed to a Lean exception.
#[derive(Debug)]
pub struct Trap(pub String);
pub type R<T> = Result<T, Trap>;

/// Whether block `b` calls `g`.
fn calls(b: &Block, g: u32) -> bool {
    b.instrs.iter().any(|i| matches!(i, Instr::VDecl(_, _, Expr::Fap(h, _) | Expr::Pap(h, _)) if *h == g))
        || matches!(&*b.term, Term::Case(_, _, _, alts) if alts.iter().any(|(_, _, b)| calls(b, g)))
}

/// The most parameters a primitive with an inline form has (erased ones included).
const INLINE_ARGS: usize = 6;

pub fn trap<T>(s: impl Into<String>) -> R<T> {
    Err(Trap(s.into()))
}

impl<H: Host> Rt<H> {
    /// The innermost IR functions currently running, without changing the live call stack.
    pub fn current_frames(&self) -> String {
        self.frames.iter().rev().take(8).map(|&f| self.name_of(f)).collect::<Vec<_>>().join(" < ")
    }

    /// The innermost IR functions of the last trap, and reset the record.
    pub fn trap_frames(&mut self) -> String {
        let frames = std::mem::take(&mut self.trapped_frames);
        let mut fs: Vec<String> = frames.iter().rev().map(|&f| self.name_of(f)).collect();
        if self.trace_frames {
            eprintln!("[frames] {}", fs.join(" < "));
        }
        fs.truncate(8);
        fs.join(" < ")
    }

    fn unwind_frames(&mut self, base: usize, failed: bool) {
        if failed && self.trapped_frames.is_empty() {
            self.trapped_frames.clone_from(&self.frames);
        }
        self.frames.truncate(base);
    }
}

pub type Prim<H> = fn(&mut Rt<H>, &[u64]) -> R<u64>;

/// How a call from IR runs a function. (`rc-check` builds call through [`Rt::call`], which checks borrowed arguments.)
#[cfg_attr(feature = "rc-check", allow(dead_code))]
enum Entry<H: Host> {
    /// Through [`Rt::call`].
    Slow,
    /// From its body.
    Ir(&'static Prog),
    /// A primitive, with the arguments it receives owned and the interpreter releases after it (bit `i` for argument
    /// `i`).
    Prim(Prim<H>, u64),
    /// A constant's persistent value, once computed.
    Const(u64),
    /// A constant's shared value, kept alive by a permanent reference and retained for each caller.
    ConstShared(u64),
    /// Native code, through its adapter.
    Native(crate::native::NativeFn),
}

/// Imported constant values after their initializers have run in the owner runtime.
/// Object values are persistent or shared with a permanent reference in the owner runtime.
pub struct InitializedConstants {
    imported: usize,
    directory_key: Option<blake3::Hash>,
    values: Vec<(u32, usize, InitializedValue)>,
}

enum InitializedValue {
    Persistent(u64),
    Shared(u64),
}

// SAFETY: `initialized_constants` accepts only persistent or shared object values. Persistent
// reference cells synchronize reads and writes when another runtime accesses them.
unsafe impl Send for InitializedConstants {}

impl<H: Host> Clone for Entry<H> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<H: Host> Copy for Entry<H> {}

/// The words before a callee's frame that say where its call returns to.
#[cfg_attr(feature = "rc-check", allow(dead_code))]
const RET: u32 = 4;

/// Argument words of a call, on the Rust stack up to `INLINE` of them.
const INLINE: usize = 12;
/// Supply a saturated closure's captures and new arguments, transferring its owned captures.
#[inline(always)]
unsafe fn with_closure_args<T>(c: O, append: impl FnOnce(*mut u64), k: impl FnOnce(&[u64]) -> T) -> T {
    unsafe {
        let (arity, fixed) = (closure_arity(c), closure_fixed(c));
        let mut local = [std::mem::MaybeUninit::<u64>::uninit(); INLINE];
        let mut heap = Vec::<std::mem::MaybeUninit<u64>>::new();
        let values = if arity <= INLINE { local.as_mut_ptr() } else {
            heap.reserve_exact(arity);
            heap.as_mut_ptr()
        };
        let unique = is_exclusive(c);
        for i in 0..fixed {
            let value = *closure_args(c).add(i);
            if !unique { inc(value); }
            values.add(i).write(std::mem::MaybeUninit::new(value as u64));
        }
        append(values.add(fixed).cast());
        if unique { free_cell(c); } else { dec(c); }
        k(std::slice::from_raw_parts(values.cast::<u64>(), arity))
    }
}
/// `k` of the values of arguments `a`, variables of the frame at `fp`.
#[inline(always)]
unsafe fn with_vals<T>(fp: *mut u64, a: &[u32], k: impl FnOnce(&[u64]) -> T) -> T {
    if a.len() <= INLINE {
        let mut b = [std::mem::MaybeUninit::<u64>::uninit(); INLINE];
        unsafe { copy_args(b.as_mut_ptr().cast(), fp, a); }
        k(unsafe { &*(&b[..a.len()] as *const [std::mem::MaybeUninit<u64>] as *const [u64]) })
    } else {
        let v: Vec<u64> = a.iter().map(|&a| unsafe { val(fp, a) }).collect();
        k(&v)
    }
}

/// Write the values of arguments `a` (variables of the frame at `fp`) to the first variables of the frame at `nfp`.
#[cfg_attr(feature = "rc-check", allow(dead_code))]
#[inline(always)]
unsafe fn copy_args(nfp: *mut u64, fp: *mut u64, a: &[u32]) {
    unsafe {
        macro_rules! cp {
            ($($i:literal)*) => {{ $(*nfp.add($i) = val(fp, *a.get_unchecked($i));)* }};
        }
        match a.len() {
            0 => {}
            1 => cp!(0),
            2 => cp!(0 1),
            3 => cp!(0 1 2),
            4 => cp!(0 1 2 3),
            5 => cp!(0 1 2 3 4),
            6 => cp!(0 1 2 3 4 5),
            7 => cp!(0 1 2 3 4 5 6),
            8 => cp!(0 1 2 3 4 5 6 7),
            _ => {
                for (i, &y) in a.iter().enumerate() {
                    *nfp.add(i) = val(fp, y);
                }
            }
        }
    }
}

/// Transfer frame variables into a constructor's object fields.
#[inline(always)]
unsafe fn copy_fields(o: O, fp: *mut u64, a: &[u32]) {
    #[cfg(not(feature = "rc-check"))]
    unsafe { copy_args(ctor_objs(o).cast(), fp, a); }
    #[cfg(feature = "rc-check")]
    for (i, &x) in a.iter().enumerate() {
        unsafe { ctor_set(o, i, val(fp, x) as O); }
    }
}

#[inline(always)]
unsafe fn val(fp: *mut u64, a: u32) -> u64 {
    unsafe { *fp.add(a as usize) }
}

/// The frames of the functions running from IR: a reserved region, so that frames stay in place. Each task's fiber
/// has one ([`crate::tasks`]).
pub(crate) struct Stack {
    base: *mut u64,
    /// Words in use, and reserved.
    top: usize,
    cap: usize,
}

impl Stack {
    pub(crate) fn new() -> Stack {
        let cap = 1usize << 27;
        let base = unsafe { libc::mmap(std::ptr::null_mut(), cap * 8, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE, -1, 0) };
        assert!(base != libc::MAP_FAILED, "reserving the interpreter's stack");
        Stack { base: base as *mut u64, top: 0, cap }
    }
    /// A stack with no room, the place of one a fiber took.
    pub(crate) fn none() -> Stack {
        Stack { base: std::ptr::null_mut(), top: 0, cap: 0 }
    }
    /// Release the frames and the pages they touched, keeping the reservation.
    pub(crate) fn release(&mut self) {
        self.top = 0;
        if !self.base.is_null() {
            unsafe { libc::madvise(self.base as *mut libc::c_void, self.cap * 8, libc::MADV_DONTNEED) };
        }
    }
    /// A frame of `n` variables.
    #[inline(always)]
    fn push(&mut self, n: u32) -> R<*mut u64> {
        if self.top + n as usize > self.cap {
            crate::segv::stack_overflow();
        }
        let fp = unsafe { self.base.add(self.top) };
        self.top += n as usize;
        Ok(fp)
    }
    /// A frame for body `p` after `extra` words, its erased-argument variable set.
    #[inline(always)]
    fn frame(&mut self, p: &Prog, extra: u32) -> R<*mut u64> {
        let fp = unsafe { self.push(p.nvars + extra)?.add(extra as usize) };
        if p.erased {
            unsafe { *fp.add(p.nvars as usize - 1) = bx(0) as u64 };
        }
        Ok(fp)
    }
    /// Release the frames from `fp` on.
    #[inline(always)]
    fn pop(&mut self, fp: *mut u64) {
        self.top = (fp as usize - self.base as usize) / 8;
    }
}

impl Drop for Stack {
    fn drop(&mut self) {
        if !self.base.is_null() {
            unsafe { libc::munmap(self.base as *mut libc::c_void, self.cap * 8) };
        }
    }
}

/// Every `every` calls, the clock's advance since the last sample is charged to each function on the stack
/// (inclusive) and to the innermost one (self).
pub struct Profile {
    /// Dispatched calls while profiling, excluding inlined operations.
    pub calls: u64,
    pub every: u64,
    pub clock: fn() -> u64,
    last: u64,
    /// Totals indexed by the runtime's dense function IDs.
    pub incl: Vec<u64>,
    pub own: Vec<u64>,
    /// Calls of each host function.
    pub host_calls: Vec<u64>,
    seen: Vec<u64>,
    sample_id: u64,
}

impl Profile {
    pub fn new(every: u64, clock: fn() -> u64) -> Profile {
        Profile { calls: 0, every, clock, last: clock(), incl: Vec::new(), own: Vec::new(), host_calls: Vec::new(), seen: Vec::new(), sample_id: 0 }
    }
    fn call(&mut self, frames: &[u32]) {
        self.calls += 1;
        if self.calls % self.every == 0 { self.sample(frames); }
    }
    fn sample(&mut self, frames: &[u32]) {
        let now = (self.clock)();
        // The clock steps back when instructions are excluded after the fact: nothing is charged then.
        let d = now.saturating_sub(self.last);
        self.last = now;
        if d == 0 { return; }
        self.sample_id = self.sample_id.wrapping_add(1);
        if self.sample_id == 0 {
            self.seen.fill(0);
            self.sample_id = 1;
        }
        for &f in frames {
            let f = f as usize;
            if f >= self.seen.len() {
                let len = (f + 1).next_power_of_two();
                self.seen.resize(len, 0);
                self.incl.resize(len, 0);
                self.own.resize(len, 0);
            }
            if self.seen[f] != self.sample_id {
                self.seen[f] = self.sample_id;
                self.incl[f] += d;
            }
        }
        if let Some(&f) = frames.last() {
            self.own[f as usize] += d;
        }
        // Keep the attribution work out of the next sample.
        self.last = (self.clock)();
    }
    /// Entry into host function `f` from `frames`: what ran before it is charged to the callers.
    fn enter_host(&mut self, frames: &[u32], f: u32) {
        self.sample(frames);
        let f = f as usize;
        if f >= self.host_calls.len() { self.host_calls.resize((f + 1).next_power_of_two(), 0); }
        self.host_calls[f] += 1;
    }
    /// Restart the clock (after time spent outside the interpreter).
    pub fn reset(&mut self) {
        self.last = (self.clock)();
    }
}

/// Instruction attribution at IR/native boundaries. Runtime primitives and inline operations belong to IR;
/// host callbacks belong to the native engine, with reentrant IR calls charged back to IR.
pub struct RunMeter {
    clock: fn() -> u64,
    kind: u8,
    last: u64,
    totals: [u64; 2],
}

impl RunMeter {
    pub fn new(clock: fn() -> u64) -> Self { Self { clock, kind: 0, last: 0, totals: [0; 2] } }
    fn switch(&mut self, kind: u8) -> u8 {
        let old = self.kind;
        if old != kind {
            let now = (self.clock)();
            if old != 0 { self.totals[old as usize - 1] += now - self.last; }
            self.last = now;
            self.kind = kind;
        }
        old
    }
    /// Cumulative IR/runtime and native callback instructions, including an active span.
    pub fn totals(&self) -> [u64; 2] {
        let mut totals = self.totals;
        if self.kind != 0 { totals[self.kind as usize - 1] += (self.clock)() - self.last; }
        totals
    }
}

/// Instruction counts at Lean's `profileit` boundaries: calls, inclusive total, IR/runtime, native callbacks.
pub struct CategoryProfile {
    pub clock: fn() -> u64,
    pub totals: FxHashMap<String, [u64; 4]>,
}

impl CategoryProfile {
    pub fn new(clock: fn() -> u64) -> Self { Self { clock, totals: FxHashMap::default() } }
}

/// How a primitive treats its arguments.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Own {
    /// As borrowed: the interpreter releases the owned ones after the call.
    Borrow,
    /// As the declaration states: the primitive consumes the owned ones.
    Decl,
    /// As its typed signature states, which registration checks against the declaration: it consumes the owned ones.
    Typed(&'static crate::typed::Sig),
}

pub enum Kind<H: Host> {
    Ir,
    Prim(Prim<H>, Own),
    /// An extern implemented in Lean under `@[export]`: the implementing function.
    Alias(u32),
    /// The `_redArg` variant of a replaced function: that function, with its erased arguments put back.
    Expand(u32),
    /// A name the IR mentions without a declaration or primitive.
    Missing,
    /// An `extern` that C code in a build's native libraries defines: its symbol's address (`dlsym`).
    Foreign(usize),
}

impl<H: Host> Clone for Kind<H> {
    fn clone(&self) -> Self {
        match *self {
            Self::Ir => Self::Ir,
            Self::Prim(f, own) => Self::Prim(f, own),
            Self::Alias(id) => Self::Alias(id),
            Self::Expand(id) => Self::Expand(id),
            Self::Missing => Self::Missing,
            Self::Foreign(p) => Self::Foreign(p),
        }
    }
}

pub struct Fun<H: Host> {
    /// Its name, persistent: the runtime keeps it for good.
    pub name: Ref<'static, crate::views::Name>,
    pub head: Option<Head>,
    pub kind: Kind<H>,
    /// The decoded body, kept for the process.
    pub code: Option<&'static Prog>,
    /// Whether the host replaces it (`over`).
    pub host: bool,
    /// Its native code, when loaded ([`Rt::load_native`]).
    pub native: Option<crate::native::NativeFn>,
}

impl<H: Host> Fun<H> {
    pub(crate) fn new(name: Ref<'static, crate::views::Name>, head: Option<Head>, kind: Kind<H>, host: bool) -> Self {
        Self { name, head, kind, code: None, host, native: None }
    }
}

impl<H: Host> Clone for Fun<H> {
    fn clone(&self) -> Self {
        Self { name: self.name, head: self.head.clone(),
            kind: self.kind.clone(), code: self.code, host: self.host, native: self.native }
    }
}

struct ImportedFunctions<H: Host> {
    fns: Box<[Fun<H>]>,
    /// Heads backed by heap declarations or directly decoded signatures.
    shared_heads: Vec<u32>,
}

/// An imported function directory whose reachable Lean objects have shared reference counts.
pub struct SharedFunctions<H: Host>(std::sync::Arc<ImportedFunctions<H>>);

/// A runtime's own functions for another runtime of this process ([`Rt::local_decls`]). It owns a reference to each
/// name and declaration, all shared between threads, so that what the runtime they come from replaces or frees
/// meanwhile stays alive for the runtime that installs them.
#[derive(Default)]
pub struct LocalDecls {
    /// ID, name and declaration.
    decls: Vec<(u32, Ref<'static, crate::views::Name>, O)>,
    /// ID and name of each registered function.
    registered: Vec<(u32, Ref<'static, crate::views::Name>)>,
    /// ID and name of each function with nothing to install.
    refused: Vec<(u32, Ref<'static, crate::views::Name>)>,
}

// SAFETY: every object it holds is shared between threads (or persistent), and it owns a reference to each.
unsafe impl Send for LocalDecls {}

impl Drop for LocalDecls {
    fn drop(&mut self) {
        for &(_, _, decl) in &self.decls { dec(decl); }
    }
}

impl LocalDecls {
    /// The functions with nothing to install, by their ID and name in the runtime they come from.
    pub fn refused(&self) -> &[(u32, Ref<'static, crate::views::Name>)] { &self.refused }
}

/// A runtime's immutable import directory and function numbering. A runtime over it runs no startup initializers.
pub struct SharedImports<H: Host> {
    functions: SharedFunctions<H>,
    names: crate::load::FunctionIndex,
    reduced: FxHashMap<u32, u32>,
    exported: FxHashMap<u32, u32>,
    inits: FxHashMap<u32, u32>,
    uninitialized: FxHashMap<u32, u32>,
    key: Option<blake3::Hash>,
}

// SAFETY: the function directory's Lean objects are marked shared by `shared_imports`.
unsafe impl<H: Host> Send for SharedImports<H> {}

// SAFETY: `Functions::share_imported` marks reachable Lean objects before making this value.
// The directory never changes after `finish_imports`; lazy signature and primitive caches use OnceLock.
unsafe impl<H: Host> Send for SharedFunctions<H> {}

/// IR function IDs address the imported directory followed by declarations linked during execution.
/// Adding a declaration leaves the much larger imported table in place.
pub struct Functions<H: Host> {
    imported: std::sync::Arc<ImportedFunctions<H>>,
    changed_bits: Box<[u64]>,
    changed: FxHashMap<u32, Box<Fun<H>>>,
    added: Vec<Fun<H>>,
}

impl<H: Host> Functions<H> {
    fn new() -> Self { Self { imported: std::sync::Arc::new(ImportedFunctions { fns: Box::default(), shared_heads: Vec::new() }),
        changed_bits: Box::default(), changed: FxHashMap::default(), added: Vec::new() } }

    /// End the imports: the functions added so far become the imported directory.
    pub(crate) fn finish_imports(&mut self) {
        debug_assert!(self.imported.fns.is_empty());
        let fns = std::mem::take(&mut self.added).into_boxed_slice();
        let shared_heads = fns.iter().enumerate().filter(|(_, fun)| fun.head.as_ref().is_some_and(Head::needs_sharing)).map(|(id, _)| id as u32).collect();
        self.changed.clear();
        self.changed_bits = vec![0u64; fns.len().div_ceil(64)].into_boxed_slice();
        self.imported = std::sync::Arc::new(ImportedFunctions { fns, shared_heads });
    }

    pub fn len(&self) -> usize { self.imported.fns.len() + self.added.len() }
    /// The imported functions are the first this many.
    pub(crate) fn imported_len(&self) -> usize { self.imported.fns.len() }

    #[inline(always)]
    fn is_changed(&self, id: usize) -> bool {
        !self.changed.is_empty() && (self.changed_bits[id >> 6] & (1u64 << (id & 63))) != 0
    }

    /// Give function `id` native code `n`. An imported function of a directory no other runtime shares yet takes it in
    /// the directory itself: loading a library's code then changes no function, and its processes' forks share one
    /// dense array instead of a copy of each function. A shared directory's function takes it as a change of this
    /// runtime's.
    fn set_native(&mut self, id: usize, n: crate::native::NativeFn) {
        if id < self.imported_len() && !self.is_changed(id)
            && let Some(imported) = std::sync::Arc::get_mut(&mut self.imported)
        {
            imported.fns[id].native = Some(n);
            return;
        }
        self[id].native = Some(n);
    }

    /// Give function `id` compiled bytecode `c`, writing directly into the imported directory when unshared so the
    /// zygote keeps `changed` empty across `absorb_learned` and forked lanes share the compiled entry.
    fn set_code(&mut self, id: usize, c: &'static Prog) {
        if id < self.imported_len() && !self.is_changed(id)
            && let Some(imported) = std::sync::Arc::get_mut(&mut self.imported)
        {
            imported.fns[id].code = Some(c);
            return;
        }
        self[id].code = Some(c);
    }
    pub fn is_empty(&self) -> bool { self.imported.fns.is_empty() && self.added.is_empty() }
    pub fn iter(&self) -> impl Iterator<Item = &Fun<H>> {
        (0..self.imported_len()).map(|id| &self[id]).chain(self.added.iter())
    }

    fn share_imported(&self) -> SharedFunctions<H> {
        for &id in &self.imported.shared_heads {
            self.imported.fns[id as usize].head.as_ref().unwrap().mark_shared();
        }
        SharedFunctions(self.imported.clone())
    }

    fn install_shared(&mut self, shared: SharedFunctions<H>) {
        assert_eq!(self.imported_len(), shared.0.fns.len(), "shared function directories differ");
        for (mine, theirs) in self.imported.fns.iter().zip(shared.0.fns.iter()) {
            assert!(crate::name::eq(mine.name, theirs.name), "shared function names differ");
        }
        self.imported = shared.0;
    }

    fn install_shared_empty(&mut self, shared: SharedFunctions<H>) {
        assert!(self.imported.fns.is_empty() && self.added.is_empty(), "shared imports require a fresh runtime");
        self.changed.clear();
        self.changed_bits = vec![0u64; shared.0.fns.len().div_ceil(64)].into_boxed_slice();
        self.imported = shared.0;
    }
}

impl<H: Host> std::ops::Index<usize> for Functions<H> {
    type Output = Fun<H>;
    #[inline]
    fn index(&self, id: usize) -> &Fun<H> {
        let n = self.imported_len();
        if id < n {
            if !self.is_changed(id) {
                &self.imported.fns[id]
            } else {
                self.changed[&(id as u32)].as_ref()
            }
        } else {
            &self.added[id - n]
        }
    }
}

impl<H: Host> std::ops::IndexMut<usize> for Functions<H> {
    #[inline]
    fn index_mut(&mut self, id: usize) -> &mut Fun<H> {
        let n = self.imported_len();
        if id < n {
            self.changed_bits[id >> 6] |= 1u64 << (id & 63);
            self.changed
                .entry(id as u32)
                .or_insert_with(|| Box::new(self.imported.fns[id].clone()))
                .as_mut()
        } else {
            &mut self.added[id - n]
        }
    }
}

/// What the interpreter asks of its host: the meaning of external objects (store handles).
pub trait Host: Sized {
    /// Whether this runtime is building the toolchain from its bootstrap parsers.
    fn is_stage0(&self) -> bool { false }
    /// Whether values returned by host primitives can contain handles local to the current elaboration.
    fn can_hold_local_handles(&self) -> bool;
    /// Native context in which newly allocated mutable cells may retain external handles: where the host keeps it, so
    /// that native code reads the current one ([`crate::native::NativeCtx::cell_context`]).
    fn cell_context(_: &Rt<Self>) -> &usize { &0 }
    /// An owned value that can outlive the current native context, from a borrowed value about to replace `previous`:
    /// the cell's value it retained before, or for a cell emptied by `ST.Ref.take` the value last taken from it, which
    /// may since have been freed (a scalar when there is neither). A host reads `previous` only once it has certified
    /// it itself: its identity alone vouches for nothing.
    fn retain_cell_value(_: &mut Rt<Self>, value: O, _previous: O) -> R<O> { inc(value); Ok(value) }
    fn ext_tag(rt: &mut Rt<Self>, o: O) -> R<usize>;
    /// Field `i` of an external object, as a value the object keeps alive.
    fn ext_proj(rt: &mut Rt<Self>, o: O, i: usize) -> R<O>;
    /// The scalar at `sproj[n, off]` of an external object.
    fn ext_sproj(rt: &mut Rt<Self>, o: O, n: usize, off: usize) -> R<u64>;
    /// The plain Lean value (owned) external object `o` stands for, as a compacted region stores it.
    fn ext_value(_: &mut Rt<Self>, _o: O) -> R<O> { trap("an external object has no plain value") }
    /// The host's state of a task the running one creates now, which runs later on a fiber of its own and starts
    /// from this state ([`Host::switch_task`]'s `into` when it first runs), as its Lean closure starts from what its
    /// creator gave it.
    fn task_context(_: &mut Rt<Self>) -> crate::tasks::HostState { crate::tasks::HostState::default() }
    /// Switch from the running task to the next: the host's state of the running task goes to `out` (unless it
    /// `finished`), and that of the next comes from `into` (for a task that has not run, what
    /// [`Host::task_context`] gave it when it was created). The next runs on the stack whose highest address is
    /// `stack_top` (`None`: the thread's own).
    fn switch_task(_: &mut Rt<Self>, _out: &mut crate::tasks::HostState, _into: &mut crate::tasks::HostState, _finished: bool, _stack_top: Option<usize>) {}
    /// The IR of function `f`, which the runtime does not have, added with [`Rt::add_decl`]: whether it was.
    fn resolve(_: &mut Rt<Self>, _f: u32) -> R<bool> {
        Ok(false)
    }
    /// Bits 40..64 of `Expr.data`, including variable flags and the loose bound variable range.
    fn ext_expr_flags(rt: &mut Rt<Self>, o: O) -> R<u64> {
        Self::ext_sproj(rt, o, 0, 0).map(|data| data & (u64::MAX << 40))
    }
    /// Construct an application on owned expression arguments that include external views.
    fn ext_expr_app(rt: &mut Rt<Self>, f: O, a: O) -> R<O> { rt.expr_app_object(f, a) }
    /// An owned application head, optionally looking through metadata on its spine.
    fn ext_expr_app_fn(rt: &mut Rt<Self>, mut e: O, mdata: bool) -> R<O> {
        loop {
            match rt.expr_tag(e)? {
                5 => e = rt.expr_field(e, 0)?,
                10 if mdata => e = rt.expr_field(e, 1)?,
                _ => { inc(e); return Ok(e); }
            }
        }
    }
    /// The application spine's length, optionally looking through metadata.
    fn ext_expr_app_num_args(rt: &mut Rt<Self>, mut e: O, mdata: bool) -> R<usize> {
        let mut n = 0;
        loop {
            match rt.expr_tag(e)? {
                5 => { e = rt.expr_field(e, 0)?; n += 1; }
                10 if mdata => e = rt.expr_field(e, 1)?,
                _ => return Ok(n),
            }
        }
    }
    /// An `IO` task's action starts (it runs at once, to completion): what the host keeps outside Lean's values on
    /// its behalf is the task's until `task_end`. A scheduled task (`isolated`) has a fresh heartbeat counter;
    /// a synchronous continuation uses the caller's.
    fn task_begin(_: &mut Rt<Self>, _isolated: bool) {}
    /// The task's action has ended.
    fn task_end(_: &mut Rt<Self>) {}
    /// The `IO` result `r` a primitive returns to Lean code, as the host has it: the host may make it an error the
    /// primitive's native code left to raise.
    #[inline(always)]
    fn est_return<T>(_: &mut Rt<Self>, r: Obj<crate::view::IoResult<T>>) -> R<Obj<crate::view::IoResult<T>>> { Ok(r) }
    /// What Lean code writes to the process's standard output (`fd` 1) or error (2).
    fn console(rt: &mut Rt<Self>, fd: i32, b: &[u8]) -> std::io::Result<()> {
        crate::prims::io::write_process(rt, fd, b)
    }
}

/// Primitives by the text of their name, as `name_string` prints it, found from a name object without building the
/// text: keyed by a hash of its bytes. Collision checks walk components from the end.
struct ByText<H: Host>(FxHashMap<u64, Vec<(Box<str>, Prim<H>, Own)>>);

impl<H: Host> ByText<H> {
    fn insert(&mut self, s: &str, f: Prim<H>, own: Own) {
        let v = self.0.entry(hash_bytes(s.bytes())).or_default();
        v.retain(|e| &*e.0 != s);
        v.push((s.into(), f, own));
    }

    /// The registered names.
    fn names(&self) -> impl Iterator<Item = &str> {
        self.0.values().flatten().map(|e| &*e.0)
    }

    /// The primitive named `n`, whose `text_hash` is `h`.
    fn get(&self, h: u64, n: Ref<'_, crate::views::Name>) -> Option<(Prim<H>, Own)> {
        let v = self.0.get(&h)?;
        v.iter()
            .find(|e| {
                let mut s = e.0.bytes().rev();
                let mut eq = true;
                rev_text(n, |b| eq &= s.next() == Some(b));
                eq && s.next().is_none()
            })
            .map(|e| (e.1, e.2))
    }
}

/// Name `n`, which the caller lends.
pub(crate) fn name_of<'a>(n: O) -> Ref<'a, crate::views::Name> {
    // SAFETY: the callers pass the names of functions and declarations, which they borrow.
    unsafe { Ref::from_raw(n).cast() }
}

/// The text of a name's last component as `name_string` prints it: a string's bytes, or a number in decimal (one too
/// large for a word printed as `u64::MAX`).
fn component<'d>(n: NameView<'d>, digits: &'d mut [u8; 20]) -> &'d [u8] {
    match n {
        NameView::Str(s) => s.str().bytes(),
        NameView::Num(m) => {
            let mut k = m.i().small().map_or(u64::MAX, |k| k as u64);
            let mut first = digits.len();
            loop {
                first -= 1;
                digits[first] = b'0' + (k % 10) as u8;
                k /= 10;
                if k == 0 { break; }
            }
            &digits[first..]
        }
        NameView::Anonymous => &[],
    }
}

/// The name a component extends, unless `n` is anonymous.
fn prefix(n: NameView<'_>) -> Option<Ref<'_, crate::views::Name>> {
    match n {
        NameView::Str(s) => Some(s.pre()),
        NameView::Num(m) => Some(m.pre()),
        NameView::Anonymous => None,
    }
}

/// The bytes of `name_string(n)` (but `[anonymous]`), last first.
fn rev_text(mut n: Ref<'_, crate::views::Name>, mut f: impl FnMut(u8)) {
    let (mut first, mut digits) = (true, [0u8; 20]);
    while let Some(pre) = prefix(n.view()) {
        if !first {
            f(b'.');
        }
        first = false;
        component(n.view(), &mut digits).iter().rev().for_each(|&b| f(b));
        n = pre;
    }
}

fn hash_bytes(bytes: impl Iterator<Item = u8>) -> u64 {
    bytes.fold(0xcbf29ce484222325, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3))
}

/// `hash_bytes` of the text of `n`'s last component (a number in decimal), as [`text_hashes`] reads it.
fn component_hash(n: Ref<'_, crate::views::Name>) -> u64 {
    hash_bytes(component(n.view(), &mut [0u8; 20]).iter().copied())
}

/// Hash each prefix in one forward pass. The scratch entries stay in deepest-first order so
/// specialization resolution can prefer the nearest registered ancestor.
fn text_hashes(n: Ref<'_, crate::views::Name>, prefixes: &mut Vec<(O, u64)>) -> u64 {
    prefixes.clear();
    let mut at = n;
    while let Some(pre) = prefix(at.view()) {
        prefixes.push((at.addr() as O, 0));
        at = pre;
    }
    let (mut h, mut digits) = (0xcbf29ce484222325u64, [0u8; 20]);
    for (i, (name, hash)) in prefixes.iter_mut().rev().enumerate() {
        if i != 0 { h = (h ^ b'.' as u64).wrapping_mul(0x100000001b3); }
        for &b in component(name_of(*name).view(), &mut digits) {
            h = (h ^ b as u64).wrapping_mul(0x100000001b3);
        }
        *hash = h;
    }
    h
}

/// The text of `n`'s last component and the name it extends, when it is a string component.
fn str_part<'a>(n: Ref<'a, crate::views::Name>) -> Option<(&'a [u8], Ref<'a, crate::views::Name>)> {
    match n.view() {
        NameView::Str(s) => Some((s.str().bytes(), s.pre())),
        _ => None,
    }
}

fn core_builtin(n: Ref<'_, crate::views::Name>) -> Option<Bi> {
    let (last, mut at) = str_part(n)?;
    // Components `parts` from `at` outwards, then what they extend.
    let strip = |mut at, parts: &[&str]| {
        for part in parts {
            let (c, pre) = str_part(at)?;
            if c != part.as_bytes() { return None; }
            at = pre;
        }
        Some(at)
    };
    let anonymous = |at: Ref<'_, crate::views::Name>| matches!(at.view(), NameView::Anonymous);
    if last == b"_redArg" {
        let at = strip(n, &["_redArg", "loop", "insertIdx", "Array"])?;
        let NameView::Num(m) = at.view() else { return None };
        if m.i().small() != Some(0) { return None; }
        let at = strip(m.pre(), &["Basic", "Array", "Data", "Init", "_private"])?;
        return anonymous(at).then_some(Bi::ArrayInsert);
    }
    let (bi, parents): (_, &[&str]) = match last {
        b"strCore" => (Bi::JsonString, &["Parser", "Json", "Lean"]),
        b"cmp" => (Bi::NameLexCmp, &["Name", "Lean"]),
        b"lt" => (Bi::NameLexLt, &["Name", "Lean"]),
        b"_override" => (Bi::ExprApp, &["app", "Expr", "Lean"]),
        b"cleanupAnnotations" => (Bi::ExprCleanup, &["Expr", "Lean"]),
        b"hasFVar" => (Bi::ExprHas { shift: 40, width: 1 }, &["Expr", "Lean"]),
        b"hasExprMVar" => (Bi::ExprHas { shift: 41, width: 1 }, &["Expr", "Lean"]),
        b"hasLevelMVar" => (Bi::ExprHas { shift: 42, width: 1 }, &["Expr", "Lean"]),
        b"hasMVar" => (Bi::ExprHas { shift: 41, width: 2 }, &["Expr", "Lean"]),
        b"hasLevelParam" => (Bi::ExprHas { shift: 43, width: 1 }, &["Expr", "Lean"]),
        b"hasLooseBVars" => (Bi::ExprHas { shift: 44, width: 20 }, &["Expr", "Lean"]),
        b"isBVar" => (Bi::ExprIs(0), &["Expr", "Lean"]),
        b"isFVar" => (Bi::ExprIs(1), &["Expr", "Lean"]),
        b"isMVar" => (Bi::ExprIs(2), &["Expr", "Lean"]),
        b"isSort" => (Bi::ExprIs(3), &["Expr", "Lean"]),
        b"isConst" => (Bi::ExprIs(4), &["Expr", "Lean"]),
        b"isApp" => (Bi::ExprIs(5), &["Expr", "Lean"]),
        b"isLambda" => (Bi::ExprIs(6), &["Expr", "Lean"]),
        b"isForall" => (Bi::ExprIs(7), &["Expr", "Lean"]),
        b"isLet" => (Bi::ExprIs(8), &["Expr", "Lean"]),
        b"isLit" => (Bi::ExprIs(9), &["Expr", "Lean"]),
        b"isMData" => (Bi::ExprIs(10), &["Expr", "Lean"]),
        b"isProj" => (Bi::ExprIs(11), &["Expr", "Lean"]),
        b"isAtomic" => (Bi::ExprIsAtomic, &["Expr", "Lean"]),
        b"isAppOf" => (Bi::ExprIsAppOf, &["Expr", "Lean"]),
        b"getAppFn" => (Bi::ExprAppFn { mdata: false }, &["Expr", "Lean"]),
        b"getAppFn'" => (Bi::ExprAppFn { mdata: true }, &["Expr", "Lean"]),
        b"getAppNumArgs" => (Bi::ExprAppNumArgs { mdata: false }, &["Expr", "Lean"]),
        b"getAppNumArgs'" => (Bi::ExprAppNumArgs { mdata: true }, &["Expr", "Lean"]),
        b"hash" => {
            match str_part(at)?.0 {
                b"Expr" => (Bi::ExprHash, &["Expr", "Lean"]),
                b"ExprStructEq" => (Bi::ExprHash, &["ExprStructEq", "Lean"]),
                _ => return None,
            }
        },
        _ => return None,
    };
    at = strip(at, parents)?;
    anonymous(at).then_some(bi)
}

/// The id of a function the host calls that is not loaded.
pub(crate) const UNRESOLVED: u32 = u32::MAX;

pub struct Rt<H: Host> {
    pub fns: Functions<H>,
    /// Typed primitives whose signatures disagree with the declarations added since [`Rt::refuse_signature_errors`].
    signature_errors: Vec<String>,
    /// The functions of [`crate::calls::CALLS`], by index: each one's id here, or [`UNRESOLVED`] ([`Rt::resolve_calls`]).
    pub(crate) calls: Vec<u32>,
    by_name: hashbrown::HashMap<NameKey, u32, rustc_hash::FxBuildHasher>,
    /// The names the process this one was forked from registered ([`Rt::begin_learning`]), read here and never written:
    /// a forked lane registers into `by_name`, a table of its own, so that it copies none of the inherited table's
    /// pages.
    inherited_by_name: hashbrown::HashMap<NameKey, u32, rustc_hash::FxBuildHasher>,
    pub(crate) imported_names: crate::load::FunctionIndex,
    name_prefixes: Vec<(O, u64)>,
    /// The hashes (`hash_bytes`) of every dot-separated suffix of the registered primitives', overrides' and
    /// specialized overrides' names: a name whose last component's text is none of them is none of theirs, nor is a
    /// specialization of one unless the name before its `_at_`/`spec_` component ends in one.
    registered_suffixes: rustc_hash::FxHashSet<u64>,
    prims: ByText<H>,
    overrides: ByText<H>,
    /// Overrides of a function together with its specializations (`f._at_.g.spec_i`, their `_redArg` variants).
    specialized: ByText<H>,
    /// Original reduced bodies behind full-arity overrides, without the adapter back to the override.
    pub(crate) reduced_original: FxHashMap<u32, u32>,
    pub(crate) exported_original: FxHashMap<u32, u32>,
    /// Initializers: a nullary declaration's value is computed by the `IO` action of its `[init]` function.
    pub inits: FxHashMap<u32, u32>,
    /// The regular `[init]` initializers of declarations whose module's initialization waits for an import
    /// ([`Rt::run_pending_init`]): until then, reading the declaration fails, as stock's interpreter refuses an
    /// uninitialized `[init]` declaration.
    pub uninitialized: FxHashMap<u32, u32>,
    pub(crate) stack: Stack,
    /// By function id, how a call from IR runs it, once known.
    entry: Vec<Entry<H>>,
    pub host: H,
    /// The externs a primitive implements that the functions run so far call (Lean's `@[extern]` declarations, by
    /// function id), as a compiled program's code references them.
    pub externs_reached: rustc_hash::FxHashSet<u32>,
    pub trace: bool,
    /// Check each function's ownership discipline ([`crate::ownership::check`]) before it first runs interpreted.
    pub check_ownership: bool,
    /// Print every frame of a trap's context to stderr.
    pub trace_frames: bool,
    /// A sampling profile of the IR functions running, when set.
    pub profile: Option<Profile>,
    pub meter: Option<RunMeter>,
    pub categories: Option<CategoryProfile>,
    /// The bodies calls of a function run inline (`None` for one called normally), on first use.
    inline_bodies: FxHashMap<u32, Option<Rc<Code>>>,
    /// Name-based builtin classification for primitives, cached lazily on first bytecode compile.
    primitive_builtins: std::cell::RefCell<FxHashMap<u32, Option<Bi>>>,
    /// The IR functions running, innermost last, for the context of a trap.
    pub frames: Vec<u32>,
    /// The live stack at a trap's origin, retained while calls unwind.
    trapped_frames: Vec<u32>,
    /// The number of `[init]` initializers running (`IO.initializing`).
    pub initializing: u32,
    /// The declarations with initializers (`IO Unit` ones and those giving a declaration's value), in the order stock
    /// Lean runs them.
    pub init_order: Vec<u32>,
    /// Where each of the imported initializers [`crate::load::load`] listed in `init_order` comes from, in its order:
    /// its image's index and whether it is a regular `[init]` (not `[builtin_init]`). The host takes it with the
    /// order, to run the initializers of the images a program imports and keep the others for an import at run time.
    pub init_origins: Vec<(usize, bool)>,
    /// Open files and child processes.
    pub io: crate::prims::io::Io,
    /// The task manager.
    pub tasks: crate::tasks::Tasks,
    /// Results from other threads waiting to be published on this runtime.
    pub(crate) background_tasks: Vec<crate::tasks::Completion<H>>,
    /// Native code, once loaded.
    pub(crate) native: Option<Box<crate::native::State>>,
    /// Prepared code kept across runs ([`Rt::open_prepared`]).
    pub(crate) prepared: Option<Box<crate::prepared::Store>>,
    /// The value last taken from each converted cell (an escaped or shared one, `ST.Ref.take`), unowned, by the cell's
    /// address: the cell's next write offers it to the host as the value it replaces ([`Host::retain_cell_value`]).
    pub(crate) taken: rustc_hash::FxHashMap<usize, O>,
    /// What this forked process learns for its parent ([`crate::learned`]).
    pub(crate) learning: Option<Box<crate::learned::Learning>>,
    /// The key of the function directory the imports were numbered by, when they come from or go to the directory
    /// cache: runs under the same key number every imported function alike.
    pub(crate) directory_key: Option<blake3::Hash>,
}

impl<H: Host> Rt<H> {
    pub fn new(host: H) -> Self {
        Rt { name_prefixes: Vec::new(), registered_suffixes: Default::default(), fns: Functions::new(), signature_errors: Vec::new(), calls: Vec::new(), imported_names: Default::default(), by_name: Default::default(), inherited_by_name: Default::default(), prims: ByText(FxHashMap::default()), overrides: ByText(FxHashMap::default()), specialized: ByText(FxHashMap::default()), reduced_original: FxHashMap::default(), exported_original: FxHashMap::default(), inits: FxHashMap::default(), uninitialized: FxHashMap::default(), stack: Stack::new(), entry: Vec::new(), host, externs_reached: Default::default(), trace: false, check_ownership: false, trace_frames: false, profile: None, meter: None, categories: None, inline_bodies: FxHashMap::default(), primitive_builtins: Default::default(), frames: Vec::new(), trapped_frames: Vec::new(), initializing: 0, init_order: Vec::new(), init_origins: Vec::new(), io: Default::default(), tasks: crate::tasks::Tasks::new(), background_tasks: Vec::new(), native: None, prepared: None, taken: Default::default(), learning: None, directory_key: None }
    }

    /// Replace the temporary cold-load name hash map with a compact imported `FunctionIndex` and trim slack.
    pub(crate) fn compact_imported_index(&mut self, saved_names: Option<crate::load::FunctionIndex>) {
        self.imported_names = saved_names.unwrap_or_else(|| crate::load::FunctionIndex::new_prefix(&self.fns, self.fns.imported_len()));
        self.by_name = Default::default();
        self.entry.shrink_to_fit();
    }

    /// Share the immutable import directory with a runtime loaded from the same images.
    pub fn shared_functions(&self) -> SharedFunctions<H> { self.fns.share_imported() }

    /// The imported functions have the same IDs in every runtime using this directory.
    pub fn imported_function_count(&self) -> usize { self.fns.imported_len() }

    /// The functions this runtime has beyond its imports, and its replacements of imported ones, for another runtime
    /// of this process ([`Rt::install_local_decls`]): each one's ID here, name and current declaration, the
    /// declarations marked shared between threads. A function this runtime registers (a host primitive known by name)
    /// is installed by name. One with neither a declaration nor a registration (a name referenced only, or a head given
    /// decoded) has nothing to install: [`LocalDecls::refused`] lists them.
    pub fn local_decls(&self) -> LocalDecls {
        let imported = self.fns.imported_len();
        let mut local = LocalDecls::default();
        let mut changed_ids: Vec<u32> = self.fns.changed.keys().copied().collect();
        changed_ids.sort_unstable();
        for id in changed_ids.into_iter().map(|i| i as usize).chain(imported..self.fns.len()) {
            let f = &self.fns[id];
            if id < imported {
                let Some(changed) = self.fns.changed.get(&(id as u32)).map(Box::as_ref) else { continue };
                let source = |f: &Fun<H>| f.head.as_ref().map(|h| h.source() as usize);
                if source(changed) == source(&self.fns.imported.fns[id]) { continue; }
            }
            match f.head.as_ref().map(|h| h.source()) {
                Some(decl) if !is_scalar(decl) => {
                    // Shared between threads before the reference the packet takes, so that its counts are atomic.
                    crate::obj::mark_mt(decl);
                    inc(decl);
                    local.decls.push((id as u32, f.name, decl));
                }
                _ if matches!(f.kind, Kind::Prim(..)) => local.registered.push((id as u32, f.name)),
                _ => local.refused.push((id as u32, f.name)),
            }
        }
        local
    }

    /// Install another runtime's [`Rt::local_decls`] here, over the same imports: each declaration under its name,
    /// replacing what the name had, and each registered function by its name. The ID here of each function installed,
    /// by its ID there; a refused one has none. IDs differ between runtimes beyond the imports, since a function gets
    /// the next ID when a runtime first refers to its name.
    pub fn install_local_decls(&mut self, local: &LocalDecls) -> FxHashMap<u32, u32> {
        let mut ids = FxHashMap::default();
        for &(id, name, decl) in &local.decls {
            self.replace_decl(decl);
            ids.insert(id, self.fun_id_of(name));
        }
        for &(id, name) in &local.registered {
            ids.insert(id, self.fun_id_of(name));
        }
        ids
    }

    /// Share the already linked import directory with another runtime in this process.
    pub fn shared_imports(&self) -> SharedImports<H> {
        let imported = self.fns.imported_len() as u32;
        let only_imported = |(name, target): (&u32, &u32)| *name < imported && *target < imported;
        SharedImports {
            functions: self.fns.share_imported(),
            names: if self.imported_names.is_empty() {
                crate::load::FunctionIndex::new_prefix(&self.fns, imported as usize)
            } else { self.imported_names.clone() },
            reduced: self.reduced_original.iter().filter(|entry| only_imported(*entry)).map(|(&a, &b)| (a, b)).collect(),
            exported: self.exported_original.iter().filter(|entry| only_imported(*entry)).map(|(&a, &b)| (a, b)).collect(),
            inits: self.inits.iter().filter(|entry| only_imported(*entry)).map(|(&a, &b)| (a, b)).collect(),
            uninitialized: self.uninitialized.iter().filter(|entry| only_imported(*entry)).map(|(&a, &b)| (a, b)).collect(),
            key: self.directory_key,
        }
    }

    /// Install a linked directory without decoding its image declarations again.
    pub(crate) fn install_shared_imports(&mut self, shared: SharedImports<H>) {
        assert!(self.entry.is_empty(), "shared imports require a fresh runtime");
        self.entry.resize_with(shared.functions.0.fns.len(), || Entry::Slow);
        self.fns.install_shared_empty(shared.functions);
        self.imported_names = shared.names;
        self.reduced_original = shared.reduced;
        self.exported_original = shared.exported;
        self.inits = shared.inits;
        self.uninitialized = shared.uninitialized;
        self.directory_key = shared.key;
    }

    /// Keep local function changes while replacing the import base with the shared directory.
    pub fn install_shared_functions(&mut self, shared: SharedFunctions<H>) {
        self.fns.install_shared(shared);
    }

    /// Take the imported constants' process-wide initialized values for another runtime.
    pub fn initialized_constants(&self) -> InitializedConstants {
        let imported = self.fns.imported_len();
        let values = self.entry[..imported].iter().enumerate().filter_map(|(id, entry)| {
            let value = match *entry {
                Entry::Const(value) => {
                    let head = self.fns[id].head.as_ref().expect("an initialized constant's declaration");
                    if head.ret.is_obj() && !is_scalar(value as O) {
                        assert!(unsafe { is_persistent(value as O) }, "an initialized constant must be persistent");
                    }
                    InitializedValue::Persistent(value)
                }
                Entry::ConstShared(value) => {
                    assert!(unsafe { is_mt(value as O) }, "a shared initialized constant must be thread-safe");
                    InitializedValue::Shared(value)
                }
                _ => return None,
            };
            Some((id as u32, self.fns[id].name.addr(), value))
        }).collect();
        InitializedConstants { imported, directory_key: self.directory_key.clone(), values }
    }

    /// Reuse initialized import values after verifying that the imported functions have the same IDs.
    pub fn install_initialized_constants(&mut self, initialized: InitializedConstants) {
        assert_eq!(self.fns.imported_len(), initialized.imported, "compiler imports differ");
        assert_eq!(self.directory_key, initialized.directory_key, "compiler function directory differs");
        for (id, name, value) in initialized.values {
            assert_eq!(self.fns[id as usize].name.addr(), name, "compiler function numbering differs");
            self.entry[id as usize] = match value {
                InitializedValue::Persistent(value) => Entry::Const(value),
                InitializedValue::Shared(value) => Entry::ConstShared(value),
            };
        }
        self.init_order.clear();
        self.init_origins.clear();
    }

    #[inline]
    fn meter_switch(&mut self, kind: u8) -> u8 {
        self.meter.as_mut().map_or(0, |m| m.switch(kind))
    }

    /// Register the primitive implementing the extern `name` (Lean's C runtime), before the IR is added.
    pub fn prim(&mut self, name: &str, f: Prim<H>, own: Own) {
        assert!(self.fns.is_empty(), "primitive {name} registered after the IR");
        self.register_suffixes(name);
        self.prims.insert(name, f, own);
    }

    fn register_suffixes(&mut self, name: &str) {
        self.registered_suffixes.insert(hash_bytes(name.bytes()));
        for (i, _) in name.match_indices('.') {
            self.registered_suffixes.insert(hash_bytes(name[i + 1..].bytes()));
        }
    }

    /// Whether `name` can be a registered primitive, override or specialization of one (`registered_suffixes`), so
    /// that most names skip hashing their whole text.
    fn may_be_registered(&self, name: Ref<'_, crate::views::Name>) -> bool {
        let registered = |n: Ref<'_, crate::views::Name>| {
            matches!(n.view(), NameView::Anonymous) || self.registered_suffixes.contains(&component_hash(n))
        };
        if registered(name) {
            return true;
        }
        let mut n = name;
        while let Some(pre) = prefix(n.view()) {
            if let Some((c, parent)) = str_part(n) && (c == b"_at_" || c.starts_with(b"spec_")) && registered(parent) {
                return true;
            }
            n = pre;
        }
        false
    }

    /// Replace the function `name`, whatever its IR, by a primitive (the host's boundary), before the IR
    /// is added. With [`Own::Borrow`] the interpreter releases the owned arguments after the primitive returns, so a
    /// primitive that runs the replaced IR for arguments it does not serve does so with [`Rt::fallback`]: a plain
    /// `call_ir` lets the IR consume them too, a double release.
    pub fn over(&mut self, name: &str, f: Prim<H>, own: Own) {
        assert!(self.fns.is_empty(), "override {name} registered after the IR");
        self.register_suffixes(name);
        self.overrides.insert(name, f, own);
    }

    /// Replace the function `name` by a typed primitive, whose signature [`Rt::add_decl`] checks against the IR
    /// declaration, before the IR is added.
    pub fn over_typed(&mut self, name: &str, f: crate::typed::Typed<H>) {
        assert!(self.fns.is_empty(), "override {name} registered after the IR");
        self.register_suffixes(name);
        self.overrides.insert(name, f.imp, Own::Typed(f.sig));
    }

    /// Replace the function of generated signature `S` by primitive `f`, before the IR is added.
    pub fn over_sig<S: crate::typed::Signature>(&mut self, f: crate::typed::SigFn<H, S>) {
        self.over_typed(S::NAME, f.typed());
    }

    /// Replace the function `name` and each of its specializations by a primitive, before the IR is added. The
    /// primitive sees the arguments of whichever variant was called (its declaration's parameters), taking them as
    /// `own` says, and runs that variant's IR for the arguments it does not serve: through [`Rt::fallback`] with
    /// [`Own::Borrow`], through [`Rt::fallback_given`] with [`Own::Decl`].
    pub fn over_specialized(&mut self, name: &str, f: Prim<H>, own: Own) {
        assert!(self.fns.is_empty(), "override {name} registered after the IR");
        self.register_suffixes(name);
        self.specialized.insert(name, f, own);
    }

    /// The names registered as primitives and overrides ([`Rt::prim`], [`Rt::over`], [`Rt::over_typed`],
    /// [`Rt::over_specialized`]) that no loaded function has: a registration that binds nothing. A specialized
    /// override binds the function of its name or a specialization named under it.
    pub fn unbound_registrations(&self) -> Vec<&str> {
        let loaded: Vec<String> = self.fns.iter().map(|f| f.name.to_string()).collect();
        let exact: rustc_hash::FxHashSet<&str> = loaded.iter().map(String::as_str).collect();
        let mut out: Vec<&str> = [&self.prims, &self.overrides].into_iter().flat_map(|t| t.names()).filter(|n| !exact.contains(n))
            .chain(self.specialized.names().filter(|n| !exact.contains(n) && !loaded.iter().any(|f| f.strip_prefix(*n).is_some_and(|r| r.starts_with('.')))))
            .collect();
        out.sort_unstable();
        out
    }

    /// The names registered as primitives and overrides, sorted.
    pub fn registered_names(&self) -> Vec<&str> {
        let mut out: Vec<&str> = [&self.prims, &self.overrides, &self.specialized].into_iter().flat_map(|t| t.names()).collect();
        out.sort_unstable();
        out
    }

    /// The override of function `name`: its own, or that of the function it specializes.
    fn override_of(&self, name: Ref<'_, crate::views::Name>, h: u64) -> Option<(Prim<H>, Own)> {
        if let Some(o) = self.overrides.get(h, name).or_else(|| self.specialized.get(h, name)) {
            return Some(o);
        }
        // A specialization can name several enclosing specializations. Prefer the narrowest
        // registered seam, including the owner just before its `spec_i` suffix.
        for (i, &(n, _)) in self.name_prefixes.iter().enumerate() {
            if let Some((component, _)) = str_part(name_of(n)) && (component == b"_at_" || component.starts_with(b"spec_")) {
                let (parent, hash) = self.name_prefixes.get(i + 1).copied()
                    .unwrap_or((bx(0), 0xcbf29ce484222325));
                if let Some(o) = self.specialized.get(hash, name_of(parent)) { return Some(o); }
            }
        }
        None
    }

    /// The arguments `args`, as function `f` takes them, that are not erased: what a function of `f`'s relevant
    /// parameters takes (an extern's `@[export]` implementation, as stock's `emitSimpleExternalCall` passes them; a
    /// `_redArg` variant).
    fn relevant_args(&self, f: u32, args: &[u64]) -> Vec<u64> {
        let h = self.fns[f as usize].head.as_ref().expect("a declared signature");
        h.params.iter().zip(args).filter_map(|(p, &a)| (p.ty != Ty::Erased).then_some(a)).collect()
    }

    /// Release the arguments `args` of the running function that its declaration takes owned: what a primitive of
    /// [`Own::Decl`] does with those it neither keeps nor passes on.
    pub fn release_given(&self, args: &[u64]) {
        self.release_owned(self.current(), args);
    }

    /// Release the arguments `args` of function `f` that its declaration takes owned.
    fn release_owned(&self, f: u32, args: &[u64]) {
        if let Some(h) = &self.fns[f as usize].head {
            for (p, &a) in h.params.iter().zip(args) {
                if !p.borrow && p.ty.is_obj() {
                    dec(a as O);
                }
            }
        }
    }

    /// Run the original Lean implementation on the borrowed arguments received by an override.
    pub fn fallback(&mut self, args: &[u64]) -> R<u64> {
        self.fallback_passing(args, false)
    }

    /// [`Rt::fallback`] with the arguments as the running function's declaration takes them: those it takes owned
    /// are given.
    pub fn fallback_given(&mut self, args: &[u64]) -> R<u64> {
        self.fallback_passing(args, true)
    }

    fn fallback_passing(&mut self, args: &[u64], given: bool) -> R<u64> {
        let mut f = self.current();
        if let Some(&imp) = self.exported_original.get(&f) {
            let args = self.relevant_args(f, args);
            return if given { self.call(imp, &args) } else { self.call_borrowing(imp, &args) };
        }
        let reduced;
        let args = if let Some(&r) = self.reduced_original.get(&f) {
            reduced = self.relevant_args(f, args);
            f = r;
            reduced.as_slice()
        } else { args };
        if !given && let Some(h) = &self.fns[f as usize].head {
            for (p, &a) in h.params.iter().zip(args) {
                if p.ty.is_obj() && !p.borrow {
                    inc(a as O);
                }
            }
        }
        self.call_ir(f, args)
    }

    /// Send the `_redArg` variants of replaced functions to the replacements (after the IR is added).
    pub fn link_reduced(&mut self) {
        for f in 0..self.fns.len() {
            if !matches!(self.fns[f].kind, Kind::Prim(..)) || self.fns[f].head.is_none() {
                continue;
            }
            let red = crate::name::mk_str(self.fns[f].name.to_owned(), "_redArg");
            if let Some(r) = self.find_name(red.borrow())
                && self.fns[r as usize].head.is_some()
                && !matches!(self.fns[r as usize].kind, Kind::Prim(..))
            {
                self.fns[r as usize].kind = Kind::Expand(f as u32);
                self.entry[r as usize] = Entry::Slow;
                self.reduced_original.insert(f as u32, r);
            }
        }
    }

    /// Run the IR of `f` when it is an extern implemented in Lean (`@[export sym]` on `imp`).
    pub fn export(&mut self, f: u32, imp: u32) {
        if matches!(self.fns[f as usize].kind, Kind::Missing) {
            self.fns[f as usize].kind = Kind::Alias(imp);
        } else if self.fns[f as usize].host {
            self.exported_original.entry(f).or_insert(imp);
        }
    }

    /// Add an IR declaration (a `Lean.IR.Decl` object of a loaded image).
    pub fn add_decl(&mut self, d: O) {
        let name = unsafe { ctor_get(d, 0) };
        let id = self.fun_id(name);
        if self.fns[id as usize].head.is_some() {
            return;
        }
        let f = &mut self.fns[id as usize];
        // `fun_id` resolves the registered implementation even before a declaration is available.
        // Runtime primitives apply to externs; host replacements apply to both externs and IR.
        if !f.host && unsafe { tag(d) } == 0 { f.kind = Kind::Ir; }
        f.head = Some(unsafe { if is_persistent(d) { Head::from_image(d) } else { Head::new(d) } });
        if let Kind::Prim(_, Own::Typed(sig)) = f.kind
            && let Err(e) = sig.check(f.head.as_ref().unwrap())
        {
            self.signature_errors.push(format!("primitive {}: {e}", name_of(name).to_string()));
        }
        self.native_for_added(id, d);
        self.learn_decl(id, d);
    }

    /// Install `d` (a `Lean.IR.Decl`) in place of the declaration of the same name, its decoded code and constant
    /// value dropped: Lean code compiled another declaration under a name it reuses (`#eval`'s `_eval`).
    pub fn replace_decl(&mut self, d: O) {
        let id = self.fun_id(unsafe { ctor_get(d, 0) });
        let f = &mut self.fns[id as usize];
        f.head = None;
        f.code = None;
        let native = f.native.take().is_some();
        self.entry[id as usize] = Entry::Slow;
        self.inline_bodies.remove(&id);
        self.primitive_builtins.borrow_mut().remove(&id);
        self.add_decl(d);
        self.refuse_signature_errors();
        if native { self.link_native(); }
    }

    /// Run `f` from native code `n` (compiled from its declaration), which takes parameters or not.
    pub(crate) fn set_native(&mut self, f: u32, n: crate::native::NativeFn, params: bool) {
        let fun = &self.fns[f as usize];
        // A function the host replaces is reached through its replacement, never its compiled body.
        assert!(matches!(fun.kind, Kind::Ir) && !fun.host, "native code for {}, which the host replaces", fun.name.to_string());
        self.fns.set_native(f as usize, n);
        if params {
            self.entry[f as usize] = Entry::Native(n);
        }
    }

    /// Call `f` from native code, as the interpreter's `invoke` calls a primitive whose entry is resolved.
    #[inline]
    pub(crate) fn call_from_native(&mut self, f: u32, args: &[u64]) -> R<u64> {
        #[cfg(not(feature = "rc-check"))]
        if let Entry::Prim(pf, mut owned) = self.entry[f as usize]
            && !self.trace && self.profile.is_none()
        {
            self.frames.push(f);
            let result = if self.meter.is_none() {
                pf(self, args)
            } else {
                self.call_metered_native_primitive(f, pf, args)
            };
            while owned != 0 {
                dec(args[owned.trailing_zeros() as usize] as O);
                owned &= owned - 1;
            }
            let r = result?;
            self.frames.pop();
            return Ok(r);
        }
        self.call(f, args)
    }

    #[cfg(not(feature = "rc-check"))]
    #[cold]
    #[inline(never)]
    fn call_metered_native_primitive(&mut self, f: u32, primitive: Prim<H>, args: &[u64]) -> R<u64> {
        let metered = self.meter_switch(if self.fns[f as usize].host { 2 } else { 1 });
        let result = primitive(self, args);
        self.meter_switch(metered);
        result
    }

    /// Whether `f`'s value is computed and cached (a constant).
    pub(crate) fn is_constant(&self, f: u32) -> bool {
        matches!(self.entry[f as usize], Entry::Const(_) | Entry::ConstShared(_))
    }

    /// A locally added or replaced constant whose value this runtime has already computed.
    pub fn has_local_constant_value(&self, f: u32) -> bool {
        let id = f as usize;
        self.is_constant(f) && (id >= self.fns.imported_len() || self.fns.is_changed(id))
    }

    /// A closure of `g` with the owned arguments `args` (the IR's `pap`).
    pub(crate) fn partial_application(&mut self, g: u32, args: &[u64]) -> R<u64> {
        // A function whose IR the runtime lacks is the host's to resolve, as for a call.
        let arity = match self.arity(g) {
            Some(arity) => arity,
            None => {
                H::resolve(self, g)?;
                self.arity(g).ok_or_else(|| Trap(format!("partial application of {} without a declaration", self.name_of(g))))?
            }
        };
        unsafe {
            let c = alloc_closure(g as usize, arity as u16, args.len() as u16);
            std::ptr::copy_nonoverlapping(args.as_ptr(), closure_args(c).cast(), args.len());
            Ok(c as u64)
        }
    }

    /// [`Rt::fun_id_of`] of a raw name.
    pub fn fun_id(&mut self, name: O) -> u32 {
        self.fun_id_of(name_of(name))
    }

    /// The id of the function named `name`, registering the name if it is new: the runtime keeps it for good, so it
    /// becomes persistent.
    pub fn fun_id_of(&mut self, name: Ref<'_, crate::views::Name>) -> u32 {
        if let Some(i) = self.find_name(name) { return i; }
        let name = name.lasting();
        let i = self.fns.len() as u32;
        let (kind, host) = self.registered_kind(name);
        self.install_head(name, None, kind, host);
        self.by_name.insert(NameKey(name.raw()), i);
        i
    }

    /// The address of the C function an `extern` declaration `f` names, when a loaded native library defines it.
    fn foreign_address(&self, f: u32) -> Option<usize> {
        let ext = self.fns[f as usize].head.as_ref()?.ext.clone()?;
        ext.iter().find_map(|sym| {
            let sym = std::ffi::CString::new(sym.as_str()).ok()?;
            let p = unsafe { libc::dlsym(libc::RTLD_DEFAULT, sym.as_ptr()) };
            (!p.is_null()).then_some(p as usize)
        })
    }

    /// Call the C function at `p` that `extern` declaration `f` names, as stock's `emitSimpleExternalCall` does: with
    /// the arguments of its relevant parameters (erased ones are dropped), scalars unboxed and objects owned or borrowed
    /// as the declaration has them, through Lean's C ABI. Lean code the C function applies (`lean_apply_n`) or calls
    /// (`@[export]` declarations) runs on this runtime ([`crate::capi::Current`]); a trap there is the call's.
    fn call_foreign(&mut self, f: u32, p: usize, args: &[u64]) -> R<u64> {
        let (passed, ret) = {
            let head = self.fns[f as usize].head.as_ref().expect("a foreign extern's signature");
            let unsupported = |t: &Ty| matches!(t, Ty::Float | Ty::Float32 | Ty::Struct | Ty::Union);
            if head.params.iter().any(|p| unsupported(&p.ty)) || unsupported(&head.ret) {
                return trap(format!("C extern {} with a floating-point or structure type", self.fns[f as usize].name.to_string()));
            }
            let passed: Vec<u64> = head.params.iter().zip(args).filter(|(p, _)| !matches!(p.ty, Ty::Erased)).map(|(_, &a)| a).collect();
            (passed, head.ret)
        };
        let current = crate::capi::Current::enter(self as *mut Self as *mut (), apply_from_c::<H>, call_export_from_c::<H>);
        let r = unsafe { crate::capi::call_c(p, &passed) };
        current.leave()?;
        let r = r.ok_or_else(|| Trap(format!("C extern {} with {} arguments", self.fns[f as usize].name.to_string(), passed.len())))?;
        Ok(match ret {
            Ty::U8 => r & 0xff,
            Ty::U16 => r & 0xffff,
            Ty::U32 => r & 0xffff_ffff,
            _ => r,
        })
    }

    pub(crate) fn registered_kind(&mut self, name: Ref<'_, crate::views::Name>) -> (Kind<H>, bool) {
        if !self.may_be_registered(name) {
            return (Kind::Missing, false);
        }
        let h = text_hashes(name, &mut self.name_prefixes);
        let over = self.override_of(name, h);
        let kind = match over.or_else(|| self.prims.get(h, name)) {
            Some((p, o)) => Kind::Prim(p, o),
            None => Kind::Missing,
        };
        (kind, over.is_some())
    }

    pub(crate) fn install_head(&mut self, name: Ref<'static, crate::views::Name>, head: Option<Head>, kind: Kind<H>, host: bool) {
        self.fns.added.push(Fun::new(name, head, kind, host));
        self.entry.push(Entry::Slow);
    }

    /// Install a complete directory of validated function heads.
    pub(crate) fn install_imports(&mut self, functions: Vec<Fun<H>>) {
        debug_assert!(self.fns.is_empty() && self.entry.is_empty());
        self.entry.resize_with(functions.len(), || Entry::Slow);
        self.fns.added = functions;
    }

    /// Keep the names registered so far as the inherited ones, which a forked process reads but does not write: its
    /// own go to a table of its own ([`Rt::find`] reads both).
    pub(crate) fn inherit_names(&mut self) {
        let own = std::mem::take(&mut self.by_name);
        if self.inherited_by_name.is_empty() {
            self.inherited_by_name = own;
        } else {
            self.inherited_by_name.extend(own);
        }
    }

    /// [`Rt::find_name`] of a raw name.
    pub fn find(&self, name: O) -> Option<u32> {
        self.find_name(name_of(name))
    }

    /// The id of the function named `name`, if it has one.
    pub fn find_name(&self, name: Ref<'_, crate::views::Name>) -> Option<u32> {
        let key = NameKey(name.raw());
        self.by_name.get(&key).or_else(|| self.inherited_by_name.get(&key)).copied().or_else(|| self.imported_names.find(name, &self.fns))
    }

    /// Find a function by its hashed name and a structural comparison against its stored name.
    pub(crate) fn find_hashed(&self, hash: u64, mut matches: impl FnMut(Ref<'static, crate::views::Name>) -> bool) -> Option<u32> {
        self.by_name.raw_entry().from_hash(hash, |key| matches(name_of(key.0)))
            .or_else(|| self.inherited_by_name.raw_entry().from_hash(hash, |key| matches(name_of(key.0)))).map(|(_, id)| *id)
            .or_else(|| self.imported_names.find_hashed(hash, &self.fns, matches))
    }

    /// Find a function by dot-separated string components, releasing the temporary lookup name.
    pub fn find_str(&self, name: &str) -> Option<u32> {
        // A numeric component is a number (a private name's).
        let name = name.split('.').fold(Obj::<crate::views::Name>::anonymous_impl(), |n, c| match c.parse::<u64>() {
            Ok(k) => crate::name::mk_num(n, k),
            Err(_) => crate::name::mk_str(n, c),
        });
        self.find_name(name.borrow())
    }

    pub fn name_of(&self, f: u32) -> String {
        self.fns[f as usize].name.to_string()
    }

    /// The registrations that decide how code is prepared: primitives, replacements and their ownership.
    pub(crate) fn registrations(&self) -> Vec<String> {
        let mut v = Vec::new();
        for (kind, t) in [("prim", &self.prims), ("over", &self.overrides), ("specialized", &self.specialized)] {
            for es in t.0.values() {
                for (n, _, own) in es {
                    v.push(format!("{kind} {n} {own:?}"));
                }
            }
        }
        v.sort();
        v
    }

    /// Prepare `f`'s code now ([`crate::learned`]).
    pub(crate) fn code_of(&mut self, f: u32) { self.code(f); }

    fn code(&mut self, f: u32) -> &'static Prog {
        if let Some(c) = self.fns[f as usize].code {
            return c;
        }
        if self.check_ownership {
            self.check_function(f);
        }
        if self.prepared.is_some()
            && let Some(p) = self.prepared_code(f)
        {
            let c: &'static Prog = Box::leak(Box::new(p));
            self.fns.set_code(f as usize, c);
            let fun = &self.fns[f as usize];
            if matches!(fun.kind, Kind::Ir) && c.np > 0 && fun.native.is_none() {
                self.entry[f as usize] = Entry::Ir(c);
            }
            self.learn_code(f);
            return c;
        }
        struct Res<'a, H: Host>(&'a mut Rt<H>, Vec<u32>);
        impl<H: Host> Resolve for Res<'_, H> {
            fn fun(&mut self, name: O) -> u32 {
                let g = self.0.fun_id(name);
                self.1.push(g);
                g
            }
        }
        let head = {
            let h = self.fns[f as usize].head.as_ref().unwrap();
            let _: &DeclHead = h;
            h.clone()
        };
        let mut res = Res(self, Vec::new());
        let mut tree = decode_code(&head, &mut res);
        let decoded = std::mem::take(&mut res.1);
        for &g in &decoded {
            let callee = &self.fns[g as usize];
            if matches!(callee.kind, Kind::Prim(..)) && callee.head.as_ref().is_some_and(|h| h.ext.is_some()) {
                self.externs_reached.insert(g);
            }
        }
        let mut inlined = Vec::new();
        if !self.trace {
            crate::inline::inline(&mut tree, &mut |g| {
                let b = self.inline_body(f, g);
                if b.is_some() { inlined.push(g); }
                b
            });
        }
        let lits = if self.prepared.is_some() { crate::prepared::literals(&tree) } else { Vec::new() };
        let bi = |g: u32| self.builtin(g);
        let c: &'static Prog = Box::leak(Box::new(flatten(f, tree, &bi)));
        self.fns.set_code(f as usize, c);
        let fun = &self.fns[f as usize];
        if matches!(fun.kind, Kind::Ir) && c.np > 0 && fun.native.is_none() {
            self.entry[f as usize] = Entry::Ir(c);
        }
        if self.prepared.is_some() {
            self.record_prepared(f, c, &decoded, &inlined, &lits);
        }
        self.learn_code(f);
        c
    }

    /// The body that calls of `g` from `f` run inline: a small function run from its IR (not a constant, nor `f`
    /// itself, nor calling itself).
    fn inline_body(&mut self, f: u32, g: u32) -> Option<Rc<Code>> {
        if g == f {
            return None;
        }
        if let Some(c) = self.inline_bodies.get(&g) {
            return c.clone();
        }
        let c = self.inline_body_of(g).map(Rc::new);
        self.inline_bodies.insert(g, c.clone());
        c
    }

    fn inline_body_of(&mut self, g: u32) -> Option<Code> {
        let fun = &self.fns[g as usize];
        // A callee with native code runs faster called than interpreted inline.
        if !matches!(fun.kind, Kind::Ir) || core_builtin(fun.name).is_some() || fun.native.is_some() {
            return None;
        }
        let h = fun.head.as_ref()?;
        if h.ext.is_some() || h.params.is_empty() {
            return None;
        }
        if !h.body().is_some_and(|b| crate::inline::within_budget(b, crate::inline::MAX_OPS)) {
            return None;
        }
        struct Res<'a, H: Host>(&'a mut Rt<H>);
        impl<H: Host> Resolve for Res<'_, H> {
            fn fun(&mut self, name: O) -> u32 {
                self.0.fun_id(name)
            }
        }
        let head = self.fns[g as usize].head.as_ref().unwrap().clone();
        let code = decode_code(&head, &mut Res(self));
        if calls(&code.body, g) || code.jps.iter().any(|j| calls(&j.body, g)) {
            return None;
        }
        Some(code)
    }

    /// The inline form of a runtime primitive or core operation with a matching ownership ABI.
    pub(crate) fn builtin(&self, f: u32) -> Option<Bi> {
        let fun = &self.fns[f as usize];
        let h = fun.head.as_ref()?;
        if matches!(fun.kind, Kind::Ir) {
            let bi = core_builtin(fun.name)?;
            let abi = match bi {
                Bi::ExprHash | Bi::ExprHas { .. } | Bi::ExprIs(_) | Bi::ExprIsAtomic | Bi::ExprAppFn { .. } | Bi::ExprAppNumArgs { .. } => h.params.len() == 1 && h.params[0].ty.is_obj() && h.params[0].borrow,
                Bi::ExprIsAppOf | Bi::NameLexCmp | Bi::NameLexLt => h.params.len() == 2 && h.params.iter().all(|p| p.ty.is_obj() && p.borrow),
                Bi::JsonString => h.params.len() == 2 && h.params.iter().all(|p| p.ty.is_obj() && !p.borrow),
                Bi::ArrayInsert => h.params.len() == 3 && h.params.iter().all(|p| p.ty.is_obj())
                    && h.params[0].borrow && !h.params[1].borrow && !h.params[2].borrow,
                _ => h.params.len() == if bi == Bi::ExprApp { 2 } else { 1 }
                    && h.params.iter().all(|p| p.ty.is_obj() && !p.borrow),
            };
            return abi.then_some(bi);
        }
        let Kind::Prim(_, own) = fun.kind else { return None };
        if h.params.len() > INLINE_ARGS {
            return None;
        }
        let cached = self.primitive_builtins.borrow().get(&f).copied();
        let bi = match cached {
            Some(cached) => cached?,
            None => {
                let computed = builtin(&fun.name.to_string());
                self.primitive_builtins.borrow_mut().insert(f, computed);
                computed?
            }
        };
        // These inline forms implement the corresponding host replacement with the same ownership ABI.
        if fun.host && !bi.for_host() {
            return None;
        }
        let owned = h.params.iter().any(|p| p.ty.is_obj() && !p.borrow);
        if bi.consumes() { matches!(own, Own::Decl | Own::Typed(_)).then_some(bi) } else { (!owned).then_some(bi) }
    }

    /// The typed signature of primitive `f`, when it has one.
    pub fn signature(&self, f: u32) -> Option<&'static crate::typed::Sig> {
        match self.fns[f as usize].kind {
            Kind::Prim(_, Own::Typed(sig)) => Some(sig),
            _ => None,
        }
    }

    /// Refuse the primitives whose typed signatures disagree with the declarations they implement, all at once.
    /// Resolve the functions the host calls ([`crate::calls`]) among those loaded: each one that is must take and give
    /// what its stub passes, or this gives the disagreements. One that is not loaded traps when called.
    pub fn resolve_calls(&mut self) -> Result<(), String> {
        let mut wrong = Vec::new();
        let calls = crate::calls::CALLS.iter().map(|(name, sig)| {
            let Some(f) = self.find_str(name) else { return UNRESOLVED };
            match &self.fns[f as usize].head {
                Some(h) => if let Err(e) = sig.check(h) { wrong.push(format!("{name}: {e}")) },
                None => wrong.push(format!("{name} has no declaration")),
            }
            f
        }).collect();
        self.calls = calls;
        if wrong.is_empty() { Ok(()) } else { Err(format!("the host's calls disagree with their declarations:\n{}", wrong.join("\n"))) }
    }

    /// The functions the host calls that this runtime has not loaded.
    pub fn unresolved_calls(&self) -> Vec<&'static str> {
        crate::calls::CALLS.iter().zip(&self.calls).filter(|&(_, &f)| f == UNRESOLVED).map(|((name, _), _)| *name).collect()
    }

    pub fn refuse_signature_errors(&mut self) {
        let errors = std::mem::take(&mut self.signature_errors);
        assert!(errors.is_empty(), "primitives disagree with their declarations:\n{}", errors.join("\n"));
    }

    pub fn arity(&self, f: u32) -> Option<usize> {
        self.fns[f as usize].head.as_ref().map(|h| h.params.len())
    }

    /// Call function `f` with arguments the caller keeps: those `f` takes owned are retained for it.
    pub fn call_borrowing(&mut self, f: u32, args: &[u64]) -> R<u64> {
        #[cfg(not(feature = "rc-check"))]
        if !self.trace && self.profile.is_none()
            && let Kind::Prim(p, Own::Borrow) = self.fns[f as usize].kind
        {
            // The primitive borrows every argument. No owned IR argument crosses this boundary.
            let base = self.frames.len();
            self.frames.push(f);
            let metered = self.meter_switch(if self.fns[f as usize].host { 2 } else { 1 });
            let result = p(self, args);
            self.meter_switch(metered);
            self.unwind_frames(base, result.is_err());
            return result;
        }
        if let Some(h) = self.fns[f as usize].head.as_ref() {
            for (p, &a) in h.params.iter().zip(args) {
                if p.ty.is_obj() && !p.borrow {
                    inc(a as O);
                }
            }
        }
        self.call_applied(f, args)
    }

    /// Call function `f` with arguments as its declaration takes them (owned or borrowed).
    pub fn call(&mut self, f: u32, args: &[u64]) -> R<u64> {
        let native = self.fns[f as usize].host && matches!(self.fns[f as usize].kind, Kind::Prim(..));
        let metered = self.meter_switch(if native { 2 } else { 1 });
        let base = self.frames.len();
        if base == 0 && let Some(p) = &mut self.profile { p.reset(); }
        #[cfg(feature = "rc-check")]
        let r = {
            self.check_borrowed(f, args, "a borrowed argument at the call");
            let r = self.call_checked(f, args);
            if r.is_ok() {
                self.check_borrowed(f, args, "a borrowed argument after the call");
            }
            r
        };
        #[cfg(not(feature = "rc-check"))]
        let r = self.call_checked(f, args);
        if base == 0 && let Some(p) = &mut self.profile { p.sample(&[f]); }
        self.unwind_frames(base, r.is_err());
        self.meter_switch(metered);
        r
    }

    #[cfg(feature = "rc-check")]
    fn check_borrowed(&self, f: u32, args: &[u64], what: &str) {
        if let Some(h) = &self.fns[f as usize].head {
            for (p, &a) in h.params.iter().zip(args) {
                if p.borrow && p.ty.is_obj() {
                    if is_freed(a as O) {
                        eprintln!("rc-check: {what} of {}", self.name_of(f));
                    }
                    check_live(a as O, what);
                }
            }
        }
    }

    /// Primitive `f`'s entry, once its arguments' ownership is known: the arguments it receives owned.
    fn resolve_primitive_entry(&mut self, f: u32) {
        let fun = &self.fns[f as usize];
        let Kind::Prim(p, own) = fun.kind else { return };
        if !matches!(self.entry[f as usize], Entry::Slow) { return; }
        let Some(h) = &fun.head else { return };
        if h.params.len() > 64 { return; }
        let mut owned = 0u64;
        if own == Own::Borrow {
            for (i, p) in h.params.iter().enumerate() {
                if !p.borrow && p.ty.is_obj() {
                    owned |= 1 << i;
                }
            }
        }
        self.entry[f as usize] = Entry::Prim(p, owned);
    }

    /// Resolve what the first call of each primitive would: its entry and its inline form. A process forks its lanes
    /// after this, so that their first calls read these instead of writing pages they share with it.
    pub fn resolve_primitives(&mut self) {
        for f in 0..self.fns.len() as u32 {
            let fun = &self.fns[f as usize];
            if !matches!(fun.kind, Kind::Prim(..)) { continue; }
            let name = fun.name;
            self.primitive_builtins.borrow_mut().entry(f).or_insert_with(|| builtin(&name.to_string()));
            self.resolve_primitive_entry(f);
        }
        self.primitive_builtins.borrow_mut().shrink_to_fit();
    }

    fn call_checked(&mut self, f: u32, args: &[u64]) -> R<u64> {
        if let Some(p) = &mut self.profile { p.call(&self.frames); }
        let fun = &self.fns[f as usize];
        match fun.kind {
            Kind::Prim(p, own) => {
                if self.trace {
                    eprintln!("[prim] {}", fun.name.to_string());
                }
                // A host function may run long without calls: charge what ran before it on entry, and it on return.
                if self.fns[f as usize].host
                    && let Some(p) = &mut self.profile
                {
                    p.enter_host(&self.frames, f);
                }
                self.resolve_primitive_entry(f);
                self.frames.push(f);
                let metered = self.meter_switch(if self.fns[f as usize].host { 2 } else { 1 });
                let result = p(self, args);
                self.meter_switch(metered);
                if own == Own::Borrow {
                    if let Entry::Prim(_, mut owned) = self.entry[f as usize] {
                        while owned != 0 {
                            let i = owned.trailing_zeros() as usize;
                            if let Some(&a) = args.get(i) { dec(a as O); }
                            owned &= owned - 1;
                        }
                    } else {
                        self.release_owned(f, args);
                    }
                }
                let r = result?;
                if self.fns[f as usize].host
                    && let Some(p) = &mut self.profile
                {
                    p.sample(&self.frames);
                }
                self.frames.pop();
                Ok(r)
            }
            Kind::Alias(imp) => {
                // The caller passed arguments as the extern declares them. The implementation takes the relevant ones
                // (stock's `emitSimpleExternalCall` drops the erased ones), each owned or borrowed as it declares.
                let (ext, own) = (&self.fns[f as usize].head, &self.fns[imp as usize].head);
                let mut passed = Vec::with_capacity(args.len());
                let mut after = Vec::new();
                match (ext, own) {
                    (Some(e), Some(i)) => {
                        let relevant = e.params.iter().zip(args).filter(|(pe, _)| pe.ty != Ty::Erased);
                        for ((pe, &a), pi) in relevant.zip(&i.params) {
                            if pe.ty.is_obj() {
                                if pe.borrow && !pi.borrow {
                                    inc(a as O);
                                } else if !pe.borrow && pi.borrow {
                                    after.push(a);
                                }
                            }
                            passed.push(a);
                        }
                    }
                    _ => passed.extend_from_slice(args),
                }
                let r = self.call(imp, &passed);
                for a in after {
                    dec(a as O);
                }
                r
            }
            Kind::Expand(full) => {
                let (red, fh) = (self.fns[f as usize].head.as_ref().unwrap(), self.fns[full as usize].head.as_ref().unwrap());
                let mut all = Vec::with_capacity(fh.params.len());
                let mut after = Vec::new();
                let mut it = red.params.iter().zip(args);
                for p in &fh.params {
                    if p.ty == Ty::Erased {
                        all.push(bx(0) as u64);
                        continue;
                    }
                    let Some((rp, &a)) = it.next() else { return trap("reduced-arity variant with more arguments") };
                    if rp.ty.is_obj() {
                        if rp.borrow && !p.borrow {
                            inc(a as O);
                        } else if !rp.borrow && p.borrow {
                            after.push(a);
                        }
                    }
                    all.push(a);
                }
                let r = self.call(full, &all);
                for a in after {
                    dec(a as O);
                }
                r
            }
            Kind::Foreign(p) => self.call_foreign(f, p, args),
            Kind::Missing => {
                // A declaration with an initializer (`[init]`, as `initialize` makes) is its initializer's value,
                // whatever its IR: the compiler makes it an `extern` without entries.
                if args.is_empty() && (self.inits.contains_key(&f) || self.uninitialized.contains_key(&f)) {
                    return self.constant(f);
                }
                if fun.head.is_none() && H::resolve(self, f)? {
                    return self.call_checked(f, args);
                }
                if let Some(p) = self.foreign_address(f) {
                    self.fns[f as usize].kind = Kind::Foreign(p);
                    return self.call_checked(f, args);
                }
                let fun = &self.fns[f as usize];
                let what = if fun.head.as_ref().is_some_and(|h| h.ext.is_some()) { "primitive" } else { "function" };
                trap(format!("missing {what} {}", fun.name.to_string()))
            }
            Kind::Ir => {
                if args.is_empty() && fun.head.as_ref().is_some_and(|h| h.params.is_empty()) {
                    return self.constant(f);
                }
                if let Some(n) = fun.native && !self.trace {
                    return self.call_native(n, args);
                }
                if self.trace {
                    eprintln!("[ir] {} {:x?}", fun.name.to_string(), args);
                }
                let code = self.code(f);
                self.enter(f, code, args)
            }
        }
    }

    /// Run `f`'s IR, also when a primitive replaces it (a replacement falling back to Lean's code).
    pub fn call_ir(&mut self, f: u32, args: &[u64]) -> R<u64> {
        if self.fns[f as usize].head.as_ref().is_none_or(|h| h.ext.is_some()) {
            return trap(format!("no IR for {}", self.name_of(f)));
        }
        let metered = self.meter_switch(1);
        let outer = self.frames.is_empty();
        if outer && let Some(p) = &mut self.profile { p.reset(); }
        let code = self.code(f);
        let r = self.enter(f, code, args);
        if outer && let Some(p) = &mut self.profile { p.sample(&[f]); }
        self.meter_switch(metered);
        r
    }

    /// Run `f`'s flattened body on arguments `args`, in a new frame.
    fn enter(&mut self, f: u32, code: &'static Prog, args: &[u64]) -> R<u64> {
        let base = self.frames.len();
        let fp = self.stack.frame(code, 0)?;
        for (i, &a) in args.iter().enumerate() {
            unsafe { *fp.add(i) = a };
        }
        self.frames.push(f);
        let r = self.run(code, fp);
        self.stack.pop(fp);
        self.unwind_frames(base, r.is_err());
        r
    }

    /// The function currently running a primitive (the innermost frame).
    pub fn current(&self) -> u32 {
        *self.frames.last().unwrap()
    }

    /// Run the initializers, as stock Lean does at startup and import: the names of those that fail.
    pub fn run_inits(&mut self) -> Vec<String> {
        let mut failed = Vec::new();
        for f in std::mem::take(&mut self.init_order) {
            match self.run_init(f) {
                Ok(Ok(())) => {}
                Ok(Err(e)) => failed.push(format!("{}: {}", self.name_of(f), Self::io_error_text(e.borrow()))),
                Err(Trap(t)) => {
                    self.trapped_frames.clear();
                    failed.push(format!("{}: {t}", self.name_of(f)));
                }
            }
        }
        failed
    }

    /// Whether nullary declaration `f` holds its value: its initializer or body ran.
    pub fn has_value(&self, f: u32) -> bool {
        matches!(self.entry[f as usize], Entry::Const(_) | Entry::ConstShared(_))
    }

    /// Run the initializer of `f`, a declaration whose module's initialization waited for an import: its value is its
    /// `[init]` initializer's from now on ([`Rt::uninitialized`]).
    pub fn run_pending_init(&mut self, f: u32) -> R<Result<(), Obj>> {
        if let Some(init) = self.uninitialized.remove(&f) {
            self.inits.insert(f, init);
        }
        self.run_init(f)
    }

    /// Run initializer `f` of the image order (`init_order`'s entries): a declaration's initializer, whose value the
    /// declaration then holds, or an `IO Unit` one. `Err`: the `IO.Error` it threw, owned.
    pub fn run_init(&mut self, f: u32) -> R<Result<(), Obj>> {
        if self.inits.contains_key(&f) {
            return Ok(self.initialized_constant(f)?.map(|v| {
                // The constant table keeps its own lifetime; initialization returns an owned token.
                if self.fns[f as usize].head.as_ref().unwrap().ret.is_obj() { dec(v as O); }
            }));
        }
        self.initializing += 1;
        let r = self.call(f, &[bx(0) as u64]);
        self.initializing -= 1;
        // SAFETY: the initializer's owned result, `EST.Out.ok ()` or `EST.Out.error e`.
        let out: Obj = unsafe { Obj::from_raw(r? as O) };
        if out.borrow().obj_tag() == 0 {
            return Ok(Ok(()));
        }
        Ok(Err(out.borrow().field(0).to_owned()))
    }

    /// The value of a nullary declaration: its initializer's result, or its body's, computed once.
    pub(crate) fn constant(&mut self, f: u32) -> R<u64> {
        match self.initialized_constant(f)? {
            Ok(v) => Ok(v),
            Err(e) => trap(format!("initializer of {} failed: {}", self.name_of(f), Self::io_error_text(e.borrow()))),
        }
    }

    /// A constant a call computes from its code (`Kind::Ir`, nullary, without an initializer), not computed yet.
    pub(crate) fn computable(&self, f: u32) -> bool {
        let fun = &self.fns[f as usize];
        matches!(fun.kind, Kind::Ir) && !fun.host && !self.is_constant(f) && !self.inits.contains_key(&f) && !self.uninitialized.contains_key(&f)
            && fun.head.as_ref().is_some_and(|h| h.params.is_empty() && (fun.native.is_some() || !h.is_extern()))
    }

    /// Release the use of constant `f`'s value `v` that [`Rt::constant`] gave.
    pub(crate) fn release_constant_use(&self, f: u32, v: u64) {
        if matches!(self.entry[f as usize], Entry::ConstShared(_)) { dec(v as O); }
    }

    /// [`Rt::constant`], with the `IO.Error` its initializer threw, owned, as `Err`.
    fn initialized_constant(&mut self, f: u32) -> R<Result<u64, Obj>> {
        match self.entry[f as usize] {
            Entry::Const(v) => return Ok(Ok(v)),
            Entry::ConstShared(v) => { inc(v as O); return Ok(Ok(v)); }
            _ => {}
        }
        // Stock computes a module's constants when it initializes the module, at import: the computation is the
        // import's, and no command counts it, whichever first needs the constant in this process (ideas/heartbeats.md,
        // rules 5 and 6).
        let beats = crate::obj::heartbeats();
        let r = self.compute_constant(f);
        crate::obj::set_heartbeats(beats);
        r
    }

    fn compute_constant(&mut self, f: u32) -> R<Result<u64, Obj>> {
        if self.uninitialized.contains_key(&f) {
            return trap(format!("cannot evaluate `[init]` declaration '{}' in the same module", self.fns[f as usize].name.to_string()));
        }
        let mut v = if let Some(&init) = self.inits.get(&f) {
            self.initializing += 1;
            let r = self.call(init, &[bx(0) as u64]);
            self.initializing -= 1;
            // SAFETY: the initializer's owned result, `EST.Out.ok a` or `EST.Out.error e`.
            let out: Obj = unsafe { Obj::from_raw(r? as O) };
            let (a, failed) = (out.borrow().field(0).to_owned(), out.borrow().obj_tag() != 0);
            drop(out);
            if failed {
                return Ok(Err(a));
            }
            // The initializer's `IO α` boxes a scalar `α`; the declaration holds it unboxed, as EmitC's
            // initialization unboxes it.
            let ret = &self.fns[f as usize].head.as_ref().unwrap().ret;
            if ret.is_obj() { a.into_raw() as u64 } else { unbox_scalar(ret, a.borrow().raw()) }
        } else if let Some(n) = self.fns[f as usize].native && !self.trace {
            self.call_native(n, &[])?
        } else {
            let code = self.code(f);
            self.enter(f, code, &[])?
        };
        let ret_obj = self.fns[f as usize].head.as_ref().unwrap().ret.is_obj();
        if ret_obj {
            if self.host.can_hold_local_handles() && !is_scalar(v as O) && !(v as O).is_null()
                && !unsafe { is_persistent(v as O) } {
                let old = v as O;
                let lasting = H::retain_cell_value(self, old, bx(0));
                dec(old);
                v = lasting? as u64;
            }
            mark_persistent(v as O);
        }
        self.entry[f as usize] = if ret_obj && !is_scalar(v as O) && !(v as O).is_null() && unsafe { is_mt(v as O) } {
            Entry::ConstShared(v)
        } else {
            Entry::Const(v)
        };
        self.learn_constant(f);
        Ok(Ok(v))
    }

    /// The message of `IO.Error` `e` (borrowed) whose first field is a string, as `userError`'s; empty otherwise.
    fn io_error_text(e: Ref<'_>) -> String {
        if !e.is_scalar() && e.num_objs() > 0 && e.field(0).object_kind() == ObjKind::String {
            e.field(0).str().to_string()
        } else {
            String::new()
        }
    }

    /// Call `g` from the frame at `fp` with arguments `a`: an IR function directly in a new frame, anything else
    /// through [`Rt::call`].
    #[inline(always)]
    fn invoke(&mut self, g: u32, fp: *mut u64, a: &[u32]) -> R<u64> {
        #[cfg(not(feature = "rc-check"))]
        match unsafe { *self.entry.get_unchecked(g as usize) } {
            Entry::Ir(p) if !self.trace => {
                if let Some(pr) = &mut self.profile { pr.call(&self.frames); }
                let nfp = self.stack.frame(p, 0)?;
                for (i, &y) in a.iter().enumerate() {
                    unsafe { *nfp.add(i) = val(fp, y) };
                }
                let base = self.frames.len();
                self.frames.push(g);
                let r = self.run(p, nfp);
                self.stack.pop(nfp);
                self.unwind_frames(base, r.is_err());
                return r;
            }
            Entry::Prim(pf, owned) if !self.trace && self.profile.is_none() => {
                return unsafe {
                    with_vals(fp, a, |vs| {
                        self.frames.push(g);
                        let metered = self.meter_switch(if self.fns[g as usize].host { 2 } else { 1 });
                        let result = pf(self, vs);
                        self.meter_switch(metered);
                        let mut m = owned;
                        while m != 0 {
                            dec(vs[m.trailing_zeros() as usize] as O);
                            m &= m - 1;
                        }
                        let r = result?;
                        self.frames.pop();
                        Ok(r)
                    })
                };
            }
            Entry::Native(n) if !self.trace => {
                return unsafe { with_vals(fp, a, |vs| self.call_native(n, vs)) };
            }
            _ => {}
        }
        unsafe { with_vals(fp, a, |vs| self.call(g, vs)) }
    }

    fn expr_tag(&mut self, e: O) -> R<usize> {
        if unsafe { tag(e) } == EXTERNAL { H::ext_tag(self, e) } else { Ok(unsafe { tag(e) } as usize) }
    }

    fn expr_field(&mut self, e: O, i: usize) -> R<O> {
        if unsafe { tag(e) } == EXTERNAL { H::ext_proj(self, e, i) } else { Ok(unsafe { ctor_get(e, i) }) }
    }

    fn expr_app_fn(&mut self, mut e: O, mdata: bool) -> R<O> {
        loop {
            if unsafe { tag(e) } == EXTERNAL { return H::ext_expr_app_fn(self, e, mdata); }
            match unsafe { tag(e) } {
                5 => e = self.expr_field(e, 0)?,
                10 if mdata => e = self.expr_field(e, 1)?,
                _ => { inc(e); return Ok(e); }
            }
        }
    }

    fn expr_is_app_of(&mut self, mut e: O, name: O) -> R<bool> {
        while self.expr_tag(e)? == 5 { e = self.expr_field(e, 0)?; }
        Ok(self.expr_tag(e)? == 4 && crate::name::eq(name_of(self.expr_field(e, 0)?), name_of(name)))
    }

    fn expr_app_num_args(&mut self, mut e: O, mdata: bool) -> R<O> {
        let mut n = 0;
        loop {
            if unsafe { tag(e) } == EXTERNAL { return Ok(bx(n + H::ext_expr_app_num_args(self, e, mdata)?)); }
            match unsafe { tag(e) } {
                5 => { e = self.expr_field(e, 0)?; n += 1; }
                10 if mdata => e = self.expr_field(e, 1)?,
                _ => return Ok(bx(n)),
            }
        }
    }

    fn expr_data(&mut self, e: O) -> R<u64> {
        if unsafe { tag(e) } == EXTERNAL { H::ext_sproj(self, e, 0, 0) } else { Ok(unsafe { *(ctor_scalar(e, ctor_num_objs(e), 0) as *const u64) }) }
    }

    fn expr_flags(&mut self, e: O) -> R<u64> {
        if unsafe { tag(e) } == EXTERNAL { H::ext_expr_flags(self, e) } else { self.expr_data(e) }
    }

    /// `Expr.app._override` on owned arguments, including the computed field in `Lean/Expr.lean`.
    pub fn expr_app(&mut self, f: O, a: O) -> R<O> {
        if unsafe { tag(f) == EXTERNAL || tag(a) == EXTERNAL } { return H::ext_expr_app(self, f, a); }
        self.expr_app_object(f, a)
    }

    pub fn expr_app_object(&mut self, f: O, a: O) -> R<O> {
        let data = expr_app_data(self.expr_data(f)?, self.expr_data(a)?);
        unsafe {
            let r = alloc_ctor(5, 2, 8);
            ctor_set(r, 0, f);
            ctor_set(r, 1, a);
            *(ctor_scalar(r, 2, 0) as *mut u64) = data;
            Ok(r)
        }
    }

    /// Lean's `consumeMData.consumeTypeAnnotations`, repeated until the expression is unchanged.
    pub fn cleanup_annotations_borrowed(&mut self, root: O) -> R<O> {
        let mut e = root;
        loop {
            match self.expr_tag(e)? {
                10 => e = self.expr_field(e, 1)?,
                5 => {
                    let f = self.expr_field(e, 0)?;
                    let (head, n) = if self.expr_tag(f)? == 5 { (self.expr_field(f, 0)?, 2) } else { (f, 1) };
                    if self.expr_tag(head)? != 4 { break; }
                    let name = self.expr_field(head, 0)?;
                    unsafe {
                        if is_scalar(name) || tag(name) != 1 || ctor_get(name, 0) != bx(0) { break; }
                        let s = str_bytes(ctor_get(name, 1));
                        if n == 1 && matches!(s, b"outParam" | b"semiOutParam") {
                            e = self.expr_field(e, 1)?;
                        } else if n == 2 && matches!(s, b"optParam" | b"autoParam") {
                            e = self.expr_field(f, 1)?;
                        } else { break; }
                    }
                }
                _ => break,
            }
        }
        Ok(e)
    }

    fn cleanup_annotations(&mut self, root: O) -> R<O> {
        let e = self.cleanup_annotations_borrowed(root)?;
        if e != root { inc(e); dec(root); }
        Ok(e)
    }

    /// Run body `p` in the frame at `fp`. Calls to functions that run from IR continue in this loop: the
    /// callee's frame follows the words of its return ([`RET`]: the caller's body, its frame, the operation after
    /// the call, and the result variable), and `depth` counts the calls the loop is in.
    fn run(&mut self, mut p: &'static Prog, mut fp: *mut u64) -> R<u64> {
        let mut depth = 0usize;
        let (mut ops, mut args, mut tables) = (p.ops.as_ptr(), p.args.as_ptr(), p.tables.as_ptr());
        // Sampling charges inline primitives to their caller, as it does inlined IR bodies.
        let inline = !self.trace;
        // Argument list `n` from `a` of the side array.
        macro_rules! sl {
            ($a:expr, $n:expr) => {{
                #[allow(unused_unsafe)]
                let s = unsafe { std::slice::from_raw_parts(args.add($a as usize), $n as usize) };
                s
            }};
        }
        macro_rules! rd {
            ($x:expr) => {{
                #[allow(unused_unsafe)]
                let o = unsafe { *fp.add($x as usize) as O };
                o
            }};
        }
        macro_rules! wr {
            ($x:expr, $v:expr) => {{
                let v = $v;
                #[allow(unused_unsafe)]
                unsafe {
                    *fp.add($x as usize) = v
                }
            }};
        }
        let mut pc = ops;
        macro_rules! jump {
            ($to:expr) => {{
                let target = unsafe { ops.add($to as usize) };
                pc = target;
            }};
        }
        macro_rules! return_value {
            ($value:expr) => {{
                let v = $value;
                if depth == 0 { return Ok(v); }
                depth -= 1;
                let r = unsafe { fp.sub(RET as usize) };
                let (q, cfp, next, x) = unsafe { (&*(*r as *const Prog), *r.add(1) as *mut u64, *r.add(2) as *const Op, *r.add(3) as u32) };
                self.stack.pop(r);
                self.frames.pop();
                (p, fp) = (q, cfp);
                (ops, args, tables) = (p.ops.as_ptr(), p.args.as_ptr(), p.tables.as_ptr());
                pc = next;
                wr!(x, v);
            }};
        }
        macro_rules! apply_closure {
            ($tail:expr, $x:ident, $c:ident, $a:ident, $n:ident) => {{
                let (tail, x, c, a, n) = ($tail, $x, $c, $a, $n);
                // A closure of a function that runs from IR, applied to the arguments it lacks: its call
                // continues in this loop, as `Fap`'s, the closure consumed as `apply` consumes it.
                #[cfg(not(feature = "rc-check"))]
                {
                    let cl = rd!(c);
                    if !self.trace && !is_scalar(cl) && unsafe { tag(cl) } == CLOSURE {
                        let (g, arity, fixed) = unsafe { (closure_fun(cl) as u32, closure_arity(cl), closure_fixed(cl)) };
                        if fixed + n as usize == arity
                            && let Entry::Ir(q) = unsafe { *self.entry.get_unchecked(g as usize) }
                        {
                            if let Some(pr) = &mut self.profile { pr.call(&self.frames); }
                            let nfp = if tail {
                                // The argument variables overlap the caller's replacement frame.
                                unsafe { with_vals(fp, sl!(a, n), |values| {
                                    self.stack.pop(fp);
                                    let nfp = self.stack.frame(q, 0)?;
                                    std::ptr::copy_nonoverlapping(values.as_ptr(), nfp.add(fixed), values.len());
                                    Ok::<_, Trap>(nfp)
                                }) }?
                            } else { self.stack.frame(q, RET)? };
                            unsafe {
                                let unique = is_exclusive(cl);
                                for i in 0..fixed {
                                    let v = *closure_args(cl).add(i);
                                    if !unique {
                                        inc(v);
                                    }
                                    *nfp.add(i) = v as u64;
                                }
                                if unique {
                                    free_cell(cl);
                                } else {
                                    dec(cl);
                                }
                                if !tail {
                                    for (i, &y) in sl!(a, n).iter().enumerate() {
                                        *nfp.add(fixed + i) = val(fp, y);
                                    }
                                }
                            }
                            if tail {
                                *self.frames.last_mut().expect("IR tail caller") = g;
                            } else {
                                self.frames.push(g);
                                unsafe {
                                    let r = nfp.sub(RET as usize);
                                    *r = p as *const Prog as u64;
                                    *r.add(1) = fp as u64;
                                    *r.add(2) = pc as u64;
                                    *r.add(3) = x as u64;
                                }
                                depth += 1;
                            }
                            (p, fp) = (q, nfp);
                            (ops, args, tables) = (p.ops.as_ptr(), p.args.as_ptr(), p.tables.as_ptr());
                            pc = ops;
                            continue;
                        }
                        if fixed + n as usize == arity {
                            let result = unsafe { with_closure_args(cl,
                                |values| copy_args(values, fp, sl!(a, n)),
                                |values| self.call_applied(g, values)) }?;
                            if tail { return_value!(result); } else { wr!(x, result); }
                            continue;
                        }
                    }
                }
                let r = unsafe { with_vals(fp, sl!(a, n), |vs| self.apply(rd!(c), &*(vs as *const [u64] as *const [O]))) }?;
                if tail { return_value!(r as u64); } else { wr!(x, r as u64); }
            }};
        }
        loop {
            let op = unsafe { &*pc };
            pc = unsafe { pc.add(1) };
            match *op {
                Op::Tail { f: g, a, n, .. } => {
                    #[cfg(not(feature = "rc-check"))]
                    if let Entry::Ir(q) = unsafe { *self.entry.get_unchecked(g as usize) }
                        && !self.trace
                    {
                        if let Some(pr) = &mut self.profile { pr.call(&self.frames); }
                        // Arguments can overlap the replacement frame. Its return words remain below fp.
                        let nfp = unsafe { with_vals(fp, sl!(a, n), |values| {
                            self.stack.pop(fp);
                            let nfp = self.stack.frame(q, 0)?;
                            std::ptr::copy_nonoverlapping(values.as_ptr(), nfp, values.len());
                            Ok::<_, Trap>(nfp)
                        }) }?;
                        *self.frames.last_mut().expect("IR tail caller") = g;
                        (p, fp) = (q, nfp);
                        (ops, args, tables) = (p.ops.as_ptr(), p.args.as_ptr(), p.tables.as_ptr());
                        pc = ops;
                        continue;
                    }
                    let v = self.invoke(g, fp, sl!(a, n))?;
                    return_value!(v);
                }
                Op::Fap { x, f: g, a, n } => {
                    #[cfg(not(feature = "rc-check"))]
                    if let Entry::Ir(q) = unsafe { *self.entry.get_unchecked(g as usize) }
                        && !self.trace
                    {
                        if let Some(pr) = &mut self.profile { pr.call(&self.frames); }
                        let nfp = self.stack.frame(q, RET)?;
                        unsafe { copy_args(nfp, fp, sl!(a, n)) };
                        self.frames.push(g);
                        unsafe {
                            let r = nfp.sub(RET as usize);
                            *r = p as *const Prog as u64;
                            *r.add(1) = fp as u64;
                            *r.add(2) = pc as u64;
                            *r.add(3) = x as u64;
                        }
                        depth += 1;
                        (p, fp) = (q, nfp);
                        (ops, args, tables) = (p.ops.as_ptr(), p.args.as_ptr(), p.tables.as_ptr());
                        pc = ops;
                        continue;
                    }
                    match unsafe { *self.entry.get_unchecked(g as usize) } {
                        Entry::Const(v) => { wr!(x, v); continue; }
                        Entry::ConstShared(v) => { inc(v as O); wr!(x, v); continue; }
                        _ => {}
                    }
                    let v = self.invoke(g, fp, sl!(a, n))?;
                    wr!(x, v);
                }
                Op::Constant { x, f: g } => {
                    let value = match unsafe { *self.entry.get_unchecked(g as usize) } {
                        Entry::Const(value) => value,
                        Entry::ConstShared(value) => { inc(value as O); value },
                        _ => self.invoke(g, fp, &[])?,
                    };
                    wr!(x, value);
                }
                Op::Proj { x, i, y } => {
                    let o = rd!(y);
                    let v = unsafe { if tag(o) == EXTERNAL { H::ext_proj(self, o, i as usize)? } else { ctor_get(o, i as usize) } };
                    wr!(x, v as u64);
                }
                Op::ProjPair { first: [x, i, y], second: [next, j, z] } => {
                    let o = rd!(y);
                    let value = unsafe { if tag(o) == EXTERNAL { H::ext_proj(self, o, i as usize)? } else { ctor_get(o, i as usize) } };
                    wr!(x, value as u64);
                    let o = rd!(z);
                    let value = unsafe { if tag(o) == EXTERNAL { H::ext_proj(self, o, j as usize)? } else { ctor_get(o, j as usize) } };
                    wr!(next, value as u64);
                }
                Op::Inc { x, n } => inc_n(rd!(x), n),
                Op::Dec { x } => dec(rd!(x)),
                Op::Incs { a, n } => {
                    for p in sl!(a, 2 * n).chunks_exact(2) {
                        inc_n(rd!(p[0]), p[1]);
                    }
                }
                Op::Decs { a, n } => {
                    for &y in sl!(a, n) {
                        dec(rd!(y));
                    }
                }
                Op::ProjInc { x, i, y, n } => {
                    let o = rd!(y);
                    let v = unsafe { if tag(o) == EXTERNAL { H::ext_proj(self, o, i as usize)? } else { ctor_get(o, i as usize) } };
                    inc_n(v, n);
                    wr!(x, v as u64);
                }
                Op::TakeProj { x, i, y, n } => {
                    let o = rd!(y);
                    let external = unsafe { tag(o) } == EXTERNAL;
                    let v = if external { H::ext_proj(self, o, i as usize)? } else { unsafe { ctor_get(o, i as usize) } };
                    if !external && unsafe { is_exclusive(o) } {
                        unsafe { ctor_set(o, i as usize, bx(0)); }
                        inc_n(v, n - 1);
                    } else { inc_n(v, n); }
                    wr!(x, v as u64);
                    dec(o);
                }
                Op::Case { y, t, len } => {
                    let v = unsafe { *fp.add(y as usize) };
                    let o = v as O;
                    let tg = if is_scalar(o) {
                        unbx(o)
                    } else {
                        let tg = unsafe { tag(o) };
                        if tg == EXTERNAL { H::ext_tag(self, o)? } else { tg as usize }
                    };
                    let e = unsafe { if tg < len as usize { *tables.add(t as usize + tg) } else { *tables.add((t + len) as usize) } };
                    if e == 0 {
                        return trap(format!("no alternative for tag {tg} of x_{y} = {v:x} in {}", self.name_of(self.current())));
                    }
                    pc = e as *const Op;
                }
                Op::CaseU { y, t, len } => {
                    let tg = unsafe { *fp.add(y as usize) } as usize;
                    let e = unsafe { if tg < len as usize { *tables.add(t as usize + tg) } else { *tables.add((t + len) as usize) } };
                    if e == 0 {
                        return trap(format!("no alternative for tag {tg} of x_{y} = {tg:x} in {}", self.name_of(self.current())));
                    }
                    pc = e as *const Op;
                }
                Op::Ret { y } => {
                    return_value!(unsafe { val(fp, y) });
                }
                Op::ValRet { v } => {
                    return_value!(v);
                }
                Op::CtorRet { cidx, size, scalar, a } => {
                    let o = unsafe { alloc_ctor(cidx as u8, size as usize, scalar as usize) };
                    unsafe { copy_fields(o, fp, sl!(a, size)); }
                    return_value!(o as u64);
                }
                Op::Ctor { x, cidx, size, scalar, a } => unsafe {
                    let o = alloc_ctor(cidx as u8, size as usize, scalar as usize);
                    copy_fields(o, fp, sl!(a, size));
                    wr!(x, o as u64);
                },
                Op::Val { x, v } => wr!(x, v),
                Op::Jump { to } => jump!(to),
                Op::MoveJump { to, x, y } => {
                    wr!(x, unsafe { val(fp, y) });
                    jump!(to);
                }
                Op::Jmp { to, a, n } => {
                    for pair in sl!(a, 2 * n).chunks_exact(2) {
                        wr!(pair[0], unsafe { val(fp, pair[1]) });
                    }
                    jump!(to);
                }
                Op::RefRead { x, reference, take, a, n, f: g } => {
                    #[cfg(not(feature = "rc-check"))]
                    if inline {
                        let value = unsafe { read_ref(rd!(reference), take) };
                        wr!(x, value as u64);
                        continue;
                    }
                    #[cfg(feature = "rc-check")]
                    let _ = (reference, take);
                    let value = self.invoke(g, fp, sl!(a, n))?;
                    wr!(x, value);
                }
                Op::RefWrite { x, reference, value, a, f: g } => {
                    #[cfg(not(feature = "rc-check"))]
                    if inline {
                        crate::prims::sys::ref_set(self, rd!(reference), rd!(value))?;
                        wr!(x, bx(0) as u64);
                        continue;
                    }
                    #[cfg(feature = "rc-check")]
                    let _ = (reference, value);
                    let value = self.invoke(g, fp, sl!(a, 5))?;
                    wr!(x, value);
                }
                Op::ArrayGet { x, erased, array, index, owned, usize, f: g } => {
                    #[cfg(not(feature = "rc-check"))]
                    if inline {
                        let index = unsafe { val(fp, index) };
                        let index = if usize { index as usize } else { unbx(index as O) };
                        let value = unsafe { array_get(rd!(array), index) };
                        if owned { inc(value); }
                        wr!(x, value as u64);
                        continue;
                    }
                    #[cfg(feature = "rc-check")]
                    let _ = (owned, usize);
                    // The proof argument is erased as the type argument is.
                    let value = self.invoke(g, fp, &[erased, array, index, erased])?;
                    wr!(x, value);
                }
                Op::Bi { x, bi, a, n, f: g } => {
                    #[cfg(feature = "rc-check")]
                    let _ = (bi, inline);
                    #[cfg(not(feature = "rc-check"))]
                    if inline {
                        let mut v = [0u64; INLINE_ARGS];
                        for (d, &y) in v.iter_mut().zip(sl!(a, n)) {
                            *d = unsafe { val(fp, y) };
                        }
                        if let Some(r) = eval_bi_obj(bi, &v) {
                            wr!(x, r);
                            continue;
                        }
                    }
                    let v = self.invoke(g, fp, sl!(a, n))?;
                    wr!(x, v);
                }
                Op::Bi2 { x, bi, y, z, n, f: g } => {
                    #[cfg(feature = "rc-check")]
                    let _ = bi;
                    #[cfg(not(feature = "rc-check"))]
                    if inline && let Some(r) = match bi {
                        Bi::ExprApp => Some(self.expr_app(rd!(y), rd!(z))? as u64),
                        Bi::ExprCleanup => Some(self.cleanup_annotations(rd!(y))? as u64),
                        Bi::ExprHash => Some(self.expr_data(rd!(y))? as u32 as u64),
                        Bi::ExprHas { shift, width } => Some(u64::from((self.expr_flags(rd!(y))? >> shift) & ((1u64 << width) - 1) != 0)),
                        Bi::ExprIs(tag) => Some(u64::from(self.expr_tag(rd!(y))? == tag as usize)),
                        Bi::ExprIsAtomic => Some(u64::from(matches!(self.expr_tag(rd!(y))?, 0..=4 | 9))),
                        Bi::ExprIsAppOf => Some(u64::from(self.expr_is_app_of(rd!(y), rd!(z))?)),
                        Bi::ExprAppFn { mdata } => Some(self.expr_app_fn(rd!(y), mdata)? as u64),
                        Bi::ExprAppNumArgs { mdata } => Some(self.expr_app_num_args(rd!(y), mdata)? as u64),
                        _ => eval_bi(bi, unsafe { [val(fp, y), val(fp, z)] }),
                    } {
                        wr!(x, r);
                        continue;
                    }
                    let ys = [y, z];
                    let v = self.invoke(g, fp, &ys[..n as usize])?;
                    wr!(x, v);
                }
                Op::BiCase { x, bi, y, z, f: g, t } => {
                    let mut value = None;
                    #[cfg(not(feature = "rc-check"))]
                    if inline {
                        value = match bi {
                            Bi::ExprHas { shift, width } => Some(u64::from((self.expr_flags(rd!(y))? >> shift) & ((1u64 << width) - 1) != 0)),
                            Bi::ExprIs(tag) => Some(u64::from(self.expr_tag(rd!(y))? == tag as usize)),
                            Bi::ExprIsAtomic => Some(u64::from(matches!(self.expr_tag(rd!(y))?, 0..=4 | 9))),
                            Bi::ExprIsAppOf => Some(u64::from(self.expr_is_app_of(rd!(y), rd!(z))?)),
                            _ => eval_bi(bi, unsafe { [val(fp, y), val(fp, z)] }),
                        };
                    }
                    let value = match value {
                        Some(value) => value,
                        None => {
                            let ys = [y, z];
                            self.invoke(g, fp, &ys[..bi.bool_args().expect("Boolean operation")])?
                        }
                    };
                    wr!(x, value);
                    let next = if value <= 1 { unsafe { *tables.add(t as usize + value as usize) } } else { 0 };
                    if next == 0 { return trap(format!("no alternative for tag {value} of x_{x} in {}", self.name_of(self.current()))); }
                    pc = next as *const Op;
                }
                Op::TailSelf { a, n } => {
                    for pair in sl!(a, 2 * n).chunks_exact(2) {
                        wr!(pair[0], unsafe { val(fp, pair[1]) });
                    }
                    pc = ops;
                }
                Op::Reset { x, n, y } => unsafe {
                    let o = rd!(y);
                    watch(o, "reset");
                    if is_exclusive(o) {
                        for i in 0..n as usize {
                            dec(ctor_get(o, i));
                        }
                        wr!(x, o as u64);
                    } else {
                        dec(o);
                        wr!(x, bx(0) as u64);
                    }
                },
                Op::Reuse { x, y, cidx, size, scalar, upd, a } => unsafe {
                    let mut o = rd!(y);
                    if is_scalar(o) {
                        o = alloc_ctor(cidx as u8, size as usize, scalar as usize);
                    } else if upd {
                        (*o).tag = cidx as u8;
                    }
                    copy_fields(o, fp, sl!(a, size));
                    wr!(x, o as u64);
                },
                Op::UProj { x, i, y } => wr!(x, unsafe { *((rd!(y) as *mut u8).add(8 + 8 * i as usize) as *const u64) }),
                Op::SProj { x, n, off, y, sc } => {
                    let o = rd!(y);
                    let v = unsafe {
                        if tag(o) == EXTERNAL {
                            H::ext_sproj(self, o, n as usize, off as usize)?
                        } else {
                            let q = ctor_scalar(o, n as usize, off as usize);
                            match sc {
                                Sc::U8 => *q as u64,
                                Sc::U16 => *(q as *const u16) as u64,
                                Sc::U32 | Sc::Float32 => *(q as *const u32) as u64,
                                _ => *(q as *const u64),
                            }
                        }
                    };
                    wr!(x, v);
                }
                Op::Pap { x, f: g, a, n } => {
                    // A function whose IR the runtime lacks is the host's to resolve, as for a call.
                    let arity = match self.arity(g) {
                        Some(arity) => arity,
                        None => {
                            H::resolve(self, g)?;
                            self.arity(g).ok_or_else(|| Trap(format!("partial application of {} without a declaration", self.name_of(g))))?
                        }
                    };
                    unsafe {
                        let c = alloc_closure(g as usize, arity as u16, n as u16);
                        copy_args(closure_args(c).cast(), fp, sl!(a, n));
                        wr!(x, c as u64);
                    }
                }
                Op::Ap { x, c, a, n } => apply_closure!(false, x, c, a, n),
                Op::TailAp { x, c, a, n } => apply_closure!(true, x, c, a, n),
                Op::Box { x, y, sc } => wr!(x, box_sc(sc, unsafe { *fp.add(y as usize) }) as u64),
                Op::Unbox { x, y, sc } => wr!(x, unbox_sc(sc, rd!(y))),
                Op::ValPair { x, y, first, second } => { wr!(x, first); wr!(y, second); }
                Op::IsShared { x, y } => wr!(x, unsafe { is_shared(rd!(y)) } as u64),
                Op::SharedCase { x, y, t } => {
                    let value = unsafe { is_shared(rd!(y)) } as u64;
                    wr!(x, value);
                    let next = unsafe { *tables.add(t as usize + value as usize) };
                    if next == 0 { return trap(format!("no alternative for tag {value} of x_{x} in {}", self.name_of(self.current()))); }
                    pc = next as *const Op;
                }
                Op::Set { x, i, y } => unsafe { ctor_set(rd!(x), i as usize, val(fp, y) as O) },
                Op::SetTag { x, c } => unsafe { (*rd!(x)).tag = c as u8 },
                Op::USet { x, i, y } => unsafe {
                    *((rd!(x) as *mut u8).add(8 + 8 * i as usize) as *mut u64) = *fp.add(y as usize);
                },
                Op::SSet { x, n, off, y, sc } => unsafe {
                    let q = ctor_scalar(rd!(x), n as usize, off as usize);
                    let v = *fp.add(y as usize);
                    match sc {
                        Sc::U8 => *q = v as u8,
                        Sc::U16 => *(q as *mut u16) = v as u16,
                        Sc::U32 | Sc::Float32 => *(q as *mut u32) = v as u32,
                        _ => *(q as *mut u64) = v,
                    }
                },
                Op::Del { x } => {
                    // `lean_del_object`: the cell of an unshared object, nothing for a scalar.
                    let o = rd!(x);
                    if !is_scalar(o) {
                        unsafe { free_cell(o) }
                    }
                }
                Op::Unreachable => return trap(format!("unreachable code in {}", self.name_of(self.current()))),
            }
        }
    }

    /// A saturated closure's arguments follow its declaration's ownership. Resolved primitives need no IR decoding
    /// or ownership scan, but retain their frame for native re-entry and trap attribution.
    fn call_applied(&mut self, f: u32, args: &[u64]) -> R<u64> {
        #[cfg(not(feature = "rc-check"))]
        if !self.trace && self.profile.is_none() {
            match unsafe { *self.entry.get_unchecked(f as usize) } {
                Entry::Ir(code) => {
                    let metered = self.meter_switch(1);
                    let result = self.enter(f, code, args);
                    self.meter_switch(metered);
                    return result;
                }
                Entry::Prim(p, mut owned) => {
                    let base = self.frames.len();
                    self.frames.push(f);
                    let metered = self.meter_switch(if self.fns[f as usize].host { 2 } else { 1 });
                    let result = p(self, args);
                    self.meter_switch(metered);
                    self.unwind_frames(base, result.is_err());
                    while owned != 0 {
                        dec(args[owned.trailing_zeros() as usize] as O);
                        owned &= owned - 1;
                    }
                    return result;
                }
                Entry::Native(n) => return self.call_native(n, args),
                _ => {}
            }
        }
        self.call(f, args)
    }

    /// `lean_apply_n`: apply closure `c` (consumed) to owned arguments. A scalar `c` is an erased proof, which applied
    /// to anything is itself.
    pub fn apply(&mut self, c: O, args: &[O]) -> R<O> {
        unsafe {
            if is_scalar(c) {
                for &a in args { dec(a); }
                return Ok(c);
            }
            if tag(c) != CLOSURE {
                return trap("application of a value that is not a closure");
            }
            let arity = closure_arity(c);
            let fixed = closure_fixed(c);
            let fun = closure_fun(c) as u32;
            let n = args.len();
            let unique = is_exclusive(c);
            if fixed + n < arity {
                let r = alloc_closure(fun as usize, arity as u16, (fixed + n) as u16);
                for i in 0..fixed {
                    let a = *closure_args(c).add(i);
                    if !unique { inc(a); }
                    *closure_args(r).add(i) = a;
                }
                for (i, a) in args.iter().enumerate() {
                    *closure_args(r).add(fixed + i) = *a;
                }
                if unique { free_cell(c); } else { dec(c); }
                return Ok(r);
            }
            let take = arity - fixed;
            if fixed == 0 {
                dec(c);
                let values = std::slice::from_raw_parts(args.as_ptr() as *const u64, take);
                let r = self.call_applied(fun, values)? as O;
                return if take < n { self.apply(r, &args[take..]) } else { Ok(r) };
            }
            let r = with_closure_args(c,
                |values| std::ptr::copy_nonoverlapping(args.as_ptr().cast::<u64>(), values, take),
                |values| self.call_applied(fun, values))? as O;
            if take < n { self.apply(r, &args[take..]) } else { Ok(r) }
        }
    }
}

pub fn box_scalar(ty: &Ty, v: u64) -> O {
    unsafe {
        match ty {
            Ty::U8 | Ty::U16 | Ty::U32 => bx(v as usize),
            Ty::U64 | Ty::USize | Ty::Float => {
                let o = alloc_ctor(0, 0, 8);
                *(ctor_scalar(o, 0, 0) as *mut u64) = v;
                o
            }
            Ty::Float32 => {
                let o = alloc_ctor(0, 0, 4);
                *(ctor_scalar(o, 0, 0) as *mut u32) = v as u32;
                o
            }
            _ => v as O,
        }
    }
}

/// `box` of a scalar of width `sc`.
#[inline(always)]
pub fn box_sc(sc: Sc, v: u64) -> O {
    unsafe {
        match sc {
            Sc::U8 | Sc::U16 | Sc::U32 => bx(v as usize),
            Sc::U64 | Sc::USize | Sc::Float => {
                let o = alloc_ctor(0, 0, 8);
                *(ctor_scalar(o, 0, 0) as *mut u64) = v;
                o
            }
            Sc::Float32 => {
                let o = alloc_ctor(0, 0, 4);
                *(ctor_scalar(o, 0, 0) as *mut u32) = v as u32;
                o
            }
            Sc::Obj => v as O,
        }
    }
}

/// `unbox` to a scalar of width `sc`.
#[inline(always)]
pub fn unbox_sc(sc: Sc, o: O) -> u64 {
    unsafe {
        match sc {
            Sc::U8 | Sc::U16 | Sc::U32 => unbx(o) as u64,
            Sc::U64 | Sc::USize | Sc::Float => *(ctor_scalar(o, 0, 0) as *const u64),
            Sc::Float32 => *(ctor_scalar(o, 0, 0) as *const u32) as u64,
            Sc::Obj => o as u64,
        }
    }
}

pub fn unbox_scalar(ty: &Ty, o: O) -> u64 {
    unsafe {
        match ty {
            Ty::U8 | Ty::U16 | Ty::U32 => unbx(o) as u64,
            Ty::U64 | Ty::USize | Ty::Float => *(ctor_scalar(o, 0, 0) as *const u64),
            Ty::Float32 => *(ctor_scalar(o, 0, 0) as *const u32) as u64,
            _ => o as u64,
        }
    }
}

impl<H: Host> Rt<H> {
    /// Report a segmentation fault on this thread with its running IR functions, a stack overflow as stock Lean does,
    /// and let any other take its default action ([`crate::segv`]); `self` must stay in place.
    pub fn install_segv_handler(&self) {
        fn names<H: Host>(p: *const ()) -> String {
            let rt = unsafe { &*(p as *const Rt<H>) };
            rt.frames.iter().rev().take(12).map(|&f| rt.name_of(f)).collect::<Vec<_>>().join(" < ")
        }
        #[cfg(feature = "rc-check")]
        if let Ok(w) = std::env::var("LEAN_RT_WATCH") {
            WATCH.store(usize::from_str_radix(w.trim_start_matches("0x"), 16).unwrap(), std::sync::atomic::Ordering::Relaxed);
        }
        crate::segv::install(self as *const Self as *const (), names::<H>);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct TestHost;
    impl Host for TestHost {
        fn can_hold_local_handles(&self) -> bool { false }
        fn ext_tag(_: &mut Rt<Self>, _: O) -> R<usize> { unreachable!() }
        fn ext_proj(_: &mut Rt<Self>, _: O, _: usize) -> R<O> { unreachable!() }
        fn ext_sproj(_: &mut Rt<Self>, _: O, _: usize, _: usize) -> R<u64> { unreachable!() }
    }

    /// A child process of [`segmentation_faults_other_than_stack_overflows_take_their_default_action`] runs the scenario
    /// `LEAN_RT_SEGV` names on a runtime with the handler installed.
    fn segv_scenario(scenario: &str) -> ! {
        fn deep(n: u64) -> u64 {
            let frame = [n; 512];
            std::hint::black_box(&frame);
            deep(n + 1) + std::hint::black_box(frame[0])
        }
        let run = |scenario: String| {
            let rt = Rt::new(TestHost);
            rt.install_segv_handler();
            match scenario.as_str() {
                "null" => unsafe { std::ptr::write_volatile(std::ptr::null_mut::<u64>(), 1) },
                "kill" => unsafe { libc::kill(libc::getpid(), libc::SIGSEGV); },
                "overflow" => { deep(0); }
                "fiber guard" => {
                    let stack = crate::tasks::fiber::Stack::new();
                    crate::segv::run_on(Some(stack.guard()));
                    unsafe { std::ptr::write_volatile((stack.guard().1 - 8) as *mut u64, 1) };
                }
                s => panic!("no scenario {s}"),
            }
            std::thread::sleep(std::time::Duration::from_secs(5));
        };
        let scenario = scenario.to_string();
        std::thread::Builder::new().stack_size(8 << 20).spawn(move || run(scenario)).unwrap().join().unwrap();
        std::process::exit(0)
    }

    #[test]
    fn segmentation_faults_other_than_stack_overflows_take_their_default_action() {
        use std::os::unix::process::ExitStatusExt;
        if let Ok(s) = std::env::var("LEAN_RT_SEGV") { segv_scenario(&s); }
        // Each scenario: whether it is an overflow, and whether the kernel raised it (and the handler reports it).
        for (scenario, overflow, reported) in [("null", false, true), ("kill", false, false), ("overflow", true, true), ("fiber guard", true, true)] {
            let out = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "interp::tests::segmentation_faults_other_than_stack_overflows_take_their_default_action", "--nocapture"])
                .env("LEAN_RT_SEGV", scenario).output().unwrap();
            let stderr = String::from_utf8_lossy(&out.stderr);
            let signal = if overflow { libc::SIGABRT } else { libc::SIGSEGV };
            assert_eq!(out.status.signal(), Some(signal), "{scenario}: {} {stderr}", out.status);
            assert_eq!(stderr.contains("Stack overflow detected. Aborting."), overflow, "{scenario}: {stderr}");
            for line in ["[segv] fault at ", "[segv] ip 0x", "[segv] Lean frames: ", "[segv] backtrace:"] {
                assert_eq!(stderr.contains(line), reported, "{scenario}: {line}: {stderr}");
            }
            if scenario == "null" { assert!(stderr.contains("[segv] fault at 0x0 (si_code 1)"), "{stderr}"); }
        }
    }

    #[test]
    fn profile_charges_recursive_functions_once_and_handles_clock_resets() {
        thread_local! { static CLOCK: std::cell::Cell<u64> = const { std::cell::Cell::new(0) }; }
        fn clock() -> u64 { CLOCK.get() }
        CLOCK.set(100);
        let mut p = Profile::new(1, clock);
        CLOCK.set(140);
        p.call(&[2, 5, 2]);
        assert_eq!(p.incl[2], 40);
        assert_eq!(p.incl[5], 40);
        assert_eq!(p.own[2], 40);
        assert_eq!(p.own[5], 0);
        CLOCK.set(200);
        p.call(&[5, 1001]);
        assert_eq!(p.incl[5], 100);
        assert_eq!(p.incl[1001], 60);
        assert_eq!(p.own[1001], 60);
        // Excluding a completed span may move the clock back. Charge only subsequent work.
        CLOCK.set(150);
        p.call(&[1001]);
        CLOCK.set(170);
        p.call(&[1001]);
        assert_eq!(p.own[1001], 80);
        CLOCK.set(250);
        p.reset();
        CLOCK.set(260);
        p.call(&[2]);
        assert_eq!(p.own[2], 50);
    }

    #[test]
    fn task_heartbeats_are_isolated_and_restored_on_errors() {
        use crate::tasks::with_task;
        let original = crate::obj::heartbeats();
        crate::obj::set_heartbeats(123);
        let mut rt = Rt::new(TestHost);
        let result: R<()> = with_task(&mut rt, true, |rt| {
            assert_eq!(crate::obj::heartbeats(), 0);
            crate::obj::add_heartbeats(10);
            with_task(rt, true, |_| {
                assert_eq!(crate::obj::heartbeats(), 0);
                crate::obj::add_heartbeats(1000);
                Ok(())
            })?;
            assert_eq!(crate::obj::heartbeats(), 10);
            trap("task error")
        });
        assert!(result.is_err());
        assert_eq!(crate::obj::heartbeats(), 123);
        with_task(&mut rt, false, |_| {
            assert_eq!(crate::obj::heartbeats(), 123);
            crate::obj::add_heartbeats(7);
            Ok(())
        }).unwrap();
        assert_eq!(crate::obj::heartbeats(), 130);
        crate::obj::set_heartbeats(original);
    }

    #[test]
    fn task_scheduler_orders_ready_tasks_by_priority() {
        use crate::tasks::{io_as_task, io_wait};
        use std::cell::RefCell;

        thread_local! { static ORDER: RefCell<Vec<usize>> = const { RefCell::new(Vec::new()) }; }

        fn record(_: &mut Rt<TestHost>, args: &[u64]) -> R<u64> {
            let id = unbx(args[0] as O);
            ORDER.with(|order| order.borrow_mut().push(id));
            Ok(bx(id) as u64)
        }

        let mut rt = Rt::new(TestHost);
        rt.prim("record_task_order", record, Own::Decl);
        let f = named(&mut rt, "record_task_order");
        rt.fns[f as usize].head = Some(DeclHead::new(rt.fns[f as usize].name, (0..2).map(|x| Param { x, borrow: false, ty: Ty::TObject }).collect(), Ty::TObject, None).into());
        let tasks = [1, 8, 3, 8, 9].into_iter().enumerate().map(|(id, priority)| {
            let closure = unsafe {
                let closure = alloc_closure(f as usize, 2, 1);
                *closure_args(closure) = bx(id);
                closure
            };
            (io_as_task().imp)(&mut rt, &[0, closure as u64, bx(priority) as u64, 0]).unwrap()
        }).collect::<Vec<_>>();

        // The dedicated action ran without a scheduling point in the creator.
        ORDER.with(|order| assert_eq!(*order.borrow(), [4]));
        for (id, task) in tasks.into_iter().enumerate() {
            assert_eq!((io_wait().imp)(&mut rt, &[0, task, 0]).unwrap(), bx(id) as u64);
        }
        // Waiting on the low-priority task does not make it jump the queue.
        ORDER.with(|order| assert_eq!(*order.borrow(), [4, 1, 3, 2, 0]));
    }

    static TASK_UV_TEST: std::sync::Mutex<()> = std::sync::Mutex::new(());

    #[test]
    fn background_result_starts_before_the_runtime_waits() {
        use std::sync::mpsc::channel;
        use std::time::Duration;

        let _event_loop = TASK_UV_TEST.lock().unwrap();
        let mut rt = Rt::new(TestHost);
        let (sender, result) = crate::tasks::background_work::<u32>().unwrap();
        let (started, running) = channel();
        let (finish, release) = channel();
        let worker = std::thread::spawn(move || {
            started.send(()).unwrap();
            sender.finish(release.recv().unwrap());
        });
        running.recv_timeout(Duration::from_secs(2)).unwrap();
        finish.send(41).unwrap();
        assert_eq!(result.wait(&mut rt).unwrap(), 41);
        worker.join().unwrap();
        while crate::prims::uv::run_once(&mut rt).unwrap() {}
    }

    #[test]
    fn a_background_notice_can_arrive_while_another_runtime_polls() {
        let _event_loop = TASK_UV_TEST.lock().unwrap();
        let (send, result) = crate::tasks::background_work::<u32>().unwrap();
        std::thread::spawn(move || send.finish(41)).join().unwrap();
        let mut other = Rt::new(TestHost);
        while crate::prims::uv::run_once(&mut other).unwrap() {}
        let mut rt = Rt::new(TestHost);
        assert_eq!(result.wait(&mut rt).unwrap(), 41);
    }

    #[test]
    fn a_lean_task_waits_for_work_already_running_on_another_thread() {
        use std::sync::mpsc::channel;
        use std::time::Duration;

        let _event_loop = TASK_UV_TEST.lock().unwrap();
        let mut rt = Rt::new(TestHost);
        let (sender, task) = crate::tasks::background_task(&mut rt, |_, value: PublishedObj| Ok(value.into_obj())).unwrap();
        let (started, running) = channel();
        let (finish, release) = channel::<PublishedObj>();
        let worker = std::thread::spawn(move || {
            started.send(()).unwrap();
            let input = release.recv().unwrap().into_obj();
            // SAFETY: the new constructor contains only ordinary Lean objects.
            sender.finish(unsafe { PublishedObj::new(Obj::ctor(0, [input, Obj::scalar(41)], 0)) });
        });
        running.recv_timeout(Duration::from_secs(2)).unwrap();
        let text = Obj::string("worker input");
        // SAFETY: an ordinary Lean string has no host state.
        finish.send(unsafe { PublishedObj::new(text.clone()) }).unwrap();
        let value = (crate::tasks::io_wait().imp)(&mut rt, &[0, task.into_raw() as u64, 0]).unwrap();
        let value = unsafe { Obj::from_raw(value as O) };
        assert_eq!(value.borrow().field(0).raw(), text.borrow().raw());
        assert_eq!(value.borrow().field(1).unbox(), 41);
        drop(value);
        worker.join().unwrap();
        while crate::prims::uv::run_once(&mut rt).unwrap() {}
    }

    #[test]
    fn pending_promise_tasks_cross_runtimes() {
        use std::sync::mpsc::channel;
        use std::time::Duration;

        let _event_loop = TASK_UV_TEST.lock().unwrap();
        let mut owner = Rt::new(TestHost);
        let promise = crate::tasks::new_promise(&mut owner);
        let task = unsafe { PublishedObj::new(promise.borrow().task().to_owned()) };
        let (ready, waiting) = channel();
        let worker = std::thread::spawn(move || {
            let mut foreign = Rt::new(TestHost);
            ready.send(()).unwrap();
            let task = task.into_obj();
            let result = (crate::tasks::io_wait().imp)(&mut foreign, &[0, task.into_raw() as u64, 0]).unwrap() as O;
            let value = unsafe { ctor_get(result, 0) };
            assert_eq!(value, bx(41));
            dec(result);
        });
        waiting.recv_timeout(Duration::from_secs(2)).unwrap();
        std::thread::sleep(Duration::from_millis(20));
        crate::tasks::resolve(&mut owner, promise.borrow(), Obj::scalar(41)).unwrap();
        worker.join().unwrap();

        let promise = crate::tasks::new_promise(&mut owner);
        let task = promise.borrow().task().to_owned();
        let promise = unsafe { PublishedObj::new(promise) };
        let worker = std::thread::spawn(move || {
            let mut foreign = Rt::new(TestHost);
            let promise = promise.into_obj();
            std::thread::sleep(Duration::from_millis(20));
            crate::tasks::resolve(&mut foreign, promise.borrow(), Obj::scalar(42)).unwrap();
        });
        let result = (crate::tasks::io_wait().imp)(&mut owner, &[0, task.into_raw() as u64, 0]).unwrap() as O;
        assert_eq!(unsafe { ctor_get(result, 0) }, bx(42));
        dec(result);
        worker.join().unwrap();
    }

    #[test]
    fn local_unresolved_promise_reports_deadlock() {
        let mut rt = Rt::new(TestHost);
        let promise = crate::tasks::new_promise(&mut rt);
        let task = promise.borrow().task().to_owned();
        let error = (crate::tasks::io_wait().imp)(&mut rt, &[0, task.into_raw() as u64, 0]).unwrap_err();
        assert!(error.0.contains("waiting on something no running task"), "{}", error.0);
    }

    #[test]
    fn task_scheduler_polls_uv_during_blocking_io_with_no_other_fiber() {
        use crate::prims::uv::{self, UvHandle, ffi::uv_handle_t};
        use std::sync::mpsc::{Sender, channel};
        use std::time::Duration;

        extern "C" fn signal(handle: *mut uv_handle_t) {
            let handle = UvHandle::of_callback(handle);
            let sender = unsafe { Box::from_raw(handle.data().cast::<Sender<()>>()) };
            let _ = sender.send(());
            handle.close();
        }

        let _event_loop = TASK_UV_TEST.lock().unwrap();
        let mut rt = Rt::new(TestHost);
        let (sender, receiver) = channel::<()>();
        let timer = UvHandle::timer().unwrap();
        timer.set_data(Box::into_raw(Box::new(sender)).cast());
        assert_eq!(timer.timer_start(signal, 1, 0), 0);
        let result = crate::tasks::blocking(&mut rt, move || receiver.recv_timeout(Duration::from_secs(2)));
        while uv::run_once(&mut rt).unwrap() {}
        assert!(result.unwrap().is_ok());
    }

    #[test]
    fn task_scheduler_can_block_in_a_synchronous_timer_continuation() {
        use crate::prims::uv::{self, UvHandle, ffi::uv_handle_t};
        use crate::tasks::{io_map_task, io_wait, new_promise, promise_result_opt, resolve, sleep};

        extern "C" fn signal(handle: *mut uv_handle_t) {
            let handle = UvHandle::of_callback(handle);
            let promise: Obj<crate::tasks::Promise> = unsafe { Obj::from_raw(handle.data().cast()).cast() };
            handle.close();
            uv::in_callback::<TestHost>(|rt| resolve(rt, promise.borrow(), Obj::scalar(41)));
        }

        fn delay(rt: &mut Rt<TestHost>, args: &[u64]) -> R<u64> {
            let result = unsafe { Obj::from_raw(args[0] as O) };
            sleep(rt, 1)?;
            Ok(bx(result.borrow().field(0).unbox() + 1) as u64)
        }

        let _event_loop = TASK_UV_TEST.lock().unwrap();
        let mut rt = Rt::new(TestHost);
        rt.prim("delay_timer_result", delay, Own::Decl);
        let f = named(&mut rt, "delay_timer_result");
        rt.fns[f as usize].head = Some(DeclHead::new(rt.fns[f as usize].name, (0..2).map(|x| Param { x, borrow: false, ty: Ty::TObject }).collect(), Ty::TObject, None).into());
        let promise = new_promise(&mut rt).into_raw();
        let source = (promise_result_opt().imp)(&mut rt, &[0, promise as u64]).unwrap();
        let closure = unsafe { alloc_closure(f as usize, 2, 0) };
        let task = (io_map_task().imp)(&mut rt, &[0, 0, closure as u64, source, bx(0) as u64, 1, 0]).unwrap();
        let timer = UvHandle::timer().unwrap();
        timer.set_data(promise.cast());
        assert_eq!(timer.timer_start(signal, 1, 0), 0);
        assert_eq!((io_wait().imp)(&mut rt, &[0, task, 0]).unwrap(), bx(42) as u64);
        while uv::run_once(&mut rt).unwrap() {}
    }

    #[test]
    fn task_scheduler_sleeps_from_the_current_time() {
        use crate::prims::uv;
        use std::time::{Duration, Instant};

        let _event_loop = TASK_UV_TEST.lock().unwrap();
        let mut rt = Rt::new(TestHost);
        // Leave the cached loop clock behind the current time before starting a new sleep.
        uv::ffi::update_time();
        std::thread::sleep(Duration::from_millis(40));
        let start = Instant::now();
        crate::tasks::sleep(&mut rt, 25).unwrap();
        assert!(start.elapsed() >= Duration::from_millis(20));
        while uv::run_once(&mut rt).unwrap() {}
    }

    fn named<H: Host>(rt: &mut Rt<H>, s: &str) -> u32 {
        rt.fun_id(crate::name::mk_name_str(bx(0), s))
    }

    fn ir<H: Host>(rt: &mut Rt<H>, name: &str, np: u32, ops: Vec<Op>, args: Vec<u32>) -> u32 {
        let f = named(rt, name);
        let p = Box::leak(Box::new(Prog { ops, args, tables: Vec::new(), nvars: 2, np, erased: false }));
        rt.fns[f as usize].head = Some(DeclHead::new(rt.fns[f as usize].name, (0..np).map(|x| Param { x, borrow: true, ty: Ty::U64 }).collect(), Ty::U64, None).into());
        rt.fns[f as usize].kind = Kind::Ir;
        rt.fns[f as usize].code = Some(p);
        if np > 0 { rt.entry[f as usize] = Entry::Ir(p); }
        f
    }

    #[test]
    fn join_transfers_preserve_values_on_every_branch() {
        for arity in 0..=3 {
            for branch in 0..=1 {
                let mut rt = Rt::new(TestHost);
                let f = ir(&mut rt, "join_transfers", 4, vec![], vec![]);
                let params = (0..arity).map(|i| Param { x: 4 + i, borrow: true, ty: Ty::U64 }).collect();
                let alts = (0..=1).map(|tag| (Some(tag), false, Block {
                    instrs: vec![],
                    term: Box::new(Term::Jmp(0, (0..arity).map(|i| Arg::Var(if tag == 0 { i + 1 } else { 3 - i })).collect())),
                })).collect();
                let returned = if arity == 0 { 0 } else { 4 };
                let code = Code { params: vec![0, 1, 2, 3], nvars: 9, jps: vec![JoinPoint {
                    params, body: Block {
                        instrs: vec![
                            Instr::VDecl(7, Ty::Object, Expr::Box(Ty::U64, returned)),
                            Instr::VDecl(8, Ty::U64, Expr::Unbox(7)),
                            Instr::Dec(7, 1, false),
                        ],
                        term: Box::new(Term::Ret(Arg::Var(8))),
                    },
                }], body: Block { instrs: vec![], term: Box::new(Term::Case(bx(0), 0, Ty::U64, alts)) } };
                let p = Box::leak(Box::new(flatten(f, code, &|_| None)));
                match arity {
                    0 => assert!(p.ops.iter().any(|op| matches!(op, Op::Jump { .. }))),
                    1 => assert!(p.ops.iter().any(|op| matches!(op, Op::MoveJump { .. }))),
                    _ => assert!(p.ops.iter().any(|op| matches!(op, Op::Jmp { .. }))),
                }
                rt.fns[f as usize].code = Some(p);
                rt.entry[f as usize] = Entry::Ir(p);
                let value = rt.call(f, &[branch, 11, 22, 33]).unwrap();
                assert_eq!(value, if arity == 0 { branch } else if branch == 0 { 11 } else { 33 });
            }
        }
    }

    #[test]
    fn shared_thunk_publishes_one_success_after_an_evaluation_trap() {
        use std::sync::{Barrier, atomic::{AtomicUsize, Ordering}};
        static EVALUATIONS: AtomicUsize = AtomicUsize::new(0);

        fn evaluate(_: &mut Rt<TestHost>, _: &[u64]) -> R<u64> {
            if EVALUATIONS.fetch_add(1, Ordering::Relaxed) == 0 { return trap("thunk evaluation"); }
            Ok(mk_string("evaluated") as u64)
        }
        fn runtime() -> (Rt<TestHost>, u32) {
            let mut rt = Rt::new(TestHost);
            rt.prim("shared_thunk_fixture", evaluate, Own::Decl);
            let f = named(&mut rt, "shared_thunk_fixture");
            rt.fns[f as usize].head = Some(DeclHead::new(rt.fns[f as usize].name, vec![Param { x: 0, borrow: false, ty: Ty::Object }], Ty::Object, None).into());
            (rt, f)
        }
        let (mut rt, f) = runtime();
        let thunk = unsafe { alloc_cell(THUNK, std::ptr::null_mut(), alloc_closure(f as usize, 1, 0)) };
        mark_mt(thunk);
        let address = thunk as usize;
        let barrier = Barrier::new(2);
        std::thread::scope(|scope| {
            let run = || {
                let (mut rt, entry) = runtime();
                assert_eq!(f, entry);
                barrier.wait();
                crate::prims::sys::thunk_force(&mut rt, address as O)
                    .map(|value| unsafe { str_ref(value) == "evaluated" })
            };
            let first = scope.spawn(run);
            let second = scope.spawn(run);
            let results = [first.join().unwrap(), second.join().unwrap()];
            assert_eq!(results.iter().filter(|r| matches!(r, Ok(true))).count(), 1);
            assert_eq!(results.iter().filter_map(|r| r.as_ref().err()).next().unwrap().0, "thunk evaluation");
        });
        let result = crate::prims::sys::thunk_force(&mut rt, thunk).unwrap();
        assert_eq!(unsafe { str_ref(result) }, "evaluated");
        assert_eq!(EVALUATIONS.load(Ordering::Relaxed), 2);
        dec(thunk);
    }

    #[test]
    fn reference_reads_and_takes_preserve_cell_ownership() {
        for trace in [false, true] {
            for take in [false, true] {
                let mut rt = Rt::new(TestHost);
                rt.trace = trace;
                let name = if take { "ST.Prim.Ref.take" } else { "ST.Prim.Ref.get" };
                let read = if take { crate::prims::sys::ref_take::<TestHost>() } else { crate::prims::sys::ref_get::<TestHost>() };
                rt.prim(name, read.imp, Own::Typed(read.sig));
                let g = named(&mut rt, name);
                rt.fns[g as usize].head = Some(DeclHead::new(rt.fns[g as usize].name, (0..4).map(|x| Param { x, borrow: true, ty: if x == 2 { Ty::Object } else { Ty::Erased } }).collect(), Ty::Object, None).into());
                let f = ir(&mut rt, "read_reference", 1, vec![], vec![]);
                let code = Code { params: vec![0], nvars: 2, jps: vec![], body: Block {
                    instrs: vec![Instr::VDecl(1, Ty::Object, Expr::Fap(g, vec![Arg::Erased, Arg::Erased, Arg::Var(0), Arg::Erased]))],
                    term: Box::new(Term::Ret(Arg::Var(1))),
                }};
                let p = Box::leak(Box::new(flatten(f, code, &|g| rt.builtin(g))));
                assert!(matches!(p.ops[0], Op::RefRead { .. }));
                rt.fns[f as usize].code = Some(p);
                rt.entry[f as usize] = Entry::Ir(p);
                let value = mk_string("cell value");
                let cell = unsafe { alloc_cell(REF, value, bx(0)) };
                let result = rt.call(f, &[cell as u64]).unwrap() as O;
                assert_eq!(result, value);
                unsafe {
                    assert_eq!(*cell_val(cell), if take { std::ptr::null_mut() } else { value });
                    assert_eq!(ref_count(value), if take { 1 } else { 2 });
                }
                if take {
                    let put = crate::prims::sys::ref_put::<TestHost>();
                    (put.imp)(&mut rt, &[0, 0, cell as u64, bx(41) as u64, 0]).unwrap();
                    assert_eq!(unsafe { *cell_val(cell) }, bx(41));
                }
                dec(result); dec(cell);
            }
        }
    }

    #[test]
    fn reference_equality_uses_cell_identity() {
        let mut rt = Rt::new(TestHost);
        let left = unsafe { Obj::from_raw(alloc_cell(REF, bx(1), bx(0))) };
        let right = unsafe { Obj::from_raw(alloc_cell(REF, bx(1), bx(0))) };
        let equal = crate::prims::sys::ref_ptr_eq::<TestHost>().imp;
        let left = left.borrow().raw() as u64;
        let right = right.borrow().raw() as u64;
        assert_eq!(equal(&mut rt, &[0, 0, left, left, 0]).unwrap(), 1);
        assert_eq!(equal(&mut rt, &[0, 0, left, right, 0]).unwrap(), 0);
    }

    #[test]
    fn reference_writes_retain_escaped_values_and_propagate_retention_errors() {
        struct Retaining { calls: usize, fail: bool }
        impl Host for Retaining {
            fn can_hold_local_handles(&self) -> bool { false }
            fn ext_tag(_: &mut Rt<Self>, _: O) -> R<usize> { unreachable!() }
            fn ext_proj(_: &mut Rt<Self>, _: O, _: usize) -> R<O> { unreachable!() }
            fn ext_sproj(_: &mut Rt<Self>, _: O, _: usize, _: usize) -> R<u64> { unreachable!() }
            fn cell_context(_: &Rt<Self>) -> &usize { &7 }
            fn retain_cell_value(rt: &mut Rt<Self>, value: O, _previous: O) -> R<O> {
                rt.host.calls += 1;
                if rt.host.fail { return trap("retaining escaped value"); }
                inc(value); Ok(value)
            }
        }
        for trace in [false, true] {
            for (context, persistent) in [(7, false), (ESCAPED_CONTEXT, false), (7, true)] {
                let escaped = context == ESCAPED_CONTEXT || persistent;
                for fail in [false, true] {
                    let mut rt = Rt::new(Retaining { calls: 0, fail });
                    rt.trace = trace;
                    let put = crate::prims::sys::ref_put::<Retaining>();
                    rt.prim("ST.Prim.Ref.put", put.imp, Own::Typed(put.sig));
                    let put = named(&mut rt, "ST.Prim.Ref.put");
                    rt.fns[put as usize].head = Some(DeclHead::new(rt.fns[put as usize].name, (0..5).map(|x| Param { x, borrow: x != 3,
                            ty: if matches!(x, 2 | 3) { Ty::Object } else { Ty::Erased } }).collect(), Ty::Object, None).into());
                    let f = ir(&mut rt, "write_reference", 2, vec![], vec![]);
                    rt.fns[f as usize].head.as_mut().unwrap().params[1].borrow = false;
                    rt.fns[f as usize].head.as_mut().unwrap().params[1].ty = Ty::Object;
                    let code = Code { params: vec![0, 1], nvars: 3, jps: vec![], body: Block {
                        instrs: vec![Instr::VDecl(2, Ty::Object, Expr::Fap(put,
                            vec![Arg::Erased, Arg::Erased, Arg::Var(0), Arg::Var(1), Arg::Erased]))],
                        term: Box::new(Term::Ret(Arg::Var(2))),
                    }};
                    let p = Box::leak(Box::new(flatten(f, code, &|g| rt.builtin(g))));
                    assert!(matches!(p.ops[0], Op::RefWrite { .. }));
                    rt.fns[f as usize].code = Some(p);
                    rt.entry[f as usize] = Entry::Ir(p);
                    let (old, value) = (mk_string("old"), mk_string("new"));
                    inc(old); inc(value);
                    let cell = unsafe { alloc_cell(REF, old, bx(0)) };
                    unsafe {
                        set_cell_context(cell, context);
                        if persistent {
                            (*cell).rc = 0;
                            if !fail {
                                mark_mt(old);
                                dec(read_ref(cell, true));
                            }
                        }
                    }
                    let result = rt.call(f, &[cell as u64, value as u64]);
                    assert_eq!(result.is_err(), escaped && fail);
                    if let Ok(result) = result { assert_eq!(result, bx(0) as u64); }
                    assert_eq!(rt.host.calls, usize::from(escaped));
                    unsafe {
                        assert_eq!(*cell_val(cell), if escaped && fail { old } else { value });
                        assert_eq!(cell_context(cell), if escaped && !persistent { ESCAPED_CONTEXT } else { context });
                        if persistent { (*cell).rc = 1; }
                    }
                    dec(cell);
                    assert!(unsafe { sole_reference(old) && sole_reference(value) });
                    dec(old); dec(value);
                    assert!(rt.frames.is_empty());
                    assert_eq!(rt.stack.top, 0);
                }
            }
        }
    }

    #[test]
    fn literal_returns_preserve_values_and_caller_continuations() {
        for trace in [false, true] {
            for through_join in [false, true] {
                for case in 0..3 {
                    let (ty, literal, value) = match case {
                        0 => (Ty::U64, Lit::number(u64::MAX), u64::MAX),
                        1 => (Ty::Object, Lit::number(7), bx(7) as u64),
                        _ => {
                            let s = Lit::string("literal");
                            (Ty::Object, s, s.object().addr() as u64)
                        }
                    };
                    let mut rt = Rt::new(TestHost);
                    rt.trace = trace;
                    let leaf = ir(&mut rt, "literal_return", 1, vec![], vec![]);
                    let code = Code { params: vec![0], nvars: 3,
                        body: Block { instrs: vec![Instr::VDecl(1, ty.clone(), Expr::Lit(literal))],
                            term: Box::new(if through_join { Term::Jmp(0, vec![Arg::Var(1)]) }
                                else { Term::Ret(Arg::Var(1)) }) },
                        jps: vec![JoinPoint { params: vec![Param { x: 2, borrow: false, ty: ty.clone() }],
                            body: Block { instrs: vec![], term: Box::new(Term::Ret(Arg::Var(2))) } }] };
                    let p = Box::leak(Box::new(flatten(leaf, code, &|_| None)));
                    assert_eq!(p.ops.len(), 1);
                    assert!(matches!(p.ops[0], Op::ValRet { v } if v == value));
                    rt.fns[leaf as usize].code = Some(p);
                    rt.entry[leaf as usize] = Entry::Ir(p);
                    let caller = ir(&mut rt, "literal_caller", 1, vec![
                        Op::Fap { x: 1, f: leaf, a: 0, n: 1 }, Op::Ret { y: 1 }], vec![0]);
                    for f in [leaf, caller] { rt.fns[f as usize].head.as_mut().unwrap().ret = ty.clone(); }
                    for f in [leaf, caller] {
                        assert_eq!(rt.call_borrowing(f, &[0]).unwrap(), value);
                        assert!(rt.frames.is_empty());
                        assert_eq!(rt.stack.top, 0);
                    }
                }
            }
        }
    }

    #[test]
    fn constructor_returns_preserve_owned_fields_and_nested_return_frames() {
        for fields in [1, 2, 3, 8, 9, 12] {
            for fused in [false, true] {
                for nested in [false, true] {
                    for through_join in [false, true] {
                        let mut rt = Rt::new(TestHost);
                        let leaf = ir(&mut rt, "constructor_return", 1, vec![Op::Inc { x: 0, n: fields },
                            Op::Ctor { x: 1, cidx: 7, size: fields, scalar: 0, a: 0 }, Op::Ret { y: 1 }], vec![0; fields as usize]);
                        if fused {
                            let code = Code { params: vec![0], nvars: 3,
                                body: Block { instrs: vec![Instr::Inc(0, fields, false),
                                    Instr::VDecl(1, Ty::Object, Expr::Ctor(CtorInfo { name: bx(0), cidx: 7,
                                        size: fields, usize: 0, ssize: 0 }, vec![Arg::Var(0); fields as usize]))],
                                    term: Box::new(if through_join { Term::Jmp(0, vec![Arg::Var(1)]) }
                                        else { Term::Ret(Arg::Var(1)) }) },
                                jps: vec![JoinPoint { params: vec![Param { x: 2, borrow: false, ty: Ty::Object }],
                                    body: Block { instrs: vec![], term: Box::new(Term::Ret(Arg::Var(2))) } }] };
                            let p = Box::leak(Box::new(flatten(leaf, code, &|_| None)));
                            assert_eq!(p.ops.len(), 2);
                            assert!(matches!(p.ops[1], Op::CtorRet { cidx: 7, size, .. } if size == fields));
                            rt.fns[leaf as usize].code = Some(p);
                            rt.entry[leaf as usize] = Entry::Ir(p);
                        }
                        let caller = ir(&mut rt, "constructor_caller", 1, vec![
                            Op::Fap { x: 1, f: leaf, a: 0, n: 1 }, Op::Ret { y: 1 }], vec![0]);
                        for f in [leaf, caller] {
                            let head = rt.fns[f as usize].head.as_mut().unwrap();
                            head.ret = Ty::Object; head.params[0].ty = Ty::Object;
                        }
                        let input = mk_string("shared child");
                        let result = rt.call_borrowing(if nested { caller } else { leaf }, &[input as u64]).unwrap() as O;
                        unsafe {
                            assert_eq!(tag(result), 7);
                            for i in 0..fields as usize { assert_eq!(ctor_get(result, i), input); }
                            assert_eq!(ref_count(input), fields as i32 + 1);
                        }
                        assert!(rt.frames.is_empty());
                        assert_eq!(rt.stack.top, 0);
                        dec(result);
                        unsafe { assert_eq!(ref_count(input), 1); }
                        dec(input);
                    }
                }
            }
        }
    }

    #[test]
    fn primitive_tail_returns_preserve_ownership_and_caller_continuations() {
        fn identity(_: &mut Rt<TestHost>, a: &[u64]) -> R<u64> { Ok(a[0]) }
        for trace in [false, true] {
            for nested in [false, true] {
                let mut rt = Rt::new(TestHost);
                rt.trace = trace;
                let native = ir(&mut rt, "tail_identity", 1, vec![Op::Ret { y: 0 }], vec![]);
                rt.fns[native as usize].kind = Kind::Prim(identity, Own::Decl);
                rt.entry[native as usize] = Entry::Slow;
                let tail = ir(&mut rt, "primitive_tail", 1, vec![
                    Op::Tail { x: 1, f: native, a: 0, n: 1 }, Op::Unreachable], vec![0]);
                let caller = ir(&mut rt, "primitive_tail_caller", 1, vec![
                    Op::Fap { x: 1, f: tail, a: 0, n: 1 }, Op::Ret { y: 1 }], vec![0]);
                for f in [native, tail, caller] {
                    let head = rt.fns[f as usize].head.as_mut().unwrap();
                    head.ret = Ty::Object;
                    head.params[0].ty = Ty::Object;
                    head.params[0].borrow = false;
                }
                for _ in 0..2 {
                    let input = mk_string("tail result");
                    let result = rt.call_borrowing(if nested { caller } else { tail }, &[input as u64]).unwrap() as O;
                    assert_eq!(result, input);
                    unsafe { assert_eq!(ref_count(input), 2); }
                    dec(result); dec(input);
                    assert!(rt.frames.is_empty());
                    assert_eq!(rt.stack.top, 0);
                }
            }
        }
    }

    #[test]
    fn resolution_hashes_match_printed_prefixes_and_preserve_override_precedence() {
        use crate::name::{mk_num, mk_str};
        fn outer(_: &mut Rt<TestHost>, _: &[u64]) -> R<u64> { Ok(1) }
        fn inner(_: &mut Rt<TestHost>, _: &[u64]) -> R<u64> { Ok(2) }
        fn exact(_: &mut Rt<TestHost>, _: &[u64]) -> R<u64> { Ok(3) }
        let mut rt = Rt::new(TestHost);
        rt.over("λ.17.with.dots", exact, Own::Borrow);
        rt.over_specialized("Map.contains", outer, Own::Borrow);
        rt.over_specialized("Map.contains._at_.Env.realizeValue", inner, Own::Borrow);
        rt.over("Map.contains._at_.Env.realizeValue.spec_0", exact, Own::Borrow);
        let (of, anonymous) = (Obj::<crate::views::Name>::of_str, Obj::<crate::views::Name>::anonymous_impl);
        let numeric = mk_str(mk_num(mk_str(anonymous(), "λ"), 17), "with.dots");
        for (n, expected) in [
            (numeric, Some(3)),
            (of("λ.17.with.dots"), Some(3)),
            (of("Map.contains._at_.Other.spec_0"), Some(1)),
            (of("Map.contains._at_.Env.realizeValue.spec_0._redArg"), Some(2)),
            (of("Map.contains._at_.Env.realizeValue.spec_0"), Some(3)),
            (of("Map.contains.spec_0._at_.Other.spec_1"), Some(1)),
            (mk_str(anonymous(), ""), None),
            (mk_str(mk_str(anonymous(), ""), "tail"), None),
            (anonymous(), None),
        ] {
            let h = text_hashes(n.borrow(), &mut rt.name_prefixes);
            for &(prefix, hash) in &rt.name_prefixes {
                let mut bytes = Vec::new();
                rev_text(name_of(prefix), |b| bytes.push(b));
                assert_eq!(hash, hash_bytes(bytes.into_iter().rev()));
            }
            let selected = rt.override_of(n.borrow(), h).map(|(f, _)| f(&mut rt, &[]).unwrap());
            assert_eq!(selected, expected);
        }
    }

    #[test]
    fn colliding_image_names_keep_distinct_ids_after_linking_dynamic_functions() {
        use crate::views::Name;
        let a = Obj::<Name>::of_str("Cache.first").persist();
        let b = Obj::<Name>::of_str("Cache.second");
        // SAFETY: a name's cached hash, made to collide with `a`'s.
        unsafe { *ctor_scalar(b.borrow().raw(), 2, 0).cast::<u64>() = crate::name::hash(a); }
        let b = b.persist();
        let mut rt = Rt::new(TestHost);
        let first = rt.fun_id_of(a);
        let second = rt.fun_id_of(b);
        assert_ne!(first, second);
        let mut linked = Rt::new(TestHost);
        for name in [a, b] { linked.install_head(name, None, Kind::Ir, false); }
        linked.fns.finish_imports();
        let imported = &linked.fns[first as usize] as *const _;
        linked.imported_names = crate::load::FunctionIndex::new_prefix(&linked.fns, linked.fns.len());
        assert_eq!(linked.fun_id_of(a), first);
        assert_eq!(linked.fun_id_of(b), second);
        let c = Obj::<Name>::of_str("Cache.third").persist();
        assert_eq!(linked.fun_id_of(c), 2);
        assert_eq!(linked.find_name(c), Some(2));
        assert!(std::ptr::eq(imported, &linked.fns[first as usize]));
        assert!(linked.fns[2].name.same(c));
    }

    #[test]
    fn shared_import_base_keeps_runtime_changes_local() {
        let mut owner = Rt::new(TestHost);
        let name = Obj::<crate::views::Name>::of_str("Shared.import").persist();
        owner.install_head(name, None, Kind::Ir, false);
        owner.fns.finish_imports();
        let imported = &owner.fns[0] as *const _ as usize;
        let shared = owner.shared_functions();
        let copied = std::thread::spawn(move || {
            let mut worker = Rt::new(TestHost);
            let worker_name = Obj::<crate::views::Name>::of_str("Shared.import").persist();
            worker.install_head(worker_name, None, Kind::Ir, false);
            worker.fns.finish_imports();
            worker.install_shared_functions(shared);
            let base = &worker.fns[0] as *const _ as usize;
            worker.fns[0].kind = Kind::Missing;
            assert!(matches!(worker.fns[0].kind, Kind::Missing));
            base
        }).join().unwrap();
        assert_eq!(imported, copied);
        assert!(matches!(owner.fns[0].kind, Kind::Ir));
    }

    /// Another runtime over the same imports installs a runtime's own declarations and its replacement of an imported
    /// one by name, under its own IDs; a name only referenced is refused.
    #[test]
    fn local_decls_install_by_name_in_another_runtime() {
        use crate::images::mk_name;
        // `Decl.extern name params type entries`, no parameters, an object result, no extern entries.
        fn extern_decl(name: &str) -> O {
            unsafe {
                let d = alloc_ctor(1, 4, 0);
                ctor_set(d, 0, mk_name(name));
                ctor_set(d, 1, crate::prims::array::mk_array(&[]));
                ctor_set(d, 2, bx(7));
                ctor_set(d, 3, bx(0));
                d
            }
        }
        let source = |rt: &Rt<TestHost>, f: u32| rt.fns[f as usize].head.as_ref().unwrap().source();
        let mut owner = Rt::new(TestHost);
        owner.add_decl(extern_decl("Local.imported"));
        owner.fns.finish_imports();
        let replacement = extern_decl("Local.imported");
        owner.replace_decl(replacement);
        let local = extern_decl("Local.f");
        owner.add_decl(local);
        let referenced = owner.fun_id(mk_name("Local.referenced"));
        let decls = owner.local_decls();
        let (imported, f) = (owner.find(mk_name("Local.imported")).unwrap(), owner.find(mk_name("Local.f")).unwrap());
        // The owner replaces its declaration after the snapshot: the packet keeps the one it took alive.
        owner.replace_decl(extern_decl("Local.f"));
        unsafe { assert!(ref_count(local) < 0, "the packet's declaration is shared between threads"); }

        let mut worker = Rt::new(TestHost);
        worker.add_decl(extern_decl("Local.imported"));
        worker.fns.finish_imports();
        worker.fun_id(mk_name("Worker.first"));
        let ids = worker.install_local_decls(&decls);
        assert_eq!(ids[&imported], imported);
        assert_eq!(source(&worker, imported), replacement);
        assert_eq!(ids[&f], worker.find(mk_name("Local.f")).unwrap());
        assert_ne!(ids[&f], f, "the worker's own name took the next ID first");
        assert_eq!(source(&worker, ids[&f]), local);
        assert_eq!(decls.refused().iter().map(|&(id, _)| id).collect::<Vec<_>>(), [referenced]);
        assert!(!ids.contains_key(&referenced));
    }

    #[test]
    fn shared_imports_index_cold_directory_and_exclude_runtime_declarations() {
        let mut owner = Rt::new(TestHost);
        let imported = Obj::<crate::views::Name>::of_str("Shared.imported").persist();
        owner.install_head(imported, None, Kind::Ir, false);
        owner.fns.finish_imports();
        owner.by_name.insert(NameKey(imported.raw()), 0);
        let local = Obj::<crate::views::Name>::of_str("Shared.local").persist();
        owner.install_head(local, None, Kind::Ir, false);
        owner.by_name.insert(NameKey(local.raw()), 1);
        owner.inits.insert(0, 1);
        owner.reduced_original.insert(1, 0);
        let shared = owner.shared_imports();
        let mut worker = Rt::new(TestHost);
        worker.install_shared_imports(shared);
        assert_eq!(worker.find_name(imported), Some(0));
        assert_eq!(worker.find_name(local), None);
        assert!(worker.inits.is_empty());
        assert!(worker.init_order.is_empty());
        assert!(worker.reduced_original.is_empty());
    }

    #[test]
    fn specialization_overrides_can_target_one_owner() {
        fn native(_: &mut Rt<TestHost>, _: &[u64]) -> R<u64> { Ok(0) }
        let mut rt = Rt::new(TestHost);
        rt.over("Map.contains", native, Own::Borrow);
        rt.over_specialized("Map.contains._at_.Env.realizeValue", native, Own::Borrow);
        for name in ["Map.contains", "Map.contains._at_.Env.realizeValue.spec_0",
            "Map.contains._at_.Env.realizeValue.spec_0._redArg",
            "Map.contains._at_.Env.realizeValue._at_.Meta.funInfo.spec_1.spec_2"] {
            let n = Obj::<crate::views::Name>::of_str(name);
            let h = text_hashes(n.borrow(), &mut rt.name_prefixes);
            assert!(rt.override_of(n.borrow(), h).is_some(), "{name}");
        }
        let n = Obj::<crate::views::Name>::of_str("Map.contains._at_.Meta.dependsOn.spec_0");
        let h = text_hashes(n.borrow(), &mut rt.name_prefixes);
        assert!(rt.override_of(n.borrow(), h).is_none());
    }

    #[test]
    fn native_fallback_runs_the_original_reduced_body_with_its_ownership() {
        fn fallback(rt: &mut Rt<TestHost>, args: &[u64]) -> R<u64> { rt.fallback(args) }
        let mut rt = Rt::new(TestHost);
        let red = ir(&mut rt, "fallback._redArg", 1, vec![Op::Inc { x: 0, n: 1 }, Op::Ret { y: 0 }], vec![]);
        let full = ir(&mut rt, "fallback", 2, vec![Op::Fap { x: 0, f: red, a: 0, n: 1 }, Op::Ret { y: 0 }], vec![1]);
        let name = rt.fns[full as usize].name;
        rt.fns[red as usize].name = crate::name::mk_str(name.to_owned(), "_redArg").persist();
        rt.by_name.insert(NameKey(rt.fns[red as usize].name.raw()), red);
        for f in [red, full] {
            let name = rt.fns[f as usize].name;
            let h = rt.fns[f as usize].head.as_mut().unwrap();
            h.set_name(name);
            h.ret = Ty::Object;
            for p in &mut h.params { p.ty = Ty::Object; p.borrow = true; }
        }
        rt.fns[full as usize].head.as_mut().unwrap().params[0].ty = Ty::Erased;
        rt.fns[full as usize].kind = Kind::Prim(fallback, Own::Borrow);
        rt.entry[full as usize] = Entry::Slow;
        rt.link_reduced();
        let value = mk_string("retained");
        for f in [full, red] {
            let args = if f == full { vec![bx(0) as u64, value as u64] } else { vec![value as u64] };
            let out = rt.call_borrowing(f, &args).unwrap() as O;
            assert_eq!(out, value);
            unsafe { assert_eq!(ref_count(value), 2); }
            dec(out);
        }
        dec(value);
    }

    #[test]
    fn override_can_call_the_lean_export_of_an_extern() {
        fn fallback(rt: &mut Rt<TestHost>, args: &[u64]) -> R<u64> { rt.fallback(args) }
        let mut rt = Rt::new(TestHost);
        rt.over("opaque", fallback, Own::Borrow);
        let f = named(&mut rt, "opaque");
        rt.fns[f as usize].head = Some(DeclHead::new(rt.fns[f as usize].name, vec![Param { x: 0, borrow: true, ty: Ty::Object }], Ty::Object, Some(vec!["exported".into()])).into());
        let imp = ir(&mut rt, "implementation", 1, vec![Op::Ret { y: 0 }], vec![]);
        let head = rt.fns[imp as usize].head.as_mut().unwrap();
        head.params[0].ty = Ty::Object;
        head.params[0].borrow = false;
        head.ret = Ty::Object;
        rt.export(f, imp);

        let value = mk_string("borrowed by the extern");
        let result = rt.call_borrowing(f, &[value as u64]).unwrap() as O;
        assert_eq!(result, value);
        unsafe { assert_eq!(ref_count(value), 2); }
        dec(result);
        dec(value);
    }

    #[test]
    fn borrowed_native_calls_keep_arguments_results_and_error_frames_alive() {
        fn project(rt: &mut Rt<TestHost>, a: &[u64]) -> R<u64> {
            assert_eq!(rt.name_of(rt.current()), "borrowed_project");
            let value = unsafe { ctor_get(a[0] as O, 0) };
            inc(value);
            Ok(value as u64)
        }
        fn fail(_: &mut Rt<TestHost>, _: &[u64]) -> R<u64> { trap("borrowed failure") }
        fn clock() -> u64 { 0 }
        for profiled in [false, true] {
            let mut rt = Rt::new(TestHost);
            if profiled { rt.profile = Some(Profile::new(1, clock)); }
            let f = ir(&mut rt, "borrowed_project", 1, vec![], vec![]);
            let param = &mut rt.fns[f as usize].head.as_mut().unwrap().params[0];
            param.ty = Ty::Object; param.borrow = false;
            rt.fns[f as usize].kind = Kind::Prim(project, Own::Borrow);
            rt.fns[f as usize].host = true;
            let child = mk_string("child");
            let parent = unsafe { alloc_ctor(0, 1, 0) };
            unsafe { ctor_set(parent, 0, child); }
            for _ in 0..3 {
                let out = rt.call_borrowing(f, &[parent as u64]).unwrap() as O;
                assert_eq!(out, child);
                unsafe { assert_eq!(ref_count(parent), 1); assert_eq!(ref_count(child), 2); }
                dec(out);
                assert!(rt.frames.is_empty());
            }
            rt.fns[f as usize].kind = Kind::Prim(fail, Own::Borrow);
            rt.entry[f as usize] = Entry::Slow;
            for _ in 0..3 {
                inc(parent);
                assert_eq!(rt.call(f, &[parent as u64]).unwrap_err().0, "borrowed failure");
                unsafe { assert_eq!(ref_count(parent), 1); }
            }
            dec(parent);
            assert!(rt.frames.is_empty());
            assert_eq!(rt.trapped_frames, [f]);
        }
    }

    #[test]
    fn failed_native_calls_release_owned_arguments_through_ir_and_abi_adapters() {
        fn fail(_: &mut Rt<TestHost>, _: &[u64]) -> R<u64> { trap("native failure") }
        fn clock() -> u64 { 0 }
        for profiled in [false, true] {
            for adapter in 0..3 {
                let mut rt = Rt::new(TestHost);
                if profiled { rt.profile = Some(Profile::new(1, clock)); }
                let target = ir(&mut rt, "failed_native", 1, vec![], vec![]);
                rt.fns[target as usize].kind = Kind::Prim(fail, Own::Borrow);
                rt.fns[target as usize].host = true;
                rt.entry[target as usize] = Entry::Slow;
                let param = &mut rt.fns[target as usize].head.as_mut().unwrap().params[0];
                param.ty = Ty::Object;
                param.borrow = adapter != 0;
                let callee = if adapter == 0 { target } else {
                    let f = ir(&mut rt, "owned_adapter", 1, vec![], vec![]);
                    let param = &mut rt.fns[f as usize].head.as_mut().unwrap().params[0];
                    param.ty = Ty::Object;
                    param.borrow = false;
                    rt.fns[f as usize].kind = if adapter == 1 { Kind::Alias(target) } else { Kind::Expand(target) };
                    rt.entry[f as usize] = Entry::Slow;
                    f
                };
                let caller = ir(&mut rt, "failed_ir_caller", 1, vec![
                    Op::Fap { x: 1, f: callee, a: 0, n: 1 }, Op::Ret { y: 1 },
                ], vec![0]);
                // The first call resolves the primitive; subsequent calls take its cached entry.
                for f in [callee, caller, caller] {
                    let value = mk_string("owned argument");
                    inc(value);
                    assert_eq!(rt.call(f, &[value as u64]).unwrap_err().0, "native failure");
                    unsafe { assert_eq!(ref_count(value), 1); }
                    dec(value);
                    assert!(rt.frames.is_empty());
                    assert!(rt.trap_frames().starts_with("failed_native"));
                    assert_eq!(rt.stack.top, 0);
                }
            }
        }
    }

    #[test]
    fn owned_projection_transfers_unique_fields_and_preserves_shared_aliases() {
        for index in 0..2 {
            for count in 1..=3 {
                for shared in [false, true] {
                    for fused in [false, true] {
                        let mut rt = Rt::new(TestHost);
                        let f = ir(&mut rt, "owned_projection", 1, vec![
                            Op::ProjInc { x: 1, i: index, y: 0, n: count },
                            Op::Dec { x: 0 }, Op::Ret { y: 1 },
                        ], vec![]);
                        if fused {
                            let code = Code {
                                params: vec![0], nvars: 2, jps: vec![],
                                body: Block {
                                    instrs: vec![Instr::VDecl(1, Ty::Object, Expr::Proj(index, 0)), Instr::Inc(1, count, false), Instr::Dec(0, 1, false)],
                                    term: Box::new(Term::Ret(Arg::Var(1))),
                                },
                            };
                            let p = Box::leak(Box::new(flatten(f, code, &|_| None)));
                            assert!(matches!(p.ops[0], Op::TakeProj { .. }));
                            assert_eq!(p.ops.len(), 2);
                            rt.fns[f as usize].code = Some(p);
                            rt.entry[f as usize] = Entry::Ir(p);
                        }
                        let value = mk_string("field");
                        let parent = unsafe { alloc_ctor(0, 2, 0) };
                        // Both fields alias `value`, whose caller also keeps a reference.
                        inc(value); inc(value);
                        unsafe { ctor_set(parent, 0, value); ctor_set(parent, 1, value); }
                        if shared { inc(parent); }
                        let result = rt.call(f, &[parent as u64]).unwrap() as O;
                        assert_eq!(result, value);
                        unsafe { assert_eq!(ref_count(value), 1 + count as i32 + if shared { 2 } else { 0 }); }
                        if shared {
                            unsafe { assert_eq!(ctor_get(parent, 0), value); assert_eq!(ctor_get(parent, 1), value); }
                            dec(parent);
                        }
                        for _ in 0..count { dec(result); }
                        unsafe { assert_eq!(ref_count(value), 1); }
                        dec(value);
                    }
                }
            }
        }
    }

    #[test]
    fn resolved_native_closures_release_owned_arguments_and_unwind_errors() {
        fn fields(rt: &mut Rt<TestHost>, args: &[u64]) -> R<u64> {
            assert_eq!(rt.name_of(rt.current()), "closure_fields");
            let out = unsafe { alloc_ctor(0, args.len(), 0) };
            for (i, &value) in args.iter().enumerate() {
                inc(value as O);
                unsafe { ctor_set(out, i, value as O); }
            }
            Ok(out as u64)
        }
        fn fail(_: &mut Rt<TestHost>, _: &[u64]) -> R<u64> { trap("closure failure") }
        fn clock() -> u64 { 0 }
        for profiled in [false, true] {
            for fixed in [0, 2, INLINE + 1] {
                for shared in [false, true] {
                    let mut rt = Rt::new(TestHost);
                    if profiled { rt.profile = Some(Profile::new(1, clock)); }
                    rt.prim("closure_fields", fields, Own::Borrow);
                    rt.prim("closure_failure", fail, Own::Borrow);
                    let f = named(&mut rt, "closure_fields");
                    let n = fixed + 2;
                    rt.fns[f as usize].head = Some(DeclHead::new(rt.fns[f as usize].name, (0..n as u32).map(|x| Param { x, borrow: false, ty: [Ty::Object, Ty::Struct, Ty::Union][x as usize % 3] }).collect(), Ty::Object, None).into());
                    // Exercise both initial resolution and the cached primitive entry.
                    for _ in 0..2 {
                        let values: Vec<_> = (0..n).map(|i| mk_string(&format!("argument {i}"))).collect();
                        let closure = unsafe { alloc_closure(f as usize, n as u16, fixed as u16) };
                        for (i, &value) in values[..fixed].iter().enumerate() {
                            inc(value);
                            unsafe { *closure_args(closure).add(i) = value; }
                        }
                        if shared { inc(closure); }
                        for &value in &values[fixed..] { inc(value); }
                        let result = rt.apply(closure, &values[fixed..]).unwrap();
                        unsafe { for (i, &value) in values.iter().enumerate() { assert_eq!(ctor_get(result, i), value); } }
                        dec(result);
                        if shared { dec(closure); }
                        for value in values { unsafe { assert_eq!(ref_count(value), 1); } dec(value); }
                        assert!(rt.frames.is_empty());
                    }
                    let fail = named(&mut rt, "closure_failure");
                    rt.fns[fail as usize].head = Some(DeclHead::new(rt.fns[fail as usize].name, (0..n as u32).map(|x| Param { x, borrow: false, ty: [Ty::Object, Ty::Struct, Ty::Union][x as usize % 3] }).collect(), Ty::Object, None).into());
                    for _ in 0..2 {
                        let values: Vec<_> = (0..n).map(|i| mk_string(&format!("failed argument {i}"))).collect();
                        let closure = unsafe { alloc_closure(fail as usize, n as u16, fixed as u16) };
                        for (i, &value) in values[..fixed].iter().enumerate() {
                            inc(value);
                            unsafe { *closure_args(closure).add(i) = value; }
                        }
                        if shared { inc(closure); }
                        for &value in &values[fixed..] { inc(value); }
                        assert_eq!(rt.apply(closure, &values[fixed..]).unwrap_err().0, "closure failure");
                        if shared { dec(closure); }
                        for value in values { unsafe { assert_eq!(ref_count(value), 1); } dec(value); }
                        assert!(rt.frames.is_empty());
                        assert_eq!(rt.trap_frames(), "closure_failure");
                    }
                }
            }
        }
    }

    #[test]
    fn closure_application_transfers_unique_captures_and_keeps_shared_captures_alive() {
        fn capture(_: &mut Rt<TestHost>, args: &[u64]) -> R<u64> {
            let value = args[0] as O;
            assert_eq!(unsafe { is_exclusive(value) }, unbx(args[1] as O) == 1);
            assert_eq!(unsafe { ctor_get(value, 0) }, bx(19));
            Ok(value as u64)
        }
        let mut rt = Rt::new(TestHost);
        rt.prim("capture", capture, Own::Decl);
        let f = named(&mut rt, "capture");
        rt.fns[f as usize].head = Some(DeclHead::new(rt.fns[f as usize].name, (0..3).map(|x| Param { x, borrow: false, ty: Ty::TObject }).collect(), Ty::TObject, None).into());
        for fixed in 0..=1 {
            for shared in [false, true] {
                for partial in [false, true] {
                    unsafe {
                        let value = alloc_ctor(0, 1, 0);
                        ctor_set(value, 0, bx(19));
                        let closure = alloc_closure(f as usize, 3, fixed);
                        if fixed != 0 { *closure_args(closure) = value; }
                        if shared { inc(closure); }
                        let mut args = Vec::new();
                        if fixed == 0 { args.push(value); }
                        args.extend([bx(usize::from(!(shared && fixed != 0))), bx(0)]);
                        let result = if partial {
                            let next = rt.apply(closure, &args[..1]).unwrap();
                            rt.apply(next, &args[1..]).unwrap()
                        } else { rt.apply(closure, &args).unwrap() };
                        assert_eq!(result, value);
                        dec(result);
                        if shared { dec(closure); }
                    }
                }
            }
        }
    }

    #[test]
    fn literal_pairs_preserve_scalar_object_and_branch_values() {
        fn check(_: &mut Rt<TestHost>, a: &[u64]) -> R<u64> {
            assert_eq!(a[0], u64::MAX);
            assert_eq!(unsafe { str_ref(a[1] as O) }, "literal pair");
            assert_eq!(a[2], bx(7) as u64);
            Ok(a[3])
        }
        let mut rt = Rt::new(TestHost);
        rt.prim("check_literals", check, Own::Borrow);
        let check = named(&mut rt, "check_literals");
        let (number, text) = (Lit::number(u64::MAX), Lit::string("literal pair"));
        let alts = (0..2).map(|branch| (Some(branch), false, Block {
            instrs: vec![
                Instr::VDecl(1, Ty::U64, Expr::Lit(number)),
                Instr::VDecl(2, Ty::Object, Expr::Lit(text)),
                Instr::VDecl(3, Ty::Object, Expr::Ctor(CtorInfo {
                    name: bx(0), cidx: 7, size: 0, usize: 0, ssize: 0,
                }, vec![])),
                Instr::VDecl(4, Ty::U8, Expr::Lit(Lit::number(branch as u64))),
                Instr::VDecl(5, Ty::U8, Expr::Fap(check, (1..=4).map(Arg::Var).collect())),
            ],
            term: Box::new(Term::Ret(Arg::Var(5))),
        })).collect();
        let f = named(&mut rt, "literal_branches");
        let code = Code { params: vec![0], nvars: 6, jps: vec![], body: Block {
            instrs: vec![], term: Box::new(Term::Case(bx(0), 0, Ty::U8, alts)),
        }};
        let p = flatten(f, code, &|_| None);
        assert_eq!(std::mem::size_of::<Op>(), 32);
        assert_eq!(p.ops.iter().filter(|op| matches!(op, Op::ValPair { .. })).count(), 4);
        let p = Box::leak(Box::new(p));
        rt.fns[f as usize].head = Some(DeclHead::new(rt.fns[f as usize].name, vec![Param { x: 0, borrow: false, ty: Ty::U8 }], Ty::U8, None).into());
        rt.fns[f as usize].kind = Kind::Ir;
        rt.fns[f as usize].code = Some(p);
        rt.entry[f as usize] = Entry::Ir(p);
        for branch in [0, 1, 0, 1] { assert_eq!(rt.call(f, &[branch]).unwrap(), branch); }
    }

    #[test]
    fn projection_pairs_preserve_dependencies_external_views_and_ownership_fusion() {
        struct ProjectionHost(Vec<usize>);
        impl Host for ProjectionHost {
            fn can_hold_local_handles(&self) -> bool { false }
            fn ext_tag(_: &mut Rt<Self>, _: O) -> R<usize> { unreachable!() }
            fn ext_proj(rt: &mut Rt<Self>, o: O, i: usize) -> R<O> {
                rt.host.0.push(i);
                unsafe { Ok(ctor_get(external_data(o) as O, i)) }
            }
            fn ext_sproj(_: &mut Rt<Self>, _: O, _: usize, _: usize) -> R<u64> { unreachable!() }
        }
        for dependent in [false, true] {
            for incremented in [false, true] {
                let mut rt = Rt::new(ProjectionHost(Vec::new()));
                let child = unsafe { alloc_ctor(0, 2, 0) };
                let root = unsafe { alloc_ctor(0, 2, 0) };
                unsafe {
                    ctor_set(child, 0, bx(5)); ctor_set(child, 1, bx(7));
                    ctor_set(root, 0, child); ctor_set(root, 1, bx(9));
                }
                let external = unsafe { alloc_external(73, root as usize) };
                let mut instrs = vec![
                    Instr::VDecl(1, Ty::TObject, Expr::Proj(0, 0)),
                    Instr::VDecl(2, Ty::TObject, Expr::Proj(1, if dependent { 1 } else { 0 })),
                ];
                if incremented { instrs.push(Instr::Inc(2, 1, false)); }
                instrs.push(Instr::VDecl(3, Ty::U32, Expr::Unbox(2)));
                let code = Code { params: vec![0], nvars: 4, jps: vec![],
                    body: Block { instrs, term: Box::new(Term::Ret(Arg::Var(3))) } };
                for fused in [false, true] {
                    let f = rt.fun_id(crate::images::mk_name(if fused { "paired" } else { "separate" }));
                    let mut p = flatten(f, code.clone(), &|_| None);
                    assert_eq!(matches!(p.ops[0], Op::ProjPair { .. }), !incremented);
                    if incremented { assert!(matches!(p.ops[1], Op::ProjInc { .. })); }
                    if !fused {
                        p.ops = p.ops.into_iter().flat_map(|op| match op {
                            Op::ProjPair { first: [x, i, y], second: [next, j, z] } => vec![
                                Op::Proj { x, i, y }, Op::Proj { x: next, i: j, y: z }],
                            op => vec![op],
                        }).collect();
                    }
                    let p = Box::leak(Box::new(p));
                    rt.fns[f as usize].head = Some(DeclHead::new(rt.fns[f as usize].name, vec![Param { x: 0, borrow: true, ty: Ty::TObject }], Ty::U32, None).into());
                    rt.fns[f as usize].kind = Kind::Ir;
                    rt.fns[f as usize].code = Some(p);
                    rt.entry[f as usize] = Entry::Ir(p);
                    for input in [root, external] {
                        rt.host.0.clear();
                        assert_eq!(rt.call_borrowing(f, &[input as u64]).unwrap(), if dependent { 7 } else { 9 });
                        if input == external { assert_eq!(rt.host.0, if dependent { vec![0] } else { vec![0, 1] }); }
                        else { assert!(rt.host.0.is_empty()); }
                        unsafe { assert_eq!(ref_count(root), 1); assert_eq!(ref_count(child), 1); }
                    }
                }
                dec(external); dec(root);
            }
        }
    }

    #[test]
    fn sharing_branches_preserve_results_default_order_and_reference_counts() {
        let mut rt = Rt::new(TestHost);
        for default_first in [false, true] {
            for explicit in 0..=1 {
                let f = ir(&mut rt, "sharing_branch", 1, vec![], vec![]);
                let selected = Block { instrs: vec![], term: Box::new(Term::Ret(Arg::Var(1))) };
                let default = Block { instrs: vec![Instr::VDecl(2, Ty::U64, Expr::Lit(Lit::number(17)))],
                    term: Box::new(Term::Ret(Arg::Var(2))) };
                let mut alts = vec![(Some(explicit), false, selected), (None, false, default)];
                if default_first { alts.reverse(); }
                let code = Code { params: vec![0], nvars: 3, jps: vec![], body: Block {
                    instrs: vec![Instr::VDecl(1, Ty::U8, Expr::IsShared(0))],
                    term: Box::new(Term::Case(bx(0), 1, Ty::U8, alts)),
                } };
                let p = Box::leak(Box::new(flatten(f, code, &|_| None)));
                assert!(matches!(p.ops[0], Op::SharedCase { .. }));
                rt.fns[f as usize].code = Some(p);
                rt.entry[f as usize] = Entry::Ir(p);
                let value = mk_string("shared input");
                for shared in [false, true] {
                    if shared { inc(value); }
                    let result = rt.call(f, &[value as u64]).unwrap();
                    assert_eq!(result, if !default_first && u32::from(shared) == explicit { u64::from(shared) } else { 17 });
                    unsafe { assert_eq!(ref_count(value), if shared { 2 } else { 1 }); }
                    if shared { dec(value); }
                }
                dec(value);
            }
        }
    }

    #[test]
    fn boolean_branch_fusion_preserves_live_results_defaults_and_large_numbers() {
        let mut rt = Rt::new(TestHost);
        let lt = crate::prims::num::nat_lt::<TestHost>();
        rt.prim("test_nat_lt", lt.imp, Own::Typed(lt.sig));
        let cmp = named(&mut rt, "test_nat_lt");
        rt.fns[cmp as usize].head = Some(DeclHead::new(rt.fns[cmp as usize].name, (0..2).map(|x| Param { x, borrow: true, ty: Ty::TObject }).collect(), Ty::U8, None).into());
        let big = crate::prims::num::mk_nat_u64(u64::MAX);
        for explicit in 0..=1 {
            let f = named(&mut rt, &format!("branch{explicit}"));
            rt.fns[f as usize].kind = Kind::Ir;
            rt.fns[f as usize].head = Some(DeclHead::new(rt.fns[f as usize].name, (0..2).map(|x| Param { x, borrow: true, ty: Ty::TObject }).collect(), Ty::U64, None).into());
            let code = Code {
                params: vec![0, 1], nvars: 3,
                body: Block {
                    instrs: vec![Instr::VDecl(2, Ty::U8, Expr::Fap(cmp, vec![Arg::Var(0), Arg::Var(1)]))],
                    term: Box::new(Term::Case(bx(0), 2, Ty::U8, vec![
                        (Some(explicit), false, Block { instrs: vec![], term: Box::new(Term::Ret(Arg::Var(2))) }),
                        (None, false, Block { instrs: vec![], term: Box::new(Term::Ret(Arg::Var(0))) }),
                    ])),
                },
                jps: vec![],
            };
            let p = Box::leak(Box::new(flatten(f, code, &|g| (g == cmp).then_some(Bi::NatLt))));
            assert!(matches!(p.ops[0], Op::BiCase { .. }));
            rt.fns[f as usize].code = Some(p);
            rt.entry[f as usize] = Entry::Ir(p);
            for a in [bx(0), bx(1), bx(2), big] {
                for b in [bx(0), bx(1), bx(2), big] {
                    let less = crate::prims::num::big(a) < crate::prims::num::big(b);
                    let expected = if u32::from(less) == explicit { u64::from(less) } else { a as u64 };
                    assert_eq!(rt.call(f, &[a as u64, b as u64]).unwrap(), expected);
                }
            }
        }
        dec(big);
    }

    #[test]
    fn run_meter_separates_reentrant_ir_callbacks_and_caught_errors_on_fast_calls() {
        use std::sync::atomic::{AtomicU64, Ordering};
        static CLOCK: AtomicU64 = AtomicU64::new(0);
        static CLOCK_READS: AtomicU64 = AtomicU64::new(0);
        fn clock() -> u64 { CLOCK_READS.fetch_add(1, Ordering::Relaxed); CLOCK.load(Ordering::Relaxed) }
        fn step(_: &mut Rt<TestHost>, _: &[u64]) -> R<u64> {
            CLOCK.fetch_add(7, Ordering::Relaxed);
            Ok(42)
        }
        fn callback(rt: &mut Rt<TestHost>, _: &[u64]) -> R<u64> {
            CLOCK.fetch_add(10, Ordering::Relaxed);
            let native = named(rt, "meter_native_step");
            let reads = CLOCK_READS.load(Ordering::Relaxed);
            rt.call(native, &[])?;
            assert_eq!(CLOCK_READS.load(Ordering::Relaxed), reads, "native calls stay in the native span");
            let worker = named(rt, "meter_worker");
            let value = rt.call_ir(worker, &[0])?;
            assert_eq!(rt.call_applied(worker, &[0])?, value);
            CLOCK.fetch_add(20, Ordering::Relaxed);
            let missing = named(rt, "meter_missing");
            assert!(rt.call(missing, &[]).is_err());
            CLOCK.fetch_add(3, Ordering::Relaxed);
            Ok(value)
        }
        let mut rt = Rt::new(TestHost);
        let prim = ir(&mut rt, "meter_step", 0, vec![Op::Ret { y: 0 }], vec![]);
        rt.fns[prim as usize].kind = Kind::Prim(step, Own::Borrow);
        let native = ir(&mut rt, "meter_native_step", 0, vec![Op::Ret { y: 0 }], vec![]);
        rt.fns[native as usize].kind = Kind::Prim(step, Own::Borrow);
        rt.fns[native as usize].host = true;
        ir(&mut rt, "meter_worker", 1, vec![Op::Fap { x: 0, f: prim, a: 0, n: 0 }, Op::Ret { y: 0 }], vec![]);
        let host = ir(&mut rt, "meter_callback", 0, vec![Op::Ret { y: 0 }], vec![]);
        rt.fns[host as usize].kind = Kind::Prim(callback, Own::Borrow);
        rt.fns[host as usize].host = true;
        let root = ir(&mut rt, "meter_root", 1, vec![Op::Fap { x: 0, f: host, a: 0, n: 0 }, Op::Ret { y: 0 }], vec![]);
        rt.meter = Some(RunMeter::new(clock));
        for _ in 0..2 {
            CLOCK.fetch_add(1000, Ordering::Relaxed);
            assert_eq!(rt.call(root, &[0]).unwrap(), 42);
            assert!(rt.frames.is_empty());
            assert_eq!(rt.meter.as_ref().unwrap().kind, 0);
        }
        assert_eq!(rt.meter.as_ref().unwrap().totals(), [28, 80]);
        assert!(matches!(rt.entry[host as usize], Entry::Prim(..)));
        assert!(rt.profile.is_none());
    }

    #[test]
    fn category_profile_counts_native_callbacks_and_errors() {
        use std::sync::atomic::{AtomicU64, Ordering};
        static CLOCK: AtomicU64 = AtomicU64::new(0);
        fn clock() -> u64 { CLOCK.load(Ordering::Relaxed) }
        fn work(_: &mut Rt<TestHost>, a: &[u64]) -> R<u64> {
            CLOCK.fetch_add(200, Ordering::Relaxed);
            if a[0] == bx(0) as u64 { Ok(bx(7) as u64) } else { trap("profiled error") }
        }
        let mut rt = Rt::new(TestHost);
        let profileit = crate::prims::sys::profileit::<TestHost>();
        rt.prim("category", profileit.imp, Own::Typed(profileit.sig));
        let profile = named(&mut rt, "category");
        let work_id = named(&mut rt, "work");
        rt.fns[work_id as usize].kind = Kind::Prim(work, Own::Decl);
        rt.fns[work_id as usize].host = true;
        rt.categories = Some(CategoryProfile::new(clock));
        rt.meter = Some(RunMeter::new(clock));
        let category = mk_string("compiler phase");
        for fail in [false, true] {
            let action = unsafe { alloc_closure(work_id as usize, 2, 1) };
            unsafe { *closure_args(action) = bx(usize::from(fail)); }
            let result = rt.call(profile, &[bx(0) as u64, category as u64, bx(0) as u64, action as u64, bx(0) as u64]);
            if fail { assert_eq!(result.unwrap_err().0, "profiled error"); }
            else { assert_eq!(result.unwrap(), bx(7) as u64); }
        }
        assert_eq!(rt.categories.as_ref().unwrap().totals["compiler phase"], [2, 400, 0, 400]);
        dec(category);
    }

    #[test]
    fn closure_tail_calls_preserve_shared_captures_and_parent_return_words() {
        for trace in [false, true] {
            for shared in [false, true] {
                let mut rt = Rt::new(TestHost);
                rt.trace = trace;
                let target = ir(&mut rt, "captured_tail_target", 2, vec![], vec![]);
                let p = Box::leak(Box::new(Prog { ops: vec![Op::Ret { y: 0 }], args: vec![], tables: vec![], nvars: 8, np: 2, erased: false }));
                rt.fns[target as usize].code = Some(p);
                rt.entry[target as usize] = Entry::Ir(p);
                let tail = ir(&mut rt, "captured_tail_apply", 2, vec![], vec![]);
                let code = Code { params: vec![0, 1], nvars: 3, jps: vec![], body: Block {
                    instrs: vec![Instr::VDecl(2, Ty::Object, Expr::Ap(0, vec![Arg::Var(1)]))],
                    term: Box::new(Term::Ret(Arg::Var(2))),
                }};
                let p = Box::leak(Box::new(flatten(tail, code, &|_| None)));
                assert!(matches!(p.ops[0], Op::TailAp { .. }));
                rt.fns[tail as usize].code = Some(p);
                rt.entry[tail as usize] = Entry::Ir(p);
                let parent = ir(&mut rt, "captured_tail_parent", 2, vec![
                    Op::Fap { x: 0, f: tail, a: 0, n: 2 }, Op::Ret { y: 0 },
                ], vec![0, 1]);
                for id in [target, tail, parent] {
                    let head = rt.fns[id as usize].head.as_mut().unwrap();
                    head.ret = Ty::Object;
                    for p in &mut head.params { p.ty = Ty::Object; p.borrow = false; }
                }
                let capture = mk_string("shared tail capture");
                let closure = unsafe { alloc_closure(target as usize, 2, 1) };
                unsafe { *closure_args(closure) = capture; }
                if shared { inc(closure); }
                let result = rt.call(parent, &[closure as u64, bx(0) as u64]).unwrap() as O;
                assert_eq!(result, capture);
                assert_eq!(unsafe { ref_count(capture) }, if shared { 2 } else { 1 });
                if shared { assert_eq!(unsafe { *closure_args(closure) }, capture); dec(closure); }
                dec(result);
                assert_eq!(rt.stack.top, 0);
                assert!(rt.frames.is_empty());
            }
        }
    }

    #[test]
    fn closure_tail_calls_transfer_captures_and_bound_the_stack() {
        fn check(rt: &mut Rt<TestHost>, a: &[u64]) -> R<u64> {
            #[cfg(not(feature = "rc-check"))]
            { assert!(rt.frames.len() <= 3); assert!(rt.stack.top <= 10); }
            assert_eq!(unsafe { str_bytes(a[0] as O) }, b"tail capture");
            assert!(unsafe { is_exclusive(a[0] as O) });
            Ok(a[0])
        }
        for nested in [false, true] {
            let mut rt = Rt::new(TestHost);
            rt.prim("tail_closure_check", check, Own::Decl);
            let sub = crate::prims::num::nat_sub::<TestHost>();
            rt.prim("Nat.sub", sub.imp, Own::Typed(sub.sig));
            let leaf = named(&mut rt, "tail_closure_check");
            let subtract = named(&mut rt, "Nat.sub");
            let f = named(&mut rt, "tail_closure_loop");
            ir(&mut rt, "tail_closure_loop", 2, vec![], vec![]);
            let mut program = Prog { ops: vec![
                Op::Case { y: 1, t: 0, len: 1 },
                Op::Val { x: 2, v: bx(1) as u64 },
                Op::Bi2 { x: 1, bi: Bi::NatSub, y: 1, z: 2, n: 2, f: subtract },
                Op::Pap { x: 3, f, a: 0, n: 1 },
                Op::TailAp { x: 0, c: 3, a: 1, n: 1 },
                Op::Fap { x: 0, f: leaf, a: 0, n: 1 },
                Op::Ret { y: 0 },
            ], args: vec![0, 1], tables: vec![], nvars: 4, np: 2, erased: false };
            program.tables = case_targets(&program.ops, [5, 1]);
            let p = Box::leak(Box::new(program));
            rt.fns[f as usize].code = Some(p);
            rt.entry[f as usize] = Entry::Ir(p);
            let parent = ir(&mut rt, "tail_closure_parent", 2, vec![
                Op::Fap { x: 0, f, a: 0, n: 2 }, Op::Ret { y: 0 },
            ], vec![0, 1]);
            for id in [f, parent] {
                let head = rt.fns[id as usize].head.as_mut().unwrap();
                head.ret = Ty::Object;
                for p in &mut head.params { p.ty = Ty::Object; p.borrow = false; }
            }
            let count = if cfg!(feature = "rc-check") { 10 } else { 100_000 };
            let capture = mk_string("tail capture");
            let result = rt.call(if nested { parent } else { f }, &[capture as u64, bx(count) as u64]).unwrap() as O;
            assert_eq!(result, capture);
            assert_eq!(unsafe { ref_count(capture) }, 1);
            dec(result);
            assert_eq!(rt.stack.top, 0);
            assert!(rt.frames.is_empty());
        }
    }

    #[test]
    fn native_closure_calls_transfer_shared_captures_and_frame_arguments_once() {
        fn collect(_: &mut Rt<TestHost>, a: &[u64]) -> R<u64> {
            Ok(crate::prims::array::mk_array(unsafe { std::slice::from_raw_parts(a.as_ptr().cast(), a.len()) }) as u64)
        }
        fn collect_borrowed(rt: &mut Rt<TestHost>, a: &[u64]) -> R<u64> {
            for &value in a { inc(value as O); }
            collect(rt, a)
        }
        for fixed in [0, 1, 8, 13] {
            for count in [0, 1, 6, 13] {
                for (shared, tail, trace, borrowed) in (0..16).map(|bits| (bits & 1 != 0, bits & 2 != 0, bits & 4 != 0, bits & 8 != 0)) {
                    let mut rt = Rt::new(TestHost);
                    rt.trace = trace;
                    let target = ir(&mut rt, "collect_closure", fixed + count, vec![], vec![]);
                    let head = rt.fns[target as usize].head.as_mut().unwrap();
                    head.ret = Ty::Object;
                    for param in &mut head.params { param.ty = Ty::Object; param.borrow = false; }
                    rt.fns[target as usize].kind = Kind::Prim(if borrowed { collect_borrowed } else { collect }, if borrowed { Own::Borrow } else { Own::Decl });
                    rt.entry[target as usize] = Entry::Slow;
                    let caller = ir(&mut rt, "apply_native_closure", count + 1, vec![], vec![]);
                    let op = if tail { Op::TailAp { x: count + 1, c: 0, a: 0, n: count } }
                        else { Op::Ap { x: count + 1, c: 0, a: 0, n: count } };
                    let code = Box::leak(Box::new(Prog { ops: vec![op, Op::Ret { y: count + 1 }], args: (1..=count).collect(), tables: vec![], nvars: count + 2, np: count + 1, erased: false }));
                    rt.fns[caller as usize].code = Some(code);
                    rt.entry[caller as usize] = Entry::Ir(code);
                    for _ in 0..2 {
                        let values: Vec<_> = (0..fixed + count).map(|i| mk_string(&format!("value {i}"))).collect();
                        let closure = unsafe { alloc_closure(target as usize, (fixed + count) as u16, fixed as u16) };
                        for (i, &value) in values[..fixed as usize].iter().enumerate() {
                            inc(value);
                            unsafe { *closure_args(closure).add(i) = value; }
                        }
                        if shared { inc(closure); }
                        let mut args = vec![closure as u64];
                        args.extend(values[fixed as usize..].iter().map(|&value| { inc(value); value as u64 }));
                        let result = rt.call(caller, &args).unwrap() as O;
                        unsafe {
                            assert_eq!(array_size(result), values.len());
                            for (i, &value) in values.iter().enumerate() { assert_eq!(array_get(result, i), value); }
                        }
                        dec(result);
                        if shared { dec(closure); }
                        for value in values { assert!(unsafe { is_exclusive(value) }); dec(value); }
                        assert!(rt.frames.is_empty());
                        assert_eq!(rt.stack.top, 0);
                    }
                }
            }
        }
    }

    #[test]
    fn partial_applications_transfer_captures_and_read_the_current_signature() {
        for n in 0..=16u32 {
            for trace in [false, true] {
                let mut rt = Rt::new(TestHost);
                rt.trace = trace;
                let target = ir(&mut rt, "capture_target", n + 1, vec![], vec![]);
                let caller = ir(&mut rt, "capture_caller", n + 1, vec![], vec![]);
                let head = rt.fns[caller as usize].head.as_mut().unwrap();
                head.ret = Ty::Object;
                for param in head.params.iter_mut().take(n as usize) {
                    param.ty = Ty::Object;
                    param.borrow = false;
                }
                let p = Box::leak(Box::new(Prog {
                    ops: vec![Op::Pap { x: n + 1, f: target, a: 0, n }, Op::Ret { y: n + 1 }],
                    args: (0..n).collect(), tables: vec![], nvars: n + 2, np: n + 1, erased: false,
                }));
                rt.fns[caller as usize].code = Some(p);
                rt.entry[caller as usize] = Entry::Ir(p);
                for extra in [1, 3] {
                    let target_head = rt.fns[target as usize].head.as_mut().unwrap();
                    target_head.params.resize((n + extra) as usize, Param { x: 0, borrow: false, ty: Ty::Object });
                    let captures: Vec<_> = (0..n).map(|i| mk_string(&format!("capture {i}"))).collect();
                    let mut values: Vec<_> = captures.iter().map(|&o| { inc(o); o as u64 }).collect();
                    values.push(0);
                    let closure = rt.call(caller, &values).unwrap() as O;
                    unsafe {
                        assert_eq!(closure_arity(closure), (n + extra) as usize);
                        assert_eq!(closure_fixed(closure), n as usize);
                        for (i, &capture) in captures.iter().enumerate() {
                            assert_eq!(*closure_args(closure).add(i), capture);
                        }
                    }
                    dec(closure);
                    for capture in captures { assert!(unsafe { is_exclusive(capture) }); dec(capture); }
                }
            }
        }
    }

    #[test]
    fn mutual_tail_calls_reuse_frames_and_preserve_the_callers_return() {
        let mut rt = Rt::new(TestHost);
        let (sub, mul) = (crate::prims::num::u64_::sub::<TestHost>(), crate::prims::num::u64_::mul::<TestHost>());
        rt.prim("UInt64.sub", sub.imp, Own::Typed(sub.sig));
        rt.prim("UInt64.mul", mul.imp, Own::Typed(mul.sig));
        let subtract = named(&mut rt, "UInt64.sub");
        let multiply = named(&mut rt, "UInt64.mul");
        fn check(rt: &mut Rt<TestHost>, _: &[u64]) -> R<u64> {
            #[cfg(not(feature = "rc-check"))]
            { assert!(rt.frames.len() <= 3); assert!(rt.stack.top <= 4 + RET as usize); }
            Ok(42)
        }
        let leaf = ir(&mut rt, "tail_leaf", 0, vec![Op::Ret { y: 0 }], vec![]);
        rt.fns[leaf as usize].kind = Kind::Prim(check, Own::Borrow);
        let a = named(&mut rt, "tail_a");
        let b = named(&mut rt, "tail_b");
        for (name, other) in [("tail_a", b), ("tail_b", a)] {
            let f = ir(&mut rt, name, 1, vec![
                Op::CaseU { y: 0, t: 0, len: 1 },
                Op::Val { x: 1, v: 1 },
                Op::Bi2 { x: 0, bi: Bi::Sub(64), y: 0, z: 1, n: 2, f: subtract },
                Op::Tail { x: 0, f: other, a: 0, n: 1 },
                Op::Ret { y: 0 },
                Op::Fap { x: 0, f: leaf, a: 0, n: 0 },
                Op::Ret { y: 0 },
            ], vec![0]);
            let old = rt.fns[f as usize].code.unwrap();
            let mut program = Prog { tables: vec![], ops: old.ops.clone(), args: old.args.clone(), nvars: old.nvars, np: old.np, erased: old.erased };
            program.tables = case_targets(&program.ops, [5, 1]);
            let p = Box::leak(Box::new(program));
            rt.fns[f as usize].code = Some(p);
            rt.entry[f as usize] = Entry::Ir(p);
        }
        let root = ir(&mut rt, "tail_root", 1, vec![
            Op::Fap { x: 0, f: a, a: 0, n: 1 },
            Op::Val { x: 1, v: 2 },
            Op::Bi2 { x: 0, bi: Bi::Mul(64), y: 0, z: 1, n: 2, f: multiply },
            Op::Ret { y: 0 },
        ], vec![0]);
        let count = if cfg!(feature = "rc-check") { 10 } else { 100_000 };
        assert_eq!(rt.call(root, &[count]).unwrap(), 84);
        assert!(rt.frames.is_empty());
        assert_eq!(rt.stack.top, 0);
    }

    #[test]
    fn tail_calls_replace_different_frames_with_reordered_owned_and_erased_arguments() {
        let mut rt = Rt::new(TestHost);
        fn check(_: &mut Rt<TestHost>, a: &[u64]) -> R<u64> {
            assert_eq!(a[0], 17);
            assert_eq!(a[2], bx(0) as u64);
            unsafe { assert_eq!(ctor_get(a[1] as O, 0), bx(42)); }
            dec(a[1] as O);
            Ok(42)
        }
        let leaf = ir(&mut rt, "tail_owned_check", 3, vec![], vec![]);
        rt.fns[leaf as usize].kind = Kind::Prim(check, Own::Borrow);
        rt.entry[leaf as usize] = Entry::Slow;
        let b = ir(&mut rt, "tail_owned_b", 3, vec![
            Op::Fap { x: 6, f: leaf, a: 0, n: 3 },
            Op::Ret { y: 6 },
        ], vec![0, 1, 2]);
        let old = rt.fns[b as usize].code.unwrap();
        let p = Box::leak(Box::new(Prog { nvars: 7, erased: true, ops: old.ops.clone(), args: old.args.clone(), tables: vec![], np: 3 }));
        rt.fns[b as usize].code = Some(p);
        rt.entry[b as usize] = Entry::Ir(p);
        let a = ir(&mut rt, "tail_owned_a", 1, vec![
            Op::Val { x: 1, v: 17 },
            Op::Tail { x: 0, f: b, a: 0, n: 3 },
            Op::Ret { y: 0 },
        ], vec![1, 0, 2]);
        let old = rt.fns[a as usize].code.unwrap();
        let p = Box::leak(Box::new(Prog { erased: true, ops: old.ops.clone(), args: old.args.clone(), tables: vec![], nvars: 3, np: 1 }));
        rt.fns[a as usize].code = Some(p);
        rt.entry[a as usize] = Entry::Ir(p);
        let root = ir(&mut rt, "tail_owned_root", 1, vec![
            Op::Fap { x: 0, f: a, a: 0, n: 1 },
            Op::Ret { y: 0 },
        ], vec![0]);
        let object = unsafe { let o = alloc_ctor(0, 1, 0); ctor_set(o, 0, bx(42)); o };
        inc(object);
        assert_eq!(rt.call(root, &[object as u64]).unwrap(), 42);
        unsafe { assert!(is_exclusive(object)); }
        dec(object);
        assert!(rt.frames.is_empty());
        assert_eq!(rt.stack.top, 0);
    }

    #[test]
    fn constant_nested_call_keeps_caller_frame() {
        let mut rt = Rt::new(TestHost);
        let id = ir(&mut rt, "identity", 1, vec![Op::Ret { y: 0 }], vec![]);
        let root = ir(&mut rt, "constant", 0, vec![
            Op::Val { x: 0, v: 42 }, Op::Fap { x: 1, f: id, a: 0, n: 1 }, Op::Ret { y: 1 },
        ], vec![0]);
        assert_eq!(rt.call(root, &[]).unwrap(), 42);
        assert_eq!(rt.call(root, &[]).unwrap(), 42);
        assert!(rt.frames.is_empty());
        assert_eq!(rt.stack.top, 0);
    }

    #[test]
    fn shared_constant_returns_an_owned_reference_on_every_call_path() {
        let mut rt = Rt::new(TestHost);
        let value = unsafe { alloc_ctor(0, 0, 0) };
        mark_mt(value);
        let constant = ir(&mut rt, "shared_constant", 0, vec![Op::ValRet { v: value as u64 }], vec![]);
        rt.fns[constant as usize].head.as_mut().unwrap().ret = Ty::Object;
        let via_constant = ir(&mut rt, "via_constant", 1, vec![
            Op::Constant { x: 1, f: constant }, Op::Ret { y: 1 },
        ], vec![]);
        rt.fns[via_constant as usize].head.as_mut().unwrap().ret = Ty::Object;
        let via_call = ir(&mut rt, "via_call", 1, vec![
            Op::Fap { x: 1, f: constant, a: 0, n: 0 }, Op::Ret { y: 1 },
        ], vec![]);
        rt.fns[via_call as usize].head.as_mut().unwrap().ret = Ty::Object;

        assert_eq!(rt.call(constant, &[]).unwrap() as O, value);
        dec(value);
        assert_eq!(unsafe { ref_count(value) }, -1);
        for _ in 0..3 {
            for f in [constant, via_constant, via_call] {
                let result = rt.call(f, if f == constant { &[] } else { &[0] }).unwrap() as O;
                assert_eq!(result, value);
                dec(result);
                assert_eq!(unsafe { ref_count(value) }, -1);
            }
        }
    }

    #[test]
    fn shared_initialized_constant_keeps_one_permanent_reference() {
        let mut rt = Rt::new(TestHost);
        let value = unsafe { alloc_ctor(0, 0, 0) };
        mark_mt(value);
        let output = unsafe { alloc_ctor(0, 1, 0) };
        unsafe { ctor_set(output, 0, value); }
        let initializer = ir(&mut rt, "shared_initializer", 1, vec![Op::ValRet { v: output as u64 }], vec![]);
        rt.fns[initializer as usize].head.as_mut().unwrap().ret = Ty::Object;
        let constant = ir(&mut rt, "initialized_shared_constant", 0, vec![Op::Unreachable], vec![]);
        rt.fns[constant as usize].head.as_mut().unwrap().ret = Ty::Object;
        rt.inits.insert(constant, initializer);
        rt.init_order.push(constant);

        assert!(rt.run_inits().is_empty());
        assert!(matches!(rt.entry[constant as usize], Entry::ConstShared(_)));
        assert_eq!(unsafe { ref_count(value) }, -1);
        let result = rt.call(constant, &[]).unwrap() as O;
        assert_eq!(result, value);
        dec(result);
        assert_eq!(unsafe { ref_count(value) }, -1);
    }

    /// A constant's first evaluation is its module's initialization, which no command counts (ideas/heartbeats.md,
    /// rules 5 and 6): reading it counts nothing, whether or not the process computed it before.
    #[test]
    fn computing_a_constant_counts_no_heartbeats() {
        let mut rt = Rt::new(TestHost);
        // `fun w => EStateM.Result.ok (C w) w`: two constructors.
        let initializer = ir(&mut rt, "allocating_initializer", 1, vec![
            Op::Ctor { x: 1, cidx: 0, size: 1, scalar: 0, a: 0 },
            Op::Ctor { x: 2, cidx: 0, size: 2, scalar: 0, a: 1 },
            Op::Ret { y: 2 }], vec![0, 1, 0]);
        rt.fns[initializer as usize].head.as_mut().unwrap().ret = Ty::Object;
        let start = heartbeats();
        let out = rt.call(initializer, &[bx(0) as u64]).unwrap() as O;
        assert_eq!(heartbeats() - start, 2, "the initializer allocates two constructors");
        dec(out);
        let constant = ir(&mut rt, "allocated_constant", 0, vec![Op::Unreachable], vec![]);
        rt.fns[constant as usize].head.as_mut().unwrap().ret = Ty::Object;
        rt.inits.insert(constant, initializer);
        // The constant's value is persistent: reading it takes no reference to release.
        for _ in 0..2 {
            let start = heartbeats();
            rt.call(constant, &[]).unwrap();
            assert_eq!(heartbeats(), start);
        }
    }

    /// The `IO.Error` an initializer throws, an `IO Unit` one's or a declaration's, is what `run_init` returns, and the
    /// declaration stays uninitialized.
    #[test]
    fn initializer_error_is_returned() {
        let mut rt = Rt::new(TestHost);
        let throwing = |rt: &mut Rt<TestHost>, name: &str| {
            let e = unsafe { alloc_ctor(18, 0, 0) };
            let out = unsafe { let o = alloc_ctor(1, 1, 0); ctor_set(o, 0, e); o };
            let f = ir(rt, name, 1, vec![Op::ValRet { v: out as u64 }], vec![]);
            rt.fns[f as usize].head.as_mut().unwrap().ret = Ty::Object;
            (f, e)
        };
        let (action, e) = throwing(&mut rt, "throwing_action");
        assert_eq!(rt.run_init(action).unwrap().unwrap_err().borrow().addr(), e as usize);
        let (initializer, e) = throwing(&mut rt, "throwing_initializer");
        let constant = ir(&mut rt, "thrown_constant", 0, vec![Op::Unreachable], vec![]);
        rt.fns[constant as usize].head.as_mut().unwrap().ret = Ty::Object;
        rt.inits.insert(constant, initializer);
        assert_eq!(rt.run_init(constant).unwrap().unwrap_err().borrow().addr(), e as usize);
        assert!(!matches!(rt.entry[constant as usize], Entry::Const(_) | Entry::ConstShared(_)));
        assert!(rt.frames.is_empty());
        assert_eq!(rt.stack.top, 0);
    }

    #[test]
    fn imported_shared_constant_keeps_its_ownership_in_another_runtime() {
        let name = Obj::<crate::views::Name>::of_str("shared_import_constant").persist();
        let declaration = |rt: &mut Rt<TestHost>| {
            let f = rt.fun_id_of(name);
            rt.fns[f as usize].head = Some(DeclHead::new(name, vec![], Ty::Object, None).into());
            rt.fns[f as usize].kind = Kind::Ir;
            rt.fns.finish_imports();
            f
        };
        let mut owner = Rt::new(TestHost);
        let f = declaration(&mut owner);
        let value = unsafe { alloc_ctor(0, 0, 0) };
        mark_mt(value);
        owner.entry[f as usize] = Entry::ConstShared(value as u64);
        let initialized = owner.initialized_constants();

        let mut reader = Rt::new(TestHost);
        let g = declaration(&mut reader);
        reader.install_initialized_constants(initialized);
        assert!(matches!(reader.entry[g as usize], Entry::ConstShared(_)));
        let result = reader.call(g, &[]).unwrap() as O;
        assert_eq!(result, value);
        dec(result);
        assert_eq!(unsafe { ref_count(value) }, -1);
    }

    #[test]
    fn nullary_calls_keep_ir_constants_lazy_and_invoke_native_functions_each_time() {
        fn native(rt: &mut Rt<TestHost>, _: &[u64]) -> R<u64> {
            rt.init_order.push(rt.current());
            Ok(rt.init_order.len() as u64)
        }
        for profiled in [false, true] {
            let mut rt = Rt::new(TestHost);
            if profiled { rt.profile = Some(Profile::new(1, || 0)); }
            let constant = ir(&mut rt, "lazy_value", 0, vec![Op::ValRet { v: 42 }], vec![]);
            let native_id = named(&mut rt, "native_nullary");
            rt.fns[native_id as usize].kind = Kind::Prim(native, Own::Decl);
            for (callee, expected) in [(constant, [42, 42]), (native_id, [1, 2])] {
                let caller = ir(&mut rt, "nullary_caller", 1, vec![Op::Constant { x: 1, f: callee }, Op::Ret { y: 1 }], vec![]);
                for value in expected { assert_eq!(rt.call(caller, &[0]).unwrap(), value); }
                assert!(rt.frames.is_empty());
                assert_eq!(rt.stack.top, 0);
            }
            assert!(matches!(rt.entry[constant as usize], Entry::Const(42)));
        }
    }

    #[test]
    fn caught_reentrant_traps_preserve_live_frames() {
        fn recover(rt: &mut Rt<TestHost>, _: &[u64]) -> R<u64> {
            let current = rt.current();
            assert!(rt.current_frames().contains("recover"));
            let missing = named(rt, "missing");
            assert!(rt.call(missing, &[]).is_err());
            assert!(rt.trap_frames().contains("recover"));
            assert_eq!(rt.current(), current);
            rt.init_order.push(missing);
            assert_eq!(rt.run_inits().len(), 1);
            assert_eq!(rt.current(), current);
            Ok(42)
        }
        let mut rt = Rt::new(TestHost);
        let recover_id = named(&mut rt, "recover");
        rt.fns[recover_id as usize].kind = Kind::Prim(recover, Own::Borrow);
        let root = ir(&mut rt, "root", 0, vec![Op::Fap { x: 0, f: recover_id, a: 0, n: 0 }, Op::Ret { y: 0 }], vec![]);
        assert_eq!(rt.call(root, &[]).unwrap(), 42);
        assert!(rt.frames.is_empty());
        assert_eq!(rt.stack.top, 0);
    }

    #[test]
    fn propagated_trap_retains_origin_after_unwinding() {
        let mut rt = Rt::new(TestHost);
        let missing = named(&mut rt, "missing");
        let callee = ir(&mut rt, "callee", 1, vec![Op::Fap { x: 1, f: missing, a: 0, n: 0 }, Op::Ret { y: 1 }], vec![]);
        let root = ir(&mut rt, "root", 0, vec![Op::Val { x: 0, v: 42 }, Op::Fap { x: 1, f: callee, a: 0, n: 1 }, Op::Ret { y: 1 }], vec![0]);
        assert!(rt.call(root, &[]).is_err());
        assert!(rt.frames.is_empty());
        assert_eq!(rt.stack.top, 0);
        let trace = rt.trap_frames();
        assert!(trace.contains("callee"), "{trace}");
        assert!(trace.contains("root"), "{trace}");
        assert!(rt.trap_frames().is_empty());
    }
    unsafe fn node(t: u8, fields: &[O]) -> O {
        unsafe {
            let e = alloc_ctor(t, fields.len(), 8);
            for (i, &f) in fields.iter().enumerate() { ctor_set(e, i, f); }
            *(ctor_scalar(e, fields.len(), 0) as *mut u64) = 0;
            e
        }
    }

    unsafe fn constant(n: &str) -> O {
        unsafe { node(4, &[crate::images::mk_name(n), bx(0)]) }
    }

    #[test]
    fn cleanup_strips_only_saturated_outer_annotations_and_preserves_shared_terms() {
        let mut rt = Rt::new(TestHost);
        unsafe {
            let ty = constant("Nat");
            inc(ty);
            let default = constant("Nat.zero");
            let opt = node(5, &[node(5, &[constant("optParam"), ty]), default]);
            let root = node(10, &[bx(0), node(5, &[constant("outParam"), opt])]);
            inc(root);
            let result = rt.cleanup_annotations(root).unwrap();
            assert_eq!(result, ty);
            assert_eq!(ref_count(root), 1);
            dec(root);
            assert_eq!(ref_count(ty), 2);
            dec(result);
            dec(ty);

            // Partial applications and gadgets below a binder are retained.
            let partial = node(5, &[constant("optParam"), constant("Nat")]);
            assert_eq!(rt.cleanup_annotations(partial).unwrap(), partial);
            let binder = node(7, &[bx(0), constant("Nat"), partial]);
            assert_eq!(rt.cleanup_annotations(binder).unwrap(), binder);
            dec(binder);
        }
    }

    #[test]
    fn expression_intrinsics_read_external_views_without_materializing_them() {
        struct ViewHost;
        impl Host for ViewHost {
            fn can_hold_local_handles(&self) -> bool { false }
            fn ext_tag(_: &mut Rt<Self>, e: O) -> R<usize> {
                Ok(unsafe { tag(external_data(e) as O) } as usize)
            }
            fn ext_proj(_: &mut Rt<Self>, e: O, i: usize) -> R<O> {
                Ok(unsafe { ctor_get(external_data(e) as O, i) })
            }
            fn ext_sproj(_: &mut Rt<Self>, e: O, _: usize, _: usize) -> R<u64> {
                let e = unsafe { external_data(e) } as O;
                Ok(unsafe { *(ctor_scalar(e, ctor_num_objs(e), 0) as *const u64) })
            }
        }
        let mut rt = Rt::new(ViewHost);
        unsafe {
            let ty = constant("Nat");
            let gadget = node(5, &[constant("outParam"), ty]);
            let view = alloc_external(0, gadget as usize);
            assert_eq!(rt.cleanup_annotations(view).unwrap(), ty);
            let handle = alloc_external(0, ty as usize);
            let arg = constant("Nat.zero");
            let before = heartbeats();
            let app = rt.expr_app(handle, arg).unwrap();
            assert_eq!(heartbeats() - before, 1);
            assert_eq!(ctor_get(app, 0), handle);
            assert_eq!(ctor_get(app, 1), arg);
            dec(app);
            dec(gadget);
            dec(ty);
        }
    }

    #[test]
    fn array_insert_intrinsic_requires_the_core_name_and_ownership_abi() {
        let mut name = crate::name::mk_num(Obj::<crate::views::Name>::of_str("_private.Init.Data.Array.Basic"), 0);
        for part in ["Array", "insertIdx", "loop", "_redArg"] { name = crate::name::mk_str(name, part); }
        let name = name.persist();
        assert_eq!(core_builtin(name), Some(Bi::ArrayInsert));
        let lookalike = Obj::<crate::views::Name>::of_str("_private.Init.Data.Array.Basic.0.Array.insertIdx.loop._redArg");
        assert_eq!(core_builtin(lookalike.borrow()), None);
        let mut rt = Rt::new(TestHost);
        let f = rt.fun_id_of(name);
        rt.fns[f as usize].kind = Kind::Ir;
        rt.fns[f as usize].head = Some(DeclHead::new(name, (0..3).map(|x| Param { x, borrow: x == 0, ty: Ty::TObject }).collect(), Ty::Object, None).into());
        assert_eq!(rt.builtin(f), Some(Bi::ArrayInsert));
        rt.fns[f as usize].head.as_mut().unwrap().params[1].borrow = true;
        assert_eq!(rt.builtin(f), None);
    }

    #[test]
    fn expression_hash_intrinsic_requires_borrowed_core_expressions() {
        let mut rt = Rt::new(TestHost);
        for name in ["Lean.Expr.hash", "Lean.ExprStructEq.hash"] {
            let name = Obj::<crate::views::Name>::of_str(name).persist();
            assert_eq!(core_builtin(name), Some(Bi::ExprHash));
            let f = rt.fun_id_of(name);
            rt.fns[f as usize].kind = Kind::Ir;
            rt.fns[f as usize].head = Some(DeclHead::new(name, vec![Param { x: 0, borrow: true, ty: Ty::TObject }], Ty::U64, None).into());
            assert_eq!(rt.builtin(f), Some(Bi::ExprHash));
            rt.fns[f as usize].head.as_mut().unwrap().params[0].borrow = false;
            assert_eq!(rt.builtin(f), None);
        }
        unsafe {
            let e = alloc_ctor(0, 1, 8);
            ctor_set(e, 0, bx(0));
            *(ctor_scalar(e, 1, 0) as *mut u64) = 0x12345678abcdef01;
            assert_eq!(eval_bi(Bi::ExprHash, [e as u64, 0]), Some(0xabcdef01));
            dec(e);
        }
    }

    #[test]
    fn expression_query_intrinsics_preserve_borrowed_views_and_metadata_boundaries() {
        struct ViewHost;
        impl Host for ViewHost {
            fn can_hold_local_handles(&self) -> bool { false }
            fn ext_tag(_: &mut Rt<Self>, e: O) -> R<usize> { Ok(unsafe { tag(external_data(e) as O) } as usize) }
            fn ext_proj(_: &mut Rt<Self>, e: O, i: usize) -> R<O> { Ok(unsafe { ctor_get(external_data(e) as O, i) }) }
            fn ext_sproj(_: &mut Rt<Self>, e: O, _: usize, _: usize) -> R<u64> {
                let e = unsafe { external_data(e) } as O;
                Ok(unsafe { *(ctor_scalar(e, ctor_num_objs(e), 0) as *const u64) })
            }
        }
        let mut rt = Rt::new(ViewHost);
        for (name, bi) in [
            ("hasFVar", Bi::ExprHas { shift: 40, width: 1 }),
            ("hasExprMVar", Bi::ExprHas { shift: 41, width: 1 }),
            ("hasLevelMVar", Bi::ExprHas { shift: 42, width: 1 }),
            ("hasMVar", Bi::ExprHas { shift: 41, width: 2 }),
            ("hasLevelParam", Bi::ExprHas { shift: 43, width: 1 }),
            ("hasLooseBVars", Bi::ExprHas { shift: 44, width: 20 }),
            ("isAtomic", Bi::ExprIsAtomic),
            ("getAppFn", Bi::ExprAppFn { mdata: false }),
            ("getAppFn'", Bi::ExprAppFn { mdata: true }),
            ("getAppNumArgs", Bi::ExprAppNumArgs { mdata: false }),
            ("getAppNumArgs'", Bi::ExprAppNumArgs { mdata: true }),
        ] {
            let name = Obj::<crate::views::Name>::of_str(&format!("Lean.Expr.{name}")).persist();
            assert_eq!(core_builtin(name), Some(bi));
            let f = rt.fun_id_of(name);
            rt.fns[f as usize].kind = Kind::Ir;
            rt.fns[f as usize].head = Some(DeclHead::new(name, vec![Param { x: 0, borrow: true, ty: Ty::TObject }], Ty::Object, None).into());
            assert_eq!(rt.builtin(f), Some(bi));
            rt.fns[f as usize].head.as_mut().unwrap().params[0].borrow = false;
            assert_eq!(rt.builtin(f), None);
        }
        let name = Obj::<crate::views::Name>::of_str("Lean.Expr.isAppOf").persist();
        assert_eq!(core_builtin(name), Some(Bi::ExprIsAppOf));
        let f = rt.fun_id_of(name);
        rt.fns[f as usize].kind = Kind::Ir;
        rt.fns[f as usize].head = Some(DeclHead::new(name, (0..2).map(|x| Param { x, borrow: true, ty: Ty::TObject }).collect(), Ty::U8, None).into());
        assert_eq!(rt.builtin(f), Some(Bi::ExprIsAppOf));
        rt.fns[f as usize].head.as_mut().unwrap().params[1].borrow = false;
        assert_eq!(rt.builtin(f), None);
        unsafe {
            let head = constant("f");
            let metadata = node(10, &[bx(0), head]);
            let app = node(5, &[metadata, constant("a")]);
            let view = alloc_external(0, app as usize);
            let app_view = alloc_external(0, head as usize);
            let nested = node(5, &[app_view, constant("b")]);
            inc(app); let across_metadata = node(10, &[bx(0), app]);
            let outer = node(5, &[across_metadata, nested]);
            assert_eq!(rt.expr_app_num_args(outer, false).unwrap(), bx(1));
            assert_eq!(rt.expr_app_num_args(outer, true).unwrap(), bx(2));
            assert_eq!(rt.expr_app_num_args(app_view, true).unwrap(), bx(0));
            for input in [app, view] {
                let result = rt.expr_app_fn(input, false).unwrap();
                assert_eq!(result, metadata);
                dec(result);
                let result = rt.expr_app_fn(input, true).unwrap();
                assert_eq!(result, head);
                dec(result);
            }
            let name = crate::images::mk_name("f");
            assert!(rt.expr_is_app_of(head, name).unwrap());
            assert!(rt.expr_is_app_of(nested, name).unwrap());
            assert!(!rt.expr_is_app_of(app, name).unwrap());
            assert!(!rt.expr_is_app_of(view, name).unwrap());
            dec(name);
            assert_eq!(ref_count(metadata), 1);
            assert_eq!(ref_count(head), 1);
            dec(outer); dec(view); dec(app);
        }
    }

    #[test]
    fn direct_array_reads_preserve_ownership_and_traced_calls() {
        for trace in [false, true] {
            for owned in [false, true] {
                for usize in [false, true] {
                    let mut rt = Rt::new(TestHost);
                    rt.trace = trace;
                    let prim = match (owned, usize) {
                        (true, false) => crate::prims::array::a_fget::<TestHost>().imp,
                        (false, false) => crate::prims::array::a_fget_borrowed::<TestHost>().imp,
                        (true, true) => crate::prims::array::a_uget::<TestHost>().imp,
                        (false, true) => crate::prims::array::a_uget_borrowed::<TestHost>().imp,
                    };
                    rt.prim("read", prim, Own::Borrow);
                    let get = named(&mut rt, "read");
                    rt.fns[get as usize].head = Some(DeclHead::new(rt.fns[get as usize].name, vec![
                            Param { x: 0, borrow: true, ty: Ty::Erased },
                            Param { x: 1, borrow: true, ty: Ty::Object },
                            Param { x: 2, borrow: true, ty: if usize { Ty::USize } else { Ty::Object } },
                            Param { x: 3, borrow: true, ty: Ty::Erased },
                        ], Ty::Object, None).into());
                    let f = named(&mut rt, "reader");
                    let code = Code {
                        params: vec![0, 1], nvars: 3, jps: vec![],
                        body: Block {
                            instrs: vec![Instr::VDecl(2, Ty::Object, Expr::Fap(get, vec![Arg::Erased, Arg::Var(0), Arg::Var(1), Arg::Erased]))],
                            term: Box::new(Term::Ret(Arg::Var(2))),
                        },
                    };
                    let p = Box::leak(Box::new(flatten(f, code, &|_| Some(Bi::Get { owned, usize }))));
                    assert!(matches!(p.ops[0], Op::ArrayGet { .. }));
                    rt.fns[f as usize].head = Some(DeclHead::new(rt.fns[f as usize].name, vec![Param { x: 0, borrow: true, ty: Ty::Object },
                            Param { x: 1, borrow: true, ty: if usize { Ty::USize } else { Ty::Object } }], Ty::Object, None).into());
                    rt.fns[f as usize].kind = Kind::Ir;
                    rt.fns[f as usize].code = Some(p);
                    let first = mk_string("first");
                    let second = mk_string("second");
                    let array = crate::prims::array::mk_array(&[first, second]);
                    for i in 0..2 {
                        let index = if usize { i as u64 } else { bx(i) as u64 };
                        let value = rt.call_borrowing(f, &[array as u64, index]).unwrap() as O;
                        assert_eq!(value, [first, second][i]);
                        unsafe { assert_eq!(ref_count(value), if owned { 2 } else { 1 }); }
                        if owned { dec(value); }
                    }
                    dec(array);
                }
            }
        }
    }


    #[test]
    fn resolved_cases_preserve_alternative_order_and_missing_tag_traps() {
        for object in [false, true] {
            for default_first in [false, true] {
                for has_default in [false, true] {
                    let mut rt = Rt::new(TestHost);
                    let f = ir(&mut rt, "case_alternatives", 1, vec![], vec![]);
                    let ret = |value| Block {
                        instrs: vec![Instr::VDecl(1, Ty::U64, Expr::Lit(Lit::number(value as u64)))],
                        term: Box::new(Term::Ret(Arg::Var(1))),
                    };
                    let mut alternatives = vec![(Some(1), false, ret(11))];
                    if has_default {
                        if default_first { alternatives.insert(0, (None, false, ret(22))); }
                        else { alternatives.push((None, false, ret(22))); }
                    }
                    let code = Code { params: vec![0], nvars: 2, jps: vec![], body: Block {
                        instrs: vec![], term: Box::new(Term::Case(bx(0), 0,
                            if object { Ty::TObject } else { Ty::U8 }, alternatives)),
                    }};
                    let p = Box::leak(Box::new(flatten(f, code, &|_| None)));
                    rt.fns[f as usize].code = Some(p);
                    rt.entry[f as usize] = Entry::Ir(p);
                    for tag in [0, 1, 2, 255] {
                        let input = if object { bx(tag) as u64 } else { tag as u64 };
                        let result = rt.call(f, &[input]);
                        if tag == 1 || has_default {
                            let expected = if has_default && default_first || tag != 1 { 22 } else { 11 };
                            assert_eq!(result.unwrap(), expected);
                        } else {
                            assert!(result.unwrap_err().0.contains("no alternative for tag"));
                        }
                    }
                    assert_eq!(rt.stack.top, 0);
                    assert!(rt.frames.is_empty());
                }
            }
        }
    }


    #[test]
    fn sparse_variables_keep_join_point_arguments_in_compact_frames() {
        fn sum(rt: &mut Rt<TestHost>, a: &[u64]) -> R<u64> {
            assert!(rt.stack.top < 12, "unused IR variable numbers must not reserve stack slots");
            assert_eq!(a[2], bx(0) as u64);
            Ok(a[0] + a[1])
        }
        let mut rt = Rt::new(TestHost);
        rt.prim("sparse_sum", sum, Own::Borrow);
        let add = ir(&mut rt, "sparse_sum", 3, vec![], vec![]);
        rt.fns[add as usize].kind = Kind::Prim(sum, Own::Borrow);
        rt.entry[add as usize] = Entry::Slow;
        let f = ir(&mut rt, "sparse_arguments", 2, vec![], vec![]);
        let code = Code {
            params: vec![100_000, 400_000], nvars: 1_000_000,
            body: Block { instrs: vec![], term: Box::new(Term::Jmp(0,
                vec![Arg::Var(400_000), Arg::Var(100_000), Arg::Erased])) },
            jps: vec![JoinPoint {
                params: [250_000, 900_000, 42].map(|x| Param { x, borrow: true, ty: Ty::U64 }).to_vec(),
                body: Block {
                    instrs: vec![Instr::VDecl(700_000, Ty::U64, Expr::Fap(add,
                        vec![Arg::Var(250_000), Arg::Var(900_000), Arg::Var(42)]))],
                    term: Box::new(Term::Ret(Arg::Var(700_000))),
                },
            }],
        };
        let p = Box::leak(Box::new(flatten(f, code, &|_| None)));
        rt.fns[f as usize].code = Some(p);
        rt.entry[f as usize] = Entry::Ir(p);
        assert_eq!(rt.call(f, &[17, 25]).unwrap(), 42);
        assert_eq!(rt.stack.top, 0);
    }

    #[test]
    fn functions_changed_is_sparse_and_fun_layout_stays_compact() {
        assert!(std::mem::size_of::<Fun<TestHost>>() <= 96, "Fun<H> grew to {} B", std::mem::size_of::<Fun<TestHost>>());
        let mut rt = Rt::new(TestHost);
        let a = ir(&mut rt, "CompactA", 1, vec![], vec![]);
        let b = ir(&mut rt, "CompactB", 1, vec![], vec![]);
        rt.fns.finish_imports();
        rt.compact_imported_index(None);
        assert!(rt.fns.changed.is_empty());
        assert!(rt.by_name.is_empty());
        assert_eq!(rt.find_str("CompactA"), Some(a));
        assert_eq!(rt.find_str("CompactB"), Some(b));
        // Updating compiled bytecode in an unshared directory writes in place without populating `changed`.
        let code = rt.fns[a as usize].code.unwrap();
        rt.fns.set_code(a as usize, code);
        assert!(rt.fns.changed.is_empty());
        // Mutating one imported function only populates that single key in `changed` and its bit.
        rt.fns[a as usize].code = None;
        assert_eq!(rt.fns.changed.len(), 1);
        assert!(rt.fns.is_changed(a as usize));
        assert!(!rt.fns.is_changed(b as usize));
    }

}

/// `lean_apply_n` from C code that this runtime called ([`Rt::call_foreign`]): `c` and `args` owned.
unsafe fn apply_from_c<H: Host>(rt: *mut (), c: O, args: &[O]) -> R<O> {
    unsafe { (*(rt as *mut Rt<H>)).apply(c, args) }
}

/// Call, for C code, the declaration named by `name` (`native::encode_name`'s bytes): an `@[export]` one, whose C
/// definition passes the C caller's arguments as the declaration's parameters take them.
unsafe fn call_export_from_c<H: Host>(rt: *mut (), name: *const u8, args: &[u64]) -> R<u64> {
    let rt = unsafe { &mut *(rt as *mut Rt<H>) };
    let n = unsafe { crate::native::decode_name_temp(name) };
    let Some(f) = rt.find(n) else {
        let what = name_string(n);
        dec(n);
        return trap(format!("C code called {what}, an `@[export]` declaration of no module this process imported"));
    };
    dec(n);
    rt.call(f, args)
}
