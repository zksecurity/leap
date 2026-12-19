//! A module's compiles on its compiler worker ([`crate::build::compile_worker`]), which has an elaborator and a store
//! of its own. Once a compile of the module goes to the worker, every later one does, in order, so the worker's
//! compiler states are the ones the command thread's serial compiles would have made. A job carries the module's
//! additions since the last one (constants, layer-preserving native records, scope ops, options, and command-thread
//! carried extension state deltas); the worker returns the extension states its compile changed, transported between
//! the runtimes ([`BranchLeanGraph`]), with its records, structured messages, and accepted heartbeat charge.
//!
//! The command thread goes on without waiting. It commits a job, replacing each changed state with the job's, once it
//! is done at a command's start, at the module's end, on any early exit, before a discarded environment branch, before
//! a second compile batch in the same command, on `IO.getNumHeartbeats`, and before it reads a compiler state or any
//! state some job changed (or any extension read when custom `@[cpass]` passes are active). A commit stages all
//! validation, record retention, state preparation, and optional post-commit digest verification before publishing any
//! observable state, rolling back completely on any failure.
#![forbid(unsafe_code)]
use super::{Meta, MetaHost, env, lend::Lend, options, proof_graph::BranchLeanGraph};
use crate::branch_terms::BranchSyntax;
use crate::core::Core;
use crate::elab::branch_result::{BranchModuleDelta, ModuleMark};
use crate::elab::log::{Message, MessageFlags, Severity, format_message_line};
use crate::elab::{CompileErrors, CompileGroup, Elab};
use crate::meta::Meta as NativeMeta;
use crate::name::{Name, Names, Part};
use crate::syntax::Syntax;
use lean_rt::interp::{Rt, Trap};
use lean_rt::obj::Obj;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;
use std::sync::mpsc::{Receiver, TryRecvError};
use std::time::Instant;

type R<T> = Result<T, crate::meta::Ex>;

/// A name as its components, which cross between stores.
#[derive(Clone)]
enum Component {
    Str(String),
    Num(u64),
}

fn wire(names: &Names, n: Name) -> Vec<Component> {
    names.parts(n).into_iter().map(|p| match p {
        Part::Str(s) => Component::Str(names.sym_str(s).into()),
        Part::Num(k) => Component::Num(k),
    }).collect()
}

fn unwire(names: &mut Names, w: &[Component]) -> Name {
    w.iter().fold(Name::ANON, |p, c| match c {
        Component::Str(s) => names.str(p, s),
        Component::Num(k) => names.num(p, *k),
    })
}

/// A scope operation transported across stores.
enum WireScopeOp {
    Push,
    Pop,
    Activate(Vec<Component>),
    DelimitsLocal(usize),
}

fn wire_scope_op(names: &Names, op: &env::ScopeOp) -> WireScopeOp {
    match op {
        env::ScopeOp::Push => WireScopeOp::Push,
        env::ScopeOp::Pop => WireScopeOp::Pop,
        env::ScopeOp::Activate(n) => WireScopeOp::Activate(wire(names, *n)),
        env::ScopeOp::DelimitsLocal(d) => WireScopeOp::DelimitsLocal(*d),
    }
}

fn unwire_scope_op(names: &mut Names, op: &WireScopeOp) -> env::ScopeOp {
    match op {
        WireScopeOp::Push => env::ScopeOp::Push,
        WireScopeOp::Pop => env::ScopeOp::Pop,
        WireScopeOp::Activate(w) => env::ScopeOp::Activate(unwire(names, w)),
        WireScopeOp::DelimitsLocal(d) => env::ScopeOp::DelimitsLocal(*d),
    }
}

/// A rendered diagnostic message transported from the compiler worker to the command thread.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct WireMessage {
    pub(crate) severity: Severity,
    pub(crate) line: usize,
    pub(crate) column: usize,
    pub(crate) end: Option<(usize, usize)>,
    pub(crate) name: Option<String>,
    pub(crate) silent: bool,
    pub(crate) flags: MessageFlags,
    pub(crate) text: String,
}

impl WireMessage {
    fn from_message(m: &Message) -> Self {
        Self {
            severity: m.severity,
            line: m.line,
            column: m.column,
            end: m.end,
            name: m.name.clone(),
            silent: m.silent,
            flags: m.flags,
            text: m.text().to_owned(),
        }
    }

    fn into_message(self) -> Message {
        let text = std::cell::OnceCell::new();
        let _ = text.set(self.text);
        Message {
            severity: self.severity,
            line: self.line,
            column: self.column,
            end: self.end,
            name: self.name,
            silent: self.silent,
            flags: self.flags,
            text,
            lean: None,
            reported: false,
        }
    }

    fn format_line(&self) -> Option<String> {
        if self.silent {
            return None;
        }
        Some(format_message_line(self.severity, self.line, self.column, self.end, self.name.as_deref(), &self.text))
    }
}

/// Compiler errors logged on the worker for a specific command, surfaced to the module driver without aborting
/// subsequent commands (matching serial `elabCommand` behavior).
#[derive(Clone, Debug)]
pub(crate) struct LoggedCompileError {
    pub(crate) command: usize,
    pub(crate) line: usize,
    pub(crate) kind: Option<String>,
    pub(crate) errors: Vec<String>,
    pub(crate) in_handler: bool,
}

/// A fatal worker/commit failure with the source position of the job that failed, preserved so the driver can pick
/// the earliest diagnostic across accepted worker errors, fatal worker failures, and early command-thread exits.
#[derive(Clone, Debug)]
pub(crate) struct FatalCompileError {
    pub(crate) command: usize,
    pub(crate) line: usize,
    pub(crate) kind: Option<String>,
    pub(crate) reason: String,
    pub(crate) in_handler: bool,
}

/// A compile the command thread sends.
pub(crate) struct Job {
    /// The module's additions the worker does not have, as a whole module for the first job.
    delta: (bool, BranchModuleDelta),
    /// Incremental scope operations on the module since the previous job.
    scope_ops: Vec<WireScopeOp>,
    /// Command-thread carried extension states (both persistent custom extensions and non-persistent `EnvExtension`s)
    /// that changed on the command thread since the previous job.
    ext_deltas: Option<(Vec<usize>, BranchLeanGraph)>,
    /// Command-thread carried extension indices whose states could not cross (e.g. local macro/tactic closures);
    /// the worker traps if `compileDecls` attempts to read any of them.
    poisoned_exts: Vec<usize>,
    /// The command scope's options at this compile.
    options: options::BranchScopeOptions,
    groups: Vec<(Vec<Vec<Component>>, CompileErrors, BranchSyntax)>,
    inlines: Vec<(Vec<Component>, u8, bool)>,
    impls: Vec<(Vec<Component>, Vec<Component>)>,
    command_pos: u32,
    reference: BranchSyntax,
    suppress_elab_errors: bool,
    /// Heartbeats already spent by this command before compilation, and its `maxHeartbeats * 1000` limit.
    hb_now: u64,
    hb_rem: u64,
    hb_core_init: u64,
    hb_max: u64,
    /// Command index and whether the worker should reset its cumulative same-command heartbeat accumulator.
    command: usize,
    reset_same_cmd_hb: bool,
    /// Whether the build cache is recording I/O observations (`rt.io.observed`) for this module.
    observe_io: bool,
    /// When true, compute post-commit structural digests of every changed extension state and its export entries.
    verify_states: bool,
}

fn profiling_build() -> bool {
    static PROF: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *PROF.get_or_init(|| std::env::var_os("LEAP_PROFILE_BUILD").is_some())
}

/// A compile's effects, as the worker returns them.
pub(crate) struct Done {
    graph: BranchLeanGraph,
    /// The extensions whose live states the compile changed, by index; their states after it are the graph's first
    /// roots.
    changed: Vec<usize>,
    /// The records of the compile's command; their entries are the graph's remaining roots.
    records: Vec<String>,
    /// Verbatim console lines printed during compilation (`print_console`), which precede command messages.
    console: Vec<String>,
    /// Structured messages logged during compilation (errors, warnings, traces, info).
    messages: Vec<WireMessage>,
    /// Non-message errors from `take_command_messages` (e.g. snapshot task failures).
    extra_errors: Vec<String>,
    /// Deterministic heartbeat outcome of compiling on the worker (net delta or explicit pass reset).
    heartbeats: crate::meta::CompileHeartbeats,
    /// File system / env / process observations made by Lean code during compilation, for build-cache invalidation.
    observed: Option<lean_rt::prims::io::Observed>,
    /// Optional `(ext_index, blake3_digest)` of each changed extension's post-state and ordered export entries.
    post_digests: Vec<(usize, [u8; 32])>,
    /// The worker's time for the job, installing the module's additions included.
    seconds: f64,
}

/// Persistent per-module worker transport memo: pins previously sent roots so their addresses cannot be reused
/// and avoids re-walking unchanged subgraphs on later jobs.
#[derive(Default)]
pub(crate) struct WorkerTransport {
    known_impure: FxHashSet<usize>,
    known_pure: FxHashSet<usize>,
    pinned_roots: Vec<Obj>,
}

/// A worker: send it a job, receive the job's effects when it is done.
pub(crate) type Worker = Box<dyn FnMut(Job) -> Receiver<Result<Done, String>>>;

/// A job sent and not committed.
struct Pending {
    reply: Receiver<Result<Done, String>>,
    /// The live states it compiled from: the command thread's when it was sent, with the jobs' before it.
    from: env::ExtensionStates,
    /// Dedicated stride-aligned record revision slot reserved when the job was captured, and scope log length.
    from_rev: usize,
    from_scope_len: usize,
    /// The extensions the command thread read while the job was out.
    reads: FxHashSet<usize>,
    /// Serial record index in `e.module_records` where this job's records belong.
    record_slot: usize,
    /// Serial line index in `e.module_messages` where this job's messages belong (stamped after its command ends).
    message_slot: Option<usize>,
    has_inlines: bool,
    has_impls: bool,
    hb_from: (u64, u64),
    command: usize,
    cmd_line: usize,
    cmd_kind: Option<String>,
    in_handler: bool,
    row: usize,
}

/// A committed job's already-validated and already-retained records and messages, taken infallibly outside the runtime.
struct Taken {
    had_records: bool,
    console: Vec<String>,
    messages: Vec<WireMessage>,
    extra_errors: Vec<String>,
    message_slot: Option<usize>,
    command: usize,
    cmd_line: usize,
    cmd_kind: Option<String>,
    in_handler: bool,
}

/// A job's timing: its names; capture, wait and commit seconds; the worker's seconds; and from sending to commit.
#[derive(Default)]
struct Row {
    names: String,
    command: usize,
    capture: f64,
    wait: f64,
    commit: f64,
    worker: f64,
    sent: Option<Instant>,
    out: f64,
    records: usize,
    messages: usize,
}

/// The last worker-committed state for an extension, used to re-apply already-accepted prior-command
/// compile commits if term elaboration backtracks across a commit via `restore_environment`.
struct CommittedState {
    epoch: u64,
    prepared: env::PreparedLiveState,
    from_rev: usize,
    from_scope_len: usize,
}

#[derive(Default)]
struct Queue {
    worker: Option<Worker>,
    /// Whether a job went to the worker: every later compile goes there too.
    started: bool,
    /// The command thread compiled after the worker had, or a worker/commit error occurred: the rest of the module's
    /// compiles stay on the command thread.
    stopped: bool,
    mark: ModuleMark,
    /// Latest `RECORDS` revision sent to the worker.
    record_rev_mark: usize,
    /// `RECORDS` entry IDs produced by the worker and applied on the command thread (never echoed back).
    worker_record_ids: FxHashSet<u64>,
    /// How many entries of `rt.host.exts.scope_log` have been sent to the worker.
    scope_mark: usize,
    /// The marks the command thread applied before the first job, which that job applies again.
    marks: (Vec<(Name, u8, bool)>, Vec<(Name, Name)>),
    pending: VecDeque<Pending>,
    taken: Vec<Taken>,
    logged_errors: Vec<LoggedCompileError>,
    /// Fatal commit error deferred from an infallible hook (such as `IO.getNumHeartbeats`), surfaced at the next
    /// fallible entry point.
    deferred_error: Option<String>,
    /// Earliest fatal worker/commit error with its job's source command position.
    fatal_error: Option<FatalCompileError>,
    /// Number of functions (imported + pre-registered local build-module functions) verified identical on the worker.
    worker_known_fns: u32,
    /// Extensions whose read or write on the command thread waits for pending worker jobs (pre-seeded with Lean's
    /// LCNF/IR output extensions, plus any dynamically observed in `done.changed` other than `inline_ext`/`impl_ext`).
    read_wait: FxHashSet<usize>,
    /// When custom `@[cpass]` compiler passes are active, every extension read waits for pending worker jobs so
    /// even the first read of a custom pass's output extension sees the worker's result.
    read_wait_all: bool,
    /// `inlineAttrs` and `implementedByAttr` indices: only waited on when a pending job carries `inlines` / `impls`.
    inline_ext: Option<usize>,
    impl_ext: Option<usize>,
    /// `Lean.extraModUses` index: ordinary reads wait via `read_wait`, while the private insert-if-absent check
    /// (`with_speculative_extra_mod_use_check`) may inspect it speculatively (deduped on splice).
    extra_mod_use_ext: Option<usize>,
    speculative_extra_mod_use_depth: usize,
    /// Extensions that at least one committed worker job actually changed: checked for command-thread divergence.
    changed: FxHashSet<usize>,
    /// Compiler-input extensions synced eagerly to the worker when no custom compiler passes are active.
    /// All other changed command-thread carried extensions are poisoned on the worker so any read traps.
    compiler_inputs: FxHashSet<usize>,
    /// Live carried extension states the worker is known to hold (command-thread deltas + worker commits).
    worker_ext_states: env::ExtensionStates,
    /// Command-thread carried extension states not yet on the worker: `(state, uncapturable)` where `uncapturable`
    /// is `true` only if `BranchLeanGraph::capture` failed on `state` and `false` if lazily skipped when `!need_sync`.
    poisoned_exts: FxHashMap<usize, (env::State, bool)>,
    /// Active on the worker thread during `lean_meta_compile_records`: any read of these indices traps immediately.
    poisoned_reads: FxHashSet<usize>,
    /// Diagnostic: per-extension wait count and wait seconds triggered by `on_read`.
    wait_by_ext: FxHashMap<usize, (usize, f64)>,
    /// Diagnostic: wait count and seconds triggered by `IO.getNumHeartbeats`.
    hb_waits: (usize, f64),
    /// The live states after the last commit.
    committed: Option<env::ExtensionStates>,
    /// Monotonic epoch incremented on each committed job.
    commit_epoch: u64,
    /// Latest committed state per extension index, for re-applying after `restore_environment`.
    committed_states: FxHashMap<usize, CommittedState>,
    /// Incremental replay memo: maps previously transported impure worker object addresses to their command-thread `Obj`s.
    replayed: FxHashMap<usize, Obj>,
    /// Prior-command worker heartbeat charges deferred from mid-command commits until the next top-level command
    /// boundary (`at_command` / `flush` / `on_heartbeat_set`), so a later command's live Lean `Core.Context` never
    /// sees a mid-command counter jump.
    deferred_prior_hb: Vec<(crate::meta::CompileHeartbeats, (u64, u64))>,
    /// Whether the next same-command job must reset the worker's same-command heartbeat accumulator (true at
    /// command start and after any mid-command fold into `e.m`).
    same_cmd_hb_reset: bool,
    /// Lazy mid-module worker activation state (deterministic heartbeat accounting across inline compiles).
    lazy_eligible: bool,
    module_start_hb: u64,
    inline_compile_hb: u64,
    heavy_inline_jobs: usize,
    initial_ext_count: usize,
    command: usize,
    cmd_line: usize,
    cmd_kind: Option<String>,
    in_handler: bool,
    rows: Vec<Row>,
    /// Records or messages taken after their command.
    late: usize,
    /// A commit is replacing states: its reads are its own.
    committing: bool,
}

thread_local! {
    static QUEUE: std::cell::RefCell<Queue> = std::cell::RefCell::new(Queue::default());
    /// Fast-path flag: true only when a compiler worker is attached or worker poison-read checks are active.
    /// Avoids TLS `RefCell` borrows on extension reads and heartbeat checks for modules that never spawn a worker.
    static QUEUE_ACTIVE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Nesting depth inside `with_discarded_environment` (e.g. `example`): tracked even while a lazy seed is parked
    /// so discarded inline compiles neither start the persistent worker nor leak state across restore.
    static DISCARDED_DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// Worker-side cumulative `(command, extra_beats, extra_rem)` for consecutive compile batches of one command
    /// that were dispatched without flushing between them.
    static WORKER_SAME_CMD_HB: std::cell::Cell<(usize, u64, u64)> = const { std::cell::Cell::new((0, 0, 0)) };
}

#[inline(always)]
fn queue_active() -> bool {
    QUEUE_ACTIVE.with(std::cell::Cell::get)
}

#[inline(always)]
fn set_queue_active(active: bool) {
    QUEUE_ACTIVE.with(|a| a.set(active));
}

#[inline(always)]
fn discarded_depth() -> usize {
    DISCARDED_DEPTH.with(std::cell::Cell::get)
}

/// Deterministic thresholds (in raw `IO.getNumHeartbeats` units; ~532 instr/beat) for spawning a lazy compiler
/// worker mid-module: a module must observe repeated heavy compile batches (>= 2 batches of >= ~0.5s each) AND
/// substantial elaboration work (>= ~1.0s) so small modules, pure-compile wrappers, and modules with a single
/// medium compile followed by tiny functions pay zero startup, capture, or memory overhead.
const LAZY_SINGLE_JOB_HB: u64 = 7_000_000;
const LAZY_MIN_HEAVY_JOBS: usize = 2;
const LAZY_MIN_ELAB_HB: u64 = 10_000_000;

/// Give the module's compiles to `worker` (`None`: no worker).
pub(crate) fn set_worker(worker: Option<Worker>) {
    set_queue_active(worker.is_some());
    DISCARDED_DEPTH.with(|d| d.set(0));
    QUEUE.with(|q| *q.borrow_mut() = Queue { worker, ..Queue::default() });
    super::clear_record_shifts();
}

/// Initialize per-module compile-worker tracking once the module's imports are loaded.
pub(crate) fn begin_module(e: &mut Elab<NativeMeta>, lazy_eligible: bool) {
    set_queue_active(false);
    DISCARDED_DEPTH.with(|d| d.set(0));
    let module_start_hb = e.m.heartbeats();
    let initial_ext_count = Meta::enter(e)
        .and_then(|mut meta| env::registered_extensions(&mut meta.rt).ok())
        .unwrap_or(0);
    QUEUE.with(|q| {
        *q.borrow_mut() = Queue {
            lazy_eligible,
            module_start_hb,
            initial_ext_count,
            same_cmd_hb_reset: true,
            ..Queue::default()
        };
    });
    super::clear_record_shifts();
}

/// Attach a newly spawned worker (either at module start or lazily mid-module) without clearing current command metadata.
pub(crate) fn attach_worker(worker: Worker, known_fns: u32) {
    set_queue_active(true);
    QUEUE.with(|q| {
        let mut q = q.borrow_mut();
        q.worker = Some(worker);
        q.worker_known_fns = known_fns;
        q.lazy_eligible = false;
    });
}

/// Record how many functions are verified identical on the compiler worker (from `ProofRuntime::verified_fn_count`).
pub(crate) fn set_worker_known_fns(n: u32) {
    QUEUE.with(|q| q.borrow_mut().worker_known_fns = n);
}

/// After an inline compile batch completes without a worker yet: spawn the module's lazy worker if this module has
/// crossed the deterministic heavy-compile + substantial-elaboration thresholds.
pub(super) fn note_inline_compile<C: Core>(e: &mut Elab<C>, job_compile_hb: u64, inline_carried: &FxHashSet<usize>) {
    if discarded_depth() > 0 {
        return;
    }
    let check = QUEUE.with(|q| {
        let mut q = q.borrow_mut();
        if q.worker.is_some() || !q.lazy_eligible || q.stopped {
            return None;
        }
        // Record every extension (including anonymous non-persistent compiler caches) modified by earlier inline
        // compiles so the lazy worker receives their live states via `ext_deltas` on its first job.
        q.changed.extend(inline_carried.iter().copied());
        q.inline_compile_hb = q.inline_compile_hb.saturating_add(job_compile_hb);
        if job_compile_hb >= LAZY_SINGLE_JOB_HB {
            q.heavy_inline_jobs += 1;
        }
        if job_compile_hb < LAZY_SINGLE_JOB_HB || q.heavy_inline_jobs < LAZY_MIN_HEAVY_JOBS {
            return None;
        }
        Some((q.module_start_hb, q.inline_compile_hb, q.initial_ext_count))
    });
    let Some((start_hb, total_compile_hb, initial_ext_count)) = check else { return };
    let Some(e) = (e as &mut dyn std::any::Any).downcast_mut::<Elab<NativeMeta>>() else { return };
    let elab_hb = e.m.heartbeats().saturating_sub(start_hb).saturating_sub(total_compile_hb);
    if elab_hb < LAZY_MIN_ELAB_HB {
        return;
    }
    let can_spawn = {
        let mark = e.m.import_work_begin();
        let ok = Meta::enter(e).is_some_and(|mut meta| {
            let ext_ok = env::registered_extensions(&mut meta.rt).ok() == Some(initial_ext_count);
            let no_custom = env::has_custom_compiler_passes(&mut meta.rt).ok() == Some(false);
            ext_ok && no_custom
        });
        e.m.import_work_end(mark);
        ok
    };
    if can_spawn {
        crate::build::compile_worker::Seed::start_lazy(e);
    } else {
        QUEUE.with(|q| q.borrow_mut().lazy_eligible = false);
    }
}

/// Allow the private insert-if-absent `has_extra_mod_use` check to inspect `Lean.extraModUses` without waiting for
/// pending worker jobs (any duplicate `Record::ExtraModUse` is deduplicated when worker records splice in).
pub(in crate::elab::lean_meta) fn with_speculative_extra_mod_use_check<T>(f: impl FnOnce() -> T) -> T {
    if !queue_active() { return f(); }
    struct Guard;
    impl Drop for Guard {
        fn drop(&mut self) {
            QUEUE.with(|q| {
                let mut q = q.borrow_mut();
                q.speculative_extra_mod_use_depth = q.speculative_extra_mod_use_depth.saturating_sub(1);
            });
        }
    }
    QUEUE.with(|q| q.borrow_mut().speculative_extra_mod_use_depth += 1);
    let _g = Guard;
    f()
}

/// Drain the recorded fatal worker/commit error (with its source command position), if any.
pub(crate) fn take_fatal_error() -> Option<FatalCompileError> {
    QUEUE.with(|q| q.borrow_mut().fatal_error.take())
}

/// Record the active top-level command's source line and syntax kind for worker-reported compile errors.
pub(crate) fn note_command_meta(command: usize, line: usize, kind: Option<&str>) {
    QUEUE.with(|q| {
        let mut q = q.borrow_mut();
        q.command = command;
        q.cmd_line = line;
        q.cmd_kind = kind.map(str::to_owned);
        q.in_handler = false;
    });
}

/// Record whether the current sub-command in `todo` is a deriving handler's generated command.
pub(crate) fn note_handler(in_handler: bool) {
    if !queue_active() { return; }
    QUEUE.with(|q| q.borrow_mut().in_handler = in_handler);
}

/// Called right after command `command`'s own `command_logged_errors()` finishes: stamp the serial line position in
/// `e.module_messages` where any pending or taken compile jobs from `command` must splice their messages, and stamp
/// whether the finalizing command was a deriving handler's command (matching serial's `last_handler` classification).
pub(crate) fn after_command_messages<C: Core>(e: &Elab<C>, command: usize, in_handler: bool) {
    if !queue_active() { return; }
    let slot = e.module_messages.len();
    QUEUE.with(|q| {
        let mut q = q.borrow_mut();
        for p in q.pending.iter_mut() {
            if p.command == command && p.message_slot.is_none() {
                p.message_slot = Some(slot);
                p.in_handler |= in_handler;
            }
        }
        for t in q.taken.iter_mut() {
            if t.command == command && t.message_slot.is_none() {
                t.message_slot = Some(slot);
                t.in_handler |= in_handler;
            }
        }
    });
}

/// Drain any non-fatal compiler errors logged by committed worker jobs.
pub(crate) fn take_logged_errors() -> Vec<LoggedCompileError> {
    QUEUE.with(|q| std::mem::take(&mut q.borrow_mut().logged_errors))
}

fn check_deferred_error() -> R<()> {
    if let Some(err) = QUEUE.with(|q| q.borrow_mut().deferred_error.take()) {
        return Err(crate::meta::Ex::error(format!("a compile on the module's worker: {err}")));
    }
    Ok(())
}

/// Current monotonic compile-commit epoch, recorded by `EnvironmentCheckpoint`.
pub(super) fn commit_epoch() -> u64 {
    if !queue_active() { return 0; }
    QUEUE.with(|q| q.borrow().commit_epoch)
}

/// Whether record `id` was spliced in by a committed compiler worker job (and therefore belongs to an earlier
/// command, surviving a later command's speculative `restore_environment`).
pub(super) fn is_worker_record_id(id: u64) -> bool {
    if !queue_active() { return false; }
    QUEUE.with(|q| q.borrow().worker_record_ids.contains(&id))
}

/// Re-apply any prior-command compile states committed after `since_epoch` following a backtracking
/// `restore_environment` (never while inside a discarded environment branch).
pub(super) fn reinstall_committed_since<C: Core>(rt: &mut Rt<MetaHost<C>>, since_epoch: u64) {
    if !queue_active() || discarded_depth() > 0 { return; }
    QUEUE.with(|q| {
        let q = q.borrow();
        if q.commit_epoch == since_epoch {
            return;
        }
        for cs in q.committed_states.values() {
            if cs.epoch > since_epoch {
                env::publish_live_state(rt, &cs.prepared, cs.from_rev, cs.from_scope_len);
            }
        }
    });
}

/// RAII guard for `with_discarded_environment`.
pub(in crate::elab) struct DiscardedGuard(());

impl Drop for DiscardedGuard {
    fn drop(&mut self) {
        DISCARDED_DEPTH.with(|d| d.set(d.get().saturating_sub(1)));
    }
}

/// Before entering `with_discarded_environment` (e.g. `example`): flush pending jobs on an already-running worker
/// so the checkpoint captures all prior commands' committed states, then track the discarded scope depth (even while
/// a lazy seed is still parked) so its compiles run inline and leave the worker and parked seed untouched.
pub(in crate::elab) fn enter_discarded_environment<C: Core>(e: &mut Elab<C>) -> R<DiscardedGuard> {
    let outer = discarded_depth();
    if outer == 0 && queue_active() {
        let active = QUEUE.with(|q| {
            let q = q.borrow();
            q.worker.is_some() && !q.stopped
        });
        if active
            && let Some(e) = (e as &mut dyn std::any::Any).downcast_mut::<Elab<NativeMeta>>()
        {
            flush_into_command_messages(e)?;
        }
    }
    DISCARDED_DEPTH.with(|d| d.set(d.get() + 1));
    Ok(DiscardedGuard(()))
}

fn meta_err(Trap(t): Trap) -> crate::meta::Ex {
    crate::meta::Ex::error(format!("a compile on the module's worker: {t}"))
}

/// Compile `groups` on the module's worker when the module's compiles go there. Whether they went.
pub(super) fn on_worker<C: Core>(e: &mut Elab<C>, groups: &[CompileGroup], inlines: &[(Name, u8, bool)], impls: &[(Name, Name)],
    recovering: bool) -> R<bool> {
    if !queue_active() { return Ok(false); }
    check_deferred_error()?;
    let discarded = discarded_depth() > 0;
    let (has_worker, started, stopped, same_cmd_pending) = QUEUE.with(|q| {
        let q = q.borrow();
        let same_cmd = q.pending.iter().any(|p| p.command == q.command);
        (q.worker.is_some(), q.started, q.stopped, same_cmd)
    });
    if !has_worker || stopped || discarded {
        return Ok(false);
    }
    let Some(e) = (e as &mut dyn std::any::Any).downcast_mut::<Elab<NativeMeta>>() else { return Ok(false) };
    // A compile the worker cannot take (`recovering` or `realized_for`) runs inline on the command thread after
    // flushing pending jobs; `ext_deltas` and `BranchModuleDelta` keep the worker in sync for subsequent jobs.
    if recovering || groups.iter().any(|g| g.realized_for.is_some()) {
        if started {
            flush_into_command_messages(e)?;
        }
        return Ok(false);
    }
    // Before the first job, a batch of marks alone stays here; the first job applies them again.
    if groups.is_empty() && !started {
        QUEUE.with(|q| {
            let mut q = q.borrow_mut();
            q.marks.0.extend_from_slice(inlines);
            q.marks.1.extend_from_slice(impls);
        });
        return Ok(false);
    }
    // Multiple compile batches within the same command share one heartbeat budget and observable state: flush the
    // earlier batch of this command before capturing this batch's heartbeats. Also check whether custom compiler
    // passes are active (so a custom pass reading `IO.getNumHeartbeats` observes all prior jobs' heartbeats).
    let has_custom_passes = {
        let mark = e.m.import_work_begin();
        let res = {
            let mut meta = Meta::enter(e).ok_or_else(|| crate::meta::Ex::error("a compile without the meta layer"))?;
            env::has_custom_compiler_passes(&mut meta.rt).map_err(meta_err)
        };
        e.m.import_work_end(mark);
        res?
    };
    if has_custom_passes {
        QUEUE.with(|q| q.borrow_mut().read_wait_all = true);
    }
    let custom_pending = (has_custom_passes || QUEUE.with(|q| q.borrow().read_wait_all))
        && QUEUE.with(|q| !q.borrow().pending.is_empty());
    let (hb_now, hb_rem, hb_core_init, hb_max) = e.m.compile_heartbeat_budget();
    let near_budget = hb_max > 0 && hb_now.saturating_sub(hb_core_init).saturating_mul(2) >= hb_max;
    if custom_pending || (same_cmd_pending && (profiling_build() || near_budget)) {
        flush_into_command_messages(e)?;
    }
    let t0 = Instant::now();
    // Reserve a dedicated stride-aligned revision slot for this job so consecutive jobs never contend for one gap.
    let from_rev = super::alloc_compile_record_slot();
    let (hb_now, hb_rem, hb_core_init, hb_max) = e.m.compile_heartbeat_budget();
    static VERIFY_STATES: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    let verify_states = *VERIFY_STATES.get_or_init(|| std::env::var_os("LEAP_VERIFY_COMPILE_COMMIT").is_some());
    let capture_hb_mark = e.m.import_work_begin();
    let capture_res = (|| -> R<_> {
        let mut meta = Meta::enter(e).ok_or_else(|| crate::meta::Ex::error("a compile without the meta layer"))?;
        let need_seed = QUEUE.with(|q| q.borrow().read_wait.is_empty());
        if need_seed {
            let (output, inputs, inline_ext, impl_ext, extra_mod_use_ext) = env::compiler_extension_indices(&mut meta.rt).map_err(meta_err)?;
            QUEUE.with(|q| {
                let mut q = q.borrow_mut();
                q.read_wait.extend(output);
                q.compiler_inputs.extend(inputs);
                q.inline_ext = inline_ext;
                q.impl_ext = impl_ext;
                q.extra_mod_use_ext = extra_mod_use_ext;
            });
        }
        let observe_io = meta.rt.io.observed.is_some();
        let from = env::live_states(&meta.rt);
        let carried = env::carried_states(&meta.rt);
        // Diff command-thread carried extension states against what the worker already holds.
        // When custom compiler passes are active, transport every changed carried extension (including any that were
        // previously lazily skipped when `!need_sync`); otherwise only transport compiler-input extensions and lazily
        // poison all other changed carried extensions on the worker so any unexpected read traps.
        let ext_deltas_res = {
            let (removed, sync_pairs, known_uncapturable, lazy_poison, known_fns) = QUEUE.with(|q| {
                let q = q.borrow();
                let removed: Vec<usize> = q.worker_ext_states.keys().copied().filter(|i| !from.contains_key(i)).collect();
                let mut sync_pairs = Vec::new();
                let mut known_uncapturable = Vec::new();
                let mut lazy_poison = Vec::new();
                for (i, s) in &carried {
                    if q.worker_ext_states.get(i) == Some(s) {
                        continue;
                    }
                    let need_sync = has_custom_passes
                        || q.read_wait_all
                        || q.compiler_inputs.contains(i)
                        || q.read_wait.contains(i)
                        || q.changed.contains(i);
                    if need_sync {
                        match q.poisoned_exts.get(i) {
                            Some((prev, true)) if prev == s => known_uncapturable.push((*i, s.clone())),
                            _ => sync_pairs.push((*i, s.clone())),
                        }
                    } else if q.poisoned_exts.get(i).is_none_or(|(prev, _)| prev != s) {
                        lazy_poison.push((*i, s.clone()));
                    }
                }
                (removed, sync_pairs, known_uncapturable, lazy_poison, q.worker_known_fns)
            });
            if !removed.is_empty() {
                let names = env::extension_names(&mut meta.rt).unwrap_or_default();
                let desc: Vec<String> = removed.iter().map(|i| format!("{i}({})", names.get(i).map(String::as_str).unwrap_or("?"))).collect();
                Err(format!("carried extension state(s) removed on the command thread: {}", desc.join(", ")))
            } else if sync_pairs.is_empty() {
                Ok((None, known_uncapturable, lazy_poison))
            } else {
                let indices: Vec<usize> = sync_pairs.iter().map(|(i, _)| *i).collect();
                let objs: Vec<Obj> = sync_pairs.iter().map(|(_, s)| s.ref_handle().to_owned()).collect();
                let refs: Vec<_> = objs.iter().map(Obj::borrow).collect();
                let base_fns = known_fns.max(meta.rt.imported_function_count() as u32);
                let local: FxHashSet<u32> = (base_fns..meta.rt.fns.len() as u32).collect();
                match BranchLeanGraph::capture(&mut meta.rt, &refs, &local) {
                    Ok(graph) => Ok((Some((indices, sync_pairs, graph)), known_uncapturable, lazy_poison)),
                    Err(_) => {
                        let mut good_pairs = Vec::new();
                        let mut bad_pairs = known_uncapturable;
                        for (i, s) in sync_pairs {
                            let obj = s.ref_handle().to_owned();
                            if BranchLeanGraph::capture(&mut meta.rt, &[obj.borrow()], &local).is_ok() {
                                good_pairs.push((i, s));
                            } else {
                                bad_pairs.push((i, s));
                            }
                        }
                        if good_pairs.is_empty() {
                            Ok((None, bad_pairs, lazy_poison))
                        } else {
                            let good_idxs: Vec<usize> = good_pairs.iter().map(|(i, _)| *i).collect();
                            let good_objs: Vec<Obj> = good_pairs.iter().map(|(_, s)| s.ref_handle().to_owned()).collect();
                            let good_refs: Vec<_> = good_objs.iter().map(Obj::borrow).collect();
                            match BranchLeanGraph::capture(&mut meta.rt, &good_refs, &local) {
                                Ok(graph) => Ok((Some((good_idxs, good_pairs, graph)), bad_pairs, lazy_poison)),
                                Err(why) => Err(why),
                            }
                        }
                    }
                }
            }
        };
        let scope_mark = QUEUE.with(|q| q.borrow().scope_mark);
        let full_scope = env::scope_log(&meta.rt);
        let from_scope_len = full_scope.len();
        let names = &meta.rt.elab().m.st_ref().names;
        let scope_ops: Vec<WireScopeOp> = full_scope.get(scope_mark..).unwrap_or_default().iter()
            .map(|op| wire_scope_op(names, op)).collect();
        let options = options::BranchScopeOptions::capture(&mut meta.rt).map_err(meta_err)?;
        let in_lean_command = meta.rt.host.lean_commands > 0;
        Ok((from, from_scope_len, scope_ops, options, ext_deltas_res, in_lean_command, observe_io))
    })();
    e.m.import_work_end(capture_hb_mark);
    let (from, from_scope_len, scope_ops, options, ext_deltas_res, in_lean_command, observe_io) = capture_res?;
    let (ext_deltas, uncapturable_sync, lazy_poison) = match ext_deltas_res {
        Ok(triple) => triple,
        Err(why) => {
            eprintln!("COMPILE_JOB module={} stopped: {why}", e.m.st_ref().names.display(e.module));
            if started {
                flush_into_command_messages(e)?;
            }
            QUEUE.with(|q| q.borrow_mut().stopped = true);
            return Ok(false);
        }
    };
    // If custom compiler passes are active or an uncapturable extension is a compiler output/changed extension,
    // serialize cleanly on the command thread rather than risking a poisoned read on the worker.
    let must_serialize = !uncapturable_sync.is_empty() && QUEUE.with(|q| {
        let q = q.borrow();
        q.read_wait_all
            || uncapturable_sync.iter().any(|(i, _)| {
                q.read_wait.contains(i) || q.changed.contains(i) || q.inline_ext == Some(*i) || q.impl_ext == Some(*i)
            })
    });
    if must_serialize {
        let idxs: Vec<usize> = uncapturable_sync.iter().map(|(i, _)| *i).collect();
        eprintln!("COMPILE_JOB module={} stopped: uncapturable compiler extension(s) {idxs:?}", e.m.st_ref().names.display(e.module));
        if started {
            flush_into_command_messages(e)?;
        }
        QUEUE.with(|q| q.borrow_mut().stopped = true);
        return Ok(false);
    }
    // The command thread changed a state a job had changed, with no job out: if it was not captured in ext_deltas,
    // stop cleanly. (If it IS in ext_deltas, the worker receives the updated state and stays in sync.)
    let diverged = QUEUE.with(|q| {
        let q = q.borrow();
        let delta_set: FxHashSet<usize> = ext_deltas.as_ref().map_or_else(FxHashSet::default, |(idxs, _, _)| idxs.iter().copied().collect());
        q.pending.is_empty() && q.committed.as_ref().is_some_and(|c| q.changed.iter().any(|i| c.get(i) != from.get(i) && !delta_set.contains(i)))
    });
    if diverged {
        eprintln!("COMPILE_JOB module={} stopped: the command thread changed the compiler's states", e.m.st_ref().names.display(e.module));
        QUEUE.with(|q| q.borrow_mut().stopped = true);
        return Ok(false);
    }
    let ext_deltas = ext_deltas.map(|(indices, pairs, graph)| {
        QUEUE.with(|q| {
            let mut q = q.borrow_mut();
            for (i, s) in pairs {
                q.poisoned_exts.remove(&i);
                if let Some(c) = q.committed.as_mut() {
                    c.insert(i, s.clone());
                }
                q.worker_ext_states.insert(i, s);
            }
        });
        (indices, graph)
    });
    let poisoned_exts: Vec<usize> = QUEUE.with(|q| {
        let mut q = q.borrow_mut();
        for (i, s) in lazy_poison {
            q.worker_ext_states.remove(&i);
            q.poisoned_exts.insert(i, (s, false));
        }
        for (i, s) in uncapturable_sync {
            q.worker_ext_states.remove(&i);
            q.poisoned_exts.insert(i, (s, true));
        }
        q.poisoned_exts.keys().copied().collect()
    });
    let (mut all_inlines, mut all_impls) = QUEUE.with(|q| std::mem::take(&mut q.borrow_mut().marks));
    all_inlines.extend_from_slice(inlines);
    all_impls.extend_from_slice(impls);
    let mod_name = e.m.st_ref().names.display(e.module).to_string();
    let (first, delta) = QUEUE.with(|q| {
        let mut q = q.borrow_mut();
        let first = !q.started;
        q.started = true;
        q.scope_mark = from_scope_len;
        let prev_rev = if first { 0 } else { q.record_rev_mark };
        let logged = super::records_after(&mod_name, prev_rev);
        let mut records = Vec::with_capacity(logged.len());
        let mut next_rev = prev_rev;
        for l in logged {
            next_rev = next_rev.max(l.id as usize);
            if !q.worker_record_ids.contains(&l.id) {
                records.push((l.layer, l.record.clone()));
            }
        }
        q.record_rev_mark = next_rev.max(from_rev);
        let delta = BranchModuleDelta::for_compile(e, first, &mut q.mark, &records);
        (first, delta)
    });
    let st = e.m.st_ref();
    let names = &st.names;
    let job = Job {
        delta: (first, delta),
        scope_ops,
        ext_deltas,
        poisoned_exts,
        options,
        groups: groups.iter().map(|g| (
            g.names.iter().map(|&n| wire(names, n)).collect(),
            g.errors,
            BranchSyntax::capture(&g.reference, st, &e.file_text),
        )).collect(),
        inlines: all_inlines.iter().map(|&(n, k, attr)| (wire(names, n), k, attr)).collect(),
        impls: all_impls.iter().map(|&(n, i)| (wire(names, n), wire(names, i))).collect(),
        command_pos: e.command_pos,
        reference: BranchSyntax::capture(e.get_ref(), st, &e.file_text),
        suppress_elab_errors: e.suppress_elab_errors,
        hb_now,
        hb_rem,
        hb_core_init,
        hb_max,
        command: QUEUE.with(|q| q.borrow().command),
        reset_same_cmd_hb: QUEUE.with(|q| {
            let mut q = q.borrow_mut();
            let r = q.same_cmd_hb_reset;
            q.same_cmd_hb_reset = false;
            r
        }),
        observe_io,
        verify_states,
    };
    let has_inlines = !all_inlines.is_empty();
    let has_impls = !all_impls.is_empty();
    let label: Vec<String> = groups.iter().flat_map(|g| g.names.iter().map(|&n| names.display(n))).collect();
    let record_slot = ModuleMark::record_slot(e);
    QUEUE.with(|q| {
        let mut q = q.borrow_mut();
        let reply = (q.worker.as_mut().expect("the module's compiler worker"))(job);
        let command = q.command;
        let cmd_line = q.cmd_line;
        let cmd_kind = q.cmd_kind.clone();
        let in_handler = q.in_handler;
        let row = q.rows.len();
        q.rows.push(Row { names: label.join(","), command, capture: t0.elapsed().as_secs_f64(), sent: Some(Instant::now()), ..Row::default() });
        q.pending.push_back(Pending {
            reply, from, from_rev, from_scope_len, reads: FxHashSet::default(),
            record_slot, message_slot: None, has_inlines, has_impls, hb_from: (hb_now, hb_rem),
            command, cmd_line, cmd_kind, in_handler, row,
        });
    });
    // A Lean-hosted command (such as `#guard_msgs in def ...`) inspects `st.messages` before returning to the driver.
    // Wait for this job now and deliver its structured messages directly into `e.messages`.
    if in_lean_command {
        flush_into_command_messages(e)?;
    }
    Ok(true)
}

/// Whether reading extension `index`'s state waits for the jobs out: custom passes are active, it is a compiler
/// extension, or some job changed it. A read that does not is noted for their commits' check.
pub(in crate::elab::lean_meta) fn reading(index: usize) -> bool {
    if !queue_active() { return false; }
    QUEUE.with(|q| {
        let mut q = q.borrow_mut();
        if q.pending.is_empty() || q.committing {
            return false;
        }
        if !q.read_wait_all && q.speculative_extra_mod_use_depth > 0 && q.extra_mod_use_ext == Some(index) {
            return false;
        }
        if q.read_wait_all
            || q.read_wait.contains(&index)
            || (q.inline_ext == Some(index) && q.pending.iter().any(|p| p.has_inlines))
            || (q.impl_ext == Some(index) && q.pending.iter().any(|p| p.has_impls))
        {
            return true;
        }
        for p in q.pending.iter_mut() {
            p.reads.insert(index);
        }
        false
    })
}

/// Commit pending compile jobs before an explicit reader of `Lean.extraModUses` (export, `wf` scope snapshot, or
/// `trace.extraModUses`) so it observes every worker-recorded dependency.
pub(in crate::elab::lean_meta) fn flush_for_extra_mod_uses<C: Core>(rt: &mut Rt<MetaHost<C>>) -> lean_rt::interp::R<()> {
    if !queue_active() { return Ok(()); }
    if env::in_swapped_env(rt) {
        return Ok(());
    }
    let should_wait = QUEUE.with(|q| {
        let q = q.borrow();
        !q.pending.is_empty() && !q.committing
    });
    if should_wait {
        commit_states(rt, true)
    } else {
        Ok(())
    }
}

/// Before the command thread reads or sets extension `index`'s state: commit the jobs out if the read waits for them
/// ([`reading`]).
pub(in crate::elab::lean_meta) fn on_read<C: Core>(rt: &mut Rt<MetaHost<C>>, index: usize) -> lean_rt::interp::R<()> {
    if !queue_active() { return Ok(()); }
    if env::in_swapped_env(rt) {
        return Ok(());
    }
    if QUEUE.with(|q| q.borrow().poisoned_reads.contains(&index)) {
        let name = env::extension_names(rt).ok().and_then(|ns| ns.into_iter().find(|(i, _)| *i == index).map(|(_, n)| n));
        return Err(Trap(format!("worker compile read poisoned command extension {index} ({})", name.as_deref().unwrap_or("?"))));
    }
    if reading(index) {
        let t0 = Instant::now();
        let r = commit_states(rt, true);
        let dt = t0.elapsed().as_secs_f64();
        QUEUE.with(|q| {
            let mut q = q.borrow_mut();
            let entry = q.wait_by_ext.entry(index).or_insert((0, 0.0));
            entry.0 += 1;
            entry.1 += dt;
        });
        r
    } else {
        Ok(())
    }
}

/// Whether `Core.checkSystem` should flush pending compiles before checking `maxHeartbeats`.
/// Only needed when profiling or when a custom compiler pass is active; standard compiles enforce cumulative
/// same-command `maxHeartbeats` on the worker itself and fold deterministically at command boundaries.
pub(in crate::elab::lean_meta) fn should_flush_heartbeat_check() -> bool {
    if !queue_active() { return false; }
    QUEUE.with(|q| {
        let q = q.borrow();
        !q.committing
            && !q.pending.is_empty()
            && (q.read_wait_all || (profiling_build() && q.pending.iter().any(|p| p.command == q.command)))
    })
}

fn drain_deferred_prior_hb(m: &mut NativeMeta) {
    let charges = QUEUE.with(|q| {
        let mut q = q.borrow_mut();
        q.same_cmd_hb_reset = true;
        std::mem::take(&mut q.deferred_prior_hb)
    });
    for (charge, from) in charges {
        m.charge_compile_heartbeats(charge, from, false);
    }
}

/// Before Lean code reads `IO.getNumHeartbeats`: flush only when a custom compiler pass is active (`read_wait_all`)
/// or profiling is enabled with a same-command pending compile. Standard compiles enforce cumulative same-command
/// `maxHeartbeats` on the worker and fold deterministically at top-level command boundaries (`at_command` / `flush`
/// / `on_heartbeat_set`), avoiding timing races and eliminating same-command pipeline stalls.
pub(in crate::elab::lean_meta) fn on_heartbeat_read<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    if !queue_active() { return; }
    if env::in_swapped_env(rt) || rt.host.in_frontend_linters > 0 || !rt.host.tasks.is_empty() {
        return;
    }
    let should_wait = QUEUE.with(|q| {
        let q = q.borrow();
        !q.pending.is_empty()
            && !q.committing
            && (q.read_wait_all || (profiling_build() && q.pending.iter().any(|p| p.command == q.command)))
    });
    if !should_wait {
        return;
    }
    let t0 = Instant::now();
    let r = commit_states(rt, true);
    let dt = t0.elapsed().as_secs_f64();
    QUEUE.with(|q| {
        let mut q = q.borrow_mut();
        q.hb_waits.0 += 1;
        q.hb_waits.1 += dt;
        if let Err(Trap(t)) = r && q.deferred_error.is_none() {
            q.deferred_error = Some(t);
        }
    });
}

/// Before Lean code explicitly resets the counter via `IO.setNumHeartbeats`: commit all pending worker jobs and
/// drain any deferred prior-command charges so they do not apply after the explicit reset.
pub(in crate::elab::lean_meta) fn on_heartbeat_set<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    if !queue_active() { return; }
    if env::in_swapped_env(rt) || rt.host.in_frontend_linters > 0 || !rt.host.tasks.is_empty() {
        return;
    }
    let should_wait = QUEUE.with(|q| {
        let q = q.borrow();
        !q.pending.is_empty() && !q.committing
    });
    if should_wait {
        let t0 = Instant::now();
        let r = commit_states(rt, true);
        let dt = t0.elapsed().as_secs_f64();
        QUEUE.with(|q| {
            let mut q = q.borrow_mut();
            q.hb_waits.0 += 1;
            q.hb_waits.1 += dt;
            if let Err(Trap(t)) = r && q.deferred_error.is_none() {
                q.deferred_error = Some(t);
            }
        });
    }
    if let Some(elab) = (rt.elab() as &mut dyn std::any::Any).downcast_mut::<Elab<NativeMeta>>() {
        drain_deferred_prior_hb(&mut elab.m);
    }
}

/// Stop the queue and drop any remaining pending jobs after a fatal worker or commit failure so subsequent commands
/// do not re-read a dead channel.
fn abort_queue() {
    QUEUE.with(|q| {
        let mut q = q.borrow_mut();
        q.stopped = true;
        q.pending.clear();
    });
}

/// Commit the jobs out, in order, inside the running runtime: all of them, waiting for each (`wait`), or those done.
/// Their records and messages wait for [`take_with_mode`].
fn commit_states<C: Core>(rt: &mut Rt<MetaHost<C>>, wait: bool) -> lean_rt::interp::R<()> {
    debug_assert!(!env::in_swapped_env(rt), "compile_job::commit_states inside swapped-out environment view");
    loop {
        let waited = Instant::now();
        let received = QUEUE.with(|q| {
            let q = q.borrow();
            let Some(p) = q.pending.front() else { return None };
            Some(if wait { p.reply.recv().map_err(|_| TryRecvError::Disconnected) } else { p.reply.try_recv() })
        });
        let record_fatal = |p: &Pending, reason: &str| {
            QUEUE.with(|q| {
                let mut q = q.borrow_mut();
                if q.fatal_error.is_none() {
                    q.fatal_error = Some(FatalCompileError {
                        command: p.command,
                        line: p.cmd_line,
                        kind: p.cmd_kind.clone(),
                        reason: reason.to_owned(),
                        in_handler: p.in_handler,
                    });
                }
            });
        };
        let (p, done) = match received {
            None | Some(Err(TryRecvError::Empty)) => return Ok(()),
            Some(Err(TryRecvError::Disconnected)) => {
                let p = QUEUE.with(|q| q.borrow_mut().pending.pop_front());
                if let Some(p) = &p {
                    record_fatal(p, "the compiler worker stopped");
                }
                abort_queue();
                return Err(Trap("the compiler worker stopped".into()));
            }
            Some(Ok(res)) => {
                let p = QUEUE.with(|q| q.borrow_mut().pending.pop_front().expect("the job received"));
                match res {
                    Ok(done) => (p, done),
                    Err(e) => {
                        record_fatal(&p, &e);
                        abort_queue();
                        return Err(Trap(e));
                    }
                }
            }
        };
        let wait_seconds = waited.elapsed().as_secs_f64();
        let t = Instant::now();
        let (records, messages) = (done.records.len(), done.messages.len() + done.console.len());
        let worker = done.seconds;
        QUEUE.with(|q| q.borrow_mut().committing = true);
        let taken = commit(rt, done, &p);
        QUEUE.with(|q| q.borrow_mut().committing = false);
        let taken = match taken {
            Ok(taken) => taken,
            Err(e) => {
                record_fatal(&p, &e.0);
                abort_queue();
                return Err(e);
            }
        };
        let commit_seconds = t.elapsed().as_secs_f64();
        let live = env::live_states(rt);
        QUEUE.with(|q| {
            let mut q = q.borrow_mut();
            q.taken.push(taken);
            let row = &mut q.rows[p.row];
            row.wait = wait_seconds;
            row.commit = commit_seconds;
            row.worker = worker;
            row.out = row.sent.map_or(0.0, |s| s.elapsed().as_secs_f64());
            row.records = records;
            row.messages = messages;
            q.committed = Some(live);
        });
    }
}

/// Replace each state job `p` changed with the job's, having checked that the command thread's is still the one the
/// job compiled from and that the command thread did not read it while the job was out. All validation (record JSON
/// parsing, entry downcast and `realize::owned` retention, live state preparation, and optional post-commit digest
/// verification) completes before any observable state, queue metadata, or heartbeat charge is published; any failure
/// rolls back completely with zero partial mutation.
fn commit<C: Core>(rt: &mut Rt<MetaHost<C>>, done: Done, p: &Pending) -> lean_rt::interp::R<Taken> {
    // Transport replay, record staging, and optional post-commit digest verification are leap's offload mechanism,
    // not Lean elaboration work: bracket them so they neither leak into the command's heartbeat budget nor mutate
    // heartbeats on a rolled-back commit. Only `done.heartbeats` is charged upon infallible publish.
    let hb_mark = (rt.elab() as &mut dyn std::any::Any)
        .downcast_mut::<Elab<NativeMeta>>()
        .map(|elab| elab.m.import_work_begin());
    let mut hb_mark = hb_mark;
    let res = commit_staged(rt, done, p, &mut hb_mark);
    if res.is_err()
        && let Some(mark) = hb_mark.take()
        && let Some(elab) = (rt.elab() as &mut dyn std::any::Any).downcast_mut::<Elab<NativeMeta>>()
    {
        elab.m.import_work_end(mark);
    }
    res
}

fn commit_staged<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    done: Done,
    p: &Pending,
    hb_mark: &mut Option<crate::meta::ImportMark>,
) -> lean_rt::interp::R<Taken> {
    let live = env::live_states(rt);
    for &i in &done.changed {
        if live.get(&i) != p.from.get(&i) {
            return Err(Trap(format!("extension {i}'s state changed on the command thread while a worker compiled from it")));
        }
        if p.reads.contains(&i) {
            return Err(Trap(format!("the command thread read extension {i}'s state while a worker's compile changed it")));
        }
    }
    let (objs, new_memo) = QUEUE.with(|q| {
        let q = q.borrow();
        done.graph.replay_incremental(rt, &Default::default(), &q.replayed)
    });
    if objs.len() != done.changed.len() + done.records.len() {
        return Err(Trap(format!(
            "worker graph root count mismatch: got {}, expected {}",
            objs.len(),
            done.changed.len() + done.records.len()
        )));
    }
    let (states, entries) = objs.split_at(done.changed.len());
    // Stage ALL record JSON parsing, downcasting, and Lean-entry retention before mutating anything.
    let mut prepared_records = Vec::with_capacity(done.records.len());
    let keep_entries = super::file_build();
    for (record, entries) in done.records.into_iter().zip(entries) {
        serde_json::from_str::<serde_json::Value>(&record)
            .map_err(|e| Trap(format!("a worker's record is invalid JSON ({record}): {e}")))?;
        let rec = crate::record::Record::from_json(&mut rt.elab().m.st().names, &crate::json::J::parse(&record))
            .map_err(|e| Trap(format!("a worker's record {record}: {e}")))?;
        let arr: Obj<lean_rt::view::Array<lean_rt::obj::Any>> = entries.clone().downcast().map_err(Trap)?;
        let lasting = if keep_entries && !arr.borrow().is_empty() {
            Some(env::prepare_record_entries(rt, arr)?)
        } else {
            None
        };
        prepared_records.push((rec, lasting));
    }
    // Plan record logging and stage live-version reconciliation BEFORE mutating `RECORDS`, `Exts`, `Queue`,
    // `Elab`, or heartbeats. Any trap here leaves zero published partial state and surfaces as an error.
    let current_command = QUEUE.with(|q| q.borrow().command);
    let splice_slot = (p.command != current_command || rt.elab().effects.entries.visible_tagged().next().is_none())
        .then_some(p.record_slot);
    let (to_log, to_attach) = rt.elab().plan_prepared_records_log(&prepared_records, splice_slot);
    let mut invalidate_mask = 0u64;
    for (rec, _) in &to_log {
        invalidate_mask |= super::records::record_bucket_mask(rec);
    }
    if invalidate_mask != 0 {
        for &read_idx in &p.reads {
            if let Some(bucket) = env::record_taker_bucket(rt, read_idx)?
                && (invalidate_mask & (1u64 << bucket)) != 0
            {
                let ext_name = env::extension_names(rt).ok().and_then(|ns| ns.into_iter().find(|(i, _)| *i == read_idx).map(|(_, n)| n));
                return Err(Trap(format!(
                    "the command thread read or modified record-taking extension {read_idx} ({}, bucket={bucket}) while a worker's compile logged a record for it",
                    ext_name.as_deref().unwrap_or("?")
                )));
            }
        }
    }
    let mod_name = if !to_log.is_empty() {
        { let elab = rt.elab(); Some(elab.m.st_ref().names.display(elab.module).to_string()) }
    } else {
        None
    };
    let staged_spliced = if let Some(ref mod_name) = mod_name {
        let (preview_ins, preview_shifted, preview_all) =
            super::preview_splice_records_after(mod_name, p.from_rev, &to_log, &to_attach);
        Some(env::prepare_spliced_records(rt, &preview_ins, preview_shifted, &preview_all, invalidate_mask)?)
    } else {
        None
    };
    // Stage all fallible state preparations before publishing any state.
    let mut prepared = Vec::with_capacity(done.changed.len());
    for (&i, state) in done.changed.iter().zip(states) {
        let state: env::State = state.clone().into();
        prepared.push(env::prepare_live_state(rt, i, state)?);
    }
    // If post-commit digest verification is requested, tentatively publish against a full rollback snapshot and
    // verify EVERY digest BEFORE mutating queue state, records, or heartbeats.
    let mut already_published = false;
    if !done.post_digests.is_empty() {
        let rollback = env::snapshot_live_states(rt, &done.changed);
        for prep in &prepared {
            env::publish_live_state(rt, prep, p.from_rev, p.from_scope_len);
        }
        for (ext_idx, expected_digest) in done.post_digests {
            match env::extension_post_digest(rt, ext_idx) {
                Ok(actual_digest) if actual_digest == expected_digest => {}
                Ok(_) => {
                    env::restore_live_states(rt, rollback);
                    return Err(Trap(format!(
                        "post-commit state/export digest mismatch for extension {ext_idx}"
                    )));
                }
                Err(e) => {
                    env::restore_live_states(rt, rollback);
                    return Err(e);
                }
            }
        }
        already_published = true;
    }
    // Publish infallibly: everything fallible above (including live-version splice reconciliation) succeeded.
    let had_records = !prepared_records.is_empty();
    let (spliced, removed_dups) = if had_records {
        rt.elab().publish_prepared_records_into_elab(prepared_records, splice_slot)
    } else {
        (0, Vec::new())
    };
    let mut logged_ids = Vec::new();
    let mut max_logged = None;
    let mut shifted_res = None;
    if let (Some(mod_name), Some(staged)) = (mod_name, staged_spliced) {
        let (inserted, shifted) = super::splice_records_after(mod_name, p.from_rev, &to_log);
        logged_ids.reserve(inserted.len());
        for (logged, lasting) in inserted.into_iter().zip(to_attach) {
            env::apply_prepared_record_entries(&logged, lasting);
            logged_ids.push(logged.id);
        }
        max_logged = logged_ids.iter().copied().max().map(|id| id as usize);
        if let Some((old_ceiling, shift)) = shifted {
            env::shift_applied_after(rt, old_ceiling, shift);
            shifted_res = Some((old_ceiling, shift));
        }
        env::commit_spliced_records(rt, staged);
    }
    let current_command = QUEUE.with(|q| {
        let mut q = q.borrow_mut();
        q.replayed.extend(new_memo);
        q.commit_epoch += 1;
        let epoch = q.commit_epoch;
        for prep in prepared {
            let i = prep.index;
            let state = prep.state.clone();
            if !already_published {
                env::publish_live_state(rt, &prep, p.from_rev, p.from_scope_len);
            }
            if q.inline_ext != Some(i) && q.impl_ext != Some(i) {
                q.read_wait.insert(i);
            }
            q.changed.insert(i);
            q.worker_ext_states.insert(i, state.clone());
            for later in q.pending.iter_mut() {
                later.from.insert(i, state.clone());
            }
            q.committed_states.insert(i, CommittedState {
                epoch,
                prepared: prep,
                from_rev: p.from_rev,
                from_scope_len: p.from_scope_len,
            });
        }
        if let Some((old_ceiling, shift)) = shifted_res {
            if q.record_rev_mark >= old_ceiling {
                q.record_rev_mark += shift;
            }
            let shifted_ids: FxHashSet<u64> = q.worker_record_ids.iter().map(|&id| {
                if id as usize >= old_ceiling { id + shift as u64 } else { id }
            }).collect();
            q.worker_record_ids = shifted_ids;
            for later in q.pending.iter_mut() {
                if later.from_rev >= old_ceiling {
                    later.from_rev += shift;
                }
            }
            for cs in q.committed_states.values_mut() {
                if cs.from_rev >= old_ceiling {
                    cs.from_rev += shift;
                }
            }
        }
        if !logged_ids.is_empty() {
            q.worker_record_ids.extend(logged_ids);
        }
        if spliced > 0 {
            q.mark.note_worker_records(p.record_slot, spliced);
            for later in q.pending.iter_mut() {
                if later.record_slot >= p.record_slot {
                    later.record_slot += spliced;
                }
            }
        }
        for dup_idx in removed_dups {
            q.mark.note_removed_record(dup_idx);
            for later in q.pending.iter_mut() {
                if later.record_slot > dup_idx {
                    later.record_slot -= 1;
                }
            }
        }
        q.command
    });
    if let Some(new_rev) = max_logged {
        for &ext in &done.changed {
            env::advance_applied_if_at(rt, ext, p.from_rev, new_rev);
        }
    }
    if let Some(worker_obs) = done.observed
        && let Some(obs) = rt.io.observed.as_mut()
    {
        obs.read.extend(worker_obs.read);
        obs.listed.extend(worker_obs.listed);
        obs.stat.extend(worker_obs.stat);
        obs.lstat.extend(worker_obs.lstat);
        obs.real.extend(worker_obs.real);
        obs.env.extend(worker_obs.env);
        obs.spawned.extend(worker_obs.spawned);
    }
    if let Some(elab) = (rt.elab() as &mut dyn std::any::Any).downcast_mut::<Elab<NativeMeta>>() {
        if let Some(mark) = hb_mark.take() {
            elab.m.import_work_end(mark);
        }
        let same_cmd = p.command == current_command;
        if (same_cmd && profiling_build()) || QUEUE.with(|q| q.borrow().read_wait_all) {
            elab.m.charge_compile_heartbeats(done.heartbeats, p.hb_from, same_cmd);
            QUEUE.with(|q| q.borrow_mut().same_cmd_hb_reset = true);
        } else {
            QUEUE.with(|q| q.borrow_mut().deferred_prior_hb.push((done.heartbeats, p.hb_from)));
        }
    }
    Ok(Taken {
        had_records,
        console: done.console,
        messages: done.messages,
        extra_errors: done.extra_errors,
        message_slot: p.message_slot,
        command: p.command,
        cmd_line: p.cmd_line,
        cmd_kind: p.cmd_kind.clone(),
        in_handler: p.in_handler,
    })
}

/// At command `k`'s start: commit the jobs done and take their records and messages.
/// Always drains any already-accepted jobs before surfacing a commit or deferred error.
pub(crate) fn at_command(e: &mut Elab<NativeMeta>, k: usize) -> R<()> {
    if !queue_active() {
        QUEUE.with(|q| q.borrow_mut().command = k);
        return Ok(());
    }
    let deferred = check_deferred_error();
    let pending = QUEUE.with(|q| {
        let mut q = q.borrow_mut();
        q.command = k;
        q.same_cmd_hb_reset = true;
        deferred.is_ok() && !q.pending.is_empty()
    });
    let commit_res = if pending {
        let mut meta = Meta::enter(e).ok_or_else(|| crate::meta::Ex::error("a compile without the meta layer"))?;
        commit_states(&mut meta.rt, false).map_err(meta_err)
    } else {
        Ok(())
    };
    drain_deferred_prior_hb(&mut e.m);
    let taken_res = take_with_mode(e, false);
    deferred?;
    commit_res?;
    taken_res
}

/// Commit every job out, waiting for each, and take their records and messages.
/// Always drains any already-accepted jobs before surfacing a commit or deferred error.
pub(crate) fn flush(e: &mut Elab<NativeMeta>) -> R<()> {
    if !queue_active() { return Ok(()); }
    let deferred = check_deferred_error();
    let commit_res = if deferred.is_ok() && QUEUE.with(|q| !q.borrow().pending.is_empty()) {
        let mut meta = Meta::enter(e).ok_or_else(|| crate::meta::Ex::error("a compile without the meta layer"))?;
        commit_states(&mut meta.rt, true).map_err(meta_err)
    } else {
        Ok(())
    };
    drain_deferred_prior_hb(&mut e.m);
    let taken_res = take_with_mode(e, false);
    deferred?;
    commit_res?;
    taken_res
}

/// Like [`flush`], delivering any messages belonging to the currently active command directly into `e.messages`
/// (used inside Lean-hosted commands like `#guard_msgs`).
pub(crate) fn flush_into_command_messages(e: &mut Elab<NativeMeta>) -> R<()> {
    if !queue_active() { return Ok(()); }
    let deferred = check_deferred_error();
    let commit_res = if deferred.is_ok() && QUEUE.with(|q| !q.borrow().pending.is_empty()) {
        let mut meta = Meta::enter(e).ok_or_else(|| crate::meta::Ex::error("a compile without the meta layer"))?;
        commit_states(&mut meta.rt, true).map_err(meta_err)
    } else {
        Ok(())
    };
    let taken_res = take_with_mode(e, true);
    deferred?;
    commit_res?;
    taken_res
}

/// Shift tracked record revisions at or above `old_ceiling` by `+shift` after `RECORDS` suffix renumbering.
#[cfg(test)]
fn shift_queue_revisions(old_ceiling: usize, shift: usize, _remaining_taken: &mut [Taken]) {
    QUEUE.with(|q| {
        let mut q = q.borrow_mut();
        if q.record_rev_mark >= old_ceiling {
            q.record_rev_mark += shift;
        }
        let shifted_ids: FxHashSet<u64> = q.worker_record_ids.iter().map(|&id| {
            if id as usize >= old_ceiling { id + shift as u64 } else { id }
        }).collect();
        q.worker_record_ids = shifted_ids;
        for p in q.pending.iter_mut() {
            if p.from_rev >= old_ceiling {
                p.from_rev += shift;
            }
        }
        for cs in q.committed_states.values_mut() {
            if cs.from_rev >= old_ceiling {
                cs.from_rev += shift;
            }
        }
    });
}

/// Take the committed jobs' prepared records and messages, in their order.
/// Deliver a worker `WireMessage` into the active command's `MessageLog` (both native entries and Lean's
/// `MessageLog` mirror so subsequent Lean callbacks like frontend linters or `#guard_msgs` preserve it).
fn append_wire_message(e: &mut Elab<NativeMeta>, wm: WireMessage) -> R<()> {
    let hb_mark = e.m.import_work_begin();
    let res = (|| -> R<()> {
        let Some(mut meta) = Meta::enter(e) else {
            e.messages.push(wm.into_message());
            return Ok(());
        };
        let rt = &mut meta.rt;
        let logged = (|| -> lean_rt::interp::R<()> {
            let opts = options::caller(rt)?;
            let pos = Obj::<lean_rt::view::Nat>::small(0);
            let sev = Obj::<lean_rt::view::Nat>::small(wm.severity as usize);
            let m = lean_rt::calls::native_text_message(
                rt,
                pos.borrow(),
                Obj::none(),
                sev.borrow(),
                Obj::string_of(&wm.text),
                opts.borrow(),
                lean_rt::typed::Erased,
            )?;
            let mut m = m.into_mut();
            m.set_pos(Obj::<lean_rt::views::Position>::new(
                Obj::<lean_rt::view::Nat>::small(wm.line),
                Obj::<lean_rt::view::Nat>::small(wm.column),
            ));
            m.set_end_pos(match wm.end {
                Some((l, c)) => Obj::some(Obj::<lean_rt::views::Position>::new(
                    Obj::<lean_rt::view::Nat>::small(l),
                    Obj::<lean_rt::view::Nat>::small(c),
                )),
                None => Obj::none(),
            });
            m.set_is_silent(wm.silent);
            if let Some(tag) = &wm.name {
                let mut n = lean_rt::name::anonymous().to_owned();
                for part in tag.split('.') {
                    n = lean_rt::name::mk_str(n, part);
                }
                n = lean_rt::name::mk_str(n, "_namedError");
                m.update_data(|data| Obj::<lean_rt::views::MessageData>::tagged(n, data));
            }
            super::messages::append(rt, m.into_obj().borrow())
        })();
        drop(meta);
        logged.map_err(meta_err)
    })();
    e.m.import_work_end(hb_mark);
    res
}

fn take_with_mode(e: &mut Elab<NativeMeta>, into_command_messages: bool) -> R<()> {
    let (mut taken, command) = QUEUE.with(|q| { let mut q = q.borrow_mut(); (std::mem::take(&mut q.taken), q.command) });
    let mut i = 0;
    while i < taken.len() {
        let t = &mut taken[i];
        let had_records = t.had_records;
        let console = std::mem::take(&mut t.console);
        let messages = std::mem::take(&mut t.messages);
        let extra_errors = std::mem::take(&mut t.extra_errors);
        let message_slot = t.message_slot;
        let t_cmd = t.command;
        let cmd_line = t.cmd_line;
        let cmd_kind = t.cmd_kind.take();
        let in_handler = t.in_handler;
        if t_cmd != command && !(!had_records && console.is_empty() && messages.is_empty() && extra_errors.is_empty()) {
            QUEUE.with(|q| q.borrow_mut().late += 1);
        }
        if into_command_messages && t_cmd == command && message_slot.is_none() {
            for line in console {
                e.print_console(1, &format!("{line}\n"));
            }
            for wm in messages {
                append_wire_message(e, wm)?;
            }
            for err in extra_errors {
                e.log_at(&Syntax::missing(), Severity::Error, err.into())?;
            }
        } else {
            let mut lines = console;
            let mut errs = Vec::new();
            for wm in &messages {
                if wm.severity == Severity::Error {
                    errs.push(wm.text.clone());
                }
                if let Some(line) = wm.format_line() {
                    lines.push(line);
                }
            }
            errs.extend(extra_errors);
            if !lines.is_empty() {
                let slot = message_slot.unwrap_or_else(|| e.module_messages.len());
                let added = lines.len();
                e.module_messages.insert_at(slot, lines);
                QUEUE.with(|q| {
                    let mut q = q.borrow_mut();
                    for p in q.pending.iter_mut() {
                        if let Some(s) = &mut p.message_slot && *s >= slot {
                            *s += added;
                        }
                    }
                });
                for later in &mut taken[i + 1..] {
                    if let Some(s) = &mut later.message_slot && *s >= slot {
                        *s += added;
                    }
                }
            }
            if !errs.is_empty() {
                QUEUE.with(|q| {
                    q.borrow_mut().logged_errors.push(LoggedCompileError {
                        command: t_cmd,
                        line: cmd_line,
                        kind: cmd_kind,
                        errors: errs,
                        in_handler,
                    });
                });
            }
        }
        i += 1;
    }
    Ok(())
}

/// The module's jobs, one line each, and a summary line.
pub(crate) fn report() -> Vec<String> {
    QUEUE.with(|q| {
        let q = q.borrow();
        let mut lines: Vec<String> = q.rows.iter().map(|r| format!(
            "cmd={} names={} capture={:.4} wait={:.4} commit={:.4} worker={:.4} out={:.4} records={} messages={}",
            r.command, r.names, r.capture, r.wait, r.commit, r.worker, r.out, r.records, r.messages)).collect();
        let sum = |f: fn(&Row) -> f64| q.rows.iter().map(f).sum::<f64>();
        let mut waits: Vec<_> = q.wait_by_ext.iter().map(|(&i, &(n, s))| (s, i, n)).collect();
        waits.sort_by(|a, b| b.0.total_cmp(&a.0));
        let waits_s: Vec<String> = waits.into_iter().take(6).map(|(s, i, n)| format!("{i}:{n}x/{s:.3}s")).collect();
        lines.push(format!("jobs={} capture={:.3} wait={:.3} commit={:.3} worker={:.3} late={} stopped={} custom_pass={} hb_waits={}x/{:.3}s waits=[{}] changed={:?}",
            q.rows.len(), sum(|r| r.capture), sum(|r| r.wait), sum(|r| r.commit), sum(|r| r.worker), q.late, q.stopped,
            q.read_wait_all, q.hb_waits.0, q.hb_waits.1,
            waits_s.join(","), { let mut c: Vec<_> = q.changed.iter().copied().collect(); c.sort(); c }));
        lines
    })
}

impl Elab<NativeMeta> {
    /// Run `job` on this worker's elaborator: install the module's additions and command-thread extension deltas it
    /// carries, compile, and take the extension states the compile changed, the records of its command, its messages,
    /// and its heartbeats.
    pub(crate) fn run_compile_job(&mut self, job: Job, transport: &mut WorkerTransport) -> Result<Done, String> {
        let t0 = Instant::now();
        match job.delta {
            (true, delta) => delta.install_module(self)?,
            (false, delta) => delta.install_more(self)?,
        }
        if !job.scope_ops.is_empty() {
            let ops: Vec<env::ScopeOp> = job.scope_ops.iter().map(|op| unwire_scope_op(&mut self.m.st.names, op)).collect();
            let mut meta = Meta::enter(self).ok_or("the worker's meta layer")?;
            for op in ops {
                env::scope_op(&mut meta.rt, op);
            }
        }
        if let Some((indices, graph)) = job.ext_deltas {
            let rev = super::record_revision();
            let mut meta = Meta::enter(self).ok_or("the worker's meta layer")?;
            let scope_len = env::scope_log(&meta.rt).len();
            let objs = graph.replay(&mut meta.rt, &Default::default());
            for (i, obj) in indices.into_iter().zip(objs) {
                let prep = env::prepare_live_state(&mut meta.rt, i, obj.into()).map_err(|Trap(t)| t)?;
                env::publish_live_state(&mut meta.rt, &prep, rev, scope_len);
            }
        }
        let st = &mut self.m.st;
        let groups: Vec<CompileGroup> = job.groups.into_iter().map(|(names, errors, reference)| CompileGroup {
            names: names.iter().map(|n| unwire(&mut st.names, n)).collect(),
            errors,
            reference: reference.replay(st),
            realized_for: None,
        }).collect();
        let inlines: Vec<(Name, u8, bool)> = job.inlines.iter().map(|(n, k, attr)| (unwire(&mut st.names, n), *k, *attr)).collect();
        let impls: Vec<(Name, Name)> = job.impls.iter().map(|(n, i)| (unwire(&mut st.names, n), unwire(&mut st.names, i))).collect();
        let job_ref = job.reference.replay(st);
        let before = {
            let mut meta = Meta::enter(self).ok_or("the worker's meta layer")?;
            env::caught_up_states(&mut meta.rt).map_err(|Trap(t)| t)?
        };
        let (scope_options, saved_options) = job.options.install();
        let prev_options = std::mem::replace(&mut self.scope.options, scope_options);
        let prev_cmd_pos = std::mem::replace(&mut self.command_pos, job.command_pos);
        let prev_ref = std::mem::replace(&mut self.reference, job_ref);
        let prev_suppress = std::mem::replace(&mut self.suppress_elab_errors, job.suppress_elab_errors);
        let has_poison = !job.poisoned_exts.is_empty();
        QUEUE.with(|q| {
            q.borrow_mut().poisoned_reads = job.poisoned_exts.into_iter().collect();
        });
        if has_poison {
            set_queue_active(true);
        }
        let (extra_beats, extra_rem) = WORKER_SAME_CMD_HB.with(|c| {
            let (last_cmd, eb, er) = c.get();
            if !job.reset_same_cmd_hb && last_cmd == job.command {
                (eb, er)
            } else {
                c.set((job.command, 0, 0));
                (0, 0)
            }
        });
        let total_rem = job.hb_rem + extra_rem;
        let eff_now = job.hb_now.saturating_add(extra_beats).saturating_add(total_rem / 1000);
        let eff_rem = total_rem % 1000;
        if job.observe_io {
            super::record_file_reads(self);
        }
        let hb_base = self.m.enter_compile_heartbeats(eff_now, eff_rem, job.hb_core_init, job.hb_max);
        let (records, carried) = saved_options.with(|| {
            env::carried_during(|| self.with_exporting(false, |me| me.lean_meta_compile_records(&groups, &inlines, &impls, false)))
        });
        let heartbeats = self.m.leave_compile_heartbeats(hb_base);
        let observed = if job.observe_io {
            Meta::enter(self).and_then(|mut meta| meta.rt.io.observed.take())
        } else {
            None
        };
        WORKER_SAME_CMD_HB.with(|c| {
            let (_, eb, er) = c.get();
            match heartbeats {
                crate::meta::CompileHeartbeats::Delta { beats, remainder } => {
                    let rem = er + remainder;
                    c.set((job.command, eb.saturating_add(beats).saturating_add(rem / 1000), rem % 1000));
                }
                _ => {
                    c.set((job.command, 0, 0));
                }
            }
        });
        QUEUE.with(|q| q.borrow_mut().poisoned_reads.clear());
        set_queue_active(false);
        self.scope.options = prev_options;
        self.command_pos = prev_cmd_pos;
        self.reference = prev_ref;
        self.suppress_elab_errors = prev_suppress;
        let records = records.map_err(|e| format!("{e:?}"))?;
        let (msgs, extra_errors) = self.take_command_messages();
        let console = self.take_module_messages();
        let messages: Vec<WireMessage> = msgs.iter().map(|m| WireMessage::from_message(m)).collect();
        let mut texts = Vec::with_capacity(records.len());
        let mut record_roots: Vec<Obj> = Vec::with_capacity(records.len());
        for r in &records {
            record_roots.push(r.entries.clone().erase());
            texts.push(r.record.clone());
        }
        if !records.is_empty() {
            self.take_records(records).map_err(|e| format!("{e:?}"))?;
        }
        let mut meta = Meta::enter(self).ok_or("the worker's meta layer")?;
        let rt = &mut meta.rt;
        let after = env::caught_up_states(rt).map_err(|Trap(t)| t)?;
        if let Some(i) = before.keys().find(|i| !after.contains_key(i)) {
            return Err(format!("the compile removed extension {i}'s state"));
        }
        let mut changed = Vec::new();
        let mut roots: Vec<Obj> = Vec::new();
        // The states Lean code changed; the others the host built or cached as it read them.
        for (&i, s1) in after.iter() {
            if carried.contains(&i) && before.get(&i) != Some(s1) {
                changed.push(i);
                roots.push(s1.ref_handle().to_owned());
            }
        }
        let mut post_digests = Vec::new();
        if job.verify_states {
            post_digests.reserve(changed.len());
            for &i in &changed {
                post_digests.push((i, env::extension_post_digest(rt, i).map_err(|Trap(t)| t)?));
            }
        }
        roots.extend(record_roots);
        // A closure of a function this runtime added means nothing in the command thread's.
        let local: FxHashSet<u32> = (rt.imported_function_count() as u32..rt.fns.len() as u32).collect();
        let refs: Vec<_> = roots.iter().map(Obj::borrow).collect();
        let graph = match BranchLeanGraph::capture_incremental(rt, &refs, &local, &mut transport.known_impure, &mut transport.known_pure) {
            Ok(graph) => graph,
            Err(e) => {
                let names = env::extension_names(rt).map_err(|Trap(t)| t)?;
                let mut refused = Vec::new();
                for (k, r) in refs.iter().enumerate() {
                    if let Err(why) = BranchLeanGraph::capture(rt, std::slice::from_ref(r), &local) {
                        let what = changed.get(k).map_or_else(|| format!("record {}", k - changed.len()),
                            |i| format!("extension {i} {}", names.get(i).map_or("?", String::as_str)));
                        refused.push(format!("{what}: {why}"));
                    }
                }
                return Err(format!("{e} ({})", refused.join("; ")));
            }
        };
        drop(refs);
        transport.pinned_roots.extend(roots);
        Ok(Done { graph, changed, records: texts, console, messages, extra_errors, heartbeats, observed, post_digests, seconds: t0.elapsed().as_secs_f64() })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env, Store};
    use crate::meta::Meta as NativeMeta;

    fn elab() -> Elab<NativeMeta> {
        Elab::new(NativeMeta::new(Store::empty(), Env::new(Vec::new()), Default::default()))
    }

    #[test]
    fn discarded_environment_tracks_nested_depth_for_parked_lazy_seed() {
        let mut el = elab();
        begin_module(&mut el, true);
        assert!(!queue_active());
        assert_eq!(discarded_depth(), 0);
        let carried: FxHashSet<usize> = [7usize, 42usize].into_iter().collect();
        {
            let _outer = enter_discarded_environment(&mut el).expect("outer discarded");
            assert_eq!(discarded_depth(), 1);
            {
                let _inner = enter_discarded_environment(&mut el).expect("inner discarded");
                assert_eq!(discarded_depth(), 2);
                note_inline_compile(&mut el, LAZY_SINGLE_JOB_HB + 1, &carried);
                QUEUE.with(|q| {
                    let q = q.borrow();
                    assert!(q.worker.is_none());
                    assert!(q.lazy_eligible);
                    assert!(q.changed.is_empty());
                    assert_eq!(q.inline_compile_hb, 0);
                    assert_eq!(q.heavy_inline_jobs, 0);
                });
            }
            assert_eq!(discarded_depth(), 1);
            note_inline_compile(&mut el, LAZY_SINGLE_JOB_HB + 1, &carried);
            QUEUE.with(|q| {
                let q = q.borrow();
                assert!(q.worker.is_none());
                assert!(q.lazy_eligible);
                assert!(q.changed.is_empty());
                assert_eq!(q.inline_compile_hb, 0);
                assert_eq!(q.heavy_inline_jobs, 0);
            });
        }
        assert_eq!(discarded_depth(), 0);
        note_inline_compile(&mut el, 123, &carried);
        QUEUE.with(|q| {
            let q = q.borrow();
            assert!(q.worker.is_none());
            assert!(q.lazy_eligible);
            assert!(q.changed.contains(&7) && q.changed.contains(&42));
            assert_eq!(q.inline_compile_hb, 123);
        });
        set_worker(None);
    }

    #[test]
    fn wire_message_formats_spans_names_and_silence_like_serial() {
        let err = WireMessage {
            severity: Severity::Error,
            line: 12,
            column: 4,
            end: Some((12, 19)),
            name: Some("lean.noncomputable".into()),
            silent: false,
            flags: MessageFlags::default(),
            text: "failed to compile".into(),
        };
        assert_eq!(
            err.format_line().as_deref(),
            Some("12:4-12:19: error(lean.noncomputable): failed to compile")
        );
        let silent = WireMessage { silent: true, ..err.clone() };
        assert_eq!(silent.format_line(), None);
        let msg = err.into_message();
        assert_eq!(msg.severity, Severity::Error);
        assert_eq!(msg.line, 12);
        assert_eq!(msg.column, 4);
        assert_eq!(msg.end, Some((12, 19)));
        assert_eq!(msg.text(), "failed to compile");
    }

    #[test]
    fn late_worker_messages_splice_at_serial_command_position_and_preserve_order() {
        let mut el = elab();
        let r = Syntax::missing();
        el.log_at(&r, Severity::Information, "cmd0 own".into()).unwrap();
        el.command_logged_errors();
        let cmd0_slot = el.module_messages.len();
        el.log_at(&r, Severity::Warning, "cmd1 own".into()).unwrap();
        el.command_logged_errors();
        let cmd1_slot = el.module_messages.len();
        el.mark_kernel_batch();

        el.module_messages.insert_at(cmd0_slot, vec!["5:0: error: cmd0 compile".into()]);
        el.module_messages.insert_at(cmd1_slot + 1, vec!["9:0: info: cmd1 compile".into()]);
        assert_eq!(
            el.take_module_messages(),
            vec![
                "1:0: info: cmd0 own",
                "5:0: error: cmd0 compile",
                "1:0: warning: cmd1 own",
                "9:0: info: cmd1 compile",
            ]
        );
    }

    #[test]
    fn prior_command_compile_heartbeats_do_not_penalize_later_command() {
        use crate::meta::CompileHeartbeats;
        let original = lean_rt::obj::heartbeats();
        let mut el = elab();
        el.m.begin_heartbeats();
        let start = el.m.heartbeats();
        el.m.charge_compile_heartbeats(CompileHeartbeats::Delta { beats: 50_000, remainder: 0 }, (start, 0), false);
        assert_eq!(el.m.heartbeats(), start + 50_000);
        assert_eq!(el.m.hb_core_init(), start + 50_000);
        let (now1, rem1, init1, _) = el.m.compile_heartbeat_budget();
        assert_eq!((now1, rem1, init1), (start + 50_000, 0, start + 50_000));

        el.m.charge_compile_heartbeats(CompileHeartbeats::Delta { beats: 7_500, remainder: 0 }, (now1, rem1), true);
        assert_eq!(el.m.heartbeats(), start + 57_500);
        assert_eq!(el.m.hb_core_init(), start + 50_000);
        let (now2, rem2, init2, _) = el.m.compile_heartbeat_budget();
        assert_eq!((now2, rem2, init2), (start + 57_500, 0, start + 50_000));
        assert_eq!(now2 - init2, 7_500);

        // Fractional-unit carry across worker entry/leave/charge + tight maxHeartbeats boundary:
        // Command has 700/1000 remainder; worker adds 500/1000 -> must carry into +1 beat with 200/1000 left,
        // crossing a tight maxHeartbeats=1 (1000 beats) budget identically to serial!
        el.m.set_heartbeats(10_000);
        el.m.begin_heartbeats();
        el.m.opts.max_heartbeats = 1; // 1000 beats budget
        el.m.charge_compile_heartbeats(CompileHeartbeats::Delta { beats: 999, remainder: 700 }, (10_000, 0), true);
        assert_eq!(el.m.heartbeats(), 10_999);
        assert_eq!(el.m.hb_remainder(), 700);
        assert!(!el.m.over_heartbeats_for_test(), "999.7 <= 1000 must still pass");
        let (b_now, b_rem, b_init, b_max) = el.m.compile_heartbeat_budget();
        assert_eq!((b_now, b_rem, b_init, b_max), (10_999, 700, 10_000, 1_000));
        // Simulate worker on its own thread starting with exact remainder 700, doing 1 beat + 500/1000 -> 11_001.2 > 11_000!
        let delta = std::thread::spawn(move || {
            let mut worker_el = elab();
            worker_el.m.opts.max_heartbeats = 1;
            let wbase = worker_el.m.enter_compile_heartbeats(b_now, b_rem, b_init, b_max);
            assert_eq!(worker_el.m.hb_remainder(), 700);
            lean_rt::obj::add_heartbeats(1); // 11_000.7
            worker_el.m.set_hb_remainder_for_test(200); // simulate +500/1000 rolling 700+500 = +1 beat, rem 200
            lean_rt::obj::add_heartbeats(1); // 11_001.2
            assert!(worker_el.m.over_heartbeats_for_test(), "1001.2 > 1000 must time out on worker");
            worker_el.m.leave_compile_heartbeats(wbase)
        }).join().unwrap();
        assert_eq!(delta, CompileHeartbeats::Delta { beats: 1, remainder: 500 });
        // Charging (1, 500) back onto command thread (10_999, 700) must land at exact (11_001, 200) and time out!
        el.m.charge_compile_heartbeats(delta, (b_now, b_rem), true);
        assert_eq!(el.m.heartbeats(), 11_001);
        assert_eq!(el.m.hb_remainder(), 200);
        assert!(el.m.over_heartbeats_for_test(), "charged 1001.2 > 1000 must time out on parent");

        // Downward IO.setNumHeartbeats inside a custom pass must propagate back to the command thread as Reset.
        let reset_charge = std::thread::spawn(|| {
            let mut w2 = elab();
            let wbase2 = w2.m.enter_compile_heartbeats(50_000_000, 400, 50_000_000, 200_000);
            w2.m.io_set_heartbeats(42_000);
            lean_rt::obj::add_heartbeats(150);
            w2.m.leave_compile_heartbeats(wbase2)
        }).join().unwrap();
        assert_eq!(reset_charge, CompileHeartbeats::Reset { end: 42_150, remainder: 0 });
        // Command thread started at 50_000_000.400, then spent 30 beats in the next command before flushing:
        el.m.set_heartbeats(50_000_000);
        el.m.set_hb_remainder_for_test(400);
        let from_reset = (50_000_000, 400);
        el.m.begin_heartbeats();
        lean_rt::obj::add_heartbeats(30); // next command's own work before flush
        el.m.charge_compile_heartbeats(reset_charge, from_reset, false);
        assert_eq!(el.m.heartbeats(), 42_180, "downward reset + next command's 30 beats must land at 42_180");
        assert_eq!(el.m.heartbeats() - el.m.hb_core_init(), 30, "next command's own spent budget stays 30");

        // Prior-command fractional carry counterexample (same_command = false):
        // At later-command entry, baseline is 10000.100, earlier worker owes 0.400, later command spends 1000.800
        // before commit. Serial entry = 10000.500 (origin 10000), final = 11001.300, spent = 1001 -> TIMEOUT at max=1!
        el.m.set_heartbeats(10_000);
        el.m.set_hb_remainder_for_test(100);
        el.m.opts.max_heartbeats = 1; // 1000 beats
        el.m.begin_heartbeats();
        assert_eq!(el.m.hb_core_init(), 10_000);
        // Later command spends 1000.800 -> reaches 11000.900 (not yet over budget before commit).
        lean_rt::obj::add_heartbeats(1_000);
        el.m.set_hb_remainder_for_test(900);
        assert!(!el.m.over_heartbeats_for_test());
        // Earlier worker commits 0.400 (`same_command = false`):
        // counter rolls 11000.900 + 0.400 = 11001.300, while entry origin 10000.100 + 0.400 = 10000.500 stays 10000!
        el.m.charge_compile_heartbeats(CompileHeartbeats::Delta { beats: 0, remainder: 400 }, (10_000, 100), false);
        assert_eq!(el.m.heartbeats(), 11_001);
        assert_eq!(el.m.hb_remainder(), 300);
        assert_eq!(el.m.hb_core_init(), 10_000, "entry origin 10000.100 + .400 must NOT carry into 10001");
        assert!(el.m.over_heartbeats_for_test(), "spent 1001 > 1000 must time out identically to serial");

        // Dual case where entry DOES carry + nested synth_init + forked proof budget:
        // Command enters at 10000.700, earlier worker owes 0.500 (serial entry 10001.200, origin 10001),
        // later command spends 1000.100 -> 11001.300, spent 1000 <= 1000 -> PASS!
        el.m.set_heartbeats(10_000);
        el.m.set_hb_remainder_for_test(700);
        el.m.opts.max_heartbeats = 1;
        el.m.opts.synth_max_heartbeats = 1;
        el.m.begin_heartbeats();
        el.m.push_synth_budget_for_test();
        lean_rt::obj::add_heartbeats(1_000);
        el.m.set_hb_remainder_for_test(800); // 10000.700 + 1000.100 = 11000.800
        el.m.charge_compile_heartbeats(CompileHeartbeats::Delta { beats: 0, remainder: 500 }, (10_000, 700), false);
        assert_eq!(el.m.heartbeats(), 11_001);
        assert_eq!(el.m.hb_remainder(), 300);
        assert_eq!(el.m.hb_core_init(), 10_001, "nested synth core_init 10000.700 + .500 must carry into 10001");
        assert!(!el.m.over_heartbeats_for_test(), "spent 1000 <= 1000 must pass");
        assert_eq!(el.m.hb_synth_init_for_test(), Some(10_001), "synth_init 10000.700 + .500 must carry into 10001");
        el.m.pop_synth_budget_for_test();
        assert_eq!(el.m.hb_core_init(), 10_001, "enclosing saved core_init must also have rebased to 10001");
        assert!(!el.m.over_heartbeats_for_test(), "outer spent 1000 <= 1000 must pass");

        // Forked theorem proof budget rebase across a prior-command commit:
        el.m.set_heartbeats(20_000);
        el.m.set_hb_remainder_for_test(100);
        el.m.begin_heartbeats();
        lean_rt::obj::add_heartbeats(10); // command spends 10.000 before proof fork
        el.m.push_fork_heartbeats();      // proof enters at 20010.100
        lean_rt::obj::add_heartbeats(50); // proof spends 50.000
        // Prior worker commits 100.400 while proof is running:
        el.m.charge_compile_heartbeats(CompileHeartbeats::Delta { beats: 100, remainder: 400 }, (20_000, 100), false);
        el.m.pop_fork_heartbeats();       // command budget resumes excluding proof's 50 beats -> spent = 10
        assert_eq!(el.m.heartbeats() - el.m.hb_core_init(), 10, "command spent after forked proof must exclude both worker and proof");

        lean_rt::obj::set_heartbeats(original);
    }

    #[test]
    fn splice_records_after_preserves_source_order_when_stride_gap_fills() {
        use crate::record::{Record, Tag, MODULE_LAYER};
        let mut st = Store::empty();
        let mod_name = "TestGapOverflow".to_string();
        super::super::drop_records(&mod_name);
        let stride = 4usize;
        // Command 0 at slot 0, followed by 3 later command records at slots 4, 8, 12.
        let mk = |names: &mut Names, label: &str| (Record::Tag(Tag::Namespace, names.of(label)), MODULE_LAYER);
        let mut later = Vec::new();
        for k in 0..3 {
            let (ins, sh) = super::super::splice_records_after_with_stride(
                mod_name.clone(),
                (k + 1) * stride,
                &[mk(&mut st.names, &format!("later_{k}"))],
                stride,
            );
            assert!(sh.is_none());
            later.push(ins[0].id);
        }
        // Now splice 10 delayed worker records into slot 0 (which only had a 3-entry gap before id 4!).
        let delayed: Vec<_> = (0..10).map(|i| mk(&mut st.names, &format!("delayed_{i}"))).collect();
        let (inserted, shifted) = super::super::splice_records_after_with_stride(
            mod_name.clone(),
            0,
            &delayed,
            stride,
        );
        assert_eq!(inserted.len(), 10);
        assert!(shifted.is_some(), "overflowing gap before later records must shift suffix instead of appending");
        let all = super::super::records_of(&mod_name, 0);
        let labels: Vec<String> = all.iter().map(|l| match l.record {
            Record::Tag(Tag::Namespace, n) => st.names.display(n),
            _ => unreachable!(),
        }).collect();
        let mut expected: Vec<String> = (0..10).map(|i| format!("delayed_{i}")).collect();
        expected.extend((0..3).map(|k| format!("later_{k}")));
        assert_eq!(labels, expected, "delayed records must stay strictly before later records in source order");
        for w in all.iter().collect::<Vec<_>>().windows(2) {
            assert!(w[0].id < w[1].id, "record IDs must remain strictly increasing: {} vs {}", w[0].id, w[1].id);
        }
        // `records_after` binary search must work cleanly across the shifted IDs.
        let after_last_delayed = super::super::records_after(&mod_name, inserted.last().unwrap().id as usize);
        let after_labels: Vec<String> = after_last_delayed.iter().map(|l| match l.record {
            Record::Tag(Tag::Namespace, n) => st.names.display(n),
            _ => unreachable!(),
        }).collect();
        assert_eq!(after_labels, vec!["later_0", "later_1", "later_2"]);
        super::super::drop_records(&mod_name);
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn post_import_closure_is_refused_with_and_without_expr_capture() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<NativeMeta>::load().expect("meta image");
            let mut el = elab();
            layer.rt.with_test_elab(&mut el, |rt| {
                let local_fid = rt.imported_function_count() as u32;
                let local = FxHashSet::from_iter([local_fid]);
                let mut known_impure = FxHashSet::default();
                let mut known_pure = FxHashSet::default();

                // Case 1: post-import closure without an Expr capture.
                let plain = Obj::closure_of(local_fid, 2, vec![Obj::scalar(7)]);
                let err_plain = BranchLeanGraph::capture(rt, &[plain.borrow()], &local)
                    .err()
                    .expect("plain post-import closure must be refused");
                assert!(err_plain.contains("closure"), "unexpected error: {err_plain}");
                assert!(BranchLeanGraph::capture_incremental(rt, &[plain.borrow()], &local, &mut known_impure, &mut known_pure).is_err());
                assert!(known_impure.is_empty() && known_pure.is_empty(), "failed incremental capture must not record known addresses");

                // Case 2: post-import closure capturing a runtime Expr handle.
                let prop = rt.elab().m.st().prop();
                let expr_handle = super::super::handles::expr(&mut rt.host, prop);
                let with_expr = Obj::closure_of(local_fid, 2, vec![expr_handle]);
                let err_expr = BranchLeanGraph::capture(rt, &[with_expr.borrow()], &local)
                    .err()
                    .expect("Expr-capturing post-import closure must be refused");
                assert!(err_expr.contains("closure"), "unexpected error: {err_expr}");
                assert!(BranchLeanGraph::capture_incremental(rt, &[with_expr.borrow()], &local, &mut known_impure, &mut known_pure).is_err());
                assert!(known_impure.is_empty() && known_pure.is_empty(), "failed incremental capture must not record known addresses");
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn commit_failure_rolls_back_without_partial_state_or_heartbeat_mutation() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<NativeMeta>::load().expect("meta image");
            let mut el = elab();
            set_worker(None);
            layer.rt.with_test_elab(&mut el, |rt| {
                let s0_old = env::State::from(Obj::ctor(0, [Obj::scalar(1)], 0));
                let s1_old = env::State::from(Obj::ctor(0, [Obj::scalar(2)], 0));
                let s0_new = Obj::ctor(0, [Obj::scalar(10)], 0);
                let s1_new = Obj::ctor(0, [Obj::scalar(20)], 0);
                let rec_entries = Obj::array(std::iter::empty());
                let bad_entries = Obj::scalar(42);
                let (ext0, ext1) = (0usize, 1usize);
                rt.host.exts.base.insert(ext0, s0_old.clone());
                rt.host.exts.base.insert(ext1, s1_old.clone());
                let carried_before = env::carried_snapshot(rt);
                let hb_before = rt.elab().m.heartbeats();

                let mut from = env::ExtensionStates::default();
                from.insert(ext0, s0_old.clone());
                from.insert(ext1, s1_old.clone());

                let mk_pending = |reads: FxHashSet<usize>| {
                    let (_tx, reply) = std::sync::mpsc::channel();
                    Pending {
                        reply,
                        from: from.clone(),
                        from_rev: 0,
                        from_scope_len: 0,
                        reads,
                        record_slot: 0,
                        message_slot: None,
                        has_inlines: false,
                        has_impls: false,
                        hb_from: (0, 0),
                        command: 0,
                        cmd_line: 1,
                        cmd_kind: None,
                        in_handler: false,
                        row: 0,
                    }
                };
                let assert_untouched = |rt: &mut Rt<MetaHost<NativeMeta>>, label: &str| {
                    assert_eq!(rt.host.exts.base.get(&ext0), Some(&s0_old), "{label}: ext0 mutated");
                    assert_eq!(rt.host.exts.base.get(&ext1), Some(&s1_old), "{label}: ext1 mutated");
                    assert_eq!(env::carried_snapshot(rt), carried_before, "{label}: carried mutated");
                    assert_eq!(rt.elab().m.heartbeats(), hb_before, "{label}: heartbeats mutated");
                    QUEUE.with(|q| {
                        let q = q.borrow();
                        assert_eq!(q.commit_epoch, 0, "{label}: commit_epoch mutated");
                        assert!(q.replayed.is_empty(), "{label}: replayed mutated");
                        assert!(q.changed.is_empty(), "{label}: changed mutated");
                        assert!(q.committed_states.is_empty(), "{label}: committed_states mutated");
                        assert!(q.worker_ext_states.is_empty(), "{label}: worker_ext_states mutated");
                    });
                };

                // Case 1: Failing 2nd record (bad JSON / non-array entries) AFTER a valid 1st record.
                let valid_ns = r#"{"namespace":["TestNs"]}"#.to_string();
                let graph1 = BranchLeanGraph::capture(
                    rt,
                    &[s0_new.borrow(), s1_new.borrow(), rec_entries.borrow(), bad_entries.borrow()],
                    &FxHashSet::default(),
                ).expect("capture valid graph 1");
                let done1 = Done {
                    graph: graph1,
                    changed: vec![ext0, ext1],
                    records: vec![valid_ns.clone(), valid_ns.clone()],
                    console: Vec::new(),
                    messages: Vec::new(),
                    extra_errors: Vec::new(),
                    heartbeats: crate::meta::CompileHeartbeats::Delta { beats: 12_345, remainder: 0 },
                    observed: None,
                    post_digests: Vec::new(),
                    seconds: 0.0,
                };
                assert!(commit(rt, done1, &mk_pending(FxHashSet::default())).is_err(), "bad 2nd record entries must fail commit");
                assert_untouched(rt, "failing 2nd record entries");

                // Case 2: Malformed JSON string on 2nd record after valid 1st record (must return Err, never panic).
                let graph1b = BranchLeanGraph::capture(
                    rt,
                    &[s0_new.borrow(), s1_new.borrow(), rec_entries.borrow(), rec_entries.borrow()],
                    &FxHashSet::default(),
                ).expect("capture valid graph 1b");
                let done1b = Done {
                    graph: graph1b,
                    changed: vec![ext0, ext1],
                    records: vec![valid_ns, "{not valid json".into()],
                    console: Vec::new(),
                    messages: Vec::new(),
                    extra_errors: Vec::new(),
                    heartbeats: crate::meta::CompileHeartbeats::Delta { beats: 12_345, remainder: 0 },
                    observed: None,
                    post_digests: Vec::new(),
                    seconds: 0.0,
                };
                assert!(commit(rt, done1b, &mk_pending(FxHashSet::default())).is_err(), "malformed JSON must fail commit cleanly");
                assert_untouched(rt, "malformed 2nd record JSON");

                // Case 3: Injected wrong post_digest MUST roll back tentative publish, carried, queue, and heartbeats.
                let graph2 = BranchLeanGraph::capture(
                    rt,
                    &[s0_new.borrow(), s1_new.borrow()],
                    &FxHashSet::default(),
                ).expect("capture valid graph 2");
                let done2 = Done {
                    graph: graph2,
                    changed: vec![ext0, ext1],
                    records: Vec::new(),
                    console: Vec::new(),
                    messages: Vec::new(),
                    extra_errors: Vec::new(),
                    heartbeats: crate::meta::CompileHeartbeats::Delta { beats: 54_321, remainder: 0 },
                    observed: None,
                    post_digests: vec![(ext0, [0xAA; 32])],
                    seconds: 0.0,
                };
                let err2 = commit(rt, done2, &mk_pending(FxHashSet::default())).err().expect("wrong digest must fail commit");
                assert!(err2.0.contains("digest mismatch") || err2.0.contains("extension"), "unexpected error: {}", err2.0);
                assert_untouched(rt, "wrong post_digest rollback");

                // Case 4: Stale read of the second changed extension must leave ext0 untouched.
                let graph3 = BranchLeanGraph::capture(
                    rt,
                    &[s0_new.borrow(), s1_new.borrow()],
                    &FxHashSet::default(),
                ).expect("capture valid graph 3");
                let done3 = Done {
                    graph: graph3,
                    changed: vec![ext0, ext1],
                    records: Vec::new(),
                    console: Vec::new(),
                    messages: Vec::new(),
                    extra_errors: Vec::new(),
                    heartbeats: crate::meta::CompileHeartbeats::Delta { beats: 9_999, remainder: 0 },
                    observed: None,
                    post_digests: Vec::new(),
                    seconds: 0.0,
                };
                let err3 = commit(rt, done3, &mk_pending(FxHashSet::from_iter([ext1]))).err().expect("stale read must fail commit");
                assert!(err3.0.contains("read extension 1"), "unexpected error: {}", err3.0);
                assert_untouched(rt, "stale read rollback");
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    fn splice_records_after_preserves_pending_slots_and_live_checkpoints_across_restore() {
        use crate::record::{Record, Tag, MODULE_LAYER};
        let mut st = Store::empty();
        let mod_name = "TestPendingAndCheckpoint".to_string();
        super::super::drop_records(&mod_name);
        set_worker(None);
        let stride = 4usize;
        let mk = |names: &mut Names, label: &str| (Record::Tag(Tag::Namespace, names.of(label)), MODULE_LAYER);

        // Reserve two consecutive worker slots (4 and 8) with NO materialized suffix after 8.
        let slot1 = 4usize;
        let mut slot2 = 8usize;
        // Take a live checkpoint BEFORE either worker job commits, and add a speculative regular record at 12.
        let cp_before_spec = super::super::environment_checkpoint::<NativeMeta>();
        let (spec_ins, _) = super::super::splice_records_after_with_stride(
            mod_name.clone(), 12, &[mk(&mut st.names, "spec_regular")], stride,
        );
        assert_eq!(spec_ins.len(), 1);
        let cp_after_spec = super::super::environment_checkpoint::<NativeMeta>();

        // Job 1 (reserved at slot 4, ceiling 8) emits 10 records -> overflows ceiling 8!
        let batch1: Vec<_> = (0..10).map(|j| mk(&mut st.names, &format!("job1_{j}"))).collect();
        let (ins1, sh1) = super::super::splice_records_after_with_stride(mod_name.clone(), slot1, &batch1, stride);
        let (old_ceil, shift) = sh1.expect("overflowing slot1 must emit shift even before job2 materializes");
        assert_eq!(old_ceil, 8);
        assert!(shift >= 8);
        if slot2 >= old_ceil { slot2 += shift; }
        set_queue_active(true);
        QUEUE.with(|q| {
            let mut q = q.borrow_mut();
            for e in &ins1 { q.worker_record_ids.insert(e.id); }
        });

        // Now Job 2 (at its shifted slot2) emits 3 records -> MUST land strictly after all 10 of Job 1's records!
        let batch2: Vec<_> = (0..3).map(|j| mk(&mut st.names, &format!("job2_{j}"))).collect();
        let (ins2, sh2) = super::super::splice_records_after_with_stride(mod_name.clone(), slot2, &batch2, stride);
        assert!(sh2.is_none());
        QUEUE.with(|q| {
            let mut q = q.borrow_mut();
            for e in &ins2 { q.worker_record_ids.insert(e.id); }
        });

        let labels_of = |st: &Store| -> Vec<(u64, String)> {
            super::super::records_after(&mod_name, 0).into_iter().map(|l| {
                let Record::Tag(Tag::Namespace, n) = l.record else { unreachable!() };
                (l.id, st.names.display(n).to_string())
            }).collect()
        };
        let all = labels_of(&st);
        let mut expected_all: Vec<String> = (0..10).map(|j| format!("job1_{j}")).collect();
        expected_all.extend((0..3).map(|j| format!("job2_{j}")));
        expected_all.push("spec_regular".into());
        assert_eq!(all.iter().map(|(_, s)| s.clone()).collect::<Vec<_>>(), expected_all);
        for w in all.windows(2) {
            assert!(w[0].0 < w[1].0, "IDs must remain strictly sorted: {:?} vs {:?}", w[0], w[1]);
        }

        // Restore the checkpoint taken BEFORE `spec_regular`:
        // - `spec_regular` (shifted from 12+1 to 12+1+shift) MUST be rolled back,
        // - Job 1 & Job 2's committed worker records MUST survive in exact order,
        // - `log.key` MUST be refreshed to the restored count & revision!
        super::super::restore_environment::<NativeMeta>(&cp_before_spec, true);
        let after_restore = labels_of(&st);
        let mut expected_restored: Vec<String> = (0..10).map(|j| format!("job1_{j}")).collect();
        expected_restored.extend((0..3).map(|j| format!("job2_{j}")));
        assert_eq!(after_restore.iter().map(|(_, s)| s.clone()).collect::<Vec<_>>(), expected_restored);
        let (key_count, key_rev) = super::super::record_log_key(&mod_name);
        assert_eq!(key_count, 13, "log.key.count must refresh when restore reinserts worker records");
        assert!(key_rev >= after_restore.last().unwrap().0 as usize, "log.key.revision must cover restored worker IDs");

        // Also test restoring `cp_after_spec` (which held `spec_regular` at its pre-renumber ID):
        // shifting `cp_after_spec` brings `spec_regular` back cleanly AFTER Job 1 & Job 2!
        super::super::restore_environment::<NativeMeta>(&cp_after_spec, true);
        let after_cp2 = labels_of(&st);
        assert_eq!(after_cp2.iter().map(|(_, s)| s.clone()).collect::<Vec<_>>(), expected_all);
        let (key_count2, _) = super::super::record_log_key(&mod_name);
        assert_eq!(key_count2, 14);
        super::super::drop_records(&mod_name);
    }

    #[test]
    fn splice_records_after_shifts_pending_reservation_with_no_materialized_suffix() {
        use crate::record::{Record, Tag, MODULE_LAYER};
        let mut st = Store::empty();
        let mod_name = "TestNoSuffixShift".to_string();
        super::super::drop_records(&mod_name);
        let stride = 4usize;
        let mk = |names: &mut Names, label: &str| (Record::Tag(Tag::Namespace, names.of(label)), MODULE_LAYER);

        // Two reserved slots (4 and 8), ZERO materialized entries in the log at all.
        let batch1: Vec<_> = (0..10).map(|j| mk(&mut st.names, &format!("j1_{j}"))).collect();
        let (_, sh1) = super::super::splice_records_after_with_stride(mod_name.clone(), 4, &batch1, stride);
        let (old_ceil, shift) = sh1.expect("must shift pending reservation at ceiling 8 even with empty suffix");
        assert_eq!(old_ceil, 8);
        let slot2 = 8 + shift;
        let batch2: Vec<_> = (0..2).map(|j| mk(&mut st.names, &format!("j2_{j}"))).collect();
        let _ = super::super::splice_records_after_with_stride(mod_name.clone(), slot2, &batch2, stride);

        let labels: Vec<String> = super::super::records_after(&mod_name, 0).into_iter().map(|l| {
            let Record::Tag(Tag::Namespace, n) = l.record else { unreachable!() };
            st.names.display(n).to_string()
        }).collect();
        let mut expected: Vec<String> = (0..10).map(|j| format!("j1_{j}")).collect();
        expected.extend(["j2_0".into(), "j2_1".into()]);
        assert_eq!(labels, expected);
        super::super::drop_records(&mod_name);
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn commit_failure_on_second_job_still_drains_first_job_errors_and_records_fatal_position() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<NativeMeta>::load().expect("meta image");
            let mut el = elab();
            set_worker(None);
            layer.rt.with_test_elab(&mut el, |rt| {
                let empty_graph = BranchLeanGraph::capture(rt, &[], &FxHashSet::default()).expect("empty graph");
                let (tx1, rx1) = std::sync::mpsc::channel();
                let (tx2, rx2) = std::sync::mpsc::channel();
                tx1.send(Ok(Done {
                    graph: empty_graph,
                    changed: Vec::new(),
                    records: Vec::new(),
                    console: Vec::new(),
                    messages: vec![WireMessage {
                        severity: Severity::Error,
                        line: 12,
                        column: 0,
                        end: None,
                        name: None,
                        silent: false,
                        flags: Default::default(),
                        text: "earlier compile error on job 1".into(),
                    }],
                    extra_errors: Vec::new(),
                    heartbeats: crate::meta::CompileHeartbeats::Delta { beats: 0, remainder: 0 },
                    observed: None,
                    post_digests: Vec::new(),
                    seconds: 0.0,
                })).unwrap();
                tx2.send(Err("worker fatal failure on job 2".into())).unwrap();
                set_queue_active(true);
                QUEUE.with(|q| {
                    let mut q = q.borrow_mut();
                    q.rows.push(Row::default());
                    q.rows.push(Row::default());
                    q.pending.push_back(Pending {
                        reply: rx1,
                        from: env::ExtensionStates::default(),
                        from_rev: 0,
                        from_scope_len: 0,
                        reads: FxHashSet::default(),
                        record_slot: 0,
                        message_slot: None,
                        has_inlines: false,
                        has_impls: false,
                        hb_from: (0, 0),
                        command: 3,
                        cmd_line: 12,
                        cmd_kind: Some("Lean.Parser.Command.declaration".into()),
                        in_handler: false,
                        row: 0,
                    });
                    q.pending.push_back(Pending {
                        reply: rx2,
                        from: env::ExtensionStates::default(),
                        from_rev: 0,
                        from_scope_len: 0,
                        reads: FxHashSet::default(),
                        record_slot: 0,
                        message_slot: None,
                        has_inlines: false,
                        has_impls: false,
                        hb_from: (0, 0),
                        command: 5,
                        cmd_line: 24,
                        cmd_kind: Some("Lean.Parser.Command.declaration".into()),
                        in_handler: false,
                        row: 1,
                    });
                });
                let err = commit_states(rt, true).err().expect("job 2 must fail commit_states");
                assert!(err.0.contains("worker fatal failure on job 2"));
            });
            // Even though commit_states failed on job 2, take_with_mode must drain job 1 into logged_errors!
            take_with_mode(&mut el, false).expect("take_with_mode");
            let logged = take_logged_errors();
            assert_eq!(logged.len(), 1, "job 1 error must be drained despite job 2 failing");
            assert_eq!(logged[0].command, 3);
            assert_eq!(logged[0].line, 12);
            assert_eq!(logged[0].errors, vec!["earlier compile error on job 1".to_string()]);
            let fatal = take_fatal_error().expect("job 2 fatal error must be recorded");
            assert_eq!(fatal.command, 5);
            assert_eq!(fatal.line, 24);
            assert_eq!(fatal.kind.as_deref(), Some("Lean.Parser.Command.declaration"));
            assert!(fatal.reason.contains("worker fatal failure on job 2"));
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn overflow_shift_rewinds_live_runtime_version_and_issues_fresh_record_key() {
        use crate::record::{Record, Tag, MODULE_LAYER};
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut el = elab();
            let mod_name = el.m.st_ref().names.display(el.module).to_string();
            let stride = 4usize;
            super::super::drop_records(&mod_name);
            let _ = Meta::enter(&mut el).expect("meta image");
            let cp_clean = super::super::environment_checkpoint::<NativeMeta>();

            // Compare worker path against a serial oracle for BOTH:
            //   - ordinary late insertion (2 worker records fitting inside stride 4 gap: NO overflow), and
            //   - stride overflow (10 worker records overflowing stride 4 gap: shifts SpecNs by +8).
            for &(label, worker_count, expect_overflow) in &[("ordinary_late", 2usize, false), ("stride_overflow", 10usize, true)] {
                let worker_names: Vec<String> = (0..worker_count).map(|j| format!("WorkerNs_{label}_{j}")).collect();
                let spec_name = format!("SpecNs_{label}");

                // --- Serial oracle: worker records materialized BEFORE version creation & speculative record ---
                super::super::restore_environment::<NativeMeta>(&cp_clean, true);
                super::super::drop_records(&mod_name);
                set_worker(None);
                let ser_base = ((super::super::record_revision() / stride) + 2) * stride;
                let ser_batch: Vec<_> = worker_names.iter()
                    .map(|n| (Record::Tag(Tag::Protected, el.m.st().names.of(n)), MODULE_LAYER))
                    .collect();
                let _ = super::super::splice_records_after_with_stride(mod_name.clone(), ser_base, &ser_batch, stride);
                let (v_ser_obj, v_ser, ext_idx, _) = {
                    let mut meta = Meta::enter(&mut el).expect("meta image");
                    env::test_make_record_taking_version(&mut meta.rt).expect("serial live version")
                };
                let cp_ser = super::super::environment_checkpoint::<NativeMeta>();
                let spec_rec_ser = (Record::Tag(Tag::Protected, el.m.st().names.of(&spec_name)), MODULE_LAYER);
                let spec_slot_ser = ((super::super::record_revision() / stride) + 2) * stride;
                let _ = super::super::splice_records_after_with_stride(mod_name.clone(), spec_slot_ser, &[spec_rec_ser], stride);
                let (ser_before_state, _, _) = {
                    let mut meta = Meta::enter(&mut el).expect("meta image");
                    env::test_sync_version_and_state(&mut meta.rt, v_ser, ext_idx).expect("serial sync before")
                };
                let ser_before = env::test_simple_ext_name_entries(&ser_before_state);
                assert_eq!(ser_before.iter().filter(|n| **n == spec_name).count(), 1, "{label}: serial before missing SpecNs");
                for wn in &worker_names {
                    assert_eq!(ser_before.iter().filter(|n| **n == *wn).count(), 1, "{label}: serial before missing {wn}");
                }
                super::super::restore_environment::<NativeMeta>(&cp_ser, true);
                let (ser_after_state, _, _) = {
                    let mut meta = Meta::enter(&mut el).expect("meta image");
                    env::test_sync_version_and_state(&mut meta.rt, v_ser, ext_idx).expect("serial sync after")
                };
                let ser_after = env::test_simple_ext_name_entries(&ser_after_state);
                assert_eq!(ser_after.iter().filter(|n| **n == spec_name).count(), 0, "{label}: serial after must drop SpecNs");
                for wn in &worker_names {
                    assert_eq!(ser_after.iter().filter(|n| **n == *wn).count(), 1, "{label}: serial after missing {wn}");
                }
                drop(v_ser_obj);

                // --- Worker path: version created AFTER dispatch (empty gap), syncs SpecNs, then worker splices ---
                super::super::restore_environment::<NativeMeta>(&cp_clean, true);
                super::super::drop_records(&mod_name);
                set_worker(None);
                // Reserve worker slot `slot` (ceiling `slot + stride`): advance record revision past the reserved gap.
                let slot = ((super::super::record_revision() / stride) + 2) * stride;
                let ceiling = slot + stride;
                let dummy_pre = (Record::Tag(Tag::Namespace, el.m.st().names.of(&format!("Pre_{label}"))), MODULE_LAYER);
                let _ = super::super::splice_records_after_with_stride(mod_name.clone(), ceiling, &[dummy_pre], stride);
                // Live version created AFTER worker dispatch (at rev == ceiling + 1), BEFORE SpecNs!
                let (v_wrk_obj, v_wrk, ext_idx_w, _) = {
                    let mut meta = Meta::enter(&mut el).expect("meta image");
                    env::test_make_record_taking_version(&mut meta.rt).expect("worker live version")
                };
                assert_eq!(ext_idx_w, ext_idx);
                let cp_wrk = super::super::environment_checkpoint::<NativeMeta>();
                // Speculative record logged after ceiling + stride, and `v_wrk` consumes it BEFORE worker records arrive!
                let spec_rec_wrk = (Record::Tag(Tag::Protected, el.m.st().names.of(&spec_name)), MODULE_LAYER);
                let (spec_ins, _) = super::super::splice_records_after_with_stride(mod_name.clone(), ceiling + stride, &[spec_rec_wrk], stride);
                assert_eq!(spec_ins[0].id as usize, ceiling + stride + 1);
                let (wrk_pre_splice_state, _, _) = {
                    let mut meta = Meta::enter(&mut el).expect("meta image");
                    env::test_sync_version_and_state(&mut meta.rt, v_wrk, ext_idx).expect("worker pre-splice sync")
                };
                assert_eq!(
                    env::test_simple_ext_name_entries(&wrk_pre_splice_state).iter().filter(|n| **n == spec_name).count(),
                    1,
                    "{label}: v_wrk must see SpecNs before worker arrives"
                );

                // Now worker splices its `worker_count` records at `slot` (ceiling `slot + stride`)!
                let wrk_batch: Vec<_> = worker_names.iter()
                    .map(|n| (Record::Tag(Tag::Protected, el.m.st().names.of(n)), MODULE_LAYER))
                    .collect();
                let (prev_ins, prev_shifted, prev_all) =
                    super::super::preview_splice_records_after_with_stride(&mod_name, slot, &wrk_batch, &[], stride);
                assert_eq!(prev_shifted.is_some(), expect_overflow, "{label}: unexpected shift state {prev_shifted:?}");
                let mut mask = 0u64;
                for e in &prev_ins {
                    mask |= super::super::records::record_bucket_mask(&e.record);
                }
                let staged = {
                    let mut meta = Meta::enter(&mut el).expect("meta image");
                    env::prepare_spliced_records(&mut meta.rt, &prev_ins, prev_shifted, &prev_all, mask)
                        .expect("prepare_spliced_records")
                };
                let (ins, shifted) = super::super::splice_records_after_with_stride(mod_name.clone(), slot, &wrk_batch, stride);
                assert_eq!(shifted, prev_shifted);
                let logged_ids: Vec<u64> = ins.iter().map(|e| e.id).collect();
                set_queue_active(true);
                QUEUE.with(|q| q.borrow_mut().worker_record_ids.extend(&logged_ids));
                {
                    let mut meta = Meta::enter(&mut el).expect("meta image");
                    if let Some((old_ceil, shift)) = shifted {
                        env::shift_applied_after(&mut meta.rt, old_ceil, shift);
                    }
                    env::commit_spliced_records(&mut meta.rt, staged);
                }

                // Before rollback: re-sync `v_wrk` -> MUST match serial oracle (all worker namespaces + SpecNs, each once)!
                let (wrk_before_state, _, _) = {
                    let mut meta = Meta::enter(&mut el).expect("meta image");
                    env::test_sync_version_and_state(&mut meta.rt, v_wrk, ext_idx).expect("worker sync before rollback")
                };
                let wrk_before = env::test_simple_ext_name_entries(&wrk_before_state);
                assert_eq!(wrk_before, ser_before, "{label}: before rollback, worker version must match serial oracle");

                // After rollback via real `restore_environment` + re-sync -> BOTH live version AND module base state
                // MUST match serial oracle (worker namespaces ONLY, each once)!
                super::super::restore_environment::<NativeMeta>(&cp_wrk, true);
                let (wrk_after_state, _, _) = {
                    let mut meta = Meta::enter(&mut el).expect("meta image");
                    env::test_sync_version_and_state(&mut meta.rt, v_wrk, ext_idx).expect("worker sync after rollback")
                };
                let wrk_after = env::test_simple_ext_name_entries(&wrk_after_state);
                assert_eq!(wrk_after, ser_after, "{label}: after rollback + re-sync, worker version must match serial oracle");
                let wrk_base_after_state = {
                    let mut meta = Meta::enter(&mut el).expect("meta image");
                    env::test_module_ext_state(&mut meta.rt, ext_idx).expect("worker module base after rollback")
                };
                let wrk_base_after = env::test_simple_ext_name_entries(&wrk_base_after_state);
                assert_eq!(wrk_base_after, ser_after, "{label}: after rollback, module base state must match serial oracle");
                drop(v_wrk_obj);
            }

            // 2. Restoring two different same-length saved logs without an intervening append must yield distinct RecordKeys!
            super::super::drop_records(&mod_name);
            let rec_a = (Record::Tag(Tag::Namespace, el.m.st().names.of("SameLenA")), MODULE_LAYER);
            let _ = super::super::splice_records_after_with_stride(mod_name.clone(), 0, &[rec_a], stride);
            let cp_a = super::super::environment_checkpoint::<NativeMeta>();

            super::super::drop_records(&mod_name);
            let rec_b = (Record::Tag(Tag::Namespace, el.m.st().names.of("SameLenB")), MODULE_LAYER);
            let _ = super::super::splice_records_after_with_stride(mod_name.clone(), 0, &[rec_b], stride);
            let cp_b = super::super::environment_checkpoint::<NativeMeta>();

            super::super::restore_environment::<NativeMeta>(&cp_a, true);
            let key_a = super::super::record_log_key(&mod_name);
            super::super::restore_environment::<NativeMeta>(&cp_b, true);
            let key_b = super::super::record_log_key(&mod_name);
            assert_eq!(key_a.0, 1);
            assert_eq!(key_b.0, 1);
            assert_ne!(key_a, key_b, "restoring two different same-length logs must issue distinct RecordKeys");
            super::super::drop_records(&mod_name);
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn splice_reconciliation_failure_after_first_version_leaves_no_partial_state_and_surfaces_error() {
        use crate::record::{Record, Tag, MODULE_LAYER};
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut el = elab();
            let mod_name = el.m.st_ref().names.display(el.module).to_string();
            super::super::drop_records(&mod_name);
            set_worker(None);
            let _ = Meta::enter(&mut el).expect("meta image");

            // Reserve worker slot `slot`, advance revision past it, and create TWO live versions `v1` and `v2`
            // holding `Lean.protectedExt`. Both consume a later speculative `Tag::Protected` record `SpecFail`.
            let slot = super::super::alloc_compile_record_slot();
            let dummy_pre = (Record::Tag(Tag::Namespace, el.m.st().names.of("PreFail")), MODULE_LAYER);
            let _ = super::super::splice_records_after(mod_name.clone(), super::super::alloc_compile_record_slot(), &[dummy_pre]);

            let (v1_obj, v1, ext_idx, _) = {
                let mut meta = Meta::enter(&mut el).expect("meta image");
                env::test_make_record_taking_version(&mut meta.rt).expect("v1")
            };
            let (v2_obj, v2, ext_idx2, _) = {
                let mut meta = Meta::enter(&mut el).expect("meta image");
                env::test_make_record_taking_version(&mut meta.rt).expect("v2")
            };
            assert_eq!(ext_idx, ext_idx2);

            let spec_rec = (Record::Tag(Tag::Protected, el.m.st().names.of("SpecFail")), MODULE_LAYER);
            let _ = super::super::splice_records_after(mod_name.clone(), super::super::alloc_compile_record_slot(), &[spec_rec]);
            {
                let mut meta = Meta::enter(&mut el).expect("meta image");
                env::test_sync_version_and_state(&mut meta.rt, v1, ext_idx).expect("sync v1");
                env::test_sync_version_and_state(&mut meta.rt, v2, ext_idx).expect("sync v2");
            }

            // Build a real `Done` carrying a changed extension state + a `Tag::Protected` worker record with real
            // retained Lean `RecordEntry`s, and inject a failure on version #2 (after version #1 succeeds!).
            let worker_rec = Record::Tag(Tag::Protected, el.m.st().names.of("WorkerFail"));
            let worker_rec_json = worker_rec.to_json(&el.m.st_ref().names);
            let (done_graph, changed_ext, live_from, hb_before) = {
                let mut meta = Meta::enter(&mut el).expect("meta image");
                let rt = &mut meta.rt;
                // Touch a second extension (`Lean.namespacesExt`) so `exts.base` has a live non-protected ext to include in `done.changed`.
                let (tmp_obj, _) = env::test_derive_version_other_ext(rt, v1_obj.borrow()).expect("touch namespacesExt");
                drop(tmp_obj);
                let changed_ext = rt.host.exts.base.keys().copied().find(|&i| i != ext_idx).expect("another ext");
                let changed_state = rt.host.exts.base[&changed_ext].ref_handle().to_owned();
                let entries_obj = env::test_encode_record_entries(rt, &worker_rec).expect("encode record");
                let graph = BranchLeanGraph::capture(rt, &[changed_state.borrow(), entries_obj.borrow()], &FxHashSet::default())
                    .expect("capture graph");
                let live_from = env::live_states(rt);
                let hb_before = rt.elab().m.heartbeats();
                (graph, changed_ext, live_from, hb_before)
            };

            let (tx, rx) = std::sync::mpsc::channel();
            tx.send(Ok(Done {
                graph: done_graph,
                changed: vec![changed_ext],
                records: vec![worker_rec_json.to_string()],
                console: Vec::new(),
                messages: Vec::new(),
                extra_errors: Vec::new(),
                heartbeats: crate::meta::CompileHeartbeats::Delta { beats: 777, remainder: 0 },
                observed: None,
                    post_digests: Vec::new(),
                seconds: 0.001,
            })).unwrap();

            // Snapshot EVERY observable structure before calling the normal `commit_states` intake path.
            let (v1_before, v2_before, base_before, applied_len_before) = {
                let meta = Meta::enter(&mut el).expect("meta image");
                (
                    env::test_version_snapshot(&meta.rt.host.exts, v1, ext_idx),
                    env::test_version_snapshot(&meta.rt.host.exts, v2, ext_idx),
                    meta.rt.host.exts.base.get(&ext_idx).cloned(),
                    meta.rt.host.exts.applied.len(),
                )
            };
            let recs_before = super::super::records_after(&mod_name, 0).len();
            let rev_before = super::super::record_revision();
            let shifts_before = super::super::record_shift_len();
            let mod_recs_before = el.module_records.len();

            set_queue_active(true);
            QUEUE.with(|q| {
                let mut q = q.borrow_mut();
                q.command = 2;
                q.rows.push(Row::default());
                q.pending.push_back(Pending {
                    reply: rx,
                    from: live_from,
                    from_rev: slot,
                    from_scope_len: 0,
                    record_slot: 0,
                    message_slot: None,
                    command: 1,
                    cmd_line: 1,
                    cmd_kind: Some("def".into()),
                    in_handler: false,
                    hb_from: (hb_before, 0),
                    has_inlines: false,
                    has_impls: false,
                    row: 0,
                    reads: FxHashSet::default(),
                });
            });

            // Arm failpoint on version #2 so version #1 succeeds in staging and version #2 traps!
            env::set_test_fail_spliced_version(Some(2));
            let res = {
                let mut meta = Meta::enter(&mut el).expect("meta image");
                commit_states(&mut meta.rt, true)
            };
            env::set_test_fail_spliced_version(None);

            // 1. Error must surface cleanly (never silently dropped) and record `fatal_error`.
            let err = res.expect_err("failure on second version must surface from commit_states");
            assert!(err.0.contains("injected splice reconciliation trap"), "unexpected error: {}", err.0);
            QUEUE.with(|q| {
                let q = q.borrow();
                assert!(q.fatal_error.is_some(), "fatal_error must be recorded");
                assert_eq!(q.commit_epoch, 0, "commit_epoch must not advance");
                assert!(q.replayed.is_empty(), "replayed memo must not mutate");
                assert!(q.worker_record_ids.is_empty(), "worker_record_ids must not mutate");
                assert!(q.committed_states.is_empty(), "committed_states must not mutate");
            });

            // 2. Neither v1 (first version!) nor v2 nor caches/RECORDS/heartbeats may have partial state.
            let (v1_after, v2_after, base_after, applied_len_after) = {
                let meta = Meta::enter(&mut el).expect("meta image");
                (
                    env::test_version_snapshot(&meta.rt.host.exts, v1, ext_idx),
                    env::test_version_snapshot(&meta.rt.host.exts, v2, ext_idx),
                    meta.rt.host.exts.base.get(&ext_idx).cloned(),
                    meta.rt.host.exts.applied.len(),
                )
            };
            assert_eq!(v1_after, v1_before, "first version must NOT be rewound or replaced on second-version failure");
            assert_eq!(v2_after, v2_before, "second version must remain unmodified");
            assert_eq!(base_after, base_before, "module base cache must NOT be invalidated");
            assert_eq!(applied_len_after, applied_len_before, "applied cache must NOT be invalidated");
            assert_eq!(super::super::records_after(&mod_name, 0).len(), recs_before, "RECORDS must NOT mutate");
            assert_eq!(super::super::record_revision(), rev_before, "RECORD_REVISION must NOT mutate");
            assert_eq!(super::super::record_shift_len(), shifts_before, "RECORD_SHIFTS must NOT mutate");
            assert_eq!(el.module_records.len(), mod_recs_before, "module_records must NOT mutate");
            assert_eq!(el.m.heartbeats(), hb_before, "heartbeats must NOT be charged on failed commit");

            drop(v1_obj);
            drop(v2_obj);
            set_worker(None);
            super::super::drop_records(&mod_name);
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn derived_version_after_later_same_bucket_record_matches_serial_oracle() {
        use crate::record::{Record, Tag, MODULE_LAYER};
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut el = elab();
            let mod_name = el.m.st_ref().names.display(el.module).to_string();
            let stride = 4usize;
            super::super::drop_records(&mod_name);
            let _ = Meta::enter(&mut el).expect("meta image");
            let cp_clean = super::super::environment_checkpoint::<NativeMeta>();

            for &(label, worker_count, expect_overflow) in &[("derived_ordinary", 2usize, false), ("derived_overflow", 10usize, true)] {
                let local_name = format!("LocalOnly_{label}");
                let worker_names: Vec<String> = (0..worker_count).map(|j| format!("Worker_{label}_{j}")).collect();
                let spec1_name = format!("Spec1_{label}");
                let spec2_name = format!("Spec2_{label}");

                // --- Serial oracle ---
                // 1. Parent version created with distinct version-local entry `LocalOnly` (not in `base` or `RECORDS`).
                // 2. Worker records materialize BEFORE `Spec1`, then `Spec1` is logged and synced into parent.
                // 3. Child version is derived AFTER `Spec1` via real `set_version` on a different extension, inheriting
                //    parent's distinct state `[Spec1, Worker_last, ..., Worker_0, LocalOnly]` with NO child undo for `Spec1`.
                // 4. Checkpoint `cp_ser` is taken; `Spec2` is logged and synced into child; then rolled back.
                super::super::restore_environment::<NativeMeta>(&cp_clean, true);
                super::super::drop_records(&mod_name);
                set_worker(None);
                let (v_par_ser_obj, v_par_ser, ext_idx) = {
                    let mut meta = Meta::enter(&mut el).expect("meta image");
                    env::test_make_local_protected_version(&mut meta.rt, &local_name).expect("serial local parent")
                };
                let ser_slot = ((super::super::record_revision() / stride) + 2) * stride;
                let ser_wrk: Vec<_> = worker_names.iter()
                    .map(|n| (Record::Tag(Tag::Protected, el.m.st().names.of(n)), MODULE_LAYER))
                    .collect();
                let _ = super::super::splice_records_after_with_stride(mod_name.clone(), ser_slot, &ser_wrk, stride);
                let ser_s1_slot = ((super::super::record_revision() / stride) + 2) * stride;
                let _ = super::super::splice_records_after_with_stride(
                    mod_name.clone(),
                    ser_s1_slot,
                    &[(Record::Tag(Tag::Protected, el.m.st().names.of(&spec1_name)), MODULE_LAYER)],
                    stride,
                );
                let (v_child_ser_obj, v_child_ser) = {
                    let mut meta = Meta::enter(&mut el).expect("meta image");
                    env::test_sync_version_and_state(&mut meta.rt, v_par_ser, ext_idx).expect("serial sync parent");
                    env::test_derive_version_other_ext(&mut meta.rt, v_par_ser_obj.borrow()).expect("serial derive child")
                };
                let cp_ser = super::super::environment_checkpoint::<NativeMeta>();
                let ser_s2_slot = ((super::super::record_revision() / stride) + 2) * stride;
                let _ = super::super::splice_records_after_with_stride(
                    mod_name.clone(),
                    ser_s2_slot,
                    &[(Record::Tag(Tag::Protected, el.m.st().names.of(&spec2_name)), MODULE_LAYER)],
                    stride,
                );
                let (ser_before_state, _, _) = {
                    let mut meta = Meta::enter(&mut el).expect("meta image");
                    env::test_sync_version_and_state(&mut meta.rt, v_child_ser, ext_idx).expect("serial child before")
                };
                let ser_before = env::test_simple_ext_name_entries(&ser_before_state);
                assert_eq!(ser_before.first().map(String::as_str), Some(spec2_name.as_str()));
                assert_eq!(ser_before.get(1).map(String::as_str), Some(spec1_name.as_str()));
                assert_eq!(ser_before.last().map(String::as_str), Some(local_name.as_str()));

                super::super::restore_environment::<NativeMeta>(&cp_ser, true);
                let (ser_after_state, _, _) = {
                    let mut meta = Meta::enter(&mut el).expect("meta image");
                    env::test_sync_version_and_state(&mut meta.rt, v_child_ser, ext_idx).expect("serial child after")
                };
                let ser_after = env::test_simple_ext_name_entries(&ser_after_state);
                assert_eq!(ser_after.first().map(String::as_str), Some(spec1_name.as_str()));
                assert_eq!(ser_after.last().map(String::as_str), Some(local_name.as_str()));
                drop(v_child_ser_obj);
                drop(v_par_ser_obj);

                // --- Worker path ---
                // 1. Parent version created with distinct version-local entry `LocalOnly` BEFORE worker slot.
                // 2. Worker slot `slot` is reserved (empty gap); `Spec1` is logged AFTER `ceiling` and synced into parent.
                // 3. Child version is derived AFTER `Spec1` via real `set_version` (distinct from `old_base`, NO child undo
                //    for `Spec1`, watermark >= `Spec1`!).
                // 4. Checkpoint `cp_wrk` is taken; `Spec2` is logged and synced into child.
                // 5. Worker splices `worker_names` at `slot` (BEFORE `Spec1` and `Spec2`!).
                super::super::restore_environment::<NativeMeta>(&cp_clean, true);
                super::super::drop_records(&mod_name);
                set_worker(None);
                let (v_par_wrk_obj, v_par_wrk, ext_idx_w) = {
                    let mut meta = Meta::enter(&mut el).expect("meta image");
                    env::test_make_local_protected_version(&mut meta.rt, &local_name).expect("worker local parent")
                };
                assert_eq!(ext_idx_w, ext_idx);
                let slot = ((super::super::record_revision() / stride) + 2) * stride;
                let ceiling = slot + stride;
                let _ = super::super::splice_records_after_with_stride(
                    mod_name.clone(),
                    ceiling,
                    &[(Record::Tag(Tag::Protected, el.m.st().names.of(&spec1_name)), MODULE_LAYER)],
                    stride,
                );
                let (v_child_wrk_obj, v_child_wrk) = {
                    let mut meta = Meta::enter(&mut el).expect("meta image");
                    env::test_sync_version_and_state(&mut meta.rt, v_par_wrk, ext_idx).expect("worker sync parent Spec1");
                    env::test_derive_version_other_ext(&mut meta.rt, v_par_wrk_obj.borrow()).expect("worker derive child")
                };
                let cp_wrk = super::super::environment_checkpoint::<NativeMeta>();
                let _ = super::super::splice_records_after_with_stride(
                    mod_name.clone(),
                    ceiling + stride,
                    &[(Record::Tag(Tag::Protected, el.m.st().names.of(&spec2_name)), MODULE_LAYER)],
                    stride,
                );
                {
                    let mut meta = Meta::enter(&mut el).expect("meta image");
                    env::test_sync_version_and_state(&mut meta.rt, v_child_wrk, ext_idx).expect("worker child sync Spec2");
                }

                // Now worker splices `worker_names` at `slot` (BEFORE `Spec1` and `Spec2`)!
                let wrk_batch: Vec<_> = worker_names.iter()
                    .map(|n| (Record::Tag(Tag::Protected, el.m.st().names.of(n)), MODULE_LAYER))
                    .collect();
                let (prev_ins, prev_shifted, prev_all) =
                    super::super::preview_splice_records_after_with_stride(&mod_name, slot, &wrk_batch, &[], stride);
                assert_eq!(prev_shifted.is_some(), expect_overflow, "{label}: unexpected shift {prev_shifted:?}");
                let mut mask = 0u64;
                for e in &prev_ins {
                    mask |= super::super::records::record_bucket_mask(&e.record);
                }
                let staged = {
                    let mut meta = Meta::enter(&mut el).expect("meta image");
                    env::prepare_spliced_records(&mut meta.rt, &prev_ins, prev_shifted, &prev_all, mask)
                        .expect("prepare_spliced_records")
                };
                let (ins, shifted) = super::super::splice_records_after_with_stride(mod_name.clone(), slot, &wrk_batch, stride);
                assert_eq!(shifted, prev_shifted);
                let logged_ids: Vec<u64> = ins.iter().map(|e| e.id).collect();
                set_queue_active(true);
                QUEUE.with(|q| q.borrow_mut().worker_record_ids.extend(&logged_ids));
                {
                    let mut meta = Meta::enter(&mut el).expect("meta image");
                    if let Some((old_ceil, shift)) = shifted {
                        env::shift_applied_after(&mut meta.rt, old_ceil, shift);
                    }
                    env::commit_spliced_records(&mut meta.rt, staged);
                }

                // Before rollback: child version MUST match serial oracle exact order & multiplicity!
                let (wrk_before_state, _, _) = {
                    let mut meta = Meta::enter(&mut el).expect("meta image");
                    env::test_sync_version_and_state(&mut meta.rt, v_child_wrk, ext_idx).expect("worker child before")
                };
                let wrk_before = env::test_simple_ext_name_entries(&wrk_before_state);
                assert_eq!(wrk_before, ser_before, "{label}: before rollback, derived child must match serial oracle");

                // After rollback of `Spec2`: child version MUST preserve `LocalOnly`, all worker records, and `Spec1` in exact serial order!
                super::super::restore_environment::<NativeMeta>(&cp_wrk, true);
                let (wrk_after_state, _, _) = {
                    let mut meta = Meta::enter(&mut el).expect("meta image");
                    env::test_sync_version_and_state(&mut meta.rt, v_child_wrk, ext_idx).expect("worker child after")
                };
                let wrk_after = env::test_simple_ext_name_entries(&wrk_after_state);
                assert_eq!(wrk_after, ser_after, "{label}: after rollback, derived child must match serial oracle");

                drop(v_child_wrk_obj);
                drop(v_par_wrk_obj);
            }
            super::super::drop_records(&mod_name);
        }).unwrap().join().unwrap();
    }
}
