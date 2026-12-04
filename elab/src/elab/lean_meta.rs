//! The meta layer ([META.md](../../META.md)): macros and tactics written in Lean, run from stock Lean's IR
//! by `lean-rt`, for the syntax kinds the elaborator does not handle natively.
//!
//! The IR comes from the `.ir` files of the project's import closure and of `elab/lean-meta` (the entry
//! points, `LeapMeta`), found on `LEAP_LEAN_PATH` (Lean's `LEAN_PATH` layout); `LEAP_LEAN_IMPORTS` names a
//! file listing the project's modules (`imports.txt` of a verification corpus). Without them the layer is off
//! and every kind stays unsupported.
mod boundary;
mod cbv;
mod compiler_worker;
mod diagnostics;
mod do_handlers;
mod env;
pub(crate) mod stock;
pub(super) use env::State as PreliminaryConstant;
mod frame;
mod image_index;
mod externs;
mod fun_ind;
mod reserved;
mod lcnf;
mod config;
mod grind;
mod discr_tree;
mod handles;
mod info;
mod ir_compare;
mod instances;
mod kernel_exception;
mod layers;
mod lend;
use lend::Lend;
mod lsp_server;
pub(in crate::elab) use kernel_exception::log_refusal as log_kernel_refusal;
mod meters;
mod match_message;
mod messages;
mod metam;
pub(super) mod traces;
pub(crate) use traces::finish_profile;
pub(super) use options::SavedOptions;

pub(crate) use messages::StructuredMessage;
mod registry;
pub(crate) use registry::LeanRegistration;
pub(super) use messages::Captures;
pub(super) use messages::{LeanMessage, LeanMessageLog, LeanSnapshotTasks, has_errors};
mod options;
mod term_reader;
pub(super) use term_reader::TermReader;
pub use options::ScopeOptions;
mod overlay;
pub mod parser;
mod phm;
mod proof_runtime;
mod proof_graph;
pub(super) use proof_runtime::ProofRuntime;
mod postponed;
pub mod precompiled;
mod records;
mod scopes;
mod simp;
pub use simp::{LeanDisch, LeanEnv, LeanSimpOptions, LeanSimproc, LeanThms};
pub(crate) use simp::CongrView;
pub use env::ScopeOp;
mod state;
mod tactic_dispatch;
mod syntax;
mod terms;
mod trie;
#[cfg(test)]
mod views_current;
#[cfg(test)]
mod registrations_bound;

use super::Elab;
use super::tactic::Goals;
use crate::core::Core;
use crate::meta::{R, err};
use crate::name::Name;
use crate::syntax::Syntax as Stx;
use lean_rt::images::{Images, mk_name};
use lean_rt::interp::{Host, Own, Rt, Trap};
use lean_rt::name::{NameKey, name_string};
use lean_rt::obj::*;
use rustc_hash::FxHashMap;

/// IR functions the host calls.
/// Lean core's command elaborators the native elaborator leaves to Lean's code.
#[derive(Default, Clone, Copy)]
pub struct HostFns {
    run_tactic: u32,
    run_term: u32,
    run_command: u32,
    compile_command: u32,
    deriving_command: u32,
    deriving_handlers_are_toolchain: u32,
    def_deriving_command: u32,
    simprocs_array: u32,
    simp_use_decls: u32,
    is_simproc_decl: u32,
    aux_lemma_cache: [u32; 2],
    simp_callback_env: u32,
    realization_helpers: [u32; 6],
    find_ir_decl: u32,
    ir_uses: u32,
    export_ir_entries: u32,
    attribute_kind: u32,
    run_attribute: u32,
    run_erase_attribute: u32,
    new_records: u32,
    record_extensions: u32,
    extra_mod_uses_name: u32,
    has_extra_mod_use: u32,
    extra_mod_uses_in: u32,
    extra_mod_uses_in_sync: u32,
    extra_mod_uses_of_decl: u32,
    decoded_extensions: u32,
    mk_stuck_exception: u32,
    options_empty: u32,
    changed_native_options: u32,
    core_options: u32,
    phm_empty: u32,
    pexts_ref: u32,
    run_module_inits: u32,
    keyed_decls: u32,
    /// `Leap.cbvData`.
    cbv_data: u32,
    exception_info: u32,
    messages: messages::Functions,
    scope_ops: u32,
    scoped_exts_ref: u32,
    parser_entries_command: u32,
    forwarded_parser_entries_command: u32,
    attribute_application_time: u32,
    set_file: u32,
    original_kind: u32,
    io_error_to_string: u32,
    /// `ConfigWithKey.setTransparency`.
    config_set_transparency: u32,
    log_kernel_exception: u32,
    /// `Leap.compileDeclsInPlace`, which `Lean.compileDecls` runs.
    compile_decls_in_place: u32,
    /// `Leap.realizationState` and `Leap.endRealizationState`, around a realization Lean code runs.
    realization_state: [u32; 4],
    unfold_queries: [u32; 2],
    discr: Option<discr_tree::Functions>,
    /// Filled when the Lean image loads; the initial host has no resolved function table.
    term_reader: Option<term_reader::Functions>,
    postponed: Option<postponed::Functions>,
    never_extract_attr: u32,
    no_fallback_attr: u32,
    has_tag: u32,
    ematch: Option<grind::EMatchFunctions>,
    grind_simprocs: Option<grind::SimprocFunctions>,
    grind_root: u32,
}

/// Extensions a command's environment keeps (carried, the module exports their entries) whose new entries are
/// also recorded, as stock's records hold them: the `[term_elab]` and `[macro]` tables.
const KEPT_RECORDED_EXTENSIONS: &[&str] = &["Lean.Elab.Term.termElabAttribute", "Lean.Elab.macroAttribute"];
/// Persistent extensions a dependency's command may change outside a file build whose entries the elaboration data of a
/// module does not carry (`TermElab.lean meta`, the dependencies' included): documentation, alias information and the
/// lemmas `@[simps]` generated.
const IGNORED_EXTENSIONS: &[&str] = &["Lean.docStringExt", "Batteries.Tactic.Alias.aliasExt", "simpsAttr"];

/// The interpreter's host: the elaborator it runs on behalf of.
pub struct MetaHost<C: Core> {
    elab: lend::ElabSlot<C>,
    stage0: bool,
    /// Frontend output written directly to the process, such as the profiler's listening address.
    console_to_process: bool,
    /// Native names as Lean objects (persistent), and the native names of persistent Lean names by address.
    names: crate::shared::LaneMap<u32, O>,
    native_names: crate::shared::LaneMap<usize, crate::name::Name>,
    /// The native names of the latest Lean names converted (`syntax::native_name`): persistent ones by address, others
    /// by Lean's cached hash.
    persistent_name_memo: Box<[(usize, crate::name::Name)]>,
    name_memo: Box<[(u64, crate::name::Name)]>,
    /// The `rawVal`s of identifiers without source made latest (`syntax::ident_raw`), by native name (one reference
    /// held each).
    ident_raws: Box<[(u32, O)]>,
    /// The current module's text (a persistent Lean string), which source information spans.
    source: O,
    diagnostic_file: env::State,
    /// The LeapMeta functions building Lean's info trees, and the number of info tree conversions so far.
    info_fns: info::Fns,
    /// The term primitives' Lean functions, resolved at load.
    term_fns: Option<terms::Fns>,
    info_epoch: usize,
    /// The info tree conversion running, if any.
    info_conv: Option<Box<info::Conv>>,
    /// Metavariable contexts made by info tree conversion, while Lean code can still read them.
    frozen_mctxs: info::FrozenContexts,
    /// The declaration's last tactic context handed to Lean code's info trees and its projection history, which the
    /// next live conversion continues.
    info_projection: Option<info::Projection>,
    info_history: crate::meta::projection::History,
    /// Lazy imported-declaration index for fast LSP `textDocument/completion`.
    completion_index: Option<lsp_server::CompletionIndex>,
    /// The `[deprecated_arg]` entries of the declarations whose applications named arguments so far in the module.
    pub(in crate::elab) deprecated_args: FxHashMap<crate::name::Name, Vec<(crate::name::Name, Option<crate::name::Name>)>>,
    /// The Lean terms info tree conversions made of the module's lasting terms (`Store::is_lasting`: stable, without
    /// variables), each holding one reference, for the conversions of later commands.
    pub(in crate::elab) info_lasting_exprs: FxHashMap<u32, O>,
    /// The module's linter step so far (`lean_meta_frontend_linters`): instructions converting its info trees, and
    /// running Lean's linters on them.
    pub(in crate::elab) linter_instructions: [u64; 2],
    /// The same steps' wall time.
    pub(in crate::elab) linter_time: [std::time::Duration; 2],
    /// Macros and tactic elaborators by syntax kind, in import order, with the namespace scoped ones need.
    macros: FxHashMap<NameKey, Vec<Entry>>,
    /// The macro attribute's environment extension and the state used for negative lookups.
    macro_extension: Option<env::State>,
    macro_state: Option<env::State>,
    do_builtins: Option<env::State>,
    /// Syntax kinds without a build macro in this state or a non-core macro in the images.
    core_macro_kinds: rustc_hash::FxHashSet<crate::name::Name>,
    tactics: FxHashMap<NameKey, Vec<Entry>>,
    commands: FxHashMap<NameKey, Vec<Entry>>,
    terms: FxHashMap<NameKey, Vec<Entry>>,
    /// Lean's own tactics and tactic macros (builtin or of its toolchain's modules) run from IR in the current
    /// declaration, by kind, with their instructions (outermost runs only), and the depth of such runs.
    core_tactics: Vec<(String, u64)>,
    core_depth: u32,
    /// The modules (image indices) of Lean's toolchain (`Init`, `Std`, `Lean`, `Lake`), whose elaborators and
    /// macros are core elaboration and stay the native elaborator's.
    core_modules: rustc_hash::FxHashSet<usize>,
    hs: handles::Handles,
    sync: state::Sync<C>,
    fns: HostFns,
    exts: env::Exts,
    reducibility: boundary::Reducibility,
    /// Lean tactics run, numbering the prefixes of their fresh names.
    runs: usize,
    /// The engine's universe metavariable count when each Lean run started, for the order of the metavariables the
    /// run names (`LMVarOrder`).
    run_lmvar_counts: Vec<u32>,
    /// The images the interpreter's objects live in.
    im: Images,
    /// `Simp.mainCore` calls on the native simp, and those that ran from IR by reason.
    simp_counts: simp::Counts,
    /// The native simp runs whose Lean callbacks are running, innermost last.
    simp_runs: Vec<simp::ActiveRun>,
    /// Native simproc tables by their immutable roots and their default-set interpretation. Source states are held.
    simprocs_cache: rustc_hash::FxHashMap<([usize; 4], bool), (lean_rt::obj::O, std::rc::Rc<simp::SimprocsOf>)>,
    /// The last immutable `SimpCongrTheorems` state seen across the Lean boundary.
    simp_congr_cache: Option<(env::State, simp::CongrView)>,
    grind_simprocs: grind::Simprocs,
    /// Instructions synchronizing the engine and Lean's metavariable contexts in the declaration.
    sync_instr: u64,
    /// The parsing calls in progress and `LeapMeta`'s parser helpers.
    parsing: parser::Parsing<C>,
    parsing_fns: parser::Fns,
    /// The parsers written in Lean the native parser runs, by handle (persistent).
    lean_parsers: Vec<O>,
    /// The `Core.State` reference of the Lean code running the native elaborator, whose macro scopes a Lean
    /// tactic the native elaborator runs in turn continues. A shared cell: the native elaborator reads it through the
    /// meta layer's own handle (`Meta::get`) while a primitive's `&mut Rt` is live, which a store through that
    /// reference does not reach.
    core_state: std::rc::Rc<std::cell::Cell<Option<O>>>,
    /// What the latest environments of Lean code have beyond the module's (`overlay`).
    overlays: overlay::Cache,
    /// Realizations in progress (`realizeConst`): the older declaration being realized for, or None for
    /// a declaration hidden by the current command.
    realizing: Vec<Option<crate::name::Name>>,
    /// Whether a command elaborator runs: `addDecl` adds the module's constants.
    command: bool,
    /// Where the auxiliary declarations the running command's Lean code has the native elaborator make start.
    command_aux: usize,
    /// The extensions whose entries become records (`LeapMeta.recordExtensions`), on first use.
    record_exts: Option<Vec<String>>,
    /// The Lean attribute running whose realizations for declarations the current command hides must be native.
    adds_native: Option<String>,
    /// The tasks running (`Host::task_begin`), each with the declaration's auxiliary declarations, cached lemmas and
    /// name generator as it began, and the parent's heartbeat budgets for scheduled tasks; none for a task begun with
    /// no elaborator (one an initializer starts).
    tasks: Vec<Option<TaskMark>>,
    /// The environments of the `evalConst`s running, innermost last: where the IR of a function the runtime lacks
    /// is found (`Host::resolve`).
    /// The snapshot task of what each realization of the module logged, by the constant it realized, which a request
    /// replaying the memoized realization logs again (`realizeConst`'s `res.snap?`).
    realization_snapshots: FxHashMap<crate::name::Name, Obj>,
    eval_envs: Vec<O>,
    /// The environments of `eval_envs` the running task began with, held for it.
    eval_envs_held: Vec<Obj>,
    /// The pending synthetic metavariables of Lean's term states.
    /// The Lean macro stacks of the native expansions, shared by the frames that have them.
    macro_stacks: term_reader::MacroStacks,
    term_states: boundary::TermStates,
    /// The exception a custom unfolding predicate of Lean code's (`customCanUnfoldPredicate?`) threw in the running
    /// engine call.
    unfold_failure: Option<String>,
    /// For each running engine call from Lean code: the engine's `lean_fresh` at its start, the caller's Core state
    /// reference (borrowed), whose name generator the call advances and whose log takes the messages its runs logged,
    /// and the native message scope to resume when it returns.
    /// Per engine call from Lean code: the name generator mark, Core state, message scope and the engine's own
    /// recursion depth, restored on exit.
    fresh_marks: Vec<(u64, O, messages::SavedScope, crate::core::RecursionDepth)>,
    message_scope: Option<messages::Caller>,
    formatting_message: bool,
    /// While native code logs a Lean exception's message: the live environment it was thrown in, which the logged
    /// message is formatted in.
    thrown_environment: Option<std::rc::Rc<LiveEnvironment>>,
    /// How many commands Lean code has the native elaborator running (`elabCommand`): their runs' messages are their
    /// Lean callers', whose errors do not fail the native command.
    forward_depth: usize,
    /// The parser entries the commands Lean code has the engine elaborate registered (`ParserExtension` entries with
    /// their scopes, owned), which Lean code's command state takes up when the command returns.
    forwarded_parser_entries: Vec<O>,
    /// Lake's module settings and raw import options, keyed by the resolved configuration.
    file_setup: Option<(String, env::State)>,
    /// The options of the project and a source scope's options (`options::memoized`), owned.
    options_memo: FxHashMap<(Vec<(String, String)>, Vec<(String, String)>), Obj<lean_rt::views::Options>>,
    /// The environment's native library, when Lean code runs from native code (`native_mode`).
    native_lib: Option<std::path::PathBuf>,
    /// The modules the environment's library has code for but of another image (`LEAP_NATIVE_REPORT`).
    native_stale: Vec<String>,
    /// The regular `[init]` initializers of each image outside the startup roots' closure ([`STARTUP_ROOTS`]), by
    /// image index: the first import that reaches the image (a module's header, an `importModules` with `loadExts`)
    /// runs them (`env::run_initializers`), as Lean's `runInitAttrs` does at import.
    pending_inits: FxHashMap<usize, Vec<u32>>,
    /// How many initializers waited for an import when the runtime started.
    pending_at_start: usize,
    /// Trace-free `FrameOptions` by scope options. The cache retains keys and values.
    frame_options: Vec<(Obj<lean_rt::views::Options>, Obj)>,
    /// `Leap.keptKeyedConfig` by configuration key, owned.
    keyed_configs: FxHashMap<u64, Obj<lean_rt::views::MetaConfigWithKey>>,
    /// The scope's section variables as frames pass them (`varDecls`' names, binder types, binder kinds and `varUIds`),
    /// owned, with the variables they were made from (`frame::section_variables`).
    section_vars: Option<((Vec<crate::syntax::Syntax>, Vec<crate::name::Name>), (Obj<lean_rt::view::Array<lean_rt::views::Syntax>>, Obj<lean_rt::view::Array<lean_rt::views::Name>>))>,
    /// The scopes around the native current one as Lean's list, for the scope stack of `Elab::scope_generation`.
    outer_scopes: Option<(u64, Obj<lean_rt::view::List<lean_rt::views::CommandScope>>)>,
    scope_frame: Option<scopes::CommandFrame>,
    /// Function ids of the closures making up `Macro.Methods`.
    macro_methods: [u32; 5],
    /// `Macro.State.expandedMacroDecls` of the running expansion: the macros the macro code expanded through
    /// `expandMacro?` (non-builtin ones), which `liftMacroM` records once the expansion succeeds.
    expanded_macro_decls: Vec<crate::name::Name>,
}


/// A task's marks on the module lists, the name generator's index and parents, and the heartbeats it replaced.
type TaskMark = (super::TaskEntryMark, usize, Vec<usize>, Option<crate::meta::Heartbeats>);

/// What a suspended Lean task keeps for its next switch: what it holds of the layer and the elaborator, and its
/// context.
struct FiberContext<C: Core> {
    hold: lend::Hold<C>,
    task: Option<Box<TaskContext<C>>>,
}

/// What a Lean task's elaboration has of its own while another task runs, as a thread of its own has in stock: the
/// world of metavariable assignments it is in (relative to `Core::origin`, `None` for a task whose declaration ended
/// before it ran, which continues the world of the task that starts it), the elaborator's term state and the engine's
/// registers, the synchronized contexts with the names they declared, and the host's state of the native calls running
/// in it. A task starts from its creator's context as it was when the task was created (`Host::task_context`), as its
/// Lean closure starts from the state its creator gave it, so that what it sees does not depend on when it runs. When
/// it runs, its synchronized contexts extend a base (`state::record_base`) like a native frame's, also when its
/// creator ran outside any. A switch between tasks exchanges all of it (`Host::switch_task`), so that a task suspended
/// in a native call, as a tactic sleeping in Lean code the native elaborator called, resumes to the state it left. The
/// Lean names of the engine's variables are shared, while the bindings from Lean names to engine metavariables
/// follow the task's synchronized contexts.
struct TaskContext<C: Core> {
    generation: u64,
    world: Option<C::Snap>,
    elaboration: TaskElaboration<C>,
    calls: TaskCalls<C>,
}

/// The part of a task's context that a declaration's terms make up, which ends with the declaration.
struct TaskElaboration<C: Core> {
    term: crate::elab::app::TaskTerm,
    registers: crate::meta::TaskRegisters,
    bindings: handles::TaskBindings,
    sync: state::Sync<C>,
}

impl<C: Core> TaskElaboration<C> {
    /// The elaboration state of a task that starts now in Lean code of the running one.
    fn fork(rt: &Rt<MetaHost<C>>) -> Self {
        let h = &rt.host;
        let el = h.elab_ref();
        TaskElaboration { term: el.new_task_term(), registers: el.m.new_task_registers(), bindings: h.hs.fork_task_bindings(),
            sync: h.sync.fork() }
    }
}

impl<C: Core> Drop for TaskElaboration<C> {
    fn drop(&mut self) { self.sync.end_declaration(); }
}

/// The host's state of the native calls running in a task (`MetaHost`'s fields of the same names).
struct TaskCalls<C: Core> {
    tasks: Vec<Option<TaskMark>>,
    core_depth: u32,
    simp_runs: Vec<simp::ActiveRun>,
    parsing: parser::Parsing<C>,
    core_state: Option<O>,
    info_conv: Option<Box<info::Conv>>,
    realizing: Vec<Option<crate::name::Name>>,
    command: bool,
    command_aux: usize,
    branch_view: crate::meta::BranchState,
    adds_native: Option<String>,
    eval_envs: Vec<O>,
    eval_envs_held: Vec<Obj>,
    term_states: boundary::TermStates,
    unfold_failure: Option<String>,
    fresh_marks: Vec<(u64, O, messages::SavedScope, crate::core::RecursionDepth)>,
    message_scope: Option<messages::Caller>,
    forward_depth: usize,
    forwarded_parser_entries: Vec<O>,
}

impl<C: Core> TaskContext<C> {
    /// The context of a task the running one creates now: the running task's world, settings, synchronized contexts
    /// and the command it runs in, with none of its native calls.
    fn created(rt: &mut Rt<MetaHost<C>>) -> Self {
        let mut c = Self::fork(rt);
        let m = &mut rt.elab().m;
        let origin = m.origin();
        let world = m.snapshot(&origin);
        m.adopt_snapshot(&origin, &world);
        c.world = Some(world);
        c
    }

    /// The context of a task that starts now, in Lean code of the running task: its settings, synchronized contexts
    /// and the command it runs in, with none of the running task's native calls.
    fn fork(rt: &mut Rt<MetaHost<C>>) -> Self {
        let h = &rt.host;
        let el = h.elab_ref();
        let held: Vec<Obj> = h.eval_envs.iter().map(|&env| unsafe { Ref::from_raw(env) }.to_owned()).collect();
        TaskContext {
            generation: el.reset_generation,
            world: None,
            elaboration: TaskElaboration::fork(rt),
            calls: TaskCalls {
                tasks: Vec::new(),
                core_depth: h.core_depth,
                simp_runs: Vec::new(),
                parsing: Default::default(),
                core_state: None,
                info_conv: None,
                realizing: h.realizing.clone(),
                command: h.command,
                command_aux: h.command_aux,
                branch_view: crate::meta::BranchState { view: h.exts.none_hidden(), aux_revision: 0 },
                adds_native: h.adds_native.clone(),
                eval_envs: h.eval_envs.clone(),
                eval_envs_held: held,
                term_states: h.term_states.fork(),
                unfold_failure: None,
                fresh_marks: Vec::new(),
                message_scope: None,
                forward_depth: 0,
                forwarded_parser_entries: Vec::new(),
            },
        }
    }

    /// Switch from the running task to the one whose context is `theirs` (none for a task created outside
    /// elaboration), a Lean task's own (`task`) or the thread's: the running one's context, unless it `finished`.
    /// Outside elaboration (the runtime's initializers) a task has no elaboration state.
    fn switch(rt: &mut Rt<MetaHost<C>>, theirs: Option<Box<Self>>, finished: bool, task: bool) -> Option<Box<Self>> {
        if !rt.host.has_elab() { return None; }
        let generation = rt.elab().reset_generation;
        let mut next = match theirs {
            Some(c) if c.generation == generation => c,
            // A task of an earlier declaration resumes with its native calls in none of its world: its terms are gone.
            Some(mut c) => {
                c.world = None;
                c.elaboration = TaskElaboration::fork(rt);
                c
            }
            None => Box::new(TaskContext::fork(rt)),
        };
        let target = next.world.take();
        let m = &mut rt.elab().m;
        let origin = m.origin();
        let mine = (!finished).then(|| {
            let snap = m.snapshot(&origin);
            m.adopt_snapshot(&origin, &snap);
            snap
        });
        next.exchange(rt);
        if let Some(world) = target {
            rt.elab().m.goto(&origin, &world);
        }
        // A task's Lean code makes its contexts from its creator's versions, or from a base, as a native frame's: a
        // creator outside native frames had none, and a task whose declaration ended has none of its own.
        if task && rt.host.sync.versions.is_empty() {
            drop(state::record_base(rt).expect("a task's base context"));
        }
        (!finished).then(|| {
            next.world = mine;
            next.generation = generation;
            next
        })
    }

    /// Exchange the running task's context with this one, except the world.
    fn exchange(&mut self, rt: &mut Rt<MetaHost<C>>) {
        use std::mem::swap;
        let h = &mut rt.host;
        let c = &mut self.calls;
        macro_rules! fields { ($($f:ident),* $(,)?) => { $(swap(&mut h.$f, &mut c.$f);)* } }
        fields!(tasks, core_depth, simp_runs, parsing, info_conv, realizing, command, command_aux, adds_native, eval_envs,
            eval_envs_held, term_states, unfold_failure, fresh_marks, message_scope, forward_depth, forwarded_parser_entries);
        // Native code holds the cell; the task's Lean caller is its value.
        c.core_state = h.core_state.replace(c.core_state);
        // The engine's view of the module's constants is the running native call's.
        h.elab_held().m.swap_branch_view(&mut c.branch_view);
        let e = &mut self.elaboration;
        h.hs.exchange_task_bindings(&mut e.bindings);
        swap(&mut h.sync, &mut e.sync);
        let el = h.elab_held();
        el.swap_task_term(&mut e.term);
        el.m.swap_task_registers(&mut e.registers);
        el.m.switch_task_caches(&mut e.registers);
    }
}

impl<C: Core> Drop for TaskCalls<C> {
    fn drop(&mut self) {
        for o in self.forwarded_parser_entries.drain(..) { dec(o); }
    }
}

impl<C: Core> Host for MetaHost<C> {
    fn is_stage0(&self) -> bool { self.stage0 }
    fn can_hold_local_handles(&self) -> bool { self.has_elab() }
    fn cell_context(rt: &Rt<Self>) -> &usize { env::cell_context(rt) }
    /// Printed output goes into the message lines of the module elaborating.
    fn console(rt: &mut Rt<Self>, fd: i32, b: &[u8]) -> std::io::Result<()> {
        if rt.host.console_to_process || !rt.host.has_elab() {
            return lean_rt::prims::io::write_process(rt, fd, b);
        }
        rt.elab().print_console(&String::from_utf8_lossy(b));
        Ok(())
    }
    fn retain_cell_value(rt: &mut Rt<Self>, value: O, previous: O) -> lean_rt::interp::R<O> { env::retain_cell_value(rt, value, previous) }
    fn ext_value(rt: &mut Rt<Self>, o: O) -> lean_rt::interp::R<O> {
        handles::native_term(rt, unsafe { Ref::from_raw(o) }).map(Obj::into_raw)
    }
    /// A task starts from its creator's context (`TaskContext::created`); outside elaboration (the runtime's
    /// initializers) it has none.
    fn task_context(rt: &mut Rt<Self>) -> lean_rt::tasks::HostState {
        if !rt.host.has_elab() { return Default::default(); }
        lean_rt::tasks::HostState(Some(Box::new(TaskContext::created(rt))))
    }
    /// Each task keeps what it holds of the layer and the elaborator (`lend::Hold`) and its own context
    /// (`TaskContext`), and the stack limit counts from its own stack. A task that has not run holds what the running
    /// one does, in the context it was created with.
    fn switch_task(rt: &mut Rt<Self>, out: &mut lean_rt::tasks::HostState, into: &mut lean_rt::tasks::HostState, finished: bool, stack_top: Option<usize>) {
        crate::stack::switch(stack_top);
        let (mut hold, task) = match into.0.take() {
            Some(b) if b.is::<FiberContext<C>>() => {
                let FiberContext { hold, task } = *b.downcast::<FiberContext<C>>().expect("a fiber context");
                (hold, task)
            }
            Some(b) => (lend::Hold::running(&rt.host), Some(b.downcast::<TaskContext<C>>().expect("the meta layer's task context"))),
            None => (lend::Hold::running(&rt.host), None),
        };
        let task = TaskContext::switch(rt, task, finished, stack_top.is_some());
        hold.exchange(&mut rt.host);
        if !finished {
            out.0 = Some(Box::new(FiberContext { hold, task }));
        }
    }
    /// A task runs on its own copy of Lean's state (`Core.wrapAsync`) and names what it adds from a child of the
    /// declaration name generator (`DeclNameGenerator.mkChild`), the parent moving past one index. What it adds for
    /// Lean code is in the environment of the task's final state, which its caller may take up (`par` restores the
    /// first successful task's state): it stays, and leaves with that environment when the caller keeps another
    /// (`forget_unseen`). The auxiliary declarations, lemmas and matchers only the native elaborator holds are the
    /// task's copy's.
    /// A task begun with no elaborator (the runtime's initializers, a program's before its `main`) has none of these.
    fn task_begin(rt: &mut Rt<Self>, isolated: bool) {
        if !rt.host.has_elab() {
            rt.host.tasks.push(None);
            return;
        }
        let e = rt.elab();
        let hb = isolated.then(|| e.m.enter_task_heartbeats());
        let mark = (e.mark_task_entries(), e.aux_name_idx, e.aux_name_parents.clone(), hb);
        e.aux_name_parents.push(e.aux_name_idx);
        e.aux_name_idx = 1;
        rt.host.tasks.push(Some(mark));
    }
    fn task_end(rt: &mut Rt<Self>) {
        let Some((mark, idx, parents, hb)) = rt.host.tasks.pop().expect("a task began") else { return };
        let [decls, lemmas, matchers] = mark.positions();
        drop(mark);
        let made: Vec<crate::name::Name> = {
            let e = rt.elab();
            let decls = e.aux_decls[decls..].iter().map(|d| d.name);
            let lemmas = e.module_aux_lemmas[lemmas..].iter().map(|l| l.name);
            decls.chain(lemmas).chain(e.module_matchers[matchers..].iter().map(|m| m.name)).collect()
        };
        let lean: rustc_hash::FxHashSet<crate::name::Name> = made.into_iter().filter(|&n| env::bound(rt, n)).collect();
        let e = rt.elab();
        if let Some(hb) = hb { e.m.leave_task_heartbeats(hb); }
        // A realization is the module's whichever branch made it (`dropped_constants`).
        let realized = std::mem::take(&mut e.realized_consts);
        e.aux_decls.extract_from(decls, |d| !lean.contains(&d.name) && !realized.contains(&d.name)).for_each(drop);
        e.realized_consts = realized;
        e.module_aux_lemmas.extract_from(lemmas, |l| !lean.contains(&l.name)).for_each(drop);
        e.module_matchers.extract_from(matchers, |m| !lean.contains(&m.name)).for_each(drop);
        e.aux_name_idx = idx + 1;
        e.aux_name_parents = parents;
    }
    /// Lean's interpreter finds a function's IR in the environment it runs in: an `evalConst`'s, else the current
    /// module's.
    fn resolve(rt: &mut Rt<Self>, f: u32) -> lean_rt::interp::R<bool> {
        let env = match rt.host.eval_envs.last() {
            Some(&env) => env::State::retain(env),
            // No module is being elaborated (the runtime's initializers).
            None if !rt.host.has_elab() => return Ok(false),
            None => {
                let module = rt.elab().module;
                env::environment(rt, module)?
            }
        };
        let n = rt.fns[f as usize].name;
        inc(n);
        let d = rt.call(rt.host.fns.find_ir_decl, &[env.argument(rt, rt.host.fns.find_ir_decl, 0), n as u64])? as O;
        // Code a finished build module compiled may be absent from the calling environment's declarations: a closure
        // an earlier module's initializers registered in the build's process, which its later modules call.
        let decl = if is_scalar(d) {
            match env::build_ir_decl(rt, rt.fns[f as usize].name) {
                Some(decl) => decl,
                None => return Ok(false),
            }
        } else {
            unsafe { ctor_get(d, 0) }
        };
        mark_persistent(decl);
        rt.add_decl(decl);
        rt.refuse_signature_errors();
        if !is_scalar(d) {
            rt.host.exts.resolved_ir.insert(f, decl as usize);
        }
        Ok(true)
    }
    fn ext_tag(rt: &mut Rt<Self>, o: O) -> lean_rt::interp::R<usize> {
        let t = handles::case_tag(rt, unsafe { Ref::from_raw(o) });
        if rt.trace {
            eprintln!("[hook] case {o:?} = {t:?}");
        }
        t
    }
    fn ext_proj(rt: &mut Rt<Self>, o: O, i: usize) -> lean_rt::interp::R<O> {
        let r = handles::proj(rt, unsafe { Ref::from_raw(o) }, i).map(Ref::raw);
        if rt.trace {
            eprintln!("[hook] proj {o:?}.{i} = {r:?}");
        }
        r
    }
    fn ext_sproj(rt: &mut Rt<Self>, o: O, n: usize, off: usize) -> lean_rt::interp::R<u64> {
        handles::sproj(rt, unsafe { Ref::from_raw(o) }, n, off)
    }
    fn ext_expr_flags(rt: &mut Rt<Self>, o: O) -> lean_rt::interp::R<u64> {
        handles::expr_flags(rt, unsafe { Ref::from_raw(o) })
    }
    fn ext_expr_app(rt: &mut Rt<Self>, f: O, a: O) -> lean_rt::interp::R<O> {
        handles::app(rt, unsafe { Obj::from_raw(f) }, unsafe { Obj::from_raw(a) }).map(Obj::into_raw)
    }
    fn ext_expr_app_fn(rt: &mut Rt<Self>, o: O, mdata: bool) -> lean_rt::interp::R<O> {
        let (head, _) = handles::app_spine(rt, unsafe { Ref::from_raw(o) }, mdata)?;
        Ok(handles::expr(&mut rt.host, head).into_raw())
    }
    fn ext_expr_app_num_args(rt: &mut Rt<Self>, o: O, mdata: bool) -> lean_rt::interp::R<usize> {
        handles::app_spine(rt, unsafe { Ref::from_raw(o) }, mdata).map(|(_, n)| n)
    }
}

/// The meta layer of a thread: its runtime, which a pointer to the layer also points to (`Lend::lend` lends the runtime
/// as the layer).
#[repr(transparent)]
pub struct Meta<C: Core> {
    pub rt: Rt<MetaHost<C>>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
struct RecordKey { count: usize, revision: usize }
/// A journal entry. Lean-authored payloads belong to the journal so a saved
/// environment can replay them after the module has published its exports.
pub(crate) struct Logged {
    pub id: u64,
    pub record: crate::record::Record,
    /// The environment layer the record was taken in.
    layer: crate::record::RecordLayer,
    /// The constants epoch the meta layer was at when the record was taken (`env::Exts::set_epoch`).
    epoch: usize,
    lean_entries: std::cell::OnceCell<env::State>,
}
/// A module's records in the order they were logged (by increasing id), with the id of the latest, or 0.
#[derive(Clone, Default)]
struct RecordLog { key: RecordKey, last: usize, entries: im::Vector<std::rc::Rc<Logged>> }
type Records = im::HashMap<String, RecordLog, rustc_hash::FxBuildHasher>;

/// Persistent extension states and record logs at a native backtracking point. Runtime handles and fresh-name
/// counters remain live when its environment is restored.
pub(in crate::elab) struct EnvironmentCheckpoint {
    records: Records,
    runtime: Option<(env::Checkpoint, Option<(O, env::State)>)>,
}

/// What the module's environment objects read live at one point: they have the live extension view (version 0), whose
/// states hold the scope changes so far (a scoped extension's activations of an `open … in` among them), and the
/// record logs. A logged message keeps the one it was logged in, as Lean's `MessageData.withContext` keeps its
/// environment value. An environment object's constants are its own (`env::swap_checkpoint_extensions`).
pub(super) struct LiveEnvironment {
    records: Records,
    view: env::Checkpoint,
}

impl LiveEnvironment {
    pub(super) fn capture(exts: &mut env::Exts) -> Self {
        Self { records: RECORDS.with(|r| r.borrow().clone()), view: env::checkpoint(exts) }
    }

    /// Run `f` with this live environment the current one, then go back to the current one, as it was.
    pub(super) fn with<C: Core, T>(&self, rt: &mut Rt<MetaHost<C>>, f: impl FnOnce(&mut Rt<MetaHost<C>>) -> T) -> T {
        if env::checkpoint_extensions_current(&rt.host.exts, &self.view) && RECORDS.with(|r| r.borrow().ptr_eq(&self.records)) {
            return f(rt);
        }
        let mut view = self.view.clone();
        env::swap_checkpoint_extensions(&mut rt.host.exts, &mut view);
        let records = RECORDS.with(|r| r.replace(self.records.clone()));
        let out = f(rt);
        RECORDS.with(|r| r.replace(records));
        env::swap_checkpoint_extensions(&mut rt.host.exts, &mut view);
        out
    }
}

pub(in crate::elab) fn environment_checkpoint<C: Core>() -> EnvironmentCheckpoint {
    let runtime = if !Meta::<C>::loaded() { None } else {
        let mut m = Meta::<C>::enter_alone().expect("a loaded meta layer");
        let core_env = m.rt.host.core_state.get().map(|cell| {
            let env = unsafe { ctor_get(*cell_val(cell), 0) };
            (cell, env::State::retain(env))
        });
        Some((env::checkpoint(&mut m.rt.host.exts), core_env))
    };
    EnvironmentCheckpoint { records: RECORDS.with(|r| r.borrow().clone()), runtime }
}

/// Go back to `saved`. Unless `native_changed` (the native constants or metadata went back to earlier ones),
/// nothing happens when the records, the extension view and Lean's environment are still the saved ones, and the
/// view keeps its derived lookups.
pub(in crate::elab) fn restore_environment<C: Core>(saved: &EnvironmentCheckpoint, native_changed: bool) {
    let mut entered = if Meta::<C>::loaded() { Meta::<C>::enter_alone() } else { None };
    if !native_changed && RECORDS.with(|r| r.borrow().ptr_eq(&saved.records)) {
        let current = match (&entered, &saved.runtime) {
            (None, _) => true,
            (Some(_), None) => false,
            (Some(m), Some((view, core_env))) => {
                env::checkpoint_is_current(&m.rt.host.exts, view) && match core_env {
                    None => true,
                    Some((cell, env)) => m.rt.host.core_state.get() != Some(*cell)
                        || unsafe { ctor_get(*cell_val(*cell), 0) } == env.0,
                }
            }
        };
        if current { return; }
    }
    // The records logged since the checkpoint leave the log: those after the latest one it kept, of each module.
    let removed: Vec<std::rc::Rc<Logged>> = RECORDS.with(|r| {
        let current = r.borrow();
        current.iter().flat_map(|(module, log)| {
            let kept = saved.records.get(module).and_then(|l| l.entries.last()).map_or(0, |l| l.id);
            log.entries.iter().rev().take_while(move |l| l.id > kept).cloned()
        }).collect()
    });
    RECORDS.with(|r| r.replace(saved.records.clone()));
    let Some(m) = &mut entered else { return };
    env::restore_checkpoint(&mut m.rt.host.exts, saved.runtime.as_ref().map(|(view, _)| view));
    if let Some(first) = removed.iter().map(|l| l.id as usize).min() {
        env::rewind_versions(&mut m.rt.host.exts, first);
    }
    env::retire_rolled_back(&mut m.rt.host.exts, removed);
    if let Some((_, Some((cell, env)))) = &saved.runtime
        && m.rt.host.core_state.get() == Some(*cell)
    {
        unsafe {
            let old = *cell_val(*cell);
            let state = if is_exclusive(old) { old } else { copy_ctor(old) };
            if state != old { dec(old); }
            dec(ctor_get(state, 0));
            inc(env.0);
            ctor_set(state, 0, env.0);
            *cell_val(*cell) = state;
        }
    }
}

thread_local! {
    /// The modules a file build's meta layer imports (its dependencies' roots), given before the meta layer loads.
    static IMPORTS: std::cell::RefCell<Option<Vec<String>>> = const { std::cell::RefCell::new(None) };
    /// The modules whose import closure's images run their initializers when a file build's runtime starts, with the
    /// meta layer's own (`LeapMeta`'s import closure): stock `lean`'s ([`STOCK_STARTUP_ROOTS`]), with `LeapServer` in
    /// the language server, or a running program's static imports. The other images' regular initializers wait for an
    /// import that reaches them (`env::run_initializers`), and their builtin ones never run, as stock runs those of the
    /// modules its executable links alone. `None`, in a process that elaborates no module of its own: every image's.
    static STARTUP_ROOTS: std::cell::RefCell<Option<Vec<String>>> = const { std::cell::RefCell::new(None) };
    /// Whether this process runs a program (`--run-main`).
    static RUNNING_PROGRAM: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// The bootstrap compiler's runtime stage for a build of the toolchain.
    static STAGE0: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// The file build's own modules, excluded from stock image extension entries even when loaded by `LeapMeta`.
    static BUILD_MODULES: std::cell::RefCell<rustc_hash::FxHashSet<String>> = std::cell::RefCell::new(Default::default());
    /// The toolchain our stack built ([`toolchain_set`]), once read.
    static TOOLCHAIN: std::cell::OnceCell<Option<std::rc::Rc<FxHashMap<String, DependencyImage>>>> = const { std::cell::OnceCell::new() };
    /// Its modules' renames of stock's auxiliary declarations to their own ([`toolchain_set`]): the module, stock's
    /// name and ours.
    static TOOLCHAIN_RENAMES: std::cell::RefCell<Vec<(String, serde_json::Value, serde_json::Value)>> = const { std::cell::RefCell::new(Vec::new()) };
    /// The modules the build's dependency set built, by module, whose images are made from their artifacts
    /// ([`artifact_image`]).
    static DEPENDENCY_IMAGES: std::cell::RefCell<rustc_hash::FxHashMap<String, DependencyImage>> = std::cell::RefCell::new(Default::default());
    /// The records of a file build's own modules whose entries the module states of extensions take (simp sets,
    /// `grind`, `ext`, …), by module, in the order the modules added them.
    static RECORD_REVISION: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// The meta layer's current constants epoch, which the records logged now are taken at.
    static LOG_EPOCH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static RECORDS: std::cell::RefCell<Records> = std::cell::RefCell::new(Records::default());
    /// The syntax kinds with a `[term_elab]` of a dependency outside Lean's core or of a module of the build: those
    /// whose elaborators run before the builtin one (`elabUsingElabFns`, the latest first).
    static TERM_ELAB_KINDS: std::cell::RefCell<rustc_hash::FxHashSet<String>> = std::cell::RefCell::new(Default::default());
    /// `TERM_ELAB_KINDS`'s answers by kind, until the set changes.
    static TERM_ELAB_KIND_CACHE: std::cell::RefCell<rustc_hash::FxHashMap<crate::name::Name, bool>> = std::cell::RefCell::new(Default::default());
}

/// Note a record of the current module's: a `[term_elab]` entry's syntax kind, whose elaborators run before the
/// builtin one.
pub fn note_record(names: &crate::name::Names, r: &crate::record::Record) {
    if let crate::record::Record::TermElab { name, .. } = r {
        let k = crate::record::name_json(names, *name);
        let kind = k.as_array().expect("a name").iter().map(|c| c.as_str().map_or_else(|| c.to_string(), |s| s.to_string())).collect::<Vec<_>>().join(".");
        if TERM_ELAB_KINDS.with(|t| t.borrow_mut().insert(kind)) {
            TERM_ELAB_KIND_CACHE.with(|c| c.borrow_mut().clear());
        }
    }
}

/// A record Lean code made, with its entries of the extensions whose module states take the module's records
/// (`LeapMeta.newRecords`).
struct LeanRecord {
    record: String,
    entries: frame::Owned,
}

/// Log a record the native elaborator made for module `module` of a file build (or stock's, for a module that
/// failed): the entries it holds of extensions (`records::native`) enter the module's states (`env::catch_up`) and
/// its export.
pub fn log_record(module: impl FnOnce() -> String, r: &crate::record::Record, layer: crate::record::RecordLayer) {
    if file_build() {
        push_record(module(), r, layer);
    }
}

/// Log record `rec` of `module`, taken in `layer`.
fn push_record(module: String, rec: &crate::record::Record, layer: crate::record::RecordLayer) -> std::rc::Rc<Logged> {
    RECORDS.with(|r| {
        let mut records = r.borrow_mut();
        let log = records.entry(module).or_default();
        let revision = RECORD_REVISION.get() + 1;
        RECORD_REVISION.set(revision);
        let entry = std::rc::Rc::new(Logged {
            id: revision as u64, record: rec.clone(), layer, epoch: LOG_EPOCH.get(), lean_entries: Default::default(),
        });
        log.entries.push_back(entry.clone());
        log.key = RecordKey { count: log.entries.len(), revision };
        log.last = revision;
        entry
    })
}

/// Forget the records of module `module` taken in the layers `dropped`: those removed.
fn drop_logged(module: &str, dropped: &impl Fn(crate::record::RecordLayer) -> bool) -> Vec<std::rc::Rc<Logged>> {
    RECORDS.with(|r| {
        let mut records = r.borrow_mut();
        let Some(log) = records.get_mut(module).filter(|log| log.entries.iter().any(|l| dropped(l.layer))) else { return Vec::new() };
        let kept: im::Vector<_> = log.entries.iter().filter(|l| !dropped(l.layer)).cloned().collect();
        let removed: Vec<_> = log.entries.iter().filter(|l| dropped(l.layer)).cloned().collect();
        let revision = RECORD_REVISION.get() + 1;
        RECORD_REVISION.set(revision);
        let last = kept.last().map_or(0, |l| l.id as usize);
        *log = RecordLog { key: RecordKey { count: kept.len(), revision }, last, entries: kept };
        removed
    })
}

/// Restore the logged records of the layers the selected environment sees again.
fn resume_logged(module: &str, restored: &[std::rc::Rc<Logged>]) {
    if restored.is_empty() { return; }
    RECORDS.with(|r| {
        let mut records = r.borrow_mut();
        let log = records.get_mut(module).expect("a module with retained records");
        for record in restored {
            if let Err(index) = log.entries.binary_search_by(|r| r.id.cmp(&record.id)) {
                log.entries.insert(index, record.clone());
            }
        }
        let revision = RECORD_REVISION.get() + 1;
        RECORD_REVISION.set(revision);
        log.last = log.entries.last().map_or(0, |r| r.id as usize);
        log.key = RecordKey { count: log.entries.len(), revision };
    });
}

/// Forget the records module `module` took up: when it ends (its importers take what it exports), and when a stand-in
/// takes stock's in place of those its failed build made.
pub fn drop_records(module: &str) {
    RECORDS.with(|r| {
        if let Some(log) = r.borrow_mut().get_mut(module) {
            let revision = RECORD_REVISION.get() + 1;
            RECORD_REVISION.set(revision);
            *log = RecordLog { key: RecordKey { count: 0, revision }, last: 0, entries: im::Vector::new() };
        }
    });
}

/// Take up what Lean code changed in the extensions of the environment it ran in, from `env0_root` to `env1` (borrowed):
/// the records of the extensions the engine takes up as records, its own from now on (`newRecords`, which reads the
/// entries `env0_root` had), and the states of the others, carried as the module's (`env::carry`).
fn take_up_environment<C: Core>(rt: &mut Rt<MetaHost<C>>, env0_root: &env::State, env1: O) -> Result<Vec<LeanRecord>, String> {
    let tr = |Trap(t)| format!("meta layer: {t}");
    let env0 = env0_root.0;
    unsafe {
        let changed = env::changed_extensions(rt, env0, env1).map_err(tr)?;
        let plain = env::changed_plain_extensions(rt, env0, env1).map_err(tr)?;
        if changed.is_empty() && plain.is_empty() {
            return Ok(Vec::new());
        }
        let mut taken = Vec::new();
        let mut rest = Vec::new();
        for c in changed {
            if record_extension(rt, &c.0).map_err(tr)? { taken.push(c) } else { rest.push(c) }
        }
        // An extension the Lean code changed keeps the state it made, the module's from now on (its importers take
        // the entries it exports), and so does one without a persistent part; except one whose module states take
        // the module's records (`env::catch_up`), whose entries come back that way. Those with records give the
        // native elaborator theirs first (`newRecords`, which reads the entries `env0` had).
        let hints = taken.iter().any(|(n, _, _)| n == overlay::UNIFICATION_HINT_EXTENSION);
        let instances = taken.iter().any(|(n, _, _)| n == instances::EXTENSION);
        let mut replayed = Vec::new();
        let mut carried = if file_build() {
            let mut idxs: Vec<usize> = rest.iter().map(|c| c.2).collect();
            for c in &taken {
                if env::decoded(rt, &c.0).map_err(tr)? { replayed.push((c.0.clone(), c.2)); } else { idxs.push(c.2); }
            }
            idxs.extend(plain);
            idxs
        } else {
            let rest: Vec<&str> = rest.iter().map(|c| c.0.as_str()).filter(|n| !IGNORED_EXTENSIONS.contains(n)).collect();
            if !rest.is_empty() {
                return Err(format!("meta layer: a dependency's command changed extensions whose entries the engine does not take up: {}", rest.join(", ")));
            }
            Vec::new()
        };
        taken.extend(rest.iter().filter(|c| KEPT_RECORDED_EXTENSIONS.contains(&c.0.as_str())).cloned());
        let out = new_records(rt, env0_root, env1, &taken).map_err(tr)?;
        let arr = out.0;
        // A local attribute changes the scoped state without producing a persistent entry. No
        // record will replay that change. Keep the state until the corresponding scope pops.
        let mut registered_hints = 0;
        let mut registered_instances = 0;
        for i in 0..array_size(arr) {
            let entries = ctor_get(array_get(arr, i), 1);
            for j in 0..array_size(entries) {
                let ext = name_string(ctor_get(array_get(entries, j), 0));
                replayed.retain(|(name, _)| *name != ext);
                registered_hints += usize::from(ext == overlay::UNIFICATION_HINT_EXTENSION);
                registered_instances += usize::from(ext == instances::EXTENSION);
            }
        }
        if hints {
            let views = overlay::hint_scope_views(rt, env0, env1).map_err(tr)?;
            let e = rt.elab();
            let after = e.m.info().unification_hints.entries.len() + registered_hints;
            let depth = e.scopes.len();
            for (i, view) in views {
                let scope = if i == depth { &mut e.scope } else if let Some(outer) = e.scopes.get_mut(i) {
                    &mut outer.saved
                } else {
                    continue;
                };
                scope.unification_hint_scope = super::local_entries::LocalEntries::of_module(vec![crate::info::UnificationHintScope {
                    after, action: crate::info::UnificationHintAction::View(std::rc::Rc::new(view)),
                }]);
            }
            e.m.set_unification_hint_scope(e.scope.unification_hint_scope.shared());
        }
        if instances {
            use crate::info::{InstanceScopeAction, InstanceScopeEvent};
            let changes = instances::scope_changes(rt, env0, env1).map_err(tr)?;
            let e = rt.elab();
            let after = e.m.info().instance_record_count() + registered_instances;
            let depth = e.scopes.len();
            for (i, change) in changes {
                let scope = if i == depth { &mut e.scope } else if let Some(outer) = e.scopes.get_mut(i) {
                    &mut outer.saved
                } else {
                    continue;
                };
                // Taken up with the command's environment, as the unification hint views are: the module's.
                scope.instance_scope.push(InstanceScopeEvent {
                    after, action: InstanceScopeAction::View(std::rc::Rc::new(change)),
                }, crate::record::MODULE_LAYER);
            }
        }
        // So does a local simp attribute: its entries are the native elaborator's local ones of the current scope.
        overlay::take_up_local_simp(rt, env0, env1).map_err(tr)?;
        carried.extend(replayed.into_iter().map(|(_, idx)| idx));
        env::carry(rt, env1, &carried).map_err(tr)?;
        Ok(lean_records(&out))
    }
}

fn extra_mod_uses_name<C: Core>(rt: &mut Rt<MetaHost<C>>) -> lean_rt::interp::R<String> {
    let f = rt.host.fns.extra_mod_uses_name;
    let n = env::State(rt.call(f, &[])? as O);
    Ok(name_string(n.0))
}

/// Dependency recording uses the same environment that Lean code would read at this point.
fn extra_mod_uses_environment<C: Core>(rt: &mut Rt<MetaHost<C>>) -> lean_rt::interp::R<env::State> {
    let caller = match rt.host.message_scope {
        Some(messages::Caller::Core(state)) => Some(state),
        _ => rt.host.core_state.get(),
    };
    if let Some(state) = caller {
        return Ok(env::State::retain(unsafe { ctor_get(*cell_val(state), 0) }));
    }
    let module = rt.elab().module;
    env::environment(rt, module)
}

fn extra_mod_uses_in<C: Core>(rt: &mut Rt<MetaHost<C>>, env: env::State) -> lean_rt::interp::R<Vec<(crate::name::Name, bool, bool)>> {
    let f = rt.host.fns.extra_mod_uses_in;
    let out = env::State(rt.call_borrowing(f, &[env.0 as u64])? as O);
    Ok(extra_mod_use_triples(rt, out.0))
}

fn extra_mod_use_triples<C: Core>(rt: &mut Rt<MetaHost<C>>, out: O) -> Vec<(crate::name::Name, bool, bool)> {
    (0..unsafe { array_size(out) }).map(|i| unsafe {
        let e = array_get(out, i);
        let flags = ctor_get(e, 1);
        (syntax::native_name(&mut rt.host, ctor_get(e, 0)), unbx(ctor_get(flags, 0)) != 0, unbx(ctor_get(flags, 1)) != 0)
    }).collect()
}

/// The records (`Leap.newRecords`'s array, owned) of what Lean code changed from `env0_root` to `env1` (borrowed)
/// in the extensions `taken`, besides those of the records logged since the command began.
pub(super) fn new_records<C: Core>(rt: &mut Rt<MetaHost<C>>, env0_root: &env::State, env1: O, taken: &[(String, env::State, usize)]) -> lean_rt::interp::R<env::State> {
    let names = env::State(lean_rt::prims::array::mk_array(&taken.iter().map(|(_, o, _)| {
        inc(o.0);
        o.0
    }).collect::<Vec<_>>()));
    let since = rt.elab().command_records;
    let (recent, held) = env::recent_entries(rt, since, env1)?;
    inc(env1);
    let f = rt.host.fns.new_records;
    let args = [env0_root.argument(rt, f, 0), env1 as u64, names.argument(rt, f, 2), recent.argument(rt, f, 3),
        held.argument(rt, f, 4), bx(0) as u64];
    Ok(env::State(env::call_io(rt, f, &args, "the records of Lean code's changes")?))
}

/// The records of `newRecords`' array `arr`.
fn lean_records(arr: &env::State) -> Vec<LeanRecord> {
    unsafe {
        (0..array_size(arr.0)).map(|i| {
            let pair = array_get(arr.0, i);
            let entries = ctor_get(pair, 1);
            inc(entries);
            LeanRecord { record: str_ref(ctor_get(pair, 0)).to_string(), entries: frame::Owned(entries) }
        }).collect()
    }
}

/// Lean code with the state reference `state_ref` (a `Core.State`'s or a `Command.State`'s) hands control to native
/// work: the records of the entries it added to the module's environment that the module has not taken are the
/// module's from now on, before the work's own, as Lean's environment has them before the entries the work adds. They
/// are in a layer of their own at a new constants epoch of the caller's environment (`layers::leave_into`), which
/// they leave with when Lean code goes back to an earlier environment; its frame's take-up finds them logged.
pub(super) fn take_up_before_native<C: Core>(rt: &mut Rt<MetaHost<C>>, state_ref: O) -> lean_rt::interp::R<()> {
    if !file_build() || !rt.host.realizing.is_empty() { return Ok(()); }
    let env = unsafe { ctor_get(*cell_val(state_ref), 0) };
    if !env::engine_environment(env) { return Ok(()); }
    let module = rt.elab().module;
    let env0 = env::environment(rt, module)?;
    if env == env0.0 { return Ok(()); }
    let mut taken = Vec::new();
    for c in env::changed_extensions(rt, env0.0, env)? {
        if record_extension(rt, &c.0)? || KEPT_RECORDED_EXTENSIONS.contains(&c.0.as_str()) { taken.push(c); }
    }
    if taken.is_empty() { return Ok(()); }
    let versions = env::synced_versions(rt, env)?;
    let out = new_records(rt, &env0, env, &taken)?;
    if unsafe { array_size(out.0) } == 0 { return Ok(()); }
    let layer = layers::enter(rt);
    let taken_up = rt.elab().take_records(lean_records(&out));
    env::hold_logged(rt, &versions);
    layers::leave_into(rt, layer, state_ref);
    taken_up.map_err(|x| Trap(format!("meta layer: Lean code's records before native work: {x:?}")))
}

/// Whether the engine takes up extension `name`'s entries as records (`LeapMeta.recordExtensions`).
fn record_extension<C: Core>(rt: &mut Rt<MetaHost<C>>, name: &str) -> lean_rt::interp::R<bool> {
    if rt.host.record_exts.is_none() {
        let arr = env::call_io(rt, rt.host.fns.record_extensions, &[bx(0) as u64], "the recorded extensions")?;
        let names = (0..unsafe { array_size(arr) }).map(|i| lean_rt::name::name_string(unsafe { array_get(arr, i) })).collect();
        dec(arr);
        rt.host.record_exts = Some(names);
    }
    Ok(rt.host.record_exts.as_ref().expect("record extensions").iter().any(|n| n == name))
}

/// The constants epoch the records logged from now on are taken at.
fn set_log_epoch(epoch: usize) {
    LOG_EPOCH.set(epoch);
}

/// The revision of the latest change to the record logs.
pub(crate) fn record_revision() -> usize {
    RECORD_REVISION.get()
}

/// The revision that logged the latest record `module`'s log holds, or 0.
fn last_record(module: &str) -> usize {
    RECORDS.with(|r| r.borrow().get(module).map_or(0, |log| log.last))
}

/// The records of `module` logged after revision `revision` that its log still holds, in order: a slice sharing the
/// log's nodes.
fn records_after(module: &str, revision: usize) -> im::Vector<std::rc::Rc<Logged>> {
    RECORDS.with(|r| r.borrow().get(module).filter(|log| log.last > revision).map(|log| {
        let from = log.entries.binary_search_by(|l| (l.id as usize).cmp(&revision)).map_or_else(|k| k, |k| k + 1);
        log.entries.skip(from)
    }).unwrap_or_default())
}

/// The records `log_record` kept of `module`, from the `from`-th on: a slice sharing the log's nodes.
fn records_of(module: &str, from: usize) -> im::Vector<std::rc::Rc<Logged>> {
    RECORDS.with(|r| r.borrow().get(module).filter(|v| from < v.entries.len()).map(|v| v.entries.skip(from)).unwrap_or_default())
}

/// The builtin entries of the `KeyedDeclsAttribute` constant `attr` (`[builtin_tactic]`, `[builtin_macro]`), which
/// its `[builtin_init]` initializers put in its `tableRef`, an `SMap` (a `Std.HashMap` stage, then a
/// `PersistentHashMap`) from syntax kind to a list of `AttributeEntry { key, declName; value }`: the syntax kind and
/// the declaration.
fn builtin_entries<H: Host>(rt: &mut Rt<H>, attr: &str) -> Vec<(NameKey, u32)> {
    let Some(f) = rt.find_str(attr) else { return Vec::new() };
    let Ok(a) = rt.call(f, &[]) else { return Vec::new() };
    let mut out = Vec::new();
    unsafe {
        let table = env::State::reference_value(ctor_get(a as O, 1));
        let mut kvs = Vec::new();
        // `Std.HashMap` (its `Raw`: size, buckets of `AssocList`s, `cons k v tail` with tag 1).
        let bs = ctor_get(ctor_get(table.0, 0), 1);
        for i in 0..array_size(bs) {
            let mut c = array_get(bs, i);
            while !is_scalar(c) {
                kvs.push((ctor_get(c, 0), ctor_get(c, 1)));
                c = ctor_get(c, 2);
            }
        }
        let mut entries = Vec::new();
        phm::phm_all::<Any, Any>(Ref::from_raw(ctor_get(table.0, 1)).cast(), &mut entries);
        kvs.extend(entries.into_iter().map(|(k, v)| (k.raw(), v.raw())));
        for (k, mut l) in kvs {
            let key = NameKey(k);
            while !is_scalar(l) {
                let decl = ctor_get(ctor_get(ctor_get(l, 0), 0), 1);
                out.push((key, rt.fun_id(decl)));
                l = ctor_get(l, 1);
            }
        }
    }
    out
}

/// A macro or tactic elaborator: its function, the namespace a scoped one needs active, the module that adds it
/// (`usize::MAX` for a builtin one), and whether its module's exported `.olean` has it.
type Entry = (u32, Option<String>, usize, bool);

/// The attribute tables a kind is looked up in.
#[derive(Clone, Copy)]
enum Table {
    Macros,
    Commands,
    Terms,
    Tactics,
}

/// An attribute the dependencies register.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AttrKind {
    /// A simp set's (`register_simp_attr`).
    Simp,
    Other,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum AttrTime {
    AfterTypeChecking,
    AfterCompilation,
    BeforeElaboration,
}

/// State and exception from an interpreted tactic handler.
struct TacticOut {
    goals: Goals,
    result: R<()>,
}

/// An internal Lean exception whose payload is carried back to an enclosing Lean handler.
#[derive(Clone)]
pub struct InternalException {
    value: env::State,
    pub(crate) name: String,
}

impl InternalException {
    /// Lean's `Exception.isInterrupt` (`exceptionInfo` names `interruptExceptionId` so).
    pub(crate) fn is_interrupt(&self) -> bool { self.name == "internal exception interrupt" }
}

impl std::fmt::Debug for InternalException {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str(&self.name) }
}

/// The entries of a `KeyedDeclsAttribute` (a `ScopedEnvExtension` of `OLeanEntry { key, declName }`:
/// `Entry.global e` or `Entry.scoped ns e`), over all modules in import order: the declaration, and the
/// namespace a scoped one needs active.
fn keyed_entries<H: Host>(rt: &mut Rt<H>, im: &mut Images, ext: &str) -> FxHashMap<NameKey, Vec<Entry>> {
    let mut t: FxHashMap<NameKey, Vec<Entry>> = FxHashMap::default();
    for &(i, [public, private]) in im.extension_entries(ext).unwrap_or_else(|e| panic!("{e}")) {
        let mut exported = rustc_hash::FxHashSet::default();
        if !public.is_null() {
            let es = public;
            for k in 0..unsafe { array_size(es) } {
                let e = unsafe { array_get(es, k) };
                let a = unsafe { if tag(e) == 0 { ctor_get(e, 0) } else { ctor_get(e, 1) } };
                exported.insert((NameKey(unsafe { ctor_get(a, 0) }), NameKey(unsafe { ctor_get(a, 1) })));
            }
        }
        if !private.is_null() {
            let es = private;
            for k in 0..unsafe { array_size(es) } {
                let e = unsafe { array_get(es, k) };
                let (ns, a) = unsafe { if tag(e) == 0 { (None, ctor_get(e, 0)) } else { (Some(name_string(ctor_get(e, 0))), ctor_get(e, 1)) } };
                let (key, decl) = unsafe { (ctor_get(a, 0), ctor_get(a, 1)) };
                let f = rt.fun_id(decl);
                let x = exported.contains(&(NameKey(key), NameKey(decl)));
                t.entry(NameKey(key)).or_default().push((f, ns, i, x));
            }
        }
    }
    t
}

/// The `LeapMeta.lean` this binary was compiled with.
const LEAP_META_SOURCE: &str = include_str!("../../lean-meta/LeapMeta.lean");

fn fun<H: Host>(rt: &mut Rt<H>, n: &str) -> u32 {
    let mut name = bx(0);
    for part in n.split('.') {
        name = match part.parse::<usize>() {
            Ok(k) => lean_rt::name::mk_name_num(name, k),
            Err(_) => lean_rt::name::mk_name_str(name, part),
        };
    }
    let f = rt.find(name).unwrap_or_else(|| panic!("meta layer: no function {n}"));
    dec(name);
    assert!(rt.fns[f as usize].head.is_some(), "meta layer: no IR for {n}");
    f
}

/// Lean's interpreter uses the boxed entry point for function values that require one.
fn boxed_function<C: Core>(rt: &mut Rt<MetaHost<C>>, f: u32) -> lean_rt::interp::R<u32> {
    if rt.fns[f as usize].head.is_none() {
        <MetaHost<C> as Host>::resolve(rt, f)?;
    }
    let head = rt.fns[f as usize].head.as_ref()
        .ok_or_else(|| Trap(format!("closure of {} without a declaration", rt.name_of(f))))?;
    let scalar = |t: &lean_rt::ir::Ty| matches!(t, lean_rt::ir::Ty::Float | lean_rt::ir::Ty::Float32
        | lean_rt::ir::Ty::U8 | lean_rt::ir::Ty::U16 | lean_rt::ir::Ty::U32 | lean_rt::ir::Ty::U64 | lean_rt::ir::Ty::USize);
    // `LCNF.requiresBoxedVersion`, including Lean's closureMaxArgs (lean.h).
    let needs_boxed = head.params.len() > 16 || (!head.params.is_empty() && (scalar(&head.ret) || head.is_extern()
        || head.params.iter().any(|p| p.borrow || scalar(&p.ty) || p.ty == lean_rt::ir::Ty::Void)));
    if !needs_boxed {
        return Ok(f);
    }
    let name = rt.fns[f as usize].name;
    inc(name);
    let boxed = env::State(lean_rt::name::mk_name_str(name, "_boxed"));
    let g = match rt.find(boxed.0) {
        Some(g) if rt.fns[g as usize].head.is_some() => Some(g),
        _ => {
            mark_persistent(boxed.0);
            let g = rt.fun_id(boxed.0);
            <MetaHost<C> as Host>::resolve(rt, g)?.then_some(g)
        }
    };
    Ok(g.unwrap_or(f))
}

/// A function value has the boxed, consuming ABI used by Lean's closure applications.
fn closure<C: Core>(rt: &mut Rt<MetaHost<C>>, f: u32) -> lean_rt::interp::R<O> {
    let f = boxed_function(rt, f)?;
    let arity = rt.arity(f).ok_or_else(|| Trap(format!("closure of {} without a declaration", rt.name_of(f))))?;
    Ok(unsafe { alloc_closure(f as usize, arity as u16, 0) })
}

const REGION_HEADER_MAGIC: &[u8; 8] = b"LREGHDR1";
const REGION_HEADER_HEADER_LEN: usize = 8 + 32 + 32;
const REGION_HEADER_RECORD_LEN: usize = 32 + 6 * 8;
const REGION_HEADER_MAX_ENTRIES: usize = 65_536;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CachedSectionMeta {
    base: usize,
    root_rel: usize,
    parts_rel: [usize; 4],
}

#[derive(Default)]
struct RegionHeaderCache {
    entries: FxHashMap<[u8; 32], CachedSectionMeta>,
    dirty: bool,
}

impl RegionHeaderCache {
    fn version_hash() -> [u8; 32] {
        *blake3::hash(lean_rt::region::lean_version().as_bytes()).as_bytes()
    }

    fn decode_into(raw: &[u8], out: &mut FxHashMap<[u8; 32], CachedSectionMeta>) {
        if raw.len() < REGION_HEADER_HEADER_LEN { return; }
        let (hdr, payload) = raw.split_at(REGION_HEADER_HEADER_LEN);
        if &hdr[..8] != REGION_HEADER_MAGIC
            || &hdr[8..40] != &Self::version_hash()
            || &hdr[40..72] != blake3::hash(payload).as_bytes()
            || payload.len() % REGION_HEADER_RECORD_LEN != 0
        {
            return;
        }
        for rec in payload.chunks_exact(REGION_HEADER_RECORD_LEN) {
            if out.len() >= REGION_HEADER_MAX_ENTRIES { break; }
            let hash: [u8; 32] = rec[..32].try_into().unwrap();
            let word = |i: usize| u64::from_le_bytes(rec[32 + i * 8..40 + i * 8].try_into().unwrap()) as usize;
            let meta = CachedSectionMeta {
                base: word(0),
                root_rel: word(1),
                parts_rel: [word(2), word(3), word(4), word(5)],
            };
            out.entry(hash).or_insert(meta);
        }
    }

    fn encode(entries: &FxHashMap<[u8; 32], CachedSectionMeta>) -> Vec<u8> {
        let mut payload = Vec::with_capacity(entries.len() * REGION_HEADER_RECORD_LEN);
        for (hash, meta) in entries {
            payload.extend_from_slice(hash);
            for w in [meta.base, meta.root_rel, meta.parts_rel[0], meta.parts_rel[1], meta.parts_rel[2], meta.parts_rel[3]] {
                payload.extend_from_slice(&(w as u64).to_le_bytes());
            }
        }
        let mut out = Vec::with_capacity(REGION_HEADER_HEADER_LEN + payload.len());
        out.extend_from_slice(REGION_HEADER_MAGIC);
        out.extend_from_slice(&Self::version_hash());
        out.extend_from_slice(blake3::hash(&payload).as_bytes());
        out.extend_from_slice(&payload);
        out
    }

    fn cache_path() -> std::path::PathBuf {
        cache_dir().join("startup").join("region-headers.bin")
    }

    fn load() -> Self {
        let mut entries = FxHashMap::default();
        if let Ok(raw) = std::fs::read(Self::cache_path()) {
            Self::decode_into(&raw, &mut entries);
        }
        if let Some(tc) = std::env::var_os("LEAP_TOOLCHAIN") {
            let tc_path = std::path::PathBuf::from(tc).join("startup").join("region-headers.bin");
            if let Ok(raw) = std::fs::read(tc_path) {
                Self::decode_into(&raw, &mut entries);
            }
        }
        Self { entries, dirty: false }
    }

    fn save(&mut self) {
        if !self.dirty { return; }
        self.dirty = false;
        let path = Self::cache_path();
        if let Some(parent) = path.parent()
            && std::fs::create_dir_all(parent).is_err()
        {
            return;
        }
        // Merge any entries written concurrently by other processes before replacing.
        let mut merged = self.entries.clone();
        if let Ok(raw) = std::fs::read(&path) {
            Self::decode_into(&raw, &mut merged);
        }
        let bytes = Self::encode(&merged);
        let tmp = path.with_extension(format!("{}.tmp", std::process::id()));
        if std::fs::write(&tmp, &bytes).is_ok() && std::fs::rename(&tmp, &path).is_ok() {
            return;
        }
        let _ = std::fs::remove_file(&tmp);
    }
}

thread_local! {
    static REGION_HEADERS: std::cell::RefCell<Option<RegionHeaderCache>> = const { std::cell::RefCell::new(None) };
}

fn with_region_headers<R>(f: impl FnOnce(&mut RegionHeaderCache) -> R) -> R {
    REGION_HEADERS.with(|cell| {
        let mut guard = cell.borrow_mut();
        f(guard.get_or_insert_with(RegionHeaderCache::load))
    })
}

fn cached_region_header(hash: &[u8; 32]) -> Option<CachedSectionMeta> {
    with_region_headers(|cache| cache.entries.get(hash).copied())
}

fn record_region_header(hash: [u8; 32], meta: CachedSectionMeta) {
    with_region_headers(|cache| {
        if cache.entries.get(&hash) != Some(&meta) && cache.entries.len() < REGION_HEADER_MAX_ENTRIES {
            cache.entries.insert(hash, meta);
            cache.dirty = true;
        }
    });
}

fn save_region_headers() {
    with_region_headers(RegionHeaderCache::save);
}

/// Prefault header + root pages of uncached reachable artifact `Section::Entries` and `Section::Ir` in parallel
/// before `Images::imported` opens and maps them sequentially.
fn prefault_artifact_headers(roots: &[String]) {
    use std::os::unix::fs::FileExt;
    let toolchain = toolchain_set();
    let complete = toolchain.as_ref().is_some_and(|t| t.contains_key("LeapMeta"));
    let items: Vec<(std::path::PathBuf, Option<(u64, usize)>, Option<(u64, usize)>)> = DEPENDENCY_IMAGES.with(|deps| {
        let deps = deps.borrow();
        let mut seen = rustc_hash::FxHashSet::default();
        let mut stack: Vec<String> = roots.to_vec();
        let mut out = Vec::new();
        while let Some(name) = stack.pop() {
            if !seen.insert(name.clone()) { continue; }
            let d = deps.get(&name).or_else(|| toolchain.as_ref().and_then(|t| t.get(&name)));
            let Some(d) = d else { continue };
            for imp in &d.header.direct {
                if !seen.contains(&imp.module) {
                    stack.push(imp.module.clone());
                }
            }
            let entries = d.directory.place(crate::artifact::Section::Entries).ok().and_then(|(o, l, h)| {
                let hit = cached_region_header(&h).is_some_and(|c| c.parts_rel[0] != 0 && c.parts_rel[1] != 0 && c.parts_rel[2] != 0);
                (!hit).then_some((o as u64, l))
            });
            let want_ir = complete || toolchain.as_ref().is_some_and(|t| t.contains_key(&name)) || !toolchain_module(&name);
            let ir = (want_ir && d.directory.has_section(crate::artifact::Section::Ir))
                .then(|| d.directory.place(crate::artifact::Section::Ir).ok().and_then(|(o, l, h)| {
                    cached_region_header(&h).is_none().then_some((o as u64, l))
                }))
                .flatten();
            if entries.is_some() || ir.is_some() {
                out.push((d.path.clone(), entries, ir));
            }
        }
        out
    });
    if items.len() < 32 { return; }
    crate::build::par::map(&items, |(path, entries, ir)| {
        let Ok(f) = std::fs::File::open(path) else { return };
        let mut buf = [0u8; 4096];
        if let Some((off, len)) = *entries {
            lean_rt::region::advise_random(&f, off as usize, len);
            let head = len.min(4096);
            let _ = f.read_at(&mut buf[..head], off);
            if len > 4096 {
                // Compacted regions are written post-order, so the root object sits at the tail of the section.
                let tail_len = (len - 4096).min(4096);
                let _ = f.read_at(&mut buf[..tail_len], off + (len - tail_len) as u64);
            }
        }
        if let Some((off, len)) = *ir {
            lean_rt::region::advise_random(&f, off as usize, len);
            let head = len.min(4096);
            let _ = f.read_at(&mut buf[..head], off);
        }
    });
}

/// The images of the requested modules, `LeapMeta` and their imports, found on the Lean path.
fn load_images(path: &str, mut names: Vec<String>) -> Images {
    names.push("LeapMeta".to_string());
    prefault_artifact_headers(&names);
    let roots: Vec<O> = names.iter().map(|n| mk_name(n)).collect();
    let images = image_index::imported(path.split(':').map(Into::into).collect(), &roots, &mut artifact_image);
    save_region_headers();
    images
}

/// Load the runtime's code and register its host functions before running Lean's initializers.
fn load_rt<C: Core>(images: Images, shared: Option<lean_rt::interp::SharedImports<MetaHost<C>>>) -> (Rt<MetaHost<C>>, Images) {
    let host = MetaHost {
        elab: lend::ElabSlot::empty(),
        stage0: STAGE0.get(),
        console_to_process: false,
        names: Default::default(),
        native_names: Default::default(),
        persistent_name_memo: vec![(0, crate::name::Name::ANON); 1 << syntax::NAME_MEMO_BITS].into_boxed_slice(),
        name_memo: vec![(0, crate::name::Name::ANON); 1 << syntax::NAME_MEMO_BITS].into_boxed_slice(),
        ident_raws: vec![(0, std::ptr::null_mut()); 1 << syntax::NAME_MEMO_BITS].into_boxed_slice(),
        source: { let s = mk_string(""); mark_persistent(s); s },
        diagnostic_file: env::State(bx(0)),
        info_fns: info::Fns::default(),
        term_fns: None,
        info_epoch: 0,
        info_conv: None,
        frozen_mctxs: Default::default(),
        info_projection: None,
        info_history: Default::default(),
        completion_index: None,
        deprecated_args: FxHashMap::default(),
        info_lasting_exprs: FxHashMap::default(),
        linter_instructions: [0; 2],
        linter_time: [std::time::Duration::ZERO; 2],
        macros: FxHashMap::default(),
        macro_extension: None,
        macro_state: None,
        do_builtins: None,
        core_macro_kinds: rustc_hash::FxHashSet::default(),
        tactics: FxHashMap::default(),
        commands: FxHashMap::default(),
        terms: FxHashMap::default(),
        core_modules: Default::default(),
        core_tactics: Vec::new(),
        core_depth: 0,
        hs: handles::Handles::default(),
        sync: state::Sync::new(state::Fns::default()),
        fns: HostFns::default(),
        exts: env::Exts::bootstrapping(),
        reducibility: boundary::Reducibility::default(),
        runs: 0,
        run_lmvar_counts: Vec::new(),
        im: Images::new(Vec::new()),
        simp_counts: simp::Counts::default(),
        simp_runs: Vec::new(),
        simprocs_cache: Default::default(),
        simp_congr_cache: None,
        grind_simprocs: grind::Simprocs::default(),
        sync_instr: 0,
        core_state: Default::default(),
        overlays: Default::default(),
        realizing: Vec::new(),
        command: false,
        command_aux: 0,
        record_exts: None,
        adds_native: None,
        tasks: Vec::new(),
        realization_snapshots: FxHashMap::default(),
        eval_envs: Vec::new(),
        eval_envs_held: Vec::new(),
        term_states: Default::default(),
        macro_stacks: Default::default(),
        unfold_failure: None,
        fresh_marks: Vec::new(),
        message_scope: None,
        formatting_message: false,
        thrown_environment: None,
        forward_depth: 0,
        forwarded_parser_entries: Vec::new(),
        file_setup: None,
        options_memo: FxHashMap::default(),
        native_lib: None,
        native_stale: Vec::new(),
        pending_inits: FxHashMap::default(),
        pending_at_start: 0,
        frame_options: Vec::new(),
        keyed_configs: FxHashMap::default(),
        section_vars: None,
        outer_scopes: None,
        scope_frame: None,
        macro_methods: [0; 5],
        expanded_macro_decls: Vec::new(),
        parsing: parser::Parsing::default(),
        parsing_fns: parser::Fns::default(),
        lean_parsers: Vec::new(),
    };
    let setup = |rt: &mut Rt<MetaHost<C>>| {
        rt.over("leap.macro.expandMacro?", m_expand_macro::<C>, Own::Decl);
        rt.over("leap.macro.getCurrNamespace", m_curr_namespace::<C>, Own::Decl);
        rt.over("leap.macro.hasDecl", m_has_decl::<C>, Own::Decl);
        rt.over("leap.macro.resolveNamespace", m_resolve_namespace::<C>, Own::Decl);
        rt.over("leap.macro.resolveGlobalName", m_resolve_global_name::<C>, Own::Decl);
        boundary::register(rt);
        discr_tree::register(rt);
        externs::register(rt);
        simp::register(rt);
        env::register(rt);
        lean_rt::prims::json::register(rt);
        fun_ind::register(rt);
        reserved::register(rt);
        lcnf::register(rt);
        config::register(rt);
        info::register(rt);
        options::register(rt);
        syntax::register(rt);
        instances::register(rt);
        lsp_server::register(rt);
        grind::register(rt);
        parser::register(rt);
        trie::register(rt);
    };
    match shared {
        Some(shared) => lean_rt::load::load_shared(host, images, shared, setup),
        None => {
            // A running program's own import closure registers first: its names are the program's.
            let first = if running_program() {
                initialized_at_start(&images, STARTUP_ROOTS.with(|c| c.borrow().clone()).as_deref())
            } else { Vec::new() };
            lean_rt::load::load(host, images, &first, setup)
        }
            .unwrap_or_else(|e| panic!("loading the meta layer: {e}")),
    }
}

enum RuntimeInitialization<C: Core> {
    Run,
    Reuse(lean_rt::interp::InitializedConstants, lean_rt::interp::SharedImports<MetaHost<C>>),
}

impl<C: Core> Meta<C> {
    fn load() -> Option<Box<Meta<C>>> {
        let path = runtime_search_path()?;
        let given = IMPORTS.with(|i| i.borrow().clone());
        let names: Vec<String> = match &given {
            Some(ns) => ns.clone(),
            None => {
                let imports = std::env::var("LEAP_LEAN_IMPORTS").ok()?;
                std::fs::read_to_string(&imports).unwrap_or_else(|e| panic!("{imports}: {e}")).lines().filter(|l| !l.is_empty()).map(String::from).collect()
            }
        };
        let t0 = std::time::Instant::now();
        let images = load_images(&path, names);
        if std::env::var_os("LEAP_LOG_STARTUP").is_some() {
            eprintln!("  meta.load_images: {} ms ({} modules)", t0.elapsed().as_millis(), images.modules().len());
        }
        Some(Self::from_images(&path, images))
    }

    fn from_images(path: &str, images: Images) -> Box<Self> {
        Self::from_images_with_initialization(path, images, RuntimeInitialization::Run)
    }

    fn from_initialized_images(path: &str, images: Images, initialized: lean_rt::interp::InitializedConstants,
        shared: lean_rt::interp::SharedImports<MetaHost<C>>) -> Box<Self> {
        Self::from_images_with_initialization(path, images, RuntimeInitialization::Reuse(initialized, shared))
    }

    fn from_images_with_initialization(
        path: &str, images: Images, initialization: RuntimeInitialization<C>,
    ) -> Box<Self> {
        let log_startup = std::env::var_os("LEAP_LOG_STARTUP").is_some();
        let mut t_phase = std::time::Instant::now();
        let mut log_meta = |label: &str| {
            if log_startup {
                eprintln!("  meta.{label}: {} ms", t_phase.elapsed().as_millis());
            }
            t_phase = std::time::Instant::now();
        };
        let run_initializers = matches!(&initialization, RuntimeInitialization::Run);
        let (mut rt, mut im, initialized) = match initialization {
            RuntimeInitialization::Run => {
                let (rt, im) = load_rt::<C>(images, None);
                (rt, im, None)
            }
            RuntimeInitialization::Reuse(initialized, shared) => {
                let (rt, im) = load_rt::<C>(images, Some(shared));
                (rt, im, Some(initialized))
            }
        };
        log_meta("load_rt");
        image_index::release_ir_pages(&im);
        alias_stock_names(&mut rt, path);
        log_meta("release_ir_pages");
        if let Some(initialized) = initialized {
            rt.install_initialized_constants(initialized);
        }
        // Code prepared ahead of time, by content in this machine's cache: native code compiled from the IR of the
        // closure's modules (`lean-native`), and the interpreter's prepared code for the rest.
        let cache = cache_dir();
        std::fs::create_dir_all(&cache).unwrap_or_else(|e| panic!("{}: {e}", cache.display()));
        let mut hashes = lean_rt::native::HashCache::open(cache.join("image-hashes"));
        // Hashing an image is once per file on a machine (`image-hashes`), uncharged as compiling native code is.
        // An artifact image's IR is its artifact's, which its hash names.
        let hashed: Vec<[u8; 32]> = crate::instr::uncharged(|| im.modules().iter().map(|m| {
            artifact_ir_hash(&lean_rt::name::name_string(m.name))
                .unwrap_or_else(|| hashes.hash(&m.path).unwrap_or_else(|e| panic!("{}: {e}", m.path.display())))
        }).collect());
        hashes.save();
        let prepared: Vec<_> = im.modules().iter().zip(hashed).map(|(m, hash)| lean_rt::prepared::PreparedImage {
            name: name_string(m.name), begin: m.ir.begin, size: m.ir.size, hash,
        }).collect();
        log_meta("image_hashes");
        let mode = native_mode();
        if mode != NativeMode::Off {
            // The toolchain's library compiles Lean's own modules and the meta layer's, as stock ships its own compiled;
            // the dependencies' code and the build's own run interpreted, as in stock.
            let lib = crate::instr::uncharged(|| toolchain_library(path, &mut hashes, mode == NativeMode::Profile));
            hashes.save();
            let images: FxHashMap<NameKey, lean_rt::native::Image> = im.modules().iter().zip(&prepared).map(|(m, p)| {
                (NameKey(m.name), lean_rt::native::Image { hash: p.hash, begin: p.begin })
            }).collect();
            let mut image = |n: Ref<lean_rt::views::Name>| images.get(&NameKey(n.raw())).map(|p| lean_rt::native::ModuleSource::Image(lean_rt::native::Image { hash: p.hash, begin: p.begin }));
            let before = lean_rt::native::resident();
            let loaded = rt.load_native(&lib, &mut image).unwrap_or_else(|e| panic!("native code: {e}"));
            if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
                eprintln!("[native] {} modules, {} functions, resident +{} MB at load (+{} MB mapping the library); {} stale: {}", loaded.modules, loaded.functions,
                    lean_rt::native::resident().saturating_sub(before) >> 20, loaded.resident_open >> 20, loaded.stale.len(), loaded.stale.join(" "));
            }
            rt.host.native_lib = Some(lib);
            rt.host.native_stale = loaded.stale;
            for (i, m) in im.modules().iter().enumerate() {
                let module = name_string(m.name);
                if !precompiled::stock_precompiled(&m.path, &module) { continue; }
                if let (Some(decls), Some(image)) = (lean_rt::images::Images::entries(m.ir.root, "Lean.IR.declMapExt"), images.get(&NameKey(m.name))) {
                    let content = image.hash;
                    // The private part's entries: its private declarations' exports with the others'.
                    let private = im.olean(i).unwrap_or_else(|e| panic!("{module}'s .olean: {e}"))[2].root;
                    let exports = precompiled::exports(lean_rt::images::Images::entries(private, "Lean.exportAttr"));
                    precompiled::install(&mut rt, &module, unsafe { Ref::from_raw(m.name).cast() }, unsafe { Ref::from_raw(decls).cast() }, &exports, content);
                }
            }
        }
        log_meta("load_native");
        rt.open_prepared(cache.join("prepared"), prepared);
        rt.host.macros = keyed_entries(&mut rt, &mut im, "Lean.Elab.macroAttribute");
        rt.host.tactics = keyed_entries(&mut rt, &mut im, "Lean.Elab.Tactic.tacticElabAttribute");
        rt.host.commands = keyed_entries(&mut rt, &mut im, "Lean.Elab.Command.commandElabAttribute");
        rt.host.terms = keyed_entries(&mut rt, &mut im, "Lean.Elab.Term.termElabAttribute");
        log_meta("keyed_entries");
        rt.host.core_modules = (im.modules().iter().enumerate())
            .filter(|(_, m)| core_module(&name_string(m.name)))
            .map(|(i, _)| i)
            .collect();
        TERM_ELAB_KINDS.with(|t| {
            let core = &rt.host.core_modules;
            t.borrow_mut().extend(rt.host.terms.iter().filter(|(_, es)| es.iter().any(|e| e.2 != usize::MAX && !core.contains(&e.2))).map(|(k, _)| name_string(k.0)));
        });
        TERM_ELAB_KIND_CACHE.with(|c| c.borrow_mut().clear());
        rt.host.im = im;
        rt.host.macro_methods = ["expandMacro?", "getCurrNamespace", "hasDecl", "resolveNamespace", "resolveGlobalName"].map(|m| rt.fun_id(mk_name(&format!("leap.macro.{m}"))));
        let ectors = ["bvar", "fvar", "mvar", "sort", "const", "app", "lam", "forallE", "letE", "lit", "mdata", "proj"];
        for (i, c) in ectors.iter().enumerate() {
            rt.host.hs.expr_ctor[i] = fun(&mut rt, &format!("Lean.Expr.{c}._override"));
        }
        for (i, c) in ["zero", "succ", "max", "imax", "param", "mvar"].iter().enumerate() {
            rt.host.hs.level_ctor[i] = fun(&mut rt, &format!("Lean.Level.{c}._override"));
        }
        // The `LeapMeta` build must be of the `LeapMeta.lean` this binary was compiled with.
        let built = fun(&mut rt, "Leap.sourceText");
        let text = rt.call(built, &[]).unwrap_or_else(|t| panic!("meta layer: Leap.sourceText: {}", t.0)) as O;
        if unsafe { str_ref(text) } != LEAP_META_SOURCE {
            panic!("meta layer: the LeapMeta build on LEAP_LEAN_PATH is not of this binary's LeapMeta.lean: run `lake build` in the lean-meta directory of the tree the binary was built from, and put that build on LEAP_LEAN_PATH");
        }
        rt.host.hs.level_data_fn = fun(&mut rt, "Lean.Level.data._override");
        rt.host.parsing_fns = parser::fns(&mut rt);
        rt.host.sync.f = state::Fns {
            add_mvar_decl: fun(&mut rt, "Lean.MetavarContext.addExprMVarDecl"),
            assign: fun(&mut rt, "Lean.assignExp"),
            mk_local_decl: fun(&mut rt, "Lean.LocalContext.mkLocalDecl"),
            mk_let_decl: fun(&mut rt, "Lean.LocalContext.mkLetDecl"),
            mk_aux_decl: fun(&mut rt, "Lean.LocalContext.mkAuxDecl"),
            lctx_empty: fun(&mut rt, "Lean.LocalContext.empty"),
            mctx_empty: {
                let f = fun(&mut rt, "Lean.instInhabitedMetavarContext");
                let empty = rt.call(f, &[]).unwrap_or_else(|t| panic!("meta layer: the empty MetavarContext: {}", t.0)) as O;
                mark_persistent(empty);
                Some(unsafe { Ref::from_raw(empty).cast() })
            },
            phm_insert: fun(&mut rt, "Lean.PersistentHashMap.insert"),
            add_lmvar_decl: fun(&mut rt, "Lean.MetavarContext.addLevelMVarDecl"),
            assign_level: fun(&mut rt, "Lean.assignLevelMVarExp"),
            beq_mvar: fun(&mut rt, "Lean.instBEqMVarId"),
            hash_mvar: fun(&mut rt, "Lean.instHashableMVarId"),
        };
        rt.host.info_fns = info::Fns::resolve(&mut rt);
        rt.host.term_fns = Some(terms::Fns::resolve(&mut rt));
        rt.host.fns = HostFns { run_tactic: fun(&mut rt, "Leap.runTactic"), run_term: fun(&mut rt, "Leap.runTerm"), run_command: fun(&mut rt, "Leap.runCommand"), deriving_command: fun(&mut rt, "Leap.derivingCommand._boxed"), deriving_handlers_are_toolchain: fun(&mut rt, "Leap.derivingHandlersAreToolchain"), def_deriving_command: fun(&mut rt, "Leap.defDerivingCommand._boxed"), compile_command: fun(&mut rt, "Leap.compileCommand._boxed"), simprocs_array: fun(&mut rt, "Leap.simprocsArray"), is_simproc_decl: fun(&mut rt, "Leap.isSimprocDecl"), aux_lemma_cache: ["Lean.Meta.auxLemmasExt", "Leap.cachedAuxLemma"].map(|n| fun(&mut rt, n)), simp_callback_env: fun(&mut rt, "Leap.simpCallbackEnv"), find_ir_decl: fun(&mut rt, "_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.findInterpDecl"), ir_uses: fun(&mut rt, "Leap.irUses"), export_ir_entries: fun(&mut rt, "_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.exportIREntries"), attribute_kind: fun(&mut rt, "Leap.attributeKind"), run_attribute: fun(&mut rt, "Leap.runAttribute"), run_erase_attribute: fun(&mut rt, "Leap.runEraseAttribute"), new_records: fun(&mut rt, "Leap.newRecords"), record_extensions: fun(&mut rt, "Leap.recordExtensions"), decoded_extensions: fun(&mut rt, "Leap.decodedExtensions"), mk_stuck_exception: fun(&mut rt, "Leap.mkStuckException"), options_empty: fun(&mut rt, "Lean.Options.empty"), changed_native_options: fun(&mut rt, "Leap.changedNativeOptions"), core_options: fun(&mut rt, "Leap.coreOptions"), phm_empty: fun(&mut rt, "Lean.PersistentHashMap.empty"), pexts_ref: fun(&mut rt, "Lean.persistentEnvExtensionsRef"), run_module_inits: fun(&mut rt, "Leap.runModuleInits"), set_file: fun(&mut rt, "Leap.setFile"), keyed_decls: fun(&mut rt, "Leap.keyedDecls"), cbv_data: fun(&mut rt, "Leap.cbvData"), exception_info: fun(&mut rt, "Leap.exceptionInfo"), messages: messages::Functions::load(&mut rt), scope_ops: fun(&mut rt, "Leap.scopeOps"), scoped_exts_ref: fun(&mut rt, "Lean.scopedEnvExtensionsRef"), parser_entries_command: fun(&mut rt, "Leap.parserEntriesCommand._boxed"), forwarded_parser_entries_command: fun(&mut rt, "Leap.forwardedParserEntriesCommand._boxed"), attribute_application_time: fun(&mut rt, "Leap.attributeApplicationTime"), original_kind: fun(&mut rt, "Lean.getOriginalConstKind?"), io_error_to_string: fun(&mut rt, "IO.Error.toString"), config_set_transparency: fun(&mut rt, "Lean.Meta.ConfigWithKey.setTransparency"), log_kernel_exception: fun(&mut rt, "Leap.logKernelException"), compile_decls_in_place: fun(&mut rt, "Leap.compileDeclsInPlace"), realization_state: ["Leap.realizationState", "Leap.endRealizationState", "Leap.realizationSnapshot?", "Leap.replayRealizationSnapshot"].map(|n| fun(&mut rt, n)),
            realization_helpers: ["Leap.realizationContext?", "Leap.emptyRealizationContexts", "Lean.Environment.enableRealizationsForConst", "Leap.insertRealizationContext", "Leap.realizeValueIsolated", "Leap.realizationNativeOptions"].map(|n| fun(&mut rt, n)),
            simp_use_decls: fun(&mut rt, "Leap.simpUseDecls"),
            extra_mod_uses_name: fun(&mut rt, "Leap.extraModUsesName"),
            has_extra_mod_use: fun(&mut rt, "Leap.hasExtraModUse"),
            extra_mod_uses_in: fun(&mut rt, "Leap.extraModUsesIn"),
            extra_mod_uses_in_sync: fun(&mut rt, "Leap.extraModUsesInSync"),
            extra_mod_uses_of_decl: fun(&mut rt, "Leap.extraModUsesOfDecl"),
            unfold_queries: ["Lean.getReducibilityStatusCore", "Lean.Environment.getProjectionFnInfo?"].map(|n| fun(&mut rt, n)),
            discr: Some(discr_tree::Functions::resolve(&mut rt)),
            term_reader: Some(term_reader::Functions::resolve(&mut rt)),
            postponed: Some(postponed::Functions::resolve(&mut rt)),
            never_extract_attr: fun(&mut rt, "Lean.neverExtractAttr"),
            no_fallback_attr: fun(&mut rt, "Lean.Elab.Tactic.noFallbackAttr"),
            has_tag: fun(&mut rt, "Lean.TagAttribute.hasTag"),
           
            grind_root: fun(&mut rt, "Lean.Meta.Grind.Goal.getRoot?"),
            ematch: Some(grind::EMatchFunctions::resolve(&mut rt)),
            grind_simprocs: Some(grind::SimprocFunctions::resolve(&mut rt)),
        };
        // The functions the host calls through `lean_rt::calls`, each as its stub passes it.
        rt.resolve_calls().unwrap_or_else(|e| panic!("meta layer: {e}"));
        let unresolved = rt.unresolved_calls();
        assert!(unresolved.is_empty(), "meta layer: no functions {}", unresolved.join(", "));
        // `IO.appPath` locates toolchain programs such as `cadical` beside the executable: on a complete toolchain set
        // (no search path, `LEAP_TOOLCHAIN`), the set's `bin/lean`, beside its `bin/cadical`, as stock's installation
        // has them; on a search path, the installation it names.
        rt.io.app_path = if path.is_empty() {
            let set = std::env::var_os("LEAP_TOOLCHAIN").expect("the complete toolchain set");
            std::path::Path::new(&set).join("bin/lean").display().to_string()
        } else {
            path.split(':')
                .map(std::path::Path::new)
                .filter_map(|d| d.parent().and_then(|p| p.parent()).map(|p| p.join("bin/lean")))
                .find(|p| p.exists())
                .map(|p| p.to_string_lossy().into_owned())
                .unwrap_or_else(|| std::env::current_exe().expect("the toolchain executable").display().to_string())
        };
        if run_initializers {
            // The images of the startup roots' closure run their initializers now ([`STARTUP_ROOTS`]). The regular
            // ones of the others wait for an import that reaches them, their declarations uninitialized until then;
            // their builtin ones never run, as an executable's unlinked modules' do not: such a declaration is its
            // body's value, as in stock's interpreter.
            let runs = initialized_at_start(&rt.host.im, STARTUP_ROOTS.with(|c| c.borrow().clone()).as_deref());
            let origins = std::mem::take(&mut rt.init_origins);
            if !origins.is_empty() {
                assert_eq!(origins.len(), rt.init_order.len(), "an origin for each imported initializer");
                let order = std::mem::take(&mut rt.init_order);
                for (f, (image, regular)) in order.into_iter().zip(origins) {
                    if runs[image] {
                        rt.init_order.push(f);
                        continue;
                    }
                    let init = rt.inits.remove(&f);
                    if regular {
                        if let Some(init) = init { rt.uninitialized.insert(f, init); }
                        rt.host.pending_inits.entry(image).or_default().push(f);
                    }
                }
                rt.host.pending_at_start = rt.host.pending_inits.values().map(Vec::len).sum();
            }
            let t = std::time::Instant::now();
            let n = rt.init_order.len();
            let failed = rt.run_inits();
            if std::env::var_os("LEAP_TRACE_META").is_some() || std::env::var_os("LEAP_VERBOSE").is_some() {
                eprintln!("meta layer: ran {n} initializers in {:?}, {} failed", t.elapsed(), failed.len());
                for f in &failed {
                    eprintln!("[init] failed: {f}");
                }
            }
            let initialized_modules: Vec<_> = rt.host.im.modules().iter().enumerate().filter(|&(i, _)| runs[i]).map(|(_, m)| {
                inc(m.name);
                m.name
            }).collect();
            let initialized_modules = env::State(lean_rt::prims::array::mk_array(&initialized_modules));
            let f = fun(&mut rt, "Leap.initRuntime");
            let out = rt.call_borrowing(f, &[initialized_modules.0 as u64, bx(0) as u64])
                .unwrap_or_else(|t| panic!("meta layer: Leap.initRuntime: {}", t.0)) as O;
            dec(env::est_value(&mut rt, out, "the import runtime").unwrap_or_else(|t| panic!("meta layer: {}", t.0)));
        }
        log_meta("resolve_and_inits");
        if file_build() {
            let f = fun(&mut rt, "Lean.Elab.macroAttribute");
            let attr = env::State(rt.call(f, &[]).expect("the macro attribute") as O);
            // KeyedDeclsAttribute.ext.ext.toEnvExtension.
            rt.host.macro_extension = Some(env::State::retain(unsafe { ctor_get(ctor_get(ctor_get(attr.0, 2), 1), 0) }));
        }
        let f = fun(&mut rt, "Leap.doElemBuiltinTable");
        let builtins = rt.call_borrowing(f, &[bx(0) as u64]).expect("builtin do elaborator table") as O;
        rt.host.do_builtins = Some(env::State(env::est_value(&mut rt, builtins, "builtin do elaborators")
            .expect("builtin do elaborators")));
        for (attr, table) in [("Lean.Elab.macroAttribute", Table::Macros), ("Lean.Elab.Tactic.tacticElabAttribute", Table::Tactics),
            ("Lean.Elab.Command.commandElabAttribute", Table::Commands), ("Lean.Elab.Term.termElabAttribute", Table::Terms)]
        {
            let es = builtin_entries(&mut rt, attr);
            let t = match table {
                Table::Macros => &mut rt.host.macros,
                Table::Tactics => &mut rt.host.tactics,
                Table::Commands => &mut rt.host.commands,
                Table::Terms => &mut rt.host.terms,
            };
            // Lean's table lists entries added later first, the builtin ones last; ours is in the opposite order.
            for (k, f) in es {
                let v = t.entry(k).or_default();
                if !v.iter().any(|&(g, _, _, _)| g == f) {
                    v.insert(0, (f, None, usize::MAX, true));
                }
            }
        }
        rt.trace = std::env::var_os("LEAP_TRACE_META_IR").is_some();
        rt.check_ownership = std::env::var_os("LEAP_CHECK_OWNERSHIP").is_some();
        rt.trace_frames = std::env::var_os("LEAP_TRACE_META").is_some();
        if std::env::var_os("LEAP_PROFILE_META").is_some() {
            rt.profile = Some(lean_rt::interp::Profile::new(256, crate::instr::raw));
            meters::enable();
        }
        if std::env::var_os("LEAP_PROFILE_BUILD").is_some() {
            // The meter reads the instruction counter at every switch between IR and host code, a system call each.
            if file_build() { rt.meter = Some(lean_rt::interp::RunMeter::new(crate::instr::raw)); }
            rt.categories = Some(lean_rt::interp::CategoryProfile::new(crate::instr::raw));
        }
        rt.host.diagnostic_file = messages::initial_file(&mut rt)
            .unwrap_or_else(|t| panic!("meta layer: {}", t.0));
        rt.host.exts.finish_bootstrap();
        let m = Box::new(Meta { rt });
        m.rt.install_segv_handler();
        m
    }

    /// `Macro.Context` for a macro expansion at `stx`.
    fn macro_context(&mut self, stx: O, scope: usize) -> O {
        unsafe {
            let methods = alloc_ctor(0, 5, 0);
            for (i, &f) in self.rt.host.macro_methods.iter().enumerate() {
                let arity = if i == 1 { 2 } else { 3 };
                ctor_set(methods, i, alloc_closure(f as usize, arity, 0));
            }
            let module = self.rt.elab().module;
            let qctx = crate::elab::hygiene::quot_context(&mut self.rt.elab().m.st().names, module);
            let ctx = alloc_ctor(0, 6, 0);
            ctor_set(ctx, 0, methods);
            ctor_set(ctx, 1, syntax::lean_name(&mut self.rt.host, qctx));
            ctor_set(ctx, 2, bx(scope));
            ctor_set(ctx, 3, bx(0));
            ctor_set(ctx, 4, bx(512));
            ctor_set(ctx, 5, stx);
            ctx
        }
    }

    fn macro_state(&mut self, next_scope: usize) -> O {
        unsafe {
            let s = alloc_ctor(0, 3, 0);
            ctor_set(s, 0, bx(next_scope));
            ctor_set(s, 1, bx(0));
            ctor_set(s, 2, bx(0));
            s
        }
    }

    /// The entries of `table` for `kind` whose scope is active, newest first.
    /// The declaration of the function `f`, from its Lean name's components (its text may not parse back).
    pub(super) fn decl_name(&mut self, f: u32) -> crate::name::Name {
        let o = self.rt.fns[f as usize].name;
        syntax::native_name(&mut self.rt.host, o)
    }

    fn applicable(&mut self, which: Table, table: &FxHashMap<NameKey, Vec<Entry>>, kind: NameKey) -> Vec<u32> {
        let mut fs = self.build_entries(which, kind, table.get(&kind).map_or(&[][..], |es| es.as_slice()));
        let Some(es) = table.get(&kind) else { return fs };
        let e = self.rt.elab();
        let active: Vec<String> = e.scope.active.iter().map(|n| e.m.st_ref().names.display(*n)).collect();
        let visible = &self.rt.host.exts.visible;
        let build_entries = fs.len();
        for (f, ns, module, exported) in es.iter().rev() {
            if ns.as_ref().is_some_and(|ns| !active.contains(ns)) {
                continue;
            }
            if *module == usize::MAX {
                // Rebuilding a builtin's module can also put its registration in the environment.
                // Its environment entry already occupies the applicable position.
                if fs[..build_entries].contains(f) {
                    continue;
                }
            } else if visible.as_ref().is_some_and(|v| !v.get(module).is_some_and(|&public| public || *exported)) {
                continue;
            }
            fs.push(*f);
        }
        fs
    }

    /// The entries of `which`'s attribute for syntax kind `kind` that the build's modules and the current one add, as
    /// Lean's environment of the current module has them (`Leap.keyedDecls`), the latest first: those naming a
    /// declaration of a build module the module sees, and those the dependencies' (`imported`) do not hold, whichever module declares the
    /// elaborator (a `local` attribute of the module's naming a dependency's, as `suppress_compilation` adds). They come
    /// after every dependency's.
    fn build_entries(&mut self, which: Table, kind: NameKey, imported: &[Entry]) -> Vec<u32> {
        if !file_build() {
            return Vec::new();
        }
        let rt = &mut self.rt;
        let module = rt.elab().module;
        let decls = env::environment(rt, module).and_then(|env| {
            rt.call(rt.host.fns.keyed_decls, &[env.argument(rt, rt.host.fns.keyed_decls, 0), bx(which as usize) as u64,
                env::borrowed_argument(rt, rt.host.fns.keyed_decls, 2, kind.0), bx(0) as u64])
                .and_then(|out| env::est_value(rt, out as O, "an attribute's entries"))
        }).unwrap_or_else(|Trap(t)| panic!("meta layer: keyedDecls: {t}"));
        let mut fs = Vec::new();
        for i in 0..unsafe { array_size(decls) } {
            let d = unsafe { array_get(decls, i) };
            // A build module's declaration the module does not see is not its: whether the build's process holds it
            // depends on which modules it restored before (the zygote's, for the module it forks).
            let build = env::is_build_constant(rt, d) && {
                let c = syntax::native_name(&mut rt.host, d);
                rt.elab().m.sees_name_in_view(c)
            };
            let f = rt.fun_id(d);
            if build || !imported.iter().any(|e| e.0 == f) {
                fs.push(f);
            }
        }
        dec(decls);
        fs
    }

    /// Expand `stx` (a Lean `Syntax`, consumed) with the first macro of its kind that applies: `Ok(None)` when none
    /// does.
    /// `expandMacroImpl?`: the expansion of `stx` by the latest macro of its kind that does not reject it, with the
    /// macro's declaration when it is not builtin (the one `liftMacroM` records, `expandedMacroDecls`).
    fn expand(&mut self, stx: O) -> Result<Option<(O, Option<crate::name::Name>)>, MacroError> {
        if is_scalar(stx) || unsafe { tag(stx) } != 1 {
            dec(stx);
            return Ok(None);
        }
        let kind = NameKey(unsafe { ctor_get(stx, 1) });
        let table = std::mem::take(&mut self.rt.host.macros);
        let fns: Vec<(u32, bool, bool)> = self.applicable(Table::Macros, &table, kind).into_iter()
            .map(|f| (f, self.is_core(&table, kind, f), table.get(&kind).into_iter().flatten().any(|e| e.0 == f && e.2 == usize::MAX)))
            .collect();
        self.rt.host.macros = table;
        // Lean's own macros run interpreted are reported as its core tactics are.
        let label = format!("macro {}", name_string(kind.0));
        for (f, core, builtin) in fns {
            inc(stx);
            if let Some(e) = self.core_run(core, &label, |me| me.expand_one(f, stx))? {
                dec(stx);
                let decl = (!builtin).then(|| self.decl_name(f));
                return Ok(Some((e, decl)));
            }
        }
        dec(stx);
        Ok(None)
    }

    /// The entries of `kind` in `table` that dependencies declare and that apply in the current scope, the latest
    /// first: Lean's own (builtin ones and those of its toolchain's modules) are core elaboration, the native
    /// elaborator's, which reports a kind it lacks as unsupported.
    fn imported(&mut self, table: Table, kind: NameKey) -> Vec<u32> {
        let t = std::mem::take(match table {
            Table::Macros => &mut self.rt.host.macros,
            Table::Commands => &mut self.rt.host.commands,
            Table::Terms => &mut self.rt.host.terms,
            Table::Tactics => &mut self.rt.host.tactics,
        });
        let core = &self.rt.host.core_modules;
        let lean: rustc_hash::FxHashSet<u32> = t.get(&kind).into_iter().flatten().filter(|e| e.2 == usize::MAX || core.contains(&e.2)).map(|e| e.0).collect();
        let fs: Vec<u32> = self.applicable(table, &t, kind).into_iter().filter(|f| !lean.contains(f)).collect();
        for &f in &fs {
            if let Some(e) = t.get(&kind).and_then(|es| es.iter().find(|e| e.0 == f)) {
                assert!(e.2 != usize::MAX && !self.rt.host.core_modules.contains(&e.2), "meta layer: a core elaborator of {} selected", name_string(kind.0));
            }
        }
        match table {
            Table::Macros => self.rt.host.macros = t,
            Table::Commands => self.rt.host.commands = t,
            Table::Terms => self.rt.host.terms = t,
            Table::Tactics => self.rt.host.tactics = t,
        }
        fs
    }

    /// Whether `f`, an entry of `kind` in `table`, is Lean's own: builtin or of its toolchain's modules.
    fn is_core(&self, table: &FxHashMap<NameKey, Vec<Entry>>, kind: NameKey, f: u32) -> bool {
        table.get(&kind).into_iter().flatten().any(|e| e.0 == f && (e.2 == usize::MAX || self.rt.host.core_modules.contains(&e.2)))
    }

    /// Run `go` as a run of Lean's own tactic or tactic macro of `kind` when `core`: its instructions are recorded
    /// for the declaration unless it runs inside another.
    fn core_run<T>(&mut self, core: bool, kind: &str, go: impl FnOnce(&mut Self) -> T) -> T {
        if !core {
            return go(self);
        }
        let t = crate::instr::count();
        self.rt.host.core_depth += 1;
        let r = go(self);
        self.rt.host.core_depth -= 1;
        if self.rt.host.core_depth == 0 {
            self.rt.host.core_tactics.push((kind.to_string(), crate::instr::count() - t));
        }
        r
    }

    /// Lean's own entries of `kind` in `table` (builtin, or of its toolchain's modules) that apply in the current scope,
    /// the latest first: they run on the meta layer when the native elaborator has none for the kind.
    fn core_imported(&mut self, which: Table, kind: NameKey) -> Vec<u32> {
        let t = std::mem::take(match which {
            Table::Macros => &mut self.rt.host.macros,
            Table::Commands => &mut self.rt.host.commands,
            Table::Terms => &mut self.rt.host.terms,
            Table::Tactics => &mut self.rt.host.tactics,
        });
        let fs: Vec<u32> = self.applicable(which, &t, kind).into_iter().filter(|&f| self.is_core(&t, kind, f)).collect();
        match which {
            Table::Macros => self.rt.host.macros = t,
            Table::Commands => self.rt.host.commands = t,
            Table::Terms => self.rt.host.terms = t,
            Table::Tactics => self.rt.host.tactics = t,
        }
        fs
    }

    /// The macros of `kind` that apply in the current scope, the latest first.
    fn macro_fns(&mut self, kind: NameKey) -> Vec<u32> {
        let table = std::mem::take(&mut self.rt.host.macros);
        let ms = self.applicable(Table::Macros, &table, kind);
        self.rt.host.macros = table;
        ms
    }

    /// Whether `kind` has an applicable macro that a dependency declares (not Lean's own).
    fn has_dependency_macro(&mut self, native_kind: crate::name::Name) -> bool {
        if let Some(ext) = self.rt.host.macro_extension.as_ref().map(|ext| ext.0) {
            let rt = &mut self.rt;
            let module = rt.elab().module;
            let state = env::environment(rt, module).and_then(|e| env::built_state(rt, ext, e.0))
                .unwrap_or_else(|e| panic!("meta layer: macro attribute state: {e:?}"));
            if state.is_none() || state != rt.host.macro_state {
                rt.host.core_macro_kinds.clear();
                rt.host.macro_state = state;
            }
        }
        if self.rt.host.core_macro_kinds.contains(&native_kind) { return false; }
        let kind = NameKey(syntax::lean_name(&mut self.rt.host, native_kind));
        let table = std::mem::take(&mut self.rt.host.macros);
        let added = self.build_entries(Table::Macros, kind, table.get(&kind).map_or(&[][..], |es| es.as_slice()));
        self.rt.host.macros = table;
        if !added.is_empty() {
            return true;
        }
        let core = &self.rt.host.core_modules;
        if !self.rt.host.macros.get(&kind).is_some_and(|es| es.iter().any(|e| e.2 != usize::MAX && !core.contains(&e.2))) {
            self.rt.host.core_macro_kinds.insert(native_kind);
            return false;
        }
        let table = std::mem::take(&mut self.rt.host.macros);
        let ms = self.applicable(Table::Macros, &table, kind);
        let r = ms.iter().any(|&f| !self.is_core(&table, kind, f));
        self.rt.host.macros = table;
        r
    }

    /// Expand `stx` (consumed) with the macro `f`: `Ok(None)` when it throws `unsupportedSyntax`.
    fn expand_one(&mut self, f: u32, stx: O) -> Result<Option<O>, MacroError> {
        self.expand_one_in(f, stx, super::hygiene::QuotationScope::Fresh)
    }

    fn expand_one_in(&mut self, f: u32, stx: O, scope: super::hygiene::QuotationScope) -> Result<Option<O>, MacroError> {
        let (current, next) = scope.current_and_next();
        inc(stx);
        let ctx = self.macro_context(stx, current);
        let st = self.macro_state(next);
        inc(stx);
        let r = self.rt.call(f, &[stx as u64, ctx as u64, st as u64]).map_err(|Trap(t)| MacroError { message: format!("meta layer: {t}"), at: None })? as O;
        dec(ctx);
        unsafe {
            let (v, s) = (ctor_get(r, 0), ctor_get(r, 1));
            // `expandMacroImpl?` catches unsupported syntax inside `MacroM` and retains its fresh scopes.
            // `adaptMacro` lifts one tactic macro directly, so `liftMacroM` commits only a successful run.
            if (tag(r) == 0 || matches!(scope, super::hygiene::QuotationScope::Fresh))
                && let Err(Trap(message)) = advance_macro_scope(ctor_get(s, 0))
            {
                dec(r);
                dec(stx);
                return Err(MacroError { message, at: None });
            }
            if tag(r) == 0 {
                // `liftMacroM`'s traces: what the expansion recorded with `Macro.trace`, in its order.
                let traces = ctor_get(s, 1);
                if !is_scalar(traces) {
                    inc(traces);
                    let traces = env::State(traces);
                    let reference = match syntax::of_lean(&mut self.rt.host, unsafe { Ref::from_raw(stx) }) {
                        Ok(reference) => reference,
                        Err(Trap(message)) => {
                            dec(r);
                            dec(stx);
                            return Err(MacroError { message, at: None });
                        }
                    };
                    let lctx = self.rt.elab().m.lctx();
                    let emitted = messages::run_frame(&mut self.rt, &reference, lctx, &[], |rt, spec| {
                        let f = fun(rt, "Leap.macroTraces");
                        rt.call_borrowing(f, &[spec.raw() as u64, traces.0 as u64, bx(0) as u64]).map(|o| unsafe { Obj::from_raw(o as O) })
                    });
                    if let Err(e) = emitted {
                        let message = self.rt.elab().ex_text(&e);
                        dec(r);
                        dec(stx);
                        return Err(MacroError { message, at: None });
                    }
                }
                inc(v);
                dec(r);
                dec(stx);
                return Ok(Some(v));
            }
            // `Macro.Exception.unsupportedSyntax` is the scalar 1; `error ref msg` is constructor 0.
            let out = if is_scalar(v) {
                Ok(None)
            } else {
                match syntax::of_lean(&mut self.rt.host, Ref::from_raw(ctor_get(v, 0))) {
                    Ok(at) => Err(MacroError { message: str_ref(ctor_get(v, 1)).to_string(), at: Some(at) }),
                    Err(Trap(message)) => Err(MacroError { message, at: None }),
                }
            };
            dec(r);
            dec(stx);
            out
        }
    }

    /// Run the command elaborator `f` on `stx` (consumed): `Ok(Some(records))`, the records of what it added to
    /// extensions (its constants are added as it adds them), or `Ok(None)` when it throws `unsupportedSyntax`.
    fn run_command(&mut self, f: u32, stx: O) -> Result<Option<Vec<LeanRecord>>, String> {
        let cmd = closure(&mut self.rt, f).map_err(|Trap(t)| format!("meta layer: {t}"))?;
        let run = self.rt.host.fns.run_command;
        inc(stx);
        self.run_lean_command(run, &[cmd as u64, stx as u64], stx)
    }

    /// Run `LeapMeta.runCommand` or one like it (`run`) in the frame of the native elaborator's state, its arguments
    /// `lead` after the frame, on the syntax `ref_stx` (consumed): what `run_command` gives. The errors it logged stay
    /// in the command's messages, as Lean's command loop leaves them, and fail the command at its end.
    fn run_lean_command(&mut self, run: u32, lead: &[u64], ref_stx: O) -> Result<Option<Vec<LeanRecord>>, String> {
        let rt = &mut self.rt;
        let tr = |Trap(t)| format!("meta layer: {t}");
        let module_n = rt.elab().module;
        let env0_root = env::environment(rt, module_n).map_err(tr)?;
        let env0 = env0_root.0;
        let epoch0 = rt.host.exts.newest_epoch();
        let forwarded0 = env::forwarded_mark(rt);
        // A command starts in an empty local context. If it does not run a native declaration that
        // resets the arena, restore the caller's context and metavariable baseline afterward.
        let lctx = rt.elab().m.lctx();
        let generation = rt.elab().reset_generation;
        // The command's native runs see the scope's instances and unification hints, as a native command's do
        // (`Scope::sync`): an `open … in` before it has changed them.
        let e = rt.elab();
        e.scope.sync(&mut e.m);
        let spec = frame::spec(rt, frame::FrameIn { lctx: crate::meta::Ctx(0), roots: &[], ref_stx, command: true }).map_err(tr)?;
        let mut args = vec![spec.into_raw() as u64];
        args.extend_from_slice(lead);
        args.push(bx(0) as u64);
        rt.host.command = true;
        let queued = rt.elab().aux_decls.len();
        let aux = std::mem::replace(&mut rt.host.command_aux, queued);
        let frames0 = std::mem::take(&mut rt.host.exts.frames_epoch);
        let parent_scope_frame = rt.host.scope_frame.replace(scopes::CommandFrame::default());
        let r = rt.call(run, &args);
        let scope_frame = std::mem::replace(&mut rt.host.scope_frame, parent_scope_frame).unwrap();
        rt.host.exts.frames_epoch = frames0;
        rt.host.command_aux = aux;
        rt.host.command = false;
        let r = r.map_err(|Trap(t)| format!("meta layer: {t} (in {})", rt.trap_frames()));
        if rt.elab().reset_generation == generation {
            state::restore_base(rt);
            rt.elab().m.set_lctx(lctx);
        }
        rt.host.sync.clear();
        // The constants Lean code added that the command's environment does not keep, and the extension states of
        // the commands it elaborated natively that it does not keep: the environment of a command that declines or
        // traps is discarded (the one it started from is kept), and the one a command leaves, with or without errors,
        // drops what it restored away (`withoutModifyingEnv`).
        let drop = |rt: &mut Rt<MetaHost<C>>, env: O| -> Result<(), String> {
            env::end_forwarded(rt, forwarded0, env);
            forget_unseen(rt, epoch0, env)?;
            // The local entries the scope stack holds now are the engine's: those its Lean frames' environments
            // brought in force for them are gone with the frames.
            let e = rt.elab();
            e.scope.sync(&mut e.m);
            Ok(())
        };
        let r = match r {
            Ok(r) => r as O,
            Err(m) => {
                scope_frame.restore(rt.elab());
                drop(rt, env0)?;
                return Err(m);
            }
        };
        unsafe {
            // `EST.Out.ok (Option (Environment × Nat × Array InfoTree × Option (List Scope)))`, `none` when the
            // elaborator rejects the syntax.
            let o = ctor_get(r, 0);
            if is_scalar(o) {
                dec(r);
                scope_frame.restore(rt.elab());
                drop(rt, env0)?;
                return Ok(None);
            }
            let t = ctor_get(o, 0);
            let (env1, tail) = (ctor_get(t, 0), ctor_get(t, 1));
            let next = match nat::<u64>(ctor_get(tail, 0), "macro scope out of range") {
                Ok(next) => next,
                Err(error) => {
                    dec(r);
                    scope_frame.restore(rt.elab());
                    drop(rt, env0)?;
                    return Err(tr(error));
                }
            };
            let (trees, scopes) = (ctor_get(ctor_get(tail, 1), 0), ctor_get(ctor_get(tail, 1), 1));
            // The scopes the command changed are the native elaborator's from now on (a command Lean code runs, or
            // `modifyScope`, opened, closed or changed them).
            if is_scalar(scopes) {
                scope_frame.restore(rt.elab());
            } else {
                let applied = scopes::set_native(rt, Ref::from_raw(ctor_get(scopes, 0)).cast())
                    .map_err(tr).and_then(|r| r.map_err(|e| format!("{e:?}")));
                if let Err(error) = applied {
                    dec(r);
                    scope_frame.restore(rt.elab());
                    drop(rt, env0)?;
                    return Err(error);
                }
                // A command of the file's: the scopes it leaves are the parser's. Commands Lean code runs leave
                // theirs to their caller.
                if rt.host.forward_depth == 0 {
                    rt.elab().follow_lean_scopes();
                }
            }
            // The info trees the command recorded, the native elaborator's where it ran the code.
            let trees = info::lean_trees(trees);
            rt.elab().push_lean_info_trees(trees);
            drop(rt, env1)?;
            let completed = env::completed_environment(rt, env0, env1).map_err(tr)?;
            let env1 = completed.0;
            crate::elab::hygiene::advance_next_scope(next);
            let recs = match take_up_environment(rt, &env0_root, env1) {
                Ok(recs) => recs,
                Err(e) => {
                    dec(r);
                    return Err(e);
                }
            };
            dec(r);
            Ok(Some(recs))
        }
    }

    /// Run the term elaborator `f` on `stx` (consumed) with the expected type `expected`, in the engine's local
    /// context: the term, or the exception it threw.
    fn run_term(&mut self, f: u32, stx: O, expected: Option<crate::expr::Expr>) -> R<crate::expr::Expr> {
        let rt = &mut self.rt;
        let tr = |Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}"));
        // The metavariables of the expected type and of the local context's types and values, with their
        // assignments: Lean code reads the context's declarations through them (Qq's `QuotedDefEq` hypotheses).
        let c = rt.elab().m.lctx();
        let mut roots: Vec<crate::expr::Expr> = expected.into_iter().collect();
        {
            let m = &rt.elab().m;
            for x in m.ctx_fvars(c) {
                let d = m.fdecl(x);
                roots.extend(std::iter::once(d.ty).chain(d.val).filter(|&e| m.st_ref().ex.has_any_mvar(e)));
            }
        }
        inc(stx);
        let epoch0 = rt.host.exts.newest_epoch();
        let spec = frame::spec(rt, frame::FrameIn { lctx: c, roots: &roots, ref_stx: stx, command: false }).map_err(tr)?;
        let expected = match expected {
            None => bx(0),
            Some(t) => unsafe {
                let o = alloc_ctor(1, 1, 0);
                ctor_set(o, 0, handles::expr(&mut rt.host, t).into_raw());
                o
            },
        };
        let elab_fn = closure(rt, f).map_err(tr)?;
        let env0 = env::State::retain(spec.borrow().env().raw());
        let roots = rt.host.term_states.roots();
        let r = rt.call(rt.host.fns.run_term, &[spec.into_raw() as u64, elab_fn as u64, stx as u64, expected as u64, bx(0) as u64]);
        boundary::end_term_state_roots(rt, roots);
        let r = r.map_err(|Trap(t)| crate::meta::Ex::error(format!("meta layer: {t} (in {})", rt.trap_frames())))? as O;
        let r: Obj<lean_rt::views::EstOut<Any, Any, lean_rt::views::FrameOut<Any>>> = unsafe { Obj::from_raw(r).cast() };
        let ran = frame::finish(rt, &env0, r, epoch0).map_err(tr)?;
        let term = ran.result().map_err(Clone::clone)?;
        // The universe names after it, the oldest first.
        let names = frame::decode_levels(rt, ran.out.borrow().level_names());
        rt.elab().level_names = names;
        // The synthetic metavariables it left pending become the caller's, as in Lean's one term state.
        register_pending(rt, ran.out.borrow().pending().raw()).map_err(tr)?;
        handles::to_expr(&mut rt.host, term).map_err(tr)
    }

    /// Render a string in a Lean frame with the supplied locals and metavariables.
    fn render_string(&mut self, entry: &str, lctx: crate::meta::Ctx, roots: &[crate::expr::Expr],
        argument: impl FnOnce(&mut MetaHost<C>) -> O) -> Result<String, String> {
        let rt = &mut self.rt;
        let tr = |Trap(t)| format!("meta layer: {t}");
        let f = rt.find_str(entry).ok_or_else(|| format!("missing renderer {entry}"))?;
        let value = messages::run_frame(rt, &Stx::missing(), lctx, roots, |rt, spec| {
            let arg = env::State(argument(&mut rt.host));
            rt.call_borrowing(f, &[spec.raw() as u64, arg.0 as u64, bx(0) as u64]).map(|o| unsafe { Obj::from_raw(o as O) })
        }).map_err(|ex| messages::ex_text(rt, &ex))?;
        Ok(unsafe { str_ref(value.0) }.to_owned())
    }

    /// Run one interpreted tactic elaborator. Unsupported syntax declines this entry; an exception that escapes its
    /// `tryCatch` (a runtime error's) is the error.
    fn run_tactic(&mut self, f: u32, stx: Obj, reference: Obj, goals: &Goals) -> R<Option<TacticOut>> {
        let rt = &mut self.rt;
        let tr = |Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}"));
        let roots: Vec<crate::expr::Expr> = goals.iter().map(|&g| rt.elab().m.st().mvar(g)).collect();
        let elab = rt.elab();
        let c = elab.tactic_lctx.unwrap_or_else(|| elab.m.lctx());
        let epoch0 = rt.host.exts.newest_epoch();
        let spec = frame::current_scope_spec(rt, frame::FrameIn { lctx: c, roots: &roots, ref_stx: reference.into_raw(), command: false }).map_err(tr)?;
        let gl = lean_goals(&mut rt.host, goals);
        let tac = closure(rt, f).map_err(tr)?;
        let elaborator = rt.fns[f as usize].name;
        inc(elaborator);
        if let Some(p) = &mut rt.profile {
            p.reset();
        }
        let env0 = env::State::retain(spec.borrow().env().raw());
        let roots = rt.host.term_states.roots();
        let recover = rt.elab().tactic_recover as u64;
        let r = rt.call(rt.host.fns.run_tactic, &[spec.into_raw() as u64, tac as u64, elaborator as u64, stx.into_raw() as u64, gl as u64, recover, bx(0) as u64]);
        boundary::end_term_state_roots(rt, roots);
        let r = r.map_err(|Trap(t)| crate::meta::Ex::error(format!("meta layer: {t} (in {})", rt.trap_frames())))? as O;
        let r: Obj<lean_rt::views::EstOut<Any, Any, lean_rt::views::FrameOut<Any>>> = unsafe { Obj::from_raw(r).cast() };
        let ran = frame::finish(rt, &env0, r, epoch0).map_err(tr)?;
        let gs = match ran.result() {
            Ok(gs) => gs,
            Err(crate::meta::Ex::UnsupportedSyntax) => return Ok(None),
            // An exception Lean's `try … catch` lets through (an interrupt), carried on to the enclosing handlers.
            Err(ex @ crate::meta::Ex::Internal(_)) => return Ok(Some(TacticOut { goals: goals.clone(), result: Err(ex.clone()) })),
            Err(ex) => return Err(ex.clone()),
        };
        let result = if gs.tag() == 0 {
            Ok(())
        } else {
            match frame::exception(rt, gs.field(1).raw()).map_err(tr)? {
                crate::meta::Ex::UnsupportedSyntax => return Ok(None),
                ex => Err(ex),
            }
        };
        let out = goals_of(&mut rt.host, gs.field(0).raw()).map_err(tr)?;
        if rt.trace_frames {
            let e = rt.elab();
            let show = |e: &mut Elab<C>, gs: &[u32]| -> Vec<String> {
                gs.iter().map(|&g| {
                    let ty = e.m.mdecl(g).ty;
                    let ty = e.m.instantiate_mvars(ty);
                    format!("?{g}{} : {}", if e.m.is_assigned(g) { " (assigned)" } else { "" }, e.show(ty))
                }).collect()
            };
            eprintln!("[meta] {} goals in: {:?}", e.m.st_ref().names.display(e.module), show(e, goals));
            eprintln!("[meta] goals out: {:?}", show(e, &out));
        }
        Ok(Some(TacticOut { goals: out, result }))
    }
}

/// Register the synthetic metavariables `pending` (an `Array PendingOut`, borrowed) as the engine's, those still
/// unassigned.
pub(super) fn register_pending<C: Core>(rt: &mut Rt<MetaHost<C>>, pending: O) -> lean_rt::interp::R<()> {
    for &p in boundary::objs(pending).iter() {
        let mv = handles::to_expr(&mut rt.host, unsafe { Ref::from_raw(p) }.field(0))?;
        let e = rt.elab();
        let crate::expr::E::MVar(id) = e.m.st_ref().get(mv) else { continue };
        if e.m.is_assigned(id) && unsafe { tag(p) } != 0 {
            continue;
        }
        let mut reference = None;
        let kind = match unsafe { tag(p) } {
            0 => {
                reference = Some(syntax::of_lean(&mut rt.host, unsafe { Ref::from_raw(ctor_get(p, 1)) })?);
                let opt = unsafe { Ref::from_raw(ctor_get(p, 2)) };
                let note = if is_scalar(opt.raw()) {
                    None
                } else {
                    let data = env::retain_value(rt, opt.field(0))?;
                    Some(crate::meta::InstanceNote::Lean(data))
                };
                crate::elab::SynthKind::TypeClass { note }
            }
            1 => {
                let expected = handles::to_expr(&mut rt.host, unsafe { Ref::from_raw(p) }.field(1))?;
                let v = handles::to_expr(&mut rt.host, unsafe { Ref::from_raw(p) }.field(2))?;
                // `PendingOut.coe mvar expectedType e header? f?`.
                let header = unsafe { ctor_get(p, 3) };
                let header = if is_scalar(header) { String::new() } else { unsafe { str_ref(ctor_get(header, 0)) }.to_owned() };
                let f = unsafe { ctor_get(p, 4) };
                let f = if is_scalar(f) { None } else { Some(handles::to_expr(&mut rt.host, unsafe { Ref::from_raw(f) }.field(0))?) };
                crate::elab::SynthKind::Coe { e: v, expected, header, f, calc: None }
            }
            2 => {
                // The `by` block (`tacticCode`).
                let code = syntax::of_lean(&mut rt.host, unsafe { Ref::from_raw(ctor_get(p, 1)) })?;
                let kind = unsafe { ctor_get(p, 2) };
                let kind = if is_scalar(kind) {
                    super::tactic::TacticKind::Term
                } else {
                    let name = syntax::native_name(&mut rt.host, unsafe { ctor_get(kind, 0) });
                    if unsafe { tag(kind) } == 1 { super::tactic::TacticKind::AutoParam(name) }
                    else { super::tactic::TacticKind::FieldAutoParam(name, syntax::native_name(&mut rt.host, unsafe { ctor_get(kind, 1) })) }
                };
                let context = term_reader::saved(rt, unsafe { Ref::from_raw(ctor_get(p, 3)).cast() })?;
                let delay_on_mvars = unsafe { *ctor_scalar(p, ctor_num_objs(p), 0) } != 0;
                crate::elab::SynthKind::Tactic { stx: code, context, kind, delay_on_mvars }
            }
            _ => {
                let stx = syntax::of_lean(&mut rt.host, unsafe { Ref::from_raw(ctor_get(p, 1)) })?;
                let context = term_reader::saved(rt, unsafe { Ref::from_raw(ctor_get(p, 2)).cast() })?;
                crate::elab::SynthKind::Postponed { stx, context }
            }
        };
        let elab = rt.elab();
        elab.register(id, kind);
        if let Some(reference) = reference {
            elab.synth_refs.insert(id, reference);
        }
    }
    Ok(())
}

/// The trace classes `LEAP_TRACE_META_CLASSES` names (`Meta.Tactic.simp.rewrite,...`), to enable in a Lean run.
fn trace_classes() -> O {
    let mut traces = bx(0);
    if let Ok(cs) = std::env::var("LEAP_TRACE_META_CLASSES") {
        for c in cs.split(',').rev() {
            unsafe {
                let cell = alloc_ctor(1, 2, 0);
                ctor_set(cell, 0, mk_name(c));
                ctor_set(cell, 1, traces);
                traces = cell;
            }
        }
    }
    traces
}

/// Native goals as a Lean `List MVarId`.
pub fn lean_goals<C: Core>(h: &mut MetaHost<C>, goals: &[u32]) -> O {
    let mut l = bx(0);
    for &g in goals.iter().rev() {
        let n = handles::mvar_name(h, g).into_raw();
        unsafe {
            let c = alloc_ctor(1, 2, 0);
            ctor_set(c, 0, n);
            ctor_set(c, 1, l);
            l = c;
        }
    }
    l
}

/// A Lean `List MVarId` (borrowed) as native goals.
pub fn goals_of<C: Core>(h: &mut MetaHost<C>, mut l: O) -> lean_rt::interp::R<Goals> {
    let mut v = Vec::new();
    while !is_scalar(l) {
        let n = unsafe { ctor_get(l, 0) };
        match h.hs.mvar_bindings().get(&NameKey(n)) {
            Some(&m) => v.push(m),
            None => return lean_rt::interp::trap(format!("unknown goal {}", name_string(n))),
        }
        l = unsafe { ctor_get(l, 1) };
    }
    Ok(v)
}

/// Elaborate the following declarations as declarations of a module, as `Meta::enter_module` does on the engine's
/// side: Lean code sees the extension entries, macros and tactic elaborators of the modules of `view` (the engine's
/// `module_view`), each module's private ones only where the flag says its private part is visible; `order` is the
/// view in the order of the module's imports (`module_import_order`).
pub fn enter_module<C: Core>(e: &Elab<C>, view: &[(crate::name::Name, bool)], order: &[(crate::name::Name, bool)]) {
    let names = |v: &[(crate::name::Name, bool)]| -> Vec<(String, bool)> { v.iter().map(|&(n, p)| (e.m.st_ref().names.display(n), p)).collect() };
    let (view, order) = (names(view), names(order));
    if let Some(mut m) = Meta::<C>::enter_alone() {
        env::enter_module(&mut m.rt, &view, &order, |module| e.m.loads_module(module));
    }
}

/// Make the Lean environment of `e`'s module, with its imported realization context, as stock's `finalizeImport`
/// makes it when it imports the module's dependencies, before any of the module's declarations. An environment
/// Lean code cannot have is left to the first frame, which reports why.
pub fn prepare_environment<C: Core>(e: &mut Elab<C>) {
    let module = e.module;
    let Some(mut meta) = Meta::enter(e) else { return };
    let _ = env::environment(&mut meta.rt, module);
}

/// Read an imported `partial_fixpoint` / `inductive_fixpoint` / `coinductive_fixpoint` clique's
/// `EqnInfo` directly from `Lean.Elab.PartialFixpoint.eqnInfoExt`.
pub fn partial_fixpoint_eqn_info<C: Core>(
    e: &mut Elab<C>,
    c: crate::name::Name,
) -> Option<crate::elab::predef::partial_fixpoint::EqnInfo> {
    use crate::elab::predef::fixed_params::FixedParamPerms;
    use crate::elab::predef::partial_fixpoint::{EqnInfo, FixpointType};
    let mut meta = Meta::enter(e)?;
    let rt = &mut meta.rt;
    let first = env::imported_partial_fixpoint_entry(rt, c)?;
    let nat_usize = |o: O| -> Option<usize> {
        if is_scalar(o) { Some(unbx(o)) } else { None }
    };
    let (lparams, decl_names, non_rec, perms, types) = unsafe {
        let info = first.0;
        // PartialFixpoint.EqnInfo fields:
        // 0: declName, 1: levelParams, 2: type, 3: value,
        // 4: declNames, 5: declNameNonRec, 6: fixedParamPerms, 7: fixpointType
        let mut lparams = Vec::new();
        let mut lp = ctor_get(info, 1);
        while !is_scalar(lp) {
            lparams.push(syntax::native_name(&mut rt.host, ctor_get(lp, 0)));
            lp = ctor_get(lp, 1);
        }
        let dn_arr = ctor_get(info, 4);
        let mut decl_names = Vec::with_capacity(array_size(dn_arr));
        for i in 0..array_size(dn_arr) {
            decl_names.push(syntax::native_name(&mut rt.host, array_get(dn_arr, i)));
        }
        let non_rec = syntax::native_name(&mut rt.host, ctor_get(info, 5));
        let fp = ctor_get(info, 6);
        let num_fixed = nat_usize(ctor_get(fp, 0))?;
        let perms_arr = ctor_get(fp, 1);
        let mut perms_vec = Vec::with_capacity(array_size(perms_arr));
        for i in 0..array_size(perms_arr) {
            let p = array_get(perms_arr, i);
            let mut row = Vec::with_capacity(array_size(p));
            for j in 0..array_size(p) {
                let opt = array_get(p, j);
                if is_scalar(opt) {
                    row.push(None);
                } else {
                    row.push(Some(nat_usize(ctor_get(opt, 0))?));
                }
            }
            perms_vec.push(row);
        }
        let rd_arr = ctor_get(fp, 2);
        let mut rev_deps = Vec::with_capacity(array_size(rd_arr));
        for i in 0..array_size(rd_arr) {
            let ds = array_get(rd_arr, i);
            let mut drow = Vec::with_capacity(array_size(ds));
            for j in 0..array_size(ds) {
                let d = array_get(ds, j);
                let mut items = Vec::with_capacity(array_size(d));
                for k in 0..array_size(d) {
                    items.push(nat_usize(array_get(d, k))?);
                }
                drow.push(items);
            }
            rev_deps.push(drow);
        }
        let ft_arr = ctor_get(info, 7);
        let mut types = Vec::with_capacity(array_size(ft_arr));
        for i in 0..array_size(ft_arr) {
            let tag = unbx(array_get(ft_arr, i));
            types.push(match tag {
                0 => FixpointType::Partial,
                1 => FixpointType::Coinductive,
                _ => FixpointType::Inductive,
            });
        }
        (lparams, decl_names, non_rec, FixedParamPerms { num_fixed, perms: perms_vec, rev_deps }, types)
    };
    let mut fun_types = Vec::with_capacity(decl_names.len());
    let mut values = Vec::with_capacity(decl_names.len());
    for &d in &decl_names {
        let entry = if d == c {
            env::State::retain(first.0)
        } else {
            env::imported_partial_fixpoint_entry(rt, d)?
        };
        let (ty_o, val_o) = unsafe { (ctor_get(entry.0, 2), ctor_get(entry.0, 3)) };
        let ty = handles::to_expr(&mut rt.host, unsafe { Ref::from_raw(ty_o) }).ok()?;
        let val = handles::to_expr(&mut rt.host, unsafe { Ref::from_raw(val_o) }).ok()?;
        let ty = rt.elab().m.st().persist(ty).expect("the persistent segment is full");
        let val = rt.elab().m.st().persist(val).expect("the persistent segment is full");
        fun_types.push(ty);
        values.push(val);
    }
    Some(EqnInfo { decl_names, non_rec, perms, types, fun_types, values, lparams })
}

/// The file build's remaining readers of shared dependency import folds.
pub fn plan_imports(e: &Elab<crate::meta::Meta>, targets: impl IntoIterator<Item = u32>) {
    let Some(mut meta) = Meta::<crate::meta::Meta>::enter_alone() else { return };
    env::lifetimes::plan(&mut meta.rt, e, targets);
}

/// This process's file mappings (images, artifacts' regions, libraries), by address.
fn file_mappings() -> Vec<(usize, usize)> {
    parse_file_mappings(&std::fs::read("/proc/self/maps").expect("this process's mappings"))
}

/// The file mappings of a `/proc/PID/maps` listing, sorted: its lines are `START-END PERMS OFFSET DEV INODE [PATH]`, a
/// file's path starting with `/`. A zygote reads its listing before each absorb, so the lines are parsed as bytes.
fn parse_file_mappings(maps: &[u8]) -> Vec<(usize, usize)> {
    let hex = |field: &[u8]| field.iter().fold(0usize, |n, &c| n << 4 | (c as char).to_digit(16).expect("a mapping's address") as usize);
    let mut files: Vec<(usize, usize)> = maps.split(|&c| c == b'\n').filter(|l| !l.is_empty()).filter_map(|l| {
        let mut fields = l.split(|&c| c == b' ').filter(|f| !f.is_empty());
        let range = fields.next().expect("a mapping's range");
        fields.nth(4).filter(|path| path[0] == b'/')?;
        let dash = range.iter().position(|&c| c == b'-').expect("a mapping's range");
        Some((hex(&range[..dash]), hex(&range[dash + 1..])))
    }).collect();
    files.sort_unstable();
    files
}

fn in_ranges(ranges: &[(usize, usize)], a: usize) -> bool {
    let i = ranges.partition_point(|r| r.0 <= a);
    i > 0 && a < ranges[i - 1].1
}

#[test]
fn file_mappings_are_the_listing_lines_with_a_path() {
    let maps = b"7f00a0000000-7f00a0021000 rw-p 00000000 00:00 0 \n\
        5600c3e00000-5600c3e2a000 r--p 00000000 fd:01 1314983                    /usr/bin/leap-elab\n\
        7f00b0000000-7f00b0400000 r--s 00010000 fd:01 99                         /home/agent/a b/x.olean\n\
        7ffd1c3f0000-7ffd1c411000 rw-p 00000000 00:00 0                          [stack]\n\
        7f00c0000000-7f00c0001000 rw-s 00000000 00:01 7                          /memfd:region (deleted)\n";
    assert_eq!(parse_file_mappings(maps), vec![(0x5600c3e00000, 0x5600c3e2a000), (0x7f00b0000000, 0x7f00b0400000), (0x7f00c0000000, 0x7f00c0001000)]);
    let own = file_mappings();
    assert!(!own.is_empty() && own.windows(2).all(|w| w[0] <= w[1]));
}

thread_local! {
    /// The file mappings the zygote listed last ([`note_file_mappings`]), which a process forked from it shares. One
    /// it made since is missing, which only leaves the declarations in it to be found by name.
    static INHERITED: std::cell::RefCell<Vec<(usize, usize)>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Build the meta layer's import caches that depend only on the images (`env::build_image_caches`): in the build's
/// zygote, before it forks.
/// The zygote's check before it forks the build's lanes: no initializer of an image outside the startup roots' closure
/// ran, and none of their declarations holds a value, so that each lane's module sees the initializers of its own
/// imports alone.
pub fn assert_initializers_pending<C: Core>(e: &mut Elab<C>) {
    let Some(meta) = Meta::enter(e) else { return };
    let rt = &meta.rt;
    let pending: usize = rt.host.pending_inits.values().map(Vec::len).sum();
    assert_eq!(pending, rt.host.pending_at_start, "the zygote ran a dependency's initializer");
    if let Some(&f) = rt.uninitialized.keys().find(|&&f| rt.has_value(f)) {
        panic!("the zygote initialized the dependency's declaration {}", lean_rt::name::name_string(rt.fns[f as usize].name));
    }
}

pub fn build_image_caches<C: Core>(e: &mut Elab<C>) {
    let Some(mut meta) = Meta::enter(e) else { return };
    env::build_image_caches(&mut meta.rt).unwrap_or_else(|e| panic!("the images' import caches: {}", e.0));
}

/// Release clean `Section::Ir` pages of imported images from this process's page tables (`MADV_DONTNEED`)
/// after preparing functions (e.g. startup or `absorb_learned`).
pub fn release_ir_pages<C: Core>(e: &mut Elab<C>) {
    let Some(meta) = Meta::enter(e) else { return };
    image_index::release_ir_pages(&meta.rt.host.im);
}

/// Release clean `Section::Ir` and `Section::Entries` pages of imported dependency images from the
/// zygote's page tables (`MADV_DONTNEED`) so unused pages are not kept resident or inherited by lanes.
pub fn release_image_pages<C: Core>(e: &mut Elab<C>) {
    let Some(meta) = Meta::enter(e) else { return };
    image_index::release_ir_pages(&meta.rt.host.im);
    image_index::release_entries_pages(&meta.rt.host.im);
}

/// A process forked from the build's zygote: record what it learns about the runtime's functions (`lean_rt::learned`).
/// In a lane just forked from the zygote: the tables it interns names and terms into become read-only layers under
/// fresh ones of its own (`Names`, `Exprs` and the meta layer's name maps), so that interning writes no page the lane
/// shares with the zygote.
pub fn layer_for_lane<C: Core>(e: &mut Elab<C>) {
    e.m.st().names.layer_for_lane();
    e.m.st().ex.layer_for_lane();
    if let Some(mut meta) = Meta::<C>::enter(e) {
        meta.rt.host.names.layer_for_lane();
        meta.rt.host.native_names.layer_for_lane();
        meta.rt.host.exts.layer_for_lane();
    }
}

pub fn begin_learning() {
    if let Some(mut meta) = Meta::<crate::meta::Meta>::enter_alone() { meta.rt.begin_learning(); }
}

/// Leave what this forked process learned, building `module`, in `dir` for its zygote ([`absorb_learned`]).
pub fn save_learned(dir: &std::path::Path, module: &str) {
    let Some(meta) = Meta::<crate::meta::Meta>::enter_alone() else { return };
    // Only a declaration in a file mapped at the fork is the zygote's object at the same address.
    let learned: Vec<_> = INHERITED.with(|m| {
        let m = m.borrow();
        meta.rt.learned().into_iter().map(|(n, a, c)| (n, if in_ranges(&m, a) { a } else { 0 }, c)).collect()
    });
    let bytes = bincode::serialize(&(learned, meta.rt.learned_slots())).expect("encode what a process learned");
    std::fs::create_dir_all(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
    let path = dir.join(format!("{module}.bin"));
    let tmp = dir.join(format!("{module}.tmp"));
    std::fs::write(&tmp, bytes).and_then(|_| std::fs::rename(&tmp, &path)).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
}

/// What a forked process learned ([`save_learned`]): its functions, and the slots of native code it resolved.
pub type Learned = (Vec<lean_rt::learned::Learned>, Vec<(usize, u32)>);

/// Take what the processes forked from this one learned (their [`save_learned`] rows): the declarations, prepared code
/// and resolved slots the processes forked next inherit. Returns the declarations added, the functions prepared and the
/// slots resolved.
pub fn absorb_learned<C: Core>(e: &mut Elab<C>, learned: &[lean_rt::learned::Learned], slots: &[(usize, u32)]) -> (usize, usize, usize) {
    let Some(mut meta) = Meta::enter(e) else { return (0, 0, 0) };
    // A declaration in a file this process mapped is the same object in every process forked from it.
    let (added, prepared) = INHERITED.with(|files| meta.rt.absorb(learned, &mut |o| in_ranges(&files.borrow(), o as usize)));
    (added, prepared, meta.rt.absorb_slots(slots))
}

/// List the file mappings of the build's zygote for the processes it forks next ([`absorb_learned`]'s, and theirs):
/// before its first fork, and after it maps the artifacts of modules it installs.
pub fn note_file_mappings() {
    INHERITED.with(|m| *m.borrow_mut() = file_mappings());
}

pub fn freeze_import_layers() {
    if let Some(mut meta) = Meta::<crate::meta::Meta>::enter_alone() {
        env::freeze_import_layers(&mut meta.rt);
        // The lanes forked next read the primitives' entries rather than writing them into pages they share.
        meta.rt.resolve_primitives();
    }
}

/// With native code and `LEAP_NATIVE_REPORT`, the functions that ran from their IR (`Rt::ran_from_ir`), by why they had
/// no native code: where their declaration is (an image the toolchain's library compiled, one it compiled from another
/// image, a dependency's or no image) or that they ran before their library loaded, with up to 40 names each.
fn interpreted_report<C: Core>(rt: &Rt<MetaHost<C>>) {
    let mut regions: Vec<(usize, usize, &str)> = rt.host.im.modules().iter()
        .map(|m| (m.ir.begin, m.ir.begin + m.ir.size, "")).collect();
    let names: Vec<String> = rt.host.im.modules().iter().map(|m| name_string(m.name)).collect();
    for (r, n) in regions.iter_mut().zip(&names) { r.2 = n.as_str(); }
    regions.sort_unstable_by_key(|r| r.0);
    let stale: rustc_hash::FxHashSet<&str> = rt.host.native_stale.iter().map(String::as_str).collect();
    let mut by: std::collections::BTreeMap<&str, Vec<String>> = Default::default();
    for (name, addr, native) in rt.ran_from_ir() {
        let at = regions.partition_point(|r| r.0 <= addr).checked_sub(1).map(|k| regions[k]).filter(|r| addr < r.1);
        let why = match at {
            _ if native => "ran before its native code was loaded",
            None => "declared in memory (no image)",
            Some((_, _, m)) if stale.contains(m) => "the library compiled another image of its module",
            Some((_, _, m)) if toolchain_module(m) => "its module is compiled, it has no native code",
            Some(_) => "a dependency's, which runs interpreted",
        };
        by.entry(why).or_default().push(name);
    }
    for (why, mut ns) in by {
        ns.sort();
        eprintln!("[native] ran from IR: {} functions: {why}: {}", ns.len(), ns.iter().take(40).cloned().collect::<Vec<_>>().join(" "));
    }
}

/// Forget the constants and records Lean code added after constants epoch `epoch0` that environment `env` (borrowed)
/// does not see: Lean code went back to an environment before them (`withoutModifyingEnv`, as `#eval` does with its
/// `_eval`), so they leave the module with their auxiliary declarations, and the records go with their layers
/// (`layers`), as with the environment that had them.
pub(super) fn forget_unseen<C: Core>(rt: &mut Rt<MetaHost<C>>, epoch0: usize, env: O) -> Result<(), String> {
    forget_unseen_constants(rt, epoch0, env)?;
    layers::select_environment(rt, env, layers::Selection::After(epoch0))
}

/// Native work for Lean code whose Core state reference is `state` (borrowed) begins: the engine sees the module's
/// constants that the caller's environment sees and no others (`Meta::replace_branch_view`), so that its lookups and
/// caches (matchers, auxiliary lemmas) find what that environment has. Nothing leaves: a constant of an environment
/// Lean code went back from is found again when Lean code returns to an environment that sees it. The view before,
/// which `leave_caller` restores.
pub(super) fn enter_caller<C: Core>(rt: &mut Rt<MetaHost<C>>, state: O) -> crate::meta::BranchState {
    let env = unsafe { ctor_get(*cell_val(state), 0) };
    let hidden = if env::engine_environment(env) { env::hidden_constants(rt, env) } else { rt.host.exts.none_hidden() };
    rt.elab().m.replace_branch_view(hidden)
}

/// The end of the native work `enter_caller` began: the view `outer` again.
pub(super) fn leave_caller<C: Core>(rt: &mut Rt<MetaHost<C>>, mut outer: crate::meta::BranchState) {
    rt.elab().m.swap_branch_view(&mut outer);
}

/// Constants of `names` that the engine's view hides (`enter_caller`), which the work adds again in the caller's
/// environment: the new constants are installations of their own, which the caller's environment and those that
/// follow from it see, and the earlier ones stay for the environments that have them. The kernel takes the earlier
/// ones back and does not check them, as Lean code that retries a declaration the kernel refused has it
/// (`Core::supersede_consts`).
pub(super) fn supersede_hidden<C: Core>(rt: &mut Rt<MetaHost<C>>, names: &[Name]) -> Result<(), String> {
    let hidden: Vec<Name> = names.iter().copied().filter(|&n| rt.elab().m.branch_hides(n) && rt.elab().m.env().index_of(n).is_some()).collect();
    if hidden.is_empty() {
        return Ok(());
    }
    env::supersede_bindings(rt, &hidden).map_err(|Trap(t)| t)?;
    rt.elab().superseded.extend(hidden.iter().copied());
    rt.elab().m.supersede_consts(&hidden).map_err(|e| format!("{e:?}"))
}

/// `forget_unseen`'s constants, with their auxiliary declarations.
pub(super) fn forget_unseen_constants<C: Core>(rt: &mut Rt<MetaHost<C>>, epoch0: usize, env: O) -> Result<(), String> {
    let mut dropped = env::dropped_constants(rt, epoch0, env).map_err(|Trap(t)| t)?;
    // A realization lives in the context of the constant it was realized for (`realizeConst`'s `forConst`): those of
    // the constants that leave go with them, held or not, as Lean's environment drops them together.
    let left = rt.elab().realizations_leaving_with(&dropped.gone);
    if !left.is_empty() {
        env::retract_bindings(rt, &left).map_err(|Trap(t)| t)?;
        rt.elab().forget_realizations(&left);
        dropped.held.retain(|n| !left.contains(n));
        dropped.gone.extend(left);
    }
    // The realizations the environment left are not the module's unless a request replays them into it.
    rt.elab().hold_realizations(&dropped.held);
    // A name whose later installation left: the module's constant is the earlier one the environment has again, and
    // the later one's entry leaves the module's constants.
    for (n, kept) in dropped.superseded {
        rt.elab().m.repoint_const(n, kept)?;
        let consts = &mut rt.elab().effects.consts;
        if let Some(last) = consts.iter().rposition(|c| c.name == n) {
            consts.remove(last);
        }
    }
    forget_dropped(rt, dropped.gone)
}

/// Constants `dropped`, whose bindings left, leave the engine with their auxiliary declarations.
fn forget_dropped<C: Core>(rt: &mut Rt<MetaHost<C>>, dropped: Vec<Name>) -> Result<(), String> {
    rt.elab().m.forget_consts(&dropped)?;
    for n in dropped {
        let e = rt.elab();
        e.effects.consts.retain(|c| c.name != n);
        e.aux_decls.extract_from(0, |a| a.name == n).for_each(drop);
        e.module_aux_lemmas.extract_from(0, |a| a.name == n).for_each(drop);
        e.module_matchers.extract_from(0, |a| a.name == n).for_each(drop);
        e.unregister_name_prefixes(n);
    }
    Ok(())
}

/// The records of the layers Lean code entered native work in so far are the module's (`Elab::take_effects`).
pub(crate) fn settle_record_layers<C: Core>() -> bool {
    Meta::<C>::enter_alone().is_some_and(|mut meta| env::settle_record_layers(&mut meta.rt))
}

/// The end of a run: write the interpreter's code prepared in it and the native slots it resolved to the stores
/// (`cache_dir`), and with `LEAP_NATIVE_REPORT` say how much of the native library is resident. A build's lane hands
/// both to its zygote instead ([`save_learned`]), which writes them at the end of the build.
pub fn finish_run<C: Core>() {
    let Some(mut meta) = Meta::<C>::enter_alone() else { return };
    // Kept for later runs, which skip preparing the code: uncharged, as compiling native code is.
    if !meta.rt.is_learning() {
        crate::instr::uncharged(|| meta.rt.save_prepared());
        crate::instr::uncharged(|| meta.rt.save_resolved_slots());
    }
    // A profiling run's report: the functions that ran, added to those of earlier runs (`lean_native::HOT`).
    if native_mode() == NativeMode::Profile {
        let path = std::env::var("LEAP_NATIVE_HOT_OUT").unwrap();
        // A build's processes add theirs one at a time.
        let lock = std::fs::OpenOptions::new().create(true).truncate(false).write(true).open(format!("{path}.lock")).unwrap_or_else(|e| panic!("{path}.lock: {e}"));
        lock.lock().unwrap_or_else(|e| panic!("{path}.lock: {e}"));
        let mut all: std::collections::BTreeSet<String> = std::fs::read_to_string(&path).unwrap_or_default().lines().map(String::from).collect();
        all.extend(meta.rt.native_ran());
        let text: String = all.into_iter().map(|n| n + "\n").collect();
        std::fs::write(&path, text).unwrap_or_else(|e| panic!("{path}: {e}"));
    }
    if std::env::var_os("LEAP_NATIVE_REPORT").is_none() { return; }
    if let Some(lib) = &meta.rt.host.native_lib {
        eprintln!("[native] library resident at the end: {} MB", lean_rt::native::mapped_resident(lib) >> 20);
        interpreted_report(&meta.rt);
    }
    if let Some((hits, recorded)) = meta.rt.prepared_counts() {
        eprintln!("[prepared] {hits} functions from the store, {recorded} prepared");
    }
}

/// The unverified externs the run's interpreted code has reached (`Rt::externs_reached`): each row's symbol and Lean
/// constant, in symbol order.
pub fn unverified_externs_reached<C: Core>() -> serde_json::Value {
    let Some(meta) = Meta::<C>::enter_alone() else { return serde_json::json!([]) };
    let rt = &meta.rt;
    let mut rows: Vec<(&str, &str)> = lean_rt::externs::table::<MetaHost<C>>().iter().chain(externs::table::<C>().iter())
        .filter(|x| x.status == lean_rt::externs::Status::Unverified)
        .filter(|x| rt.find_str(x.lean).is_some_and(|g| rt.externs_reached.contains(&g)))
        .map(|x| (x.symbol, x.lean)).collect();
    rows.sort();
    rows.dedup();
    serde_json::Value::Array(rows.into_iter().map(|(symbol, lean)| serde_json::json!({ "symbol": symbol, "lean": lean })).collect())
}

/// Read the input file associated with the active elaboration frame.
pub(super) fn with_file_source<C: Core, T>(f: impl FnOnce(&str) -> T) -> T {
    match Meta::<C>::loaded().then(Meta::<C>::enter_alone).flatten() {
        Some(meta) => f(unsafe { str_ref(meta.rt.host.source) }),
        None => f(""),
    }
}

fn set_source_file<C: Core>(rt: &mut Rt<MetaHost<C>>, file: &str, source: O) -> lean_rt::interp::R<()> {
    let out = rt.call(rt.host.fns.set_file, &[mk_string(file) as u64, source as u64, bx(0) as u64])?;
    rt.host.diagnostic_file = env::State(env::est_value(rt, out as O, "the source file")?);
    Ok(())
}

/// Checkpoint of `LeapMeta`'s cross-command frontend linter `IO.Ref`s
/// (`frontendLintCommands`, `frontendLinterStates`, `frontendCodeQualityEntryTasks`).
pub(crate) struct FrontendLinterCheckpoint {
    refs: Vec<(O, env::State)>,
}

const FRONTEND_LINTER_REFS: [&str; 3] = [
    "_private.LeapMeta.0.Leap.frontendLintCommands",
    "_private.LeapMeta.0.Leap.frontendLinterStates",
    "_private.LeapMeta.0.Leap.frontendCodeQualityEntryTasks",
];

/// Save `LeapMeta`'s cross-command frontend linter state at a command boundary.
pub(crate) fn save_frontend_linters<C: Core>(e: &mut Elab<C>) -> FrontendLinterCheckpoint {
    let Some(mut meta) = Meta::enter(e) else {
        return FrontendLinterCheckpoint { refs: Vec::new() };
    };
    let rt = &mut meta.rt;
    let mut refs = Vec::with_capacity(FRONTEND_LINTER_REFS.len());
    for name in FRONTEND_LINTER_REFS {
        if let Some(f) = rt.find_str(name)
            && let Ok(r) = rt.call(f, &[])
        {
            let r = r as O;
            refs.push((r, env::State::reference_value(r)));
        }
    }
    FrontendLinterCheckpoint { refs }
}

/// Restore `LeapMeta`'s cross-command frontend linter state and clear per-command host caches.
pub(crate) fn restore_frontend_linters<C: Core>(e: &mut Elab<C>, saved: &FrontendLinterCheckpoint) {
    let Some(mut meta) = Meta::enter(e) else { return };
    let rt = &mut meta.rt;
    rt.host.frozen_mctxs.clear();
    rt.host.info_projection = None;
    rt.host.info_history = Default::default();
    rt.host.deprecated_args.clear();
    rt.host.realization_snapshots.clear();
    // A native restore replaces the references' values: Lean code has taken none of them (`ref_set`'s protocol on a
    // shared reference), so each is swapped whole, its previous value released.
    for (r, val) in &saved.refs {
        let _ = lean_rt::prims::sys::swap_ref(rt, *r, val.clone().into_obj());
    }
}

/// The source backing the positioned syntax of a corpus diagnostic.
pub fn diagnostic_file<C: Core>(e: &mut Elab<C>, file: &str, text: &str) -> Result<(), String> {
    let Some(mut meta) = Meta::enter(e) else { return Ok(()) };
    let rt = &mut meta.rt;
    let source = mk_string(text);
    mark_persistent(source);
    rt.host.source = source;
    set_source_file(rt, file, source).map_err(|Trap(t)| t)
}

/// Lake's module settings for a module outside any Lake package: none, the frontend's own options alone.
const NO_LAKE_SETTINGS: &str = r#"{"settings":[],"package":null}"#;

/// The start of the current module of a file build, the file `file` with text `text`: Lean code runs in that file
/// (its source information spans `text`), after the initializers of the build's modules it imports, as Lean's
/// import runs them (`env::run_initializers`). Its options are the frontend's over Lake's `settings`, when it has
/// them (`options::prepare_import`).
pub fn begin_module<C: Core>(e: &mut Elab<C>, file: &str, text: &str, settings: Option<&str>) -> Result<(), String> {
    let module = e.module;
    e.deprecated_syntax = None;
    let settings = settings.unwrap_or(NO_LAKE_SETTINGS);
    let Some(mut meta) = Meta::enter(e) else {
        return Err("a file build's options require the module option registry".into());
    };
    if !file_build() {
        return Ok(());
    }
    let rt = &mut meta.rt;
    rt.host.frozen_mctxs.clear();
    rt.host.info_projection = None;
    rt.host.info_history = Default::default();
    rt.host.deprecated_args.clear();
    rt.host.realization_snapshots.clear();
    for (_, o) in rt.host.info_lasting_exprs.drain() {
        dec(o);
    }
    let source = mk_string(text);
    mark_persistent(source);
    rt.host.source = source;
    let r = set_source_file(rt, file, source)
        .and_then(|()| options::prepare_import(rt, settings))
        .map(|()| {
            let server = options::in_server(rt);
            rt.elab().m.set_server_level(module, server);
        })
        .and_then(|()| traces::begin_profile(rt))
        .and_then(|()| match env::run_initializers(rt, module)? {
            Ok(()) => Ok(()),
            Err(e) => env::io_error_trap(rt, e, "the imports' initializers"),
        })
        .and_then(|()| env::environment(rt, module))
        .and_then(|env| {
            options::apply_module(rt, &env)?;
            drop(options::install_package(rt, env)?);
            rt.call(rt.host.info_fns.reset_frontend_linters, &[bx(0) as u64, bx(0) as u64])
        })
        .and_then(|out| env::est_value(rt, out as O, "the frontend's linter state").map(dec))
        .map_err(|Trap(t)| format!("meta layer: {t}"));
    r
}

/// Record the files the module's Lean code opens for reading from here on (`IO.FS.Handle.mk`), on which a cached
/// artifact of it depends.
pub fn record_file_reads<C: Core>(e: &mut Elab<C>) {
    if let Some(mut meta) = Meta::enter(e) {
        meta.rt.io.observed = Some(Default::default());
    }
}

/// The files Lean code opened for reading since [`record_file_reads`], each once by canonical path, which ends the
/// recording.
pub fn take_file_reads<C: Core>(e: &mut Elab<C>) -> Vec<std::path::PathBuf> {
    let Some(mut meta) = Meta::enter(e) else { return Vec::new() };
    let observed = meta.rt.io.observed.take().unwrap_or_default();
    let mut reads: Vec<_> = observed.read.into_iter().map(|file| std::fs::canonicalize(&file).unwrap_or(file)).collect();
    reads.sort();
    reads.dedup();
    reads
}

/// Compacted regions exported for a module: its hot `.olean` parts (`Section::Entries`),
/// optional cold compiler/LSP `.olean` parts (`Section::ColdEntries`), and its IR (`Section::Ir`).
pub struct ExportedRegions {
    pub entries: lean_rt::region::Compacted,
    pub cold_entries: Option<lean_rt::region::Compacted>,
    /// Extension names present in `cold_entries` (empty when `cold_entries` is `None`).
    pub cold_entries_exts: Vec<String>,
    pub ir: lean_rt::region::Compacted,
    /// Extension names present in `ir`.
    pub ir_exts: Vec<String>,
    /// Names of `Lean.IR.declMapExt` declarations exported in `ir`.
    pub ir_decls: Vec<String>,
}

fn ir_summary(ir_root: O) -> (Vec<String>, Vec<String>) {
    let index = lean_rt::images::Images::index_entries(ir_root);
    let mut exts: Vec<String> = index.keys().cloned().collect();
    exts.sort_unstable();
    let decls = index
        .get("Lean.IR.declMapExt")
        .map_or_else(Vec::new, |&decls| unsafe {
            (0..array_size(decls))
                .map(|k| lean_rt::name::name_string(ctor_get(array_get(decls, k), 0)))
                .collect()
        });
    (exts, decls)
}

/// What the current module of a file build exports to the persistent extensions without records (the entries
/// `.olean` stores, `env::module_export`), as two compacted regions of Lean objects: one with `ModuleData.entries`
/// per olean level (`Section::Entries`), and one with IR entries (`Section::Ir`); the engine's terms in them become
/// Lean's own `Expr`s. The module's artifact holds both regions, and its importers map them from there
/// ([`install_module_entries`]).
pub fn export_module_entries<C: Core>(e: &mut Elab<C>, consts: &[crate::name::Name]) -> Result<Option<ExportedRegions>, String> {
    let module = e.m.st_ref().names.display(e.module).to_string();
    let is_module = e.module_file;
    let Some(mut meta) = Meta::enter(e) else { return Ok(None); };
    assert!(file_build(), "module entries outside a file build");
    let rt = &mut meta.rt;
    let (entries_raw, cold_raw, cold_entries_exts, ir_raw) = env::module_export(rt, is_module, consts).map_err(|Trap(t)| format!("meta layer: exporting entries: {t}"))?;
    let entries_root = env::State(entries_raw);
    let cold_root = cold_raw.map(env::State);
    let ir_root = env::State(ir_raw);
    let (ir_exts, ir_decls) = ir_summary(ir_root.0);
    let entries = compact_entries(rt, &module, entries_root.0)?;
    let cold_entries = cold_root.as_ref().map(|r| compact_entries(rt, &format!("{module}#cold"), r.0)).transpose()?;
    let ir = compact_entries(rt, &format!("{module}#ir"), ir_root.0)?;
    Ok(Some(ExportedRegions { entries, cold_entries, cold_entries_exts, ir, ir_exts, ir_decls }))
}

/// What stock's build of `module` exports to the persistent extensions without records (`env::stand_in_export`),
/// as the regions of a stand-in's artifact.
pub fn export_stand_in_entries<C: Core>(e: &mut Elab<C>, module: &str) -> Result<Option<ExportedRegions>, String> {
    let Some(mut meta) = Meta::enter(e) else { return Ok(None); };
    assert!(file_build(), "module entries outside a file build");
    let rt = &mut meta.rt;
    let (entries_raw, cold_raw, cold_entries_exts, ir_raw) = env::stand_in_export(rt, module)?;
    let entries_root = env::State(entries_raw);
    let cold_root = cold_raw.map(env::State);
    let ir_root = env::State(ir_raw);
    let (ir_exts, ir_decls) = ir_summary(ir_root.0);
    let entries = compact_entries(rt, module, entries_root.0)?;
    let cold_entries = cold_root.as_ref().map(|r| compact_entries(rt, &format!("{module}#cold"), r.0)).transpose()?;
    let ir = compact_entries(rt, &format!("{module}#ir"), ir_root.0)?;
    Ok(Some(ExportedRegions { entries, cold_entries, cold_entries_exts, ir, ir_exts, ir_decls }))
}

/// The files of a module of stock's build, each with the hash its build's trace recorded: its `.olean` parts (exported,
/// server, private; one outside the module system) and its `.ir.sig` and `.ir` (none when it has no IR); and the log
/// of its build, as its trace records it ([`StockFiles::messages`]).
pub struct StockFiles {
    pub olean: Vec<(std::path::PathBuf, u64)>,
    pub ir: Vec<(std::path::PathBuf, u64)>,
    log: serde_json::Value,
}

impl StockFiles {
    /// The files of the module whose `.olean` is `olean`, as the build's trace beside it (`.trace`) lists its outputs:
    /// each `HASH.EXT` is the file of extension `EXT` beside the `.olean`, which must hash to `HASH`.
    pub fn of(olean: &std::path::Path) -> Result<StockFiles, String> {
        let base = olean.with_extension("");
        let trace = base.with_extension("trace");
        let text = std::fs::read_to_string(&trace).map_err(|e| format!("{}: {e}", trace.display()))?;
        let mut json: serde_json::Value = serde_json::from_str(&text).map_err(|e| format!("{}: {e}", trace.display()))?;
        let outputs = &json["outputs"];
        let file = |v: &serde_json::Value| -> Result<(std::path::PathBuf, u64), String> {
            let s = v.as_str().ok_or_else(|| format!("{}: an output that is not a file's hash", trace.display()))?;
            let (hash, ext) = s.split_once('.').ok_or_else(|| format!("{}: output {s}", trace.display()))?;
            let hash = u64::from_str_radix(hash, 16).map_err(|_| format!("{}: output {s}", trace.display()))?;
            Ok((std::path::PathBuf::from(format!("{}.{ext}", base.display())), hash))
        };
        let olean = match &outputs["o"] {
            serde_json::Value::Array(parts) if (1..=3).contains(&parts.len()) => parts.iter().map(file).collect::<Result<Vec<_>, _>>()?,
            v @ serde_json::Value::String(_) => vec![file(v)?],
            _ => return Err(format!("{}: no `.olean` outputs", trace.display())),
        };
        let ir = match (&outputs["rs"], &outputs["r"]) {
            (serde_json::Value::Null, serde_json::Value::Null) => Vec::new(),
            (sig, ir) => vec![file(sig)?, file(ir)?],
        };
        Ok(StockFiles { olean, ir, log: json["log"].take() })
    }

    /// The messages the module's build logged, which Lake replays for it, as a build's `M.messages` holds them
    /// ([`trace_messages`]).
    pub fn messages(&self) -> String {
        trace_messages(&self.log)
    }
}

/// The messages of a Lake trace's `log`, its infos, warnings and errors in order, as `M.messages` holds a module's
/// (`LINE:COLUMN: SEVERITY: TEXT`): Lake logs each as `FILE.lean:LINE:COLUMN: TEXT`; one without a position keeps its text.
fn trace_messages(log: &serde_json::Value) -> String {
    let mut out = String::new();
    for entry in log.as_array().into_iter().flatten() {
        let (Some(level), Some(message)) = (entry["level"].as_str(), entry["message"].as_str()) else { continue };
        if !matches!(level, "info" | "warning" | "error") { continue; }
        let position = message.find(".lean:").and_then(|i| {
            let rest = &message[i + ".lean:".len()..];
            let (line, rest) = rest.split_once(':')?;
            let (column, text) = rest.split_once(": ")?;
            let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
            (digits(line) && digits(column)).then(|| (line, column, text))
        });
        match position {
            Some((line, column, text)) => out.push_str(&format!("{line}:{column}: {level}: {text}\n")),
            None => { out.push_str(message); out.push('\n'); }
        }
    }
    out
}

/// The toolchain whose stock files a build takes.
const STOCK_TOOLCHAIN: lean_rt::verified::Toolchain<'static> =
    lean_rt::verified::Toolchain { version: env!("LEAN_VERSION"), githash: env!("LEAN_GITHASH") };

/// A module of stock's build from its files `files`, read as files leap does not trust (`lean_rt::verified`), the
/// `module`-th of the build: what `LeapExport` exports of it ([`stock::StockModule`]) and its extension entries and IR
/// compacted for its artifact, laid out as [`export_stand_in_entries`] lays out a stand-in's.
pub fn stock_module<C: Core>(e: &mut Elab<C>, name: &str, files: &StockFiles, module: u32)
    -> Result<(stock::StockModule, ExportedRegions, StockImages), String>
{
    use lean_rt::verified::Image;
    let read = |files: &[(std::path::PathBuf, u64)]| {
        let files: Vec<(&std::path::Path, u64)> = files.iter().map(|(p, h)| (p.as_path(), *h)).collect();
        Image::read(&files, &STOCK_TOOLCHAIN).map_err(|r| r.0)
    };
    // The images live as long as the process, as a mapped image does: their objects are persistent, which the runtime
    // never frees, and caches of persistent objects (names, converted terms) are keyed by their addresses.
    let olean: &'static Image = read(&files.olean)?.into_immortal();
    let ir_image: Option<&'static Image> = if files.ir.is_empty() { None } else { Some(read(&files.ir)?.into_immortal()) };
    let ir_root = match ir_image {
        Some(ir) => Some(ir.module_data(files.ir.len() - 1).map_err(|e| format!("its IR: {e}"))?),
        None => None,
    };
    let mut meta = Meta::enter(e).ok_or("no meta layer")?;
    let rt = &mut meta.rt;
    let n = files.olean.len();
    let mut stock = stock::read(rt, &olean, n, module)?;
    // The entries of each part, as the parts' roots hold them, checked to be `ModuleData` by `stock::read`.
    let parts = [0, n.min(2) - 1, n - 1].map(|i| olean.root(i).downcast::<lean_rt::views::ModuleData>().expect("a part `stock::read` checked"));
    let ir_view = ir_root.unwrap_or(parts[2]);
    let current = rt.elab().module;
    let env = env::environment(rt, current).map_err(|t| t.0)?;
    stock.ir_uses = stock::ir_uses(rt, env.ref_handle(), ir_view).map_err(|t| format!("its IR: {}", t.0))?;
    stock.own_ir = stock::ir_names(rt, ir_view).map_err(|t| format!("its IR: {}", t.0))?;
    stock.compiler_uses = stock::compiler_uses(rt, parts[2]).map_err(|t| format!("its compiler data: {}", t.0))?;
    let (entries_root, cold_root, cold_entries_exts, ir_root) = env::stock_export(parts.map(|p| p.raw()), ir_root.map(|r| r.raw()));
    // Their entries are the images' objects, persistent: only the arrays made here go.
    let (entries_root, cold_root, ir_root) = (env::State(entries_root), cold_root.map(env::State), env::State(ir_root));
    let (ir_exts, ir_decls) = ir_summary(ir_root.0);
    let entries = compact_entries(rt, name, entries_root.0)?;
    let cold_entries = cold_root.as_ref().map(|r| compact_entries(rt, &format!("{name}#cold"), r.0)).transpose()?;
    let ir = compact_entries(rt, &format!("{name}#ir"), ir_root.0)?;
    Ok((stock, ExportedRegions { entries, cold_entries, cold_entries_exts, ir, ir_exts, ir_decls }, StockImages { olean, parts: n }))
}

/// Where the current module's imports define function `f`, which its compiled code may call ([`env::ir_definer`]): the
/// import whose compiled code it is; none when no import has it.
pub fn ir_definer<C: Core>(e: &mut Elab<C>, f: crate::name::Name) -> Result<Option<crate::name::Name>, String> {
    let module = e.module;
    let mut meta = Meta::enter(e).ok_or("no meta layer")?;
    env::ir_definer(&mut meta.rt, module, f).map_err(|t| t.0)
}

/// The interface of leap's compiled code of function `f` of module `definer`, from that module's own IR
/// ([`env::ir_head`]): LeapMeta's `irSig`, and with `via` its `irVia`; none when it has no IR of `f`.
pub fn ir_head<C: Core>(e: &mut Elab<C>, definer: crate::name::Name, f: crate::name::Name, via: bool) -> Result<Option<(String, Option<String>)>, String> {
    let mut meta = Meta::enter(e).ok_or("no meta layer")?;
    env::ir_head(&mut meta.rt, definer, f, via).map_err(|t| t.0)
}

/// Of each function of `names`, the interface (LeapMeta's `irSig` and `irVia`) of stock's build of a module, from its
/// files `files`, read as [`stock_module`] reads them; none for one it has no compiled code of. The image goes once read,
/// the one image of persistent objects the process frees: what is kept of it is strings made from it, and its objects
/// reach LeapMeta's `irHeadsAt` only, whose path hands the host none of them, so no address-keyed cache of the host
/// (`syntax::native_name`'s) names one, which would name another object once its memory is reused.
pub fn stock_ir_heads<C: Core>(e: &mut Elab<C>, files: &StockFiles, names: &[crate::name::Name])
    -> Result<Vec<Option<(String, Option<String>)>>, String>
{
    let parts = if files.ir.is_empty() { &files.olean } else { &files.ir };
    let paths: Vec<(&std::path::Path, u64)> = parts.iter().map(|(p, h)| (p.as_path(), *h)).collect();
    let image = lean_rt::verified::Image::read(&paths, &STOCK_TOOLCHAIN).map_err(|r| r.0)?;
    let root = image.module_data(parts.len() - 1).map_err(|e| format!("its IR: {e}"))?;
    let mut meta = Meta::enter(e).ok_or("no meta layer")?;
    let heads = stock::ir_heads_at(&mut meta.rt, root, names).map_err(|t| format!("its IR: {}", t.0))?;
    #[cfg(debug_assertions)]
    {
        let host = &meta.rt.host;
        let inside = |a: usize| image.spans().any(|r| r.contains(&a));
        assert!(!host.native_names.keys().any(|&a| inside(a)) && !host.persistent_name_memo.iter().any(|&(a, _)| a != 0 && inside(a)),
            "a name of a stock image that goes is in the host's name cache");
    }
    Ok(heads)
}

/// The verified images of a module of stock's build ([`stock_module`]), which its records are made from once its
/// constants are installed ([`StockImages::records`]).
pub struct StockImages {
    olean: &'static lean_rt::verified::Image,
    parts: usize,
}

impl StockImages {
    /// The records `TermElab.exportMeta` writes for the module `module`, the current one, whose constants are installed
    /// and whose extension entries are not ([`stock_records`]), begun as its header begins it (`begin_module`).
    pub fn records<C: Core>(&self, e: &mut Elab<C>, module: &str) -> Result<Vec<String>, String> {
        let name = crate::meta::discr::parse_name(&mut e.m.st().names, module);
        let mut meta = Meta::enter(e).ok_or("no meta layer")?;
        let rt = &mut meta.rt;
        let current = rt.elab().module;
        let env = env::environment(rt, current).map_err(|t| t.0)?;
        let n = self.parts;
        let levels = [0, n.min(2) - 1, n - 1].map(|i| self.olean.root(i).downcast::<lean_rt::views::ModuleData>().expect("a part `stock::read` checked"));
        stock_records(rt, env.0, levels, name).map_err(|t| format!("its records: {}", t.0))
    }
}

/// The records `TermElab.exportMeta` writes for `module`, known from its stock `.olean` data `levels` (exported, server
/// and private `ModuleData`, borrowed), made by LeapMeta's `stockModuleRecords` in the lane's environment `env`
/// (borrowed), which has the module's imports, their initializers run, and the module's constants.
pub fn stock_records<C: Core>(rt: &mut Rt<MetaHost<C>>, env: O, levels: [Ref<'_, lean_rt::views::ModuleData>; 3], module: crate::name::Name) -> lean_rt::interp::R<Vec<String>> {
    let f = fun(rt, "Leap.stockModuleRecords");
    let levels = Obj::array(levels.into_iter().map(|l| l.to_owned().erase()));
    let name = syntax::lean_name_owned(&mut rt.host, module);
    // The simp keys of `no_index` theorems run Lean's `MetaM`, whose contexts extend a frame's base: one of its own,
    // which the engine leaves as it was. A stock module's conversion runs outside any frame.
    if !rt.host.sync.versions.is_empty() {
        return lean_rt::interp::trap("a stock module's records inside a native frame");
    }
    // The records read the environment and change nothing in it: the frame's metavariables are undone, and an
    // environment the conversion changed traps.
    let saved = rt.elab().m.save();
    let stamp = { let e = rt.elab(); (e.m.environment_stamp(), e.aux_decls.len(), e.compile_queue.len(), e.new_entries.len()) };
    let base = state::record_base(rt);
    let out = base.and_then(|_| rt.call_borrowing(f, &[env as u64, levels.borrow().raw() as u64, name.borrow().raw() as u64, bx(0) as u64]));
    rt.host.sync.clear();
    let e = rt.elab();
    e.m.restore(saved);
    let after = (e.m.environment_stamp(), e.aux_decls.len(), e.compile_queue.len(), e.new_entries.len());
    drop(levels);
    if after != stamp {
        return lean_rt::interp::trap(format!("a stock module's records changed the environment: {stamp:?} to {after:?}"));
    }
    let out = env::est_value(rt, out? as O, "a stock module's records")?;
    let lines = unsafe { (0..array_size(out)).map(|i| str_ref(array_get(out, i)).to_owned()).collect() };
    dec(out);
    Ok(lines)
}

/// The objects reachable from `root` as a compacted region at `module`'s preferred address.
fn compact_entries<C: Core>(rt: &mut Rt<MetaHost<C>>, module: &str, root: O) -> Result<lean_rt::region::Compacted, String> {
    let hash = blake3::hash(module.as_bytes());
    // Keep preferred mappings below the 47-bit user-address ceiling, away from low executable mappings.
    let base = (1usize << 32) + (((u64::from_le_bytes(hash.as_bytes()[..8].try_into().expect("8 bytes")) % (1 << 30)) << 16) as usize);
    lean_rt::region::compact(root, base, &mut |o| handles::native_term(rt, unsafe { Ref::from_raw(o) }).map(Obj::into_raw).map_err(|Trap(t)| t))
        .map_err(|e| format!("meta layer: compacting the module's entries: {e}"))
}

/// Map `section` of the artifact of `module` at `path`, open as `file`, with the directory `directory`: the
/// region and its content hash.
fn map_region(module: &str, section: crate::artifact::Section, path: &std::path::Path, file: &std::fs::File, directory: &crate::artifact::Directory) -> Result<(lean_rt::region::Region, [u8; 32]), String> {
    let (offset, len, hash) = directory.place(section).map_err(|e| format!("{module}: {e}"))?;
    let cached = cached_region_header(&hash).map(|c| lean_rt::region::CachedHeader { base: c.base, root_rel: c.root_rel });
    let region = lean_rt::region::map_section_cached(path, file, offset, len, &hash, cached)
        .map_err(|e| format!("{module}: mapping its {section:?}: {e}"))?;
    Ok((region, hash))
}

fn pending_ir_of(
    artifact: &crate::artifact::Artifact,
    ir_immutable: Option<bool>,
    ir_exts: Option<Vec<String>>,
    ir_decls: Option<Vec<String>>,
) -> Option<env::PendingModuleIr> {
    let (offset, len, hash) = artifact.place(crate::artifact::Section::Ir).ok()?;
    Some(env::PendingModuleIr { path: artifact.path.clone(), offset, len, hash, immutable: ir_immutable, exts: ir_exts, decls: ir_decls })
}

fn pending_cold_of(
    artifact: &crate::artifact::Artifact,
    cold_entries_immutable: Option<bool>,
    cold_entries_exts: Option<Vec<String>>,
) -> Option<env::PendingModuleColdEntries> {
    let (offset, len, hash) = artifact.place(crate::artifact::Section::ColdEntries).ok()?;
    Some(env::PendingModuleColdEntries {
        path: artifact.path.clone(),
        offset,
        len,
        hash,
        immutable: cold_entries_immutable,
        exts: cold_entries_exts,
    })
}

/// Install the entries of a module built on our stack, from its artifact, for the modules after it
/// ([`env::install_pending_module_entries`]): its `Section::Entries`, `Section::ColdEntries`, and `Section::Ir`
/// stay unmapped in the zygote and are mapped lazily in the first lane that reads them.
#[allow(clippy::too_many_arguments)]
pub(crate) fn install_module_entries<C: Core>(
    e: &mut Elab<C>, module: &str, artifact: &crate::artifact::Artifact,
    entries_immutable: Option<bool>, cold_entries_immutable: Option<bool>,
    cold_entries_exts: Option<Vec<String>>, ir_immutable: Option<bool>,
    ir_exts: Option<Vec<String>>, ir_decls: Option<Vec<String>>,
) -> Result<(), String> {
    let Some(mut meta) = Meta::enter(e) else { return Ok(()); };
    let has_cold_split = cold_entries_exts.is_some() || artifact.has_section(crate::artifact::Section::ColdEntries);
    let pending_cold = pending_cold_of(artifact, cold_entries_immutable, cold_entries_exts);
    let pending_ir = pending_ir_of(artifact, ir_immutable, ir_exts, ir_decls);
    if pending_ir.is_some() {
        let (offset, len, mut content) = artifact.place(crate::artifact::Section::Entries)
            .map_err(|e| format!("{module}: {e}"))?;
        let pending_entries = env::PendingModuleEntries {
            path: artifact.path.clone(),
            offset,
            len,
            hash: content,
            immutable: entries_immutable,
        };
        if pending_cold.is_some() || pending_ir.is_some() {
            let mut h = blake3::Hasher::new();
            h.update(&content);
            if let Some(cold) = &pending_cold {
                h.update(&cold.hash);
            }
            if let Some(ir) = &pending_ir {
                h.update(&ir.hash);
            }
            content = *h.finalize().as_bytes();
        }
        env::install_pending_module_entries(&mut meta.rt, module, pending_entries, content, pending_cold, has_cold_split, pending_ir);
        return Ok(());
    }
    let (region, content) = map_region(module, crate::artifact::Section::Entries, &artifact.path, &artifact.file, artifact.directory())?;
    let immutable = entries_immutable.unwrap_or_else(|| !lean_rt::region::holds_mutable_cells(&region));
    env::install_module_entries(&mut meta.rt, module, region, content, immutable, pending_cold, has_cold_split, None);
    Ok(())
}

/// How the IR a file build exported for `module` differs from stock's `.ir` (`env::ir_difference`); `None` without the
/// meta layer.
pub fn module_ir_difference<C: Core>(e: &mut Elab<C>, module: &str, known: &[(crate::name::Name, crate::name::Name)]) -> Option<Result<env::IrDifference, String>> {
    let mut meta = Meta::enter(e)?;
    if !file_build() {
        return None;
    }
    Some(env::ir_difference(&mut meta.rt, module, known))
}

/// How Lean code runs (`LEAP_NATIVE`): from native code where the environment's library has some (unset), from IR
/// only (`off`: the interpreter, the reference tier), or from a library whose functions mark that they ran
/// (`profile`, for `LEAP_NATIVE_HOT_OUT`).
#[derive(Clone, Copy, PartialEq)]
enum NativeMode { On, Off, Profile }

fn native_mode() -> NativeMode {
    match std::env::var("LEAP_NATIVE").as_deref() {
        Err(_) => NativeMode::On,
        Ok("off") => NativeMode::Off,
        Ok("profile") => {
            assert!(std::env::var_os("LEAP_NATIVE_HOT_OUT").is_some(), "LEAP_NATIVE=profile writes the functions that ran to LEAP_NATIVE_HOT_OUT, which is unset");
            NativeMode::Profile
        }
        Ok(v) => panic!("LEAP_NATIVE={v}: unset (native code), off (the interpreter) or profile"),
    }
}

/// Whether module `name` is Lean's own (its toolchain's `Init`, `Std`, `Lean` and `Lake`).
fn core_module(name: &str) -> bool {
    matches!(name.split('.').next(), Some("Init" | "Std" | "Lean" | "Lake"))
}

/// Whether module `name` comes with the toolchain leap runs: Lean's own and the meta layer's (`LeapMeta`), whose code the
/// environment's library compiles ahead.
pub(crate) fn toolchain_module(name: &str) -> bool {
    core_module(name) || name.split('.').next() == Some("LeapMeta")
}

/// This machine's cache of what leap prepares from content: native libraries (`native/`), the interpreter's
/// prepared code (`prepared/`) and image hashes.
pub(crate) fn cache_dir() -> std::path::PathBuf {
    std::path::PathBuf::from(std::env::var("HOME").expect("HOME")).join(".cache/leap")
}

/// The startup cache directory of `key` (`startup/` in [`cache_dir`], named by the key's first 16 bytes), created and
/// marked used now. A process reads and writes its startup caches while it starts, so [`prune_startup`] removes the
/// directories that are not among the most recently used and that no process has used for a day. Processes prune
/// concurrently: a directory or file another process removes in between is gone, a cache miss for whoever reads it,
/// and the cache files are each written beside their place and renamed into it.
pub(crate) fn startup_cache(key: &blake3::Hash) -> std::path::PathBuf {
    let root = cache_dir().join("startup");
    let dir = root.join(lean_rt::native::hex(&key.as_bytes()[..16]));
    let now = std::time::SystemTime::now();
    // A pruning process may remove an idle directory between its creation and its use mark: then it is made again.
    loop {
        std::fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
        match std::fs::File::open(&dir).and_then(|d| d.set_modified(now)) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            r => r.unwrap_or_else(|e| panic!("{}: {e}", dir.display())),
        }
        break;
    }
    prune_startup(&root, now).unwrap_or_else(|e| panic!("{}: {e}", root.display()));
    dir
}

/// Remove the directories in `root` beyond the 8 most recently used that were last used a day or more before `now`.
/// An entry another process removes meanwhile is skipped; `root` itself is never removed.
fn prune_startup(root: &std::path::Path, now: std::time::SystemTime) -> std::io::Result<()> {
    let gone = |e: &std::io::Error| e.kind() == std::io::ErrorKind::NotFound;
    let mut dirs = Vec::new();
    for entry in std::fs::read_dir(root)? {
        let entry = match entry { Err(e) if gone(&e) => continue, r => r? };
        let used = match entry.metadata().and_then(|m| if m.is_dir() { m.modified().map(Some) } else { Ok(None) }) {
            Err(e) if gone(&e) => continue,
            r => r?,
        };
        if let Some(used) = used { dirs.push((used, entry.path())); }
    }
    dirs.sort_by(|a, b| b.0.cmp(&a.0));
    let idle = |used: std::time::SystemTime| now.duration_since(used).unwrap_or_default() >= std::time::Duration::from_secs(24 * 3600);
    for (used, dir) in dirs.into_iter().skip(8) {
        // Its use mark again, as late as possible: a process may have taken the directory since it was listed.
        if !idle(used) || !std::fs::metadata(&dir).and_then(|m| m.modified()).is_ok_and(idle) { continue; }
        match std::fs::remove_dir_all(&dir) {
            Err(e) if gone(&e) => {}
            r => r?,
        }
    }
    Ok(())
}

#[cfg(test)]
mod trace_messages_tests {
    /// A trace's infos, warnings and errors become the module's messages; its command line (a `trace`) does not.
    #[test]
    fn trace_messages() {
        let log = serde_json::json!([
            {"level": "trace", "message": ".> LEAN_PATH=/x lean A/B.lean"},
            {"level": "warning", "message": "A/B.lean:550:10: `if_pos` has been deprecated\n\nHint: replace it"},
            {"level": "info", "message": "A/B.lean:3:0: 3"},
            {"level": "error", "message": "no position"},
        ]);
        assert_eq!(super::trace_messages(&log),
            "550:10: warning: `if_pos` has been deprecated\n\nHint: replace it\n3:0: info: 3\nno position\n");
    }
}

#[cfg(test)]
mod startup_cache_tests {
    use std::time::{Duration, SystemTime};

    /// Of directories idle for two days, the 8 most recently used stay; a directory used within the day stays
    /// whatever its rank.
    #[test]
    fn prune_keeps_the_recent_and_the_eight_most_recently_used() {
        let root = std::env::temp_dir().join(format!("leap-startup-prune-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let now = SystemTime::now();
        let day = Duration::from_secs(24 * 3600);
        for k in 0..12u64 {
            let dir = root.join(format!("{k:02}"));
            std::fs::create_dir_all(&dir).unwrap();
            // 00 was used an hour ago, the others two days ago and more, 01 the most recently of those.
            let used = if k == 0 { now - Duration::from_secs(3600) } else { now - 2 * day - Duration::from_secs(k * 60) };
            std::fs::File::open(&dir).unwrap().set_modified(used).unwrap();
        }
        super::prune_startup(&root, now).unwrap();
        let mut left: Vec<String> = std::fs::read_dir(&root).unwrap().map(|e| e.unwrap().file_name().into_string().unwrap()).collect();
        left.sort();
        assert_eq!(left, ["00", "01", "02", "03", "04", "05", "06", "07"]);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// An entry that is gone by the time it is examined (here a link to nothing, as a directory another process removed
    /// after the listing) is skipped, not an error.
    #[test]
    fn prune_skips_entries_removed_meanwhile() {
        let root = std::env::temp_dir().join(format!("leap-startup-gone-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("kept")).unwrap();
        std::os::unix::fs::symlink(root.join("removed"), root.join("gone")).unwrap();
        super::prune_startup(&root, SystemTime::now()).unwrap();
        assert!(root.join("kept").is_dir());
        std::fs::remove_dir_all(&root).unwrap();
    }
}

/// The toolchain's modules on the Lean path `path`: every module of Lean's own (`core_module`) in the directory that has
/// `Init`, and the meta layer's in the directory that has `LeapMeta`, by name, with their paths without extension.
fn toolchain_images(path: &str) -> Vec<(String, std::path::PathBuf)> {
    let dir_of = |root: &str| path.split(':').map(std::path::Path::new).find(|d| d.join(root).with_extension("olean").exists())
        .unwrap_or_else(|| panic!("no {root}.olean on LEAP_LEAN_PATH {path}"));
    let mut found: Vec<(String, std::path::PathBuf)> = Vec::new();
    // Our stack's toolchain is its set's, LeapMeta included once the set has it (the leapmeta part), else on the path.
    let dirs = match toolchain_set() {
        Some(set) => {
            found.extend(set.iter().filter(|(n, _)| toolchain_module(n)).map(|(n, d)| (n.clone(), d.path.clone())));
            if set.contains_key("LeapMeta") { vec![] } else { vec![dir_of("LeapMeta")] }
        }
        None => vec![dir_of("Init"), dir_of("LeapMeta")],
    };
    for dir in dirs {
        let mut todo = vec![dir.to_path_buf()];
        while let Some(d) = todo.pop() {
            for e in std::fs::read_dir(&d).unwrap_or_else(|e| panic!("{}: {e}", d.display())).flatten() {
                let p = e.path();
                if e.file_type().is_ok_and(|t| t.is_dir()) {
                    todo.push(p);
                } else if p.extension().is_some_and(|x| x == "olean") {
                    let stem = p.with_extension("");
                    let name = stem.strip_prefix(dir).unwrap().components().map(|c| c.as_os_str().to_string_lossy().into_owned()).collect::<Vec<_>>().join(".");
                    if toolchain_module(&name) { found.push((name, stem)); }
                }
            }
        }
    }
    found.sort_unstable();
    found.dedup_by(|a, b| a.0 == b.0);
    found
}

/// The native library of the toolchain on the Lean path `path` (`toolchain_images`) for this binary: in `native/` next
/// to the binary, keyed by the binary's content, the toolchain's images and `profile`. Installing leap builds it
/// (`elab/native.sh`); a run that finds it missing builds it first, by `leap-elab native-env` in a process of its own
/// (uncharged to the run).
fn toolchain_library(path: &str, hashes: &mut lean_rt::native::HashCache, profile: bool) -> std::path::PathBuf {
    let lib = toolchain_library_path(path, hashes, profile);
    if lean_native::used(&lib) { return lib; }
    // Unit tests run in the test harness's executable, which has no leap-elab commands: they build in process.
    #[cfg(test)]
    native_env(&if profile { vec!["profile".to_string()] } else { Vec::new() });
    #[cfg(not(test))]
    {
        let exe = std::env::current_exe().expect("this executable");
        let status = std::process::Command::new(exe).arg("native-env").args(profile.then_some("profile")).status().expect("running leap-elab native-env");
        assert!(status.success(), "building the toolchain's native library failed ({status}); LEAP_NATIVE=off runs without native code");
    }
    assert!(lib.exists(), "building the toolchain's native library made no {}", lib.display());
    lib
}

fn toolchain_library_path(path: &str, hashes: &mut lean_rt::native::HashCache, profile: bool) -> std::path::PathBuf {
    let exe = std::env::current_exe().expect("this executable");
    let binary = hashes.file(&exe).unwrap_or_else(|e| panic!("{}: {e}", exe.display()));
    let images = toolchain_images(path).into_iter().map(|(name, p)| {
        let hash = artifact_ir_hash(&name).unwrap_or_else(|| hashes.hash(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display())));
        (name, hash)
    });
    let key = lean_native::toolchain_key(&binary, images, profile);
    exe.parent().expect("the binary's directory").join("native").join(format!("{key}.so"))
}

/// `leap-elab native-env [profile]`: build the native library of the toolchain on `LEAP_LEAN_PATH` for this binary
/// (`toolchain_library`), each function marking that it ran with `profile` (`LEAP_NATIVE=profile`), unless it exists;
/// one process at a time. Then removes the other libraries next to it unused for an hour.
pub fn native_env(args: &[String]) {
    let profile = match args {
        [] => false,
        [p] if p == "profile" => true,
        _ => panic!("leap-elab native-env [profile]"),
    };
    let path = runtime_search_path().expect("LEAP_TOOLCHAIN or LEAP_LEAN_PATH");
    let cache = cache_dir();
    std::fs::create_dir_all(&cache).unwrap_or_else(|e| panic!("{}: {e}", cache.display()));
    let mut hashes = lean_rt::native::HashCache::open(cache.join("image-hashes"));
    let lib = toolchain_library_path(&path, &mut hashes, profile);
    hashes.save();
    let dir = lib.parent().unwrap();
    std::fs::create_dir_all(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
    let lock = std::fs::File::create(lib.with_extension("lock")).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
    if unsafe { libc::flock(std::os::fd::AsRawFd::as_raw_fd(&lock), libc::LOCK_EX) } != 0 {
        panic!("locking {}: {}", dir.display(), std::io::Error::last_os_error());
    }
    if !lean_native::used(&lib) {
        let names: Vec<String> = toolchain_images(&path).into_iter().map(|(name, _)| name).collect();
        // The functions the runtime does not run from their IR: those the meta layer registers, over every toolchain module.
        let (rt, _) = load_rt::<crate::meta::Meta>(load_images(&path, names.clone()), None);
        let indirect = rt.not_from_ir().into_iter().collect();
        drop(rt);
        let roots: Vec<O> = names.iter().map(|n| mk_name(n)).collect();
        let images = Images::imported(path.split(':').map(Into::into).collect(), &roots, &mut artifact_image).unwrap_or_else(|e| panic!("loading the toolchain's images: {e}"));
        // An artifact's image is named by its artifact's hash, as the runtime names it.
        let image_hash = |name: &str, p: &std::path::Path| artifact_ir_hash(name).map_or_else(|| lean_rt::native::image_hash(p).map_err(|e| e.to_string()), Ok);
        lean_native::build_env(&images, &image_hash, profile, indirect, &cache.join("native"), &lib).unwrap_or_else(|e| panic!("{e}"));
    }
    lean_native::prune_libraries(dir, std::time::Duration::from_secs(3600));
}

/// Run the module's program with the shell arguments `args` (`env::run_module_main`), `IO.appPath` being `app_path`:
/// its exit code.
/// What the program observed of the world outside the process is written to the file `observed` as JSON
/// (`lean_rt::prims::io::Observed`) once it returns.
pub(crate) fn run_main<C: Core>(e: &mut Elab<C>, args: &[String], app_path: &str, observed: &std::path::Path) -> Result<u32, String> {
    let mut meta = Meta::enter(e).ok_or("running `main` needs the meta layer")?;
    meta.rt.io.observed = Some(Default::default());
    let code = env::run_module_main(&mut meta.rt, args, app_path).map_err(|lean_rt::interp::Trap(msg)| msg)?;
    let record = meta.rt.io.observed.take().expect("the program's observations");
    std::fs::write(observed, serde_json::to_vec(&record).expect("observations as JSON")).expect("write the program's observations");
    Ok(code)
}

/// Install the entries of a stand-in this process just installed, from its artifact.
#[allow(clippy::too_many_arguments)]
pub(crate) fn install_stand_in_entries<C: Core>(
    e: &mut Elab<C>, module: &str, artifact: &crate::artifact::Artifact,
    cold_entries_immutable: Option<bool>, cold_entries_exts: Option<Vec<String>>,
    ir_immutable: Option<bool>, ir_exts: Option<Vec<String>>, ir_decls: Option<Vec<String>>,
) -> Result<(), String> {
    let mut meta = Meta::enter(e).ok_or("a file build without the meta layer")?;
    let (region, _) = map_region(module, crate::artifact::Section::Entries, &artifact.path, &artifact.file, artifact.directory())?;
    let has_cold_split = cold_entries_exts.is_some() || artifact.has_section(crate::artifact::Section::ColdEntries);
    let pending_cold = pending_cold_of(artifact, cold_entries_immutable, cold_entries_exts);
    let pending_ir = pending_ir_of(artifact, ir_immutable, ir_exts, ir_decls);
    env::add_stand_in_entries(&mut meta.rt, module, region.root, pending_cold, has_cold_split, pending_ir);
    Ok(())
}

/// A module of the build's dependency set that the build made: its artifact, with the header (its direct imports among
/// them) and directory the set read of it, and whether it is a module of the module system, as its image's `ModuleData`
/// has them.
#[derive(Clone)]
pub struct DependencyImage {
    pub path: std::path::PathBuf,
    pub hash: [u8; 32],
    pub header: crate::artifact::Header,
    pub directory: crate::artifact::Directory,
    pub is_module: bool,
}

/// A file build's imports for the meta layer (the dependencies' modules its project imports; `run` reads them from
/// `LEAP_LEAN_IMPORTS`), before the meta layer loads. The build's own modules are then outside the meta layer's
/// imports: entering a module whose view has them leaves their entries to the engine. The dependency set's modules
/// the build made (`dependencies`) are images made from their artifacts; its stand-ins are stock's images.
/// The modules stock's `lean` initializes at startup, its executable linking their import closure.
pub const STOCK_STARTUP_ROOTS: [&str; 3] = ["Init", "Std", "Lean"];

/// This process runs a program (`--run-main`), whose static imports are the startup roots: the build maps its whole
/// dependency set, since the program may import any of it at run time.
pub fn set_running_program() {
    RUNNING_PROGRAM.set(true);
}

/// Whether this process runs a program (`--run-main`): its Lean code runs outside any native frame.
pub(super) fn running_program() -> bool {
    RUNNING_PROGRAM.get()
}

/// Whether each image's initializers run at start: those of `roots`' import closure, `LeapMeta`'s among them, or every
/// image's without roots ([`STARTUP_ROOTS`]).
fn initialized_at_start(im: &lean_rt::images::Images, roots: Option<&[String]>) -> Vec<bool> {
    let modules = im.modules();
    let Some(roots) = roots else { return vec![true; modules.len()] };
    let index: FxHashMap<String, usize> = modules.iter().enumerate().map(|(i, m)| (name_string(m.name), i)).collect();
    let mut seen = vec![false; modules.len()];
    let mut todo: Vec<usize> = roots.iter().map(String::as_str).chain(["LeapMeta"]).filter_map(|r| index.get(r).copied()).collect();
    while let Some(i) = todo.pop() {
        if std::mem::replace(&mut seen[i], true) { continue; }
        let imports = unsafe { ctor_get(modules[i].ir.root, lean_rt::region::module_data::IMPORTS) };
        for k in 0..unsafe { array_size(imports) } {
            let m = name_string(unsafe { ctor_get(array_get(imports, k), 0) });
            if let Some(&j) = index.get(&m) { todo.push(j); }
        }
    }
    seen
}

pub fn set_build_imports(names: &[String], startup: Vec<String>, build_modules: &[String], dependencies: Vec<(String, DependencyImage)>, stage0: bool) {
    IMPORTS.with(|i| *i.borrow_mut() = Some(names.to_vec()));
    STARTUP_ROOTS.with(|r| *r.borrow_mut() = Some(startup));
    STAGE0.set(stage0);
    BUILD_MODULES.with(|b| *b.borrow_mut() = build_modules.iter().cloned().collect());
    DEPENDENCY_IMAGES.with(|d| *d.borrow_mut() = dependencies.into_iter().collect());
}

/// The image of `module`, a module the build's dependency set built, made from its artifact: each `.olean` part a
/// `ModuleData` of the module's imports and the entries its artifact holds for that part, its constants the native
/// environment's, which the `ModuleData` Lean code gets for it makes on first access (`env::artifact_module_data`). Its IR is the artifact's, but for the modules of stock's toolchain, whose IR is the runtime's own
/// program (stock's `.ir` on the search path), as Lean's executable links them. Our stack's toolchain ([`toolchain_set`])
/// is its artifacts' images, IR included.
fn artifact_image(module: &str) -> Option<lean_rt::images::Provided> {
    let toolchain = toolchain_set();
    let built = toolchain.as_ref().and_then(|t| t.get(module).cloned());
    let complete = toolchain.as_ref().is_some_and(|t| t.contains_key("LeapMeta"));
    let d = match (DEPENDENCY_IMAGES.with(|d| d.borrow().get(module).cloned()), built) {
        (Some(d), Some(t)) if d.hash != t.hash => panic!("{module}: the dependency set's build ({}) is not the toolchain's ({})",
            crate::artifact::hex(&d.hash), crate::artifact::hex(&t.hash)),
        (Some(d), _) | (None, Some(d)) => d,
        (None, None) if complete => panic!("{module}: no artifact in the toolchain or the dependency set"),
        (None, None) => return None,
    };
    let file = std::fs::File::open(&d.path).unwrap_or_else(|e| panic!("{module}: {}: {e}", d.path.display()));
    let (region, entries_hash) = map_region(module, crate::artifact::Section::Entries, &d.path, &file, &d.directory).unwrap_or_else(|e| panic!("{e}"));
    let cached_entries = cached_region_header(&entries_hash);
    let mut parts_rel = cached_entries.map_or([0; 4], |c| c.parts_rel);
    let arr = lean_rt::prims::array::mk_array;
    let imports: Vec<O> = d.header.direct.iter().map(|i| env::import_obj(lean_rt::images::mk_name(&i.module), i.all, i.public, i.meta)).collect();
    let imports = arr(&imports);
    mark_persistent(imports);
    let wrap_entries = |reg: lean_rt::region::Region, entries: O| {
        let empty = [arr(&[]), arr(&[]), arr(&[])];
        // `ModuleData`: imports, constNames, constants, extraConstNames, entries; isModule.
        let data = env::mk(0, &[imports, empty[0], empty[1], empty[2], entries], 1);
        unsafe { *ctor_scalar(data, 5, 0) = d.is_module as u8 };
        mark_persistent(data);
        lean_rt::region::Region { root: data, ..reg }
    };
    let part = |reg: lean_rt::region::Region, rels: &mut [usize; 4], k: usize| {
        let entries = if reg.begin == reg.base
            && let Some(ptr) = lean_rt::region::decode_ptr(&reg, rels[k])
        {
            ptr
        } else {
            let ptr = unsafe { ctor_get(reg.root, k) };
            if reg.begin == reg.base
                && let Some(rel) = lean_rt::region::encode_ptr(&reg, ptr)
            {
                rels[k] = rel;
            }
            ptr
        };
        wrap_entries(reg, entries)
    };
    let olean = [part(region, &mut parts_rel, 0), part(region, &mut parts_rel, 1), part(region, &mut parts_rel, 2)];
    let cold_olean = d.directory.has_section(crate::artifact::Section::ColdEntries).then(|| {
        let (cold_region, cold_hash) = map_region(module, crate::artifact::Section::ColdEntries, &d.path, &file, &d.directory)
            .unwrap_or_else(|e| panic!("{e}"));
        let mut cold_parts = cached_region_header(&cold_hash).map_or([0; 4], |c| c.parts_rel);
        let out = [
            part(cold_region, &mut cold_parts, 0),
            part(cold_region, &mut cold_parts, 1),
            part(cold_region, &mut cold_parts, 2),
        ];
        if cold_region.begin == cold_region.base
            && let Some(root_rel) = lean_rt::region::encode_ptr(&cold_region, cold_region.root)
        {
            record_region_header(cold_hash, CachedSectionMeta { base: cold_region.base, root_rel, parts_rel: cold_parts });
        }
        out
    });
    let ir = (complete || artifact_ir(module)).then(|| {
        if d.directory.has_section(crate::artifact::Section::Ir) {
            let (ir_region, ir_hash) = map_region(module, crate::artifact::Section::Ir, &d.path, &file, &d.directory)
                .unwrap_or_else(|e| panic!("{e}"));
            if ir_region.begin == ir_region.base
                && cached_region_header(&ir_hash).is_none()
                && let Some(root_rel) = lean_rt::region::encode_ptr(&ir_region, ir_region.root)
            {
                record_region_header(ir_hash, CachedSectionMeta { base: ir_region.base, root_rel, parts_rel: [0; 4] });
            }
            wrap_entries(ir_region, ir_region.root)
        } else {
            part(region, &mut parts_rel, 3)
        }
    });
    if region.begin == region.base
        && let Some(root_rel) = lean_rt::region::encode_ptr(&region, region.root)
    {
        record_region_header(entries_hash, CachedSectionMeta { base: region.base, root_rel, parts_rel });
    }
    Some(lean_rt::images::Provided { ir, olean, cold_olean, path: d.path })
}

/// The toolchain our stack built, by module: `LEAP_TOOLCHAIN` names a dependency set of Lean core's modules, whose
/// images, IR included, are made from their artifacts ([`artifact_image`]), and the native library is compiled from
/// that IR (`native_env`), so the code run and the entries read are one build's. `None`: stock's toolchain, on
/// `LEAP_LEAN_PATH`.
fn toolchain_set() -> Option<std::rc::Rc<FxHashMap<String, DependencyImage>>> {
    TOOLCHAIN.with(|t| t.get_or_init(|| {
        let dir = std::env::var_os("LEAP_TOOLCHAIN")?;
        let dir = std::path::Path::new(&dir);
        let set = crate::build::deps::DependencySet::load(dir);
        let complete = set.names().any(|m| m == "LeapMeta");
        if complete {
            let path = dir.join("leapmeta-key");
            let key = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            assert_eq!(key.trim(), env!("LEAP_META_KEY"), "{}: LeapMeta source key differs from this binary's", path.display());
            for module in &set.modules {
                assert_eq!(module.header.origin, crate::artifact::Origin::Built, "{}: stand-in in the artifact toolchain", module.header.module);
            }
            if let Err(e) = crate::build::deps::toolchain_programs(dir) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
        }
        let is_modules: Vec<bool> = if complete {
            let key = set.key();
            let cache_path = cache_dir()
                .join("set-indices")
                .join(format!("toolchain-is-module-{}.bin", crate::artifact::hex(&key)));
            let cached = std::fs::read(&cache_path)
                .ok()
                .and_then(|bytes| bincode::deserialize::<Vec<bool>>(&bytes).ok())
                .filter(|v| v.len() == set.modules.len());
            if let Some(flags) = cached {
                flags
            } else {
                let flags: Vec<bool> = DEPENDENCY_IMAGES.with(|deps| {
                    let deps = deps.borrow();
                    let all_present = set.modules.iter().all(|m| {
                        deps.get(&m.header.module).is_some_and(|d| d.hash == m.hash)
                    });
                    if all_present {
                        Some(set.modules.iter().map(|m| deps[&m.header.module].is_module).collect())
                    } else {
                        None
                    }
                }).unwrap_or_else(|| set.module_data().into_iter().map(|d| d.is_module()).collect());
                if let Some(parent) = cache_path.parent()
                    && std::fs::create_dir_all(parent).is_ok()
                    && let Ok(bytes) = bincode::serialize(&flags)
                {
                    let tmp = cache_path.with_extension(format!("bin.tmp.{}", std::process::id()));
                    if std::fs::write(&tmp, &bytes).is_ok() {
                        let _ = std::fs::rename(&tmp, &cache_path);
                    }
                }
                flags
            }
        } else {
            let data = set.module_data();
            TOOLCHAIN_RENAMES.with(|r| *r.borrow_mut() = set.modules.iter().zip(&data)
                .flat_map(|(m, d)| d.renames.iter().map(|(s, o)| (m.header.module.clone(), s.clone(), o.clone()))).collect());
            data.into_iter().map(|d| d.is_module()).collect()
        };
        let images = set.modules.iter().zip(is_modules).map(|(m, is_module)| (m.header.module.clone(), DependencyImage {
            path: m.path.clone(), hash: m.hash, header: m.header.clone(), directory: m.directory.clone(),
            is_module,
        })).collect();
        Some(std::rc::Rc::new(images))
    }).clone())
}

/// A complete artifact toolchain needs a search path only for optional stock comparisons.
fn runtime_search_path() -> Option<String> {
    std::env::var("LEAP_LEAN_PATH").ok().or_else(|| {
        toolchain_set().is_some_and(|set| set.contains_key("LeapMeta")).then(String::new)
    })
}

/// The one-time seed build runs stock's LeapMeta against the artifact toolchain. Each stock name its modules rename that names
/// no function of its own runs ours, when the two have one calling convention: stock's IR declaration (its module's
/// `.ir` of stock's toolchain on `path`) and ours take the same parameter types, borrowed alike, and return the same
/// type. A pair that differs stays unaliased (a call of the stock name is a missing function), and the load says so.
fn alias_stock_names<C: Core>(rt: &mut Rt<MetaHost<C>>, path: &str) {
    if toolchain_set().is_none_or(|set| set.contains_key("LeapMeta")) { return; }
    let pairs = TOOLCHAIN_RENAMES.with(|r| r.borrow().clone());
    if pairs.is_empty() { return; }
    let stock = path.split(':').find(|d| std::path::Path::new(d).join("Init.olean").exists())
        .unwrap_or_else(|| panic!("LEAP_LEAN_PATH {path} has no stock toolchain, whose IR checks the renamed names' calling conventions"));
    let mut modules: Vec<&str> = pairs.iter().map(|(m, _, _)| m.as_str()).collect();
    modules.sort_unstable();
    modules.dedup();
    let roots: Vec<O> = modules.iter().map(|m| mk_name(m)).collect();
    let stock_images = Images::imported(vec![stock.into()], &roots, &mut |_| None).unwrap_or_else(|e| panic!("stock's toolchain IR: {e}"));
    let mut heads: FxHashMap<String, (Vec<(lean_rt::ir::Ty, bool)>, lean_rt::ir::Ty)> = FxHashMap::default();
    for m in stock_images.modules() {
        let Some(decls) = Images::ir_decls(m) else { continue };
        for d in decls.iter() {
            let h = lean_rt::ir::decode_head(d);
            heads.insert(name_string(h.name()), (h.params.iter().map(|p| (p.ty, p.borrow)).collect(), h.ret));
        }
    }
    let mut differing = Vec::new();
    fn name(v: &serde_json::Value) -> O {
        v.as_array().expect("a name").iter().fold(lean_rt::obj::bx(0), |n, c| match c {
            serde_json::Value::String(s) => lean_rt::name::mk_name_str(n, s),
            c => lean_rt::name::mk_name_num(n, c.as_u64().expect("a name component") as usize),
        })
    }
    for (_, stock, ours) in &pairs {
        let (s, o) = (name(stock), name(ours));
        let Some(theirs) = heads.get(&name_string(s)) else { continue };
        let (f, g) = (rt.fun_id(s), rt.fun_id(o));
        let same = rt.fns[g as usize].head.as_ref().is_some_and(|h| {
            h.ret == theirs.1 && h.params.len() == theirs.0.len() && h.params.iter().zip(&theirs.0).all(|(p, (ty, borrow))| p.ty == *ty && p.borrow == *borrow)
        });
        if same { rt.export(f, g); } else { differing.push(name_string(s)); }
    }
    if !differing.is_empty()
        && (std::env::var_os("LEAP_TRACE_META").is_some() || std::env::var_os("LEAP_VERBOSE").is_some())
    {
        eprintln!("[toolchain] {} stock names not run as ours, their calling conventions differing: {}", differing.len(), differing.iter().take(10).cloned().collect::<Vec<_>>().join(" "));
    }
}

/// Whether `module`'s image takes its IR from its artifact ([`artifact_image`]).
/// Whether `module`'s image is made from an artifact of our own build ([`artifact_image`]).
pub(self) fn artifact_module(module: &str) -> bool {
    toolchain_set().is_some_and(|t| t.contains_key(module)) || DEPENDENCY_IMAGES.with(|d| d.borrow().contains_key(module))
}

pub(self) fn artifact_ir(module: &str) -> bool {
    artifact_ir_hash(module).is_some()
}

/// The hash of the artifact whose IR is `module`'s image's.
fn artifact_ir_hash(module: &str) -> Option<[u8; 32]> {
    if let Some(hash) = toolchain_set().and_then(|t| t.get(module).map(|d| d.hash)) { return Some(hash); }
    if toolchain_module(module) { return None; }
    DEPENDENCY_IMAGES.with(|d| d.borrow().get(module).map(|d| d.hash))
}

pub(self) fn is_build_module(name: &str) -> bool {
    BUILD_MODULES.with(|b| b.borrow().contains(name))
}

#[cfg(test)]
pub fn set_imports(names: &[String]) {
    IMPORTS.with(|i| *i.borrow_mut() = Some(names.to_vec()));
}
/// Compiler instructions, with native callbacks and interpreted/runtime instructions metered separately.
#[derive(Clone, Copy, Default)]
pub struct CompileInstructions {
    pub total: u64,
    pub runs: [u64; 2],
}

thread_local! {
    /// Instructions Lean's compiler has run since the driver last took them.
    static COMPILE_INSTRUCTIONS: std::cell::Cell<CompileInstructions> = const {
        std::cell::Cell::new(CompileInstructions { total: 0, runs: [0; 2] })
    };
}

/// The instructions Lean's compiler ran (`compileDecls` of the commands' definitions) since the last call.
pub fn take_compile_instructions() -> CompileInstructions {
    COMPILE_INSTRUCTIONS.replace(CompileInstructions::default())
}

/// Whether a file build runs (Lean code then takes up the compiler's attributes).
pub fn in_file_build() -> bool {
    file_build()
}
fn file_build() -> bool {
    IMPORTS.with(|i| i.borrow().is_some())
}

/// Read a Lean Nat at an erased boundary, checking the destination's range.
fn nat<T: TryFrom<u64>>(o: O, message: &str) -> lean_rt::interp::R<T> {
    let n: Ref<lean_rt::view::Nat> = unsafe { Ref::from_raw(o).cast() };
    n.to_machine().ok_or_else(|| Trap(message.into()))
}

/// Advance the native elaborator's macro scopes to Lean's `nextMacroScope` (borrowed).
fn advance_macro_scope(next: O) -> lean_rt::interp::R<()> {
    crate::elab::hygiene::advance_next_scope(nat(next, "macro scope out of range")?);
    Ok(())
}

/// A raw result word the caller owns, as an owned value.
fn owned(r: lean_rt::interp::R<u64>) -> lean_rt::interp::R<Obj> {
    r.map(|o| unsafe { Obj::from_raw(o as O) })
}

/// Content identities of the resolved runtime images, including their region dependencies.
pub fn cache_inputs<C: Core>() -> Vec<[u8; 32]> {
    let Some(mut m) = Meta::<C>::enter_alone() else { return Vec::new() };
    let mut inputs = Vec::new();
    for i in 0..m.rt.host.im.modules().len() {
        inputs.push(m.rt.host.im.modules()[i].ir.fingerprint);
        let parts = m.rt.host.im.olean(i).expect("dependency parser image inputs");
        inputs.extend(parts.map(|p| p.fingerprint));
    }
    inputs
}

/// Load the meta layer with the environment, before any declaration is measured.
pub fn preload<C: Core>() {
    Meta::<C>::enter_alone();
}

/// Forget the handles, conversions, names and contexts of the engine's terms and metavariables, which the store
/// is discarding (the elaborator's `reset`, for each declaration a run or a file elaborates).
/// Whether the engine elaborates a command for Lean code (`elabCommand`), which holds terms of the engine's: its
/// declarations' terms stay until the command Lean code runs in ends.
pub fn in_forwarded_command<C: Core>() -> bool {
    Meta::<C>::enter_alone().is_some_and(|m| m.rt.host.forward_depth > 0)
}

pub(super) fn reset_forwarded_indices<C: Core>(elab: &mut Elab<C>) {
    let mut meta = Meta::enter(elab).expect("a forwarded command's meta layer");
    state::replace_projection_counters(&mut meta.rt, (0, 0));
}

pub fn forget_terms<C: Core>() {
    if in_forwarded_command::<C>() {
        return;
    }
    if let Some(mut m) = Meta::<C>::enter_alone() {
        if file_build() {
            m.rt.host.exts.forget_file_terms();
        } else {
            m.rt.host.exts.forget_terms();
        }
        m.rt.host.hs.end_declaration();
        m.rt.host.sync.end_declaration();
        m.rt.host.frozen_mctxs.forget_tactics();
        m.rt.host.info_projection = None;
        m.rt.host.info_history = Default::default();
        m.rt.host.term_states.clear();
        m.rt.host.macro_stacks.clear();
    }
}

/// Lean's own tactics and tactic macros that ran from IR since the last call, by kind, with their instructions.
pub fn take_core_tactics<C: Core>() -> Vec<(String, u64)> {
    Meta::<C>::enter_alone().map(|mut m| std::mem::take(&mut m.rt.host.core_tactics)).unwrap_or_default()
}

/// The core tactic runs `runs` as JSON: `{kind: [runs, instructions]}`.
pub fn core_tactics_json(runs: &[(String, u64)]) -> serde_json::Value {
    let mut m = serde_json::Map::new();
    for (k, i) in runs {
        let e = m.entry(k.clone()).or_insert(serde_json::json!([0, 0]));
        e[0] = (e[0].as_u64().unwrap() + 1).into();
        e[1] = (e[1].as_u64().unwrap() + i).into();
    }
    serde_json::Value::Object(m)
}

/// The live handles, synchronized contexts and extension caches at a module boundary.
pub fn memory_counts<C: Core>() -> serde_json::Value {
    let Some(m) = Meta::<C>::enter_alone() else { return serde_json::Value::Null };
    let (reserved, live) = lean_rt::obj::small_object_memory();
    serde_json::json!({"handles": m.rt.host.hs.memory_counts(), "contexts": m.rt.host.sync.memory_counts(),
        "extensions": m.rt.host.exts.memory_counts(), "functions": m.rt.fns.len(),
        "names": m.rt.host.names.len(), "simprocTables": m.rt.host.simprocs_cache.len(), "smallObjectReserved": reserved, "smallObjectLive": live})
}

/// Cumulative instructions in native callbacks and interpreted IR/runtime, without changing execution paths: those of
/// `LEAP_PROFILE_BUILD`'s meter in a file build, zero without it.
pub fn run_instructions<C: Core>() -> [u64; 2] {
    let Some(m) = Meta::<C>::enter_alone() else { return [0; 2] };
    let Some(meter) = &m.rt.meter else { return [0; 2] };
    let [ir, native] = meter.totals();
    [native, ir]
}

/// Forget the declaration's terms, metavariables and contexts: the store discards them.
/// Print what `LEAP_PROFILE_META`'s profile sampled since the last report, and restart it.
pub fn report_profile<C: Core>() {
    if let Some(mut m) = Meta::<C>::enter_alone() {
        report_profile_of(&mut m);
    }
}

fn report_profile_of<C: Core>(m: &mut Meta<C>) {
    if let Some(profile) = &mut m.rt.categories {
        let mut categories: Vec<_> = std::mem::take(&mut profile.totals).into_iter().collect();
        categories.sort_unstable_by(|a, b| b.1[1].cmp(&a.1[1]).then(a.0.cmp(&b.0)));
        for (name, [calls, total, ir, native]) in categories {
            eprintln!("Lean category {name:?}: {calls} calls, {:.3} G instructions inclusive ({:.3} G IR/runtime, {:.3} G native callbacks)", total as f64 / 1e9, ir as f64 / 1e9, native as f64 / 1e9);
        }
    }
    let [conversion, linters] = std::mem::take(&mut m.rt.host.linter_instructions);
    let [conversion_time, linters_time] = std::mem::take(&mut m.rt.host.linter_time);
    if conversion + linters > 0 {
        eprintln!("frontend linters: {:.3} G instructions ({:.0} ms) converting info trees, {:.3} G instructions ({:.0} ms) running the linters",
            conversion as f64 / 1e9, conversion_time.as_secs_f64() * 1e3, linters as f64 / 1e9, linters_time.as_secs_f64() * 1e3);
    }
    let sync = std::mem::take(&mut m.rt.host.sync_instr);
    let [terms, environment, building, overlay] = meters::take();
    if m.rt.profile.is_some() {
        eprintln!("meta layer boundaries: term translation {:.3} M; environment/extension access {:.3} M; extension-state construction {:.3} M; calling-environment overlays {:.3} M instructions (exclusive)", terms as f64 / 1e6, environment as f64 / 1e6, building as f64 / 1e6, overlay as f64 / 1e6);
        let publications = meters::take_publications();
        if !publications.is_empty() {
            let names = env::extension_names(&mut m.rt).unwrap_or_default();
            for ((index, path), p) in publications {
                let name = names.get(&index).map_or("?", String::as_str);
                eprintln!("extension publication {name} ({index}) by {path}: {} calls, {:.3} M instructions, {} unchanged", p.calls, p.instructions as f64 / 1e6, p.certified);
            }
        }
    }
    if let Some(p) = m.rt.profile.take() {
        let top = |t: &[u64], k: usize, keep: &dyn Fn(u32) -> bool| {
            let mut v: Vec<_> = t.iter().enumerate().filter(|(f, n)| **n > 0 && keep(*f as u32)).map(|(f, &n)| (n, f as u32)).collect();
            v.sort_unstable_by(|a, b| b.cmp(a));
            v.into_iter().take(k).map(|(n, f)| format!("  {:8.1}M {}", n as f64 / 1e6, m.rt.name_of(f))).collect::<Vec<_>>().join("\n")
        };
        let top_calls = |t: &[u64], k: usize, keep: &dyn Fn(u32) -> bool| {
            let mut v: Vec<_> = t.iter().enumerate().filter(|(f, n)| **n > 0 && keep(*f as u32)).map(|(f, &n)| (n, f as u32)).collect();
            v.sort_unstable_by(|a, b| b.cmp(a));
            v.into_iter().take(k).map(|(n, f)| {
                let calls = p.host_calls.get(f as usize).copied().unwrap_or(0);
                format!("  {:8.1}M {} ({calls} calls)", n as f64 / 1e6, m.rt.name_of(f))
            }).collect::<Vec<_>>().join("\n")
        };
        let rt = &m.rt;
        let kind = |f: u32| match rt.fns[f as usize].kind {
            _ if rt.fns[f as usize].host => 0,
            lean_rt::interp::Kind::Ir => 2,
            _ => 1,
        };
        let mut by = [0u64; 3];
        for (f, &n) in p.own.iter().enumerate().filter(|(_, n)| **n > 0) {
            by[kind(f as u32)] += n;
        }
        // Nothing sampled: no Lean code ran since the last report.
        if by.iter().any(|&n| n != 0) {
            eprintln!(
                "meta layer profile: host functions (engine, bridge, native simp) {:.1} M, of which synchronization {:.1} M; runtime primitives {:.1} M; interpreted IR {:.1} M\ninclusive:\n{}\nself, interpreted IR:\n{}\nself, host functions:\n{}\nself, runtime primitives:\n{}",
                by[0] as f64 / 1e6,
                sync as f64 / 1e6,
                by[1] as f64 / 1e6,
                by[2] as f64 / 1e6,
                top(&p.incl, 60, &|f| p.own.get(f as usize).copied().unwrap_or(0) >= 500_000),
                top(&p.own, 40, &|f| kind(f) == 2),
                top_calls(&p.own, 30, &|f| kind(f) == 0),
                top(&p.own, 15, &|f| kind(f) == 1)
            );
        }
        m.rt.profile = Some(lean_rt::interp::Profile::new(p.every, p.clock));
    }
}

pub fn end_declaration<C: Core>() {
    if let Some(mut m) = Meta::<C>::enter_alone() {
        report_profile_of(&mut m);
        m.rt.host.reducibility.clear();
        if m.rt.host.exts.excluded > 0 {
            eprintln!("meta layer: {} instructions building environment extension states, excluded from the declaration", m.rt.host.exts.excluded);
            m.rt.host.exts.excluded = 0;
        }
        m.rt.host.hs.end_declaration();
        m.rt.host.exts.found.clear();
        m.rt.host.sync.end_declaration();
        m.rt.host.term_states.clear();
        m.rt.host.macro_stacks.clear();
        m.rt.host.exts.end_declaration();
        m.rt.tasks.end_declaration();
        m.rt.io.end_declaration();
        let c = std::mem::take(&mut m.rt.host.simp_counts);
        if c.native.0 > 0 || !c.fallback.is_empty() {
            let mut f: Vec<_> = c.fallback.into_iter().collect();
            f.sort_by(|a, b| b.1.1.cmp(&a.1.1));
            let f: Vec<String> = f.into_iter().map(|(w, (n, i))| format!("{n} {w} ({:.1} M)", i as f64 / 1e6)).collect();
            eprintln!("meta layer: Simp.mainCore {} native ({:.1} M instructions, mapping {:.1} M; {} callbacks: {:.1} M before, {:.1} M in Lean, {:.1} M after), from IR: {}", c.native.0, c.native.1 as f64 / 1e6, c.mapping as f64 / 1e6, c.callbacks.0, c.callbacks.1 as f64 / 1e6, c.callbacks.2 as f64 / 1e6, c.callbacks.3 as f64 / 1e6, if f.is_empty() { "none".into() } else { f.join(", ") });
        }
        let (solver, runs) = m.rt.io.take_child_instructions();
        if runs > 0 {
            eprintln!("meta layer: {runs} SAT solver runs, {solver} instructions in the solver (outside the declaration's count)");
        }
    }
}

fn compile_arguments<C: Core>(rt: &mut Rt<MetaHost<C>>, groups: &[super::CompileGroup],
    inlines: &[(Name, u8, bool)], impls: &[(Name, Name)],
) -> [O; 3] {
    let arr: Vec<O> = groups.iter().map(|group| {
        let g: Vec<O> = group.names.iter().map(|&n| syntax::lean_name(&mut rt.host, n)).collect();
        let g = lean_rt::prims::array::mk_array(&g);
        let reference = syntax::to_lean(&mut rt.host, &group.reference);
        let realized_for = match group.realized_for {
            None => bx(0),
            Some(n) => unsafe {
                let some = alloc_ctor(1, 1, 0);
                ctor_set(some, 0, syntax::lean_name(&mut rt.host, n));
                some
            },
        };
        unsafe {
            let last = alloc_ctor(0, 2, 0);
            ctor_set(last, 0, reference);
            ctor_set(last, 1, realized_for);
            let rest = alloc_ctor(0, 2, 0);
            ctor_set(rest, 0, bx(group.errors as usize));
            ctor_set(rest, 1, last);
            let triple = alloc_ctor(0, 2, 0);
            ctor_set(triple, 0, g);
            ctor_set(triple, 1, rest);
            triple
        }
    }).collect();
    let arr = lean_rt::prims::array::mk_array(&arr);
    let inlines: Vec<O> = inlines.iter().map(|&(n, k, attr)| unsafe {
        let rest = alloc_ctor(0, 2, 0);
        ctor_set(rest, 0, bx(k as usize));
        ctor_set(rest, 1, bx(attr as usize));
        let pair = alloc_ctor(0, 2, 0);
        ctor_set(pair, 0, syntax::lean_name(&mut rt.host, n));
        ctor_set(pair, 1, rest);
        pair
    }).collect();
    let inlines = lean_rt::prims::array::mk_array(&inlines);
    let impls: Vec<O> = impls.iter().map(|&(n, i)| unsafe {
        let pair = alloc_ctor(0, 2, 0);
        ctor_set(pair, 0, syntax::lean_name(&mut rt.host, n));
        ctor_set(pair, 1, syntax::lean_name(&mut rt.host, i));
        pair
    }).collect();
    let impls = lean_rt::prims::array::mk_array(&impls);
    [inlines, impls, arr]
}


/// What Lean's `elabCommand` does with a command its macros or command elaborators take: elaborate a macro's
/// expansion, or take up the records of the elaborator that ran.
enum CommandStep {
    Expanded(crate::parse::stx::Stx),
    Ran(Vec<LeanRecord>),
}

impl<C: Core> Meta<C> {
    fn lean_meta_term_go(&mut self, kind: &str, stx: &Stx, expected: Option<crate::expr::Expr>, fs: &[u32]) -> R<crate::expr::Expr> {
        // Lean's `elabUsingElabFns`: elaborators that all decline.
        self.lean_meta_term_run(kind, stx, expected, fs).unwrap_or_else(|| err(format!("unexpected syntax {kind}")))
    }

    /// The elaborators `fs` of `stx` in turn: the first one's result that does not reject the syntax, `None` when they
    /// all do.
    fn lean_meta_term_run(&mut self, kind: &str, stx: &Stx, expected: Option<crate::expr::Expr>, fs: &[u32]) -> Option<R<crate::expr::Expr>> {
        // A term the native elaborator elaborates on behalf of Lean code: that run's metavariable contexts wait, and
        // this one takes macro scopes from where the Lean code is.
        let core_state = self.rt.host.core_state.get();
        if let Some(s) = core_state && let Err(Trap(message)) = frame::take_macro_scope(s) {
            return Some(Err(crate::meta::Ex::error(message)));
        }
        let outer = self.rt.host.sync.suspend();
        // An elaborator that rejects the syntax lets the next one run; an error or a postponement decides.
        let mut out = None;
        let el = self.rt.elab();
        let (lctx, transparency) = (el.m.lctx(), el.m.transparency());
        for &f in fs {
            let lstx = syntax::to_lean(&mut self.rt.host, stx);
            let r = self.run_term(f, lstx, expected);
            if !matches!(r, Ok(_) | Err(crate::meta::Ex::AbortTactic)) {
                // Initializing the empty Lean context can fail before creating a version.
                if !self.rt.host.sync.versions.is_empty() {
                    state::restore_base(&mut self.rt);
                }
                self.rt.elab().m.set_transparency(transparency);
            }
            // The local context is `TermElabM`'s reader: whatever the elaborator ran under (`withLocalDecl`), its
            // caller continues in its own.
            self.rt.elab().m.set_lctx(lctx);
            self.rt.host.sync.clear();
            match r {
                Err(crate::meta::Ex::UnsupportedSyntax) => continue,
                Err(ex) if self.rt.trace_frames => {
                    let text = messages::ex_text(&mut self.rt, &ex);
                    eprintln!("[meta] {kind} failed: {}", text.chars().take(600).collect::<String>());
                    out = Some(Err(ex));
                }
                r => out = Some(r),
            }
            break;
        }
        // The run's `MetaM` transparency is its own: the engine's is the caller's again.
        self.rt.elab().m.set_transparency(transparency);
        self.rt.host.sync.resume(outer);
        if let Some(s) = core_state
            && let Err(t) = frame::give_macro_scope(&mut self.rt, s)
        {
            out = Some(Err(crate::meta::Ex::trap(t)));
        }
        out
    }

    fn run_attribute(&mut self, decl: crate::name::Name, n: crate::name::Name, inst: &Stx) -> Result<Option<Vec<LeanRecord>>, String> {
        if let Some(e) = &self.rt.host.exts.module_error {
            return Err(e.clone());
        }
        let rt = &mut self.rt;
        let ln = syntax::lean_name(&mut rt.host, n);
        // `attrInstance`: attrKind (`scoped`, `local` or none), then the attribute's syntax. `AttributeKind`:
        // global, local, scoped, an enumeration the IR passes unboxed.
        let kind = if inst.arg(0).has_atom("scoped") { 2 } else if inst.arg(0).has_atom("local") { 1 } else { 0 };
        let stx = syntax::to_lean(&mut rt.host, &inst.arg(1));
        let ldecl = syntax::lean_name(&mut rt.host, decl);
        // `applyAttributesCore`'s `withDeclName decl`: the declaration name generator of `decl`, which a
        // declaration's own attributes continue (`withDeclNameForAuxNaming` keeps an unchanged prefix's index).
        let el = rt.elab();
        let (base, idx, parents) = if el.decl_attrs && el.aux_name_base == decl {
            (el.aux_name_base, el.aux_name_idx, el.aux_name_parents.clone())
        } else {
            (decl, 1, Vec::new())
        };
        let base = syntax::lean_name(&mut rt.host, base);
        // Lean's `parentIdxs` lists the innermost first.
        let parents = parents.iter().fold(bx(0), |l, &i| unsafe {
            let c = alloc_ctor(1, 2, 0);
            ctor_set(c, 0, bx(i));
            ctor_set(c, 1, l);
            c
        });
        let run = rt.host.fns.run_attribute;
        inc(stx);
        self.run_lean_command(run, &[ln as u64, ldecl as u64, stx as u64, kind, base as u64, bx(idx) as u64, parents as u64], stx)
    }

    fn lean_meta_command_go(&mut self, kind: &str, stx: &crate::parse::stx::Stx, ms: &[u32], es: &[u32], core: bool) -> R<CommandStep> {
        use crate::parse::stx::Stx as PStx;
        for &f in ms {
            let decl = self.decl_name(f);
            let el = self.rt.elab();
            let expansion = match el.native_macro(decl) {
                Some(native) => native(self.rt.elab(), &stx.to_syntax())?.map(|s| PStx::of_syntax(&s)),
                None => {
                    let source = self.rt.host.source;
                    let l = parser::encode_stx(&mut self.rt.host, source, stx);
                    match self.core_run(core, kind, |meta| meta.expand_one(f, l)) {
                        Ok(Some(e)) => {
                            let s = parser::decode_stx(&mut self.rt.host, e).map_err(|Trap(t)| crate::meta::Ex::Error(format!("meta layer: {t}").into()));
                            dec(e);
                            Some(s?)
                        }
                        Ok(None) => None,
                        Err(e) => return Err(e.into_ex()),
                    }
                }
            };
            if let Some(s) = expansion {
                return Ok(CommandStep::Expanded(s));
            }
        }
        // Lean's `elabCommandUsing`: an elaborator that throws `unsupportedSyntax` lets the next one run.
        for &f in es {
            let source = self.rt.host.source;
            let l = parser::encode_stx(&mut self.rt.host, source, stx);
            match self.core_run(core, kind, |meta| meta.run_command(f, l)) {
                Ok(Some(recs)) => return Ok(CommandStep::Ran(recs)),
                Ok(None) => continue,
                Err(msg) => return err(msg),
            }
        }
        // Lean's `elabCommand`: elaborators that all decline, or none at all.
        if es.is_empty() { err(format!("elaboration function for '{kind}' has not been implemented")) } else { err(format!("unexpected syntax {kind}")) }
    }
}

impl<C: Core> Elab<C> {
    /// A native realization completed for Lean code adds its constants to the caller's environment together.
    pub(super) fn bind_native_realization(&mut self, made: &[Name]) {
        if made.is_empty() { return; }
        let Some(mut meta) = Meta::enter(self) else { return };
        if let Some(state) = meta.rt.host.core_state.get() {
            env::added_constants(&mut meta.rt, made, state);
        }
    }

    /// A native request found `n` made: the memoized realization that made it is replayed into the Lean environment
    /// the native elaborator works in, as Lean's `realizeConst` replays it into its caller's.
    pub(in crate::elab) fn replay_realization_of(&mut self, n: crate::name::Name) {
        let Some(made) = self.realization_of(n) else { return };
        let Some(mut meta) = Meta::enter(self) else { return };
        env::replayed_natively(&mut meta.rt, &made);
    }

    /// Lean's `compileDecls` on the definitions the command compiles (`compile_queue`), now in the environment: in a
    /// file build, which runs their code; a corpus run gates declarations without it.
    pub(super) fn lean_meta_compile(&mut self) -> R<()> {
        self.compile_queued(self.compile_queue.len())
    }

    /// Lean's `compileDecls` on the first `n` definitions of the compile queue, with the code generation hints applied
    /// so far.
    pub(super) fn compile_queued(&mut self, n: usize) -> R<()> {
        let rest = self.compile_queue.split_off(n);
        let mut groups = std::mem::replace(&mut self.compile_queue, rest);
        // Lean's `compileDecls` compiles nothing unless every name is in the environment (one an elaboration
        // attempt added and then rolled back is not).
        groups.retain(|group| group.names.iter().all(|&n| self.m.sees_name_in_view(n)));
        let mut inlines = std::mem::take(&mut self.inline_marks);
        inlines.retain(|&(n, _, _)| self.m.sees_name_in_view(n));
        let mut impls = std::mem::take(&mut self.implemented_by);
        impls.retain(|&(n, i)| self.m.sees_name_in_view(n) && self.m.sees_name_in_view(i));
        self.compile_batch(&groups, &inlines, &impls, false)
    }

    /// Compile a published declaration group before elaborating its dependents.
    pub(super) fn compile_published(&mut self, names: &[Name]) -> R<()> {
        let group = super::CompileGroup { names: names.to_vec(), errors: super::CompileErrors::Report, reference: self.reference.clone(), realized_for: None };
        self.compile_batch(&[group], &[], &[], false)
    }

    /// Compile the executable part of recursive recovery within its synchronous attempt.
    /// If the compiler declines it, the caller restores the clique and installs sorry bodies.
    pub(super) fn compile_recovery(&mut self, from: usize) -> R<()> {
        let groups = self.compile_queue.split_off(from);
        self.compile_batch(&groups, &[], &[], true)
    }

    fn compile_batch(&mut self, groups: &[super::CompileGroup], inlines: &[(Name, u8, bool)], impls: &[(Name, Name)], recovering: bool) -> R<()> {
        let start = crate::instr::raw();
        let before = run_instructions::<C>();
        // Under `Elab.async`, `compileDecls` compiles in a snapshot task: its messages come after the command's own.
        let r = if self.m.opts().elab_async {
            self.in_task_log(|me| me.lean_meta_compile_go(groups, inlines, impls, recovering))
        } else {
            self.lean_meta_compile_go(groups, inlines, impls, recovering)
        };
        let after = run_instructions::<C>();
        let elapsed = crate::instr::raw() - start;
        let mut compile = COMPILE_INSTRUCTIONS.get();
        compile.total += elapsed;
        for i in 0..2 { compile.runs[i] += after[i].saturating_sub(before[i]); }
        COMPILE_INSTRUCTIONS.set(compile);
        r
    }

    fn lean_meta_compile_go(&mut self, groups: &[super::CompileGroup], inlines: &[(Name, u8, bool)], impls: &[(Name, Name)], recovering: bool) -> R<()> {
        if (groups.is_empty() && inlines.is_empty() && impls.is_empty()) || !file_build() {
            return Ok(());
        }
        let Some(mut meta) = Meta::enter(self) else { return err("compileDecls without the meta layer") };
        let [inlines, impls, arr] = compile_arguments(&mut meta.rt, groups, inlines, impls);
        let f = if recovering {
            fun(&mut meta.rt, "Leap.compileRecoveryCommand._boxed")
        } else {
            meta.rt.host.fns.compile_command
        };
        let arity = meta.rt.arity(f).expect("the compile command's arity");
        let cmd = unsafe {
            let c = alloc_closure(f as usize, arity as u16, 3);
            *closure_args(c) = inlines;
            *closure_args(c).add(1) = impls;
            *closure_args(c).add(2) = arr;
            c
        };
        let run = meta.rt.host.fns.run_command;
        let r = meta.run_lean_command(run, &[cmd as u64, bx(0) as u64], bx(0));
        drop(meta);
        match r {
            Ok(Some(recs)) => self.take_records(recs),
            Ok(None) => err("compileDecls: unsupported syntax"),
            Err(m) => err(m),
        }
    }

    /// Log while the result's universe metavariable is still unassigned.
    pub(super) fn log_inductive_universe_warning(&mut self, levels: &[crate::level::Level], src: &Stx) -> R<()> {
        let roots: Vec<_> = levels.iter().map(|&l| self.m.st().sort(l)).collect();
        let lctx = self.m.lctx();
        let Some(mut meta) = Meta::enter(self) else { return err("inductive universe warning needs the meta layer") };
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, src, lctx, &roots, |rt, spec| {
            let args = Obj::array(levels.iter().map(|&l| handles::level(&mut rt.host, l).erase()));
            let f = rt.find_str("Leap.inductiveUniverseWarning").expect("Leap.inductiveUniverseWarning");
            rt.call_borrowing(f, &[spec.raw() as u64, args.borrow().raw() as u64, bx(0) as u64]).map(|o| unsafe { Obj::from_raw(o as O) })
        });
        drop(meta);
        result.map(drop)
    }

    /// Whether `class`'s deriving handlers are the toolchain's alone (`Leap.derivingHandlersAreToolchain`), which the
    /// native ports stand in for; without the meta layer, no project registers one.
    pub(crate) fn lean_meta_deriving_handlers_are_toolchain(&mut self, class: crate::name::Name) -> R<bool> {
        let Some(mut meta) = Meta::enter(self) else { return Ok(true) };
        let rt = &mut meta.rt;
        let r = (|| -> lean_rt::interp::R<bool> {
            let cls = syntax::lean_name(&mut rt.host, class);
            let out = rt.call(rt.host.fns.deriving_handlers_are_toolchain, &[cls as u64, bx(0) as u64])? as O;
            let b = env::est_value(rt, out, "Leap.derivingHandlersAreToolchain")?;
            Ok(unbx(b) != 0)
        })();
        drop(meta);
        r.map_err(|Trap(t)| crate::meta::Ex::Error(format!("deriving handlers: {t}").into()))
    }

    /// Lean's deriving handlers for `class` on `types` (`applyDerivingHandlers`), run as a command on the meta layer:
    /// what they declare and the records of what they add are the module's.
    pub(crate) fn lean_meta_derive(&mut self, class: crate::name::Name, types: &[crate::name::Name]) -> R<()> {
        let deriving_ref = self.deriving_ref.clone();
        let Some(mut meta) = Meta::enter(self) else { return err("deriving handlers without the meta layer") };
        let cls = syntax::lean_name(&mut meta.rt.host, class);
        let ts: Vec<O> = types.iter().map(|&t| syntax::lean_name(&mut meta.rt.host, t)).collect();
        let ts = lean_rt::prims::array::mk_array(&ts);
        let f = meta.rt.host.fns.deriving_command;
        let arity = meta.rt.arity(f).expect("Leap.derivingCommand's arity");
        let cmd = unsafe {
            let c = alloc_closure(f as usize, arity as u16, 2);
            *closure_args(c) = cls;
            *closure_args(c).add(1) = ts;
            c
        };
        let run = meta.rt.host.fns.run_command;
        // At the deriving clause's class (`applyDerivingHandlers`' `withRef`), which the handler's quotations take
        // their positions from.
        let reference = syntax::to_lean(&mut meta.rt.host, &deriving_ref);
        let r = meta.run_lean_command(run, &[cmd as u64, bx(0) as u64], reference);
        drop(meta);
        match r {
            Ok(Some(recs)) => self.take_records(recs),
            Ok(None) => err("deriving handlers: unsupported syntax"),
            Err(m) => err(m),
        }
    }

    /// Lean's delta deriving of the classes `classes` (`derivingClass` syntax) for the definition `decl`, run on
    /// the meta layer: it is Lean's elaborator's.
    pub(crate) fn lean_meta_def_deriving(&mut self, decl: crate::name::Name, classes: &[crate::syntax::Syntax]) -> R<()> {
        let Some(mut meta) = Meta::enter(self) else { return err("delta deriving without the meta layer") };
        let n = syntax::lean_name(&mut meta.rt.host, decl);
        let source = meta.rt.host.source;
        let cs: Vec<O> = classes.iter().map(|c| parser::encode_stx(&mut meta.rt.host, source, &crate::parse::stx::Stx::of_syntax(c))).collect();
        let cs = lean_rt::prims::array::mk_array(&cs);
        let f = meta.rt.host.fns.def_deriving_command;
        let arity = meta.rt.arity(f).expect("Leap.defDerivingCommand's arity");
        let cmd = unsafe {
            let c = alloc_closure(f as usize, arity as u16, 2);
            *closure_args(c) = n;
            *closure_args(c).add(1) = cs;
            c
        };
        let run = meta.rt.host.fns.run_command;
        let r = meta.run_lean_command(run, &[cmd as u64, bx(0) as u64], bx(0));
        drop(meta);
        match r {
            Ok(Some(recs)) => self.take_records(recs),
            Ok(None) => err("delta deriving: unsupported syntax"),
            Err(m) => err(m),
        }
    }

    /// The messages Lean's header processing logs for the module's header `header` once its imports are loaded
    /// (`Leap.runHeaderChecks`): the module's messages before its first command's. The checks run outside any frame,
    /// as Lean runs them outside any command: a frame would take a run's names (`frame::spec`), on which the code the
    /// module's later runs compile depends.
    pub(crate) fn lean_meta_header_checks(&mut self, header: &crate::syntax::Syntax) -> R<()> {
        let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
        let rt = &mut meta.rt;
        let tr = |Trap(t)| crate::meta::Ex::Error(format!("meta layer: {t}").into());
        let module = rt.elab().module;
        let env = env::environment(rt, module).map_err(tr)?;
        let opts = env::State(options::caller(rt).map_err(tr)?.into_raw());
        let stx = env::State(syntax::to_lean(&mut rt.host, header));
        let f = fun(rt, "Leap.runHeaderChecks");
        let args = [env.argument(rt, f, 0), opts.argument(rt, f, 1), stx.argument(rt, f, 2), bx(0) as u64];
        let out = rt.call(f, &args).map_err(tr)?;
        dec(out as O);
        Ok(())
    }

    /// Run stock's command linters on the info trees collected by the file frontend.
    pub(crate) fn lean_meta_frontend_linters(&mut self, stx: &crate::syntax::Syntax) -> R<()> {
        let _ = self.lean_meta_frontend_linters_with_trees(stx)?;
        Ok(())
    }

    /// Run stock's command linters and also return the converted frozen Lean `InfoTree`s for the LSP
    /// snapshot cache (avoiding any second conversion).
    pub(crate) fn lean_meta_frontend_linters_with_trees(
        &mut self,
        stx: &crate::syntax::Syntax,
    ) -> R<Vec<crate::elab::info_tree::LeanTree>> {
        // The frontend's trees stay the elaborator's; the conversion reads them while the elaborator is the runtime's.
        let (trees, holes) = (std::mem::take(&mut self.info.trees), std::mem::take(&mut self.info.assignment));
        let Some(mut meta) = Meta::enter(self) else {
            (self.info.trees, self.info.assignment) = (trees, holes);
            return Ok(Vec::new());
        };
        let mut kept_trees: Vec<crate::elab::info_tree::LeanTree> = Vec::new();
        let result = (|| {
            let (start, started) = (crate::instr::count(), std::time::Instant::now());
            let converted = info::convert(&mut meta.rt, &trees, &holes);
            let (converted_at, converted_time) = (crate::instr::count(), std::time::Instant::now());
            meta.rt.host.linter_instructions[0] += converted_at - start;
            meta.rt.host.linter_time[0] += converted_time - started;
            let el = meta.rt.elab();
            (el.info.trees, el.info.assignment) = (trees, holes);
            let trees = converted.map_err(|Trap(t)| format!("linter info trees: {t}"))?;
            let raw_trees: Vec<O> = trees.iter().map(|tree| {
                inc(tree.0);
                tree.0
            }).collect();
            kept_trees = trees;
            let array = lean_rt::prims::array::mk_array(&raw_trees);
            let stx = syntax::to_lean(&mut meta.rt.host, stx);
            inc(stx);
            let f = fun(&mut meta.rt, "Leap.runFrontendLinters");
            let outer = meta.rt.elab().begin_lint_realized();
            let r = meta.run_lean_command(f, &[stx as u64, array as u64], stx);
            meta.rt.elab().end_lint_realized(outer);
            meta.rt.host.linter_instructions[1] += crate::instr::count() - converted_at;
            meta.rt.host.linter_time[1] += converted_time.elapsed();
            r
        })();
        drop(meta);
        match result {
            Ok(Some(records)) => {
                self.take_records(records)?;
                Ok(kept_trees)
            }
            Ok(None) => err("unsupported frontend linter command"),
            Err(message) => err(message),
        }
    }

    pub(crate) fn lean_meta_lsp_env_snapshot(&mut self) -> Result<lean_rt::obj::Obj, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        let module = meta.rt.elab().module;
        let state = env::lsp_snapshot_environment(&mut meta.rt, module).map_err(|Trap(t)| t)?;
        Ok(state.into_obj())
    }

    pub(crate) fn lean_meta_lsp_syntax_to_lean(&mut self, stx: &crate::syntax::Syntax) -> Result<lean_rt::obj::Obj, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        let raw = syntax::to_lean(&mut meta.rt.host, stx);
        Ok(unsafe { lean_rt::obj::Obj::from_raw(raw) })
    }

    pub(crate) fn lean_meta_lsp_mk_file_map(&mut self, src: &str) -> Result<lean_rt::obj::Obj, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::mk_file_map(&mut meta.rt, src)
    }

    pub(crate) fn lean_meta_lsp_parse_init_params(&mut self, json: &str) -> Result<lean_rt::obj::Obj, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::parse_init_params(&mut meta.rt, json)
    }

    pub(crate) fn lean_meta_lsp_msg_to_interactive_diag(
        &mut self,
        file_map: O,
        msg: &crate::elab::log::Message,
        start_byte: usize,
        end_byte: Option<usize>,
        has_widgets: bool,
    ) -> Result<lean_rt::obj::Obj, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        if let Some(lm) = &msg.lean {
            return lsp_server::msg_to_interactive_diag(&mut meta.rt, file_map, lm.raw(), has_widgets);
        }
        // Materialize a `Lean.Message` for native-only diagnostics (parse errors, kernel refusals, etc.).
        let rt = &mut meta.rt;
        let opts = options::caller(rt).map_err(|Trap(t)| t)?.into_raw() as u64;
        let sev = bx(msg.severity as usize) as u64;
        let text_obj = mk_string(msg.text());
        let f = rt.find_str("Leap.nativeTextMessage").expect("Leap.nativeTextMessage");
        let stop_obj = match end_byte {
            Some(stop) => env::some(bx(stop)),
            None => bx(0),
        };
        let m = env::State(
            rt.call(f, &[bx(start_byte) as u64, stop_obj as u64, sev, text_obj as u64, opts, bx(0) as u64])
                .map_err(|Trap(t)| t)? as O,
        );
        if msg.silent {
            unsafe { *(lean_rt::obj::ctor_scalar(m.0, 5, 2) as *mut u8) = 1; }
        }
        lsp_server::msg_to_interactive_diag(rt, file_map, m.0, has_widgets)
    }

    pub(crate) fn lean_meta_lsp_mk_snap_input(
        &mut self,
        stx: O,
        end_pos: usize,
        env_obj: O,
        trees: &[crate::elab::info_tree::LeanTree],
    ) -> Result<lean_rt::obj::Obj, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::mk_snap_input(&mut meta.rt, stx, end_pos, env_obj, trees)
    }

    pub(crate) fn lean_meta_lsp_mk_sticky_diag(
        &mut self,
        file_map: O,
        msg: &str,
    ) -> Result<lean_rt::obj::Obj, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::mk_sticky_diag(&mut meta.rt, file_map, msg)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn lean_meta_lsp_build_document(
        &mut self,
        uri: &str,
        mod_name: &str,
        version: i64,
        file_map: O,
        header: O,
        snaps: &[O],
        diags: &[O],
        sticky_diags: &[O],
    ) -> Result<lean_rt::obj::Obj, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::build_document(
            &mut meta.rt,
            uri,
            mod_name,
            version,
            file_map,
            header,
            snaps,
            diags,
            sticky_diags,
        )
    }

    pub(crate) fn lean_meta_lsp_rpc_connect(&mut self, session_id: u64, init_params: O) -> Result<String, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::rpc_connect(&mut meta.rt, session_id, init_params)
    }

    pub(crate) fn lean_meta_lsp_rpc_keep_alive(&mut self, params_json: &str) -> Result<(), String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::rpc_keep_alive(&mut meta.rt, params_json)
    }

    pub(crate) fn lean_meta_lsp_rpc_release(&mut self, params_json: &str) -> Result<(), String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::rpc_release(&mut meta.rt, params_json)
    }

    pub(crate) fn lean_meta_lsp_hover(&mut self, doc: O, init_params: O, params_json: &str) -> Result<String, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::handle_hover(&mut meta.rt, doc, init_params, params_json)
    }

    pub(crate) fn lean_meta_lsp_definition(
        &mut self,
        doc: O,
        init_params: O,
        kind: usize,
        params_json: &str,
    ) -> Result<String, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::handle_definition(&mut meta.rt, doc, init_params, kind, params_json)
    }

    pub(crate) fn lean_meta_lsp_plain_goal(&mut self, doc: O, init_params: O, params_json: &str) -> Result<String, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::handle_plain_goal(&mut meta.rt, doc, init_params, params_json)
    }

    pub(crate) fn lean_meta_lsp_plain_term_goal(
        &mut self,
        doc: O,
        init_params: O,
        params_json: &str,
    ) -> Result<String, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::handle_plain_term_goal(&mut meta.rt, doc, init_params, params_json)
    }

    pub(crate) fn lean_meta_lsp_rpc_call(&mut self, doc: O, init_params: O, params_json: &str) -> Result<String, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::handle_rpc_call(&mut meta.rt, doc, init_params, params_json)
    }

    pub(crate) fn lean_meta_lsp_request(
        &mut self,
        fn_name: &str,
        doc: O,
        init_params: O,
        params_json: &str,
    ) -> Result<String, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::handle_json_request(&mut meta.rt, fn_name, doc, init_params, params_json)
    }

    pub(crate) fn lean_meta_lsp_collect_module_refs(&mut self, doc: O) -> Result<String, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::collect_module_refs(&mut meta.rt, doc)
    }

    /// The current declaration's info trees `ts` as Lean's (`info::convert`), which outlive it, with the holes
    /// `holes` assigns filled in; `None` without the meta layer.
    pub(crate) fn lean_meta_info_trees(&mut self, ts: &[crate::elab::info_tree::Tree], holes: &crate::elab::info_tree::InfoAssignment) -> Option<Result<Vec<crate::elab::info_tree::LeanTree>, String>> {
        let mut meta = Meta::enter(self)?;
        let r = info::convert(&mut meta.rt, ts, holes).map_err(|Trap(t)| format!("info trees: {t}"));
        drop(meta);
        Some(r)
    }

    /// Capture a scoped command's environment, options, namespace and opens for its info tree.
    pub(crate) fn lean_meta_command_info_context(&mut self) -> Option<Result<crate::elab::info_tree::LeanContext, String>> {
        let mut meta = Meta::enter(self)?;
        let r = info::snapshot_command_context(&mut meta.rt).map_err(|Trap(t)| format!("command info context: {t}"));
        drop(meta);
        Some(r)
    }

    /// Lean's parser extension takes up the parser entries a command registered (each global, scoped or local), as
    /// Lean's syntax commands add them (`Leap.parserEntriesCommand`).
    pub(crate) fn lean_meta_parser_entries(&mut self, entries: &[(crate::parse::state::Entry, crate::parse::module::Kind)]) -> R<()> {
        use crate::parse::module::Kind;
        use crate::parse::state::Entry;
        if entries.is_empty() || !file_build() {
            return Ok(());
        }
        let Some(mut meta) = Meta::enter(self) else { return err("parser entries without the meta layer") };
        let h = &mut meta.rt.host;
        let obj = |tag: u8, fields: &[O], scalars: usize| unsafe {
            let o = alloc_ctor(tag, fields.len(), scalars);
            for (i, &f) in fields.iter().enumerate() {
                ctor_set(o, i, f);
            }
            o
        };
        let arr: Vec<O> = entries.iter().map(|(e, scope)| {
            // `ParserExtension.OLeanEntry`: token, kind, category (with its behavior), parser.
            let entry = match e {
                Entry::Token(t) => obj(0, &[mk_string(t)], 0),
                Entry::Kind(k) => obj(1, &[syntax::lean_name(h, *k)], 0),
                Entry::Category { cat, decl, behavior } => {
                    let o = obj(2, &[syntax::lean_name(h, *cat), syntax::lean_name(h, *decl)], 1);
                    unsafe { *ctor_scalar(o, 2, 0) = *behavior as u8 };
                    o
                }
                Entry::Parser { cat, decl, prio } => obj(3, &[syntax::lean_name(h, *cat), syntax::lean_name(h, *decl), bx(*prio as usize)], 0),
            };
            let (k, ns) = match scope {
                Kind::Global => (0, bx(0)),
                Kind::Scoped(ns) => (1, syntax::lean_name(h, *ns)),
                Kind::Local => (2, bx(0)),
            };
            obj(0, &[bx(k), obj(0, &[ns, entry], 0)], 0)
        }).collect();
        if h.forward_depth > 0 {
            for &e in &arr {
                inc(e);
                h.forwarded_parser_entries.push(e);
            }
        }
        let arr = lean_rt::prims::array::mk_array(&arr);
        let f = meta.rt.host.fns.parser_entries_command;
        let arity = meta.rt.arity(f).expect("Leap.parserEntriesCommand's arity");
        let cmd = unsafe {
            let c = alloc_closure(f as usize, arity as u16, 1);
            *closure_args(c) = arr;
            c
        };
        let run = meta.rt.host.fns.run_command;
        let r = meta.run_lean_command(run, &[cmd as u64, bx(0) as u64], bx(0));
        drop(meta);
        match r {
            Ok(Some(recs)) => self.take_records(recs),
            Ok(None) => err("parser entries: unsupported syntax"),
            Err(m) => err(m),
        }
    }

    /// Lean's `elabCommand` on a command whose kind has macros or command elaborators that dependencies declare, else
    /// Lean's own for a kind the native elaborator does not elaborate (Lean core's code, run from its IR): the latest
    /// macro that does not reject the command expands it (a native expansion when there is one), and the expansion is
    /// elaborated; `None` when the kind has neither.
    pub(super) fn lean_meta_command(&mut self, stx: &crate::parse::stx::Stx) -> Option<R<()>> {
        let k = stx.node_kind()?;
        let kind = self.m.st_ref().names.display(k);
        let mut meta = Meta::enter(self)?;
        let key = NameKey(syntax::lean_name(&mut meta.rt.host, k));
        let (ms, es) = (meta.imported(Table::Macros, key), meta.imported(Table::Commands, key));
        let core = ms.is_empty() && es.is_empty();
        let (ms, es) = if core { (meta.core_imported(Table::Macros, key), meta.core_imported(Table::Commands, key)) } else { (ms, es) };
        if ms.is_empty() && es.is_empty() {
            return None;
        }
        if let Some(e) = &meta.rt.host.exts.module_error {
            return Some(err(e.clone()));
        }
        let before = meta.rt.elab().aux_decls.len();
        let step = meta.lean_meta_command_go(&kind, stx, &ms, &es, core);
        drop(meta);
        let done = match step {
            Ok(CommandStep::Expanded(s)) => self.with_macro_expansion_info(&stx.to_syntax(), &s.to_syntax(), |me| me.elab_command(&s)),
            Ok(CommandStep::Ran(recs)) => self.take_records(recs),
            Err(e) => Err(e),
        };
        Some(done.and_then(|()| self.commit_aux_since(before)))
    }

    /// Lean's `elabCommandUsing` with the command elaborators a dependency or the module declares for the kind of
    /// `stx`, which come before Lean's own (the native elaborator's) in `commandElabAttribute`'s entries: `None`
    /// when there are none or all of them decline (`unsupportedSyntax`).
    pub(super) fn lean_meta_user_command(&mut self, stx: &crate::parse::stx::Stx) -> Option<R<()>> {
        let k = stx.node_kind()?;
        let kind = self.m.st_ref().names.display(k);
        let mut meta = Meta::enter(self)?;
        let key = NameKey(syntax::lean_name(&mut meta.rt.host, k));
        let es = meta.imported(Table::Commands, key);
        if es.is_empty() {
            return None;
        }
        let before = meta.rt.elab().aux_decls.len();
        let mut ran = None;
        for &f in &es {
            // Its source information spans the module's text, which `reprint` and `prettyPrint` read.
            let source = meta.rt.host.source;
            let l = parser::encode_stx(&mut meta.rt.host, source, stx);
            match meta.core_run(false, &kind, |meta| meta.run_command(f, l)) {
                Ok(Some(recs)) => {
                    ran = Some(Ok(recs));
                    break;
                }
                Ok(None) => continue,
                Err(msg) => {
                    ran = Some(Err(msg));
                    break;
                }
            }
        }
        drop(meta);
        let done = match ran? {
            Ok(recs) => self.take_records(recs),
            Err(msg) => err(msg),
        };
        Some(done.and_then(|()| self.commit_aux_since(before)))
    }

    /// Run an interpreted builtin command on the native environment and retain its extension entries.
    pub(super) fn lean_builtin_command(&mut self, decl: &str, label: &str, core_tactic: bool, stx: &crate::parse::stx::Stx) -> R<()> {
        let Some(mut meta) = Meta::enter(self) else { return err(format!("{label} needs the meta layer")) };
        let Some(f) = meta.rt.find_str(decl) else {
            return err(format!("meta layer: no IR for {decl}"));
        };
        let out = meta.core_run(core_tactic, label, |meta| {
            let source = meta.rt.host.source;
            let l = parser::encode_stx(&mut meta.rt.host, source, stx);
            meta.run_command(f, l)
        });
        drop(meta);
        match out {
            Ok(Some(recs)) => self.take_records(recs),
            Ok(None) => err(format!("unexpected syntax {label}")),
            Err(msg) => err(msg),
        }
    }

    /// The records a dependency's command or attribute made, taken up with the command's other records when it ends;
    /// a namespace as the native elaborator registers its own.
    fn take_records(&mut self, recs: Vec<LeanRecord>) -> R<()> {
        for r in recs {
            let rec = crate::record::Record::from_json(&mut self.m.st().names, &crate::json::J::parse(&r.record))
                .map_err(|e| crate::meta::Ex::Error(format!("meta layer: a record {}: {e}", r.record).into()))?;
            match rec {
                crate::record::Record::Tag(crate::record::Tag::Namespace, n) => self.register_namespace(n)?,
                rec => {
                    if let Some(logged) = self.take_lean_record(rec, &r.entries) {
                        // Retaining the entries' terms reads this elaborator's store.
                        let mut meta = Meta::enter(self).expect("records come from the meta layer");
                        let cached = env::retain_record_entries(&mut meta.rt, &logged, r.entries);
                        drop(meta);
                        cached.map_err(|Trap(t)| crate::meta::Ex::Error(format!("meta layer: {t}").into()))?;
                    }
                }
            }
        }
        Ok(())
    }

    /// Take up record `r` of Lean code with its `RecordEntry`s `entries`: in force natively, and logged for the module
    /// states of the extensions that take the module's records (`env::catch_up`). The caller retains the
    /// payload on the returned journal entry. Other entries are already in the carried Lean state.
    pub(in crate::elab::lean_meta) fn take_lean_record(&mut self, r: crate::record::Record, entries: &frame::Owned) -> Option<std::rc::Rc<Logged>> {
        let logged = (file_build() && unsafe { array_size(entries.0) } > 0)
            .then(|| push_record(self.m.st_ref().names.display(self.module).to_string(), &r, self.effects.entries.layer));
        self.m.add_held_entry(&r);
        // An `example` discards its environment, the entries its Lean code's realizations made with it.
        if !self.in_example {
            self.effects.entries.push(r);
        }
        logged
    }

    /// Print a term for insertion into source, with metavariables delaborated as holes.
    pub(super) fn pretty_hint_term(&mut self, value: crate::expr::Expr) -> R<String> {
        self.pretty_term("Leap.hintTerm", value)
    }

    /// Lean's `ppExpr` followed by `Format.pretty`.
    pub(super) fn pretty_diagnostic_term(&mut self, value: crate::expr::Expr) -> R<String> {
        self.pretty_term("Leap.diagnosticTerm", value)
    }

    fn pretty_term(&mut self, renderer: &str, value: crate::expr::Expr) -> R<String> {
        let lctx = self.m.lctx();
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("term rendering requires the Lean meta layer"))?;
        let r = meta.render_string(renderer, lctx, &[value], |host| handles::expr(host, value).into_raw());
        drop(meta);
        r.map_err(crate::meta::Ex::error)
    }

    pub(super) fn default_on_linter_enabled(&mut self, option: &str) -> R<bool> {
        let Some(mut meta) = Meta::enter(self) else {
            return Ok(self.scope_option(option).or_else(|| self.scope_option("linter.all"))
                .as_deref() != Some("false"));
        };
        let rt = &mut meta.rt;
        let result = options::caller(rt).map(|opts| {
            let opts = env::State(opts.into_raw());
            let mut enabled = 1;
            for key in ["linter.all", option] {
                let name = rt.elab().m.n(key);
                let key = env::State(syntax::lean_name(&mut rt.host, name));
                enabled = options::bool_value(opts.0, key.0, enabled);
            }
            enabled != 0
        });
        drop(meta);
        result.map_err(|Trap(text)| crate::meta::Ex::error(text))
    }

    /// The text of `msg`: a Lean exception's formatted, on first use, in the environment it was thrown in.
    pub(crate) fn error_text<'a>(&mut self, msg: &'a crate::meta::ErrMsg) -> &'a str {
        if let Some(text) = msg.formatted() { return text; }
        let mut meta = Meta::enter(self).expect("the runtime of a Lean exception");
        messages::error_text(&mut meta.rt, msg)
    }

    /// What `ex` says: an error's text, else the exception's name.
    pub(crate) fn ex_text(&mut self, ex: &crate::meta::Ex) -> String {
        match ex {
            crate::meta::Ex::Error(msg) => self.error_text(msg).to_owned(),
            ex => format!("{ex:?}"),
        }
    }

    pub(super) fn bind_meta_message(&mut self, msg: &crate::meta::ErrMsg) -> R<()> {
        let Some(data) = msg.structure().filter(|data| data.needs_reader()) else { return Ok(()) };
        let reference = msg.reference().unwrap_or(self.get_ref()).clone();
        let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
        let rt = &mut meta.rt;
        let result = data.bind(rt, &reference);
        drop(meta);
        result.map_err(|Trap(s)| crate::meta::Ex::error(s))
    }

    pub(super) fn message_with_const(&mut self, before: impl Into<String>, name: crate::name::Name, after: impl Into<String>) -> crate::meta::ErrMsg {
        use crate::meta::msg_data::MsgData::{ConstName, Text};
        self.message_from_parts(vec![Text(before.into()), ConstName(name), Text(after.into())])
    }

    /// The message composed of `parts`.
    pub(crate) fn message_from_parts(&mut self, parts: Vec<crate::meta::msg_data::MsgData>) -> crate::meta::ErrMsg {
        self.msg(crate::meta::msg_data::MsgData::Compose(parts))
    }

    /// Lean's throwError captures the diagnostic before speculative elaboration can restore its state.
    pub(crate) fn structured_message(&mut self, text: String, msg: crate::meta::Msg) -> crate::meta::ErrMsg {
        if let crate::meta::Msg::Throw { lean, args } = &msg && args.is_empty() && lean.context_free() {
            let mut deferred = crate::meta::ErrMsg::deferred_throw(text, msg);
            deferred.set_ref(&self.get_ref().clone());
            return deferred;
        }
        self.capture_message(text.into(), |text| match msg {
            crate::meta::Msg::Text => messages::NativeAction::Text(text.native_text().into()),
            msg => messages::NativeAction::Throw(msg),
        })
    }

    pub(super) fn app_ambiguity(&mut self, messages: &[crate::meta::ErrMsg]) -> crate::meta::ErrMsg {
        let text = format!("Ambiguous term with {} possible interpretations", messages.len());
        self.capture_message(text.into(), |_| messages::NativeAction::Ambiguity(messages.to_vec()))
    }

    pub(crate) fn with_message_hint(
        &mut self, msg: crate::meta::ErrMsg, reference: Stx, text: crate::meta::msg_data::MsgData, suggestions: Vec<crate::meta::HintSuggestion>,
    ) -> crate::meta::ErrMsg {
        let hint = crate::meta::DiagnosticHint { reference, text, suggestions };
        let msg = self.capture_message(msg, |msg| messages::NativeAction::Hint(msg.clone(), hint));
        // Lean records a hint's code action at the operation that attaches it, even when a caller catches the error.
        if let Some(data) = msg.structure() {
            let mut meta = Meta::enter(self).expect("runtime of a captured diagnostic");
            let result = data.data(&mut meta.rt);
            drop(meta);
            if let Err(Trap(error)) = result { return error.into(); }
        }
        msg
    }

    pub(super) fn with_rewrite_diagnostic(&mut self, msg: crate::meta::ErrMsg, function: &'static str,
        roots: &[crate::expr::Expr],
    ) -> crate::meta::ErrMsg {
        self.capture_message(msg, |cause| messages::NativeAction::Rewrite {
            cause: cause.clone(), function, roots: roots.to_vec(),
        })
    }

    fn capture_message(
        &mut self, mut msg: crate::meta::ErrMsg,
        action: impl FnOnce(&crate::meta::ErrMsg) -> messages::NativeAction,
    ) -> crate::meta::ErrMsg {
        let reference = self.get_ref().clone();
        let Some(mut meta) = Meta::enter(self) else { return msg };
        let rt = &mut meta.rt;
        msg.set_ref(&reference);
        let data = StructuredMessage::capture(rt, reference, action(&msg));
        drop(meta);
        match data {
            Ok(data) => msg.with_structure(data),
            Err(Trap(error)) => format!("could not construct diagnostic ({}): {error}", self.error_text(&msg)).into(),
        }
    }

    pub(super) fn freeze_diagnostics(&mut self) {
        if !self.pending_diagnostics.has_live() { return; }
        let Some(mut meta) = Meta::enter(self) else { return };
        let rt = &mut meta.rt;
        messages::freeze(rt);
        drop(meta);
    }

    /// The warnings of Lean's `checkExponent` for the exponents the engine refused since the last call, at the current
    /// reference, each kind once in the command's message log.
    pub(crate) fn log_refused_exponents(&mut self) -> R<()> {
        let refused = self.m.take_refused_exponents();
        if refused.is_empty() { return Ok(()); }
        let reference = self.get_ref().clone();
        let lctx = self.m.lctx();
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("exponent warnings require the Lean meta layer"))?;
        let rt = &mut meta.rt;
        let result = refused.into_iter().try_for_each(|n| {
            let n = env::State(lean_rt::prims::num::mk_nat(num_bigint::BigInt::from(n)));
            messages::run_frame(rt, &reference, lctx, &[], |rt, spec| {
                let f = fun(rt, "Leap.nativeExponentWarning");
                rt.call_borrowing(f, &[spec.raw() as u64, n.0 as u64, bx(0) as u64]).map(|o| unsafe { Obj::from_raw(o as O) })
            }).map(drop)
        });
        drop(meta);
        result
    }

    /// Log a previously constructed message at its reporting location.
    pub(super) fn emit_message(
        &mut self,
        reference: &crate::syntax::Syntax,
        severity: super::log::Severity,
        msg: crate::meta::ErrMsg,
        linter: Option<crate::name::Name>,
    ) -> R<()> {
        // `logAt`: the reference's position, and its tail position or else the position as the end.
        let start = reference.head_pos().unwrap_or(0);
        let stop = reference.tail_end().unwrap_or(start);
        self.emit_range(reference, start, Some(stop), severity, msg, linter)
    }

    /// Format the texts of the command's messages that have none yet (`messages::render_texts`).
    pub(crate) fn render_message_texts(&mut self) {
        if let Some(mut meta) = Meta::enter(self) {
            messages::render_texts(&mut meta.rt);
        }
    }

    /// A message at `start`, ending at `stop` when it has an end position, about `reference`.
    pub(super) fn emit_range(
        &mut self,
        reference: &crate::syntax::Syntax,
        start: u32,
        stop: Option<u32>,
        severity: super::log::Severity,
        msg: crate::meta::ErrMsg,
        linter: Option<crate::name::Name>,
    ) -> R<()> {
        use super::log::{Message, Severity};
        self.log_refused_exponents()?;
        // `CoreM`'s `logMessage` under `suppressElabErrors`: only a message with a tag it keeps.
        if self.suppress_elab_errors && !msg.kept_on_partial_syntax() {
            return Ok(());
        }
        let lctx = self.m.lctx();
        let Some(mut meta) = Meta::enter(self) else {
            let src = self.parser_view.as_ref().map_or("", |v| &v.src);
            let pos = start as usize;
            let prefix = &src[..src.floor_char_boundary(pos.min(src.len()))];
            let line = 1 + prefix.bytes().filter(|&b| b == b'\n').count();
            let column = if pos > src.len() { pos - src.len() } else { prefix.rsplit('\n').next().unwrap_or("").chars().count() };
            let severity = if severity == Severity::Warning && self.scope_option("warningAsError").as_deref() == Some("true") {
                Severity::Error
            } else { severity };
            let text = msg.formatted().expect("without the meta layer every message is native").to_owned();
            self.messages.push(Message { line, column, end: None, name: None, severity, silent: false, flags: Default::default(), text: text.into(), lean: None, reported: false });
            return Ok(());
        };
        let rt = &mut meta.rt;
        let result = (|| {
            let sev = bx(severity as usize) as u64;
            if let Some(data) = boundary::observed_structure(rt, &msg).map_err(crate::meta::Ex::trap)? {
                let lean = data.data(rt).map_err(crate::meta::Ex::trap)?;
                messages::logging(rt, &data, |rt| messages::run_frame(rt, reference, lctx, &[], |rt, spec| {
                    let f = fun(rt, "Leap.nativeStructuredMessage");
                    let opt = env::State(linter.map_or(bx(0), |n| env::some(syntax::lean_name(&mut rt.host, n))));
                    rt.call_borrowing(f, &[spec.raw() as u64, sev, opt.0 as u64, lean.0 as u64, bx(0) as u64]).map(|o| unsafe { Obj::from_raw(o as O) })
                }))?;
            } else {
                let logged = (|| {
                    let opts = options::caller(rt)?.into_raw() as u64;
                    let text = mk_string(msg.formatted().expect("a message without structure is native"));
                    let f = rt.find_str("Leap.nativeTextMessage").expect("Leap.nativeTextMessage");
                    let stop = stop.map_or(bx(0), |p| env::some(bx(p as usize)));
                    let m = env::State(rt.call(f, &[bx(start as usize) as u64, stop as u64, sev, text as u64, opts, bx(0) as u64])? as O);
                    messages::append(rt, m.0)
                })();
                logged.map_err(crate::meta::Ex::trap)?;
            }
            Ok(())
        })();
        drop(meta);
        result
    }

    /// Emit a silent, tagged `Lean.Message` directly into Lean's `MessageLog` (e.g. `goalsAccomplished`
    /// in server mode), preserving it across subsequent `lean_meta` callbacks (such as frontend linters).
    pub(super) fn emit_silent_tagged_message(
        &mut self,
        reference: &crate::syntax::Syntax,
        severity: super::log::Severity,
        tag_name: &str,
        text: &str,
    ) -> R<()> {
        let start = reference.head_pos().unwrap_or(0);
        let stop = reference.tail_end().unwrap_or(start);
        let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
        let rt = &mut meta.rt;
        let result = (|| {
            let opts = options::caller(rt)?.into_raw() as u64;
            let sev = bx(severity as usize) as u64;
            let text_obj = mk_string(text);
            let f = rt.find_str("Leap.nativeTextMessage").expect("Leap.nativeTextMessage");
            let stop_obj = env::some(bx(stop as usize));
            let m = env::State(rt.call(
                f,
                &[bx(start as usize) as u64, stop_obj as u64, sev, text_obj as u64, opts, bx(0) as u64],
            )? as O);
            unsafe {
                // `m.0` is freshly constructed by `Leap.nativeTextMessage` (uniquely owned).
                // Wrap `data` (object field 4) in `MessageData.tagged tag_name data` (ctor tag 8)
                // and set `isSilent := true` (scalar byte offset 2 after 5 object fields).
                let old_data = ctor_get(m.0, 4);
                let tag_obj = lean_rt::images::mk_name(tag_name);
                let tagged = lean_rt::obj::alloc_ctor(8, 2, 0);
                lean_rt::obj::ctor_set(tagged, 0, tag_obj);
                lean_rt::obj::ctor_set(tagged, 1, old_data);
                lean_rt::obj::ctor_set(m.0, 4, tagged);
                *(lean_rt::obj::ctor_scalar(m.0, 5, 2) as *mut u8) = 1;
            }
            messages::append(rt, m.0)
        })();
        drop(meta);
        result.map_err(crate::meta::Ex::trap)
    }

    /// Lean's `TryThis.addSuggestion`: the message and code action belong to `keyword`,
    /// and the edit replaces `original` with the pretty-printed tactic.
    pub(crate) fn add_tactic_suggestion(
        &mut self,
        keyword: &crate::syntax::Syntax,
        original: &crate::syntax::Syntax,
        replacement: &crate::syntax::Syntax,
    ) -> R<()> {
        let lctx = self.m.lctx();
        let Some(mut meta) = Meta::enter(self) else { return err("tactic suggestions require the Lean meta layer") };
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, keyword, lctx, &[], |rt, spec| {
            let original = env::State(syntax::to_lean(&mut rt.host, original));
            let replacement = env::State(syntax::to_lean(&mut rt.host, replacement));
            let f = fun(rt, "Leap.nativeTacticSuggestion");
            rt.call_borrowing(f, &[spec.raw() as u64, original.0 as u64, replacement.0 as u64, bx(0) as u64]).map(|o| unsafe { Obj::from_raw(o as O) })
        });
        drop(meta);
        result.map(drop)
    }

    pub(super) fn add_term_suggestion(
        &mut self, keyword: &Stx, original: Stx, replacement: crate::expr::Expr,
    ) -> R<()> {
        let lctx = self.m.lctx();
        let Some(mut meta) = Meta::enter(self) else { return err("term suggestions require the Lean meta layer") };
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, keyword, lctx, &[replacement], |rt, spec| {
            let original = env::State(syntax::to_lean(&mut rt.host, &original));
            let replacement = handles::expr(&mut rt.host, replacement);
            let f = fun(rt, "Leap.nativeTermSuggestion");
            rt.call_borrowing(f, &[spec.raw() as u64, original.0 as u64, replacement.borrow().raw() as u64, bx(0) as u64]).map(|o| unsafe { Obj::from_raw(o as O) })
        });
        drop(meta);
        result.map(drop)
    }

    pub(super) fn search_library_for_term(&mut self, goal: u32) -> R<Option<bool>> {
        let reference = self.get_ref().clone();
        let lctx = self.m.mdecl(goal).lctx;
        let term = self.m.st().mvar(goal);
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("library search requires the Lean meta layer"))?;
        let value = messages::run_frame(&mut meta.rt, &reference, lctx, &[term], |rt, spec| {
            let f = fun(rt, "Leap.searchLibraryForTerm");
            let id = handles::mvar_name(&mut rt.host, goal);
            rt.call_borrowing(f, &[spec.raw() as u64, id.borrow().raw() as u64, bx(0) as u64]).map(|o| unsafe { Obj::from_raw(o as O) })
        })?;
        Ok(if is_scalar(value.0) { None } else { Some(unsafe { unbx(ctor_get(value.0, 0)) } != 0) })
    }

    /// Lean's `GuessLex.reportTerminationMeasures` (measure `fn_`) and `Structural.reportTermMeasure` (structural
    /// argument `rec_arg`) for the predefinition at `pre_ref` with value `value`.
    pub(super) fn report_termination_measure(
        &mut self, pre_ref: &Stx, by_q: Option<&Stx>, value: crate::expr::Expr, fn_: crate::expr::Expr, rec_arg: Option<usize>, extra_params: usize,
    ) -> R<()> {
        let lctx = self.m.lctx();
        let Some(mut meta) = Meta::enter(self) else { return err("termination measure reports require the Lean meta layer") };
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, pre_ref, lctx, &[value, fn_], |rt, spec| {
            let pre_ref = env::State(syntax::to_lean(&mut rt.host, pre_ref));
            let by_q = env::State(match by_q {
                Some(r) => { let r = syntax::to_lean(&mut rt.host, r); unsafe { let o = alloc_ctor(1, 1, 0); ctor_set(o, 0, r); o } }
                None => bx(0),
            });
            let value = handles::expr(&mut rt.host, value);
            let fn_ = handles::expr(&mut rt.host, fn_);
            let rec_arg = env::State(match rec_arg {
                Some(i) => unsafe { let o = alloc_ctor(1, 1, 0); ctor_set(o, 0, bx(i)); o },
                None => bx(0),
            });
            let f = fun(rt, "Leap.reportTerminationMeasure");
            rt.call_borrowing(f, &[spec.raw() as u64, pre_ref.0 as u64, by_q.0 as u64, value.borrow().raw() as u64, fn_.borrow().raw() as u64,
                rec_arg.0 as u64, bx(extra_params) as u64, bx(0) as u64]).map(|o| unsafe { Obj::from_raw(o as O) })
        });
        drop(meta);
        result.map(drop)
    }

    /// Run a registered configuration elaborator in the calling tactic context.
    fn eval_tactic_config(&mut self, cfg: &Stx, goals: &[u32], elaborator: &str) -> R<env::State> {
        let roots: Vec<_> = goals.iter().map(|&g| self.m.st().mvar(g)).collect();
        let recover = self.tactic_recover as u64;
        let lctx = self.m.lctx();
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("tactic configuration requires the Lean meta layer"))?;
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, cfg, lctx, &roots, |rt, spec| {
            let f = fun(rt, elaborator);
            let cfg = env::State(syntax::to_lean(&mut rt.host, cfg));
            let goals = env::State(lean_goals(&mut rt.host, goals));
            rt.call_borrowing(f, &[spec.raw() as u64, cfg.0 as u64, goals.0 as u64, recover, bx(0) as u64]).map(|o| unsafe { Obj::from_raw(o as O) })
        });
        drop(meta);
        result
    }

    pub(super) fn constructor_first(&mut self, cfg: &Stx, goals: &[u32]) -> R<bool> {
        if cfg.kind() == self.k.opt_config && cfg.arg(0).kind() == self.k.null && cfg.arg(0).nargs() == 0 {
            return Ok(false);
        }
        let value = self.eval_tactic_config(cfg, goals, "Leap.constructorFirst")?;
        Ok(unbx(value.0) != 0)
    }

    pub(super) fn decide_config(&mut self, cfg: &Stx, goals: &[u32], native: bool) -> R<super::tactic_basic::DecideConfig> {
        use super::tactic_basic::DecideConfig;
        if cfg.kind() == self.k.opt_config && cfg.arg(0).kind() == self.k.null && cfg.arg(0).nargs() == 0 {
            return Ok(DecideConfig::default());
        }
        let elaborator = if native { "Leap.nativeDecideConfig" } else { "Leap.decideConfig" };
        let value = self.eval_tactic_config(cfg, goals, elaborator)?;
        Ok(unsafe {
            let rest = ctor_get(value.0, 1);
            DecideConfig {
                kernel: unbx(ctor_get(value.0, 0)) != 0,
                native: unbx(ctor_get(rest, 0)) != 0,
                revert: unbx(ctor_get(rest, 1)) != 0,
            }
        })
    }

    pub(super) fn native_decide_proof(&mut self, name: Name, target: crate::expr::Expr, dec: crate::expr::Expr) -> R<crate::expr::Expr> {
        let reference = self.get_ref().clone();
        let lctx = self.m.lctx();
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("native decision requires the Lean meta layer"))?;
        let rt = &mut meta.rt;
        let value = messages::run_frame(rt, &reference, lctx, &[target, dec], |rt, spec| {
            let f = fun(rt, "Leap.nativeDecideProof");
            let name = env::State(syntax::lean_name(&mut rt.host, name));
            let target = handles::expr(&mut rt.host, target);
            let dec = handles::expr(&mut rt.host, dec);
            rt.call_borrowing(f, &[spec.raw() as u64, name.0 as u64, target.borrow().raw() as u64, dec.borrow().raw() as u64, bx(0) as u64])
                .map(|o| unsafe { Obj::from_raw(o as O) })
        })?;
        handles::to_expr(&mut rt.host, unsafe { Ref::from_raw(value.0) }).map_err(crate::meta::Ex::trap)
    }

    pub(super) fn omega_config(&mut self, cfg: &Stx, goals: &[u32]) -> R<super::omega_tac::OmegaConfig> {
        use super::omega_tac::OmegaConfig;
        if cfg.nargs() == 0 || (cfg.kind() == self.k.opt_config && cfg.arg(0).kind() == self.k.null && cfg.arg(0).nargs() == 0) {
            return Ok(OmegaConfig::default());
        }
        let value = self.eval_tactic_config(cfg, goals, "Leap.omegaConfig")?;
        Ok(unsafe {
            let tail = ctor_get(value.0, 1);
            let last = ctor_get(tail, 1);
            OmegaConfig {
                split_disjunctions: unbx(ctor_get(value.0, 0)) != 0,
                split_nat_sub: unbx(ctor_get(tail, 0)) != 0,
                split_nat_abs: unbx(ctor_get(last, 0)) != 0,
                split_min_max: unbx(ctor_get(last, 1)) != 0,
            }
        })
    }

    /// `elabRewriteConfig` runs the registered configuration evaluators, including their
    /// completion info, field references and per-item error recovery.
    pub(super) fn rw_config(&mut self, cfg: &Stx, goals: &[u32]) -> R<super::tactic::RewriteConfig> {
        use crate::meta::{Transparency as T, kabstract::Occurrences};
        use super::tactic::RewriteConfig;
        if cfg.kind() == self.k.opt_config && cfg.arg(0).kind() == self.k.null && cfg.arg(0).nargs() == 0 {
            return Ok(RewriteConfig::default());
        }
        let value = self.eval_tactic_config(cfg, goals, "Leap.rewriteConfig")?;
        let (transparency, offset_constraints, occs) = unsafe {
            let tail = ctor_get(value.0, 1);
            (unbx(ctor_get(value.0, 0)), unbx(ctor_get(tail, 0)) != 0, ctor_get(tail, 1))
        };
        let transparency = match transparency {
            0 => T::All, 1 => T::Default, 2 => T::Reducible,
            3 => T::Instances, 4 => T::None, 5 => T::Implicit,
            _ => return err("invalid Lean transparency mode"),
        };
        let occurrences = if is_scalar(occs) {
            Occurrences::All
        } else {
            let mut list = unsafe { ctor_get(occs, 0) };
            let mut indices = Vec::new();
            while !is_scalar(list) {
                let i = unsafe { ctor_get(list, 0) };
                if is_scalar(i) {
                    indices.push(unbx(i) as u64);
                } else if let Some(n) = num_traits::ToPrimitive::to_u64(&lean_rt::prims::num::big(i)) {
                    indices.push(n);
                }
                list = unsafe { ctor_get(list, 1) };
            }
            match unsafe { tag(occs) } {
                1 => Occurrences::Pos(indices),
                2 => Occurrences::Neg(indices),
                _ => return err("invalid Lean occurrence selector"),
            }
        };
        Ok(RewriteConfig { transparency, offset_constraints, occurrences })
    }

    /// Diagnostic goal rendering through the same Lean printer as unsolved-goal messages.
    pub(super) fn instance_diagnostic(&mut self, diagnostic: super::instances::InstanceDiagnostic) -> R<String> {
        use super::instances::InstanceDiagnostic as D;
        let lctx = self.m.lctx();
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::Error("instance diagnostics require the Lean meta layer".into()))?;
        let roots = diagnostic.roots();
        let result = meta.render_string("Leap.instanceDiagnostic", lctx, &roots, |host| {
            fn terms<C: Core>(h: &mut MetaHost<C>, xs: &[crate::expr::Expr]) -> O {
                let xs: Vec<_> = xs.iter().map(|&x| handles::expr(h, x).into_raw()).collect();
                lean_rt::prims::array::mk_array(&xs)
            }
            let indices = |xs: &[u32]| lean_rt::prims::array::mk_array(&xs.iter().map(|&x| bx(x as usize)).collect::<Vec<_>>());
            match diagnostic {
                D::NonClass(inst, target) => syntax::mk(0, &[syntax::lean_name(host, inst), handles::expr(host, target).into_raw()]),
                D::Impossible(pos, args) => syntax::mk(1, &[indices(&pos), terms(host, &args)]),
                D::Stuck(inst, ty, args) => syntax::mk(2, &[syntax::lean_name(host, inst), handles::expr(host, ty).into_raw(), terms(host, &args)]),
                D::OutParams(target) => syntax::mk(3, &[handles::expr(host, target).into_raw()]),
                D::SynthOrder(inst, order, tys) => syntax::mk(4, &[syntax::lean_name(host, inst), indices(&order), terms(host, &tys)]),
            }
        });
        drop(meta);
        result.map_err(|e| crate::meta::Ex::Error(e.into()))
    }

    /// Render the tactic dump's textual goals with Lean's standard delaborator.
    pub(crate) fn diagnostic_goals(&mut self, goals: &[u32]) -> Result<String, String> {
        let lctx = self.m.mdecl(goals[0]).lctx;
        let roots: Vec<_> = goals.iter().map(|&goal| self.m.st().mvar(goal)).collect();
        let mut meta = Meta::enter(self).ok_or("goal rendering requires the Lean meta layer")?;
        meta.render_string("Leap.diagnosticGoalsMessage", lctx, &roots, |host| lean_goals(host, goals))
    }

    /// The exception Lean's synchronous `addDecl` raises for a kernel refusal.
    pub(super) fn kernel_refusal_exception(&mut self, report: &crate::kernel::report::Report) -> R<crate::meta::Ex> {
        use crate::meta::Ex;

        let mut meta = Meta::enter(self).ok_or_else(|| Ex::error("kernel exception rendering requires the Lean meta layer"))?;
        let rt = &mut meta.rt;
        let options = env::State(options::caller(rt).map_err(Ex::trap)?.into_raw());
        let error = env::State(kernel_exception::kernel_error(rt, Some(report), "", options.0).map_err(Ex::trap)? as O);
        frame::exception(rt, unsafe { ctor_get(error.0, 0) }).map_err(Ex::trap)
    }

    pub(super) fn simp_loop_linter_enabled(&mut self) -> R<bool> {
        let module = self.module;
        let Some(mut meta) = Meta::enter(self) else { return Ok(false) };
        let rt = &mut meta.rt;
        let result = (|| {
            let env = env::environment(rt, module)?;
            let opts = env::State(options::caller(rt)?.into_raw());
            let f = fun(rt, "Leap.simpLoopLinterEnabled");
            let result = rt.call_borrowing(f, &[env.0 as u64, opts.0 as u64, bx(0) as u64])? as O;
            Ok(unbx(env::est_value(rt, result, "loopingSimpArgs linter option")?) != 0)
        })();
        drop(meta);
        result.map_err(|Trap(msg)| crate::meta::Ex::error(msg))
    }

    pub(super) fn warn_simp_loop(
        &mut self,
        origin: &super::simp_stats::Origin,
        used: &[super::simp_stats::Origin],
        forced: bool,
        exception: &crate::meta::Ex,
    ) -> R<()> {
        let reference = self.get_ref().clone();
        let roots: Vec<_> = used.iter().filter_map(|origin| match origin {
            super::simp_stats::Origin::Fvar(x) => Some(self.m.st().fvar(*x)),
            _ => None,
        }).collect();
        let lctx = self.m.lctx();
        let Some(mut meta) = Meta::enter(self) else { return Ok(()); };
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, &reference, lctx, &roots, |rt, spec| {
            let theorem = unsafe { Obj::from_raw(native_origin(rt, origin)) };
            let others = used.iter().filter(|o| o.id() != origin.id())
                .map(|o| unsafe { Obj::from_raw(native_origin(rt, o)) }).collect::<Vec<_>>();
            let others = Obj::array(others.into_iter());
            let message = messages::ex_text(rt, &exception);
            let message = Obj::string(&message);
            let f = fun(rt, "Leap.warnNativeSimpLoop");
            rt.call_borrowing(f, &[spec.raw() as u64, theorem.borrow().raw() as u64, others.borrow().raw() as u64, message.borrow().raw() as u64, forced as u64, bx(0) as u64]).map(|o| unsafe { Obj::from_raw(o as O) })
        });
        drop(meta);
        result.map(drop)
    }

    /// Lean's `withSimpDiagnostics`: `Simp.reportDiag` of a simp tactic's counters `diag`, at the current reference.
    pub(super) fn report_simp_diag(&mut self, diag: &super::simp_stats::SimpDiag) -> R<()> {
        if diag.used.is_empty() && diag.tried.is_empty() && diag.congr.is_empty() && diag.bad_keys.is_empty() {
            return Ok(());
        }
        let reference = self.get_ref().clone();
        let ctx = self.m.lctx();
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("simp diagnostics require the Lean meta layer"))?;
        let rt = &mut meta.rt;
        let roots: Vec<_> = diag.bad_keys.iter().map(|(_, _, p)| *p).collect();
        let result = messages::run_frame(rt, &reference, ctx, &roots, |rt, spec| {
            let counts = |rt: &mut Rt<MetaHost<C>>, c: &im::HashMap<super::simp_stats::OriginId, (super::simp_stats::Origin, u32)>| {
                let v: Vec<O> = c.values().map(|(o, n)| {
                    let o = native_origin(rt, o);
                    unsafe {
                        let p = alloc_ctor(0, 2, 0);
                        ctor_set(p, 0, o);
                        ctor_set(p, 1, bx(*n as usize));
                        p
                    }
                }).collect();
                env::State(lean_rt::prims::array::mk_array(&v))
            };
            let used = counts(rt, &diag.used);
            let tried = counts(rt, &diag.tried);
            let congr: Vec<O> = diag.congr.iter().map(|(&n, &k)| {
                let ln = syntax::lean_name(&mut rt.host, n);
                inc(ln);
                unsafe {
                    let p = alloc_ctor(0, 2, 0);
                    ctor_set(p, 0, ln);
                    ctor_set(p, 1, bx(k as usize));
                    p
                }
            }).collect();
            let congr = env::State(lean_rt::prims::array::mk_array(&congr));
            let bad = env::State(simp::bad_key_entries(rt, diag, native_origin));
            let f = rt.find_str("Leap.reportSimpDiag").expect("Leap.reportSimpDiag");
            rt.call_borrowing(f, &[spec.raw() as u64, used.0 as u64, tried.0 as u64, congr.0 as u64, bad.0 as u64, bx(0) as u64]).map(|o| unsafe { Obj::from_raw(o as O) })
        });
        drop(meta);
        result.map(drop)
    }

    /// Render the original goal even when assignment has moved its unsolved holes into another goal.
    pub(super) fn log_unassigned_mvar(&mut self, reference: &Stx, lead: &str, goal: u32, ctx: crate::meta::Ctx, app: Option<crate::expr::Expr>, extra: Option<&crate::meta::msg_data::MsgData>) -> R<()> {
        let mut roots: Vec<_> = std::iter::once(self.m.st().mvar(goal)).chain(app).collect();
        if let Some(extra) = extra { extra.roots(self.m.st(), &mut roots); }
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("metavariable diagnostics require the Lean pretty printer"))?;
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, reference, ctx, &roots, |rt, spec| {
            let f = rt.find_str("Leap.logUnassignedMVar").expect("Leap.logUnassignedMVar");
            let app = env::State(app.map_or(bx(0), |e| env::some(handles::expr(&mut rt.host, e).into_raw())));
            let lead = env::State(mk_string(lead));
            let extra = env::State(match extra {
                Some(extra) => env::some(boundary::native_msg(rt, extra)?.into_raw()),
                None => bx(0),
            });
            let goal = handles::mvar_name(&mut rt.host, goal);
            rt.call_borrowing(f, &[spec.raw() as u64, lead.0 as u64, goal.borrow().raw() as u64, app.0 as u64, extra.0 as u64, bx(0) as u64]).map(|o| unsafe { Obj::from_raw(o as O) })
        });
        drop(meta);
        result.map(drop)
    }

    /// `LevelMVarErrorInfo.logError` of a Lean registration: `data` (else Lean's default text) and `expr` with its
    /// universe metavariables exposed, in the registration context `ctx`.
    pub(super) fn log_unassigned_levels_lean(&mut self, reference: &Stx, ctx: crate::meta::Ctx, data: Option<&crate::meta::msg_data::MsgData>, expr: crate::expr::Expr) -> R<()> {
        let mut roots = vec![expr];
        if let Some(data) = data { data.roots(self.m.st(), &mut roots); }
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("universe diagnostics require the Lean pretty printer"))?;
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, reference, ctx, &roots, |rt, spec| {
            let f = rt.find_str("Leap.logUnassignedLevels").expect("Leap.logUnassignedLevels");
            let data = env::State(match data {
                Some(data) => env::some(boundary::native_msg(rt, data)?.into_raw()),
                None => bx(0),
            });
            let e = handles::expr(&mut rt.host, expr);
            rt.call_borrowing(f, &[spec.raw() as u64, data.0 as u64, e.borrow().raw() as u64, bx(0) as u64]).map(|o| unsafe { Obj::from_raw(o as O) })
        });
        drop(meta);
        result.map(drop)
    }

    /// Lean's handler of the attribute `name`, whichever module registers it, applied to `decl` (`inst`, an
    /// `attrInstance`) through `LeapMeta.runAttribute`.
    pub(super) fn lean_meta_handler(&mut self, decl: crate::name::Name, inst: &Stx, name: &str) -> Option<R<()>> {
        let n = self.m.n(name);
        let mut meta = Meta::enter(self)?;
        let ran = meta.run_attribute(decl, n, inst);
        drop(meta);
        Some(match ran {
            Ok(Some(recs)) => self.take_records(recs),
            Ok(None) => err(format!("attribute {name} rejects its syntax")),
            Err(msg) => err(msg),
        })
    }

    /// `attribute [-attr] decl`'s erasure of Lean's attribute `attr` from `decl` (`stx`, the identifier), through
    /// `LeapMeta.runEraseAttribute`.
    pub(super) fn lean_meta_erase_attribute(&mut self, decl: crate::name::Name, attr: crate::name::Name, stx: &Stx) -> R<()> {
        let Some(mut meta) = Meta::enter(self) else { return err("attribute erasure needs the meta layer") };
        if let Some(e) = &meta.rt.host.exts.module_error {
            return err(e.clone());
        }
        let rt = &mut meta.rt;
        let la = syntax::lean_name(&mut rt.host, attr);
        let ld = syntax::lean_name(&mut rt.host, decl);
        let s = syntax::to_lean(&mut rt.host, stx);
        inc(s);
        let run = rt.host.fns.run_erase_attribute;
        let ran = meta.run_lean_command(run, &[la as u64, ld as u64, s as u64], s);
        drop(meta);
        match ran {
            Ok(Some(recs)) => self.take_records(recs),
            Ok(None) => err("attribute erasure rejects its syntax"),
            Err(msg) => err(msg),
        }
    }

    /// Lean's own `grind` attribute `name` (`grind`, `lia` and their `?` and `!` forms) with a pattern kind applied to
    /// `decl` (`inst`, an `attrInstance`): Lean's handler (`mkGrindAttr`'s `add`) run through `LeapMeta.runAttribute`
    /// as a run of a Lean tactic (`coreTactics`, as `@[grind]`); the entries it adds stay in Lean's extension state
    /// and their records are taken up (`take_records`). A definition's equation lemmas, from which it makes the
    /// patterns, are the native elaborator's.
    pub(super) fn lean_meta_grind_attribute(&mut self, decl: crate::name::Name, inst: &Stx, name: &str) -> R<()> {
        if Meta::enter(self).is_none() {
            return err(format!("attribute {name} needs the meta layer"));
        }
        if matches!(self.m.env_get(decl).map(|c| &c.kind), Some(crate::env::Kind::Def { .. })) {
            self.eqns_for(decl)?;
        }
        let barriers = self.realization_barriers.len();
        if let Some(block) = self.realizations_off.remove(&decl) {
            self.realization_barriers.push(block);
        }
        let n = self.m.n(name);
        let mut meta = Meta::enter(self).expect("the loaded meta layer");
        meta.rt.host.adds_native = Some(name.to_string());
        let out = meta.core_run(true, "@[grind]", |meta| meta.run_attribute(decl, n, inst));
        meta.rt.host.adds_native = None;
        drop(meta);
        self.realization_barriers.truncate(barriers);
        match out {
            Ok(Some(recs)) => self.take_records(recs),
            Ok(None) => err(format!("attribute {name} rejects its syntax")),
            Err(msg) => err(msg),
        }
    }

    /// `cbv`'s attribute data in the current module's environment as Lean code sees it (`Leap.cbvData`), as JSON.
    pub(crate) fn lean_meta_cbv_data(&mut self) -> R<String> {
        let Some(mut meta) = Meta::enter(self) else { return err("cbv needs the meta layer") };
        let rt = &mut meta.rt;
        let r = (|| {
            let module = rt.elab().module;
            let env = env::environment(rt, module)?;
            let out = rt.call(rt.host.fns.cbv_data, &[env.argument(rt, rt.host.fns.cbv_data, 0)])? as O;
            let s = unsafe { str_ref(out) }.to_string();
            dec(out);
            Ok::<String, Trap>(s)
        })();
        drop(meta);
        r.or_else(|Trap(t)| err(format!("meta layer: cbvData: {t}")))
    }

    /// Native work whose environment is discarded afterwards (an `example`, which Lean elaborates without modifying the
    /// environment) runs at a constants epoch of its own, after the checkpoint it goes back to: the environments Lean
    /// code makes in it are told apart from those after `restore_environment`, and keep what they saw. The branch's
    /// epoch, for `retire_discarded`.
    pub(super) fn enter_discarded_branch(&mut self) -> Option<usize> {
        let mut meta = Meta::enter(self)?;
        Some(env::enter_branch(&mut meta.rt))
    }

    /// The constants `names` of the discarded branch at constants epoch `epoch` leave with it: the environments Lean
    /// code keeps from it (a message's) keep them. Runs before the branch's constants go.
    pub(super) fn retire_discarded(&mut self, names: &[crate::name::Name], epoch: usize) -> R<()> {
        let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
        let r = env::retire_discarded(&mut meta.rt, names, epoch);
        drop(meta);
        r.map_err(|Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}")))
    }

    /// Run attribute `n`'s handler on `decl` through `LeapMeta.runAttribute`: the records of what it adds, `None` when
    /// it rejects its syntax.
    /// An auxiliary declaration made for Lean code (an auxiliary lemma, a matcher or a sparse `casesOn`, which Lean's
    /// `addDecl` puts in that code's environment), whether the code is a command's, a tactic's or a term's: a constant
    /// of the environment the code runs in, dropped with it, as its records are (`withoutModifyingEnv`).
    pub(crate) fn lean_code_aux(&mut self, n: crate::name::Name) {
        let Some(mut meta) = Meta::enter(self) else { return };
        let rt = &mut meta.rt;
        if !rt.host.realizing.is_empty() {
            return;
        }
        if let Some(state) = rt.host.core_state.get() {
            env::added_constants(rt, &[n], state);
        }
    }

    pub(super) fn lean_meta_local_simp(&mut self, set: crate::name::Name, record: &crate::record::Record) -> R<()> {
        let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
        let result = records::local_simp(&mut meta.rt, set, record);
        drop(meta);
        result.or_else(|Trap(t)| err(format!("local simp entry: {t}")))
    }

    /// A native erasure of declaration `decl` from simp set `set` mirrored in Lean's local extension state.
    pub(super) fn lean_meta_erase_local_simp(&mut self, set: crate::name::Name, decl: crate::name::Name) -> R<()> {
        let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
        let result = records::erase_local_simp(&mut meta.rt, set, decl);
        drop(meta);
        result.or_else(|Trap(t)| err(format!("local simp erasure: {t}")))
    }

    /// A `local` entry (`record`) mirrored in its extension's local scope in the current module's Lean environment by
    /// `add_local` (`Leap.addLocalInstanceEntry`, `Leap.addLocalExtEntry`).
    pub(super) fn lean_meta_local_entry(&mut self, record: &crate::record::Record, add_local: &str) -> R<()> {
        let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
        let result = records::local_entry(&mut meta.rt, record, add_local);
        drop(meta);
        result.or_else(|Trap(t)| err(format!("local entry: {t}")))
    }

    /// A scope change mirrored on the scoped extensions of the current module's Lean environment.
    pub(crate) fn lean_meta_scope(&mut self, op: ScopeOp) {
        if !file_build() {
            return;
        }
        if let Some(mut meta) = Meta::enter(self) {
            env::scope_op(&mut meta.rt, op);
        }
    }

    /// Lean's `addDecl` from a dependency's command elaborator: the constant is the module's from now on, exported
    /// to importers as `addDeclCore` exports it (`exporting` is the environment's `isExporting`, `force` the
    /// call's `forceExpose`). Its terms keep their metadata in the environment, as Lean's do; the module writer
    /// leaves out what exports do not carry.
    /// The kernel's check of a declaration's terms, its type and then its value: the first one with metavariables
    /// (`declHasMVars`, kind 3) or free variables (`declHasFVars`, kind 4).
    pub(super) fn lean_const_term_fault(&mut self, d: &super::decl::AuxDecl) -> Option<(usize, crate::expr::Expr)> {
        for e in [d.ty, d.value] {
            let e = self.m.instantiate_mvars(e);
            let st = self.m.st_ref();
            if st.ex.has_any_mvar(e) {
                return Some((3, e));
            }
            if st.has_fvar(e) {
                return Some((4, e));
            }
        }
        None
    }

    fn prepare_lean_const(&mut self, d: super::decl::AuxDecl, export: LeanExport) -> R<(crate::env::Const, crate::modules::Exported)> {
        let (ty, value) = (self.m.instantiate_mvars(d.ty), self.m.instantiate_mvars(d.value));
        let st = self.m.st_ref();
        if [ty, value].iter().any(|&e| st.has_fvar(e) || st.ex.has_any_mvar(e)) {
            return err(format!("addDecl from Lean code: {} has free variables or metavariables", st.names.display(d.name)));
        }
        let kind = d.const_kind(value);
        let export = self.lean_const_export(&d, export);
        let c = crate::env::Const { name: d.name, lparams: d.lparams, ty, kind, unsafe_: d.unsafe_ };
        Ok((c, export))
    }

    /// How `addDeclCore` exports a constant Lean code adds: a private one as is under `backward.privateInPublic`, else
    /// not at all.
    fn lean_const_export(&self, d: &super::decl::AuxDecl, export: LeanExport) -> crate::modules::Exported {
        let thm = matches!(d.kind, super::decl::AuxKind::Thm);
        let private = self.m.st_ref().names.display(self.m.st_ref().names.root(d.name)) == "_private";
        match () {
            _ if !self.module_file => crate::modules::Exported::AsIs,
            _ if private && export.private_in_public => crate::modules::Exported::AsIs,
            _ if private => crate::modules::Exported::Absent,
            _ if matches!(d.kind, super::decl::AuxKind::Axiom) => crate::modules::Exported::AsIs,
            _ if !export.force && (thm || !export.exporting) => crate::modules::Exported::Axiom,
            _ => crate::modules::Exported::AsIs,
        }
    }

    /// The preliminary constant `addDeclCore` adds for a declaration the kernel will refuse (`lean_const_term_fault`):
    /// an axiom at its type, which the elaborator goes on with, and `addAsAxiom`'s replacement for the kernel (the
    /// same axiom for a definition or a theorem whose type the kernel takes, else `axiom n : sorryAx.{1} Prop true`,
    /// which is also the preliminary constant when the type itself is refused).
    fn provisional_lean_const(&mut self, d: super::decl::AuxDecl, export: LeanExport, mutual: bool)
        -> (crate::env::Const, crate::modules::Exported, crate::kernel::worker::Fallback, Option<crate::env::Const>)
    {
        let export = self.lean_const_export(&d, export);
        let mut decl = d.constant();
        decl.ty = self.m.instantiate_mvars(decl.ty);
        let (c, mut fallback, mut replacement) = self.provisional_malformed_const(&decl);
        if mutual && fallback == crate::kernel::worker::Fallback::AtType {
            fallback = crate::kernel::worker::Fallback::Sorry;
            replacement = Some(self.sorry_axiom(decl.name));
        }
        (c, export, fallback, replacement)
    }

    pub(super) fn provisional_malformed_const(&mut self, d: &crate::env::Const)
        -> (crate::env::Const, crate::kernel::worker::Fallback, Option<crate::env::Const>)
    {
        use crate::env::Kind;
        use crate::kernel::worker::Fallback;
        let ty = d.ty;
        let clean_type = { let st = self.m.st_ref(); !st.ex.has_any_mvar(ty) && !st.has_fvar(ty) };
        if !clean_type {
            let c = self.sorry_axiom(d.name);
            return (c.clone(), Fallback::Sorry, Some(c));
        }
        let c = crate::env::Const { name: d.name, lparams: d.lparams.clone(), ty, kind: crate::env::Kind::Axiom, unsafe_: false };
        if matches!(d.kind, Kind::Def { .. } | Kind::Thm { .. }) {
            (c, Fallback::AtType, None)
        } else {
            let sorry = self.sorry_axiom(d.name);
            (c, Fallback::Sorry, Some(sorry))
        }
    }

    pub(super) fn native_decl_term_refusal(&mut self, c: &crate::env::Const) -> R<Option<(String, env::State)>> {
        let st = self.m.st_ref();
        let Some(term) = std::iter::once(c.ty).chain(c.value_if_ready()).find(|&e| st.ex.has_any_mvar(e)) else { return Ok(None) };
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("kernel refusal without the meta layer"))?;
        let rt = &mut meta.rt;
        let opts = env::State(options::caller(rt).map_err(crate::meta::Ex::trap)?.into_raw());
        let text = kernel_exception::decl_term_text(rt, 3, c.name, term, opts.0).map_err(crate::meta::Ex::trap)?;
        let info = env::preliminary_constant(rt, c).map_err(crate::meta::Ex::trap)?;
        Ok(Some((text, info)))
    }

    pub(super) fn preliminary_decl_info(&mut self, c: &crate::env::Const) -> R<env::State> {
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("kernel refusal without the meta layer"))?;
        env::preliminary_constant(&mut meta.rt, c).map_err(crate::meta::Ex::trap)
    }

    pub(super) fn retain_preliminary_decl(&mut self, n: Name, info: env::State, exported: crate::modules::Exported) -> R<()> {
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("kernel refusal without the meta layer"))?;
        env::retain_preliminary(&mut meta.rt, n, info, exported);
        Ok(())
    }

    /// `axiom name : sorryAx.{1} Prop true`, `addAsAxiom`'s last replacement.
    fn sorry_axiom(&mut self, name: crate::name::Name) -> crate::env::Const {
        let st = self.m.st();
        let sorry = st.names.of("sorryAx");
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let f = st.cnst(sorry, &[one]);
        let prop = st.prop();
        let tt = st.names.of("Bool.true");
        let tt = st.cnst(tt, &[]);
        let ty = st.apps(f, &[prop, tt]);
        crate::env::Const { name, lparams: Vec::new(), ty, kind: crate::env::Kind::Axiom, unsafe_: false }
    }

    /// `supersede_hidden` of the constants the engine's view hides among `names`, which the elaborator adds next.
    pub(in crate::elab) fn supersede_hidden_names(&mut self, names: &[crate::name::Name]) -> R<()> {
        if !names.iter().any(|&n| self.m.branch_hides(n)) {
            return Ok(());
        }
        let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
        supersede_hidden(&mut meta.rt, names).map_err(crate::meta::Ex::error)
    }

    pub(super) fn publish_lean_const(&mut self, c: crate::env::Const, export: crate::modules::Exported) -> R<()> {
        let name = c.name;
        self.note_added(name);
        // The kernel's `alreadyDeclared`: a constant of the name this module sees, as the caller's environment has
        // the module's constants.
        if self.m.sees_name_in_view(name) {
            return err(format!("(kernel) constant has already been declared '{}'", self.m.st_ref().names.display(name)));
        }
        self.install_const(c, export)?;
        self.register_name_prefixes(name)?;
        // The environment's copy, whose terms outlive this command's.
        let added = self.m.env_get(name).cloned().expect("a constant add_const added");
        self.effects.consts.push(added);
        Ok(())
    }

    /// Lean's `recordExtraModUseFromDecl decl isMeta` under the current exporting view: the module declaring `decl`
    /// (none of the current module), as a `meta` dependency when `is_meta` and `decl` is not itself `meta`, and the
    /// modules `indirectModUseExt` gives for `decl`, each recorded when new to the module.
    pub(in crate::elab) fn record_extra_mod_use_from_decl(&mut self, decl: crate::name::Name, is_meta: bool) -> R<()> {
        let entries = self.extra_mod_uses_entries(decl, is_meta)?;
        for &(module, exported, meta) in entries.iter() {
            self.record_extra_mod_use_core(module, exported, meta, Some(decl))?;
        }
        Ok(())
    }

    /// The handler Lean's `expandEval` runs for a tactic of kind `kind` whose declaration it records: the latest
    /// macro of the kind (`true`), else its latest tactic elaborator when that is not builtin (`false`).
    pub(in crate::elab) fn lean_tactic_handler(&mut self, kind: crate::name::Name) -> R<Option<(crate::name::Name, bool)>> {
        let key = (self.module, kind, self.active_namespaces_hash(), true);
        if let Some(&h) = self.lean_handlers.get(&key) { return Ok(h); }
        let h = self.lean_tactic_handler_uncached(kind)?;
        self.lean_handlers.insert(key, h);
        Ok(h)
    }

    fn active_namespaces_hash(&self) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut h = rustc_hash::FxHasher::default();
        for n in self.scope.active.iter() { n.hash(&mut h); }
        h.finish()
    }

    fn lean_tactic_handler_uncached(&mut self, kind: crate::name::Name) -> R<Option<(crate::name::Name, bool)>> {
        let Some(mut meta) = Meta::enter(self) else { return Ok(None) };
        let key = NameKey(syntax::lean_name(&mut meta.rt.host, kind));
        let macros = std::mem::take(&mut meta.rt.host.macros);
        let m = meta.applicable(Table::Macros, &macros, key).into_iter().next();
        meta.rt.host.macros = macros;
        let found = match m {
            Some(f) => Some((f, true)),
            None => {
                let tactics = std::mem::take(&mut meta.rt.host.tactics);
                let t = meta.applicable(Table::Tactics, &tactics, key).into_iter().next()
                    .filter(|&f| !tactics.get(&key).into_iter().flatten().any(|e| e.0 == f && e.2 == usize::MAX));
                meta.rt.host.tactics = tactics;
                t.map(|f| (f, false))
            }
        };
        Ok(found.map(|(f, is_macro)| (meta.decl_name(f), is_macro)))
    }

    /// The entries `recordExtraModUseFromDecl decl isMeta` makes under the current exporting view, memoized.
    fn extra_mod_uses_entries(&mut self, decl: crate::name::Name, is_meta: bool) -> R<std::rc::Rc<[(crate::name::Name, bool, bool)]>> {
        let key = (self.module, decl, is_meta, self.records_exporting());
        if let Some(es) = self.extra_mod_uses_of.get(&key) {
            return Ok(es.clone());
        }
        let es: std::rc::Rc<[_]> = self.extra_mod_uses_of_decl(decl, is_meta, key.3)?.into();
        self.extra_mod_uses_of.insert(key, es.clone());
        Ok(es)
    }

    /// Lean's `env.isExporting`, which records take: only a `module` file's `setExporting` changes it from `false`.
    fn records_exporting(&self) -> bool {
        self.module_file && self.exporting()
    }

    /// Whether `record_extra_mod_use_from_decl decl is_meta` would add an entry the module does not have.
    pub(in crate::elab) fn adds_extra_mod_uses(&mut self, decl: crate::name::Name, is_meta: bool) -> R<bool> {
        let entries = self.extra_mod_uses_entries(decl, is_meta)?;
        for &(module, exported, meta) in entries.iter() {
            if !self.has_extra_mod_use(module, exported, meta)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Lean's `recordExtraModUse module isMeta` under the current exporting view: none for the current module.
    pub(in crate::elab) fn record_extra_mod_use(&mut self, module: crate::name::Name, is_meta: bool) -> R<()> {
        if module != self.module {
            let exported = self.records_exporting();
            self.record_extra_mod_use_core(module, exported, is_meta, None)?;
        }
        Ok(())
    }

    /// `recordExtraModUseCore`: the entry, when new to the module's `extraModUses`, traced (`trace.extraModUses`, with
    /// `hint`, the declaration that needs the module) and added.
    pub(in crate::elab) fn record_extra_mod_use_core(&mut self, module: crate::name::Name, exported: bool, meta: bool, hint: Option<crate::name::Name>) -> R<()> {
        use traces::Part;
        if self.has_extra_mod_use(module, exported, meta)? {
            return Ok(());
        }
        if self.trace_enabled("extraModUses")? {
            let mut parts = vec![Part::Text("recording "), Part::Text(if exported { "public" } else { "private" }), Part::Text(" "),
                Part::Text(if meta { "meta" } else { "regular" }), Part::Text(" extra mod use "), Part::Name(module)];
            if let Some(hint) = hint {
                parts.extend([Part::Text(" of "), Part::Name(hint)]);
            }
            self.capture_trace("extraModUses", &parts)?;
        }
        self.add_extra_mod_use(module, exported, meta);
        Ok(())
    }

    /// `copyExtraModUses`' entry: added when new to the module's `extraModUses`.
    pub(in crate::elab) fn copy_extra_mod_use(&mut self, module: crate::name::Name, exported: bool, meta: bool) -> R<()> {
        if !self.has_extra_mod_use(module, exported, meta)? {
            self.add_extra_mod_use(module, exported, meta);
        }
        Ok(())
    }

    /// The entry added to the module's `extraModUses` (Lean's `modifyEnv`).
    fn add_extra_mod_use(&mut self, module: crate::name::Name, exported: bool, meta: bool) {
        if !self.realizing.is_empty() { return; }
        let rec = crate::record::Record::ExtraModUse { module, exported, meta };
        if file_build() {
            self.m.log_entry(&rec);
            self.m.meta_env_modified();
        } else {
            self.m.add_entry(&rec);
        }
        self.effects.entries.push(rec);
    }

    fn has_extra_mod_use(&mut self, module: crate::name::Name, exported: bool, is_meta: bool) -> R<bool> {
        // Corpus builds keep their native records in Info without journaling them into Lean extension states.
        if !file_build() {
            return Ok(self.m.has_extra_mod_use(module, exported, is_meta));
        }
        let mut meta = Meta::enter(self).expect("a file's extra module uses have a Lean extension state");
        let rt = &mut meta.rt;
        let result = extra_mod_uses_environment(rt).and_then(|env| {
            let f = rt.host.fns.has_extra_mod_use;
            let name = env::State(syntax::lean_name(&mut rt.host, module));
            rt.call_borrowing(f, &[env.0 as u64, name.0 as u64, exported as u64, is_meta as u64])
        });
        result.map(|b| b != 0).map_err(|Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}")))
    }

    pub(crate) fn extra_mod_uses_in_scope(&mut self) -> R<Vec<(crate::name::Name, bool, bool)>> {
        if !file_build() {
            return Ok(self.m.extra_mod_uses());
        }
        let mut meta = Meta::enter(self).expect("a file's extra module uses have a Lean extension state");
        let rt = &mut meta.rt;
        extra_mod_uses_environment(rt).and_then(|env| extra_mod_uses_in(rt, env))
            .map_err(|Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}")))
    }

    /// The module's dependencies from its checked environment, including committed async branches.
    pub(crate) fn extra_mod_uses_for_export(&mut self) -> R<Vec<(crate::name::Name, bool, bool)>> {
        if !file_build() {
            return Ok(self.m.extra_mod_uses());
        }
        let mut meta = Meta::enter(self).expect("a file's extra module uses have a Lean extension state");
        let rt = &mut meta.rt;
        extra_mod_uses_environment(rt).and_then(|env| {
            let f = rt.host.fns.extra_mod_uses_in_sync;
            let out = env::State(rt.call_borrowing(f, &[env.0 as u64])? as O);
            Ok(extra_mod_use_triples(rt, out.0))
        }).map_err(|Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}")))
    }

    /// Lean's `recordIndirectModUse kind decl`: attribute `kind` the module gave `decl` of another module, recorded once.
    pub(in crate::elab) fn record_indirect_mod_use(&mut self, kind: String, decl: crate::name::Name) {
        if !self.realizing.is_empty() || self.m.has_indirect_mod_use(decl, &kind) {
            return;
        }
        let rec = crate::record::Record::IndirectModUse { name: decl, kind };
        self.m.add_entry(&rec);
        self.effects.entries.push(rec);
    }

    fn extra_mod_uses_of_decl(&mut self, decl: crate::name::Name, is_meta: bool, exporting: bool) -> R<Vec<(crate::name::Name, bool, bool)>> {
        let module = self.module;
        let Some(mut meta) = Meta::enter(self) else { return Ok(Vec::new()) };
        let rt = &mut meta.rt;
        let result = env::environment(rt, module).and_then(|env| {
            let f = rt.host.fns.extra_mod_uses_of_decl;
            let name = syntax::lean_name(&mut rt.host, decl);
            let out = env::State(rt.call(f, &[env.argument(rt, f, 0), name as u64, is_meta as u64, exporting as u64])? as O);
            Ok(extra_mod_use_triples(rt, out.0))
        });
        drop(meta);
        result.map_err(|Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}")))
    }

    /// `isMarkedMeta` for the native command's declarations and imported declarations.
    pub(super) fn is_marked_meta(&mut self, n: crate::name::Name) -> R<bool> {
        if self.marked_meta.contains(&n) { return Ok(true); }
        let module = self.module;
        let Some(mut meta) = Meta::enter(self) else { return Ok(false) };
        let rt = &mut meta.rt;
        let result = env::environment(rt, module).and_then(|env| {
            let f = fun(rt, "Lean.isMarkedMeta");
            let name = syntax::lean_name(&mut rt.host, n);
            rt.call(f, &[env.argument(rt, f, 0), name as u64])
        });
        drop(meta);
        result.map(|b| b != 0).map_err(|Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}")))
    }

    /// The enclosing declaration's noncomputable tag, including a Lean caller's environment.
    pub(super) fn term_decl_noncomputable(&mut self) -> R<bool> {
        let name = self.decl_name;
        if name == crate::name::Name::ANON {
            return Ok(false);
        }
        let tag = crate::record::Record::Tag(crate::record::Tag::Noncomputable, name);
        if self.new_entries.contains(&tag) {
            return Ok(true);
        }
        let Some(mut meta) = Meta::enter(self) else { return Ok(self.effects.entries.contains(&tag)) };
        let Some(state) = meta.rt.host.core_state.get() else {
            drop(meta);
            return Ok(self.effects.entries.contains(&tag));
        };
        let rt = &mut meta.rt;
        let env = env::State::retain(unsafe { ctor_get(*cell_val(state), 0) });
        let f = fun(rt, "Leap.isNoncomputableDecl");
        let name = env::State(syntax::lean_name(&mut rt.host, name));
        rt.call_borrowing(f, &[env.0 as u64, name.0 as u64])
            .map(|b| b != 0).map_err(|Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}")))
    }

    /// `eqnOptionsExt`'s entries for `decl` in the current module's Lean environment: the equation-affecting options
    /// it was declared under that differ from their defaults.
    fn saved_equation_options(&mut self, decl: Name) -> R<Vec<(String, String)>> {
        let module = self.module;
        let Some(mut meta) = Meta::enter(self).filter(|_| file_build()) else { return Ok(Vec::new()) };
        let rt = &mut meta.rt;
        let entries = (|| {
            let environment = env::environment(rt, module)?;
            let read = fun(rt, "Leap.equationOptions");
            let name = env::State(syntax::lean_name(&mut rt.host, decl));
            let out = env::State(rt.call_borrowing(read, &[environment.0 as u64, name.0 as u64])? as O);
            Ok(unsafe { (0..array_size(out.0)).map(|i| {
                let pair = array_get(out.0, i);
                (str_ref(ctor_get(pair, 0)).to_owned(), str_ref(ctor_get(pair, 1)).to_owned())
            }).collect::<Vec<_>>() })
        })();
        drop(meta);
        entries.map_err(|Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}")))
    }

    /// Lean's `withEqnOptions decl`: `f` under the current options with `eqnAffectingOptions` reset to their defaults
    /// and then set to the values saved for `decl`. `getEqnsFor?` runs so, and `mkEqns` makes the equations' statements
    /// there, under the caller's other options.
    pub(super) fn with_eqn_options<T>(&mut self, decl: Name, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let entries = self.saved_equation_options(decl)?;
        let opts = *self.m.opts();
        let outer_scope = self.scope.options.clone();
        self.set_eqn_options(entries);
        let result = f(self);
        self.scope.options = outer_scope;
        *self.m.opts_mut() = opts;
        result
    }

    /// Lean's `getInlineAttribute?` of `n` in the current module's Lean environment (`InlineAttributeKind`'s index):
    /// the inline attribute an earlier command set, whose mark this command no longer holds.
    pub(crate) fn lean_inline_attribute(&mut self, n: crate::name::Name) -> R<Option<u8>> {
        let module = self.module;
        let Some(mut meta) = Meta::enter(self) else { return Ok(None) };
        if !file_build() {
            return Ok(None);
        }
        let rt = &mut meta.rt;
        let r = (|| {
            let env = env::environment(rt, module)?;
            let f = rt.find_str("Lean.Compiler.getInlineAttribute?").expect("Lean.Compiler.getInlineAttribute?");
            let name = syntax::lean_name(&mut rt.host, n);
            let out = owned(rt.call(f, &[env.argument(rt, f, 0), name as u64]))?;
            let out = out.borrow();
            if out.is_scalar() { return Ok(None); }
            let kind = u8::try_from(out.field(0).obj_tag()).map_err(|_| Trap("inline attribute kind out of range".into()))?;
            Ok(Some(kind))
        })();
        drop(meta);
        r.map_err(|Trap(t)| crate::meta::Ex::Error(format!("meta layer: {t}").into()))
    }

    /// `f` in the realization context of an equation of `decl` (`realizeConst`'s callback): the options `decl` was
    /// declared under, then `withEqnOptions decl` over them, whatever options the caller has.
    pub(super) fn with_equation_options<T>(&mut self, decl: Name, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let entries = self.saved_equation_options(decl)?;
        let opts = *self.m.opts();
        let outer_scope = self.scope.options.clone();
        if let Some((declared, scope)) = self.declaration_options.get(&decl).cloned() {
            *self.m.opts_mut() = declared;
            self.scope.options = scope;
        }
        self.set_eqn_options(entries);
        let result = f(self);
        self.scope.options = outer_scope;
        *self.m.opts_mut() = opts;
        result
    }

    /// `withEqnOptions`'s change of the options: `eqnAffectingOptions` at their defaults, then `saved` over them.
    fn set_eqn_options(&mut self, saved: Vec<(String, String)>) {
        const DEFAULTS: [(&str, &str); 3] = [
            ("backward.eqns.nonrecursive", "true"),
            ("backward.eqns.deepRecursiveSplit", "true"),
            ("backward.defeqAttrib.useBackward", "false"),
        ];
        let defaults = DEFAULTS.iter().map(|&(k, v)| (k.to_owned(), v.to_owned()));
        for (key, value) in defaults.chain(saved) {
            self.m.opts_mut().set(&key, &value);
            self.scope.options.push((key, value));
        }
    }

    /// Publish a kernel-checked inductive block in the current environment.
    pub(super) fn declare_inductive(&mut self, block: &[crate::env::Const], nested: crate::env::NestedRecursors) -> Result<(), String> {
        use crate::env::Kind;
        if block.iter().any(|c| self.m.branch_hides(c.name)) {
            let mut names: Vec<_> = block.iter().map(|c| c.name).collect();
            let mut types = block.iter().filter(|c| matches!(c.kind, Kind::Induct { .. }));
            if let Some(first) = types.next() {
                for ty in std::iter::once(first).chain(types) {
                    names.push(self.m.st().names.str(ty.name, "rec"));
                }
                let nested = match self.m.env_get(first.name).map(|c| &c.kind) {
                    Some(Kind::Induct { nnested, .. }) => *nnested,
                    _ => 0,
                };
                for i in 1..=nested {
                    names.push(self.m.st().names.str(first.name, &format!("rec_{i}")));
                }
            }
            self.supersede_hidden_names(&names).map_err(|e| format!("{e:?}"))?;
        }
        self.m.declare_inductive(block, nested)
    }

    /// Lean's `addDecl` of an inductive block from a dependency's command elaborator: types `(name, type, ctors)` of
    /// `nparams` parameters, declared by the kernel as the native inductive elaborator declares a block, its names'
    /// namespaces registered. The block's constants, its recursors among them.
    pub(super) fn add_lean_inductive(&mut self, lparams: Vec<crate::name::Name>, nparams: u32, types: Vec<(crate::name::Name, crate::expr::Expr, Vec<(crate::name::Name, crate::expr::Expr)>)>, unsafe_: bool) -> R<Vec<crate::name::Name>> {
        use crate::env::{Const, Kind};
        let binders = |me: &Self, mut t: crate::expr::Expr| {
            let mut k = 0u32;
            while let crate::expr::E::Pi(_, _, _, b) = me.m.st_ref().get(t) {
                k += 1;
                t = b;
            }
            k
        };
        let st = self.m.st_ref();
        if types.iter().any(|(_, t, cs)| std::iter::once(t).chain(cs.iter().map(|(_, c)| c)).any(|&e| st.has_fvar(e) || st.has_mvar(e))) {
            return err("addDecl from Lean code: an inductive type with free variables or metavariables");
        }
        let all: Vec<crate::name::Name> = types.iter().map(|t| t.0).collect();
        let mut block = Vec::new();
        let mut ctor_consts = Vec::new();
        for (name, ty, ctors) in &types {
            let nindices = binders(self, *ty).saturating_sub(nparams);
            for (cidx, &(cn, ct)) in ctors.iter().enumerate() {
                let nfields = binders(self, ct).saturating_sub(nparams);
                ctor_consts.push(Const { name: cn, lparams: lparams.clone(), ty: ct, kind: Kind::Ctor { induct: *name, cidx: cidx as u32, nparams, nfields }, unsafe_ });
            }
            block.push(Const {
                name: *name, lparams: lparams.clone(), ty: *ty,
                kind: Kind::Induct { nparams, nindices, all: all.clone(), ctors: ctors.iter().map(|c| c.0).collect(), is_rec: false, reflexive: false, nnested: 0 },
                unsafe_,
            });
        }
        block.extend(ctor_consts);
        for k in &block {
            self.register_name_prefixes(k.name)?;
            if matches!(k.kind, Kind::Induct { .. }) {
                let rec = self.m.st().names.str(k.name, "rec");
                self.register_name_prefixes(rec)?;
            }
        }
        self.declare_inductive(&block, crate::env::NestedRecursors::Kernel).map_err(crate::meta::Ex::error)?;
        let mut names: Vec<crate::name::Name> = block.iter().map(|c| c.name).collect();
        for &t in &all {
            names.push(self.m.st().names.str(t, "rec"));
        }
        let nested = match self.m.env_get(all[0]).map(|c| &c.kind) {
            Some(Kind::Induct { nnested, .. }) => *nnested,
            _ => 0,
        };
        for i in 1..=nested {
            names.push(self.m.st().names.str(all[0], &format!("rec_{i}")));
        }
        for &n in &names {
            let added = self.m.env_get(n).cloned().expect("a constant declare_inductive added");
            self.effects.consts.push(added);
        }
        Ok(names)
    }

    /// Expand term macros while preserving the original syntax for elaborators that inspect it.
    pub(crate) fn expand_term_macros(&mut self, stx: &Stx) -> crate::meta::R<Stx> {
        let names = &mut self.m.st().names;
        let unexpanded = ["Lean.Parser.Term.byTactic", "Lean.Parser.Term.byTactic'", "Lean.Parser.Term.do",
            "Lean.Parser.Term.precheckedQuot", "Lean.Parser.Tactic.quotSeq"].map(|s| names.of(s));
        expand_go(self, &unexpanded, stx)
    }

    /// Pre-parsed declarations use their imported module's parser environment.
    pub(super) fn imported_parser_category_contains(&mut self, category: Name, kind: Name) -> R<bool> {
        let module = self.module;
        let Some(mut meta) = Meta::enter(self) else { return Ok(false) };
        let rt = &mut meta.rt;
        let result = env::environment(rt, module).and_then(|env| {
            let category = syntax::lean_name(&mut rt.host, category);
            let kind = syntax::lean_name(&mut rt.host, kind);
            let f = fun(rt, "Leap.parserCategoryContains");
            rt.call_borrowing(f, &[env.0 as u64, category as u64, kind as u64])
        });
        drop(meta);
        result.map(|v| v != 0).map_err(|Trap(t)| crate::meta::Ex::error(t))
    }

    /// Lean's `expandMacro?` on `stx`: the expansion by the latest macro of its kind that does not reject it as
    /// unsupported, `None` when no macro applies, the error a macro throws otherwise.
    pub(crate) fn lean_meta_expand_macro(&mut self, stx: &Stx) -> Option<crate::meta::R<Stx>> {
        // The module's own macros are the latest of their kinds.
        if let Some(x) = self.module_macro_expand(stx) {
            return Some(Ok(x));
        }
        self.lean_meta_expand_imported_macro(stx)
    }

    /// Run a term's macro dispatch when the module or a dependency provides a macro. The outer
    /// `None` leaves dispatch to the native elaborator. An interpreted attempt can decline after
    /// consuming scopes for each tried macro.
    pub(crate) fn lean_meta_expand_dependency_macro(&mut self, stx: &Stx) -> Option<crate::meta::R<Option<Stx>>> {
        if let Some(expanded) = self.module_macro_expand(stx) {
            return Some(Ok(Some(expanded)));
        }
        if !self.has_dependency_macro_of(stx) {
            return None;
        }
        Some(self.lean_meta_expand_interpreted_macro(stx).transpose())
    }

    /// Whether a dependency (not Lean itself) declares a macro for `stx`'s kind that applies.
    fn has_dependency_macro_of(&mut self, stx: &Stx) -> bool {
        let native_kind = match &*stx.0 {
            crate::syntax::Node::Node(k, _) => *k,
            _ => return false,
        };
        let Some(mut meta) = Meta::enter(self) else { return false };
        meta.has_dependency_macro(native_kind)
    }

    /// `lean_meta_expand_macro` by the imported macros: Lean's own macros of a kind ported natively expand natively
    /// when no dependency declares one for it, taking the elaborator's scope as Lean's macro try does.
    pub(crate) fn lean_meta_expand_imported_macro(&mut self, stx: &Stx) -> Option<crate::meta::R<Stx>> {
        if let Some(r) = self.lean_meta_expand_core_macro(stx) {
            return r;
        }
        self.lean_meta_expand_interpreted_macro(stx)
    }

    /// The native expansion by Lean's own macro of `stx`'s kind, when it is ported and no dependency declares a
    /// macro for the kind.
    fn lean_meta_expand_core_macro(&mut self, stx: &Stx) -> Option<Option<crate::meta::R<Stx>>> {
        if !matches!(&*stx.0, crate::syntax::Node::Node(..)) || self.has_dependency_macro_of(stx) {
            return None;
        }
        Some(match self.core_macro(stx)? {
            Ok(Some(x)) => match self.record_term_macro(stx) {
                Ok(()) => Some(Ok(x.with_quotation_info(stx.synth_info(), stx))),
                Err(e) => Some(Err(e)),
            },
            Ok(None) => None,
            Err(e @ crate::meta::Ex::Error(_)) => Some(Err(e)),
            Err(_) => Some(crate::meta::err("core macro")),
        })
    }

    /// `liftMacroM`'s record of the macro `elabTermAux` expands the term `stx` with, before any elaborator of its kind,
    /// where the native elaborator takes the term itself: the latest macro of the kind that does not reject it
    /// (`expandMacroImpl?`), none when that one is builtin or one throws. The macros are tried on a copy of the
    /// quotation state, only when one of them would record a dependency new to the module.
    pub(in crate::elab) fn record_term_macro(&mut self, stx: &Stx) -> R<()> {
        if !matches!(&*stx.0, crate::syntax::Node::Node(..)) {
            return Ok(());
        }
        let candidates = self.macro_candidates(stx.kind());
        let mut new = false;
        for &(_, builtin, decl) in candidates.iter() {
            if !builtin && self.adds_extra_mod_uses(decl, true)? {
                new = true;
                break;
            }
        }
        if !new {
            return Ok(());
        }
        let applied = self.without_modifying_quot(|me| me.first_expanding_macro(stx, &candidates));
        match applied {
            Some((false, decl)) => self.record_extra_mod_use_from_decl(decl, true),
            _ => Ok(()),
        }
    }

    /// The macros of `kind` that apply in the current scope, the latest first: their functions, whether builtin, and
    /// their declarations.
    pub(in crate::elab) fn macro_candidates(&mut self, kind: crate::name::Name) -> std::rc::Rc<[(u32, bool, crate::name::Name)]> {
        let key = (self.module, kind, self.active_namespaces_hash());
        if let Some(c) = self.macro_candidates_of.get(&key) {
            return c.clone();
        }
        let found: Vec<(u32, bool, crate::name::Name)> = match Meta::enter(self) {
            None => Vec::new(),
            Some(mut meta) => {
                let k = NameKey(syntax::lean_name(&mut meta.rt.host, kind));
                let table = std::mem::take(&mut meta.rt.host.macros);
                let fs = meta.applicable(Table::Macros, &table, k);
                let found = fs.into_iter().map(|f| {
                    let builtin = table.get(&k).into_iter().flatten().any(|e| e.0 == f && e.2 == usize::MAX);
                    (f, builtin, meta.decl_name(f))
                }).collect();
                meta.rt.host.macros = table;
                found
            }
        };
        let c: std::rc::Rc<[_]> = found.into();
        self.macro_candidates_of.insert(key, c.clone());
        c
    }

    /// `expandEval`'s record of the macro of tactic kind `kind` declared in `module`, for a native evaluation of the
    /// alternative that macro expands to, as it is about to run.
    pub(in crate::elab) fn record_macro_alternative(&mut self, kind: crate::name::Name, module: &str) -> R<()> {
        let module = self.m.n(module);
        let candidates = self.macro_candidates(kind);
        for &(_, _, decl) in candidates.iter() {
            if self.extra_mod_uses_entries(decl, false)?.first().is_some_and(|e| e.0 == module) {
                return self.record_extra_mod_use_from_decl(decl, true);
            }
        }
        Ok(())
    }

    /// The first of `candidates` whose expansion of `stx` succeeds, with whether it is builtin; none when all reject
    /// it or one throws.
    fn first_expanding_macro(&mut self, stx: &Stx, candidates: &[(u32, bool, crate::name::Name)]) -> Option<(bool, crate::name::Name)> {
        let mut meta = Meta::enter(self)?;
        let lstx = syntax::to_lean(&mut meta.rt.host, stx);
        let mut found = None;
        for &(f, builtin, decl) in candidates {
            inc(lstx);
            match meta.expand_one(f, lstx) {
                Ok(Some(e)) => {
                    dec(e);
                    found = Some((builtin, decl));
                    break;
                }
                Ok(None) => {}
                Err(_) => break,
            }
        }
        dec(lstx);
        drop(meta);
        found
    }

    /// The expansion by the imported macros run by the meta layer.
    fn lean_meta_expand_interpreted_macro(&mut self, stx: &Stx) -> Option<crate::meta::R<Stx>> {
        let mut meta = Meta::enter(self)?;
        if let Some(e) = &meta.rt.host.exts.module_error {
            return Some(crate::meta::err(e.clone()));
        }
        // Only a kind some macro is declared for is converted and expanded.
        let key = NameKey(syntax::lean_name(&mut meta.rt.host, stx.kind()));
        if meta.macro_fns(key).is_empty() {
            drop(meta);
            return None;
        }
        let lstx = syntax::to_lean(&mut meta.rt.host, stx);
        let outer = std::mem::take(&mut meta.rt.host.expanded_macro_decls);
        let expanded = meta.expand(lstx);
        let nested = std::mem::replace(&mut meta.rt.host.expanded_macro_decls, outer);
        let (out, decls) = match expanded {
            Ok(Some((e, decl))) => {
                let s = syntax::of_lean(&mut meta.rt.host, unsafe { Ref::from_raw(e) });
                dec(e);
                (Some(s.map_err(|Trap(message)| crate::meta::Ex::error(message))), decl.into_iter().chain(nested).collect())
            }
            Ok(None) => (None, Vec::new()),
            Err(e) => (Some(Err(e.into_ex())), Vec::new()),
        };
        drop(meta);
        // `liftMacroM` records the macros of `expandedMacroDecls`: the one it expanded with and those the macro's code
        // expanded through `expandMacro?`.
        for decl in decls {
            if let Err(e) = self.record_extra_mod_use_from_decl(decl, true) {
                return Some(Err(e));
            }
        }
        out
    }

    /// Query the reserved-name predicates registered in the active environment, including native realizations.
    pub(super) fn declaration_name_reserved(&mut self, name: crate::name::Name) -> R<bool> {
        let module = self.module;
        let Some(mut meta) = Meta::enter(self) else { return Ok(self.reserved_name(name).is_some()) };
        let rt = &mut meta.rt;
        let result = env::environment(rt, module).and_then(|env| {
            let n = syntax::lean_name(&mut rt.host, name);
            let f = fun(rt, "Lean.isReservedName");
            rt.call_borrowing(f, &[env.0 as u64, n as u64])
        });
        drop(meta);
        result.map(|v| v != 0).map_err(|Trap(t)| crate::meta::Ex::error(t))
    }

    /// Lean's `isBuiltinSimproc` of `n`: whether the builtin initializers registered it (`builtinSimprocDeclsRef`).
    pub(in crate::elab) fn lean_builtin_simproc(&mut self, n: crate::name::Name) -> bool {
        let Some(mut meta) = Meta::enter(self) else { return false };
        let rt = &mut meta.rt;
        let ln = syntax::lean_name(&mut rt.host, n);
        let f = fun(rt, "Leap.isBuiltinSimproc");
        let r = env::call_io(rt, f, &[ln as u64, bx(0) as u64], "whether a simproc is builtin");
        drop(meta);
        unbx(r.unwrap_or_else(|Trap(t)| panic!("meta layer: isBuiltinSimproc: {t}"))) != 0
    }

    /// Whether the dependencies' Lean environment registers attribute `n` (Lean's `isAttribute`), and whether it is a
    /// simp set's (`getSimpExtension?`); `None` when it does not, or the meta layer is not loaded.
    pub fn dependency_attribute(&mut self, n: crate::name::Name) -> Option<AttrKind> {
        let mut meta = Meta::enter(self)?;
        let rt = &mut meta.rt;
        let module = rt.elab().module;
        let r = env::environment(rt, module).and_then(|env| {
            let ln = syntax::lean_name(&mut rt.host, n);
            let f = rt.host.fns.attribute_kind;
            env::call_io(rt, f, &[env.argument(rt, f, 0), ln as u64, bx(0) as u64], "an attribute's kind")
        });
        drop(meta);
        let k = unbx(r.unwrap_or_else(|Trap(t)| panic!("meta layer: attributeKind: {t}")));
        match k {
            1 => Some(AttrKind::Simp),
            2 => Some(AttrKind::Other),
            _ => None,
        }
    }

    /// Query the error explanation extension, preserving an explanation with no removal version.
    pub(super) fn error_explanation_version(&mut self, name: crate::name::Name) -> R<Option<Option<String>>> {
        let module = self.module;
        let Some(mut meta) = Meta::enter(self) else { return Ok(None) };
        let rt = &mut meta.rt;
        let result = env::environment(rt, module).and_then(|env| {
            let name = syntax::lean_name(&mut rt.host, name);
            let f = fun(rt, "Leap.errorExplanationVersion");
            let out = env::State(rt.call_borrowing(f, &[env.0 as u64, name as u64])? as O);
            if out.0 == bx(0) {
                return Ok(None);
            }
            let version = unsafe { ctor_get(out.0, 0) };
            Ok(Some(if version == bx(0) { None } else { Some(unsafe { str_ref(ctor_get(version, 0)) }.to_owned()) }))
        });
        drop(meta);
        result.map_err(|Trap(t)| crate::meta::Ex::error(t))
    }

    /// `elabAttr`'s record of the declaration registering attribute `name` with a regular `initialize`.
    pub(super) fn record_attribute_use(&mut self, name: crate::name::Name) -> R<()> {
        let module = self.module;
        let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
        let rt = &mut meta.rt;
        let result = env::environment(rt, module).and_then(|env| {
            let name = syntax::lean_name(&mut rt.host, name);
            let f = fun(rt, "Leap.regularAttributeRef");
            let out = rt.call_borrowing(f, &[env.0 as u64, name as u64])? as O;
            let r = if out == bx(0) { None } else { Some(syntax::native_name(&mut rt.host, unsafe { ctor_get(out, 0) })) };
            dec(out);
            Ok(r)
        });
        drop(meta);
        match result {
            Ok(Some(decl)) => self.record_extra_mod_use_from_decl(decl, true),
            Ok(None) => Ok(()),
            Err(Trap(e)) => err(e),
        }
    }

    pub(super) fn check_attribute_use(&mut self, name: crate::name::Name) -> R<()> {
        let module = self.module;
        let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
        let rt = &mut meta.rt;
        let result = env::environment(rt, module).and_then(|env| {
            let name = syntax::lean_name(&mut rt.host, name);
            let f = fun(rt, "Leap.attributeUseError");
            let out = rt.call_borrowing(f, &[env.0 as u64, name as u64])? as O;
            let error = if out == bx(0) { None } else { Some(unsafe { str_ref(ctor_get(out, 0)) }.to_owned()) };
            dec(out);
            Ok(error)
        });
        drop(meta);
        match result {
            Ok(None) => Ok(()),
            Ok(Some(error)) | Err(Trap(error)) => err(error),
        }
    }

    /// Lean’s registered application time for this attribute.
    pub(super) fn lean_attr_time(&mut self, n: crate::name::Name) -> AttrTime {
        let Some(mut meta) = Meta::enter(self) else { return AttrTime::AfterTypeChecking };
        let rt = &mut meta.rt;
        let module = rt.elab().module;
        let r = env::environment(rt, module).and_then(|env| {
            let ln = syntax::lean_name(&mut rt.host, n);
            rt.call(rt.host.fns.attribute_application_time, &[env.argument(rt, rt.host.fns.attribute_application_time, 0), ln as u64, bx(0) as u64])
                .and_then(|out| env::est_value(rt, out as O, "an attribute's application time"))
        });
        drop(meta);
        match unbx(r.unwrap_or_else(|Trap(t)| panic!("meta layer: attributeApplicationTime: {t}"))) {
            0 => AttrTime::AfterTypeChecking,
            1 => AttrTime::AfterCompilation,
            2 => AttrTime::BeforeElaboration,
            _ => unreachable!("AttributeApplicationTime constructor"),
        }
    }

    pub(super) fn lean_builtin_term(&mut self, name: &str, stx: &Stx, expected: Option<crate::expr::Expr>) -> R<crate::expr::Expr> {
        let Some(mut meta) = Meta::enter(self) else { return Err(crate::meta::Ex::UnsupportedSyntax) };
        let f = meta.rt.find_str(name).ok_or_else(|| crate::meta::Ex::error(format!("missing term elaborator {name}")))?;
        meta.lean_meta_term_go(name, stx, expected, &[f])
    }

    /// The term elaborator's fallback for a syntax kind it does not support: the kind's term elaborators that
    /// dependencies declare (`@[term_elab]`), the latest first, as Lean's `elabUsingElabFns` runs them; `None` when
    /// there are none.
    pub(super) fn lean_meta_term(&mut self, stx: &Stx, expected: Option<crate::expr::Expr>) -> Option<R<crate::expr::Expr>> {
        let kind = self.m.st_ref().names.display(stx.kind());
        let mut meta = Meta::enter(self)?;
        let key = NameKey(syntax::lean_name(&mut meta.rt.host, stx.kind()));
        let fs = meta.imported(Table::Terms, key);
        let fs = if fs.is_empty() {
            let builtin = match kind.as_str() {
                // Evaluate the path as Lean code before reading it relative to the source.
                "Lean.includeStr" => Some("Lean.Elab.Term.elabIncludeStr"),
                "Lean.Parser.Term.elabToSyntax" => Some("Lean.Elab.Term.elabFixedTermElab"),
                "Lean.Parser.Term.precheckedQuot" => Some("Lean.Elab.Term.Quotation.elabPrecheckedQuot"),
                "Lean.Parser.Term.leading_parser" => Some("Lean.Elab.Term.elabLeadingParserMacro"),
                "Lean.Parser.Term.trailing_parser" => Some("Lean.Elab.Term.elabTrailingParserMacro"),
                _ => None,
            };
            builtin.and_then(|name| meta.rt.find_str(name)).into_iter().collect()
        } else {
            fs
        };
        let out = if fs.is_empty() {
            None
        } else if let Some(e) = &meta.rt.host.exts.module_error {
            Some(err(e.clone()))
        } else {
            Some(meta.lean_meta_term_go(&kind, stx, expected, &fs))
        };
        drop(meta);
        out
    }

    /// Lean's `elabUsingElabFns` before the builtin elaborator (the native one standing in for it): the term
    /// elaborators of `stx`'s kind that a dependency outside Lean's core or a module of the build declares, the latest
    /// first; `None` when there are none or they all reject the syntax.
    pub(super) fn lean_meta_term_first(&mut self, stx: &Stx, expected: Option<crate::expr::Expr>) -> Option<R<crate::expr::Expr>> {
        let k = stx.kind();
        let known = TERM_ELAB_KIND_CACHE.with(|c| c.borrow().get(&k).copied());
        let has = match known {
            Some(b) => b,
            None => {
                let kind = self.m.st_ref().names.display(k);
                let b = TERM_ELAB_KINDS.with(|t| t.borrow().contains(&kind));
                TERM_ELAB_KIND_CACHE.with(|c| c.borrow_mut().insert(k, b));
                b
            }
        };
        if !has {
            return None;
        }
        let kind = self.m.st_ref().names.display(k);
        let mut meta = Meta::enter(self)?;
        let key = NameKey(syntax::lean_name(&mut meta.rt.host, stx.kind()));
        let fs = meta.imported(Table::Terms, key);
        let out = if fs.is_empty() {
            None
        } else if let Some(e) = &meta.rt.host.exts.module_error {
            Some(err(e.clone()))
        } else {
            meta.lean_meta_term_run(&kind, stx, expected, &fs)
        };
        drop(meta);
        out
    }

    pub(super) fn lean_meta_tactic(&mut self, stx: &Stx, goals: &mut Goals) -> Option<R<()>> {
        let meta = Meta::enter(self)?;
        if let Some(e) = &meta.rt.host.exts.module_error {
            return Some(err(e.clone()));
        }
        drop(meta);
        let kind = self.m.st_ref().names.display(stx.kind());
        if kind == "choice" {
            // Lean's `evalChoice`: the first alternative that does not reject its syntax as unsupported.
            for alt in stx.args().to_vec() {
                let r = self.backtracking(goals, |e, g| e.eval_tactic(&alt, g));
                match &r {
                    Err(crate::meta::Ex::Error(m)) if m.formatted().is_some_and(|m| m.starts_with("unsupported syntax")) => continue,
                    _ => return Some(r),
                }
            }
            return Some(err("unsupported syntax choice"));
        }
        let mut meta = Meta::enter(self).expect("the loaded meta layer");
        meta.lean_meta_tactic_go(&kind, stx, goals)
    }
}

/// The scope's `open`s as Lean's `List OpenDecl` (`simple ns except`, `explicit id declName`), the latest first.
fn open_decls<C: Core>(h: &mut MetaHost<C>) -> O {
    let opens = h.elab_held().scope.opens.clone();
    scopes::open_decls(h, &opens).into_raw()
}

// `Macro.Methods`, as closures over the elaborator. Each takes its arguments owned, then the macro
// context and state, and returns an `EStateM.Result`.

fn est_ok(v: O, s: O) -> u64 {
    unsafe {
        let r = alloc_ctor(0, 2, 0);
        ctor_set(r, 0, v);
        ctor_set(r, 1, s);
        r as u64
    }
}

/// A macro's failure: a trap of the meta layer, or the `Macro.Exception.error ref msg` it throws.
pub(crate) struct MacroError {
    message: String,
    at: Option<Stx>,
}

impl MacroError {
    /// A trap of the meta layer, not the macro's exception.
    pub(crate) fn is_trap(&self) -> bool {
        self.at.is_none()
    }

    /// The error thrown at the exception's reference.
    pub(crate) fn into_ex(self) -> crate::meta::Ex {
        let mut msg: crate::meta::ErrMsg = self.message.into();
        if let Some(at) = &self.at {
            msg.set_ref(at);
        }
        crate::meta::Ex::Error(msg)
    }
}

fn m_expand_macro<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64]) -> lean_rt::interp::R<u64> {
    let meta = Meta::of(rt);
    dec(a[1] as O);
    let r = meta.expand(a[0] as O).map_err(|e| Trap(e.message))?;
    let opt = match r {
        Some((e, decl)) => unsafe {
            // `expandMacroImpl?` adds the macro to the running expansion's `expandedMacroDecls`.
            meta.rt.host.expanded_macro_decls.extend(decl);
            let o = alloc_ctor(1, 1, 0);
            ctor_set(o, 0, e);
            o
        },
        None => bx(0),
    };
    Ok(est_ok(opt, a[2] as O))
}
fn m_curr_namespace<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64]) -> lean_rt::interp::R<u64> {
    dec(a[0] as O);
    let ns = rt.elab().scope.ns;
    let n = syntax::lean_name(&mut rt.host, ns);
    Ok(est_ok(n, a[1] as O))
}
fn m_has_decl<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64]) -> lean_rt::interp::R<u64> {
    let n = syntax::native_name(&mut rt.host, a[0] as O);
    dec(a[0] as O);
    dec(a[1] as O);
    let has = rt.elab().m.find(n).is_some();
    Ok(est_ok(bx(has as usize), a[2] as O))
}
fn macro_list_cons(head: O, tail: O) -> O {
    unsafe {
        let cell = alloc_ctor(1, 2, 0);
        ctor_set(cell, 0, head);
        ctor_set(cell, 1, tail);
        cell
    }
}

fn m_resolve_namespace<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64]) -> lean_rt::interp::R<u64> {
    let n = syntax::native_name(&mut rt.host, a[0] as O);
    dec(a[0] as O);
    dec(a[1] as O);
    // Macro.Methods returns an empty overload list for an unknown namespace.
    let candidates = rt.elab().resolve_namespace(n).unwrap_or_default();
    let mut result = bx(0);
    for candidate in candidates.into_iter().rev() {
        let name = syntax::lean_name(&mut rt.host, candidate);
        result = macro_list_cons(name, result);
    }
    Ok(est_ok(result, a[2] as O))
}
fn m_resolve_global_name<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64]) -> lean_rt::interp::R<u64> {
    let n = syntax::native_name(&mut rt.host, a[0] as O);
    dec(a[0] as O);
    dec(a[1] as O);
    let candidates = rt.elab().resolve_global(n);
    let mut result = bx(0);
    for (candidate, fields) in candidates.into_iter().rev() {
        let mut projections = bx(0);
        for field in fields.into_iter().rev() {
            let text = rt.elab().m.st_ref().names.display(field);
            projections = macro_list_cons(mk_string(&text), projections);
        }
        let name = syntax::lean_name(&mut rt.host, candidate);
        let pair = unsafe {
            let pair = alloc_ctor(0, 2, 0);
            ctor_set(pair, 0, name);
            ctor_set(pair, 1, projections);
            pair
        };
        result = macro_list_cons(pair, result);
    }
    Ok(est_ok(result, a[2] as O))
}

fn expand_go<C: Core>(e: &mut Elab<C>, unexpanded: &[crate::name::Name], s: &Stx) -> crate::meta::R<Stx> {
    use crate::syntax::{Node, Syntax};
    let Node::Node(k, args) = &*s.0 else { return Ok(s.clone()) };
    // A quotation elaborates its own antiquotations. Its quoted syntax retains command and term macros as data.
    if unexpanded.contains(k) || super::syntax_cmds::quot::is_quotation_kind(&e.m.st_ref().names, *k) {
        return Ok(s.clone());
    }
    if let Some(expanded) = e.with_ref(s, |me| me.lean_meta_expand_macro(s).transpose())? {
        return expand_go(e, unexpanded, &expanded);
    }
    let args = args.iter().map(|a| expand_go(e, unexpanded, a)).collect::<Result<Vec<_>, _>>()?;
    Ok(Syntax::with_info(Node::Node(*k, args), s.1))
}

/// A native simp origin as Lean's `Simp.Origin` (owned).
fn native_origin<C: Core>(rt: &mut Rt<MetaHost<C>>, o: &super::simp_stats::Origin) -> O {
    use super::simp_stats::Origin;
    let name = |rt: &mut Rt<MetaHost<C>>, n: Name| {
        let o = syntax::lean_name(&mut rt.host, n);
        inc(o);
        o
    };
    unsafe {
        match o {
            Origin::Decl { name: n, post, inv } => {
                let c = alloc_ctor(0, 1, 2);
                ctor_set(c, 0, name(rt, *n));
                *ctor_scalar(c, 1, 0) = *post as u8;
                *ctor_scalar(c, 1, 1) = *inv as u8;
                c
            }
            Origin::Fvar(x) => {
                let n = handles::fvar_name(&mut rt.host, *x).into_raw();
                let c = alloc_ctor(1, 1, 0);
                ctor_set(c, 0, n);
                c
            }
            Origin::Stx { id, stx } => {
                let c = alloc_ctor(2, 2, 0);
                ctor_set(c, 0, name(rt, *id));
                ctor_set(c, 1, syntax::to_lean(&mut rt.host, stx));
                c
            }
            Origin::Other(n) => {
                let c = alloc_ctor(3, 1, 0);
                ctor_set(c, 0, name(rt, *n));
                c
            }
        }
    }
}

/// What decides how `addDeclCore` exports the constants Lean code adds: the environment's `isExporting`, the call's
/// `forceExpose`, and the Core context's `backward.privateInPublic`.
#[derive(Clone, Copy)]
pub(super) struct LeanExport {
    pub exporting: bool,
    pub force: bool,
    pub private_in_public: bool,
}

#[cfg(test)]
mod region_header_cache_tests {
    use super::*;

    #[test]
    fn region_header_cache_roundtrip_and_integrity() {
        let mut map = FxHashMap::default();
        let h1 = *blake3::hash(b"entries-section").as_bytes();
        let h2 = *blake3::hash(b"ir-section").as_bytes();
        let m1 = CachedSectionMeta { base: 0x1_0001_0000, root_rel: 0x2000, parts_rel: [0x100, 0x200, 0x300, 0] };
        let m2 = CachedSectionMeta { base: 0x1_0002_0000, root_rel: 0x4000, parts_rel: [0; 4] };
        map.insert(h1, m1);
        map.insert(h2, m2);
        let raw = RegionHeaderCache::encode(&map);
        let mut back = FxHashMap::default();
        RegionHeaderCache::decode_into(&raw, &mut back);
        assert_eq!(back, map);

        // Corrupted payload must be rejected cleanly.
        let mut bad = raw.clone();
        *bad.last_mut().unwrap() ^= 1;
        let mut rejected = FxHashMap::default();
        RegionHeaderCache::decode_into(&bad, &mut rejected);
        assert!(rejected.is_empty());

        // Different Lean version hash must be rejected cleanly.
        let mut wrong_ver = raw;
        wrong_ver[8] ^= 1;
        let mut rejected_ver = FxHashMap::default();
        RegionHeaderCache::decode_into(&wrong_ver, &mut rejected_ver);
        assert!(rejected_ver.is_empty());
    }
}
