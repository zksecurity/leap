//! The meta layer ([META.md](../../META.md)): macros and tactics written in Lean, run from stock Lean's IR
//! by `lean-rt`, for the syntax kinds the elaborator does not handle natively.
//!
//! The IR comes from the `.ir` files of the project's import closure and of `leap/lean-meta` (the entry
//! points, `LeapMeta`), found on `LEAP_LEAN_PATH` (Lean's `LEAN_PATH` layout); `LEAP_LEAN_IMPORTS` names a
//! file listing the project's modules (`imports.txt` of a verification corpus). Without them the layer is off
//! and every kind stays unsupported.
mod boundary;
mod cbv;
mod diagnostics;
mod do_handlers;
pub(in crate::elab) use diagnostics::DeprecationHint;
pub(in crate::elab) use do_handlers::DoOp;
mod env;
pub(crate) mod emit_c;
pub(crate) mod emit_ilean;
pub(crate) use env::{EXTRA_CONST_NAMES_EXT, code_name_text, SPEC_CACHE_EXT, ignores_imported_entries};
#[cfg(test)]
pub(crate) use env::split_entries;
pub(crate) mod stock;
pub(super) use env::State as PreliminaryConstant;
mod frame;
mod image_index;
mod externs;
mod fun_ind;
pub(super) mod reserved;
mod lcnf;
mod lcnf_const_fold;
mod lcnf_impure;
mod lcnf_mono;
mod lcnf_simp;
mod lcnf_specialize;
mod lcnf_to_lcnf;
mod lcnf_types;
mod lcnf_worklists;
mod config;
mod grind;
mod guard_msgs;
mod lrat;
#[cfg(test)]
pub(crate) use guard_msgs::guard_char_case;
mod discr_tree;
mod handles;
pub(crate) use handles::{expr_handle_with_tag, tags as expr_tags};
mod info;
mod ir_compare;
pub use ir_compare::executable::compare as compare_executable_abi;
mod instances;
mod kernel_exception;
mod layers;
mod lazy_value;
mod library_search;
mod lend;
use lend::Lend;
use std::sync::Arc;
mod lsp_server;
mod semantic_tokens;
pub(crate) use semantic_tokens::{
    RawSemanticToken, compute_delta_tokens, encode_semantic_tokens_envelope,
};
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
pub(super) use messages::{InfoReport, LeanMessage, LeanMessageLog, LeanSnapshotTasks, MatchedMarkersRef, SnapshotTaskObj, has_errors};
pub(in crate::elab) mod options;
mod term_reader;
pub(super) use term_reader::TermReader;
pub use options::ScopeOptions;
mod overlay;
pub mod parser;
mod phm;
mod command_runtime;
pub(crate) mod compilation;
mod proof_graph;
pub(crate) mod lint_worker;
pub(crate) mod proof_worker;
pub(super) use command_runtime::CommandRuntime;
pub(crate) use command_runtime::Lane;
mod postponed;
pub mod precompiled;
mod records;
mod scopes;
mod simp;
pub use simp::{LeanDisch, LeanEnv, LeanFn, LeanFrame, LeanMethod, LeanSimpOptions, LeanSimproc, LeanThms};
pub(crate) use simp::CongrView;
pub(in crate::elab) use simp::{SymmLookup, SymmTrie};
pub use env::ScopeOp;

#[cfg(test)]
thread_local! {
    pub(super) static FAIL_SCOPE_OP: std::cell::Cell<Option<fn(ScopeOp) -> bool>> = const { std::cell::Cell::new(None) };
}
mod state;
mod tactic_dispatch;
mod syntax;
#[cfg(test)]
pub(crate) use syntax::syntax_visit_case;
mod terms;
mod keyed_decls;
mod parser_ext;
mod trie;
#[cfg(test)]
mod test_util;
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
use lean_rt::images::Images;
use lean_rt::interp::{Host, Own, Rt, Trap};
use lean_rt::name::{NameKey, NameMap, NameRef, to_string as name_string};
use lean_rt::obj::*;
use rustc_hash::FxHashMap;

/// Cached handler info for a tactic syntax kind (`lean_tactic_handler`).
#[derive(Clone, Copy, Debug)]
pub(in crate::elab) struct TacticHandler {
    /// The declaration Lean's `expandEval` records when the native elaborator takes the kind:
    /// the latest applicable macro (`true`), else its latest non-builtin tactic elaborator (`false`).
    pub record: Option<(Name, bool)>,
    /// Whether any applicable macro or tactic elaborator for the kind comes from outside Lean's core
    /// (`Init`, `Std`, `Lean`, `Lake`), so native fast paths yield to `lean_meta_tactic`.
    pub has_non_core: bool,
}

/// IR functions the host calls.
/// Lean core's command elaborators the native elaborator leaves to Lean's code.
#[derive(Default, Clone, Copy)]
pub struct HostFns {
    deriving_command: u32,
    def_deriving_command: u32,
    compile_command: u32,
    aux_lemma_cache: [u32; 2],
    pending_theorem_info: u32,
    realization_helpers: [u32; 6],
    find_ir_decl: u32,
    ir_uses: u32,
    export_ir_entries: u32,
    decoded_extensions: u32,
    options_empty: u32,
    changed_native_options: u32,
    core_options: u32,
    phm_empty: u32,
    pexts_ref: u32,
    run_module_inits: u32,
    scope_ops: u32,
    scoped_exts_ref: u32,
    parser_entries_command: u32,
    original_kind: u32,
    io_error_to_string: u32,
    /// `ConfigWithKey.setTransparency`.
    /// `Leap.compileDeclsInPlace`, which `Lean.compileDecls` runs.
    compile_decls_in_place: u32,
    /// `Leap.realizationState` and `Leap.endRealizationState`, around a realization Lean code runs.
    realization_state: [u32; 4],
    never_extract_attr: u32,
    has_tag: u32,
    /// `Simp.preDefault`, whose closures carry the simprocs `Simp.mkMethods` runs.
    simp_pre_default: Option<lean_rt::typed::IrFn<lean_rt::overrides::SimpPreDefaultBoxed>>,
}

/// Extensions a command's environment keeps (carried, the module exports their entries) whose new entries are
/// also recorded, as stock's records hold them: the `[term_elab]` and `[macro]` tables.
const KEPT_RECORDED_EXTENSIONS: &[&str] = &["Lean.Elab.Term.termElabAttribute", "Lean.Elab.macroAttribute"];

/// The interpreter's host: the elaborator it runs on behalf of.
pub struct MetaHost<C: Core> {
    elab: lend::ElabSlot<C>,
    /// Whether the running task works for no elaborator ([`FiberContext::free`]).
    free_task: Option<u64>,
    /// Frontend output written directly to the process, such as the profiler's listening address.
    console_to_process: bool,
    /// Native names as Lean objects (persistent), and the native names of persistent Lean names by address.
    names: crate::shared::LaneMap<u32, Ref<'static, lean_rt::views::Name>>,
    native_names: crate::shared::LaneMap<usize, crate::name::Name>,
    /// The native names of the latest Lean names converted (`syntax::native_name`): persistent ones by address, others
    /// by Lean's cached hash.
    persistent_name_memo: Box<[(usize, crate::name::Name)]>,
    name_memo: Box<[(u64, crate::name::Name)]>,
    /// The `rawVal`s of identifiers without source made latest (`syntax::ident_raw`), by native name (one reference
    /// held each).
    ident_raws: Box<[(u32, Option<Obj<lean_rt::views::SubstringRaw>>)]>,
    /// The current module's text (a persistent Lean string), which source information spans.
    source: Obj<lean_rt::view::Str>,
    /// A native text found equal to `source` (the parser view's), with the `source` it was compared with: syntax in
    /// expression metadata over the module's text shares these instead of copying the text at each conversion.
    source_text: Option<(Arc<str>, Obj<lean_rt::view::Str>)>,
    /// Extra reference keeping the current module's `fileName` string object alive and unshared while tracked.
    file_name_obj: Option<Obj<lean_rt::view::Str>>,
    /// Whether this module's elaboration called `Lean.importModules` on a non-empty import list:
    /// dynamic imports can read private/server/IR or privately-imported data outside `import_trace`,
    /// so the module cannot be reused through an interface cache key.
    dynamic_imports: Option<DynamicImports>,
    /// The module, if it waits for the kernel ([`set_waiting_root`]), and the digest of its source.
    waiting_root: Option<(String, crate::artifact::Hash)>,
    proofs: proof_worker::Owners,
    diagnostic_file: Option<Obj<messages::DiagnosticFile>>,
    /// The LeapMeta functions building Lean's info trees, and the number of info tree conversions so far.
    /// The term primitives' Lean functions, resolved at load.
    term_fns: Option<terms::Fns>,
    info_epoch: usize,
    /// Cached persistent empty `MetavarContext` for info tree conversion.
    info_empty_mctx: Option<Obj<lean_rt::views::MetavarContext>>,
    info_body_name: Option<Obj<lean_rt::views::Name>>,
    info_elab_ext_indices: Option<[usize; 4]>,
    info_elaborators_key: Option<(Name, [Option<env::State>; 4])>,
    info_elaborators: FxHashMap<(u8, u32), Obj<lean_rt::views::Name>>,
    boxed_fn_cache: FxHashMap<u32, u32>,
    /// The info tree conversion running, if any.
    info_conv: Option<Box<info::Conv>>,
    /// Reusable scratch elaborators for `custom_can_unfold` callbacks (one per nesting depth).
    can_unfold_elabs: std::rc::Rc<std::cell::RefCell<Vec<Box<Elab<C>>>>>,
    /// Metavariable contexts made by info tree conversion, while Lean code can still read them.
    frozen_mctxs: info::FrozenContexts,
    /// Cross-call instantiation cache for the active non-frozen `MetavarContext`.
    live_inst_cache: Option<terms::LiveInstCache>,
    /// Small LRU instantiation cache for unsynced `MetavarContext` queries (`instantiateExprMVarsImp`).
    direct_inst_cache: terms::DirectInstCache,
    /// Per-declaration negative-result bitmask cache for pure `Expr.findImpl?` predicates on shared `Expr`s.
    find_neg_cache: FxHashMap<usize, (Obj<lean_rt::views::Expr>, u16)>,
    /// The declaration's last tactic context handed to Lean code's info trees and its projection history, which the
    /// next live conversion continues.
    info_projection: Option<info::Projection>,
    info_history: crate::meta::projection::History,
    /// Lazy imported-declaration index and pending batch state for fast LSP `textDocument/completion`.
    completion: lsp_server::CompletionState,
    /// The `[deprecated_arg]` entries of the declarations whose applications named arguments so far in the module.
    pub(in crate::elab) deprecated_args: FxHashMap<crate::name::Name, Vec<(crate::name::Name, Option<crate::name::Name>)>>,
    /// The module's linter step so far (`lean_meta_frontend_linters`): instructions converting its info trees, and
    /// running Lean's linters on them.
    pub(in crate::elab) linter_instructions: [u64; 2],
    /// The same steps' wall time.
    pub(in crate::elab) linter_time: [std::time::Duration; 2],
    /// Macros and tactic elaborators by syntax kind, in import order, with the namespace scoped ones need (loaded lazily on first access).
    macros: KeyedTable,
    /// The macro, tactic and term elaborator attributes' environment extensions, the states used for cached lookups,
    /// and a monotonic version bumped whenever one of the first two states changes.
    macro_extension: Option<env::State>,
    macro_state: Option<env::State>,
    tactic_extension: Option<env::State>,
    tactic_state: Option<env::State>,
    term_extension: Option<env::State>,
    /// The innermost scope's state of the term elaborators' extension, as last read: only a new entry replaces it, or the end of
    /// a scope that had one. A new scope shares it.
    term_entries: Option<Obj>,
    /// Whether the environment now has no built state of the term elaborators' extension, and with it no `local` entry.
    lacks_term_state: bool,
    /// What [`env::live_state_mark`] gave when `term_entries` was read.
    term_mark: Option<env::LiveStateMark>,
    handler_state_version: u64,
    do_builtins: Option<Obj<DoBuiltins>>,
    /// Syntax kinds without a build entry in this state or a non-core entry in the images.
    core_macro_kinds: rustc_hash::FxHashSet<crate::name::Name>,
    core_tactic_kinds: rustc_hash::FxHashSet<crate::name::Name>,
    tactics: KeyedTable,
    commands: KeyedTable,
    terms: KeyedTable,
    /// Builtin `KeyedDeclsAttribute` handles captured at startup (indexed by `Table as usize`) so lazy table population runs without calling Lean IR.
    keyed_attrs: [Option<Obj<lean_rt::views::KeyedDeclsAttribute<Any>>>; 4],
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
    reducible_target_cache: Option<terms::queries::ReducibleTargetCache>,
    unfold_reducible_caches: smallvec::SmallVec<[(usize, terms::transform::UnfoldCache); 2]>,
    ematch_unassigned: Option<Obj<lean_rt::views::Expr>>,
    alpha_share_dummy: Option<Obj<lean_rt::views::Expr>>,
    alpha_share_scratch: Option<terms::sharing::ShareScratch>,
    smart_unfolding_cache: Option<(Obj<lean_rt::views::Options>, bool)>,
    option_diff_cache: Option<(Obj<lean_rt::views::Options>, Obj<lean_rt::views::Options>, std::rc::Rc<[(String, String)]>)>,
    simp_reducible_cfg_cache: Option<(Obj<lean_rt::views::MetaConfigWithKey>, u8, Obj<lean_rt::views::MetaConfigWithKey>)>,
    simp_method_const_cache: FxHashMap<u32, lean_rt::interp::SimpMethodConst>,
    simp_bases_cache: Option<(Obj, Obj, env::BuiltStateStamp, Vec<(usize, Option<usize>)>, std::rc::Rc<Vec<(Obj<lean_rt::views::Name>, Obj<lean_rt::views::MetaSimpTheorems>)>>)>,
    /// Cached `simp::closest(&simp_bases, t)` answers for the current `simp_bases_cache`, keyed by `t.addr()`.
    simp_closest_cache: FxHashMap<usize, (Obj<lean_rt::views::MetaSimpTheorems>, Option<usize>)>,
    simproc_bases_cache: Option<(Obj, Obj, env::BuiltStateStamp, Vec<(usize, Option<usize>)>, std::rc::Rc<Vec<(Obj<lean_rt::views::Name>, Obj<lean_rt::views::MetaSimpSimprocs>)>>)>,
    /// Lean tactics run, numbering the prefixes of their fresh names.
    runs: usize,
    /// Disjoint run counter for read-only diagnostic/linter frames so sync vs deferred timing cannot shift `runs`.
    diagnostic_runs: usize,
    /// Nesting depth of read-only diagnostic/linter frames (inherited by tasks they spawn).
    in_diagnostic_run: usize,
    /// Active isolated realization scope (`realize::isolated_scope`), shared with tasks forked inside it so each
    /// scope starts from a fixed depth-sliced base without repeating run IDs across tasks or nested scopes.
    realize_scope: Option<std::rc::Rc<std::cell::RefCell<RealizeRunScope>>>,
    /// Overflow counter when an isolated scope exceeds `REALIZE_MAX_DEPTH` or `REALIZE_DEPTH_STRIDE` runs.
    realize_overflow_runs: usize,
    /// Active top-level asynchronous theorem proof epoch, isolating proof-body Lean runs from `runs`.
    proof_run_epoch: Option<u32>,
    /// Per-epoch counter of Lean runs executed inside each top-level theorem proof body.
    proof_run_counts: FxHashMap<u32, usize>,
    /// Overflow counter when a module exceeds `PROOF_RUN_MAX_EPOCHS` or a proof exceeds `PROOF_RUN_STRIDE` runs.
    proof_overflow_runs: usize,
    /// The engine's universe metavariable count when each Lean run started, for the order of the metavariables the
    /// run names (`LMVarOrder`).
    run_lmvar_counts: Vec<u32>,
    /// The engine's universe metavariable count when each diagnostic/linter Lean run started (`LMVarOrder`).
    diagnostic_run_lmvar_counts: Vec<u32>,
    /// The engine's universe metavariable count when each proof-body or overflow Lean run started (`LMVarOrder`),
    /// keyed by run ID.
    proof_run_lmvar_counts: FxHashMap<usize, u32>,
    /// The images the interpreter's objects live in.
    im: Images,
    /// `Simp.mainCore` calls on the native simp, and those that ran from IR by reason.
    simp_counts: simp::Counts,
    /// The native simp runs whose Lean callbacks are running, innermost last.
    simp_runs: Vec<simp::ActiveRun>,
    /// Native simproc tables by their immutable roots and their default-set interpretation. Source states are held.
    simprocs_cache: rustc_hash::FxHashMap<([usize; 4], bool), (Obj<lean_rt::views::MetaSimpSimprocs>, std::rc::Rc<simp::SimprocsOf>)>,
    /// Default-simproc classification cache keyed by `(simproc_bases Rc ptr, MetaSimpSimprocs address)` while retaining key objects.
    simproc_defaults: simp::SimprocDefaults,
    /// Cached `Sum Simproc DSimproc` callbacks from `builtinSimprocDeclsRef.procs` for the natively-ported
    /// `Lean.Meta.Grind` builtin simprocs, keyed by the immutable `BuiltinSimprocs` object pointer.
    builtin_grind_simprocs: Option<(Obj, FxHashMap<crate::elab::simp_grind::GrindSimproc, Obj>)>,
    /// The last immutable `SimpCongrTheorems` state seen across the Lean boundary.
    simp_congr_cache: Option<(Obj<simp::CongrTheorems>, simp::CongrView)>,
    /// The native caches of the `Simp.State` the last native `mainCore` returned, for the call that is handed that
    /// state back (grind's simp calls): the engine terms they hold live until the declaration ends.
    simp_state_caches: Option<(Obj<lean_rt::views::MetaSimpState>, crate::elab::simp::SimpCaches)>,
    grind_simprocs: grind::Simprocs,
    grind_symbol_prios: Option<grind::SymbolPrioCache>,
    grind_attr_simprocs: Option<grind::GrindAttrSimprocsCache>,
    grind_ext_names: FxHashMap<crate::name::Name, Obj<lean_rt::views::Name>>,
    grind_parents: FxHashMap<usize, grind::ParentIndex>,
    /// Instructions synchronizing the engine and Lean's metavariable contexts in the declaration.
    sync_instr: u64,
    /// The parsing calls in progress and `LeapMeta`'s parser helpers.
    parsing: parser::Parsing<C>,
    /// The parsers written in Lean the native parser runs, by handle (persistent or lazy imported).
    lean_parsers: Vec<parser::LeanParserSlot>,
    /// The `Core.State` reference of the Lean code running the native elaborator, whose macro scopes a Lean
    /// tactic the native elaborator runs in turn continues. A shared cell: the native elaborator reads it through the
    /// meta layer's own handle (`Meta::get`) while a primitive's `&mut Rt` is live, which a store through that
    /// reference does not reach.
    core_state: std::rc::Rc<std::cell::RefCell<Option<Obj<lean_rt::view::StRef<lean_rt::views::CoreState>>>>>,
    /// What the latest environments of Lean code have beyond the module's (`overlay`).
    overlays: overlay::Cache,
    /// Realizations in progress (`realizeConst`): the older declaration being realized for, or None for
    /// a declaration hidden by the current command.
    realizing: Vec<Option<crate::name::Name>>,
    /// Whether a command elaborator runs: `addDecl` adds the module's constants.
    command: bool,
    /// Active non-command Lean frames (`run_term`, `run_tactic`, `messages::run_frame`, `do` handlers,
    /// snapshot forcing): their environment reads select record layers as a Lean command's do.
    lean_frames: usize,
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
    eval_envs: Vec<env::State>,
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
    fresh_marks: Vec<(u64, Obj<lean_rt::view::StRef<lean_rt::views::CoreState>>, messages::SavedScope, crate::core::RecursionDepth)>,
    message_scope: Option<messages::Caller>,
    formatting_message: bool,
    /// Name resolution queries during one message's formatting.
    format_names: reserved::FormatNames,
    /// Cached verification of `Lean.reservedNamePredicatesExt` / `Lean.reservedNamePredicatesRef`.
    reserved_preds: reserved::BuiltinPredsCache,
    /// Synchronous `addDecl` kernel refusals returned to Lean code during the current command:
    /// each entry keeps the thrown `Exception.error`'s `MessageData` object and its failure text.
    sync_kernel_refusals: Vec<(Obj, String)>,
    /// Active synchronous kernel refusal being processed by `Lean.logAt` / `Lean.Elab.logException`.
    log_at_kernel_refusal: Option<String>,
    /// Nesting depth of `Lean.MessageData.hasTag` calls (so only the outermost check records suppression).
    has_tag_depth: usize,
    /// While native code logs a Lean exception's message: the live environment it was thrown in, which the logged
    /// message is formatted in.
    thrown_environment: Option<std::rc::Rc<LiveEnvironment>>,
    /// How many commands Lean code has the native elaborator running (`elabCommand`): their runs' messages are their
    /// Lean callers', whose errors do not fail the native command.
    forward_depth: usize,
    /// How many suspended tasks have native calls running (`SuspendedCalls`).
    suspended_calls: std::rc::Rc<std::cell::Cell<usize>>,
    applied_parser_effects: Vec<(crate::parse::state::Entry, crate::parse::module::Kind)>,
    /// The commands Lean code is running, nested (a Lean elaborator's `elabCommand` of a command another Lean
    /// elaborator runs): `applied_parser_effects` stays until the outermost one has taken up its environment.
    lean_commands: u32,
    forwarding_parser_entries: bool,
    /// Lake's module settings, raw import options, and CLI `-DmaxErrors` limit, keyed by the resolved configuration.
    file_setup: Option<(String, Obj<lean_rt::views::LeapLakeSetup>, usize)>,
    /// Lean's built-in frontend `OptionDecls` captured after startup initializers (before any user module
    /// initializers run), matching stock `Lean/Shell.lean:271` phase-1 lookup and `LakeOptions.lean:53`.
    frontend_option_decls: Option<Obj<lean_rt::views::TreeImpl<lean_rt::views::Name, Any>>>,
    /// The options of the project and a source scope's options (`options::memoized`), owned.
    options_memo: FxHashMap<(Vec<(String, String)>, Vec<(String, String)>), Obj<lean_rt::views::Options>>,
    /// The environment's native library, when Lean code runs from native code (`native_mode`).
    native_lib: Option<std::path::PathBuf>,
    /// The modules the environment's library has code for but of another image (`LEAP_NATIVE_REPORT`).
    native_stale: Vec<String>,
    /// Standard grammar closures recognized while registering the builtin parsers.
    parser_collectors: Option<parser_ext::Collectors>,
    /// The regular `[init]` initializers of each image outside the startup roots' closure ([`STARTUP_ROOTS`]), by
    /// image index: the first import that reaches the image (a module's header, an `importModules` with `loadExts`)
    /// runs them (`env::run_initializers`), as Lean's `runInitAttrs` does at import.
    pending_inits: FxHashMap<usize, Vec<u32>>,
    /// The `[builtin_init]` initializers of those images, each its declaration and its initializing function: only a library's
    /// plugin runs them.
    builtin_inits: FxHashMap<usize, Vec<(u32, Option<u32>)>>,
    /// The static imports of a `--run-main` program outside [`STARTUP_ROOTS`] and `LeapMeta`, in stock
    /// `EmitC.emitInitFn` / `emitLegacyInitFn` order, with the phase-filtered initializers (`[builtin_init]` and
    /// `[init]`) that run for each image entry. They run inside the forked program process (`env::run_module_main`)
    /// rather than before the fork, so child processes, tasks, standard streams, `IO.appPath`, and uncaught
    /// initializer exceptions behave as in stock's compiled executable.
    program_inits: Vec<(usize, Vec<u32>)>,
    /// Import initializers completed after startup, in the order their effects became visible.
    initialized_images: std::sync::Arc<Vec<(usize, Vec<u32>)>>,
    initializer_failures: Vec<String>,
    /// Imported image functions carrying `Lean.regularInitAttr` (whether already run or still pending).
    imported_regular_inits: rustc_hash::FxHashSet<u32>,
    imported_regular_inits_ready: bool,
    imported_fns_len: usize,
    /// How many initializers waited for an import when the runtime started.
    pending_at_start: usize,
    /// When canonical external roots loaded extra images beyond the target's actual import closure,
    /// the per-image eligibility mask (`None` for `--run-main` and unexpanded builds).
    active_image_scope: Option<std::sync::Arc<[bool]>>,
    /// Trace-free `FrameOptions` by scope options. The cache retains keys and values.
    frame_options: Vec<(Obj<lean_rt::views::Options>, Obj)>,
    /// `Leap.keptKeyedConfig` by configuration key, owned.
    keyed_configs: FxHashMap<u64, Obj<lean_rt::views::MetaConfigWithKey>>,
    /// Cached empty `Lean.LocalContext`, immutable and reused across frames.
    empty_lctx: Option<Obj<lean_rt::views::LocalContext>>,
    /// The scope's section variables as frames pass them (`varDecls`' names, binder types, binder kinds and `varUIds`),
    /// owned, with the variables they were made from (`frame::section_variables`).
    section_vars: Option<((Vec<crate::syntax::Syntax>, Vec<crate::name::Name>), (Obj<lean_rt::view::Array<lean_rt::views::Syntax>>, Obj<lean_rt::view::Array<lean_rt::views::Name>>))>,
    /// The current scope's `openDecls`, cached by `Rc` identity (`scopes::open_decls_cached`).
    open_decls_cache: Option<(std::sync::Arc<Vec<crate::elab::OpenDecl>>, Obj<lean_rt::view::List<lean_rt::views::OpenDecl>>)>,
    /// Cached enclosing scopes, outermost first: `(OuterScope::id, header, Lean CommandScope, Lean List CommandScope ending at this scope)`.
    outer_scopes: Vec<scopes::OuterList>,
    /// The scopes of the running top-level command (`scopes::Opened`).
    opened: scopes::Opened,
    /// The last top-level command syntax converted to Lean, with its source text, reused between a builtin command and its
    /// frontend linters.
    last_cmd_stx: Option<(Obj<lean_rt::view::Str>, crate::syntax::Syntax, Obj<lean_rt::views::Syntax>)>,
    /// The syntax converted to Lean in the running command, or in the running task or proof body of it.
    converted: syntax::Converted,
    scope_frame: Option<scopes::CommandFrame>,
    /// `Macro.Methods`, the closures of the host's macro methods, persistent: every expansion's context shares it.
    macro_methods: Obj,
    /// `Macro.State.expandedMacroDecls` of the running expansion: the macros the macro code expanded through
    /// `expandMacro?` (non-builtin ones), which `liftMacroM` records once the expansion succeeds.
    expanded_macro_decls: Vec<crate::name::Name>,
    /// Leases and temporary snapshot mirrors kept alive for dynamically loaded `Lean.importModules` worlds.
    dynamic_leases: Vec<Box<dyn std::any::Any>>,
    /// Monotonic phase governing the one-shot dynamic `Lean.importModules` world install:
    /// `Startup` (cannot install) -> `Eligible` (outer `main` entered after dropping startup `env`)
    /// -> `Sealed` (any `importModules`/`mkEmptyEnvironment` entered or dynamic world committed).
    dynamic_world_phase: DynamicWorldPhase,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum DynamicWorldPhase {
    #[default]
    Startup,
    Eligible,
    Sealed,
}

thread_local! {
    /// Whether this thread's active `MetaHost` currently holds a Lean caller's `Core.State`
    /// (`replace_core_state`). Lets `Elab::core_env_hides` return `false` without entering the
    /// meta layer during native elaboration.
    static CORE_STATE_ACTIVE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

fn swap_core_state_cell(
    cell: &std::cell::RefCell<Option<Obj<lean_rt::view::StRef<lean_rt::views::CoreState>>>>,
    state: Option<Obj<lean_rt::view::StRef<lean_rt::views::CoreState>>>,
) -> Option<Obj<lean_rt::view::StRef<lean_rt::views::CoreState>>> {
    CORE_STATE_ACTIVE.with(|active| active.set(state.is_some()));
    cell.replace(state)
}

impl<C: Core> MetaHost<C> {
    pub(super) fn core_state(&self) -> Option<Obj<lean_rt::view::StRef<lean_rt::views::CoreState>>> {
        self.core_state.borrow().clone()
    }

    pub(super) fn replace_core_state(
        &self,
        state: Option<Obj<lean_rt::view::StRef<lean_rt::views::CoreState>>>,
    ) -> Option<Obj<lean_rt::view::StRef<lean_rt::views::CoreState>>> {
        swap_core_state_cell(&self.core_state, state)
    }
}


/// A task's marks on the module lists, the name generator's index and parents, and the heartbeats it replaced.
type TaskMark = (super::TaskEntryMark, usize, Vec<usize>, Option<crate::meta::Heartbeats>);

/// What a suspended Lean task keeps for its next switch: what it holds of the layer and the elaborator, and its
/// context.
struct FiberContext<C: Core> {
    hold: lend::Hold<C>,
    task: Option<Box<TaskContext<C>>>,
    /// For a task created outside elaboration, the scope it went on in last: it goes on in whichever is open, unless it
    /// opened one itself since, which `hold` names then.
    free: Option<u64>,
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
    /// The scope of the elaborator it is of, and that elaborator's declaration.
    generation: (u64, u64),
    world: Option<C::Snap>,
    /// While it is suspended with native calls running.
    in_native_calls: Option<SuspendedCalls>,
    elaboration: TaskElaboration<C>,
    calls: TaskCalls<C>,
}

/// Counts a suspended task with native calls running, which go on with the engine's terms (`keeps_terms`).
struct SuspendedCalls(std::rc::Rc<std::cell::Cell<usize>>);

impl SuspendedCalls {
    fn new(count: &std::rc::Rc<std::cell::Cell<usize>>) -> Self {
        count.set(count.get() + 1);
        SuspendedCalls(count.clone())
    }
}

impl Drop for SuspendedCalls {
    fn drop(&mut self) { self.0.set(self.0.get() - 1); }
}

/// The part of a task's context that a declaration's terms make up, which ends with the declaration.
struct TaskElaboration<C: Core> {
    term: crate::elab::app::TaskTerm,
    registers: crate::meta::TaskRegisters,
    bindings: handles::TaskBindings,
    sync: state::Sync<C>,
    /// The task's swallowed runtime exception, raised in it.
    pending: crate::meta::Pending,
}

impl<C: Core> TaskElaboration<C> {
    /// The elaboration state of a task that starts now in Lean code of the running one.
    fn fork(rt: &mut Rt<MetaHost<C>>) -> Self {
        let h = &rt.host;
        let el = h.elab_ref();
        let mut e = TaskElaboration { term: el.new_task_term(), registers: el.m.new_task_registers(), bindings: h.hs.fork_task_bindings(),
            sync: h.sync.fork(), pending: Default::default() };
        rt.elab().name_as_child(&mut e.term);
        e
    }
}

impl<C: Core> Drop for TaskElaboration<C> {
    fn drop(&mut self) { self.sync.end_declaration(); }
}

/// Per-`isolated_scope` Lean run counter and lmvar table, shared via `Rc` with any Lean `Task` forked inside the
/// scope so a task polled during a nested scope or after the scope exits continues advancing its own scope's
/// monotonic counter rather than colliding with another scope's reset counter.
pub(super) struct RealizeRunScope {
    pub(super) depth: usize,
    pub(super) runs: usize,
    pub(super) lmvar_counts: Vec<u32>,
}

/// The host's state of the native calls running in a task (`MetaHost`'s fields of the same names).
struct TaskCalls<C: Core> {
    tasks: Vec<Option<TaskMark>>,
    core_depth: u32,
    in_diagnostic_run: usize,
    realize_scope: Option<std::rc::Rc<std::cell::RefCell<RealizeRunScope>>>,
    proof_run_epoch: Option<u32>,
    simp_runs: Vec<simp::ActiveRun>,
    parsing: parser::Parsing<C>,
    core_state: Option<Obj<lean_rt::view::StRef<lean_rt::views::CoreState>>>,
    info_conv: Option<Box<info::Conv>>,
    realizing: Vec<Option<crate::name::Name>>,
    command: bool,
    lean_frames: usize,
    command_aux: usize,
    branch_view: crate::meta::BranchState,
    adds_native: Option<String>,
    eval_envs: Vec<env::State>,
    eval_envs_held: Vec<Obj>,
    term_states: boundary::TermStates,
    unfold_failure: Option<String>,
    fresh_marks: Vec<(u64, Obj<lean_rt::view::StRef<lean_rt::views::CoreState>>, messages::SavedScope, crate::core::RecursionDepth)>,
    message_scope: Option<messages::Caller>,
    forward_depth: usize,
    formatting_message: bool,
    format_names: reserved::FormatNames,
    unfold_reducible_caches: smallvec::SmallVec<[(usize, terms::transform::UnfoldCache); 2]>,
    /// Its own, as what is converted already costs nothing: what other tasks converted has no part in its count.
    converted: syntax::Converted,
    /// Whether it is a linter's (`Io::set_linting`).
    linting: bool,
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
        let elaboration = TaskElaboration::fork(rt);
        let h = &rt.host;
        let el = h.elab_ref();
        let held: Vec<Obj> = h.eval_envs.iter().map(|env| env.clone().into_obj()).collect();
        TaskContext {
            generation: (h.elab.scope(), el.reset_generation),
            world: None,
            in_native_calls: None,
            elaboration,
            calls: TaskCalls {
                tasks: Vec::new(),
                core_depth: h.core_depth,
                in_diagnostic_run: h.in_diagnostic_run,
                realize_scope: h.realize_scope.clone(),
                proof_run_epoch: h.proof_run_epoch,
                simp_runs: Vec::new(),
                parsing: Default::default(),
                core_state: None,
                info_conv: None,
                realizing: h.realizing.clone(),
                command: h.command,
                lean_frames: h.lean_frames,
                // Those before are the creator's to commit.
                command_aux: el.aux_decls.len(),
                branch_view: crate::meta::BranchState { view: h.exts.none_hidden(), aux_revision: 0, found: None },
                adds_native: h.adds_native.clone(),
                eval_envs: h.eval_envs.clone(),
                eval_envs_held: held,
                term_states: h.term_states.fork(),
                unfold_failure: None,
                fresh_marks: Vec::new(),
                message_scope: None,
                forward_depth: 0,
                formatting_message: false,
                format_names: Default::default(),
                unfold_reducible_caches: smallvec::SmallVec::new(),
                converted: Default::default(),
                linting: rt.io.is_linting(),
            },
        }
    }

    /// Switch from the running task to the one whose context is `theirs` (none for a task created outside
    /// elaboration), a Lean task's own (`task`) or the thread's: the running one's context, unless it `finished`.
    /// Outside elaboration (the runtime's initializers) a task has no elaboration state.
    fn switch(rt: &mut Rt<MetaHost<C>>, theirs: Option<Box<Self>>, finished: bool, task: bool) -> Option<Box<Self>> {
        if !rt.host.has_elab() { return None; }
        let generation = (rt.host.elab.scope(), rt.elab().reset_generation);
        let mut next = match theirs {
            Some(c) if c.generation == generation => c,
            // A task of an earlier declaration resumes in none of its world: its terms are gone. It has no native calls running
            // (`keeps_terms`).
            Some(mut c) => {
                c.world = None;
                c.elaboration = TaskElaboration::fork(rt);
                // It has made nothing in this one.
                c.calls.command_aux = rt.elab().aux_decls.len();
                for (mark, ..) in c.calls.tasks.iter_mut().flatten() { *mark = Elab::<C>::mark_in_task(&c.elaboration.term); }
                c
            }
            None => Box::new(TaskContext::fork(rt)),
        };
        next.in_native_calls = None;
        let target = next.world.take();
        let m = &mut rt.elab().m;
        let origin = m.origin();
        let mine = (!finished).then(|| {
            let snap = m.snapshot(&origin);
            m.adopt_snapshot(&origin, &snap);
            snap
        });
        next.exchange(rt, finished);
        if let Some(world) = target {
            rt.elab().m.goto(&origin, &world);
        }
        // A task's Lean code makes its contexts from its creator's versions, or from a base, as a native frame's: a
        // creator outside native frames had none, and a task whose declaration ended has none of its own.
        if task && rt.host.sync.versions.is_empty() {
            drop(state::record_base(rt).expect("a task's base context"));
        }
        rt.elab().m.resume_task_heartbeats();
        (!finished).then(|| {
            next.world = mine;
            next.generation = generation;
            if next.calls.forward_depth > 0 || !next.calls.fresh_marks.is_empty() {
                next.in_native_calls = Some(SuspendedCalls::new(&rt.host.suspended_calls));
            }
            next
        })
    }

    /// Exchange the running task's context with this one, except the world.
    /// Destructures `MetaHost` and `TaskCalls` exhaustively so adding a field to `MetaHost`
    /// fails to compile until its per-task handling is explicitly classified.
    fn exchange(&mut self, rt: &mut Rt<MetaHost<C>>, finished: bool) {
        use std::mem::swap;
        let MetaHost {
            // Exchanged with `self.calls` below.
            tasks,
            core_depth,
            in_diagnostic_run,
            realize_scope,
            proof_run_epoch,
            simp_runs,
            parsing,
            core_state,
            info_conv,
            realizing,
            command,
            lean_frames,
            command_aux,
            adds_native,
            eval_envs,
            eval_envs_held,
            term_states,
            unfold_failure,
            fresh_marks,
            message_scope,
            forward_depth,
            formatting_message,
            format_names,
            unfold_reducible_caches,
            converted,
            // Cleared on every task switch (caches tied to the running task's term/mvar world).
            reducible_target_cache,
            live_inst_cache,
            direct_inst_cache,
            find_neg_cache,
            // Exchanged via `self.elaboration` / `rt.host.elab_held()` below, or in `switch_task` (`free_task`).
            elab: _,
            free_task: _,
            hs,
            sync,
            // Synchronous per-call guards (`observe_has_tag`, `messages::logging`) that do not
            // yield to or await tasks, so no task switch occurs while they are non-default.
            has_tag_depth: _,
            thrown_environment: _,
            // Shared across tasks on the same runtime: immutable tables, startup/image state,
            // content-keyed caches, command-level state, and module-wide counters.
            console_to_process: _,
            names: _,
            native_names: _,
            persistent_name_memo: _,
            name_memo: _,
            ident_raws: _,
            source: _,
            source_text: _,
            file_name_obj: _,
            dynamic_imports: _,
            waiting_root: _,
            proofs: _,
            diagnostic_file: _,
            term_fns: _,
            info_epoch: _,
            info_empty_mctx: _,
            info_body_name: _,
            info_elab_ext_indices: _,
            info_elaborators_key: _,
            info_elaborators: _,
            boxed_fn_cache: _,
            can_unfold_elabs: _,
            frozen_mctxs: _,
            info_projection: _,
            info_history: _,
            completion: _,
            deprecated_args: _,
            linter_instructions: _,
            linter_time: _,
            macros: _,
            macro_extension: _,
            macro_state: _,
            tactic_extension: _,
            tactic_state: _,
            term_extension: _,
            term_entries: _,
            lacks_term_state: _,
            term_mark: _,
            handler_state_version: _,
            do_builtins: _,
            core_macro_kinds: _,
            core_tactic_kinds: _,
            tactics: _,
            commands: _,
            terms: _,
            keyed_attrs: _,
            core_tactics: _,
            core_modules: _,
            fns: _,
            exts: _,
            reducibility: _,
            ematch_unassigned: _,
            alpha_share_dummy: _,
            alpha_share_scratch: _,
            smart_unfolding_cache: _,
            option_diff_cache: _,
            simp_reducible_cfg_cache: _,
            simp_method_const_cache: _,
            simp_bases_cache: _,
            simp_closest_cache: _,
            simproc_bases_cache: _,
            // Keyed by `(simproc_bases Rc ptr, MetaSimpSimprocs address)` while retaining cached key objects.
            simproc_defaults: _,
            runs: _,
            diagnostic_runs: _,
            realize_overflow_runs: _,
            proof_run_counts: _,
            proof_overflow_runs: _,
            run_lmvar_counts: _,
            diagnostic_run_lmvar_counts: _,
            proof_run_lmvar_counts: _,
            im: _,
            simp_counts: _,
            simprocs_cache: _,
            builtin_grind_simprocs: _,
            simp_congr_cache: _,
            simp_state_caches: _,
            grind_simprocs: _,
            grind_symbol_prios: _,
            grind_attr_simprocs: _,
            grind_ext_names: _,
            grind_parents: _,
            sync_instr: _,
            lean_parsers: _,
            overlays: _,
            record_exts: _,
            macro_stacks: _,
            reserved_preds: _,
            sync_kernel_refusals: _,
            log_at_kernel_refusal: _,
            suspended_calls: _,
            applied_parser_effects: _,
            lean_commands: _,
            forwarding_parser_entries: _,
            file_setup: _,
            frontend_option_decls: _,
            options_memo: _,
            native_lib: _,
            native_stale: _,
            parser_collectors: _,
            pending_inits: _,
            builtin_inits: _,
            program_inits: _,
            initialized_images: _,
            initializer_failures: _,
            imported_regular_inits: _,
            imported_regular_inits_ready: _,
            imported_fns_len: _,
            pending_at_start: _,
            active_image_scope: _,
            frame_options: _,
            keyed_configs: _,
            empty_lctx: _,
            section_vars: _,
            open_decls_cache: _,
            outer_scopes: _,
            opened: _,
            last_cmd_stx: _,
            scope_frame: _,
            macro_methods: _,
            expanded_macro_decls: _,
        } = &mut rt.host;
        let TaskCalls {
            tasks: c_tasks,
            core_depth: c_core_depth,
            in_diagnostic_run: c_in_diagnostic_run,
            realize_scope: c_realize_scope,
            proof_run_epoch: c_proof_run_epoch,
            simp_runs: c_simp_runs,
            parsing: c_parsing,
            core_state: c_core_state,
            info_conv: c_info_conv,
            realizing: c_realizing,
            command: c_command,
            lean_frames: c_lean_frames,
            command_aux: c_command_aux,
            branch_view,
            adds_native: c_adds_native,
            eval_envs: c_eval_envs,
            eval_envs_held: c_eval_envs_held,
            term_states: c_term_states,
            unfold_failure: c_unfold_failure,
            fresh_marks: c_fresh_marks,
            message_scope: c_message_scope,
            forward_depth: c_forward_depth,
            formatting_message: c_formatting_message,
            format_names: c_format_names,
            unfold_reducible_caches: c_unfold_reducible_caches,
            converted: c_converted,
            linting,
        } = &mut self.calls;
        swap(tasks, c_tasks);
        swap(core_depth, c_core_depth);
        swap(in_diagnostic_run, c_in_diagnostic_run);
        swap(realize_scope, c_realize_scope);
        swap(proof_run_epoch, c_proof_run_epoch);
        swap(simp_runs, c_simp_runs);
        swap(parsing, c_parsing);
        swap(info_conv, c_info_conv);
        swap(realizing, c_realizing);
        swap(command, c_command);
        swap(lean_frames, c_lean_frames);
        swap(command_aux, c_command_aux);
        swap(adds_native, c_adds_native);
        swap(eval_envs, c_eval_envs);
        swap(eval_envs_held, c_eval_envs_held);
        swap(term_states, c_term_states);
        swap(unfold_failure, c_unfold_failure);
        swap(fresh_marks, c_fresh_marks);
        swap(message_scope, c_message_scope);
        swap(forward_depth, c_forward_depth);
        swap(formatting_message, c_formatting_message);
        swap(format_names, c_format_names);
        swap(unfold_reducible_caches, c_unfold_reducible_caches);
        swap(converted, c_converted);
        *linting = rt.io.set_linting(*linting);
        // Native code holds the cell; the task's Lean caller is its value.
        *c_core_state = swap_core_state_cell(core_state, c_core_state.take());
        *reducible_target_cache = None;
        *live_inst_cache = None;
        direct_inst_cache.clear();
        find_neg_cache.clear();
        let e = &mut self.elaboration;
        hs.exchange_task_bindings(&mut e.bindings);
        swap(sync, &mut e.sync);
        crate::meta::swap_pending(&mut e.pending);
        // The engine's view of the module's constants is the running native call's.
        let el = rt.host.elab_held();
        el.m.swap_branch_view(branch_view);
        el.swap_task_term(&mut e.term);
        el.m.swap_task_registers(&mut e.registers);
        el.m.switch_task_caches(&mut e.registers, finished);
    }
}

/// Which realization/command scope is being entered through [`SavedScopeHost`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ScopeHostMode {
    /// `realize::isolated_scope`: runs a single realization or query in an isolated view.
    Isolated,
    /// `realize::activate_command`: enters a frozen command context (deferred linters, proof owner, reader).
    Command,
    /// `realize::run_in_command_scope`: runs an entire `IO.processCommandsIncrementally` session.
    CommandSession,
}

struct SavedCommandSessionHost {
    scope_frame: Option<scopes::CommandFrame>,
    outer_scopes: Vec<scopes::OuterList>,
    opened: scopes::Opened,
    open_decls_cache: Option<(std::sync::Arc<Vec<crate::elab::OpenDecl>>, Obj<lean_rt::view::List<lean_rt::views::OpenDecl>>)>,
    section_vars: Option<((Vec<crate::syntax::Syntax>, Vec<crate::name::Name>), (Obj<lean_rt::view::Array<lean_rt::views::Syntax>>, Obj<lean_rt::view::Array<lean_rt::views::Name>>))>,
    lean_commands: u32,
    applied_parser_effects: Vec<(crate::parse::state::Entry, crate::parse::module::Kind)>,
    message_scope: Option<messages::Caller>,
    term_states: boundary::TermStates,
    macro_stacks: term_reader::MacroStacks,
    fresh_marks: Vec<(u64, Obj<lean_rt::view::StRef<lean_rt::views::CoreState>>, messages::SavedScope, crate::core::RecursionDepth)>,
    command_aux: usize,
    sync_kernel_refusals: Vec<(Obj, String)>,
    log_at_kernel_refusal: Option<String>,
    info_projection: Option<info::Projection>,
    info_history: crate::meta::projection::History,
    info_conv: Option<Box<info::Conv>>,
    expanded_macro_decls: Vec<crate::name::Name>,
    source_text: Option<(Arc<str>, Obj<lean_rt::view::Str>)>,
    last_cmd_stx: Option<(Obj<lean_rt::view::Str>, crate::syntax::Syntax, Obj<lean_rt::views::Syntax>)>,
    converted: syntax::Converted,
}

/// Host state saved when entering `isolated_scope`, `activate_command`, or `run_in_command_scope`.
/// [`enter`](Self::enter) destructures [`MetaHost`] exhaustively and [`exit`](Self::exit)
/// destructures `self` and [`SavedCommandSessionHost`] exhaustively (no `..`), so adding a field
/// to `MetaHost` fails to compile until its scope isolation is explicitly decided and restored.
#[must_use]
pub(super) struct SavedScopeHost<C: Core> {
    names: handles::Handles,
    sync: state::Sync<C>,
    reducibility: boundary::Reducibility,
    grind_simprocs: grind::Simprocs,
    command: bool,
    forward_depth: usize,
    lean_frames: usize,
    core_state: Option<Obj<lean_rt::view::StRef<lean_rt::views::CoreState>>>,
    realizing: Vec<Option<crate::name::Name>>,
    adds_native: Option<String>,
    forwarding_parser_entries: bool,
    realize_scope: Option<Option<std::rc::Rc<std::cell::RefCell<RealizeRunScope>>>>,
    session: Option<SavedCommandSessionHost>,
}

impl<C: Core> SavedScopeHost<C> {
    pub(super) fn enter(host: &mut MetaHost<C>, mvars: usize, lmvars: usize, mode: ScopeHostMode) -> Self {
        let MetaHost {
            // Managed by the caller's `with_replaced_elab` / `view.swap`.
            elab: _,
            exts: _,
            // Swapped across all three scope modes.
            hs,
            sync,
            reducibility,
            grind_simprocs,
            command,
            forward_depth,
            lean_frames,
            core_state,
            realizing,
            adds_native,
            forwarding_parser_entries,
            // Swapped only in `Isolated` (which increments realization nesting depth).
            realize_scope,
            // Swapped only in `CommandSession` (full nested `processCommandsIncrementally` pipeline).
            scope_frame,
            outer_scopes,
            opened,
            open_decls_cache,
            section_vars,
            lean_commands,
            applied_parser_effects,
            message_scope,
            term_states,
            macro_stacks,
            fresh_marks,
            command_aux,
            sync_kernel_refusals,
            log_at_kernel_refusal,
            info_projection,
            info_history,
            info_conv,
            expanded_macro_decls,
            source_text,
            last_cmd_stx,
            converted,
            // Swapped right alongside `Leap.fileRef` in `run_in_command_scope`.
            source: _,
            file_name_obj: _,
            diagnostic_file: _,
            // --- Immutable runtime tables and startup/image state ---
            console_to_process: _,
            im: _,
            fns: _,
            core_modules: _,
            names: _,
            native_names: _,
            persistent_name_memo: _,
            name_memo: _,
            ident_raws: _,
            term_fns: _,
            info_empty_mctx: _,
            info_body_name: _,
            info_elab_ext_indices: _,
            boxed_fn_cache: _,
            do_builtins: _,
            keyed_attrs: _,
            ematch_unassigned: _,
            alpha_share_dummy: _,
            alpha_share_scratch: _,
            simp_method_const_cache: _,
            builtin_grind_simprocs: _,
            grind_ext_names: _,
            grind_parents: _,
            record_exts: _,
            file_setup: _,
            frontend_option_decls: _,
            native_lib: _,
            native_stale: _,
            parser_collectors: _,
            pending_inits: _,
            builtin_inits: _,
            program_inits: _,
            initialized_images: _,
            initializer_failures: _,
            imported_regular_inits: _,
            imported_regular_inits_ready: _,
            imported_fns_len: _,
            pending_at_start: _,
            active_image_scope: _,
            empty_lctx: _,
            macro_methods: _,
            // --- Caches checked by immutable object key, stamp, or configuration ---
            info_elaborators_key: _,
            info_elaborators: _,
            can_unfold_elabs: _, // pooled scratch elaborators whose `ElabContext` is overwritten on every pop
            frozen_mctxs: _, // arena of frozen MetavarContexts indexed by handle
            live_inst_cache: _, // keyed by mvar context pointer + revision
            direct_inst_cache: _, // keyed by mvar context pointer + expr addr
            find_neg_cache: _, // keyed by expr addr
            completion: _, // LSP completion index, invalidated by stamp
            macros: _,
            macro_extension: _,
            macro_state: _,
            tactic_extension: _,
            tactic_state: _,
            term_extension: _,
            term_entries: _,
            lacks_term_state: _,
            term_mark: _,
            handler_state_version: _,
            core_macro_kinds: _,
            core_tactic_kinds: _,
            tactics: _,
            commands: _,
            terms: _,
            reducible_target_cache: _,
            unfold_reducible_caches: _, // keyed by env/config pointer; swapped per task in TaskCalls
            smart_unfolding_cache: _,
            option_diff_cache: _,
            simp_reducible_cfg_cache: _,
            simp_bases_cache: _,
            simp_closest_cache: _,
            simproc_bases_cache: _,
            simprocs_cache: _,
            // Keyed by `(simproc_bases Rc ptr, MetaSimpSimprocs address)` while retaining cached key objects.
            simproc_defaults: _,
            simp_congr_cache: _,
            simp_state_caches: _,
            grind_symbol_prios: _,
            grind_attr_simprocs: _,
            lean_parsers: _,
            overlays: _,
            reserved_preds: _,
            options_memo: _,
            frame_options: _,
            keyed_configs: _,
            // --- Live per-call, task, and module state intentionally inherited or balanced by caller ---
            free_task: _, // scope id the free task entered on; a nested `with_replaced_elab` gets a distinct scope id
            tasks: _, // stack of active `Host::task_begin` marks, balanced by task_begin/task_end
            suspended_calls: _, // global count of suspended tasks inside native calls, balanced by SuspendedCalls guard
            core_depth: _, // nesting depth of core tactic calls, balanced per call
            in_diagnostic_run: _, // inherited so realizations triggered during diagnostics keep using diagnostic_runs
            proof_run_epoch: _, // inherited by realizations inside a proof body (cleared explicitly by with_owner_context)
            simp_runs: _, // stack of active native simp runs, balanced per simp call
            parsing: _, // active parser call stack, balanced per parse call
            eval_envs: _, // stack of active `evalConst` environments, balanced per evalConst
            eval_envs_held: _, // roots keeping `eval_envs` alive for the current task
            unfold_failure: _, // single-slot exception returned by `custom_can_unfold`, taken immediately by caller
            formatting_message: _, // balanced save/restore around message formatting
            format_names: _, // scratch name-resolution cache for the active message formatting call
            has_tag_depth: _, // balanced increment/decrement in `Lean.MessageData.hasTag`
            thrown_environment: _, // balanced save/restore while logging a Lean exception
            // Monotonic counters and module-wide accumulators/owners.
            runs: _,
            diagnostic_runs: _,
            realize_overflow_runs: _,
            proof_run_counts: _,
            proof_overflow_runs: _,
            run_lmvar_counts: _,
            diagnostic_run_lmvar_counts: _,
            proof_run_lmvar_counts: _,
            info_epoch: _,
            core_tactics: _,
            simp_counts: _,
            sync_instr: _,
            linter_instructions: _,
            linter_time: _,
            deprecated_args: _,
            dynamic_imports: _,
            waiting_root: _,
            proofs: _,
        } = host;

        let mut names = handles::Handles::default();
        hs.swap_context(&mut names);
        let sync_fns = sync.f;
        let saved_sync = std::mem::replace(sync, state::Sync::for_isolated_scope(sync_fns, mvars, lmvars));
        let saved_core_state = swap_core_state_cell(core_state, None);
        let saved_realize_scope = (mode == ScopeHostMode::Isolated).then(|| {
            let depth = realize_scope.as_ref().map_or(1, |s| s.borrow().depth + 1);
            realize_scope.replace(std::rc::Rc::new(std::cell::RefCell::new(RealizeRunScope {
                depth,
                runs: 0,
                lmvar_counts: Vec::new(),
            })))
        });
        let session = (mode == ScopeHostMode::CommandSession).then(|| SavedCommandSessionHost {
            scope_frame: scope_frame.take(),
            outer_scopes: std::mem::take(outer_scopes),
            opened: std::mem::take(opened),
            open_decls_cache: open_decls_cache.take(),
            section_vars: section_vars.take(),
            lean_commands: std::mem::replace(lean_commands, 0),
            applied_parser_effects: std::mem::take(applied_parser_effects),
            message_scope: message_scope.take(),
            term_states: std::mem::take(term_states),
            macro_stacks: std::mem::take(macro_stacks),
            fresh_marks: std::mem::take(fresh_marks),
            command_aux: std::mem::replace(command_aux, 0),
            sync_kernel_refusals: std::mem::take(sync_kernel_refusals),
            log_at_kernel_refusal: log_at_kernel_refusal.take(),
            info_projection: info_projection.take(),
            info_history: std::mem::take(info_history),
            info_conv: info_conv.take(),
            expanded_macro_decls: std::mem::take(expanded_macro_decls),
            source_text: source_text.take(),
            last_cmd_stx: last_cmd_stx.take(),
            converted: std::mem::take(converted),
        });
        Self {
            names,
            sync: saved_sync,
            reducibility: std::mem::take(reducibility),
            grind_simprocs: std::mem::take(grind_simprocs),
            command: std::mem::replace(command, false),
            forward_depth: std::mem::replace(forward_depth, 0),
            lean_frames: std::mem::replace(lean_frames, 0),
            core_state: saved_core_state,
            realizing: std::mem::take(realizing),
            adds_native: adds_native.take(),
            forwarding_parser_entries: std::mem::replace(forwarding_parser_entries, false),
            realize_scope: saved_realize_scope,
            session,
        }
    }

    fn restore_fields(self, host: &mut MetaHost<C>) -> handles::Handles {
        let Self {
            names,
            sync,
            reducibility,
            grind_simprocs,
            command,
            forward_depth,
            lean_frames,
            core_state,
            realizing,
            adds_native,
            forwarding_parser_entries,
            realize_scope,
            session,
        } = self;
        if let Some(prev) = realize_scope {
            host.realize_scope = prev;
        }
        if let Some(s) = session {
            let SavedCommandSessionHost {
                scope_frame,
                outer_scopes,
                opened,
                open_decls_cache,
                section_vars,
                lean_commands,
                applied_parser_effects,
                message_scope,
                term_states,
                macro_stacks,
                fresh_marks,
                command_aux,
                sync_kernel_refusals,
                log_at_kernel_refusal,
                info_projection,
                info_history,
                info_conv,
                expanded_macro_decls,
                source_text,
                last_cmd_stx,
                converted,
            } = s;
            host.converted = converted;
            host.last_cmd_stx = last_cmd_stx;
            host.source_text = source_text;
            host.expanded_macro_decls = expanded_macro_decls;
            host.info_conv = info_conv;
            host.info_history = info_history;
            host.info_projection = info_projection;
            host.log_at_kernel_refusal = log_at_kernel_refusal;
            host.sync_kernel_refusals = sync_kernel_refusals;
            host.command_aux = command_aux;
            host.fresh_marks = fresh_marks;
            host.macro_stacks = macro_stacks;
            host.term_states = term_states;
            host.message_scope = message_scope;
            host.applied_parser_effects = applied_parser_effects;
            host.lean_commands = lean_commands;
            host.section_vars = section_vars;
            host.open_decls_cache = open_decls_cache;
            host.opened = opened;
            host.outer_scopes = outer_scopes;
            host.scope_frame = scope_frame;
        }
        host.forwarding_parser_entries = forwarding_parser_entries;
        host.adds_native = adds_native;
        host.realizing = realizing;
        host.replace_core_state(core_state);
        host.lean_frames = lean_frames;
        host.forward_depth = forward_depth;
        host.command = command;
        host.grind_simprocs = grind_simprocs;
        host.reducibility = reducibility;
        host.sync.end_declaration();
        host.sync = sync;
        names
    }

    pub(super) fn exit(self, host: &mut MetaHost<C>) {
        let mut names = self.restore_fields(host);
        host.hs.swap_context(&mut names);
        names.end_declaration();
    }

    pub(super) fn exit_command_session(self, rt: &mut Rt<MetaHost<C>>, isolate_locals: bool) {
        let mut names = self.restore_fields(&mut rt.host);
        if isolate_locals {
            rt.host.clear_volatile_caches();
            rt.host.hs.forget_variable_memos();
            rt.host.hs.sweep_unused_local_entries();
            if !rt.tasks.has_pending()
                && rt.host.suspended_calls.get() == 0
                && other_fibers_idle(rt)
                && rt.host.hs.has_no_open_local_handles(rt.host.elab_ref().m.st_ref())
            {
                rt.host.hs.swap_context(&mut names);
                names.end_declaration();
                rt.host.hs.forget_variable_conversions();
            } else {
                names.end_declaration();
                rt.elab().m.keep_command_locals();
            }
        } else {
            rt.host.hs.swap_context(&mut names);
            names.end_declaration();
        }
    }
}

/// The environment Lean's interpreter runs function `f` in: an `evalConst`'s, else the current module's; none when no module
/// is being elaborated (the runtime's initializers), or no one environment has `f`.
fn interpreter_environment<C: Core>(rt: &mut Rt<MetaHost<C>>, f: u32) -> lean_rt::interp::R<Option<env::State>> {
    if let Some(env) = rt.host.eval_envs.last() { return Ok(Some(env.clone())); }
    if !rt.host.has_elab() { return Ok(None); }
    let module = rt.elab().module;
    if module == Name::ANON && env::is_multi_owner_fun(rt, f, rt.fns[f as usize].raw_name()) { return Ok(None); }
    env::resolve_environment(rt, module).map(Some)
}

/// The message of `trap`, raised by Lean code that ran for the elaborator.
fn trap_message<C: Core>(rt: &mut Rt<MetaHost<C>>, trap: Trap) -> String {
    let frames = rt.trap_frames();
    if trap.is_missing_extern() { trap.0 } else { format!("meta layer: {} (in {frames})", trap.0) }
}

impl<C: Core> Host for MetaHost<C> {
    fn before_effect(&self) {
        if let Some((root, source)) = &self.waiting_root { crate::build::commit_root(root, source); }
    }

    fn readers_interrupted(rt: &mut Rt<Self>) -> lean_rt::interp::R<()> {
        proof_worker::Owners::resume(rt)
    }
    fn can_hold_local_handles(&self) -> bool { self.has_elab() }
    fn resolve_export_symbol(&self, sym: &str) -> Option<Option<usize>> { precompiled::resolve_export_symbol(self, sym) }
    #[inline(always)]
    fn bind_closure_target(rt: &mut Rt<Self>, g: u32) -> lean_rt::interp::R<u32> {
        if rt.host.exts.enclosing_scopes.is_empty() {
            return Ok(g);
        }
        env::bind_isolated_closure_target(rt, g)
    }
    fn cell_context(rt: &Rt<Self>) -> &usize { env::cell_context(rt) }
    /// Printed output goes into the message lines of the module elaborating.
    fn console(rt: &mut Rt<Self>, fd: i32, b: &[u8]) -> std::io::Result<()> {
        if rt.host.console_to_process || !rt.host.has_elab() {
            return lean_rt::prims::io::write_process(rt, fd, b);
        }
        rt.elab().print_console(fd, &String::from_utf8_lossy(b));
        Ok(())
    }
    fn retain_cell_value(rt: &mut Rt<Self>, target: usize, value: Ref<'_>, previous: usize) -> lean_rt::interp::R<Obj> { env::retain_cell_value(rt, target, value, previous) }

    fn share_cell_value(rt: &mut Rt<Self>, value: Ref<'_>) -> lean_rt::interp::R<Obj> {
        handles::Objects::share_cell(rt, value)
    }
    fn check_global_constant(rt: &mut Rt<Self>, value: Ref<'_>) -> bool { env::check_global_constant(rt, value) }
    /// A runtime exception the override's native code swallowed ends it, as Lean's would have.
    #[inline(always)]
    fn est_return<T>(rt: &mut Rt<Self>, r: Obj<lean_rt::view::IoResult<T>>) -> lean_rt::interp::R<Obj<lean_rt::view::IoResult<T>>> {
        if !crate::meta::has_pending() {
            return Ok(r);
        }
        boundary::raise_pending(rt, r)
    }
    fn ext_value(rt: &mut Rt<Self>, o: Ref<'_>) -> lean_rt::interp::R<Obj> {
        if let Some(built) = simp::trie::lazy::value(rt, o)? { return Ok(built); }
        handles::native_term(rt, o)
    }
    /// A task starts from its creator's context (`TaskContext::created`); outside elaboration (the runtime's
    /// initializers) it has none.
    fn task_context(rt: &mut Rt<Self>) -> lean_rt::tasks::HostState {
        if !rt.host.has_elab() { return Default::default(); }
        lean_rt::tasks::HostState(Some(Box::new(TaskContext::created(rt))))
    }
    /// While a scope with an elaborator of its own is open, the elaborators around it have lent it their state: the tasks that
    /// work for one of them wait for its end. A task created outside elaboration works for none and goes on in any scope,
    /// unless it opened one itself. A queued task whose own scope has ended goes on in the open one.
    fn task_place(rt: &Rt<Self>, state: &lean_rt::tasks::HostState) -> lean_rt::tasks::Place {
        use lean_rt::tasks::Place;
        let Some(state) = &state.0 else { return Place::Anywhere };
        let place = |scope: u64| if scope == lend::open_scope() { Place::Here } else { Place::Elsewhere };
        if let Some(fiber) = state.downcast_ref::<FiberContext<C>>() {
            return if fiber.free == Some(fiber.hold.scope()) { Place::Anywhere } else { place(fiber.hold.scope()) };
        }
        let (scope, _) = state.downcast_ref::<TaskContext<C>>().expect("the meta layer's task context").generation;
        Self::scope_place(rt, scope)
    }
    fn task_scope(rt: &Rt<Self>) -> Option<u64> {
        let scope = rt.host.elab.scope();
        (rt.host.has_elab() && rt.host.free_task != Some(scope)).then_some(scope)
    }
    fn scope_place(_: &Rt<Self>, scope: u64) -> lean_rt::tasks::Place {
        use lean_rt::tasks::Place;
        if scope == lend::open_scope() { Place::Here } else if lend::is_open(scope) { Place::Elsewhere } else { Place::Anywhere }
    }
    /// Each task keeps what it holds of the layer and the elaborator (`lend::Hold`) and its own context
    /// (`TaskContext`), and the stack limit counts from its own stack. A task that has not run, or that works for no
    /// elaborator, holds what the running one does; the first starts in the context it was created with.
    fn switch_task(rt: &mut Rt<Self>, out: &mut lean_rt::tasks::HostState, into: &mut lean_rt::tasks::HostState, finished: bool, stack_top: Option<usize>) {
        crate::stack::switch(stack_top);
        let running = lend::Hold::running(&rt.host);
        let scope = running.scope();
        let (mut hold, task, free) = match into.0.take() {
            Some(b) if b.is::<FiberContext<C>>() => {
                let FiberContext { hold, task, free } = *b.downcast::<FiberContext<C>>().expect("a fiber context");
                if free == Some(hold.scope()) { (running, task, Some(scope)) } else { (hold, task, free) }
            }
            Some(b) => (running, Some(b.downcast::<TaskContext<C>>().expect("the meta layer's task context")), None),
            None => (running, None, Some(scope)),
        };
        let free = std::mem::replace(&mut rt.host.free_task, free);
        let task = TaskContext::switch(rt, task, finished, stack_top.is_some());
        hold.exchange(&mut rt.host);
        if !finished {
            out.0 = Some(Box::new(FiberContext { hold, task, free }));
        }
    }
    fn with_shared_init<T>(rt: &mut Rt<Self>, init: impl FnOnce(&mut Rt<Self>) -> T) -> T {
        let mark = rt.host.has_elab().then(|| rt.elab().m.import_work_begin());
        let result = init(rt);
        if let Some(mark) = mark {
            rt.elab().m.import_work_end(mark);
        }
        result
    }
    fn heartbeats(rt: &mut Rt<Self>) -> u64 {
        if rt.host.has_elab() { rt.elab().m.heartbeats() } else { lean_rt::obj::heartbeats() }
    }
    fn set_heartbeats(rt: &mut Rt<Self>, n: u64) {
        if rt.host.has_elab() { rt.elab().m.set_heartbeats(n); } else { lean_rt::obj::set_heartbeats(n); }
    }
    /// A task runs on its own copy of Lean's state (`Core.wrapAsync`) and names what it adds from a child of the
    /// declaration name generator (`DeclNameGenerator.mkChild`), the parent moving past one index. What it adds for
    /// Lean code is in the environment of the task's final state, which its caller may take up (`par` restores the
    /// first successful task's state): native work in an environment that has it finds it (`take_task_made`), and it
    /// leaves with that environment when the caller keeps another (`forget_unseen`). The auxiliary declarations, lemmas
    /// and matchers only the native elaborator holds are the task's copy's.
    /// A scheduled task has its child generator from its creation on (`Elab::name_as_child`); one that runs in the
    /// resolver takes one as it begins.
    /// A task begun with no elaborator (the runtime's initializers, a program's before its `main`) has none of these.
    fn task_begin(rt: &mut Rt<Self>, isolated: bool) {
        if !rt.host.has_elab() {
            rt.host.tasks.push(None);
            return;
        }
        let e = rt.elab();
        let hb = isolated.then(|| e.m.enter_task_heartbeats());
        let mark = (e.mark_task_entries(), e.aux_name_idx, e.aux_name_parents.clone(), hb);
        if !isolated {
            e.aux_name_parents.push(e.aux_name_idx);
            e.aux_name_idx = 1;
        }
        rt.host.tasks.push(Some(mark));
    }
    fn task_end(rt: &mut Rt<Self>) {
        let Some((mark, idx, parents, hb)) = rt.host.tasks.pop().expect("a task began") else { return };
        let [decls, lemmas, matchers] = mark.positions();
        drop(mark);
        let made: Vec<crate::name::Name> = {
            let e = rt.elab();
            let decls = e.aux_decls[decls..].iter().map(|d| d.name);
            let lemmas = e.module_aux_lemmas.iter().skip(lemmas).map(|l| l.name);
            decls.chain(lemmas).chain(e.module_matchers.iter().skip(matchers).map(|m| m.name)).collect()
        };
        let lean: rustc_hash::FxHashSet<crate::name::Name> = made.into_iter().filter(|&n| env::bound(rt, n)).collect();
        let e = rt.elab();
        match hb {
            Some(hb) => e.m.leave_task_heartbeats(hb),
            None => {
                e.aux_name_idx = idx + 1;
                e.aux_name_parents = parents;
            }
        }
        // A realization is the module's whichever branch made it (`dropped_constants`).
        let realized = std::mem::take(&mut e.command.realized_consts);
        let dropped: Vec<crate::name::Name> = e.aux_decls
            .extract_from(decls, |d| !lean.contains(&d.name) && !realized.contains(&d.name))
            .map(|d| d.name)
            .collect();
        if !dropped.is_empty() {
            e.m.retract_pending_decide(&dropped);
        }
        e.command.realized_consts = realized;
        e.module_aux_lemmas.extract_from(lemmas, |l| !lean.contains(&l.name)).for_each(drop);
        e.module_matchers.extract_from(matchers, |m| !lean.contains(&m.name)).for_each(drop);
        // A matcher is in two of the lists.
        let left: rustc_hash::FxHashSet<crate::name::Name> = e.aux_decls[decls..].iter().map(|d| d.name)
            .chain(e.module_aux_lemmas.iter().skip(lemmas).map(|l| l.name))
            .chain(e.module_matchers.iter().skip(matchers).map(|m| m.name)).collect();
        let left = left.into_iter().map(|n| (n, env::installation(rt, n))).collect();
        rt.elab().leave_task_made([decls, lemmas, matchers], left);
    }
    fn missing_extern(rt: &mut Rt<Self>, f: u32) -> lean_rt::interp::R<Option<Trap>> {
        let Some(env) = interpreter_environment(rt, f)? else { return Ok(None) };
        if !rt.host.has_elab() { return Ok(None); }
        let name = rt.fns[f as usize].name().to_owned();
        let (module, native) = (rt.elab().module, syntax::native_name_ref(&mut rt.host, name.borrow().erase()));
        if let Some(definer) = env::ir_definer(rt, module, native)?
            && in_toolchain(&rt.elab().m.st_ref().names.module_text(definer))
        {
            return Ok(None);
        }
        if rt.arity(f) == Some(0) { return Ok(Some(Trap::missing_constant(&name.borrow().to_string()))); }
        let symbol = lean_rt::calls::get_symbol_stem(rt, env.into_obj(), name.clone())?;
        let boxed = lean_rt::calls::mk_mangled_boxed_name(rt, symbol.clone())?;
        Ok(Some(Trap::missing_extern(&name.borrow().to_string(), boxed.borrow().as_str(), symbol.borrow().as_str())))
    }
    /// Lean's interpreter finds a function's IR in the environment it runs in: an `evalConst`'s, else the current
    /// module's.
    fn resolve(rt: &mut Rt<Self>, f: u32) -> lean_rt::interp::R<bool> {
        let work = |rt: &mut Rt<Self>| -> lean_rt::interp::R<bool> {
            if rt.is_absorbing() && rt.host.eval_envs.is_empty() {
                if !rt.host.has_elab() {
                    return Ok(false);
                }
                let resolve_absorbed = |rt: &mut Rt<Self>, id: u32| -> lean_rt::interp::R<bool> {
                    let raw = rt.fns[id as usize].raw_name();
                    if env::is_multi_owner_fun(rt, id, raw) || (id as usize) < rt.fns.imported_len() {
                        return Ok(false);
                    }
                    let Some(decl) = env::unambiguous_build_ir_decl(rt, raw) else {
                        return Ok(false);
                    };
                    let ir_addr = decl.addr();
                    let ir = decl.downcast::<lean_rt::views::IrDecl>().map_err(Trap)?;
                    rt.add_ir_decl(ir);
                    rt.refuse_signature_errors();
                    env::note_code_runs(rt, id, ir_addr);
                    Ok(true)
                };
                if !resolve_absorbed(rt, f)? {
                    return Ok(false);
                }
                let pending = rt.pending_direct_callees(f);
                for g in pending {
                    if !rt.has_pending_direct_callees(f) {
                        break;
                    }
                    if !resolve_absorbed(rt, g)? {
                        rt.revoke_decl_module_for(f);
                        break;
                    }
                }
                return Ok(true);
            }
            let Some(env) = interpreter_environment(rt, f)? else { return Ok(false) };
            let resolve_one = |rt: &mut Rt<Self>, id: u32, env: &env::State, for_pending_direct: bool| -> lean_rt::interp::R<bool> {
                // Pending intra-module direct callees of a precompiled module resolve directly
                // from the owning precompiled module's already-mapped `Section::Ir` when
                // `getModuleIdxFor?` identifies it, avoiding a Lean `findInterpDecl` call per callee
                // while still falling through for local declarations or non-precompiled collisions.
                if for_pending_direct {
                    let raw = rt.fns[id as usize].raw_name();
                    if let Ok(Some(ir)) = env::precompiled_build_ir_decl(rt, env.ref_handle(), raw)
                        && ir.tag() == 0
                    {
                        let ir_addr = ir.addr();
                        let ir = ir.downcast::<lean_rt::views::IrDecl>().map_err(Trap)?;
                        rt.add_ir_decl(ir);
                        rt.refuse_signature_errors();
                        env::note_code_runs(rt, id, ir_addr);
                        env::note_build_decl_resolved(rt, id);
                        return Ok(true);
                    }
                }
                let n = rt.fns[id as usize].name().to_owned();
                let d = rt.call_values(rt.host.fns.find_ir_decl, vec![lean_rt::typed::Value::Obj(env.clone().into_obj()), lean_rt::typed::Value::Obj(n.erase())])?;
                // Code a finished build module imported by this module compiled may be absent from a narrow
                // calling environment's declarations (e.g. an imported initializer's closure).
                let found = !d.borrow().is_scalar();
                let pending_precompiled = rt.has_pending_decl_native(id);
                let (decl, found_addr) = if !found {
                    let raw = rt.fns[id as usize].raw_name();
                    let decl = if pending_precompiled {
                        env::precompiled_build_ir_decl(rt, env.ref_handle(), raw).ok().flatten()
                    } else {
                        None
                    };
                    match decl {
                        Some(decl) => (decl, 0),
                        None => match env::visible_build_ir_decl(rt, raw)
                            .or_else(|| env::visible_dep_ir_decl(rt, id, raw))
                            .or_else(|| env::plugin_ir_decl(rt, raw))
                        {
                            Some(decl) => (decl, 0),
                            None => match env::enclosing_local_ir_decl(rt, raw) {
                                Some(decl) => (decl, decl.addr()),
                                None => return Ok(false),
                            },
                        },
                    }
                } else {
                    let found_decl = d.borrow().field(0).to_owned().persist();
                    let found_addr = found_decl.addr();
                    let decl = if pending_precompiled && found_decl.tag() == 0 {
                        match env::precompiled_build_ir_decl(rt, env.ref_handle(), rt.fns[id as usize].raw_name()) {
                            Ok(Some(ir)) if ir.tag() == 0 => {
                                debug_assert!(
                                    ir_compare::same(found_decl, ir),
                                    "Section::Entries and Section::Ir fdecl differ for {}",
                                    rt.name_of(id)
                                );
                                ir
                            }
                            _ => found_decl,
                        }
                    } else {
                        found_decl
                    };
                    (decl, found_addr)
                };
                let ir = decl.downcast::<lean_rt::views::IrDecl>().map_err(Trap)?;
                rt.add_ir_decl(ir);
                rt.refuse_signature_errors();
                if found || found_addr != 0 {
                    env::note_code_runs(rt, id, found_addr);
                }
                if ir.erase().tag() == 1 { env::note_extern_resolved(rt, id); }
                if (id as usize) < rt.fns.imported_len() {
                    env::note_build_decl_resolved(rt, id);
                }
                Ok(true)
            };
            if !resolve_one(rt, f, &env, false)? {
                return Ok(false);
            }
            // A precompiled build module loaded before its IR declarations were resolved waits to
            // activate until every intra-module direct callee is verified in this environment.
            let pending = rt.pending_direct_callees(f);
            for g in pending {
                if !rt.has_pending_direct_callees(f) {
                    break;
                }
                if !resolve_one(rt, g, &env, true)? {
                    rt.revoke_decl_module_for(f);
                    break;
                }
            }
            Ok(true)
        };
        if rt.host.has_elab() { env::import_work(rt, work) } else { work(rt) }
    }
    #[inline(always)]
    fn ext_tag(rt: &mut Rt<Self>, o: Ref<'_>) -> lean_rt::interp::R<usize> {
        let t = handles::case_tag(rt, o);
        if rt.trace {
            eprintln!("[hook] case {:#x} = {t:?}", o.addr());
        }
        t
    }
    #[inline(always)]
    fn ext_proj<'a>(rt: &mut Rt<Self>, o: Ref<'a>, i: usize) -> lean_rt::interp::R<Ref<'a>> {
        let r = handles::proj(rt, o, i);
        if rt.trace {
            eprintln!("[hook] proj {:#x}.{i} = {:?}", o.addr(), r.as_ref().map(|v| v.addr()));
        }
        r
    }
    #[inline(always)]
    fn ext_sproj(rt: &mut Rt<Self>, o: Ref<'_>, n: usize, off: usize) -> lean_rt::interp::R<u64> {
        handles::sproj(rt, o, n, off)
    }
    #[inline(always)]
    fn ext_expr_flags(rt: &mut Rt<Self>, o: Ref<'_>) -> lean_rt::interp::R<u64> {
        handles::expr_flags(rt, o)
    }
    #[inline(always)]
    fn ext_expr_app(rt: &mut Rt<Self>, f: Obj, a: Obj) -> lean_rt::interp::R<Obj> {
        handles::app(rt, f, a)
    }
    fn ext_expr_app_fn(rt: &mut Rt<Self>, o: Ref<'_>, mdata: bool) -> lean_rt::interp::R<Obj> {
        handles::app_fn(rt, o, mdata)
    }
    fn ext_expr_app_num_args(rt: &mut Rt<Self>, o: Ref<'_>, mdata: bool) -> lean_rt::interp::R<usize> {
        handles::app_spine(rt, o, mdata).map(|(_, n)| n)
    }
}

/// The meta layer of a thread: its runtime, which a pointer to the layer also points to (`Lend::lend` lends the runtime
/// as the layer).
#[repr(transparent)]
#[derive(bytemuck::TransparentWrapper)]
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
}
/// A module's records in the order they were logged (by increasing id), with the id of the latest, or 0.
#[derive(Clone)]
struct RecordLog {
    key: RecordKey,
    last: usize,
    last_by_bucket: [usize; records::RECORD_BUCKET_COUNT],
    entries: im::Vector<std::sync::Arc<Logged>>,
}

impl Default for RecordLog {
    fn default() -> Self {
        Self {
            key: RecordKey::default(),
            last: 0,
            last_by_bucket: [0; records::RECORD_BUCKET_COUNT],
            entries: im::Vector::new(),
        }
    }
}

impl RecordLog {
    fn note_record(&mut self, rec: &crate::record::Record, id: usize) {
        let mut m = records::record_bucket_mask(rec);
        while m != 0 {
            let b = m.trailing_zeros() as usize;
            if id > self.last_by_bucket[b] { self.last_by_bucket[b] = id; }
            m &= m - 1;
        }
    }
}
type Records = im::HashMap<String, RecordLog, rustc_hash::FxBuildHasher>;

/// Persistent extension states and record logs at a native backtracking point. Runtime handles and fresh-name
/// counters remain live when its environment is restored.
pub(in crate::elab) struct EnvironmentCheckpoint {
    records: Records,
    runtime: Option<(env::Checkpoint, Option<(usize, env::State)>)>,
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
        let prev_epoch = env::current_constants_epoch(rt);
        let same = env::checkpoint_extensions_current(&rt.host.exts, &self.view)
            && RECORDS.with(|r| r.borrow().ptr_eq(&self.records));
        let mut saved = if same {
            None
        } else {
            let mut view = self.view.clone();
            env::swap_checkpoint_extensions(&mut rt.host.exts, &mut view);
            let records = RECORDS.with(|r| r.replace(self.records.clone()));
            Some((view, records))
        };
        let live_reads = std::mem::replace(&mut rt.host.exts.live_reads, true);
        let out = f(rt);
        rt.host.exts.live_reads = live_reads;
        if let Some((ref mut view, records)) = saved {
            RECORDS.with(|r| r.replace(records));
            env::swap_checkpoint_extensions(&mut rt.host.exts, view);
        }
        env::select_epoch(rt, prev_epoch);
        out
    }
}

pub(in crate::elab) fn environment_checkpoint<C: Core>() -> EnvironmentCheckpoint {
    let runtime = if !Meta::<C>::loaded() { None } else {
        let mut m = Meta::<C>::enter_alone().expect("a loaded meta layer");
        let core_env = m.rt.host.core_state().map(|cell| {
            let env = cell.borrow().with_value(&m.rt, |st| env::State::of(st.env()));
            (cell.borrow().addr(), env)
        });
        Some((env::checkpoint(&mut m.rt.host.exts), core_env))
    };
    EnvironmentCheckpoint { records: RECORDS.with(|r| r.borrow().clone()), runtime }
}

/// Restore native bindings and the Lean environment, retaining derived lookups when
/// the record roots, extensions and declarations are unchanged.
pub(in crate::elab) fn restore_environment<C: Core>(saved: &EnvironmentCheckpoint, native_changed: bool) {
    let mut entered = if Meta::<C>::loaded() { Meta::<C>::enter_alone() } else { None };
    if !native_changed && RECORDS.with(|r| r.borrow().ptr_eq(&saved.records)) {
        let current = match (&entered, &saved.runtime) {
            (None, _) => true,
            (Some(_), None) => false,
            (Some(m), Some((view, core_env))) => {
                env::checkpoint_is_current(&m.rt.host.exts, view) && match core_env {
                    None => true,
                    Some((addr, env)) => m.rt.host.core_state().is_none_or(|cell| {
                        cell.borrow().addr() != *addr || cell.borrow().with_value(&m.rt, |st| st.env().same(env.ref_handle()))
                    }),
                }
            }
        };
        if current { return; }
    }
    // The records logged since the checkpoint leave the log: those after the latest one it kept, of each module.
    let removed: Vec<std::sync::Arc<Logged>> = RECORDS.with(|r| {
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
    if let Some((_, Some((addr, env)))) = &saved.runtime
        && let Some(cell) = m.rt.host.core_state()
        && cell.borrow().addr() == *addr
    {
        let env = env.ref_handle().to_owned();
        cell.borrow().modify(&mut m.rt, |st| {
            let mut st = st.into_mut();
            st.set_env(env);
            (st.into_obj(), ())
        }).expect("restoring the Core state's environment");
    }
}

/// What is known of the term elaborators that dependencies and the module add for a syntax kind: some have records, or only the
/// module's state has one, as a `local` attribute adds it.
#[derive(Clone, Copy, PartialEq)]
enum AddedElabs {
    None,
    Recorded,
    Local,
}

thread_local! {
    /// The modules a file build's meta layer imports (its dependencies' roots), given before the meta layer loads.
    static IMPORTS: std::cell::RefCell<Option<Vec<String>>> = const { std::cell::RefCell::new(None) };
    /// When `IMPORTS` was expanded to canonical external-layer roots, the target's actual direct dependency roots
    /// and reachable module closure so startup can fall back on cross-module collisions and mask out-of-scope images.
    static DIRECT_IMPORTS: std::cell::RefCell<Option<(Vec<String>, rustc_hash::FxHashSet<String>)>> = const { std::cell::RefCell::new(None) };
    /// The modules whose import closure's images run their initializers when a file build's runtime starts, with the
    /// meta layer's own (`LeapMeta`'s import closure): stock `lean`'s ([`STOCK_STARTUP_ROOTS`]), with `LeapServer` in
    /// the language server. The other images' regular initializers wait for an import that reaches them
    /// (`env::run_initializers`), and their builtin ones never run unless listed under [`PROGRAM_ROOTS`], as stock runs
    /// those of the modules its executable links alone. `None`, in a process that elaborates no module of its own:
    /// every image's.
    static STARTUP_ROOTS: std::cell::RefCell<Option<Vec<String>>> = const { std::cell::RefCell::new(None) };
    /// For `--run-main`, the program's static import roots: their closure gets IR symbol precedence in `load_rt` and
    /// their images outside [`STARTUP_ROOTS`] and `LeapMeta` defer both `[builtin_init]` and `[init]` initializers to
    /// the forked program process (`MetaHost::program_inits`).
    static PROGRAM_ROOTS: std::cell::RefCell<Option<Vec<String>>> = const { std::cell::RefCell::new(None) };
    /// Whether this process runs a program (`--run-main`).
    static RUNNING_PROGRAM: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// The file build's own modules, excluded from stock image extension entries even when loaded by `LeapMeta`.
    static BUILD_MODULES: std::cell::RefCell<crate::shared::Shared<rustc_hash::FxHashSet<String>>> = std::cell::RefCell::new(Default::default());
    /// The toolchain our stack built ([`toolchain_set`]), once read.
    static TOOLCHAIN: std::cell::OnceCell<Option<std::rc::Rc<FxHashMap<String, DependencyImage>>>> = const { std::cell::OnceCell::new() };
    /// Its modules' renames of stock's auxiliary declarations to their own ([`toolchain_set`]): the module, stock's
    /// name and ours.
    static TOOLCHAIN_RENAMES: std::cell::RefCell<Vec<(String, serde_json::Value, serde_json::Value)>> = const { std::cell::RefCell::new(Vec::new()) };
    /// The modules the build's dependency set built, by module, whose images are made from their artifacts
    /// ([`artifact_image_with`]).
    static DEPENDENCY_IMAGES: std::cell::RefCell<crate::shared::Shared<rustc_hash::FxHashMap<String, DependencyImage>>> = std::cell::RefCell::new(Default::default());
    /// The records of a file build's own modules whose entries the module states of extensions take (simp sets,
    /// `grind`, `ext`, …), by module, in the order the modules added them.
    static RECORD_REVISION: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// The meta layer's current constants epoch, which the records logged now are taken at.
    static LOG_EPOCH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static RECORDS: std::cell::RefCell<Records> = std::cell::RefCell::new(Records::default());
    /// The syntax kinds with a `[term_elab]` of a dependency outside Lean's core or of a module of the build: those
    /// whose elaborators run before the builtin one (`elabUsingElabFns`, the latest first).
    static TERM_ELAB_KINDS: std::cell::RefCell<std::sync::Arc<rustc_hash::FxHashSet<String>>> = std::cell::RefCell::new(Default::default());
    /// Whether `TERM_ELAB_KINDS` has already been populated from the loaded meta layer's `terms` table (or installed by a realization snapshot).
    static TERM_ELAB_KINDS_READY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// `TERM_ELAB_KINDS`'s answers by kind, until the set changes.
    static TERM_ELAB_KIND_CACHE: std::cell::RefCell<rustc_hash::FxHashMap<crate::name::Name, AddedElabs>> = std::cell::RefCell::new(Default::default());
}

/// Note a record of the current module's: a `[term_elab]` entry's syntax kind, whose elaborators run before the
/// builtin one.
pub fn note_record(names: &crate::name::Names, r: &crate::record::Record) {
    if let crate::record::Record::TermElab { name, .. } = r {
        let k = crate::record::name_json(names, *name);
        let kind = k.as_array().expect("a name").iter().map(|c| c.as_str().map_or_else(|| c.to_string(), |s| s.to_string())).collect::<Vec<_>>().join(".");
        if TERM_ELAB_KINDS.with(|t| std::sync::Arc::make_mut(&mut t.borrow_mut()).insert(kind)) {
            TERM_ELAB_KIND_CACHE.with(|c| c.borrow_mut().clear());
        }
    }
}

/// A record Lean code made, with its entries of the extensions whose module states take the module's records
/// (`LeapMeta.newRecords`), or a `defaultInstanceExtension` state view from a direct `setState`.
enum LeanRecord {
    Entry {
        record: String,
        entries: Obj<lean_rt::view::Array<Any>>,
    },
    DefaultInstances {
        view: std::sync::Arc<crate::info::DefaultInstanceView>,
        carry: Option<(usize, env::State)>,
    },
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
fn push_record(module: String, rec: &crate::record::Record, layer: crate::record::RecordLayer) -> std::sync::Arc<Logged> {
    RECORDS.with(|r| {
        let mut records = r.borrow_mut();
        let log = records.entry(module).or_default();
        let revision = RECORD_REVISION.get() + 1;
        RECORD_REVISION.set(revision);
        let entry = std::sync::Arc::new(Logged {
            id: revision as u64, record: rec.clone(), layer, epoch: LOG_EPOCH.get(),
        });
        log.entries.push_back(entry.clone());
        log.key = RecordKey { count: log.entries.len(), revision };
        log.last = revision;
        log.note_record(rec, revision);
        entry
    })
}

/// Forget the records of module `module` taken in the layers `dropped`: those removed.
fn drop_logged(module: &str, dropped: &impl Fn(crate::record::RecordLayer) -> bool) -> Vec<std::sync::Arc<Logged>> {
    RECORDS.with(|r| {
        let mut records = r.borrow_mut();
        let Some(log) = records.get_mut(module).filter(|log| log.entries.iter().any(|l| dropped(l.layer))) else { return Vec::new() };
        let kept: im::Vector<_> = log.entries.iter().filter(|l| !dropped(l.layer)).cloned().collect();
        let removed: Vec<_> = log.entries.iter().filter(|l| dropped(l.layer)).cloned().collect();
        let revision = RECORD_REVISION.get() + 1;
        RECORD_REVISION.set(revision);
        let last = kept.last().map_or(0, |l| l.id as usize);
        let mut next = RecordLog { key: RecordKey { count: kept.len(), revision }, last, last_by_bucket: [0; records::RECORD_BUCKET_COUNT], entries: kept };
        for l in &next.entries {
            let mut m = records::record_bucket_mask(&l.record);
            let id = l.id as usize;
            while m != 0 {
                let b = m.trailing_zeros() as usize;
                if id > next.last_by_bucket[b] { next.last_by_bucket[b] = id; }
                m &= m - 1;
            }
        }
        *log = next;
        removed
    })
}

/// Restore the logged records of the layers the selected environment sees again.
fn resume_logged(module: &str, restored: &[std::sync::Arc<Logged>]) {
    if restored.is_empty() { return; }
    RECORDS.with(|r| {
        let mut records = r.borrow_mut();
        let log = records.get_mut(module).expect("a module with retained records");
        for record in restored {
            if let Err(index) = log.entries.binary_search_by(|r| r.id.cmp(&record.id)) {
                log.entries.insert(index, record.clone());
                log.note_record(&record.record, record.id as usize);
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
            *log = RecordLog { key: RecordKey { count: 0, revision }, last: 0, last_by_bucket: [0; records::RECORD_BUCKET_COUNT], entries: im::Vector::new() };
        }
    });
}

/// Take up what Lean code changed in the extensions of the environment it ran in, from `env0_root` to `env1` (borrowed):
/// the records of the extensions the engine takes up as records, its own from now on (`newRecords`, which reads the
/// entries `env0_root` had), and the states of the others, carried as the module's (`env::carry`).
fn take_up_environment<C: Core>(rt: &mut Rt<MetaHost<C>>, env0_root: &env::State, env1: Ref<'_>, harvest_parser: Option<(usize, usize)>) -> Result<Vec<LeanRecord>, String> {
    let checked = env::Env::of(env1).map_err(|lean_rt::interp::Trap(t)| t)?;
    env::carry_forwarded_header(rt, checked);
    let env1_held = env::State::of(env1);
    let tr = |Trap(t)| format!("meta layer: {t}");
    let changed = env::changed_extensions(rt, env0_root.ref_handle(), checked).map_err(tr)?;
    let plain = env::changed_plain_extensions(rt, env0_root.ref_handle(), checked).map_err(tr)?;
    if changed.is_empty() && plain.is_empty() {
        return Ok(Vec::new());
    }
    let mut taken = Vec::new();
    let mut rest = Vec::new();
    // `namespacesExt` has `asyncMode := .local` and `replay? := none`: additions inside a forked
    // proof or realization stay local (carried for later steps in the same branch/realization,
    // then restored on exit) and are neither exported nor visible outside.
    let keep_namespaces_local = rt.elab().async_proof.is_some() || !rt.elab().realizing.is_empty();
    for c in changed {
        if record_extension(rt, &c.0).map_err(tr)? && !(keep_namespaces_local && c.0 == env::NAMESPACES_EXT) {
            taken.push(c)
        } else {
            rest.push(c)
        }
    }
    // An extension the Lean code changed keeps the state it made, the module's from now on (its importers take
    // the entries it exports), and so does one without a persistent part; except one whose module states take
    // the module's records (`env::catch_up`), whose entries come back that way. Those with records give the
    // native elaborator theirs first (`newRecords`, which reads the entries `env0` had).
    let hints = taken.iter().any(|(n, _, _)| n == overlay::UNIFICATION_HINT_EXTENSION);
    let instances = taken.iter().any(|(n, _, _)| n == instances::EXTENSION);
    let mut replayed = Vec::new();
    let mut carried: Vec<usize> = rest.iter().map(|c| c.2).chain(plain).collect();
    if file_build() {
        for c in &taken {
            if env::decoded(rt, &c.0).map_err(tr)? { replayed.push((c.0.clone(), c.2)); } else { carried.push(c.2); }
        }
    }
    taken.extend(rest.iter().filter(|c| KEPT_RECORDED_EXTENSIONS.contains(&c.0.as_str())).cloned());
    let out = if taken.is_empty() {
        None
    } else {
        Some(new_records(rt, env0_root, env1, &taken).map_err(tr)?)
    };
    // A local attribute changes the scoped state without producing a persistent entry. No
    // record will replay that change. Keep the state until the corresponding scope pops.
    let mut registered_hints = 0;
    let mut registered_instances = 0;
    let mut registered_default_instances = 0;
    if let Some(out) = &out {
        for record in out.borrow().iter() {
            for entry in record.snd().iter() {
                let ext = lean_rt::name::to_string(entry.field(0).downcast::<lean_rt::views::Name>().map_err(|e| format!("meta layer: {e}"))?);
                replayed.retain(|(name, _)| *name != ext);
                registered_hints += usize::from(ext == overlay::UNIFICATION_HINT_EXTENSION);
                registered_instances += usize::from(ext == instances::EXTENSION);
                registered_default_instances += usize::from(ext == env::DEFAULT_INSTANCE_EXT);
            }
        }
    }
    let mut recs = out.as_ref().map_or_else(Vec::new, lean_records);
    if let Some(&(_, _, di_idx)) = taken.iter().find(|(n, _, _)| n == env::DEFAULT_INSTANCE_EXT)
        && let Some((mut expected, after)) = env::default_instance_views_diff(rt, env0_root.ref_handle(), env1_held.ref_handle()).map_err(tr)?
    {
        if registered_default_instances > 0 {
            let names = &mut rt.elab().m.st().names;
            for r in &recs {
                let LeanRecord::Entry { record, .. } = r else { continue };
                if !record.contains("\"defaultInstance\"") { continue; }
                if let Ok(crate::record::Record::DefaultInstance { name, class, priority }) =
                    crate::record::Record::from_json(names, &crate::json::J::parse(record))
                {
                    expected.push(class, name, priority);
                }
            }
        }
        if expected != after {
            let carry = if registered_default_instances == 0 {
                if !replayed.iter().any(|(_, idx)| *idx == di_idx) && !carried.contains(&di_idx) {
                    carried.push(di_idx);
                }
                None
            } else {
                env::snapshot_extension_state(rt, checked, di_idx).map_err(tr)?.map(|s| (di_idx, s))
            };
            recs.push(LeanRecord::DefaultInstances { view: std::sync::Arc::new(after), carry });
        }
    }
    if hints {
        let views = overlay::hint_scope_views(rt, env0_root.ref_handle(), env1_held.ref_handle()).map_err(tr)?;
        let e = rt.elab();
        let after = e.m.info().unification_hints.entries.len() + registered_hints;
        let depth = e.command.scopes.len();
        for (i, view) in views {
            let scope = if i == depth { &mut e.command.scope } else if let Some(outer) = e.command.scopes.get_mut(i) {
                &mut outer.saved
            } else {
                continue;
            };
            scope.unification_hint_scope = super::local_entries::LocalEntries::of_module(vec![crate::info::UnificationHintScope {
                after, action: crate::info::UnificationHintAction::View(std::sync::Arc::new(view)),
            }]);
        }
        e.m.set_unification_hint_scope(e.command.scope.unification_hint_scope.shared());
    }
    if instances {
        use crate::info::{InstanceScopeAction, InstanceScopeEvent};
        let changes = instances::scope_changes(rt, env0_root.ref_handle(), env1_held.ref_handle()).map_err(tr)?;
        let e = rt.elab();
        let after = e.m.info().instance_record_count() + registered_instances;
        let depth = e.command.scopes.len();
        for (i, change) in changes {
            let scope = if i == depth { &mut e.command.scope } else if let Some(outer) = e.command.scopes.get_mut(i) {
                &mut outer.saved
            } else {
                continue;
            };
            // Taken up with the command's environment, as the unification hint views are: the module's.
            scope.instance_scope.push(InstanceScopeEvent {
                after, action: InstanceScopeAction::View(std::sync::Arc::new(change)),
            }, crate::record::MODULE_LAYER);
        }
    }
    if let Some((parser_before, applied_before)) = harvest_parser {
        // The entries the command's nested native commands applied, which every command enclosing it finds again in
        // its own environment: kept for those, and gone with the outermost.
        let applied = rt.host.applied_parser_effects[applied_before..].to_vec();
        if rt.host.lean_commands == 0 {
            rt.host.applied_parser_effects.clear();
        }
        if !rt.host.forwarding_parser_entries
            && let Some(&(_, _, parser_idx)) = rest.iter().find(|(n, _, _)| n == "Lean.Parser.parserExtension")
        {
            let mut added = env::added_parser_entries(rt, env0_root.ref_handle(), checked, parser_idx).map_err(tr)?;
            // `Frontend::register` expands an `Entry::Parser` into its tokens and kinds; omit those already emitted alongside one.
            if added.iter().any(|(e, _)| matches!(e, crate::parse::state::Entry::Parser { .. })) {
                added.retain(|(e, _)| !matches!(e, crate::parse::state::Entry::Token(_) | crate::parse::state::Entry::Kind(_)));
            }
            for (pe, pk) in applied {
                added.retain(|(ae, ak)| *ae != pe || *ak != pk);
            }
            let e = rt.elab();
            for effect in e.effects.parser.get(parser_before..).unwrap_or_default() {
                if let super::command::ParserEffect::Register(pe, pk, _) = effect {
                    added.retain(|(ae, ak)| ae != pe || ak != pk);
                }
            }
            if !added.is_empty() {
                let layer = e.m.local_entry_layer();
                for (entry, kind) in added {
                    e.effects.parser.push(super::command::ParserEffect::Register(entry, kind, layer));
                }
            }
        }
    }
    // So does a local simp attribute: its entries are the native elaborator's local ones of the current scope.
    overlay::take_up_local_simp(rt, env0_root.ref_handle(), env1_held.ref_handle()).map_err(tr)?;
    carried.extend(replayed.into_iter().map(|(_, idx)| idx));
    env::carry(rt, checked, &carried).map_err(tr)?;
    Ok(recs)
}

fn extra_mod_uses_name<C: Core>(rt: &mut Rt<MetaHost<C>>) -> lean_rt::interp::R<String> {
    Ok(lean_rt::name::to_string(lean_rt::calls::extra_mod_uses_name(rt)?.borrow()))
}

/// Dependency recording uses the same environment that Lean code would read at this point.
fn extra_mod_uses_environment<C: Core>(rt: &mut Rt<MetaHost<C>>) -> lean_rt::interp::R<env::State> {
    let caller = match &rt.host.message_scope {
        Some(messages::Caller::Core(state)) => Some(state.clone()),
        _ => rt.host.core_state(),
    };
    if let Some(state) = caller {
        return Ok(state.borrow().with_value(rt, |st| env::State::of(st.env())));
    }
    let module = rt.elab().module;
    env::environment(rt, module)
}

fn extra_mod_uses_in<C: Core>(rt: &mut Rt<MetaHost<C>>, env: env::State) -> lean_rt::interp::R<Vec<(crate::name::Name, bool, bool)>> {
    let out = lean_rt::calls::extra_mod_uses_in(rt, env.into_obj())?;
    Ok(module_uses(rt, out.borrow(), usize::MAX))
}

/// The checked list is newest first. A proof only needs its own
/// additions, without walking the shared tail from the command prefix.
fn module_uses<C: Core>(
    rt: &mut Rt<MetaHost<C>>, entries: Ref<'_, lean_rt::view::List<lean_rt::views::ExtraModUse>>, limit: usize,
) -> Vec<super::command_state::ModUse> {
    entries.iter().take(limit).map(|e| {
        (syntax::native_name_ref(&mut rt.host, e.module()), e.is_exported(), e.is_meta())
    }).collect()
}

/// The extra module uses `out` lists: each module with its `isExported` and `isMeta` flags.
fn extra_mod_use_triples<C: Core>(rt: &mut Rt<MetaHost<C>>, out: Ref<'_, lean_rt::view::Array<lean_rt::view::Prod<lean_rt::views::Name, lean_rt::view::Prod<Any, Any>>>>) -> Vec<(crate::name::Name, bool, bool)> {
    out.iter().map(|e| {
        let flags = e.snd();
        (syntax::native_name_ref(&mut rt.host, e.fst()), flags.fst().obj_tag() != 0, flags.snd().obj_tag() != 0)
    }).collect()
}

/// The records (`Leap.newRecords`'s array, owned) of what Lean code changed from `env0_root` to `env1` (borrowed)
/// in the extensions `taken`, besides those of the records logged since the command began.
pub(super) fn new_records<C: Core>(rt: &mut Rt<MetaHost<C>>, env0_root: &env::State, env1: Ref<'_>, taken: &[(String, env::State, usize)]) -> lean_rt::interp::R<Obj<NewRecords>> {
    let mut ns_ext_name: Option<Obj<lean_rt::views::Name>> = None;
    let mut names = Vec::with_capacity(taken.len());
    let mut wanted_mask = 0u64;
    for (name, o, _) in taken {
        let obj = o.clone().into_obj().downcast::<lean_rt::views::Name>().map_err(Trap)?;
        if name == env::NAMESPACES_EXT {
            ns_ext_name = Some(obj);
        } else {
            wanted_mask |= 1u64 << records::ext_record_bucket(name);
            names.push(obj);
        }
    }
    let mut pairs: Vec<Obj<lean_rt::view::Prod<lean_rt::view::Str, lean_rt::view::Array<Any>>>> = Vec::new();
    if !names.is_empty() {
        let names: Obj<lean_rt::view::Array<lean_rt::views::Name>> = Obj::array_of(names.into_iter());
        let since = rt.elab().command_records;
        let (recent, held) = env::recent_entries(rt, since, env0_root, env::Env::of(env1)?, wanted_mask)?;
        let recent = recent.into_obj().downcast().map_err(Trap)?;
        let held = held.into_obj().downcast().map_err(Trap)?;
        let out = lean_rt::calls::new_records(rt, env0_root.clone().into_obj(), env1.to_owned(), names, recent, held, lean_rt::typed::Erased)?;
        let out = io_value(rt, out, "the records of Lean code's changes")?;
        if ns_ext_name.is_none() {
            return Ok(out);
        }
        pairs.extend(out.borrow().iter().map(|p| p.to_owned()));
    }
    if let Some(ext_name) = ns_ext_name {
        let added = env::added_namespaces(rt, env0_root, env1)?;
        for ns in added {
            let native = syntax::native_name_ref(&mut rt.host, ns.borrow());
            let json = serde_json::json!({ "namespace": crate::record::name_json(&rt.elab().m.st_ref().names, native) }).to_string();
            // `Leap.RecordEntry`: tag 0 (`ext`, `entry`).
            let entry = Obj::ctor(0, [ext_name.clone().erase(), ns.erase()], 0);
            let entries = Obj::array_of(std::iter::once(entry));
            pairs.push(Obj::pair(Obj::<lean_rt::view::Str>::string_of(&json), entries));
        }
    }
    Ok(Obj::array_of(pairs.into_iter()))
}

/// What `Leap.newRecords` gives: each record's name with the entries it holds.
type NewRecords = lean_rt::view::Array<lean_rt::view::Prod<lean_rt::view::Str, lean_rt::view::Array<Any>>>;

/// The records of `newRecords`' array `arr`.
fn lean_records(arr: &Obj<NewRecords>) -> Vec<LeanRecord> {
    arr.borrow().iter().map(|pair| {
        LeanRecord::Entry { record: pair.fst().as_str().to_owned(), entries: pair.snd().to_owned() }
    }).collect()
}

/// Lean code with the state reference `state_ref` (a `Core.State`'s or a `Command.State`'s) hands control to native
/// work: the records of the entries it added to the module's environment that the module has not taken are the
/// module's from now on, before the work's own, as Lean's environment has them before the entries the work adds. They
/// are in a layer of their own at a new constants epoch of the caller's environment (`layers::leave_into`), which
/// they leave with when Lean code goes back to an earlier environment; its frame's take-up finds them logged.
pub(super) fn take_up_before_native<C: Core, S: env::EnvState>(rt: &mut Rt<MetaHost<C>>, state: Ref<'_, lean_rt::view::StRef<S>>) -> lean_rt::interp::R<()> {
    if !file_build() || !rt.host.realizing.is_empty() || rt.host.exts.live_reads { return Ok(()); }
    let env = S::env_of(state.get_owned().borrow()).to_owned();
    let env = env.borrow();
    let caller = env::Env::of(env)?;
    if !caller.engine() { return Ok(()); }
    // The module's environment has what the caller's sees: another branch can have the caller's entries in a record.
    env::select_constants_epoch(rt, caller);
    layers::select_environment(rt, caller.epoch(), layers::Selection::After(0)).map_err(Trap)?;
    let module = rt.elab().module;
    let env0 = env::environment(rt, module)?;
    if env.same(env0.ref_handle()) { return Ok(()); }
    let mut taken = Vec::new();
    let keep_namespaces_local = rt.elab().async_proof.is_some() || !rt.elab().realizing.is_empty();
    for c in env::changed_extensions(rt, env0.ref_handle(), env::Env::of(env)?)? {
        if keep_namespaces_local && c.0 == env::NAMESPACES_EXT { continue; }
        if record_extension(rt, &c.0)? || KEPT_RECORDED_EXTENSIONS.contains(&c.0.as_str()) { taken.push(c); }
    }
    if taken.is_empty() { return Ok(()); }
    let versions = env::synced_versions(rt, env::Env::of(env)?)?;
    let out = new_records(rt, &env0, env, &taken)?;
    if out.borrow().is_empty() { return Ok(()); }
    let layer = layers::enter(rt);
    let before = record_revision();
    let taken_up = rt.elab().take_records(lean_records(&out));
    env::hold_logged(rt, &versions, before);
    let left = layers::leave_into(rt, layer, state);
    taken_up.map_err(|x| Trap(format!("meta layer: Lean code's records before native work: {x:?}")))?;
    left
}

/// What a Lean command run gives (`Leap.runCommand`): `none` when its elaborator rejects the syntax, else the
/// environment it leaves, the next macro scope, its info trees and the scopes it changed.
type CommandOut = lean_rt::view::Opt<lean_rt::view::Prod<Any, lean_rt::view::Prod<lean_rt::view::Nat, lean_rt::view::Prod<super::hygiene::ContextNames, lean_rt::view::Prod<lean_rt::view::Array<lean_rt::views::InfoTree>, lean_rt::view::Opt<lean_rt::view::List<lean_rt::views::CommandScope>>>>>>>;

/// A parser entry a forwarded command declared (`Leap.parserEntriesCommand`'s): its scope kind (global, scoped,
/// local), the scope's namespace and the `ParserExtension.OLeanEntry`.
type ForwardedParserEntry = lean_rt::view::Prod<lean_rt::view::Nat, lean_rt::view::Prod<lean_rt::views::Name, lean_rt::views::ParserOLeanEntry>>;

/// A Lean elaborator of a tactic's configuration (`Leap.decideConfig`, `Leap.omegaConfig`, …): its syntax, the goals
/// and whether the tactic recovers from errors.
type TacticConfig<C, T> = fn(&mut Rt<MetaHost<C>>, Obj<lean_rt::views::FrameSpec>, Obj<lean_rt::views::Syntax>, Obj<lean_rt::view::List<lean_rt::views::Name>>, bool, lean_rt::typed::Erased)
    -> lean_rt::interp::R<Obj<lean_rt::view::IoResult<lean_rt::views::FrameOut<T>>>>;

/// The builtin `do` element elaborators' table (`Leap.DoBuiltinTable`): by syntax kind, its entries.
type DoBuiltins = lean_rt::views::SMap<lean_rt::views::Name, lean_rt::view::List<lean_rt::views::KeyedAttributeEntry<Any>>>;

/// A macro's result: its expansion or the exception it threw, with the `MacroM` state it leaves.
type MacroResult = lean_rt::views::StateResult<lean_rt::views::MacroException, lean_rt::views::MacroState, lean_rt::views::Syntax>;

/// A Lean renderer of a term (`Leap.hintTerm`, `Leap.diagnosticTerm`).
type TermRenderer<C> = fn(&mut Rt<MetaHost<C>>, Obj<lean_rt::views::FrameSpec>, Obj<lean_rt::views::Expr>, lean_rt::typed::Erased)
    -> lean_rt::interp::R<Obj<lean_rt::view::IoResult<lean_rt::views::FrameOut<lean_rt::view::Str>>>>;

/// The closure of runtime function `f` applied to `fixed`, owned, using the boxed consuming ABI.
pub(super) fn partial<C: Core>(rt: &mut Rt<MetaHost<C>>, f: u32, fixed: Vec<Obj>) -> lean_rt::interp::R<Obj> {
    let f = boxed_function(rt, f)?;
    let arity = rt.arity(f).ok_or_else(|| Trap(format!("{} has a declaration", rt.name_of(f))))?;
    Ok(Obj::closure_of(f, arity, fixed))
}

/// The value of `IO` result `out`, or a trap with its error, which building `what` threw.
pub(super) fn io_value<C: Core, T>(rt: &mut Rt<MetaHost<C>>, out: Obj<lean_rt::view::IoResult<T>>, what: &str) -> lean_rt::interp::R<Obj<T>> {
    out.into_result().or_else(|e| env::io_error_trap(rt, e.into_raw(), what))
}

/// Whether the engine takes up extension `name`'s entries as records (`LeapMeta.recordExtensions`).
fn record_extension<C: Core>(rt: &mut Rt<MetaHost<C>>, name: &str) -> lean_rt::interp::R<bool> {
    if rt.host.record_exts.is_none() {
        let out = lean_rt::calls::record_extensions(rt, lean_rt::typed::Erased)?;
        let arr = io_value(rt, out, "the recorded extensions")?;
        rt.host.record_exts = Some(arr.borrow().iter().map(lean_rt::name::to_string).collect());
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

/// The revision that logged the latest record in `module`'s log targeting bucket `bucket`, or 0.
fn last_record_for_bucket(module: &str, bucket: u8) -> usize {
    RECORDS.with(|r| r.borrow().get(module).map_or(0, |log| log.last_by_bucket[bucket as usize]))
}

/// The records of `module` logged after revision `revision` that its log still holds, in order: a slice sharing the
/// log's nodes.
fn records_after(module: &str, revision: usize) -> im::Vector<std::sync::Arc<Logged>> {
    RECORDS.with(|r| r.borrow().get(module).filter(|log| log.last > revision).map(|log| {
        let from = log.entries.binary_search_by(|l| (l.id as usize).cmp(&revision)).map_or_else(|k| k, |k| k + 1);
        log.entries.skip(from)
    }).unwrap_or_default())
}

/// The records `log_record` kept of `module`, from the `from`-th on: a slice sharing the log's nodes.
fn records_of(module: &str, from: usize) -> im::Vector<std::sync::Arc<Logged>> {
    RECORDS.with(|r| r.borrow().get(module).filter(|v| from < v.entries.len()).map(|v| v.entries.skip(from)).unwrap_or_default())
}

/// The builtin entries of the `KeyedDeclsAttribute` constant `attr` (`[builtin_tactic]`, `[builtin_macro]`), which
/// its `[builtin_init]` initializers put in its `tableRef`, an `SMap` (a `Std.HashMap` stage, then a
/// `PersistentHashMap`) from syntax kind to a list of `AttributeEntry { key, declName; value }`: the syntax kind and
/// the declaration.
fn builtin_entries<H: Host>(rt: &mut Rt<H>, attr: Obj<lean_rt::views::KeyedDeclsAttribute<Any>>) -> Vec<(NameKey, u32)> {
    let table = attr.borrow().table_ref().get_owned();
    let table = table.borrow();
    let mut kvs = simp::hashmap_entries(table.field1());
    phm::phm_all(table.field2(), &mut kvs);
    let mut out = Vec::new();
    for (k, l) in kvs {
        // The table's names are the attribute's, which its `[builtin_init]` keeps for the run.
        let key = NameKey::of(k);
        for e in l.iter() {
            out.push((key.clone(), rt.fun_id_of(e.to_o_lean_entry().decl_name())));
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
    Macros = 0,
    Commands = 1,
    Terms = 2,
    Tactics = 3,
}

/// Lazily loaded keyed elaborator table slot; `Taken` distinguishes an in-flight borrow from `Unloaded`.
enum KeyedTable {
    Unloaded,
    Taken,
    Ready(NameMap<Vec<Entry>>),
}

/// An attribute the dependencies register.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AttrKind {
    /// Lean's `mkSimpAttr` for the corresponding simp set.
    Simp,
    Other,
}

/// Stock's refusal of an inductive declaration (`Elab::inductive_term_refusal`).
pub(super) enum InductRefusal {
    /// The kind of the kernel's exception for a declaration's term (`declHasMVars`, 3, or `declHasFVars`, 4), the
    /// declaration and the term.
    Term(usize, Name, crate::expr::Expr),
    /// `Kernel.Exception.other`'s message.
    Other(String),
}

/// The first constant in `e` whose name satisfies `p`, in the order stock's `for_each` visits subterms (a function
/// before its argument, a binder's domain before its body, a `let`'s type, value and body); with `proj`, a
/// projection's structure name counts as a constant.
fn first_named(st: &crate::env::Store, e: crate::expr::Expr, proj: bool, p: impl Fn(Name) -> bool) -> Option<Name> {
    use crate::expr::E;
    let mut todo = vec![e];
    let mut seen = rustc_hash::FxHashSet::default();
    while let Some(e) = todo.pop() {
        if !seen.insert(e) {
            continue;
        }
        match st.get(e) {
            E::Const(n, _) if p(n) => return Some(n),
            E::Proj(n, _, _) if proj && p(n) => return Some(n),
            E::Proj(_, _, a) | E::MData(_, a) => todo.push(a),
            E::App(f, a) => todo.extend([a, f]),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([b, t]),
            E::Let(_, t, v, b, _) => todo.extend([b, v, t]),
            _ => {}
        }
    }
    None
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
    value: Obj,
    pub(crate) name: String,
}

impl std::fmt::Debug for InternalException {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str(&self.name) }
}

/// The entries of a `KeyedDeclsAttribute` (a `ScopedEnvExtension` of `OLeanEntry { key, declName }`:
/// `Entry.global e` or `Entry.scoped ns e`), over all modules in import order: the declaration, and the
/// namespace a scoped one needs active.
fn keyed_entries<H: Host>(rt: &mut Rt<H>, im: &Images, ext: &str) -> NameMap<Vec<Entry>> {
    use lean_rt::views::{KeyedOLeanEntry, ScopedEntry, ScopedEntryView};
    let mut t: NameMap<Vec<Entry>> = NameMap::default();
    let mut ns_cache: FxHashMap<NameRef<'_>, String> = FxHashMap::default();
    for (i, [public, private]) in im.extension_entries_as::<ScopedEntry<KeyedOLeanEntry>>(ext).unwrap_or_else(|e| panic!("{e}")) {
        let Some(private) = private else { continue };
        if private.len() == 0 { continue; }
        let all_exported = public.is_some_and(|p| p.erase().same(private.erase()));
        let none_exported = public.is_none_or(|p| p.len() == 0);
        let exported: rustc_hash::FxHashSet<(NameRef<'_>, NameRef<'_>)> = if all_exported || none_exported {
            Default::default()
        } else {
            public.unwrap().iter().map(|e| {
                let a = match e.view() {
                    ScopedEntryView::Global(g) => g.field0(),
                    ScopedEntryView::Scoped(s) => s.field1(),
                };
                (NameRef(a.key()), NameRef(a.decl_name()))
            }).collect()
        };
        for e in private.iter() {
            let (ns, a) = match e.view() {
                ScopedEntryView::Global(g) => (None, g.field0()),
                ScopedEntryView::Scoped(s) => {
                    let ns_name = s.field0();
                    let ns_str = ns_cache.entry(NameRef(ns_name)).or_insert_with(|| ns_name.to_string()).clone();
                    (Some(ns_str), s.field1())
                }
            };
            let f = rt.fun_id_of(a.decl_name());
            let x = all_exported || (!none_exported && exported.contains(&(NameRef(a.key()), NameRef(a.decl_name()))));
            match t.get_mut(&NameRef(a.key())) {
                Some(es) => es.push((f, ns, i, x)),
                None => { t.insert(NameKey::of(a.key()), vec![(f, ns, i, x)]); }
            }
        }
    }
    t
}

fn populate_keyed_table_inner<C: Core>(rt: &mut Rt<MetaHost<C>>, which: Table) -> NameMap<Vec<Entry>> {
    let ext = match which {
        Table::Macros => "Lean.Elab.macroAttribute",
        Table::Tactics => "Lean.Elab.Tactic.tacticElabAttribute",
        Table::Commands => "Lean.Elab.Command.commandElabAttribute",
        Table::Terms => "Lean.Elab.Term.termElabAttribute",
    };
    let im = std::mem::replace(&mut rt.host.im, Images::new(Vec::new()));
    let mut table = keyed_entries(rt, &im, ext);
    rt.host.im = im;
    if matches!(which, Table::Terms) {
        TERM_ELAB_KINDS.with(|t| {
            let core = &rt.host.core_modules;
            std::sync::Arc::make_mut(&mut t.borrow_mut()).extend(
                table
                    .iter()
                    .filter(|(_, es)| es.iter().any(|e| e.2 != usize::MAX && !core.contains(&e.2)))
                    .map(|(k, _)| name_string(k.name())),
            );
        });
        TERM_ELAB_KIND_CACHE.with(|c| c.borrow_mut().clear());
        TERM_ELAB_KINDS_READY.set(true);
    }
    let attr = rt.host.keyed_attrs[which as usize].clone().expect("a builtin elaborator attribute");
    let es = builtin_entries(rt, attr);
    // Lean's table lists entries added later first, the builtin ones last; ours is in the opposite order.
    for (k, f) in es {
        let v = table.entry(k).or_default();
        if !v.iter().any(|&(g, _, _, _)| g == f) {
            v.insert(0, (f, None, usize::MAX, true));
        }
    }
    table
}

fn populate_keyed_table<C: Core>(rt: &mut Rt<MetaHost<C>>, which: Table, in_elab: bool) -> NameMap<Vec<Entry>> {
    if in_elab {
        env::import_work(rt, |rt| populate_keyed_table_inner(rt, which))
    } else {
        populate_keyed_table_inner(rt, which)
    }
}

fn keyed_table_slot<C: Core>(host: &mut MetaHost<C>, which: Table) -> &mut KeyedTable {
    match which {
        Table::Macros => &mut host.macros,
        Table::Tactics => &mut host.tactics,
        Table::Commands => &mut host.commands,
        Table::Terms => &mut host.terms,
    }
}

pub(super) fn take_keyed_table<C: Core>(rt: &mut Rt<MetaHost<C>>, which: Table) -> NameMap<Vec<Entry>> {
    match std::mem::replace(keyed_table_slot(&mut rt.host, which), KeyedTable::Taken) {
        KeyedTable::Ready(table) => table,
        KeyedTable::Unloaded => populate_keyed_table(rt, which, true),
        KeyedTable::Taken => {
            debug_assert!(false, "nested take_keyed_table on already-taken table");
            NameMap::default()
        }
    }
}

pub(super) fn put_keyed_table<C: Core>(rt: &mut Rt<MetaHost<C>>, which: Table, table: NameMap<Vec<Entry>>) {
    *keyed_table_slot(&mut rt.host, which) = KeyedTable::Ready(table);
}

fn ensure_keyed_table<C: Core>(rt: &mut Rt<MetaHost<C>>, which: Table, in_elab: bool) {
    if matches!(keyed_table_slot(&mut rt.host, which), KeyedTable::Unloaded) {
        let table = populate_keyed_table(rt, which, in_elab);
        put_keyed_table(rt, which, table);
    }
}

pub(super) fn ensure_term_elab_kinds<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    if !TERM_ELAB_KINDS_READY.get() {
        ensure_keyed_table(rt, Table::Terms, true);
    }
}

fn ensure_all_keyed_tables<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    for which in [Table::Macros, Table::Tactics, Table::Commands, Table::Terms] {
        ensure_keyed_table(rt, which, false);
    }
}

/// Drop cached keyed elaborator tables after initializers run so newly registered builtin entries are re-read.
pub(super) fn invalidate_keyed_tables<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    for which in [Table::Macros, Table::Tactics, Table::Commands, Table::Terms] {
        let slot = keyed_table_slot(&mut rt.host, which);
        if matches!(slot, KeyedTable::Ready(_)) {
            *slot = KeyedTable::Unloaded;
        }
    }
    TERM_ELAB_KINDS_READY.set(false);
    TERM_ELAB_KIND_CACHE.with(|c| c.borrow_mut().clear());
}

/// The `LeapMeta.lean` this binary was compiled with.
const LEAP_META_SOURCE: &str = include_str!("../../lean-meta/LeapMeta.lean");

fn fun<H: Host>(rt: &mut Rt<H>, n: &str) -> u32 {
    let f = rt.find_str(n).unwrap_or_else(|| panic!("meta layer: no function {n}"));
    assert!(rt.fns.has_head(f as usize), "meta layer: no IR for {n}");
    f
}

/// Lean's interpreter uses the boxed entry point for function values that require one.
fn boxed_function<C: Core>(rt: &mut Rt<MetaHost<C>>, f: u32) -> lean_rt::interp::R<u32> {
    if let Some(&g) = rt.host.boxed_fn_cache.get(&f)
        && !rt.host.exts.resolved_ir.contains_key(&f)
        && !rt.host.exts.resolved_ir.contains_key(&g)
    {
        return Ok(g);
    }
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
        if !rt.host.exts.resolved_ir.contains_key(&f) {
            rt.host.boxed_fn_cache.insert(f, f);
        }
        return Ok(f);
    }
    let unboxed_body = !head.is_extern() && (scalar(&head.ret) || head.params.iter().any(|p| scalar(&p.ty)));
    let boxed = lean_rt::name::mk_str(rt.fns[f as usize].name().to_owned(), "_boxed");
    let g = match rt.find_name(boxed.borrow()) {
        Some(g) if rt.fns[g as usize].head.is_some() => Some(g),
        _ => {
            let g = rt.fun_id_of(boxed.borrow());
            <MetaHost<C> as Host>::resolve(rt, g)?.then_some(g)
        }
    };
    // Arguments and results of a closure are boxed: a body for unboxed ones would take them for something else.
    if g.is_none() && unboxed_body {
        return Err(Trap(format!("closure of {} without its boxed version", rt.name_of(f))));
    }
    let out = g.unwrap_or(f);
    if !rt.host.exts.resolved_ir.contains_key(&f) && !rt.host.exts.resolved_ir.contains_key(&out) {
        rt.host.boxed_fn_cache.insert(f, out);
    }
    Ok(out)
}

/// A function value has the boxed, consuming ABI used by Lean's closure applications.
pub(super) fn closure<C: Core>(rt: &mut Rt<MetaHost<C>>, f: u32) -> lean_rt::interp::R<Obj> {
    let f = boxed_function(rt, f)?;
    let arity = rt.arity(f).ok_or_else(|| Trap(format!("closure of {} without a declaration", rt.name_of(f))))?;
    Ok(Obj::closure_of(f, arity, Vec::new()))
}

/// The name of runtime function `f`, owned.
fn function_name<C: Core>(rt: &Rt<MetaHost<C>>, f: u32) -> Obj<lean_rt::views::Name> {
    rt.fns[f as usize].name().to_owned()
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
        *blake3::hash(lean_rt::patches::base().version.as_bytes()).as_bytes()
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

    fn load_from(dirs: &[std::path::PathBuf]) -> Self {
        let mut entries = FxHashMap::default();
        for root in dirs {
            let path = root.join("region-headers.bin");
            if let Ok(raw) = std::fs::read(path) {
                Self::decode_into(&raw, &mut entries);
            }
        }
        Self { entries, dirty: false }
    }

    fn load() -> Self {
        Self::load_from(&TrustedCacheDirs::startup().read_dirs)
    }

    fn save(&mut self) {
        if !self.dirty { return; }
        self.dirty = false;
        let Some(root) = TrustedCacheDirs::startup().write_dir else { return; };
        let path = root.join("region-headers.bin");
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
        let tmp = path.with_extension(format!("{}.tmp", leap_sys::fs::unique_name()));
        if std::fs::write(&tmp, &bytes).is_ok() && std::fs::rename(&tmp, &path).is_ok() {
            return;
        }
        let _ = std::fs::remove_file(&tmp);
    }
}

static REGION_HEADERS: std::sync::OnceLock<std::sync::Mutex<RegionHeaderCache>> = std::sync::OnceLock::new();

fn with_region_headers<R>(f: impl FnOnce(&mut RegionHeaderCache) -> R) -> R {
    let lock = REGION_HEADERS.get_or_init(|| std::sync::Mutex::new(RegionHeaderCache::load()));
    let mut guard = lock.lock().unwrap_or_else(|e| e.into_inner());
    f(&mut guard)
}

/// Read the known region headers now, for a process that forks others: each that maps a module's cold parts looks them up there.
pub(crate) fn load_region_headers() { with_region_headers(|_| ()); }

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

pub(crate) fn save_region_headers() {
    if let Some(lock) = REGION_HEADERS.get() {
        let mut guard = lock.lock().unwrap_or_else(|e| e.into_inner());
        guard.save();
    }
}

/// Prefault header + root pages of uncached reachable legacy artifact `Section::Entries` (those without a
/// separate `Section::Ir`) in parallel before `Images::imported` opens and maps them sequentially.
fn prefault_artifact_headers(roots: &[String]) {
    use std::os::unix::fs::FileExt;
    let toolchain = toolchain_set();
    let complete = toolchain.as_ref().is_some_and(|t| t.contains_key("LeapMeta"));
    let items: Vec<(std::path::PathBuf, u64, usize)> = DEPENDENCY_IMAGES.with(|deps| {
        let deps = deps.borrow();
        STARTUP_PACK.with(|pack_cell| {
            let pack = pack_cell.borrow();
            let pack_entries = pack.as_ref().map(|p| &p.entries);
            let mut seen: rustc_hash::FxHashSet<&str> = rustc_hash::FxHashSet::default();
            let mut stack: Vec<&str> = roots.iter().map(String::as_str).collect();
            let mut out = Vec::new();
            while let Some(name) = stack.pop() {
                if !seen.insert(name) { continue; }
                let is_leap_meta = name == "LeapMeta" || name.starts_with("LeapMeta.");
                let d = if is_leap_meta {
                    toolchain.as_ref().and_then(|t| t.get(name)).or_else(|| deps.get(name))
                } else {
                    deps.get(name).or_else(|| toolchain.as_ref().and_then(|t| t.get(name)))
                };
                let Some(d) = d else { continue };
                for imp in &d.header.direct {
                    if !seen.contains(imp.module.as_str()) {
                        stack.push(imp.module.as_str());
                    }
                }
                let in_pack = |h: &[u8; 32]| pack_entries.is_some_and(|e| e.contains_key(h));
                let has_ir_section = d.directory.has_section(crate::artifact::Section::Ir);
                // Both `Section::Entries` and `Section::Ir` are deferred whenever `Section::Ir` is separate;
                // only prefault `Section::Entries` for legacy artifacts whose IR lives inside it.
                if !has_ir_section
                    && let Ok((o, l, h)) = d.directory.place(crate::artifact::Section::Entries)
                {
                    let hit = in_pack(&h) || cached_region_header(&h).is_some_and(|c| c.parts_rel[0] != 0 && c.parts_rel[1] != 0 && c.parts_rel[2] != 0);
                    if !hit {
                        out.push((d.path.clone(), o as u64, l));
                    }
                }
            }
            out
        })
    });
    if items.len() < 32 { return; }
    crate::build::par::map(&items, |(path, off, len)| {
        let Ok(f) = std::fs::File::open(path) else { return };
        let mut buf = [0u8; 4096];
        lean_rt::region::advise_random(&f, *off as usize, *len);
        let head = (*len).min(4096);
        let _ = f.read_at(&mut buf[..head], *off);
        if *len > 4096 {
            // Compacted regions are written post-order, so the root object sits at the tail of the section.
            let tail_len = (*len - 4096).min(4096);
            let _ = f.read_at(&mut buf[..tail_len], *off + (*len - tail_len) as u64);
        }
    });
}

const STARTUP_PACK_BASE: usize = 0x5000_0000_0000;
const REGION_PACK_MAGIC: &[u8; 8] = b"LEAPPK01";
const REGION_PACK_IDX_MAGIC: &[u8; 8] = b"LEAPIX01";
const REGION_PACK_IDX_HEADER_LEN: usize = 8 + 32 + 8 + 8 + 32;
const REGION_PACK_IDX_RECORD_LEN: usize = 32 + 7 * 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
struct PackedSection {
    offset: usize,
    size: usize,
    root_rel: usize,
    parts_rel: [usize; 4],
}

fn encode_pack_idx(key: [u8; 32], pack_len: usize, entries: &[([u8; 32], PackedSection)]) -> Vec<u8> {
    let mut payload = Vec::with_capacity(entries.len() * REGION_PACK_IDX_RECORD_LEN);
    for (hash, sec) in entries {
        payload.extend_from_slice(hash);
        for w in [
            sec.offset,
            sec.size,
            sec.root_rel,
            sec.parts_rel[0],
            sec.parts_rel[1],
            sec.parts_rel[2],
            sec.parts_rel[3],
        ] {
            payload.extend_from_slice(&(w as u64).to_le_bytes());
        }
    }
    let mut out = Vec::with_capacity(REGION_PACK_IDX_HEADER_LEN + payload.len());
    out.extend_from_slice(REGION_PACK_IDX_MAGIC);
    out.extend_from_slice(&key);
    out.extend_from_slice(&(pack_len as u64).to_le_bytes());
    out.extend_from_slice(&(entries.len() as u64).to_le_bytes());
    out.extend_from_slice(blake3::hash(&payload).as_bytes());
    out.extend_from_slice(&payload);
    out
}

fn parse_flat_pack_idx_header(bytes: &[u8]) -> Option<([u8; 32], usize, usize, &[u8])> {
    let (hdr, payload) = bytes.split_at_checked(REGION_PACK_IDX_HEADER_LEN)?;
    if &hdr[..8] != REGION_PACK_IDX_MAGIC {
        return None;
    }
    let key: [u8; 32] = hdr[8..40].try_into().ok()?;
    let pack_len = usize::try_from(u64::from_le_bytes(hdr[40..48].try_into().ok()?)).ok()?;
    let count = usize::try_from(u64::from_le_bytes(hdr[48..56].try_into().ok()?)).ok()?;
    if payload.len() != count.checked_mul(REGION_PACK_IDX_RECORD_LEN)? {
        return None;
    }
    if &hdr[56..88] != blake3::hash(payload).as_bytes() {
        return None;
    }
    Some((key, pack_len, count, payload))
}

#[inline]
fn decode_flat_pack_idx_record(rec: &[u8]) -> Option<([u8; 32], PackedSection)> {
    let hash: [u8; 32] = rec[..32].try_into().ok()?;
    let word = |i: usize| -> Option<usize> {
        let off = 32 + i * 8;
        usize::try_from(u64::from_le_bytes(rec[off..off + 8].try_into().ok()?)).ok()
    };
    Some((
        hash,
        PackedSection {
            offset: word(0)?,
            size: word(1)?,
            root_rel: word(2)?,
            parts_rel: [word(3)?, word(4)?, word(5)?, word(6)?],
        },
    ))
}

fn decode_pack_idx_vec(bytes: &[u8]) -> Option<([u8; 32], usize, Vec<([u8; 32], PackedSection)>)> {
    if bytes.starts_with(REGION_PACK_IDX_MAGIC) {
        let (key, pack_len, count, payload) = parse_flat_pack_idx_header(bytes)?;
        let mut entries = Vec::with_capacity(count);
        for rec in payload.chunks_exact(REGION_PACK_IDX_RECORD_LEN) {
            entries.push(decode_flat_pack_idx_record(rec)?);
        }
        return Some((key, pack_len, entries));
    }
    bincode::deserialize::<([u8; 32], usize, Vec<([u8; 32], PackedSection)>)>(bytes).ok()
}

/// Identity first-word hasher for pre-hashed 32-byte BLAKE3 digests.
#[derive(Default)]
struct DigestHasher(u64);

impl std::hash::Hasher for DigestHasher {
    #[inline(always)]
    fn finish(&self) -> u64 { self.0 }
    #[inline(always)]
    fn write(&mut self, bytes: &[u8]) {
        let word = if bytes.len() >= 8 {
            u64::from_ne_bytes(bytes[..8].try_into().unwrap())
        } else {
            let mut buf = [0u8; 8];
            buf[..bytes.len()].copy_from_slice(bytes);
            u64::from_ne_bytes(buf)
        };
        self.0 ^= word;
    }
}

type DigestHashMap<V> = std::collections::HashMap<[u8; 32], V, std::hash::BuildHasherDefault<DigestHasher>>;
type DigestHashSet = std::collections::HashSet<[u8; 32], std::hash::BuildHasherDefault<DigestHasher>>;

fn decode_pack_idx_map(bytes: &[u8]) -> Option<([u8; 32], usize, DigestHashMap<PackedSection>)> {
    if bytes.starts_with(REGION_PACK_IDX_MAGIC) {
        let (key, pack_len, count, payload) = parse_flat_pack_idx_header(bytes)?;
        let mut entries = DigestHashMap::with_capacity_and_hasher(count, Default::default());
        for rec in payload.chunks_exact(REGION_PACK_IDX_RECORD_LEN) {
            let (hash, sec) = decode_flat_pack_idx_record(rec)?;
            entries.insert(hash, sec);
        }
        return Some((key, pack_len, entries));
    }
    let (key, pack_len, vec) =
        bincode::deserialize::<([u8; 32], usize, Vec<([u8; 32], PackedSection)>)>(bytes).ok()?;
    let mut entries = DigestHashMap::with_capacity_and_hasher(vec.len(), Default::default());
    for (hash, sec) in vec {
        entries.insert(hash, sec);
    }
    Some((key, pack_len, entries))
}

struct StartupPack {
    key: [u8; 32],
    range: lean_rt::region::RegionRange,
    entries: DigestHashMap<PackedSection>,
}

thread_local! {
    static STARTUP_PACK: std::cell::RefCell<Option<StartupPack>> = const { std::cell::RefCell::new(None) };
}

fn startup_pack_span() -> Option<(usize, usize)> {
    STARTUP_PACK.with(|cell| {
        cell.borrow()
            .as_ref()
            .map(|p| (p.range.begin(), p.range.begin().saturating_add(p.range.size())))
    })
}

fn release_startup_pack_pages() {
    STARTUP_PACK.with(|cell| {
        if let Some(pack) = cell.borrow().as_ref() {
            pack.range.release_pages();
        }
    });
}

fn lookup_startup_pack(hash: &[u8; 32]) -> Option<(lean_rt::region::Region, [usize; 4])> {
    STARTUP_PACK.with(|cell| {
        let guard = cell.borrow();
        let pack = guard.as_ref()?;
        let entry = pack.entries.get(hash)?;
        let reg = lean_rt::region::packed_region(pack.range.begin() + entry.offset, entry.size, entry.root_rel, hash)?;
        Some((reg, entry.parts_rel))
    })
}

/// The single read-only `MAP_SHARED` range of the active startup pack, if mapped: every byte in it
/// belongs to validated immutable compacted sections or zero padding, so `ImageRanges` can collapse
/// all packed module slices into one interval.
pub(super) fn startup_pack_range() -> Option<(usize, usize)> {
    STARTUP_PACK.with(|cell| cell.borrow().as_ref().map(|p| (p.range.begin(), p.range.size())))
}

/// Retention budget for `~/.cache/leap/region-packs/`.
///
/// On 4 KiB-page hosts, only multi-module builds and workspace-prefix sets write packs, so keeping at
/// most 2 packs suffices. On `> 4 KiB` hosts (e.g. Apple Silicon macOS at 16 KiB), standalone and
/// single-module builds also rely on packs to avoid CoW-relocating 4 KiB-aligned sections; a fixed
/// count of 2 thrashes whenever a user switches between two Mathlib projects plus a toolchain-only
/// build or prewarm. An 8 GiB byte budget walks packs newest-first and keeps each pack that fits in
/// the remaining budget (so an older smaller pack, such as the toolchain pack, can stay when a larger
/// older pack is evicted), keeping two Mathlib packs (~1.4 GiB each) plus smaller ones resident together
/// while capping disk usage.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RegionPackBudget {
    Count(usize),
    Bytes(u64),
}

const REGION_PACK_MAX_BYTES_LARGE_PAGE: u64 = 8 << 30;

fn region_pack_budget_for_page_size(page_size: usize) -> RegionPackBudget {
    if page_size > crate::artifact::PAGE {
        RegionPackBudget::Bytes(REGION_PACK_MAX_BYTES_LARGE_PAGE)
    } else {
        RegionPackBudget::Count(2)
    }
}

/// Pack the immutable reachable artifact sections ([`PACKED_SECTIONS`]) into a single cached read-only
/// `MAP_SHARED` file at `STARTUP_PACK_BASE`, collapsing thousands of per-module `rw-p` VMAs into one VMA.
fn prune_region_packs(dir: &std::path::Path, keep_stem: &str, budget: RegionPackBudget) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    let now = std::time::SystemTime::now();
    let mut packs: Vec<(std::time::SystemTime, u64, String)> = Vec::new();
    for entry in entries.flatten() {
        let path = entry.path();
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else { continue };
        if name.contains(".tmp.") {
            if let Ok(meta) = entry.metadata()
                && let Ok(mtime) = meta.modified()
                && now.duration_since(mtime).is_ok_and(|d| d.as_secs() > 3600)
            {
                let _ = std::fs::remove_file(&path);
            }
            continue;
        }
        if let Some(stem) = name.strip_suffix(".pack") {
            let meta = entry.metadata().ok();
            let mtime = meta.as_ref().and_then(|m| m.modified().ok()).unwrap_or(std::time::UNIX_EPOCH);
            let size = meta.map_or(0, |m| m.len());
            packs.push((mtime, size, stem.to_string()));
        }
    }
    packs.sort_by(|a, b| b.0.cmp(&a.0));
    match budget {
        RegionPackBudget::Count(max_packs) => {
            if packs.len() <= max_packs { return; }
            let mut kept = 0usize;
            for (_, _, stem) in packs {
                if stem == keep_stem || kept + 1 < max_packs {
                    kept += 1;
                    continue;
                }
                let _ = std::fs::remove_file(dir.join(format!("{stem}.pack")));
                let _ = std::fs::remove_file(dir.join(format!("{stem}.idx")));
            }
        }
        RegionPackBudget::Bytes(max_bytes) => {
            let mut used: u64 = packs
                .iter()
                .find(|(_, _, stem)| stem == keep_stem)
                .map_or(0, |(_, size, _)| *size);
            for (_, size, stem) in packs {
                if stem == keep_stem {
                    continue;
                }
                if used.saturating_add(size) <= max_bytes {
                    used = used.saturating_add(size);
                    continue;
                }
                let _ = std::fs::remove_file(dir.join(format!("{stem}.pack")));
                let _ = std::fs::remove_file(dir.join(format!("{stem}.idx")));
            }
        }
    }
}

fn startup_pack_key<'a>(sections: impl Iterator<Item = (&'a [u8; 32], usize)>) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(REGION_PACK_MAGIC);
    h.update(lean_rt::patches::base().version.as_bytes());
    h.update(&STARTUP_PACK_BASE.to_le_bytes());
    for (hash, len) in sections {
        h.update(hash);
        h.update(&(len as u64).to_le_bytes());
    }
    *h.finalize().as_bytes()
}

struct LoadedSubpack {
    key: [u8; 32],
    pack_len: usize,
    pack_path: std::path::PathBuf,
    #[cfg(test)]
    idx_path: std::path::PathBuf,
    entries: Vec<([u8; 32], PackedSection)>,
}

/// Minimum `(num, den)` fraction of sections and bytes a subpack must cover to be reused.
/// Builds allowed to create a shared pack (`--startup-only` dependency warmup, workspace-prefix sets,
/// or multi-module builds) require 75% so they do not stay stuck on a toolchain-only subpack; one-off
/// single-module builds that will not write a new pack accept 25%.
fn subpack_min_ratio(allow_create: bool) -> (usize, usize) {
    if allow_create { (3, 4) } else { (1, 4) }
}

/// Reuse an existing region pack whose sections cover at least 75% of the requested sections and bytes
/// (either a prefix subpack or a superset pack whose extra sections remain demand-paged and untouched).
/// Verify the pack's own versioned key before using any of its packed pointers.
#[cfg(test)]
fn workspace_subpack(
    dir: &std::path::Path, hashes: &rustc_hash::FxHashSet<[u8; 32]>, bytes: usize,
) -> Option<([u8; 32], std::path::PathBuf, std::path::PathBuf)> {
    workspace_subpack_min(dir, hashes, bytes, 3, 4)
}

#[cfg(test)]
fn workspace_subpack_min(
    dir: &std::path::Path, hashes: &rustc_hash::FxHashSet<[u8; 32]>, bytes: usize, min_num: usize, min_den: usize,
) -> Option<([u8; 32], std::path::PathBuf, std::path::PathBuf)> {
    workspace_subpack_loaded(dir, hashes, bytes, min_num, min_den)
        .map(|s| (s.key, s.pack_path, s.idx_path))
}

fn workspace_subpack_loaded(
    dir: &std::path::Path, hashes: &rustc_hash::FxHashSet<[u8; 32]>, bytes: usize, min_num: usize, min_den: usize,
) -> Option<LoadedSubpack> {
    let mut best: Option<(usize, std::cmp::Reverse<usize>, LoadedSubpack)> = None;
    for file in std::fs::read_dir(dir).ok()?.flatten() {
        let path = file.path();
        if path.extension().is_none_or(|ext| ext != "idx") { continue; }
        let Ok(index) = std::fs::read(&path) else { continue };
        let Some((key, pack_len, entries)) = decode_pack_idx_vec(&index) else { continue };
        if entries.len() > hashes.len().saturating_mul(4) { continue; }
        let mut matched_count = 0usize;
        let mut matched_bytes = 0usize;
        for (hash, e) in &entries {
            if hashes.contains(hash) {
                matched_count += 1;
                matched_bytes += e.size;
            }
        }
        if matched_count * min_den < hashes.len() * min_num || matched_bytes * min_den < bytes * min_num { continue; }
        let score = (matched_bytes, std::cmp::Reverse(entries.len()));
        if best.as_ref().is_some_and(|(b_bytes, b_len, _)| score <= (*b_bytes, *b_len)) { continue; }
        let pack = path.with_extension("pack");
        if pack.is_file() && key == startup_pack_key(entries.iter().map(|(hash, e)| (hash, e.size))) {
            best = Some((matched_bytes, std::cmp::Reverse(entries.len()), LoadedSubpack {
                key,
                pack_len,
                pack_path: pack,
                #[cfg(test)]
                idx_path: path,
                entries,
            }));
        }
    }
    best.map(|(_, _, sub)| sub)
}

fn startup_pack_paths_for_key(key: [u8; 32]) -> (std::path::PathBuf, std::path::PathBuf, String) {
    let dir = cache_dir().join("region-packs");
    let stem = lean_rt::native::hex(&key[..16]);
    let pack_path = dir.join(format!("{stem}.pack"));
    let idx_path = dir.join(format!("{stem}.idx"));
    (pack_path, idx_path, stem)
}

/// Compute the region-pack key and on-disk `.pack` / `.idx` paths for `raw` (sorts `raw` by hash).
fn startup_pack_location(raw: &mut [([u8; 32], std::path::PathBuf, usize, usize)]) -> ([u8; 32], std::path::PathBuf, std::path::PathBuf, String) {
    raw.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    let key = startup_pack_key(raw.iter().map(|(hash, _, _, len)| (hash, *len)));
    let (pack_path, idx_path, stem) = startup_pack_paths_for_key(key);
    (key, pack_path, idx_path, stem)
}

/// Compute the region-pack key and on-disk `.pack` / `.idx` paths from `(hash, len)` pairs without cloning paths.
fn startup_pack_location_keys(keys: &mut [([u8; 32], usize)]) -> ([u8; 32], std::path::PathBuf, std::path::PathBuf, String) {
    keys.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    let key = startup_pack_key(keys.iter().map(|(hash, len)| (hash, *len)));
    let (pack_path, idx_path, stem) = startup_pack_paths_for_key(key);
    (key, pack_path, idx_path, stem)
}

/// Compute the region-pack key and write `<cache_dir>/region-packs/<stem>.{pack,idx}` if missing.
fn write_startup_pack_if_missing(mut raw: Vec<([u8; 32], std::path::PathBuf, usize, usize)>, max_threads: usize) -> Option<([u8; 32], std::path::PathBuf, std::path::PathBuf)> {
    use std::io::Write;
    use std::os::unix::fs::FileExt;
    let (key, pack_path, idx_path, stem) = startup_pack_location(&mut raw);
    let dir = pack_path.parent().expect("region-packs dir").to_path_buf();
    let _ = std::fs::create_dir_all(&dir);
    if pack_path.is_file() && idx_path.is_file() {
        return Some((key, pack_path, idx_path));
    }
    let mut planned: Vec<([u8; 32], std::path::PathBuf, usize, usize, usize)> = Vec::with_capacity(raw.len());
    let mut cursor = 0usize;
    for (hash, path, off, len) in raw {
        planned.push((hash, path, off, len, cursor));
        cursor += len.next_multiple_of(4096);
    }
    let pack_tmp = dir.join(format!("{stem}.pack.tmp.{}", leap_sys::fs::unique_name()));
    let idx_tmp = dir.join(format!("{stem}.idx.tmp.{}", leap_sys::fs::unique_name()));
    let out_file = std::fs::File::create(&pack_tmp).ok()?;
    // Cap individual write(2) calls at 64 KiB so filesystems with large folios (e.g. ext4 on Linux 7.0)
    // do not allocate 1-2 MiB folios in the page cache that inflate the PSS of later mappings.
    const WRITE_CHUNK: usize = 64 << 10;
    let mut writer = std::io::BufWriter::with_capacity(WRITE_CHUNK, out_file);
    let mut entries: Vec<([u8; 32], PackedSection)> = Vec::with_capacity(planned.len());
    let mut written = 0usize;
    let zeros = [0u8; 4096];
    const CHUNK: usize = 256;
    for chunk in planned.chunks(CHUNK) {
        let prepared = crate::build::par::map_with_threads(chunk, max_threads, |(hash, path, off, len, pack_off)| {
            let file = std::fs::File::open(path).ok()?;
            let mut buf = vec![0u8; *len];
            file.read_exact_at(&mut buf, *off as u64).ok()?;
            let (root_rel, parts_rel) = lean_rt::region::prepare_packed_section(&mut buf, STARTUP_PACK_BASE + *pack_off).ok()??;
            Some((*hash, *pack_off, buf, root_rel, parts_rel))
        });
        for item in prepared {
            let Some((hash, pack_off, buf, root_rel, parts_rel)) = item else { continue };
            if pack_off > written {
                let mut gap = pack_off - written;
                while gap > 0 {
                    let step = gap.min(zeros.len());
                    if writer.write_all(&zeros[..step]).is_err() { let _ = std::fs::remove_file(&pack_tmp); return None; }
                    gap -= step;
                }
                written = pack_off;
            }
            // Chunk writes so `BufWriter::write_all` never bypasses the 64 KiB buffer on large sections.
            for part in buf.chunks(WRITE_CHUNK) {
                if writer.write_all(part).is_err() { let _ = std::fs::remove_file(&pack_tmp); return None; }
            }
            written += buf.len();
            let aligned = buf.len().next_multiple_of(4096);
            if aligned > buf.len() {
                if writer.write_all(&zeros[..aligned - buf.len()]).is_err() { let _ = std::fs::remove_file(&pack_tmp); return None; }
                written += aligned - buf.len();
            }
            entries.push((hash, PackedSection { offset: pack_off, size: buf.len(), root_rel, parts_rel }));
        }
    }
    if written == 0 || writer.flush().is_err() {
        let _ = std::fs::remove_file(&pack_tmp);
        return None;
    }
    drop(writer);
    if std::fs::rename(&pack_tmp, &pack_path).is_err() {
        let _ = std::fs::remove_file(&pack_tmp);
        return None;
    }
    let idx_bytes = encode_pack_idx(key, written, &entries);
    if std::fs::write(&idx_tmp, idx_bytes).is_ok() {
        let _ = std::fs::rename(&idx_tmp, &idx_path);
    } else {
        let _ = std::fs::remove_file(&idx_tmp);
    }
    prune_region_packs(&dir, &stem, region_pack_budget_for_page_size(leap_sys::mmap::page_size()));
    Some((key, pack_path, idx_path))
}

/// The sections of an artifact that a region pack holds: those whose pages a start over it reads. Its cold entries, which a partial artifact
/// lacks, are mapped from the artifact on first use ([`lean_rt::images::DeferredCold`]).
const PACKED_SECTIONS: [crate::artifact::Section; 2] = [crate::artifact::Section::Entries, crate::artifact::Section::Ir];

/// The sections packed together for the entire toolchain.
fn toolchain_sections(set: &crate::build::deps::DependencySet) -> Vec<([u8; 32], std::path::PathBuf, usize, usize)> {
    let cap = set.modules.len().saturating_mul(3);
    let mut raw: Vec<([u8; 32], std::path::PathBuf, usize, usize)> = Vec::with_capacity(cap);
    let mut seen_hashes = DigestHashSet::with_capacity_and_hasher(cap, Default::default());
    for m in &set.modules {
        for sec in PACKED_SECTIONS {
            if let Ok((off, len, hash)) = m.directory.place(sec)
                && len >= 96
                && seen_hashes.insert(hash)
            {
                raw.push((hash, m.path.clone(), off, len));
            }
        }
    }
    raw
}

/// A toolchain pack takes the place of the individual artifact mappings. Don't read the
/// latter into the page cache when the build is about to map the pack instead.
pub(crate) fn has_startup_pack(set: &crate::build::deps::DependencySet) -> bool {
    if region_packs_off() || !cache_dir().join("region-packs").is_dir() {
        return false;
    }
    let cap = set.modules.len().saturating_mul(3);
    let mut keys: Vec<([u8; 32], usize)> = Vec::with_capacity(cap);
    let mut seen_hashes = DigestHashSet::with_capacity_and_hasher(cap, Default::default());
    for m in &set.modules {
        for sec in PACKED_SECTIONS {
            if let Ok((_, len, hash)) = m.directory.place(sec)
                && len >= 96
                && seen_hashes.insert(hash)
            {
                keys.push((hash, len));
            }
        }
    }
    let (_, pack, index, _) = startup_pack_location_keys(&mut keys);
    pack.is_file() && index.is_file()
}

/// Pre-build the startup region pack on disk for a toolchain dependency set while the resolver runs.
pub fn prewarm_startup_pack_from_set(set: &crate::build::deps::DependencySet) {
    if region_packs_off() || set.modules.len() < 32 {
        return;
    }
    let raw = toolchain_sections(set);
    if raw.is_empty() { return; }
    let _ = write_startup_pack_if_missing(raw, 4);
}

thread_local! {
    static ALLOW_STARTUP_PACK_CREATE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Allow single-target builds over a cached workspace-prefix set to write a shared read-only region pack.
pub(crate) fn set_allow_startup_pack_create(allow: bool) {
    ALLOW_STARTUP_PACK_CREATE.with(|c| c.set(allow));
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum StartupPackMatch {
    None,
    Partial,
    Full,
}

/// Visit every unique packable section reachable from `roots`, invoking `visit(hash, path, off, len)`
/// and returning the module count. Used both for the allocation-free key pass and the cold pack writer.
fn visit_startup_pack_sections(
    roots: &[String],
    mut visit: impl FnMut([u8; 32], &std::path::Path, usize, usize),
) -> usize {
    let toolchain = toolchain_set();
    let complete = toolchain.as_ref().is_some_and(|t| t.contains_key("LeapMeta"));
    let est_mods = DEPENDENCY_IMAGES.with(|d| d.borrow().len()) + toolchain.as_ref().map_or(0, |t| t.len());
    let mut seen_hashes = DigestHashSet::with_capacity_and_hasher(est_mods.saturating_mul(3), Default::default());
    let mut mod_count = 0usize;
    let mut push_sections = |name: &str, d: &DependencyImage| {
        for sec in PACKED_SECTIONS {
            if sec == crate::artifact::Section::Ir {
                let want_ir = complete || toolchain.as_ref().is_some_and(|t| t.contains_key(name)) || !toolchain_module(name);
                if !want_ir { continue; }
            }
            if let Ok((off, len, hash)) = d.directory.place(sec)
                && len >= 96
                && seen_hashes.insert(hash)
            {
                visit(hash, &d.path, off, len);
            }
        }
    };
    // When every root is in the complete toolchain set, pack the whole toolchain set so every project on this
    // Lean version shares one pack and hits `prewarm_startup_pack_from_set` directly.
    let use_full_toolchain = toolchain.as_ref().is_some_and(|t| {
        complete && t.len() >= 32 && roots.iter().all(|r| t.contains_key(r))
    });
    if use_full_toolchain {
        let t = toolchain.as_ref().expect("complete toolchain set");
        mod_count = t.len();
        for (name, d) in t.iter() {
            push_sections(name, d);
        }
    } else {
        // When building over a dependency set, pack the whole dependency set rather than the target's reachable
        // subset so sibling targets, `leap lean`, and `lake serve` over the same dependency set share one pack.
        let use_full_deps = DEPENDENCY_IMAGES.with(|deps| {
            let deps = deps.borrow();
            deps.len() >= 32
                && roots.iter().all(|r| deps.contains_key(r) || toolchain.as_ref().is_some_and(|t| t.contains_key(r)))
        });
        DEPENDENCY_IMAGES.with(|deps| {
            let deps = deps.borrow();
            if use_full_deps {
                for (name, d) in deps.iter() {
                    mod_count += 1;
                    push_sections(name, d);
                }
                if complete && let Some(t) = toolchain.as_ref() {
                    for (name, d) in t.iter() {
                        if !deps.contains_key(name) {
                            mod_count += 1;
                            push_sections(name, d);
                        }
                    }
                }
            } else {
                let mut seen: rustc_hash::FxHashSet<&str> = rustc_hash::FxHashSet::default();
                let mut stack: Vec<&str> = roots.iter().map(String::as_str).collect();
                while let Some(name) = stack.pop() {
                    if !seen.insert(name) { continue; }
                    let d = deps.get(name).or_else(|| toolchain.as_ref().and_then(|t| t.get(name)));
                    let Some(d) = d else { continue };
                    mod_count += 1;
                    for imp in &d.header.direct {
                        if !seen.contains(imp.module.as_str()) { stack.push(imp.module.as_str()); }
                    }
                    push_sections(name, d);
                }
            }
        });
    }
    mod_count
}

/// Whether a build may create a new shared region pack in `~/.cache/leap/region-packs/`.
///
/// On 4 KiB-page hosts, individual `.oleap` sections (`artifact::PAGE = 4096`) already fixed-map
/// read-only without CoW relocation, so pack creation is limited to multi-module builds and shared
/// workspace-prefix sets. On hosts with larger pages (e.g. Apple Silicon macOS at 16 KiB or 64 KiB
/// aarch64 Linux), most 4 KiB-aligned sections cannot fixed-map and would otherwise be displaced and
/// CoW-relocated into ~1.2 GiB of private anonymous memory on every small-project build, so creating
/// the pack once pays off immediately even for single-module builds.
fn should_create_startup_pack(multi_module: bool, allow_ws_prefix: bool, page_size: usize) -> bool {
    multi_module || allow_ws_prefix || page_size > crate::artifact::PAGE
}

fn prepare_startup_pack(roots: &[String]) -> StartupPackMatch {
    if region_packs_off() { return StartupPackMatch::None; }
    let allow_create = should_create_startup_pack(
        is_multi_module_build(),
        ALLOW_STARTUP_PACK_CREATE.with(std::cell::Cell::get),
        leap_sys::mmap::page_size(),
    );
    let mut keys: Vec<([u8; 32], usize)> = Vec::new();
    let mut total_bytes = 0usize;
    let mod_count = visit_startup_pack_sections(roots, |hash, _path, _off, len| {
        keys.push((hash, len));
        total_bytes = total_bytes.saturating_add(len);
    });
    if mod_count < 32 || keys.is_empty() { return StartupPackMatch::None; }
    let (key, pack_path, idx_path, _) = startup_pack_location_keys(&mut keys);
    if STARTUP_PACK.with(|cell| cell.borrow().is_some()) {
        let all_covered = STARTUP_PACK.with(|cell| {
            cell.borrow().as_ref().is_some_and(|p| keys.iter().all(|(h, _)| p.entries.contains_key(h)))
        });
        return if all_covered { StartupPackMatch::Full } else { StartupPackMatch::Partial };
    }
    let map_pack = |key: [u8; 32], pack_len: usize, pack_path: &std::path::Path, entries: DigestHashMap<PackedSection>| -> Option<StartupPack> {
        if pack_len == 0 { return None; }
        let file = std::fs::File::open(pack_path).ok()?;
        if file.metadata().ok()?.len() as usize != pack_len { return None; }
        let range = lean_rt::region::map_pack_readonly(&file, STARTUP_PACK_BASE, pack_len).ok()?;
        let _ = file.set_modified(std::time::SystemTime::now());
        Some(StartupPack { key, range, entries })
    };
    let load_from_paths = |key: [u8; 32], pack_path: &std::path::Path, idx_path: &std::path::Path| -> Option<StartupPack> {
        let idx_bytes = std::fs::read(idx_path).ok()?;
        let (stored_key, pack_len, entries) = decode_pack_idx_map(&idx_bytes)?;
        if stored_key != key { return None; }
        map_pack(key, pack_len, pack_path, entries)
    };
    let (pack, exact_hit) = if pack_path.is_file() && idx_path.is_file() {
        (load_from_paths(key, &pack_path, &idx_path), true)
    } else {
        let seen_hashes: rustc_hash::FxHashSet<[u8; 32]> = keys.iter().map(|(h, _)| *h).collect();
        let (min_num, min_den) = subpack_min_ratio(allow_create);
        if (allow_create || !is_multi_module_build())
            && let Some(sub) = workspace_subpack_loaded(
                pack_path.parent().expect("region-packs dir"),
                &seen_hashes,
                total_bytes,
                min_num,
                min_den,
            )
        {
            let mut entries = DigestHashMap::with_capacity_and_hasher(sub.entries.len(), Default::default());
            for (h, sec) in sub.entries {
                entries.insert(h, sec);
            }
            (map_pack(sub.key, sub.pack_len, &sub.pack_path, entries), false)
        } else if allow_create {
            let mut raw = Vec::with_capacity(keys.len());
            visit_startup_pack_sections(roots, |hash, path, off, len| {
                raw.push((hash, path.to_path_buf(), off, len));
            });
            let Some((key, pack_path, idx_path)) = write_startup_pack_if_missing(raw, 16) else { return StartupPackMatch::None; };
            (load_from_paths(key, &pack_path, &idx_path), true)
        } else {
            return StartupPackMatch::None;
        }
    };
    if let Some(pack) = pack {
        // An exact-key `.idx` (`pack.key == key`) is written from the deduplicated `keys` slice
        // without adding outside hashes, so equal length implies every key in `keys` is present.
        let all_covered = if exact_hit && pack.key == key {
            pack.entries.len() == keys.len()
        } else {
            keys.iter().all(|(h, _)| pack.entries.contains_key(h))
        };
        STARTUP_PACK.with(|cell| *cell.borrow_mut() = Some(pack));
        return if all_covered { StartupPackMatch::Full } else { StartupPackMatch::Partial };
    }
    StartupPackMatch::None
}

/// Build and persist a dotted `Lean.Name` in immutable-cache storage, sharing persistent prefix nodes across
/// sibling module names and recording the reverse `addr -> text` mapping so callers avoid converting interned
/// names back to strings.
fn intern_name_persistent(
    cache: &mut FxHashMap<std::rc::Rc<str>, Persistent>,
    by_addr: &mut FxHashMap<usize, std::rc::Rc<str>>,
    s: &str,
) -> Persistent {
    if let Some(&r) = cache.get(s) {
        return r;
    }
    let (parent, leaf) = crate::name::split_module_text(s);
    let parent = parent.map_or_else(|| Persistent::scalar(0), |parent| intern_name_persistent(cache, by_addr, parent));
    let r = lean_rt::name::cached_name_str_persistent(parent, leaf);
    let key: std::rc::Rc<str> = std::rc::Rc::from(s);
    by_addr.insert(r.get().addr(), std::rc::Rc::clone(&key));
    cache.insert(key, r);
    r
}

fn intern_name(
    cache: &mut FxHashMap<std::rc::Rc<str>, Persistent>,
    by_addr: &mut FxHashMap<usize, std::rc::Rc<str>>,
    s: &str,
) -> Ref<'static, lean_rt::views::Name> {
    intern_name_persistent(cache, by_addr, s).get().downcast().expect("an interned Name")
}

/// The images of the requested modules, `LeapMeta` and their imports, found on the Lean path, together with each
/// module's string name in module order.
/// Startup roots (`Init`, `Std`, `Lean` for builds, or the program's static imports for `--run-main`) are
/// traversed first so builtin initializers register in stock `lean`'s import order (for example, `grind`'s
/// `solverExtensionsRef` where Cutsat precedes AC) regardless of what a project imports.
fn load_images_with_names(path: &str, names: Vec<String>) -> (Images, Vec<String>) {
    let mut ordered = STARTUP_ROOTS.with(|r| r.borrow().clone())
        .unwrap_or_else(|| STOCK_STARTUP_ROOTS.iter().map(|s| (*s).to_string()).collect());
    let mut seen: rustc_hash::FxHashSet<String> = ordered.iter().cloned().collect();
    if seen.insert("LeapMeta".to_string()) {
        ordered.push("LeapMeta".to_string());
    }
    if let Some(program) = PROGRAM_ROOTS.with(|r| r.borrow().clone()) {
        for n in program {
            if seen.insert(n.clone()) {
                ordered.push(n);
            }
        }
    }
    for n in names {
        if seen.insert(n.clone()) {
            ordered.push(n);
        }
    }
    if prepare_startup_pack(&ordered) != StartupPackMatch::Full {
        prefault_artifact_headers(&ordered);
    }
    let mut img_cache = ArtifactImageCache::new();
    let roots: Vec<_> = ordered
        .iter()
        .map(|n| intern_name(&mut img_cache.names, &mut img_cache.by_addr, n))
        .collect();
    let images = image_index::imported_by_name(
        path.split(':').map(Into::into).collect(),
        &roots,
        &mut |n| {
            if let Some(name) = img_cache.by_addr.get(&n.addr()).cloned() {
                artifact_image_with(&name, &mut img_cache)
            } else {
                artifact_image_with(&crate::name::lean_module_text(n), &mut img_cache)
            }
        },
    );
    let mod_names: Vec<String> = images
        .modules()
        .iter()
        .map(|m| {
            img_cache
                .by_addr
                .get(&m.name.addr())
                .map(|s| s.to_string())
                .unwrap_or_else(|| crate::name::lean_module_text(m.name))
        })
        .collect();
    save_region_headers();
    (images, mod_names)
}

fn load_images(path: &str, names: Vec<String>) -> Images {
    load_images_with_names(path, names).0
}

/// Drop dependency-image metadata once `load_rt` succeeds (and no IR-collision fallback reload will run).
fn release_dependency_images() {
    if file_build() {
        DEPENDENCY_IMAGES.with(|deps| {
            for d in deps.borrow_mut().values_mut() {
                d.header.direct = Vec::new();
                d.header.direct.shrink_to_fit();
                d.header.module = String::new();
                d.header.module.shrink_to_fit();
                d.path = std::path::PathBuf::new();
                d.directory = Default::default();
            }
        });
        crate::elab::return_freed_memory();
    }
}

/// Construct a blank [`MetaHost`] before loading or linking IR images.
fn empty_meta_host<C: Core>() -> MetaHost<C> {
    MetaHost {
        elab: lend::ElabSlot::empty(),
        console_to_process: false,
        names: Default::default(),
        native_names: Default::default(),
        persistent_name_memo: vec![(0, crate::name::Name::ANON); 1 << syntax::NAME_MEMO_BITS].into_boxed_slice(),
        name_memo: vec![(0, crate::name::Name::ANON); 1 << syntax::NAME_MEMO_BITS].into_boxed_slice(),
        ident_raws: vec![(0, None); 1 << syntax::NAME_MEMO_BITS].into_boxed_slice(),
        source: persistent_source(""),
        source_text: None,
        file_name_obj: None,
        dynamic_imports: None,
        waiting_root: None,
        proofs: proof_worker::Owners::default(),
        diagnostic_file: None,
        term_fns: None,
        info_epoch: 0,
        info_empty_mctx: None,
        info_body_name: None,
        info_elab_ext_indices: None,
        info_elaborators_key: None,
        info_elaborators: FxHashMap::default(),
        boxed_fn_cache: FxHashMap::default(),
        info_conv: None,
        can_unfold_elabs: Default::default(),
        frozen_mctxs: Default::default(),
        live_inst_cache: None,
        direct_inst_cache: Default::default(),
        find_neg_cache: FxHashMap::default(),
        info_projection: None,
        info_history: Default::default(),
        completion: Default::default(),
        deprecated_args: FxHashMap::default(),
        linter_instructions: [0; 2],
        linter_time: [std::time::Duration::ZERO; 2],
        macros: KeyedTable::Unloaded,
        macro_extension: None,
        macro_state: None,
        tactic_extension: None,
        tactic_state: None,
        term_extension: None,
        term_entries: None,
        lacks_term_state: true,
        term_mark: None,
        handler_state_version: 1,
        do_builtins: None,
        core_macro_kinds: rustc_hash::FxHashSet::default(),
        core_tactic_kinds: rustc_hash::FxHashSet::default(),
        tactics: KeyedTable::Unloaded,
        commands: KeyedTable::Unloaded,
        terms: KeyedTable::Unloaded,
        keyed_attrs: [None, None, None, None],
        core_modules: Default::default(),
        core_tactics: Vec::new(),
        core_depth: 0,
        free_task: None,
        hs: handles::Handles::default(),
        sync: state::Sync::new(state::Fns::default()),
        fns: HostFns::default(),
        exts: env::Exts::bootstrapping(),
        reducibility: boundary::Reducibility::default(),
        reducible_target_cache: None,
        unfold_reducible_caches: smallvec::SmallVec::new(),
        ematch_unassigned: None,
        alpha_share_dummy: None,
        alpha_share_scratch: None,
        smart_unfolding_cache: None,
        option_diff_cache: None,
        simp_reducible_cfg_cache: None,
        simp_method_const_cache: FxHashMap::default(),
        simp_bases_cache: None,
        simp_closest_cache: FxHashMap::default(),
        simproc_bases_cache: None,
        runs: 0,
        diagnostic_runs: 0,
        in_diagnostic_run: 0,
        realize_scope: None,
        realize_overflow_runs: 0,
        proof_run_epoch: None,
        proof_run_counts: FxHashMap::default(),
        proof_overflow_runs: 0,
        run_lmvar_counts: Vec::new(),
        diagnostic_run_lmvar_counts: Vec::new(),
        proof_run_lmvar_counts: FxHashMap::default(),
        im: Images::new(Vec::new()),
        simp_counts: simp::Counts::default(),
        simp_runs: Vec::new(),
        simprocs_cache: Default::default(),
        simproc_defaults: Default::default(),
        builtin_grind_simprocs: None,
        simp_congr_cache: None,
        simp_state_caches: None,
        grind_simprocs: grind::Simprocs::default(),
        grind_symbol_prios: None,
        grind_attr_simprocs: None,
        grind_ext_names: FxHashMap::default(),
        grind_parents: FxHashMap::default(),
        sync_instr: 0,
        core_state: Default::default(),
        overlays: Default::default(),
        realizing: Vec::new(),
        command: false,
        lean_frames: 0,
        command_aux: 0,
        record_exts: None,
        adds_native: None,
        tasks: Vec::new(),
        eval_envs: Vec::new(),
        eval_envs_held: Vec::new(),
        term_states: Default::default(),
        macro_stacks: Default::default(),
        unfold_failure: None,
        fresh_marks: Vec::new(),
        message_scope: None,
        formatting_message: false,
        format_names: Default::default(),
        reserved_preds: Default::default(),
        sync_kernel_refusals: Vec::new(),
        log_at_kernel_refusal: None,
        has_tag_depth: 0,
        thrown_environment: None,
        forward_depth: 0,
        suspended_calls: Default::default(),
        applied_parser_effects: Vec::new(),
        lean_commands: 0,
        forwarding_parser_entries: false,
        file_setup: None,
        frontend_option_decls: None,
        options_memo: FxHashMap::default(),
        native_lib: None,
        native_stale: Vec::new(),
        parser_collectors: None,
        pending_inits: FxHashMap::default(),
        builtin_inits: FxHashMap::default(),
        program_inits: Vec::new(),
        initialized_images: std::sync::Arc::default(),
        initializer_failures: Vec::new(),
        imported_regular_inits: rustc_hash::FxHashSet::default(),
        imported_regular_inits_ready: false,
        imported_fns_len: 0,
        pending_at_start: 0,
        active_image_scope: None,
        frame_options: Vec::new(),
        keyed_configs: FxHashMap::default(),
        empty_lctx: None,
        section_vars: None,
        open_decls_cache: None,
        outer_scopes: Vec::new(),
        opened: Default::default(),
        last_cmd_stx: None,
        converted: Default::default(),
        scope_frame: None,
        macro_methods: Obj::scalar(0),
        expanded_macro_decls: Vec::new(),
        parsing: parser::Parsing::default(),
        lean_parsers: Vec::new(),
        dynamic_leases: Vec::new(),
        dynamic_world_phase: DynamicWorldPhase::Startup,
    }
}

/// Register all host overrides on `rt` (shared between startup loading and dynamic cold linking).
fn register_host_overrides<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_typed("leap.macro.expandMacro?", m_expand_macro::<C>());
    rt.over_typed("leap.macro.getCurrNamespace", m_curr_namespace::<C>());
    rt.over_typed("leap.macro.hasDecl", m_has_decl::<C>());
    rt.over_typed("leap.macro.resolveNamespace", m_resolve_namespace::<C>());
    rt.over_typed("leap.macro.resolveGlobalName", m_resolve_global_name::<C>());
    boundary::register(rt);
    discr_tree::register(rt);
    library_search::register(rt);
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
    guard_msgs::register(rt);
    lrat::register(rt);
    parser::register(rt);
    parser_ext::register(rt);
    trie::register(rt);
}

/// Load the runtime's code and register its host functions before running Lean's initializers.
fn load_rt<C: Core>(images: Images, shared: Option<lean_rt::interp::SharedImports<MetaHost<C>>>) -> (Rt<MetaHost<C>>, Images) {
    let host = empty_meta_host::<C>();
    let setup = register_host_overrides::<C>;
    match shared {
        Some(shared) => lean_rt::load::load_shared(host, images, shared, setup),
        None => {
            // A running program's own import closure registers first: its names are the program's.
            let first = if running_program() {
                let roots = PROGRAM_ROOTS
                    .with(|c| c.borrow().clone())
                    .or_else(|| STARTUP_ROOTS.with(|c| c.borrow().clone()));
                initialized_at_start(&images, roots.as_deref())
            } else { Vec::new() };
            lean_rt::load::load(host, images, &first, setup)
        }
            .unwrap_or_else(|e| panic!("loading the meta layer: {e}")),
    }
}

#[derive(Clone)]
pub(super) struct ReplayImports {
    shared_refs: std::sync::Arc<lean_rt::interp::SharedRefState>,
    private: Vec<u32>,
    values: lean_rt::interp::InitializedConstants,
    startup: Vec<u32>,
    pending: FxHashMap<usize, Vec<u32>>,
    regular: rustc_hash::FxHashSet<u32>,
    imported_fns_len: usize,
    pending_at_start: usize,
}

enum RuntimeInitialization<C: Core> {
    Run,
    Replay(lean_rt::interp::SharedImports<MetaHost<C>>, ReplayImports, Option<std::sync::Arc<[bool]>>),
}

/// The seed of `IO.rand`'s generator where Lean code is elaborated, so that a file's commands that draw random examples do so again in
/// its next build. A program starts with a new one ([`env::seed_program`]).
const BUILD_RAND_SEED: u64 = 0x329B_046D_D63F_A811;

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
        let (images, mod_names) = load_images_with_names(&path, names);
        if std::env::var_os("LEAP_LOG_STARTUP").is_some() {
            let mapped_olean = images.modules().iter().filter(|m| m.mapped_olean().is_some()).count();
            let mapped_ir = images.mapped_ir_count();
            eprintln!(
                "  meta.load_images: {} ms ({} modules, {} olean mapped, {} ir mapped)",
                t0.elapsed().as_millis(),
                images.modules().len(),
                mapped_olean,
                mapped_ir,
            );
        }
        Some(Self::from_images_with_names(&path, images, mod_names))
    }

    pub(crate) fn log_mapped_oleans(e: &mut Elab<C>) {
        if let Some(meta) = Self::enter(e) {
            let mods = meta.rt.host.im.modules();
            let mapped_olean = mods.iter().filter(|m| m.mapped_olean().is_some()).count();
            let mapped_ir = meta.rt.host.im.mapped_ir_count();
            eprintln!("  meta.olean_mapped: {mapped_olean}/{} modules", mods.len());
            eprintln!("  meta.ir_mapped: {mapped_ir}/{} modules", mods.len());
        }
    }

    fn from_images_with_names(path: &str, images: Images, mod_names: Vec<String>) -> Box<Self> {
        Self::from_images_with_initialization(path, images, Some(mod_names), RuntimeInitialization::Run)
    }

    fn from_replayed_images(path: &str, images: Images, shared: lean_rt::interp::SharedImports<MetaHost<C>>,
        initialized: ReplayImports, active_image_scope: Option<std::sync::Arc<[bool]>>) -> Box<Self> {
        Self::from_images_with_initialization(path, images, None, RuntimeInitialization::Replay(shared, initialized, active_image_scope))
    }

    fn from_images_with_initialization(path: &str, images: Images, mod_names: Option<Vec<String>>, initialization: RuntimeInitialization<C>) -> Box<Self> {
        let log_startup = std::env::var_os("LEAP_LOG_STARTUP").is_some();
        let mut t_phase = std::time::Instant::now();
        let mut log_meta = |label: &str| {
            if log_startup {
                eprintln!("  meta.{label}: {} ms", t_phase.elapsed().as_millis());
            }
            t_phase = std::time::Instant::now();
        };
        let (mut rt, im, replay, reused_scope, fresh) = match initialization {
            RuntimeInitialization::Run => {
                let (rt, im) = load_rt::<C>(images, None);
                (rt, im, None, None, true)
            }
            RuntimeInitialization::Replay(shared, replay, scope) => {
                let (rt, im) = load_rt::<C>(images, Some(shared));
                (rt, im, Some(replay), scope, false)
            }
        };
        log_meta("load_rt");
        let mod_names = mod_names.unwrap_or_else(|| im.modules().iter().map(|m| crate::name::lean_module_text(m.name)).collect());
        assert_eq!(mod_names.len(), im.modules().len(), "module name table length matches loaded images");
        let startup_runs = initialized_at_start_with_names(
            &im,
            Some(&mod_names),
            STARTUP_ROOTS.with(|c| c.borrow().clone()).as_deref(),
        );
        let program_order = PROGRAM_ROOTS.with(|c| c.borrow().clone()).map(|roots| {
            program_init_order(&im, &mod_names, &roots, &startup_runs)
        });
        let program_phase_masks = program_order.as_ref().map(|order| {
            let mut masks = vec![0u8; im.modules().len()];
            for &(image, phase) in order {
                masks[image] |= phase.bit();
            }
            masks
        });
        let mut active_scope: Option<std::sync::Arc<[bool]>> = reused_scope;
        if let Some(scope) = &active_scope { rt.host.active_image_scope = Some(std::sync::Arc::clone(scope)); }
        if let Some(replay) = replay {
            rt.install_initialized_constants(replay.values);
            rt.set_shared_refs(replay.shared_refs, lean_rt::interp::SharedRefRole::Reader);
            rt.init_order = replay.startup.into_iter().filter(|f| replay.private.contains(f)).collect();
            rt.host.pending_inits = replay.pending;
            rt.host.imported_regular_inits = replay.regular;
            rt.host.imported_regular_inits_ready = true;
            rt.host.imported_fns_len = replay.imported_fns_len;
            rt.host.pending_at_start = replay.pending_at_start;
        }
        if fresh && let Some((direct_names, reachable_names)) = DIRECT_IMPORTS.with(|d| d.borrow().clone()) {
            let runs_ref = &startup_runs;
            let in_scope: Vec<bool> = (0..im.modules().len())
                .map(|i| runs_ref[i] || reachable_names.contains(&mod_names[i]))
                .collect();
            let dup_hit = rt.ir_dup_collisions.iter().any(|&(a, b)| {
                in_scope.get(a as usize).copied().unwrap_or(false)
                    || in_scope.get(b as usize).copied().unwrap_or(false)
            });
            let link_hit = rt.extern_links.iter().any(|&(provider, consumer)| {
                !in_scope.get(provider as usize).copied().unwrap_or(false)
                    && in_scope.get(consumer as usize).copied().unwrap_or(false)
            });
            if dup_hit || link_hit {
                drop((rt, im));
                DIRECT_IMPORTS.with(|d| *d.borrow_mut() = None);
                let (fallback_images, fallback_names) = load_images_with_names(path, direct_names);
                return Self::from_images_with_names(path, fallback_images, fallback_names);
            }
            if in_scope.iter().any(|&ok| !ok) {
                rt.restrict_imported_modules(&im, &in_scope);
                let scope: std::sync::Arc<[bool]> = in_scope.into();
                rt.host.active_image_scope = Some(std::sync::Arc::clone(&scope));
                active_scope = Some(scope);
            }
        }
        // The owner manages the mappings. A reader must not evict its
        // directory pages while the next command is using them.
        if fresh {
            release_dependency_images();
            crate::build::startup_files::snapshot_before_release();
            let pack_span = startup_pack_span();
            image_index::release_ir_pages_outside(&im, pack_span);
            if pack_span.is_some() { release_startup_pack_pages(); }
        }
        alias_stock_names(&mut rt, path);
        crate::elab::return_freed_memory();
        log_meta("release_ir_pages");
        // Code prepared ahead of time, by content in this machine's cache: native code compiled from the IR of the
        // closure's modules (`lean-native`), and the interpreter's prepared code for the rest.
        let cache = cache_dir();
        crate::build::output::create_cache_dir(&cache);
        let slots = TrustedCacheDirs::native_slots();
        rt.set_slots_cache(lean_rt::native::SlotsCache { read_dirs: slots.read_dirs, write_dir: slots.write_dir });
        let (hashes_read, hashes_write) = trusted_cache_file("image-hashes");
        let mut hashes = lean_rt::native::HashCache::open(&hashes_read, hashes_write);
        // Hashing an image is once per file on a machine (`image-hashes`), uncharged as compiling native code is.
        // An artifact image's IR is its artifact's, which its hash names.
        let hashed: Vec<[u8; 32]> = crate::instr::uncharged(|| im.modules().iter().zip(&mod_names).map(|(m, name)| {
            artifact_ir_hash(name)
                .unwrap_or_else(|| hashes.hash(&m.path).unwrap_or_else(|e| panic!("{}: {e}", m.path.display())))
        }).collect());
        hashes.save();
        let prepared: Vec<_> = im.modules().iter().enumerate().zip(mod_names).zip(hashed).map(|(((idx, m), name), hash)| {
            let (begin, size) = m.mapped_ir().map_or((0, 0), |r| (r.begin, r.size));
            lean_rt::prepared::PreparedImage {
                name, begin, size, hash, module_idx: Some(idx),
            }
        }).collect();
        log_meta("image_hashes");
        let mode = native_mode();
        if mode != NativeMode::Off {
            // The toolchain's library compiles Lean's own modules and the meta layer's, as stock ships its own compiled;
            // the dependencies' code and the build's own run interpreted, as in stock.
            let lib = crate::instr::uncharged(|| toolchain_library(path, &mut hashes, mode == NativeMode::Profile));
            hashes.save();
            let images: NameMap<lean_rt::native::Image> = im.modules().iter().zip(&prepared).map(|(m, p)| {
                (NameKey::of(m.name), lean_rt::native::Image { hash: p.hash, begin: p.begin, size: p.size, module_idx: p.module_idx })
            }).collect();
            let mut image = |n: Ref<lean_rt::views::Name>| images.get(&NameRef(n)).map(|p| lean_rt::native::ModuleSource::Image(lean_rt::native::Image { hash: p.hash, begin: p.begin, size: p.size, module_idx: p.module_idx }));
            let before = lean_rt::native::resident();
            let loaded = rt.load_native(&lib, &mut image).unwrap_or_else(|e| panic!("native code: {e}"));
            if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
                eprintln!("[native] {} modules, {} functions indexed, resident +{} MB at load (+{} MB mapping the library); {} stale: {}", loaded.modules, loaded.functions,
                    lean_rt::native::resident().saturating_sub(before) >> 20, loaded.resident_open >> 20, loaded.stale.len(), loaded.stale.join(" "));
            }
            rt.host.native_lib = Some(lib);
            rt.host.native_stale = loaded.stale;
            let dup_mods: rustc_hash::FxHashSet<usize> = rt.ir_dup_collisions.iter()
                .flat_map(|&(a, b)| [a as usize, b as usize])
                .collect();
            let mut stock_so_cache = precompiled::StockPrecompiledCache::default();
            for (i, p) in prepared.iter().enumerate() {
                let module = p.name.as_str();
                if !precompiled::in_startup_scope(module) || dup_mods.contains(&i) { continue; }
                if !precompiled::is_precompiled(module) && !stock_so_cache.contains(&im.modules()[i].path, module) { continue; }
                let mod_name = im.module_name(i);
                let ir_root = im.ir(i).root();
                if let Some(decls) = lean_rt::images::Images::entries(ir_root, "Lean.IR.declMapExt") {
                    // The artifact directory has been released. Its IR region retains the
                    // section fingerprint used in lanes. Stock regions use file metadata
                    // for their fingerprints, so keep the full content hash for them.
                    let content = if artifact_ir(module) { im.modules()[i].ir_fingerprint() } else { p.hash };
                    // The private part's entries: its private declarations' exports with the others'.
                    let private = im.olean(i).unwrap_or_else(|e| panic!("{module}'s .olean: {e}"))[2].root();
                    let exports = precompiled::exports(lean_rt::images::Images::entries(private, "Lean.exportAttr"));
                    let decls = decls.as_array().expect("IR declarations array");
                    precompiled::install(&mut rt, module, mod_name, decls, &exports, content, true);
                }
            }
        }
        crate::elab::return_freed_memory();
        log_meta("load_native");
        rt.host.core_modules = prepared.iter().enumerate()
            .filter(|(_, p)| core_module(&p.name))
            .map(|(i, _)| i)
            .collect();
        let prepared_dirs = TrustedCacheDirs::for_subdir("prepared", Vec::new());
        rt.open_prepared(prepared_dirs.read_dirs, prepared_dirs.write_dir, prepared);
        TERM_ELAB_KINDS_READY.set(false);
        TERM_ELAB_KIND_CACHE.with(|c| c.borrow_mut().clear());
        rt.host.im = im;
        if !rt.ir_dup_collisions.is_empty() {
            env::register_dep_dup_fids(&mut rt);
        }
        // `getCurrNamespace` takes the context and state, the others an argument too.
        let methods = [("expandMacro?", 3), ("getCurrNamespace", 2), ("hasDecl", 3), ("resolveNamespace", 3), ("resolveGlobalName", 3)]
            .map(|(m, arity)| Obj::closure_of(rt.fun_id_of(Obj::<lean_rt::views::Name>::of_str(&format!("leap.macro.{m}")).borrow()), arity, Vec::new()));
        let methods = Obj::ctor(0, methods, 0);
        methods.mark_persistent();
        rt.host.macro_methods = methods;
        let ectors = ["bvar", "fvar", "mvar", "sort", "const", "app", "lam", "forallE", "letE", "lit", "mdata", "proj"];
        for (i, c) in ectors.iter().enumerate() {
            rt.host.hs.expr_ctor[i] = fun(&mut rt, &format!("Lean.Expr.{c}._override"));
        }
        for (i, c) in ["zero", "succ", "max", "imax", "param", "mvar"].iter().enumerate() {
            rt.host.hs.level_ctor[i] = fun(&mut rt, &format!("Lean.Level.{c}._override"));
        }
        // The `LeapMeta` build must be of the `LeapMeta.lean` this binary was compiled with.
        // Before the call stubs are checked against the build's declarations, so a stale build gets this message.
        let built = fun(&mut rt, "Leap.sourceText");
        let text = rt.call_objs(built, Vec::new()).unwrap_or_else(|t| panic!("meta layer: Leap.sourceText: {}", t.0));
        if text.borrow().str() != LEAP_META_SOURCE {
            panic!("meta layer: the LeapMeta build on LEAP_LEAN_PATH is not of this binary's LeapMeta.lean: run `lake build` in the lean-meta directory of the tree the binary was built from, and put that build on LEAP_LEAN_PATH");
        }
        rt.host.hs.level_data_fn = fun(&mut rt, "Lean.Level.data._override");
        rt.host.sync.f = state::Fns {
            add_mvar_decl: fun(&mut rt, "Lean.MetavarContext.addExprMVarDecl"),
            assign: fun(&mut rt, "Lean.assignExp"),
            mk_local_decl: fun(&mut rt, "Lean.LocalContext.mkLocalDecl"),
            mk_let_decl: fun(&mut rt, "Lean.LocalContext.mkLetDecl"),
            mk_aux_decl: fun(&mut rt, "Lean.LocalContext.mkAuxDecl"),
            lctx_empty: fun(&mut rt, "Lean.LocalContext.empty"),
            mctx_empty: {
                let f = fun(&mut rt, "Lean.instInhabitedMetavarContext");
                let empty = rt.call_objs(f, Vec::new()).unwrap_or_else(|t| panic!("meta layer: the empty MetavarContext: {}", t.0))
                    .downcast::<lean_rt::views::MetavarContext>().expect("the empty MetavarContext");
                Some(empty.persist())
            },
            phm_insert: fun(&mut rt, "Lean.PersistentHashMap.insert"),
            add_lmvar_decl: fun(&mut rt, "Lean.MetavarContext.addLevelMVarDecl"),
            assign_level: fun(&mut rt, "Lean.assignLevelMVarExp"),
            beq_mvar: fun(&mut rt, "Lean.instBEqMVarId"),
            hash_mvar: fun(&mut rt, "Lean.instHashableMVarId"),
        };
        rt.host.term_fns = Some(terms::Fns::resolve(&mut rt));
        rt.host.fns = HostFns { deriving_command: fun(&mut rt, "Leap.derivingCommand._boxed"), def_deriving_command: fun(&mut rt, "Leap.defDerivingCommand._boxed"), compile_command: fun(&mut rt, "Leap.compileCommand._boxed"), aux_lemma_cache: ["Lean.Meta.auxLemmasExt", "Leap.cachedAuxLemma"].map(|n| fun(&mut rt, n)), find_ir_decl: fun(&mut rt, "_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.findInterpDecl"), ir_uses: fun(&mut rt, "Leap.irUses"), export_ir_entries: fun(&mut rt, "_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.exportIREntries"), decoded_extensions: fun(&mut rt, "Leap.decodedExtensions"), options_empty: fun(&mut rt, "Lean.Options.empty"), changed_native_options: fun(&mut rt, "Leap.changedNativeOptions"), core_options: fun(&mut rt, "Leap.coreOptions"), phm_empty: fun(&mut rt, "Lean.PersistentHashMap.empty"), pexts_ref: fun(&mut rt, "Lean.persistentEnvExtensionsRef"), run_module_inits: fun(&mut rt, "Leap.runModuleInits"), scope_ops: fun(&mut rt, "Leap.scopeOps"), scoped_exts_ref: fun(&mut rt, "Lean.scopedEnvExtensionsRef"), parser_entries_command: fun(&mut rt, "Leap.parserEntriesCommand._boxed"), original_kind: fun(&mut rt, "Lean.getOriginalConstKind?"), io_error_to_string: fun(&mut rt, "IO.Error.toString"), compile_decls_in_place: fun(&mut rt, "Leap.compileDeclsInPlace"), realization_state: ["Leap.realizationState", "Leap.endRealizationState", "Leap.realizationSnapshot?", "Leap.replayRealizationSnapshot"].map(|n| fun(&mut rt, n)),
            pending_theorem_info: fun(&mut rt, "Leap.pendingTheoremInfo"),
            realization_helpers: ["Leap.realizationContext?", "Leap.emptyRealizationContexts", "Lean.Environment.enableRealizationsForConst", "Leap.insertRealizationContext", "Leap.realizeValueIsolated", "Leap.realizationNativeOptions"].map(|n| fun(&mut rt, n)),
            never_extract_attr: fun(&mut rt, "Lean.neverExtractAttr"),
           
            has_tag: fun(&mut rt, "Lean.TagAttribute.hasTag"),
            simp_pre_default: Some(rt.ir_fn().unwrap_or_else(|e| panic!("meta layer: {}", e.0))),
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
                .unwrap_or_else(|| leap_sys::process::current_exe().expect("the toolchain executable").display().to_string())
        };
        {
            let runs = startup_runs;
            // The images of the startup roots' closure run their initializers now ([`STARTUP_ROOTS`]). The regular
            // ones of the others wait for an import that reaches them, their declarations uninitialized until then;
            // their builtin ones run for a library's plugin alone, as an executable's unlinked modules' do not: such a
            // declaration is its body's value, as in stock's interpreter.
            let origins = std::mem::take(&mut rt.init_origins);
            if !origins.is_empty() {
                assert_eq!(origins.len(), rt.init_order.len(), "an origin for each imported initializer");
                let order = std::mem::take(&mut rt.init_order);
                let mut program_inits_by_image: FxHashMap<usize, Vec<(u32, bool, bool)>> = FxHashMap::default();
                let mut meta_inits_by_image: FxHashMap<usize, rustc_hash::FxHashSet<u32>> = FxHashMap::default();
                for (f, (image, regular)) in order.into_iter().zip(origins) {
                    if active_scope.as_ref().is_some_and(|s| !s.get(image).copied().unwrap_or(false)) {
                        rt.inits.remove(&f);
                        continue;
                    }
                    if regular {
                        rt.host.imported_regular_inits.insert(f);
                    }
                    if runs[image] {
                        rt.init_order.push(f);
                        continue;
                    }
                    let init = rt.inits.remove(&f);
                    let mask = program_phase_masks.as_ref().map_or(0, |m| m[image]);
                    let is_meta = if mask != 0 && (mask & ProgramInitPhase::All.bit()) == 0 {
                        meta_inits_by_image
                            .entry(image)
                            .or_insert_with(|| image_meta_inits(&rt, image))
                            .contains(&f)
                    } else {
                        false
                    };
                    let runs_in_program = (mask & ProgramInitPhase::All.bit()) != 0
                        || ((mask & ProgramInitPhase::Runtime.bit()) != 0
                            && ProgramInitPhase::Runtime.runs(regular, is_meta))
                        || ((mask & ProgramInitPhase::Comptime.bit()) != 0
                            && ProgramInitPhase::Comptime.runs(regular, is_meta));
                    if runs_in_program {
                        if let Some(init) = init { rt.uninitialized.insert(f, init); }
                        program_inits_by_image.entry(image).or_default().push((f, regular, is_meta));
                        if regular {
                            rt.host.pending_inits.entry(image).or_default().push(f);
                        }
                    } else if regular {
                        if let Some(init) = init { rt.uninitialized.insert(f, init); }
                        rt.host.pending_inits.entry(image).or_default().push(f);
                    } else {
                        rt.host.builtin_inits.entry(image).or_default().push((f, init));
                    }
                }
                if let Some(program_order) = &program_order {
                    for &(image, phase) in program_order {
                        let inits = program_inits_by_image
                            .get(&image)
                            .map(|entries| {
                                entries
                                    .iter()
                                    .filter(|&&(_, regular, is_meta)| phase.runs(regular, is_meta))
                                    .map(|&(f, _, _)| f)
                                    .collect()
                            })
                            .unwrap_or_default();
                        rt.host.program_inits.push((image, inits));
                    }
                }
                rt.host.pending_at_start = rt.host.pending_inits.values().map(Vec::len).sum();
                rt.host.imported_regular_inits_ready = true;
                rt.host.imported_fns_len = rt.fns.len();
            } else if let Some(program_order) = &program_order {
                for &(image, _) in program_order {
                    rt.host.program_inits.push((image, Vec::new()));
                }
            }
            let t = std::time::Instant::now();
            let n = rt.init_order.len();
            rt.host.parser_collectors = parser_ext::Collectors::lookup(&rt);
            let failed = rt.run_inits();
            rt.host.parser_collectors = None;
            rt.host.initializer_failures.extend(failed.iter().cloned());
            rt.release_prepared_cache();
            if std::env::var_os("LEAP_TRACE_META").is_some() || crate::cli::is_verbose() {
                eprintln!("meta layer: ran {n} initializers in {:?}, {} failed", t.elapsed(), failed.len());
                for f in &failed {
                    eprintln!("[init] failed: {f}");
                }
            }
            if fresh {
                let initialized_modules: Vec<Obj<lean_rt::views::Name>> = (0..rt.host.im.modules().len()).filter(|&i| runs[i])
                    .map(|i| rt.host.im.module_name(i).to_owned()).collect();
                let initialized_modules = Obj::array_of(initialized_modules.into_iter());
                let out = lean_rt::calls::init_runtime(&mut rt, initialized_modules.borrow(), lean_rt::typed::Erased)
                    .unwrap_or_else(|t| panic!("meta layer: Leap.initRuntime: {}", t.0));
                io_value(&mut rt, out, "the import runtime").unwrap_or_else(|t| panic!("meta layer: {}", t.0));
                env::set_rand_seed(&mut rt, BUILD_RAND_SEED).unwrap_or_else(|t| panic!("meta layer: IO.setRandSeed: {}", t.0));
            }
        }
        log_meta("resolve_and_inits");
        save_region_headers();
        let macro_attr = lean_rt::calls::macro_attribute(&mut rt).expect("the macro attribute");
        let tactic_attr = lean_rt::calls::tactic_elab_attribute(&mut rt).expect("a builtin elaborator attribute");
        let term_attr = lean_rt::calls::term_elab_attribute(&mut rt).expect("a builtin elaborator attribute");
        if file_build() {
            rt.host.macro_extension = Some(env::State::of(macro_attr.borrow().ext().ext().to_env_extension().erase()));
            rt.host.tactic_extension = Some(env::State::of(tactic_attr.borrow().ext().ext().to_env_extension().erase()));
            rt.host.term_extension = Some(env::State::of(term_attr.borrow().ext().ext().to_env_extension().erase()));
            let decls = lean_rt::calls::get_option_decls(&mut rt, lean_rt::typed::Erased).expect("frontend option declarations");
            rt.host.frontend_option_decls = Some(io_value(&mut rt, decls, "frontend option declarations").expect("frontend option declarations"));
        }
        let builtins = lean_rt::calls::do_elem_builtin_table(&mut rt, lean_rt::typed::Erased).expect("builtin do elaborator table");
        rt.host.do_builtins = Some(io_value(&mut rt, builtins, "builtin do elaborators").expect("builtin do elaborators"));
        rt.host.keyed_attrs[Table::Macros as usize] = Some(macro_attr);
        rt.host.keyed_attrs[Table::Tactics as usize] = Some(tactic_attr);
        rt.host.keyed_attrs[Table::Commands as usize] = Some(lean_rt::calls::command_elab_attribute(&mut rt).expect("a builtin elaborator attribute"));
        rt.host.keyed_attrs[Table::Terms as usize] = Some(term_attr);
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
        rt.host.diagnostic_file = Some(messages::initial_file(&mut rt)
            .unwrap_or_else(|t| panic!("meta layer: {}", t.0)));
        rt.host.exts.finish_bootstrap();
        let m = Box::new(Meta { rt });
        m.rt.install_segv_handler();
        m
    }

    /// `Macro.Context` for a macro expansion at `stx`.
    fn macro_context(&mut self, stx: Obj<lean_rt::views::Syntax>, scope: u64) -> Obj<lean_rt::views::MacroContext> {
        let module = self.rt.elab().main_module();
        let qctx = crate::elab::hygiene::quot_context(module);
        let qctx = syntax::lean_name_owned(&mut self.rt.host, qctx);
        Obj::<lean_rt::views::MacroContext>::new(self.rt.host.macro_methods.clone(), qctx, Obj::<lean_rt::view::Nat>::of_u64(scope), Obj::<lean_rt::view::Nat>::small(0), Obj::<lean_rt::view::Nat>::small(512), stx)
    }

    /// The entries of `table` for `kind` whose scope is active, newest first.
    /// The declaration of the function `f`, from its Lean name's components (its text may not parse back).
    pub(super) fn decl_name(&mut self, f: u32) -> crate::name::Name {
        let o = self.rt.fns[f as usize].name();
        syntax::native_name_ref(&mut self.rt.host, o)
    }

    fn applicable(&mut self, which: Table, table: &NameMap<Vec<Entry>>, kind: NameRef<'_>) -> Vec<u32> {
        let mut fs = self.build_entries(which, kind, table.get(&kind).map_or(&[][..], |es| es.as_slice()));
        let Some(es) = table.get(&kind) else { return fs };
        let e = self.rt.elab();
        let active: Vec<String> = e.command.scope.active.iter().map(|n| e.m.st_ref().names.display(*n)).collect();
        let visible = &self.rt.host.exts.states.visible;
        let build_entries = fs.len();
        let mut imported: smallvec::SmallVec<[(u32, usize); 8]> = smallvec::SmallVec::new();
        let mut first_mod: Option<usize> = None;
        let mut multi_mod = false;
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
            if *module != usize::MAX {
                match first_mod {
                    None => first_mod = Some(*module),
                    Some(m) if m != *module => multi_mod = true,
                    _ => {}
                }
            }
            imported.push((*f, *module));
        }
        if multi_mod && let Some(ranks) = env::visible_image_ranks(&mut self.rt) {
            order_applicable_entries(&mut imported, ranks);
        }
        fs.extend(imported.into_iter().map(|(f, _)| f));
        fs
    }

    /// The entries of `which`'s attribute for syntax kind `kind` that the build's modules and the current one add, as
    /// Lean's environment of the current module has them (`Leap.keyedDecls`), the latest first: those naming a
    /// declaration of a build module the module sees, and those the dependencies' (`imported`) do not hold, whichever module declares the
    /// elaborator (a `local` attribute of the module's naming a dependency's, as `suppress_compilation` adds). They come
    /// after every dependency's.
    fn build_entries(&mut self, which: Table, kind: NameRef<'_>, imported: &[Entry]) -> Vec<u32> {
        if !file_build() {
            return Vec::new();
        }
        let rt = &mut self.rt;
        let module = rt.elab().module;
        let kind = kind.0;
        let decls = env::environment(rt, module).and_then(|env| {
            let table = Obj::<lean_rt::view::Nat>::small(which as usize);
            let out = lean_rt::calls::keyed_decls(rt, env.into_obj(), table.borrow(), kind, lean_rt::typed::Erased)?;
            io_value(rt, out, "an attribute's entries")
        }).unwrap_or_else(|Trap(t)| panic!("meta layer: keyedDecls: {t}"));
        let mut fs = Vec::new();
        for d in decls.borrow().iter() {
            // A build module's declaration the module does not see is not its: whether the build's process holds it
            // depends on which modules it restored before (the zygote's, for the module it forks).
            let build = env::is_build_constant(rt, d) && {
                let c = syntax::native_name_ref(&mut rt.host, d);
                rt.elab().m.sees_name_in_view(c)
            };
            let f = rt.fun_id_of(d);
            if build || !imported.iter().any(|e| e.0 == f) {
                fs.push(f);
            }
        }
        fs
    }

    /// Expand `stx` (a Lean `Syntax`, consumed) with the first macro of its kind that applies: `Ok(None)` when none
    /// does.
    /// `expandMacroImpl?`: the expansion of `stx` by the latest macro of its kind that does not reject it, with the
    /// macro's declaration when it is not builtin (the one `liftMacroM` records, `expandedMacroDecls`).
    fn expand(&mut self, stx: Obj<lean_rt::views::Syntax>) -> Result<Option<(Obj<lean_rt::views::Syntax>, Option<crate::name::Name>)>, MacroError> {
        let kind_obj = match stx.borrow().view() {
            lean_rt::views::SyntaxView::Node(node) => node.kind().to_owned(),
            lean_rt::views::SyntaxView::Ident(_) => {
                let k = self.rt.elab().k.ident;
                syntax::lean_name_owned(&mut self.rt.host, k)
            }
            lean_rt::views::SyntaxView::Missing => {
                let k = self.rt.elab().k.missing;
                syntax::lean_name_owned(&mut self.rt.host, k)
            }
            lean_rt::views::SyntaxView::Atom(atom) => {
                let s = atom.val().as_str().to_owned();
                let k = self.rt.elab().m.st().names.str(crate::name::Name::ANON, &s);
                syntax::lean_name_owned(&mut self.rt.host, k)
            }
        };
        let kind = NameRef(kind_obj.borrow());
        let table = take_keyed_table(&mut self.rt, Table::Macros);
        let fns: Vec<(u32, bool, bool)> = self.applicable(Table::Macros, &table, kind).into_iter()
            .map(|f| (f, self.is_core(&table, kind, f), table.get(&kind).into_iter().flatten().any(|e| e.0 == f && e.2 == usize::MAX)))
            .collect();
        put_keyed_table(&mut self.rt, Table::Macros, table);
        // Lean's own macros run interpreted are reported as its core tactics are.
        let label = format!("macro {}", name_string(kind.0));
        for (f, core, builtin) in fns {
            if let Some(e) = self.core_run(core, &label, |me| me.expand_one(f, stx.clone()))? {
                let decl = (!builtin).then(|| self.decl_name(f));
                return Ok(Some((e, decl)));
            }
        }
        Ok(None)
    }

    /// The entries of `kind` in `table` that dependencies declare and that apply in the current scope, the latest
    /// first: Lean's own (builtin ones and those of its toolchain's modules) are core elaboration, the native
    /// elaborator's, which reports a kind it lacks as unsupported.
    fn imported(&mut self, table: Table, kind: NameRef<'_>) -> Vec<u32> {
        let t = take_keyed_table(&mut self.rt, table);
        let core = &self.rt.host.core_modules;
        let lean: rustc_hash::FxHashSet<u32> = t.get(&kind).into_iter().flatten().filter(|e| e.2 == usize::MAX || core.contains(&e.2)).map(|e| e.0).collect();
        let fs: Vec<u32> = self.applicable(table, &t, kind).into_iter().filter(|f| !lean.contains(f)).collect();
        for &f in &fs {
            if let Some(e) = t.get(&kind).and_then(|es| es.iter().find(|e| e.0 == f)) {
                assert!(e.2 != usize::MAX && !self.rt.host.core_modules.contains(&e.2), "meta layer: a core elaborator of {} selected", name_string(kind.0));
            }
        }
        put_keyed_table(&mut self.rt, table, t);
        fs
    }

    /// Whether `f`, an entry of `kind` in `table`, is Lean's own: builtin or of its toolchain's modules.
    fn is_core(&self, table: &NameMap<Vec<Entry>>, kind: NameRef<'_>, f: u32) -> bool {
        table.get(&kind).into_iter().flatten().any(|e| e.0 == f && (e.2 == usize::MAX || self.rt.host.core_modules.contains(&e.2)))
    }

    /// Run `go` as a run of Lean's own tactic or tactic macro of `kind` when `core`: its instructions are recorded
    /// for the declaration unless it runs inside another.
    fn core_run<T>(&mut self, core: bool, kind: &str, go: impl FnOnce(&mut Self) -> T) -> T {
        if !core {
            return go(self);
        }
        if !crate::instr::enabled() {
            return go(self);
        }
        let t = crate::instr::count();
        self.rt.host.core_depth += 1;
        let r = go(self);
        self.rt.host.core_depth -= 1;
        if self.rt.host.core_depth == 0 {
            self.rt.host.core_tactics.push((kind.to_string(), crate::instr::delta(crate::instr::count(), t)));
        }
        r
    }

    /// Lean's own entries of `kind` in `table` (builtin, or of its toolchain's modules) that apply in the current scope,
    /// the latest first: they run on the meta layer when the native elaborator has none for the kind.
    fn core_imported(&mut self, which: Table, kind: NameRef<'_>) -> Vec<u32> {
        let t = take_keyed_table(&mut self.rt, which);
        let fs: Vec<u32> = self.applicable(which, &t, kind).into_iter().filter(|&f| self.is_core(&t, kind, f)).collect();
        put_keyed_table(&mut self.rt, which, t);
        fs
    }

    /// The macros of `kind` that apply in the current scope, the latest first.
    fn macro_fns(&mut self, kind: NameRef<'_>) -> Vec<u32> {
        let table = take_keyed_table(&mut self.rt, Table::Macros);
        let ms = self.applicable(Table::Macros, &table, kind);
        put_keyed_table(&mut self.rt, Table::Macros, table);
        ms
    }

    /// Synchronize cached lookups for `which` (`Table::Macros`, `Table::Tactics` or `Table::Terms`) against the
    /// environment's extension state, bumping `handler_state_version` when one of the first two changed.
    fn sync_keyed_state(&mut self, which: Table) {
        let ext = match which {
            Table::Macros => self.rt.host.macro_extension.clone(),
            Table::Tactics => self.rt.host.tactic_extension.clone(),
            Table::Terms => self.rt.host.term_extension.clone(),
            Table::Commands => None,
        };
        let Some(ext) = ext else { return };
        let rt = &mut self.rt;
        if matches!(which, Table::Terms) {
            let mark = env::live_state_mark(rt, ext.ref_handle());
            if mark.is_some() && mark == rt.host.term_mark { return; }
            rt.host.term_mark = mark;
        }
        let module = rt.host.elab_ref().module;
        let state = env::live_built_state(rt, ext.ref_handle(), module)
            .unwrap_or_else(|e| panic!("meta layer: keyed attribute state: {e:?}"));
        if matches!(which, Table::Terms) {
            use lean_rt::views::{PersistentEnvExtensionState, ScopedStateStack};
            rt.host.lacks_term_state = state.is_none();
            let Some(state) = state else { return };
            let state: lean_rt::obj::Ref<'_, PersistentEnvExtensionState<Any, ScopedStateStack<Any, Any, Any>>> =
                state.ref_handle().downcast().expect("a scoped extension's state");
            let entries = state.state().state_stack().uncons().map(|(top, _)| top.state());
            if entries.map(|e| e.addr()) != rt.host.term_entries.as_ref().map(|e| e.borrow().addr()) {
                rt.host.term_entries = entries.map(|e| e.to_owned());
                TERM_ELAB_KIND_CACHE.with(|c| c.borrow_mut().clear());
            }
            return;
        }
        let (cached, core_kinds) = match which {
            Table::Macros => (&mut rt.host.macro_state, &mut rt.host.core_macro_kinds),
            Table::Tactics => (&mut rt.host.tactic_state, &mut rt.host.core_tactic_kinds),
            _ => unreachable!(),
        };
        if state != *cached {
            core_kinds.clear();
            *cached = state;
            rt.host.handler_state_version = rt.host.handler_state_version.wrapping_add(1);
        } else if state.is_none() && !core_kinds.is_empty() {
            core_kinds.clear();
        }
    }

    /// Synchronize cached lookups for `macroAttribute`, `tacticElabAttribute` and `termElabAttribute` and return
    /// the shared monotonic version of the first two.
    fn sync_handler_states(&mut self) -> u64 {
        self.sync_keyed_state(Table::Macros);
        self.sync_keyed_state(Table::Tactics);
        self.sync_keyed_state(Table::Terms);
        self.rt.host.handler_state_version
    }

    /// Whether `native_kind` has an applicable entry in `which` (`Table::Macros` or `Table::Tactics`)
    /// declared outside Lean's core (`Init`, `Std`, `Lean`, `Lake`).
    fn has_dependency_keyed(&mut self, which: Table, native_kind: crate::name::Name) -> bool {
        self.sync_keyed_state(which);
        let in_core_cache = match which {
            Table::Macros => self.rt.host.core_macro_kinds.contains(&native_kind),
            Table::Tactics => self.rt.host.core_tactic_kinds.contains(&native_kind),
            _ => false,
        };
        if in_core_cache { return false; }
        let kind = NameRef(syntax::lean_name_ref(&mut self.rt.host, native_kind));
        let table = take_keyed_table(&mut self.rt, which);
        let added = self.build_entries(which, kind, table.get(&kind).map_or(&[][..], |es| es.as_slice()));
        if !added.is_empty() {
            put_keyed_table(&mut self.rt, which, table);
            return true;
        }
        let core = &self.rt.host.core_modules;
        if !table.get(&kind).is_some_and(|es| es.iter().any(|e| e.2 != usize::MAX && !core.contains(&e.2))) {
            match which {
                Table::Macros => { self.rt.host.core_macro_kinds.insert(native_kind); }
                Table::Tactics => { self.rt.host.core_tactic_kinds.insert(native_kind); }
                _ => {}
            }
            put_keyed_table(&mut self.rt, which, table);
            return false;
        }
        let fs = self.applicable(which, &table, kind);
        let r = fs.iter().any(|&f| !self.is_core(&table, kind, f));
        put_keyed_table(&mut self.rt, which, table);
        r
    }

    /// Whether `native_kind` has an applicable macro declared outside Lean's core (`Init`, `Std`, `Lean`, `Lake`).
    fn has_dependency_macro(&mut self, native_kind: crate::name::Name) -> bool {
        self.has_dependency_keyed(Table::Macros, native_kind)
    }

    /// Expand `stx` (consumed) with the macro `f`: `Ok(None)` when it throws `unsupportedSyntax`.
    fn expand_one(&mut self, f: u32, stx: Obj<lean_rt::views::Syntax>) -> Result<Option<Obj<lean_rt::views::Syntax>>, MacroError> {
        self.expand_one_in(f, stx, super::hygiene::QuotationScope::Fresh)
    }

    fn expand_one_in(&mut self, f: u32, stx: Obj<lean_rt::views::Syntax>, scope: super::hygiene::QuotationScope) -> Result<Option<Obj<lean_rt::views::Syntax>>, MacroError> {
        use lean_rt::typed::Value;
        use lean_rt::views::{MacroExceptionView, StateResultView};
        let (current, next) = scope.current_and_next();
        let ctx = self.macro_context(stx.clone(), current);
        let st = Obj::<lean_rt::views::MacroState>::new(Obj::<lean_rt::view::Nat>::of_u64(next), Obj::list_of(std::iter::empty()), Obj::list_of(std::iter::empty()));
        let r = env::handler_code(&mut self.rt, f).and_then(|f| self.rt.call_values(f, vec![Value::Obj(stx.clone().erase()), Value::Obj(ctx.erase()), Value::Obj(st.erase())]))
            .map_err(|t| {
                let message = if t.is_missing_extern() { t.0 } else { format!("meta layer: {}", t.0) };
                MacroError { message, at: None }
            })?;
        let r: Obj<MacroResult> = r.downcast().map_err(|t| MacroError { message: format!("meta layer: {t}"), at: None })?;
        let (value, state) = match r.borrow().view() {
            StateResultView::Ok(v) => (Ok(v.field0()), v.field1()),
            StateResultView::Error(e) => (Err(e.field0()), e.field1()),
        };
        // `expandMacroImpl?` catches unsupported syntax inside `MacroM` and retains its fresh scopes.
        // `adaptMacro` lifts one tactic macro directly, so `liftMacroM` commits only a successful run.
        if (value.is_ok() || matches!(scope, super::hygiene::QuotationScope::Fresh))
            && let Err(Trap(message)) = advance_macro_scope(state.macro_scope())
        {
            return Err(MacroError { message, at: None });
        }
        match value {
            Ok(v) => {
                // `liftMacroM`'s traces: what the expansion recorded with `Macro.trace`, in its order.
                let traces = state.trace_msgs();
                if traces.uncons().is_some() {
                    let reference = syntax::of_lean(&mut self.rt.host, stx.borrow().erase()).map_err(|Trap(message)| MacroError { message, at: None })?;
                    let lctx = self.rt.elab().m.lctx();
                    let traces = traces.to_owned();
                    let emitted = messages::run_frame(&mut self.rt, &reference, lctx, &[], |rt, spec| lean_rt::calls::macro_traces(rt, spec, traces, lean_rt::typed::Erased));
                    if let Err(e) = emitted {
                        let message = self.rt.elab().ex_text(&e);
                        return Err(MacroError { message, at: None });
                    }
                }
                Ok(Some(v.to_owned()))
            }
            Err(e) => match e.view() {
                MacroExceptionView::UnsupportedSyntax => Ok(None),
                MacroExceptionView::Error(e) => match syntax::of_lean(&mut self.rt.host, e.field0().erase()) {
                    Ok(at) => Err(MacroError { message: e.field1().as_str().to_string(), at: Some(at) }),
                    Err(Trap(message)) => Err(MacroError { message, at: None }),
                },
            },
        }
    }

    /// Run the command elaborator `f` on `stx` (consumed): `Ok(Some(records))`, the records of what it added to
    /// extensions (its constants are added as it adds them), or `Ok(None)` when it throws `unsupportedSyntax`.
    fn run_command(&mut self, f: u32, stx: Obj<lean_rt::views::Syntax>) -> Result<Option<Vec<LeanRecord>>, String> {
        let cmd = env::handler_code(&mut self.rt, f).and_then(|f| closure(&mut self.rt, f)).map_err(|Trap(t)| format!("meta layer: {t}"))?;
        self.run_lean_command(stx.clone(), |rt, spec| {
            let cmd = scopes::frame_elaborator(rt, cmd.clone())?;
            lean_rt::calls::run_command(rt, spec, cmd, stx.clone(), lean_rt::typed::Erased)
        })
    }

    /// Run `LeapMeta.runCommand` or one like it (`run`) in the frame of the native elaborator's state, its arguments
    /// `lead` after the frame, on the syntax `ref_stx` (consumed): what `run_command` gives. The errors it logged stay
    /// in the command's messages, as Lean's command loop leaves them, and fail the command at its end.
    fn run_lean_command(
        &mut self,
        ref_stx: Obj<lean_rt::views::Syntax>,
        run: impl FnMut(&mut Rt<MetaHost<C>>, Obj<lean_rt::views::FrameSpec>) -> lean_rt::interp::R<Obj<lean_rt::view::IoResult<CommandOut>>>,
    ) -> Result<Option<Vec<LeanRecord>>, String> {
        self.run_lean_command_in(crate::meta::Ctx(0), ref_stx, run)
    }

    fn run_lean_command_in(
        &mut self,
        frame_lctx: crate::meta::Ctx,
        ref_stx: Obj<lean_rt::views::Syntax>,
        run: impl FnMut(&mut Rt<MetaHost<C>>, Obj<lean_rt::views::FrameSpec>) -> lean_rt::interp::R<Obj<lean_rt::view::IoResult<CommandOut>>>,
    ) -> Result<Option<Vec<LeanRecord>>, String> {
        self.run_lean_command_impl(
            |rt| frame::spec(rt, frame::FrameIn { lctx: frame_lctx, roots: &[], ref_stx, command: true }),
            run,
            |rt, before, after, parser| take_up_environment(rt, before, after, Some(parser)),
        )
    }

    /// Run a Lean command in a frame of its own, which `frame` makes. The tactic or term the engine elaborates can need one
    /// (`open … in tac` runs the linter of `open`) while Lean code waits for it: that code's contexts are set aside
    /// meanwhile.
    fn run_lean_command_impl<T>(
        &mut self,
        frame: impl FnOnce(&mut Rt<MetaHost<C>>) -> lean_rt::interp::R<Obj<lean_rt::views::FrameSpec>>,
        run: impl FnMut(&mut Rt<MetaHost<C>>, Obj<lean_rt::views::FrameSpec>) -> lean_rt::interp::R<Obj<lean_rt::view::IoResult<CommandOut>>>,
        complete: impl FnOnce(&mut Rt<MetaHost<C>>, &env::State, Ref<'_>, (usize, usize)) -> Result<T, String>,
    ) -> Result<Option<T>, String> {
        let generation = self.rt.elab().reset_generation;
        let caller = self.rt.host.sync.suspend();
        let result = self.run_lean_command_framed(frame, run, complete);
        // In a task, the caller's declaration can end meanwhile, and its contexts' terms with it.
        if self.rt.elab().reset_generation == generation {
            state::resume(&mut self.rt, caller);
        }
        result
    }

    /// `run_lean_command_impl` outside every other frame.
    fn run_lean_command_framed<T>(
        &mut self,
        frame: impl FnOnce(&mut Rt<MetaHost<C>>) -> lean_rt::interp::R<Obj<lean_rt::views::FrameSpec>>,
        mut run: impl FnMut(&mut Rt<MetaHost<C>>, Obj<lean_rt::views::FrameSpec>) -> lean_rt::interp::R<Obj<lean_rt::view::IoResult<CommandOut>>>,
        complete: impl FnOnce(&mut Rt<MetaHost<C>>, &env::State, Ref<'_>, (usize, usize)) -> Result<T, String>,
    ) -> Result<Option<T>, String> {
        let rt = &mut self.rt;
        let tr = |Trap(t)| format!("meta layer: {t}");
        let module_n = rt.elab().module;
        let env0_root = env::environment(rt, module_n).map_err(tr)?;
        let epoch0 = rt.host.exts.newest_epoch();
        let xcache_stored0 = rt.elab().m.engine().xcache_stored();
        let forwarded0 = env::forwarded_mark(rt);
        let mark0 = rt.elab().realized_undo.len();
        // If the command does not run a native declaration that
        // resets the arena, restore the caller's context and metavariable baseline afterward.
        let lctx = rt.elab().m.lctx();
        let generation = rt.elab().reset_generation;
        // The command's native runs see the scope's instances and unification hints, as a native command's do
        // (`Scope::sync`): an `open … in` before it has changed them.
        let e = rt.elab();
        e.command.scope.sync(&mut e.m);
        let spec = frame(rt).map_err(tr)?;
        // The command's state starts with the module's quotation contexts. After the command, those and the next macro scope
        // are the ones in the state it ends in; one that declines the syntax or fails leaves them as they are here.
        let quot_module = rt.elab().main_module();
        let mut spec = spec.into_mut();
        spec.set_used_quot_ctxts(used_quot_ctxts(rt).map_err(tr)?);
        if let Some(context) = super::hygiene::command_quot_context(quot_module) {
            spec.set_command_quot_context(Obj::some(syntax::lean_name_owned(&mut rt.host, context)));
        }
        let spec = spec.into_obj();
        let quotation = super::hygiene::command_quotation(quot_module);
        let command = std::mem::replace(&mut rt.host.command, true);
        let queued = rt.elab().aux_decls.len();
        let commits_before = rt.elab().command_aux_commits.len();
        let parser_before = rt.elab().effects.parser.len();
        let applied_before = rt.host.applied_parser_effects.len();
        let aux = std::mem::replace(&mut rt.host.command_aux, queued);
        let frames0 = std::mem::take(&mut rt.host.exts.constants.frames_epoch);
        let parent_scope_frame = rt.host.scope_frame.replace(scopes::CommandFrame::default());
        rt.host.lean_commands += 1;
        let r = run(rt, spec);
        rt.host.lean_commands -= 1;
        super::hygiene::set_command_quotation(quot_module, quotation);
        rt.host.parsing.parsed_header = None;
        let mut scope_frame = std::mem::replace(&mut rt.host.scope_frame, parent_scope_frame).unwrap();
        scope_frame.end_state();
        rt.host.exts.constants.frames_epoch = frames0;
        rt.host.command_aux = aux;
        rt.host.command = command;
        rt.elab().command_aux_commits.truncate(commits_before);
        let r = r.map_err(|t| trap_message(rt, t));
        if rt.elab().reset_generation == generation {
            state::restore_base(rt);
            rt.elab().m.set_lctx(lctx);
        }
        rt.host.sync.clear();
        // The constants Lean code added that the command's environment does not keep, and the extension states of
        // the commands it elaborated natively that it does not keep: the environment of a command that declines or
        // traps is discarded (the one it started from is kept), and the one a command leaves, with or without errors,
        // drops what it restored away (`withoutModifyingEnv`).
        let drop = |rt: &mut Rt<MetaHost<C>>, env: Ref<'_>| -> Result<(), String> {
            let left = env::Env::of(env).map_err(|lean_rt::interp::Trap(t)| t)?;
            if rt.elab().reset_generation == generation {
                // The environment the command started in, or one beside those its requests added to.
                let all = env.same(env0_root.ref_handle());
                let back: Vec<_> = rt.elab().realized_undo.iter().skip(mark0).map(|undo| undo.name).collect();
                let back = back.into_iter().filter(|&n| all || env::lacks_reuse(rt, left, n)).collect();
                rt.elab().restore_async_views(mark0, &back);
            }
            env::end_forwarded(rt, forwarded0, left);
            if forget_unseen(rt, epoch0, env)? {
                rt.elab().m.engine().xcache_keep_stored_by(xcache_stored0);
            }
            // The local entries the scope stack holds now are the engine's: those its Lean frames' environments
            // brought in force for them are gone with the frames.
            let e = rt.elab();
            e.command.scope.sync(&mut e.m);
            Ok(())
        };
        let failed = |rt: &mut Rt<MetaHost<C>>, scope_frame: scopes::CommandFrame, error: String| -> Result<Option<T>, String> {
            rt.host.applied_parser_effects.truncate(applied_before);
            scope_frame.restore(rt, env0_root.ref_handle());
            scopes::end_command(rt);
            drop(rt, env0_root.ref_handle())?;
            Err(error)
        };
        let r = match r {
            Ok(r) => r,
            Err(m) => return failed(rt, scope_frame, m),
        };
        // `EST.Out.ok (Option (Environment × Nat × Array InfoTree × Option (List Scope)))`, `none` when the
        // elaborator rejects the syntax.
        let out = match r.into_result() {
            Ok(out) => out,
            Err(e) => {
                let error = env::io_error_trap::<C, ()>(rt, e.into_raw(), "a command").map_err(tr).unwrap_err();
                return failed(rt, scope_frame, error);
            }
        };
        let Some(t) = out.borrow().get() else {
            rt.host.applied_parser_effects.truncate(applied_before);
            scope_frame.restore(rt, env0_root.ref_handle());
            scopes::end_command(rt);
            drop(rt, env0_root.ref_handle())?;
            return Ok(None);
        };
        let (env1, tail) = (t.fst(), t.snd());
        let next = match macro_scope(tail.fst()) {
            Ok(next) => next,
            Err(error) => return failed(rt, scope_frame, tr(error)),
        };
        let used = super::hygiene::Contexts::of_names(tail.snd().fst());
        let (trees, scopes) = (tail.snd().snd().fst(), tail.snd().snd().snd());
        // The scopes the command changed are the native elaborator's from now on (a command Lean code runs, or
        // `modifyScope`, opened, closed or changed them).
        match scopes.get() {
            None => scope_frame.restore(rt, env1),
            Some(scopes) => {
                scopes::keep(rt);
                let applied = scopes::set_native(rt, scopes).map_err(tr).and_then(|r| r.map_err(|e| format!("{e:?}")));
                if let Err(error) = applied {
                    return failed(rt, scope_frame, error);
                }
                scopes::follow(rt, env1);
                // A command of the file's: the scopes it leaves are the parser's. Commands Lean code runs leave
                // theirs to their caller.
                if rt.host.forward_depth == 0 {
                    let seen: FxHashMap<_, _> = env::layers_seen_by(rt, env1).into_iter().flatten().collect();
                    rt.elab().follow_lean_scopes(&|layer| seen.get(&layer).copied());
                }
            }
        }
        scopes::end_command(rt);
        // The info trees the command recorded, the native elaborator's where it ran the code.
        let trees = info::lean_trees(trees);
        let mut held = info::custom_values(trees.iter().map(|t| t.0.borrow()).collect());
        rt.elab().push_lean_info_trees(trees);
        // The proof trees behind the holes of those trees, which the command's state kept lazily.
        let lazy = lean_rt::calls::take_forwarded_lazy_info(rt, lean_rt::typed::Erased)
            .and_then(|out| io_value(rt, out, "the forwarded command's proof trees")).map_err(tr)?;
        held.extend(info::custom_values(lazy.borrow().iter().map(|p| p.snd()).collect()));
        rt.elab().command.hold(held);
        let bodies: Vec<_> = lazy.borrow().iter().map(|p| crate::elab::info_tree::LazyBody(p.fst().to_owned(), crate::elab::info_tree::LeanTree(p.snd().to_owned()))).collect();
        rt.elab().info.lazy.extend(bodies);
        drop(rt, env1)?;
        let completed = env::State::from(env::completed_environment(rt, env0_root.ref_handle(), env::Env::of(env1).map_err(|lean_rt::interp::Trap(t)| t)?).map_err(tr)?);
        super::hygiene::set_command_quotation(quot_module, super::hygiene::CommandQuotation { used, next });
        complete(rt, &env0_root, completed.ref_handle(), (parser_before, applied_before)).map(Some)
    }

    /// Run the term elaborator `f` on `stx` (consumed) with the expected type `expected`, in the engine's local
    /// context: the term, or the exception it threw.
    fn run_term(&mut self, f: u32, stx: Obj<lean_rt::views::Syntax>, expected: Option<crate::expr::Expr>) -> R<crate::expr::Expr> {
        let tr = |Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}"));
        let elab_fn = env::handler_code(&mut self.rt, f).and_then(|f| closure(&mut self.rt, f)).map_err(tr)?;
        self.run_term_obj(elab_fn, stx, expected)
    }

    fn run_term_obj(&mut self, elab_fn: Obj, stx: Obj<lean_rt::views::Syntax>, expected: Option<crate::expr::Expr>) -> R<crate::expr::Expr> {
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
        let epoch0 = rt.host.exts.newest_epoch();
        let spec = frame::current_scope_spec(rt, frame::FrameIn { lctx: c, roots: &roots, ref_stx: stx.clone(), command: false }).map_err(tr)?;
        let expected = match expected {
            None => Obj::none(),
            Some(t) => Obj::some(boundary::lean_expr(&mut rt.host, t)),
        };
        let env0 = env::State::of(spec.borrow().env());
        let roots = rt.host.term_states.roots();
        let r = layers::in_lean_frame(rt, |rt| lean_rt::calls::run_term(rt, spec, elab_fn, stx, expected, lean_rt::typed::Erased));
        boundary::end_term_state_roots(rt, roots);
        let r = r.map_err(|t| crate::meta::Ex::error(trap_message(rt, t)))?;
        let mut ran = frame::finish(rt, &env0, r, epoch0).map_err(tr)?;
        ran.check()?;
        let term = ran.value().erase();
        // The synthetic metavariables it left pending become the caller's, as in Lean's one term state.
        register_pending(rt, ran.out.borrow().pending()).map_err(tr)?;
        let e = handles::to_expr_here(&mut rt.host, term).map_err(tr)?;
        Ok(e)
    }

    /// Render a string in a Lean frame with the supplied locals and metavariables.
    fn render_string(&mut self, lctx: crate::meta::Ctx, roots: &[crate::expr::Expr],
        render: impl FnOnce(&mut Rt<MetaHost<C>>, Obj<lean_rt::views::FrameSpec>) -> lean_rt::interp::R<Obj<lean_rt::view::IoResult<lean_rt::views::FrameOut<lean_rt::view::Str>>>>,
    ) -> Result<String, String> {
        let rt = &mut self.rt;
        let value = messages::run_frame(rt, &Stx::missing(), lctx, roots, render).map_err(|ex| messages::ex_text(rt, &ex))?;
        Ok(value.borrow().as_str().to_owned())
    }

    /// Run one interpreted tactic elaborator. Unsupported syntax declines this entry; an exception that escapes its
    /// `tryCatch` (a runtime error's) is the error.
    fn run_tactic(&mut self, f: u32, stx: Obj<lean_rt::views::Syntax>, reference: Obj<lean_rt::views::Syntax>, goals: &Goals) -> R<Option<TacticOut>> {
        let rt = &mut self.rt;
        let tr = |Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}"));
        let roots: Vec<crate::expr::Expr> = goals.iter().map(|&g| rt.elab().m.st().mvar(g)).collect();
        let elab = rt.elab();
        let c = elab.tactic_lctx.unwrap_or_else(|| elab.m.lctx());
        let epoch0 = rt.host.exts.newest_epoch();
        let spec = frame::current_scope_spec(rt, frame::FrameIn { lctx: c, roots: &roots, ref_stx: reference, command: false }).map_err(tr)?;
        let gl = lean_goals(&mut rt.host, goals);
        let tac = env::handler_code(rt, f).and_then(|f| closure(rt, f)).map_err(tr)?;
        let elaborator = function_name(rt, f);
        if let Some(p) = &mut rt.profile {
            p.reset();
        }
        let env0 = env::State::of(spec.borrow().env());
        let roots = rt.host.term_states.roots();
        let recover = rt.elab().tactic_recover;
        let r = layers::in_lean_frame(rt, |rt| lean_rt::calls::run_tactic(rt, spec, tac, elaborator, stx, gl, recover, lean_rt::typed::Erased));
        boundary::end_term_state_roots(rt, roots);
        let r = r.map_err(|t| crate::meta::Ex::error(trap_message(rt, t)))?;
        let mut ran = frame::finish(rt, &env0, r, epoch0).map_err(tr)?;
        let gs = match ran.check() {
            Ok(()) => ran.value(),
            Err(ex) if ex.is_unsupported_syntax() => return Ok(None),
            // An exception Lean's `try … catch` lets through (an internal one, an interrupt), carried on to the
            // enclosing handlers.
            Err(ex) if ex.is_internal() || ex.is_interrupt() => return Ok(Some(TacticOut { goals: goals.clone(), result: Err(ex) })),
            Err(ex) => return Err(ex),
        };
        let result = if gs.tag() == 0 {
            Ok(())
        } else {
            match frame::exception(rt, gs.field(1)).map_err(tr)? {
                ex if ex.is_unsupported_syntax() => return Ok(None),
                ex => Err(ex),
            }
        };
        let out = gs.field(0).downcast().map_err(Trap).and_then(|goals| goals_of(&mut rt.host, goals)).map_err(tr)?;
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

/// Register the synthetic metavariables `pending` as the engine's, those still unassigned,
/// returning the native metavariable IDs that were taken from `pending`.
pub(super) fn register_pending<C: Core>(rt: &mut Rt<MetaHost<C>>, pending: Ref<'_, lean_rt::view::Array<lean_rt::views::PendingOut>>) -> lean_rt::interp::R<Vec<u32>> {
    use lean_rt::views::{PendingOutView, TacticMVarKindView};
    let mut taken = Vec::with_capacity(pending.len());
    for p in pending.iter() {
        let view = p.view();
        let mvar = match view {
            PendingOutView::TypeClass(v) => v.mvar(),
            PendingOutView::Coe(v) => v.mvar(),
            PendingOutView::Tactic(v) => v.mvar(),
            PendingOutView::Postponed(v) => v.mvar(),
        };
        let mv = handles::to_expr_closed(&mut rt.host, mvar.erase())?;
        let e = rt.elab();
        let crate::expr::E::MVar(id) = e.m.st_ref().get(mv) else { continue };
        taken.push(id);
        if e.m.is_assigned(id) && !matches!(view, PendingOutView::TypeClass(_)) {
            continue;
        }
        let mut reference = None;
        let kind = match view {
            PendingOutView::TypeClass(v) => {
                reference = Some(syntax::of_lean(&mut rt.host, v.ref_().erase())?);
                let note = match v.extra().get() {
                    None => None,
                    Some(data) => Some(crate::meta::InstanceNote::Lean(env::retain_value(rt, data.erase())?)),
                };
                crate::elab::SynthKind::TypeClass { note }
            }
            PendingOutView::Coe(v) => {
                let lctx = rt.elab().m.mdecl(id).lctx;
                let expected = handles::to_expr(&mut rt.host, lctx, v.expected_type().erase())?;
                let e = handles::to_expr(&mut rt.host, lctx, v.e().erase())?;
                let header = v.header().get().map_or_else(String::new, |h| h.as_str().to_owned());
                let f = match v.f().get() {
                    None => None,
                    Some(f) => Some(handles::to_expr(&mut rt.host, lctx, f.erase())?),
                };
                crate::elab::SynthKind::Coe { e, expected, header, f, calc: None }
            }
            PendingOutView::Tactic(v) => {
                // The `by` block (`tacticCode`).
                let code = syntax::of_lean(&mut rt.host, v.code().erase())?;
                let kind = match v.kind().view() {
                    TacticMVarKindView::Term => super::tactic::TacticKind::Term,
                    TacticMVarKindView::AutoParam(k) => super::tactic::TacticKind::AutoParam(syntax::native_name_ref(&mut rt.host, k.arg_name())),
                    TacticMVarKindView::FieldAutoParam(k) => super::tactic::TacticKind::FieldAutoParam(
                        syntax::native_name_ref(&mut rt.host, k.field_name()), syntax::native_name_ref(&mut rt.host, k.struct_name())),
                };
                let context = term_reader::saved(rt, v.context())?;
                crate::elab::SynthKind::Tactic { stx: code, context, kind, delay_on_mvars: v.delay_on_m_vars() }
            }
            PendingOutView::Postponed(v) => {
                let stx = syntax::of_lean(&mut rt.host, v.stx().erase())?;
                let context = term_reader::saved(rt, v.context())?;
                crate::elab::SynthKind::Postponed { stx, context }
            }
        };
        let elab = rt.elab();
        if elab.pending.contains(&id) {
            if !matches!(&kind, crate::elab::SynthKind::TypeClass { note: None }) {
                elab.synth.insert(id, kind);
                if let Some(reference) = reference {
                    elab.synth_refs.insert(id, reference);
                }
            }
        } else {
            elab.register(id, kind);
            if let Some(reference) = reference {
                elab.synth_refs.insert(id, reference);
            }
        }
    }
    Ok(taken)
}

/// The trace classes `LEAP_TRACE_META_CLASSES` names (`Meta.Tactic.simp.rewrite,...`), to enable in a Lean run.
fn trace_classes() -> Obj<lean_rt::view::List<lean_rt::views::Name>> {
    let classes = std::env::var("LEAP_TRACE_META_CLASSES").unwrap_or_default();
    let names: Vec<_> = classes.split(',').filter(|c| !c.is_empty()).map(Obj::<lean_rt::views::Name>::of_str).collect();
    Obj::list_of(names.into_iter())
}

/// Native goals as a Lean `List MVarId`.
pub fn lean_goals<C: Core>(h: &mut MetaHost<C>, goals: &[u32]) -> Obj<lean_rt::view::List<lean_rt::views::MVarId>> {
    let names: Vec<_> = goals.iter().map(|&g| handles::mvar_name(h, g)).collect();
    Obj::list_of(names.into_iter())
}

/// A Lean `List MVarId` (borrowed) as native goals.
pub fn goals_of<C: Core>(h: &mut MetaHost<C>, goals: Ref<'_, lean_rt::view::List<lean_rt::views::MVarId>>) -> lean_rt::interp::R<Goals> {
    goals.iter().map(|n| match h.hs.mvar_bindings().get(&NameRef(n)) {
        Some(&m) => Ok(m),
        None => lean_rt::interp::trap(format!("unknown goal {}", n.to_string())),
    }).collect()
}

/// Elaborate the following declarations as declarations of a module, as `Meta::enter_module` does on the engine's
/// side: Lean code sees the extension entries, macros and tactic elaborators of the modules of `view` (the engine's
/// `module_view`), each module's private ones only where the flag says its private part is visible; `order` is the
/// view in the order of the module's imports (`module_import_order`).
pub fn enter_module<C: Core>(e: &Elab<C>, view: &[(crate::name::Name, bool)], order: &[(crate::name::Name, bool)]) {
    if let Some(mut m) = Meta::<C>::enter_alone() {
        env::enter_module_names(&mut m.rt, &e.m.st_ref().names, view, order, |module| e.m.loads_module(module));
    }
}

/// Advance the import plan after restoring `module` in the zygote. Clear transient state from
/// decoding keyed declarations so that forked lanes do not inherit it.
pub fn on_zygote_restore<C: Core>(e: &Elab<C>, module: &str, warmed_keyed: bool) {
    if let Some(mut m) = Meta::<C>::enter_alone() {
        env::on_zygote_restore(&mut m.rt, module, warmed_keyed);
    }
}

pub fn finish_terminal_lane_write<C: Core>(e: &mut Elab<C>, module: &str) {
    if let Some(mut m) = Meta::enter(e) {
        env::finish_terminal_lane_write(&mut m.rt, module);
    }
}

pub fn warm_unmodified_export_empty<C: Core>(e: &mut Elab<C>) {
    if let Some(mut m) = Meta::enter(e) {
        if let Err(Trap(t)) = env::warm_unmodified_export_empty(&mut m.rt) {
            eprintln!("warming unmodified export table: {t}");
        }
        env::warm_imported_image_caches(&mut m.rt);
    }
}

pub fn warm_restored_module_caches<C: Core>(e: &mut Elab<C>, module: &str) {
    if let Some(mut m) = Meta::enter(e) {
        env::warm_restored_module_caches(&mut m.rt, module);
    }
}

pub fn is_precompiled_module(module: &str) -> bool {
    precompiled::is_precompiled(module)
}

pub fn warm_precompiled_module<C: Core>(e: &mut Elab<C>, module: &str) {
    if !precompiled::is_precompiled(module) {
        return;
    }
    if let Some(mut m) = Meta::enter(e) {
        env::warm_precompiled_module(&mut m.rt, module);
    }
}

/// Read an imported `partial_fixpoint` / `inductive_fixpoint` / `coinductive_fixpoint` clique's
/// `EqnInfo` directly from `Lean.Elab.PartialFixpoint.eqnInfoExt`.
pub fn partial_fixpoint_eqn_info<C: Core>(
    e: &mut Elab<C>,
    c: crate::name::Name,
) -> Option<crate::elab::predef::partial_fixpoint::EqnInfo> {
    use crate::elab::predef::fixed_params::FixedParamPerms;
    use crate::elab::predef::partial_fixpoint::{EqnInfo, FixpointType};
    use lean_rt::views::{ElabPartialFixpointTypeView, PartialFixpointEqnInfo};
    let mut meta = Meta::enter(e)?;
    let rt = &mut meta.rt;
    let first = env::imported_partial_fixpoint_entry(rt, c)?;
    let info = first.ref_handle().downcast::<PartialFixpointEqnInfo>().ok()?;
    let lparams: Vec<_> = info.level_params().iter().map(|n| syntax::native_name_ref(&mut rt.host, n)).collect();
    let decl_names: Vec<_> = info.decl_names().iter().map(|n| syntax::native_name_ref(&mut rt.host, n)).collect();
    let non_rec = syntax::native_name_ref(&mut rt.host, info.decl_name_non_rec());
    let fp = info.fixed_param_perms();
    let perms = FixedParamPerms {
        num_fixed: fp.num_fixed().small()?,
        perms: fp.perms().iter().map(|row| row.iter().map(|o| match o.get() { None => Some(None), Some(n) => n.small().map(Some) }).collect::<Option<_>>()).collect::<Option<_>>()?,
        rev_deps: fp.rev_deps().iter().map(|ds| ds.iter().map(|d| d.iter().map(|n| n.small()).collect::<Option<_>>()).collect::<Option<_>>()).collect::<Option<_>>()?,
    };
    let types = info.fixpoint_type().iter().map(|t| match t.view() {
        ElabPartialFixpointTypeView::PartialFixpoint => FixpointType::Partial,
        ElabPartialFixpointTypeView::CoinductiveFixpoint => FixpointType::Coinductive,
        ElabPartialFixpointTypeView::InductiveFixpoint => FixpointType::Inductive,
    }).collect();
    let mut fun_types = Vec::with_capacity(decl_names.len());
    let mut values = Vec::with_capacity(decl_names.len());
    for &d in &decl_names {
        let entry = if d == c { first.clone() } else { env::imported_partial_fixpoint_entry(rt, d)? };
        let entry = entry.ref_handle().downcast::<PartialFixpointEqnInfo>().ok()?;
        let ty = handles::to_expr_closed(&mut rt.host, entry.type_().erase()).ok()?;
        let val = handles::to_expr_closed(&mut rt.host, entry.value().erase()).ok()?;
        let ty = rt.elab().m.st().persist(ty).expect("the persistent segment is full");
        let val = rt.elab().m.st().persist(val).expect("the persistent segment is full");
        fun_types.push(ty);
        values.push(val);
    }
    let fix_eq = info.fix_eq().get().map(|n| syntax::native_name_ref(&mut rt.host, n));
    Some(EqnInfo { decl_names, non_rec, perms, types, fun_types, values, lparams, fix_eq })
}

/// Target views covering shared dependency images with parser entries. The zygote uses these
/// views to prepare keyed declarations and source maps.
pub fn shared_image_cover_targets(e: &Elab<crate::meta::Meta>, targets: &[u32]) -> Vec<u32> {
    let Some(mut meta) = Meta::<crate::meta::Meta>::enter_alone() else { return Vec::new() };
    env::lifetimes::shared_image_cover_targets(&mut meta.rt, e, targets).unwrap_or_else(|Trap(t)| {
        eprintln!("the lanes' shared image cover: {t}");
        Vec::new()
    })
}

/// The planned target and scoped layer through which a zygote folds each hot scoped extension's imported state for its
/// lanes ([`env::lifetimes::scoped_prefixes`]).
pub fn scoped_prefixes(e: &Elab<crate::meta::Meta>, targets: &[u32]) -> Vec<(&'static str, u32, usize)> {
    let Some(mut meta) = Meta::<crate::meta::Meta>::enter_alone() else { return Vec::new() };
    env::lifetimes::scoped_prefixes(&mut meta.rt, e, targets).unwrap_or_else(|Trap(t)| {
        eprintln!("the lanes' scoped prefixes: {t}");
        Vec::new()
    })
}

/// The file build's remaining readers of shared dependency import folds.
pub fn plan_imports(e: &Elab<crate::meta::Meta>, targets: impl IntoIterator<Item = u32>) {
    let Some(mut meta) = Meta::<crate::meta::Meta>::enter_alone() else { return };
    env::lifetimes::plan(&mut meta.rt, e, targets);
}

/// This process's file mappings (images, artifacts' regions, libraries), by address.
fn in_ranges(ranges: &[(usize, usize)], a: usize) -> bool {
    let i = ranges.partition_point(|r| r.0 <= a);
    i > 0 && a < ranges[i - 1].1
}

thread_local! {
    /// How many images and mapped build regions this lane's process inherited from its zygote ([`note_inherited_images`]):
    /// a declaration in one of them is the zygote's object at the same address.
    static INHERITED: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
    /// Number of entries in `rt.externs_reached` inherited from the zygote at fork time (`externs_reached` is append-only).
    static INHERITED_EXTERNS: std::cell::Cell<usize> = const { std::cell::Cell::new(usize::MAX) };
}

/// The ranges of the first `images` images' IR and the first `regions` mapped build regions, sorted: where an inherited
/// declaration lies.
fn inherited_ranges(images: &[lean_rt::images::Module], regions: &[(usize, usize)]) -> Vec<(usize, usize)> {
    let mut ranges: Vec<(usize, usize)> = images.iter()
        .filter_map(|m| m.mapped_ir().map(|r| (r.begin, r.begin + r.size)))
        .chain(regions.iter().map(|&(begin, size)| (begin, begin + size))).collect();
    ranges.sort_unstable();
    ranges
}

/// A learned row's declaration address as the zygote can take it: kept in an inherited range, 0 for one the process
/// allocated itself.
fn inherited_address(ranges: &[(usize, usize)], address: usize) -> usize {
    if in_ranges(ranges, address) { address } else { 0 }
}

#[test]
fn a_heap_declaration_goes_out_as_zero_and_an_image_declaration_keeps_its_address() {
    let ranges = inherited_ranges(&[], &[(0x7f00b0000000, 0x400000), (0x7f00a0000000, 0x21000)]);
    assert_eq!(ranges, vec![(0x7f00a0000000, 0x7f00a0021000), (0x7f00b0000000, 0x7f00b0400000)]);
    assert_eq!(inherited_address(&ranges, 0x7f00b0001230), 0x7f00b0001230);
    assert_eq!(inherited_address(&ranges, 0x7f00a0020ff8), 0x7f00a0020ff8);
    // Past a range's end, and the heap below the images.
    assert_eq!(inherited_address(&ranges, 0x7f00a0021000), 0);
    assert_eq!(inherited_address(&ranges, 0x5600c3e2a010), 0);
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
        panic!("the zygote initialized the dependency's declaration {}", rt.fns[f as usize].name().to_string());
    }
}

pub fn build_image_caches<C: Core>(e: &mut Elab<C>) {
    let Some(mut meta) = Meta::enter(e) else { return };
    ensure_all_keyed_tables(&mut meta.rt);
    env::build_image_caches(&mut meta.rt).unwrap_or_else(|e| panic!("the images' import caches: {}", e.0));
}

/// Pre-initialize call/literal tables for loaded native modules with persisted resolved slots on disk
/// so multi-lane builds share them read-only via CoW across forked lanes.
pub fn warm_native_tables<C: Core>(e: &mut Elab<C>) -> usize {
    let Some(mut meta) = Meta::enter(e) else { return 0 };
    meta.rt.warm_native_tables()
}

/// Release the clean function directory and IR pages touched while resolving reported functions.
pub fn release_ir_pages<C: Core>(e: &mut Elab<C>) {
    let Some(meta) = Meta::enter(e) else { return };
    meta.rt.release_directory_pages();
    let pack_span = startup_pack_span();
    image_index::release_ir_pages_outside(&meta.rt.host.im, pack_span);
    image_index::release_regions(meta.rt.host.exts.mapped_build_regions());
    if pack_span.is_some() {
        release_startup_pack_pages();
    }
}

/// Drop code and directory pages touched by initializers before forking the build's workers.
pub(crate) fn release_startup_pages<C: Core>(e: &mut Elab<C>) {
    if let Some(meta) = Meta::enter(e) {
        meta.rt.release_native_code_pages();
        meta.rt.release_directory_pages();
    }
}

/// Release clean `Section::Ir`, `Section::Entries`, and built-module image pages from the
/// zygote's page tables (`MADV_DONTNEED`) so unused pages are not kept resident or inherited by lanes.
pub fn release_image_pages<C: Core>(e: &mut Elab<C>) {
    let Some(meta) = Meta::enter(e) else { return };
    let pack_span = startup_pack_span();
    image_index::release_ir_pages_outside(&meta.rt.host.im, pack_span);
    image_index::release_entries_pages_outside(&meta.rt.host.im, pack_span);
    image_index::release_regions(meta.rt.host.exts.mapped_build_regions());
    if let Some(range) = env::zygote_pack_used_range() {
        range.release_pages();
    }
    release_startup_pack_pages();
}

/// A process forked from the build's zygote: record what it learns about the runtime's functions (`lean_rt::learned`).
/// In a lane just forked from the zygote: the tables it interns names and terms into become read-only layers under
/// fresh ones of its own (`Names`, `Exprs` and the meta layer's name maps), so that interning writes no page the lane
/// shares with the zygote.
static MULTI_MODULE_BUILD: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

pub(crate) fn set_multi_module_build(on: bool) {
    MULTI_MODULE_BUILD.store(on, std::sync::atomic::Ordering::Relaxed);
}

pub fn set_single_module_mode<C: Core>(e: &mut Elab<C>) {
    MULTI_MODULE_BUILD.store(false, std::sync::atomic::Ordering::Relaxed);
    if let Some(mut meta) = Meta::enter(e) {
        meta.rt.host.exts.set_single_module_mode();
    }
}

pub fn layer_for_lane<C: Core>(e: &mut Elab<C>) {
    e.m.st().names.layer_for_lane();
    e.m.st().ex.layer_for_lane();
    if let Some(mut meta) = Meta::<C>::enter(e) {
        meta.rt.host.names.layer_for_lane();
        meta.rt.host.native_names.layer_for_lane();
        meta.rt.host.exts.layer_for_lane();
        meta.rt.host.hs.layer_for_lane();
    }
}

pub fn begin_learning() {
    if let Some(mut meta) = Meta::<crate::meta::Meta>::enter_alone() { meta.rt.begin_learning(); }
}

/// Leave what this forked process learned, building `module`, in `dir` for its zygote ([`absorb_learned`]).
pub fn save_learned(dir: &std::path::Path, module: &str, misses: Vec<(u32, crate::artifact::Hash)>) -> std::io::Result<()> {
    let Some(meta) = Meta::<crate::meta::Meta>::enter_alone() else { return Ok(()) };
    let raw_learned = meta.rt.learned();
    let slots = meta.rt.learned_slots();
    let tables = meta.rt.learned_tables();
    if raw_learned.is_empty() && slots.is_empty() && tables.is_empty() && misses.is_empty() { return Ok(()); }
    // Only a declaration in an image or build region present at the fork is the zygote's object at the same address.
    let (images, regions) = INHERITED.get();
    let region_bounds: Vec<(usize, usize)> = meta.rt.host.exts.mapped_build_regions()[..regions].iter().map(|r| (r.begin, r.size)).collect();
    let ranges = inherited_ranges(&meta.rt.host.im.modules()[..images], &region_bounds);
    let learned: Vec<_> = raw_learned.into_iter()
        .filter(|(n, _, _)| !env::is_multi_owner_encoded(&meta.rt, n))
        .map(|(n, a, c)| (n, inherited_address(&ranges, a), c))
        .collect();
    let bytes = bincode::serialize(&(learned, slots, tables, misses)).expect("encode what a process learned");
    std::fs::create_dir_all(dir)?;
    let path = dir.join(format!("{module}.bin"));
    let tmp = dir.join(format!("{module}.tmp"));
    let result = std::fs::write(&tmp, bytes).and_then(|_| std::fs::rename(&tmp, &path));
    if result.is_err() { let _ = std::fs::remove_file(tmp); }
    result
}

/// What a forked process learned ([`save_learned`]): its functions, the native slots it resolved,
/// the inherited native module descriptors whose tables it initialized, and the
/// inherited constant sections it mapped locally.
pub type Learned = (Vec<lean_rt::learned::Learned>, Vec<(usize, u32, u32)>, Vec<usize>, Vec<(u32, crate::artifact::Hash)>);

/// Filter the lanes' reports against the zygote's function directory before absorption.
pub fn retain_new_learned(set: &mut lean_rt::learned::LearnedSet, rows: &mut Vec<lean_rt::learned::Learned>) {
    if !rows.is_empty() && let Some(meta) = Meta::<crate::meta::Meta>::enter_alone() {
        if meta.rt.host.exts.has_multi_owner_ir() {
            rows.retain(|(n, _, _)| !env::is_multi_owner_encoded(&meta.rt, n));
        }
        set.retain_new(&meta.rt, rows);
    }
}

/// Persist the union once, while the directory that assigned its function ids is still live.
pub fn save_learned_set(key: &str, set: &lean_rt::learned::LearnedSet) {
    if Meta::<crate::meta::Meta>::loaded() && let Some(meta) = Meta::<crate::meta::Meta>::enter_alone() {
        merge_persisted_learned(key, &set.persisted(&meta.rt));
    }
}

/// Take what the processes forked from this one learned (their [`save_learned`] rows): the declarations, prepared code,
/// resolved slots, and initialized native module tables the processes forked next inherit. Returns the declarations
/// added, the functions prepared, the slots resolved, and the tables initialized. An address a process kept is in an
/// image or build region present at its fork ([`note_inherited_images`]), which is mapped here at the same address: the
/// zygote never unmaps either, as images and build regions are only released with `MADV_DONTNEED`. A row whose address
/// is in none of this process's images and build regions is another process tree's (a learned file left from an earlier
/// build): it is taken by its name alone.
pub fn absorb_learned<C: Core>(
    e: &mut Elab<C>,
    learned: &[lean_rt::learned::Learned],
    slots: &[(usize, u32, u32)],
    tables: &[usize],
) -> (usize, usize, usize, usize) {
    let Some(mut meta) = Meta::enter(e) else { return (0, 0, 0, 0) };
    let regions: Vec<(usize, usize)> = meta.rt.host.exts.mapped_build_regions().iter().map(|r| (r.begin, r.size)).collect();
    let ranges = inherited_ranges(meta.rt.host.im.modules(), &regions);
    let learned: Vec<_> = learned.iter()
        .filter(|(n, _, _)| !env::is_multi_owner_encoded(&meta.rt, n))
        .map(|(n, a, c)| (n.clone(), inherited_address(&ranges, *a), *c))
        .collect();
    let (added, prepared) = meta.rt.absorb(&learned);
    let resolved = if meta.rt.host.exts.has_multi_owner_ir() {
        let filtered: Vec<_> = slots.iter().copied()
            .filter(|&(_, _, w)| w == 0 || !env::is_multi_owner_fid(&meta.rt, w - 1))
            .collect();
        meta.rt.absorb_slots(&filtered)
    } else {
        meta.rt.absorb_slots(slots)
    };
    let tables_added = meta.rt.absorb_tables(tables);
    (added, prepared, resolved, tables_added)
}

/// Count the images and mapped build regions a lane's process inherited from its zygote, for [`save_learned`]: its first
/// step after the fork, before it maps any of its own. Both only grow, so the first ones are the inherited ones.
pub fn note_inherited_images() {
    let Some(meta) = Meta::<crate::meta::Meta>::enter_alone() else { return };
    INHERITED.set((meta.rt.host.im.modules().len(), meta.rt.host.exts.mapped_build_regions().len()));
    if INHERITED_EXTERNS.get() == usize::MAX - 1 {
        INHERITED_EXTERNS.set(usize::MAX);
    } else {
        INHERITED_EXTERNS.set(meta.rt.externs_reached.len());
    }
}

/// Number of unverified externs currently recorded in the meta runtime.
pub fn externs_reached_len() -> usize {
    Meta::<crate::meta::Meta>::enter_alone().map_or(0, |meta| meta.rt.externs_reached.len())
}

/// Force the next forked lane to rewrite its `externs.json`.
pub fn mark_externs_stale() {
    INHERITED_EXTERNS.set(usize::MAX - 1);
}

/// Whether no new externs have been added to `rt.externs_reached` since this lane forked from its zygote.
pub fn externs_unchanged_since_fork<C: Core>() -> bool {
    let inherited = INHERITED_EXTERNS.get();
    if inherited == usize::MAX { return false; }
    Meta::<C>::enter_alone().is_some_and(|meta| meta.rt.externs_reached.len() == inherited)
}

/// The file of the learned function set persisted for `key`. `2` numbers what a row's computed flag vouches for: that
/// the computation had no effect, the use of a standard stream among them.
fn persisted_learned_file(cache: &std::path::Path, key: &str) -> std::path::PathBuf {
    cache.join("learned").join(format!("{key}-2.bin"))
}

/// Load the process-independent learned function set `(encoded_name, computed)` persisted for `key`
/// ([`persisted_learned_file`]), so a new `lsp-template` can resolve signatures, prepared code,
/// and pure constants before its first fork.
pub fn load_persisted_learned(key: &str) -> Vec<lean_rt::learned::Learned> {
    let dirs = TrustedCacheDirs::for_subdir("learned", Vec::new());
    for dir in dirs.read_dirs {
        let rows = load_learned_file(&dir.join(format!("{key}-2.bin")));
        if !rows.is_empty() {
            return rows;
        }
    }
    Vec::new()
}

fn load_learned_file(path: &std::path::Path) -> Vec<lean_rt::learned::Learned> {
    let Ok(bytes) = std::fs::read(path) else { return Vec::new() };
    let Ok(rows) = bincode::deserialize::<Vec<(Vec<u8>, bool)>>(&bytes) else { return Vec::new() };
    rows.into_iter().map(|(n, c)| (n, 0, c)).collect()
}

/// Merge process-independent `(encoded_name, computed)` entries into `key`'s [`persisted_learned_file`]
/// (atomically replaced) when any new name or computed flag is learned.
pub fn merge_persisted_learned(key: &str, rows: &[(Vec<u8>, bool)]) {
    let Some(dir) = TrustedCacheDirs::for_subdir("learned", Vec::new()).write_dir else { return; };
    merge_learned_file(&dir.join(format!("{key}-2.bin")), rows);
}

fn merge_learned_file(path: &std::path::Path, rows: &[(Vec<u8>, bool)]) {
    if rows.is_empty() { return; }
    let dir = path.parent().expect("the learned sets' directory");
    let mut map: rustc_hash::FxHashMap<Vec<u8>, bool> = std::fs::read(path)
        .ok()
        .and_then(|b| bincode::deserialize::<Vec<(Vec<u8>, bool)>>(&b).ok())
        .map(|v| v.into_iter().collect())
        .unwrap_or_default();
    let mut gained = false;
    for (name, computed) in rows {
        match map.get_mut(name) {
            Some(c) => {
                if *computed && !*c {
                    *c = true;
                    gained = true;
                }
            }
            None => {
                map.insert(name.clone(), *computed);
                gained = true;
            }
        }
    }
    if !gained { return; }
    let mut out: Vec<(Vec<u8>, bool)> = map.into_iter().collect();
    out.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    let Ok(bytes) = bincode::serialize(&out) else { return };
    if std::fs::create_dir_all(dir).is_err() { return; }
    let tmp = path.with_extension(format!("tmp.{}", leap_sys::fs::unique_name()));
    if std::fs::write(&tmp, bytes).is_ok() {
        let _ = std::fs::rename(&tmp, path);
    }
}

/// A set persisted when a constant that prints counted as computed without an effect vouches for none.
#[test]
fn a_learned_set_of_an_earlier_format_is_neither_read_nor_merged() {
    let cache = std::env::temp_dir().join(format!("leap-learned-{}", std::process::id()));
    let row = |name: &str| (name.as_bytes().to_vec(), true);
    std::fs::create_dir_all(cache.join("learned")).unwrap();
    std::fs::write(cache.join("learned/key.bin"), bincode::serialize(&vec![row("printing")]).unwrap()).unwrap();
    let path = persisted_learned_file(&cache, "key");
    assert!(load_learned_file(&path).is_empty());
    merge_learned_file(&path, &[row("pure")]);
    assert_eq!(load_learned_file(&path), [(b"pure".to_vec(), 0, true)]);
    std::fs::remove_dir_all(&cache).unwrap();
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
    let names: Vec<String> = rt.host.im.modules().iter().map(|m| crate::name::lean_module_text(m.name)).collect();
    let mut regions: Vec<(usize, usize, &str)> = rt.host.im.modules().iter().zip(&names)
        .filter_map(|(m, n)| m.mapped_ir().map(|r| (r.begin, r.begin + r.size, n.as_str()))).collect();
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
pub(super) fn forget_unseen<C: Core>(rt: &mut Rt<MetaHost<C>>, epoch0: usize, env: Ref<'_>) -> Result<bool, String> {
    let rolled_back = forget_unseen_constants(rt, epoch0, env)?;
    let seen = env::Env::of(env).map_err(|lean_rt::interp::Trap(t)| t)?;
    take_task_made(rt, seen);
    layers::select_environment(rt, seen.epoch(), layers::Selection::After(epoch0))?;
    Ok(rolled_back)
}

/// The native work that goes on in the environment `env` takes up the auxiliary declarations, lemmas and matchers of
/// ended tasks that `env` has: Lean code can go on with the environment of any of them, or with none.
fn take_task_made<C: Core>(rt: &mut Rt<MetaHost<C>>, env: env::Env<'_>) {
    if rt.elab().task_made.is_empty() || !env.engine() { return; }
    let made: Vec<_> = rt.elab().task_made.installations().map(|(n, i)| (n, i.clone())).collect();
    let sees = made.into_iter().filter(|(n, installation)| match installation {
        Some(i) => env::installation_in(rt, env.constants(), *n).is_some_and(|j| std::sync::Arc::ptr_eq(i, &j)),
        // A realization is every environment's that has the constant it is for.
        None => !env::hidden_at_env(rt, env.constants(), *n),
    }).map(|(n, _)| n).collect();
    rt.elab().take_task_made(sees);
}

/// Native work for Lean code whose Core state reference is `state` (borrowed) begins: the engine sees the module's
/// constants that the caller's environment sees and no others (`Meta::replace_branch_view`), so that its lookups and
/// caches (matchers, auxiliary lemmas) find what that environment has. Nothing leaves: a constant of an environment
/// Lean code went back from is found again when Lean code returns to an environment that sees it. The view before,
/// which `leave_caller` restores.
pub(super) fn enter_caller<C: Core, S: env::EnvState>(rt: &mut Rt<MetaHost<C>>, state: Ref<'_, lean_rt::view::StRef<S>>) -> crate::meta::BranchState {
    if !rt.elab().task_made.is_empty() {
        let env = state.with_value(rt, |st| S::env_of(st).to_owned());
        take_task_made(rt, env::Env::lean(env.borrow()));
    }
    let (engine, seen) = state.with_value(rt, |st| { let env = env::Env::lean(S::env_of(st)); (env.engine(), env.epoch()) });
    let hidden = if engine { env::hidden_constants(rt, seen) } else { rt.host.exts.none_hidden() };
    rt.elab().m.replace_branch_view(hidden)
}

/// The end of the native work `enter_caller` began: the view `outer` again.
pub(super) fn leave_caller<C: Core>(rt: &mut Rt<MetaHost<C>>, outer: crate::meta::BranchState) {
    rt.elab().m.leave_branch_view(outer);
}

/// Constants of `names` that the engine's view hides (`enter_caller`), which the work adds again in the caller's
/// environment: the new constants are installations of their own, which the caller's environment and those that
/// follow from it see, and the earlier ones stay for the environments that have them. The kernel takes the earlier
/// ones back and does not check them, as Lean code that retries a declaration the kernel refused has it
/// (`Core::supersede_consts`).
pub(super) fn supersede_hidden<C: Core>(rt: &mut Rt<MetaHost<C>>, names: &[Name]) -> Result<(), String> {
    let hidden: Vec<Name> = names.iter().copied().filter(|&n| rt.elab().m.branch_hides(n) && rt.elab().m.env().unseen_index_of(n).is_some()).collect();
    if hidden.is_empty() {
        return Ok(());
    }
    env::note_code_left(rt, &hidden);
    env::supersede_bindings(rt, &hidden).map_err(|Trap(t)| t)?;
    rt.elab().superseded.extend(hidden.iter().copied());
    rt.elab().m.supersede_consts(&hidden).map_err(|e| format!("{e:?}"))
}

/// `forget_unseen`'s constants, with their auxiliary declarations.
pub(super) fn forget_unseen_constants<C: Core>(rt: &mut Rt<MetaHost<C>>, epoch0: usize, env: Ref<'_>) -> Result<bool, String> {
    let mut dropped = env::dropped_constants(rt, epoch0, env::Env::of(env).map_err(|lean_rt::interp::Trap(t)| t)?).map_err(|Trap(t)| t)?;
    let rolled_back = !dropped.gone.is_empty() || !dropped.held.is_empty() || !dropped.superseded.is_empty();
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
    // A proof that asks for one later has it in the exported view if its name is reserved.
    let mut held = Vec::with_capacity(dropped.held.len());
    for &n in &dropped.held {
        let lean_reserved = rt.elab().reserved_name(n).is_none() && {
            let name = syntax::lean_name_owned(&mut rt.host, n);
            lean_rt::calls::is_reserved_name(rt, env.to_owned(), name).map_err(|Trap(t)| t)?
        };
        held.push((n, lean_reserved));
    }
    rt.elab().hold_realizations(&held);
    // A name whose later installation left: the module's constant is the earlier one the environment has again, and
    // the later one's entry leaves the module's constants.
    env::note_code_left(rt, &dropped.superseded.iter().map(|&(n, _)| n).collect::<Vec<_>>());
    for (n, kept) in dropped.superseded {
        if !rt.elab().m.repoint_const(n, kept)? { continue }
        let consts = &mut rt.elab().effects.consts;
        if let Some(last) = consts.iter().rposition(|c| c.name == n) {
            consts.remove(last);
        }
    }
    forget_dropped(rt, dropped.gone)?;
    Ok(rolled_back)
}

/// Constants `dropped`, whose bindings left, leave the engine with their auxiliary declarations.
fn forget_dropped<C: Core>(rt: &mut Rt<MetaHost<C>>, dropped: Vec<Name>) -> Result<(), String> {
    env::note_code_left(rt, &dropped);
    rt.elab().m.forget_consts(&dropped)?;
    rt.elab().m.retract_pending_decide(&dropped);
    for n in dropped {
        let e = rt.elab();
        e.effects.consts.retain(|c| c.name != n);
        e.task_made.forget(n);
        e.aux_decls.extract_from(0, |a| a.name == n).for_each(drop);
        e.module_aux_lemmas.extract_from(0, |a| a.name == n).for_each(drop);
        e.module_matchers.extract_from(0, |a| a.name == n).for_each(drop);
    }
    Ok(())
}

/// A command of the file ended: its scopes are those of the environment it leaves (`scopes::end_with_environment`).
pub(crate) fn end_scopes<C: Core>(elab: &mut Elab<C>) {
    if !elab.environment_scopes.differs() || !Meta::<C>::loaded() { return; }
    let Some(mut meta) = Meta::enter(elab) else { return };
    scopes::end_with_environment(&mut meta.rt);
}

/// A command of the file ended: no other has the syntax it converted to Lean.
pub(crate) fn forget_converted_syntax<C: Core>() {
    if let Some(mut meta) = Meta::<C>::enter_alone() { meta.rt.host.converted.clear(); }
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
    if let Ok(path) = std::env::var("LEAP_NATIVE_HOT_OUT") && native_mode() == NativeMode::Profile {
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
        Some(meta) => f(meta.rt.host.source.borrow().as_str()),
        None => f(""),
    }
}

/// A module's source text, persistent: the syntax of the run refers to it.
fn persistent_source(text: &str) -> Obj<lean_rt::view::Str> {
    let source = Obj::<lean_rt::view::Str>::string_of(text);
    source.mark_persistent();
    source
}

fn set_source_file<C: Core>(rt: &mut Rt<MetaHost<C>>, file: &str, source: Obj<lean_rt::view::Str>) -> lean_rt::interp::R<()> {
    install_source_file(rt, Obj::<lean_rt::view::Str>::string_of(file), source)
}

fn install_source_file<C: Core>(
    rt: &mut Rt<MetaHost<C>>, file: Obj<lean_rt::view::Str>, source: Obj<lean_rt::view::Str>,
) -> lean_rt::interp::R<()> {
    rt.track_file_name(file.borrow().addr());
    rt.host.file_name_obj = Some(file.clone());
    rt.host.source = source.clone();
    let out = lean_rt::calls::set_file(rt, file, source, lean_rt::typed::Erased)?;
    rt.host.diagnostic_file = Some(io_value(rt, out, "the source file")?);
    Ok(())
}

/// Checkpoint of `LeapMeta`'s cross-command frontend linter `IO.Ref`s
/// (`frontendLintCommands`, `frontendLinterStates`, `frontendCodeQualityEntryTasks`).
#[derive(Clone)]
pub(crate) struct FrontendLinterCheckpoint {
    refs: Vec<(Obj<lean_rt::view::StRef<Any>>, env::State)>,
    declared_realizations: Option<env::State>,
}

const FRONTEND_LINTER_REFS: [&str; 3] = [
    "_private.LeapMeta.0.Leap.frontendLintCommands",
    "_private.LeapMeta.0.Leap.frontendLinterStates",
    "_private.LeapMeta.0.Leap.frontendCodeQualityEntryTasks",
];

const COMMAND_POS_REF: &str = "_private.LeapMeta.0.Leap.commandPosRef";
const COMPILER_CELLS: [&str; 2] = ["Leap.closedTermsBefore", "Leap.compileNGenCounts"];

fn frontend_cells() -> impl Iterator<Item = &'static str> {
    FRONTEND_LINTER_REFS.into_iter().chain([
        "Leap.fileRef",
        COMMAND_POS_REF,
        "_private.LeapMeta.0.Leap.frontendProfile",
        "_private.LeapMeta.0.Leap.forwardedLazyInfo",
    ]).chain(COMPILER_CELLS)
}

/// Save `LeapMeta`'s cross-command frontend linter state directly on an active runtime.
fn save_frontend_linter_refs_rt<C: Core>(rt: &mut Rt<MetaHost<C>>) -> FrontendLinterCheckpoint {
    let mut refs = Vec::with_capacity(FRONTEND_LINTER_REFS.len());
    for name in FRONTEND_LINTER_REFS {
        if let Some(f) = rt.find_str(name)
            && let Ok(r) = rt.call_objs(f, Vec::new())
            && let Some(cell) = r.borrow().as_any_ref()
        {
            refs.push((cell.to_owned(), env::State::from(cell.get_owned())));
        }
    }
    FrontendLinterCheckpoint {
        refs,
        declared_realizations: rt.host.exts.declared_realizations(),
    }
}

/// Save `LeapMeta`'s cross-command frontend linter state at a command boundary.
pub(crate) fn save_frontend_linters<C: Core>(e: &mut Elab<C>) -> FrontendLinterCheckpoint {
    let Some(mut meta) = Meta::enter(e) else {
        return FrontendLinterCheckpoint { refs: Vec::new(), declared_realizations: None };
    };
    save_frontend_linter_refs_rt(&mut meta.rt)
}

/// Restore `LeapMeta`'s cross-command frontend linter state and clear per-command host caches.
pub(crate) fn restore_frontend_linters<C: Core>(e: &mut Elab<C>, saved: &FrontendLinterCheckpoint) {
    let Some(mut meta) = Meta::enter(e) else { return };
    let rt = &mut meta.rt;
    rt.host.frozen_mctxs.clear();
    rt.host.reducible_target_cache = None;
    rt.host.unfold_reducible_caches.clear();
    rt.host.alpha_share_scratch = None;
    rt.host.live_inst_cache = None;
    rt.host.direct_inst_cache.clear();
    rt.host.find_neg_cache.clear();
    rt.host.info_projection = None;
    rt.host.info_history = Default::default();
    rt.host.deprecated_args.clear();
    rt.host.exts.clear_realization_state();
    rt.host.section_vars = None;
    rt.host.open_decls_cache = None;
    rt.host.outer_scopes.clear();
    rt.host.last_cmd_stx = None;
    rt.host.converted.clear();
    rt.host.overlays = Default::default();
    // A native restore replaces the references' values: Lean code has taken none of them (`ref_set`'s protocol on a
    // shared reference), so each is swapped whole, its previous value released.
    for (r, val) in &saved.refs {
        let _ = r.borrow().swap(rt, val.clone().into_obj());
    }
    rt.host.exts.restore_declared_realizations(saved.declared_realizations.clone());
}

/// After the last snapshots that an edit took back are gone: what [`restore_frontend_linters`] could not reclaim because
/// they still held it.
pub(crate) fn collect_taken_back<C: Core>(e: &mut Elab<C>) {
    if let Some(mut meta) = Meta::enter(e) { meta.rt.host.exts.collect_taken_back(); }
}

/// The source backing the positioned syntax of a corpus diagnostic.
pub fn diagnostic_file<C: Core>(e: &mut Elab<C>, file: &str, text: &str) -> Result<(), String> {
    let Some(mut meta) = Meta::enter(e) else { return Ok(()) };
    let rt = &mut meta.rt;
    let source = persistent_source(text);
    set_source_file(rt, file, source).map_err(|Trap(t)| t)
}

/// Lake's module settings for a module outside any Lake package: none, the frontend's own options alone.
const NO_LAKE_SETTINGS: &str = r#"{"settings":[],"package":null}"#;

/// The start of the current module of a file build, the file `file` with text `text`: Lean code runs in that file
/// (its source information spans `text`), after the initializers of the build's modules it imports, as Lean's
/// import runs them (`env::run_initializers`). Its options are the frontend's over Lake's `settings`, when it has
/// them (`options::prepare_import`).
/// Pre-warm Lake's `file_setup` options in the build zygote for the most common module `settings` JSON
/// so forked lanes hit the `prepare_import` fast path and retain zygote-warmed `dependency_states`.
pub fn warm_import_settings<C: Core>(e: &mut Elab<C>, settings: Option<&str>) {
    let settings = settings.unwrap_or(NO_LAKE_SETTINGS);
    let Some(mut meta) = Meta::enter(e) else { return };
    if !file_build() { return; }
    if let Err(Trap(t)) = options::prepare_import(&mut meta.rt, settings) {
        eprintln!("warming import settings: {t}");
    }
}

fn prepare_module_header<C: Core>(rt: &mut Rt<MetaHost<C>>, module: crate::name::Name, file: &str, text: &str, settings: &str) -> lean_rt::interp::R<()> {
    rt.clear_shared_refs();
    rt.elab().proof_run_epochs = 0;
    rt.host.runs = 0;
    rt.host.diagnostic_runs = 0;
    rt.host.in_diagnostic_run = 0;
    rt.host.realize_scope = None;
    rt.host.realize_overflow_runs = 0;
    rt.host.proof_run_epoch = None;
    rt.host.proof_run_counts.clear();
    rt.host.proof_overflow_runs = 0;
    rt.host.run_lmvar_counts.clear();
    rt.host.diagnostic_run_lmvar_counts.clear();
    rt.host.proof_run_lmvar_counts.clear();
    rt.host.info_epoch = 0;
    rt.host.frozen_mctxs.clear();
    rt.host.reducible_target_cache = None;
    rt.host.unfold_reducible_caches.clear();
    rt.host.alpha_share_scratch = None;
    rt.host.live_inst_cache = None;
    rt.host.direct_inst_cache.clear();
    rt.host.find_neg_cache.clear();
    rt.host.info_projection = None;
    rt.host.info_history = Default::default();
    rt.host.deprecated_args.clear();
    rt.host.exts.clear_realization_state();
    rt.host.info_elaborators_key = None;
    rt.host.info_elaborators.clear();
    rt.host.boxed_fn_cache.clear();
    rt.host.can_unfold_elabs.borrow_mut().clear();
    rt.host.section_vars = None;
    rt.host.open_decls_cache = None;
    rt.host.outer_scopes.clear();
    rt.host.last_cmd_stx = None;
    rt.host.converted.clear();
    let source = persistent_source(text);
    set_source_file(rt, file, source)
        .and_then(|()| options::prepare_import(rt, settings))
        .map(|()| {
            let server = options::in_server(rt);
            let max_errors = (!server).then(|| options::cli_max_errors(rt));
            rt.elab().m.set_server_level(module, server);
            rt.elab().set_max_errors(max_errors);
        })
}

/// Prepare a header-only `--run-main` wrapper (`RunMain.lean`) without running imported initializers or building the
/// module's Lean `Environment` in the parent process: both happen once inside the forked program process.
pub fn prepare_program_module<C: Core>(e: &mut Elab<C>, file: &str, text: &str, settings: Option<&str>) -> Result<(), String> {
    let module = e.module;
    e.deprecated_syntax = None;
    let settings = settings.unwrap_or(NO_LAKE_SETTINGS);
    let Some(mut meta) = Meta::enter(e) else {
        return Err("a file build's options require the module option registry".into());
    };
    if !file_build() {
        return Ok(());
    }
    prepare_module_header(&mut meta.rt, module, file, text, settings).map_err(|Trap(t)| format!("meta layer: {t}"))
}

pub fn begin_module<C: Core>(e: &mut Elab<C>, file: &str, text: &str, settings: Option<&str>, plugins: Option<crate::name::Name>) -> Result<(), String> {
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
    prepare_module_header(rt, module, file, text, settings)
        .and_then(|()| traces::begin_profile(rt))
        .and_then(|()| {
            // `runFrontend` loads the plugins before it processes the header.
            if let Err(e) = env::start_plugins(rt, plugins)? { return env::io_error_trap(rt, e, "the plugins' initializers"); }
            if let Err(e) = env::run_initializers(rt, module, false)? { return env::io_error_trap(rt, e, "the imports' initializers"); }
            rt.release_prepared_cache();
            crate::elab::return_freed_memory();
            Ok(())
        })
        .and_then(|()| env::environment(rt, module))
        .and_then(|env| {
            options::apply_module(rt, &env)?;
            drop(options::install_package(rt, env)?);
            lean_rt::calls::reset_frontend_linters(rt, Obj::scalar(0), lean_rt::typed::Erased)
        })
        .and_then(|out| io_value(rt, out, "the frontend's linter state").map(drop))
        .map_err(|Trap(t)| format!("meta layer: {t}"))
}

/// Stand-in variant of [`begin_module`]: skips `env::run_initializers` when the stock `.olean` has no `no_index`
/// theorems, every non-empty extension in its `ModuleData.entries` is already registered in `persistentEnvExtensionsRef`,
/// and `options::apply_module` succeeds against already-registered options.
pub fn begin_stand_in_module<C: Core>(
    e: &mut Elab<C>, file: &str, text: &str, settings: Option<&str>, images: &StockImages, has_noindex: bool,
) -> Result<(), String> {
    let Some(mut meta) = Meta::enter(e) else { return Ok(()); };
    let module = meta.rt.elab().module;
    let Some(settings) = settings else {
        return Ok(());
    };
    let rt = &mut meta.rt;
    rt.elab().proof_run_epochs = 0;
    rt.host.runs = 0;
    rt.host.diagnostic_runs = 0;
    rt.host.in_diagnostic_run = 0;
    rt.host.realize_scope = None;
    rt.host.realize_overflow_runs = 0;
    rt.host.proof_run_epoch = None;
    rt.host.proof_run_counts.clear();
    rt.host.proof_overflow_runs = 0;
    rt.host.run_lmvar_counts.clear();
    rt.host.diagnostic_run_lmvar_counts.clear();
    rt.host.proof_run_lmvar_counts.clear();
    rt.host.info_epoch = 0;
    rt.host.frozen_mctxs.clear();
    rt.host.reducible_target_cache = None;
    rt.host.unfold_reducible_caches.clear();
    rt.host.alpha_share_scratch = None;
    rt.host.live_inst_cache = None;
    rt.host.direct_inst_cache.clear();
    rt.host.find_neg_cache.clear();
    rt.host.info_projection = None;
    rt.host.info_history = Default::default();
    rt.host.deprecated_args.clear();
    rt.host.exts.clear_realization_state();
    rt.host.info_elaborators_key = None;
    rt.host.info_elaborators.clear();
    rt.host.boxed_fn_cache.clear();
    rt.host.can_unfold_elabs.borrow_mut().clear();
    rt.host.section_vars = None;
    rt.host.open_decls_cache = None;
    rt.host.outer_scopes.clear();
    rt.host.last_cmd_stx = None;
    rt.host.converted.clear();
    let source = persistent_source(text);
    let private_data = images.olean.root(images.parts - 1)
        .downcast::<lean_rt::views::ModuleData>()
        .expect("a part `stock::read` checked");
    set_source_file(rt, file, source)
        .and_then(|()| options::prepare_import(rt, settings))
        .map(|()| {
            let server = options::in_server(rt);
            let max_errors = (!server).then(|| options::cli_max_errors(rt));
            rt.elab().m.set_server_level(module, server);
            rt.elab().set_max_errors(max_errors);
        })
        .and_then(|()| traces::begin_profile(rt))
        .and_then(|()| {
            let need_inits = has_noindex || env::first_unregistered_stock_ext(rt, private_data)?.is_some();
            if need_inits {
                match env::run_initializers(rt, module, false)? {
                    Ok(()) => {}
                    Err(e) => env::io_error_trap(rt, e, "the imports' initializers")?,
                }
                let env = env::environment(rt, module)?;
                options::apply_module(rt, &env)?;
                Ok(env)
            } else {
                let env = env::environment(rt, module)?;
                match options::apply_module(rt, &env) {
                    Ok(()) => Ok(env),
                    Err(_) => {
                        match env::run_initializers(rt, module, false)? {
                            Ok(()) => {}
                            Err(e) => env::io_error_trap(rt, e, "the imports' initializers")?,
                        }
                        let env = env::environment(rt, module)?;
                        options::apply_module(rt, &env)?;
                        Ok(env)
                    }
                }
            }
        })
        .and_then(|env| {
            drop(options::install_package(rt, env)?);
            lean_rt::calls::reset_frontend_linters(rt, Obj::scalar(0), lean_rt::typed::Erased)
        })
        .and_then(|out| io_value(rt, out, "the frontend's linter state").map(drop))
        .map_err(|Trap(t)| format!("meta layer: {t}"))
}

/// While the module being built waits for the kernel, `root` is it and the digest of its source. Its elaboration can end at
/// a question to the kernel, and the module is then built again ([`crate::build::commit_root`]). So that nothing it does
/// is done twice, it ends as well before Lean code writes, prints, opens a file, reads from a handle, or starts or ends a
/// process.
pub fn set_waiting_root<C: Core>(e: &mut Elab<C>, root: Option<(String, crate::artifact::Hash)>) {
    if let Some(mut meta) = Meta::enter(e) { meta.rt.host.waiting_root = root; }
}

/// Record the files the module's Lean code opens for reading from here on (`IO.FS.Handle.mk`), on which a cached
/// artifact of it depends.
pub fn record_file_reads<C: Core>(e: &mut Elab<C>) {
    if let Some(mut meta) = Meta::enter(e) {
        meta.rt.io.start_observing(None);
        meta.rt.host.dynamic_imports = None;
    }
}

/// What the module's Lean code read since [`record_file_reads`], which ends the recording. None, declining cache publication,
/// without the meta runtime, or when an `importModules` failed ([`DynamicImports::refused`]).
pub fn take_file_reads<C: Core>(e: &mut Elab<C>) -> Option<FileReads> {
    let mut meta = Meta::enter(e)?;
    meta.rt.host.file_name_obj = None;
    let file_name = meta.rt.clear_file_name();
    let observed = meta.rt.io.take_observed()?;
    let imports = meta.rt.host.dynamic_imports.take();
    if imports.as_ref().is_some_and(|i| i.refused) { return None; }
    let own = |reads: &std::collections::BTreeSet<lean_rt::prims::io::ObservedRead>| {
        reads.iter().filter(|r| !observed.is_created_temp(&r.abs)).cloned().collect()
    };
    Some(FileReads {
        untracked: !observed.env.is_empty() || !observed.spawned.is_empty() || observed.clock || observed.wrote_non_temp
            || !observed.listed.is_empty() || !observed.lstat.is_empty() || observed.stat_untracked || imports.as_ref().is_some_and(|i| i.searched),
        // The current directory and resolved paths are the checkout's own path, as `fileName` is.
        path_observed: file_name || observed.cwd || !observed.real.is_empty(),
        dynamic_imports: imports.map(|i| i.outside.into_iter().collect()),
        files: own(&observed.read_details),
        linter_files: own(&observed.linter_reads),
    })
}

/// What a module's elaboration imported with `Lean.importModules`.
#[derive(Default)]
struct DynamicImports {
    /// The modules it reached outside the module's own import closure (`Core::imported_outside`): those are in no cache
    /// key at all.
    outside: std::collections::BTreeSet<String>,
    /// Whether one of the imports failed, which Lean code can catch. It may succeed once the dependencies have the
    /// module or the build loads more of them, and neither is in a cache key.
    refused: bool,
    /// Whether one looked in the directories of a search path that Lean code has set: what they have is in no cache key either.
    searched: bool,
}

impl DynamicImports {
    fn merge(&mut self, other: Self) {
        self.outside.extend(other.outside);
        self.refused |= other.refused;
        self.searched |= other.searched;
    }
}

/// What a module's elaboration had to do with the outside of its process ([`take_file_reads`]).
#[derive(Default)]
pub struct FileReads {
    /// The files its commands opened for reading or probed (`IO.FS.Handle.mk`, `System.FilePath.metadata`), by the path as given
    /// and made absolute.
    pub files: Vec<lean_rt::prims::io::ObservedRead>,
    /// Those that its linters did.
    pub linter_files: Vec<lean_rt::prims::io::ObservedRead>,
    /// Whether it read the environment or a clock, listed a directory, read a directory's or a link's metadata, looked for modules on a
    /// search path of its own, started a process or wrote a file, which the cache does not check: a build keeps its result all the same, as Lake does, whose traces do not
    /// name them; `lean FILE` elaborates its file each time.
    pub untracked: bool,
    /// Whether it observed its checkout's path: its `fileName`, the current directory or a resolved path.
    pub path_observed: bool,
    /// Whether elaboration called `Lean.importModules` with at least one module, which can read beyond the module's
    /// header interface level and disables interface-key reuse in [`crate::build::user_cache::UserCache`].
    /// The modules it reached that way outside the module's own import closure.
    pub dynamic_imports: Option<Vec<String>>,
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
    /// Canonical BLAKE3 hash of the exported (`.olean`, level 0) slice of `entries` (computed only for `module` files).
    pub exported_entries_hash: Option<[u8; 32]>,
    /// Canonical BLAKE3 hash of the exported (`.olean`, level 0) slice of `cold_entries` (computed only for `module` files).
    pub exported_cold_entries_hash: Option<[u8; 32]>,
}

fn exported_part_hash(compacted: Option<&lean_rt::region::Compacted>) -> Result<[u8; 32], String> {
    compacted.map_or(Ok(crate::build::interface::empty_exported_entries_hash()), |c| crate::build::interface::exported_entries_hash(&c.bytes))
}

fn ir_summary(ir_root: Ref<'_>) -> (Vec<String>, Vec<String>) {
    let index = lean_rt::images::Images::index_entries(ir_root);
    let mut exts: Vec<String> = index.iter()
        .filter(|(_, arr)| arr.array_size() > 0)
        .map(|(k, _)| k.clone())
        .collect();
    exts.sort_unstable();
    let decls = index
        .get("Lean.IR.declMapExt")
        .map_or_else(Vec::new, |&decls| {
            (0..decls.array_size())
                .map(|k| String::from_utf8(env::code_name_text(decls.array_get(k).field(0)).to_vec()).expect("a name's text"))
                .collect()
        });
    (exts, decls)
}

/// Journal revisions describe when an entry became visible to the
/// runtime. An export also needs the order in which the source commands
/// produced the entries. A proof belongs between its signature and the
/// enclosing command's attributes, including in Lean's extension arrays.
#[derive(Default)]
pub(crate) struct ExportOrder {
    proofs: Vec<(usize, usize, usize)>,
    uses: Vec<usize>,
}

impl ExportOrder {
    pub(crate) fn proof(&mut self, header: usize, before: usize, after: usize) {
        if header < before && before < after {
            self.proofs.push((header, before, after));
        }
    }

    /// Only whole journal ranges move. Inside each one Lean's checked
    /// list gives the insertion order, even when nested callbacks reported
    /// their entries in another order. If a Lean command replaced the
    /// extension across those boundaries the checked list stands as is.
    fn order_uses(&mut self, checked: &mut Vec<super::command_state::ModUse>,
        log: impl Iterator<Item = (usize, super::command_state::ModUse)>,
    ) {
        let (revisions, logged): (Vec<_>, Vec<_>) = log.unzip();
        if logged.len() != checked.len() { return; }
        let indices = self.ordered((0..logged.len()).collect(), |i| revisions[*i]);
        if indices.iter().copied().eq(0..logged.len()) { return; }
        let order: Vec<_> = indices.into_iter().collect();
        for run in order.chunk_by(|&a, &b| a + 1 == b) {
            let range = run[0]..run[0] + run.len();
            if !same_module_uses(&logged[range.clone()], &checked[range]) { return; }
        }
        *checked = order.iter().map(|&i| checked[i]).collect();
        self.uses = order;
    }

    fn ordered<T: Clone>(&self, mut pending: im::Vector<T>, revision: impl Fn(&T) -> usize) -> im::Vector<T> {
        if self.proofs.is_empty() { return pending; }
        let mut ordered = im::Vector::new();
        // Both the headers and the completed proofs arrive in source
        // order. Removing a range preserves the revision order of the
        // remaining journal even if some entries were rolled back.
        for &(header, before, after) in &self.proofs {
            let through = |id| pending.binary_search_by_key(&id, &revision).map_or_else(|i| i, |i| i + 1);
            let (at, start, end) = (through(header), through(before), through(after));
            let proof = pending.slice(start..end);
            ordered.append(pending.slice(..at));
            ordered.append(proof);
        }
        ordered.append(pending);
        ordered
    }
}

fn same_module_uses(a: &[super::command_state::ModUse], b: &[super::command_state::ModUse]) -> bool {
    if a == b { return true; }
    if a.len() != b.len() { return false; }
    let (mut a, mut b) = (a.to_vec(), b.to_vec());
    a.sort_unstable();
    b.sort_unstable();
    a == b
}

#[test]
fn proof_dependencies_keep_callback_order_within_each_command() {
    let key = |n| (crate::name::Name(n), false, false);
    // A native callback logged 3 before Lean reported 2. The earlier
    // proof at revisions 6 and 7 belongs immediately after the header.
    let log = || [(1, key(1)), (3, key(3)), (4, key(2)), (6, key(2)), (7, key(4))].into_iter();
    let mut order = ExportOrder::default();
    order.proof(1, 5, 7);
    let mut uses = vec![key(1), key(2), key(3), key(2), key(4)];
    order.order_uses(&mut uses, log());
    assert_eq!(uses, [key(1), key(2), key(4), key(2), key(3)]);
    assert_eq!(order.uses, [0, 3, 4, 1, 2]);
    for replaced in [
        vec![key(1), key(4), key(2), key(3), key(2)],
        vec![key(1), key(3), key(2), key(4)],
        vec![key(1), key(3), key(3), key(2), key(4)],
    ] {
        let mut order = ExportOrder::default();
        order.proof(1, 5, 7);
        let mut checked = replaced.clone();
        order.order_uses(&mut checked, log());
        assert_eq!(checked, replaced);
        assert!(order.uses.is_empty());
    }
}

#[test]
fn extension_export_orders_proofs_after_their_own_headers() {
    // Two signatures with the same journal position, an intervening
    // attribute, a later command, and a retracted entry in a proof.
    let mut order = ExportOrder::default();
    order.proof(1, 3, 6);
    order.proof(1, 7, 8);
    order.proof(3, 8, 9);
    let entries = im::vector![1, 2, 3, 4, 6, 7, 8, 9, 10];
    assert_eq!(order.ordered(entries, |&i| i), im::vector![1, 4, 6, 8, 2, 3, 9, 7, 10]);
}

/// What the current module of a file build exports to the persistent extensions without records (the entries
/// `.olean` stores, `env::module_export`), as two compacted regions of Lean objects: one with `ModuleData.entries`
/// per olean level (`Section::Entries`), and one with IR entries (`Section::Ir`); the engine's terms in them become
/// Lean's own `Expr`s. The module's artifact holds both regions, and its importers map them from there
/// ([`install_module_entries`]).
pub(crate) fn export_module_entries<C: Core>(e: &mut Elab<C>, consts: &[crate::name::Name], order: &ExportOrder) -> Result<Option<ExportedRegions>, String> {
    let module = e.m.st_ref().names.module_text(e.module);
    let is_module = e.module_file;
    let Some(mut meta) = Meta::enter(e) else { return Ok(None); };
    assert!(file_build(), "module entries outside a file build");
    let rt = &mut meta.rt;
    let (entries_raw, cold_raw, cold_entries_exts, ir_raw) = env::module_export(rt, is_module, consts, order).map_err(|Trap(t)| format!("meta layer: exporting entries: {t}"))?;
    let entries_root = env::State::adopt(entries_raw);
    let cold_root = cold_raw.map(env::State::adopt);
    let ir_root = env::State::adopt(ir_raw);
    let (ir_exts, ir_decls) = ir_summary(ir_root.ref_handle());
    let entries = compact_entries(rt, &module, entries_root.ref_handle())?;
    let cold_entries = cold_root.as_ref().map(|r| compact_entries(rt, &format!("{module}#cold"), r.ref_handle())).transpose()?;
    let ir = compact_entries(rt, &format!("{module}#ir"), ir_root.ref_handle())?;
    let (exported_entries_hash, exported_cold_entries_hash) = if is_module {
        (Some(exported_part_hash(Some(&entries))?), Some(exported_part_hash(cold_entries.as_ref())?))
    } else {
        (None, None)
    };
    Ok(Some(ExportedRegions { entries, cold_entries, cold_entries_exts, ir, ir_exts, ir_decls, exported_entries_hash, exported_cold_entries_hash }))
}

/// What stock's build of `module` exports to the persistent extensions without records (`env::stand_in_export`),
/// as the regions of a stand-in's artifact.
pub fn export_stand_in_entries<C: Core>(e: &mut Elab<C>, module: &str, is_module: bool) -> Result<Option<ExportedRegions>, String> {
    let Some(mut meta) = Meta::enter(e) else { return Ok(None); };
    assert!(file_build(), "module entries outside a file build");
    let rt = &mut meta.rt;
    let (entries_raw, cold_raw, cold_entries_exts, ir_raw) = env::stand_in_export(rt, module)?;
    let entries_root = env::State::adopt(entries_raw);
    let cold_root = cold_raw.map(env::State::adopt);
    let ir_root = env::State::adopt(ir_raw);
    let (ir_exts, ir_decls) = ir_summary(ir_root.ref_handle());
    let entries = compact_entries(rt, module, entries_root.ref_handle())?;
    let cold_entries = cold_root.as_ref().map(|r| compact_entries(rt, &format!("{module}#cold"), r.ref_handle())).transpose()?;
    let ir = compact_entries(rt, &format!("{module}#ir"), ir_root.ref_handle())?;
    let (exported_entries_hash, exported_cold_entries_hash) = if is_module {
        (Some(exported_part_hash(Some(&entries))?), Some(exported_part_hash(cold_entries.as_ref())?))
    } else {
        (None, None)
    };
    Ok(Some(ExportedRegions { entries, cold_entries, cold_entries_exts, ir, ir_exts, ir_decls, exported_entries_hash, exported_cold_entries_hash }))
}

/// The files of a module of stock's build, each with the hash its build's trace recorded: its `.olean` parts (exported,
/// server, private; one outside the module system) and its `.ir.sig` and `.ir` (none when it has no IR); and the log
/// of its build, as its trace records it ([`StockFiles::messages`]).
pub struct StockFiles {
    pub trace: Option<(std::path::PathBuf, [u8; 32])>,
    pub olean: Vec<(std::path::PathBuf, Option<u64>)>,
    pub ir: Vec<(std::path::PathBuf, Option<u64>)>,
    log: serde_json::Value,
}

fn read_stock_image(files: &[(std::path::PathBuf, Option<u64>)], tc: &lean_rt::verified::Toolchain) -> Result<lean_rt::verified::Image, String> {
    if files.iter().all(|(_, h)| h.is_some()) {
        let with_hash: Vec<(&std::path::Path, u64)> = files.iter().map(|(p, h)| (p.as_path(), h.unwrap())).collect();
        lean_rt::verified::Image::read(&with_hash, tc).map_err(|r| r.0)
    } else {
        let paths: Vec<&std::path::Path> = files.iter().map(|(p, _)| p.as_path()).collect();
        lean_rt::verified::Image::read_unhashed(&paths, tc).map_err(|r| r.0)
    }
}

impl StockFiles {
    /// The files of the module whose `.olean` is `olean`, as the build's trace beside it (`.trace`) lists its outputs:
    /// each `HASH.EXT` is the file of extension `EXT` beside the `.olean`, which must hash to `HASH`.
    pub fn of(olean: &std::path::Path) -> Result<StockFiles, String> {
        let olean = if olean.is_absolute() {
            olean.to_path_buf()
        } else {
            std::env::current_dir().map_err(|e| format!("current_dir: {e}"))?.join(olean)
        };
        let base = olean.with_extension("");
        let trace = olean.with_extension("trace");
        let text = std::fs::read_to_string(&trace).map_err(|e| format!("{}: {e}", trace.display()))?;
        let trace_hash = *blake3::hash(text.as_bytes()).as_bytes();
        let mut json: serde_json::Value = serde_json::from_str(&text).map_err(|e| format!("{}: {e}", trace.display()))?;
        let outputs = &json["outputs"];
        let file = |v: &serde_json::Value| -> Result<(std::path::PathBuf, Option<u64>), String> {
            let s = v.as_str().ok_or_else(|| format!("{}: an output that is not a file's hash", trace.display()))?;
            let (hash, ext) = s.split_once('.').ok_or_else(|| format!("{}: output {s}", trace.display()))?;
            let hash = u64::from_str_radix(hash, 16).map_err(|_| format!("{}: output {s}", trace.display()))?;
            Ok((std::path::PathBuf::from(format!("{}.{ext}", base.display())), Some(hash)))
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
        Ok(StockFiles { trace: Some((trace, trace_hash)), olean, ir, log: json["log"].take() })
    }

    /// Like [`StockFiles::of`], but when no Lake `.trace` exists beside `olean` (used only by
    /// `lean --setup`'s `LEAN_PATH` fallback for standalone `.olean` files), reads part 0 to check
    /// `isModule` (`Lean/Environment.lean:2479-2492`): non-`module` files load `.olean` alone
    /// (ignoring any leftover `.olean.server`/`.olean.private`/`.ir.sig`/`.ir`), while `module`
    /// files require all three `.olean` parts and load `.ir.sig`+`.ir` together when `.ir.sig`
    /// exists (`Lean/Environment.lean:2494-2506`, requiring `.ir`).
    pub fn of_or_untraced(olean: &std::path::Path) -> Result<StockFiles, String> {
        let olean = if olean.is_absolute() {
            olean.to_path_buf()
        } else {
            std::env::current_dir().map_err(|e| format!("current_dir: {e}"))?.join(olean)
        };
        if olean.with_extension("trace").exists() {
            return Self::of(&olean);
        }
        let main = lean_rt::verified::Image::read_unhashed(&[olean.as_path()], &stock_toolchain())
            .map_err(|r| r.0)?;
        let is_module = main.module_data(0)?.is_module();
        let base = olean.with_extension("");
        let (parts, ir) = if is_module {
            let server = std::path::PathBuf::from(format!("{}.olean.server", base.display()));
            let private = std::path::PathBuf::from(format!("{}.olean.private", base.display()));
            let parts = vec![(olean, None), (server, None), (private, None)];
            let ir_sig = std::path::PathBuf::from(format!("{}.ir.sig", base.display()));
            let ir = if ir_sig.exists() {
                let ir_file = std::path::PathBuf::from(format!("{}.ir", base.display()));
                vec![(ir_sig, None), (ir_file, None)]
            } else {
                Vec::new()
            };
            (parts, ir)
        } else {
            (vec![(olean, None)], Vec::new())
        };
        Ok(StockFiles { trace: None, olean: parts, ir, log: serde_json::Value::Null })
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

/// The toolchain whose stock files a build takes (the active Lean patch).
fn stock_toolchain() -> lean_rt::verified::Toolchain<'static> {
    let p = lean_rt::patches::active();
    lean_rt::verified::Toolchain { version: p.version, githash: p.githash }
}

/// A module of stock's build from its files `files`, read as files leap does not trust (`lean_rt::verified`), the
/// `module`-th of the build: what `LeapExport` exports of it ([`stock::StockModule`]), its extension entries and IR
/// compacted for its artifact, its immortal images, and the exact `(path, blake3)` pairs consumed from disk.
pub fn stock_module<C: Core>(e: &mut Elab<C>, name: &str, files: &StockFiles, module: u32)
    -> Result<(stock::StockModule, ExportedRegions, StockImages, Vec<(std::path::PathBuf, [u8; 32])>), String>
{
    use lean_rt::verified::Image;
    if files.olean.len() > 1 && files.ir.is_empty() {
        return Err(if files.trace.is_some() {
            format!("{name}: stock module `.trace` has no `.ir` outputs (`compiler.postponeCompile`)")
        } else {
            format!("{name}: stock module has no `.ir` outputs")
        });
    }
    let tc = stock_toolchain();
    let read = |files: &[(std::path::PathBuf, Option<u64>)]| read_stock_image(files, &tc);
    // The images live as long as the process, as a mapped image does: their objects are persistent, which the runtime
    // never frees, and caches of persistent objects (names, converted terms) are keyed by their addresses.
    let olean: &'static Image = read(&files.olean)?.into_immortal();
    let ir_image: Option<&'static Image> = if files.ir.is_empty() { None } else { Some(read(&files.ir)?.into_immortal()) };
    let mut consumed = Vec::with_capacity(1 + files.olean.len() + files.ir.len());
    if let Some(trace) = &files.trace {
        consumed.push(trace.clone());
    }
    consumed.extend(files.olean.iter().zip(olean.hashes()).map(|((p, _), &h)| (p.clone(), h)));
    if let Some(ir) = ir_image {
        consumed.extend(files.ir.iter().zip(ir.hashes()).map(|((p, _), &h)| (p.clone(), h)));
    }
    let ir_root = match ir_image {
        Some(ir) => Some(ir.module_data(files.ir.len() - 1).map_err(|e| format!("its IR: {e}"))?),
        None => None,
    };
    let mut meta = Meta::enter(e).ok_or("no meta layer")?;
    let rt = &mut meta.rt;
    let n = files.olean.len();
    let stock = stock::read(rt, &olean, n, module)?;
    // The entries of each part, as the parts' roots hold them, checked to be `ModuleData` by `stock::read`.
    let parts = [0, n.min(2) - 1, n - 1].map(|i| olean.root(i).downcast::<lean_rt::views::ModuleData>().expect("a part `stock::read` checked"));
    let ir_view = ir_root.unwrap_or(parts[2]);
    let (entries_root, cold_root, cold_entries_exts, ir_root) = env::stock_export(parts.map(|p| p.erase()), ir_root.map(|r| r.erase()));
    // Their entries are the images' objects, persistent: only the arrays made here go.
    let (entries_root, cold_root, ir_root) = (env::State::adopt(entries_root), cold_root.map(env::State::adopt), env::State::adopt(ir_root));
    let (ir_exts, ir_decls) = ir_summary(ir_root.ref_handle());
    let is_module = stock.visibility.get("module").and_then(|v| v.as_bool()).unwrap_or(false);
    let entries = compact_entries(rt, name, entries_root.ref_handle())?;
    let cold_entries = cold_root.as_ref().map(|r| compact_entries(rt, &format!("{name}#cold"), r.ref_handle())).transpose()?;
    let ir = compact_entries(rt, &format!("{name}#ir"), ir_root.ref_handle())?;
    let (exported_entries_hash, exported_cold_entries_hash) = if is_module {
        (Some(exported_part_hash(Some(&entries))?), Some(exported_part_hash(cold_entries.as_ref())?))
    } else {
        (None, None)
    };
    Ok((stock, ExportedRegions { entries, cold_entries, cold_entries_exts, ir, ir_exts, ir_decls, exported_entries_hash, exported_cold_entries_hash }, StockImages { olean, parts: n, ir_view }, consumed))
}

fn header_from_image(image: &lean_rt::verified::Image) -> Result<(bool, Vec<crate::build::plan::Import>), String> {
    let data = image.module_data(0)?;
    let imports = data.imports().iter().map(|i| crate::build::plan::Import {
        module: crate::name::lean_module_text(i.module()), import_all: i.import_all(), is_exported: i.is_exported(), is_meta: i.is_meta() }).collect();
    Ok((data.is_module(), imports))
}

/// The header of the module whose `.olean` of stock's build is `olean`, as its build had it: whether it is a `module`, and its imports.
pub fn stock_header(olean: &std::path::Path) -> Result<(bool, Vec<crate::build::plan::Import>), String> {
    let files = StockFiles::of(olean)?;
    header_from_image(&read_stock_image(&files.olean[..1], &stock_toolchain())?)
}

/// Like [`stock_header`], accepting standalone `.olean` files on `LEAN_PATH` without a Lake `.trace`.
pub fn stock_header_or_untraced(olean: &std::path::Path) -> Result<(bool, Vec<crate::build::plan::Import>), String> {
    if olean.with_extension("trace").exists() {
        return stock_header(olean);
    }
    let image = lean_rt::verified::Image::read_unhashed(&[olean], &stock_toolchain()).map_err(|r| r.0)?;
    header_from_image(&image)
}

/// The `.olean` image of a module of stock's build, kept for the process as [`stock_module`]'s are: names and terms
/// converted from its objects are cached by their addresses.
#[derive(Clone, Copy)]
pub struct StockOlean {
    /// Its private part, which has all of its constants, checked to be `ModuleData` once read.
    root: lean_rt::obj::Ref<'static, lean_rt::views::ModuleData>,
}

impl StockOlean {
    /// The image of the module whose files are `files`.
    pub fn read(files: &StockFiles) -> Result<StockOlean, String> {
        let image = read_stock_image(&files.olean, &stock_toolchain())?.into_immortal();
        let last = files.olean.len() - 1;
        let root = image.module_data(last).map_err(|e| format!("part {last}: {e}"))?;
        Ok(StockOlean { root })
    }

    /// Its constants named `names` ([`stock::constants_named`]).
    pub fn constants<C: Core>(&self, e: &mut Elab<C>, names: &[crate::name::Name]) -> Result<Vec<Option<crate::env::Const>>, String> {
        let mut meta = Meta::enter(e).ok_or("no meta layer")?;
        stock::constants_named(&mut meta.rt.host, self.root, names)
    }
}

/// Whether the current module's environment marks `n` `@[extern]` (Lean's `isExtern`): its compiled code is the
/// attribute's, not what its value compiles to.
pub fn is_extern<C: Core>(e: &mut Elab<C>, n: crate::name::Name) -> Result<bool, String> {
    let module = e.module;
    let mut meta = Meta::enter(e).ok_or("no meta layer")?;
    let rt = &mut meta.rt;
    let env = env::environment(rt, module).map_err(|t| t.0)?;
    let name = syntax::lean_name_owned(&mut rt.host, n);
    lean_rt::calls::is_extern(rt, env.into_obj(), name).map_err(|t| t.0)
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

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum HelperPhase { Lcnf, Ir }

/// One temporary verified provider image. The only stock objects handed to Lean
/// are those read by irHeadsAt, whose Name.append override reads structurally.
/// Keep only native names, strings and verdicts after this image goes away.
pub(crate) struct StockCode {
    pub definer: Name,
    phase: HelperPhase,
    image: lean_rt::verified::Image,
}

impl StockCode {
    pub fn read(files: &StockFiles, definer: Name, phase: HelperPhase) -> Result<Self, String> {
        let parts = if phase == HelperPhase::Ir && !files.ir.is_empty() { &files.ir } else { &files.olean };
        let image = read_stock_image(parts, &stock_toolchain())?;
        Ok(Self { definer, phase, image })
    }

    #[cfg(debug_assertions)]
    fn check_names<C: Core>(&self, host: &MetaHost<C>) {
        let inside = |a: usize| self.image.spans().any(|r| r.contains(&a));
        assert!(!host.native_names.keys().any(|&a| inside(a)) && !host.persistent_name_memo.iter().any(|&(a, _)| a != 0 && inside(a)),
            "a name of a stock image that goes is in the host's name cache");
    }

    /// Check helpers and return their dependencies, which the importer resolves in its own view.
    pub fn helpers<C: Core>(&self, e: &mut Elab<C>, functions: &[Name]) -> Result<Vec<Result<Vec<Name>, String>>, String> {
        let module = e.module;
        let mut meta = Meta::enter(e).ok_or("no meta layer")?;
        let rt = &mut meta.rt;
        let result = match self.phase {
            HelperPhase::Lcnf => stock::helper_lcnf(rt, &self.image, self.definer, functions),
            HelperPhase::Ir => stock::helper_ir(rt, &self.image, module, self.definer, functions),
        };
        #[cfg(debug_assertions)]
        self.check_names(&rt.host);
        result
    }

    /// Stock's interface for each function (LeapMeta's irSig and irVia), if compiled.
    pub fn heads<C: Core>(&self, e: &mut Elab<C>, names: &[Name]) -> Result<Vec<Option<(String, Option<String>)>>, String> {
        assert!(self.phase == HelperPhase::Ir);
        let root = self.image.module_data(self.image.hashes().len() - 1).map_err(|e| format!("its IR: {e}"))?;
        let mut meta = Meta::enter(e).ok_or("no meta layer")?;
        let heads = stock::ir_heads_at(&mut meta.rt, root, names).map_err(|t| format!("its IR: {}", t.0));
        #[cfg(debug_assertions)]
        self.check_names(&meta.rt.host);
        heads
    }
}

/// The verified images of a module of stock's build ([`stock_module`]), which its records are made from once its
/// constants are installed ([`StockImages::records`]).
pub struct StockImages {
    olean: &'static lean_rt::verified::Image,
    parts: usize,
    ir_view: lean_rt::obj::Ref<'static, lean_rt::views::ModuleData>,
}

impl StockImages {
    /// Whether the module has both `[builtin_init]` and `[init]` declarations, whose common order stock's files don't have. Their places
    /// in the source don't tell it either: a macro can give its commands any.
    pub fn mixes_initializers(&self) -> bool {
        use lean_native::exe_meta::read_init_attr_from_entries;
        let private = self.olean.root(self.parts - 1).downcast::<lean_rt::views::ModuleData>().expect("a part `stock::read` checked");
        ["Lean.builtinInitAttr", "Lean.regularInitAttr"].iter().all(|attribute| {
            let mut inits = Vec::new();
            for data in [private, self.ir_view] { read_init_attr_from_entries(data.entries().erase(), attribute, false, &mut inits); }
            !inits.is_empty()
        })
    }

    /// Populate `ir_uses`, `own_ir`, and `compiler_uses` on `stock` after `begin_stand_in_module` has prepared the
    /// module's `Environment`, avoiding a redundant `env::environment` build before `options::prepare_import`.
    pub fn populate_mixing<C: Core>(&self, e: &mut Elab<C>, stock: &mut stock::StockModule) -> Result<(), String> {
        let mut meta = Meta::enter(e).ok_or("no meta layer")?;
        let rt = &mut meta.rt;
        let current = rt.elab().module;
        let env = env::environment(rt, current).map_err(|t| t.0)?;
        let private = self.olean.root(self.parts - 1)
            .downcast::<lean_rt::views::ModuleData>()
            .expect("a part `stock::read` checked");
        stock.ir_uses = stock::ir_uses(rt, env.ref_handle(), self.ir_view).map_err(|t| format!("its IR: {}", t.0))?;
        stock.own_ir = stock::ir_names(rt, self.ir_view).map_err(|t| format!("its IR: {}", t.0))?;
        stock.compiler_uses = stock::compiler_uses(rt, private).map_err(|t| format!("its compiler data: {}", t.0))?;
        Ok(())
    }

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
        stock_records(rt, env.ref_handle(), levels, name).map_err(|t| format!("its records: {}", t.0))
    }
}

/// The records `TermElab.exportMeta` writes for `module`, known from its stock `.olean` data `levels` (exported, server
/// and private `ModuleData`, borrowed), made by LeapMeta's `stockModuleRecords` in the lane's environment `env`
/// (borrowed), which has the module's imports, their initializers run, and the module's constants.
pub fn stock_records<C: Core>(rt: &mut Rt<MetaHost<C>>, env: Ref<'_>, levels: [Ref<'_, lean_rt::views::ModuleData>; 3], module: crate::name::Name) -> lean_rt::interp::R<Vec<String>> {
    let levels = Obj::array_of(levels.into_iter().map(|l| l.to_owned()));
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
    let out = base.and_then(|_| lean_rt::calls::stock_module_records(rt, env.to_owned(), levels.borrow(), name, lean_rt::typed::Erased));
    rt.host.sync.clear();
    let e = rt.elab();
    e.m.restore(saved);
    let after = (e.m.environment_stamp(), e.aux_decls.len(), e.compile_queue.len(), e.new_entries.len());
    drop(levels);
    if after != stamp {
        return lean_rt::interp::trap(format!("a stock module's records changed the environment: {stamp:?} to {after:?}"));
    }
    let out = io_value(rt, out?, "a stock module's records")?;
    Ok(out.borrow().iter().map(|line| line.as_str().to_owned()).collect())
}

/// The objects reachable from `root` as a compacted region at `module`'s preferred address.
fn compact_entries<C: Core>(rt: &mut Rt<MetaHost<C>>, module: &str, root: Ref<'_>) -> Result<lean_rt::region::Compacted, String> {
    let hash = blake3::hash(module.as_bytes());
    // Keep preferred mappings below the 47-bit user-address ceiling, away from low executable mappings.
    let base = (1usize << 32) + (((u64::from_le_bytes(hash.as_bytes()[..8].try_into().expect("8 bytes")) % (1 << 30)) << 16) as usize);
    lean_rt::region::compact(root, base, &mut |o| handles::native_term(rt, o).map_err(|Trap(t)| t))
        .map_err(|e| format!("meta layer: compacting the module's entries: {e}"))
}

/// Map `section` of the artifact `artifact` of `module` at `path`, open as `file`, with the directory `directory`: the
/// region and its content hash. An artifact whose section cannot be mapped is given up (`build::partial::refused`).
fn try_map_region(
    module: &str,
    section: crate::artifact::Section,
    path: &std::path::Path,
    file: &std::fs::File,
    directory: &crate::artifact::Directory,
) -> Result<(lean_rt::region::Region, [u8; 32]), String> {
    let (offset, len, hash) = directory.place(section).map_err(|e| format!("{module}: {e}"))?;
    let cached = cached_region_header(&hash).map(|c| lean_rt::region::CachedHeader { base: c.base, root_rel: c.root_rel });
    let region = lean_rt::region::map_section_cached(path, file, offset, len, &hash, cached)
        .map_err(|e| format!("{module}: mapping its {section:?}: {e}"))?;
    Ok((region, hash))
}

fn map_region(module: &str, artifact: &crate::artifact::Hash, section: crate::artifact::Section, path: &std::path::Path, file: &std::fs::File, directory: &crate::artifact::Directory) -> (lean_rt::region::Region, [u8; 32]) {
    let refused = |cause: String| -> ! { crate::build::partial::refused(artifact, Some(module), &cause) };
    let (offset, len, hash) = directory.place(section).unwrap_or_else(|e| refused(e));
    let cached = cached_region_header(&hash).map(|c| lean_rt::region::CachedHeader { base: c.base, root_rel: c.root_rel });
    let region = lean_rt::region::map_section_cached(path, file, offset, len, &hash, cached)
        .unwrap_or_else(|e| refused(format!("mapping its {section:?}: {e}")));
    (region, hash)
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
    if let Some(ir) = &pending_ir {
        let content = ir.hash;
        let (offset, len, entries_hash) = artifact.place(crate::artifact::Section::Entries)
            .map_err(|e| format!("{module}: {e}"))?;
        // In a multi-module build zygote, pack immutable `Section::Entries` directly into the single shared
        // `ZygotePack` VMA and index it once so forked lanes inherit it without per-lane open/mmap/index churn.
        if !meta.rt.host.exts.in_lane_mode()
            && is_multi_module_build()
            && entries_immutable != Some(false)
            && let Some(region) = env::zygote_pack_append(&artifact.file, offset, len, &entries_hash)
        {
            env::install_module_entries(&mut meta.rt, module, region, content, true, pending_cold, has_cold_split, pending_ir);
            return Ok(());
        }
        let pending_entries = env::PendingModuleEntries {
            path: artifact.path.clone(),
            offset,
            len,
            hash: entries_hash,
            immutable: entries_immutable,
        };
        env::install_pending_module_entries(&mut meta.rt, module, pending_entries, content, pending_cold, has_cold_split, pending_ir);
        return Ok(());
    }
    // Without a separate IR section the entries contain the IR declarations.
    let (region, content) = map_region(module, &artifact.hash, crate::artifact::Section::Entries, &artifact.path, &artifact.file, artifact.directory());
    let immutable = entries_immutable.unwrap_or_else(|| !lean_rt::region::holds_mutable_cells(&region));
    env::install_module_entries(&mut meta.rt, module, region, content, immutable, pending_cold, has_cold_split, None);
    Ok(())
}

/// How the IR a file build exported for `module` differs from stock's `.ir` (`ir_compare::ir_difference`); `None` without the
/// meta layer.
pub fn module_ir_difference<C: Core>(e: &mut Elab<C>, module: &str, known: &[(crate::name::Name, crate::name::Name)]) -> Option<Result<ir_compare::IrDifference, String>> {
    let mut meta = Meta::enter(e)?;
    if !file_build() {
        return None;
    }
    Some(ir_compare::ir_difference(&mut meta.rt, module, known))
}

/// How Lean code runs (`LEAP_NATIVE`): from native code where the environment's library has some (unset), from IR
/// only (`off`: the interpreter, the reference tier), or from a profiling library with frame pointers and symbols
/// (`profile`).
#[derive(Clone, Copy, PartialEq)]
enum NativeMode { On, Off, Profile }

fn native_mode() -> NativeMode {
    match std::env::var("LEAP_NATIVE").as_deref() {
        Err(_) => NativeMode::On,
        Ok("off") => NativeMode::Off,
        Ok("profile") => NativeMode::Profile,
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

/// Whether the toolchain leap runs has the module `name`. A project's module can begin with the name of a toolchain's
/// library too ([`toolchain_module`]), `Lake.Extra` for example.
pub(in crate::elab::lean_meta) fn in_toolchain(name: &str) -> bool {
    match toolchain_set() {
        Some(set) if set.contains_key("LeapMeta") => set.contains_key(name),
        _ => toolchain_module(name),
    }
}

/// This machine's cache of what leap prepares from content: native libraries (`native/`), the interpreter's
/// prepared code (`prepared/`) and image hashes.
///
/// In an isolated run ([`cache_base_dir`] is `Some`), this is the project-writable run cache
/// (`.lake/leap/run-cache`); use [`trusted_cache_dir`] or [`trusted_dir`] for any read that can skip a build or
/// kernel check.
pub(crate) fn cache_dir() -> std::path::PathBuf {
    if let Some(dir) = std::env::var_os(RUN_CACHE_DIR) {
        return std::path::PathBuf::from(dir);
    }
    home_cache_dir()
}

/// The read-only home cache of a run that caches apart from it ([`claim_workspace`]): the one cache whose module
/// artifacts, index entries, snapshots and native libraries such a run takes without building or checking them again.
/// What the run's own cache holds, the project could have written, so it is never a reason to skip a check.
pub(crate) fn cache_base_dir() -> Option<std::path::PathBuf> {
    std::env::var_os(RUN_CACHE_DIR).map(|_| home_cache_dir())
}

/// Whether this run trusts files under its workspace or writable cache ([`cache_dir`]) to skip builds or kernel
/// checks: `true` in a normal run, `false` in an isolated run where `.lake/leap` and `.lake/leap/run-cache` are
/// project-writable.
#[inline]
pub(crate) fn trusts_run_cache() -> bool {
    std::env::var_os(RUN_CACHE_DIR).is_none()
}

/// The cache root whose sidecars and cached sets this run trusts to skip builds or checks: the read-only home cache
/// ([`cache_base_dir`]) in an isolated run, and [`cache_dir`] in a normal run.
pub(crate) fn trusted_cache_dir() -> std::path::PathBuf {
    cache_base_dir().unwrap_or_else(cache_dir)
}

/// The canonical path of `dir` when project code cannot write it in this run, so sidecar files opened under the
/// returned path (`set-index.bin`, `dep-digests.bin`, `ws-meta.bin`, `stand-in-modules.txt`) may be trusted.
///
/// In a normal run (`LEAP_RUN_CACHE_DIR` unset), returns `Some(dir.to_path_buf())` immediately (one env check, no
/// syscalls). In an isolated run, returns `Some(canonical_dir)` only when `dir` canonicalizes inside a read-only
/// trusted root (the read-only home cache, the release distribution root, or a non-writable `LEAP_TOOLCHAIN` outside
/// the workspace) and never inside the writable run cache or claimed workspace. Callers must read sidecars from the
/// returned canonical path rather than the original `dir` so a symlink in project-writable space cannot be swapped
/// between the check and the read.
pub(crate) fn trusted_dir(dir: &std::path::Path) -> Option<std::path::PathBuf> {
    let Some(base) = cache_base_dir() else {
        return Some(dir.to_path_buf());
    };
    let Some(run_dir) = std::env::var_os(RUN_CACHE_DIR) else {
        return Some(dir.to_path_buf());
    };
    trusted_dir_in(
        dir,
        &base,
        std::path::Path::new(&run_dir),
        crate::cli::distribution_root().as_deref(),
        std::env::var_os("LEAP_TOOLCHAIN").as_deref().map(std::path::Path::new),
    )
}

fn trusted_dir_in(
    dir: &std::path::Path,
    base: &std::path::Path,
    run_dir: &std::path::Path,
    dist_root: Option<&std::path::Path>,
    toolchain: Option<&std::path::Path>,
) -> Option<std::path::PathBuf> {
    let canon = std::fs::canonicalize(dir).ok()?;
    let run_canon = std::fs::canonicalize(run_dir).unwrap_or_else(|_| run_dir.to_path_buf());
    if canon.starts_with(&run_canon) {
        return None;
    }
    // In a workspace isolated run (`<ws>/.lake/leap/run-cache`), nothing under `<ws>` is trusted.
    if run_canon.file_name() == Some(std::ffi::OsStr::new("run-cache"))
        && let Some(leap_dir) = run_canon.parent()
        && leap_dir.file_name() == Some(std::ffi::OsStr::new("leap"))
        && let Some(lake_dir) = leap_dir.parent()
        && lake_dir.file_name() == Some(std::ffi::OsStr::new(".lake"))
        && let Some(ws_dir) = lake_dir.parent()
        && canon.starts_with(ws_dir)
    {
        return None;
    }
    let under = |root: &std::path::Path| {
        std::fs::canonicalize(root).is_ok_and(|r| canon.starts_with(&r))
    };
    let under_ro_toolchain = |tc: &std::path::Path| {
        std::fs::canonicalize(tc)
            .ok()
            .is_some_and(|r| canon.starts_with(&r) && r.is_dir() && matches!(writable(&r), Ok(false)))
    };
    (under(base) || dist_root.is_some_and(under) || toolchain.is_some_and(under_ro_toolchain)).then_some(canon)
}

/// `$HOME/.cache/leap`, whatever cache a run uses: what `leap cache` maintains.
pub(crate) fn home_cache_dir() -> std::path::PathBuf {
    std::path::PathBuf::from(std::env::var("HOME").expect("HOME")).join(".cache/leap")
}

/// Names a run's cache ([`claim_workspace`], [`prepare_script_cache`]) for the processes the run starts. Not a setting: a run
/// sets it, and one that finds it set uses that cache.
const RUN_CACHE_DIR: &str = "LEAP_RUN_CACHE_DIR";

/// Trusted locations for a startup cache directory (such as `startup`, `native-slots`, `term-index`, or `learned`).
///
/// In a normal run (`cache_base_dir().is_none()`), reads check `cache_dir()/<subdir>` followed by any immutable
/// bundled roots, and writes go to `Some(cache_dir()/<subdir>)`.
///
/// In an isolated run (`LEAP_RUN_CACHE_DIR` set, `cache_base_dir().is_some()`), the run cache lives in the
/// project-writable workspace (`.lake/leap/run-cache`) and can be modified by project code during the run. Trusted
/// startup caches therefore read only from `[home_cache_dir()/<subdir>, ...bundled]` and write nothing.
pub(crate) struct TrustedCacheDirs {
    pub read_dirs: Vec<std::path::PathBuf>,
    pub write_dir: Option<std::path::PathBuf>,
}

impl TrustedCacheDirs {
    fn from_roots(
        base: Option<std::path::PathBuf>,
        cache: std::path::PathBuf,
        subdir: &str,
        bundled: Vec<std::path::PathBuf>,
    ) -> Self {
        let (mut read_dirs, write_dir) = if let Some(base) = base {
            (vec![base.join(subdir)], None)
        } else {
            let own = cache.join(subdir);
            (vec![own.clone()], Some(own))
        };
        for root in bundled {
            if !read_dirs.contains(&root) {
                read_dirs.push(root);
            }
        }
        Self { read_dirs, write_dir }
    }

    pub(crate) fn for_subdir(subdir: &str, bundled: Vec<std::path::PathBuf>) -> Self {
        Self::from_roots(cache_base_dir(), cache_dir(), subdir, bundled)
    }

    /// Trusted `startup/` cache roots (`olean-entries.bin`, `ir-functions.bin`, `region-headers.bin`,
    /// `module-visibility.bin`, and any other startup-set cache).
    pub(crate) fn startup() -> Self {
        Self::for_subdir("startup", crate::build::cache::bundled_startup_roots())
    }

    /// Trusted `native-slots/` cache roots.
    pub(crate) fn native_slots() -> Self {
        Self::for_subdir("native-slots", crate::build::cache::bundled_native_slots_roots())
    }

    /// Trusted read/write directories for sidecars stored beside a dependency snapshot (`module-visibility.bin`,
    /// `parser-plan-*.bin`, `parsers-base-*.bin`, `views/*.bin`).
    ///
    /// In normal runs (`cache_base_dir().is_none()`), reads and writes use `snapshot` directly (already a home-cache
    /// mirror for bundled snapshots). In isolated runs (`cache_base_dir().is_some()`), sidecars are never written and
    /// never read from the project-writable run cache (`cache_dir()`); reads check `snapshot` itself when it lies
    /// outside the run cache, plus any existing home-cache mirror under `$HOME/.cache/leap/snapshot-mirrors/`.
    pub(crate) fn snapshot_sidecars(snapshot: &std::path::Path) -> Self {
        let canon = std::fs::canonicalize(snapshot).unwrap_or_else(|_| snapshot.to_path_buf());
        if let Some(base) = cache_base_dir() {
            let run_cache = cache_dir();
            let run_canon = std::fs::canonicalize(&run_cache).unwrap_or_else(|_| run_cache.clone());
            let in_run_cache = snapshot.starts_with(&run_cache) || canon.starts_with(&run_canon);
            let mut read_dirs = Vec::new();
            if !in_run_cache {
                read_dirs.push(canon.clone());
            }
            let mirror = snapshot_mirror_path_in(&base, &canon);
            if mirror.is_dir() && !read_dirs.contains(&mirror) {
                read_dirs.push(mirror);
            }
            Self { read_dirs, write_dir: None }
        } else {
            Self { read_dirs: vec![canon.clone()], write_dir: Some(canon) }
        }
    }
}

/// Trusted file path for a single-file cache directly under the cache root (such as `image-hashes`):
/// `(read_path, write_path)`, where isolated runs read only from the immutable home cache and write nothing.
pub(crate) fn trusted_cache_file(name: &str) -> (std::path::PathBuf, Option<std::path::PathBuf>) {
    if let Some(base) = cache_base_dir() {
        (base.join(name), None)
    } else {
        let path = cache_dir().join(name);
        (path.clone(), Some(path))
    }
}

/// The home cache's entries a run's cache links in: what resolving the workspace and prefetching pages read, and the
/// libraries linked from a workspace's own native code (keyed by their inputs' content), but nothing trusted by the
/// runtime, elaborator, or kernel. Those (artifacts, index entries, snapshots, precompiled module libraries, startup
/// caches, native slots, term indexes, learned sets, image hashes) the run reads from the home cache itself
/// ([`cache_base_dir`] / [`TrustedCacheDirs`]); region packs and file stamps it does without.
const RUN_CACHE_LINKED: &[&str] = &[
    "resolver", "startup-files", "package-configs", "lake-config", "options", "toolchains",
    "native/libraries",
];

/// When `$HOME/.cache/leap` cannot be written (a verifier's sandbox, whose image warmed it read-only), a command runs in
/// one workspace over a state of its own. The first workspace a command opens makes its run: [`make_run_cache`] clears
/// the workspace's `.lake/leap` and caches in `.lake/leap/run-cache`, which the processes the command starts inherit.
/// The run builds in no other workspace, whose state it has not cleared. The first call comes before the command
/// starts a thread or a process.
pub(crate) fn claim_workspace(workspace: &std::path::Path) -> Result<(), String> {
    let workspace = std::fs::canonicalize(workspace).map_err(|e| format!("{}: {e}", workspace.display()))?;
    if let Some(run) = std::env::var_os(RUN_CACHE_DIR) {
        let own = workspace.join(".lake/leap/run-cache");
        return if std::path::Path::new(&run) == own {
            Ok(())
        } else {
            Err(format!("{} is read-only, and this command caches in {}: it builds in no other workspace, such as {}",
                home_cache_dir().display(), std::path::Path::new(&run).display(), workspace.display()))
        };
    }
    let Some(home) = read_only_home()? else { return Ok(()) };
    let dir = make_run_cache(&home, &workspace)
        .map_err(|e| format!("{} is read-only and no cache could be made in {}/.lake/leap: {e}", home.display(), workspace.display()))?;
    leap_sys::process::set_env_var(RUN_CACHE_DIR, &dir);
    Ok(())
}

/// Whether a command that has started threads (a language server's worker) may build in `workspace`: always while
/// `$HOME/.cache/leap` can be written, and otherwise only in the workspace its run was made in ([`claim_workspace`]),
/// which the command must have claimed before it started a thread.
pub(crate) fn in_run(workspace: &std::path::Path) -> Result<(), String> {
    if std::env::var_os(RUN_CACHE_DIR).is_some() {
        return claim_workspace(workspace);
    }
    match read_only_home()? {
        None => Ok(()),
        Some(home) => Err(format!("{} is read-only: start the language server with `leap serve` in {}, which clears its \
            .lake/leap and caches there", home.display(), workspace.display())),
    }
}

/// A cache of its own in the temporary directory, removed when the process exits, for a command that runs a script and
/// builds in no workspace (`lean --run`) while `$HOME/.cache/leap` cannot be written. Called before the command starts
/// a thread or a process.
pub(crate) fn prepare_script_cache() -> Result<(), String> {
    if std::env::var_os(RUN_CACHE_DIR).is_some() {
        return Ok(());
    }
    let Some(home) = read_only_home()? else { return Ok(()) };
    let parent = std::env::temp_dir();
    let prefix = format!("leap-run-{}", std::process::id());
    let dir = leap_sys::fs::create_private_dir(&parent, &prefix)
        .map_err(|e| format!("{} is read-only and no cache could be made in {}: {e}", home.display(), parent.join(&prefix).display()))?;
    leap_sys::process::remove_dir_at_exit(dir.clone());
    let made = RUN_CACHE_LINKED.iter().try_for_each(|sub| link_tree(&home.join(sub), &dir.join(sub)));
    made.map_err(|e| format!("{} is read-only and no cache could be made in {}: {e}", home.display(), dir.display()))?;
    leap_sys::process::set_env_var(RUN_CACHE_DIR, &dir);
    Ok(())
}

/// The home cache when it cannot be written, probed once per process.
pub(crate) fn read_only_home() -> Result<Option<std::path::PathBuf>, String> {
    static PROBED: std::sync::OnceLock<Result<Option<std::path::PathBuf>, String>> = std::sync::OnceLock::new();
    PROBED.get_or_init(|| {
        if std::env::var_os("HOME").is_none() {
            return Ok(None);
        }
        let home = home_cache_dir();
        match writable(&home) {
            Ok(writable) => Ok((!writable).then_some(home)),
            Err(e) => Err(crate::build::output::cache_folder_message(&home, &e, &home)),
        }
    }).clone()
}

/// Whether `dir` can be written, made if missing: `Ok(false)` only for a refusal (read-only filesystem, no permission),
/// any other failure (a full disk) an error rather than a reason to cache elsewhere. The probe is an unnamed file
/// (`O_TMPFILE`), so processes sharing the directory cannot collide on it.
pub(crate) fn writable(dir: &std::path::Path) -> std::io::Result<bool> {
    use std::os::unix::fs::OpenOptionsExt;
    let refused = |e: &std::io::Error| {
        matches!(e.kind(), std::io::ErrorKind::PermissionDenied | std::io::ErrorKind::ReadOnlyFilesystem)
            || e.raw_os_error() == Some(libc::EPERM)
    };
    match std::fs::create_dir_all(dir) {
        Ok(()) => {}
        Err(e) if refused(&e) => return Ok(false),
        Err(e) => return Err(e),
    }
    let named_probe = || {
        // A filesystem or OS without O_TMPFILE: a named probe no other process picks.
        let probe = dir.join(format!(".write-probe-{}", leap_sys::fs::unique_name()));
        match std::fs::File::create_new(&probe) {
            Ok(_) => std::fs::remove_file(&probe).map(|()| true),
            Err(e) if refused(&e) => Ok(false),
            Err(e) => Err(e),
        }
    };
    #[cfg(target_os = "linux")]
    match std::fs::OpenOptions::new().read(true).write(true).custom_flags(libc::O_TMPFILE).open(dir) {
        Ok(_) => Ok(true),
        Err(e) if refused(&e) => Ok(false),
        Err(e) if e.raw_os_error() == Some(libc::EOPNOTSUPP) || e.raw_os_error() == Some(libc::EISDIR) => named_probe(),
        Err(e) => Err(e),
    }
    #[cfg(not(target_os = "linux"))]
    named_probe()
}

/// Parse `(ppid, starttime)` from a Linux `/proc/<pid>/stat` line (`comm` may contain spaces or parentheses).
fn parse_proc_stat_parent_and_start(stat: &str) -> Option<(u32, u64)> {
    let rest = stat.rsplit_once(')')?.1;
    let mut fields = rest.split_ascii_whitespace();
    let _state = fields.next()?;
    let ppid: u32 = fields.next()?.parse().ok()?;
    let starttime: u64 = fields.nth(17)?.parse().ok()?;
    Some((ppid, starttime))
}

fn proc_parent_and_start(pid: u32) -> Option<(u32, u64)> {
    let stat = std::fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
    parse_proc_stat_parent_and_start(&stat)
}

/// Whether `target_pid` (with exact process start time `target_start`) is a strict ancestor of this process. The run
/// lock's holder and the processes here have the numbers of `/proc` ([`leap_sys::procfs`]).
fn is_strict_ancestor(target_pid: u32, target_start: u64) -> bool {
    let Ok(self_pid) = leap_sys::procfs::own_number() else { return false };
    let Some((mut cur, _)) = proc_parent_and_start(self_pid) else { return false };
    for _ in 0..256 {
        if cur == 0 || cur == self_pid {
            return false;
        }
        let Some((ppid, start)) = proc_parent_and_start(cur) else { return false };
        if cur == target_pid {
            return start == target_start;
        }
        if ppid == cur {
            return false;
        }
        cur = ppid;
    }
    false
}

fn write_run_lock_holder(lock: &mut std::fs::File) -> std::io::Result<()> {
    use std::io::{Seek, SeekFrom, Write};
    let pid = leap_sys::procfs::own_number()?;
    let start = proc_parent_and_start(pid).map_or(0, |(_, s)| s);
    lock.set_len(0)?;
    lock.seek(SeekFrom::Start(0))?;
    writeln!(lock, "pid={pid}\nstart={start}")?;
    lock.flush()
}

fn read_run_lock_holder(lock: &mut std::fs::File) -> Option<(u32, u64)> {
    use std::io::{Read, Seek, SeekFrom};
    lock.seek(SeekFrom::Start(0)).ok()?;
    let mut buf = String::new();
    lock.take(256).read_to_string(&mut buf).ok()?;
    let (mut pid, mut start) = (None, None);
    for line in buf.lines() {
        if let Some(v) = line.strip_prefix("pid=") {
            pid = v.trim().parse::<u32>().ok();
        } else if let Some(v) = line.strip_prefix("start=") {
            start = v.trim().parse::<u64>().ok();
        }
    }
    match (pid, start) {
        (Some(p), Some(s)) if p != 0 && s != 0 => Some((p, s)),
        _ => None,
    }
}

fn proc_locks_has_flock_write(locks_text: &str, pid: u32, dev_ino: &str) -> bool {
    for line in locks_text.lines() {
        let mut toks = line.split_ascii_whitespace();
        let Some(_num) = toks.next() else { continue };
        let Some(kind) = toks.next() else { continue };
        if kind != "FLOCK" {
            continue;
        }
        let Some(_advisory) = toks.next() else { continue };
        let Some(mode) = toks.next() else { continue };
        if mode != "WRITE" {
            continue;
        }
        let Some(owner) = toks.next() else { continue };
        let Some(target) = toks.next() else { continue };
        if owner.parse::<u32>().ok() == Some(pid) && target == dev_ino {
            return true;
        }
    }
    false
}

fn parse_fdinfo_mnt_and_ino(fdinfo: &str) -> Option<(u64, u64)> {
    let (mut mnt_id, mut ino) = (None, None);
    for line in fdinfo.lines() {
        if let Some(v) = line.strip_prefix("mnt_id:") {
            mnt_id = v.trim().parse::<u64>().ok();
        } else if let Some(v) = line.strip_prefix("ino:") {
            ino = v.trim().parse::<u64>().ok();
        }
    }
    Some((mnt_id?, ino?))
}

fn parse_mountinfo_dev(mountinfo: &str, mnt_id: u64) -> Option<(u64, u64)> {
    for line in mountinfo.lines() {
        let mut toks = line.split_ascii_whitespace();
        let Some(id) = toks.next().and_then(|s| s.parse::<u64>().ok()) else { continue };
        if id != mnt_id {
            continue;
        }
        let Some(_parent) = toks.next() else { continue };
        let Some((maj, min)) = toks.next().and_then(|s| s.split_once(':')) else { continue };
        if let (Ok(maj), Ok(min)) = (maj.parse::<u64>(), min.parse::<u64>()) {
            return Some((maj, min));
        }
    }
    None
}

/// Number of `/proc/locks` reads before concluding a lock is absent. Linux's `seq_file` iterator emits
/// `/proc/locks` one page at a time; concurrent lock releases between pages shift later entries up and
/// can skip a continuously held lock in a single read, so a match is definitive while a miss is retried.
const PROC_LOCKS_ATTEMPTS: usize = 8;
const PROC_LOCKS_RETRY_PAUSE: std::time::Duration = std::time::Duration::from_millis(2);

/// Kernel-verify via `/proc/locks` (no ptrace access to `holder_pid`, so this works inside a Landlock domain)
/// that `holder_pid` holds an exclusive `flock` on `lock`. Resolves the mount's superblock `major:minor` and
/// `ino` from `/proc/self/fdinfo/<fd>` + `/proc/self/mountinfo` (matching `locks_inode(f)->i_sb->s_dev` and
/// `i_ino` on btrfs subvolumes and overlayfs, where `fstat` `st_dev` can differ from the superblock device),
/// falling back to `fstat` `(dev, ino)`.
fn pid_holds_flock_via_proc_locks(holder_pid: u32, lock: &std::fs::File) -> bool {
    use std::os::fd::AsRawFd;
    use std::os::unix::fs::MetadataExt;
    let fdinfo_target = std::fs::read_to_string(format!("/proc/self/fdinfo/{}", lock.as_raw_fd()))
        .ok()
        .and_then(|info| parse_fdinfo_mnt_and_ino(&info))
        .and_then(|(mnt_id, ino)| {
            let mi = std::fs::read_to_string("/proc/self/mountinfo").ok()?;
            let (major, minor) = parse_mountinfo_dev(&mi, mnt_id)?;
            Some(format!("{major:02x}:{minor:02x}:{ino}"))
        });
    let fstat_target = lock.metadata().ok().map(|meta| {
        let (dev, ino) = (meta.dev(), meta.ino());
        // Linux gnu_dev_major / gnu_dev_minor encoding matching `/proc/locks` `%02x:%02x:%lu`.
        let major = ((dev & 0x0000_0000_000f_ff00) >> 8) | ((dev & 0xffff_f000_0000_0000) >> 32);
        let minor = (dev & 0x0000_0000_0000_00ff) | ((dev & 0x0000_0fff_fff0_0000) >> 12);
        format!("{major:02x}:{minor:02x}:{ino}")
    });
    let fstat_extra = fstat_target
        .as_deref()
        .filter(|target| fdinfo_target.as_deref() != Some(*target));
    if fdinfo_target.is_none() && fstat_extra.is_none() {
        return false;
    }
    for attempt in 0..PROC_LOCKS_ATTEMPTS {
        if attempt > 0 {
            std::thread::sleep(PROC_LOCKS_RETRY_PAUSE);
        }
        let Ok(locks) = std::fs::read_to_string("/proc/locks") else { return false };
        if let Some(ref target) = fdinfo_target
            && proc_locks_has_flock_write(&locks, holder_pid, target)
        {
            return true;
        }
        if let Some(target) = fstat_extra
            && proc_locks_has_flock_write(&locks, holder_pid, target)
        {
            return true;
        }
    }
    false
}

/// Secondary verification via `/proc/<holder_pid>/fd` + `fdinfo` when `/proc/locks` did not match and ptrace-read
/// access to `holder_pid` is permitted.
fn pid_holds_flock_via_proc_fdinfo(holder_pid: u32, lock: &std::fs::File) -> bool {
    use std::os::unix::fs::MetadataExt;
    let Ok(meta) = lock.metadata() else { return false };
    let (dev, ino) = (meta.dev(), meta.ino());
    let Ok(entries) = std::fs::read_dir(format!("/proc/{holder_pid}/fd")) else { return false };
    for entry in entries.flatten() {
        let Ok(fd_meta) = std::fs::metadata(entry.path()) else { continue };
        if fd_meta.dev() != dev || fd_meta.ino() != ino {
            continue;
        }
        let fd_name = entry.file_name();
        let Ok(info) = std::fs::read_to_string(format!("/proc/{holder_pid}/fdinfo/{}", fd_name.to_string_lossy())) else {
            continue;
        };
        if info.lines().any(|line| {
            line.strip_prefix("lock:")
                .is_some_and(|rest| {
                    let mut toks = rest.split_ascii_whitespace();
                    let _num = toks.next();
                    toks.next() == Some("FLOCK") && toks.next().is_some() && toks.next() == Some("WRITE")
                })
        }) {
            return true;
        }
    }
    false
}

/// Kernel-verify that `holder_pid` holds an exclusive `flock` on the exact file opened as `lock`.
fn pid_holds_flock_on(holder_pid: u32, lock: &std::fs::File) -> bool {
    pid_holds_flock_via_proc_locks(holder_pid, lock) || pid_holds_flock_via_proc_fdinfo(holder_pid, lock)
}

/// Whether `.lake/leap/run.lock` is held by a strict ancestor of this process (e.g. an enclosing `lake env`
/// whose `LEAP_RUN_CACHE_DIR` was stripped by a sandbox), with an initialized non-symlink `run-cache` directory.
/// Requires the ancestor to be visible in `/proc`; inside a PID namespace with a `/proc` of its own, after a
/// double-forking wrapper, or on macOS, this returns `false` and the caller waits on `run.lock`.
fn run_lock_held_by_ancestor(lock: &mut std::fs::File, run_cache_dir: &std::path::Path) -> bool {
    if !std::fs::symlink_metadata(run_cache_dir).is_ok_and(|m| m.is_dir()) {
        return false;
    }
    let Some((holder_pid, holder_start)) = read_run_lock_holder(lock) else { return false };
    is_strict_ancestor(holder_pid, holder_start) && pid_holds_flock_on(holder_pid, lock)
}

/// The cache of a run in `workspace` (canonical): `.lake/leap/run-cache`, with [`RUN_CACHE_LINKED`] linked from
/// `base` ([`link_tree`]). The run holds `.lake/leap/run.lock` until it exits, waiting for another run in the workspace
/// to end, and first removes everything else in `.lake/leap`. If the lock is already held by a strict ancestor of this
/// process visible in `/proc` (such as an enclosing `lake env` whose `LEAP_RUN_CACHE_DIR` did not pass through an
/// env-stripping or Landlock sandbox; does not apply across a PID namespace with a `/proc` of its own, a double-forking wrapper, or on
/// macOS), this process joins that ancestor's existing `.lake/leap/run-cache` rather than deadlocking on it. The project
/// can write `.lake`, so nothing found there before a new run is read: not a cache, a dependency set or its memo, a
/// plan, or a module's checkpoint from an earlier build. A `.lake` that is a link is refused, so the removal stays in
/// the workspace.
fn make_run_cache(base: &std::path::Path, workspace: &std::path::Path) -> std::io::Result<std::path::PathBuf> {
    use std::os::unix::fs::OpenOptionsExt;
    let lake = workspace.join(".lake");
    match std::fs::create_dir(&lake) {
        Ok(()) => {}
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
        Err(e) => return Err(e),
    }
    if !std::fs::symlink_metadata(&lake)?.is_dir() {
        return Err(std::io::Error::other(format!("{} is not a directory", lake.display())));
    }
    // A link in place of `leap` or the lock is replaced, and what it points to is left alone.
    let replace_unless = |path: &std::path::Path, keep: fn(&std::fs::FileType) -> bool| -> std::io::Result<()> {
        match std::fs::symlink_metadata(path) {
            Ok(meta) if keep(&meta.file_type()) => Ok(()),
            Ok(meta) if meta.is_dir() => std::fs::remove_dir_all(path),
            Ok(_) => std::fs::remove_file(path),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
            Err(e) => Err(e),
        }
    };
    let state = lake.join("leap");
    replace_unless(&state, std::fs::FileType::is_dir)?;
    std::fs::create_dir_all(&state)?;
    let lock_path = state.join("run.lock");
    replace_unless(&lock_path, std::fs::FileType::is_file)?;
    let mut lock = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .custom_flags(libc::O_NOFOLLOW)
        .open(&lock_path)?;
    match lock.try_lock() {
        Ok(()) => {}
        Err(std::fs::TryLockError::Error(e)) => return Err(e),
        Err(std::fs::TryLockError::WouldBlock) => {
            let dir = state.join("run-cache");
            if run_lock_held_by_ancestor(&mut lock, &dir) {
                return Ok(dir);
            }
            let mut told = false;
            loop {
                std::thread::sleep(std::time::Duration::from_millis(50));
                match lock.try_lock() {
                    Ok(()) => break,
                    Err(std::fs::TryLockError::WouldBlock) => {
                        if run_lock_held_by_ancestor(&mut lock, &dir) {
                            return Ok(dir);
                        }
                        if !told {
                            eprintln!("waiting for another leap run in {} to end", workspace.display());
                            told = true;
                        }
                    }
                    Err(std::fs::TryLockError::Error(e)) => return Err(e),
                }
            }
        }
    }
    // Clear any prior holder record while preparing the fresh run-cache so no concurrent reader observes stale identity.
    lock.set_len(0)?;
    for entry in std::fs::read_dir(&state)? {
        let entry = entry?;
        if entry.file_name() == "run.lock" {
            continue;
        }
        if entry.file_type()?.is_dir() { std::fs::remove_dir_all(entry.path())? } else { std::fs::remove_file(entry.path())? }
    }
    let dir = state.join("run-cache");
    std::fs::create_dir(&dir)?;
    for sub in RUN_CACHE_LINKED {
        link_tree(&base.join(sub), &dir.join(sub))?;
    }
    write_run_lock_holder(&mut lock)?;
    // Held until the process exits.
    std::mem::forget(lock);
    Ok(dir)
}

/// Cache mirror directory for `snapshot` inside `<root>/snapshot-mirrors/`. Snapshot directories are
/// content-addressed by hash, so keying by canonical path preserves existing mirrors across permission changes.
fn snapshot_mirror_path_in(root: &std::path::Path, snapshot: &std::path::Path) -> std::path::PathBuf {
    let key = blake3::hash(snapshot.as_os_str().as_encoded_bytes()).to_hex();
    root.join("snapshot-mirrors").join(&key[..32])
}

/// The existing trusted mirror of `snapshot`, if one has already been created in the trusted `snapshot-mirrors/` root.
/// In isolated runs this checks only `$HOME/.cache/leap/snapshot-mirrors/`, never `LEAP_RUN_CACHE_DIR`.
pub(crate) fn existing_writable_snapshot(snapshot: &std::path::Path) -> Option<std::path::PathBuf> {
    let key = blake3::hash(snapshot.as_os_str().as_encoded_bytes()).to_hex();
    let mirrors = TrustedCacheDirs::for_subdir("snapshot-mirrors", Vec::new());
    mirrors
        .read_dirs
        .into_iter()
        .map(|root| root.join(&key[..32]))
        .find(|mirror| mirror.is_dir())
}

/// A writable view of `snapshot`: returned directly when `snapshot` is already in this process's own writable cache
/// and not an immutable bundled snapshot, or else mirrored via symlinks in `$HOME/.cache/leap/snapshot-mirrors/` so
/// sidecar files (`views/`, `parser-plan-*.bin`, `parsers-base-*.bin`, `module-visibility.bin`) never touch the
/// distribution. In isolated runs (`cache_base_dir().is_some()`), snapshots are never mirrored into the
/// project-writable run cache; `snapshot` is returned directly and sidecars are read-only via
/// [`TrustedCacheDirs::snapshot_sidecars`].
pub(crate) fn writable_snapshot(snapshot: &std::path::Path, always_mirror: bool) -> std::io::Result<std::path::PathBuf> {
    if cache_base_dir().is_some() {
        return Ok(snapshot.to_path_buf());
    }
    if !always_mirror {
        return Ok(snapshot.to_path_buf());
    }
    let mirror = snapshot_mirror_path_in(&cache_dir(), snapshot);
    if mirror.is_dir() {
        return Ok(mirror);
    }
    // Made beside its place and renamed into it; a concurrent process of the run may have made it first.
    let staging = mirror.with_extension(format!("tmp-{}", leap_sys::fs::unique_name()));
    let made = std::fs::create_dir_all(mirror.parent().expect("the mirrors' directory"))
        .and_then(|()| link_tree(snapshot, &staging))
        .and_then(|()| match std::fs::rename(&staging, &mirror) {
            Err(_) if mirror.is_dir() => std::fs::remove_dir_all(&staging),
            done => done,
        });
    made.map_err(|e| {
        let _ = std::fs::remove_dir_all(&staging);
        std::io::Error::new(e.kind(), format!("mirroring {} in {}: {e}", snapshot.display(), mirror.display()))
    })?;
    Ok(mirror)
}

/// `from` at `to`: a directory made with its entries linked in turn, a file linked, a link copied, and a lock, lease or
/// build marker copied, since a run opens those to write. Nothing when `from` is missing.
fn link_tree(from: &std::path::Path, to: &std::path::Path) -> std::io::Result<()> {
    let kind = match std::fs::symlink_metadata(from) {
        Ok(meta) => meta.file_type(),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e),
    };
    if kind.is_dir() {
        std::fs::create_dir_all(to)?;
        for entry in std::fs::read_dir(from)? {
            let entry = entry?;
            link_tree(&entry.path(), &to.join(entry.file_name()))?;
        }
    } else if kind.is_symlink() {
        std::os::unix::fs::symlink(std::fs::read_link(from)?, to)?;
    } else if from.extension().is_some_and(|x| x == "lock" || x == "lease" || x == "build") {
        // Written beside its place and renamed into it, so an interrupted copy is never taken for the file.
        let staging = to.with_extension(format!("tmp-{}", leap_sys::fs::unique_name()));
        std::fs::copy(from, &staging)?;
        let mut perms = std::fs::metadata(&staging)?.permissions();
        std::os::unix::fs::PermissionsExt::set_mode(&mut perms, 0o644);
        std::fs::set_permissions(&staging, perms)?;
        std::fs::rename(&staging, to)?;
    } else {
        std::os::unix::fs::symlink(from, to)?;
    }
    Ok(())
}

#[cfg(test)]
mod run_cache_tests {
    use super::{make_run_cache, writable};

    /// A run's cache is made new, and the workspace's leap state goes with it: a cache, a dependency set's memo or a
    /// checkpoint the project planted or an interrupted run left is removed rather than read, and the home cache's
    /// entries that could make a module skip its build or check are not linked in at all.
    #[test]
    fn a_run_starts_from_no_state_and_links_no_trusted_directory() {
        let root = std::env::temp_dir().join(format!("leap-run-cache-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (home, ws) = (root.join("home"), root.join("ws"));
        for dir in [
            "resolver/abc", "startup/k", "artifacts/00", "index", "snapshots/s",
            "native/precompiled", "native/toolchain", "native/libraries", "native-slots",
        ] {
            std::fs::create_dir_all(home.join(dir)).unwrap();
        }
        std::fs::write(home.join("resolver/abc/plan.json"), "{}").unwrap();
        std::fs::write(home.join("resolver/k.lease"), "").unwrap();
        std::fs::write(home.join("startup/k/image"), "image").unwrap();
        std::fs::write(home.join("image-hashes"), "").unwrap();
        std::fs::write(home.join("native/libraries/ab.so"), "").unwrap();
        std::fs::write(home.join("index/aa"), "{}").unwrap();
        let state = ws.join(".lake/leap");
        // What a checkout can bring along: a pre-filled cache (an interrupted run's, truncated), a dependency set's memo
        // naming a set of its own, a set and a published checkpoint.
        std::fs::create_dir_all(state.join("run-cache/index")).unwrap();
        std::fs::write(state.join("run-cache/index/aa"), "{\"artifact\": \"tru").unwrap();
        std::fs::create_dir_all(state.join("dep-memos")).unwrap();
        std::fs::write(state.join("dependency-set.json"), "{\"set\": \"/elsewhere\"}").unwrap();
        std::fs::create_dir_all(state.join("set/artifacts")).unwrap();
        std::fs::create_dir_all(state.join("build/checkpoints")).unwrap();
        let dir = make_run_cache(&home, &ws).unwrap();
        assert_eq!(dir, state.join("run-cache"));
        let mut left: Vec<_> = std::fs::read_dir(&state).unwrap().map(|e| e.unwrap().file_name()).collect();
        left.sort();
        assert_eq!(left, ["run-cache", "run.lock"], "the workspace's state before the run");
        assert!(!dir.join("index").exists(), "a planted cache");
        assert_eq!(std::fs::read_link(dir.join("resolver/abc/plan.json")).unwrap(), home.join("resolver/abc/plan.json"));
        assert_eq!(std::fs::read_link(dir.join("native/libraries/ab.so")).unwrap(), home.join("native/libraries/ab.so"));
        let lease = std::fs::symlink_metadata(dir.join("resolver/k.lease")).unwrap();
        assert!(lease.is_file() && !lease.permissions().readonly(), "a lease is the run's own file");
        for trusted in [
            "artifacts", "index", "snapshots", "startup", "image-hashes",
            "native/precompiled", "native/toolchain", "native-slots",
        ] {
            assert!(!dir.join(trusted).exists(), "{trusted} linked into a run's cache");
        }
        // TrustedCacheDirs never includes the run cache or returns a write dir in isolated runs.
        let bundled = vec![root.join("bundled/startup")];
        let isolated = super::TrustedCacheDirs::from_roots(Some(home.clone()), dir.clone(), "startup", bundled.clone());
        assert_eq!(isolated.read_dirs, vec![home.join("startup"), root.join("bundled/startup")]);
        assert!(isolated.write_dir.is_none());
        let normal = super::TrustedCacheDirs::from_roots(None, home.clone(), "startup", bundled);
        assert_eq!(normal.read_dirs, vec![home.join("startup"), root.join("bundled/startup")]);
        assert_eq!(normal.write_dir, Some(home.join("startup")));
        // The run holds the workspace until it ends.
        let lock = std::fs::File::open(state.join("run.lock")).unwrap();
        assert!(lock.try_lock().is_err(), "another run in the workspace");
        // A project that makes `.lake/leap` a link elsewhere: the link is replaced, its target untouched.
        let elsewhere = root.join("elsewhere");
        std::fs::create_dir_all(elsewhere.join("leap/planted")).unwrap();
        let ws2 = root.join("ws2");
        std::fs::create_dir_all(ws2.join(".lake")).unwrap();
        std::os::unix::fs::symlink(elsewhere.join("leap"), ws2.join(".lake/leap")).unwrap();
        make_run_cache(&home, &ws2).unwrap();
        assert!(!std::fs::symlink_metadata(ws2.join(".lake/leap")).unwrap().file_type().is_symlink());
        assert!(elsewhere.join("leap/planted").is_dir());
        // One that makes `.lake` a link: refused, its target untouched.
        let ws3 = root.join("ws3");
        std::fs::create_dir_all(&ws3).unwrap();
        std::os::unix::fs::symlink(&elsewhere, ws3.join(".lake")).unwrap();
        assert!(make_run_cache(&home, &ws3).is_err());
        assert!(elsewhere.join("leap/planted").is_dir());
        assert_eq!(writable(&root).ok(), Some(true));
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn trusted_dir_confines_isolated_reads_to_read_only_roots() {
        use std::os::unix::fs::PermissionsExt;
        let root = std::env::temp_dir().join(format!("leap-trusted-dir-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let home_cache = root.join("home/.cache/leap");
        let dist_root = root.join("dist");
        let tc_dir = root.join("tc");
        let writable_tc_dir = root.join("writable-tc");
        let ws = root.join("ws");
        let run_cache = ws.join(".lake/leap/run-cache");
        for d in [
            home_cache.join("sets/abc"),
            home_cache.join("toolchains/v4"),
            dist_root.join("toolchain"),
            tc_dir.join("artifacts"),
            writable_tc_dir.clone(),
            run_cache.join("sets/abc"),
            run_cache.join("ws-sets/def"),
            ws.join(".lake/leap/set"),
            ws.join("sub"),
            root.join("other"),
        ] {
            std::fs::create_dir_all(&d).unwrap();
        }
        std::fs::set_permissions(&tc_dir, std::fs::Permissions::from_mode(0o555)).unwrap();
        std::os::unix::fs::symlink(home_cache.join("toolchains/v4"), run_cache.join("tc-link")).unwrap();
        std::os::unix::fs::symlink(ws.join("sub"), run_cache.join("ws-link")).unwrap();

        let check = |p: &std::path::Path, tc: &std::path::Path| {
            super::trusted_dir_in(p, &home_cache, &run_cache, Some(&dist_root), Some(tc))
        };
        assert_eq!(check(&home_cache.join("sets/abc"), &tc_dir), Some(std::fs::canonicalize(home_cache.join("sets/abc")).unwrap()));
        assert_eq!(check(&home_cache.join("toolchains/v4"), &tc_dir), Some(std::fs::canonicalize(home_cache.join("toolchains/v4")).unwrap()));
        assert_eq!(check(&dist_root.join("toolchain"), &tc_dir), Some(std::fs::canonicalize(dist_root.join("toolchain")).unwrap()));
        assert_eq!(check(&tc_dir, &tc_dir), Some(std::fs::canonicalize(&tc_dir).unwrap()));
        // A symlink inside run-cache returns the canonical read-only target so callers never re-traverse run-cache.
        assert_eq!(check(&run_cache.join("tc-link"), &tc_dir), Some(std::fs::canonicalize(home_cache.join("toolchains/v4")).unwrap()));
        // A writable LEAP_TOOLCHAIN directory is never trusted.
        assert_eq!(check(&writable_tc_dir, &writable_tc_dir), None);

        assert_eq!(check(&run_cache, &tc_dir), None);
        assert_eq!(check(&run_cache.join("sets/abc"), &tc_dir), None);
        assert_eq!(check(&run_cache.join("ws-sets/def"), &tc_dir), None);
        assert_eq!(check(&ws.join(".lake/leap/set"), &tc_dir), None);
        assert_eq!(check(&ws.join("sub"), &tc_dir), None);
        assert_eq!(check(&run_cache.join("ws-link"), &tc_dir), None);
        assert_eq!(check(&root.join("other"), &tc_dir), None);
        assert_eq!(check(&root.join("nonexistent"), &tc_dir), None);

        std::fs::set_permissions(&tc_dir, std::fs::Permissions::from_mode(0o755)).unwrap();
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn proc_stat_and_locks_parsers_handle_edge_cases() {
        use super::{
            parse_fdinfo_mnt_and_ino, parse_mountinfo_dev, parse_proc_stat_parent_and_start,
            proc_locks_has_flock_write,
        };
        // Process name with spaces and nested parentheses.
        let stat = "123 (foo (bar) baz) S 42 42 42 0 -1 4194304 1 0 0 0 0 0 0 0 20 0 1 0 987654321 0 0";
        assert_eq!(parse_proc_stat_parent_and_start(stat), Some((42, 987654321)));
        let locks = "\
1: -> FLOCK  ADVISORY  WRITE 999 09:02:12345 0 EOF
2: POSIX  ADVISORY  WRITE 42 09:02:12345 0 EOF
3: FLOCK  ADVISORY  READ  42 09:02:12345 0 EOF
4: FLOCK  ADVISORY  WRITE 42 09:02:12345 0 EOF
5: FLOCK  ADVISORY  WRITE 42 00:25:777 0 EOF
";
        assert!(!proc_locks_has_flock_write(locks, 999, "09:02:12345"));
        assert!(proc_locks_has_flock_write(locks, 42, "09:02:12345"));
        assert!(!proc_locks_has_flock_write(locks, 42, "09:02:99999"));
        assert!(proc_locks_has_flock_write(locks, 42, "00:25:777"));

        let fdinfo = "pos:\t0\nflags:\t02100002\nmnt_id:\t47\nino:\t777\n";
        assert_eq!(parse_fdinfo_mnt_and_ino(fdinfo), Some((47, 777)));
        let mountinfo = "\
29 1 9:2 / / rw,relatime - ext4 /dev/md2 rw
47 29 0:37 /subvol /work rw,relatime - btrfs /dev/nvme0n1p1 rw
58 29 0:52 / /merged rw,relatime - overlay overlay rw
";
        assert_eq!(parse_mountinfo_dev(mountinfo, 29), Some((9, 2)));
        assert_eq!(parse_mountinfo_dev(mountinfo, 47), Some((0, 37)));
        assert_eq!(parse_mountinfo_dev(mountinfo, 58), Some((0, 52)));
        assert_eq!(parse_mountinfo_dev(mountinfo, 999), None);
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn flock_holder_checks_each_succeed_and_reject_spoofed_parent() {
        use super::{
            pid_holds_flock_via_proc_fdinfo, pid_holds_flock_via_proc_locks, proc_parent_and_start,
            run_lock_held_by_ancestor,
        };
        use std::io::Write;
        let root = std::env::temp_dir().join(format!("leap-spoof-lock-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let run_cache = root.join(".lake/leap/run-cache");
        std::fs::create_dir_all(&run_cache).unwrap();
        let lock_path = root.join(".lake/leap/run.lock");
        let (ppid, _) = proc_parent_and_start(leap_sys::procfs::own_number().unwrap()).expect("self stat");
        let (_, pstart) = proc_parent_and_start(ppid).expect("parent stat");
        {
            let mut f = std::fs::File::create(&lock_path).unwrap();
            writeln!(f, "pid={ppid}\nstart={pstart}").unwrap();
        }
        // Hold `flock` in a non-ancestor child using `flock(1)` while `run.lock` records our own parent's PID+start.
        let mut child = std::process::Command::new("flock")
            .args(["-x", lock_path.to_str().unwrap(), "sh", "-c", "echo locked; read _"])
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        let child_pid = leap_sys::procfs::number(child.id()).unwrap();
        let mut line = String::new();
        std::io::BufRead::read_line(&mut std::io::BufReader::new(child.stdout.take().unwrap()), &mut line).unwrap();
        assert_eq!(line.trim(), "locked");

        let mut lock = std::fs::OpenOptions::new().read(true).write(true).open(&lock_path).unwrap();
        assert!(lock.try_lock().is_err(), "child holds flock");
        // Verify both halves of `pid_holds_flock_on` independently against the real holder and against the spoofed parent.
        assert!(pid_holds_flock_via_proc_locks(child_pid, &lock), "/proc/locks check must find the real holder");
        assert!(pid_holds_flock_via_proc_fdinfo(child_pid, &lock), "/proc/<pid>/fdinfo check must find the real holder");
        assert!(!pid_holds_flock_via_proc_locks(ppid, &lock), "/proc/locks check must reject spoofed parent");
        assert!(!pid_holds_flock_via_proc_fdinfo(ppid, &lock), "/proc/<pid>/fdinfo check must reject spoofed parent");
        assert!(!run_lock_held_by_ancestor(&mut lock, &run_cache), "non-ancestor lock holder must not be mistaken for ancestor");

        drop(child.stdin.take());
        let _ = child.wait();
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn proc_locks_check_survives_concurrent_flock_churn() {
        use super::pid_holds_flock_via_proc_locks;
        use std::sync::Arc;
        use std::sync::atomic::{AtomicBool, Ordering};

        let root = std::env::temp_dir().join(format!("leap-proc-locks-churn-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();
        let held = std::fs::File::create(root.join("held")).unwrap();
        held.lock().unwrap();
        let pid = leap_sys::procfs::own_number().unwrap();

        let stop = Arc::new(AtomicBool::new(false));
        let mut workers = Vec::new();
        for t in 0..3 {
            let stop = Arc::clone(&stop);
            let dir = root.clone();
            workers.push(std::thread::spawn(move || {
                let files: Vec<_> = (0..60)
                    .map(|i| std::fs::File::create(dir.join(format!("{t}-{i}"))).unwrap())
                    .collect();
                while !stop.load(Ordering::Relaxed) {
                    for f in &files {
                        let _ = f.lock();
                    }
                    for f in &files {
                        let _ = f.unlock();
                    }
                }
            }));
        }

        for check in 0..500 {
            assert!(
                pid_holds_flock_via_proc_locks(pid, &held),
                "held lock missed in /proc/locks on check #{check}"
            );
        }

        stop.store(true, Ordering::Relaxed);
        for w in workers {
            w.join().unwrap();
        }
        drop(held);
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn bundled_readonly_snapshot_mirrors_into_writable_cache_without_touching_distribution() {
        use std::os::unix::fs::PermissionsExt;

        let root = std::env::temp_dir().join(format!("leap-bundled-mirror-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let dist_snap = root.join("dist/programs/snapshots/abc123");
        std::fs::create_dir_all(dist_snap.join("views")).unwrap();
        std::fs::write(dist_snap.join("env.bin"), b"env-v1").unwrap();
        std::fs::write(dist_snap.join("views/0000000000000001.bin"), b"prebaked").unwrap();

        // Lock down the bundled snapshot directory tree read-only.
        std::fs::set_permissions(dist_snap.join("env.bin"), std::fs::Permissions::from_mode(0o444)).unwrap();
        std::fs::set_permissions(dist_snap.join("views/0000000000000001.bin"), std::fs::Permissions::from_mode(0o444)).unwrap();
        std::fs::set_permissions(dist_snap.join("views"), std::fs::Permissions::from_mode(0o555)).unwrap();
        std::fs::set_permissions(&dist_snap, std::fs::Permissions::from_mode(0o555)).unwrap();

        let snap_canon = std::fs::canonicalize(&dist_snap).unwrap();
        let mirror = super::writable_snapshot(&snap_canon, true).unwrap();
        assert_ne!(mirror, snap_canon, "bundled snapshot must mirror into user cache");
        assert_eq!(super::existing_writable_snapshot(&snap_canon).as_deref(), Some(mirror.as_path()));
        // Pre-baked files are symlinked into the mirror and readable.
        assert_eq!(std::fs::read(mirror.join("env.bin")).unwrap(), b"env-v1");
        assert_eq!(std::fs::read(mirror.join("views/0000000000000001.bin")).unwrap(), b"prebaked");
        // New sidecars write into the mirror while the read-only distribution stays untouched.
        std::fs::write(mirror.join("views/0000000000000002.bin"), b"new-view").unwrap();
        std::fs::write(mirror.join("parser-plan-test.bin"), b"plan").unwrap();
        assert!(!dist_snap.join("views/0000000000000002.bin").exists());
        assert!(!dist_snap.join("parser-plan-test.bin").exists());

        // Changing permissions on the snapshot must not orphan the existing mirror.
        std::fs::set_permissions(&dist_snap, std::fs::Permissions::from_mode(0o755)).unwrap();
        std::fs::set_permissions(dist_snap.join("env.bin"), std::fs::Permissions::from_mode(0o644)).unwrap();
        assert_eq!(super::writable_snapshot(&snap_canon, true).unwrap(), mirror);

        let _ = std::fs::remove_dir_all(&mirror);
        std::fs::set_permissions(dist_snap.join("views"), std::fs::Permissions::from_mode(0o755)).unwrap();
        std::fs::set_permissions(dist_snap.join("views/0000000000000001.bin"), std::fs::Permissions::from_mode(0o644)).unwrap();
        std::fs::remove_dir_all(&root).unwrap();
    }
}

/// Whether region packs are off: by `LEAP_NO_REGION_PACK`, or in a run that caches in its workspace, whose packs the
/// project could have written ([`cache_base_dir`]).
pub(crate) fn region_packs_off() -> bool {
    std::env::var_os("LEAP_NO_REGION_PACK").is_some() || cache_base_dir().is_some()
}

/// Prepare and prune a writable startup-set directory `<root>/<hex(key)>` under a trusted writable `startup/` root
/// ([`TrustedCacheDirs::startup`]). Multiple processes share the cache concurrently: a directory or file another
/// process removes in between is gone, a cache miss for whoever reads it, and the cache files are each written beside
/// their place and renamed into it.
pub(crate) fn prepare_startup_cache_dir(root: &std::path::Path, key: &blake3::Hash) -> std::path::PathBuf {
    let dir = root.join(lean_rt::native::hex(&key.as_bytes()[..16]));
    let now = std::time::SystemTime::now();
    match take_startup_dir(&dir, now, writable) {
        // Its files are made again by the next process.
        Err(e) if crate::build::output::is_full(&e) => crate::build::output::cache_failure(&dir, e),
        Err(e) => crate::build::output::cache_folder_error(&dir, e),
        Ok(()) => prune_startup(root, now).unwrap_or_else(|e| crate::build::output::cache_folder_error(root, e)),
    }
    dir
}

/// Make the startup caches' directory `dir`, check with `writable` that files can be written in it, and mark it used
/// `now`. A pruning process may remove an idle directory at any point before its use mark: then it is made again.
fn take_startup_dir(
    dir: &std::path::Path, now: std::time::SystemTime, mut writable: impl FnMut(&std::path::Path) -> std::io::Result<bool>,
) -> std::io::Result<()> {
    loop {
        std::fs::create_dir_all(dir)?;
        let taken = writable(dir)
            .and_then(|yes| if yes { Ok(()) } else { Err(std::io::ErrorKind::PermissionDenied.into()) })
            .and_then(|()| std::fs::File::open(dir)?.set_modified(now));
        match taken {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            r => return r,
        }
    }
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

    #[test]
    fn a_directory_pruned_before_its_use_mark_is_made_again() {
        let dir = std::env::temp_dir().join(format!("leap-startup-taken-{}", std::process::id()));
        let now = SystemTime::now() - Duration::from_secs(7);
        let mut probes = 0;
        super::take_startup_dir(&dir, now, |dir| {
            probes += 1;
            if probes == 1 {
                std::fs::remove_dir(dir).unwrap();
                return Err(std::io::ErrorKind::NotFound.into());
            }
            super::writable(dir)
        }).unwrap();
        assert_eq!(probes, 2);
        assert_eq!(std::fs::metadata(&dir).unwrap().modified().unwrap(), now);
        std::fs::remove_dir(&dir).unwrap();
    }

    #[test]
    fn workspace_subpack_min_respects_threshold_ratio() {
        use super::{PackedSection, startup_pack_key, subpack_min_ratio, workspace_subpack, workspace_subpack_loaded, workspace_subpack_min};
        assert_eq!(subpack_min_ratio(true), (3, 4));
        assert_eq!(subpack_min_ratio(false), (1, 4));
        let dir = std::env::temp_dir().join(format!("leap-subpack-ratio-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let h1 = [1u8; 32];
        let h2 = [2u8; 32];
        let h3 = [3u8; 32];
        let h4 = [4u8; 32];
        // Pack covers 2 of 4 sections (50% count, 50% bytes): passes 1/4, fails 3/4.
        let entries = vec![
            (h1, PackedSection { offset: 0, size: 100, root_rel: 0, parts_rel: [0; 4] }),
            (h2, PackedSection { offset: 100, size: 100, root_rel: 0, parts_rel: [0; 4] }),
        ];
        let key = startup_pack_key(entries.iter().map(|(h, e)| (h, e.size)));
        let idx_path = dir.join("half.idx");
        let pack_path = dir.join("half.pack");
        std::fs::write(&pack_path, vec![0u8; 200]).unwrap();
        std::fs::write(&idx_path, bincode::serialize(&(key, 200usize, entries.clone())).unwrap()).unwrap();

        let wanted: rustc_hash::FxHashSet<[u8; 32]> = [h1, h2, h3, h4].into_iter().collect();
        let (c_num, c_den) = subpack_min_ratio(true);
        assert!(workspace_subpack(&dir, &wanted, 400).is_none());
        assert!(workspace_subpack_loaded(&dir, &wanted, 400, c_num, c_den).is_none());
        let (r_num, r_den) = subpack_min_ratio(false);
        let hit = workspace_subpack_min(&dir, &wanted, 400, r_num, r_den).expect("1/4 threshold should accept 50% subpack");
        assert_eq!(hit.0, key);
        assert_eq!(hit.1, pack_path);
        assert_eq!(hit.2, idx_path);
        let loaded = workspace_subpack_loaded(&dir, &wanted, 400, r_num, r_den).expect("loaded subpack");
        assert_eq!(loaded.key, key);
        assert_eq!(loaded.pack_len, 200);
        assert_eq!(loaded.entries, entries);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn workspace_subpack_requires_compatible_sections_and_version() {
        use super::{PackedSection, startup_pack_key, workspace_subpack};
        let root = std::env::temp_dir().join(format!("leap-subpack-{}", std::process::id()));
        std::fs::create_dir_all(&root).unwrap();
        let entries: Vec<_> = (0..3u8).map(|i| ([i; 32], PackedSection {
            offset: i as usize * 4096, size: 4096, root_rel: 0, parts_rel: [0; 4],
        })).collect();
        let key = startup_pack_key(entries.iter().map(|(h, e)| (h, e.size)));
        let requested = (0..4u8).map(|i| [i; 32]).collect();
        let write = |version: [u8; 32]| {
            std::fs::write(root.join("test.idx"), bincode::serialize(&(version, 12288usize, &entries)).unwrap()).unwrap();
        };
        write(key);
        assert!(workspace_subpack(&root, &requested, 16384).is_none());
        std::fs::File::create(root.join("test.pack")).unwrap().set_len(12288).unwrap();
        assert_eq!(workspace_subpack(&root, &requested, 16384).unwrap().0, key);
        let unrelated = (1..5u8).map(|i| [i; 32]).collect();
        assert!(workspace_subpack(&root, &unrelated, 16384).is_none());
        write([0; 32]);
        assert!(workspace_subpack(&root, &requested, 16384).is_none());
        std::fs::remove_dir_all(root).unwrap();
    }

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
/// (`leap/native.sh`); in a release distribution it is read without mutating mtimes, and any unbundled variant
/// (e.g. `LEAP_NATIVE=profile`) is built into the user's writable cache (`native/toolchain/`) instead of the
/// distribution. In an isolated run (`cache_base_dir().is_some()`), only the bundled library or the read-only home
/// cache's `native/toolchain/` is trusted: never the project-writable run cache.
fn toolchain_library(path: &str, hashes: &mut lean_rt::native::HashCache, profile: bool) -> std::path::PathBuf {
    let key = toolchain_library_key(path, hashes, profile);
    let bundled = bundled_toolchain_library_path(&key);
    if let Some(base) = cache_base_dir() {
        if bundled.is_file() {
            return bundled;
        }
        let cached = cached_toolchain_library_path(&base, &key);
        if cached.is_file() {
            return cached;
        }
        panic!(
            "no trusted toolchain native library for this variant ({}) in an isolated run; LEAP_NATIVE=off runs without native code",
            bundled.display()
        );
    }
    if crate::cli::distribution_root().is_some() {
        if bundled.is_file() {
            return bundled;
        }
        let cached = cached_toolchain_library_path(&cache_dir(), &key);
        if lean_native::used(&cached) {
            return cached;
        }
        build_toolchain_library(&cached, true, profile);
        return cached;
    }
    if lean_native::used(&bundled) {
        return bundled;
    }
    build_toolchain_library(&bundled, false, profile);
    bundled
}

fn build_toolchain_library(lib: &std::path::Path, in_cache: bool, profile: bool) {
    // Unit tests run in the test harness's executable, which has no leap-elab commands: they build in process.
    #[cfg(test)]
    {
        let mut args = Vec::new();
        if in_cache { args.push("--cache".to_string()); }
        if profile { args.push("profile".to_string()); }
        native_env(&args);
    }
    #[cfg(not(test))]
    {
        let exe = leap_sys::process::current_exe().expect("this executable");
        let mut cmd = std::process::Command::new(exe);
        cmd.arg("native-env")
            .args(in_cache.then_some("--cache"))
            .args(profile.then_some("profile"));
        let status = crate::build::output::spawn_inheriting_error_fd(&mut cmd)
            .and_then(|mut child| child.wait())
            .expect("running leap-elab native-env");
        crate::build::output::end_with_reported(status);
        assert!(status.success(), "building the toolchain's native library failed ({status}); LEAP_NATIVE=off runs without native code");
    }
    assert!(lib.exists(), "building the toolchain's native library made no {}", lib.display());
}

fn toolchain_library_key(path: &str, hashes: &mut lean_rt::native::HashCache, profile: bool) -> String {
    let exe = leap_sys::process::current_exe().expect("this executable");
    let binary = hashes.file(&exe).unwrap_or_else(|e| panic!("{}: {e}", exe.display()));
    let images = toolchain_images(path).into_iter().map(|(name, p)| {
        let hash = artifact_ir_hash(&name).unwrap_or_else(|| hashes.hash(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display())));
        (name, hash)
    });
    lean_native::toolchain_key(&binary, images, profile)
}

fn bundled_toolchain_library_path(key: &str) -> std::path::PathBuf {
    let exe = leap_sys::process::current_exe().expect("this executable");
    exe.parent().expect("the binary's directory").join("native").join(format!("{key}.so"))
}

fn cached_toolchain_library_path(cache_root: &std::path::Path, key: &str) -> std::path::PathBuf {
    cache_root.join("native/toolchain").join(format!("{key}.so"))
}

/// `leap-elab native-env [--cache] [profile]`: build the native library of the toolchain on `LEAP_LEAN_PATH` for this
/// binary (`toolchain_library`), each function marking that it ran with `profile` (`LEAP_NATIVE=profile`), unless it
/// exists; one process at a time. With `--cache`, writes into the user's cache (`native/toolchain/`) rather than
/// beside the executable (disallowed in an isolated run whose cache is project-writable). Then removes the other
/// libraries next to it unused for an hour.
pub fn native_env(args: &[String]) {
    let (in_cache, profile) = match args {
        [] => (false, false),
        [p] if p == "profile" => (false, true),
        [c] if c == "--cache" => (true, false),
        [c, p] if c == "--cache" && p == "profile" => (true, true),
        _ => panic!("leap-elab native-env [--cache] [profile]"),
    };
    assert!(!in_cache || cache_base_dir().is_none(), "cannot build a cached toolchain native library into an isolated run cache");
    let path = runtime_search_path().expect("LEAP_TOOLCHAIN or LEAP_LEAN_PATH");
    let cache = cache_dir();
    crate::build::output::create_cache_dir(&cache);
    let (hashes_read, hashes_write) = trusted_cache_file("image-hashes");
    let mut hashes = lean_rt::native::HashCache::open(&hashes_read, hashes_write);
    let key = toolchain_library_key(&path, &mut hashes, profile);
    let lib = if in_cache { cached_toolchain_library_path(&cache, &key) } else { bundled_toolchain_library_path(&key) };
    hashes.save();
    let dir = lib.parent().unwrap();
    crate::build::output::prepare_native_folders(&cache.join("native"), &lib);
    let lock = std::fs::File::create(lib.with_extension("lock")).unwrap_or_else(|e| crate::build::output::cache_folder_error(dir, e));
    lock.lock().unwrap_or_else(|e| panic!("locking {}: {e}", dir.display()));
    if !lean_native::used(&lib) {
        let names: Vec<String> = toolchain_images(&path).into_iter().map(|(name, _)| name).collect();
        // The functions the runtime does not run from their IR: those the meta layer registers, over every toolchain module.
        let (rt, _) = load_rt::<crate::meta::Meta>(load_images(&path, names.clone()), None);
        let indirect = rt.not_from_ir().into_iter().collect();
        drop(rt);
        let mut img_cache = ArtifactImageCache::new();
        let roots: Vec<_> = names
            .iter()
            .map(|n| intern_name(&mut img_cache.names, &mut img_cache.by_addr, n))
            .collect();
        let images = Images::imported_by_name(
            path.split(':').map(Into::into).collect(),
            &roots,
            &mut |n| {
                if let Some(name) = img_cache.by_addr.get(&n.addr()).cloned() {
                    artifact_image_with(&name, &mut img_cache)
                } else {
                    artifact_image_with(&crate::name::lean_module_text(n), &mut img_cache)
                }
            },
        ).unwrap_or_else(|e| panic!("loading the toolchain's images: {e}"));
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
    let redirect = match (std::env::var_os("LEAP_LAKE_CONFIG_FROM"), std::env::var_os("LEAP_LAKE_CONFIG_TO")) {
        (Some(from), Some(to)) if !from.is_empty() && !to.is_empty() => {
            let from = std::path::PathBuf::from(from);
            let to = std::path::PathBuf::from(to);
            let mut froms = vec![from.clone()];
            if let Some(ws) = from.parent().and_then(|p| p.parent()) {
                if let Ok(canon) = std::fs::canonicalize(ws) {
                    froms.push(canon.join(".lake/config"));
                }
            }
            if let Ok(cwd) = std::env::current_dir() {
                froms.push(cwd.join(".lake/config"));
            }
            Some((froms, to))
        }
        _ => None,
    };
    if let Some((froms, to)) = redirect {
        meta.rt.io.set_path_redirect(froms, to);
    }
    let mut post_freeze_env: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
    for (src, dst) in [
        ("LEAP_NATIVES_CHILD_PATH", b"PATH".as_slice()),
        ("LEAP_NATIVES_CHILD_NO_CACHE", b"LAKE_NO_CACHE".as_slice()),
        ("LEAP_NATIVES_CHILD_TOOLCHAIN", b"LEAP_TOOLCHAIN".as_slice()),
    ] {
        if let Some(val) = std::env::var_os(src)
            && !val.is_empty()
        {
            use std::os::unix::ffi::OsStrExt;
            post_freeze_env.push((dst.to_vec(), val.as_bytes().to_vec()));
        }
    }
    if let Some(start) = std::env::var_os("LEAP_NATIVES_CHILD_ENV_START")
        && !start.is_empty()
        && !post_freeze_env.is_empty()
    {
        meta.rt.io.set_post_freeze_child_env(std::path::PathBuf::from(start), post_freeze_env);
    }
    let until = std::env::var_os("LEAP_OBSERVED_UNTIL").map(std::path::PathBuf::from);
    let after_rename = std::env::var_os("LEAP_OBSERVED_AFTER_RENAME").map(std::path::PathBuf::from);
    let after_sep = std::env::var_os("LEAP_OBSERVED_AFTER_SEP").map(std::path::PathBuf::from);
    let after_out = std::env::var_os("LEAP_OBSERVED_AFTER_OUT").map(std::path::PathBuf::from);
    meta.rt.io.start_observing_with_values(until, after_rename, after_sep);
    let result = env::run_module_main(&mut meta.rt, args, app_path).map_err(|lean_rt::interp::Trap(msg)| msg);
    meta.rt.io.clear_post_freeze_child_env();
    let record = meta.rt.io.take_observed().expect("the program's observations");
    let after_segments = meta.rt.io.take_observed_after_segments();
    meta.rt.io.clear_path_redirect();
    let code = result?;
    crate::build::output::write(observed, serde_json::to_vec(&record).expect("observations as JSON"));
    if let Some(path) = after_out
        && !after_segments.is_empty()
    {
        let _ = std::fs::write(&path, serde_json::to_vec(&after_segments).expect("post-build observation segments as JSON"));
    }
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
    let (region, entries_hash) = map_region(module, &artifact.hash, crate::artifact::Section::Entries, &artifact.path, &artifact.file, artifact.directory());
    let has_cold_split = cold_entries_exts.is_some() || artifact.has_section(crate::artifact::Section::ColdEntries);
    let pending_cold = pending_cold_of(artifact, cold_entries_immutable, cold_entries_exts);
    let pending_ir = pending_ir_of(artifact, ir_immutable, ir_exts, ir_decls);
    let content = pending_ir.as_ref().map_or(entries_hash, |ir| ir.hash);
    env::add_stand_in_entries(&mut meta.rt, module, region.root(), content, pending_cold, has_cold_split, pending_ir);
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
    pub cold_exts: crate::build::deps::ColdExts,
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
/// Whether this process is running a multi-module build large enough to amortize packed read-only VMA arenas.
pub(crate) fn is_multi_module_build() -> bool {
    !running_program() && MULTI_MODULE_BUILD.load(std::sync::atomic::Ordering::Relaxed)
}

pub(super) fn running_program() -> bool {
    RUNNING_PROGRAM.get()
}

/// Whether each image's initializers run at start: those of `roots`' import closure, `LeapMeta`'s among them, or every
/// image's without roots ([`STARTUP_ROOTS`]).
fn initialized_at_start(im: &lean_rt::images::Images, roots: Option<&[String]>) -> Vec<bool> {
    initialized_at_start_with_names(im, None, roots)
}

fn initialized_at_start_with_names(
    im: &lean_rt::images::Images,
    mod_names: Option<&[String]>,
    roots: Option<&[String]>,
) -> Vec<bool> {
    let modules = im.modules();
    let Some(roots) = roots else { return vec![true; modules.len()] };
    let root_set: rustc_hash::FxHashSet<&str> = roots.iter().map(String::as_str).chain(["LeapMeta"]).collect();
    let mut index: FxHashMap<lean_rt::name::AnyNameRef<'_>, usize> =
        FxHashMap::with_capacity_and_hasher(modules.len(), Default::default());
    let mut todo = Vec::with_capacity(root_set.len());
    for (i, m) in modules.iter().enumerate() {
        index.insert(lean_rt::name::AnyNameRef(m.name.erase()), i);
        let name = match mod_names {
            Some(names) => std::borrow::Cow::Borrowed(names[i].as_str()),
            None => crate::name::lean_module_text(m.name).into(),
        };
        if root_set.contains(name.as_ref()) {
            todo.push(i);
        }
    }
    let mut seen = vec![false; modules.len()];
    while let Some(i) = todo.pop() {
        if std::mem::replace(&mut seen[i], true) { continue; }
        let imports = modules[i].imports_array();
        for k in 0..imports.array_size() {
            let m = imports.array_get(k).field(0);
            if let Some(&j) = index.get(&lean_rt::name::AnyNameRef(m)) { todo.push(j); }
        }
    }
    seen
}

pub(super) const META_EXT: &str = "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ProgramInitPhase {
    /// `EmitC.emitInitFn (phases := .runtime)`: non-`meta` initializers of a `module` file.
    Runtime,
    /// `EmitC.emitInitFn (phases := .comptime)`: `meta` initializers of a `module` file (`isBuiltin := false`).
    Comptime,
    /// `EmitC.emitInitFn (phases := .all)`: all initializers of a non-`module` file.
    All,
}

impl ProgramInitPhase {
    fn bit(self) -> u8 {
        match self {
            Self::Runtime => 1,
            Self::Comptime => 2,
            Self::All => 4,
        }
    }

    /// Matches `EmitC.emitInitFn` and `EmitC.emitDeclInit` (`Lean/Compiler/LCNF/EmitC.lean:987-1056`).
    fn runs(self, regular: bool, is_meta: bool) -> bool {
        match self {
            Self::All => true,
            Self::Runtime => !is_meta,
            Self::Comptime => is_meta && regular,
        }
    }
}

/// Declarations tagged in `metaExt` (`Lean.isMarkedMeta`) for image `image`, mapped to runtime function IDs.
fn image_meta_inits<C: Core>(rt: &Rt<MetaHost<C>>, image: usize) -> rustc_hash::FxHashSet<u32> {
    let mut out = rustc_hash::FxHashSet::default();
    let parts = rt.host.im.olean(image).unwrap_or_else(|e| panic!("loading olean for image {image}: {e}"));
    if let Some(entries) = Images::entries(parts[2].root(), META_EXT) {
        for k in 0..entries.array_size() {
            let name = entries.array_get(k).downcast::<lean_rt::views::Name>()
                .expect("metaExt entry is a Lean.Name");
            if let Some(f) = rt.find_name(name) {
                out.insert(f);
            }
        }
    }
    out
}

/// Depth-first post-order of `(image, phase)` entries for `roots`' import closure outside `startup_runs`,
/// matching stock's `EmitC.emitMainFnIfNeeded` (`EmitC.lean:1132`), `EmitC.emitInitFn` (`EmitC.lean:1016-1056`),
/// and `EmitC.emitLegacyInitFn` (`EmitC.lean:1060-1088`).
fn program_init_order(
    im: &lean_rt::images::Images,
    mod_names: &[String],
    roots: &[String],
    startup_runs: &[bool],
) -> Vec<(usize, ProgramInitPhase)> {
    let modules = im.modules();
    let mut index: FxHashMap<lean_rt::name::AnyNameRef<'_>, usize> =
        FxHashMap::with_capacity_and_hasher(modules.len(), Default::default());
    let mut by_name: FxHashMap<&str, usize> =
        FxHashMap::with_capacity_and_hasher(modules.len(), Default::default());
    for (i, m) in modules.iter().enumerate() {
        index.insert(lean_rt::name::AnyNameRef(m.name.erase()), i);
        by_name.insert(mod_names[i].as_str(), i);
    }
    struct Walk<'a> {
        modules: &'a [lean_rt::images::Module],
        index: &'a FxHashMap<lean_rt::name::AnyNameRef<'a>, usize>,
        startup_runs: &'a [bool],
        seen_runtime: Vec<bool>,
        seen_comptime: Vec<bool>,
        seen_all: Vec<bool>,
        out: Vec<(usize, ProgramInitPhase)>,
    }
    impl<'a> Walk<'a> {
        fn is_module(&self, i: usize) -> bool {
            self.modules[i].is_module_flag()
        }
        fn visit_runtime(&mut self, i: usize) {
            if !self.is_module(i) {
                self.visit_all(i);
                return;
            }
            if std::mem::replace(&mut self.seen_runtime[i], true) || self.startup_runs[i] {
                return;
            }
            let imports = self.modules[i].imports_array();
            for k in 0..imports.array_size() {
                let imp = imports.array_get(k).downcast::<lean_rt::views::Import>().expect("ModuleData import");
                if imp.is_meta() {
                    continue;
                }
                if let Some(&j) = self.index.get(&lean_rt::name::AnyNameRef(imp.module().erase())) {
                    self.visit_runtime(j);
                }
            }
            self.out.push((i, ProgramInitPhase::Runtime));
        }
        fn visit_comptime(&mut self, i: usize) {
            if std::mem::replace(&mut self.seen_comptime[i], true) || self.startup_runs[i] {
                return;
            }
            let imports = self.modules[i].imports_array();
            for k in 0..imports.array_size() {
                let imp = imports.array_get(k).downcast::<lean_rt::views::Import>().expect("ModuleData import");
                if !imp.is_meta() {
                    continue;
                }
                if let Some(&j) = self.index.get(&lean_rt::name::AnyNameRef(imp.module().erase())) {
                    self.visit_runtime(j);
                }
            }
            self.out.push((i, ProgramInitPhase::Comptime));
        }
        fn visit_all(&mut self, i: usize) {
            if std::mem::replace(&mut self.seen_all[i], true) || self.startup_runs[i] {
                return;
            }
            let imports = self.modules[i].imports_array();
            for k in 0..imports.array_size() {
                let imp = imports.array_get(k).downcast::<lean_rt::views::Import>().expect("ModuleData import");
                if let Some(&j) = self.index.get(&lean_rt::name::AnyNameRef(imp.module().erase())) {
                    self.visit_all(j);
                }
            }
            if self.is_module(i) {
                self.visit_runtime(i);
                self.visit_comptime(i);
            } else {
                self.out.push((i, ProgramInitPhase::All));
            }
        }
    }
    let mut walk = Walk {
        modules,
        index: &index,
        startup_runs,
        seen_runtime: vec![false; modules.len()],
        seen_comptime: vec![false; modules.len()],
        seen_all: vec![false; modules.len()],
        out: Vec::new(),
    };
    for root in roots {
        if let Some(&i) = by_name.get(root.as_str()) {
            if walk.is_module(i) {
                walk.visit_runtime(i);
            } else {
                walk.visit_all(i);
            }
        }
    }
    walk.out
}

pub fn set_build_imports(names: &[String], startup: Vec<String>, build_modules: &[String], dependencies: Vec<(String, DependencyImage)>) {
    IMPORTS.with(|i| *i.borrow_mut() = Some(names.to_vec()));
    DIRECT_IMPORTS.with(|d| *d.borrow_mut() = None);
    STARTUP_ROOTS.with(|r| *r.borrow_mut() = Some(startup));
    PROGRAM_ROOTS.with(|r| *r.borrow_mut() = None);
    BUILD_MODULES.with(|b| *b.borrow_mut() = build_modules.iter().cloned().collect());
    DEPENDENCY_IMAGES.with(|d| *d.borrow_mut() = dependencies.into_iter().collect());
}

/// Record a `--run-main` program's static import roots so their closure gets IR symbol precedence at load time and
/// their initializers outside [`STARTUP_ROOTS`] and `LeapMeta` run inside the forked program process.
pub fn set_program_roots(roots: Option<Vec<String>>) {
    PROGRAM_ROOTS.with(|r| *r.borrow_mut() = roots);
}

/// Record the target's actual direct dependency roots and reachable module closure when `set_build_imports`
/// used a larger canonical root set, enabling collision fallback and out-of-scope IR/export masking.
pub fn set_direct_imports(scope: Option<(Vec<String>, rustc_hash::FxHashSet<String>)>) {
    DIRECT_IMPORTS.with(|d| *d.borrow_mut() = scope);
}

/// A `ModuleData` root over the entries `entries` of the region `reg`: the module's imports `imports`, no constants
/// (`empty`), and whether it is a module of the module system.
fn wrap_module_data(reg: lean_rt::region::Region, entries: Ref<'static>, imports: Persistent, empty: Persistent, is_module: bool) -> lean_rt::region::Region {
    // `ModuleData`: imports, constNames, constants, extraConstNames, entries, constTrie?, extraConstTrie?; isModule.
    let entries = Persistent::from_region(&reg, entries).expect("a mapped image's entries");
    let none = Persistent::scalar(0);
    let data = Persistent::ctor_with_scalars(0, [imports, empty, empty, empty, entries, none, none], &[is_module as u8]);
    reg.with_root(data.get())
}

/// Part `k` of the region `reg` of a module's entries, whose root holds a part per `.olean` level ([`wrap_module_data`]);
/// `rels` caches each part's place relative to the region.
fn module_data_part(reg: lean_rt::region::Region, rels: &mut [usize; 4], k: usize, imports: Persistent, empty: Persistent, is_module: bool) -> lean_rt::region::Region {
    let entries = if reg.begin == reg.base
        && let Some(ptr) = reg.decode_ref(rels[k])
    {
        ptr
    } else {
        let ptr = reg.root().field(k);
        if reg.begin == reg.base
            && let Some(rel) = reg.encode_ref(ptr)
        {
            rels[k] = rel;
        }
        ptr
    };
    wrap_module_data(reg, entries, imports, empty, is_module)
}

/// A module's cold `.olean` parts from its mapped `Section::ColdEntries` region `reg` (of hash `hash`), whose parts' places
/// `rels` caches.
fn cold_parts(reg: lean_rt::region::Region, mut rels: [usize; 4], hash: [u8; 32], imports: Persistent, empty: Persistent, is_module: bool) -> [lean_rt::region::Region; 3] {
    let out = [0, 1, 2].map(|k| module_data_part(reg, &mut rels, k, imports, empty, is_module));
    if reg.begin == reg.base
        && let Some(root_rel) = reg.encode_ref(reg.root())
    {
        record_region_header(hash, CachedSectionMeta { base: reg.base, root_rel, parts_rel: rels });
    }
    out
}

struct ArtifactImageCache {
    names: FxHashMap<std::rc::Rc<str>, Persistent>,
    by_addr: FxHashMap<usize, std::rc::Rc<str>>,
    imports: FxHashMap<(usize, u8), Persistent>,
    toolchain: Option<std::rc::Rc<FxHashMap<String, DependencyImage>>>,
    complete: bool,
}

impl ArtifactImageCache {
    fn new() -> Self {
        let toolchain = toolchain_set();
        let complete = toolchain.as_ref().is_some_and(|t| t.contains_key("LeapMeta"));
        Self {
            names: FxHashMap::default(),
            by_addr: FxHashMap::default(),
            imports: FxHashMap::default(),
            toolchain,
            complete,
        }
    }
}

fn import_obj_cached(
    names: &mut FxHashMap<std::rc::Rc<str>, Persistent>,
    by_addr: &mut FxHashMap<usize, std::rc::Rc<str>>,
    imports: &mut FxHashMap<(usize, u8), Persistent>,
    module: &str,
    all: bool,
    public: bool,
    meta: bool,
) -> Persistent {
    let name = intern_name_persistent(names, by_addr, module);
    let flags = u8::from(all) | (u8::from(public) << 1) | (u8::from(meta) << 2);
    let key = (name.get().addr(), flags);
    if let Some(&cached) = imports.get(&key) {
        return cached;
    }
    // `Lean.Import`: module (object 0); importAll, isExported, isMeta (3 scalar bytes).
    let persisted = Persistent::ctor_with_scalars(0, [name], &[all as u8, public as u8, meta as u8]);
    imports.insert(key, persisted);
    persisted
}

/// The image of `module`, a module the build's dependency set built, made from its artifact: each `.olean` part a
/// `ModuleData` of the module's imports and the entries its artifact holds for that part, its constants the native
/// environment's, which the `ModuleData` Lean code gets for it makes on first access (`env::artifact_module_data`). Its IR is the artifact's, but for the modules of stock's toolchain, whose IR is the runtime's own
/// program (stock's `.ir` on the search path), as Lean's executable links them. Our stack's toolchain ([`toolchain_set`])
/// is its artifacts' images, IR included.
fn artifact_image_with(
    module: &str,
    cache: &mut ArtifactImageCache,
) -> Option<lean_rt::images::Provided> {
    DEPENDENCY_IMAGES.with(|deps| {
        let deps = deps.borrow();
        artifact_image_in(module, &deps, cache)
    })
}

fn artifact_image_in(
    module: &str,
    deps: &FxHashMap<String, DependencyImage>,
    cache: &mut ArtifactImageCache,
) -> Option<lean_rt::images::Provided> {
    let ArtifactImageCache { toolchain, complete, names, by_addr, imports: import_cache } = cache;
    let built = toolchain.as_ref().and_then(|t| t.get(module));
    let complete = *complete;
    let is_leap_meta = module == "LeapMeta" || module.starts_with("LeapMeta.");
    let dep = deps.get(module);
    let d = match (dep, built) {
        (_, Some(t)) if is_leap_meta => t,
        (Some(d), Some(t)) if d.hash != t.hash => panic!("{module}: the dependency set's build ({}) is not the toolchain's ({})",
            crate::artifact::hex(&d.hash), crate::artifact::hex(&t.hash)),
        (Some(d), _) | (None, Some(d)) => d,
        (None, None) if complete => panic!("{module}: no artifact in the toolchain or the dependency set"),
        (None, None) => return None,
    };
    let has_artifact_ir = complete || built.is_some() || (!toolchain_module(module) && dep.is_some());
    let has_ir_section = d.directory.has_section(crate::artifact::Section::Ir);
    let mut file_slot: Option<std::fs::File> = None;
    fn open_artifact_file(module: &str, hash: &crate::artifact::Hash, path: &std::path::Path) -> std::fs::File {
        std::fs::File::open(path).unwrap_or_else(|e| {
            if e.kind() == std::io::ErrorKind::NotFound
                && let Some(root) = std::env::var_os("LEAP_TOOLCHAIN")
                && path.starts_with(&root)
            {
                eprintln!("error: {module}: {}: {e}\nthe active toolchain is incomplete or was removed during the build; retry with an installed toolchain", path.display());
                std::process::exit(1);
            }
            let e = leap_sys::mmap::unless_limit(e);
            crate::build::partial::refused(hash, Some(module), &format!("{}: {e}", path.display()))
        })
    }
    let imports = Persistent::array(d.header.direct.iter().map(|i| {
        import_obj_cached(names, by_addr, import_cache, &i.module, i.all, i.public, i.meta)
    }));
    let empty = Persistent::empty_array();
    let wrap_entries = |reg: lean_rt::region::Region, entries: Ref<'static>| wrap_module_data(reg, entries, imports, empty, d.is_module);
    let part = |reg: lean_rt::region::Region, rels: &mut [usize; 4], k: usize| module_data_part(reg, rels, k, imports, empty, d.is_module);
    let (_, _, entries_hash) = d.directory.place(crate::artifact::Section::Entries).unwrap_or_else(|e| panic!("{module}: {e}"));
    struct DeferredArtifact {
        name: String,
        path: std::path::PathBuf,
        hash: crate::artifact::Hash,
        directory: crate::artifact::Directory,
        imports: Persistent,
        empty: Persistent,
        is_module: bool,
    }
    let mut shared_deferred: Option<std::sync::Arc<DeferredArtifact>> = None;
    let get_deferred = |slot: &mut Option<std::sync::Arc<DeferredArtifact>>| -> std::sync::Arc<DeferredArtifact> {
        std::sync::Arc::clone(slot.get_or_insert_with(|| {
            std::sync::Arc::new(DeferredArtifact {
                name: module.to_string(),
                path: d.path.clone(),
                hash: d.hash,
                directory: d.directory.clone(),
                imports,
                empty,
                is_module: d.is_module,
            })
        }))
    };
    let mut eager_entries: Option<(lean_rt::region::Region, [usize; 4], bool)> = None;
    let olean = if let Some((reg, mut prels)) = lookup_startup_pack(&entries_hash) {
        let parts = [part(reg, &mut prels, 0), part(reg, &mut prels, 1), part(reg, &mut prels, 2)];
        eager_entries = Some((reg, prels, true));
        lean_rt::images::ProvidedOlean::Mapped(parts)
    } else if has_artifact_ir && !has_ir_section {
        let file = file_slot.get_or_insert_with(|| open_artifact_file(module, &d.hash, &d.path));
        let (reg, _) = map_region(module, &d.hash, crate::artifact::Section::Entries, &d.path, file, &d.directory);
        let mut prels = cached_region_header(&entries_hash).map_or([0; 4], |c| c.parts_rel);
        let parts = [part(reg, &mut prels, 0), part(reg, &mut prels, 1), part(reg, &mut prels, 2)];
        eager_entries = Some((reg, prels, false));
        lean_rt::images::ProvidedOlean::Mapped(parts)
    } else {
        let info = get_deferred(&mut shared_deferred);
        let cached_meta = cached_region_header(&entries_hash);
        lean_rt::images::ProvidedOlean::Deferred(lean_rt::images::DeferredOlean {
            fingerprint: lean_rt::region::section_fingerprint(&entries_hash),
            map: Box::new(move || {
                let file = open_artifact_file(&info.name, &info.hash, &info.path);
                let (offset, len, _) = info.directory.place(crate::artifact::Section::Entries)
                    .unwrap_or_else(|e| crate::build::partial::refused(&info.hash, Some(&info.name), &e));
                let meta = cached_meta.or_else(|| cached_region_header(&entries_hash));
                let cached_hdr = meta.map(|c| lean_rt::region::CachedHeader { base: c.base, root_rel: c.root_rel });
                let reg = lean_rt::region::map_section_cached(&info.path, &file, offset, len, &entries_hash, cached_hdr)
                    .unwrap_or_else(|e| crate::build::partial::refused(&info.hash, Some(&info.name), &format!("mapping its Entries: {e}")));
                let mut rels = meta.map_or([0; 4], |c| c.parts_rel);
                let parts = [0, 1, 2].map(|k| module_data_part(reg, &mut rels, k, info.imports, info.empty, info.is_module));
                if reg.begin == reg.base
                    && let Some(root_rel) = reg.encode_ref(reg.root())
                    && meta.is_none_or(|m| m.parts_rel != rels || m.root_rel != root_rel || m.base != reg.base)
                {
                    record_region_header(entries_hash, CachedSectionMeta { base: reg.base, root_rel, parts_rel: rels });
                }
                parts
            }),
        })
    };
    let cold_olean = d.directory.has_section(crate::artifact::Section::ColdEntries).then(|| {
        let (_, _, cold_hash) = d.directory.place(crate::artifact::Section::ColdEntries).unwrap_or_else(|e| panic!("{module}: {e}"));
        let info = get_deferred(&mut shared_deferred);
        let exts = d.cold_exts.clone();
        // They are mapped on first use, a partial artifact, which lacks them, completed first (`build::partial`).
        static COLD_FP_HASHER: std::sync::LazyLock<blake3::Hasher> =
            std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap deferred cold entries"));
        lean_rt::images::DeferredCold {
            fingerprint: *COLD_FP_HASHER.clone().update(&cold_hash).finalize().as_bytes(),
            holds: env::is_cold_entry_ext,
            exts,
            map: Box::new(move || {
                let file = crate::build::partial::open_with(&info.path, &info.hash, &info.directory, crate::artifact::Section::ColdEntries)
                    .unwrap_or_else(|e| crate::build::partial::fatal(&crate::build::partial::CacheError { module: Some(info.name.clone()), ..e }));
                let (reg, _) = map_region(&info.name, &info.hash, crate::artifact::Section::ColdEntries, &info.path, &file, &info.directory);
                let rels = cached_region_header(&cold_hash).map_or([0; 4], |c| c.parts_rel);
                cold_parts(reg, rels, cold_hash, info.imports, info.empty, info.is_module)
            }),
        }
    });
    let ir = has_artifact_ir.then(|| {
        if has_ir_section {
            let (_, _, ir_hash) = d.directory.place(crate::artifact::Section::Ir).unwrap_or_else(|e| panic!("{module}: {e}"));
            if let Some((reg, _)) = lookup_startup_pack(&ir_hash) {
                lean_rt::images::ProvidedIr::Mapped(wrap_entries(reg, reg.root()))
            } else {
                let info = get_deferred(&mut shared_deferred);
                let cached_meta = cached_region_header(&ir_hash);
                lean_rt::images::ProvidedIr::Deferred(lean_rt::images::DeferredIr {
                    fingerprint: lean_rt::region::section_fingerprint(&ir_hash),
                    imports,
                    map: Box::new(move || {
                        let file = open_artifact_file(&info.name, &info.hash, &info.path);
                        let (offset, len, _) = info.directory.place(crate::artifact::Section::Ir)
                            .unwrap_or_else(|e| crate::build::partial::refused(&info.hash, Some(&info.name), &e));
                        let meta = cached_meta.or_else(|| cached_region_header(&ir_hash));
                        let cached_hdr = meta.map(|c| lean_rt::region::CachedHeader { base: c.base, root_rel: c.root_rel });
                        let reg = lean_rt::region::map_section_cached(&info.path, &file, offset, len, &ir_hash, cached_hdr)
                            .unwrap_or_else(|e| crate::build::partial::refused(&info.hash, Some(&info.name), &format!("mapping its Ir: {e}")));
                        if reg.begin == reg.base
                            && meta.is_none()
                            && let Some(root_rel) = reg.encode_ref(reg.root())
                        {
                            record_region_header(ir_hash, CachedSectionMeta { base: reg.base, root_rel, parts_rel: [0; 4] });
                        }
                        wrap_module_data(reg, reg.root(), info.imports, info.empty, info.is_module)
                    }),
                })
            }
        } else {
            let (region, parts_rel, _) = eager_entries.as_mut().expect("legacy artifact without Section::Ir maps Entries eagerly");
            lean_rt::images::ProvidedIr::Mapped(part(*region, parts_rel, 3))
        }
    });
    if let Some((region, parts_rel, entries_packed)) = eager_entries
        && !entries_packed && region.begin == region.base
        && let Some(root_rel) = region.encode_ref(region.root())
    {
        record_region_header(entries_hash, CachedSectionMeta { base: region.base, root_rel, parts_rel });
    }
    Some(lean_rt::images::Provided { ir, olean, cold_olean, is_module: d.is_module, path: d.path.clone() })
}

/// Fallible variant of [`artifact_image_in`] for dynamic `Lean.importModules` loading: propagates
/// hash mismatches, missing artifacts, file open errors, and section-mapping errors as `Err(String)`
/// instead of panicking or exiting the process.
///
/// Note: deferred `ColdEntries` mapping (`DeferredCold::map`) runs lazily on first cold-entry read
/// after the world is committed and remains process-fatal if a cached artifact is removed later.
fn try_artifact_image_in(
    module: &str,
    deps: &FxHashMap<String, DependencyImage>,
    cache: &mut ArtifactImageCache,
) -> Result<Option<lean_rt::images::Provided>, String> {
    let ArtifactImageCache { toolchain, complete, names, by_addr, imports: import_cache } = cache;
    let built = toolchain.as_ref().and_then(|t| t.get(module));
    let complete = *complete;
    let is_leap_meta = module == "LeapMeta" || module.starts_with("LeapMeta.");
    let dep = deps.get(module);
    let d = match (dep, built) {
        (_, Some(t)) if is_leap_meta => t,
        (Some(d), Some(t)) if d.hash != t.hash => {
            return Err(format!(
                "{module}: the dependency set's build ({}) is not the toolchain's ({})",
                crate::artifact::hex(&d.hash),
                crate::artifact::hex(&t.hash),
            ));
        }
        (Some(d), _) | (None, Some(d)) => d,
        (None, None) if complete => {
            return Err(format!("{module}: no artifact in the toolchain or the dependency set"));
        }
        (None, None) => return Ok(None),
    };
    let has_artifact_ir = complete || built.is_some() || (!toolchain_module(module) && dep.is_some());
    fn open_file<'a>(module: &str, path: &std::path::Path, slot: &'a mut Option<std::fs::File>) -> Result<&'a std::fs::File, String> {
        if slot.is_none() {
            let f = std::fs::File::open(path)
                .map_err(|e| format!("{module}: {}: {}", path.display(), leap_sys::mmap::unless_limit(e)))?;
            *slot = Some(f);
        }
        Ok(slot.as_ref().expect("opened artifact file"))
    }
    let mut file_slot: Option<std::fs::File> = None;
    let (_, _, entries_hash) = d.directory.place(crate::artifact::Section::Entries).map_err(|e| format!("{module}: {e}"))?;
    let (region, mut parts_rel, entries_packed) = if let Some((reg, prels)) = lookup_startup_pack(&entries_hash) {
        (reg, prels, true)
    } else {
        let file = open_file(module, &d.path, &mut file_slot)?;
        let (reg, _) = try_map_region(module, crate::artifact::Section::Entries, &d.path, file, &d.directory)?;
        let cached_entries = cached_region_header(&entries_hash);
        (reg, cached_entries.map_or([0; 4], |c| c.parts_rel), false)
    };
    let imports = Persistent::array(d.header.direct.iter().map(|i| {
        import_obj_cached(names, by_addr, import_cache, &i.module, i.all, i.public, i.meta)
    }));
    let empty = Persistent::empty_array();
    let wrap_entries = |reg: lean_rt::region::Region, entries: Ref<'static>| wrap_module_data(reg, entries, imports, empty, d.is_module);
    let part = |reg: lean_rt::region::Region, rels: &mut [usize; 4], k: usize| module_data_part(reg, rels, k, imports, empty, d.is_module);
    let olean = lean_rt::images::ProvidedOlean::Mapped([
        part(region, &mut parts_rel, 0),
        part(region, &mut parts_rel, 1),
        part(region, &mut parts_rel, 2),
    ]);
    let cold_olean = if d.directory.has_section(crate::artifact::Section::ColdEntries) {
        let (_, _, cold_hash) = d.directory.place(crate::artifact::Section::ColdEntries).map_err(|e| format!("{module}: {e}"))?;
        let is_module = d.is_module;
        let (name, path, hash, directory) = (module.to_string(), d.path.clone(), d.hash, d.directory.clone());
        let exts = d.cold_exts.clone();
        static COLD_FP_HASHER: std::sync::LazyLock<blake3::Hasher> =
            std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap deferred cold entries"));
        Some(lean_rt::images::DeferredCold {
            fingerprint: *COLD_FP_HASHER.clone().update(&cold_hash).finalize().as_bytes(),
            holds: env::is_cold_entry_ext,
            exts,
            map: Box::new(move || {
                let file = crate::build::partial::open_with(&path, &hash, &directory, crate::artifact::Section::ColdEntries)
                    .unwrap_or_else(|e| crate::build::partial::fatal(&crate::build::partial::CacheError { module: Some(name.clone()), ..e }));
                let (reg, _) = map_region(&name, &hash, crate::artifact::Section::ColdEntries, &path, &file, &directory);
                let rels = cached_region_header(&cold_hash).map_or([0; 4], |c| c.parts_rel);
                cold_parts(reg, rels, cold_hash, imports, empty, is_module)
            }),
        })
    } else {
        None
    };
    let ir = if has_artifact_ir {
        if d.directory.has_section(crate::artifact::Section::Ir) {
            let (_, _, ir_hash) = d.directory.place(crate::artifact::Section::Ir).map_err(|e| format!("{module}: {e}"))?;
            let (ir_region, ir_packed) = if let Some((reg, _)) = lookup_startup_pack(&ir_hash) {
                (reg, true)
            } else {
                let file = open_file(module, &d.path, &mut file_slot)?;
                let (reg, _) = try_map_region(module, crate::artifact::Section::Ir, &d.path, file, &d.directory)?;
                (reg, false)
            };
            if !ir_packed && ir_region.begin == ir_region.base
                && cached_region_header(&ir_hash).is_none()
                && let Some(root_rel) = ir_region.encode_ref(ir_region.root())
            {
                record_region_header(ir_hash, CachedSectionMeta { base: ir_region.base, root_rel, parts_rel: [0; 4] });
            }
            Some(lean_rt::images::ProvidedIr::Mapped(wrap_entries(ir_region, ir_region.root())))
        } else {
            Some(lean_rt::images::ProvidedIr::Mapped(part(region, &mut parts_rel, 3)))
        }
    } else {
        None
    };
    if !entries_packed && region.begin == region.base
        && let Some(root_rel) = region.encode_ref(region.root())
    {
        record_region_header(entries_hash, CachedSectionMeta { base: region.base, root_rel, parts_rel });
    }
    Ok(Some(lean_rt::images::Provided { ir, olean, cold_olean, is_module: d.is_module, path: d.path.clone() }))
}

/// Load `Images` for a dynamically resolved [`DependencySet`] using the standard startup caches
/// (`olean-entries.bin`, `ir-functions.bin`, and `STARTUP_PACK` for toolchain sections) without
/// mutating global `DEPENDENCY_IMAGES`, propagating I/O and format errors cleanly.
#[allow(clippy::type_complexity)]
pub(super) fn load_dynamic_world_images(
    set: &crate::build::deps::DependencySet,
    is_module: &[bool],
) -> Result<(Images, Vec<String>, Vec<lean_rt::prepared::PreparedImage>, Vec<bool>), String> {
    let deps: FxHashMap<String, DependencyImage> = set
        .modules
        .iter()
        .enumerate()
        .map(|(i, m)| {
            (
                m.header.module.clone(),
                DependencyImage {
                    path: m.path.clone(),
                    hash: m.hash,
                    header: m.header.clone(),
                    directory: m.directory.clone(),
                    cold_exts: m.cold_exts.clone(),
                    is_module: is_module.get(i).copied().unwrap_or(false),
                },
            )
        })
        .collect();
    let mut ordered: Vec<String> = STOCK_STARTUP_ROOTS.iter().map(|s| (*s).to_string()).collect();
    let mut seen: rustc_hash::FxHashSet<String> = ordered.iter().cloned().collect();
    if seen.insert("LeapMeta".to_string()) {
        ordered.push("LeapMeta".to_string());
    }
    for m in &set.modules {
        if seen.insert(m.header.module.clone()) {
            ordered.push(m.header.module.clone());
        }
    }
    let path = runtime_search_path().unwrap_or_default();
    let search: Vec<std::path::PathBuf> = if path.is_empty() {
        Vec::new()
    } else {
        path.split(':').map(Into::into).collect()
    };
    let mut img_cache = ArtifactImageCache::new();
    let roots: Vec<_> = ordered
        .iter()
        .map(|n| intern_name(&mut img_cache.names, &mut img_cache.by_addr, n))
        .collect();
    let mut load_err: Option<String> = None;
    let mut provided_artifact_ir: FxHashMap<String, bool> = FxHashMap::default();
    let images = image_index::try_imported_by_name(search, &roots, &mut |n| {
        if load_err.is_some() {
            return None;
        }
        let name = img_cache
            .by_addr
            .get(&n.addr())
            .cloned()
            .unwrap_or_else(|| std::rc::Rc::from(crate::name::lean_module_text(n)));
        let res = try_artifact_image_in(&name, &deps, &mut img_cache);
        match res {
            Ok(v) => {
                if let Some(ref p) = v {
                    provided_artifact_ir.insert(name.to_string(), p.ir.is_some());
                }
                v
            }
            Err(e) => {
                load_err = Some(e);
                None
            }
        }
    });
    if let Some(err) = load_err {
        return Err(err);
    }
    let images = images?;
    let mod_names: Vec<String> = images
        .modules()
        .iter()
        .map(|m| {
            img_cache
                .by_addr
                .get(&m.name.addr())
                .map(|s| s.to_string())
                .unwrap_or_else(|| crate::name::lean_module_text(m.name))
        })
        .collect();
    let has_artifact_ir: Vec<bool> = mod_names
        .iter()
        .map(|name| provided_artifact_ir.get(name).copied().unwrap_or(false))
        .collect();
    let prepared: Vec<lean_rt::prepared::PreparedImage> = images
        .modules()
        .iter()
        .zip(&mod_names)
        .map(|(m, name)| {
            let hash = deps
                .get(name)
                .or_else(|| img_cache.toolchain.as_ref().and_then(|t| t.get(name)))
                .map(|d| d.hash)
                .unwrap_or_else(|| m.ir_fingerprint());
            let (begin, size) = m.mapped_ir().map_or((0, 0), |r| (r.begin, r.size));
            lean_rt::prepared::PreparedImage { name: name.clone(), begin, size, hash, module_idx: None }
        })
        .collect();
    save_region_headers();
    Ok((images, mod_names, prepared, has_artifact_ir))
}

/// Pre-validated dynamic world images ready to commit into `rt`.
pub(super) struct PreparedDynamicImages<C: Core> {
    im_ws: Images,
    mod_names: Vec<String>,
    prepared: Vec<lean_rt::prepared::PreparedImage>,
    has_artifact_ir: Vec<bool>,
    linked: lean_rt::load::PreparedDynamic<MetaHost<C>>,
}

/// Load `set`'s dynamic images and prepare their IR link against `&rt` without mutating `rt`.
/// Any I/O, format, or signature error fails here while the process remains untouched.
pub(super) fn prepare_dynamic_images<C: Core>(
    rt: &Rt<MetaHost<C>>,
    set: &crate::build::deps::DependencySet,
    is_module: &[bool],
) -> Result<PreparedDynamicImages<C>, String> {
    let (im_ws, mod_names, prepared, has_artifact_ir) = load_dynamic_world_images(set, is_module)?;
    let linked = lean_rt::load::prepare_dynamic(rt, &im_ws, empty_meta_host::<C>, register_host_overrides::<C>)
        .map_err(|e| format!("linking dynamic module IR: {e}"))?;
    Ok(PreparedDynamicImages { im_ws, mod_names, prepared, has_artifact_ir, linked })
}

/// Commit [`PreparedDynamicImages`] into `rt`: links the prepared functions, extends `rt.host.im`,
/// `rt.prepared`, `core_modules`, `is_artifact_module`, and `has_artifact_ir`, and records new
/// `[builtin_init]` / `[init]` initializers. Returns `(img_base, mod_names, ir_dup_collisions)`.
pub(super) fn commit_dynamic_images<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    dyn_im: PreparedDynamicImages<C>,
) -> (usize, Vec<String>, Vec<(u32, u32)>) {
    let PreparedDynamicImages { im_ws, mod_names, mut prepared, has_artifact_ir, linked } = dyn_im;
    let applied = lean_rt::load::apply_dynamic(rt, linked);
    env::ensure_is_artifact_module(rt);
    env::ensure_has_artifact_ir(rt);
    let img_base = rt.host.im.extend_from(im_ws);
    for (local_i, p) in prepared.iter_mut().enumerate() {
        p.module_idx = Some(img_base + local_i);
    }
    rt.extend_prepared(prepared);
    for (local_i, name) in mod_names.iter().enumerate() {
        let global_i = img_base + local_i;
        if core_module(name) {
            rt.host.core_modules.insert(global_i);
        }
    }
    // Every module loaded from a verified dynamic DependencySet is an artifact module;
    // `has_artifact_ir` records per-image whether its IR came from an artifact (vs stock toolchain IR).
    rt.host.exts.is_artifact_module.resize(rt.host.im.modules().len(), true);
    rt.host.exts.has_artifact_ir.extend(has_artifact_ir);
    for (f, local_img, regular) in applied.new_inits {
        let image = img_base + local_img;
        if regular {
            rt.host.imported_regular_inits.insert(f);
            if let Some(init) = rt.inits.remove(&f) {
                rt.uninitialized.insert(f, init);
            }
            rt.host.pending_inits.entry(image).or_default().push(f);
        } else {
            let init = rt.inits.remove(&f);
            rt.host.builtin_inits.entry(image).or_default().push((f, init));
        }
    }
    (img_base, mod_names, applied.ir_dup_collisions)
}

impl<C: Core> MetaHost<C> {
    /// Whether any elaboration, command, tactic, macro, overlay, task, or `evalConst` frame is
    /// currently in flight on this host, so replacing the `Meta` world would pull live state from under it.
    pub(super) fn has_work_in_flight(&self) -> bool {
        self.core_state.borrow().is_some()
            || self.command
            || self.lean_frames != 0
            || !self.realizing.is_empty()
            || !self.tasks.is_empty()
            || !self.eval_envs.is_empty()
            || !self.eval_envs_held.is_empty()
            || !self.term_states.is_empty()
            || !self.macro_stacks.is_empty()
            || !self.fresh_marks.is_empty()
            || self.forward_depth != 0
            || self.suspended_calls.get() != 0
            || self.lean_commands != 0
            || self.core_depth != 0
            || !self.simp_runs.is_empty()
            || self.in_diagnostic_run != 0
            || self.overlays.has_active()
            || !self.unfold_reducible_caches.is_empty()
    }

    /// Release pure derived caches on [`MetaHost`] (only called after `has_work_in_flight()` is
    /// already verified false) before checking whether any live startup handles or objects block
    /// the one-shot dynamic world install.
    pub(super) fn clear_dynamic_world_check_caches(&mut self) {
        self.overlays.clear_cached_envs();
        self.info_elaborators_key = None;
        self.info_elaborators.clear();
        self.live_inst_cache = None;
        self.direct_inst_cache = Default::default();
        self.find_neg_cache.clear();
        self.macro_state = None;
        self.tactic_state = None;
        self.term_entries = None;
        self.lacks_term_state = true;
        self.term_mark = None;
        TERM_ELAB_KIND_CACHE.with(|c| c.borrow_mut().clear());
        self.reducible_target_cache = None;
        self.smart_unfolding_cache = None;
        self.option_diff_cache = None;
        self.simp_reducible_cfg_cache = None;
        self.simp_bases_cache = None;
        self.simp_closest_cache.clear();
        self.simproc_bases_cache = None;
        self.simprocs_cache.clear();
        self.simp_congr_cache = None;
        self.simp_state_caches = None;
        self.grind_symbol_prios = None;
        self.grind_attr_simprocs = None;
        self.grind_parents.clear();
        self.thrown_environment = None;
    }

    /// Rebuild [`MetaHost`] and [`env::Exts`] from fresh defaults when replacing the elaborator's
    /// `Meta` world on a dynamic `Lean.importModules`. Every field is destructured explicitly (no
    /// `..`) so adding a field later is a compile error until classified as surviving or reset.
    pub(super) fn rebuild_for_dynamic_world_replace(&mut self) {
        let old = std::mem::replace(self, empty_meta_host::<C>());
        let MetaHost {
            // Process-lifetime and startup-initialized fields carried over:
            elab,
            console_to_process,
            diagnostic_file,
            term_fns,
            macro_extension,
            tactic_extension,
            term_extension,
            do_builtins,
            keyed_attrs,
            core_modules,
            mut hs,
            sync,
            fns,
            mut exts,
            im,
            record_exts,
            file_setup,
            frontend_option_decls,
            native_lib,
            native_stale,
            parser_collectors,
            pending_inits,
            builtin_inits,
            program_inits,
            initialized_images,
            initializer_failures,
            imported_regular_inits,
            imported_regular_inits_ready,
            imported_fns_len,
            pending_at_start,
            macro_methods,
            dynamic_leases,
            dynamic_world_phase,
            // World/module/store-scoped fields dropped and replaced by `empty_meta_host()`:
            names: _,
            native_names: _,
            persistent_name_memo: _,
            name_memo: _,
            ident_raws: _,
            source: _,
            source_text: _,
            file_name_obj: _,
            dynamic_imports: _,
            waiting_root: _,
            proofs: _,
            info_epoch: _,
            info_empty_mctx: _,
            info_body_name: _,
            info_elab_ext_indices: _,
            info_elaborators_key: _,
            info_elaborators: _,
            boxed_fn_cache: _,
            info_conv: _,
            can_unfold_elabs: _,
            frozen_mctxs: _,
            live_inst_cache: _,
            direct_inst_cache: _,
            find_neg_cache: _,
            info_projection: _,
            info_history: _,
            completion: _,
            deprecated_args: _,
            linter_instructions: _,
            linter_time: _,
            macros: _,
            macro_state: _,
            tactic_state: _,
            term_entries: _,
            lacks_term_state: _,
            term_mark: _,
            handler_state_version: _,
            core_macro_kinds: _,
            core_tactic_kinds: _,
            tactics: _,
            commands: _,
            terms: _,
            core_tactics: _,
            core_depth: _,
            reducibility: _,
            reducible_target_cache: _,
            unfold_reducible_caches: _,
            ematch_unassigned: _,
            alpha_share_dummy: _,
            alpha_share_scratch: _,
            smart_unfolding_cache: _,
            option_diff_cache: _,
            simp_reducible_cfg_cache: _,
            simp_method_const_cache: _,
            simp_bases_cache: _,
            simp_closest_cache: _,
            simproc_bases_cache: _,
            simproc_defaults: _,
            runs: _,
            diagnostic_runs: _,
            in_diagnostic_run: _,
            realize_scope: _,
            realize_overflow_runs: _,
            proof_run_epoch: _,
            proof_run_counts: _,
            proof_overflow_runs: _,
            run_lmvar_counts: _,
            diagnostic_run_lmvar_counts: _,
            proof_run_lmvar_counts: _,
            simp_counts: _,
            simp_runs: _,
            simprocs_cache: _,
            builtin_grind_simprocs: _,
            simp_congr_cache: _,
            simp_state_caches: _,
            grind_simprocs: _,
            grind_symbol_prios: _,
            grind_attr_simprocs: _,
            grind_ext_names: _,
            grind_parents: _,
            sync_instr: _,
            parsing: _,
            lean_parsers: _,
            core_state: _,
            overlays: _,
            realizing: _,
            command: _,
            lean_frames: _,
            command_aux: _,
            adds_native: _,
            tasks: _,
            free_task: _,
            eval_envs: _,
            eval_envs_held: _,
            macro_stacks: _,
            term_states: _,
            unfold_failure: _,
            fresh_marks: _,
            message_scope: _,
            formatting_message: _,
            format_names: _,
            reserved_preds: _,
            sync_kernel_refusals: _,
            log_at_kernel_refusal: _,
            has_tag_depth: _,
            thrown_environment: _,
            forward_depth: _,
            suspended_calls: _,
            applied_parser_effects: _,
            lean_commands: _,
            forwarding_parser_entries: _,
            options_memo: _,
            active_image_scope: _,
            frame_options: _,
            keyed_configs: _,
            empty_lctx: _,
            section_vars: _,
            open_decls_cache: _,
            outer_scopes: _,
            opened: _,
            last_cmd_stx: _,
            converted: _,
            scope_frame: _,
            expanded_macro_decls: _,
        } = old;
        exts.rebuild_for_dynamic_world_replace();
        hs.rebuild_for_dynamic_world_replace();
        self.elab = elab;
        self.console_to_process = console_to_process;
        self.diagnostic_file = diagnostic_file;
        self.term_fns = term_fns;
        self.macro_extension = macro_extension;
        self.tactic_extension = tactic_extension;
        self.term_extension = term_extension;
        self.do_builtins = do_builtins;
        self.keyed_attrs = keyed_attrs;
        self.core_modules = core_modules;
        self.hs = hs;
        self.sync = state::Sync::new(sync.f);
        self.fns = fns;
        self.exts = exts;
        self.im = im;
        self.record_exts = record_exts;
        self.file_setup = file_setup;
        self.frontend_option_decls = frontend_option_decls;
        self.native_lib = native_lib;
        self.native_stale = native_stale;
        self.parser_collectors = parser_collectors;
        self.pending_inits = pending_inits;
        self.builtin_inits = builtin_inits;
        self.program_inits = program_inits;
        self.initialized_images = initialized_images;
        self.initializer_failures = initializer_failures;
        self.imported_regular_inits = imported_regular_inits;
        self.imported_regular_inits_ready = imported_regular_inits_ready;
        self.imported_fns_len = imported_fns_len;
        self.pending_at_start = pending_at_start;
        self.macro_methods = macro_methods;
        self.dynamic_leases = dynamic_leases;
        self.dynamic_world_phase = dynamic_world_phase;
        TERM_ELAB_KINDS_READY.set(false);
        TERM_ELAB_KIND_CACHE.with(|c| c.borrow_mut().clear());
    }
}

/// The toolchain our stack built, by module: `LEAP_TOOLCHAIN` names a dependency set of Lean core's modules, whose
/// images, IR included, are made from their artifacts ([`artifact_image_with`]), and the native library is compiled from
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
            let file_name = format!("toolchain-is-module-{}.bin", crate::artifact::hex(&key));
            let set_indices = TrustedCacheDirs::for_subdir("set-indices", Vec::new());
            let cached = set_indices.read_dirs.iter().find_map(|dir| {
                std::fs::read(dir.join(&file_name))
                    .ok()
                    .and_then(|bytes| bincode::deserialize::<Vec<bool>>(&bytes).ok())
                    .filter(|v| v.len() == set.modules.len())
            });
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
                if let Some(write_dir) = &set_indices.write_dir {
                    let cache_path = write_dir.join(&file_name);
                    if std::fs::create_dir_all(write_dir).is_ok()
                        && let Ok(bytes) = bincode::serialize(&flags)
                    {
                        let tmp = cache_path.with_extension(format!("bin.tmp.{}", leap_sys::fs::unique_name()));
                        if std::fs::write(&tmp, &bytes).is_ok() {
                            let _ = std::fs::rename(&tmp, &cache_path);
                        }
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
            path: m.path.clone(), hash: m.hash, header: m.header.clone(), directory: m.directory.clone(), cold_exts: m.cold_exts.clone(),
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
    let roots: Vec<_> = modules.iter().map(|m| Obj::<lean_rt::views::Name>::of_str(m).persist()).collect();
    let stock_images = Images::imported(vec![stock.into()], &roots, &mut |_| None).unwrap_or_else(|e| panic!("stock's toolchain IR: {e}"));
    let mut heads: FxHashMap<String, (Vec<(lean_rt::ir::Ty, bool)>, lean_rt::ir::Ty)> = FxHashMap::default();
    for i in 0..stock_images.modules().len() {
        let Some(decls) = stock_images.ir_decls(i) else { continue };
        for d in decls.iter() {
            let h = lean_rt::ir::decode_head(d);
            heads.insert(lean_rt::name::to_string(h.name()), (h.params.iter().map(|p| (p.ty, p.borrow)).collect(), h.ret));
        }
    }
    let mut differing = Vec::new();
    fn name(v: &serde_json::Value) -> Obj<lean_rt::views::Name> {
        v.as_array().expect("a name").iter().fold(Obj::<lean_rt::views::Name>::anonymous_impl(), |n, c| match c {
            serde_json::Value::String(s) => lean_rt::name::mk_str(n, s),
            c => lean_rt::name::mk_num(n, c.as_u64().expect("a name component")),
        })
    }
    for (_, stock, ours) in &pairs {
        let (s, o) = (name(stock), name(ours));
        let Some(theirs) = heads.get(&name_string(s.borrow())) else { continue };
        let (f, g) = (rt.fun_id_of(s.borrow()), rt.fun_id_of(o.borrow()));
        let same = rt.fns[g as usize].head.as_ref().is_some_and(|h| {
            h.ret == theirs.1 && h.params.len() == theirs.0.len() && h.params.iter().zip(&theirs.0).all(|(p, (ty, borrow))| p.ty == *ty && p.borrow == *borrow)
        });
        if same { rt.export(f, g); } else { differing.push(name_string(s.borrow())); }
    }
    if !differing.is_empty()
        && (std::env::var_os("LEAP_TRACE_META").is_some() || crate::cli::is_verbose())
    {
        eprintln!("[toolchain] {} stock names not run as ours, their calling conventions differing: {}", differing.len(), differing.iter().take(10).cloned().collect::<Vec<_>>().join(" "));
    }
}

/// Whether `module`'s image takes its IR from its artifact ([`artifact_image_with`]).
/// Whether `module`'s image is made from an artifact of our own build ([`artifact_image_with`]).
/// Drop per-module header/directory metadata from `DEPENDENCY_IMAGES` once all images
/// have been loaded and no child lanes will fork. Keeps module membership and hashes.
pub(crate) fn trim_dependency_images_after_load() {
    DEPENDENCY_IMAGES.with(|d| {
        for img in d.borrow_mut().values_mut() {
            img.path = std::path::PathBuf::new();
            img.header.module = String::new();
            img.header.direct = Vec::new();
            img.directory.clear();
        }
    });
}

pub(self) fn artifact_module(module: &str) -> bool {
    toolchain_set().is_some_and(|t| t.contains_key(module)) || DEPENDENCY_IMAGES.with(|d| d.borrow().contains_key(module))
}

pub(self) fn artifact_ir(module: &str) -> bool {
    artifact_ir_hash(module).is_some()
}

/// The hash of the artifact whose IR is `module`'s image's.
fn artifact_ir_hash(module: &str) -> Option<[u8; 32]> {
    if let Some(hash) = toolchain_set().and_then(|t| t.get(module).map(|d| d.hash)) { return Some(hash); }
    if in_toolchain(module) { return None; }
    DEPENDENCY_IMAGES.with(|d| d.borrow().get(module).map(|d| d.hash))
}

/// Count `name` among the build's modules ([`set_build_imports`]).
pub fn add_build_module(name: &str) {
    BUILD_MODULES.with(|b| b.borrow_mut().insert(name.to_owned()));
}

pub(self) fn is_build_module(name: &str) -> bool {
    BUILD_MODULES.with(|b| b.borrow().contains(name))
}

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
/// Run a read-only diagnostic/linter closure in the disjoint `diagnostic_runs` ID space so its Lean frames
/// (and any tasks they spawn) never shift elaboration `rt.host.runs`.
pub(in crate::elab::lean_meta) fn with_diagnostic_run<C: Core, T>(
    rt: &mut Rt<MetaHost<C>>,
    f: impl FnOnce(&mut Rt<MetaHost<C>>) -> T,
) -> T {
    rt.host.in_diagnostic_run += 1;
    let out = f(rt);
    rt.host.in_diagnostic_run -= 1;
    out
}

/// Run a top-level asynchronous theorem proof body in its own `proof_run_epoch` ID slice so whether the proof runs
/// inline on the owner or on a proof reader never shifts `rt.host.runs` or the proof's own `_uniq` names. It converts the
/// syntax it needs to Lean itself, so that its heartbeats are the same either way.
pub(in crate::elab) fn with_proof_body_runs<C: Core, T>(
    e: &mut Elab<C>,
    epoch: Option<u32>,
    f: impl FnOnce(&mut Elab<C>) -> T,
) -> T {
    let Some(epoch) = epoch else { return f(e); };
    let entered = Meta::<C>::enter_alone().map(|mut meta| {
        let prev = meta.rt.host.proof_run_epoch;
        let fresh = prev.is_none();
        if fresh {
            meta.rt.host.proof_run_epoch = Some(epoch);
            meta.rt.host.proof_run_counts.remove(&epoch);
        }
        (prev, fresh, fresh.then(|| std::mem::take(&mut meta.rt.host.converted)))
    });
    struct Reset<C: Core> {
        entered: Option<(Option<u32>, bool, Option<syntax::Converted>)>,
        epoch: u32,
        _marker: std::marker::PhantomData<fn() -> C>,
    }
    impl<C: Core> Drop for Reset<C> {
        fn drop(&mut self) {
            if let Some((prev, fresh, converted)) = self.entered.take() {
                let mut meta = Meta::<C>::enter_alone().expect("meta layer loaded on proof-body exit");
                meta.rt.host.proof_run_epoch = prev;
                if let Some(converted) = converted { meta.rt.host.converted = converted; }
                if fresh && (self.epoch as usize) <= frame::PROOF_RUN_MAX_EPOCHS {
                    let lo = frame::PROOF_RUN_BASE + (self.epoch as usize - 1) * frame::PROOF_RUN_STRIDE;
                    let hi = lo + frame::PROOF_RUN_STRIDE;
                    meta.rt.host.proof_run_lmvar_counts.retain(|&id, _| id < lo || id >= hi);
                }
            }
        }
    }
    let _reset = Reset::<C> { entered, epoch, _marker: std::marker::PhantomData };
    f(e)
}

fn file_build() -> bool {
    IMPORTS.with(|i| i.borrow().is_some())
}

/// Advance the native elaborator's macro scopes to the `macroScope` (borrowed) of a `Macro.State`, which macros only raise.
fn advance_macro_scope(next: Ref<'_, lean_rt::view::Nat>) -> lean_rt::interp::R<()> {
    crate::elab::hygiene::advance_next_scope(macro_scope(next)?);
    Ok(())
}

/// The macro scope `scope` (borrowed) of Lean code, which can set any. The native elaborator counts on from it in a `u64`,
/// so those at its end are refused.
fn macro_scope(scope: Ref<'_, lean_rt::view::Nat>) -> lean_rt::interp::R<u64> {
    const LAST: u64 = u64::MAX - u32::MAX as u64;
    scope.to_machine().filter(|&scope| scope <= LAST).ok_or_else(|| Trap("macro scope out of range".into()))
}

/// Set the native elaborator's macro scopes to the `nextMacroScope` (borrowed) of a state that Lean code left, which may
/// be an earlier one that it restored.
fn set_macro_scope(next: Ref<'_, lean_rt::view::Nat>) -> lean_rt::interp::R<()> {
    crate::elab::hygiene::set_next_scope(macro_scope(next)?);
    Ok(())
}

/// The quotation contexts of the module that are taken, as `Command.State.usedQuotCtxts`.
fn used_quot_ctxts<C: Core>(rt: &mut Rt<MetaHost<C>>) -> lean_rt::interp::R<Obj<super::hygiene::ContextNames>> {
    let module = rt.elab().main_module();
    let mut state = super::hygiene::command_quotation(module);
    let (mut names, since) = state.used.into_parts();
    for idx in since {
        let context = super::hygiene::context_name(&mut rt.elab().m.st().names, module, idx);
        let context = syntax::lean_name_owned(&mut rt.host, context);
        names = lean_rt::calls::name_set_insert(rt, names, context)?;
    }
    state.used = super::hygiene::Contexts::of_names(names.borrow());
    super::hygiene::set_command_quotation(module, state);
    Ok(names)
}

/// Content identities of the resolved runtime images, including their region dependencies.
pub fn cache_inputs<C: Core>() -> Vec<[u8; 32]> {
    let Some(mut m) = Meta::<C>::enter_alone() else { return Vec::new() };
    let mut inputs = Vec::new();
    for i in 0..m.rt.host.im.modules().len() {
        inputs.push(m.rt.host.im.modules()[i].ir_fingerprint());
        let fps = match m.rt.host.im.modules()[i].olean_part_fingerprints() {
            Some(fps) => fps,
            None => m.rt.host.im.olean(i).expect("dependency parser image inputs").map(|p| p.fingerprint),
        };
        inputs.extend(fps);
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

/// Whether the engine's terms outlive the declaration that ends: in a command it elaborates for Lean code
/// (`in_forwarded_command`), and while a suspended task has native calls running.
pub fn keeps_terms<C: Core>() -> bool {
    Meta::<C>::enter_alone().is_some_and(|m| m.rt.host.forward_depth > 0 || m.rt.host.suspended_calls.get() > 0)
}

pub(super) fn reset_forwarded_indices<C: Core>(elab: &mut Elab<C>) {
    let mut meta = Meta::enter(elab).expect("a forwarded command's meta layer");
    state::replace_projection_counters(&mut meta.rt, Default::default());
}

fn task_context_idle<C: Core>(ctx: &TaskContext<C>) -> bool {
    ctx.calls.forward_depth == 0
        && ctx.calls.lean_frames == 0
        && !ctx.calls.command
        && ctx.calls.realizing.is_empty()
        && ctx.calls.term_states.roots() == 0
        && ctx.calls.simp_runs.is_empty()
        && ctx.calls.info_conv.is_none()
        && ctx.calls.fresh_marks.is_empty()
        && ctx.in_native_calls.is_none()
        && ctx.elaboration.sync.has_no_live_mctxs_readonly()
}

/// Whether every other cooperative fiber (including fiber 0) and every unstarted scheduled task has no
/// active native elaboration call, fresh mark, or live `MetavarContext`. Fails closed on unexpected
/// host-state types.
pub(super) fn other_fibers_idle<C: Core>(rt: &Rt<MetaHost<C>>) -> bool {
    rt.tasks.all_other_task_states(|host| match host.as_deref() {
        None => true,
        Some(b) => {
            if let Some(fc) = b.downcast_ref::<FiberContext<C>>() {
                fc.task.as_deref().is_none_or(task_context_idle)
            } else if let Some(tc) = b.downcast_ref::<TaskContext<C>>() {
                task_context_idle(tc)
            } else {
                false
            }
        }
    })
}

/// Canonical liveness check shared by between-command variable resets, `independent_command_locals`,
/// and post-scope scratch-term rewinds. When all structural guards pass, clears volatile host caches
/// and sweeps unused local handle slots before checking `Sync::has_no_live_mctxs()`.
pub(super) fn host_idle_for_reset<C: Core>(rt: &mut Rt<MetaHost<C>>) -> bool {
    if rt.host.forward_depth != 0
        || rt.host.lean_frames != 0
        || rt.host.command
        || !rt.host.realizing.is_empty()
        || rt.host.term_states.roots() != 0
        || !rt.host.simp_runs.is_empty()
        || rt.host.info_conv.is_some()
        || !rt.host.fresh_marks.is_empty()
        || rt.host.suspended_calls.get() != 0
        || rt.host.thrown_environment.is_some()
        || !rt.host.elab_ref().info.trees.is_empty()
        || !rt.host.elab_ref().info.frames.is_empty()
        || rt.host.elab_ref().tactic_lctx.is_some()
        || !other_fibers_idle(rt)
    {
        return false;
    }
    rt.host.clear_volatile_caches();
    rt.host.hs.sweep_unused_local_entries();
    rt.host.sync.has_no_live_mctxs()
}

impl<C: Core> MetaHost<C> {
    /// Drop volatile per-command host caches that cannot affect observable Lean state.
    pub(super) fn clear_volatile_caches(&mut self) {
        self.direct_inst_cache.clear();
        self.live_inst_cache = None;
        self.reducible_target_cache = None;
        self.unfold_reducible_caches.clear();
        self.alpha_share_scratch = None;
        self.simp_state_caches = None;
        crate::shared::clear_map(&mut self.find_neg_cache);
    }

    /// Drop host caches that reference declaration-local terms or handles before ending a declaration or rewinding scratch terms.
    pub(super) fn clear_term_caches(&mut self) {
        self.exts.forget_tactics(&mut self.frozen_mctxs);
        self.clear_volatile_caches();
        self.info_projection = None;
        self.info_history = Default::default();
        self.smart_unfolding_cache = None;
        self.option_diff_cache = None;
        self.simp_reducible_cfg_cache = None;
        self.simp_bases_cache = None;
        crate::shared::clear_map(&mut self.simp_closest_cache);
        self.simproc_bases_cache = None;
        crate::shared::clear_map(&mut self.grind_parents);
    }
}

pub fn forget_terms<C: Core>() {
    if keeps_terms::<C>() {
        return;
    }
    if let Some(mut m) = Meta::<C>::enter_alone() {
        if file_build() {
            m.rt.host.exts.forget_file_terms();
        } else {
            m.rt.host.exts.forget_terms();
        }
        m.rt.host.sync.end_declaration();
        m.rt.host.term_states.clear();
        m.rt.host.macro_stacks.clear();
        m.rt.host.clear_term_caches();
        // Retire declaration handles after all host tables above have released their references.
        m.rt.host.hs.end_declaration();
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

/// Print what `LEAP_PROFILE_META`'s profile sampled since the last report, and restart it.
pub fn report_profile<C: Core>() {
    if let Some(mut m) = Meta::<C>::enter_alone() {
        report_profile_of(&mut m);
    }
}

/// The zygote, before forking a lane: print what `LEAP_PROFILE_META`'s profile and `LEAP_PROFILE_BUILD`'s categories
/// sampled in the zygote since its last report, so that the lane, which inherits them, starts with empty ones.
pub fn report_zygote_profile<C: Core>() {
    if !Meta::<C>::loaded() { return; }
    if let Some(mut m) = Meta::<C>::enter_alone() && (m.rt.profile.is_some() || m.rt.categories.is_some()) {
        eprintln!("meta layer profile of the zygote since its previous fork:");
        report_profile_of(&mut m);
    }
}

/// A lane the zygote forked: `LEAP_PROFILE_META`'s profile samples the lane's own instruction counter, which starts
/// again at the fork ([`crate::instr::after_fork`]).
pub fn restart_profile_in_lane<C: Core>() {
    if !Meta::<C>::loaded() { return; }
    if let Some(mut m) = Meta::<C>::enter_alone() && let Some((every, clock)) = m.rt.profile.as_ref().map(|p| (p.every, p.clock)) {
        m.rt.profile = Some(lean_rt::interp::Profile::new(every, clock));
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
        let sc = std::mem::take(&mut m.rt.host.simp_counts);
        if sc.native.0 > 0 || !sc.fallback.is_empty() {
            let mut fb: Vec<_> = sc.fallback.into_iter().collect();
            fb.sort_unstable_by(|a, b| b.1.1.cmp(&a.1.1));
            let fb_str: Vec<_> = fb.into_iter().take(6).map(|(k, (n, i))| format!("{k}: {n} ({:.1}M)", i as f64 / 1e6)).collect();
            eprintln!("simp mainCore: native {} ({:.1}M, mapping {:.1}M, callbacks {} pre={:.1}M lean={:.1}M post={:.1}M); fallback: [{}]",
                sc.native.0, sc.native.1 as f64 / 1e6, sc.mapping as f64 / 1e6,
                sc.callbacks.0, sc.callbacks.1 as f64 / 1e6, sc.callbacks.2 as f64 / 1e6, sc.callbacks.3 as f64 / 1e6,
                fb_str.join(", "));
        }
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

/// A use of the compiled code in this command is a join point. Recovery
/// also inspects the result before deciding which constants to keep.
pub(super) enum CompileAt<'a> {
    Use,
    CommandEnd { reader: &'a Lane, pending: &'a mut Option<compilation::Pending> },
    Recovery,
}

/// `Leap.compileDeclarations`' arguments: the `@[inline]`-family marks (declaration, kind, whether an attribute set it), the
/// `implemented_by` pairs, and the groups to compile (their declarations, error mode, reference, and the declaration
/// a realization compiles them for, and the declaration generator at the task's fork).
type CompileArguments = (
    Obj<lean_rt::view::Array<lean_rt::view::Prod<lean_rt::views::Name, lean_rt::view::Prod<lean_rt::view::Nat, Any>>>>,
    Obj<lean_rt::view::Array<lean_rt::view::Prod<lean_rt::views::Name, lean_rt::views::Name>>>,
    Obj<lean_rt::view::Array<lean_rt::view::Prod<lean_rt::view::Array<lean_rt::views::Name>, lean_rt::view::Prod<Any, lean_rt::view::Prod<lean_rt::views::Syntax,
        lean_rt::view::Prod<lean_rt::view::Opt<lean_rt::views::Name>, lean_rt::view::Opt<lean_rt::views::DeclNameGenerator>>>>>>>,
);

fn compile_arguments<C: Core>(rt: &mut Rt<MetaHost<C>>, groups: &[super::CompileGroup],
    inlines: &[(Name, u8, bool)], impls: &[(Name, Name)],
) -> CompileArguments {
    let h = &mut rt.host;
    let groups: Vec<_> = groups.iter().map(|group| {
        let names: Vec<_> = group.names.iter().map(|&n| syntax::lean_name_owned(h, n)).collect();
        let reference = syntax::to_lean_owned(h, &group.reference);
        let realized_for = group.realized_for.map_or_else(Obj::none, |n| Obj::some(syntax::lean_name_owned(h, n)));
        let generator = group.generator.as_ref().map_or_else(Obj::none, |g| {
            Obj::some(boundary::decl_generator(h, g.prefix, g.idx, &g.parents))
        });
        Obj::pair(Obj::array_of(names.into_iter()), Obj::pair(Obj::scalar(group.errors as usize),
            Obj::pair(reference, Obj::pair(realized_for, generator))))
    }).collect();
    let inlines: Vec<_> = inlines.iter().map(|&(n, k, attr)| {
        Obj::pair(syntax::lean_name_owned(h, n), Obj::pair(Obj::<lean_rt::view::Nat>::small(k as usize), Obj::scalar(attr as usize)))
    }).collect();
    let impls: Vec<_> = impls.iter().map(|&(n, i)| Obj::pair(syntax::lean_name_owned(h, n), syntax::lean_name_owned(h, i))).collect();
    (Obj::array_of(inlines.into_iter()), Obj::array_of(impls.into_iter()), Obj::array_of(groups.into_iter()))
}


/// `elabCommand` reports a missing handler differently from `elabCommandUsing` exhausting its entries.
pub(super) enum CommandStep {
    Missing,
    Declined,
    Ran,
}

/// A term of a declaration that the kernel refuses unchecked, as it isn't closed.
#[derive(Clone, Copy)]
pub(super) struct OpenTerm {
    /// Whether it has metavariables, and else free variables.
    mvars: bool,
    /// Whether it is the declaration's value, and else its type.
    value: bool,
}

impl OpenTerm {
    /// The kind of the kernel's exception: `declHasMVars` or `declHasFVars`.
    fn kind(self) -> usize {
        if self.mvars { 3 } else { 4 }
    }
}

/// The term elaborators of a syntax kind that others than Lean declare (`Elab::added_term_elabs`).
pub(super) struct AddedTermElabs {
    /// Their functions and declarations, the latest first.
    pub added: Vec<(u32, crate::name::Name)>,
    /// The declaration of Lean's own first elaborator of the kind.
    pub builtin: Option<crate::name::Name>,
}

impl<C: Core> Meta<C> {
    fn lean_meta_term_go(&mut self, kind: &str, stx: &Stx, expected: Option<crate::expr::Expr>, fs: &[u32]) -> R<crate::expr::Expr> {
        // Lean's `elabUsingElabFns`: elaborators that all decline.
        self.lean_meta_term_run(kind, stx, expected, fs).unwrap_or_else(|| err(format!("unexpected syntax {kind}")))
    }

    fn lean_meta_term_one_obj(&mut self, kind: &str, stx: &Stx, expected: Option<crate::expr::Expr>, elab_fn: Obj) -> R<crate::expr::Expr> {
        let outer = self.rt.host.sync.suspend();
        let el = self.rt.elab();
        let (lctx, transparency) = (el.m.lctx(), el.m.transparency());
        let lstx = syntax::to_lean_owned(&mut self.rt.host, stx);
        let term_state = boundary::NativeTermState::capture(self.rt.elab());
        let messages = self.rt.elab().messages.clone();
        let r = self.run_term_obj(elab_fn, lstx, expected);
        if !r.as_ref().err().is_none_or(crate::meta::Ex::is_abort_tactic) {
            if !self.rt.host.sync.versions.is_empty() {
                state::restore_base(&mut self.rt);
            }
            term_state.swap(self.rt.elab());
            self.rt.elab().m.set_transparency(transparency);
        }
        self.rt.elab().m.set_lctx(lctx);
        self.rt.host.sync.clear();
        let out = match r {
            Err(ex) if ex.is_unsupported_syntax() => {
                self.rt.elab().messages = messages;
                err(format!("unexpected syntax {kind}"))
            }
            r => r,
        };
        self.rt.elab().m.set_transparency(transparency);
        state::resume(&mut self.rt, outer);
        out
    }

    /// The elaborators `fs` of `stx` in turn: the first one's result that does not reject the syntax, `None` when they
    /// all do.
    fn lean_meta_term_run(&mut self, kind: &str, stx: &Stx, expected: Option<crate::expr::Expr>, fs: &[u32]) -> Option<R<crate::expr::Expr>> {
        // A term the native elaborator elaborates on behalf of Lean code: that run's metavariable contexts wait.
        let outer = self.rt.host.sync.suspend();
        // An elaborator that rejects the syntax lets the next one run; an error or a postponement decides.
        let mut out = None;
        let el = self.rt.elab();
        let (lctx, transparency) = (el.m.lctx(), el.m.transparency());
        for &f in fs {
            let lstx = syntax::to_lean_owned(&mut self.rt.host, stx);
            // Lean's `elabUsingElabFnsAux` restores the term state with the metavariable context: the pending work of
            // the terms an elaborator elaborated before it declined is gone with their metavariables, and so are the
            // messages they logged and what they made of the universe names. An error keeps those.
            let term_state = boundary::NativeTermState::capture(self.rt.elab());
            let messages = self.rt.elab().messages.clone();
            let level_names = self.rt.elab().level_names.clone();
            let r = self.run_term(f, lstx, expected);
            if !r.as_ref().err().is_none_or(crate::meta::Ex::is_abort_tactic) {
                // Initializing the empty Lean context can fail before creating a version.
                if !self.rt.host.sync.versions.is_empty() {
                    state::restore_base(&mut self.rt);
                }
                term_state.swap(self.rt.elab());
                self.rt.elab().m.set_transparency(transparency);
            }
            // The local context is `TermElabM`'s reader: whatever the elaborator ran under (`withLocalDecl`), its
            // caller continues in its own.
            self.rt.elab().m.set_lctx(lctx);
            self.rt.host.sync.clear();
            match r {
                Err(ex) if ex.is_unsupported_syntax() => {
                    self.rt.elab().messages = messages;
                    self.rt.elab().level_names = level_names;
                    continue;
                }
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
        state::resume(&mut self.rt, outer);
        out
    }

    fn run_attribute(&mut self, decl: crate::name::Name, n: crate::name::Name, inst: &Stx) -> Result<Option<Vec<LeanRecord>>, String> {
        if let Some(e) = &self.rt.host.exts.states.module_error {
            return Err(e.clone());
        }
        let rt = &mut self.rt;
        let ln = syntax::lean_name_owned(&mut rt.host, n);
        // `attrInstance`: attrKind (`scoped`, `local` or none), then the attribute's syntax. `AttributeKind`:
        // global, local, scoped, an enumeration the IR passes unboxed.
        let kind: u8 = if inst.arg(0).has_atom("scoped") { 2 } else if inst.arg(0).has_atom("local") { 1 } else { 0 };
        let stx = syntax::to_lean_owned(&mut rt.host, &inst.arg(1));
        let ldecl = syntax::lean_name_owned(&mut rt.host, decl);
        // `applyAttributesCore`'s `withDeclName decl`: the declaration name generator of `decl`, which a
        // declaration's own attributes continue (`withDeclNameForAuxNaming` keeps an unchanged prefix's index).
        let el = rt.elab();
        let (base, idx, parents) = if el.aux_name_base == decl {
            (el.aux_name_base, el.aux_name_idx, el.aux_name_parents.clone())
        } else {
            (decl, 1, Vec::new())
        };
        let base = syntax::lean_name_owned(&mut rt.host, base);
        // Lean's `parentIdxs` lists the innermost first.
        let parents = Obj::list_of(parents.iter().rev().map(|&i| Obj::<lean_rt::view::Nat>::small(i)));
        self.run_lean_command(stx.clone(), |rt, spec| {
            lean_rt::calls::run_attribute(
                rt, spec, ln.clone(), ldecl.clone(), stx.clone(), kind.clone(), base.clone(),
                Obj::<lean_rt::view::Nat>::small(idx), parents.clone(), lean_rt::typed::Erased,
            )
        })
    }
}

/// Frozen per-command linter inputs captured while the command's declarations check asynchronously in the
/// background kernel worker, flushed once that kernel batch drains.
#[derive(Clone)]
pub(crate) struct PendingCommandLint {
    command: super::CommandState,
    frozen_env: Obj,
    pub(crate) info: CommandInfo,
    saved_options: options::SavedOptions,
    messages: super::log::MessageLog,
    task_logs: Vec<super::TaskLog>,
    decl_kernel: rustc_hash::FxHashMap<Name, super::DeclKernelPos>,
    pub(crate) frame: LintFrame,
    /// The messages that were rendered while the command ran, then the task messages that [`Elab::pending_messages`] rendered.
    rendered: Vec<std::rc::Rc<super::log::Message>>,
}

/// The native command inputs move into whichever runtime runs the linters.
/// The diagnostic handlers and task roots belong to that runtime.
#[derive(Clone)]
pub(crate) struct LintFrame {
    pub(crate) top_ref: crate::syntax::Syntax,
    goals_accomplished: Option<crate::syntax::Syntax>,
    command_pos: u32,
    command_scope: u64,
    quot: super::hygiene::SavedQuotScope,
    suppress_elab_errors: bool,
    output: Option<super::log::CommandOutput>,
    refused_exponents: Vec<crate::meta::SafeOpWarning>,
    linter_realized: rustc_hash::FxHashSet<Name>,
    branch_realized: rustc_hash::FxHashSet<Name>,
    command_aux_name_idx: usize,
    pub(crate) all: Vec<Name>,
    parser_view: Option<super::syntax_cmds::elab_host::ParserView>,
}

fn syntax_has_kind(stx: &crate::syntax::Syntax, kind: Name) -> bool {
    match &*stx.0 {
        crate::syntax::Node::Node(k, args) => *k == kind || args.iter().any(|a| syntax_has_kind(a, kind)),
        _ => false,
    }
}

fn has_stateful_linters<C: Core>(rt: &mut Rt<MetaHost<C>>) -> bool {
    let Some(f) = rt.find_str("Lean.Elab.Command.statefulLintersRef") else { return false };
    let Ok(r) = rt.call_objs(f, Vec::new()) else { return false };
    let Some(cell) = r.borrow().as_any_ref() else { return false };
    let arr = cell.get_owned();
    arr.borrow().as_array().is_some_and(|a| a.len() > 0)
}

pub(crate) use info::CommandInfo;

pub(crate) enum LintInput<'a> {
    Recorded(&'a crate::syntax::Syntax),
    Frozen(CommandInfo),
}

/// Only an inline command owns new module records. Preparing an asynchronous
/// lint fixes its effects even if the kernel finishes before it is enqueued.
#[derive(Clone, Copy, PartialEq, Eq)]
enum LintContext {
    Command,
    Prepared,
    Deferred,
}

/// The environment is fixed at the command boundary. Expanding the proof
/// holes and building a server snapshot wait for a request or a reference scan.
pub(crate) struct EditorInput {
    env: Obj,
    info: CommandInfo,
    end_pos: usize,
    messages: Vec<Obj>,
    report_messages: Vec<Obj>,
    ready: Option<Obj>,
}

impl EditorInput {
    pub(crate) fn replace_trees(&mut self, trees: Vec<crate::elab::info_tree::LeanTree>) {
        if !trees.is_empty() {
            self.info.replace_trees(trees);
            self.ready = None;
        }
    }

    /// The first messages, as many as `before` has of the command's own and of its report, become `now`.
    pub(crate) fn replace_messages(&mut self, before: [usize; 2], now: [Vec<Obj>; 2]) {
        let [own, report] = now;
        self.messages.splice(..before[0], own);
        self.report_messages.splice(..before[1], report);
        self.ready = None;
    }

    pub(crate) fn push_messages(&mut self, msgs: impl IntoIterator<Item = Obj>) {
        let before = self.messages.len();
        self.messages.extend(msgs);
        if self.messages.len() != before {
            self.ready = None;
        }
    }

    pub(crate) fn push_report_messages(&mut self, msgs: impl IntoIterator<Item = Obj>) {
        let before = self.report_messages.len();
        self.report_messages.extend(msgs);
        if self.report_messages.len() != before {
            self.ready = None;
        }
    }

    pub(crate) fn read<C: Core>(&mut self, e: &mut Elab<C>) -> Result<Obj, String> {
        if let Some(input) = &self.ready {
            return Ok(input.clone());
        }
        let mut meta = Meta::enter(e).ok_or("meta layer unavailable")?;
        let trees = info::cap_lsp_info_trees(&mut meta.rt, self.info.complete(), self.env.borrow())
            .map_err(|Trap(t)| t)?;
        let msg_refs: Vec<Ref<'_>> = self.messages.iter().map(Obj::borrow).collect();
        let report_refs: Vec<Ref<'_>> = self.report_messages.iter().map(Obj::borrow).collect();
        let input = lsp_server::mk_snap_input(
            &mut meta.rt,
            self.info.stx.borrow(),
            self.end_pos,
            self.env.borrow(),
            trees,
            &msg_refs,
            &report_refs,
        )?;
        self.ready = Some(input.clone());
        Ok(input)
    }
}

/// Reusable Meta-layer session for populating per-command semantic token caches without
/// re-entering the Meta layer on every snapshot.
pub(crate) struct SemanticTokenSession<'a, C: Core> {
    meta: lend::Entered<'a, C>,
}

impl<'a, C: Core> SemanticTokenSession<'a, C> {
    pub(crate) fn enter(e: &'a mut Elab<C>) -> Result<Self, String> {
        let meta = Meta::enter(e).ok_or_else(|| "meta layer unavailable".to_owned())?;
        Ok(Self { meta })
    }

    pub(crate) fn collect(
        &mut self,
        input: &EditorInput,
        lean_file_map: Ref<'_>,
    ) -> Result<Vec<RawSemanticToken>, String> {
        let trees = input.info.complete();
        semantic_tokens::collect_command_semantic_tokens(
            &mut self.meta.rt,
            lean_file_map,
            input.info.stx.borrow(),
            trees.borrow(),
        )
    }
}

impl<C: Core> Elab<C> {
    /// `Term.withoutModifyingElabMetaStateWithInfo`: discard temporary metavariables and term state
    /// on either outcome, keeping core effects such as messages, info trees and auxiliary declarations.
    pub(super) fn without_modifying_elab_meta_state_with_info<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let meta = self.m.save();
        let term = boundary::NativeTermState::capture(self);
        let levels = self.level_names.clone();
        let next = self.next_param_idx;
        let recs = self.let_recs_to_lift.len();
        let result = f(self);
        term.swap(self);
        self.level_names = levels;
        self.next_param_idx = next;
        self.let_recs_to_lift.truncate(recs);
        self.m.restore(meta);
        result
    }

    /// At the end of a command, before its records are the module's: the record layers its frames selected
    /// (`layers::restore_frame_selection`).
    pub(super) fn restore_frame_selection(&mut self) {
        let Some(mut meta) = Meta::enter(self) else { return };
        layers::restore_frame_selection(&mut meta.rt).expect("the frames' record layers are selected again");
    }

    /// Drop synchronous `addDecl` kernel-refusal tracking at the end of a top-level command.
    pub(super) fn clear_sync_kernel_refusals(&mut self) {
        let Some(mut meta) = Meta::enter(self) else { return };
        meta.rt.host.sync_kernel_refusals.clear();
        meta.rt.host.log_at_kernel_refusal = None;
        meta.rt.host.has_tag_depth = 0;
    }

    /// A native realization completed for Lean code adds its constants to the caller's environment together.
    pub(super) fn bind_native_realization(&mut self, made: &[Name]) {
        if made.is_empty() { return; }
        let Some(mut meta) = Meta::enter(self) else { return };
        if let Some(state) = meta.rt.host.core_state() {
            env::added_constants(&mut meta.rt, made, state.borrow()).expect("the running Core state takes the realization's constants");
        }
    }

    /// A native request found `n` made: the memoized realization that made it is replayed into the Lean environment
    /// the native elaborator works in, as Lean's `realizeConst` replays it into its caller's.
    pub(in crate::elab) fn replay_realization_of(&mut self, n: crate::name::Name) {
        let Some(made) = self.realization_of(n) else { return };
        let Some(mut meta) = Meta::enter(self) else { return };
        env::replayed_natively(&mut meta.rt, &made).expect("the running Core state takes the replayed constants");
    }

    /// Whether the Lean caller's current `Core.State` environment hides `n` (for example, after `SavedState.restore`
    /// rolled the caller's environment back past a realization that `hidden_constants` keeps visible in `self.m`),
    /// or a finished Lean frame rolled back and held `n` off the current native branch.
    pub(in crate::elab) fn core_env_hides(&mut self, n: crate::name::Name) -> bool {
        if !CORE_STATE_ACTIVE.with(std::cell::Cell::get) {
            return !self.command.held_realizations.is_empty()
                && self.command.held_realizations.contains_key(&n)
                && !self.branch_realized.contains(&n);
        }
        // A realization adopted from an imported module's hidden copy keeps that module in
        // `module_of`, so `is_imported_const` stays true even though this module bound it locally.
        // Read the active engine's `modules` (not `installed_modules()`), since forked engines
        // (`isolated_scope`, `with_command_context`) record adoptions in their own clone.
        let adopted = {
            let m = &*self.m.engine();
            m.modules.as_ref().is_some_and(|ms| m.loaded_copy(n).is_some_and(|i| ms.has_adopted(i)))
        };
        if (self.is_imported_const(n) && !adopted) || !Meta::<C>::loaded() {
            return false;
        }
        let Some(meta) = Meta::enter(self) else { return false };
        let rt = &meta.rt;
        let state = rt.host.core_state.borrow();
        let Some(state) = state.as_ref() else { return false };
        state.borrow().with_value(rt, |st| {
            env::off_branch(rt, env::Env::lean(st.env()), n)
        })
    }

    /// Lean's `compileDecls` on the definitions the command compiles (`compile_queue`), now in the environment: in a
    /// file build, which runs their code; a corpus run gates declarations without it.
    pub(super) fn lean_meta_compile(&mut self) -> R<()> {
        self.compile_queued(self.compile_queue.len())
    }

    /// Lean's `compileDecls` on the first `n` definitions of the compile queue, with the code generation hints applied
    /// so far.
    pub(super) fn compile_queued(&mut self, n: usize) -> R<()> {
        self.compile_groups(n, CompileAt::Use)
    }

    pub(super) fn compile_groups(&mut self, n: usize, at: CompileAt<'_>) -> R<()> {
        let rest = self.compile_queue.split_off(n);
        let mut groups = std::mem::replace(&mut self.compile_queue, rest);
        // Lean's `compileDecls` compiles nothing unless every name is in the environment (one an elaboration
        // attempt added and then rolled back is not).
        groups.retain(|group| group.names.iter().all(|&n| self.m.sees_name_in_view(n)));
        let mut inlines = std::mem::take(&mut self.inline_marks);
        inlines.retain(|&(n, _, _)| self.m.sees_name_in_view(n));
        let mut impls = std::mem::take(&mut self.implemented_by);
        impls.retain(|&(n, i)| self.m.sees_name_in_view(n) && self.m.sees_name_in_view(i));
        if !groups.iter().any(|g| g.realized_for.is_some()) {
            return self.compile_batch(&groups, &inlines, &impls, at);
        }
        // Declarations a realization queued (`realized_for.is_some()`) belong to that realization, not the enclosing
        // command (ideas/heartbeats.md, rule 5): compile them in order with realization heartbeat scoping while
        // keeping the command's own hints and declarations under the command's count.
        let mut hints = Some((inlines, impls));
        if groups.first().is_some_and(|g| g.realized_for.is_some())
            && hints.as_ref().is_some_and(|(i, m)| !i.is_empty() || !m.is_empty())
        {
            let (inlines, impls) = hints.take().unwrap();
            self.compile_batch(&[], &inlines, &impls, CompileAt::Use)?;
        }
        let mut i = 0;
        while i < groups.len() {
            let realized = groups[i].realized_for.is_some();
            let mut j = i + 1;
            while j < groups.len() && groups[j].realized_for.is_some() == realized {
                j += 1;
            }
            if realized {
                let hb = self.m.enter_realization_heartbeats();
                let r = self.compile_batch(&groups[i..j], &[], &[], CompileAt::Use);
                self.m.leave_realization_heartbeats(hb);
                r?;
            } else {
                let (inlines, impls) = hints.take().unwrap_or_default();
                self.compile_batch(&groups[i..j], &inlines, &impls, CompileAt::Use)?;
            }
            i = j;
        }
        if let Some((inlines, impls)) = hints {
            self.compile_batch(&[], &inlines, &impls, CompileAt::Use)?;
        }
        Ok(())
    }

    /// Compile a published declaration group before elaborating its dependents.
    pub(super) fn compile_published(&mut self, names: &[Name]) -> R<()> {
        let group = super::CompileGroup { names: names.to_vec(), errors: super::CompileErrors::Report, reference: self.reference.clone(), realized_for: None, generator: None };
        self.compile_batch(&[group], &[], &[], CompileAt::Use)
    }

    /// Compile the executable part of recursive recovery within its synchronous attempt.
    /// If the compiler declines it, the caller restores the clique and installs sorry bodies.
    pub(super) fn compile_recovery(&mut self, from: usize) -> R<()> {
        let groups = self.compile_queue.split_off(from);
        self.compile_batch(&groups, &[], &[], CompileAt::Recovery)
    }

    fn compile_batch(&mut self, groups: &[super::CompileGroup], inlines: &[(Name, u8, bool)], impls: &[(Name, Name)], at: CompileAt<'_>) -> R<()> {
        if (groups.is_empty() && inlines.is_empty() && impls.is_empty()) || !file_build() {
            return Ok(());
        }
        // A non-speculative group has passed addDecl. Its metadata is in force
        // inside compileDecls, even when compilation precedes the end of the command.
        if !matches!(at, CompileAt::Recovery) { self.publish_command_entries(); }
        let start = crate::instr::raw();
        let before = run_instructions::<C>();
        // Under `Elab.async`, `compileDecls` compiles in a snapshot task: its messages come after the command's own, and
        // the macro scopes it takes are the task's state (`wrapAsyncAsSnapshot`), not the command's.
        // `compileDecls` compiles `withoutExporting`.
        let r = self.with_exporting(false, |me| if me.m.opts().elab_async {
            me.with_scopes_restored(|me| me.in_task_log(|me| me.lean_meta_compile_go(groups, inlines, impls, at)))
        } else {
            me.lean_meta_compile_go(groups, inlines, impls, at)
        });
        let after = run_instructions::<C>();
        let elapsed = crate::instr::delta(crate::instr::raw(), start);
        let mut compile = COMPILE_INSTRUCTIONS.get();
        compile.total += elapsed;
        for i in 0..2 { compile.runs[i] += crate::instr::delta(after[i], before[i]); }
        COMPILE_INSTRUCTIONS.set(compile);
        r
    }

    fn lean_meta_compile_go(&mut self, groups: &[super::CompileGroup], inlines: &[(Name, u8, bool)], impls: &[(Name, Name)], at: CompileAt<'_>) -> R<()> {
        let publish = !groups.is_empty() && self.m.opts().elab_async;
        let Some(mut meta) = Meta::enter(self) else { return err("compileDecls without the meta layer") };
        let (inlines, impls, arr) = compile_arguments(&mut meta.rt, groups, inlines, impls);
        let f = if matches!(at, CompileAt::Recovery) {
            fun(&mut meta.rt, "Leap.compileRecoveryCommand._boxed")
        } else {
            meta.rt.host.fns.compile_command
        };
        let fixed = vec![inlines.erase(), impls.erase(), arr.erase()];
        let cmd = partial(&mut meta.rt, f, fixed).map_err(|Trap(t)| crate::meta::Ex::error(format!("compileDecls: {t}")))?;
        let mut status = compilation::Status::default();
        let r = compilation::run(&mut meta, cmd, &mut status, if publish { at } else { CompileAt::Use });
        drop(meta);
        match r {
            Ok(Some(recs)) => {
                self.take_records(recs)?;
                status.finish(self)
            }
            Ok(None) => err("compileDecls: unsupported syntax"),
            Err(m) => err(m),
        }
    }

    /// Whether `Lean.Compiler.LCNF.postponedCompileDeclsExt` was modified in the current module.
    pub(crate) fn has_postponed_compile_decls(&mut self) -> R<bool> {
        if !self.module_file || !self.meta_loaded() {
            return Ok(false);
        }
        let Some(mut meta) = Meta::enter(self) else { return Ok(false) };
        let r = env::has_modified_persistent_ext(&mut meta.rt, "Lean.Compiler.LCNF.postponedCompileDeclsExt");
        drop(meta);
        r.map_err(|Trap(t)| crate::meta::Ex::error(format!("postponedCompileDeclsExt: {t}")))
    }

    /// Compile any declarations postponed by `compiler.postponeCompile` in the current module
    /// (`Leap.resumePostponedCommand`), matching `leanir`'s compilation loop before exporting IR.
    pub(crate) fn lean_meta_resume_postponed_compile(&mut self) -> R<()> {
        let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
        let base_opts = options::lean_ir(&mut meta.rt)
            .map_err(|Trap(t)| crate::meta::Ex::error(format!("resumePostponedCommand: {t}")))?;
        let full_reset = options::postpone_compile_in(base_opts.borrow());
        let f = fun(&mut meta.rt, "Leap.resumePostponedCommand");
        let cmd = partial(&mut meta.rt, f, vec![base_opts.clone().erase()])
            .map_err(|Trap(t)| crate::meta::Ex::error(format!("resumePostponedCommand: {t}")))?;
        let self_env = if full_reset {
            let module = meta.rt.elab().module;
            Some(
                env::enter_lean_ir_self(&mut meta.rt, module)
                    .map_err(|Trap(t)| crate::meta::Ex::error(format!("resumePostponedCommand: {t}")))?,
            )
        } else {
            None
        };
        let mut threw = false;
        let r = meta.run_lean_command_impl(
            |rt| {
                let mut spec = frame::spec(rt, frame::FrameIn {
                    lctx: crate::meta::Ctx(0),
                    roots: &[],
                    ref_stx: Obj::<lean_rt::views::Syntax>::missing(),
                    command: true,
                })?.into_mut();
                if let Some(resume_env) = &self_env {
                    spec.set_env(resume_env.ref_handle().to_owned());
                }
                spec.set_opts(base_opts.clone());
                Ok(spec.into_obj())
            },
            |rt, spec| {
                let result = lean_rt::calls::run_compile_command(rt, spec, cmd.clone(), lean_rt::typed::Erased)?;
                let Some(pair) = result.borrow().ok() else { return Ok(result.rethrow()); };
                threw = pair.fst().unbox() != 0;
                Ok(Obj::<lean_rt::view::IoResult<CommandOut>>::ok(pair.snd().to_owned()))
            },
            |rt, before, after, parser| take_up_environment(rt, before, after, Some(parser)),
        );
        if full_reset {
            env::exit_lean_ir_self(&mut meta.rt);
        }
        drop(meta);
        match r {
            Ok(Some(recs)) => {
                self.take_records(recs)?;
                if threw {
                    self.publish_command_entries();
                    self.retain_meta_traces()?;
                    return Err(crate::meta::Ex::abort());
                }
                Ok(())
            }
            Ok(None) => err("resumePostponedCommand: unsupported syntax"),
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
            let args = Obj::array_of(levels.iter().map(|&l| handles::level(&mut rt.host, l)).collect::<Vec<_>>().into_iter());
            lean_rt::calls::inductive_universe_warning(rt, spec, args, lean_rt::typed::Erased)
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
            let cls = syntax::lean_name_owned(&mut rt.host, class);
            let out = lean_rt::calls::deriving_handlers_are_toolchain(rt, cls.borrow(), lean_rt::typed::Erased)?;
            Ok(io_value(rt, out, "Leap.derivingHandlersAreToolchain")?.borrow().obj_tag() != 0)
        })();
        drop(meta);
        r.map_err(|Trap(t)| crate::meta::Ex::error(format!("deriving handlers: {t}")))
    }

    /// Lean's deriving handlers for `class` on `types` (`applyDerivingHandlers`), run as a command on the meta layer:
    /// what they declare and the records of what they add are the module's.
    pub(crate) fn lean_meta_derive(&mut self, class: crate::name::Name, types: &[crate::name::Name]) -> R<()> {
        let deriving_ref = self.deriving_ref.clone();
        let before = self.aux_decls.len();
        let Some(mut meta) = Meta::enter(self) else { return err("deriving handlers without the meta layer") };
        let cls = syntax::lean_name_owned(&mut meta.rt.host, class);
        let ts: Vec<_> = types.iter().map(|&t| syntax::lean_name_owned(&mut meta.rt.host, t)).collect();
        let ts = Obj::array_of(ts.into_iter());
        let f = meta.rt.host.fns.deriving_command;
        let cmd = partial(&mut meta.rt, f, vec![cls.erase(), ts.erase()]).map_err(|Trap(t)| crate::meta::Ex::error(format!("deriving handlers: {t}")))?;
        // At the deriving clause's class (`applyDerivingHandlers`' `withRef`), which the handler's quotations take
        // their positions from.
        let reference = syntax::to_lean_owned(&mut meta.rt.host, &deriving_ref);
        let mut threw = false;
        let r = meta.run_lean_command(reference, |rt, spec| {
            let cmd = scopes::frame_elaborator(rt, cmd.clone())?;
            let result = lean_rt::calls::run_compile_command(rt, spec, cmd, lean_rt::typed::Erased)?;
            let Some(pair) = result.borrow().ok() else { return Ok(result.rethrow()); };
            threw = pair.fst().unbox() != 0;
            Ok(Obj::<lean_rt::view::IoResult<CommandOut>>::ok(pair.snd().to_owned()))
        });
        drop(meta);
        match r {
            Ok(Some(recs)) => {
                self.take_records(recs)?;
                self.commit_aux_since(before)?;
                if threw {
                    self.publish_command_entries();
                    self.retain_meta_traces()?;
                    return Err(crate::meta::Ex::abort());
                }
                Ok(())
            }
            Ok(None) => err("deriving handlers: unsupported syntax"),
            Err(m) => err(m),
        }
    }

    /// Lean's delta deriving of the classes `classes` (`derivingClass` syntax) for the definition `decl`, run on
    /// the meta layer: it is Lean's elaborator's.
    pub(crate) fn lean_meta_def_deriving(&mut self, decl: crate::name::Name, classes: &[crate::syntax::Syntax]) -> R<()> {
        let before = self.aux_decls.len();
        let Some(mut meta) = Meta::enter(self) else { return err("delta deriving without the meta layer") };
        let n = syntax::lean_name_owned(&mut meta.rt.host, decl);
        let source = meta.rt.host.source.clone();
        let cs: Vec<Obj> = classes.iter().map(|c| parser::encode_stx(&mut meta.rt.host, source.borrow(), &c.to_stx()).erase()).collect();
        let cs = Obj::array_of(cs.into_iter());
        let f = meta.rt.host.fns.def_deriving_command;
        let cmd = partial(&mut meta.rt, f, vec![n.erase(), cs.erase()]).map_err(|Trap(t)| crate::meta::Ex::error(format!("delta deriving: {t}")))?;
        let mut threw = false;
        let r = meta.run_lean_command(Obj::<lean_rt::views::Syntax>::missing(), |rt, spec| {
            let cmd = scopes::frame_elaborator(rt, cmd.clone())?;
            let result = lean_rt::calls::run_compile_command(rt, spec, cmd, lean_rt::typed::Erased)?;
            let Some(pair) = result.borrow().ok() else { return Ok(result.rethrow()); };
            threw = pair.fst().unbox() != 0;
            Ok(Obj::<lean_rt::view::IoResult<CommandOut>>::ok(pair.snd().to_owned()))
        });
        drop(meta);
        match r {
            Ok(Some(recs)) => {
                self.take_records(recs)?;
                self.commit_aux_since(before)?;
                if threw {
                    self.publish_command_entries();
                    self.retain_meta_traces()?;
                    return Err(crate::meta::Ex::abort());
                }
                Ok(())
            }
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
        let tr = |Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}"));
        let module = rt.elab().module;
        let env = env::environment(rt, module).map_err(tr)?;
        let opts = options::caller(rt).map_err(tr)?;
        let stx = syntax::to_lean_owned(&mut rt.host, header);
        drop(lean_rt::calls::run_header_checks(rt, env.ref_handle(), opts, stx, lean_rt::typed::Erased).map_err(tr)?);
        Ok(())
    }

    /// Whether the Lean meta runtime currently has pending cooperative tasks (which may have been spawned at
    /// elaboration depth 0 and must not be forced in a timing-dependent order across deferred linting).
    pub(crate) fn has_pending_lean_tasks(&self) -> bool {
        Meta::<C>::enter_alone().is_some_and(|m| m.rt.tasks.has_pending())
    }

    /// Run stock's command linters on the info trees collected by the file frontend.
    pub(crate) fn lean_meta_frontend_linters(&mut self, stx: &crate::syntax::Syntax) -> R<()> {
        let r = self.lint_frontend(LintInput::Recorded(stx)).map(|_| ());
        self.clear_linted_trees();
        r
    }

    /// The command's info trees, done with once its linters ran.
    pub(crate) fn clear_linted_trees(&mut self) {
        self.info.trees.clear();
        self.info.assignment.clear();
        self.info.lazy.clear();
        self.info.proof_epoch = None;
        if let Some(mut m) = Meta::<C>::enter_alone() {
            let host = &mut m.rt.host;
            host.exts.forget_tactics(&mut host.frozen_mctxs);
            m.rt.host.live_inst_cache = None;
            m.rt.host.direct_inst_cache.clear();
            crate::shared::clear_map(&mut m.rt.host.find_neg_cache);
        }
    }

    /// Freeze all references into the current declaration's scratch storage
    /// before the next command can reuse it.
    pub(crate) fn command_info(&mut self, stx: &crate::syntax::Syntax) -> R<Option<CommandInfo>> {
        // The frontend's trees stay the elaborator's; the conversion reads them while the elaborator is the runtime's.
        let (trees, holes) = (std::mem::take(&mut self.info.trees), std::mem::take(&mut self.info.assignment));
        let Some(mut meta) = Meta::enter(self) else {
            (self.info.trees, self.info.assignment) = (trees, holes);
            return Ok(None);
        };
        let prepared: Result<CommandInfo, String> = (|| {
            let prof_linters = meta.rt.profile.is_some() || meta.rt.categories.is_some();
            let timing = prof_linters.then(|| (crate::instr::count(), std::time::Instant::now()));
            // The proof trees of the command's asynchronous theorems are holes the linters fill (`substituteLazy`)
            // only when they wait for the command's tasks, as `elabAsync` leaves them.
            let mut lazy: Vec<_> = meta.rt.elab().info.lazy.iter().map(|b| (b.0.clone(), b.1.0.clone())).collect();
            let converted = info::convert_lazy(&mut meta.rt, &trees, &holes, &mut lazy);
            if let Some((start, started)) = timing {
                meta.rt.host.linter_instructions[0] += crate::instr::delta(crate::instr::count(), start);
                meta.rt.host.linter_time[0] += started.elapsed();
            }
            let el = meta.rt.elab();
            (el.info.trees, el.info.assignment) = (trees, holes);
            let trees = converted.map_err(|Trap(t)| format!("linter info trees: {t}"))?;
            Ok(CommandInfo::new(syntax::to_lean_cached(&mut meta.rt.host, stx), trees, lazy))
        })();
        drop(meta);
        match prepared {
            Ok(p) => Ok(Some(p)),
            Err(message) => err(message),
        }
    }

    pub(crate) fn lint_frontend(&mut self, input: LintInput<'_>) -> R<Option<CommandInfo>> {
        self.with_command_aux_names(|me| {
            let (mut info, context) = match input {
                LintInput::Recorded(stx) => (me.command_info(stx)?, LintContext::Command),
                LintInput::Frozen(info) => (Some(info), LintContext::Prepared),
            };
            if let Some(ref mut info) = info {
                let linted_trees = me.run_frontend_linters(info, context)?;
                if !linted_trees.is_empty() {
                    info.replace_trees(linted_trees);
                }
            }
            Ok(info)
        })
    }

    fn run_frontend_linters(&mut self, info: &CommandInfo, context: LintContext) -> R<Vec<crate::elab::info_tree::LeanTree>> {
        let stx = &info.stx;
        let in_place = self.lints_in_place();
        let trees_before = self.info.trees.len();
        let Some(mut meta) = Meta::enter(self) else { return Ok(Vec::new()) };
        let prof_linters = meta.rt.profile.is_some() || meta.rt.categories.is_some();
        let timing = prof_linters.then(|| (crate::instr::count(), std::time::Instant::now()));
        let result = (|| {
            let guarded = lean_rt::calls::guarded_command(&mut meta.rt, stx.clone()).map_err(|Trap(t)| t)?;
            if guarded {
                let rt = &mut meta.rt;
                let opts = options::caller(rt).map_err(|Trap(t)| t)?;
                let collected = lean_rt::calls::collect_guarded_command(rt, stx.clone(), opts, trace_classes(), lean_rt::typed::Erased)
                    .and_then(|r| io_value(rt, r, "the guarded command's syntax")).map_err(|Trap(t)| t)?;
                if collected.borrow().unbox() != 0 {
                    return Ok(Some(Vec::new()));
                }
            }
            let outer = (context != LintContext::Deferred).then(|| meta.rt.elab().begin_lint_realized());
            meta.rt.host.in_diagnostic_run += 1;
            let was_linting = meta.rt.io.set_linting(true);
            let r = meta.run_lean_command(stx.clone(), |rt, spec| {
                let (trees, lazy) = info.linter_input(in_place);
                lean_rt::calls::run_frontend_linters(rt, spec, stx.clone(), guarded, trees, lazy, lean_rt::typed::Erased)
            });
            meta.rt.io.set_linting(was_linting);
            meta.rt.host.in_diagnostic_run -= 1;
            if !matches!(r, Ok(Some(_))) {
                // A trap can leave the linters' snapshot tasks uncommitted.
                meta.rt.elab().messages.info_report = None;
            }
            if let Some(outer) = outer {
                meta.rt.elab().end_lint_realized(outer);
            }
            r
        })();
        if let Some((start, started)) = timing {
            meta.rt.host.linter_instructions[1] += crate::instr::delta(crate::instr::count(), start);
            meta.rt.host.linter_time[1] += started.elapsed();
        }
        drop(meta);
        let linted_trees: Vec<crate::elab::info_tree::LeanTree> = if self.info.trees.len() > trees_before {
            self.info
                .trees
                .drain(trees_before..)
                .filter_map(|t| match t {
                    crate::elab::info_tree::Tree::Lean(lt) => Some(lt),
                    _ => None,
                })
                .collect()
        } else {
            Vec::new()
        };
        match result {
            Ok(Some(records)) => {
                if context == LintContext::Command {
                    self.take_records(records)?;
                }
                Ok(linted_trees)
            }
            Ok(None) => err("unsupported frontend linter command"),
            Err(message) => err(message),
        }
    }

    /// Keep a command's linter inputs until its kernel checks have completed.
    pub(crate) fn capture_pending_lint(
        &mut self,
        top_ref: &crate::syntax::Syntax,
        all: Vec<Name>,
        info: CommandInfo,
    ) -> R<PendingCommandLint> {
        // Freezing the linter's inputs is task setup. Whether it is needed
        // depends on kernel completion and cannot affect later commands.
        let hb = self.m.enter_realization_heartbeats();
        let pending = self.freeze_lint_inputs(top_ref, all, info);
        self.m.leave_realization_heartbeats(hb);
        pending
    }

    /// The messages of the command that `pending` has, its own and its tasks', before its kernel checks and linters add theirs.
    pub(crate) fn pending_messages(&mut self, pending: &mut PendingCommandLint) -> R<[Vec<std::rc::Rc<super::log::Message>>; 2]> {
        let hb = self.m.enter_realization_heartbeats();
        self.rendered_early = std::mem::take(&mut pending.rendered);
        let messages = self.messages_so_far(&pending.messages, &pending.task_logs);
        self.rendered_early.clear();
        self.m.leave_realization_heartbeats(hb);
        let messages = messages?;
        pending.rendered = messages[1].clone();
        Ok(messages)
    }

    /// The lines of the errors among [`Self::pending_messages`].
    pub(crate) fn pending_errors(&mut self, pending: &mut PendingCommandLint) -> R<Vec<String>> {
        let failed = |log: &super::log::MessageLog| log.has_errors() || log.snapshot_tasks.as_ref().is_some_and(Self::finished_task_failed);
        if !failed(&pending.messages) && !pending.task_logs.iter().any(|t| failed(&t.log)) { return Ok(Vec::new()); }
        let messages = self.pending_messages(pending)?;
        Ok(messages.iter().flatten().filter(|m| m.severity == super::log::Severity::Error && !m.silent).map(|m| m.shown_line()).collect())
    }

    fn freeze_lint_inputs(&mut self, top_ref: &crate::syntax::Syntax, all: Vec<Name>, info: CommandInfo) -> R<PendingCommandLint> {
        self.finish_logged_tasks();
        self.freeze_diagnostics();
        let guard_kind = self.m.n("Lean.guardMsgsCmd");
        let is_guard = syntax_has_kind(top_ref, guard_kind);
        let module = self.module;
        let (frozen_env, has_stateful) = {
            let mut meta = Meta::enter(self).expect("prepared linters have an active Lean runtime");
            let has_stateful = !is_guard && has_stateful_linters(&mut meta.rt);
            let frozen = env::freeze_current(&mut meta.rt, module);
            drop(meta);
            let frozen = frozen.map_err(|Trap(t)| crate::meta::Ex::error(format!("freeze lint context: {t}")))?;
            (frozen, has_stateful)
        };
        self.clear_linted_trees();
        // Stock `runLintersAsync` (skipped on partial syntax under `suppressElabErrors`) and
        // `runStatefulLintersAsync` each advance the parent command's `auxDeclNGen` via `wrapAsync`
        // when spawning their linter task (both skipped for `#guard_msgs`).
        let command_aux_name_idx = self.with_command_aux_names(|me| {
            let idx = me.aux_name_idx;
            if !is_guard {
                me.aux_name_idx += usize::from(!me.suppress_elab_errors) + usize::from(has_stateful);
            }
            idx
        });
        self.hold_logged_cancel_tokens();
        let pending = PendingCommandLint {
            command: self.command.clone(),
            frozen_env,
            info,
            saved_options: options::SavedOptions::capture(),
            messages: std::mem::take(&mut self.messages),
            task_logs: std::mem::take(&mut self.task_logs),
            decl_kernel: {
                self.sorry_marker_decls.clear();
                self.task_had_err_or_sorry = false;
                std::mem::take(&mut self.decl_kernel)
            },
            frame: LintFrame {
                top_ref: top_ref.clone(),
                goals_accomplished: None,
                command_pos: self.command_pos,
                command_scope: self.command_scope,
                quot: super::hygiene::save_quot_scope(),
                suppress_elab_errors: self.suppress_elab_errors,
                output: self.take_command_output(),
                refused_exponents: self.m.take_refused_exponents(),
                linter_realized: self.take_lint_realized(),
                branch_realized: self.branch_realized.clone(),
                command_aux_name_idx,
                all,
                parser_view: self.parser_view.clone(),
            },
            rendered: std::mem::take(&mut self.rendered_early),
        };
        Ok(pending)
    }

    /// Run a deferred command's kernel refusal logging and frontend linters inside its frozen context,
    /// returning its finished command message log and any extra errors.
    pub(crate) fn run_deferred_lint(
        &mut self,
        pending: PendingCommandLint,
        refusals: Vec<crate::kernel::worker::Refusal>,
        log_lint_error: bool,
    ) -> R<(super::log::MessageLog, Vec<String>, Vec<crate::elab::info_tree::LeanTree>, usize)> {
        let PendingCommandLint {
            command, frozen_env, info, saved_options, messages, task_logs, decl_kernel,
            frame: LintFrame {
                top_ref, goals_accomplished, command_pos, command_scope, quot, suppress_elab_errors, output, refused_exponents,
                linter_realized, branch_realized, command_aux_name_idx, all: _, parser_view,
            },
            rendered,
        } = pending;
        let sync_msg_count = messages.iter().filter(|m| !m.reported).count();
        let hb = self.m.enter_realization_heartbeats();
        let res = (|| -> R<(super::log::MessageLog, Vec<String>, Vec<crate::elab::info_tree::LeanTree>, usize)> {
            let Some(mut meta) = Meta::enter(self) else {
                return Ok((messages, Vec::new(), Vec::new(), sync_msg_count));
            };
            let rt = &mut meta.rt;
            let setup_ref = top_ref.clone();
            let in_file = rt.elab().in_file;
            let inner = env::with_command_context(
                rt,
                frozen_env.borrow(),
                in_file,
                move |elab, outer| {
                    elab.command = command;
                    elab.file_text = outer.file_text.clone();
                    std::mem::swap(&mut elab.file_lines, &mut outer.file_lines);
                    std::mem::swap(&mut elab.project_options, &mut outer.project_options);
                    std::mem::swap(&mut elab.builtin_simprocs, &mut outer.builtin_simprocs);
                    std::mem::swap(&mut elab.extra_mod_uses_of, &mut outer.extra_mod_uses_of);
                    elab.command_pos = command_pos;
                    elab.command_scope = command_scope;
                    elab.suppress_elab_errors = suppress_elab_errors;
                    elab.messages = messages;
                    elab.task_logs = task_logs;
                    elab.rendered_early = rendered;
                    elab.message_form.clone_from(&outer.message_form);
                    elab.decl_kernel = decl_kernel;
                    elab.set_command_output(output);
                    elab.linter_realized = linter_realized;
                    elab.branch_realized = branch_realized;
                    elab.command_aux_name_idx = command_aux_name_idx;
                    elab.aux_name_idx = command_aux_name_idx;
                    elab.parser_view = parser_view;
                    elab.replace_ref(setup_ref);
                },
                move |rt| {
                    drop(state::initial(rt, &[])?);
                    let elab = rt.elab();
                    Ok(super::hygiene::with_quot_scope(quot, || {
                        saved_options.with(|| -> R<(super::log::MessageLog, Vec<String>, Vec<crate::elab::info_tree::LeanTree>, usize)> {
                            if refusals.is_empty() && let Some(reference) = goals_accomplished {
                                elab.log_goals_accomplished(&reference);
                            }
                            elab.prepare_async_linter_tasks(refusals)?;
                            let lint_res = elab.with_command_aux_names(|me| {
                                me.run_frontend_linters(&info, LintContext::Deferred)
                            });
                            let linted_trees = match lint_res {
                                Ok(ts) => ts,
                                Err(x) => {
                                    if log_lint_error {
                                        let _ = elab.with_ref(&top_ref, |e| e.log_command_exception(x));
                                        Vec::new()
                                    } else {
                                        return Err(x);
                                    }
                                }
                            };
                            let exp_res = elab.log_refused_exponents_list(refused_exponents);
                            let (msgs, mut extra_errors, ()) = elab.finish_command_log(|_| ());
                            if let Err(e) = exp_res {
                                extra_errors.push(format!("exponent warnings: {e:?}"));
                            }
                            Ok((msgs, extra_errors, linted_trees, sync_msg_count))
                        })
                    }))
                },
                |elab, outer| {
                    std::mem::swap(&mut elab.file_lines, &mut outer.file_lines);
                    std::mem::swap(&mut elab.project_options, &mut outer.project_options);
                    std::mem::swap(&mut elab.builtin_simprocs, &mut outer.builtin_simprocs);
                    std::mem::swap(&mut elab.extra_mod_uses_of, &mut outer.extra_mod_uses_of);
                },
            );
            drop(meta);
            match inner {
                Ok(r) => r,
                Err(Trap(t)) => err(format!("deferred lint: {t}")),
            }
        })();
        drop(frozen_env);
        if let Some(mut meta) = Meta::enter(self) {
            meta.rt.host.exts.collect_realizations();
        }
        self.m.leave_realization_heartbeats(hb);
        res
    }

    /// The header and commands that did not reach the linters also contribute
    /// syntax and an environment to the document.
    pub(crate) fn unlinted_info(
        &mut self,
        stx: &crate::syntax::Syntax,
        ts: &[crate::elab::info_tree::Tree],
    ) -> Option<CommandInfo> {
        let mut meta = Meta::enter(self)?;
        let trees = if ts.is_empty() { Vec::new() } else {
            info::convert(&mut meta.rt, ts, &Default::default()).ok()?
        };
        Some(CommandInfo::new(syntax::to_lean_cached(&mut meta.rt.host, stx), trees, Vec::new()))
    }

    pub(crate) fn editor_input(
        &mut self,
        info: CommandInfo,
        end_pos: usize,
        messages: Vec<Obj>,
        report_messages: Vec<Obj>,
    ) -> Option<EditorInput> {
        let mut meta = Meta::enter(self)?;
        let module = meta.rt.elab().module;
        let env = env::lsp_snapshot_environment(&mut meta.rt, module).ok()?.into_obj();
        Some(EditorInput { env, info, end_pos, messages, report_messages, ready: None })
    }

    /// The input of a header that failed: no syntax, and an environment of no imports.
    pub(crate) fn failed_header_input(&mut self, end_pos: usize) -> Result<EditorInput, String> {
        let mut meta = Meta::enter(self).ok_or("meta layer unavailable")?;
        let env = lsp_server::empty_environment(&mut meta.rt)?;
        let stx = syntax::to_lean_cached(&mut meta.rt.host, &crate::syntax::Syntax::missing());
        let info = CommandInfo::new(stx, Vec::new(), Vec::new());
        Ok(EditorInput { env, info, end_pos, messages: Vec::new(), report_messages: Vec::new(), ready: None })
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
        file_map: Ref<'_>,
        msg: &crate::elab::log::Message,
        start_byte: usize,
        end_byte: Option<usize>,
        has_widgets: bool,
    ) -> Result<lean_rt::obj::Obj, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        // Materialize a `Lean.Message`: Lean's own are written with their texts (`messages::render_texts`).
        let rt = &mut meta.rt;
        let opts = options::caller(rt).map_err(|Trap(t)| t)?;
        let (pos, sev) = (Obj::<lean_rt::view::Nat>::small(start_byte), Obj::<lean_rt::view::Nat>::small(msg.severity as usize));
        let stop = end_byte.map_or_else(Obj::none, |stop| Obj::some(Obj::<lean_rt::view::Nat>::small(stop)));
        let m = lean_rt::calls::native_text_message(rt, pos.borrow(), stop, sev.borrow(), Obj::string_of(msg.text()), opts.borrow(), lean_rt::typed::Erased)
            .map_err(|Trap(t)| t)?;
        let mut m = m.into_mut();
        if msg.silent {
            m.set_is_silent(true);
        }
        let m = m.into_obj();
        lsp_server::msg_to_interactive_diag(rt, file_map, m.borrow(), has_widgets)
    }

    /// The diagnostic of an error at `line` and `column` (as Lean counts them) of `file_map`'s text, which need not be the
    /// text that Lean code runs in.
    pub(crate) fn lean_meta_lsp_error_to_interactive_diag(
        &mut self,
        file_map: Ref<'_>,
        (line, column): (usize, usize),
        error: &str,
        has_widgets: bool,
    ) -> Result<lean_rt::obj::Obj, String> {
        use lean_rt::view::Nat;
        let mut meta = Meta::enter(self).ok_or("meta layer unavailable")?;
        let rt = &mut meta.rt;
        let opts = options::caller(rt).map_err(|Trap(t)| t)?;
        let (start, severity) = (Obj::<Nat>::small(0), Obj::<Nat>::small(super::log::Severity::Error as usize));
        let m = lean_rt::calls::native_text_message(rt, start.borrow(), Obj::none(), severity.borrow(), Obj::string_of(error), opts.borrow(), lean_rt::typed::Erased)
            .map_err(|Trap(t)| t)?;
        let mut m = m.into_mut();
        m.set_pos(Obj::<lean_rt::views::Position>::new(Obj::<Nat>::small(line), Obj::<Nat>::small(column)));
        m.set_keep_full_range(true);
        let m = m.into_obj();
        lsp_server::msg_to_interactive_diag(rt, file_map, m.borrow(), has_widgets)
    }

    pub(crate) fn lean_meta_lsp_mk_sticky_diag(
        &mut self,
        file_map: Ref<'_>,
        msg: &str,
    ) -> Result<lean_rt::obj::Obj, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::mk_sticky_diag(&mut meta.rt, file_map, msg)
    }

    pub(crate) fn lean_meta_lsp_prepare_cmd_snap(
        &mut self,
        file_map: Ref<'_>,
        snap: Ref<'_>,
    ) -> Result<lean_rt::obj::Obj, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::prepare_cmd_snap(&mut meta.rt, file_map, snap)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn lean_meta_lsp_build_document(
        &mut self,
        uri: &str,
        mod_name: &str,
        version: i64,
        file_map: Ref<'_>,
        header: Ref<'_>,
        snaps: &[Ref<'_>],
        diags: &[Ref<'_>],
        sticky_diags: &[Ref<'_>],
        is_complete: bool,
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
            is_complete,
        )
    }

    pub(crate) fn lean_meta_lsp_rpc_connect(&mut self, session_id: u64, init_params: Ref<'_>) -> Result<String, String> {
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

    pub(crate) fn lean_meta_lsp_hover(&mut self, doc: Ref<'_>, init_params: Ref<'_>, params_json: &str) -> Result<String, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::handle_hover(&mut meta.rt, doc, init_params, params_json)
    }

    pub(crate) fn lean_meta_lsp_definition(
        &mut self,
        doc: Ref<'_>,
        init_params: Ref<'_>,
        kind: usize,
        params_json: &str,
    ) -> Result<String, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::handle_definition(&mut meta.rt, doc, init_params, kind, params_json)
    }

    pub(crate) fn lean_meta_lsp_plain_goal(&mut self, doc: Ref<'_>, init_params: Ref<'_>, params_json: &str) -> Result<String, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::handle_plain_goal(&mut meta.rt, doc, init_params, params_json)
    }

    pub(crate) fn lean_meta_lsp_plain_term_goal(
        &mut self,
        doc: Ref<'_>,
        init_params: Ref<'_>,
        params_json: &str,
    ) -> Result<String, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::handle_plain_term_goal(&mut meta.rt, doc, init_params, params_json)
    }

    pub(crate) fn lean_meta_lsp_rpc_call(&mut self, doc: Ref<'_>, init_params: Ref<'_>, params_json: &str) -> Result<String, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::handle_rpc_call(&mut meta.rt, doc, init_params, params_json)
    }

    pub(crate) fn lean_meta_lsp_request(
        &mut self,
        fn_name: &str,
        doc: Ref<'_>,
        init_params: Ref<'_>,
        params_json: &str,
    ) -> Result<String, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::handle_json_request(&mut meta.rt, fn_name, doc, init_params, params_json)
    }

    pub(crate) fn lean_meta_lsp_init_inlay_hint_state(&mut self, first_after_edit: bool) -> Result<lean_rt::obj::Obj, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::init_inlay_hint_state(&mut meta.rt, first_after_edit)
    }

    pub(crate) fn lean_meta_lsp_inlay_hints_did_change(
        &mut self,
        uri: &str,
        mod_name: &str,
        version: i64,
        file_map: Ref<'_>,
        init_params: Ref<'_>,
        state: Ref<'_>,
        params_json: &str,
    ) -> Result<(lean_rt::obj::Obj, bool), String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::handle_inlay_hints_did_change(
            &mut meta.rt,
            uri,
            mod_name,
            version,
            file_map,
            init_params,
            state,
            params_json,
        )
    }

    pub(crate) fn lean_meta_lsp_inlay_hints_cancelled(
        &mut self,
        file_map: Ref<'_>,
        state: Ref<'_>,
    ) -> Result<String, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::handle_inlay_hints_cancelled(&mut meta.rt, file_map, state)
    }

    pub(crate) fn lean_meta_lsp_inlay_hints(
        &mut self,
        doc: Ref<'_>,
        init_params: Ref<'_>,
        state: Ref<'_>,
        params_json: &str,
        is_complete: bool,
    ) -> Result<(String, lean_rt::obj::Obj), String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::handle_inlay_hints(&mut meta.rt, doc, init_params, state, params_json, is_complete)
    }

    pub(crate) fn lean_meta_lsp_encode_snap_refs(&mut self, file_map: Ref<'_>, snap: Ref<'_>) -> Result<String, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::encode_snap_refs(&mut meta.rt, file_map, snap)
    }

    pub(crate) fn lean_meta_lsp_encode_direct_imports(&mut self, header: Ref<'_>) -> Result<String, String> {
        let Some(mut meta) = Meta::enter(self) else {
            return Err("meta layer unavailable".into());
        };
        lsp_server::encode_direct_imports(&mut meta.rt, header)
    }

    /// Freeze native trees and keep async proof bodies behind their holes in `info.lazy`.
    pub(crate) fn lean_meta_info_trees_lazy(&mut self, ts: &[crate::elab::info_tree::Tree], holes: &crate::elab::info_tree::InfoAssignment) -> Option<Result<Vec<crate::elab::info_tree::LeanTree>, String>> {
        let mut meta = Meta::enter(self)?;
        let mut lazy = Vec::new();
        let r = info::convert_lazy(&mut meta.rt, ts, holes, &mut lazy).map_err(|Trap(t)| format!("info trees: {t}"));
        meta.rt.elab().info.lazy.extend(lazy.into_iter().map(|(id, t)| crate::elab::info_tree::LazyBody(id, crate::elab::info_tree::LeanTree(t))));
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

    /// Fold scoped extension `ext_name`'s imported state through `layer` in the zygote, in the view of the current module
    /// ([`env::lifetimes::warm_scoped_prefix`]). A warm-up that fails leaves the prefix to the lanes' own folds, which
    /// meet its error where stock does.
    /// Every scoped extension's import setup, made once in the zygote for its lanes
    /// ([`env::lifetimes::warm_scoped_setups`]).
    pub(crate) fn lean_meta_warm_scoped_setups(&mut self) {
        let Some(mut meta) = Meta::enter(self) else { return };
        let r = env::lifetimes::warm_scoped_setups(&mut meta.rt);
        drop(meta);
        if let Err(Trap(t)) = r { eprintln!("the lanes' scoped extension setups: {t}"); }
    }

    pub(crate) fn lean_meta_warm_scoped_prefix(&mut self, ext_name: &str, layer: usize) {
        let Some(mut meta) = Meta::enter(self) else { return };
        let r = env::lifetimes::warm_scoped_prefix(&mut meta.rt, ext_name, layer);
        drop(meta);
        if let Err(Trap(t)) = r { eprintln!("the lanes' {ext_name} prefix: {t}"); }
    }

    /// Pre-decode a restored module's keyed declarations once in the zygote.
    pub(crate) fn lean_meta_warm_module_keyed_decodes(&mut self, module: &str) -> bool {
        let Some(mut meta) = Meta::enter(self) else { return false };
        env::lifetimes::warm_restored_keyed_decodes(&mut meta.rt, module).unwrap_or(false)
    }

    /// Pre-decode keyed declarations in dependency images visible in the current view.
    pub(crate) fn lean_meta_warm_image_keyed_decodes(&mut self) {
        let Some(mut meta) = Meta::enter(self) else { return };
        let _ = env::lifetimes::warm_image_keyed_decodes(&mut meta.rt);
    }

    /// Fold hot `source_map` extensions (`Lean.classExtension`, `Lean.Meta.Match.Extension.extension`) over the
    /// current dependency-image layer once in the zygote so lanes share them without CoW.
    pub(crate) fn lean_meta_warm_source_map_base(&mut self) {
        let Some(mut meta) = Meta::enter(self) else { return };
        let _ = env::lifetimes::warm_source_map_base(&mut meta.rt);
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
        use lean_rt::views::{Name as LeanName, ParserOLeanEntry};
        let h = &mut meta.rt.host;
        let arr: Vec<Obj<ForwardedParserEntry>> = entries.iter().map(|(e, scope)| {
            let entry = match e {
                Entry::Token(t) => Obj::<ParserOLeanEntry>::token(Obj::string_of(t)),
                Entry::Kind(k) => Obj::<ParserOLeanEntry>::kind(syntax::lean_name_owned(h, *k)),
                Entry::Category { cat, decl, behavior } =>
                    Obj::<ParserOLeanEntry>::category(syntax::lean_name_owned(h, *cat), syntax::lean_name_owned(h, *decl), *behavior as u8),
                Entry::Parser { cat, decl, prio } =>
                    Obj::<ParserOLeanEntry>::parser(
                        syntax::lean_name_owned(h, *cat),
                        syntax::lean_name_owned(h, *decl),
                        false,
                        Obj::<lean_rt::views::FirstTokens>::unknown(),
                        Obj::<lean_rt::view::Nat>::small(*prio as usize),
                    ),
            };
            let (k, ns) = match scope {
                Kind::Global => (0, Obj::<LeanName>::anonymous_impl()),
                Kind::Scoped(ns) => (1, syntax::lean_name_owned(h, *ns)),
                Kind::Local => (2, Obj::<LeanName>::anonymous_impl()),
            };
            Obj::pair(Obj::<lean_rt::view::Nat>::small(k), Obj::pair(ns, entry))
        }).collect();
        let arr = Obj::array_of(arr.into_iter());
        let f = meta.rt.host.fns.parser_entries_command;
        let cmd = partial(&mut meta.rt, f, vec![arr.erase()]).map_err(|Trap(t)| crate::meta::Ex::error(format!("parser entries: {t}")))?;
        let prev_fwd = std::mem::replace(&mut meta.rt.host.forwarding_parser_entries, true);
        let r = meta.run_lean_command(Obj::<lean_rt::views::Syntax>::missing(), |rt, spec| {
            lean_rt::calls::run_command(rt, spec, cmd.clone(), Obj::<lean_rt::views::Syntax>::missing(), lean_rt::typed::Erased)
        });
        meta.rt.host.forwarding_parser_entries = prev_fwd;
        drop(meta);
        match r {
            Ok(Some(recs)) => self.take_records(recs),
            Ok(None) => err("parser entries: unsupported syntax"),
            Err(m) => err(m),
        }
    }

    /// `elabCommandUsing` tries each entry once. Dependencies and the module come before native command
    /// elaborators, then the remaining core entries. Macro dispatch is complete before this step.
    fn try_command_elabs(&mut self, stx: &crate::parse::stx::Stx, core: bool) -> R<CommandStep> {
        let Some(k) = stx.node_kind() else { return Ok(CommandStep::Missing) };
        let Some(mut meta) = Meta::enter(self) else { return Ok(CommandStep::Missing) };
        let key = NameRef(syntax::lean_name_ref(&mut meta.rt.host, k));
        let es = if core { meta.core_imported(Table::Commands, key) } else { meta.imported(Table::Commands, key) };
        if es.is_empty() {
            return Ok(CommandStep::Missing);
        }
        if let Some(e) = &meta.rt.host.exts.states.module_error {
            return err(e.clone());
        }
        let kind = meta.rt.elab().m.st_ref().names.display(k);
        let before = meta.rt.elab().aux_decls.len();
        for f in es {
            // The source information spans the module's text, which `reprint` and `prettyPrint` read.
            let source = meta.rt.host.source.clone();
            let l = parser::encode_stx(&mut meta.rt.host, source.borrow(), stx);
            match meta.core_run(core, &kind, |meta| meta.run_command(f, l)) {
                Ok(Some(recs)) => {
                    drop(meta);
                    self.take_records(recs)?;
                    self.commit_aux_since(before)?;
                    return Ok(CommandStep::Ran);
                }
                Ok(None) => continue,
                Err(msg) => return err(msg),
            }
        }
        Ok(CommandStep::Declined)
    }

    pub(super) fn lean_meta_user_command(&mut self, stx: &crate::parse::stx::Stx) -> R<CommandStep> {
        self.try_command_elabs(stx, false)
    }

    /// Whether a dependency or the module has an elaborator or macro of its own for the end of input `stx`. It is then
    /// elaborated as any command; Lean's own `elabEoi` does nothing (`elab_eoi`).
    pub(crate) fn has_end_of_input_elaborator(&mut self, stx: &crate::parse::stx::Stx) -> bool {
        let Some(k) = stx.node_kind() else { return false };
        let declared = Meta::enter(self).is_some_and(|mut meta| {
            let key = NameRef(syntax::lean_name_ref(&mut meta.rt.host, k));
            !meta.imported(Table::Commands, key).is_empty()
        });
        declared || self.has_dependency_macro_of(&stx.to_syntax()) || !self.module_macros_for(k).is_empty()
    }

    pub(super) fn lean_meta_core_command(&mut self, stx: &crate::parse::stx::Stx) -> Option<R<()>> {
        match self.try_command_elabs(stx, true) {
            Ok(CommandStep::Missing) => None,
            Ok(CommandStep::Declined) => Some(self.unexpected_command_syntax(stx)),
            Ok(CommandStep::Ran) => Some(Ok(())),
            Err(e) => Some(Err(e)),
        }
    }

    pub(super) fn unexpected_command_syntax(&mut self, stx: &crate::parse::stx::Stx) -> R<()> {
        use crate::meta::msg_data::MsgData;
        self.throw_msg(crate::md!["unexpected syntax", MsgData::indent_d(MsgData::Syntax(stx.to_syntax()))])
    }

    /// Run an interpreted builtin command on the native environment and retain its extension entries.
    pub(super) fn lean_builtin_command(&mut self, decl: &str, label: &str, core_tactic: bool, stx: &crate::parse::stx::Stx) -> R<()> {
        let Some(mut meta) = Meta::enter(self) else { return err(format!("{label} needs the meta layer")) };
        let Some(f) = meta.rt.find_str(decl) else {
            return err(format!("meta layer: no IR for {decl}"));
        };
        let out = meta.core_run(core_tactic, label, |meta| {
            let source = meta.rt.host.source.clone();
            let l = parser::encode_stx(&mut meta.rt.host, source.borrow(), stx);
            meta.run_command(f, l)
        });
        drop(meta);
        match out {
            Ok(Some(recs)) => self.take_records(recs),
            Ok(None) => err(format!("unexpected syntax {label}")),
            Err(msg) => err(msg),
        }
    }

    /// Fast path for plain Markdown `moduleDoc` commands (`/-! ... -/`): adds the `ModuleDoc` directly to
    /// `moduleDocExt` without building a `Command.State` frame. Returns `Ok(false)` if Verso module docs are
    /// present so the caller falls back to `Lean.Elab.Command.elabModuleDoc` for its error path.
    pub(super) fn lean_meta_add_module_doc(&mut self, doc: &str, range: [u32; 6]) -> R<bool> {
        let Some(mut meta) = Meta::enter(self) else { return Ok(false) };
        let rt = &mut meta.rt;
        let Some(add_doc) = rt.find_str("Lean.addMainModuleDoc") else {
            return Ok(false);
        };
        let tr = |Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}"));
        let module_n = rt.elab().module;
        let env0 = env::environment(rt, module_n).map_err(tr)?;
        if env::may_have_verso_module_docs(rt).map_err(tr)? {
            let (Some(get_verso), Some(verso_empty)) = (
                rt.find_str("Lean.getMainVersoModuleDocs"),
                rt.find_str("Lean.VersoModuleDocs.isEmpty._boxed"),
            ) else {
                return Ok(false);
            };
            let verso = rt.call_objs(get_verso, vec![env0.ref_handle().to_owned()]).map_err(tr)?;
            let is_empty = rt.call_objs(verso_empty, vec![verso]).map_err(tr)?;
            if is_empty.borrow().unbox() == 0 {
                return Ok(false);
            }
        }
        let pos = Obj::ctor(0, [
            Obj::<lean_rt::view::Nat>::small(range[0] as usize).erase(),
            Obj::<lean_rt::view::Nat>::small(range[1] as usize).erase(),
        ], 0);
        let end_pos = Obj::ctor(0, [
            Obj::<lean_rt::view::Nat>::small(range[3] as usize).erase(),
            Obj::<lean_rt::view::Nat>::small(range[4] as usize).erase(),
        ], 0);
        let decl_range = Obj::ctor(0, [
            pos,
            Obj::<lean_rt::view::Nat>::small(range[2] as usize).erase(),
            end_pos,
            Obj::<lean_rt::view::Nat>::small(range[5] as usize).erase(),
        ], 0);
        let mod_doc = Obj::ctor(0, [Obj::<lean_rt::view::Str>::string_of(doc).erase(), decl_range], 0);
        let env1 = rt.call_objs(add_doc, vec![env0.ref_handle().to_owned(), mod_doc]).map_err(tr)?;
        let checked = env::Env::of(env1.borrow()).map_err(tr)?;
        let changed = env::changed_extensions(rt, env0.ref_handle(), checked).map_err(tr)?;
        let idxs: Vec<usize> = changed.into_iter().map(|(_, _, idx)| idx).collect();
        env::carry(rt, checked, &idxs).map_err(tr)?;
        env::carry_forwarded_header(rt, checked);
        drop(meta);
        Ok(true)
    }

    /// Like `lean_builtin_command`, converting `Syntax` through the cached top-level command syntax so the
    /// subsequent frontend linter pass reuses the same Lean syntax object.
    pub(super) fn lean_builtin_command_syntax(&mut self, decl: &str, label: &str, core_tactic: bool, stx: &crate::syntax::Syntax) -> R<()> {
        let Some(mut meta) = Meta::enter(self) else { return err(format!("{label} needs the meta layer")) };
        let Some(f) = meta.rt.find_str(decl) else {
            return err(format!("meta layer: no IR for {decl}"));
        };
        let out = meta.core_run(core_tactic, label, |meta| {
            let l = syntax::to_lean_cached(&mut meta.rt.host, stx);
            meta.run_command(f, l)
        });
        drop(meta);
        match out {
            Ok(Some(recs)) => self.take_records(recs),
            Ok(None) => err(format!("unexpected syntax {label}")),
            Err(msg) => err(msg),
        }
    }

    /// Elaborate a declaration's Verso doc comment (`Leap.runVersoDoc`) in the local context `lctx` captured before
    /// `addDecl`, matching Lean's `addPreDefDocs docCtx`.
    pub(super) fn lean_verso_doc(&mut self, lctx: crate::meta::Ctx, stx: &crate::syntax::Syntax) -> R<()> {
        let Some(mut meta) = Meta::enter(self) else { return err("addVersoDocString needs the meta layer") };
        let Some(f) = meta.rt.find_str("Leap.runVersoDoc") else {
            return err("meta layer: no IR for Leap.runVersoDoc");
        };
        let out = meta.core_run(false, "addVersoDocString", |meta| {
            let l = syntax::to_lean_cached(&mut meta.rt.host, stx);
            meta.run_lean_command_in(lctx, l.clone(), |rt, spec| {
                let out = rt.call_objs(f, vec![spec.erase(), l.clone().erase(), Obj::scalar(0)])?;
                out.downcast::<lean_rt::view::IoResult<CommandOut>>().map_err(lean_rt::interp::Trap)
            })
        });
        drop(meta);
        match out {
            Ok(Some(recs)) => self.take_records(recs),
            Ok(None) => err("unexpected syntax addVersoDocString"),
            Err(msg) => err(msg),
        }
    }

    /// The records a dependency's command or attribute made, taken up with the command's other records when it ends.
    fn take_records(&mut self, recs: Vec<LeanRecord>) -> R<()> {
        for r in recs {
            match r {
                LeanRecord::Entry { record, entries } => {
                    let rec = crate::record::Record::from_json(&mut self.m.st().names, &crate::json::J::parse(&record))
                        .map_err(|e| crate::meta::Ex::error(format!("meta layer: a record {record}: {e}")))?;
                    self.take_lean_structural_info(&rec, &entries)?;
                    if let Some(logged) = self.take_lean_record(rec, &entries) {
                        // Retaining the entries' terms reads this elaborator's store.
                        let mut meta = Meta::enter(self).expect("records come from the meta layer");
                        let cached = env::retain_record_entries(&mut meta.rt, &logged, entries);
                        drop(meta);
                        cached.map_err(|Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}")))?;
                    }
                }
                LeanRecord::DefaultInstances { view, carry } => {
                    self.m.set_default_instance_view(view);
                    if let Some((idx, state)) = carry {
                        let rev = record_revision();
                        let mut meta = Meta::enter(self).expect("records come from the meta layer");
                        let res = env::carry_extension_state_at_rev(&mut meta.rt, idx, state, rev);
                        drop(meta);
                        res.map_err(|Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}")))?;
                    }
                }
            }
        }
        Ok(())
    }

    /// The equation info of a function Lean code defined by structural recursion (`registerEqnsInfo`'s
    /// `Structural.eqnInfoExt` entry, which record `r` carries in `entries`), registered for the native equation
    /// generators as the native elaborator registers its own definitions': their equations split the pre-definition
    /// as Lean's `mkEqns` does.
    fn take_lean_structural_info(&mut self, r: &crate::record::Record, entries: &Obj<lean_rt::view::Array<Any>>) -> R<()> {
        use lean_rt::view::Prod;
        use lean_rt::views as lean;
        let crate::record::Record::StructuralRec { name, .. } = *r else { return Ok(()) };
        if self.m.structural_info(name).is_some() {
            return Ok(());
        }
        let bad = |e: String| crate::meta::Ex::error(format!("meta layer: {e}"));
        let mut meta = Meta::enter(self).ok_or_else(|| bad("equation info without the meta layer".into()))?;
        let h = &mut meta.rt.host;
        let mut found = None;
        for entry in entries.borrow().iter() {
            if name_string(entry.field(0).downcast::<lean_rt::views::Name>().map_err(bad)?) != "Lean.Elab.Structural.eqnInfoExt" {
                continue;
            }
            let e = entry.field(1).downcast::<Prod<lean::Name, lean::StructuralEqnInfo>>().map_err(bad)?;
            let (n, info) = stock::structural_eqn_entry(h, e, u32::MAX).map_err(bad)?;
            if n == name { found = Some(info); }
        }
        drop(meta);
        let Some(info) = found else {
            return err(format!("meta layer: the record of {} carries no Structural.eqnInfoExt entry", self.m.st_ref().names.display(name)));
        };
        self.m.register_structural_eqn(name, info);
        Ok(())
    }

    /// Take up record `r` of Lean code with its `RecordEntry`s `entries`: in force natively, and logged for the module
    /// states of the extensions that take the module's records (`env::catch_up`). The caller retains the
    /// payload on the returned journal entry. Other entries are already in the carried Lean state.
    pub(in crate::elab::lean_meta) fn take_lean_record(&mut self, r: crate::record::Record, entries: &Obj<lean_rt::view::Array<Any>>) -> Option<std::sync::Arc<Logged>> {
        if (self.async_proof.is_some() || !self.realizing.is_empty())
            && matches!(r, crate::record::Record::Tag(crate::record::Tag::Namespace, _))
        {
            return None;
        }
        let logged = (file_build() && !entries.borrow().is_empty())
            .then(|| push_record(self.m.st_ref().names.module_text(self.module), &r, self.effects.entries.layer));
        if self.realizing.is_empty() && let crate::record::Record::ExtraModUse { module, exported, meta } = r {
            self.command.mod_uses.record((module, exported, meta), self.async_proof, self.effects.entries.layer);
        }
        if let crate::record::Record::FunIndInfo { name, fun_name, ref level_mask, ref params } = r {
            self.record_fun_ind_info(name, fun_name, level_mask.clone(), params);
        }
        if !self.in_example && let crate::record::Record::Tag(crate::record::Tag::Namespace, n) = r {
            self.command.file_namespaces.insert(n, self.effects.entries.layer);
        }
        self.m.add_held_entry(&r);
        // An `example` discards its environment, the entries its Lean code's realizations made with it.
        if !self.in_example {
            self.effects.entries.push(r);
        }
        logged
    }

    /// Print a term for insertion into source, with metavariables delaborated as holes.
    pub(super) fn pretty_hint_term(&mut self, value: crate::expr::Expr) -> R<String> {
        self.pretty_term(lean_rt::calls::hint_term, value)
    }

    /// Lean's `ppExpr` followed by `Format.pretty`.
    pub(super) fn pretty_diagnostic_term(&mut self, value: crate::expr::Expr) -> R<String> {
        self.pretty_term(lean_rt::calls::diagnostic_term, value)
    }

    fn pretty_term(&mut self, renderer: TermRenderer<C>, value: crate::expr::Expr) -> R<String> {
        let lctx = self.m.lctx();
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("term rendering requires the Lean meta layer"))?;
        let r = meta.render_string(lctx, &[value], |rt, spec| {
            let value = handles::term(&mut rt.host, value);
            renderer(rt, spec, value, lean_rt::typed::Erased)
        });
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
            let mut enabled = true;
            for key in ["linter.all", option] {
                let name = rt.elab().m.n(key);
                let key = syntax::lean_name_owned(&mut rt.host, name);
                enabled = options::bool_in(opts.borrow(), key.borrow(), enabled);
            }
            enabled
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
        match ex.message() {
            Some(msg) => self.error_text(msg).to_owned(),
            None => format!("{ex:?}"),
        }
    }

    pub(super) fn bind_meta_message(&mut self, msg: &mut crate::meta::ErrMsg) -> R<()> {
        if let Some(data) = msg.structure().filter(|data| data.needs_reader()) {
            let reference = msg.reference().unwrap_or(self.get_ref()).clone();
            let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
            let rt = &mut meta.rt;
            let result = data.bind(rt, &reference);
            drop(meta);
            return result.map_err(|Trap(s)| crate::meta::Ex::error(s));
        }
        if msg.structure().is_none()
            && let Some(deferred) = msg.deferred()
            && (matches!(deferred, crate::meta::Msg::Throw { lean: crate::meta::LeanThrow::UnknownConstant(_), .. })
                || self.exporting())
        {
            let deferred = deferred.clone();
            let reference = msg.reference().cloned().unwrap_or_else(|| self.get_ref().clone());
            let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
            let rt = &mut meta.rt;
            let result = StructuredMessage::capture(rt, reference, messages::NativeAction::Throw(deferred));
            drop(meta);
            let data = result.map_err(|Trap(s)| crate::meta::Ex::error(s))?;
            msg.bind_structure(data);
        }
        Ok(())
    }

    pub(super) fn message_with_const(&mut self, before: impl Into<String>, name: crate::name::Name, after: impl Into<String>) -> crate::meta::ErrMsg {
        use crate::meta::msg_data::MsgData::{ConstName, Text};
        self.message_from_parts(vec![Text(before.into()), ConstName(name), Text(after.into())])
    }

    /// The message composed of `parts`.
    pub(crate) fn message_from_parts(&mut self, parts: Vec<crate::meta::msg_data::MsgData>) -> crate::meta::ErrMsg {
        self.msg(crate::meta::msg_data::MsgData::Compose(parts))
    }

    /// Whether error `msg`'s message has tag `tag` (`MessageData.hasTag`), read in Lean from its structure; a plain
    /// text has none.
    pub(crate) fn message_has_tag(&mut self, msg: &crate::meta::ErrMsg, tag: &str) -> crate::meta::R<bool> {
        let Some(mut meta) = Meta::enter(self) else { return Ok(false) };
        let rt = &mut meta.rt;
        let has_tag = (|| {
            let Some(data) = boundary::observed_structure(rt, msg)? else { return Ok(false) };
            let data = data.data(rt)?;
            lean_rt::calls::message_has_tag(rt, data, Obj::<lean_rt::views::Name>::of_str(tag))
        })();
        has_tag.map_err(crate::meta::Ex::trap)
    }

    /// Lean's throwError captures the diagnostic before speculative elaboration can restore its state.
    pub(crate) fn structured_message(&mut self, text: String, msg: crate::meta::Msg) -> crate::meta::ErrMsg {
        if let crate::meta::Msg::Throw { lean, args } = &msg
            && args.is_empty()
            && lean.context_free()
            && !self.exporting()
            && !matches!(lean, crate::meta::LeanThrow::UnknownConstant(_))
        {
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
        self.log_refused_exponents_list(refused)
    }

    pub(in crate::elab) fn log_refused_exponents_list(&mut self, refused: Vec<crate::meta::SafeOpWarning>) -> R<()> {
        if refused.is_empty() { return Ok(()); }
        let reference = self.get_ref().clone();
        let lctx = self.m.lctx();
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("exponent warnings require the Lean meta layer"))?;
        let rt = &mut meta.rt;
        let result = with_diagnostic_run(rt, |rt| refused.into_iter().try_for_each(|w| match w {
            crate::meta::SafeOpWarning::Exponent(n) => {
                let n = Obj::<lean_rt::view::Nat>::of_big(num_bigint::BigInt::from(n));
                messages::run_frame(rt, &reference, lctx, &[], |rt, spec| lean_rt::calls::native_exponent_warning(rt, spec, n, lean_rt::typed::Erased)).map(drop)
            }
            crate::meta::SafeOpWarning::ShiftLeft(a, n) => {
                let a = Obj::<lean_rt::view::Nat>::of_big(num_bigint::BigInt::from(a));
                let n = Obj::<lean_rt::view::Nat>::of_big(num_bigint::BigInt::from(n));
                messages::run_frame(rt, &reference, lctx, &[], |rt, spec| lean_rt::calls::native_shift_left_warning(rt, spec, a, n, lean_rt::typed::Erased)).map(drop)
            }
        }));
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
        self.emit_range(reference, start, Some(stop), severity, msg, linter, false)
    }

    /// Format the texts of the command's messages that have none yet (`messages::render_texts`).
    pub(crate) fn render_message_texts(&mut self) {
        if let Some(mut meta) = Meta::enter(self) {
            with_diagnostic_run(&mut meta.rt, messages::render_texts);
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
        keep_full_range: bool,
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
            let flags = super::log::MessageFlags { keep_full_range, ..Default::default() };
            self.messages.push(Message { line, column, end: None, name: None, kind: None, caption: None, severity, silent: false, flags, text: text.into(), interactive: Default::default(), lean: None, reported: false });
            return Ok(());
        };
        let rt = &mut meta.rt;
        let result = (|| {
            if let Some(data) = boundary::observed_structure(rt, &msg).map_err(crate::meta::Ex::trap)? {
                let lean = data.data(rt).map_err(crate::meta::Ex::trap)?;
                with_diagnostic_run(rt, |rt| messages::logging(rt, &data, |rt| messages::run_frame(rt, reference, lctx, &[], |rt, spec| {
                    let linter = match linter {
                        Some(n) => Obj::some(syntax::lean_name_owned(&mut rt.host, n)),
                        None => Obj::none(),
                    };
                    lean_rt::calls::native_structured_message(rt, spec, Obj::<lean_rt::view::Nat>::small(severity as usize), linter, lean, lean_rt::typed::Erased)
                })))?;
            } else {
                let logged = (|| {
                    let opts = options::caller(rt)?;
                    let text = Obj::string_of(msg.formatted().expect("a message without structure is native"));
                    let (pos, sev) = (Obj::<lean_rt::view::Nat>::small(start as usize), Obj::<lean_rt::view::Nat>::small(severity as usize));
                    let stop = stop.map_or_else(Obj::none, |p| Obj::some(Obj::<lean_rt::view::Nat>::small(p as usize)));
                    let m = lean_rt::calls::native_text_message(rt, pos.borrow(), stop, sev.borrow(), text, opts.borrow(), lean_rt::typed::Erased)?;
                    let m = if keep_full_range {
                        let mut m = m.into_mut();
                        m.set_keep_full_range(true);
                        m.into_obj()
                    } else {
                        m
                    };
                    messages::append(rt, m.borrow())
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
            let opts = options::caller(rt)?;
            let (pos, sev) = (Obj::<lean_rt::view::Nat>::small(start as usize), Obj::<lean_rt::view::Nat>::small(severity as usize));
            let stop = Obj::some(Obj::<lean_rt::view::Nat>::small(stop as usize));
            let m = lean_rt::calls::native_text_message(rt, pos.borrow(), stop, sev.borrow(), Obj::string_of(text), opts.borrow(), lean_rt::typed::Erased)?;
            // The message's data as `MessageData.tagged tag_name data`, and the message silent.
            let mut m = m.into_mut();
            m.update_data(|data| Obj::<lean_rt::views::MessageData>::tagged(Obj::<lean_rt::views::Name>::of_str(tag_name), data));
            m.set_is_silent(true);
            messages::append(rt, m.into_obj().borrow())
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
            let original = syntax::to_lean_owned(&mut rt.host, original);
            let replacement = syntax::to_lean_owned(&mut rt.host, replacement);
            lean_rt::calls::native_tactic_suggestion(rt, spec, original, replacement, lean_rt::typed::Erased)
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
            let original = syntax::to_lean_owned(&mut rt.host, &original);
            let replacement = handles::term(&mut rt.host, replacement);
            lean_rt::calls::native_term_suggestion(rt, spec, original, replacement, lean_rt::typed::Erased)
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
            let id = handles::mvar_name(&mut rt.host, goal);
            lean_rt::calls::search_library_for_term(rt, spec, id, lean_rt::typed::Erased)
        })?;
        Ok(value.borrow().get().map(|found| found.obj_tag() != 0))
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
            let pre_ref = syntax::to_lean_owned(&mut rt.host, pre_ref);
            let by_q = match by_q {
                Some(r) => Obj::some(syntax::to_lean_owned(&mut rt.host, r)),
                None => Obj::none(),
            };
            let value = handles::term(&mut rt.host, value);
            let fn_ = handles::term(&mut rt.host, fn_);
            let rec_arg = match rec_arg {
                Some(i) => Obj::some(Obj::<lean_rt::view::Nat>::small(i)),
                None => Obj::none(),
            };
            lean_rt::calls::report_termination_measure(rt, spec, pre_ref, by_q, value, fn_, rec_arg, Obj::<lean_rt::view::Nat>::small(extra_params), lean_rt::typed::Erased)
        });
        drop(meta);
        result.map(drop)
    }

    /// Run a registered configuration elaborator in the calling tactic context.
    fn eval_tactic_config<T>(&mut self, cfg: &Stx, goals: &[u32], elaborator: TacticConfig<C, T>) -> R<Obj<T>> {
        let roots: Vec<_> = goals.iter().map(|&g| self.m.st().mvar(g)).collect();
        let recover = self.tactic_recover;
        let lctx = self.m.lctx();
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("tactic configuration requires the Lean meta layer"))?;
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, cfg, lctx, &roots, |rt, spec| {
            let cfg = syntax::to_lean_owned(&mut rt.host, cfg);
            let goals = lean_goals(&mut rt.host, goals);
            elaborator(rt, spec, cfg, goals, recover, lean_rt::typed::Erased)
        });
        drop(meta);
        result
    }

    pub(super) fn constructor_first(&mut self, cfg: &Stx, goals: &[u32]) -> R<bool> {
        if cfg.kind() == self.k.opt_config && cfg.arg(0).kind() == self.k.null && cfg.arg(0).nargs() == 0 {
            return Ok(false);
        }
        let value = self.eval_tactic_config(cfg, goals, lean_rt::calls::constructor_first)?;
        Ok(value.borrow().obj_tag() != 0)
    }

    pub(super) fn decide_config(&mut self, cfg: &Stx, goals: &[u32], native: bool) -> R<super::tactic_basic::DecideConfig> {
        use super::tactic_basic::DecideConfig;
        if cfg.kind() == self.k.opt_config && cfg.arg(0).kind() == self.k.null && cfg.arg(0).nargs() == 0 {
            return Ok(DecideConfig::default());
        }
        let elaborator = if native { lean_rt::calls::native_decide_config } else { lean_rt::calls::decide_config };
        let value = self.eval_tactic_config(cfg, goals, elaborator)?;
        let (value, rest) = (value.borrow(), value.borrow().snd());
        Ok(DecideConfig { kernel: value.fst().obj_tag() != 0, native: rest.fst().obj_tag() != 0, revert: rest.snd().obj_tag() != 0 })
    }

    pub(super) fn native_decide_proof(&mut self, name: Name, target: crate::expr::Expr, dec: crate::expr::Expr) -> R<crate::expr::Expr> {
        let reference = self.get_ref().clone();
        let lctx = self.m.lctx();
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("native decision requires the Lean meta layer"))?;
        let rt = &mut meta.rt;
        let value = messages::run_frame(rt, &reference, lctx, &[target, dec], |rt, spec| {
            let name = syntax::lean_name_owned(&mut rt.host, name);
            let target = handles::term(&mut rt.host, target);
            let dec = handles::term(&mut rt.host, dec);
            lean_rt::calls::native_decide_proof(rt, spec, name, target, dec, lean_rt::typed::Erased)
        })?;
        handles::to_expr(&mut rt.host, lctx, value.borrow().erase()).map_err(crate::meta::Ex::trap)
    }

    pub(super) fn omega_config(&mut self, cfg: &Stx, goals: &[u32]) -> R<super::omega_tac::OmegaConfig> {
        use super::omega_tac::OmegaConfig;
        if cfg.nargs() == 0 || (cfg.kind() == self.k.opt_config && cfg.arg(0).kind() == self.k.null && cfg.arg(0).nargs() == 0) {
            return Ok(OmegaConfig::default());
        }
        let value = self.eval_tactic_config(cfg, goals, lean_rt::calls::omega_config)?;
        let value = value.borrow();
        let (tail, last) = (value.snd(), value.snd().snd());
        Ok(OmegaConfig {
            split_disjunctions: value.fst().obj_tag() != 0,
            split_nat_sub: tail.fst().obj_tag() != 0,
            split_nat_abs: last.fst().obj_tag() != 0,
            split_min_max: last.snd().obj_tag() != 0,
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
        use lean_rt::views::{MetaOccurrencesView as Occ, MetaTransparencyModeView as M};
        let value = self.eval_tactic_config(cfg, goals, lean_rt::calls::rewrite_config)?;
        let value = value.borrow();
        let transparency = match value.fst().view() {
            M::All => T::All, M::Default => T::Default, M::Reducible => T::Reducible,
            M::Instances => T::Instances, M::None => T::None, M::Implicit => T::Implicit,
        };
        let offset_constraints = value.snd().fst().obj_tag() != 0;
        let indices = |l: Ref<'_, lean_rt::view::List<lean_rt::view::Nat>>| l.iter().filter_map(|i| i.to_machine::<u64>()).collect();
        let occurrences = match value.snd().snd().view() {
            Occ::All => Occurrences::All,
            Occ::Pos(p) => Occurrences::Pos(indices(p.idxs())),
            Occ::Neg(n) => Occurrences::Neg(indices(n.idxs())),
        };
        Ok(RewriteConfig { transparency, offset_constraints, occurrences })
    }

    /// Diagnostic goal rendering through the same Lean printer as unsolved-goal messages.
    pub(super) fn instance_diagnostic(&mut self, diagnostic: super::instances::InstanceDiagnostic) -> R<String> {
        use super::instances::InstanceDiagnostic as D;
        let lctx = self.m.lctx();
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("instance diagnostics require the Lean meta layer"))?;
        let roots = diagnostic.roots();
        let result = meta.render_string(lctx, &roots, |rt, spec| {
            let host = &mut rt.host;
            fn terms<C: Core>(h: &mut MetaHost<C>, xs: &[crate::expr::Expr]) -> Obj {
                Obj::array_of(xs.iter().map(|&x| handles::expr(h, x)).collect::<Vec<_>>().into_iter()).erase()
            }
            let indices = |xs: &[u32]| Obj::array_of(xs.iter().map(|&x| Obj::<lean_rt::view::Nat>::small(x as usize))).erase();
            let problem = match diagnostic {
                D::NonClass(inst, target) => Obj::ctor(0, [syntax::lean_name_owned(host, inst).erase(), handles::expr(host, target).erase()], 0),
                D::Impossible(pos, args) => Obj::ctor(1, [indices(&pos), terms(host, &args)], 0),
                D::Stuck(inst, ty, args) => Obj::ctor(2, [syntax::lean_name_owned(host, inst).erase(), handles::expr(host, ty).erase(), terms(host, &args)], 0),
                D::OutParams(target) => Obj::ctor(3, [handles::expr(host, target).erase()], 0),
                D::SynthOrder(inst, order, tys) => Obj::ctor(4, [syntax::lean_name_owned(host, inst).erase(), indices(&order), terms(host, &tys)], 0),
            };
            lean_rt::calls::instance_diagnostic(rt, spec, problem, lean_rt::typed::Erased)
        });
        drop(meta);
        result.map_err(|e| crate::meta::Ex::error(e))
    }

    /// Render the tactic dump's textual goals with Lean's standard delaborator.
    pub(crate) fn diagnostic_goals(&mut self, goals: &[u32]) -> Result<String, String> {
        let lctx = self.m.mdecl(goals[0]).lctx;
        let roots: Vec<_> = goals.iter().map(|&goal| self.m.st().mvar(goal)).collect();
        let mut meta = Meta::enter(self).ok_or("goal rendering requires the Lean meta layer")?;
        meta.render_string(lctx, &roots, |rt, spec| {
            let goals = lean_goals(&mut rt.host, goals);
            lean_rt::calls::diagnostic_goals_message(rt, spec, goals, lean_rt::typed::Erased)
        })
    }

    /// The exception Lean's synchronous `addDecl` raises for a kernel refusal.
    pub(super) fn kernel_refusal_exception(&mut self, report: &crate::core::KernelReport) -> R<crate::meta::Ex> {
        use crate::meta::Ex;

        let mut meta = Meta::enter(self).ok_or_else(|| Ex::error("kernel exception rendering requires the Lean meta layer"))?;
        let rt = &mut meta.rt;
        let options = options::caller(rt).map_err(Ex::trap)?;
        let error = kernel_exception::kernel_result::<_, Any>(rt, Some(report), "", options.borrow()).map_err(Ex::trap)?;
        frame::exception(rt, error.borrow().error().expect("kernel error")).map_err(Ex::trap)
    }

    pub(super) fn simp_loop_linter_enabled(&mut self) -> R<bool> {
        let module = self.module;
        let Some(mut meta) = Meta::enter(self) else { return Ok(false) };
        let rt = &mut meta.rt;
        let result = (|| {
            let env = env::environment(rt, module)?;
            let opts = options::caller(rt)?;
            let out = lean_rt::calls::simp_loop_linter_enabled(rt, env.into_obj(), opts, lean_rt::typed::Erased)?;
            Ok(io_value(rt, out, "loopingSimpArgs linter option")?.borrow().obj_tag() != 0)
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
            let theorem = native_origin(rt, origin);
            let others = used.iter().filter(|o| o.id() != origin.id()).map(|o| native_origin(rt, o)).collect::<Vec<_>>();
            let others = Obj::array_of(others.into_iter());
            let message = Obj::string_of(&messages::ex_text(rt, &exception));
            lean_rt::calls::warn_native_simp_loop(rt, spec, theorem, others, message, forced, lean_rt::typed::Erased)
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
                let v: Vec<_> = c.values().map(|(o, n)| Obj::pair(native_origin(rt, o), Obj::<lean_rt::view::Nat>::small(*n as usize))).collect();
                Obj::array_of(v.into_iter())
            };
            let used = counts(rt, &diag.used);
            let tried = counts(rt, &diag.tried);
            let congr: Vec<_> = diag.congr.iter()
                .map(|(&n, &k)| Obj::pair(syntax::lean_name_owned(&mut rt.host, n), Obj::<lean_rt::view::Nat>::small(k as usize))).collect();
            let congr = Obj::array_of(congr.into_iter());
            // SAFETY: `bad_key_entries` gives the `Array (Origin × Array DiscrTree.Key × Expr)`, owned.
            let bad = simp::bad_key_entries(rt, diag, native_origin);
            lean_rt::calls::report_simp_diag(rt, spec, used.borrow(), tried.borrow(), congr.borrow(), bad.borrow(), lean_rt::typed::Erased)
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
            let app = match app {
                Some(e) => Obj::some(handles::term(&mut rt.host, e)),
                None => Obj::none(),
            };
            let extra = match extra {
                Some(extra) => Obj::some(boundary::native_msg(rt, extra)?),
                None => Obj::none(),
            };
            let goal = handles::mvar_name(&mut rt.host, goal);
            lean_rt::calls::log_unassigned_m_var(rt, spec, Obj::string_of(lead), goal, app, extra, lean_rt::typed::Erased)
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
            let data = match data {
                Some(data) => Obj::some(boundary::native_msg(rt, data)?),
                None => Obj::none(),
            };
            let e = handles::term(&mut rt.host, expr);
            lean_rt::calls::log_unassigned_levels(rt, spec, data, e, lean_rt::typed::Erased)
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
        if let Some(e) = &meta.rt.host.exts.states.module_error {
            return err(e.clone());
        }
        let rt = &mut meta.rt;
        let la = syntax::lean_name_owned(&mut rt.host, attr);
        let ld = syntax::lean_name_owned(&mut rt.host, decl);
        let s = syntax::to_lean_owned(&mut rt.host, stx);
        let ran = meta.run_lean_command(s.clone(), |rt, spec| {
            lean_rt::calls::run_erase_attribute(rt, spec, la.clone(), ld.clone(), s.clone(), lean_rt::typed::Erased)
        });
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

    /// `cbv`'s attribute data in the current module's environment as Lean code sees it (`Leap.cbvData`).
    pub(crate) fn lean_meta_cbv_data(&mut self) -> R<super::cbv::CbvData> {
        let Some(mut meta) = Meta::enter(self) else { return err("cbv needs the meta layer") };
        let rt = &mut meta.rt;
        let r = (|| {
            let module = rt.elab().module;
            let env = env::environment(rt, module)?;
            let out = lean_rt::calls::cbv_data(rt, env.into_obj())?;
            let data = out.borrow();
            let mut d = super::cbv::CbvData::default();
            for n in data.fst().iter() {
                d.opaque.insert(syntax::native_name_ref(&mut rt.host, n));
            }
            for e in data.snd().fst().iter() {
                let f = syntax::native_name_ref(&mut rt.host, e.fst());
                let thms = e.snd().iter().map(|t| syntax::native_name_ref(&mut rt.host, t)).collect();
                d.eval.insert(f, thms);
            }
            for p in data.snd().snd().iter() {
                let n = syntax::native_name_ref(&mut rt.host, p.fst());
                let phase = p.snd().fst().to_machine::<usize>().and_then(|i| d.trees.get_mut(i))
                    .ok_or_else(|| Trap("invalid cbv simproc phase".into()))?;
                let keys = p.snd().snd().iter().map(|k| simp::local_key(rt, k)).collect::<Result<Vec<_>, _>>().map_err(Trap)?;
                phase.insert(&keys, d.procs.len() as u32);
                d.procs.push(n);
            }
            Ok::<_, Trap>(d)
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
        if let Some(state) = rt.host.core_state() {
            env::added_constants(rt, &[n], state.borrow()).expect("the running Core state takes the constant");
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
    pub(crate) fn lean_meta_scope(&mut self, op: ScopeOp) -> R<()> {
        #[cfg(test)]
        if FAIL_SCOPE_OP.with(|f| f.get().is_some_and(|pred| pred(op))) {
            return err("injected scope op failure");
        }
        if !file_build() {
            return Ok(());
        }
        let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
        let result = env::scope_op(&mut meta.rt, op);
        drop(meta);
        result.or_else(|Trap(t)| err(format!("scope op: {t}")))
    }

    /// Apply pending scope changes to `macroAttribute` when already materialized so `open` and
    /// `namespace` pay for their own scoped macro activations instead of deferring them to the
    /// next command that checks for macros.
    pub(crate) fn lean_meta_sync_macro_scopes(&mut self) {
        if !file_build() {
            return;
        }
        let Some(mut meta) = Meta::enter(self) else { return };
        let Some(ext) = meta.rt.host.macro_extension.clone() else { return };
        let rt = &mut meta.rt;
        let module = rt.elab().module;
        let _ = env::environment(rt, module)
            .and_then(|e| env::built_state(rt, ext.ref_handle(), env::Env::of(e.ref_handle())?));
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

    /// The first term of `c` the kernel refuses unchecked, its type and then its value.
    pub(super) fn decl_open_term(&self, c: &crate::env::Const) -> Option<OpenTerm> {
        let st = self.m.st_ref();
        [Some(c.ty), c.eager_value()].into_iter().enumerate().find_map(|(i, e)| {
            let e = e?;
            let mvars = st.ex.has_any_mvar(e);
            (mvars || st.has_fvar(e)).then_some(OpenTerm { mvars, value: i == 1 })
        })
    }

    /// The text of the kernel's refusal of the declaration `name` for its term `open`, from its preliminary constant.
    pub(super) fn open_term_refusal(&mut self, name: crate::name::Name, open: OpenTerm, preliminary: &env::State) -> R<String> {
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("kernel refusal without the meta layer"))?;
        let rt = &mut meta.rt;
        let opts = options::caller(rt).map_err(crate::meta::Ex::trap)?;
        // A `ConstantInfo` of a `ConstantVal`, which ends with the type, and the value.
        let info = preliminary.ref_handle().field(0);
        let term = if open.value { info.field(1) } else { info.field(0).field(2) };
        let term = term.to_owned().downcast::<lean_rt::views::Expr>().map_err(|e| crate::meta::Ex::trap(Trap(e)))?;
        kernel_exception::decl_term_text(rt, open.kind(), name, term, opts.borrow()).map_err(crate::meta::Ex::trap)
    }

    /// Reject a declaration carrying metavariables or free variables before sending it to the kernel,
    /// matching stock Lean's `declHasMVars` / `declHasFVars` kernel exceptions.
    pub(super) fn native_decl_open_refusal(&mut self, c: &crate::env::Const) -> R<Option<crate::meta::Ex>> {
        let Some(open) = self.decl_open_term(c) else { return Ok(None) };
        if let Some(mut meta) = Meta::enter(self) {
            let rt = &mut meta.rt;
            let opts = options::caller(rt).map_err(crate::meta::Ex::trap)?;
            let term = if open.value { c.eager_value().expect("an open value") } else { c.ty };
            let term = handles::term(&mut rt.host, term);
            let text = kernel_exception::decl_term_text(rt, open.kind(), c.name, term, opts.borrow()).map_err(crate::meta::Ex::trap)?;
            return Ok(Some(crate::meta::Ex::error(format!("(kernel) {text}"))));
        }
        let name = self.m.st_ref().names.display(c.name);
        let variables = if open.mvars { "metavariables" } else { "free variables" };
        Ok(Some(crate::meta::Ex::error(format!("(kernel) declaration has {variables} '{name}'"))))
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

    pub(super) fn publish_lean_const(
        &mut self, c: crate::env::Const, export: crate::modules::Exported, limit: crate::kernel::worker::CheckLimit,
    ) -> R<()> {
        self.publish_lean_const_inner(c, export, limit, None)
    }

    pub(super) fn publish_lean_const_held(
        &mut self, c: crate::env::Const, export: crate::modules::Exported,
        limit: crate::kernel::worker::CheckLimit, replacement: crate::env::Const,
    ) -> R<()> {
        self.publish_lean_const_inner(c, export, limit, Some(replacement))
    }

    fn publish_lean_const_inner(
        &mut self, c: crate::env::Const, export: crate::modules::Exported,
        limit: crate::kernel::worker::CheckLimit, replacement: Option<crate::env::Const>,
    ) -> R<()> {
        let name = c.name;
        match replacement {
            Some(axiom) => self.install_const_held_with_limit(c, export, limit, axiom)?,
            None => self.install_const_with_limit(c, export, limit)?,
        }
        // The environment's copy, whose terms outlive this command's.
        let added = self.m.env_get(name).cloned().expect("a constant add_const added");
        self.effects.consts.push(added);
        Ok(())
    }

    /// Syntax is recorded by the top-level command after the proof
    /// forks. Select new entries against its local view, then apply them
    /// to the checked extension in a single Lean command frame.
    pub(super) fn lean_record_syntax_uses(&mut self, kinds: &[Name], stx: &crate::syntax::Syntax) -> R<()> {
        let mut seen = rustc_hash::FxHashSet::default();
        let mut uses = Vec::new();
        for &kind in kinds {
            for &key @ (module, exported, meta) in self.extra_mod_uses_entries(kind, true)?.iter() {
                if seen.insert(key) && !self.has_extra_mod_use(module, exported, meta)? {
                    uses.push((key, kind));
                }
            }
        }
        let Some(mut layer) = Meta::enter(self) else { return err("parser dependencies need the meta layer") };
        let rt = &mut layer.rt;
        let f = fun(rt, "Leap.recordUsedSyntaxKinds");
        let entries = Obj::array_of(uses.into_iter().map(|((module, exported, meta), kind)| {
            let name = syntax::lean_name_owned(&mut rt.host, module);
            Obj::pair(Obj::<lean_rt::views::ExtraModUse>::new(name, exported, meta),
                syntax::lean_name_owned(&mut rt.host, kind))
        }));
        let command = partial(rt, f, vec![entries.erase()]).map_err(|Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}")))?;
        let reference = crate::syntax::Syntax::node(rt.elab().k.null, vec![]).quoted_at(stx.synth_info());
        let reference = syntax::to_lean_owned(&mut rt.host, &reference);
        let result = layer.run_lean_command(reference, |rt, spec| {
            lean_rt::calls::run_command(rt, spec, command.clone(), Obj::<lean_rt::views::Syntax>::missing(), lean_rt::typed::Erased)
        });
        drop(layer);
        match result {
            Ok(Some(records)) => self.take_records(records),
            Ok(None) => err("parser dependencies: unsupported syntax"),
            Err(message) => err(message),
        }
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

    /// Whether the Lean meta layer is loaded in this process.
    pub(in crate::elab) fn meta_layer_loaded(&self) -> bool {
        Meta::<C>::loaded()
    }

    /// Clear memoized tactic/macro handler lookups (on rollback or module change).
    pub(in crate::elab) fn invalidate_tactic_handlers(&mut self) {
        self.lean_handlers.clear();
        self.macro_candidates_of.clear();
        self.dep_macro_of.clear();
        self.handler_meta_epoch = 0;
        self.handler_state_version = 0;
    }

    /// Latch the current handler state version and meta epoch after a handler cache miss.
    fn latch_handler_cache(&mut self, version: Option<u64>) {
        let Some(version) = version else { return };
        if self.handler_state_version != version {
            self.lean_handlers.clear();
            self.macro_candidates_of.clear();
            self.dep_macro_of.clear();
            self.handler_state_version = version;
        }
        self.handler_meta_epoch = lend::meta_epoch();
    }

    /// Invalidate `lean_handlers` / `macro_candidates_of` whenever `macroAttribute` or `tacticElabAttribute` changed, and what
    /// [`Self::added_term_elabs`] keeps when `termElabAttribute` did.
    fn sync_handler_caches(&mut self) {
        let epoch = lend::meta_epoch();
        if self.handler_meta_epoch == epoch {
            #[cfg(debug_assertions)]
            self.assert_handler_cache_synced();
            return;
        }
        let Some(mut meta) = Meta::enter_sync(self) else {
            self.handler_meta_epoch = epoch;
            return;
        };
        let version = meta.sync_handler_states();
        drop(meta);
        self.latch_handler_cache(Some(version));
    }

    /// Debug shadow check comparing the fast-path cache against the full `environment` +
    /// `built_state` lookup. Note that `env::environment` reaches `rt.elab()` in `sync_command_roots`,
    /// which bumps `META_EPOCH`, so in debug builds the next lookup takes the slow path again (the
    /// fast path is checked roughly every other lookup, and debug builds may materialize the module
    /// environment earlier than release builds).
    #[cfg(debug_assertions)]
    fn assert_handler_cache_synced(&mut self) {
        let cached_version = self.handler_state_version;
        let Some(mut meta) = Meta::enter_sync(self) else {
            return;
        };
        let version = meta.rt.host.handler_state_version;
        debug_assert_eq!(
            cached_version, version,
            "sync_handler_caches fast path missed handler_state_version change"
        );
        let module = meta.rt.host.elab_ref().module;
        for (ext, expected, label) in [
            (meta.rt.host.macro_extension.clone(), meta.rt.host.macro_state.clone(), "macroAttribute"),
            (meta.rt.host.tactic_extension.clone(), meta.rt.host.tactic_state.clone(), "tacticElabAttribute"),
        ] {
            let Some(ext) = ext else { continue };
            let slow = env::environment(&mut meta.rt, module)
                .and_then(|e| env::built_state(&mut meta.rt, ext.ref_handle(), env::Env::of(e.ref_handle())?))
                .expect("debug shadow check: keyed attribute state");
            debug_assert_eq!(
                slow, expected,
                "sync_handler_caches fast path missed {label} state change"
            );
        }
    }

    /// The handler Lean's `expandEval` runs for a tactic of kind `kind` whose declaration it records,
    /// together with whether any applicable macro or tactic elaborator comes from outside Lean's core.
    pub(in crate::elab) fn lean_tactic_handler(&mut self, kind: crate::name::Name) -> R<TacticHandler> {
        self.sync_handler_caches();
        let key = (self.module, kind, self.active_namespaces_hash(), self.records_exporting());
        if let Some(&h) = self.lean_handlers.get(&key) { return Ok(h); }
        let (h, version) = self.lean_tactic_handler_uncached(kind)?;
        self.latch_handler_cache(version);
        self.lean_handlers.insert(key, h);
        Ok(h)
    }

    fn active_namespaces_hash(&self) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut h = rustc_hash::FxHasher::default();
        for n in self.command.scope.active.iter() { n.hash(&mut h); }
        h.finish()
    }

    fn lean_tactic_handler_uncached(&mut self, kind: crate::name::Name) -> R<(TacticHandler, Option<u64>)> {
        let Some(mut meta) = Meta::enter(self) else {
            return Ok((TacticHandler { record: None, has_non_core: false }, None));
        };
        let key = NameRef(syntax::lean_name_ref(&mut meta.rt.host, kind));
        let macros = take_keyed_table(&mut meta.rt, Table::Macros);
        let m = meta.applicable(Table::Macros, &macros, key).into_iter().next();
        put_keyed_table(&mut meta.rt, Table::Macros, macros);
        let found = match m {
            Some(f) => Some((f, true)),
            None => {
                let tactics = take_keyed_table(&mut meta.rt, Table::Tactics);
                let t = meta.applicable(Table::Tactics, &tactics, key).into_iter().next()
                    .filter(|&f| !tactics.get(&key).into_iter().flatten().any(|e| e.0 == f && e.2 == usize::MAX));
                put_keyed_table(&mut meta.rt, Table::Tactics, tactics);
                t.map(|f| (f, false))
            }
        };
        let has_non_core = meta.has_dependency_keyed(Table::Macros, kind)
            || meta.has_dependency_keyed(Table::Tactics, kind);
        // Latch newly materialized extension states so the next lookup hits `lean_handlers`.
        let version = meta.sync_handler_states();
        Ok((TacticHandler {
            record: found.map(|(f, is_macro)| (meta.decl_name(f), is_macro)),
            has_non_core,
        }, Some(version)))
    }

    /// The entries `recordExtraModUseFromDecl decl isMeta` makes under the current exporting view, memoized.
    pub(in crate::elab) fn extra_mod_uses_entries(&mut self, decl: crate::name::Name, is_meta: bool) -> R<std::rc::Rc<[(crate::name::Name, bool, bool)]>> {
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
        self.command.mod_uses.record((module, exported, meta), self.async_proof, self.effects.entries.layer);
        let rec = crate::record::Record::ExtraModUse { module, exported, meta };
        if file_build() {
            self.m.log_entry(&rec);
            self.m.meta_env_modified();
        } else {
            self.m.add_entry(&rec);
        }
        self.effects.entries.push(rec);
    }

    /// Whether the module's `extraModUses` has the entry in the local state of the current branch
    /// (`getState (asyncMode := .local)`): not when only other branches' asynchronous proofs recorded it.
    fn has_extra_mod_use(&mut self, module: crate::name::Name, exported: bool, is_meta: bool) -> R<bool> {
        // Corpus builds keep their native records in Info without journaling them into Lean extension states.
        if !file_build() {
            return Ok(!self.command.mod_uses.hidden((module, exported, is_meta), self.async_proof)
                && self.m.has_extra_mod_use(module, exported, is_meta));
        }
        let mut meta = Meta::enter(self).expect("a file's extra module uses have a Lean extension state");
        let rt = &mut meta.rt;
        let result = extra_mod_uses_environment(rt).and_then(|env| {
            let name = syntax::lean_name_owned(&mut rt.host, module);
            lean_rt::calls::has_extra_mod_use(rt, env.into_obj(), name, exported, is_meta)
        });
        result.map_err(|Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}")))
    }

    /// `copyExtraModUses` reads the source's local entries. Earlier proof
    /// branches may already be in the checked log when this task runs.
    pub(crate) fn extra_mod_uses_in_scope(&mut self) -> R<Vec<(crate::name::Name, bool, bool)>> {
        if file_build() {
            let mut meta = Meta::enter(self).expect("a file's extra module uses have a Lean extension state");
            let rt = &mut meta.rt;
            return extra_mod_uses_environment(rt).and_then(|env| extra_mod_uses_in(rt, env))
                .map_err(|Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}")));
        }
        let mut entries = self.m.extra_mod_uses();
        entries.retain(|&key| !self.command.mod_uses.hidden(key, self.async_proof));
        Ok(entries)
    }

    /// The checked extension is newest first. Export its entries in
    /// source order, moving delayed proofs beside their signatures.
    pub(crate) fn extra_mod_uses_for_export(&mut self, order: &mut ExportOrder) -> R<Vec<super::command_state::ModUse>> {
        let mut uses = if file_build() { self.checked_module_uses(usize::MAX)? } else { self.m.extra_mod_uses() };
        uses.reverse();
        if !order.proofs.is_empty() && uses.len() > 1 {
            let module = self.m.st_ref().names.module_text(self.module);
            let log = records_of(&module, 0);
            order.order_uses(&mut uses, log.iter().filter_map(|r| Some((r.id as usize, r.record.module_use()?))));
        }
        Ok(uses)
    }

    fn checked_module_uses(&mut self, limit: usize) -> R<Vec<super::command_state::ModUse>> {
        let mut meta = Meta::enter(self).expect("a file's extra module uses have a Lean extension state");
        let rt = &mut meta.rt;
        extra_mod_uses_environment(rt).and_then(|env| {
            let out = lean_rt::calls::extra_mod_uses_in_sync(rt, env.into_obj())?;
            Ok(module_uses(rt, out.borrow(), limit))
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
            let name = syntax::lean_name_owned(&mut rt.host, decl);
            let out = lean_rt::calls::extra_mod_uses_of_decl(rt, env.into_obj(), name, is_meta, exporting)?;
            Ok(extra_mod_use_triples(rt, out.borrow()))
        });
        drop(meta);
        result.map_err(|Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}")))
    }

    /// `isMarkedMeta` for the native command's declarations and imported declarations.
    pub(super) fn is_marked_meta(&mut self, n: crate::name::Name) -> R<bool> {
        if self.command.marked_meta.contains(&n) { return Ok(true); }
        let module = self.module;
        let Some(mut meta) = Meta::enter(self) else { return Ok(false) };
        let rt = &mut meta.rt;
        let result = env::environment(rt, module).and_then(|env| {
            let name = syntax::lean_name_owned(&mut rt.host, n);
            lean_rt::calls::is_marked_meta(rt, env.into_obj(), name)
        });
        drop(meta);
        result.map_err(|Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}")))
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
        let Some(state) = meta.rt.host.core_state() else {
            drop(meta);
            return Ok(self.effects.entries.contains(&tag));
        };
        let rt = &mut meta.rt;
        let env = state.borrow().with_value(rt, |s| s.env().to_owned());
        let name = syntax::lean_name_owned(&mut rt.host, name);
        lean_rt::calls::is_noncomputable_decl(rt, env, name)
            .map_err(|Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}")))
    }

    /// `backward.privateInPublic` in the options the module is imported with.
    pub(in crate::elab) fn imported_private_in_public(&mut self) -> bool {
        let mut meta = Meta::enter(self).expect("a module file's options");
        let options = options::imported(&mut meta.rt).unwrap_or_else(|Trap(t)| panic!("the header's options: {t}"));
        options::bool_in(options.borrow(), Obj::<lean_rt::views::Name>::of_str("backward.privateInPublic").borrow(), false)
    }

    /// `eqnOptionsExt`'s entries for `decl` in the current module's Lean environment: the equation-affecting options
    /// it was declared under that differ from their defaults.
    fn saved_equation_options(&mut self, decl: Name) -> R<Vec<(String, String)>> {
        let module = self.module;
        let Some(mut meta) = Meta::enter(self).filter(|_| file_build()) else { return Ok(Vec::new()) };
        let rt = &mut meta.rt;
        let entries = (|| {
            let environment = env::environment(rt, module)?;
            let name = syntax::lean_name_owned(&mut rt.host, decl);
            let out = lean_rt::calls::equation_options(rt, environment.into_obj(), name)?;
            Ok(out.borrow().iter().map(|pair| (pair.fst().as_str().to_owned(), pair.snd().as_str().to_owned())).collect::<Vec<_>>())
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
        let outer_scope = self.command.scope.options.clone();
        self.set_eqn_options(entries);
        let result = f(self);
        self.command.scope.options = outer_scope;
        self.m.set_opts(opts);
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
            let name = syntax::lean_name_owned(&mut rt.host, n);
            let out = lean_rt::calls::get_inline_attribute(rt, env.into_obj(), name)?;
            let Some(kind) = out.borrow().get() else { return Ok(None) };
            let kind = u8::try_from(kind.obj_tag()).map_err(|_| Trap("inline attribute kind out of range".into()))?;
            Ok(Some(kind))
        })();
        drop(meta);
        r.map_err(|Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}")))
    }

    /// `f` in the realization context of an equation of `decl` (`realizeConst`'s callback): the options `decl` was
    /// declared under, then `withEqnOptions decl` over them, whatever options the caller has.
    pub(super) fn with_equation_options<T>(&mut self, decl: Name, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let entries = self.saved_equation_options(decl)?;
        let opts = *self.m.opts();
        let outer_scope = self.command.scope.options.clone();
        if let Some((declared, scope)) = self.command.declaration_options.get(&decl).cloned() {
            self.m.set_opts(declared);
            self.command.scope.options = scope;
        } else if self.is_imported_const(decl) {
            self.m.set_opts(self.m.project_opts());
            self.command.scope.options = Default::default();
        }
        self.set_eqn_options(entries);
        let result = f(self);
        self.command.scope.options = outer_scope;
        self.m.set_opts(opts);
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
            self.m.set_option(&key, &value);
            self.command.scope.options.push((key, value));
        }
    }

    /// A native synchronous check reads the same visible proof prefix
    /// as a kernel request made by Lean. A reader skips this step.
    /// The kernel operation sets `kernel_missed` so the owner can resume.
    pub(super) fn checked_prefix(&mut self) -> R<&mut C> {
        if self.m.env().has_pending_theorems() && !self.m.st_ref().names.is_reader() {
            let mut layer = Meta::<C>::enter(self).ok_or("no proof runtime").map_err(crate::meta::Ex::error)?;
            proof_worker::Owners::submit_prefix(&mut layer.rt).map_err(|Trap(t)| crate::meta::Ex::error(t))?;
        }
        Ok(&mut self.m)
    }

    /// Publish a kernel-checked inductive block in the current environment.
    pub(super) fn declare_inductive(&mut self, block: &[crate::env::Const], nested: crate::env::NestedRecursors) -> Result<(), String> {
        use crate::env::Kind;
        if self.m.has_branch_view() {
            let mut names: Vec<_> = block.iter()
                .map(|c| c.name)
                .filter(|&n| self.m.branch_hides(n) && !self.m.sees_name_in_view(n))
                .collect();
            let mut types = block.iter().filter(|c| matches!(c.kind, Kind::Induct { .. }));
            if let Some(first) = types.next() {
                for ty in std::iter::once(first).chain(types) {
                    if let Some(rec) = self.m.st_ref().names.find_str(ty.name, "rec")
                        && self.m.branch_hides(rec)
                        && !self.m.sees_name_in_view(rec)
                    {
                        names.push(rec);
                    }
                }
                self.m.extend_branch_hidden_nested_recursors(first.name, &mut names);
            }
            if !names.is_empty() {
                self.supersede_hidden_names(&names).map_err(|e| format!("{e:?}"))?;
            }
        }
        self.checked_prefix().map_err(|e| format!("{e:?}"))?.declare_inductive(block, nested)
    }

    /// Stock's checks of an inductive declaration's terms, which `environment::add_inductive` makes before any other,
    /// whatever its parameter count: each type and then its constructors free of metavariables (`declHasMVars`),
    /// free variables (`declHasFVars`) and loose bound variables, and of `_nested` names (`check_no_nested_aux`). The
    /// first refusal.
    pub(super) fn inductive_term_refusal(&mut self, types: &[(Name, crate::expr::Expr, Vec<(Name, crate::expr::Expr)>)]) -> Option<InductRefusal> {
        let nested = self.m.st().names.of("_nested");
        let st = self.m.st_ref();
        let terms = types.iter().flat_map(|(n, t, cs)| std::iter::once((*n, *t)).chain(cs.iter().copied()));
        for (name, e) in terms {
            if st.ex.has_any_mvar(e) {
                return Some(InductRefusal::Term(3, name, e));
            }
            if st.has_fvar(e) {
                return Some(InductRefusal::Term(4, name, e));
            }
            if st.ex.lbr(e) > 0 {
                return Some(InductRefusal::Other("type checker does not support loose bound variables, replace them with free variables before invoking it".into()));
            }
            if first_named(st, e, true, |n| st.names.root(n) == nested).is_some() {
                return Some(InductRefusal::Other(format!("invalid declaration '{}', it uses the reserved prefix '_nested'", st.names.display(name))));
            }
        }
        None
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

    /// Stock's refusal of an inductive declaration of `types` whose terms pass `inductive_term_refusal` and whose
    /// parameter count is beyond the kernel's index range (`small` when the count is still a scalar `Nat`), which every
    /// such declaration meets, in `environment::add_inductive`'s order: a count stock can hold
    /// (`check_uniform_ind_occs`); each occurrence of the block's types in a constructor applied to all the parameters,
    /// which no application has as many arguments as (the first occurrence in `for_each`'s order); a type at all, then
    /// the parameters of the first type, which has fewer binders (`elim_nested_inductive_fn`). The kernel exception's
    /// message.
    pub(super) fn wide_inductive_refusal(&mut self, small: bool, types: &[(Name, crate::expr::Expr, Vec<(Name, crate::expr::Expr)>)]) -> String {
        if !small {
            return "invalid inductive datatype, number of parameters is too big".into();
        }
        let st = self.m.st_ref();
        let block: Vec<Name> = types.iter().map(|t| t.0).collect();
        for &(_, c) in types.iter().flat_map(|t| &t.2) {
            if let Some(n) = first_named(st, c, false, |n| block.contains(&n)) {
                return format!("invalid occurrence of datatype '{}' being declared: it must be applied to the parameters and universe levels of the mutual declaration", st.names.display(n));
            }
        }
        if types.is_empty() {
            return "invalid empty (mutual) inductive datatype declaration, it must contain at least one inductive type.".into();
        }
        "invalid inductive datatype declaration, incorrect number of parameters".into()
    }

    /// Expand term macros while preserving the original syntax for elaborators that inspect it.
    pub(crate) fn expand_term_macros(&mut self, stx: &Stx) -> crate::meta::R<Stx> {
        let names = &mut self.m.st().names;
        let unexpanded = ["Lean.Parser.Term.byTactic", "Lean.Parser.Term.byTactic'", "Lean.Parser.Term.do",
            "Lean.Parser.Term.precheckedQuot", "Lean.Parser.Tactic.quotSeq"].map(|s| names.of(s));
        expand_go(self, &unexpanded, stx, false)
    }

    /// Lean's `expandMacrosReportingDeprecated`: `expand_term_macros`, each expansion made under its macro stack entry
    /// and reporting the syntax it expands when its kind is deprecated (`expandMacroReportingDeprecated?`).
    pub(crate) fn expand_term_macros_reporting_deprecated(&mut self, stx: &Stx) -> crate::meta::R<Stx> {
        let names = &mut self.m.st().names;
        let unexpanded = ["Lean.Parser.Term.byTactic", "Lean.Parser.Term.byTactic'", "Lean.Parser.Term.do",
            "Lean.Parser.Term.precheckedQuot", "Lean.Parser.Tactic.quotSeq"].map(|s| names.of(s));
        expand_go(self, &unexpanded, stx, true)
    }

    /// Pre-parsed declarations use their imported module's parser environment.
    pub(super) fn imported_parser_category_contains(&mut self, category: Name, kind: Name) -> R<bool> {
        let module = self.module;
        let Some(mut meta) = Meta::enter(self) else { return Ok(false) };
        let rt = &mut meta.rt;
        let result = env::environment(rt, module).and_then(|env| {
            let category = syntax::lean_name_owned(&mut rt.host, category);
            let kind = syntax::lean_name_owned(&mut rt.host, kind);
            lean_rt::calls::parser_category_contains(rt, env.into_obj(), category.borrow(), kind.borrow())
        });
        drop(meta);
        result.map_err(|Trap(t)| crate::meta::Ex::error(t))
    }

    /// Lean's `expandMacro?` on `stx`: the expansion by the latest macro of its kind that does not reject it as
    /// unsupported, `None` when no macro applies, the error a macro throws otherwise.
    pub(crate) fn lean_meta_expand_macro(&mut self, stx: &Stx) -> Option<crate::meta::R<Stx>> {
        // The module's own macros are the latest of their kinds.
        let next = super::hygiene::next_scope();
        if let Some(x) = self.module_macro_expand(stx) {
            return Some(Ok(x));
        }
        if self.has_dependency_macro_of(stx) {
            // They are tried again among all of the kind.
            super::hygiene::set_next_scope(next);
        }
        self.lean_meta_expand_interpreted_macro(stx)
    }

    /// Run a term's macro dispatch when the module or a dependency provides a macro. The outer
    /// `None` leaves dispatch to the native elaborator. An interpreted attempt can decline after
    /// consuming scopes for each tried macro.
    pub(crate) fn lean_meta_expand_dependency_macro(&mut self, stx: &Stx) -> Option<crate::meta::R<Option<Stx>>> {
        let next = super::hygiene::next_scope();
        if let Some(expanded) = self.module_macro_expand(stx) {
            return Some(Ok(Some(expanded)));
        }
        if !self.has_dependency_macro_of(stx) {
            return None;
        }
        // The module's macros are tried again among all of the kind.
        super::hygiene::set_next_scope(next);
        Some(self.lean_meta_expand_interpreted_macro(stx).transpose())
    }

    /// Whether a dependency (not Lean itself) declares a macro for `stx`'s kind that applies.
    fn has_dependency_macro_of(&mut self, stx: &Stx) -> bool {
        let native_kind = self.syntax_kind(stx);
        self.sync_handler_caches();
        let key = (self.module, native_kind, self.active_namespaces_hash(), self.records_exporting());
        if let Some(&has) = self.dep_macro_of.get(&key) {
            return has;
        }
        let (has, version) = match Meta::enter(self) {
            None => (false, None),
            Some(mut meta) => {
                let has = meta.has_dependency_macro(native_kind);
                let version = meta.sync_handler_states();
                (has, Some(version))
            }
        };
        self.latch_handler_cache(version);
        self.dep_macro_of.insert(key, has);
        has
    }

    /// `liftMacroM`'s record of the macro `elabTermAux` expands the term `stx` with, before any elaborator of its kind,
    /// where the native elaborator takes the term itself: the latest macro of the kind that does not reject it
    /// (`expandMacroImpl?`), none when that one is builtin or one throws. The macros are tried on a copy of the
    /// quotation state, only when one of them would record a dependency new to the module.
    pub(in crate::elab) fn record_term_macro(&mut self, stx: &Stx) -> R<()> {
        let k = self.syntax_kind(stx);
        let candidates = self.macro_candidates(k);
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
        self.sync_handler_caches();
        let key = (self.module, kind, self.active_namespaces_hash(), self.records_exporting());
        if let Some(c) = self.macro_candidates_of.get(&key) {
            return c.clone();
        }
        let (found, version): (Vec<(u32, bool, crate::name::Name)>, Option<u64>) = match Meta::enter(self) {
            None => (Vec::new(), None),
            Some(mut meta) => {
                let k = NameRef(syntax::lean_name_ref(&mut meta.rt.host, kind));
                let table = take_keyed_table(&mut meta.rt, Table::Macros);
                let fs = meta.applicable(Table::Macros, &table, k);
                let found = fs.into_iter().map(|f| {
                    let builtin = table.get(&k).into_iter().flatten().any(|e| e.0 == f && e.2 == usize::MAX);
                    (f, builtin, meta.decl_name(f))
                }).collect();
                put_keyed_table(&mut meta.rt, Table::Macros, table);
                let version = meta.sync_handler_states();
                (found, Some(version))
            }
        };
        self.latch_handler_cache(version);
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

    /// Whether one of Lean's macros takes the term `stx`, which `elabTermAux` asks before any elaborator of its kind: it expands it
    /// or throws. They are tried on a copy of the quotation state. Where the file or a dependency has a macro for the kind,
    /// all of the kind were tried already (`lean_meta_expand_dependency_macro`), and declined.
    pub(in crate::elab) fn is_taken_by_macro(&mut self, stx: &Stx) -> bool {
        let kind = self.syntax_kind(stx);
        let candidates = self.macro_candidates(kind);
        if candidates.is_empty() || self.has_dependency_macro_of(stx) { return false; }
        self.without_modifying_quot(|me| {
            let Some(mut meta) = Meta::enter(me) else { return false };
            let lstx = syntax::to_lean_owned(&mut meta.rt.host, stx);
            let outer = std::mem::take(&mut meta.rt.host.expanded_macro_decls);
            let is_taken = candidates.iter().any(|&(f, _, _)| !matches!(meta.expand_one(f, lstx.clone()), Ok(None)));
            meta.rt.host.expanded_macro_decls = outer;
            is_taken
        })
    }

    /// The first of `candidates` whose expansion of `stx` succeeds, with whether it is builtin; none when all reject
    /// it or one throws.
    fn first_expanding_macro(&mut self, stx: &Stx, candidates: &[(u32, bool, crate::name::Name)]) -> Option<(bool, crate::name::Name)> {
        let mut meta = Meta::enter(self)?;
        let lstx = syntax::to_lean_owned(&mut meta.rt.host, stx);
        let mut found = None;
        for &(f, builtin, decl) in candidates {
            match meta.expand_one(f, lstx.clone()) {
                Ok(Some(_)) => {
                    found = Some((builtin, decl));
                    break;
                }
                Ok(None) => {}
                Err(_) => break,
            }
        }
        drop(meta);
        found
    }

    /// The expansion by the imported macros run by the meta layer.
    pub(super) fn lean_meta_expand_interpreted_macro(&mut self, stx: &Stx) -> Option<crate::meta::R<Stx>> {
        let mut meta = Meta::enter(self)?;
        if let Some(e) = &meta.rt.host.exts.states.module_error {
            return Some(crate::meta::err(e.clone()));
        }
        // Only a kind some macro is declared for is converted and expanded.
        let k = meta.rt.elab().syntax_kind(stx);
        let key = NameRef(syntax::lean_name_ref(&mut meta.rt.host, k));
        if meta.macro_fns(key).is_empty() {
            drop(meta);
            return None;
        }
        let lstx = syntax::to_lean_owned(&mut meta.rt.host, stx);
        let outer = std::mem::take(&mut meta.rt.host.expanded_macro_decls);
        let expanded = meta.expand(lstx);
        let nested = std::mem::replace(&mut meta.rt.host.expanded_macro_decls, outer);
        let (out, decls) = match expanded {
            Ok(Some((e, decl))) => {
                let s = syntax::of_lean(&mut meta.rt.host, e.borrow().erase());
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
            let n = syntax::lean_name_owned(&mut rt.host, name);
            lean_rt::calls::is_reserved_name(rt, env.into_obj(), n)
        });
        drop(meta);
        result.map_err(|Trap(t)| crate::meta::Ex::error(t))
    }

    /// Lean's `isBuiltinSimproc` of `n`: whether the builtin initializers registered it (`builtinSimprocDeclsRef`).
    pub(in crate::elab) fn lean_builtin_simproc(&mut self, n: crate::name::Name) -> bool {
        let Some(mut meta) = Meta::enter(self) else { return false };
        let rt = &mut meta.rt;
        let ln = syntax::lean_name_owned(&mut rt.host, n);
        let r = lean_rt::calls::is_builtin_simproc(rt, ln.borrow(), lean_rt::typed::Erased).and_then(|out| io_value(rt, out, "whether a simproc is builtin"));
        drop(meta);
        r.unwrap_or_else(|Trap(t)| panic!("meta layer: isBuiltinSimproc: {t}")).borrow().unbox() != 0
    }

    /// A simp set can share its name with an attribute with its own syntax and semantics.
    /// Only run native `mkSimpAttr` for its actual handler, applied to this name and extension.
    pub fn dependency_attribute(&mut self, n: crate::name::Name) -> Option<AttrKind> {
        let mut meta = Meta::enter(self)?;
        let rt = &mut meta.rt;
        let module = rt.elab().module;
        let r = env::environment(rt, module).and_then(|env| {
            let ln = syntax::lean_name_owned(&mut rt.host, n);
            let out = lean_rt::calls::attribute_handlers(rt, env.into_obj(), ln.clone(), lean_rt::typed::Erased)?;
            let handlers = io_value(rt, out, "the attribute handlers")?;
            let Some(registered) = handlers.borrow().get() else { return Ok(None); };
            let Some(set) = registered.get() else { return Ok(Some(AttrKind::Other)); };
            let (add, simp) = (set.snd().fst(), set.snd().snd());
            // `mkSimpAttr` captures the attribute name, a fixed argument and the target extension.
            if let Some(handler) = simp.closure_info()
                && add.closure_info() == Some(handler)
                && let [name, fixed, ext] = add.children_slice()
                && let [_, simp_fixed, _] = simp.children_slice()
                && fixed.same(*simp_fixed) && ext.same(set.fst())
                && let Ok(name) = name.check_shape::<lean_rt::views::Name>()
                && name.eq(ln.borrow())
            {
                return Ok(Some(AttrKind::Simp));
            }
            Ok(Some(AttrKind::Other))
        });
        drop(meta);
        r.unwrap_or_else(|Trap(t)| panic!("meta layer: attributeHandlers: {t}"))
    }

    /// Query the error explanation extension, preserving an explanation with no removal version.
    pub(super) fn error_explanation_version(&mut self, name: crate::name::Name) -> R<Option<Option<String>>> {
        let module = self.module;
        let Some(mut meta) = Meta::enter(self) else { return Ok(None) };
        let rt = &mut meta.rt;
        let result = env::environment(rt, module).and_then(|env| {
            let name = syntax::lean_name_owned(&mut rt.host, name);
            let out = lean_rt::calls::error_explanation_version(rt, env.into_obj(), name.borrow())?;
            Ok(out.borrow().get().map(|version| version.get().map(|v| v.as_str().to_owned())))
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
            let name = syntax::lean_name_owned(&mut rt.host, name);
            let out = lean_rt::calls::regular_attribute_ref(rt, env.into_obj(), name)?;
            Ok(out.borrow().get().map(|decl| syntax::native_name_ref(&mut rt.host, decl)))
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
            let name = syntax::lean_name_owned(&mut rt.host, name);
            let out = lean_rt::calls::attribute_use_error(rt, env.into_obj(), name)?;
            Ok(out.borrow().get().map(|error| error.as_str().to_owned()))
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
            let ln = syntax::lean_name_owned(&mut rt.host, n);
            let out = lean_rt::calls::attribute_application_time(rt, env.into_obj(), ln, lean_rt::typed::Erased)?;
            Ok(io_value(rt, out, "an attribute's application time")?.borrow().obj_tag())
        });
        drop(meta);
        match r.unwrap_or_else(|Trap(t)| panic!("meta layer: attributeApplicationTime: {t}")) {
            0 => AttrTime::AfterTypeChecking,
            1 => AttrTime::AfterCompilation,
            2 => AttrTime::BeforeElaboration,
            _ => unreachable!("AttributeApplicationTime constructor"),
        }
    }

    pub(super) fn lean_builtin_term(&mut self, name: &str, stx: &Stx, expected: Option<crate::expr::Expr>) -> R<crate::expr::Expr> {
        let Some(mut meta) = Meta::enter(self) else { return Err(crate::meta::Ex::unsupported_syntax()) };
        let f = meta.rt.find_str(name).ok_or_else(|| crate::meta::Ex::error(format!("missing term elaborator {name}")))?;
        meta.lean_meta_term_go(name, stx, expected, &[f])
    }

    /// Whether `stx` is a static relative `System.FilePath` expression (a non-empty relative string literal, or a
    /// parenthesized / `/` join of such literals), which `Lean.Elab.Term.elabIncludeStr` evaluates purely without
    /// observing `fileName`.
    fn is_static_rel_file_path(&self, stx: &Stx) -> bool {
        if stx.kind() == self.k.str {
            return stx
                .arg(0)
                .atom_val()
                .and_then(crate::elab::syntax_cmds::decode_str)
                .is_some_and(|p| !p.is_empty() && !std::path::Path::new(&p).is_absolute());
        }
        let k = self.m.st_ref().names.display(stx.kind());
        match k.as_str() {
            "term_/_" if stx.args().len() == 3 => {
                [0, 2].iter().all(|&i| self.is_static_rel_file_path(&stx.arg(i)))
            }
            "Lean.Parser.Term.paren" if stx.args().len() == 3 => self.is_static_rel_file_path(&stx.arg(1)),
            _ => false,
        }
    }

    /// The term elaborator's fallback for a syntax kind it does not support: the kind's term elaborators that
    /// dependencies declare (`@[term_elab]`), the latest first, as Lean's `elabUsingElabFns` runs them; `None` when
    /// there are none.
    pub(super) fn lean_meta_term(&mut self, stx: &Stx, expected: Option<crate::expr::Expr>) -> Option<R<crate::expr::Expr>> {
        let k = self.syntax_kind(stx);
        let kind = self.m.st_ref().names.display(k);
        // `include_str <rel>` (a relative string literal or pure `/` join of relative literals) resolves against
        // `ctx.fileName`'s directory and returns only the file's contents; track the read relative to `source.parent()`.
        let static_rel_include_str = kind == "Lean.includeStr"
            && stx.args().len() == 2
            && self.is_static_rel_file_path(&stx.arg(1));
        let no_parser_view = self.parser_view.is_none();
        let is_quot_kind = no_parser_view && (self.m.st_ref().names.last_str(k) == Some("quot")
            || matches!(kind.as_str(), "Lean.Parser.Term.dynamicQuot" | "Lean.Parser.Tactic.quotSeq"));
        let mut meta = Meta::enter(self)?;
        let key = NameRef(syntax::lean_name_ref(&mut meta.rt.host, k));
        let fs = meta.imported(Table::Terms, key);
        let is_builtin_include_str = fs.is_empty() && static_rel_include_str;
        let fs = if fs.is_empty() {
            let builtin = match kind.as_str() {
                // Evaluate the path as Lean code before reading it relative to the source.
                "Lean.includeStr" => Some("Lean.Elab.Term.elabIncludeStr"),
                "Lean.Parser.Term.elabToSyntax" => Some("Lean.Elab.Term.elabFixedTermElab"),
                "Lean.Parser.Term.precheckedQuot" => Some("Lean.Elab.Term.Quotation.elabPrecheckedQuot"),
                "Lean.Parser.Term.leading_parser" => Some("Lean.Elab.Term.elabLeadingParserMacro"),
                "Lean.Parser.Term.trailing_parser" => Some("Lean.Elab.Term.elabTrailingParserMacro"),
                "Lean.Parser.Term.contractEPosts" => Some("Lean.Elab.Tactic.Do.elabContractEPosts"),
                "Lean.Html.Syntax.html%" => Some("Lean.Elab.Html._aux_Lean_Data_Html_Elab___elabRules_Lean_Html_Syntax_html%_1"),
                "Lean.Parser.Term.match" if no_parser_view => Some("Lean.Elab.Term.Quotation.elabMatchSyntax"),
                _ => None,
            };
            let builtin: Vec<u32> = builtin.and_then(|name| meta.rt.find_str(name)).into_iter().collect();
            if builtin.is_empty() {
                meta.core_imported(Table::Terms, key)
            } else {
                builtin
            }
        } else {
            fs
        };
        let out = if fs.is_empty() && is_quot_kind {
            if let Some(e) = &meta.rt.host.exts.states.module_error {
                Some(err(e.clone()))
            } else if let (Some(adapt), Some(expand)) = (
                meta.rt.find_str("Lean.Elab.Term.adaptExpander"),
                meta.rt.find_str("Lean.Elab.Term.Quotation.stxQuot.expand"),
            ) {
                let tr = |Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}"));
                let elab_fn = closure(&mut meta.rt, expand)
                    .and_then(|exp| partial(&mut meta.rt, adapt, vec![exp]))
                    .map_err(tr);
                Some(elab_fn.and_then(|f| meta.lean_meta_term_one_obj(&kind, stx, expected, f)))
            } else {
                None
            }
        } else if fs.is_empty() {
            None
        } else if let Some(e) = &meta.rt.host.exts.states.module_error {
            Some(err(e.clone()))
        } else {
            let prev_file_obs = is_builtin_include_str.then(|| meta.rt.file_name_observed());
            let prev_src_rel = is_builtin_include_str.then(|| meta.rt.io.set_source_relative_read(true));
            let r = meta.lean_meta_term_go(&kind, stx, expected, &fs);
            if let Some(prev) = prev_src_rel {
                meta.rt.io.set_source_relative_read(prev);
            }
            if let Some(prev) = prev_file_obs && r.is_ok() {
                meta.rt.set_file_name_observed(prev);
            }
            Some(r)
        };
        drop(meta);
        out
    }

    /// Whether `termElabAttribute`'s state in the environment has an elaborator for `kind` that isn't Lean's own; `None` when the
    /// environment has no state of it.
    fn has_term_elab_in_state(&mut self, kind: crate::name::Name) -> Option<bool> {
        let mut meta = Meta::enter(self)?;
        if meta.rt.host.lacks_term_state { return None; }
        let key = NameRef(syntax::lean_name_ref(&mut meta.rt.host, kind));
        Some(!meta.imported(Table::Terms, key).is_empty())
    }

    /// The term elaborators of `stx`'s kind that Lean's `elabUsingElabFns` tries before the builtin one (the native one
    /// standing in for it), those of a dependency outside Lean's core or of a module of the build, the latest first.
    /// `None` when there are none.
    pub(super) fn added_term_elabs(&mut self, stx: &Stx) -> R<Option<AddedTermElabs>> {
        if !TERM_ELAB_KINDS_READY.get() && Meta::<C>::loaded() {
            if let Some(mut meta) = Meta::enter(self) {
                ensure_term_elab_kinds(&mut meta.rt);
            }
        }
        self.sync_handler_caches();
        let k = self.syntax_kind(stx);
        let known = TERM_ELAB_KIND_CACHE.with(|c| c.borrow().get(&k).copied());
        let has = match known {
            Some(has) => has,
            None => {
                let kind = self.m.st_ref().names.display(k);
                let has = if TERM_ELAB_KINDS.with(|t| t.borrow().contains(&kind)) { AddedElabs::Recorded } else {
                    // The answers belong to the entries last read, and this environment has none.
                    let Some(is_local) = self.has_term_elab_in_state(k) else { return Ok(None) };
                    if is_local { AddedElabs::Local } else { AddedElabs::None }
                };
                TERM_ELAB_KIND_CACHE.with(|c| c.borrow_mut().insert(k, has));
                has
            }
        };
        if has == AddedElabs::None {
            return Ok(None);
        }
        let Some(mut meta) = Meta::enter(self) else { return Ok(None) };
        // A realization works for the declaration it was asked for, which has no part in the scope that asks.
        if has == AddedElabs::Local && (meta.rt.host.lacks_term_state || !meta.rt.host.realizing.is_empty()) {
            return Ok(None);
        }
        let key = NameRef(syntax::lean_name_ref(&mut meta.rt.host, k));
        let fs = meta.imported(Table::Terms, key);
        if fs.is_empty() {
            return Ok(None);
        }
        if let Some(e) = &meta.rt.host.exts.states.module_error {
            return err(e.clone());
        }
        let table = take_keyed_table(&mut meta.rt, Table::Terms);
        let builtin = meta.applicable(Table::Terms, &table, key).into_iter().find(|f| meta.is_core(&table, key, *f));
        put_keyed_table(&mut meta.rt, Table::Terms, table);
        let added = fs.into_iter().map(|f| (f, meta.decl_name(f))).collect();
        Ok(Some(AddedTermElabs { added, builtin: builtin.map(|f| meta.decl_name(f)) }))
    }

    /// The term elaborator `f` (`added_term_elabs`) on `stx`; an unsupported syntax exception when it declines.
    pub(super) fn lean_meta_term_with(&mut self, stx: &Stx, expected: Option<crate::expr::Expr>, f: u32) -> R<crate::expr::Expr> {
        let k = self.syntax_kind(stx);
        let kind = self.m.st_ref().names.display(k);
        let mut meta = Meta::enter(self).expect("the loaded meta layer");
        let r = meta.lean_meta_term_run(&kind, stx, expected, &[f]);
        drop(meta);
        r.unwrap_or_else(|| Err(crate::meta::Ex::unsupported_syntax()))
    }

    pub(super) fn lean_meta_tactic(&mut self, stx: &Stx, goals: &mut Goals) -> Option<R<()>> {
        let meta = Meta::enter(self)?;
        if let Some(e) = &meta.rt.host.exts.states.module_error {
            return Some(err(e.clone()));
        }
        drop(meta);
        let kind = self.m.st_ref().names.display(stx.kind());
        if kind == "choice" {
            // Lean's `evalChoice`: the first alternative that does not reject its syntax as unsupported.
            for (i, alt) in stx.args().to_vec().into_iter().enumerate() {
                match self.backtracking(goals, |e, g| e.eval_tactic(&alt, g)) {
                    Err(ex) => return Some(Err(ex)),
                    Ok(Err(crate::meta::Caught::Error(ref msg)))
                        if msg.formatted().is_some_and(|m| m.starts_with("unsupported syntax")) => continue,
                    Ok(Err(crate::meta::Caught::UnsupportedSyntax)) => continue,
                    Ok(Ok(())) => {
                        self.push_info_leaf(super::info_tree::Info::ChoiceResolution { stx: stx.clone(), chosen_alt_idx: i });
                        return Some(Ok(()));
                    }
                    Ok(Err(caught)) => return Some(Err(caught.raise())),
                }
            }
            return Some(err("unsupported syntax choice"));
        }
        let mut meta = Meta::enter(self).expect("the loaded meta layer");
        meta.lean_meta_tactic_go(&kind, stx, goals)
    }
}

/// The scope's `open`s as Lean's `List OpenDecl` (`simple ns except`, `explicit id declName`), the latest first.
fn open_decls<C: Core>(h: &mut MetaHost<C>) -> Obj<lean_rt::view::List<lean_rt::views::OpenDecl>> {
    let opens = h.elab_held().command.scope.opens.clone();
    scopes::open_decls(h, &opens)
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
        crate::meta::Ex::error(msg)
    }
}

// `Macro.Methods`, as closures over the elaborator. Each takes its arguments owned, then the macro
// context and state, and returns an `EStateM.Result`.

/// What a `Macro.Methods` method gives: its value, or a `Macro.Exception`, with the macro state.
type MacroOut<T> = Obj<lean_rt::views::StateResult<lean_rt::views::MacroException, lean_rt::views::MacroState, T>>;
/// A method's macro context and state, as the closure receives them (checked where read: [`macro_state`]).
type MacroCtx = Obj;
type MacroSt = Obj;

/// The macro state a method received, checked to be one.
fn macro_state(st: MacroSt) -> lean_rt::interp::R<Obj<lean_rt::views::MacroState>> {
    st.borrow().downcast::<lean_rt::views::MacroState>().map(|s| s.to_owned()).map_err(Trap)
}
lean_rt::prim! {
    fn m_expand_macro[C: Core](rt: MetaHost<C>, stx: Obj, _ctx: MacroCtx, st: MacroSt) -> MacroOut<lean_rt::view::Opt<lean_rt::views::Syntax>> {
        let stx = stx.borrow().downcast::<lean_rt::views::Syntax>().map_err(Trap)?.to_owned();
        let meta = Meta::of(rt);
        let opt = match meta.expand(stx).map_err(|e| Trap(e.message))? {
            Some((e, decl)) => {
                // `expandMacroImpl?` adds the macro to the running expansion's `expandedMacroDecls`.
                meta.rt.host.expanded_macro_decls.extend(decl);
                Obj::some(e)
            }
            None => Obj::none(),
        };
        Ok(MacroOut::ok(opt, macro_state(st)?))
    }
}
lean_rt::prim! {
    fn m_curr_namespace[C: Core](rt: MetaHost<C>, _ctx: MacroCtx, st: MacroSt) -> MacroOut<lean_rt::views::Name> {
        let ns = rt.elab().command.scope.ns;
        Ok(MacroOut::ok(syntax::lean_name_owned(&mut rt.host, ns), macro_state(st)?))
    }
}
lean_rt::prim! {
    fn m_has_decl[C: Core](rt: MetaHost<C>, n: Obj, _ctx: MacroCtx, st: MacroSt) -> MacroOut<lean_rt::view::Bool> {
        let n = syntax::native_name_ref(&mut rt.host, n.borrow().downcast::<lean_rt::views::Name>().map_err(Trap)?);
        let has = rt.elab().m.find(n).is_some();
        Ok(MacroOut::ok(Obj::bool_of(has), macro_state(st)?))
    }
}
lean_rt::prim! {
    fn m_resolve_namespace[C: Core](rt: MetaHost<C>, n: Obj, _ctx: MacroCtx, st: MacroSt) -> MacroOut<lean_rt::view::List<lean_rt::views::Name>> {
        let n = syntax::native_name_ref(&mut rt.host, n.borrow().downcast::<lean_rt::views::Name>().map_err(Trap)?);
        // Macro.Methods returns an empty overload list for an unknown namespace.
        let candidates = rt.elab().resolve_namespace(n).unwrap_or_default();
        let names: Vec<_> = candidates.into_iter().map(|c| syntax::lean_name_owned(&mut rt.host, c)).collect();
        Ok(MacroOut::ok(Obj::list_of(names.into_iter()), macro_state(st)?))
    }
}
lean_rt::prim! {
    fn m_resolve_global_name[C: Core](rt: MetaHost<C>, n: Obj, _ctx: MacroCtx, st: MacroSt)
        -> MacroOut<lean_rt::view::List<lean_rt::view::Prod<lean_rt::views::Name, lean_rt::view::List<lean_rt::view::Str>>>> {
        let n = syntax::native_name_ref(&mut rt.host, n.borrow().downcast::<lean_rt::views::Name>().map_err(Trap)?);
        let candidates = rt.elab().resolve_global(n);
        let mut result = Vec::with_capacity(candidates.len());
        for (candidate, fields) in candidates {
            let projections: Vec<_> = fields.into_iter().map(|field| Obj::string_of(&rt.elab().m.st_ref().names.display(field))).collect();
            result.push(Obj::pair(syntax::lean_name_owned(&mut rt.host, candidate), Obj::list_of(projections.into_iter())));
        }
        Ok(MacroOut::ok(Obj::list_of(result.into_iter()), macro_state(st)?))
    }
}

fn expand_go<C: Core>(e: &mut Elab<C>, unexpanded: &[crate::name::Name], s: &Stx, report: bool) -> crate::meta::R<Stx> {
    use crate::syntax::{Node, Syntax};
    let Node::Node(k, args) = &*s.0 else { return Ok(s.clone()) };
    // A quotation elaborates its own antiquotations. Its quoted syntax retains command and term macros as data.
    if unexpanded.contains(k) || super::syntax_cmds::quot::is_quotation_kind(&e.m.st_ref().names, *k) {
        return Ok(s.clone());
    }
    let expanded = e.with_ref(s, |me| match me.lean_meta_expand_macro(s) {
        Some(r) if report => me.check_deprecated_syntax(s).and(r).map(Some),
        r => r.transpose(),
    })?;
    if let Some(expanded) = expanded {
        return if report {
            e.with_macro_stack_entry(s, &expanded, |e| expand_go(e, unexpanded, &expanded, report))
        } else {
            expand_go(e, unexpanded, &expanded, report)
        };
    }
    let args = args.iter().map(|a| expand_go(e, unexpanded, a, report)).collect::<Result<Vec<_>, _>>()?;
    Ok(Syntax::with_info(Node::Node(*k, args), s.1))
}

/// A native simp origin as Lean's `Simp.Origin`.
fn native_origin<C: Core>(rt: &mut Rt<MetaHost<C>>, o: &super::simp_stats::Origin) -> Obj<lean_rt::views::SimpOrigin> {
    use super::simp_stats::Origin;
    match o {
        Origin::Decl { name, post, inv } => Obj::<lean_rt::views::SimpOrigin>::decl(syntax::lean_name_owned(&mut rt.host, *name), *post as u8, *inv as u8),
        Origin::Fvar(x) => Obj::<lean_rt::views::SimpOrigin>::fvar(handles::fvar_name(&mut rt.host, *x)),
        Origin::Stx { id, stx } => Obj::<lean_rt::views::SimpOrigin>::stx(syntax::lean_name_owned(&mut rt.host, *id), syntax::to_lean_owned(&mut rt.host, stx)),
        Origin::Other(n) => Obj::<lean_rt::views::SimpOrigin>::other(syntax::lean_name_owned(&mut rt.host, *n)),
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

/// Order visible imported handler entries newest-first in the current module's effective import order
/// (`ranks`), preserving within-module reverse declaration order and placing builtins (`usize::MAX`) last.
fn order_applicable_entries(imported: &mut [(u32, usize)], ranks: &FxHashMap<usize, usize>) {
    imported.sort_by_key(|&(_, m)| {
        if m == usize::MAX {
            std::cmp::Reverse(0usize)
        } else {
            std::cmp::Reverse(ranks.get(&m).map_or(1, |&pos| pos + 2))
        }
    });
}

#[cfg(test)]
mod region_header_cache_tests {
    use super::*;

    #[test]
    fn order_applicable_entries_respects_effective_import_order() {
        // Canonical leaf traversal loaded Common(0), B(1), A(2), Z(3), so `es.iter().rev()` visits
        // A's handlers before B's and the builtin last. A target importing A then B has effective
        // import order Common(pos 0), A(pos 1), B(pos 2), so B's handlers must precede A's while
        // preserving within-module reverse declaration order and keeping builtins last.
        let ranks: FxHashMap<usize, usize> = [(0, 0), (2, 1), (1, 2)].into_iter().collect();
        let mut entries = vec![
            (102, 2),          // A decl 2 (later in A)
            (101, 2),          // A decl 1 (earlier in A)
            (202, 1),          // B decl 2 (later in B)
            (201, 1),          // B decl 1 (earlier in B)
            (999, usize::MAX), // builtin
        ];
        order_applicable_entries(&mut entries, &ranks);
        let ordered: Vec<u32> = entries.into_iter().map(|(f, _)| f).collect();
        assert_eq!(ordered, vec![202, 201, 102, 101, 999]);
    }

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

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn task_switch_replay_preserves_fractional_heartbeats() {
        std::thread::Builder::new()
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(|| {
                use crate::meta::{MKind, Meta as Native};
                use crate::units::{Path, unit};

                let parts = |m: &mut Native| (m.heartbeats(), m.heartbeat_remainder());
                set_imports(&["Lean".into()]);
                let mut el = Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), Default::default()));
                let mut meta = Meta::enter(&mut el).expect("meta layer");
                let rt = &mut meta.rt;
                let m = &mut rt.elab().m;
                let one = m.st.lv.one();
                let ty = m.st.sort(one);
                let prop = m.st.prop();
                let mv = m.new_mvar(ty, MKind::Natural);
                let crate::expr::E::MVar(id) = m.st.get(mv) else { unreachable!() };
                let child_value = m.new_mvar(ty, MKind::Natural);
                let child = Box::new(TaskContext::created(rt));

                // Give each task its own assignment. Returning to either task
                // must replay its trail after undoing the other assignment.
                let m = &mut rt.elab().m;
                m.assign(id, prop);
                m.set_heartbeats(101);
                unit(Path::Store);
                let a = parts(m);
                assert_ne!(a.1, 0);
                let parent = TaskContext::switch(rt, Some(child), false, true);
                let m = &mut rt.elab().m;
                assert_eq!(m.assignment(id), None);
                m.assign(id, child_value);
                m.set_heartbeats(203);
                for _ in 0..5 { unit(Path::Store); }
                let b = parts(m);
                assert_ne!(a.1, b.1);

                // Restore only the whole counter as the runtime does. The
                // host's resumed fraction must exclude the switch itself.
                let before = crate::units::by_path()[Path::State as usize];
                let child = TaskContext::switch(rt, parent, false, false);
                lean_rt::obj::set_heartbeats(a.0);
                assert!(crate::units::by_path()[Path::State as usize] > before);
                assert_eq!(rt.elab().m.assignment(id), Some(prop));
                assert_eq!(parts(&mut rt.elab().m), a);
                let before = crate::units::by_path()[Path::State as usize];
                let parent = TaskContext::switch(rt, child, false, true);
                lean_rt::obj::set_heartbeats(b.0);
                assert!(crate::units::by_path()[Path::State as usize] > before);
                assert_eq!(rt.elab().m.assignment(id), Some(child_value));
                assert_eq!(parts(&mut rt.elab().m), b);
                let _ = TaskContext::switch(rt, parent, true, false);
                lean_rt::obj::set_heartbeats(a.0);
                let m = &mut rt.elab().m;
                assert_eq!(m.assignment(id), Some(prop));
                assert_eq!(parts(m), a);
                m.set_heartbeats(a.0);
                assert_eq!(parts(m), (a.0, 0));
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn pack_idx_flat_roundtrip_corruption_and_legacy_bincode() {
        let key = *blake3::hash(b"pack-key").as_bytes();
        let h1 = *blake3::hash(b"sec-1").as_bytes();
        let h2 = *blake3::hash(b"sec-2").as_bytes();
        let entries = vec![
            (h1, PackedSection { offset: 0, size: 4096, root_rel: 128, parts_rel: [1, 2, 3, 4] }),
            (h2, PackedSection { offset: 4096, size: 8192, root_rel: 256, parts_rel: [10, 20, 30, 0] }),
        ];
        let raw = encode_pack_idx(key, 12288, &entries);
        let (dk, dlen, dvec) = decode_pack_idx_vec(&raw).expect("flat vec decode");
        assert_eq!((dk, dlen), (key, 12288));
        assert_eq!(dvec, entries);
        let (mk, mlen, mmap) = decode_pack_idx_map(&raw).expect("flat map decode");
        assert_eq!((mk, mlen), (key, 12288));
        assert_eq!(mmap.len(), 2);
        assert_eq!(mmap[&h1], entries[0].1);
        assert_eq!(mmap[&h2], entries[1].1);

        // Corrupt byte, trailing byte, and truncated payload must all be rejected cleanly.
        let mut bad_byte = raw.clone();
        *bad_byte.last_mut().unwrap() ^= 1;
        assert!(decode_pack_idx_vec(&bad_byte).is_none());
        assert!(decode_pack_idx_map(&bad_byte).is_none());

        let mut trailing = raw.clone();
        trailing.push(0);
        assert!(decode_pack_idx_vec(&trailing).is_none());
        assert!(decode_pack_idx_map(&trailing).is_none());

        let truncated = &raw[..raw.len() - 1];
        assert!(decode_pack_idx_vec(truncated).is_none());
        assert!(decode_pack_idx_map(truncated).is_none());

        // Legacy bincode `.idx` must still decode seamlessly.
        let legacy = bincode::serialize(&(key, 12288usize, &entries)).unwrap();
        let (lk, llen, lvec) = decode_pack_idx_vec(&legacy).expect("legacy vec decode");
        assert_eq!((lk, llen), (key, 12288));
        assert_eq!(lvec, entries);
        let (lmk, lmlen, lmmap) = decode_pack_idx_map(&legacy).expect("legacy map decode");
        assert_eq!((lmk, lmlen), (key, 12288));
        assert_eq!(lmmap[&h2], entries[1].1);
    }

    #[test]
    fn digest_hasher_preserves_distinct_blake3_keys() {
        use std::hash::{BuildHasher, BuildHasherDefault};
        let bh = BuildHasherDefault::<DigestHasher>::default();
        let hashes: rustc_hash::FxHashSet<u64> = (0u32..100)
            .map(|i| {
                let d = *blake3::hash(&i.to_le_bytes()).as_bytes();
                bh.hash_one(d)
            })
            .collect();
        assert_eq!(hashes.len(), 100);
    }

    #[test]
    fn intern_name_matches_of_str_and_shares_prefixes() {
        let mut cache = FxHashMap::default();
        let mut by_addr = FxHashMap::default();
        for s in ["", "Init", "Mathlib.Algebra.Group.Defs", "Mathlib.Algebra.Group.Basic", "A..B"] {
            let expected = Obj::<lean_rt::views::Name>::of_str(s);
            let got = intern_name(&mut cache, &mut by_addr, s);
            assert!(got.eq(expected.borrow()), "name mismatch for {s:?}");
            assert_eq!(got.hash(), expected.borrow().hash(), "hash mismatch for {s:?}");
            assert_eq!(by_addr.get(&got.addr()).map(|v| v.as_ref()), Some(s), "by_addr mismatch for {s:?}");
        }
        // Sibling modules share the exact same persistent parent Name node.
        let defs = intern_name(&mut cache, &mut by_addr, "Mathlib.Algebra.Group.Defs");
        let basic = intern_name(&mut cache, &mut by_addr, "Mathlib.Algebra.Group.Basic");
        let group = intern_name(&mut cache, &mut by_addr, "Mathlib.Algebra.Group");
        assert_eq!(defs.erase().field(0).addr(), group.erase().addr());
        assert_eq!(basic.erase().field(0).addr(), group.erase().addr());
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn parsed_header_cache_is_task_local_and_command_gated() {
        std::thread::Builder::new()
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(|| {
                type Native = crate::meta::Meta;
                set_imports(&["Lean".into()]);
                let mut el = Elab::new(Native::new(
                    crate::env::Store::empty(),
                    crate::env::Env::new(Vec::new()),
                    Default::default(),
                ));
                let mut meta = Meta::enter(&mut el).expect("meta layer");
                let rt = &mut meta.rt;
                let parse_fn = fun(rt, "Lean.parseImports'");
                let file = Obj::string("Test.lean");

                // Outside a command (`rt.host.command == false`), `parseImports'` must not cache.
                rt.host.command = false;
                rt.host.parsing.parsed_header = None;
                let _ = rt.call_objs(parse_fn, vec![Obj::string("import A\ndef x := 1"), file.clone(), Obj::scalar(0)]).unwrap();
                assert!(rt.host.parsing.parsed_header.is_none());

                // Inside a command, parent populates its own cache entry.
                rt.host.command = true;
                let parent_src = "import Parent.One\ndef p := 1";
                let _ = rt.call_objs(parse_fn, vec![Obj::string(parent_src), file.clone(), Obj::scalar(0)]).unwrap();
                let parent_header_addr = rt.host.parsing.parsed_header.as_ref().expect("parent cached").2.borrow().addr();

                // Switching to a freshly forked child task starts with an empty cache and preserves parent's entry.
                let parent_ctx = TaskContext::switch(rt, None, false, true);
                assert!(rt.host.parsing.parsed_header.is_none(), "child task must start with empty parsed_header");
                assert!(rt.host.command, "forked task inherits command flag");

                let child_src = "import Child.Two\ndef c := 2";
                let _ = rt.call_objs(parse_fn, vec![Obj::string(child_src), file.clone(), Obj::scalar(0)]).unwrap();
                let child_header_addr = rt.host.parsing.parsed_header.as_ref().expect("child cached").2.borrow().addr();
                assert_ne!(child_header_addr, parent_header_addr);

                // Switching back to parent restores parent's cached header untouched.
                let child_ctx = TaskContext::switch(rt, parent_ctx, false, false);
                let restored = rt.host.parsing.parsed_header.as_ref().expect("parent cache preserved");
                assert_eq!(restored.0.borrow().as_str(), parent_src);
                assert_eq!(restored.2.borrow().addr(), parent_header_addr);

                // Switching back to child restores child's cached header.
                let parent_ctx2 = TaskContext::switch(rt, child_ctx, false, true);
                let child_restored = rt.host.parsing.parsed_header.as_ref().expect("child cache preserved");
                assert_eq!(child_restored.0.borrow().as_str(), child_src);
                assert_eq!(child_restored.2.borrow().addr(), child_header_addr);

                // Finish child and return to parent.
                let _ = TaskContext::switch(rt, parent_ctx2, true, false);
                rt.host.command = false;
                rt.host.parsing.parsed_header = None;
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn lean_record_extra_mod_use_inside_realization_does_not_unhide_proof_use() {
        let mut elab = crate::elab::Elab::new(crate::meta::Meta::new(
            crate::env::Store::empty(),
            crate::env::Env::new(Vec::new()),
            Default::default(),
        ));
        let mut mods = crate::modules::Modules::from_import_graph(&[vec![]], &[false]);
        mods.current = Some(0);
        elab.m.modules = Some(mods);
        let module = elab.m.st.names.of("Init.Omega");
        let proof = elab.m.st.names.of("proofOmega");
        let owner = elab.m.st.names.of("realizedOwner");
        let key = (module, false, false);
        elab.command.mod_uses.record(key, Some(proof), crate::record::MODULE_LAYER);
        elab.command.mod_uses.settle();
        assert!(elab.command.mod_uses.hidden(key, None));
        elab.realizing.push(owner);
        let empty: Obj<lean_rt::view::Array<Any>> = Obj::array(std::iter::empty()).downcast().unwrap();
        elab.take_lean_record(crate::record::Record::ExtraModUse { module, exported: false, meta: false }, &empty);
        elab.realizing.pop();
        elab.command.mod_uses.settle();
        assert!(elab.command.mod_uses.hidden(key, None));
        assert!(!elab.command.mod_uses.hidden(key, Some(proof)));
    }

    #[test]
    fn startup_pack_creation_enabled_when_host_page_exceeds_artifact_page() {
        assert!(!should_create_startup_pack(false, false, 4096));
        assert!(should_create_startup_pack(true, false, 4096));
        assert!(should_create_startup_pack(false, true, 4096));
        assert!(should_create_startup_pack(false, false, 16384));
        assert!(should_create_startup_pack(false, false, 65536));
    }

    #[test]
    fn region_pack_budget_uses_byte_cap_on_large_pages_and_count_on_4k() {
        assert_eq!(region_pack_budget_for_page_size(4096), RegionPackBudget::Count(2));
        assert_eq!(
            region_pack_budget_for_page_size(16384),
            RegionPackBudget::Bytes(REGION_PACK_MAX_BYTES_LARGE_PAGE),
        );
        assert_eq!(
            region_pack_budget_for_page_size(65536),
            RegionPackBudget::Bytes(REGION_PACK_MAX_BYTES_LARGE_PAGE),
        );
    }

    #[test]
    fn prune_region_packs_byte_budget_keeps_two_mathlib_plus_toolchain_and_evicts_lru() {
        let dir = crate::cli::TempDir::new("leap-region-pack-prune");
        let write_pack = |stem: &str, bytes: usize, age_secs: u64| {
            let p = dir.path().join(format!("{stem}.pack"));
            let i = dir.path().join(format!("{stem}.idx"));
            std::fs::write(&p, vec![0u8; bytes]).unwrap();
            std::fs::write(&i, b"idx").unwrap();
            let t = std::time::SystemTime::now() - std::time::Duration::from_secs(age_secs);
            std::fs::File::options().write(true).open(&p).unwrap().set_modified(t).unwrap();
        };

        // Two Mathlib packs (2300 each) + toolchain pack (1500) = 6100 <= 8000: all three stay.
        write_pack("mathlib-a", 2300, 300);
        write_pack("mathlib-b", 2300, 200);
        write_pack("toolchain", 1500, 100);
        prune_region_packs(dir.path(), "toolchain", RegionPackBudget::Bytes(8000));
        assert!(dir.path().join("mathlib-a.pack").exists());
        assert!(dir.path().join("mathlib-b.pack").exists());
        assert!(dir.path().join("toolchain.pack").exists());

        // Adding a fourth 2300-byte pack (8400 > 8000) evicts only the oldest (mathlib-a).
        write_pack("mathlib-c", 2300, 10);
        prune_region_packs(dir.path(), "mathlib-c", RegionPackBudget::Bytes(8000));
        assert!(!dir.path().join("mathlib-a.pack").exists());
        assert!(!dir.path().join("mathlib-a.idx").exists());
        assert!(dir.path().join("mathlib-b.pack").exists());
        assert!(dir.path().join("toolchain.pack").exists());
        assert!(dir.path().join("mathlib-c.pack").exists());

        // keep_stem always survives even when it alone exceeds max_bytes.
        prune_region_packs(dir.path(), "mathlib-c", RegionPackBudget::Bytes(1000));
        assert!(dir.path().join("mathlib-c.pack").exists());
        assert!(!dir.path().join("mathlib-b.pack").exists());
        assert!(!dir.path().join("toolchain.pack").exists());
    }

    #[test]
    fn saved_scope_host_round_trips_all_modes_and_preserves_converted_syntax() {
        let (mut rt, _im) = load_rt::<crate::meta::Meta>(Images::new(Vec::new()), None);
        let mut elab = Elab::new(crate::meta::Meta::new(
            crate::env::Store::empty(),
            crate::env::Env::new(Vec::new()),
            Default::default(),
        ));
        let kind_name = elab.m.st.names.of("test.kind");
        let macro_name = elab.m.st.names.of("test.macro");
        let realizing_name = elab.m.st.names.of("test.realizing");
        let outer_node = crate::syntax::Syntax::node(
            kind_name,
            vec![crate::syntax::Syntax::atom("outer")],
        );
        let inner_node = crate::syntax::Syntax::node(
            macro_name,
            vec![crate::syntax::Syntax::atom("inner")],
        );
        let outer_src = persistent_source("def outer := 1\n");
        let inner_src = persistent_source("def inner := 2\n");
        fn empty_phm<K, V>() -> Obj<lean_rt::views::PhmNode<K, V>> {
            Obj::<lean_rt::views::PhmNode<K, V>>::entries(Obj::array_of(
                (0..32).map(|_| Obj::<lean_rt::views::PhmEntry<K, V, lean_rt::views::PhmNode<K, V>>>::null()),
            ))
        }
        fn empty_pa<T>() -> Obj<lean_rt::views::PersistentArray<T>> {
            Obj::<lean_rt::views::PersistentArray<T>>::new(
                Obj::<lean_rt::views::PersistentArrayNode<T>>::leaf(Obj::array_of(std::iter::empty())),
                Obj::array_of(std::iter::empty()),
                Obj::small(0),
                5,
                Obj::small(0),
            )
        }
        let dummy_core = rt.new_ref(Obj::<lean_rt::views::CoreState>::new(
            Obj::scalar(0),
            Obj::small(0),
            Obj::<lean_rt::views::NameGenerator>::new(Obj::<lean_rt::views::Name>::of_str("_uniq"), Obj::small(1)),
            Obj::<lean_rt::views::DeclNameGenerator>::new(
                Obj::<lean_rt::views::Name>::anonymous_impl(),
                Obj::small(1),
                Obj::list_of(std::iter::empty()),
            ),
            Obj::scalar(0),
            Obj::<lean_rt::views::CoreCache>::new(empty_phm(), empty_phm()),
            Obj::scalar(0),
            Obj::<lean_rt::views::MessageLog>::new(empty_pa(), empty_pa(), Obj::<lean_rt::views::TreeImpl<_, _>>::leaf()),
            Obj::<lean_rt::views::InfoState>::new(true, empty_phm(), empty_phm(), empty_pa()),
            Obj::array_of(std::iter::empty()),
        ));

        rt.with_replaced_elab(&mut elab, |rt| {
            rt.host.source = outer_src.clone();
            // Populate `converted` directly via `to_lean_owned` (non-empty `args`, `last_cmd_stx` unset)
            // so the post-exit identity check exercises `converted` itself rather than `last_cmd_stx`.
            let before_obj = syntax::to_lean_owned(&mut rt.host, &outer_node);
            assert!(syntax::to_lean_owned(&mut rt.host, &outer_node).borrow().same(before_obj.borrow()));

            for mode in [ScopeHostMode::Isolated, ScopeHostMode::Command, ScopeHostMode::CommandSession] {
                rt.host.command = true;
                rt.host.forward_depth = 3;
                rt.host.lean_frames = 2;
                let _ = rt.host.replace_core_state(Some(dummy_core.clone()));
                rt.host.realizing = vec![Some(realizing_name)];
                rt.host.adds_native = Some("testAttr".into());
                rt.host.forwarding_parser_entries = true;
                rt.host.realize_scope = Some(std::rc::Rc::new(std::cell::RefCell::new(RealizeRunScope {
                    depth: 4,
                    runs: 7,
                    lmvar_counts: vec![1, 2],
                })));
                rt.host.lean_commands = 5;
                rt.host.command_aux = 9;
                rt.host.log_at_kernel_refusal = Some("outer refusal".into());
                rt.host.expanded_macro_decls = vec![macro_name];
                rt.host.source_text = Some((std::sync::Arc::from("def outer := 1\n"), outer_src.clone()));
                rt.host.last_cmd_stx = Some((outer_src.clone(), outer_node.clone(), before_obj.clone()));

                let saved = SavedScopeHost::enter(&mut rt.host, 1, 2, mode);

                // Every mode clears the shared per-scope host state.
                assert!(!rt.host.command);
                assert_eq!(rt.host.forward_depth, 0);
                assert_eq!(rt.host.lean_frames, 0);
                assert!(rt.host.core_state().is_none());
                assert!(!CORE_STATE_ACTIVE.with(std::cell::Cell::get));
                assert!(rt.host.realizing.is_empty());
                assert!(rt.host.adds_native.is_none());
                assert!(!rt.host.forwarding_parser_entries);

                // `realize_scope` advances depth only in `Isolated`.
                let depth_inside = rt.host.realize_scope.as_ref().unwrap().borrow().depth;
                assert_eq!(depth_inside, if mode == ScopeHostMode::Isolated { 5 } else { 4 });

                // Command-session fields are cleared only in `CommandSession`.
                if mode == ScopeHostMode::CommandSession {
                    assert_eq!(rt.host.lean_commands, 0);
                    assert_eq!(rt.host.command_aux, 0);
                    assert!(rt.host.log_at_kernel_refusal.is_none());
                    assert!(rt.host.expanded_macro_decls.is_empty());
                    assert!(rt.host.source_text.is_none());
                    assert!(rt.host.last_cmd_stx.is_none());

                    // Converting a non-empty syntax node on another source text inside a nested
                    // CommandSession resets the inner `converted` table and must not disturb the
                    // outer command's `converted` cache.
                    let prev_src = std::mem::replace(&mut rt.host.source, inner_src.clone());
                    let _ = syntax::to_lean_owned(&mut rt.host, &inner_node);
                    rt.host.source = prev_src;
                } else {
                    assert_eq!(rt.host.lean_commands, 5);
                    assert_eq!(rt.host.command_aux, 9);
                    assert_eq!(rt.host.log_at_kernel_refusal.as_deref(), Some("outer refusal"));
                }

                // Mutate inside the nested scope to confirm `exit` restores rather than preserves inner writes.
                rt.host.command = true;
                rt.host.forward_depth = 99;
                rt.host.lean_frames = 88;
                rt.host.forwarding_parser_entries = true;
                if mode == ScopeHostMode::CommandSession {
                    rt.host.lean_commands = 42;
                    rt.host.command_aux = 77;
                }

                saved.exit(&mut rt.host);

                assert!(rt.host.command);
                assert_eq!(rt.host.forward_depth, 3);
                assert_eq!(rt.host.lean_frames, 2);
                assert!(rt.host.core_state().is_some());
                assert!(CORE_STATE_ACTIVE.with(std::cell::Cell::get));
                assert_eq!(rt.host.realizing, vec![Some(realizing_name)]);
                assert_eq!(rt.host.adds_native.as_deref(), Some("testAttr"));
                assert!(rt.host.forwarding_parser_entries);
                assert_eq!(rt.host.realize_scope.as_ref().unwrap().borrow().depth, 4);
                assert_eq!(rt.host.lean_commands, 5);
                assert_eq!(rt.host.command_aux, 9);
                assert_eq!(rt.host.log_at_kernel_refusal.as_deref(), Some("outer refusal"));
                assert_eq!(rt.host.expanded_macro_decls, vec![macro_name]);
                assert!(rt.host.source_text.is_some());
                assert!(rt.host.last_cmd_stx.is_some());
                // Outer non-empty syntax node still hits `converted` directly (bypassing `last_cmd_stx`)
                // and returns the exact same Lean object after the nested scope exits.
                let after_obj = syntax::to_lean_owned(&mut rt.host, &outer_node);
                assert!(after_obj.borrow().same(before_obj.borrow()));
            }
            let _ = rt.host.replace_core_state(None);
        });
    }
}
