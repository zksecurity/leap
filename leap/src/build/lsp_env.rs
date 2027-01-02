//! Single-module incremental elaboration session for the LSP file worker (`leap-elab lsp-worker`).
//!
//! Reuses the file-build driver's dependency snapshot, kernel bootstrap image, parser tables,
//! and command elaboration loop, adding per-command `CommandSnapshot` checkpoints and
//! Option A kernel rollback (`rollback_module` + `begin_module` + prefix re-submit) so edits
//! re-elaborate only from the first changed command onward.
#![forbid(unsafe_code)]
use std::sync::Arc;
use super::artifacts::Artifacts;
use super::checkpoint;
use super::deps::{DependencySet, SetText};
use super::driver::{
    self, CommandParser, Cx, Lent, SET_DATA, SET_PARTIAL_AXIOMS, SET_UNEXPOSED_DEFS, Stages, apply_parser_effects,
    deps_snapshot_with_progress, enter_module, install_dependencies, lean_exception, message,
    prepare_dependencies, replay_projected_modules, submit_declarations, visible_renames,
};
use super::layout::Layout;
use super::plan;
use crate::artifact::Hash;
use crate::elab::app::CommandElabSnapshot;
use crate::elab::lean_meta::{self, FrontendLinterCheckpoint};
use crate::elab::log::{Message as LogMessage, Severity};
use crate::lsp::file_map::{FileMap, first_diff_pos};
use crate::lsp::protocol::{
    DiagnosticSeverity, LeanDiagnostic, LeanDiagnosticTag, Range,
};
use crate::name::Name;
use crate::parse::module::{Frontend, Mark as FileMark, Saved as FrontendSaved};
use crate::parse::parsers::{AliasInfo, Src};
use crate::parse::state::{Entry as ParserEntry, Export as ParserExport};
use rustc_hash::{FxHashMap, FxHashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

/// Workspace set directory and layout passed to the worker so missing-import formatting can
/// identify leap-built roots (without on-disk `.olean` files) lazily on the error path.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub(crate) struct WorkspaceRootIndex {
    pub ws_set_dir: PathBuf,
    pub layout: plan::WorkspaceLayout,
}

/// Inputs needed to initialize an incremental LSP session for one open Lean file.
#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct SessionConfig {
    /// Dependency set directory containing the file's imports (`.lake/leap/set` or toolchain set).
    pub set_dir: PathBuf,
    /// Document URI (`file:///...` or `untitled:...`).
    pub uri: String,
    /// Absolute path of the open file (or synthetic path for untitled buffers).
    pub file_path: PathBuf,
    /// Lean module name for this file (e.g. `CompPoly.Fields.BabyBear.Basic` or `_untitled`).
    pub module_name: String,
    /// Resolved Lake module settings JSON (as `Plan::settings()` produces), if in a Lake workspace.
    pub settings: Option<String>,
    /// Native shared libraries for precompiled modules (`Plan::native_files`), if any.
    pub natives: std::collections::HashMap<String, PathBuf>,
    /// Precompiled module names from the Lake plan.
    pub precompiled: Vec<String>,
    /// The modules of the plugins of the file's library, whose initializers run, in the order in which Lean loads them.
    pub plugins: Vec<String>,
    /// Lean `.olean` search path (`Lean.initSearchPath`: `LEAN_PATH` + `<toolchain>/lib/lean`).
    pub olean_search_path: Vec<String>,
    /// Workspace dependency set and layout for lazy built-root lookup on missing-import errors.
    pub workspace_roots: Option<WorkspaceRootIndex>,
    /// Whether the LSP client supports `isSilent` diagnostics.
    pub silent_diagnostic_support: bool,
    /// Raw `InitializeParams` JSON forwarded from the client (for `LeapServer`).
    pub init_params_json: String,
    /// Whether the client advertises `initializationOptions.hasWidgets`.
    pub has_widgets: bool,
}

/// Events streamed by `LspSession::elaborate` back to the worker loop.
pub(crate) enum ElaborateEvent {
    Progress { start_byte: usize, end_byte: usize },
    Diagnostics { diagnostics: Vec<LeanDiagnostic>, is_incremental: bool },
    Fatal { diagnostics: Vec<LeanDiagnostic> },
}

/// Interactive work serviced cooperatively between commands during `LspSession::elaborate`.
pub(crate) enum CooperativeAction {
    Request { id: crate::lsp::jsonrpc::RequestId, method: String, params_json: String },
    DropCodeActionDoc(crate::lsp::jsonrpc::RequestId),
    RpcKeepAlive(String),
    RpcRelease(String),
}

/// Result of one resumable step of background `$/leap/moduleRefs` collection.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum ModuleRefsStep {
    /// Encoded the references of one snapshot; more snapshots or the message remain.
    Pending,
    /// The `$/leap/moduleRefs` JSON payload of all snapshots.
    Ready(String),
}

/// Whether an interactive request reads command diagnostics (kernel refusals / deferred linters)
/// and therefore must flush pending kernel checks before answering.
pub(crate) fn request_needs_diagnostics(method: &str, params_json: &str) -> bool {
    match method {
        "textDocument/codeAction" | "codeAction/resolve" => true,
        "$/lean/rpc/call" => serde_json::from_str::<serde_json::Value>(params_json)
            .ok()
            .and_then(|v| {
                v.get("method")
                    .and_then(serde_json::Value::as_str)
                    .map(|m| m == "Lean.Widget.getInteractiveDiagnostics")
            })
            .unwrap_or(true),
        _ => false,
    }
}

/// Result of elaborating a document version.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ElaborateOutcome {
    Done {
        reused_commands: usize,
        elaborated_commands: usize,
        kernel_resubmitted: usize,
    },
    Cancelled {
        /// Byte offset of the last surviving elaborated snapshot after rollback.
        valid_end: usize,
        /// Cooperative request taken from the worker queue before cancellation interrupted its
        /// pending-lint drain, returned so the worker's `Cancel`/`DidChange` arms answer it.
        interrupted_request: Option<(crate::lsp::jsonrpc::RequestId, String, String)>,
    },
    /// The file's header (`module` / `prelude` / `import`s) changed; watchdog must restart the worker.
    HeaderChanged,
    /// A header or internal failure stopped this document version. Fatal diagnostics were emitted.
    Fatal,
}

/// `LEAP_LOG_STARTUP`: the wall time of an LSP startup phase on stderr.
pub(crate) fn lsp_phase(name: &str) {
    use std::sync::Mutex;
    static LAST: Mutex<Option<std::time::Instant>> = Mutex::new(None);
    if std::env::var_os("LEAP_LOG_STARTUP").is_none() { return; }
    let now = std::time::Instant::now();
    let mut last = LAST.lock().unwrap();
    let ms = last.map_or(0, |l| now.duration_since(l).as_millis());
    *last = Some(now);
    eprintln!("lsp phase {name}: {ms} ms");
}

/// Snapshot captured at a command boundary (index 0 = post-header, index i+1 = after command i).
struct CommandSnapshot {
    /// Whether the command ends the file (`Frontend::is_terminal`): what comes after it is no command's.
    terminal: bool,
    /// Byte offset where the command ended (including trailing whitespace: `fe.file.pos`).
    raw_end: usize,
    /// Byte offset where the command's last token ended (`stx.tail_pos()`), or `raw_end` for post-header.
    token_end: usize,
    /// How the command was parsed; none for the header, which every edit parses again.
    parsed: Option<crate::parse::module::Parsed>,
    elab: CommandElabSnapshot,
    linters: FrontendLinterCheckpoint,
    kernel: Option<crate::kernel::worker::KernelCommandCheckpoint>,
    /// Whether this command's declarations completed kernel checking cleanly (so its snapshot
    /// diagnostics and `consts` reflect the kernel's verdict and may be reused across edits).
    kernel_checked: bool,
    fe_saved: FrontendSaved,
    file_mark: FileMark,
    parser_entries_len: usize,
    registered_parser_decls_len: usize,
    consts_len: usize,
    /// Diagnostics emitted by this command (or header diagnostics for snapshot 0).
    diagnostics: Vec<LeanDiagnostic>,
    /// The command's frozen input, shared by interactive queries and reference scans.
    snap_input: Option<lean_meta::EditorInput>,
    /// Prebuilt `LeapServer.PreparedCmdSnap` cached across incremental `ensure_document` calls.
    prepared_snap: Option<lean_rt::obj::Obj>,
    /// The command's entry of the `parts` of `$/leap/moduleRefs`, encoded once: the message for a long file is then only
    /// put together after an edit, and the next edit doesn't wait for it.
    cached_refs: Option<String>,
    /// Cached raw semantic tokens (`LeanSemanticToken`s) extracted from `snap_input` for
    /// incremental `semanticTokens/full` and `semanticTokens/range`; cleared wherever the
    /// snapshot's syntax or info trees change (same sites as `cached_refs`).
    cached_semantic_tokens: Option<Vec<lean_meta::RawSemanticToken>>,
    /// Cached `Widget.InteractiveDiagnostic` objects for this command (preserves RPC identity across edits below).
    interactive_diags: Vec<lean_rt::obj::Obj>,
    /// The command's theorem when another process elaborates its proof. What asks for the proof here has it from this.
    proof: Option<Deferred>,
}

/// A command whose kernel checks and linters end after it.
struct PendingKernel {
    snap_idx: usize,
    cmd_start: usize,
    env_len: usize,
    extra_names: Vec<crate::name::Name>,
    lint: Option<crate::elab::lean_meta::PendingCommandLint>,
    shown: Option<Shown>,
    /// Whether the command's syntax isn't complete and the parser's error for it is shown.
    parse_error: bool,
}
/// What was published of a command when its elaboration ended, before its kernel checks and linters. Its finished
/// messages take the place of these.
struct Shown {
    /// The command's own messages and those of its report.
    messages: [Vec<Rc<LogMessage>>; 2],
    /// How many of each are final.
    known: [usize; 2],
    /// How many the snapshot has of them.
    diagnostics: usize,
    interactive: usize,
}

/// What the kernel and the linters get once the proofs before it are there.
enum Later {
    Proof(usize),
    Command { entry: PendingKernel, heap_start: usize },
}

/// A theorem that has its statement: its proof with the state it starts from, and its command as the linters get it.
struct Deferred {
    proof: lean_meta::proof_worker::Pending,
    command: lean_meta::PendingCommandLint,
    /// What the parser said of the command.
    parsed: Vec<Rc<LogMessage>>,
    parse_error: bool,
    env_len: usize,
    /// The proof that a copy sent, or why it gave it back.
    answer: Option<Result<Vec<u8>, String>>,
}

impl CommandSnapshot {
    fn input(&mut self, e: &mut crate::elab::Elab<crate::meta::Meta>) -> Option<lean_rt::obj::Obj> {
        self.snap_input.as_mut()?.read(e).ok()
    }
}

#[derive(Clone, PartialEq, Eq)]
struct ParsedHeaderKey {
    is_module: bool,
    imports: Vec<(String, bool, bool, bool)>,
}

impl ParsedHeaderKey {
    fn from_imports(is_module: bool, imports: &[plan::Import]) -> Self {
        Self {
            is_module,
            imports: imports
                .iter()
                .map(|i| (i.module.clone(), i.import_all, i.is_exported, i.is_meta))
                .collect(),
        }
    }
}

/// Tells the client of the first errors of a command that isn't finished.
struct OfRunningCommand { told: Box<dyn FnMut(Vec<Rc<LogMessage>>)> }

impl crate::elab::log::RunningErrors for OfRunningCommand {
    /// After as many errors Lean ends a file (`maxErrors`).
    fn room(&self, told: usize) -> usize { crate::elab::log::DEFAULT_MAX_ERRORS.saturating_sub(told) }
    fn tell(&mut self, new: Vec<Rc<LogMessage>>) { (self.told)(new) }
    /// The client's are replaced by what it is sent at the command's end.
    fn begin(&mut self) {}
}

/// Long-lived incremental elaboration session inside one `lsp-worker` process.
pub(crate) struct LspSession {
    cx: Cx,
    fe: Lent<Frontend>,
    aliases: Arc<FxHashMap<Name, AliasInfo>>,
    native_module: crate::kernel::worker::NativeModule,
    consts: Vec<crate::env::Const>,
    parser_entries: Vec<(Option<Name>, ParserEntry)>,
    registered_parser_decls: Vec<Name>,
    snapshots: Vec<CommandSnapshot>,
    /// The proofs that copies of this process elaborate; none where proofs stay in place.
    beside: Option<super::beside::Beside>,
    /// Set in a twin of the file's process.
    twin: Option<super::beside::Twin>,
    /// Snapshots an edit took back. Freeing the info trees of a long file takes longer than elaborating a short proof, so
    /// [`Self::push_snapshot`] frees them bit by bit.
    discarded: Vec<CommandSnapshot>,
    /// Whether what else the snapshots of `discarded` held is still to be reclaimed once they are gone.
    collect_taken_back: bool,
    header_key: ParsedHeaderKey,
    header_end: usize,
    last_text: String,
    /// Whether no pass has run since the session was opened, on `last_text`.
    untouched: bool,
    uri: String,
    module_name: String,
    doc_version: i64,
    /// Rust `FileMap` for `doc_version`, updated at the start of `elaborate`.
    doc_file_map: FileMap,
    /// True once `self.snapshots` holds a valid prefix of `doc_version` (post header check & rollback).
    snapshots_valid_for_version: bool,
    file_path_str: String,
    silent_diagnostic_support: bool,
    has_widgets: bool,
    init_params_obj: Option<lean_rt::obj::Obj>,
    lean_file_map: Option<lean_rt::obj::Obj>,
    sticky_messages: Vec<String>,
    cached_doc: Option<lean_rt::obj::Obj>,
    /// The error of `doc_version`'s header when it doesn't parse: requests then see a document of this error alone, not
    /// the last pass's.
    broken_header: Option<BrokenHeader>,
    /// Whether elaboration of `doc_version` has completed through EOF and drained pending kernel/lint work.
    doc_complete: bool,
    /// Persistent `Lean.Server.FileWorker.InlayHintState` carried across requests and edits.
    inlay_hint_state: Option<lean_rt::obj::Obj>,
    /// True when an edit arrived while `inlay_hint_state` was `None` (no inlay hints served yet),
    /// so lazy initialization starts with `isFirstRequestAfterEdit := true`.
    inlay_hint_pending_first_after_edit: bool,
    /// Pre-edit `EditableDocument` snapshots keyed by client request id, saved when phase 1 of a
    /// `codeAction` / `codeAction/resolve` returns `__leapQueryModule`, taken on finish, and
    /// dropped on cancellation (matching stock `Lean/Server/Requests.lean:179-182`).
    code_action_docs: FxHashMap<crate::lsp::jsonrpc::RequestId, lean_rt::obj::Obj>,
    /// Temporary working directory (persisted terms backing file), cleaned up on drop.
    work_dir: PathBuf,
    /// Where the template the session's worker was forked from takes what the worker learned.
    learned_dir: PathBuf,
    /// Shared reader lease on the workspace dependency set keeping restored artifacts unpruned while open.
    #[allow(dead_code)]
    set_reader_lease: Option<super::deps::SetLock>,
    /// Cache lease on a preloaded workspace-prefix kernel image when `LspSession::enter` reused one.
    #[allow(dead_code)]
    ws_kernel_lease: Option<std::fs::File>,
}

impl Drop for LspSession {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.work_dir);
    }
}

/// The layer of a set of layers `layers` a module at `target` (its place in the set, none for one it lacks) builds
/// over: the base layer (the dependency set the workspace's own modules were built over), or the toolchain's below it,
/// so that every module of a layer shares that layer's snapshot.
fn layer_split(layers: super::deps::Layers, target: Option<usize>) -> usize {
    if target.is_some_and(|i| i < layers.base) { layers.toolchain } else { layers.base }
}

/// The base of a file's session in its dependency set: what a template of workers over that set loads.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) enum BaseOf {
    /// The set's first modules, this many: the layer the file builds over ([`layer_split`]), which the set's modules
    /// after it were built over.
    Layer(usize),
    /// The set's modules but these: a file and the modules of the set that import it, when the set's modules after
    /// its layer were not all built over it (a set of several batches).
    Excluding(Vec<String>),
}

/// The base `of` of the dependency set `set`, and the set's modules after it (none for [`BaseOf::Excluding`]).
fn base_set(mut set: DependencySet, of: &BaseOf) -> (DependencySet, Vec<super::deps::Module>) {
    match of {
        BaseOf::Layer(prefix_len) => {
            let suffix = set.modules.split_off(*prefix_len);
            // The prefix is a layer over the toolchain's, whose layers below it stay.
            set.layers = set.layers.map(|l| super::deps::Layers { toolchain: l.toolchain, base: *prefix_len });
            (set, suffix)
        }
        BaseOf::Excluding(excluded) => {
            set.modules.retain(|m| !excluded.contains(&m.header.module));
            (set, Vec::new())
        }
    }
}

/// Partition `set` for the session of `target_module` importing `direct_imports`, with the plugins `plugins`: its base
/// ([`BaseOf`]), the strict transitive import closure of both among the set's modules after the base (which the session restores),
/// and the others of them.
fn partition_dependency_set(
    set: DependencySet,
    target_module: &str,
    direct_imports: &[plan::Import],
    plugins: &[String],
) -> Result<(DependencySet, BaseOf, Vec<super::deps::Module>, Vec<super::deps::Module>), Vec<String>> {
    let all_index: FxHashMap<String, usize> = set
        .modules
        .iter()
        .enumerate()
        .map(|(i, m)| (m.header.module.clone(), i))
        .collect();

    let missing: Vec<String> = direct_imports.iter().map(|i| &i.module).chain(plugins).filter(|m| !all_index.contains_key(*m)).cloned().collect();
    if !missing.is_empty() {
        return Err(missing);
    }

    // The layer `target_module` builds over, which keeps all of the toolchain in `base` so builtin parser
    // initializers are always present and its snapshot is reused.
    let prefix_len = match set.layers {
        Some(layers) => layer_split(layers, all_index.get(target_module).copied()),
        None => all_index.get(target_module).copied().unwrap_or(set.modules.len()),
    };
    let suffix = &set.modules[prefix_len..];

    // Collect the strict transitive import closure of `direct_imports` and `plugins` that lives in `suffix`.
    let suffix_map: FxHashMap<&str, usize> = suffix.iter().enumerate().map(|(i, m)| (m.header.module.as_str(), i)).collect();
    let mut needed = vec![false; suffix.len()];
    let mut stack: Vec<usize> = Vec::new();
    for name in direct_imports.iter().map(|i| &i.module).chain(plugins) {
        if let Some(&idx) = suffix_map.get(name.as_str())
            && !needed[idx]
        {
            needed[idx] = true;
            stack.push(idx);
        }
    }
    while let Some(idx) = stack.pop() {
        for dep in &suffix[idx].header.direct {
            if let Some(&j) = suffix_map.get(dep.module.as_str())
                && !needed[j]
            {
                needed[j] = true;
                stack.push(j);
            }
        }
    }

    // If every needed module in `suffix` was built over the set (`DependencySet::built_over_itself`), the session restores
    // them over the prefix, which every file of the workspace shares. Otherwise (e.g. multi-batch `.lake/leap/set`),
    // the base is all of the set but `target_module` and the modules that transitively import it.
    let compatible = set.built_over_itself(&(prefix_len..set.modules.len()).filter(|i| needed[i - prefix_len]).collect::<Vec<_>>());
    let of = if compatible {
        BaseOf::Layer(prefix_len)
    } else {
        let mut exclude: FxHashSet<String> = FxHashSet::default();
        exclude.insert(target_module.to_owned());
        for m in suffix {
            if exclude.contains(&m.header.module) || m.header.direct.iter().any(|d| exclude.contains(&d.module)) {
                exclude.insert(m.header.module.clone());
            }
        }
        let mut excluded: Vec<String> = exclude.into_iter().collect();
        excluded.sort();
        BaseOf::Excluding(excluded)
    };
    let (base, suffix) = base_set(set, &of);
    let (extra, rest): (Vec<_>, Vec<_>) = suffix.into_iter().enumerate().partition(|(i, _)| needed[*i]);
    Ok((base, of, extra.into_iter().map(|(_, m)| m).collect(), rest.into_iter().map(|(_, m)| m).collect()))
}

/// Where Lean looks for the `.olean` of `module`, whether it is there or not (`findOLean`).
/// Where Lean looks for a module with extension `ext` (`Lean/Util/Path.lean:findWithExt` — used by both
/// `findOLean` and `findLean`): the first directory of `search_path` containing `root/` or `root.{ext}`,
/// or listed in `built` (leap's virtual `.olean` roots), joined with the module's relative path whether or
/// not the target file itself exists.
pub(crate) fn find_with_ext(module: &str, ext: &str, search_path: &[String], built: &[String]) -> Option<PathBuf> {
    let dir = find_root_with_ext(crate::name::module_parts(module).next().unwrap_or(module), ext, search_path, built)?;
    // Lean's `/` on paths: an entry that ends in one keeps it.
    Some(PathBuf::from(format!("{dir}/{}", crate::name::module_file(module, ext).display())))
}

pub(crate) fn find_olean(module: &str, search_path: &[String], built: &[String]) -> Option<PathBuf> {
    find_with_ext(module, "olean", search_path, built)
}

/// Where Lean looks for the modules of the root `root` with extension `ext` (`findRootWithExt`): the first
/// directory of `search_path` that has anything of it, or would have, were leap's builds in `.olean` files (`built`).
pub(crate) fn find_root_with_ext<'a>(root: &str, ext: &str, search_path: &'a [String], built: &[String]) -> Option<&'a str> {
    search_path.iter().map(String::as_str).find(|dir| {
        // Match Lean's `System.FilePath.join`: an empty `LEAN_PATH` entry joins as `/{name}`, never relative to CWD.
        let join = |name: &str| {
            if dir.is_empty() {
                PathBuf::from(format!("/{name}"))
            } else {
                Path::new(dir).join(name)
            }
        };
        join(root).is_dir() || join(&format!("{root}.{ext}")).exists() || built.iter().any(|b| b == dir)
    })
}

pub(crate) fn find_root<'a>(root: &str, search_path: &'a [String], built: &[String]) -> Option<&'a str> {
    find_root_with_ext(root, "olean", search_path, built)
}

/// Compute the Lake `leanLibDir` entries of workspace packages that have a module under `root`
/// built in leap's dependency set (`modules.txt`).
pub(crate) fn built_root_dirs(ws_roots: Option<&WorkspaceRootIndex>, root: &str) -> Vec<String> {
    let Some(ws) = ws_roots else { return Vec::new() };
    let Ok(modules_txt) = std::fs::read_to_string(ws.ws_set_dir.join("modules.txt")) else {
        return Vec::new();
    };
    let mut dirs = Vec::new();
    for line in modules_txt.lines() {
        let Some((m, _)) = line.trim().rsplit_once(' ') else { continue };
        if (m == root || m.strip_prefix(root).is_some_and(|rest| rest.starts_with('.')))
            && let Some(dir) = ws.layout.module_lean_lib_dir(m)
            && !dirs.iter().any(|d| d == dir)
        {
            dirs.push(dir.to_owned());
        }
    }
    dirs
}

/// Format the missing-import error message matching stock Lean's `findOLean` (`Lean/Util/Path.lean:141-156`)
/// and `readModuleDataPartsOfMod` (`Lean/Environment.lean:2480-2483`).
pub(crate) fn format_unknown_import(
    first: &str,
    search_path: &[String],
    ws_roots: Option<&WorkspaceRootIndex>,
) -> String {
    let root = crate::name::module_parts(first).next().unwrap_or(first);
    format_import_not_found(first, search_path, &built_root_dirs(ws_roots, root))
}

/// [`format_unknown_import`] with the directories `built` of `search_path` that have leap's builds of the module's root.
pub(crate) fn format_import_not_found(first: &str, search_path: &[String], built: &[String]) -> String {
    if let Some(file) = find_olean(first, search_path, built) {
        format!("object file '{}' of module {first} does not exist", file.display())
    } else {
        let root = crate::name::module_parts(first).next().unwrap_or(first);
        format!(
            "unknown module prefix '{root}'\n\nNo directory '{root}' or file '{root}.olean' in the search path entries:\n{}",
            search_path.join("\n")
        )
    }
}

/// The fatal error of a file importing the modules `missing`, which its dependency set lacks:
/// reports at `HeaderSyntax.startPos`, matching stock Lean's `processHeaderCore` and `findOLean`.
pub(crate) fn unknown_imports(
    text: &str,
    search_path: &[String],
    ws_roots: Option<&WorkspaceRootIndex>,
    missing: Vec<String>,
) -> (usize, String) {
    let header_start = crate::parse::module::raw_header_start_pos(text);
    (header_start, format_unknown_import(&missing[0], search_path, ws_roots))
}

/// Build a single-module `Layout` over `base` + `extra` + `target_module`.
#[allow(clippy::too_many_arguments)]
fn build_session_layout(
    base: &DependencySet,
    extra: &[super::deps::Module],
    extra_is_module: &[bool],
    target_module: &str,
    target_file: &Path,
    is_module: bool,
    direct_imports: &[plan::Import],
    target_plugins: &[String],
    search_path: &[String],
    ws_roots: Option<&WorkspaceRootIndex>,
) -> Result<Layout, String> {
    let mut names: Vec<String> = base.names().map(String::from).collect();
    let mut imports = base.imports();
    let deps = names.len();
    let mut stock = vec![usize::MAX; deps];
    let mut files = vec![PathBuf::new(); deps];
    let mut module_flags = vec![false; deps];
    let mut sourceless = vec![false; deps];
    let mut index: FxHashMap<&str, usize> =
        base.names().enumerate().map(|(k, n)| (n, k)).collect();

    for (m, &m_is_module) in extra.iter().zip(extra_is_module) {
        let mut own = Vec::with_capacity(m.header.direct.len());
        for d in &m.header.direct {
            let &j = index.get(d.module.as_str()).ok_or_else(|| {
                format!("{} imports {}, which is not in the dependency set", m.header.module, d.module)
            })?;
            own.push((j, super::deps::import_flags_str(d.public, d.all, d.meta)));
        }
        let k = names.len();
        index.insert(m.header.module.as_str(), k);
        names.push(m.header.module.clone());
        imports.push(own);
        stock.push(usize::MAX);
        files.push(PathBuf::new());
        module_flags.push(m_is_module);
        sourceless.push(false);
    }

    let mut target_imports = Vec::with_capacity(direct_imports.len());
    for imp in direct_imports {
        let &j = index.get(imp.module.as_str()).ok_or_else(|| {
            format_unknown_import(&imp.module, search_path, ws_roots)
        })?;
        target_imports.push((j, imp.flags()));
    }
    let mut plugins = FxHashMap::default();
    if !target_plugins.is_empty() {
        plugins.insert(names.len(), target_plugins.iter().map(|p| index[p.as_str()]).collect::<Vec<usize>>());
    }
    names.push(target_module.to_owned());
    imports.push(target_imports);
    stock.push(usize::MAX);
    files.push(target_file.to_path_buf());
    module_flags.push(is_module);
    sourceless.push(false);

    Ok(Layout {
        plugins,
        names,
        imports,
        stock,
        files,
        module: module_flags,
        deps,
        dep_end: deps,
        unbuildable: FxHashMap::default(), missing: Default::default(),
        oleans: vec![None; sourceless.len()],
        sourceless,
    })
}

/// Convert leap `LogMessage`s to LSP `LeanDiagnostic`s matching stock Lean 4.35's `msgToInteractiveDiagnostic`.
pub(crate) fn messages_to_diagnostics(
    msgs: &[Rc<LogMessage>],
    file_map: &FileMap,
    silent_diagnostic_support: bool,
) -> Vec<LeanDiagnostic> {
    let mut out = Vec::with_capacity(msgs.len());
    for m in msgs {
        if m.reported {
            continue;
        }
        if m.silent && !silent_diagnostic_support {
            continue;
        }
        let low = file_map.lean_pos_to_lsp(m.line, m.column);
        let full_high = match m.end {
            Some((el, ec)) => file_map.lean_pos_to_lsp(el, ec),
            None => low,
        };
        let high = match m.end {
            Some((el, ec)) => {
                if !m.flags.keep_full_range && el > m.line {
                    file_map.lean_pos_to_lsp(m.line + 1, 0)
                } else {
                    file_map.lean_pos_to_lsp(el, ec)
                }
            }
            None => low,
        };
        let severity = match m.severity {
            Severity::Error => DiagnosticSeverity::Error as u8,
            Severity::Warning => DiagnosticSeverity::Warning as u8,
            Severity::Information => DiagnosticSeverity::Information as u8,
        };
        let mut tags = Vec::new();
        if m.flags.deprecated {
            tags.push(2u8); // DiagnosticTag.Deprecated
        } else if m.flags.unused_variable {
            tags.push(1u8); // DiagnosticTag.Unnecessary
        }
        let mut lean_tags = Vec::new();
        if m.flags.unsolved_goals {
            lean_tags.push(LeanDiagnosticTag::UnsolvedGoals as u8);
        } else if m.flags.goals_accomplished {
            lean_tags.push(LeanDiagnosticTag::GoalsAccomplished as u8);
        }
        out.push(LeanDiagnostic {
            range: Range { start: low, end: high },
            full_range: Some(Range { start: low, end: full_high }),
            severity: Some(severity),
            is_silent: m.silent.then_some(true),
            code: m.name.clone(),
            source: Some("Lean 4".into()),
            message: m.text().to_owned(),
            tags: (!tags.is_empty()).then_some(tags),
            lean_tags: (!lean_tags.is_empty()).then_some(lean_tags),
        });
    }
    out
}

/// Construct a fatal header diagnostic (e.g. header parse error or missing import).
pub(crate) fn fatal_header_diagnostic(file_map: &FileMap, byte_pos: usize, msg: String) -> LeanDiagnostic {
    let pos = if byte_pos > file_map.text().len() {
        let (line, col) = plan::line_col(file_map.text(), byte_pos);
        file_map.lean_pos_to_lsp(line, col)
    } else {
        file_map.utf8_to_lsp(byte_pos)
    };
    let range = Range { start: pos, end: pos };
    LeanDiagnostic {
        range,
        full_range: Some(range),
        severity: Some(DiagnosticSeverity::Error as u8),
        is_silent: None,
        code: None,
        source: Some("Lean 4".into()),
        message: msg,
        tags: None,
        lean_tags: None,
    }
}

/// Construct a Lake file-setup header diagnostic matching stock Lean's `diagnosticsOfHeaderError`
/// (`Lean/Language/Basic.lean:485-492`) and `msgToInteractiveDiagnostic` (`range` capped to line 1
/// on multiline files, `fullRange` spanning `(0, 0)..eof`).
pub(crate) fn setup_header_diagnostic(file_map: &FileMap, msg: String) -> LeanDiagnostic {
    let start = crate::lsp::protocol::Position { line: 0, character: 0 };
    let full_end = file_map.end_position();
    let end = if full_end.line > 0 {
        crate::lsp::protocol::Position { line: 1, character: 0 }
    } else {
        full_end
    };
    LeanDiagnostic {
        range: Range { start, end },
        full_range: Some(Range { start, end: full_end }),
        severity: Some(DiagnosticSeverity::Error as u8),
        is_silent: None,
        code: None,
        source: Some("Lean 4".into()),
        message: msg,
        tags: None,
        lean_tags: None,
    }
}

/// Merge `Elab.inServer = true` into Lake's module settings JSON so `lean_meta::begin_module`
/// imports `module` files at the `.server` level and enables server-only diagnostics (`Goals accomplished!`).
/// Matches stock `Lean/Server/FileWorker.lean:435` (`Elab.inServer.set opts true` after `setup.options`).
fn with_in_server_setting(settings: Option<&str>) -> String {
    let entry = serde_json::json!({
        "name": "Elab.inServer",
        "value": true,
        "frontend": true,
    });
    if let Some(raw) = settings
        && let Ok(mut val) = serde_json::from_str::<serde_json::Value>(raw)
        && let Some(arr) = val.get_mut("settings").and_then(|v| v.as_array_mut())
    {
        arr.retain(|s| s.get("name").and_then(|n| n.as_str()) != Some("Elab.inServer"));
        arr.push(entry);
        return val.to_string();
    }
    serde_json::json!({
        "settings": [entry],
        "package": serde_json::Value::Null,
        "precompile": false,
    })
    .to_string()
}

/// What every file over one dependency set loads before its own modules: the set's snapshot, its modules, info views
/// and parser tables (cached by the set's key alone), the elaborator over them with the runtime of the roots `roots`
/// (and the server's `LeapServer`), and the kernel with the set's image. A file's session enters it
/// ([`LspSession::enter`]).
pub(crate) struct LspBase {
    cx: Cx,
    /// The modules of the base.
    set: DependencySet,
    base_key: Hash,
    /// The base's working directory (the snapshot's link).
    work_dir: WorkDir,
    deps_lease: super::cache::Lease,
    kernel_lease: Option<driver::DependencyImage>,
    /// The modules that the kernel's image has and the base does not.
    unused_in_image: FxHashSet<String>,
}

/// What a file's session opens over ([`LspSession::opening`]): its dependency set as one read found it. A build that
/// changes the set's directory while the file opens, as another file's setup does, changes nothing of it.
pub(crate) struct Opening {
    pub(crate) base: BaseSpec,
    /// The set the base is of.
    pub(crate) set: SetText,
    /// The modules the session restores over the base, with their artifacts, in the set's order.
    pub(crate) modules: Vec<(String, Hash)>,
    /// Keeps the set's artifacts in its directory until the file's worker holds a lease of its own.
    pub(crate) lease: Option<super::deps::SetLock>,
}

/// What a template of file workers loads ([`LspBase::load`]): the base of a dependency set, the runtime's roots over
/// it and the modules sessions build over it, and the native code of the set's precompiled modules; files whose
/// sessions enter equal bases have equal specifications ([`LspSession::opening`]).
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub(crate) struct BaseSpec {
    pub(crate) set_dir: PathBuf,
    pub(crate) base: BaseOf,
    /// The base's identity ([`DependencySet::key`]): a base of other artifacts, also of the same size, is another
    /// template's.
    pub(crate) base_key: Hash,
    pub(crate) roots: Vec<String>,
    pub(crate) build_modules: Vec<String>,
    pub(crate) natives: std::collections::BTreeMap<String, PathBuf>,
    pub(crate) precompiled: Vec<String>,
}

impl LspBase {
    /// Load the base `spec` specifies of the set `set`.
    pub(crate) fn load(spec: BaseSpec, set: SetText, on_progress: &mut dyn FnMut(&str)) -> Result<Self, (usize, String)> {
        let BaseSpec { set_dir, base: of, base_key, mut roots, build_modules, natives, precompiled } = spec;
        let (base, own) = base_set(DependencySet::load_as(&set_dir, set), &of);
        assert_eq!(base.key(), base_key, "{}: another base than the one specified", set_dir.display());
        let work_dir = leap_sys::fs::create_private_dir(&std::env::temp_dir(), &format!("leap-lsp-base-{}", std::process::id()))
            .map_err(|e| (0, format!("create worker dir: {e}")))?;
        let work_dir = WorkDir(work_dir);
        let deps_dir = work_dir.0.join("deps");
        std::fs::create_dir(&deps_dir).map_err(|e| (0, format!("create worker dir: {e}")))?;

        if !natives.is_empty() {
            lean_meta::precompiled::set_natives(natives);
        }
        if !precompiled.is_empty() {
            lean_meta::precompiled::set_precompiled(precompiled);
        }

        // Build or locate `LeapServer` (cached 1-module adapter over the toolchain base) BEFORE acquiring
        // `deps_lease` or starting `kernel_worker`: building `LeapServer` spawns a nested `leap-elab build`
        // over `toolchain_base`, which would self-deadlock on `<run-cache>/snapshots/<key>.lease` in isolated
        // runs if this process already held a shared lease on the same toolchain snapshot.
        let toolchain_base = std::env::var_os("LEAP_TOOLCHAIN")
            .map(PathBuf::from)
            .unwrap_or_else(crate::cli::toolchain_set);
        let server_set_dir = crate::cli::lsp_server_set_with_progress(&toolchain_base, on_progress)
            .map_err(|e| (0, e))?;
        let server_set = DependencySet::load(&server_set_dir);
        lsp_phase("open: server program set");

        let kernel_worker = crate::kernel::worker::BuildKernel::start_with_trusted_store(&set_dir.join("artifacts"));

        // Use the user's shared content-addressed snapshot cache (`~/.cache/leap/snapshots`, unless
        // `LEAP_BUILD_CACHE` overrides it) so `lake serve` reuses the dependency snapshot and kernel
        // bootstrap image already built by `leap build` instead of re-ingesting into `projects/`.
        let cache_source = crate::elab::lean_meta::cache_dir();
        let snap = deps_dir.join("snap");
        let deps_lease = deps_snapshot_with_progress(&base, &snap, &cache_source, on_progress)
            .map_err(|e| (0, format!("prepare dependency snapshot: {e}")))?;
        lsp_phase("open: dependency snapshot");
        let partial_axioms = bincode::deserialize(
            // The snapshot's own data from the snapshot itself; `snap` may be a run's mirror of it.
            &std::fs::read(deps_lease.path.join(SET_PARTIAL_AXIOMS)).map_err(|e| (0, e.to_string()))?,
        )
        .map_err(|e| (0, e.to_string()))?;
        let unexposed_defs = bincode::deserialize(
            &std::fs::read(deps_lease.path.join(SET_UNEXPOSED_DEFS)).map_err(|e| (0, e.to_string()))?,
        )
        .map_err(|e| (0, e.to_string()))?;

        // Point `Artifacts::dir` at `set_dir/artifacts` so `checkpoint::restore_artifact` reads
        // root-package artifacts directly without copying them.
        let artifacts = Artifacts::new(
            set_dir.join("artifacts"),
            &base,
            &base_layout(&base),
            partial_axioms,
            unexposed_defs,
        );
        let set_data = super::deps::SetDataBin::read(&deps_lease.path.join(SET_DATA))
            .map_err(|e| (0, e))?;

        let mut images: Vec<(String, lean_meta::DependencyImage)> = base
            .modules
            .iter()
            .enumerate()
            .map(|(k, m)| {
                (
                    m.header.module.clone(),
                    lean_meta::DependencyImage {
                        path: m.path.clone(),
                        hash: m.hash,
                        header: m.header.clone(),
                        directory: m.directory.clone(),
                        cold_exts: m.cold_exts.clone(),
                        is_module: set_data.is_module(k),
                    },
                )
            })
            .collect();

        // Register `LeapServer` (prepared above before acquiring `deps_lease`) into `lean-rt`'s function
        // table so stock's hover/definition/goal/RPC handlers are initialized and callable without
        // altering the user file's Lean environment imports.
        if let Some(srv_mod) = server_set.modules.iter().find(|m| m.header.module == "LeapServer") {
            let a = srv_mod.open();
            let srv_data: super::deps::SetModuleData = crate::json::from_slice_deep(
                a.section(crate::artifact::Section::Module)
                    .map_err(|e| (0, format!("LeapServer module data: {e}")))?,
            )
            .map_err(|e| (0, format!("LeapServer module data json: {e}")))?;
            roots.push("LeapServer".into());
            images.push((
                "LeapServer".into(),
                lean_meta::DependencyImage {
                    path: srv_mod.path.clone(),
                    hash: srv_mod.hash,
                    header: srv_mod.header.clone(),
                    directory: srv_mod.directory.clone(),
                    cold_exts: srv_mod.cold_exts.clone(),
                    is_module: srv_data.is_module(),
                },
            ));
        }

        // The server's own module initializes at startup with stock `lean`'s, outside the file's import closure.
        let startup = lean_meta::STOCK_STARTUP_ROOTS.iter().map(|r| r.to_string()).chain(["LeapServer".to_string()]).collect();
        lean_meta::set_build_imports(&roots, startup, &build_modules, images);

        let mut m = crate::load_with_artifacts(deps_lease.path.to_str().expect("UTF-8 snap path"), &base.dir.join("artifacts"));
        lsp_phase("open: load snapshot");
        let set_renames: FxHashMap<u32, Vec<(Name, Name)>> = set_data.renames(&mut m.st.names);
        let base_recursion = set_data.into_base_recursion();
        let set_renamed = visible_renames(&set_renames, |_| true);
        let set_renamed_stock = super::driver::renamed_stock(&set_renames);
        let sidecar_root = if lean_meta::cache_base_dir().is_some() { &deps_lease.path } else { &snap };
        let modules = crate::modules::Modules::load_cached(sidecar_root, &mut m.st.names, &m.env);
        m.modules = Some(modules);
        m.info.cache_views(sidecar_root);

        // Key cached parser export and parser tables by `base_key` alone so every open file in the
        // workspace shares them without per-file cache proliferation.
        // INVARIANT: both caches serialize a `NameDelta` relative to `m.st.names.len()`, so NO
        // per-file names (`layout.names[layout.deps..]`) may be interned into `m.st.names` until
        // both `plan_cache` and `parser_cache` have finished loading/saving.
        let first_export_name = m.st.names.len();
        let parse_path = base.dir.join(super::deps::BUILTIN_PARSER);
        let export_plan = bincode::serialize(&("plan-v1", base_key)).expect("lsp parser plan");
        let export_key = super::cache::parser_plan(&parse_path, &export_plan);
        let plan_file = format!("parser-plan-{export_key}.bin");
        let plan_sidecars = lean_meta::TrustedCacheDirs::snapshot_sidecars(sidecar_root);
        let loaded_export = plan_sidecars
            .read_dirs
            .iter()
            .find_map(|dir| crate::parse::cache::load_export(&dir.join(&plan_file), &mut m.st.names));
        let mut pexport = loaded_export.unwrap_or_else(|| {
            let mut export = ParserExport::load(
                parse_path.to_str().expect("builtin parser path"),
                &mut m.st.names,
            );
            let pairs: Vec<_> = set_renamed.iter().map(|(&a, &b)| (a, b)).collect();
            let builtin = export.take_builtin();
            export.set_builtin(super::equiv::RecordRenaming::new(&m.st.names, &pairs).apply(builtin));
            for (name, module) in base.parser_modules(&mut m.st.names) {
                export.add(name, module);
            }
            match &plan_sidecars.write_dir {
                Some(dir) => crate::parse::cache::save_export(&dir.join(&plan_file), &m.st.names, first_export_name, export),
                None => export,
            }
        });
        pexport.omit_empty_dependencies(&base.names().map(String::from).collect::<Vec<_>>());

        let (m, ps, restored) = driver::base_parsers(m, sidecar_root, &export_key, &pexport, true)
            .map_err(|e| (0, format!("startup parser aliases: {e}")))?;
        lsp_phase("open: parser caches");
        let mut e = crate::elab::Elab::new(m);
        e.set_base_recursion(base_recursion);

        let mut cx = Cx {
            e,
            ps: Lent::new(ps),
            parser_boot: None,
            export: pexport,
            source_read: None,
            given_headers: Default::default(),
            unloaded: None,
            supervised: false,
            reference: None,
            set_renamed,
            set_renamed_stock,
            renamed: FxHashMap::default(),
            stock_ir_heads: FxHashMap::default(),
            stock_helpers: FxHashMap::default(),
            stock_oleans: FxHashMap::default(),
            search_path: Vec::new(),
            stock_auxiliaries: FxHashMap::default(),
            out: work_dir.0.clone(),
            replay_notice: None,
            recovery_image: driver::RecoveryImage::new(&base.dir, &cache_source, &artifacts),
            plugin_modules: Default::default(),
            artifacts,
        };
        if restored {
            let aliases = lean_meta::parser::registered_aliases(&mut cx.e)
                .map_err(|e| (0, format!("startup parser aliases: {e}")))?;
            cx.ps.import_aliases(aliases);
            // A bundled base can include parsers written in Lean. Only the graph and its
            // arguments are shared, so resolve its handles in this server's runtime.
            crate::parse::cache::bind(&mut cx.ps, &mut Src::new(&mut cx.e, None));
        }

        lsp_phase("open: elab setup");
        let (kernel_lease, unused_in_image) = match kernel_worker {
            Ok(kernel) => {
                cx.unloaded = None;
                install_kernel(&mut cx, kernel, &base, own.iter().map(|m| m.header.module.clone()), &cache_source)?
            }
            Err(reason) => {
                cx.unloaded = Some(reason);
                Default::default()
            }
        };
        lsp_phase("open: kernel dependencies");
        Ok(LspBase { cx, set: base, base_key, work_dir, deps_lease, kernel_lease, unused_in_image })
    }
}

impl LspBase {
    /// Ready the base for forking workers, as the build's zygote readies itself for its lanes: the images' import
    /// caches built and the info indices finished, so that the workers inherit them instead of each building its own;
    /// then the clean pages of the images released, the memory the loading freed returned, and the file mappings noted.
    pub(crate) fn prepare_forks(&mut self) {
        let cx = &mut self.cx;
        lean_meta::freeze_import_layers();
        lean_meta::build_image_caches(&mut cx.e);
        cx.e.m.info.prepare_for_fork(&cx.e.m.st.names);
        {
            let key = crate::artifact::hex(&self.base_key);
            let persisted = lean_meta::load_persisted_learned(&key);
            if !persisted.is_empty() {
                let (_, prepared, _, _) = lean_meta::absorb_learned(&mut cx.e, &persisted, &[], &[]);
                if prepared > 0 {
                    lsp_phase("template: absorbed persisted learned");
                }
            }
        }
        if let Some(m) = cx.e.m.modules.as_mut() {
            m.clear_closures();
        }
        // Clear the snapshot active view before forking: every forked worker immediately
        // replaces these fields via `Info::module_view` -> `restore_view`, so keeping them
        // in the template leaves ~13 MiB of unused `im::HashMap` nodes resident in the
        // template after every worker frees them.
        {
            let info = &mut cx.e.m.info;
            info.red = Default::default();
            info.default_instances = Default::default();
            info.default_instances_override = None;
            info.custom_eliminators = Default::default();
            info.ext_theorems = Default::default();
            info.congr_thms = Default::default();
            info.refl_lemmas = Default::default();
            info.monotone_lemmas = Default::default();
            info.unification_hints = Default::default();
            info.match_patterns = Default::default();
            info.coes = Default::default();
            info.aliases = Default::default();
            info.namespaces = Default::default();
            info.scoped_instances = Default::default();
            info.inst_view = Default::default();
            info.entry_rank = Default::default();
        }
        cx.artifacts.trim_for_template();
        lean_meta::release_image_pages(&mut cx.e);
        cx.e.m.env.release_mapped_pages();
        cx.e.m.st.ex.release_file_pages();
        lean_rt::obj::release_unused_small_objects();
        crate::elab::return_freed_memory();
        lsp_phase("template: prepared");
    }

    /// The directory the workers forked from this base leave what they learned in ([`LspBase::absorb_learned`]).
    pub(crate) fn learned_dir(&self) -> PathBuf {
        self.work_dir.0.join("learned")
    }

    /// Take what the workers forked so far learned (prepared code, resolved slots) and the base has not taken yet, as
    /// the build's zygote takes its lanes': the workers forked next inherit it instead of each preparing its own.
    pub(crate) fn absorb_learned(&mut self) {
        let Ok(files) = std::fs::read_dir(self.learned_dir()) else { return };
        let (mut learned, mut slots, mut tables) = (Vec::new(), Vec::new(), Vec::new());
        for file in files.flatten() {
            let path = file.path();
            if path.extension().is_none_or(|x| x != "bin") { continue; }
            let Ok(bytes) = std::fs::read(&path) else { continue };
            let _ = std::fs::remove_file(&path);
            let Ok((rows, resolved, init_tables, _)) = bincode::deserialize::<lean_meta::Learned>(&bytes) else { continue };
            learned.extend(rows);
            slots.extend(resolved);
            tables.extend(init_tables);
        }
        if learned.is_empty() && slots.is_empty() && tables.is_empty() { return; }
        let persisted: Vec<(Vec<u8>, bool)> = learned.iter().map(|(n, _, c)| (n.clone(), *c)).collect();
        let (_, prepared, _, _) = lean_meta::absorb_learned(&mut self.cx.e, &learned, &slots, &tables);
        if !persisted.is_empty() {
            lean_meta::merge_persisted_learned(&crate::artifact::hex(&self.base_key), &persisted);
        }
        drop((learned, slots, tables, persisted));
        if prepared > 0 {
            lean_meta::release_ir_pages(&mut self.cx.e);
        }
        lean_rt::obj::release_unused_small_objects();
        crate::elab::return_freed_memory();
    }

    /// Open a pre-connected session of the base's kernel for the worker about to be forked.
    pub(crate) fn fork_kernel(&mut self) -> Result<Option<std::os::unix::net::UnixStream>, String> {
        match self.cx.e.m.kernel.as_mut() {
            Some(kernel) => kernel.fork(1).map(|(_, stream)| Some(stream)),
            None => Ok(None),
        }
    }

    /// In a worker forked from the base's template: layers of its own over the state it shares with the template, as a
    /// build's lane takes them, what it learns recorded ([`LspSession::save_learned`]), and the pre-connected kernel
    /// session the template opened for it ([`LspBase::fork_kernel`]).
    pub(crate) fn after_fork(&mut self, kernel: Option<std::os::unix::net::UnixStream>) -> Result<(), String> {
        crate::instr::after_fork();
        lean_rt::obj::after_fork();
        crate::elab::allocator_after_fork();
        crate::env::after_fork();
        lean_meta::note_inherited_images();
        let cx = &mut self.cx;
        cx.e.m.info.layer_for_lane();
        cx.e.m.xcache.freeze_for_lane();
        cx.e.m.env.layer_for_lane();
        if let Some(m) = cx.e.m.modules.as_mut() {
            m.layer_for_lane();
        }
        cx.ps.layer_for_lane();
        lean_meta::layer_for_lane(&mut cx.e);
        lean_meta::begin_learning();
        // The template's kernel stays the template's: close its inherited pipe/control fds in this worker
        // and adopt the pre-connected session opened on that worker.
        if let Some(template_kernel) = cx.e.m.kernel.take() {
            let worker_pid = template_kernel.worker_pid().expect("the template kernel's PID");
            let cancel = template_kernel.cancel_pipe();
            template_kernel.close_inherited_in_fork();
            let stream = kernel.expect("a forked kernel session stream");
            cx.e.m.kernel = Some(crate::kernel::worker::BuildKernel::from_stream(stream, worker_pid, cancel)?);
        }
        Ok(())
    }
}

/// A working directory of this process, removed with it.
pub(crate) struct WorkDir(PathBuf);

impl WorkDir {
    fn into_path(mut self) -> PathBuf {
        std::mem::take(&mut self.0)
    }
}

impl Drop for WorkDir {
    fn drop(&mut self) {
        if !self.0.as_os_str().is_empty() {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
}

/// `kernel` with an image of the base `base` as the kernel of `cx`: the image's lease, and the modules that it has and the base does not. None
/// of these is named as one of `own`, modules that the sessions take over the base and the kernel knows by their names.
fn install_kernel(cx: &mut Cx, kernel: crate::kernel::worker::BuildKernel, base: &DependencySet, own: impl Iterator<Item = String>, cache_source: &std::path::Path)
    -> Result<(Option<driver::DependencyImage>, FxHashSet<String>), (usize, String)>
{
    let mut layout = base_layout(base);
    layout.names.extend(own);
    let (image, replay, unused) = prepare_dependencies(cx, base, &layout, cache_source).map_err(|e| (0, format!("prepare dependency kernel image: {e}")))?;
    cx.e.m.kernel = Some(kernel);
    let lease = install_dependencies(cx, image);
    if cx.e.m.root_kernels.sources.image_slots.is_none() { return Ok((lease, Default::default())); }
    replay_projected_modules(cx, replay);
    Ok((lease, unused.into_iter().collect()))
}

/// The layout of the base layer `base` alone, its modules all dependencies.
fn base_layout(base: &DependencySet) -> Layout {
    let names: Vec<String> = base.names().map(String::from).collect();
    let deps = names.len();
    Layout { plugins: Default::default(),
        imports: base.imports(),
        stock: vec![usize::MAX; deps],
        files: vec![PathBuf::new(); deps],
        module: vec![false; deps],
        deps,
        dep_end: deps,
        unbuildable: FxHashMap::default(), missing: Default::default(),
        sourceless: vec![false; deps],
        oleans: vec![None; deps],
        names,
    }
}

/// The modules of `base` that the modules importing `imports` (each its direct imports' names) import from it, in
/// `base`'s order: the runtime's roots over it.
fn base_roots<'a>(base: &DependencySet, imports: impl IntoIterator<Item = impl IntoIterator<Item = &'a str>>) -> Vec<String> {
    let imported: FxHashSet<&str> = imports.into_iter().flatten().collect();
    base.names().filter(|n| imported.contains(n)).map(str::to_owned).collect()
}

impl LspSession {
    /// What the session of `config`'s file, of text `text`, opens over ([`LspSession::enter`]).
    pub(crate) fn opening(config: &SessionConfig, text: &str) -> Result<Opening, (usize, String)> {
        let (_, direct_imports) = plan::parse_imports(text)?;
        let (set, set_text) = DependencySet::load_with_text(&config.set_dir);
        let (mut base, of, extra, rest) = partition_dependency_set(set, &config.module_name, &direct_imports, &config.plugins)
            .map_err(|missing| unknown_imports(text, &config.olean_search_path, config.workspace_roots.as_ref(), missing))?;
        // When `base` is a project dependency layer above the toolchain, compute roots from `base` itself
        // (all leaf modules in `base`) so the template specification depends only on `base` and never misses
        // when a workspace rebuild changes the subset of workspace modules in `ws.set()`.
        let roots = if matches!(of, BaseOf::Layer(n) if base.layers.is_some_and(|l| n > l.toolchain)) {
            let mut imported_in_base = vec![false; base.modules.len()];
            for imps in base.imports() {
                for (j, _) in imps {
                    if j < imported_in_base.len() {
                        imported_in_base[j] = true;
                    }
                }
            }
            base.modules
                .iter()
                .enumerate()
                .filter(|&(i, _)| !imported_in_base[i])
                .map(|(_, m)| m.header.module.clone())
                .collect()
        } else {
            let suffix = || extra.iter().chain(&rest);
            base_roots(
                &base,
                suffix()
                    .map(|m| m.header.direct.iter().map(|d| d.module.as_str()).collect::<Vec<_>>())
                    .chain([direct_imports.iter().map(|i| i.module.as_str()).chain(config.plugins.iter().map(String::as_str)).collect()]),
            )
        };
        // `BUILD_MODULES` only excludes base/stock modules from extension entries when building modules
        // that overlap `base` (e.g. Lean core itself). Restricting it to names present in `base` keeps
        // it empty and invariant across workspace rebuilds for normal projects.
        let base_names: FxHashSet<&str> = base.names().collect();
        let mut build_modules: Vec<String> = extra
            .iter()
            .chain(&rest)
            .map(|m| m.header.module.as_str())
            .filter(|n| base_names.contains(n))
            .map(str::to_owned)
            .collect();
        build_modules.sort();
        Ok(Opening {
            lease: base.reader_lease.take(),
            base: BaseSpec {
                set_dir: config.set_dir.clone(),
                base: of,
                base_key: base.key(),
                roots,
                build_modules,
                natives: config.natives.iter().map(|(k, v)| (k.clone(), v.clone())).collect(),
                precompiled: config.precompiled.clone(),
            },
            set: set_text,
            modules: extra.into_iter().map(|m| (m.header.module, m.hash)).collect(),
        })
    }

    /// The session of the file `config` over `base` and the modules `modules`, which [`LspSession::opening`] of the file
    /// specifies, in a worker forked from the base's template: the template keeps the base's working directory and cache
    /// leases.
    pub(crate) fn enter(base: LspBase, config: SessionConfig, modules: &[(String, Hash)], file_map: &FileMap) -> Result<Self, (usize, String)> {
        let text = file_map.text();
        let (is_module, direct_imports) = plan::parse_imports(text)?;
        let header_key = ParsedHeaderKey::from_imports(is_module, &direct_imports);
        lsp_phase("open: begin");
        let set_reader_lease = super::deps::acquire_reader_lease(&config.set_dir);
        let extra = super::deps::modules_of(&config.set_dir, modules);
        let learned_dir = base.learned_dir();
        let LspBase { mut cx, set: base_deps, base_key, work_dir, deps_lease, kernel_lease, mut unused_in_image } = base;
        std::mem::forget((work_dir, deps_lease, kernel_lease));
        if cx.e.m.kernel.is_some() && extra.iter().any(|m| unused_in_image.contains(&m.header.module)) {
            // A module that the workspace has since the template loaded: its kernel section has the name that one of the image's has.
            // The kernel that the sessions share keeps its image, and this one takes a process of its own.
            // The base's import graph, which the template let go of ([`Artifacts::trim_for_template`]).
            let whole = cx.artifacts.extended(&base_deps, &base_layout(&base_deps));
            std::mem::forget(std::mem::replace(&mut cx.artifacts, whole));
            let sources = &mut cx.e.m.root_kernels.sources;
            sources.image_slots = None;
            sources.registered.clear();
            sources.imported.clear();
            cx.e.m.kernel_replayed.clear();
            let own = extra.iter().map(|m| m.header.module.clone());
            let kernel = crate::kernel::worker::BuildKernel::start_with_trusted_store(&config.set_dir.join("artifacts"))
                .map_err(|e| (0, format!("start a kernel for the file: {e}")))?;
            let (lease, unused) = install_kernel(&mut cx, kernel, &base_deps, own, &crate::elab::lean_meta::cache_dir())?;
            std::mem::forget(lease);
            unused_in_image = unused;
            lsp_phase("open: kernel of its own");
        }
        let dep_sections = cx.e.m.root_kernels.sources.image.as_ref().map(|(_, sections)| sections.clone());
        lean_meta::add_build_module(&config.module_name);
        lsp_phase("open: session module headers");
        // Read only `is_module` in parallel, dropping each `Artifact` immediately so we never hold
        // more than worker-count file descriptors open at once (`EMFILE` on >1000-module closures).
        let extra_is_module: Vec<bool> = super::par::map(&extra, |m| {
            let a = m.open();
            let data: super::deps::SetModuleData = crate::json::from_slice_deep(
                a.section(crate::artifact::Section::Module)
                    .unwrap_or_else(|e| panic!("{}: {e}", m.header.module)),
            )
            .expect("restored module data");
            data.is_module()
        });
        lsp_phase("open: extra module flags");
        let mut layout = build_session_layout(
            &base_deps,
            &extra,
            &extra_is_module,
            &config.module_name,
            &config.file_path,
            is_module,
            &direct_imports,
            &config.plugins,
            &config.olean_search_path,
            config.workspace_roots.as_ref(),
        )
        .map_err(|e| (0usize, e))?;
        let old_target_k = layout.names.len() - 1;
        let mut selected = vec![true; layout.names.len()];
        let mut ws_kernel_lease: Option<std::fs::File> = None;
        let mut in_ws_image: FxHashSet<u32> = FxHashSet::default();
        let mut extra_order: Vec<(usize, usize)> = (0..extra.len())
            .map(|idx| (layout.deps + idx, idx))
            .collect();
        let mut target_k = old_target_k;
        let live_kernel_name = || format!("__leap_lsp_live__{}", config.module_name);
        let mut target_kernel_name = unused_in_image.contains(&config.module_name).then(live_kernel_name);
        let mut ws_kernel_sections: Option<Vec<(u32, crate::artifact::Hash)>> = None;
        let mut ws_kernel_dep_len = 0usize;

        if !extra.is_empty()
            && cx.e.m.kernel.is_some()
            && cx.e.m.root_kernels.sources.image_slots.is_none()
            && let Some(dep_sections) = dep_sections.as_deref()
        {
            let cache_source = crate::elab::lean_meta::cache_dir();
            if let Some(pre) = checkpoint::select_reusable_ws_kernel_for_lsp(
                &cache_source,
                dep_sections,
                &base_key,
                &extra,
            ) {
                let target_in_image = pre.manifest.modules.iter().any(|m| m.name == config.module_name);
                let live_kernel_name = target_in_image.then(live_kernel_name);
                let mut aligned_layout = layout.clone();
                if let Some(ref live_name) = live_kernel_name {
                    aligned_layout.names[old_target_k] = live_name.clone();
                }
                let mut aligned_selected = selected.clone();
                if let Some(old_to_new) = aligned_layout.align_to_ws_kernel(&pre.manifest_entries(), &mut aligned_selected) {
                    let ws_img_path = pre.dir.join("kernel.image");
                    let hidden = cx.e.m.root_kernels.sources.image_hidden(cx.artifacts.unexposed_defs(), &pre.sections);
                    if let Some(kernel) = cx.e.m.kernel.as_mut()
                        && kernel.load_bootstrap_image(&ws_img_path, pre.sections.clone(), hidden).is_ok()
                    {
                        let ws_root = super::cache::ws_kernel_root(&cache_source);
                        super::cache::touch_lease(&ws_root, &pre.cache_key);
                        cx.e.m.root_kernels.sources.image = Some((ws_img_path, pre.sections.clone()));
                        cx.e.m.root_kernels.sources.registered.clear();
                        let new_target_k = old_to_new[old_target_k].expect("remapped target index");
                        if live_kernel_name.is_some() {
                            for k in aligned_layout.deps..aligned_layout.names.len() {
                                if !aligned_selected[k] && aligned_layout.names[k] == config.module_name {
                                    aligned_layout.names[k] = format!("__leap_ws_placeholder_{k}");
                                }
                            }
                            aligned_layout.names[new_target_k] = config.module_name.clone();
                        }
                        layout = aligned_layout;
                        selected = aligned_selected;
                        ws_kernel_dep_len = dep_sections.len();
                        ws_kernel_sections = Some(pre.sections);
                        ws_kernel_lease = Some(pre.lease_file);
                        extra_order = (0..extra.len())
                            .map(|idx| (old_to_new[layout.deps + idx].expect("remapped extra index"), idx))
                            .collect();
                        extra_order.sort_unstable_by_key(|&(new_k, _)| new_k);
                        target_k = new_target_k;
                        target_kernel_name = live_kernel_name;
                        lsp_phase("open: ws kernel image");
                    }
                }
            }
        }

        let extended = cx.artifacts.extended(&base_deps, &layout);
        // The template's, in pages this worker shares with it.
        std::mem::forget(base_deps);
        let old_artifacts = std::mem::replace(&mut cx.artifacts, extended);
        std::mem::forget(old_artifacts);
        cx.e.m.root_kernels.sources.workspace_start = Some(layout.deps as u32);
        if let Some(sections) = ws_kernel_sections {
            for &(idx, k_hash) in &sections[ws_kernel_dep_len..] {
                in_ws_image.insert(idx);
                if selected.get(idx as usize).copied().unwrap_or(false) {
                    cx.artifacts.set_kernel(idx as usize, k_hash);
                    cx.e.m.ws_kernel_preinstalled.insert(idx);
                }
            }
        }
        let work_dir = leap_sys::fs::create_private_dir(&std::env::temp_dir(), &format!("leap-lsp-worker-{}", std::process::id()))
            .map_err(|e| (0, format!("create worker dir: {e}")))?;
        let work_dir = WorkDir(work_dir);
        cx.out = work_dir.0.clone();

        // Only after all `base_key`-shared `NameDelta` caches are loaded/saved may we intern
        // per-file module names into `cx.e.m.st.names`.
        {
            let modules = cx.e.m.modules.as_mut().expect("session modules");
            for k in layout.deps..layout.names.len() {
                let name = crate::meta::discr::parse_name(&mut cx.e.m.st.names, &layout.names[k]);
                let imports: Vec<(u32, bool, bool, bool)> = layout.imports[k]
                    .iter()
                    .map(|(j, f)| (*j as u32, f.contains('p'), f.contains('a'), f.contains('m')))
                    .collect();
                modules.add_module(name, &imports, layout.module[k]);
            }
            cx.plugin_modules = driver::add_plugin_modules(&layout, &mut cx.e.m.st.names, modules);
        }
        cx.e.m.info.plan_views(
            cx.e.m.modules.as_ref().expect("session modules"),
            std::iter::once(target_k as u32),
        );
        lean_meta::plan_imports(&cx.e, std::iter::once(target_k as u32));

        if let Some(kernel) = &mut cx.e.m.kernel {
            let sources = &mut cx.e.m.root_kernels.sources;
            let mods: Vec<(u32, String)> = (layout.deps..layout.names.len())
                .filter(|&k| selected[k] && !in_ws_image.contains(&(k as u32)))
                .map(|k| {
                    let name = if k == target_k {
                        target_kernel_name.clone().unwrap_or_else(|| layout.names[k].clone())
                    } else {
                        layout.names[k].clone()
                    };
                    (sources.image_index(k as u32), name)
                })
                .collect();
            if !mods.is_empty() {
                kernel
                    .register_modules(&mods)
                    .map_err(|e| (0, format!("register modules: {e}")))?;
                sources.registered.extend(mods);
            }
        }

        lsp_phase("open: session modules");
        // Restore strict transitive root-package imports (if any) from `set_dir/artifacts` using a
        // bounded sliding-window prefetcher (keeps open FDs and memory bounded on 1000+-module closures).
        if !extra_order.is_empty() {
            const WINDOW: usize = 16;
            let workers = std::thread::available_parallelism()
                .map(|n| n.get().clamp(1, 4))
                .unwrap_or(2)
                .min(extra_order.len());
            let store = config.set_dir.join("artifacts");
            struct Shared {
                next_produce: usize,
                next_consume: usize,
                cancel: bool,
                slots: Vec<Option<checkpoint::PrefetchedArtifact>>,
            }
            let shared = std::sync::Mutex::new(Shared {
                next_produce: 0,
                next_consume: 0,
                cancel: false,
                slots: (0..WINDOW).map(|_| None).collect(),
            });
            let cv = std::sync::Condvar::new();
            struct CancelOnDrop<'a>(&'a std::sync::Mutex<Shared>, &'a std::sync::Condvar);
            impl Drop for CancelOnDrop<'_> {
                fn drop(&mut self) {
                    let mut g = self.0.lock().unwrap_or_else(|e| e.into_inner());
                    g.cancel = true;
                    for slot in &mut g.slots {
                        *slot = None;
                    }
                    self.1.notify_all();
                }
            }
            let mut restore_err: Option<(usize, String)> = None;
            leap_sys::process::scope(|s| {
                let _cancel = CancelOnDrop(&shared, &cv);
                for _ in 0..workers {
                    let shared = &shared;
                    let cv = &cv;
                    let extra_ref = &extra;
                    let order_ref = &extra_order;
                    let store_ref = &store;
                    s.spawn(move || loop {
                        let pos = {
                            let mut g = shared.lock().unwrap();
                            loop {
                                if g.cancel || g.next_produce >= order_ref.len() {
                                    return;
                                }
                                if g.next_produce - g.next_consume < WINDOW {
                                    let i = g.next_produce;
                                    g.next_produce += 1;
                                    break i;
                                }
                                g = cv.wait(g).unwrap();
                            }
                        };
                        let m = &extra_ref[order_ref[pos].1];
                        let pf = checkpoint::prefetch_artifact(
                            store_ref,
                            &m.header.module,
                            &m.hash,
                            checkpoint::Verify::Skip,
                        );
                        let mut g = shared.lock().unwrap();
                        if g.cancel {
                            return;
                        }
                        g.slots[pos % WINDOW] = Some(pf);
                        cv.notify_all();
                    });
                }
                let log_startup = std::env::var_os("LEAP_LOG_STARTUP").is_some();
                let preinstalled_count = cx.e.m.ws_kernel_preinstalled.len();
                let mut r_timings = checkpoint::RestoreTimings::default();
                let mut wait_pf_ns = 0u128;
                let mut reset_ns = 0u128;
                for (pos, &(k, orig_idx)) in extra_order.iter().enumerate() {
                    let dep_mod = &extra[orig_idx];
                    let t_wait0 = log_startup.then(std::time::Instant::now);
                    let pf = {
                        let mut g = shared.lock().unwrap();
                        loop {
                            if let Some(val) = g.slots[pos % WINDOW].take() {
                                g.next_consume = pos + 1;
                                cv.notify_all();
                                break val;
                            }
                            g = cv.wait(g).unwrap();
                        }
                    };
                    if let Some(t0) = t_wait0 {
                        wait_pf_ns += t0.elapsed().as_nanos();
                    }
                    let t_arg = log_startup.then_some(&mut r_timings);
                    if checkpoint::restore_lsp_prefetched(&mut cx, k, &dep_mod.header.module, &dep_mod.hash, pf, t_arg).is_none() {
                        let mut g = shared.lock().unwrap();
                        g.cancel = true;
                        for slot in &mut g.slots {
                            *slot = None;
                        }
                        cv.notify_all();
                        restore_err = Some((
                            0,
                            format!(
                                "stale or incompatible artifact for imported module {}",
                                dep_mod.header.module
                            ),
                        ));
                        break;
                    }
                    let t_rst0 = log_startup.then(std::time::Instant::now);
                    cx.e.reset();
                    if let Some(t0) = t_rst0 {
                        reset_ns += t0.elapsed().as_nanos();
                    }
                }
                if log_startup {
                    eprintln!(
                        "lsp ws_imports summary: n={} preinstalled={} wait_pf={}ms entries={}ms consts={}ms kernel={}ms records={}ms reset={}ms",
                        extra_order.len(),
                        preinstalled_count,
                        wait_pf_ns / 1_000_000,
                        r_timings.entries_ns / 1_000_000,
                        r_timings.consts_ns / 1_000_000,
                        r_timings.kernel_ns / 1_000_000,
                        r_timings.records_ns / 1_000_000,
                        reset_ns / 1_000_000,
                    );
                }
            });
            if let Some(err) = restore_err {
                return Err(err);
            }
        }

        lsp_phase("open: workspace imports");
        cx.e.m.modules.as_mut().expect("session modules").clear_closures();

        // Enter the target module `M`.
        // Preserve symlinks on the open document path, matching Lean's `DocumentMeta.mkInputContext`
        // (`fileUriToPath? doc.uri`) so `getFileName` and relative `include_str` resolve at the lexical URI path.
        let file_path_str = config.file_path.to_string_lossy().into_owned();
        let mod_name = enter_module(&mut cx, &config.module_name);
        if let Some(reason) = cx.e.m.import_conflict() {
            return Err((0, reason));
        }
        lsp_phase("open: enter target module");

        let native = cx.artifacts.native(target_k, cx.e.m.modules.as_ref().expect("session modules"));
        let mut native_module = cx.e.m.root_kernels.sources.image_module(native);
        if let Some(live_name) = target_kernel_name {
            native_module.name = live_name;
        }
        let kernel_cp0 = if let Some(kernel) = &mut cx.e.m.kernel {
            kernel
                .begin_module_async(native_module.clone())
                .map_err(|e| (0, format!("kernel begin_module: {e}")))?;
            Some(crate::kernel::worker::KernelCommandCheckpoint::empty(cx.e.m.env.len()))
        } else {
            None
        };
        lsp_phase("open: kernel begin_module");

        let (mut fe, header) = {
            let mut src = Src::new(&mut cx.e, None);
            Frontend::new(&cx.ps, &mut src, text)
        };
        let header_end = fe.file.pos as usize;
        cx.e.new_file(mod_name, header.to_syntax().has_atom("module"));
        cx.e.file_text = fe.file.src.clone();
        (*cx.e.file_lines).clone_from(&fe.file.lines);
        let server_settings = with_in_server_setting(config.settings.as_deref());
        lean_meta::begin_module(&mut cx.e, &file_path_str, text, Some(&server_settings), cx.plugin_modules.get(&target_k).copied())
            .map_err(|e| (0, e))?;

        let aliases = lean_meta::parser::registered_aliases(&mut cx.e).map_err(|e| (0, e))?;
        cx.ps.import_aliases(aliases);
        {
            let mut src = Src::new(&mut cx.e, None);
            fe.start(&mut cx.ps, &mut src, &cx.export);
        }
        for (key, value) in &cx.e.project_options {
            cx.e.m.project_opts.set(key, value);
        }
        cx.e.m.set_opts(cx.e.m.project_opts);

        lsp_phase("open: begin module and header");
        let init_params_obj = cx.e.lean_meta_lsp_parse_init_params(&config.init_params_json).ok();
        let lean_file_map = cx.e.lean_meta_lsp_mk_file_map(text).ok();
        cx.e.message_form = lean_file_map.clone().map(|fm| (fm, config.has_widgets));
        let header = header_info(&mut cx.e, &mut fe, &header.to_syntax(), file_map, lean_file_map.as_ref(),
            config.silent_diagnostic_support, config.has_widgets);
        lsp_phase("open: header snapshot");
        let aliases = cx.ps.alias_info.clone();
        let snap0 = CommandSnapshot {
            terminal: false,
            raw_end: header_end,
            parsed: None,
            token_end: header_end,
            elab: cx.e.save_command_snapshot(),
            linters: lean_meta::save_frontend_linters(&mut cx.e),
            kernel: kernel_cp0,
            kernel_checked: true,
            fe_saved: fe.save(),
            file_mark: fe.file.mark(),
            parser_entries_len: 0,
            registered_parser_decls_len: 0,
            consts_len: 0,
            diagnostics: header.diagnostics,
            snap_input: header.input,
            prepared_snap: None,
            cached_refs: None,
            cached_semantic_tokens: None,
            interactive_diags: header.interactive,
            proof: None,
        };

        Ok(LspSession {
            cx,
            fe: Lent::new(fe),
            aliases,
            native_module,
            consts: Vec::new(),
            parser_entries: Vec::new(),
            registered_parser_decls: Vec::new(),
            snapshots: vec![snap0],
            beside: super::beside::Beside::of_environment(),
            twin: None,
            discarded: Vec::new(),
            collect_taken_back: false,
            header_key,
            header_end,
            last_text: text.to_owned(),
            untouched: true,
            uri: config.uri,
            module_name: config.module_name,
            doc_version: 0,
            doc_file_map: file_map.clone(),
            snapshots_valid_for_version: false,
            file_path_str,
            silent_diagnostic_support: config.silent_diagnostic_support,
            has_widgets: config.has_widgets,
            init_params_obj,
            lean_file_map,
            sticky_messages: Vec::new(),
            cached_doc: None,
            broken_header: None,
            doc_complete: false,
            inlay_hint_state: None,
            inlay_hint_pending_first_after_edit: false,
            code_action_docs: FxHashMap::default(),
            work_dir: work_dir.into_path(),
            learned_dir,
            set_reader_lease,
            ws_kernel_lease,
        })
    }

    /// Leave what the session's worker learned so far for its template ([`LspBase::absorb_learned`]).
    pub(crate) fn save_learned(&self) {
        if let Err(e) = lean_meta::save_learned(&self.learned_dir, &std::process::id().to_string(), Vec::new()) {
            eprintln!("skip learned functions in {}: {e}", self.learned_dir.display());
        }
    }

    /// Roll back all elaborator, parser, linter, and kernel state to `snapshots[keep]` (lowering
    /// `keep` to the longest prefix whose snapshots have all completed kernel checking).
    /// If the checkpoint no longer identifies the checked prefix, resubmit the retained declarations
    /// under the kernel client's recorded holds and limits. If any retained declaration is refused
    /// on resubmit, fall back to snapshot 0 so the caller re-elaborates and reports every refusal
    /// instead of reusing stale diagnostics.
    /// Returns `(actual_keep, kernel_resubmitted)`.
    fn rollback_to(&mut self, keep: usize, new_text: &str, force_kernel_rollback: bool) -> Result<(usize, usize), String> {
        debug_assert!(keep < self.snapshots.len());
        let keep = self.snapshots[..=keep]
            .iter()
            .position(|s| !s.kernel_checked)
            .map_or(keep, |first_unchecked| first_unchecked.saturating_sub(1));
        debug_assert!(self.snapshots[..=keep].iter().all(|s| s.kernel_checked));
        let dropped_cmds = self.snapshots.len() - 1 > keep;
        self.collect_taken_back |= dropped_cmds;
        if let Some(beside) = &mut self.beside {
            let text = |i: usize| self.last_text.get(self.snapshots[i - 1].raw_end..self.snapshots[i].raw_end).unwrap_or("");
            beside.taken_back((keep + 1..self.snapshots.len()).map(|i| super::beside::Beside::key(text(i))).collect());
        }
        for mut taken in self.snapshots.drain(keep + 1..) {
            // Nothing may ask for its proof any more.
            taken.proof = None;
            self.discarded.push(taken);
        }
        self.cached_doc = None;
        let snap = &self.snapshots[keep];

        self.cx.e.restore_command_snapshot(&snap.elab);
        // Every retained snapshot in `0..=keep` is `kernel_checked`, so clear any `kernel_pending`
        // entries saved before `flush_import_lints!` drained them.
        self.cx.e.m.kernel_pending.clear();
        self.cx.e.m.kernel_waiting.clear();
        self.cx.e.reset();
        lean_meta::restore_frontend_linters(&mut self.cx.e, &snap.linters);

        for decl in self.registered_parser_decls.drain(snap.registered_parser_decls_len..) {
            self.cx.ps.forget_decl_for_owner(decl, self.cx.e.module);
        }
        self.parser_entries.truncate(snap.parser_entries_len);
        self.fe.restore(&snap.fe_saved);
        self.fe.file.src = new_text.into();
        self.fe.file.lines = crate::parse::engine::line_starts(new_text);
        self.fe.file.rewind(snap.file_mark);
        self.fe.file.errors.clear();
        self.fe.file.unsupported.clear();

        self.cx.e.file_text = self.fe.file.src.clone();
        (*self.cx.e.file_lines).clone_from(&self.fe.file.lines);
        lean_meta::diagnostic_file(&mut self.cx.e, &self.file_path_str, new_text)?;

        let mut resubmitted = 0;
        let need_kernel = force_kernel_rollback || dropped_cmds || self.consts.len() > snap.consts_len;
        self.consts.truncate(snap.consts_len);
        if need_kernel && self.cx.e.m.kernel.is_some() {
            let own_refs: Vec<&crate::env::Const> =
                self.consts.iter().filter(|c| self.cx.e.m.is_own_const(c.name)).collect();
            let kernel = self.cx.e.m.kernel.as_mut().expect("checked kernel");
            // Cancellation can discard this function's result. A lost kernel
            // must restart the file worker even when there is no diagnostic.
            let fast_ok = match &snap.kernel {
                Some(cp) => kernel.rollback_to_command(cp).inspect_err(|reason| {
                    if !kernel.alive() { panic!("{reason}"); }
                })?,
                None => false,
            };
            if !fast_ok {
                let accepted = resubmit_retained_prefix(
                    kernel,
                    &self.cx.e.m.st,
                    &self.cx.e.m.env,
                    &self.native_module,
                    &own_refs,
                    keep > 0,
                )?;
                if !accepted {
                    return self.rollback_to(0, new_text, true);
                }
                resubmitted = own_refs.len();
                if let Ok(cp) = kernel.command_checkpoint(self.cx.e.m.env.len()) {
                    self.snapshots[keep].kernel = Some(cp);
                }
            }
        }
        Ok((keep, resubmitted))
    }

    /// The commands that an edit whose first change is at `diff_pos` leaves as they are: up to the first number, those whose
    /// own text, trailing whitespace included, ends before it. Up to the second, also what the parser read behind them does.
    /// What a parser function in Lean read isn't known: as stock's server, take it to be no more than the next two commands.
    fn commands_before(&self, diff_pos: usize) -> (usize, usize) {
        // Nothing goes on after a command that ends the file.
        let own = self.snapshots[1..].iter().take_while(|s| !s.terminal && s.kernel_checked && s.raw_end < diff_pos && s.token_end < diff_pos);
        let own: Vec<_> = own.enumerate().map(|(i, s)| s.parsed.as_ref().is_some_and(|p| {
            p.looked_to <= diff_pos && (!p.opaque || self.snapshots.get(i + 3).is_some_and(|after| after.raw_end < diff_pos))
        })).collect();
        (own.len(), own.iter().take_while(|&&sure| sure).count())
    }

    /// The first command after `sure`, up to `keep`, that the edited text has otherwise: a word after a command can go on
    /// with it (`dsimp o`, completed to `dsimp only`). The session is at `keep`, where a command that changed the parser
    /// since can't be parsed again, so that it counts as changed.
    fn first_parsed_anew(&mut self, sure: usize, keep: usize) -> Option<usize> {
        let mut anew = None;
        for i in sure + 1..=keep {
            let (before, end, snap) = (&self.snapshots[i - 1], &self.snapshots[keep], &self.snapshots[i]);
            let parsed = snap.parsed.expect("a command's parse");
            let same_parser = before.parser_entries_len == end.parser_entries_len
                && before.registered_parser_decls_len == end.registered_parser_decls_len && before.fe_saved.same(&end.fe_saved);
            let mut src = Src::new(&mut self.cx.e, None);
            let again = if same_parser { self.fe.parses_again(&mut self.cx.ps, &mut src, before.file_mark, snap.file_mark, &parsed) } else { None };
            let Some(again) = again else {
                anew = Some(i);
                break;
            };
            self.snapshots[i].parsed = Some(again);
        }
        self.fe.file.rewind(self.snapshots[keep].file_mark);
        self.fe.file.errors.clear();
        self.fe.file.unsupported.clear();
        anew
    }

    /// End a pass that a newer edit has cancelled, at the snapshot `keep`: nothing the pass did after it is left.
    fn cancelled(
        &mut self, keep: usize, new_text: &str,
        interrupted_request: Option<(crate::lsp::jsonrpc::RequestId, String, String)>,
    ) -> ElaborateOutcome {
        crate::meta::forget_pending();
        self.cx.e.suppress_elab_errors = false;
        self.cx.e.defer_proof = false;
        self.cx.e.scheduled_proof = None;
        let open = self.snapshots.iter().position(|s| !s.kernel_checked && s.proof.as_ref().is_some_and(|d| d.answer.is_none()));
        let keep = open.map_or(keep, |open| keep.min(open - 1));
        if let Some(beside) = &mut self.beside { beside.stop(); }
        let keep = self.rollback_to(keep, new_text, true).map_or(0, |(k, _)| k);
        let valid_end = self.snapshots[keep].raw_end.min(new_text.len());
        // The whole of it: the kept commands are as this text has them, with what follows them.
        self.last_text = new_text.to_owned();
        ElaborateOutcome::Cancelled { valid_end, interrupted_request }
    }

    /// Keep a command's snapshot, and free some of those an edit took back. A snapshot is taken back at most once for each
    /// time it is kept, so freeing more than one here bounds them, however the elaboration ends.
    fn push_snapshot(&mut self, snap: CommandSnapshot) {
        self.snapshots.push(snap);
        // What a twin frees was shared with the other process.
        if self.twin.is_some() { return; }
        self.discarded.truncate(self.discarded.len().saturating_sub(4));
    }

    /// Fork `count` twins before the next command, each of which goes on with the pass. Whether this process is one.
    fn twins(&mut self, count: usize, rest: usize) -> bool {
        let t0 = std::time::Instant::now();
        let Some(twin) = self.beside.as_mut().expect("twins").fork(count, self.snapshots.len(), rest + 1) else {
            if std::env::var_os("LEAP_LOG_STARTUP").is_some() { eprintln!("lsp forked {count} twins in {} us", t0.elapsed().as_micros()); }
            return false;
        };
        crate::instr::after_fork();
        lean_rt::obj::after_fork();
        crate::elab::allocator_after_fork();
        crate::env::after_fork();
        self.beside = None;
        self.twin = Some(twin);
        if let Some(kernel) = self.cx.e.m.kernel.take() { kernel.close_inherited_in_fork(); }
        self.cx.e.m.kernel_waiting.clear();
        self.cx.e.m.kernel_missed = false;
        self.cx.e.m.st.mark_fork();
        self.cx.e.tell_errors_so_far(OfRunningCommand { told: Box::new(|_| {}) });
        true
    }

    /// In a twin: tell the file's process of the theorem at the last snapshot, whose proof this one took. False when that is gone.
    fn answer(&mut self, proof: Result<Vec<u8>, String>, command: Option<crate::elab::lean_meta::PendingCommandLint>, messages: Vec<Rc<LogMessage>>, parse_error: bool,
        file_map: &FileMap, began: std::time::Instant) -> bool {
        let i = self.snapshots.len() - 1;
        let t1 = began.elapsed();
        let diagnostics = match command {
            Some(command) => self.linted(i, command, messages, parse_error, file_map),
            None => messages_to_diagnostics(&messages, file_map, self.silent_diagnostic_support),
        };
        let t2 = began.elapsed();
        let (tokens, refs) = self.tokens_and_refs(i);
        // As after any command.
        self.cx.e.reset();
        let ms = |t: std::time::Duration| t.as_secs_f64() * 1e3;
        let twin = self.twin.as_mut().expect("a twin");
        if std::env::var_os("LEAP_LOG_STARTUP").is_some() {
            eprintln!("lsp twin {}: snapshot {i} proof {:.1} ms, linters {:.1} ms, tokens and references {:.1} ms, at {:.1} ms{}", std::process::id(),
                ms(t1), ms(t2 - t1), ms(began.elapsed() - t2), ms(twin.born.elapsed()), proof.as_ref().err().map_or(String::new(), |r| format!(", given back: {r}")));
        }
        twin.send(&super::beside::Answer { snapshot: i, proof, diagnostics, tokens, refs, ms: ms(began.elapsed()) }).is_ok()
    }

    /// Run the linters of the command at snapshot `i`. Returns all its messages: after `messages`, those of its elaboration.
    fn linted(&mut self, i: usize, command: crate::elab::lean_meta::PendingCommandLint, mut messages: Vec<Rc<LogMessage>>, parse_error: bool, file_map: &FileMap) -> Vec<LeanDiagnostic> {
        let top_ref = command.frame.top_ref.clone();
        let mut extra = Vec::new();
        match self.cx.e.run_deferred_lint(command, Vec::new(), true) {
            Ok((log, errors, trees, _)) => {
                messages.extend(self.cx.e.command_messages_from(log, errors, &top_ref, parse_error).0);
                if !trees.is_empty() && let Some(si) = self.snapshots[i].snap_input.as_mut() { si.replace_trees(trees); }
            }
            Err(x) => extra.push(fatal_header_diagnostic(file_map, self.snapshots[i - 1].raw_end, format!("{x:?}"))),
        }
        let mut diagnostics = messages_to_diagnostics(&messages, file_map, self.silent_diagnostic_support);
        diagnostics.extend(extra);
        diagnostics
    }

    /// Put the proof of the theorem at snapshot `i` in the environment of this process, elaborated unless it is already, and run
    /// its command's linters. Returns all messages of the command.
    fn finish_proof(&mut self, i: usize, file_map: &FileMap) -> Vec<LeanDiagnostic> {
        let d = self.snapshots[i].proof.as_ref().expect("a deferred proof");
        let (proof, mut command, messages, parse_error) = (d.proof.again(), d.command.clone(), d.parsed.clone(), d.parse_error);
        let failed = proof.finish(&mut self.cx.e, &mut command).err();
        let mut diagnostics = self.linted(i, command, messages, parse_error, file_map);
        diagnostics.extend(failed.map(|reason| fatal_header_diagnostic(file_map, self.snapshots[i - 1].raw_end, reason)));
        diagnostics
    }

    fn tokens_and_refs(&mut self, i: usize) -> (Option<Vec<[u32; 5]>>, Option<String>) {
        let Some(fm) = self.lean_file_map.clone() else { return (None, None) };
        let (mut tokens, mut refs) = (None, None);
        if let Some(si) = self.snapshots[i].snap_input.as_ref()
            && let Ok(mut session) = lean_meta::SemanticTokenSession::enter(&mut self.cx.e)
        {
            tokens = session.collect(si, fm.borrow()).ok().map(|ts| ts.iter().map(|t| [t.start_byte, t.stop_byte, t.token_type, t.priority, t.modifiers]).collect());
        }
        if let Some(snap) = self.snapshots[i].input(&mut self.cx.e) {
            refs = self.cx.e.lean_meta_lsp_encode_snap_refs(fm.borrow(), snap.borrow()).ok();
        }
        (tokens, refs)
    }

    /// The proof of the theorem at snapshot `i` is there, and so are all before it: have the kernel check it. Some when messages
    /// that were shown changed.
    fn check_proof(&mut self, i: usize, file_map: &FileMap, stages: &mut Stages) -> Result<Option<()>, String> {
        let deferred = self.snapshots[i].proof.as_mut().expect("a deferred proof");
        let (env_len, proof) = (deferred.env_len, deferred.proof.again());
        let mut changed = None;
        let mut names = vec![proof.name];
        let taken = match deferred.answer.take().expect("an answer") {
            Ok(bytes) => proof.accept(&bytes),
            Err(reason) => Err(reason),
        };
        if taken.is_ok() {
            let checked = proof.check(&mut self.cx.e)?;
            names.extend(checked.iter().map(|c| c.name));
            if let Some(at) = self.consts.iter().position(|c| c.name == proof.name) {
                let added = checked.len().max(1) - 1;
                self.consts.splice(at..=at, checked);
                for s in &mut self.snapshots[i..] { s.consts_len += added; }
            }
        } else {
            self.cx.e.m.submit_waiting(proof.index)?;
            let diagnostics = self.finish_proof(i, file_map);
            self.snapshots[i].diagnostics = diagnostics;
            changed = Some(());
            names.extend(self.cx.e.m.kernel_pending.iter().copied());
        }
        self.cx.e.reset();
        submit_declarations(&mut self.cx.e.m, &self.cx.unloaded, stages)?;
        if let Some(kernel) = self.cx.e.m.kernel.as_mut() {
            kernel.finish()?;
            let refusals = kernel.take_refusals_of(&self.cx.e.m.st, &names);
            if !refusals.is_empty() {
                let messages = self.cx.e.report_kernel_refusals_messages(refusals, &mut self.consts);
                let snap = &mut self.snapshots[i];
                snap.diagnostics.retain(|d| !d.is_goals_accomplished());
                snap.diagnostics.extend(messages_to_diagnostics(&messages, file_map, self.silent_diagnostic_support));
                changed = Some(());
            }
        }
        let snap = &mut self.snapshots[i];
        snap.kernel = self.cx.e.m.kernel.as_ref().and_then(|k| k.command_checkpoint(env_len).ok());
        snap.kernel_checked = true;
        Ok(changed)
    }

    /// Put what the copies found out where the pass would have, and tell the client.
    fn take_answers(&mut self, wait: std::time::Duration, emit: &mut impl FnMut(ElaborateEvent)) {
        let Some(beside) = &mut self.beside else { return };
        let answers = beside.collect(wait);
        let ended = !beside.any_running();
        for a in &answers {
            let text = self.doc_file_map.text().get(self.snapshots[a.snapshot - 1].raw_end..self.snapshots[a.snapshot].raw_end);
            if let Some(text) = text { beside.took(super::beside::Beside::key(text), a.ms); }
        }
        for a in answers {
            let snap = &mut self.snapshots[a.snapshot];
            snap.proof.as_mut().expect("a deferred proof").answer = Some(a.proof);
            snap.cached_semantic_tokens = a.tokens.map(|ts| ts.into_iter().map(|[start_byte, stop_byte, token_type, priority, modifiers]|
                lean_meta::RawSemanticToken { start_byte, stop_byte, token_type, priority, modifiers }).collect());
            snap.cached_refs = a.refs;
            snap.diagnostics.clone_from(&a.diagnostics);
            if !a.diagnostics.is_empty() {
                emit(ElaborateEvent::Diagnostics { diagnostics: a.diagnostics, is_incremental: true });
            }
        }
        if ended {
            for (i, snap) in self.snapshots.iter_mut().enumerate().filter(|(_, s)| !s.kernel_checked) {
                let Some(d) = snap.proof.as_mut().filter(|d| d.answer.is_none()) else { continue };
                eprintln!("lsp: no twin did the proof of snapshot {i}");
                d.answer = Some(Err("no twin did it".into()));
            }
        }
    }

    pub(crate) fn kernel_failure(&self) -> Option<&str> {
        self.cx.e.m.kernel.as_ref().and_then(|k| k.internal_failure())
    }

    /// Tell `told` from now on of new errors of a command of `file_map` that isn't finished.
    pub(crate) fn tell_running_errors(&mut self, file_map: FileMap, mut told: Box<dyn FnMut(Vec<LeanDiagnostic>)>) {
        let silent = self.silent_diagnostic_support;
        self.cx.e.tell_errors_so_far(OfRunningCommand { told: Box::new(move |new| told(messages_to_diagnostics(&new, &file_map, silent))) });
    }

    /// Incrementally elaborate `file_map` from the first changed command onward, streaming
    /// progress and diagnostic events through `emit` and cooperatively servicing ready requests
    /// between commands via `poll_action` / `send_response`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn elaborate(
        &mut self,
        file_map: &FileMap,
        version: i64,
        is_cancelled: &dyn Fn() -> bool,
        emit: impl FnMut(ElaborateEvent),
        on_command_parsed: impl FnMut(usize, usize, usize),
        poll_action: impl FnMut(usize) -> Option<CooperativeAction>,
        send_response: impl FnMut(crate::lsp::jsonrpc::RequestId, Result<String, String>),
    ) -> ElaborateOutcome {
        let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(||
            self.pass(file_map, version, is_cancelled, emit, on_command_parsed, poll_action, send_response)));
        // A twin has nobody to go back to.
        if self.twin.is_some() { leap_sys::process::exit_now(if outcome.is_ok() { 0 } else { 101 }); }
        outcome.unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    }

    #[allow(clippy::too_many_arguments)]
    fn pass(
        &mut self,
        file_map: &FileMap,
        version: i64,
        is_cancelled: &dyn Fn() -> bool,
        mut emit: impl FnMut(ElaborateEvent),
        mut on_command_parsed: impl FnMut(usize, usize, usize),
        mut poll_action: impl FnMut(usize) -> Option<CooperativeAction>,
        mut send_response: impl FnMut(crate::lsp::jsonrpc::RequestId, Result<String, String>),
    ) -> ElaborateOutcome {
        // The client hears of what the file's process does.
        let is_twin = std::cell::Cell::new(false);
        let mut emit = |event| if !is_twin.get() { emit(event) };
        let mut on_command_parsed = |start, token_end, end| if !is_twin.get() { on_command_parsed(start, token_end, end) };
        let mut poll_action = |end| if is_twin.get() { None } else { poll_action(end) };
        crate::lsp::start_pass(version);
        if let Some(beside) = &mut self.beside { beside.stop(); }
        let pass_start = std::time::Instant::now();
        // What cancelling swallowed since the last pass would end this pass's first command.
        crate::meta::forget_pending();
        let new_text = file_map.text();
        self.doc_version = version;
        self.doc_file_map = file_map.clone();
        self.snapshots_valid_for_version = false;
        // The session was opened with this text. An edit can come before the first pass, too.
        let as_opened = std::mem::take(&mut self.untouched) && new_text == self.last_text;
        if !as_opened || self.lean_file_map.is_none() {
            self.lean_file_map = self.cx.e.lean_meta_lsp_mk_file_map(new_text).ok();
            self.cx.e.message_form = self.lean_file_map.clone().map(|fm| (fm, self.has_widgets));
        }
        self.doc_complete = false;
        self.cached_doc = None;
        self.broken_header = None;

        // 1. Check header for changes or parse errors.
        match plan::parse_imports(new_text) {
            Err((pos, err_msg)) => {
                self.broken_header = Some(BrokenHeader { at: plan::line_col(new_text, pos), error: err_msg.clone() });
                let diag = fatal_header_diagnostic(file_map, pos, err_msg);
                emit(ElaborateEvent::Fatal { diagnostics: vec![diag] });
                return ElaborateOutcome::Fatal;
            }
            Ok((is_module, imports)) => {
                let key = ParsedHeaderKey::from_imports(is_module, &imports);
                if key != self.header_key {
                    return ElaborateOutcome::HeaderChanged;
                }
            }
        }

        // 2. Determine how many leading command snapshots can be reused.
        let mut kernel_resubmitted = 0;
        let keep = if as_opened {
            0
        } else {
            let diff_pos = first_diff_pos(&self.last_text, new_text).unwrap_or(new_text.len());
            if diff_pos <= self.header_end {
                // Whitespace/comment change inside header (same imports): re-parse header cleanly
                // to update `header_end` and roll back to post-header snapshot 0.
                match self.rollback_to(0, new_text, false) {
                    Ok((_, n)) => kernel_resubmitted = n,
                    Err(reason) => {
                        emit(ElaborateEvent::Fatal {
                            diagnostics: vec![fatal_header_diagnostic(file_map, 0, reason)],
                        });
                        return ElaborateOutcome::Fatal;
                    }
                }
                let mut src = Src::new(&mut self.cx.e, None);
                let (mut new_fe, header) = Frontend::new(&self.cx.ps, &mut src, new_text);
                let new_header_end = new_fe.file.pos as usize;
                new_fe.scopes.clone_from(&self.fe.scopes);
                new_fe.delimits_local.clone_from(&self.fe.delimits_local);
                new_fe.imports.clone_from(&self.fe.imports);
                *self.fe = new_fe;
                self.header_end = new_header_end;
                let header = header_info(&mut self.cx.e, &mut self.fe, &header.to_syntax(), file_map,
                    self.lean_file_map.as_ref(), self.silent_diagnostic_support, self.has_widgets);
                let snap = &mut self.snapshots[0];
                snap.raw_end = new_header_end;
                snap.token_end = new_header_end;
                snap.file_mark = self.fe.file.mark();
                snap.snap_input = header.input;
                snap.prepared_snap = None;
                snap.diagnostics = header.diagnostics;
                snap.interactive_diags = header.interactive;
                snap.cached_refs = None;
                snap.cached_semantic_tokens = None;
                0
            } else {
                let (keep, sure) = self.commands_before(diff_pos);
                match self.rollback_to(keep, new_text, false).and_then(|(keep, n)| match self.first_parsed_anew(sure, keep) {
                    None => Ok((keep, n)),
                    Some(anew) => self.rollback_to(anew - 1, new_text, false).map(|(keep, more)| (keep, n + more)),
                }) {
                    Ok((actual_keep, n)) => {
                        kernel_resubmitted = n;
                        actual_keep
                    }
                    Err(reason) => {
                        emit(ElaborateEvent::Fatal {
                            diagnostics: vec![fatal_header_diagnostic(file_map, 0, reason)],
                        });
                        return ElaborateOutcome::Fatal;
                    }
                }
            }
        };

        self.snapshots_valid_for_version = true;

        // 3. Emit reused prefix diagnostics non-incrementally (`isIncremental: false`).
        let mut prefix_diags = Vec::new();
        for snap in &self.snapshots[..=keep] {
            prefix_diags.extend(snap.diagnostics.iter().cloned());
        }
        emit(ElaborateEvent::Diagnostics {
            diagnostics: prefix_diags,
            is_incremental: false,
        });

        let mut elaborated_commands = 0usize;
        let mut stages = Stages::default();
        let eof = new_text.len();
        let log_startup = std::env::var_os("LEAP_LOG_STARTUP").is_some();
        let (mut t_elab_ns, mut t_kern_ns, mut t_snap_input_ns, mut t_save_snap_ns) = (0u128, 0u128, 0u128, 0u128);
        const MAX_PENDING_IMPORT_LINTS: usize = 16;
        // Kernel positions are captured with the editor snapshot. Releasing a command
        // advances diagnostics and the stateful linters only through the next boundary.
        let mut pending_kernel = super::completion::CommandQueue::<PendingKernel>::default();
        // Bounded queue of commands whose linters were deferred while the kernel worker was still loading
        // imports at startup. Flushed in command order as soon as imports finish, the bound is reached,
        // or a non-overlap-safe command arrives.
        let mut pending_import_lints: std::collections::VecDeque<PendingKernel> = std::collections::VecDeque::new();
        // From the first theorem whose proof isn't there on, in the file's order.
        let mut later: std::collections::VecDeque<Later> = std::collections::VecDeque::new();

        // Whether the engine can have been stopped in this pass, which it reports as a limit reached: what was made
        // since the last time this was false isn't kept.
        let stopped = || is_cancelled() || crate::lsp::is_cancelled();

        // The worker discards this session on a host failure, or hands the taken request back to
        // its queue if cancellation interrupts the pending-lint drain before `send_response`.
        let mut active_request: Option<(crate::lsp::jsonrpc::RequestId, String, String)> = None;
        macro_rules! check_internal_failure {
            () => {
                if let Some(reason) = self.kernel_failure() {
                    if let Some((id, _, _)) = active_request.take() {
                        send_response(id, Err(reason.to_owned()));
                    }
                    let diag = fatal_header_diagnostic(file_map, 0, reason.to_owned());
                    emit(ElaborateEvent::Fatal { diagnostics: vec![diag] });
                    return ElaborateOutcome::Fatal;
                }
            };
        }

        macro_rules! finish_pending_entry {
            ($pk:expr, $finish_ok:expr, $take_cp:expr, $linters_end:expr) => {{
                let PendingKernel { snap_idx, cmd_start: prev_cmd_start, env_len: prev_env_len, extra_names, lint, shown, parse_error } = $pk;
                if is_cancelled() {
                    pending_import_lints.clear();
                    let last_idx = snap_idx.saturating_sub(1);
                    return self.cancelled(last_idx, new_text, active_request.take());
                }
                let finish_ok: bool = $finish_ok;
                let mut sync_msgs: Vec<Rc<LogMessage>> = Vec::new();
                let mut refusal_msgs: Vec<Rc<LogMessage>> = Vec::new();
                let mut refusal_extra: Vec<LeanDiagnostic> = Vec::new();
                let consts_before = self.consts.len();
                let mut ran_deferred_lint = false;
                if let Some(pending_lint) = lint {
                    ran_deferred_lint = true;
                    let top_ref = pending_lint.frame.top_ref.clone();
                    let own_refusals = if finish_ok
                        && let Some(kernel) = &mut self.cx.e.m.kernel
                    {
                        kernel.take_refusals_of(&self.cx.e.m.st, &pending_lint.frame.all)
                    } else {
                        Vec::new()
                    };
                    let own_refusals = self.cx.e.filter_realized_kernel_refusals(own_refusals);
                    if !own_refusals.is_empty() {
                        self.cx.e.apply_refusal_fallbacks(&own_refusals, &mut self.consts);
                    }
                    match self.cx.e.run_deferred_lint(pending_lint, own_refusals, true) {
                        Ok((msgs, extra_errors, linted_trees, sync_msg_count)) => {
                            let (rendered, _) = self.cx.e.command_messages_from(msgs, extra_errors, &top_ref, parse_error);
                            let split = sync_msg_count.min(rendered.len());
                            let finished = [&rendered[..split], &rendered[split..]];
                            let same = |a: &[Rc<LogMessage>], b: &[Rc<LogMessage>]| a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.shows_as(b));
                            match shown {
                                Some(shown) => {
                                    let early = [0, 1].map(|i| &shown.messages[i][shown.known[i]..]);
                                    if same(early[0], finished[0]) && finished[1].get(..early[1].len()).is_some_and(|f| same(early[1], f)) {
                                        refusal_msgs.extend(finished[1][early[1].len()..].iter().cloned());
                                    } else {
                                        let now = [0, 1].map(|i| [&shown.messages[i][..shown.known[i]], finished[i]].concat());
                                        let all = now.concat();
                                        let snap = &mut self.snapshots[snap_idx];
                                        snap.diagnostics.splice(..shown.diagnostics, messages_to_diagnostics(&all, file_map, self.silent_diagnostic_support));
                                        if let Some(si) = snap.snap_input.as_mut() {
                                            si.replace_messages([0, 1].map(|i| extract_lean_messages(&shown.messages[i]).len()), [0, 1].map(|i| extract_lean_messages(&now[i])));
                                        }
                                        snap.prepared_snap = None;
                                        if let Some(fm) = self.lean_file_map.as_ref() {
                                            let interactive = messages_to_interactive_diags(&mut self.cx.e, fm.borrow(), &all, file_map, self.has_widgets);
                                            self.snapshots[snap_idx].interactive_diags.splice(..shown.interactive, interactive);
                                        }
                                        self.cached_doc = None;
                                        emit(ElaborateEvent::Diagnostics {
                                            diagnostics: self.snapshots.iter().flat_map(|s| s.diagnostics.iter().cloned()).collect(),
                                            is_incremental: false,
                                        });
                                    }
                                }
                                None => {
                                    sync_msgs.extend(finished[0].iter().cloned());
                                    refusal_msgs.extend(finished[1].iter().cloned());
                                }
                            }
                            if !linted_trees.is_empty() {
                                if let Some(si) = self.snapshots[snap_idx].snap_input.as_mut() {
                                    si.replace_trees(linted_trees);
                                }
                                self.snapshots[snap_idx].prepared_snap = None;
                                self.snapshots[snap_idx].cached_refs = None;
                                self.snapshots[snap_idx].cached_semantic_tokens = None;
                                self.cached_doc = None;
                            }
                        }
                        Err(x) => {
                            refusal_extra.push(fatal_header_diagnostic(file_map, prev_cmd_start, format!("{x:?}")));
                        }
                    }
                }
                if stopped() {
                    pending_import_lints.clear();
                    let last_idx = snap_idx.saturating_sub(1);
                    return self.cancelled(last_idx, new_text, active_request.take());
                }
                check_internal_failure!();
                if !extra_names.is_empty() {
                    let rest_refusals = if finish_ok
                        && let Some(kernel) = &mut self.cx.e.m.kernel
                    {
                        kernel.take_refusals_of(&self.cx.e.m.st, &extra_names)
                    } else {
                        Vec::new()
                    };
                    if !rest_refusals.is_empty() {
                        refusal_msgs.extend(
                            self.cx
                                .e
                                .report_kernel_refusals_messages(rest_refusals, &mut self.consts),
                        );
                    }
                }
                let removed = consts_before.saturating_sub(self.consts.len());
                if removed > 0 {
                    for s in &mut self.snapshots[snap_idx..] {
                        s.consts_len = s.consts_len.saturating_sub(removed);
                    }
                }
                let end = ($linters_end).min(self.snapshots.len());
                if ran_deferred_lint {
                    let linters = lean_meta::save_frontend_linters(&mut self.cx.e);
                    for s in &mut self.snapshots[snap_idx..end] {
                        s.linters = linters.clone();
                    }
                }
                let cp = if $take_cp
                    && finish_ok
                    && let Some(kernel) = &mut self.cx.e.m.kernel
                {
                    kernel.command_checkpoint(prev_env_len).ok()
                } else {
                    None
                };
                self.snapshots[snap_idx].kernel_checked = finish_ok;
                if !sync_msgs.is_empty() || !refusal_msgs.is_empty() || !refusal_extra.is_empty() {
                    let mut all_msgs = sync_msgs.clone();
                    all_msgs.extend(refusal_msgs.iter().cloned());
                    let mut diags = messages_to_diagnostics(&all_msgs, file_map, self.silent_diagnostic_support);
                    diags.extend(refusal_extra);
                    if !diags.is_empty() {
                        emit(ElaborateEvent::Diagnostics {
                            diagnostics: diags.clone(),
                            is_incremental: true,
                        });
                        self.snapshots[snap_idx].diagnostics.extend(diags);
                    }
                    if !all_msgs.is_empty() {
                        let lean_sync = extract_lean_messages(&sync_msgs);
                        let lean_report = extract_lean_messages(&refusal_msgs);
                        if let Some(si) = self.snapshots[snap_idx].snap_input.as_mut() {
                            if !lean_sync.is_empty() {
                                si.push_messages(lean_sync);
                            }
                            if !lean_report.is_empty() {
                                si.push_report_messages(lean_report);
                            }
                        }
                        self.snapshots[snap_idx].prepared_snap = None;
                        if let Some(fm) = self.lean_file_map.as_ref() {
                            let idiags = messages_to_interactive_diags(
                                &mut self.cx.e,
                                fm.borrow(),
                                &all_msgs,
                                file_map,
                                self.has_widgets,
                            );
                            self.snapshots[snap_idx].interactive_diags.extend(idiags);
                        }
                    }
                    self.cached_doc = None;
                }
                if stopped() {
                    pending_import_lints.clear();
                    let last_idx = snap_idx.saturating_sub(1);
                    return self.cancelled(last_idx, new_text, active_request.take());
                }
                if let Some(cp) = cp {
                    for s in &mut self.snapshots[snap_idx..end] {
                        if s.kernel.is_none() {
                            s.kernel = Some(cp.clone());
                        }
                    }
                }
            }};
        }

        macro_rules! flush_import_lints {
            ($take_cp:expr) => {
                check_internal_failure!();
                if !pending_import_lints.is_empty() {
                    let t_k0 = log_startup.then(std::time::Instant::now);
                    let mut fatal_err: Option<String> = None;
                    if let Some(kernel) = self.cx.e.m.kernel.as_mut()
                        && kernel.has_pending_imports()
                        && let Err(err) = kernel.flush_imports()
                    {
                        fatal_err = Some(format!("kernel import flush: {err}"));
                    }
                    if fatal_err.is_none() && !self.cx.e.m.kernel_pending.is_empty() {
                        if let Err(reason) = submit_declarations(&mut self.cx.e.m, &self.cx.unloaded, &mut stages) {
                            fatal_err = Some(reason);
                        }
                    }
                    let mut finish_ok = false;
                    if fatal_err.is_none() {
                        if let Some(kernel) = &mut self.cx.e.m.kernel {
                            if let Err(reason) = kernel.finish() {
                                fatal_err = Some(reason);
                            } else {
                                finish_ok = true;
                            }
                        }
                    }
                    check_internal_failure!();
                    if let Some(reason) = fatal_err
                        && let Some(first) = pending_import_lints.front()
                    {
                        let diag = fatal_header_diagnostic(file_map, first.cmd_start, reason);
                        emit(ElaborateEvent::Diagnostics {
                            diagnostics: vec![diag.clone()],
                            is_incremental: true,
                        });
                        self.snapshots[first.snap_idx].diagnostics.push(diag);
                        self.cached_doc = None;
                    }
                    while let Some(pk) = pending_import_lints.pop_front() {
                        let is_last = pending_import_lints.is_empty();
                        let linters_end = pending_import_lints
                            .front()
                            .map_or(self.snapshots.len(), |next| next.snap_idx);
                        finish_pending_entry!(pk, finish_ok, $take_cp && is_last, linters_end);
                    }
                    if let Some(t0) = t_k0 {
                        t_kern_ns += t0.elapsed().as_nanos();
                    }
                }
            };
        }

        macro_rules! drain_pending_kernel {
            () => { drain_pending_kernel!(true) };
            ($barrier:expr) => {
                check_internal_failure!();
                while let Some((through, pk)) = pending_kernel.pop_due(self.cx.e.m.kernel.as_ref(), $barrier) {
                    let t_k0 = log_startup.then(std::time::Instant::now);
                    let mut finish_ok = false;
                    if let Some(kernel) = &mut self.cx.e.m.kernel {
                        if let Err(reason) = kernel.finish_through(through) {
                            check_internal_failure!();
                            let diag = fatal_header_diagnostic(file_map, pk.cmd_start, reason);
                            emit(ElaborateEvent::Diagnostics {
                                diagnostics: vec![diag.clone()],
                                is_incremental: true,
                            });
                            self.snapshots[pk.snap_idx].diagnostics.push(diag);
                            self.cached_doc = None;
                        } else {
                            finish_ok = true;
                        }
                    }
                    let end = pending_kernel.front().map_or(self.snapshots.len(), |next| next.snap_idx);
                    finish_pending_entry!(pk, finish_ok, false, end);
                    if let Some(t0) = t_k0 {
                        t_kern_ns += t0.elapsed().as_nanos();
                    }
                }
            };
        }

        // Wait for all that the kernel has to check at the end of the file: the imports, the declarations it hasn't got
        // yet and the refusals that no command has reported. The messages of those, and the diagnostics at `$at` of
        // what failed.
        macro_rules! finish_kernel {
            ($at:expr, $heap_start:expr) => {{
                let mut msgs: Vec<Rc<LogMessage>> = Vec::new();
                let mut diags: Vec<LeanDiagnostic> = Vec::new();
                if let Some(kernel) = self.cx.e.m.kernel.as_mut()
                    && kernel.has_pending_imports()
                {
                    let t_k0 = log_startup.then(std::time::Instant::now);
                    if let Err(err) = kernel.flush_imports() {
                        diags.push(fatal_header_diagnostic(
                            file_map,
                            $at,
                            format!("kernel import flush: {err}"),
                        ));
                    }
                    if let Some(t0) = t_k0 {
                        t_kern_ns += t0.elapsed().as_nanos();
                    }
                }
                if !self.cx.e.m.kernel_pending.is_empty() {
                    drain_pending_kernel!();
                    let t_k0 = log_startup.then(std::time::Instant::now);
                    let extra_names: Vec<crate::name::Name> = self.cx.e.m.kernel_pending.iter().copied().collect();
                    if let Err(reason) = submit_declarations(&mut self.cx.e.m, &self.cx.unloaded, &mut stages) {
                        if let Some(last) = self.snapshots.last_mut() {
                            last.kernel_checked = false;
                        }
                        diags.push(fatal_header_diagnostic(file_map, $at, reason));
                    } else if let Some(kernel) = self.cx.e.m.kernel.as_ref() {
                        let last_snap = self.snapshots.len().saturating_sub(1);
                        pending_kernel.push(Some(kernel), $heap_start, PendingKernel {
                            snap_idx: last_snap,
                            cmd_start: $at,
                            env_len: self.cx.e.m.env.len(),
                            extra_names,
                            lint: None,
                            shown: None,
                            parse_error: false,
                        });
                    }
                    if let Some(t0) = t_k0 {
                        t_kern_ns += t0.elapsed().as_nanos();
                    }
                }
                drain_pending_kernel!();
                // Drain any remaining unowned kernel refusals at end of file.
                if let Some(kernel) = &mut self.cx.e.m.kernel {
                    if let Err(reason) = kernel.finish() {
                        if let Some(last) = self.snapshots.last_mut() {
                            last.kernel_checked = false;
                        }
                        diags.push(fatal_header_diagnostic(file_map, $at, reason));
                    } else {
                        let stray = kernel.take_refusals();
                        if !stray.is_empty() {
                            let consts_before = self.consts.len();
                            msgs.extend(
                                self.cx
                                    .e
                                    .report_kernel_refusals_messages(stray, &mut self.consts),
                            );
                            let removed = consts_before.saturating_sub(self.consts.len());
                            if removed > 0
                                && let Some(last) = self.snapshots.last_mut()
                            {
                                last.consts_len = last.consts_len.saturating_sub(removed);
                            }
                        }
                    }
                }
                (msgs, diags)
            }};
        }

        macro_rules! earliest_unlinted_snap {
            () => {{
                let first_import = pending_import_lints.front().map(|p| p.snap_idx);
                let pk_snap = pending_kernel.front().map(|p| p.snap_idx);
                let first_later = later.front().map(|l| match l { Later::Proof(i) => *i, Later::Command { entry, .. } => entry.snap_idx });
                pending_import_lints.clear();
                pending_kernel.clear();
                later.clear();
                [first_import, pk_snap, first_later].into_iter().flatten().min().map_or(self.snapshots.len() - 1, |first| first.saturating_sub(1))
            }};
        }

        macro_rules! service_coop {
            ($elaborated_end:expr) => {
                if !is_cancelled() {
                    let end = $elaborated_end;
                    while let Some(action) = poll_action(end) {
                        match action {
                            CooperativeAction::RpcKeepAlive(p) => {
                                let _ = self.rpc_keep_alive(&p);
                            }
                            CooperativeAction::RpcRelease(p) => {
                                let _ = self.rpc_release(&p);
                            }
                            CooperativeAction::DropCodeActionDoc(id) => {
                                self.drop_code_action_doc(&id);
                            }
                            CooperativeAction::Request { id, method, params_json } => {
                                active_request = Some((id, method, params_json));
                                if {
                                    let (_, m, p) = active_request.as_ref().unwrap();
                                    request_needs_diagnostics(m, p)
                                } {
                                    flush_import_lints!(true);
                                    drain_pending_kernel!();
                                }
                                check_internal_failure!();
                                if is_cancelled() {
                                    let last_idx = earliest_unlinted_snap!();
                                    return self.cancelled(last_idx, new_text, active_request.take());
                                }
                                let res = {
                                    let (id, m, p) = active_request.as_ref().unwrap();
                                    self.dispatch_request(id, m, p)
                                };
                                check_internal_failure!();
                                let (id, _, _) = active_request.take().unwrap();
                                send_response(id, res);
                            }
                        }
                        if is_cancelled() {
                            break;
                        }
                    }
                }
            };
        }

        // Give the kernel what has all proofs before it, in the file's order. With `$wait`, all of it: until the copies are done.
        macro_rules! advance_later {
            ($wait:expr, $end:expr) => {
                while let Some(first) = later.front() {
                    check_internal_failure!();
                    if let Later::Proof(i) = *first {
                        if self.snapshots[i].proof.as_ref().is_some_and(|d| d.answer.is_none()) {
                            if !$wait { break; }
                            if is_cancelled() {
                                let last_idx = earliest_unlinted_snap!();
                                return self.cancelled(last_idx, new_text, None);
                            }
                            self.take_answers(std::time::Duration::from_millis(2), &mut emit);
                            service_coop!($end);
                            continue;
                        }
                        later.pop_front();
                        match self.check_proof(i, file_map, &mut stages) {
                            Ok(None) => {}
                            // Messages that were shown are others now.
                            Ok(Some(())) => emit(ElaborateEvent::Diagnostics {
                                diagnostics: self.snapshots.iter().flat_map(|s| s.diagnostics.iter().cloned()).collect(),
                                is_incremental: false,
                            }),
                            Err(reason) => {
                                let diag = fatal_header_diagnostic(file_map, self.snapshots[i - 1].raw_end, reason);
                                emit(ElaborateEvent::Diagnostics { diagnostics: vec![diag.clone()], is_incremental: true });
                                self.snapshots[i].diagnostics.push(diag);
                            }
                        }
                    } else {
                        let Some(Later::Command { entry, heap_start }) = later.pop_front() else { unreachable!() };
                        if let Err(reason) = self.cx.e.m.submit_waiting(entry.env_len) {
                            let diag = fatal_header_diagnostic(file_map, entry.cmd_start, reason);
                            emit(ElaborateEvent::Diagnostics { diagnostics: vec![diag.clone()], is_incremental: true });
                            self.snapshots[entry.snap_idx].diagnostics.push(diag);
                        }
                        self.snapshots[entry.snap_idx].kernel = self.cx.e.m.kernel.as_ref().and_then(|k| k.command_checkpoint(entry.env_len).ok());
                        pending_kernel.push(self.cx.e.m.kernel.as_ref(), heap_start, entry);
                    }
                }
            };
        }

        // Service ready requests satisfied by the reused prefix before elaborating changed commands.
        if let Some(last) = self.snapshots.last() {
            let reused_end = last.raw_end;
            service_coop!(reused_end);
        }

        // 4. Parse & elaborate commands from `keep` onward.
        loop {
            if is_cancelled() {
                let last_idx = earliest_unlinted_snap!();
                return self.cancelled(last_idx, new_text, None);
            }
            let heap_start = lean_rt::obj::small_object_reserved();
            let cmd_start = self.fe.file.pos as usize;
            emit(ElaborateEvent::Progress {
                start_byte: cmd_start,
                end_byte: eof,
            });

            self.fe.file.verso = self.cx.e.scope_option("doc.verso").as_deref() == Some("true");
            self.fe.file.verso_module =
                self.cx.e.scope_option("doc.verso.module").map(|v| v == "true");
            let stx = {
                let mut src = Src::new(&mut self.cx.e, None);
                self.fe.next_command(&mut self.cx.ps, &mut src)
            };
            let cmd_raw_end = self.fe.file.pos as usize;
            let cmd_parsed = self.fe.file.parsed(&stx);
            let cmd_token_end = stx
                .tail_info()
                .and_then(crate::parse::stx::Info::end)
                .map_or(cmd_raw_end, |p| p as usize);

            let is_eoi = Frontend::is_eoi(&self.cx.ps, &stx);
            if !is_eoi {
                service_coop!(cmd_start);
                on_command_parsed(cmd_start, cmd_token_end, cmd_raw_end);
                if is_cancelled() {
                    let last_idx = earliest_unlinted_snap!();
                    return self.cancelled(last_idx, new_text, None);
                }
            }

            let mut cmd_msgs: Vec<Rc<LogMessage>> = Vec::new();
            let mut report_msgs: Vec<Rc<LogMessage>> = Vec::new();
            let mut extra_diags: Vec<LeanDiagnostic> = Vec::new();

            if let Some((d, _)) = self.fe.file.unsupported.iter().next() {
                flush_import_lints!(true);
                drain_pending_kernel!();
                let mut reason =
                    format!("parser {} is not supported", self.cx.e.m.st.names.display(*d));
                if let Some((_, cause)) = self.cx.ps.failures.iter().rev().find(|(decl, _)| decl == d) {
                    reason.push_str(&format!(": {cause}"));
                }
                extra_diags.push(fatal_header_diagnostic(file_map, cmd_start, reason));
            }
            let parse_errors = std::mem::take(&mut self.fe.file.errors);
            if !parse_errors.is_empty() {
                flush_import_lints!(true);
                drain_pending_kernel!();
                for (pos, end, msg) in parse_errors {
                    let _ = self.cx.e.log_parse_error(pos, end, msg);
                }
            }
            let (parse_msgs, _) = self.cx.e.take_command_messages(&crate::syntax::Syntax::missing(), false);
            let parse_error = stx.has_missing() && parse_msgs.iter().any(|m| m.severity == crate::elab::log::Severity::Error);
            cmd_msgs.extend(parse_msgs);

            if is_eoi && !self.cx.e.has_end_of_input_elaborator(&stx) {
                service_coop!(eof);
                if is_cancelled() {
                    let last_idx = earliest_unlinted_snap!();
                    return self.cancelled(last_idx, new_text, None);
                }
                if log_startup && self.beside.is_some() { eprintln!("lsp statements done: {} ms", pass_start.elapsed().as_millis()); }
                advance_later!(true, eof);
                if log_startup && self.beside.is_some() { eprintln!("lsp proofs done: {} ms", pass_start.elapsed().as_millis()); }
                flush_import_lints!(true);
                drain_pending_kernel!();
                self.cx.e.enter_top_level_command(&stx, &self.fe.file.src);
                let eoi = stx.to_syntax();
                let _ = self
                    .cx
                    .e
                    .elab_eoi(&eoi)
                    .and_then(|()| self.cx.e.lean_meta_frontend_linters(&eoi));
                let (eoi_msgs, _) = self.cx.e.take_command_messages(&eoi, parse_error);
                cmd_msgs.extend(eoi_msgs);
                if is_cancelled() {
                    let last_idx = earliest_unlinted_snap!();
                    return self.cancelled(last_idx, new_text, None);
                }
                let (kernel_msgs, kernel_diags) = finish_kernel!(cmd_start, heap_start);
                cmd_msgs.extend(kernel_msgs);
                extra_diags.extend(kernel_diags);
                check_internal_failure!();
                let mut diags =
                    messages_to_diagnostics(&cmd_msgs, file_map, self.silent_diagnostic_support);
                diags.extend(extra_diags);
                if !diags.is_empty() {
                    emit(ElaborateEvent::Diagnostics {
                        diagnostics: diags,
                        is_incremental: true,
                    });
                }
                break;
            }

            if self.beside.is_some() || self.twin.is_some() {
                let stops = is_eoi || Frontend::is_terminal(&self.cx.ps, &stx) || self.cx.e.lints_in_place()
                    || !self.cx.e.is_overlap_safe_command(&stx) || self.cx.e.declares_inductive(&stx);
                // The file's process alone runs what has effects or asks the kernel.
                if self.twin.is_some() && stops { return ElaborateOutcome::Fatal; }
                if let Some(beside) = &mut self.beside {
                    let key = super::beside::Beside::key(&new_text[self.snapshots.last().map_or(0, |s| s.raw_end)..cmd_raw_end]);
                    let count = beside.wanted(key, eof - cmd_start);
                    if stops { beside.stops_at(key); beside.on = false; }
                    else if !beside.on && count > 0 && later.is_empty() && self.cx.e.m.kernel.as_ref().is_some_and(|k| !k.has_pending_imports())
                        && self.twins(count, eof - cmd_start)
                    {
                        is_twin.set(true);
                        pending_kernel.clear();
                        pending_import_lints.clear();
                    }
                }
            }
            if !later.is_empty() {
                let wait = self.cx.e.lints_in_place() || !self.cx.e.is_overlap_safe_command(&stx) || self.cx.e.declares_inductive(&stx);
                if wait && log_startup { eprintln!("lsp waits at {cmd_start}: {} commands later", later.len()); }
                advance_later!(wait, cmd_start);
            }
            if !pending_kernel.is_empty() || !pending_import_lints.is_empty() {
                let barrier = self.cx.e.lints_in_place() || !self.cx.e.is_overlap_safe_command(&stx);
                if barrier {
                    flush_import_lints!(true);
                } else if !pending_kernel.is_empty() && let Some(kernel) = &mut self.cx.e.m.kernel {
                    // A latched failure belongs to its command, reported by finish_through.
                    let _ = kernel.poll_checks();
                }
                drain_pending_kernel!(barrier);
            }

            let terminal = Frontend::is_terminal(&self.cx.ps, &stx);
            let top_ref = stx.to_syntax();
            let mut cmd_const_names: Vec<crate::name::Name> = Vec::new();
            let mut captured_lint: Option<crate::elab::lean_meta::PendingCommandLint> = None;
            let mut shown: Option<Shown> = None;
            self.cx.e.enter_top_level_command(&stx, &self.fe.file.src);
            self.cx.e.end_of_input = is_eoi;
            self.cx.e.suppress_elab_errors = stx.has_missing()
                && self.cx.e.scope_option("showPartialSyntaxErrors").as_deref() != Some("true");

            let cmd_began = std::time::Instant::now();
            let t_cmd_elab0 = log_startup.then(std::time::Instant::now);
            let mut deferred_proof = None;
            let mut deferred = None;
            let taken = self.twin.as_ref().is_some_and(|t| t.takes(self.snapshots.len()));
            self.cx.e.defer_proof = !terminal && !taken && (self.twin.is_some() || self.beside.as_ref().is_some_and(|b| b.on));
            self.cx.e.proof_header = None;
            let mut packet = None;
            let proofs_before = self.cx.e.proofs_begun();
            let mut cmd_info = None;
            // Whether the command's linters had the kernel check its declarations: the kernel moved on.
            let mut lint_checked = false;
            let mut lint_sync_failed = false;
            let cmd = crate::elab::command::HandlerCommand::Elaborate(stx.clone());
            let mut todo = std::collections::VecDeque::from([(
                cmd,
                self.fe.file.src.clone(),
                None::<crate::elab::command::HandlerScope>,
            )]);
            let mut broken_off = false;
            while let Some((cmd, text_rc, hscope)) = todo.pop_front() {
                self.cx.e.set_parser_view(crate::elab::syntax_cmds::elab_host::ParserView {
                    scope: self.fe.scope().clone(),
                    aliases: self.aliases.clone(),
                    src: text_rc.clone(),
                });
                self.cx.e.parser_frontend = Some(Box::new(CommandParser::new(
                    self.fe.take(),
                    self.cx.ps.take(),
                    std::mem::take(&mut self.parser_entries),
                    None,
                    self.aliases.clone(),
                    text_rc.clone(),
                )));
                self.cx.e.info_readers += 1;
                self.cx.e.defer_task_logs = true;
                let r = self.cx.e.run_handler_command(cmd, hscope, crate::elab::command::Schedule::Ordered);
                self.cx.e.defer_task_logs = false;
                self.cx.e.info_readers -= 1;
                deferred_proof = deferred_proof.or_else(|| self.cx.e.scheduled_proof.take());
                let (fe_back, ps_back, entries_back) = self.cx.e.parser_frontend.take()
                    .expect("command parser")
                    .into_any().downcast::<CommandParser>().expect("command parser").into_parts();
                self.fe.put(fe_back);
                self.cx.ps.put(ps_back);
                self.parser_entries = entries_back;
                if is_cancelled() {
                    r.unwrap_or_else(crate::meta::Ex::forget);
                    broken_off = true;
                    break;
                }
                let r = r.or_else(|x| match x.into_caught() {
                    Err(interrupt) if interrupt.kind() == crate::meta::RuntimeLimit::Interrupt => {
                        interrupt.report();
                        Ok(())
                    }
                    x => Err(x.map_or_else(crate::meta::Runtime::raise, crate::meta::Caught::raise)),
                });
                if r.is_err() {
                    todo.clear();
                    self.cx.e.effects.commands.clear();
                }
                let r = if todo.is_empty() && self.cx.e.effects.commands.is_empty() {
                    let uses = self.cx.e.record_used_syntax_kinds(&top_ref, &self.cx.ps.builtin.kinds);
                    r.and(uses)
                } else {
                    r
                };
                if let Err(x) = r {
                    if crate::stack::take_exceeded() {
                        extra_diags.push(fatal_header_diagnostic(
                            file_map,
                            cmd_start,
                            "maximum recursion depth has been reached".into(),
                        ));
                    } else {
                        let x = lean_exception(&mut self.cx.e, x);
                        let is_error_ex = x.is_error();
                        let fallback_text = is_error_ex.then(|| x.message().map(|m| self.cx.e.error_text(m).to_owned())).flatten();
                        let had_own_error = self.cx.e.own_error_count() > 0;
                        let logged = self.cx.e.with_ref(&top_ref, |e| e.log_command_exception(x));
                        if !self.cx.e.suppress_elab_errors && is_error_ex && (logged.is_err() || (!had_own_error && self.cx.e.own_error_count() == 0)) {
                            let reason = fallback_text.unwrap_or_else(|| "command failed".into());
                            let _ = self.cx.e.with_ref(&top_ref, |e| e.log_at(&top_ref, crate::elab::log::Severity::Error, reason.into()));
                        }
                    }
                }
                let last_handler = todo.is_empty() && self.cx.e.effects.commands.is_empty();
                // The command's task logs around its linters, as the file frontend reports them.
                if !last_handler && let Err(x) = self.cx.e.report_task_logs_so_far() {
                    let _ = self.cx.e.with_ref(&top_ref, |e| e.log_command_exception(x));
                }
                if last_handler && deferred_proof.is_some() {
                    // A copy tells all that there is to tell of the command, what its statement said included.
                    self.cx.e.complete_command_info(0, &top_ref);
                    let all: Vec<crate::name::Name> = cmd_const_names.iter().copied().chain(self.cx.e.effects.consts.iter().map(|c| c.name)).collect();
                    let command = self.cx.e.command_info(&top_ref).and_then(|info| {
                        info.map(|info| self.cx.e.capture_pending_lint(&top_ref, all, info)).transpose()
                    });
                    match command {
                        Ok(Some(command)) => {
                            cmd_info = Some(command.info.clone());
                            deferred = Some(Deferred { proof: deferred_proof.take().unwrap(), command, parsed: std::mem::take(&mut cmd_msgs), parse_error, env_len: 0, answer: None });
                        }
                        Ok(None) => extra_diags.push(fatal_header_diagnostic(file_map, cmd_start, "a deferred proof without its command".into())),
                        Err(x) => extra_diags.push(fatal_header_diagnostic(file_map, cmd_start, format!("{x:?}"))),
                    }
                } else if last_handler && self.twin.is_some() && !taken {
                    // The file's process reports it.
                    self.cx.e.complete_command_info(0, &top_ref);
                    let _ = self.cx.e.take_command_messages(&top_ref, parse_error);
                } else if last_handler {
                    let lint_in_place = self.cx.e.lints_in_place();
                    self.cx.e.complete_command_info(0, &top_ref);
                    let all: Vec<crate::name::Name> = cmd_const_names.iter().copied().chain(self.cx.e.effects.consts.iter().map(|c| c.name)).collect();
                    let can_defer = !lint_in_place
                        && (!all.is_empty() || !later.is_empty() || taken)
                        && !terminal
                        && (self.cx.e.m.kernel.is_some() || taken);
                    let mut deferred = false;
                    if can_defer {
                        let pending = self.cx.e.command_info(&top_ref).and_then(|info| {
                            info.map(|info| self.cx.e.capture_pending_lint(&top_ref, all.clone(), info)).transpose()
                        });
                        match pending {
                            Ok(Some(mut lint)) => {
                                cmd_info = Some(lint.info.clone());
                                // The next command can take long, and this one's kernel checks and linters end only after it began.
                                // Without them, they come with the linters'.
                                if !taken && let Ok(early) = self.cx.e.pending_messages(&mut lint) && early.iter().any(|m| !m.is_empty()) {
                                    let known = [cmd_msgs.len(), report_msgs.len()];
                                    let [own, of_tasks] = early;
                                    cmd_msgs.extend(own);
                                    report_msgs.extend(of_tasks);
                                    shown = Some(Shown { messages: [cmd_msgs.clone(), report_msgs.clone()], known, diagnostics: 0, interactive: 0 });
                                }
                                captured_lint = Some(lint);
                                deferred = true;
                            }
                            Ok(None) => {}
                            Err(x) => {
                                let _ = self.cx.e.with_ref(&top_ref, |e| e.log_command_exception(x));
                            }
                        }
                    }
                    if !deferred {
                        let (pre_lint_msgs, _) = self.cx.e.take_command_messages(&top_ref, parse_error);
                        cmd_msgs.extend(pre_lint_msgs);
                        flush_import_lints!(false);
                        drain_pending_kernel!();
                        let mut kernel_ready = !self.cx.e.m.kernel.as_ref().is_some_and(|k| k.has_pending_imports());
                        let needs_kernel = !all.is_empty();
                        if !kernel_ready && needs_kernel {
                            if let Some(kernel) = self.cx.e.m.kernel.as_mut() {
                                match kernel.flush_imports() {
                                    Ok(()) => kernel_ready = true,
                                    Err(err) => {
                                        lint_sync_failed = true;
                                        extra_diags.push(fatal_header_diagnostic(
                                            file_map,
                                            cmd_start,
                                            format!("kernel import flush: {err}"),
                                        ));
                                    }
                                }
                            }
                        }
                        check_internal_failure!();
                        let mut later = Vec::new();
                        let mut later_packed = false;
                        match super::driver::lint_command_sync(&mut self.cx.e, &self.cx.unloaded, &mut stages, lean_meta::LintInput::Recorded(&top_ref), &all, &mut self.consts, lint_in_place, kernel_ready, std::convert::identity) {
                            Ok(l) => {
                                lint_checked = l.waited;
                                later = l.later;
                                later_packed = l.later_packed;
                                match l.linted {
                                    Ok(info) => cmd_info = info,
                                    Err(x) => {
                                        let _ = self.cx.e.with_ref(&top_ref, |e| e.log_command_exception(x));
                                    }
                                }
                            }
                            Err(reason) => {
                                lint_sync_failed = true;
                                extra_diags.push(fatal_header_diagnostic(file_map, cmd_start, reason));
                            }
                        }
                        check_internal_failure!();
                        let mut consts = std::mem::take(&mut self.cx.e.effects.consts);
                        self.cx.e.apply_refusal_fallbacks(&later, &mut self.consts);
                        let reported = if later_packed {
                            self.cx.e.apply_refusal_fallbacks(&later, &mut consts);
                            Ok(())
                        } else if lint_in_place {
                            self.cx.e.report_task_logs_with(0, later, &mut consts)
                        } else if later.is_empty() {
                            Ok(())
                        } else {
                            self.cx.e.report_kernel_refusals_in_command(later, &mut consts)
                        };
                        self.cx.e.effects.consts = consts;
                        if let Err(x) = reported {
                            let _ = self.cx.e.with_ref(&top_ref, |e| e.log_command_exception(x));
                        }
                        let (post_lint_msgs, _) = self.cx.e.take_command_messages(&top_ref, parse_error);
                        report_msgs.extend(post_lint_msgs);
                    }
                }
                let _ = self.cx.e.add_no_index_records();
                let effects = self.cx.e.take_effects();
                for p in &effects.parser {
                    if let crate::elab::command::ParserEffect::Register(
                        ParserEntry::Parser { decl, .. },
                        ..,
                    ) = p
                    {
                        self.registered_parser_decls.push(*decl);
                    }
                }
                {
                    let mut src = Src::new(&mut self.cx.e, None);
                    if let Err(x) = apply_parser_effects(
                        &mut self.fe,
                        &mut self.cx.ps,
                        &mut src,
                        &mut self.parser_entries,
                        effects.parser,
                    ) {
                        extra_diags.push(fatal_header_diagnostic(file_map, cmd_start, x));
                    }
                }
                if taken && let Some((name, header)) = self.cx.e.proof_header.take() {
                    let one = packet.is_none() && self.cx.e.proofs_begun() == proofs_before + 1;
                    packet = Some(if one { crate::elab::lean_meta::proof_worker::packet_of(&mut self.cx.e, name, header, &effects.consts) } else { Err("several theorems".into()) });
                }
                cmd_const_names.extend(effects.consts.iter().map(|c| c.name));
                self.consts.extend(effects.consts);
                self.cx.e.module_records.extend(effects.entries.into_records());
                let handler: std::sync::Arc<str> = "".into();
                for (at, (c, scope)) in effects.commands.into_iter().enumerate() {
                    todo.insert(at, (c, handler.clone(), Some(scope)));
                }
            }

            if broken_off || stopped() {
                drop(captured_lint);
                let _ = self.cx.e.take_command_messages(&top_ref, parse_error);
                let last_idx = earliest_unlinted_snap!();
                return self.cancelled(last_idx, new_text, None);
            }

            self.cx.e.suppress_elab_errors = false;
            self.cx.e.leave_top_level_command();

            if let Some(t0) = t_cmd_elab0 {
                t_elab_ns += t0.elapsed().as_nanos();
            }
            let imports_in_flight = if let Some(kernel) = self.cx.e.m.kernel.as_mut()
                && kernel.has_pending_imports()
            {
                match kernel.try_flush_imports() {
                    Ok(done) => !done,
                    Err(err) => {
                        extra_diags.push(fatal_header_diagnostic(
                            file_map,
                            cmd_start,
                            format!("kernel import flush: {err}"),
                        ));
                        false
                    }
                }
            } else {
                false
            };
            if !imports_in_flight && !pending_import_lints.is_empty() {
                flush_import_lints!(false);
            }
            let has_pending_decls = !imports_in_flight && !self.cx.e.m.kernel_pending.is_empty();
            let mut submission_failed = false;
            let t_cmd_kern0 = log_startup.then(std::time::Instant::now);
            let mut extra_names: Vec<crate::name::Name> = Vec::new();
            if !imports_in_flight {
                let submitted_names: Vec<crate::name::Name> = if has_pending_decls {
                    self.cx.e.m.kernel_pending.iter().copied().collect()
                } else {
                    Vec::new()
                };
                if let Some(ref lint) = captured_lint {
                    if !submitted_names.is_empty() {
                        let own_set: rustc_hash::FxHashSet<crate::name::Name> = lint.frame.all.iter().copied().collect();
                        extra_names = submitted_names.into_iter().filter(|n| !own_set.contains(n)).collect();
                    }
                } else {
                    extra_names = submitted_names;
                    if !lint_checked && !cmd_const_names.is_empty() {
                        let mut seen: rustc_hash::FxHashSet<crate::name::Name> = extra_names.iter().copied().collect();
                        for &n in &cmd_const_names {
                            if seen.insert(n) {
                                extra_names.push(n);
                            }
                        }
                    }
                }
                if !later.is_empty() || deferred.is_some() {
                    self.cx.e.m.kernel_waits();
                } else if has_pending_decls {
                    if let Err(reason) = submit_declarations(&mut self.cx.e.m, &self.cx.unloaded, &mut stages) {
                        submission_failed = true;
                        extra_diags.push(fatal_header_diagnostic(file_map, cmd_start, reason));
                    }
                }
            }

            self.cx.e.defer_proof = false;
            check_internal_failure!();
            let mut all_cmd_msgs = cmd_msgs.clone();
            all_cmd_msgs.extend(report_msgs.iter().cloned());
            let mut cmd_diags =
                messages_to_diagnostics(&all_cmd_msgs, file_map, self.silent_diagnostic_support);
            if let Some(shown) = &mut shown { shown.diagnostics = cmd_diags.len(); }
            cmd_diags.extend(extra_diags);
            if !cmd_diags.is_empty() {
                emit(ElaborateEvent::Diagnostics {
                    diagnostics: cmd_diags.clone(),
                    is_incremental: true,
                });
            }

            if let Some(t0) = t_cmd_kern0 {
                t_kern_ns += t0.elapsed().as_nanos();
            }
            let t_cmd_snap0 = log_startup.then(std::time::Instant::now);
            let lean_msgs = extract_lean_messages(&cmd_msgs);
            let lean_report_msgs = extract_lean_messages(&report_msgs);
            let snap_input = cmd_info
                .or_else(|| self.cx.e.unlinted_info(&top_ref, &[]))
                .and_then(|info| self.cx.e.editor_input(info, cmd_raw_end, lean_msgs, lean_report_msgs));
            let interactive_diags = self
                .lean_file_map
                .as_ref()
                .map(|fm| {
                    messages_to_interactive_diags(
                        &mut self.cx.e,
                        fm.borrow(),
                        &all_cmd_msgs,
                        file_map,
                        self.has_widgets,
                    )
                })
                .unwrap_or_default();
            if let Some(shown) = &mut shown { shown.interactive = interactive_diags.len(); }

            if let Some(t0) = t_cmd_snap0 {
                t_snap_input_ns += t0.elapsed().as_nanos();
            }
            let t_cmd_save0 = log_startup.then(std::time::Instant::now);
            self.cx.e.reset();
            let env_len = self.cx.e.m.env.len();
            let waits = !later.is_empty() || deferred.is_some();
            if let Some(deferred) = &mut deferred { deferred.env_len = env_len; }
            let kernel_cp = if waits || imports_in_flight || !self.cx.e.m.kernel_pending.is_empty() {
                None
            } else {
                self.cx.e.m.kernel.as_ref().and_then(|k| k.command_checkpoint(env_len).ok())
            };
            let deferred_to_kernel = if imports_in_flight {
                captured_lint.is_some() || (!lint_checked && !cmd_const_names.is_empty())
            } else {
                captured_lint.is_some() || !extra_names.is_empty()
            };
            let snap = CommandSnapshot {
                terminal,
                raw_end: cmd_raw_end,
                parsed: Some(cmd_parsed),
                token_end: cmd_token_end,
                elab: self.cx.e.save_command_snapshot(),
                linters: lean_meta::save_frontend_linters(&mut self.cx.e),
                kernel: kernel_cp,
                kernel_checked: !waits && !deferred_to_kernel
                    && !submission_failed
                    && !lint_sync_failed
                    && self.cx.e.m.kernel_pending.is_empty(),
                fe_saved: self.fe.save(),
                file_mark: self.fe.file.mark(),
                parser_entries_len: self.parser_entries.len(),
                registered_parser_decls_len: self.registered_parser_decls.len(),
                consts_len: self.consts.len(),
                diagnostics: cmd_diags,
                snap_input,
                prepared_snap: None,
                cached_refs: None,
                cached_semantic_tokens: None,
                interactive_diags,
                proof: deferred,
            };
            if let Some(t0) = t_cmd_save0 {
                t_save_snap_ns += t0.elapsed().as_nanos();
            }
            // Its messages and info were prepared after its elaboration.
            if stopped() {
                drop(captured_lint);
                let last_idx = earliest_unlinted_snap!();
                return self.cancelled(last_idx, new_text, None);
            }
            let new_snap_idx = self.snapshots.len();
            self.push_snapshot(snap);
            let twin_lint = if self.twin.is_some() { captured_lint.take() } else { None };
            if imports_in_flight {
                if captured_lint.is_some() || (!lint_checked && !cmd_const_names.is_empty()) {
                    let import_extra = if captured_lint.is_some() { Vec::new() } else { cmd_const_names };
                    pending_import_lints.push_back(PendingKernel {
                        snap_idx: new_snap_idx,
                        cmd_start,
                        env_len,
                        extra_names: import_extra,
                        lint: captured_lint,
                        shown,
                        parse_error,
                    });
                    if pending_import_lints.len() >= MAX_PENDING_IMPORT_LINTS {
                        flush_import_lints!(true);
                    }
                }
            } else if self.snapshots[new_snap_idx].proof.is_some() {
                later.push_back(Later::Proof(new_snap_idx));
            } else if waits || captured_lint.is_some() || !extra_names.is_empty() {
                let entry = PendingKernel {
                    snap_idx: new_snap_idx, cmd_start, env_len, extra_names, lint: captured_lint, shown, parse_error,
                };
                if waits {
                    later.push_back(Later::Command { entry, heap_start });
                } else if submission_failed {
                    // There is no receipt for the failed submission. The command
                    // already owns the diagnostic, but its linter must still run in order.
                    drain_pending_kernel!();
                    finish_pending_entry!(entry, false, false, self.snapshots.len());
                } else {
                    pending_kernel.push(self.cx.e.m.kernel.as_ref(), heap_start, entry);
                }
            }
            self.cached_doc = None;
            elaborated_commands += 1;
            if self.twin.is_some() {
                later.clear();
                let (command, asks) = (twin_lint, std::mem::take(&mut self.cx.e.m.kernel_missed));
                if let Some(packet) = packet {
                    let packet = if asks { Err("it asks the kernel".into()) } else { packet };
                    if !self.answer(packet, command, cmd_msgs, parse_error, file_map, cmd_began) { return ElaborateOutcome::Fatal; }
                }
                if asks { return ElaborateOutcome::Fatal; }
                continue;
            }
            if self.cx.e.proofs_begun() > proofs_before && self.snapshots[new_snap_idx].proof.is_none() && let Some(beside) = &mut self.beside {
                let text = &new_text[self.snapshots[new_snap_idx - 1].raw_end..cmd_raw_end];
                beside.took(super::beside::Beside::key(text), cmd_began.elapsed().as_secs_f64() * 1e3);
            }
            self.take_answers(std::time::Duration::ZERO, &mut emit);
            advance_later!(false, cmd_raw_end);

            service_coop!(cmd_raw_end);

            if terminal {
                advance_later!(true, cmd_raw_end);
                flush_import_lints!(true);
                drain_pending_kernel!();
                let (msgs, extra) = finish_kernel!(cmd_start, heap_start);
                check_internal_failure!();
                let mut diags = messages_to_diagnostics(&msgs, file_map, self.silent_diagnostic_support);
                diags.extend(extra);
                if !diags.is_empty() {
                    emit(ElaborateEvent::Diagnostics { diagnostics: diags.clone(), is_incremental: true });
                    self.snapshots[new_snap_idx].diagnostics.extend(diags);
                    self.cached_doc = None;
                }
                break;
            }
        }
        drain_pending_kernel!();

        if log_startup {
            eprintln!(
                "lsp elab summary: reused={keep} cmds={elaborated_commands} resubmitted={kernel_resubmitted} elab={}ms kernel={}ms snap_input={}ms save_snap={}ms",
                t_elab_ns / 1_000_000,
                t_kern_ns / 1_000_000,
                t_snap_input_ns / 1_000_000,
                t_save_snap_ns / 1_000_000,
            );
        }
        self.discarded.clear();
        if std::mem::take(&mut self.collect_taken_back) { lean_meta::collect_taken_back(&mut self.cx.e); }
        self.last_text = new_text.to_owned();
        self.doc_complete = true;
        self.cached_doc = None;
        ElaborateOutcome::Done {
            reused_commands: keep,
            elaborated_commands,
            kernel_resubmitted,
        }
    }

    pub(crate) fn add_sticky_diagnostic(&mut self, msg: String) {
        self.sticky_messages.retain(|m| m != &msg);
        self.sticky_messages.push(msg);
        self.cached_doc = None;
    }

    fn ensure_document(&mut self) -> Result<(lean_rt::obj::Obj, lean_rt::obj::Obj), String> {
        let init = self.init_params_obj.clone().ok_or_else(|| "initParams unavailable".to_owned())?;
        if let Some(doc) = &self.cached_doc {
            return Ok((doc.clone(), init));
        }
        let fm = self.lean_file_map.clone().ok_or_else(|| "fileMap unavailable".to_owned())?;
        let (header, commands, diags) = match &self.broken_header {
            Some(BrokenHeader { at, error }) => {
                let input = self.cx.e.failed_header_input(self.doc_file_map.text().len())?.read(&mut self.cx.e)?;
                let diag = self.cx.e.lean_meta_lsp_error_to_interactive_diag(fm.borrow(), *at, error, self.has_widgets)?;
                (Some(input), &mut [][..], vec![diag])
            }
            None => {
                let diags = self.snapshots.iter().flat_map(|s| s.interactive_diags.iter().cloned()).collect();
                let (header, commands) = self.snapshots.split_first_mut().ok_or_else(|| "header snapshot unavailable".to_owned())?;
                (header.input(&mut self.cx.e), commands, diags)
            }
        };
        let header = header.ok_or_else(|| "header snapshot unavailable".to_owned())?;
        let mut prepared: Vec<lean_rt::obj::Obj> = Vec::with_capacity(commands.len());
        for s in commands {
            if s.prepared_snap.is_none()
                && let Some(input) = s.input(&mut self.cx.e)
            {
                let prep = self.cx.e.lean_meta_lsp_prepare_cmd_snap(fm.borrow(), input.borrow())?;
                s.prepared_snap = Some(prep);
            }
            if let Some(prep) = &s.prepared_snap {
                prepared.push(prep.clone());
            }
        }
        let sticky: Vec<lean_rt::obj::Obj> = self
            .sticky_messages
            .iter()
            .filter_map(|m| self.cx.e.lean_meta_lsp_mk_sticky_diag(fm.borrow(), m).ok())
            .collect();
        fn refs(v: &[lean_rt::obj::Obj]) -> Vec<lean_rt::obj::Ref<'_>> { v.iter().map(|o| o.borrow()).collect() }
        let doc = self.cx.e.lean_meta_lsp_build_document(
            &self.uri,
            &self.module_name,
            self.doc_version,
            fm.borrow(),
            header.borrow(),
            &refs(&prepared),
            &refs(&diags),
            &refs(&sticky),
            self.doc_complete || self.broken_header.is_some(),
        )?;
        self.cached_doc = Some(doc.clone());
        Ok((doc, init))
    }

    fn file_map_for_text(&mut self, text: &str) -> Result<lean_rt::obj::Obj, String> {
        if text == self.doc_file_map.text()
            && let Some(fm) = &self.lean_file_map
        {
            return Ok(fm.clone());
        }
        self.cx.e.lean_meta_lsp_mk_file_map(text)
    }

    fn ensure_inlay_hint_state(&mut self) -> Result<lean_rt::obj::Obj, String> {
        if let Some(st) = &self.inlay_hint_state {
            return Ok(st.clone());
        }
        let st = self.cx.e.lean_meta_lsp_init_inlay_hint_state(self.inlay_hint_pending_first_after_edit)?;
        self.inlay_hint_pending_first_after_edit = false;
        self.inlay_hint_state = Some(st.clone());
        Ok(st)
    }

    pub(crate) fn on_inlay_hints_did_change(&mut self, pre_edit_text: &str, params_json: &str) -> bool {
        let Some(st) = self.inlay_hint_state.clone() else {
            // No inlay hints have been served yet: avoid calling into Lean on edits and mark
            // lazy initialization with `isFirstRequestAfterEdit := true`.
            self.inlay_hint_pending_first_after_edit = true;
            return false;
        };
        let Ok(fm) = self.file_map_for_text(pre_edit_text) else {
            self.inlay_hint_state = None;
            self.inlay_hint_pending_first_after_edit = true;
            return false;
        };
        let Some(init) = self.init_params_obj.clone() else {
            self.inlay_hint_state = None;
            self.inlay_hint_pending_first_after_edit = true;
            return false;
        };
        match self.cx.e.lean_meta_lsp_inlay_hints_did_change(
            &self.uri,
            &self.module_name,
            self.doc_version,
            fm.borrow(),
            init.borrow(),
            st.borrow(),
            params_json,
        ) {
            Ok((new_st, is_insertion)) => {
                self.inlay_hint_state = Some(new_st);
                self.inlay_hint_pending_first_after_edit = false;
                is_insertion
            }
            Err(_) => {
                // Drop to init so a failed shift never leaves stale `oldFinishedSnaps` or
                // unshifted hints for the next `handleInlayHints` call.
                self.inlay_hint_state = None;
                self.inlay_hint_pending_first_after_edit = true;
                false
            }
        }
    }

    pub(crate) fn handle_inlay_hints_cancelled(&mut self, pre_edit_text: &str) -> Result<String, String> {
        let Some(st) = self.inlay_hint_state.clone() else {
            return Ok(r#"{"ok":[],"isComplete":false}"#.to_owned());
        };
        let fm = self.file_map_for_text(pre_edit_text)?;
        self.cx.e.lean_meta_lsp_inlay_hints_cancelled(fm.borrow(), st.borrow())
    }

    fn collect_semantic_tokens_up_to(
        &mut self,
        file_map: &FileMap,
        snap_count: usize,
        begin_pos: u32,
        end_pos: Option<u32>,
    ) -> Result<Vec<u32>, String> {
        let fm = self.lean_file_map.clone().ok_or_else(|| "fileMap unavailable".to_owned())?;
        let count = snap_count.min(self.snapshots.len());
        let mut selected = Vec::with_capacity(count);
        let mut any_missing = false;
        for i in 0..count {
            let snap_end = self.snapshots[i].raw_end as u32;
            if snap_end > begin_pos {
                if self.snapshots[i].cached_semantic_tokens.is_none() {
                    any_missing = true;
                }
                selected.push(i);
            }
            if let Some(end_p) = end_pos
                && snap_end >= end_p
            {
                break;
            }
        }
        if any_missing {
            let mut sem_sess = lean_meta::SemanticTokenSession::enter(&mut self.cx.e)?;
            for &i in &selected {
                if self.snapshots[i].cached_semantic_tokens.is_none() {
                    let toks = match self.snapshots[i].snap_input.as_ref() {
                        Some(si) => sem_sess.collect(si, fm.borrow())?,
                        None => Vec::new(),
                    };
                    self.snapshots[i].cached_semantic_tokens = Some(toks);
                }
            }
        }
        let chunks: Vec<&[lean_meta::RawSemanticToken]> = selected
            .iter()
            .filter_map(|&i| self.snapshots[i].cached_semantic_tokens.as_deref())
            .collect();
        Ok(lean_meta::compute_delta_tokens(file_map, begin_pos, end_pos, &chunks))
    }

    pub(crate) fn handle_semantic_tokens_full_cancelled(
        &mut self,
        pre_edit_file_map: &FileMap,
        prev_version: i64,
    ) -> Result<String, String> {
        if !self.snapshots_valid_for_version {
            return Ok(lean_meta::encode_semantic_tokens_envelope(&[], Some(false)));
        }
        if self.doc_version == prev_version {
            let doc_fm = self.doc_file_map.clone();
            let count = self.snapshots.len();
            let data = self.collect_semantic_tokens_up_to(&doc_fm, count, 0, None)?;
            return Ok(lean_meta::encode_semantic_tokens_envelope(&data, Some(false)));
        }
        // `prev_version` was superseded before `elaborate` ran; mirror stock's synchronous
        // prefix reuse by returning tokens for the header + unchanged commands strictly before
        // `first_diff_pos(self.last_text, pre_edit_file_map.text())`.
        let new_text = pre_edit_file_map.text();
        let diff_pos = first_diff_pos(&self.last_text, new_text).unwrap_or(self.last_text.len().min(new_text.len()));
        if diff_pos <= self.header_end {
            return Ok(lean_meta::encode_semantic_tokens_envelope(&[], Some(false)));
        }
        // Of the later ones, the edited text may have other commands.
        let (_, keep) = self.commands_before(diff_pos);
        let data = self.collect_semantic_tokens_up_to(pre_edit_file_map, keep + 1, 0, None)?;
        Ok(lean_meta::encode_semantic_tokens_envelope(&data, Some(false)))
    }

    fn handle_semantic_tokens_full(&mut self) -> Result<String, String> {
        lsp_phase("request: begin");
        if !self.snapshots_valid_for_version {
            return Ok(lean_meta::encode_semantic_tokens_envelope(&[], Some(self.doc_complete)));
        }
        let doc_fm = self.doc_file_map.clone();
        let count = self.snapshots.len();
        let data = self.collect_semantic_tokens_up_to(&doc_fm, count, 0, None)?;
        lsp_phase("LeapServer.handleSemanticTokensFull");
        Ok(lean_meta::encode_semantic_tokens_envelope(&data, Some(self.doc_complete)))
    }

    fn handle_semantic_tokens_range(&mut self, params_json: &str) -> Result<String, String> {
        #[derive(serde::Deserialize)]
        #[serde(rename_all = "camelCase")]
        struct SemanticTokensRangeParams {
            range: crate::lsp::protocol::Range,
        }
        lsp_phase("request: begin");
        let params = match serde_json::from_str::<SemanticTokensRangeParams>(params_json) {
            Ok(p) => p,
            Err(e) => {
                return Ok(serde_json::json!({
                    "error": { "code": -32602, "message": format!("Cannot parse request params: {params_json}\n{e}") }
                })
                .to_string());
            }
        };
        if !self.snapshots_valid_for_version {
            return Ok(lean_meta::encode_semantic_tokens_envelope(&[], None));
        }
        let doc_fm = self.doc_file_map.clone();
        let begin_pos = doc_fm.lsp_to_utf8(params.range.start) as u32;
        let end_pos = doc_fm.lsp_to_utf8(params.range.end) as u32;
        let count = self.snapshots.len();
        let data = self.collect_semantic_tokens_up_to(&doc_fm, count, begin_pos, Some(end_pos))?;
        lsp_phase("LeapServer.handleSemanticTokensRange");
        Ok(lean_meta::encode_semantic_tokens_envelope(&data, None))
    }

    fn handle_inlay_hints(&mut self, params_json: &str) -> Result<String, String> {
        lsp_phase("request: begin");
        let (doc, init) = self.ensure_document()?;
        let st = self.ensure_inlay_hint_state()?;
        lsp_phase("request: document");
        let (out, new_st) = self.cx.e.lean_meta_lsp_inlay_hints(
            doc.borrow(),
            init.borrow(),
            st.borrow(),
            params_json,
            self.doc_complete,
        )?;
        self.inlay_hint_state = Some(new_st);
        lsp_phase("LeapServer.handleInlayHints");
        Ok(out)
    }

    pub(crate) fn rpc_connect(&mut self) -> Result<String, String> {
        let init = self.init_params_obj.as_ref().ok_or_else(|| "initParams unavailable".to_owned())?;
        self.cx.e.lean_meta_lsp_rpc_connect(fresh_rpc_session_id(), init.borrow())
    }

    pub(crate) fn rpc_keep_alive(&mut self, params_json: &str) -> Result<(), String> {
        self.cx.e.lean_meta_lsp_rpc_keep_alive(params_json)
    }

    pub(crate) fn rpc_release(&mut self, params_json: &str) -> Result<(), String> {
        self.cx.e.lean_meta_lsp_rpc_release(params_json)
    }

    pub(crate) fn handle_hover(&mut self, params_json: &str) -> Result<String, String> {
        let (doc, init) = self.ensure_document()?;
        self.cx.e.lean_meta_lsp_hover(doc.borrow(), init.borrow(), params_json)
    }

    pub(crate) fn handle_definition(&mut self, kind: usize, params_json: &str) -> Result<String, String> {
        let (doc, init) = self.ensure_document()?;
        self.cx.e.lean_meta_lsp_definition(doc.borrow(), init.borrow(), kind, params_json)
    }

    pub(crate) fn handle_plain_goal(&mut self, params_json: &str) -> Result<String, String> {
        let (doc, init) = self.ensure_document()?;
        self.cx.e.lean_meta_lsp_plain_goal(doc.borrow(), init.borrow(), params_json)
    }

    pub(crate) fn handle_plain_term_goal(&mut self, params_json: &str) -> Result<String, String> {
        let (doc, init) = self.ensure_document()?;
        self.cx.e.lean_meta_lsp_plain_term_goal(doc.borrow(), init.borrow(), params_json)
    }

    pub(crate) fn handle_rpc_call(&mut self, params_json: &str) -> Result<String, String> {
        let (doc, init) = self.ensure_document()?;
        self.cx.e.lean_meta_lsp_rpc_call(doc.borrow(), init.borrow(), params_json)
    }

    pub(crate) fn handle_lean_request(&mut self, fn_name: &str, params_json: &str) -> Result<String, String> {
        lsp_phase("request: begin");
        let (doc, init) = self.ensure_document()?;
        lsp_phase("request: document");
        let out = self.cx.e.lean_meta_lsp_request(fn_name, doc.borrow(), init.borrow(), params_json);
        lsp_phase(fn_name);
        out
    }

    fn handle_code_action_request(
        &mut self,
        id: &crate::lsp::jsonrpc::RequestId,
        fn_name: &str,
        params_json: &str,
    ) -> Result<String, String> {
        lsp_phase("request: begin");
        let (doc, init) = self.ensure_document()?;
        lsp_phase("request: document");
        let out = self.cx.e.lean_meta_lsp_request(fn_name, doc.borrow(), init.borrow(), params_json)?;
        lsp_phase(fn_name);
        let is_query_module = serde_json::from_str::<serde_json::Value>(&out)
            .ok()
            .and_then(|v| {
                v.get("ok")?
                    .as_object()
                    .map(|o| o.contains_key("__leapQueryModule"))
            })
            .unwrap_or(false);
        if is_query_module {
            self.code_action_docs.insert(id.clone(), doc);
        }
        Ok(out)
    }

    fn handle_finish_code_action_request(
        &mut self,
        id: &crate::lsp::jsonrpc::RequestId,
        fn_name: &str,
        params_json: &str,
    ) -> Result<String, String> {
        lsp_phase("request: begin");
        let doc = self
            .code_action_docs
            .remove(id)
            .ok_or_else(|| "code action snapshot unavailable".to_owned())?;
        let init = self.init_params_obj.clone().ok_or_else(|| "initParams unavailable".to_owned())?;
        lsp_phase("request: document");
        let out = self.cx.e.lean_meta_lsp_request(fn_name, doc.borrow(), init.borrow(), params_json);
        lsp_phase(fn_name);
        out
    }

    pub(crate) fn drop_code_action_doc(&mut self, id: &crate::lsp::jsonrpc::RequestId) {
        self.code_action_docs.remove(id);
    }

    /// `version` has the text of the last pass, which got to its end.
    pub(crate) fn adopt_version(&mut self, version: i64) {
        crate::lsp::start_pass(version);
        self.doc_version = version;
        self.cached_doc = None;
    }

    /// Advance background `$/leap/moduleRefs` collection by at most one uncached snapshot so
    /// interactive requests and edits can preempt between snapshots; once every snapshot is cached,
    /// put together and return the notification JSON for `version`.
    pub(crate) fn step_module_refs(&mut self, version: i64) -> Result<ModuleRefsStep, String> {
        let fm = self.lean_file_map.clone().ok_or_else(|| "fileMap unavailable".to_owned())?;
        for i in 0..self.snapshots.len() {
            if self.snapshots[i].cached_refs.is_none()
                && let Some(snap) = self.snapshots[i].input(&mut self.cx.e)
            {
                let refs = self.cx.e.lean_meta_lsp_encode_snap_refs(fm.borrow(), snap.borrow())?;
                self.snapshots[i].cached_refs = Some(refs);
                return Ok(ModuleRefsStep::Pending);
            }
        }
        let header = self
            .snapshots
            .first_mut()
            .and_then(|s| s.input(&mut self.cx.e))
            .ok_or_else(|| "header snapshot unavailable".to_owned())?;
        let imports = self.cx.e.lean_meta_lsp_encode_direct_imports(header.borrow())?;
        let module = serde_json::Value::from(self.module_name.as_str());
        let parts: Vec<&str> = self.snapshots.iter().filter_map(|s| s.cached_refs.as_deref()).collect();
        Ok(ModuleRefsStep::Ready(format!(
            r#"{{"version":{version},"module":{module},"isSetupFailure":false,"directImports":{imports},"parts":[{}]}}"#,
            parts.join(",")
        )))
    }

    pub(crate) fn dispatch_request(
        &mut self,
        id: &crate::lsp::jsonrpc::RequestId,
        method: &str,
        params_json: &str,
    ) -> Result<String, String> {
        match method {
            "$/lean/rpc/connect" => self.rpc_connect(),
            "textDocument/hover" => self.handle_hover(params_json),
            "textDocument/declaration" => self.handle_definition(0, params_json),
            "textDocument/definition" => self.handle_definition(1, params_json),
            "textDocument/typeDefinition" => self.handle_definition(2, params_json),
            "$/lean/plainGoal" => self.handle_plain_goal(params_json),
            "$/lean/plainTermGoal" => self.handle_plain_term_goal(params_json),
            "$/lean/rpc/call" => self.handle_rpc_call(params_json),
            "textDocument/completion" => self.handle_lean_request("LeapServer.handleCompletion", params_json),
            "completionItem/resolve" => self.handle_lean_request("LeapServer.handleCompletionItemResolve", params_json),
            "textDocument/documentHighlight" => self.handle_lean_request("LeapServer.handleDocumentHighlight", params_json),
            "textDocument/documentSymbol" => self.handle_lean_request("LeapServer.handleDocumentSymbol", params_json),
            "textDocument/foldingRange" => self.handle_lean_request("LeapServer.handleFoldingRange", params_json),
            "textDocument/signatureHelp" => self.handle_lean_request("LeapServer.handleSignatureHelp", params_json),
            "textDocument/semanticTokens/full" => self.handle_semantic_tokens_full(),
            "textDocument/semanticTokens/range" => self.handle_semantic_tokens_range(params_json),
            "textDocument/inlayHint" => self.handle_inlay_hints(params_json),
            "textDocument/codeAction" => self.handle_code_action_request(id, "LeapServer.handleCodeAction", params_json),
            "codeAction/resolve" => self.handle_code_action_request(id, "LeapServer.handleCodeActionResolve", params_json),
            "$/leap/finishCodeAction" => self.handle_finish_code_action_request(id, "LeapServer.finishCodeAction", params_json),
            "$/leap/finishCodeActionResolve" => self.handle_finish_code_action_request(id, "LeapServer.finishCodeActionResolve", params_json),
            _ => Err(format!("No request handler found for '{method}'")),
        }
    }
}

fn collect_import_nodes(
    stx: &crate::syntax::Syntax,
    import_kind: Name,
    out: &mut Vec<crate::syntax::Syntax>,
) {
    if stx.kind() == import_kind {
        out.push(stx.clone());
        return;
    }
    for child in stx.args() {
        collect_import_nodes(child, import_kind, out);
    }
}

/// The error of a header that doesn't parse, at a line and column as Lean counts them.
struct BrokenHeader {
    at: (usize, usize),
    error: String,
}

struct HeaderInfo {
    input: Option<lean_meta::EditorInput>,
    diagnostics: Vec<LeanDiagnostic>,
    interactive: Vec<lean_rt::obj::Obj>,
}

/// An unchanged import list preserves the environment. The header syntax,
/// messages and import locations all belong to the current source text.
fn header_info(
    e: &mut crate::elab::Elab<crate::meta::Meta>,
    fe: &mut Frontend,
    stx: &crate::syntax::Syntax,
    file_map: &FileMap,
    lean_file_map: Option<&lean_rt::obj::Obj>,
    silent_diagnostic_support: bool,
    has_widgets: bool,
) -> HeaderInfo {
    let mut diagnostics = Vec::new();
    for (pos, end, msg) in std::mem::take(&mut fe.file.errors) {
        let _ = e.log_parse_error(pos, end, msg);
    }
    if let Err(x) = e.lean_meta_header_checks(stx) {
        diagnostics.push(fatal_header_diagnostic(file_map, 0, message(e, x)));
    }
    let (messages, _) = e.take_command_messages(&crate::syntax::Syntax::missing(), false);
    diagnostics.extend(messages_to_diagnostics(&messages, file_map, silent_diagnostic_support));
    let trees = build_header_info_trees(e, stx);
    let lean_msgs = extract_lean_messages(&messages);
    let input = e.unlinted_info(stx, &trees)
        .and_then(|info| e.editor_input(info, fe.file.pos as usize, lean_msgs, Vec::new()));
    let interactive = lean_file_map.map(|fm| {
        messages_to_interactive_diags(e, fm.borrow(), &messages, file_map, has_widgets)
    }).unwrap_or_default();
    HeaderInfo { input, diagnostics, interactive }
}

/// Build `InfoTree` nodes for header `import` commands so `GoTo.locationLinksFromImport` resolves
/// go-to-definition on imported module names.
fn build_header_info_trees(
    e: &mut crate::elab::Elab<crate::meta::Meta>,
    header_stx: &crate::syntax::Syntax,
) -> Vec<crate::elab::info_tree::Tree> {
    use crate::elab::info_tree::{Context, Elaborator, Info, Tree};
    let import_kind = e.m.n("Lean.Parser.Module.import");
    let mut imports = Vec::new();
    collect_import_nodes(header_stx, import_kind, &mut imports);
    if imports.is_empty() {
        return Vec::new();
    }
    let import_elab = e.m.n("import");
    let children: Vec<Tree> = imports
        .into_iter()
        .map(|stx| {
            Tree::Node(
                Info::Command { elaborator: Elaborator::Decl(import_elab), stx },
                Vec::new(),
            )
        })
        .collect();
    let root = Tree::Context(
        Context::Command,
        Box::new(Tree::Node(
            Info::Command { elaborator: Elaborator::Anonymous, stx: header_stx.clone() },
            children,
        )),
    );
    vec![root]
}

fn extract_lean_messages(msgs: &[Rc<LogMessage>]) -> Vec<lean_rt::obj::Obj> {
    msgs.iter()
        .filter(|m| !m.reported)
        .filter_map(|m| m.lean.as_ref().map(|lm| lm.message_obj()))
        .collect()
}

fn messages_to_interactive_diags(
    e: &mut crate::elab::Elab<crate::meta::Meta>,
    lean_file_map: lean_rt::obj::Ref<'_>,
    msgs: &[Rc<LogMessage>],
    file_map: &FileMap,
    has_widgets: bool,
) -> Vec<lean_rt::obj::Obj> {
    let mut out = Vec::new();
    for m in msgs {
        if m.reported {
            continue;
        }
        if let Some(written) = m.interactive.get() {
            out.push(written.clone());
            continue;
        }
        let start_byte = file_map.lsp_to_utf8(file_map.lean_pos_to_lsp(m.line, m.column));
        let end_byte = m
            .end
            .map(|(el, ec)| file_map.lsp_to_utf8(file_map.lean_pos_to_lsp(el, ec)));
        match e.lean_meta_lsp_msg_to_interactive_diag(
            lean_file_map,
            m,
            start_byte,
            end_byte,
            has_widgets,
        ) {
            Ok(diag) => out.push(diag),
            Err(err) => {
                if crate::cli::is_verbose()
                    || std::env::var_os("LEAP_LSP_STATS").is_some()
                {
                    eprintln!("leap-lsp: msg_to_interactive_diag failed: {err}");
                }
            }
        }
    }
    out
}

/// Re-install the retained prefix's checked constants after a full module rollback, restoring
/// the exact held replacements (`w.kept.held`) and per-declaration check limits (`w.limits`)
/// recorded in the kernel client before `rollback_module` clears them. Re-applying a limit to a
/// declaration that already passed under it is safe: it can at worst trigger a prefix discard and
/// full re-elaboration, never accept an invalid declaration.
/// Returns `Ok(true)` if the kernel accepted every retained constant cleanly, `Ok(false)` if any
/// retained constant was refused (so the caller must discard the prefix and re-elaborate from
/// snapshot 0), or `Err(reason)` on a fatal or host-level kernel error.
fn resubmit_retained_prefix(
    kernel: &mut crate::kernel::worker::BuildKernel,
    st: &crate::env::Store,
    env: &crate::env::Env,
    native_module: &crate::kernel::worker::NativeModule,
    own_refs: &[&crate::env::Const],
    allow_discard: bool,
) -> Result<bool, String> {
    let mut saved_holds: Vec<Option<crate::env::Const>> = Vec::with_capacity(own_refs.len());
    let mut saved_limits = Vec::new();
    for &c in own_refs {
        if let Some(idx) = env.unseen_index_of(c.name) {
            saved_holds.push(kernel.held_replacement_of(idx));
            if let Some(lim) = kernel.check_limit_of(idx) {
                saved_limits.push((idx, lim));
            }
        } else {
            saved_holds.push(None);
        }
    }
    kernel.rollback_module().unwrap_or_else(|reason| panic!("{reason}"));
    kernel.begin_module(native_module.clone()).map_err(|error| match error {
        crate::kernel::worker::RequestError::Refused(reason) => reason,
        crate::kernel::worker::RequestError::Irreversible(reason) => panic!("{reason}"),
    })?;
    if own_refs.is_empty() {
        return Ok(true);
    }
    for (&c, held) in own_refs.iter().zip(&saved_holds) {
        if let Some(held) = held {
            kernel.hold(env, c.name, held.clone());
        }
    }
    for (idx, lim) in saved_limits {
        kernel.limit_pending(idx, lim.heartbeats, lim.max_rec_depth);
    }
    let to_submit: Vec<&crate::env::Const> = own_refs
        .iter()
        .zip(&saved_holds)
        .map(|(&c, held)| held.as_ref().unwrap_or(c))
        .collect();
    let check_res = kernel.submit(st, env, &to_submit).and_then(|()| kernel.finish());
    match check_res {
        Ok(()) => Ok(kernel.take_refusals().is_empty()),
        Err(reason) => {
            if kernel.internal_failure().is_some() || !allow_discard {
                Err(reason)
            } else {
                eprintln!("leap lsp: kernel resubmit failed ({reason}); discarding retained prefix");
                Ok(false)
            }
        }
    }
}

/// Generate a non-zero, non-repeating 64-bit RPC session ID using OS entropy so session IDs
/// never collide across open files, Restart File, or Server Restart (matching stock
/// `RpcSession.new`).
fn fresh_rpc_session_id() -> u64 {
    static COUNTER: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    let seq = COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let mut buf = [0u8; 8];
    let mut id = if std::fs::File::open("/dev/urandom")
        .and_then(|mut f| std::io::Read::read_exact(&mut f, &mut buf))
        .is_ok()
    {
        u64::from_le_bytes(buf)
    } else {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos() as u64);
        nanos.wrapping_mul(0x9E37_79B9_7F4A_7C15)
            ^ ((std::process::id() as u64) << 32)
            ^ seq
    };
    if id == 0 {
        id = seq.max(1);
    }
    id
}

#[cfg(test)]
mod tests {
    use super::{fresh_rpc_session_id, layer_split};
    use crate::build::deps::Layers;

    #[test]
    fn a_module_is_looked_for_under_the_first_directory_with_its_root() {
        let dir = std::env::temp_dir().join(format!("leap-find-olean-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("a/Lib")).unwrap();
        std::fs::create_dir_all(dir.join("b/Lib")).unwrap();
        std::fs::write(dir.join("b/Lib/Sub.olean"), "").unwrap();
        std::fs::write(dir.join("b/Other.olean"), "").unwrap();
        let path: Vec<String> = ["a", "b"].iter().map(|d| dir.join(d).display().to_string()).collect();
        let find = |module| super::find_olean(module, &path, &[]);
        assert_eq!(find("Lib.Sub"), Some(dir.join("a/Lib/Sub.olean")), "an empty directory hides the next one's file");
        assert_eq!(find("Other.Sub"), Some(dir.join("b/Other/Sub.olean")));
        assert_eq!(find("Nope"), None);
        assert_eq!(super::find_olean("Nope", &path, &path[1..]), Some(dir.join("b/Nope.olean")), "leap's own build of the root");
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn header_error_beyond_eof_uses_lean_position() {
        let map = super::FileMap::new("import Init\n/-");
        let (pos, msg) = super::plan::parse_imports(map.text()).err().unwrap();
        let start = super::fatal_header_diagnostic(&map, pos, msg).range.start;
        assert_eq!((start.line, start.character), (1, 1));
    }

    #[test]
    fn fresh_rpc_session_ids_are_nonzero_and_distinct() {
        let a = fresh_rpc_session_id();
        let b = fresh_rpc_session_id();
        let c = fresh_rpc_session_id();
        assert_ne!(a, 0);
        assert_ne!(b, 0);
        assert_ne!(c, 0);
        assert_ne!(a, b);
        assert_ne!(b, c);
        assert_ne!(a, c);
    }

    /// A workspace set: the toolchain's 2 modules, Mathlib.Foo of the dependency set, then the root's Clean.First and
    /// Clean.Second.
    #[test]
    fn a_root_module_builds_over_the_dependency_layer_and_a_dependency_over_the_toolchain() {
        let layers = Layers { toolchain: 2, base: 3 };
        // The first root module still splits at the dependency layer, sharing its snapshot with the second.
        assert_eq!(layer_split(layers, Some(3)), 3);
        assert_eq!(layer_split(layers, Some(4)), 3);
        assert_eq!(layer_split(layers, Some(2)), 2);
        assert_eq!(layer_split(layers, None), 3);
    }

    #[test]
    fn unknown_import_formats_search_path_and_full_olean_path() {
        let tmp = std::env::temp_dir().join(format!("leap-unknown-imp-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        let ws_lib = tmp.join("ws/lib/lean");
        let tc_lib = tmp.join("tc/lib/lean");
        std::fs::create_dir_all(&ws_lib).unwrap();
        std::fs::create_dir_all(tc_lib.join("Init")).unwrap();

        let sp = vec![
            ws_lib.display().to_string(),
            String::new(),
            format!("{}/", tc_lib.display()),
        ];

        let unknown = super::format_unknown_import("NoSuch.Mod", &sp, None);
        assert_eq!(
            unknown,
            format!(
                "unknown module prefix 'NoSuch'\n\nNo directory 'NoSuch' or file 'NoSuch.olean' in the search path entries:\n{}\n\n{}/",
                ws_lib.display(),
                tc_lib.display(),
            )
        );

        let missing_tc = super::format_unknown_import("Init.NoSuch.Child", &sp, None);
        assert_eq!(
            missing_tc,
            format!(
                "object file '{}/Init/NoSuch/Child.olean' of module Init.NoSuch.Child does not exist",
                format!("{}/", tc_lib.display()),
            )
        );

        // Unbuilt workspace root without a directory or `.olean` on `search_path` reports unknown prefix,
        // matching `Lean.findOLean`, rather than guessing an arbitrary search-path entry.
        let unbuilt_ws = super::format_unknown_import("App.Missing", &sp, None);
        assert!(unbuilt_ws.starts_with("unknown module prefix 'App'\n\nNo directory 'App' or file 'App.olean'"));

        // A workspace root built in leap's dependency set (no `.olean` on disk) matches its own
        // package's `leanLibDir` on `search_path` lazily on the error path and reports the object-file message.
        let ws_set_dir = tmp.join("ws_set");
        std::fs::create_dir_all(&ws_set_dir).unwrap();
        std::fs::write(
            ws_set_dir.join("modules.txt"),
            "Init.Prelude 0000000000000000000000000000000000000000000000000000000000000000\n\
             Tool 1111111111111111111111111111111111111111111111111111111111111111\n\
             Other.Mod 2222222222222222222222222222222222222222222222222222222222222222\n",
        ).unwrap();
        let ws_roots = super::WorkspaceRootIndex {
            ws_set_dir,
            layout: crate::build::plan::WorkspaceLayout {
                packages: vec![
                    crate::build::plan::WorkspacePkg {
                        key_name: "app".into(),
                        dir: tmp.join("ws"),
                        lean_lib_dir: ws_lib.display().to_string(),
                        ir_dir: tmp.join("ws/ir").display().to_string(),
                    },
                    crate::build::plan::WorkspacePkg {
                        key_name: "other".into(),
                        dir: tmp.join("other"),
                        lean_lib_dir: "/other/lib/lean".into(),
                        ir_dir: "/other/ir".into(),
                    },
                ],
                libraries: vec![crate::build::plan::WorkspaceLib {
                    pkg_key_name: "other".into(),
                    name: "Other".into(),
                    src_dir: tmp.join("other"),
                    roots: vec!["Other".into()],
                    globs: vec![crate::build::plan::GlobMeta { kind: "one".into(), name: "Other".into() }],
                    precompile_modules: false,
                    should_precompile: false,
                    should_precompile_imports: false,
                    is_plugin: true,
                    plugins: Vec::new(),
                }],
                exe_roots: vec![crate::build::plan::WorkspaceExe {
                    pkg_key_name: "app".into(),
                    name: "Tool".into(),
                    root: "Tool".into(),
                    src_file: tmp.join("ws/Tool.lean"),
                    precompile_modules: false,
                    should_precompile_imports: false,
                    plugins: Vec::new(),
                }],
                root_plugins: Vec::new(),
            },
        };
        let built_ws = super::format_unknown_import("Tool.Missing", &sp, Some(&ws_roots));
        assert_eq!(
            built_ws,
            format!("object file '{}/Tool/Missing.olean' of module Tool.Missing does not exist", ws_lib.display()),
        );
        // Built roots only match their own `leanLibDir`, not unrelated search-path entries.
        let still_unknown = super::format_unknown_import("Other.Missing", &sp, Some(&ws_roots));
        assert!(still_unknown.starts_with("unknown module prefix 'Other'\n"));

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn resubmit_retained_prefix_rejects_refusals_and_enforces_decl_limits() {
        use crate::env::{Block, Const, Env, Hints, Kind, Store};
        use crate::kernel::worker::{BuildKernel, NativeModule};

        let (mut bk, server) = BuildKernel::in_process_for_test();
        let mut st = Store::empty();
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let type0 = st.sort(one);
        let nat_n = st.names.of("MyNat");
        let zero_n = st.names.of("MyNat.zero");
        let succ_n = st.names.of("MyNat.succ");
        let nat_e = st.cnst(nat_n, &[]);
        let zero_e = st.cnst(zero_n, &[]);
        let succ_e = st.cnst(succ_n, &[]);
        let n_name = st.names.of("n");
        let succ_ty = st.pi(n_name, crate::expr::BI::Default, nat_e, nat_e);
        let c_nat = Const { name: nat_n, lparams: vec![], ty: type0, kind: Kind::Axiom, unsafe_: false };
        let c_zero = Const { name: zero_n, lparams: vec![], ty: nat_e, kind: Kind::Axiom, unsafe_: false };
        let c_succ = Const { name: succ_n, lparams: vec![], ty: succ_ty, kind: Kind::Axiom, unsafe_: false };
        let mut deep_val = zero_e;
        for _ in 0..48 {
            deep_val = st.app(succ_e, deep_val);
        }
        let deep_n = st.names.of("Deep.val");
        let c_deep = Const {
            name: deep_n,
            lparams: vec![],
            ty: nat_e,
            kind: Kind::Def { value: deep_val, hints: Hints::Regular(0), all: Block::Alone, partial: false },
            unsafe_: false,
        };
        let bad_n = st.names.of("Bad.def");
        let c_bad = Const {
            name: bad_n,
            lparams: vec![],
            ty: type0,
            kind: Kind::Def { value: zero_e, hints: Hints::Regular(0), all: Block::Alone, partial: false },
            unsafe_: false,
        };
        let c_bad_fallback = Const {
            name: bad_n,
            lparams: vec![],
            ty: type0,
            kind: Kind::Axiom,
            unsafe_: false,
        };
        let env = Env::new(vec![c_nat.clone(), c_zero.clone(), c_succ.clone(), c_deep.clone(), c_bad.clone()]);
        let deep_idx = env.unseen_index_of(deep_n).unwrap();
        let native = NativeModule {
            index: 0,
            name: "Test".into(),
            imports: Vec::new(),
            partial_axioms: Vec::new(),
            expose_all: true,
            expose_private_of: Vec::new(),
            unexposed_defs: Default::default(),
        };
        bk.register_module(0, "Test").unwrap();
        bk.begin_module(native.clone()).unwrap();

        // 1. A genuinely ill-typed retained constant must be rejected (never silently dropped).
        let accepted = super::resubmit_retained_prefix(
            &mut bk,
            &st,
            &env,
            &native,
            &[&c_nat, &c_zero, &c_bad],
            true,
        )
        .unwrap();
        assert!(!accepted, "refused constant in retained prefix must force prefix discard");

        // 2. A retained constant that passes unlimited must still fail under the client's recorded heartbeat limit.
        bk.limit_pending(deep_idx, 10, 512);
        let accepted = super::resubmit_retained_prefix(
            &mut bk,
            &st,
            &env,
            &native,
            &[&c_nat, &c_zero, &c_succ, &c_deep],
            true,
        )
        .unwrap();
        assert!(!accepted, "heartbeat-limited constant must not pass on rollback resubmit");

        // 3. Same constant must fail under the client's recorded maxRecDepth limit (48 apps > 1*16 frames).
        bk.limit_pending(deep_idx, 0, 1);
        let accepted = super::resubmit_retained_prefix(
            &mut bk,
            &st,
            &env,
            &native,
            &[&c_nat, &c_zero, &c_succ, &c_deep],
            true,
        )
        .unwrap();
        assert!(!accepted, "maxRecDepth-limited constant must not pass on rollback resubmit");

        // 4. Unlimited retained constants and client-held fallback axioms succeed cleanly even when
        //    `own_refs` carries the original refused constant.
        bk.rollback_module().unwrap();
        bk.begin_module(native.clone()).unwrap();
        bk.hold(&env, bad_n, c_bad_fallback);
        let accepted = super::resubmit_retained_prefix(
            &mut bk,
            &st,
            &env,
            &native,
            &[&c_nat, &c_zero, &c_succ, &c_deep, &c_bad],
            true,
        )
        .unwrap();
        assert!(accepted, "valid constants and client-held fallback axiom must be accepted on resubmit");
        assert!(bk.declared(&st, bad_n), "held fallback axiom must be installed in kernel");

        drop(bk);
        server.join().unwrap();
    }

    /// How the test `test` runs itself in a process of its own for a mode, given in the variable `child`, and gets back what
    /// that printed after `marker`. None where there is no toolchain set or no `leap-elab` to run a session with.
    fn session_child(test: &'static str, child: &'static str, marker: &'static str) -> Option<impl Fn(&str) -> String> {
        let set = || -> Option<std::path::PathBuf> {
            if let Some(dir) = std::env::var_os("LEAP_TOOLCHAIN").map(std::path::PathBuf::from)
                && dir.join("modules.txt").is_file()
            {
                return Some(dir);
            }
            let repo = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).parent()?.to_path_buf();
            let out = std::process::Command::new("python3")
                .args(["-B", "bench/leapmeta-key.py", "dir", "HEAD"])
                .current_dir(&repo)
                .output()
                .ok()?;
            if !out.status.success() {
                return None;
            }
            let key = String::from_utf8_lossy(&out.stdout).trim().to_owned();
            let dir = std::path::PathBuf::from(std::env::var_os("HOME")?).join("code/leap-scratch/deps/leap").join(key);
            dir.join("modules.txt").is_file().then_some(dir)
        };
        let Some(set_dir) = set() else {
            eprintln!("{test}: skipped (no toolchain set)");
            return None;
        };
        let exe = std::env::current_exe().expect("test binary");
        if !exe.ancestors().skip(1).any(|d| d.join("leap-elab").is_file()) {
            eprintln!("{test}: skipped (no sibling leap-elab)");
            return None;
        }
        Some(move |mode: &str| {
            let out = std::process::Command::new(&exe)
                .args(["--exact", &format!("build::lsp_env::tests::{test}"), "--nocapture"])
                .env(child, mode)
                .env("LEAP_TOOLCHAIN", &set_dir)
                .env("LEAP_NATIVE", "off")
                .env("LEAP_NO_INSTR", "1")
                .output()
                .expect("run child session test");
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(
                out.status.success(),
                "mode={mode} failed:\nstdout:\n{stdout}\nstderr:\n{}",
                String::from_utf8_lossy(&out.stderr)
            );
            stdout
                .lines()
                .find_map(|l| l.strip_prefix(marker))
                .unwrap_or_else(|| panic!("mode={mode} missing {marker} in:\n{stdout}"))
                .to_owned()
        })
    }

    /// A session on `text` as `Test.lean` in `dir`, which is made anew.
    fn open_session(dir: &std::path::Path, text: &str) -> super::LspSession {
        let _ = std::fs::remove_dir_all(dir);
        std::fs::create_dir_all(dir).unwrap();
        let file_path = dir.join("Test.lean");
        let cfg = super::SessionConfig {
            set_dir: std::env::var_os("LEAP_TOOLCHAIN").expect("LEAP_TOOLCHAIN").into(),
            uri: crate::lsp::protocol::path_to_uri(&file_path),
            file_path,
            module_name: "Test".into(),
            settings: None,
            natives: Default::default(),
            precompiled: Vec::new(),
            plugins: Vec::new(),
            olean_search_path: Vec::new(),
            workspace_roots: None,
            silent_diagnostic_support: false,
            init_params_json: "{}".into(),
            has_widgets: false,
        };
        let opening = super::LspSession::opening(&cfg, text).expect("opening");
        let base = super::LspBase::load(opening.base, opening.set, &mut |_| {}).expect("LspBase::load");
        super::LspSession::enter(base, cfg, &opening.modules, &super::FileMap::new(text)).expect("LspSession::enter")
    }

    type Diags = Vec<(u32, u32, Option<u8>, String)>;

    fn collect_diags(ev: super::ElaborateEvent, acc: &mut Diags) {
        if let super::ElaborateEvent::Diagnostics { diagnostics, is_incremental } = ev {
            if !is_incremental {
                acc.clear();
            }
            for d in diagnostics {
                acc.push((d.range.start.line, d.range.start.character, d.severity, d.message));
            }
        }
    }

    /// A pass can be cancelled at any moment, in the middle of a tactic or while its messages are made. The next one, after
    /// an edit further down that keeps what the cancelled one finished, has the messages of a clean run.
    #[test]
    fn a_cancelled_pass_leaves_nothing_behind() {
        const CHILD: &str = "LEAP_TEST_CANCELLED_PASS_CHILD";
        const MARKER: &str = "CANCELLED_PASS_WRONG=";
        const ROUNDS: u32 = 24;
        if std::env::var_os(CHILD).is_none() {
            let Some(run_child) = session_child("a_cancelled_pass_leaves_nothing_behind", CHILD, MARKER) else { return };
            assert_eq!(run_child("run"), "[]");
            return;
        }
        // Definitions that take a moment each: theirs is the exception that ends the command. Both edits stay on their lines.
        let text = |top: u32, broken: bool| {
            let mut t = format!("import Init\ndef step0 (n : Nat) : Nat := n + 1 -- {top}\n");
            for i in 1..16 {
                let sum: Vec<String> = (0..24).map(|k| format!("(n + {k}) * step{} (n + {k})", i - 1)).collect();
                t += &format!("def step{i} (n : Nat) : Nat := {}\n", sum.join(" + "));
            }
            t + "theorem uses (n : Nat) : step15 n = step15 n := rfl\n"
                + &format!("theorem last (n : Nat) : n ≤ n + 1 := by {}\n", if broken { "exact nope" } else { "omega" })
        };
        let dir = std::env::temp_dir().join(format!("leap-cancelled-pass-{}", std::process::id()));
        let mut sess = open_session(&dir, &text(0, true));
        let mut pass = |version: i64, text: &str, is_cancelled: &dyn Fn() -> bool| {
            let mut diags = Diags::new();
            let outcome = sess.elaborate(
                &super::FileMap::new(text), version, is_cancelled, |ev| collect_diags(ev, &mut diags),
                |_, _, _| {}, |_| None, |_, _| {},
            );
            (outcome, diags)
        };
        let (outcome, clean) = pass(1, &text(0, true), &|| false);
        assert!(matches!(outcome, super::ElaborateOutcome::Done { .. }), "{outcome:?}");
        assert!(matches!(&clean[..], [(_, _, Some(1), m)] if m.contains("nope")), "{clean:?}");
        let began = std::time::Instant::now();
        pass(2, &text(1, true), &|| false);
        let whole = began.elapsed();
        let (mut wrong, mut cancelled) = (Vec::new(), 0);
        for round in 0..ROUNDS {
            let version = 3 + 2 * i64::from(round);
            let stop = std::sync::atomic::AtomicBool::new(false);
            std::thread::scope(|scope| {
                scope.spawn(|| {
                    std::thread::sleep(whole * round / ROUNDS);
                    // In the order of the server's reader.
                    stop.store(true, std::sync::atomic::Ordering::Release);
                    crate::lsp::cancel_before(version + 1);
                });
                let (outcome, _) = pass(version, &text(round % 2, false), &|| stop.load(std::sync::atomic::Ordering::Acquire));
                cancelled += u32::from(matches!(outcome, super::ElaborateOutcome::Cancelled { .. }));
            });
            let (outcome, diags) = pass(version + 1, &text(round % 2, true), &|| false);
            assert!(matches!(outcome, super::ElaborateOutcome::Done { .. }), "{outcome:?}");
            if diags != clean {
                wrong.push((round, diags));
            }
        }
        assert!(cancelled > ROUNDS / 2, "only {cancelled} passes were cancelled");
        println!("{MARKER}{}", serde_json::to_string(&wrong).unwrap());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Edits that come faster than a pass over the edited command takes leave the commands above it as they are.
    #[test]
    fn cancelled_passes_keep_the_commands_above_the_edit() {
        const CHILD: &str = "LEAP_TEST_CANCELLED_PASSES_CHILD";
        const MARKER: &str = "REUSED_COMMANDS=";
        const ABOVE: usize = 12;
        if std::env::var_os(CHILD).is_none() {
            let Some(run_child) = session_child("cancelled_passes_keep_the_commands_above_the_edit", CHILD, MARKER) else { return };
            assert_eq!(run_child("run"), format!("[{ABOVE},{ABOVE}]"));
            return;
        }
        let above: String = (0..ABOVE).map(|i| format!("theorem above{i} : {i} = {i} := rfl\n")).collect();
        let text = |typed: &str| format!("import Init\n{above}theorem edited : 1 = 1 := by\n  {typed}\n\ndef below := 1\n");
        let dir = std::env::temp_dir().join(format!("leap-cancelled-passes-{}", std::process::id()));
        let mut session = open_session(&dir, &text("skip"));
        let mut version = 0;
        let mut pass = |typed: &str, cancelled: bool| {
            version += 1;
            session.elaborate(
                &super::FileMap::new(&text(typed)), version, &|| cancelled, |_| {}, |_, _, _| {}, |_| None, |_, _| {},
            )
        };
        assert!(matches!(pass("skip", false), super::ElaborateOutcome::Done { .. }));
        let mut reused = Vec::new();
        // Each character but the last cancels the pass over the one before.
        for word in ["exact rfl", "decide"] {
            for end in 1..word.len() {
                let outcome = pass(&word[..end], true);
                assert!(matches!(outcome, super::ElaborateOutcome::Cancelled { .. }), "{outcome:?}");
            }
            let super::ElaborateOutcome::Done { reused_commands, .. } = pass(word, false) else { panic!("an uncancelled pass ended early") };
            reused.push(reused_commands);
        }
        println!("{MARKER}{}", serde_json::to_string(&reused).unwrap());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// The first pass can be over another text than the session was opened with, when an edit comes before it, and end early
    /// like any. The file's header can stop parsing for a while, too. The messages are those of the text at the time.
    #[test]
    fn an_edit_can_come_before_the_first_pass() {
        const CHILD: &str = "LEAP_TEST_EARLY_EDIT_CHILD";
        const MARKER: &str = "EARLY_EDIT=";
        // The lines move, so that a message at an old place shows.
        let text = |header: &str, moved: usize, early: &str, below: &str| {
            format!("{header}\n{}theorem early : 1 = {early} := rfl\ntheorem between : 2 = 2 := rfl\ntheorem below : 3 = {below} := rfl\n", "\n".repeat(moved))
        };
        let (opened, edited) = (text("import Init", 0, "1", "3"), text("import Init", 2, "5", "3"));
        let (below, broken) = (text("import Init", 2, "5", "6"), text("import Init import ?", 1, "1", "3"));
        // The text each session is opened with, those of its passes, and which of these end after two commands.
        let sessions: [(&str, &[&str], &[usize]); 5] = [
            (&edited, &[&edited], &[]),
            (&opened, &[&edited], &[]),
            (&below, &[&below], &[]),
            (&opened, &[&edited, &below], &[0]),
            (&opened, &[&broken, &edited, &below], &[]),
        ];
        let Ok(session) = std::env::var(CHILD) else {
            let Some(run_child) = session_child("an_edit_can_come_before_the_first_pass", CHILD, MARKER) else { return };
            let messages: Vec<Diags> = std::thread::scope(|scope| {
                let runs: Vec<_> = (0..sessions.len()).map(|i| scope.spawn({ let run = &run_child; move || run(&i.to_string()) })).collect();
                runs.into_iter().map(|run| serde_json::from_str(&run.join().unwrap()).unwrap()).collect()
            });
            assert!(messages[0].iter().any(|m| m.0 == 3 && m.2 == Some(1)), "{:?}", messages[0]);
            assert_eq!(messages[1], messages[0], "an edit before the first pass");
            assert_eq!(messages[3], messages[2], "and one below it, after the first pass was interrupted");
            assert_eq!(messages[4], messages[2], "a header that didn't parse, before two edits");
            return;
        };
        let (opened, texts, stops) = sessions[session.parse::<usize>().unwrap()];
        let dir = std::env::temp_dir().join(format!("leap-early-edit-{}", std::process::id()));
        let mut session = open_session(&dir, opened);
        let mut diags = Diags::new();
        for (i, text) in texts.iter().enumerate() {
            let parsed = std::cell::Cell::new(0);
            diags.clear();
            let outcome = session.elaborate(
                &super::FileMap::new(text), i as i64 + 2, &|| stops.contains(&i) && parsed.get() > 2, |ev| collect_diags(ev, &mut diags),
                |_, _, _| parsed.set(parsed.get() + 1), |_| None, |_, _| {},
            );
            assert!(match outcome {
                super::ElaborateOutcome::Fatal => *text == broken,
                super::ElaborateOutcome::Cancelled { .. } => stops.contains(&i),
                super::ElaborateOutcome::Done { .. } => *text != broken && !stops.contains(&i),
                super::ElaborateOutcome::HeaderChanged => false,
            }, "pass {i}: {outcome:?}");
        }
        println!("{MARKER}{}", serde_json::to_string(&diags).unwrap());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// While a command is typed, its syntax lacks the parts that aren't there yet, and it is elaborated all the same. The
    /// messages are stock Lean's.
    #[test]
    fn half_typed_syntax_is_elaborated() {
        const CHILD: &str = "LEAP_TEST_HALF_TYPED_CHILD";
        const MARKER: &str = "HALF_TYPED=";
        let in_proof = |typed: &str| format!("import Init\ntheorem typed (n : Nat) : n = n := by\n{typed}\n");
        // The last `match` is tried again with the types' indices as discriminants, without the helper declarations of its first
        // attempt. The second one's error isn't about a pattern's type, and is shown rather than the first one's.
        let two_attempts = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/match_second_attempt.lean"));
        let nameless = |keyword: &str| format!("import Init\n{keyword}\n\nprivate def below : Nat := 1\n");
        let states: [(String, &[(usize, usize, &str)]); 9] = [
            (two_attempts.into(), &[(22, 2, "Invalid pattern: Too many arguments to `rswitcher`; expected 0 explicit arguments")]),
            (in_proof("  match"), &[(3, 0, "unexpected end of input")]),
            (in_proof("  match n"), &[(2, 2, "Missing cases:\n_"), (3, 0, "unexpected end of input; expected 'with'")]),
            (in_proof("  match n with\n  |"), &[(3, 2, "Invalid pattern"), (4, 0, "unexpected end of input")]),
            (in_proof("  match n with\n  | 0 => rfl\n  | k"), &[(5, 0, "unexpected end of input; expected '=>'")]),
            (in_proof("  match n with\n  | 0 => rfl\n  | k + 1 => rfl"), &[]),
            ("import Init\nsyntax \"foo \" term,+ : term\nmacro_rules | `(foo $\n".into(),
                &[(2, 19, "unexpected token '$'; expected '`(tactic|', 'do' or no space before spliced term")]),
            (nameless("opaque"), &[(1, 6, "unexpected token 'private'; expected identifier"), (3, 8, "unexpected token 'def'; expected ':'")]),
            (nameless("axiom"), &[(1, 5, "unexpected token 'private'; expected identifier"), (3, 8, "unexpected token 'def'; expected ':'")]),
        ];
        // With all of Lean imported, a documentation comment alone is the beginning of `register_linter_set`.
        let of_lean: [(String, &[(usize, usize, &str)]); 1] = [("import Lean\n/-- a\n".into(), &[(2, 0, "unterminated comment")])];
        if std::env::var_os(CHILD).is_none() {
            let Some(run_child) = session_child("half_typed_syntax_is_elaborated", CHILD, MARKER) else { return };
            assert_eq!(run_child("Init"), states.len().to_string());
            assert_eq!(run_child("Lean"), of_lean.len().to_string());
            return;
        }
        let of = std::env::var(CHILD).unwrap();
        let states = if of == "Init" { &states[..] } else { &of_lean[..] };
        let dir = std::env::temp_dir().join(format!("leap-half-typed-{}", std::process::id()));
        let mut session = open_session(&dir, &format!("import {of}\n"));
        let mut differ = Vec::new();
        for (i, (text, expected)) in states.iter().enumerate() {
            let mut diags = Diags::new();
            let outcome = session.elaborate(
                &super::FileMap::new(text), i as i64 + 2, &|| false, |ev| collect_diags(ev, &mut diags), |_, _, _| {}, |_| None, |_, _| {},
            );
            assert!(matches!(outcome, super::ElaborateOutcome::Done { .. }), "{text}: {outcome:?}");
            let mut errors: Vec<_> = diags.iter().filter(|d| d.2 == Some(1)).map(|d| (d.0 as usize, d.1 as usize, &d.3[..])).collect();
            errors.sort();
            if errors != *expected { differ.push(format!("{text}: {errors:?}, not {expected:?}")); }
        }
        // A complete command's refusal by the kernel is shown although the command dropped it, also after text that isn't a
        // command.
        let dropped = r##"import Lean
open Lean Elab Command
elab "#add_bad" : command => liftCoreM <| addDecl <| .thmDecl {
  name := `refused, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
elab "#wrap_bad" : command => do
  withReader (fun ctx => { ctx with suppressElabErrors := true }) do elabCommand (← `(#add_bad))
"##;
        for (i, before) in ["", "set_option Elab.async false\n", ") \n", "set_option Elab.async false\n) \n"].iter().enumerate() {
            if of == "Init" { break; }
            let text = format!("{dropped}{before}#wrap_bad\n");
            let mut diags = Diags::new();
            session.elaborate(
                &super::FileMap::new(&text), (states.len() + i) as i64 + 2, &|| false, |ev| collect_diags(ev, &mut diags), |_, _, _| {}, |_| None, |_, _| {},
            );
            let line = text.lines().count() as u32 - 1;
            let shown: Vec<u32> = diags.iter().filter(|d| d.2 == Some(1) && d.3.contains("(kernel)")).map(|d| d.0 as u32).collect();
            if shown != [line] { differ.push(format!("{before:?}: the refusal is shown in lines {shown:?}, not once in {line}: {diags:?}")); }
        }
        assert!(differ.is_empty(), "{}", differ.join("\n"));
        println!("{MARKER}{}", states.len());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// The editor's text of a message and its form for the info view are made together: writing a goal with its context can
    /// take longer than the proof.
    #[test]
    fn a_message_is_written_once() {
        const CHILD: &str = "LEAP_TEST_MESSAGE_ONCE_CHILD";
        const MARKER: &str = "MESSAGE_ONCE=";
        if std::env::var_os(CHILD).is_none() {
            let Some(run_child) = session_child("a_message_is_written_once", CHILD, MARKER) else { return };
            assert_eq!(run_child("run"), "[\"x\",[[3,0,1,\"written\"]]]");
            return;
        }
        let dir = std::env::temp_dir().join(format!("leap-message-once-{}", std::process::id()));
        let written = dir.join("written");
        // The message adds an `x` to the file each time it is written.
        let text = format!("import Lean\nopen Lean Elab Command\n\nrun_cmd logError (.lazy fun _ => do\n  \
            discard <| (IO.FS.withFile {written:?} .append (·.putStr \"x\")).toBaseIO\n  return m!\"written\")\n");
        let mut session = open_session(&dir, &text);
        let mut diags = Diags::new();
        let outcome = session.elaborate(
            &super::FileMap::new(&text), 1, &|| false, |ev| collect_diags(ev, &mut diags), |_, _, _| {}, |_| None, |_, _| {},
        );
        assert!(matches!(outcome, super::ElaborateOutcome::Done { .. }), "{outcome:?}");
        let written = std::fs::read_to_string(&written).unwrap_or_default();
        println!("{MARKER}{}", serde_json::to_string(&(written, diags)).unwrap());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// The errors of a theorem's statement and of each step of its proof are told while the proof goes on, but not one that `first` takes
    /// back, nor those of a command that Lean code runs, which can drop them. Each message is written once.
    #[test]
    fn errors_of_a_running_command_are_told() {
        const CHILD: &str = "LEAP_TEST_RUNNING_ERRORS_CHILD";
        const MARKER: &str = "RUNNING_ERRORS=";
        if std::env::var_os(CHILD).is_none() {
            let Some(run_child) = session_child("errors_of_a_running_command_are_told", CHILD, MARKER) else { return };
            // The lines of the errors told of before each `look`, of those the file has at its end, and of all that were ever told of.
            // `quietly` drops the statement's error alone: the proof's (line 34) comes from a task of its own, as in stock Lean.
            assert_eq!(run_child("run"), "[\"x\",[[7],[11,12],[],[17],[],[],[]],[7,11,12,17,34],[7,11,12,17]]");
            return;
        }
        let dir = std::env::temp_dir().join(format!("leap-running-errors-{}", std::process::id()));
        let (looked, written, burst, early) = (dir.join("looked"), dir.join("written"), dir.join("burst"), dir.join("early"));
        // Each `look` and each time the error is written adds an `x` to a file of its own. `written_early` keeps what `burst` has written by then.
        let text = format!("import Lean\nopen Lean Elab Tactic\nelab \"look\" : tactic => IO.FS.withFile {looked:?} .append (·.putStr \"x\")\n\
            elab \"fails\" : tactic => logError (.lazy fun _ => do discard <| (IO.FS.withFile {written:?} .append (·.putStr \"x\")).toBaseIO; return m!\"written\")\n\
            elab \"burst\" : tactic => do for i in [:150] do logError (.lazy fun _ => do discard <| (IO.FS.withFile {burst:?} .append (·.putStr \"x\")).toBaseIO; return m!\"burst {{i}}\")\n\
            elab \"written_early\" : tactic => do IO.FS.writeFile {early:?} (← IO.FS.readFile {burst:?})\n\
            \ntheorem statement (n : Nat) (h : n = (\"a\" : String)) : n = n := by\n  look\n  rfl\n\
            \ntheorem both (n : Nat) (h : n = (\"b\" : String)) : n = n := by\n  have h : n = (\"c\" : String) := rfl\n  look\n  rfl\n\
            theorem back (n : Nat) : n = n := by\n  first | (have h : n = (\"d\" : String) := rfl; fail) | look\n  fails\n  look\n  rfl\n\
            #guard_msgs (drop error) in\ntheorem guarded (n : Nat) (h : n = (\"e\" : String)) : n = n := by\n  look\n  rfl\n\
            #guard_msgs (drop error) in\ntheorem guarded' (n : Nat) : n = n := by\n  have h : n = (\"f\" : String) := rfl\n  look\n  rfl\n\
            elab \"quietly \" c:command : command => do\n  let before := (← get).messages\n  Command.elabCommand c\n  modify fun s => {{ s with messages := before }}\n\
            quietly theorem quiet (n : Nat) (h : n = (\"g\" : String)) : n = n := by\n  have h : n = (\"h\" : String) := rfl\n  look\n  rfl\n\
            theorem many (n : Nat) : n = n := by\n{}  rfl\n\
            theorem bursts (n : Nat) (h : n = (\"i\" : String)) : n = n := by\n  burst\n  written_early\n  rfl\n", "  have h : n = (\"m\" : String) := rfl\n".repeat(150));
        let [many, bursts] = ["theorem many", "theorem bursts"].map(|t| text[..text.find(t).unwrap()].lines().count() as u32);
        let mut session = open_session(&dir, &text);
        let file_map = super::FileMap::new(&text);
        let told = std::rc::Rc::new(std::cell::RefCell::new(Vec::<(usize, Vec<u32>)>::new()));
        session.tell_running_errors(file_map.clone(), Box::new({
            let (told, looked) = (told.clone(), looked.clone());
            move |errors| told.borrow_mut().push((std::fs::read(&looked).map_or(0, |l| l.len()), errors.iter().map(|d| d.range.start.line).collect()))
        }));
        let mut diags = Diags::new();
        let outcome = session.elaborate(&file_map, 1, &|| false, |ev| collect_diags(ev, &mut diags), |_, _, _| {}, |_| None, |_, _| {});
        assert!(matches!(outcome, super::ElaborateOutcome::Done { .. }), "{outcome:?}");
        // What was told of between each look and the one before it.
        let looks = std::fs::read(&looked).map_or(0, |l| l.len());
        let told = told.borrow();
        let at: Vec<Vec<u32>> = (0..looks).map(|k| told.iter().filter(|t| t.0 == k).flat_map(|t| t.1.iter().copied()).collect()).collect();
        let mut lines: Vec<u32> = diags.iter().filter(|d| d.2 == Some(1) && d.0 < many).map(|d| d.0).collect();
        lines.sort_unstable();
        // All that it was ever told of.
        let ever: Vec<u32> = told.iter().flat_map(|t| t.1.iter().copied()).collect();
        // Of many errors the first ones are told of, each once.
        assert_eq!(ever.iter().copied().filter(|l| (many..bursts).contains(l)).collect::<Vec<_>>(), (many + 1..=many + 100).collect::<Vec<_>>());
        // So they are when one step has them all, and only those are written before the command's end.
        assert_eq!(ever.iter().copied().filter(|l| *l >= bursts).collect::<Vec<_>>(), [vec![bursts], vec![bursts + 1; 99]].concat());
        assert_eq!([&early, &burst].map(|file| std::fs::read(file).unwrap().len()), [99, 150]);
        assert_eq!(diags.iter().filter(|d| d.0 == bursts + 1 && d.2 == Some(1)).count(), 150);
        let ever: Vec<u32> = ever.into_iter().filter(|l| *l < many).collect();
        println!("{MARKER}{}", serde_json::to_string(&(std::fs::read_to_string(&written).unwrap_or_default(), at, lines, ever)).unwrap());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Text typed one character after the other, and deleted again, has the messages of the same text elaborated from the
    /// start after each of them. What is typed goes on with the command above it, ends it, or begins one of its own, and
    /// which of these can change with every character (`dsimp o`, `dsimp only`).
    #[test]
    fn typed_text_has_the_messages_of_a_fresh_elaboration() {
        const CHILD: &str = "LEAP_TEST_TYPED_TEXT_CHILD";
        const MARKER: &str = "TYPED_TEXT_MESSAGES=";
        type Messages = Vec<(String, Diags)>;
        let Ok(mode) = std::env::var(CHILD) else {
            let Some(run_child) = session_child("typed_text_has_the_messages_of_a_fresh_elaboration", CHILD, MARKER) else { return };
            let [typed, fresh] = std::thread::scope(|scope| {
                ["typed", "fresh"].map(|mode| scope.spawn(|| serde_json::from_str::<Messages>(&run_child(mode)).unwrap())).map(|t| t.join().unwrap())
            });
            assert_eq!(typed.len(), fresh.len());
            for (typed, fresh) in typed.iter().zip(&fresh) { assert_eq!(typed, fresh, "typed, and elaborated from the start"); }
            return;
        };
        let proof = "theorem below (a b : Nat) (h : (fun x => x + 0) a = b) : a = b ∧ True := by\n  have k := h\n";
        // A command whose parser, written in Lean, fails when a `!` comes anywhere after it.
        let reads_ahead = "open Lean Parser Elab Command\n\
            def quiet : Parser := { fn := fun c s => if (c.extract s.pos c.endPos).contains '!' then s.mkError \"quiet\" else s }\n\
            @[combinator_formatter quiet] def quiet.formatter : PrettyPrinter.Formatter := pure ()\n\
            @[combinator_parenthesizer quiet] def quiet.parenthesizer : PrettyPrinter.Parenthesizer := pure ()\n\
            @[command_parser] def ahead := leading_parser \"#ahead\" >> quiet\n\
            @[command_elab ahead] def elabAhead : CommandElab := fun _ => logInfo \"quiet\"\n\
            #ahead\n";
        // The text above, the typed text and the text below.
        let documents = [
            (proof, "  dsimp only at h", "\n  exact ⟨h, trivial⟩\n"),
            (proof, "  simp only [Nat.add_zero] at h ⊢", "\n  exact ⟨h, trivial⟩\n"),
            (proof, "  obtain rfl | hn := Nat.eq_zero_or_pos a <;> simp_all", "\n\nexample : 1 = 1 := rfl\n"),
            (proof, "  refine ⟨?_, trivial⟩; exact h", ""),
            (proof, "  constructor\n  · exact h\n  · trivial", "\n\ntheorem last : True := trivial\n"),
            (proof, "  exact ⟨by rw [← h], trivial⟩ -- done", "\n\ndef last := 1\n"),
            ("structure S where\n  x : Nat\n", "  y : Nat := x\n  deriving Repr", "\n\n#check S.y\n"),
            ("inductive T where\n  | a\n", "  | b (n : Nat) : T", "\n\n#check T.b\n"),
            ("def f : Nat → Nat\n  | 0 => 0\n", "  | n + 1 => f n\ntermination_by n => n", "\n\n#eval f 3\n"),
            ("def g (n : Nat) : Nat := go n\n", "where go (n : Nat) : Nat := n + 1", "\n\n#eval g 3\n"),
            ("def v := 1\n\n", "@[simp] theorem v_eq : v = 1 := rfl", ""),
            ("structure P where\n  x : Nat\n\n", "/-- A note. -/ @[simp] ", "theorem v_eq : 1 = 1 := rfl\n"),
            ("def w := 1\n", "open Nat in\nset_option maxRecDepth 100 in", "\ntheorem w_eq : w = 1 := rfl\n"),
            ("#check Nat.succ 1", " /- open -/", "\n"),
            ("axiom a : List Nat", " /- open -/", "\n\n#check a\n"),
            ("def s := \"a\"", " ++ \"b\" ++ s!\"{1}\"", "\n\n#eval s\n"),
            (reads_ahead, "def x := 1\n-- !", "\n"),
            ("notation \"⟪\" a \"⟫\" => a + 1\n", "example : ⟪1⟫ = 2 := rfl", "\n"),
        ];
        let dir = std::env::temp_dir().join(format!("leap-typed-text-{}", std::process::id()));
        // A change in the header takes every command back.
        let text = |header: usize, (above, typed, below): (&str, &str, &str)| format!("import Lean -- {header}\ntheorem first : 1 + 1 = 2 := by\n  decide\n\n{above}{typed}{below}");
        let header = |version: usize| if mode == "fresh" { version } else { 0 };
        let mut session = open_session(&dir, &text(header(1), (documents[0].0, "", documents[0].2)));
        let mut messages = Messages::new();
        for document in documents {
            let ends: Vec<usize> = document.1.char_indices().map(|(i, _)| i).chain([document.1.len()]).collect();
            for &end in ends.iter().chain(ends.iter().rev()) {
                let version = messages.len() + 1;
                let typed = &document.1[..end];
                let text = text(header(version), (document.0, typed, document.2));
                let mut diags = Diags::new();
                let outcome = session.elaborate(
                    &super::FileMap::new(&text), version as i64, &|| false, |ev| collect_diags(ev, &mut diags),
                    |_, _, _| {}, |_| None, |_, _| {},
                );
                assert!(matches!(outcome, super::ElaborateOutcome::Done { .. }), "{outcome:?}");
                messages.push((typed.to_owned(), diags));
            }
        }
        println!("{MARKER}{}", serde_json::to_string(&messages).unwrap());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A command's messages come before the next command begins, also those of its proof: its kernel check and its linters,
    /// which end later, add only their own.
    #[test]
    fn a_command_shows_its_messages_before_the_next_begins() {
        const CHILD: &str = "LEAP_TEST_MESSAGES_BEFORE_NEXT_CHILD";
        const MARKER: &str = "MESSAGES_BEFORE_NEXT=";
        if std::env::var_os(CHILD).is_none() {
            let Some(run_child) = session_child("a_command_shows_its_messages_before_the_next_begins", CHILD, MARKER) else { return };
            assert_eq!(run_child("run"), "ok");
            return;
        }
        let text = |top: u32| {
            let mut t = format!("import Init\ndef top : Nat := {top}\n");
            for i in 0..8 {
                t += &format!("def wrong{i} : Nat := \"a\"\ntheorem open{i} (n : Nat) : n + top = top + n := by\n  skip\ndef linted{i} (unused{i} : Nat) : Nat := top\n");
            }
            t
        };
        let dir = std::env::temp_dir().join(format!("leap-messages-before-next-{}", std::process::id()));
        let mut sess = open_session(&dir, &text(0));
        for version in 1..4 {
            let text = text(version as u32);
            let shown = std::cell::RefCell::new(Diags::new());
            let outcome = sess.elaborate(
                &super::FileMap::new(&text), version, &|| false, |ev| collect_diags(ev, &mut shown.borrow_mut()),
                |start, _, _| {
                    let errors = shown.borrow().iter().filter(|d| d.2 == Some(1)).count();
                    assert_eq!(errors, text[..start].matches("wrong").count() + text[..start].matches("open").count(), "version {version}, at byte {start}");
                },
                |_| None, |_, _| {},
            );
            assert!(matches!(outcome, super::ElaborateOutcome::Done { .. }), "{outcome:?}");
            let shown = shown.into_inner();
            let mut once = shown.clone();
            once.sort();
            once.dedup();
            assert_eq!(once.len(), shown.len(), "a message came twice: {shown:?}");
            assert_eq!(shown.iter().filter(|d| d.2 == Some(1)).count(), 16, "{shown:?}");
            assert_eq!(shown.iter().filter(|d| d.3.contains("unused")).count(), 8, "a linter's warning is missing: {shown:?}");
        }
        println!("{MARKER}ok");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// What a finished command has takes the place of what was shown of it before. A message whose text is made anew each time
    /// it is formatted comes once, and one of a task that ends late comes at its place, also after an edit further down.
    /// The kernel checks `slow` so long that, once the Lean code is loaded, its linters run when the tasks of `late` are
    /// queued, and end before these do.
    #[test]
    fn a_finished_command_has_its_messages_once_and_in_order() {
        const CHILD: &str = "LEAP_TEST_FINISHED_MESSAGES_CHILD";
        const MARKER: &str = "FINISHED_MESSAGES=";
        if std::env::var_os(CHILD).is_none() {
            let Some(run_child) = session_child("a_finished_command_has_its_messages_once_and_in_order", CHILD, MARKER) else { return };
            assert_eq!(run_child("run"), "ok");
            return;
        }
        let text = |slow: u32, last: u32| format!("{}theorem slow : leaves 13 {slow} < 1000003 := by kernel_decide\n{}def last : Nat := {last}\n", r#"import Lean
open Lean Elab Tactic Language
elab "log_task " ms:num text:str : tactic => do
  let log := MessageLog.empty.add { fileName := "", pos := ⟨1, 0⟩, data := m!"{text.getString}" }
  let tree := SnapshotTree.mk { diagnostics := (← Snapshot.Diagnostics.ofMessageLog log) } #[]
  let task ← BaseIO.asTask (do IO.sleep ms.getNat.toUInt32; return tree)
  Core.logSnapshotTask { stx? := none, cancelTk? := none, task }
elab "kernel_decide" : tactic => do
  let g ← getMainGoal
  let p ← g.getType
  let inst ← Meta.synthInstance (mkApp (mkConst ``Decidable) p)
  g.assign (mkApp3 (mkConst ``of_decide_eq_true) p inst (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)))
def leaves : Nat → Nat → Nat
  | 0, a => a % 1000003
  | n + 1, a => (leaves n (2 * a) + leaves n (2 * a + 1)) % 1000003
theorem lazy : True := by
  run_tac logInfo (MessageData.lazy fun _ => do return m!"made at {← IO.monoNanosNow}")
  trivial
"#, r#"theorem late : True := by
  log_task 400 "first"
  log_task 0 "second"
  trivial
"#);
        let dir = std::env::temp_dir().join(format!("leap-finished-messages-{}", std::process::id()));
        let mut sess = open_session(&dir, &text(1, 0));
        let mut before: Option<Vec<String>> = None;
        for version in 1..6 {
            // The last two passes elaborate `slow` and `late` again, now that the Lean code they run is loaded.
            let text = if version < 4 { text(1, version as u32) } else { text(version as u32, 3) };
            let (mut shown, mut made) = (Diags::new(), std::collections::BTreeSet::new());
            let outcome = sess.elaborate(
                &super::FileMap::new(&text), version, &|| false,
                |ev| {
                    collect_diags(ev, &mut shown);
                    made.extend(shown.iter().filter(|d| d.3.starts_with("made at")).map(|d| d.3.clone()));
                },
                |_, _, _| {}, |_| None, |_, _| {},
            );
            assert!(matches!(outcome, super::ElaborateOutcome::Done { .. }), "{outcome:?}");
            let shown: Vec<String> = shown.into_iter().map(|d| d.3).collect();
            assert!(matches!(&shown[..], [made, first, second] if made.starts_with("made at") && first == "first" && second == "second"), "version {version}: {shown:?}");
            assert_eq!(made.len(), 1, "formatted more than once: {made:?}");
            // With the three theorems' silent `Goals accomplished!`.
            assert_eq!(sess.snapshots.iter().map(|s| s.interactive_diags.len()).sum::<usize>(), 3 + 3);
            if version < 4 && let Some(before) = &before { assert_eq!(*before, shown, "a kept command's messages changed"); }
            before = Some(shown);
        }
        println!("{MARKER}ok");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Finished proofs are marked where stock marks them: a theorem or a proposition's `example` that the file has itself,
    /// that a macro expands to, or that stands after `… in`, but none that a command written in Lean elaborates.
    #[test]
    fn finished_proofs_of_the_file_are_marked() {
        const CHILD: &str = "LEAP_TEST_FINISHED_PROOFS_CHILD";
        const MARKER: &str = "FINISHED_PROOFS=";
        // Lean 4.37's server has the message at the lines that say so.
        let text = "import Lean\nopen Lean Elab Command\n\
            elab \"elab_thm \" x:ident : command => do elabCommand (← `(theorem $x : 1 = 1 := by simp))\n\
            elab \"elab_example\" : command => do elabCommand (← `(example : 1 = 1 := by simp))\n\
            elab \"same \" c:command : command => elabCommand c\n\
            macro \"macro_thm \" x:ident : command => `(theorem $x : 1 = 1 := by simp)\n\
            macro \"macro_elab \" x:ident : command => `(elab_thm $x)\n\
            elab_thm t1\n\
            elab_example\n\
            same theorem t2 : 1 = 1 := by simp\n\
            macro_elab t3\n\
            run_cmd elabCommand (← `(theorem $(mkIdent `t4) : 1 = 1 := by simp))\n\
            open Nat in elab_thm t5\n\
            macro_thm t6 -- marked\n\
            open Nat in theorem t7 : 1 = 1 := by simp -- marked\n\
            theorem t8 : 1 = 1 := by simp -- marked\n\
            example : 1 = 1 := by simp -- marked\n\
            example : Nat := 3\n";
        if std::env::var_os(CHILD).is_none() {
            let Some(run_child) = session_child("finished_proofs_of_the_file_are_marked", CHILD, MARKER) else { return };
            let marked: Vec<usize> = serde_json::from_str(&run_child("run")).unwrap();
            let expected: Vec<usize> = text.lines().enumerate().filter(|(_, line)| line.ends_with("-- marked")).map(|(i, _)| i).collect();
            assert_eq!(marked, expected);
            return;
        }
        let dir = std::env::temp_dir().join(format!("leap-finished-proofs-{}", std::process::id()));
        let mut sess = open_session(&dir, text);
        sess.silent_diagnostic_support = true;
        let mut diags = Diags::new();
        let outcome = sess.elaborate(
            &super::FileMap::new(text), 1, &|| false, |ev| collect_diags(ev, &mut diags), |_, _, _| {}, |_| None, |_, _| {},
        );
        assert!(matches!(outcome, super::ElaborateOutcome::Done { .. }), "{outcome:?}");
        assert!(diags.iter().all(|d| d.3 == "Goals accomplished!"), "{diags:?}");
        println!("{MARKER}{}", serde_json::to_string(&diags.iter().map(|d| d.0).collect::<Vec<_>>()).unwrap());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// While the header doesn't parse, requests see a document that has nothing but the header's error, not the text of the
    /// last pass. Once it parses again, they see the text.
    #[test]
    fn a_broken_header_has_no_document_of_the_text_before() {
        const CHILD: &str = "LEAP_TEST_BROKEN_HEADER_CHILD";
        const MARKER: &str = "BROKEN_HEADER=";
        if std::env::var_os(CHILD).is_none() {
            let Some(run_child) = session_child("a_broken_header_has_no_document_of_the_text_before", CHILD, MARKER) else { return };
            run_child("run");
            return;
        }
        let good = "import Lean\n/-! Some text about the module. -/\ndef foo : Nat := 3\ntheorem bar : foo = 3 := by\n  rfl\n\
            @[server_rpc_method]\ndef myRpc (n : Nat) : Lean.Server.RequestM (Lean.Server.RequestTask Nat) :=\n  return .pure (n + 10)\n";
        let dir = std::env::temp_dir().join(format!("leap-broken-header-{}", std::process::id()));
        let mut sess = open_session(&dir, good);
        let mut version = 0;
        let mut pass = |sess: &mut super::LspSession, text: &str| {
            version += 1;
            sess.elaborate(&super::FileMap::new(text), version, &|| false, |_| {}, |_, _, _| {}, |_| None, |_, _| {})
        };
        let uri = sess.uri.clone();
        let send = |sess: &mut super::LspSession, method: &str, params: serde_json::Value| {
            let out = sess.dispatch_request(&crate::lsp::jsonrpc::RequestId::Int(1), method, &params.to_string()).unwrap();
            serde_json::from_str::<serde_json::Value>(&out).unwrap()
        };
        let request = |sess: &mut super::LspSession, method: &str, line: u32, character: u32| {
            send(sess, method, serde_json::json!({ "textDocument": { "uri": uri }, "position": { "line": line, "character": character } }))["ok"].clone()
        };
        // What the infoview or a widget calls, on a connection of its own.
        let call = |sess: &mut super::LspSession, line: u32, method: &str, params: serde_json::Value| {
            let connected = send(sess, "$/lean/rpc/connect", serde_json::json!({ "uri": uri }));
            send(sess, "$/lean/rpc/call", serde_json::json!({
                "textDocument": { "uri": uri }, "position": { "line": line, "character": 0 },
                "sessionId": connected["ok"]["sessionId"], "method": method, "params": params,
            }))
        };
        let typed = ("\n\nimport\n", 3);
        for versions in [&[typed, typed][..], &[("-- foo\nimport\n", 2)], &[]] {
            assert!(matches!(pass(&mut sess, good), super::ElaborateOutcome::Done { .. }));
            assert!(request(&mut sess, "textDocument/hover", 2, 5).to_string().contains("foo : Nat"));
            assert!(request(&mut sess, "$/lean/plainGoal", 4, 2).to_string().contains("foo = 3"));
            assert_ne!(request(&mut sess, "textDocument/documentSymbol", 0, 0), serde_json::json!([]));
            assert_eq!(call(&mut sess, 8, "myRpc", 7.into())["ok"], 17);
            for &(broken, last_line) in versions {
                assert!(matches!(pass(&mut sess, broken), super::ElaborateOutcome::Fatal));
                for (line, character) in [(0, 2), (1, 5)] {
                    for method in ["textDocument/hover", "$/lean/plainGoal", "$/lean/plainTermGoal"] {
                        assert_eq!(request(&mut sess, method, line, character), serde_json::Value::Null, "{method} {line}:{character}");
                    }
                }
                for method in ["textDocument/documentSymbol", "textDocument/foldingRange"] {
                    assert_eq!(request(&mut sess, method, 0, 0), serde_json::json!([]), "{method}");
                }
                // The module's own procedures are gone with its commands.
                assert_eq!(call(&mut sess, last_line, "myRpc", 7.into())["error"]["code"], -32601);
                let shown = call(&mut sess, last_line, "Lean.Widget.getInteractiveDiagnostics", serde_json::json!({}))["ok"].clone();
                let shown: Vec<_> = shown.as_array().unwrap().iter().map(|d| (d["range"]["start"]["line"].clone(), d["message"]["text"].clone())).collect();
                assert_eq!(shown, [(last_line.into(), "unexpected end of input; expected identifier".into())]);
            }
        }
        println!("{MARKER}ok");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A command that an edit elaborates again takes the quotation context it had in the first pass, also among commands of
    /// the same source, whose contexts have the same hint: after an edit, its undoing, a deletion to the end of the file,
    /// and a pass that was cancelled anywhere.
    #[test]
    fn a_command_keeps_its_quotation_context() {
        const CHILD: &str = "LEAP_TEST_QUOTATION_CONTEXT_CHILD";
        const MARKER: &str = "QUOTATION_CONTEXT_DONE=";
        if std::env::var_os(CHILD).is_none() {
            let Some(run_child) = session_child("a_command_keeps_its_quotation_context", CHILD, MARKER) else { return };
            run_child("run");
            return;
        }
        let head = "import Lean\nopen Lean Elab Command\n";
        let show = "run_cmd logInfo m!\"{(← read).quotContext?}\"\n";
        let text = |n: u32| format!("{head}{show}{show}def middle : Nat := {n}\n{show}{show}");
        let dir = std::env::temp_dir().join(format!("leap-quotation-context-{}", std::process::id()));
        let mut sess = open_session(&dir, &text(0));
        let mut version = 0;
        let mut pass = |text: &str, polls: usize| {
            version += 1;
            let mut diags = Diags::new();
            let left = std::cell::Cell::new(polls);
            let is_cancelled = || {
                left.set(left.get().saturating_sub(1));
                left.get() == 0
            };
            let outcome = sess.elaborate(
                &super::FileMap::new(text), version, &is_cancelled, |ev| collect_diags(ev, &mut diags),
                |_, _, _| {}, |_| None, |_, _| {},
            );
            (matches!(outcome, super::ElaborateOutcome::Done { .. }), diags)
        };
        let (done, first) = pass(&text(0), usize::MAX);
        assert!(done);
        let contexts: std::collections::BTreeSet<&String> = first.iter().map(|d| &d.3).collect();
        assert!(first.len() == 4 && contexts.len() == 4 && contexts.iter().all(|c| c.contains("_hygCtx")), "{first:?}");
        for n in [1, 0] {
            assert_eq!(pass(&text(n), usize::MAX), (true, first.clone()));
        }
        let (kept, _) = first.split_at(2);
        assert_eq!(pass(&format!("{head}{show}{show}"), usize::MAX), (true, kept.to_vec()));
        assert_eq!(pass(&text(0), usize::MAX), (true, first.clone()));
        let mut cancelled = 0;
        while !pass(&text(1 + cancelled), 1 + cancelled as usize).0 {
            assert_eq!(pass(&text(0), usize::MAX), (true, first.clone()), "after a pass cancelled at poll {cancelled}");
            cancelled += 1;
        }
        assert!(cancelled > 4, "only {cancelled} passes were cancelled");
        println!("{MARKER}{cancelled}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Cancelling while `service_coop!` drains deferred linters (`finish_pending_entry!`) must roll
    /// back the unlinted snapshot and return the taken request instead of marking an interrupted
    /// lint snapshot `kernel_checked`; the next document version must then produce the exact same
    /// diagnostics as a clean run.
    #[test]
    fn cancelled_coop_drain_rolls_back_and_matches_clean_diagnostics() {
        const CHILD: &str = "LEAP_TEST_COOP_DRAIN_CANCEL_CHILD";
        const DIAGS_MARKER: &str = "COOP_DRAIN_DIAGS=";
        if std::env::var_os(CHILD).is_none() {
            let Some(run_child) = session_child("cancelled_coop_drain_rolls_back_and_matches_clean_diagnostics", CHILD, DIAGS_MARKER) else { return };
            let clean = run_child("clean");
            for mode in ["before_lint", "after_lint"] {
                let got = run_child(mode);
                assert_eq!(
                    got, clean,
                    "mode={mode}: v2 diagnostics after cancelled drain must match a clean run"
                );
            }
            return;
        }

        let mode = std::env::var(CHILD).unwrap();
        let v1_text = "import Init\ndef linted (unusedVar : Nat) : Nat := 2\ndef tail : Nat := 3\n";
        let v2_text = "import Init\ndef linted (unusedVar : Nat) : Nat := 2\ndef tail : Nat := 4\n";
        let linted_start = v1_text.find("def linted").unwrap();
        let tail_start = v1_text.find("def tail").unwrap();

        let tmp = std::env::temp_dir().join(format!("leap-coop-drain-cancel-{mode}-{}", std::process::id()));

        if mode == "clean" {
            let fm2 = super::FileMap::new(v2_text);
            let mut sess = open_session(&tmp, v2_text);
            let mut clean_diags = Vec::new();
            let outcome = sess.elaborate(
                &fm2,
                2,
                &|| false,
                |ev| collect_diags(ev, &mut clean_diags),
                |_, _, _| {},
                |_| None,
                |_, _| {},
            );
            assert!(matches!(outcome, super::ElaborateOutcome::Done { .. }));
            assert!(
                clean_diags.iter().any(|(_, _, _, m)| m.contains("unusedVar")),
                "clean run missing unusedVar warning: {clean_diags:?}"
            );
            println!("{DIAGS_MARKER}{}", serde_json::to_string(&clean_diags).unwrap());
            let _ = std::fs::remove_dir_all(&tmp);
            return;
        }

        let fm1 = super::FileMap::new(v1_text);
        let fm2 = super::FileMap::new(v2_text);
        let mut sess = open_session(&tmp, v1_text);

        // Trigger a cooperative `textDocument/codeAction` right after `def linted` finishes (while
        // its deferred `unusedVariables` linter is pending), and flip the cancel flag during the
        // drain — either before `run_deferred_lint` (`before_lint`) or right after the first check
        // so `run_deferred_lint` executes under a set cancel flag (`after_lint`).
        let running = std::cell::Cell::new(0);
        let cancel_armed = std::cell::Cell::new(false);
        let cancel_active = std::cell::Cell::new(false);
        let fired = std::cell::Cell::new(false);
        let ca_params = r#"{"range":{"start":{"line":1,"character":4},"end":{"line":1,"character":10}},"context":{"diagnostics":[]}}"#;
        let mut responded = false;
        let is_cancelled = || {
            if cancel_active.get() {
                return true;
            }
            if cancel_armed.get() {
                // First `is_cancelled()` inside `finish_pending_entry!` returns false while setting
                // the global cancel flag so `run_deferred_lint` is interrupted mid-flight, then the
                // post-lint `is_cancelled()` returns true and rolls back the snapshot.
                cancel_armed.set(false);
                cancel_active.set(true);
                crate::lsp::cancel_before(running.get() + 1);
                return false;
            }
            false
        };
        // Again and again at the same place: the snapshots taken back don't pile up.
        for version in 1..=6 {
            running.set(version);
            cancel_armed.set(false);
            cancel_active.set(false);
            fired.set(false);
            let outcome = sess.elaborate(
                &fm1,
                version,
                &is_cancelled,
                |_| {},
                |_, _, _| {},
                |end| {
                    if !fired.get() && end >= tail_start {
                        fired.set(true);
                        if mode == "before_lint" {
                            cancel_active.set(true);
                            crate::lsp::cancel_before(version + 1);
                        } else {
                            cancel_armed.set(true);
                        }
                        return Some(super::CooperativeAction::Request {
                            id: crate::lsp::jsonrpc::RequestId::Int(99),
                            method: "textDocument/codeAction".into(),
                            params_json: ca_params.into(),
                        });
                    }
                    None
                },
                |_, _| {
                    responded = true;
                },
            );
            assert!(!responded, "cancelled drain must not send a response before returning Cancelled");
            match outcome {
                super::ElaborateOutcome::Cancelled { valid_end, interrupted_request } => {
                    assert!(
                        valid_end <= linted_start,
                        "mode={mode}: expected rollback before `def linted` ({linted_start}), got valid_end={valid_end}"
                    );
                    let (id, method, _) = interrupted_request.expect("taken request must be returned on Cancelled");
                    assert_eq!(id, crate::lsp::jsonrpc::RequestId::Int(99));
                    assert_eq!(method, "textDocument/codeAction");
                }
                other => panic!("mode={mode}: expected Cancelled, got {other:?}"),
            }
            assert!(sess.discarded.len() <= 1, "mode={mode}, version {version}: {} discarded snapshots", sess.discarded.len());
        }

        // Now elaborate v2 cleanly on the same session and report its diagnostics to the parent.
        let mut v2_diags = Vec::new();
        let outcome2 = sess.elaborate(
            &fm2,
            7,
            &|| false,
            |ev| collect_diags(ev, &mut v2_diags),
            |_, _, _| {},
            |_| None,
            |_, _| {},
        );
        assert!(matches!(outcome2, super::ElaborateOutcome::Done { .. }), "v2 outcome: {outcome2:?}");
        assert!(
            v2_diags.iter().any(|(_, _, _, m)| m.contains("unusedVar")),
            "mode={mode}: expected unusedVariables warning after rollback, got {v2_diags:?}"
        );
        println!("{DIAGS_MARKER}{}", serde_json::to_string(&v2_diags).unwrap());

        let _ = std::fs::remove_dir_all(&tmp);
    }
}
