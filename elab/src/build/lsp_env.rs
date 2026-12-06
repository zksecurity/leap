//! Single-module incremental elaboration session for the LSP file worker (`leap-elab lsp-worker`).
//!
//! Reuses the file-build driver's dependency snapshot, kernel bootstrap image, parser tables,
//! and command elaboration loop, adding per-command `CommandSnapshot` checkpoints and
//! Option A kernel rollback (`rollback_module` + `begin_module` + prefix re-submit) so edits
//! re-elaborate only from the first changed command onward.
#![forbid(unsafe_code)]
use super::artifacts::Artifacts;
use super::checkpoint;
use super::deps::DependencySet;
use super::driver::{
    self, CommandParser, Cx, SET_DATA, SET_PARTIAL_AXIOMS, Stages, apply_parser_effects,
    deps_snapshot_with_progress, enter_module, install_dependencies, lean_exception, message,
    prepare_dependencies, submit_declarations, visible_renames,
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
use crate::parse::parsers::{AliasInfo, Parsers, Src};
use crate::parse::state::{Entry as ParserEntry, Export as ParserExport};
use rustc_hash::{FxHashMap, FxHashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

/// Inputs needed to initialize an incremental LSP session for one open Lean file.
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
    RpcKeepAlive(String),
    RpcRelease(String),
}

/// Result of elaborating a document version.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ElaborateOutcome {
    Done {
        reused_commands: usize,
        elaborated_commands: usize,
        kernel_resubmitted: usize,
    },
    Cancelled,
    /// The file's header (`module` / `prelude` / `import`s) changed; watchdog must restart the worker.
    HeaderChanged,
    /// Header failed to parse or named an unavailable import; fatal diagnostics were emitted.
    FatalHeader,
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
    /// Byte offset where the command ended (including trailing whitespace: `fe.file.pos`).
    raw_end: usize,
    /// Byte offset where the command's last token ended (`stx.tail_pos()`), or `raw_end` for post-header.
    token_end: usize,
    elab: CommandElabSnapshot,
    linters: FrontendLinterCheckpoint,
    fe_saved: FrontendSaved,
    file_mark: FileMark,
    parser_entries_len: usize,
    registered_parser_decls_len: usize,
    consts_len: usize,
    /// Diagnostics emitted by this command (or header diagnostics for snapshot 0).
    diagnostics: Vec<LeanDiagnostic>,
    /// Frozen `LeapServer.SnapInput` (`stx`, `endPos`, `env`, `infoTrees`) for interactive queries.
    snap_input: Option<lean_rt::obj::Obj>,
    /// Cached `Widget.InteractiveDiagnostic` objects for this command (preserves RPC identity across edits below).
    interactive_diags: Vec<lean_rt::obj::Obj>,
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

/// Long-lived incremental elaboration session inside one `lsp-worker` process.
pub(crate) struct LspSession {
    cx: Cx,
    fe: Frontend,
    aliases: Rc<FxHashMap<Name, AliasInfo>>,
    native_module: crate::kernel::worker::NativeModule,
    consts: Vec<crate::env::Const>,
    parser_entries: Vec<(Option<Name>, ParserEntry)>,
    registered_parser_decls: Vec<Name>,
    snapshots: Vec<CommandSnapshot>,
    header_key: ParsedHeaderKey,
    header_end: usize,
    last_text: String,
    uri: String,
    module_name: String,
    doc_version: i64,
    file_path_str: String,
    silent_diagnostic_support: bool,
    has_widgets: bool,
    init_params_obj: Option<lean_rt::obj::Obj>,
    lean_file_map: Option<lean_rt::obj::Obj>,
    sticky_messages: Vec<String>,
    cached_doc: Option<lean_rt::obj::Obj>,
    /// Temporary working directory (persisted terms backing file + snap link), cleaned up on drop.
    work_dir: PathBuf,
    /// Cache leases kept alive for the session's lifetime.
    _deps_lease: super::cache::Lease,
    _kernel_lease: Option<driver::DependencyImage>,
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

/// Partition `set` into `(base, extra_restorable)` where `base` is the layer `target_module` builds over
/// ([`layer_split`]), and `extra_restorable` is the strict transitive import closure of `direct_imports` in the
/// suffix.
fn partition_dependency_set(
    mut set: DependencySet,
    target_module: &str,
    direct_imports: &[plan::Import],
) -> Result<(DependencySet, Vec<super::deps::Module>), Vec<String>> {
    let all_index: FxHashMap<String, usize> = set
        .modules
        .iter()
        .enumerate()
        .map(|(i, m)| (m.header.module.clone(), i))
        .collect();

    let mut missing = Vec::new();
    for imp in direct_imports {
        if !all_index.contains_key(&imp.module) {
            missing.push(imp.module.clone());
        }
    }
    if !missing.is_empty() {
        return Err(missing);
    }

    // The layer `target_module` builds over, which keeps all of the toolchain in `base` so builtin parser
    // initializers are always present and its snapshot is reused.
    let split = set.layers.map(|layers| layer_split(layers, all_index.get(target_module).copied()));

    let prefix_len = match split {
        Some(i) => i,
        None => {
            if let Some(&idx) = all_index.get(target_module) {
                idx
            } else {
                set.modules.len()
            }
        }
    };

    let suffix = set.modules.split_off(prefix_len);
    // The prefix is a layer over the toolchain's, whose layers below it stay.
    set.layers = set.layers.map(|l| super::deps::Layers { toolchain: l.toolchain, base: prefix_len });
    let prefix_hashes: FxHashMap<&str, Hash> = set.modules.iter().map(|m| (m.header.module.as_str(), m.hash)).collect();
    let base_names: FxHashSet<String> = set.modules.iter().map(|m| m.header.module.clone()).collect();

    // Collect the strict transitive import closure of `direct_imports` that lives in `suffix`.
    let suffix_map: FxHashMap<String, usize> = suffix
        .iter()
        .enumerate()
        .map(|(i, m)| (m.header.module.clone(), i))
        .collect();
    let mut needed = vec![false; suffix.len()];
    let mut stack: Vec<usize> = Vec::new();
    for imp in direct_imports {
        if !base_names.contains(&imp.module)
            && let Some(&idx) = suffix_map.get(&imp.module)
            && !needed[idx]
        {
            needed[idx] = true;
            stack.push(idx);
        }
    }
    while let Some(idx) = stack.pop() {
        for dep in &suffix[idx].header.direct {
            if !base_names.contains(&dep.module)
                && let Some(&j) = suffix_map.get(&dep.module)
                && !needed[j]
            {
                needed[j] = true;
                stack.push(j);
            }
        }
    }

    // Keep needed modules in their topological order from `suffix`.
    // If every needed module in `suffix` was built over `base` (`deps::Module::built_over`), restore them lazily via
    // `checkpoint::restore_artifact` so `base` shares cached snapshots across files in the workspace.
    // Otherwise (e.g. multi-batch `.lake/leap/set`), fall back to including all non-target modules in `base`.
    let compatible = suffix
        .iter()
        .enumerate()
        .all(|(i, m)| !needed[i] || m.built_over(&prefix_hashes));
    if compatible {
        let extra = suffix
            .into_iter()
            .enumerate()
            .filter_map(|(i, m)| needed[i].then_some(m))
            .collect();
        return Ok((set, extra));
    }
    // Fallback: recombine `set` and `suffix`, dropping `target_module` and any module that
    // transitively imports `target_module`.
    let mut exclude: FxHashSet<String> = FxHashSet::default();
    exclude.insert(target_module.to_owned());
    for m in suffix {
        if exclude.contains(&m.header.module)
            || m.header.direct.iter().any(|d| exclude.contains(&d.module))
        {
            exclude.insert(m.header.module);
        } else {
            set.modules.push(m);
        }
    }
    Ok((set, Vec::new()))
}

/// Build a single-module `Layout` over `base` + `extra` + `target_module`.
fn build_session_layout(
    base: &DependencySet,
    extra: &[super::deps::Module],
    extra_is_module: &[bool],
    target_module: &str,
    target_file: &Path,
    is_module: bool,
    direct_imports: &[plan::Import],
) -> Result<Layout, String> {
    let mut names: Vec<String> = base.names().map(String::from).collect();
    let mut imports = base.imports();
    let deps = names.len();
    let mut stock = vec![usize::MAX; deps];
    let mut files = vec![PathBuf::new(); deps];
    let mut module_flags = vec![false; deps];
    let mut sourceless = vec![false; deps];
    let mut index: FxHashMap<String, usize> =
        names.iter().enumerate().map(|(k, n)| (n.clone(), k)).collect();

    for (m, &m_is_module) in extra.iter().zip(extra_is_module) {
        let mut own = Vec::with_capacity(m.header.direct.len());
        for d in &m.header.direct {
            let &j = index.get(&d.module).ok_or_else(|| {
                format!("{} imports {}, which is not in the dependency set", m.header.module, d.module)
            })?;
            let flags: String = [(d.public, 'p'), (d.all, 'a'), (d.meta, 'm')]
                .into_iter()
                .filter(|(on, _)| *on)
                .map(|(_, c)| c)
                .collect();
            own.push((j, flags));
        }
        let k = names.len();
        index.insert(m.header.module.clone(), k);
        names.push(m.header.module.clone());
        imports.push(own);
        stock.push(usize::MAX);
        files.push(PathBuf::new());
        module_flags.push(m_is_module);
        sourceless.push(false);
    }

    let mut target_imports = Vec::with_capacity(direct_imports.len());
    for imp in direct_imports {
        let &j = index.get(&imp.module).ok_or_else(|| {
            format!(
                "unknown module prefix '{}'\n\nNo directory '{}' or file '{}.olean' in the search path entries",
                imp.module,
                imp.module.replace('.', "/"),
                imp.module.replace('.', "/")
            )
        })?;
        target_imports.push((j, imp.flags()));
    }
    names.push(target_module.to_owned());
    imports.push(target_imports);
    stock.push(usize::MAX);
    files.push(target_file.to_path_buf());
    module_flags.push(is_module);
    sourceless.push(false);

    Ok(Layout {
        names,
        imports,
        stock,
        files,
        module: module_flags,
        deps,
        unbuildable: FxHashMap::default(),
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
    let pos = file_map.utf8_to_lsp(byte_pos);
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

/// Merge `Elab.inServer = true` into Lake's module settings JSON so `lean_meta::begin_module`
/// imports `module` files at the `.server` level and enables server-only diagnostics (`Goals accomplished!`).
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
        if !arr.iter().any(|s| s.get("name").and_then(|n| n.as_str()) == Some("Elab.inServer")) {
            arr.push(entry);
        }
        return val.to_string();
    }
    serde_json::json!({
        "settings": [entry],
        "package": serde_json::Value::Null,
        "precompile": false,
    })
    .to_string()
}

impl LspSession {
    /// Open an incremental elaboration session for `config` with initial normalized `file_map`.
    /// Returns `Ok(session)` on success, or `Err((byte_pos, error_message))` on fatal header/import errors.
    pub(crate) fn open(
        config: SessionConfig,
        file_map: &FileMap,
        on_progress: &mut dyn FnMut(&str),
    ) -> Result<Self, (usize, String)> {
        let text = file_map.text();
        let (is_module, direct_imports) = plan::parse_imports(text)?;
        let header_key = ParsedHeaderKey::from_imports(is_module, &direct_imports);

        lsp_phase("open: begin");
        let full_set = DependencySet::load(&config.set_dir);
        let (base, extra) = partition_dependency_set(full_set, &config.module_name, &direct_imports)
            .map_err(|missing| {
                let first = &missing[0];
                let path = first.replace('.', "/");
                (
                    0usize,
                    format!(
                        "unknown module prefix '{first}'\n\nNo directory '{path}' or file '{path}.olean' in the search path entries"
                    ),
                )
            })?;

        let extra_is_module: Vec<bool> = extra
            .iter()
            .map(|m| {
                let a = m.open();
                let data: super::deps::SetModuleData = crate::json::from_slice_deep(
                    a.section(crate::artifact::Section::Module)
                        .unwrap_or_else(|e| panic!("{}: {e}", m.header.module)),
                )
                .expect("restored module data");
                data.is_module()
            })
            .collect();

        lsp_phase("open: dependency set partition");
        let layout = build_session_layout(
            &base,
            &extra,
            &extra_is_module,
            &config.module_name,
            &config.file_path,
            is_module,
            &direct_imports,
        )
        .map_err(|e| (0usize, e))?;

        let work_dir = std::env::temp_dir().join(format!("leap-lsp-worker-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&work_dir);
        let deps_dir = work_dir.join("deps");
        std::fs::create_dir_all(&deps_dir).map_err(|e| (0, format!("create worker dir: {e}")))?;

        if !config.natives.is_empty() {
            lean_meta::precompiled::set_natives(config.natives);
        }
        if !config.precompiled.is_empty() {
            lean_meta::precompiled::set_precompiled(config.precompiled);
        }

        let kernel_worker = crate::kernel::worker::BuildKernel::start();
        let order: Vec<usize> = (layout.deps..layout.names.len()).collect();
        let mut roots: Vec<String> = layout.roots(&order).into_iter().map(str::to_owned).collect();

        // Use the user's shared content-addressed snapshot cache (`~/.cache/leap/snapshots`, unless
        // `LEAP_BUILD_CACHE` overrides it) so `lake serve` reuses the dependency snapshot and kernel
        // bootstrap image already built by `leap build` instead of re-ingesting into `projects/`.
        let cache_source = crate::elab::lean_meta::cache_dir();
        let snap = deps_dir.join("snap");
        let deps_lease = deps_snapshot_with_progress(&base, &snap, &cache_source, on_progress);
        lsp_phase("open: dependency snapshot");
        let base_key = base.key();
        let partial_axioms = bincode::deserialize(
            &std::fs::read(snap.join(SET_PARTIAL_AXIOMS)).map_err(|e| (0, e.to_string()))?,
        )
        .map_err(|e| (0, e.to_string()))?;

        // Point `Artifacts::dir` at `set_dir/artifacts` so `checkpoint::restore_artifact` reads
        // root-package artifacts directly without copying them.
        let artifacts = Artifacts::new(
            config.set_dir.join("artifacts"),
            &base,
            &layout,
            partial_axioms,
        );
        let set_data: Vec<super::deps::SetModuleData> = crate::json::from_slice_deep(
            &std::fs::read(snap.join(SET_DATA)).map_err(|e| (0, e.to_string()))?,
        )
        .map_err(|e| (0, e.to_string()))?;

        let mut images: Vec<(String, lean_meta::DependencyImage)> = base
            .modules
            .iter()
            .zip(&set_data)
            .map(|(m, d)| {
                (
                    m.header.module.clone(),
                    lean_meta::DependencyImage {
                        path: m.path.clone(),
                        hash: m.hash,
                        header: m.header.clone(),
                        directory: m.directory.clone(),
                        is_module: d.is_module(),
                    },
                )
            })
            .collect();

        // Load `LeapServer` (cached 1-module adapter over the toolchain base) into `lean-rt`'s
        // function table so stock's hover/definition/goal/RPC handlers are initialized and callable
        // without altering the user file's Lean environment imports.
        let toolchain_base = std::env::var_os("LEAP_TOOLCHAIN")
            .map(PathBuf::from)
            .unwrap_or_else(crate::cli::toolchain_set);
        let server_set_dir = crate::cli::lsp_server_set_with_progress(&toolchain_base, on_progress);
        let server_set = DependencySet::load(&server_set_dir);
        lsp_phase("open: server program set");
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
                    is_module: srv_data.is_module(),
                },
            ));
        }

        // The server's own module initializes at startup with stock `lean`'s, outside the file's import closure.
        let startup = lean_meta::STOCK_STARTUP_ROOTS.iter().map(|r| r.to_string()).chain(["LeapServer".to_string()]).collect();
        lean_meta::set_build_imports(&roots, startup, &layout.names[layout.deps..], images, false);

        let mut m = crate::load_with_artifacts(snap.to_str().expect("UTF-8 snap path"), &base.dir.join("artifacts"));
        lsp_phase("open: load snapshot");
        let set_renames: FxHashMap<u32, Vec<(Name, Name)>> =
            super::deps::renames(&set_data, &mut m.st.names)
                .into_iter()
                .enumerate()
                .filter(|(_, pairs)| !pairs.is_empty())
                .map(|(k, pairs)| (k as u32, pairs))
                .collect();
        let set_renamed = visible_renames(&set_renames, |_| true);
        let set_renamed_stock = super::driver::renamed_stock(&set_renames);
        let modules = crate::modules::Modules::load_cached(&snap, &mut m.st.names, &m.env);
        m.modules = Some(modules);
        m.info.cache_views(&snap);

        // Key cached parser export and parser tables by `base_key` alone so every open file in the
        // workspace shares them without per-file cache proliferation.
        // INVARIANT: both caches serialize a `NameDelta` relative to `m.st.names.len()`, so NO
        // per-file names (`layout.names[layout.deps..]`) may be interned into `m.st.names` until
        // both `plan_cache` and `parser_cache` have finished loading/saving.
        let first_export_name = m.st.names.len();
        let parse_path = base.dir.join(super::deps::BUILTIN_PARSER);
        let export_plan = bincode::serialize(&("plan-v1", base_key)).expect("lsp parser plan");
        let export_key = super::cache::parser_plan(&parse_path, &export_plan);
        let plan_cache = snap.join(format!("parser-plan-{export_key}.bin"));
        let mut pexport =
            crate::parse::cache::load_export(&plan_cache, &mut m.st.names).unwrap_or_else(|| {
                let mut export = ParserExport::load(
                    parse_path.to_str().expect("builtin parser path"),
                    &mut m.st.names,
                );
                let pairs: Vec<_> = set_renamed.iter().map(|(&a, &b)| (a, b)).collect();
                export.builtin = super::equiv::RecordRenaming::new(&m.st.names, &pairs)
                    .apply(std::mem::take(&mut export.builtin));
                for (name, module) in base.parser_modules(&mut m.st.names) {
                    export.add(name, module);
                }
                crate::parse::cache::save_export(&plan_cache, &m.st.names, first_export_name, export)
            });
        pexport.omit_empty_dependencies(&layout.names[..layout.deps]);

        // Load/save the pure-Rust base dependency parsers BEFORE `Elab::new` and before interning
        // per-file module names, keyed identically to `driver.rs` (`plan-base-v1`) with no per-file
        // runtime fingerprint so `leap build` and every open file over `base_key` share it.
        let first_base_parser_name = m.st.names.len();
        let base_parser_key = super::cache::parsers(export_key.as_bytes(), b"plan-base-v1", &[]);
        let base_parser_cache = snap.join(format!("parsers-base-{base_parser_key}.bin"));
        let ps = crate::parse::cache::load(&base_parser_cache, &mut m.st).unwrap_or_else(|| {
            let mut tables = crate::parse::parsers::PlainStore {
                st: &mut m.st,
                env: &m.env,
                ns: &crate::parse::parsers::TopScope,
            };
            let mut src = Src::new(&mut tables, None);
            let mut ps = Parsers::new(&mut src, &pexport);
            ps.dependencies(&pexport);
            crate::parse::cache::save(&base_parser_cache, &m.st, first_base_parser_name, ps)
        });

        lsp_phase("open: parser caches");
        let mut e = crate::elab::Elab::new(m);
        for data in &set_data {
            e.restore_recursion(&data.recursion);
        }
        drop(set_data);

        let mut cx = Cx {
            e,
            ps,
            parser_boot: None,
            export: pexport,
            unloaded: None,
            reference: None,
            set_renamed,
            set_renamed_stock,
            renamed: FxHashMap::default(),
            stock_ir_heads: FxHashMap::default(),
            stock_oleans: FxHashMap::default(),
            stock_auxiliaries: FxHashMap::default(),
            out: work_dir.clone(),
            artifacts,
        };
        {
            let aliases = lean_meta::parser::registered_aliases(&mut cx.e)
                .map_err(|e| (0, format!("startup parser aliases: {e}")))?;
            cx.ps.import_aliases(aliases);
        }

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
        }
        cx.e.m.info.plan_views(
            cx.e.m.modules.as_ref().expect("session modules"),
            order.iter().map(|&k| k as u32),
        );
        lean_meta::plan_imports(&cx.e, order.iter().map(|&k| k as u32));

        lsp_phase("open: elab setup");
        let kernel_lease = kernel_worker
            .is_ok()
            .then(|| prepare_dependencies(&mut cx, &base, &cache_source));
        cx.unloaded = match kernel_worker {
            Ok(kernel) => {
                cx.e.m.kernel = Some(kernel);
                None
            }
            Err(reason) => Some(reason),
        };
        if cx.e.m.kernel.is_some() {
            install_dependencies(&mut cx, kernel_lease.as_ref().expect("kernel image"));
        }
        if let Some(kernel) = &mut cx.e.m.kernel {
            for k in layout.deps..layout.names.len() {
                kernel
                    .register_module(k as u32, &layout.names[k])
                    .map_err(|e| (0, format!("register module {}: {e}", layout.names[k])))?;
                cx.e.m.root_kernels.sources.registered.push((k as u32, layout.names[k].clone()));
            }
        }

        lsp_phase("open: kernel dependencies");
        // Restore strict transitive root-package imports (if any) from `set_dir/artifacts`.
        for (idx, dep_mod) in extra.iter().enumerate() {
            let k = layout.deps + idx;
            if checkpoint::restore_artifact(&mut cx, k, &dep_mod.header.module, &dep_mod.hash, false).is_none() {
                return Err((
                    0,
                    format!(
                        "stale or incompatible artifact for imported module {}",
                        dep_mod.header.module
                    ),
                ));
            }
            cx.e.reset();
        }

        lsp_phase("open: workspace imports");
        // Enter the target module `M`.
        let target_k = layout.names.len() - 1;
        let file_canon = config
            .file_path
            .canonicalize()
            .unwrap_or_else(|_| config.file_path.clone());
        let file_path_str = file_canon.to_string_lossy().into_owned();
        let mod_name = enter_module(&mut cx, &config.module_name);
        if let Some(reason) = cx.e.m.import_conflict() {
            return Err((0, reason));
        }

        let native_module = cx
            .artifacts
            .native(target_k, cx.e.m.modules.as_ref().expect("session modules"));
        if let Some(kernel) = &mut cx.e.m.kernel {
            kernel
                .begin_module(native_module.clone())
                .map_err(|e| (0, format!("kernel begin_module: {e}")))?;
        }

        let (mut fe, header) = {
            let mut src = Src::new(&mut cx.e, None);
            Frontend::new(&cx.ps, &mut src, text)
        };
        let header_end = fe.file.pos as usize;
        cx.e.new_file(mod_name, header.to_syntax().has_atom("module"));
        cx.e.file_text = fe.file.src.clone();
        cx.e.file_lines.clone_from(&fe.file.lines);
        let server_settings = with_in_server_setting(config.settings.as_deref());
        lean_meta::begin_module(&mut cx.e, &file_path_str, text, Some(&server_settings))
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
        cx.e.m.opts = cx.e.m.project_opts;

        let mut header_diags = Vec::new();
        for (pos, end, msg) in std::mem::take(&mut fe.file.errors) {
            let _ = cx.e.log_parse_error(pos, end, msg);
        }
        if let Err(x) = cx.e.lean_meta_header_checks(&header.to_syntax()) {
            let text_msg = message(&mut cx.e, x);
            header_diags.push(fatal_header_diagnostic(file_map, 0, text_msg));
        }
        let (hdr_msgs, _) = cx.e.take_command_messages();
        header_diags.extend(messages_to_diagnostics(
            &hdr_msgs,
            file_map,
            config.silent_diagnostic_support,
        ));

        lsp_phase("open: begin module and header");
        let init_params_obj = cx.e.lean_meta_lsp_parse_init_params(&config.init_params_json).ok();
        let lean_file_map = cx.e.lean_meta_lsp_mk_file_map(text).ok();
        let header_stx = header.to_syntax();
        let header_trees = build_header_info_trees(&mut cx.e, &header_stx);
        let header_snap_input = (|| {
            let stx_obj = cx.e.lean_meta_lsp_syntax_to_lean(&header_stx).ok()?;
            let env_obj = cx.e.lean_meta_lsp_env_snapshot().ok()?;
            cx.e.lean_meta_lsp_mk_snap_input(stx_obj.borrow(), header_end, env_obj.borrow(), &header_trees).ok()
        })();
        let header_interactive_diags = lean_file_map
            .as_ref()
            .map(|fm| {
                messages_to_interactive_diags(
                    &mut cx.e,
                    fm.borrow(),
                    &hdr_msgs,
                    file_map,
                    config.has_widgets,
                )
            })
            .unwrap_or_default();

        lsp_phase("open: header snapshot");
        let aliases = cx.ps.alias_info.clone();
        let snap0 = CommandSnapshot {
            raw_end: header_end,
            token_end: header_end,
            elab: cx.e.save_command_snapshot(),
            linters: lean_meta::save_frontend_linters(&mut cx.e),
            fe_saved: fe.save(),
            file_mark: fe.file.mark(),
            parser_entries_len: 0,
            registered_parser_decls_len: 0,
            consts_len: 0,
            diagnostics: header_diags,
            snap_input: header_snap_input,
            interactive_diags: header_interactive_diags,
        };

        Ok(LspSession {
            cx,
            fe,
            aliases,
            native_module,
            consts: Vec::new(),
            parser_entries: Vec::new(),
            registered_parser_decls: Vec::new(),
            snapshots: vec![snap0],
            header_key,
            header_end,
            last_text: text.to_owned(),
            uri: config.uri,
            module_name: config.module_name,
            doc_version: 0,
            file_path_str,
            silent_diagnostic_support: config.silent_diagnostic_support,
            has_widgets: config.has_widgets,
            init_params_obj,
            lean_file_map,
            sticky_messages: Vec::new(),
            cached_doc: None,
            work_dir,
            _deps_lease: deps_lease,
            _kernel_lease: kernel_lease,
        })
    }

    /// Roll back all elaborator, parser, linter, and kernel state to `snapshots[keep]`.
    /// When `rollback_kernel` is true (rolled back at least one command or aborted mid-command),
    /// uses Option A (`rollback_module` + `begin_module` + prefix re-submit).
    fn rollback_to(&mut self, keep: usize, new_text: &str, force_kernel_rollback: bool) -> Result<usize, String> {
        debug_assert!(keep < self.snapshots.len());
        let dropped_cmds = self.snapshots.len() - 1 > keep;
        self.snapshots.truncate(keep + 1);
        self.cached_doc = None;
        let snap = &self.snapshots[keep];

        self.cx.e.restore_command_snapshot(&snap.elab);
        self.cx.e.reset();
        lean_meta::restore_frontend_linters(&mut self.cx.e, &snap.linters);

        for decl in self.registered_parser_decls.drain(snap.registered_parser_decls_len..) {
            self.cx.ps.forget_decl(decl);
        }
        self.parser_entries.truncate(snap.parser_entries_len);
        self.fe.restore(&snap.fe_saved);
        self.fe.file.src = new_text.into();
        self.fe.file.lines = crate::parse::engine::line_starts(new_text);
        self.fe.file.rewind(snap.file_mark);
        self.fe.file.errors.clear();
        self.fe.file.unsupported.clear();

        self.cx.e.file_text = self.fe.file.src.clone();
        self.cx.e.file_lines.clone_from(&self.fe.file.lines);
        lean_meta::diagnostic_file(&mut self.cx.e, &self.file_path_str, new_text)?;

        let mut resubmitted = 0;
        let need_kernel = force_kernel_rollback || dropped_cmds || self.consts.len() > snap.consts_len;
        self.consts.truncate(snap.consts_len);
        if need_kernel && let Some(kernel) = &mut self.cx.e.m.kernel {
            kernel.rollback_module()?;
            kernel.begin_module(self.native_module.clone())?;
            if !self.consts.is_empty() {
                let refs: Vec<&crate::env::Const> = self.consts.iter().collect();
                kernel.submit(&self.cx.e.m.st, &self.cx.e.m.env, &refs)?;
                kernel.finish()?;
                let _ = kernel.take_refusals();
                resubmitted = refs.len();
            }
        }
        Ok(resubmitted)
    }

    /// Incrementally elaborate `file_map` from the first changed command onward, streaming
    /// progress and diagnostic events through `emit` and cooperatively servicing ready requests
    /// between commands via `poll_action` / `send_response`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn elaborate(
        &mut self,
        file_map: &FileMap,
        version: i64,
        is_initial: bool,
        is_cancelled: &dyn Fn() -> bool,
        mut emit: impl FnMut(ElaborateEvent),
        mut poll_action: impl FnMut(usize) -> Option<CooperativeAction>,
        mut send_response: impl FnMut(crate::lsp::jsonrpc::RequestId, Result<String, String>),
    ) -> ElaborateOutcome {
        let new_text = file_map.text();
        self.doc_version = version;
        if !is_initial || self.lean_file_map.is_none() {
            self.lean_file_map = self.cx.e.lean_meta_lsp_mk_file_map(new_text).ok();
        }
        self.cached_doc = None;

        // 1. Check header for changes or parse errors.
        match plan::parse_imports(new_text) {
            Err((pos, err_msg)) => {
                let diag = fatal_header_diagnostic(file_map, pos, err_msg);
                emit(ElaborateEvent::Fatal { diagnostics: vec![diag] });
                return ElaborateOutcome::FatalHeader;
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
        let keep = if is_initial {
            0
        } else {
            let diff_pos = first_diff_pos(&self.last_text, new_text).unwrap_or(new_text.len());
            if diff_pos <= self.header_end {
                // Whitespace/comment change inside header (same imports): re-parse header cleanly
                // to update `header_end` and roll back to post-header snapshot 0.
                match self.rollback_to(0, new_text, false) {
                    Ok(n) => kernel_resubmitted = n,
                    Err(reason) => {
                        emit(ElaborateEvent::Fatal {
                            diagnostics: vec![fatal_header_diagnostic(file_map, 0, reason)],
                        });
                        return ElaborateOutcome::FatalHeader;
                    }
                }
                let mut src = Src::new(&mut self.cx.e, None);
                let (mut new_fe, _) = Frontend::new(&self.cx.ps, &mut src, new_text);
                let new_header_end = new_fe.file.pos as usize;
                new_fe.scopes.clone_from(&self.fe.scopes);
                new_fe.delimits_local.clone_from(&self.fe.delimits_local);
                new_fe.imports.clone_from(&self.fe.imports);
                self.fe = new_fe;
                self.header_end = new_header_end;
                self.snapshots[0].raw_end = new_header_end;
                self.snapshots[0].token_end = new_header_end;
                self.snapshots[0].file_mark = self.fe.file.mark();
                0
            } else {
                // Keep all commands whose trailing whitespace ended strictly before `diff_pos`
                // (so appending comments/whitespace right at `raw_end` reparses that command's
                // trailing trivia cleanly instead of seeing raw comment text at `has_leading`).
                let mut keep = 0usize;
                for i in 1..self.snapshots.len() {
                    let s = &self.snapshots[i];
                    if s.raw_end < diff_pos && s.token_end < diff_pos {
                        keep = i;
                    } else {
                        break;
                    }
                }
                match self.rollback_to(keep, new_text, false) {
                    Ok(n) => kernel_resubmitted = n,
                    Err(reason) => {
                        emit(ElaborateEvent::Fatal {
                            diagnostics: vec![fatal_header_diagnostic(file_map, 0, reason)],
                        });
                        return ElaborateOutcome::FatalHeader;
                    }
                }
                keep
            }
        };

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

        // 4. Parse & elaborate commands from `keep` onward.
        loop {
            if is_cancelled() {
                let last_idx = self.snapshots.len() - 1;
                let valid_end = self.snapshots[last_idx].raw_end.min(new_text.len());
                let _ = self.rollback_to(last_idx, new_text, false);
                self.last_text = new_text[..valid_end].to_owned();
                return ElaborateOutcome::Cancelled;
            }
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
            let cmd_token_end = stx
                .tail_info()
                .and_then(crate::parse::stx::Info::end)
                .map_or(cmd_raw_end, |p| p as usize);

            let mut cmd_msgs: Vec<Rc<LogMessage>> = Vec::new();
            let mut extra_diags: Vec<LeanDiagnostic> = Vec::new();

            if let Some((d, _)) = self.fe.file.unsupported.iter().next() {
                let mut reason =
                    format!("parser {} is not supported", self.cx.e.m.st.names.display(*d));
                if let Some((_, cause)) = self.cx.ps.failures.iter().rev().find(|(decl, _)| decl == d) {
                    reason.push_str(&format!(": {cause}"));
                }
                extra_diags.push(fatal_header_diagnostic(file_map, cmd_start, reason));
            }
            for (pos, end, msg) in std::mem::take(&mut self.fe.file.errors) {
                let _ = self.cx.e.log_parse_error(pos, end, msg);
            }
            let (parse_msgs, _) = self.cx.e.take_command_messages();
            cmd_msgs.extend(parse_msgs);

            if Frontend::is_eoi(&self.cx.ps, &stx) {
                self.cx.e.enter_top_level_command(&stx, &self.fe.file.src);
                let eoi = stx.to_syntax();
                let _ = self
                    .cx
                    .e
                    .elab_eoi(&eoi)
                    .and_then(|()| self.cx.e.lean_meta_frontend_linters(&eoi));
                let (eoi_msgs, _) = self.cx.e.take_command_messages();
                cmd_msgs.extend(eoi_msgs);
                if is_cancelled() {
                    let last_idx = self.snapshots.len() - 1;
                    let valid_end = self.snapshots[last_idx].raw_end.min(new_text.len());
                    let _ = self.rollback_to(last_idx, new_text, true);
                    self.last_text = new_text[..valid_end].to_owned();
                    return ElaborateOutcome::Cancelled;
                }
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

            let terminal = Frontend::is_terminal(&self.cx.ps, &stx);
            let top_ref = stx.to_syntax();
            self.cx.e.enter_top_level_command(&stx, &self.fe.file.src);
            self.cx.e.suppress_elab_errors = stx.has_missing()
                && self.cx.e.scope_option("showPartialSyntaxErrors").as_deref() != Some("true");

            let mut cmd_info_trees: Vec<crate::elab::info_tree::LeanTree> = Vec::new();
            let cmd = crate::elab::command::HandlerCommand::Elaborate(stx.clone());
            let mut todo = std::collections::VecDeque::from([(
                cmd,
                self.fe.file.src.clone(),
                None::<crate::elab::command::HandlerScope>,
            )]);
            while let Some((cmd, text_rc, hscope)) = todo.pop_front() {
                self.cx.e.set_parser_view(crate::elab::syntax_cmds::elab_host::ParserView {
                    scope: self.fe.scope().clone(),
                    aliases: self.aliases.clone(),
                    src: text_rc.clone(),
                });
                self.cx.e.parser_frontend = Some(Box::new(CommandParser::new(
                    &mut self.fe,
                    &mut self.cx.ps,
                    &mut self.parser_entries,
                    None,
                    self.aliases.clone(),
                    text_rc.clone(),
                )));
                self.cx.e.info_readers += 1;
                let r = self.cx.e.run_handler_command(cmd, hscope);
                self.cx.e.info_readers -= 1;
                self.cx.e.parser_frontend = None;
                if is_cancelled() {
                    break;
                }
                let r = if todo.is_empty() && self.cx.e.effects.commands.is_empty() {
                    let uses = self.cx.e.record_used_syntax_kinds(&stx, &self.cx.ps.builtin.kinds);
                    r.and(uses)
                } else {
                    r
                };
                if let Err(x) = r.or_else(|x| match x.into_caught() {
                    Err(interrupt) if interrupt.kind() == crate::meta::RuntimeLimit::Interrupt => {
                        interrupt.report();
                        Ok(())
                    }
                    x => Err(x.map_or_else(crate::meta::Runtime::raise, crate::meta::Caught::raise)),
                }) {
                    if crate::stack::take_exceeded() {
                        extra_diags.push(fatal_header_diagnostic(
                            file_map,
                            cmd_start,
                            "maximum recursion depth has been reached".into(),
                        ));
                    } else {
                        let x = lean_exception(&mut self.cx.e, x);
                        let _ = self.cx.e.with_ref(&top_ref, |e| e.log_command_exception(x));
                    }
                }
                let last_handler = todo.is_empty() && self.cx.e.effects.commands.is_empty();
                if last_handler {
                    self.cx.e.complete_command_info(0, &top_ref);
                    match self.cx.e.lean_meta_frontend_linters_with_trees(&top_ref) {
                        Ok(trees) => cmd_info_trees = trees,
                        Err(x) => {
                            let _ = self.cx.e.with_ref(&top_ref, |e| e.log_command_exception(x));
                        }
                    }
                    let (elab_msgs, _) = self.cx.e.take_command_messages();
                    cmd_msgs.extend(elab_msgs);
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
                self.consts.extend(effects.consts);
                self.cx.e.module_records.extend(effects.entries.into_records());
                let handler: Rc<str> = "".into();
                for (at, (c, scope)) in effects.commands.into_iter().enumerate() {
                    todo.insert(at, (c, handler.clone(), Some(scope)));
                }
            }

            if is_cancelled() {
                let _ = self.cx.e.take_command_messages();
                let last_idx = self.snapshots.len() - 1;
                let valid_end = self.snapshots[last_idx].raw_end.min(new_text.len());
                let _ = self.rollback_to(last_idx, new_text, true);
                self.last_text = new_text[..valid_end].to_owned();
                return ElaborateOutcome::Cancelled;
            }

            self.cx.e.suppress_elab_errors = false;
            self.cx.e.leave_top_level_command(self.cx.e.m.project_opts);

            // Submit all declarations of this command to the kernel and collect refusals immediately
            // so each command's snapshot owns its full diagnostic set (parse + elab + lint + kernel).
            if let Err(reason) = submit_declarations(&mut self.cx.e.m, &self.cx.unloaded, &mut stages) {
                extra_diags.push(fatal_header_diagnostic(file_map, cmd_start, reason));
            } else if let Some(kernel) = &mut self.cx.e.m.kernel {
                if let Err(reason) = kernel.finish() {
                    extra_diags.push(fatal_header_diagnostic(file_map, cmd_start, reason));
                } else {
                    let refusals = kernel.take_refusals();
                    if let Ok(refusal_msgs) = self
                        .cx
                        .e
                        .report_kernel_refusals_messages(refusals, &mut self.consts)
                    {
                        cmd_msgs.extend(refusal_msgs);
                    }
                }
            }

            let mut cmd_diags =
                messages_to_diagnostics(&cmd_msgs, file_map, self.silent_diagnostic_support);
            cmd_diags.extend(extra_diags);
            if !cmd_diags.is_empty() {
                emit(ElaborateEvent::Diagnostics {
                    diagnostics: cmd_diags.clone(),
                    is_incremental: true,
                });
            }

            let snap_input = (|| {
                let stx_obj = self.cx.e.lean_meta_lsp_syntax_to_lean(&top_ref).ok()?;
                let env_obj = self.cx.e.lean_meta_lsp_env_snapshot().ok()?;
                self.cx
                    .e
                    .lean_meta_lsp_mk_snap_input(
                        stx_obj.borrow(),
                        cmd_raw_end,
                        env_obj.borrow(),
                        &cmd_info_trees,
                    )
                    .ok()
            })();
            let interactive_diags = self
                .lean_file_map
                .as_ref()
                .map(|fm| {
                    messages_to_interactive_diags(
                        &mut self.cx.e,
                        fm.borrow(),
                        &cmd_msgs,
                        file_map,
                        self.has_widgets,
                    )
                })
                .unwrap_or_default();

            self.cx.e.reset();
            let snap = CommandSnapshot {
                raw_end: cmd_raw_end,
                token_end: cmd_token_end,
                elab: self.cx.e.save_command_snapshot(),
                linters: lean_meta::save_frontend_linters(&mut self.cx.e),
                fe_saved: self.fe.save(),
                file_mark: self.fe.file.mark(),
                parser_entries_len: self.parser_entries.len(),
                registered_parser_decls_len: self.registered_parser_decls.len(),
                consts_len: self.consts.len(),
                diagnostics: cmd_diags,
                snap_input,
                interactive_diags,
            };
            self.snapshots.push(snap);
            self.cached_doc = None;
            elaborated_commands += 1;

            if !is_cancelled() {
                while let Some(action) = poll_action(cmd_raw_end) {
                    match action {
                        CooperativeAction::RpcKeepAlive(p) => {
                            let _ = self.rpc_keep_alive(&p);
                        }
                        CooperativeAction::RpcRelease(p) => {
                            let _ = self.rpc_release(&p);
                        }
                        CooperativeAction::Request { id, method, params_json } => {
                            let res = self.dispatch_request(&method, &params_json);
                            send_response(id, res);
                        }
                    }
                    if is_cancelled() {
                        break;
                    }
                }
            }

            if terminal {
                break;
            }
        }

        self.last_text = new_text.to_owned();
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
        let header = self
            .snapshots
            .first()
            .and_then(|s| s.snap_input.clone())
            .ok_or_else(|| "header snapshot unavailable".to_owned())?;
        let snaps: Vec<lean_rt::obj::Obj> = self.snapshots.iter().skip(1).filter_map(|s| s.snap_input.clone()).collect();
        let diags: Vec<lean_rt::obj::Obj> = self.snapshots.iter().flat_map(|s| s.interactive_diags.iter().cloned()).collect();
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
            &refs(&snaps),
            &refs(&diags),
            &refs(&sticky),
        )?;
        self.cached_doc = Some(doc.clone());
        Ok((doc, init))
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

    pub(crate) fn collect_module_refs(&mut self) -> Result<String, String> {
        let (doc, _) = self.ensure_document()?;
        self.cx.e.lean_meta_lsp_collect_module_refs(doc.borrow())
    }

    pub(crate) fn dispatch_request(&mut self, method: &str, params_json: &str) -> Result<String, String> {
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
            "textDocument/semanticTokens/full" => self.handle_lean_request("LeapServer.handleSemanticTokensFull", params_json),
            "textDocument/semanticTokens/range" => self.handle_lean_request("LeapServer.handleSemanticTokensRange", params_json),
            "textDocument/inlayHint" => self.handle_lean_request("LeapServer.handleInlayHints", params_json),
            "textDocument/codeAction" => self.handle_lean_request("LeapServer.handleCodeAction", params_json),
            "codeAction/resolve" => self.handle_lean_request("LeapServer.handleCodeActionResolve", params_json),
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

/// Build `InfoTree` nodes for header `import` commands so `GoTo.locationLinksFromImport` resolves
/// go-to-definition on imported module names.
fn build_header_info_trees(
    e: &mut crate::elab::Elab<crate::meta::Meta>,
    header_stx: &crate::syntax::Syntax,
) -> Vec<crate::elab::info_tree::LeanTree> {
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
    let empty_holes = crate::elab::info_tree::InfoAssignment::default();
    match e.lean_meta_info_trees(&[root], &empty_holes) {
        Some(Ok(trees)) => trees,
        _ => Vec::new(),
    }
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
                if std::env::var_os("LEAP_VERBOSE").is_some()
                    || std::env::var_os("LEAP_LSP_STATS").is_some()
                {
                    eprintln!("leap-lsp: msg_to_interactive_diag failed: {err}");
                }
            }
        }
    }
    out
}

/// Generate a non-zero, non-repeating 64-bit RPC session ID using OS entropy so session IDs
/// never collide across open files, Restart File, or Server Restart (matching stock
/// `RpcSession.new`, without altering `IO.getRandomBytes`'s determinism for file builds).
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
}
