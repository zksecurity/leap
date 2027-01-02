//! Per-file LSP worker (`leap-elab lsp-worker`, and the worker a template forks for the file).
//!
//! Runs a dedicated reader thread that tracks the newest document version and answers
//! lightweight requests (`textDocument/documentColor`) immediately, while the main thread
//! owns the `LspSession` (incremental elaborator + command snapshots + kernel worker) and
//! cooperatively cancels stale elaborations whenever a newer `didChange` arrives.
#![forbid(unsafe_code)]
use crate::build::lsp_env::{
    CooperativeAction, ElaborateEvent, ElaborateOutcome, LspSession, ModuleRefsStep, Opening, SessionConfig,
    fatal_header_diagnostic, setup_header_diagnostic,
};
use crate::lsp::file_map::FileMap;
use crate::lsp::import_completion::ImportCompleter;
use crate::lsp::jsonrpc::{self, ErrorCode, Message, RequestId};
use crate::lsp::protocol::*;
use serde_json::{Value, json};
use std::cell::RefCell;
use std::io::{self, BufReader, BufWriter};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicI64, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::thread;
use std::time::{Duration, Instant};

/// Timeout before `textDocument/semanticTokens/full` returns the finished prefix mid-elaboration
/// (`Lean/Server/FileWorker/SemanticHighlighting.lean:937`).
const SEMANTIC_TOKENS_FULL_TIMEOUT: Duration = Duration::from_millis(3000);
/// Interval between `workspace/semanticTokens/refresh` requests after a partial response
/// (`Lean/Server/FileWorker/SemanticHighlighting.lean:965`).
const SEMANTIC_TOKENS_REFRESH_INTERVAL: Duration = Duration::from_millis(2000);
/// Delay after a non-insertion edit before serving fresh inlay hints
/// (`Lean/Server/FileWorker/InlayHints.lean:144`).
const INLAY_HINT_EDIT_DELAY: Duration = Duration::from_millis(3000);
/// Interval between `workspace/inlayHint/refresh` requests after a partial response
/// (`Lean/Server/FileWorker/InlayHints.lean:248`).
const INLAY_HINT_REFRESH_INTERVAL: Duration = Duration::from_millis(500);
/// Cap on successive refresh requests when the client stops responding (e.g. switched tabs;
/// `Lean/Server/FileWorker.lean:974`).
const MAX_REFRESH_ATTEMPTS: u32 = 10;

#[derive(serde::Serialize, serde::Deserialize)]
pub(super) enum WorkerEvent {
    DidChange(DidChangeTextDocumentParams),
    WaitForDiagnostics { id: RequestId, version: i64 },
    StaleDependency,
    RpcKeepAlive(String),
    RpcRelease(String),
    Request { id: RequestId, method: String, params_json: String },
    Cancel(RequestId),
    Exit,
}

/// Write a `LeapServer` JSON envelope (`{"ok": ..., "isComplete"?: bool}` or `{"error": ...}`)
/// to the client and return whether the response was complete (`false` for partial or error
/// responses, matching `Lean/Server/FileWorker.lean:847-861`).
fn send_server_envelope(io_out: &WorkerIo, id: RequestId, raw: Result<String, String>) -> io::Result<bool> {
    match raw {
        Ok(json_str) => match serde_json::from_str::<Value>(&json_str) {
            Ok(Value::Object(mut map)) => {
                if let Some(ok_val) = map.remove("ok") {
                    let is_complete = map.remove("isComplete").and_then(|v| v.as_bool()).unwrap_or(true);
                    io_out.write_msg(&Message::response(id, ok_val))?;
                    Ok(is_complete)
                } else if let Some(Value::Object(err)) = map.remove("error") {
                    let code = err
                        .get("code")
                        .and_then(Value::as_i64)
                        .unwrap_or(ErrorCode::InternalError as i64) as i32;
                    let msg = err
                        .get("message")
                        .and_then(Value::as_str)
                        .unwrap_or("request error")
                        .to_owned();
                    io_out.write_msg(&Message::ResponseError { id, code, message: msg, data: None })?;
                    Ok(false)
                } else {
                    io_out.write_msg(&Message::error(
                        id,
                        ErrorCode::InternalError,
                        format!("malformed server response: {json_str}"),
                    ))?;
                    Ok(false)
                }
            }
            Ok(_) | Err(_) => {
                io_out.write_msg(&Message::error(
                    id,
                    ErrorCode::InternalError,
                    format!("invalid server response JSON: {json_str}"),
                ))?;
                Ok(false)
            }
        },
        Err(e) => {
            io_out.write_msg(&Message::error(id, ErrorCode::InternalError, e))?;
            Ok(false)
        }
    }
}

#[derive(Clone, Copy, Debug, Default)]
struct InlayHintSchedule {
    /// True after a `didChange` until the first `textDocument/inlayHint` immediately returns
    /// shifted `oldInlayHints` (`Lean/Server/FileWorker/InlayHints.lean:128-141`).
    first_after_edit: bool,
    /// Deadline of the 3000ms post-edit delay (`None` on initial open or after an inlay-hint
    /// insertion edit).
    delay_until: Option<Instant>,
}

impl InlayHintSchedule {
    fn ready_at(&self, now: Instant) -> bool {
        self.first_after_edit || self.delay_until.is_none_or(|t| now >= t)
    }

    fn next_deadline(&self) -> Option<Instant> {
        if self.first_after_edit {
            None
        } else {
            self.delay_until
        }
    }

    fn on_dispatched(&mut self) {
        if self.first_after_edit {
            self.first_after_edit = false;
        } else {
            self.delay_until = None;
        }
    }
}

struct PartialRefreshSlot {
    method: &'static str,
    refresh_method: &'static str,
    interval: Duration,
    in_flight: usize,
    pending: Option<(Instant, u32)>,
}

/// Tracks stock Lean's `partialHandlersRef` / `runRefreshTasks` state
/// (`Lean/Server/FileWorker.lean:458-464,863-883,966-1025`) for `semanticTokens/full` and
/// `inlayHint`: suppresses refreshes while a request of that method is in flight, arms a timer
/// whenever a response is incomplete, and caps successive refreshes at `MAX_REFRESH_ATTEMPTS`.
struct PartialRefreshTracker {
    slots: [PartialRefreshSlot; 2],
    next_id: u64,
}

impl PartialRefreshTracker {
    fn new(now: Instant) -> Self {
        Self {
            slots: [
                PartialRefreshSlot {
                    method: "textDocument/semanticTokens/full",
                    refresh_method: "workspace/semanticTokens/refresh",
                    interval: SEMANTIC_TOKENS_REFRESH_INTERVAL,
                    in_flight: 0,
                    pending: Some((now, 0)),
                },
                PartialRefreshSlot {
                    method: "textDocument/inlayHint",
                    refresh_method: "workspace/inlayHint/refresh",
                    interval: INLAY_HINT_REFRESH_INTERVAL,
                    in_flight: 0,
                    pending: Some((now, 0)),
                },
            ],
            next_id: 1,
        }
    }

    fn slot_mut(&mut self, method: &str) -> Option<&mut PartialRefreshSlot> {
        self.slots.iter_mut().find(|s| s.method == method)
    }

    fn on_request_queued(&mut self, method: &str) {
        if let Some(s) = self.slot_mut(method) {
            s.pending = None;
            s.in_flight += 1;
        }
    }

    fn on_response_sent(&mut self, method: &str, is_complete: bool, now: Instant) {
        if let Some(s) = self.slot_mut(method) {
            s.in_flight = s.in_flight.saturating_sub(1);
            s.pending = if is_complete { None } else { Some((now, 0)) };
        }
    }

    fn on_request_cancelled(&mut self, method: &str, now: Instant) {
        self.on_response_sent(method, false, now);
    }

    fn take_due_refreshes(&mut self, now: Instant) -> Vec<(RequestId, &'static str)> {
        let mut out = Vec::new();
        for s in &mut self.slots {
            let Some((last, attempts)) = s.pending else {
                continue;
            };
            if attempts >= MAX_REFRESH_ATTEMPTS {
                s.pending = None;
                continue;
            }
            if s.in_flight > 0 {
                continue;
            }
            if now >= last + s.interval {
                s.pending = Some((now, attempts + 1));
                let id = RequestId::Str(format!("refresh_{}", self.next_id));
                self.next_id += 1;
                out.push((id, s.refresh_method));
            }
        }
        out
    }

    fn next_deadline(&self) -> Option<Instant> {
        self.slots
            .iter()
            .filter(|s| s.in_flight == 0)
            .filter_map(|s| {
                let (last, attempts) = s.pending?;
                (attempts < MAX_REFRESH_ATTEMPTS).then_some(last + s.interval)
            })
            .min()
    }
}

fn emit_due_refreshes(io_out: &WorkerIo, tracker: &mut PartialRefreshTracker, now: Instant) -> io::Result<()> {
    for (id, refresh_method) in tracker.take_due_refreshes(now) {
        io_out.write_msg(&Message::request(id, refresh_method, Value::Null))?;
    }
    Ok(())
}

fn parse_pos_value(v: &Value) -> Option<Position> {
    Some(Position {
        line: v.get("line")?.as_u64()? as u32,
        character: v.get("character")?.as_u64()? as u32,
    })
}

/// Check whether a queued request can be answered cooperatively using snapshots elaborated up to
/// `elaborated_end` bytes (so viewport and cursor queries above slow trailing proofs do not starve).
fn request_ready_at(
    method: &str,
    params_json: &str,
    file_map: &FileMap,
    elaborated_end: usize,
    arrived_at: Instant,
    now: Instant,
    inlay_schedule: InlayHintSchedule,
) -> bool {
    if matches!(
        method,
        "$/lean/rpc/connect" | "$/leap/finishCodeAction" | "$/leap/finishCodeActionResolve"
    ) {
        return true;
    }
    if matches!(method, "textDocument/documentSymbol" | "textDocument/foldingRange") {
        return false;
    }
    if matches!(method, "textDocument/codeAction" | "codeAction/resolve") {
        return code_action_ready_at(method, params_json, file_map, elaborated_end);
    }
    if method == "textDocument/semanticTokens/full" {
        return now.saturating_duration_since(arrived_at) >= SEMANTIC_TOKENS_FULL_TIMEOUT;
    }
    if method == "textDocument/inlayHint" {
        return inlay_schedule.ready_at(now);
    }
    let Ok(val) = serde_json::from_str::<Value>(params_json) else {
        return true;
    };
    if method == "textDocument/semanticTokens/range" {
        let Some(end_pos) = val.pointer("/range/end").and_then(parse_pos_value) else {
            return true;
        };
        let end_byte = file_map.lsp_to_utf8(end_pos);
        return end_byte <= elaborated_end || elaborated_end >= file_map.text().len();
    }
    if method == "completionItem/resolve" {
        let Some(data) = val.get("data") else {
            return true;
        };
        if data.get("id").is_none() || data.get("cPos").is_none() {
            return true;
        }
        let Some(pos) = data.get("pos").and_then(parse_pos_value) else {
            return true;
        };
        let pos_byte = file_map.lsp_to_utf8(pos);
        return pos_byte < elaborated_end || (elaborated_end == file_map.text().len() && pos_byte <= elaborated_end);
    }
    let Some(pos_val) = val.get("position") else {
        return false;
    };
    let Ok(pos) = serde_json::from_value::<Position>(pos_val.clone()) else {
        return false;
    };
    let pos_byte = file_map.lsp_to_utf8(pos);
    pos_byte < elaborated_end || (elaborated_end == file_map.text().len() && pos_byte <= elaborated_end)
}

/// Interactive cursor/RPC queries that should answer ahead of whole-file background queries
/// (`documentSymbol`, `semanticTokens`, `foldingRange`, `inlayHint`, `codeAction`) and post-edit
/// housekeeping (`$/leap/moduleRefs`, memory release).
fn is_interactive_request(method: &str) -> bool {
    matches!(
        method,
        "$/lean/rpc/connect"
            | "$/lean/rpc/call"
            | "$/lean/plainGoal"
            | "$/lean/plainTermGoal"
            | "textDocument/hover"
            | "textDocument/completion"
            | "completionItem/resolve"
            | "textDocument/definition"
            | "textDocument/declaration"
            | "textDocument/typeDefinition"
            | "textDocument/signatureHelp"
    )
}

/// Neutral LSP response when the file header failed to import/parse, so VS Code does not spam
/// `-32603 InternalError` popups on background editor queries while the user fixes imports.
fn empty_response_for_header_error(method: &str) -> Option<Value> {
    match method {
        "textDocument/documentSymbol"
        | "textDocument/foldingRange"
        | "textDocument/inlayHint"
        | "textDocument/codeAction"
        | "$/leap/finishCodeAction"
        | "textDocument/documentHighlight"
        | "textDocument/references"
        | "textDocument/definition"
        | "textDocument/typeDefinition"
        | "textDocument/declaration"
        | "textDocument/completion" => Some(json!([])),
        "textDocument/semanticTokens/full" | "textDocument/semanticTokens/range" => {
            Some(json!({ "data": [] }))
        }
        "textDocument/hover"
        | "textDocument/signatureHelp"
        | "textDocument/prepareRename"
        | "textDocument/prepareCallHierarchy"
        | "$/lean/prepareModuleHierarchy"
        | "$/lean/plainGoal"
        | "$/lean/plainTermGoal" => Some(Value::Null),
        _ => None,
    }
}

fn dispatch_worker_request<S: SessionBackend>(
    session: Option<&mut S>,
    file_map: &FileMap,
    imports: &mut ImportCompleter,
    io_out: &WorkerIo,
    id: RequestId,
    method: &str,
    params_json: &str,
) -> io::Result<bool> {
    if method == "textDocument/completion"
        && let Some(list) = imports.try_complete(&io_out.uri, file_map, params_json)
    {
        io_out.write_msg(&Message::response(id, list))?;
        return Ok(true);
    }
    let Some(sess) = session else {
        if method == "completionItem/resolve"
            && let Ok(item) = serde_json::from_str::<Value>(params_json)
        {
            io_out.write_msg(&Message::response(id, item))?;
            return Ok(true);
        }
        if let Some(empty) = empty_response_for_header_error(method) {
            io_out.write_msg(&Message::response(id, empty))?;
            return Ok(true);
        }
        io_out.write_msg(&Message::error(
            id,
            ErrorCode::InternalError,
            "File session unavailable.",
        ))?;
        return Ok(false);
    };
    let raw = sess.dispatch_request(&id, method, params_json);
    send_server_envelope(io_out, id, raw)
}

#[derive(Clone)]
struct WorkerIo {
    out: Out,
    uri: String,
    incremental_diagnostic_support: bool,
    shown: Arc<Mutex<ShownDiagnostics>>,
}

/// The diagnostics the client has.
#[derive(Default)]
struct ShownDiagnostics {
    /// Sticky diagnostics (e.g. `$/lean/staleDependency`), preserved across edits until worker restart.
    sticky: Vec<LeanDiagnostic>,
    /// Accumulated non-sticky diagnostics for the current version.
    accumulated: Vec<LeanDiagnostic>,
    /// The errors of a command that isn't finished. What is sent next takes their place: the command has them among its own.
    running: Vec<LeanDiagnostic>,
}

impl ShownDiagnostics {
    fn all(&self) -> Vec<LeanDiagnostic> { [&self.sticky, &self.accumulated, &self.running].into_iter().flatten().cloned().collect() }
}

impl WorkerIo {
    fn write_msg(&self, msg: &Message) -> io::Result<()> {
        let mut guard = self.out.lock().expect("stdout lock");
        jsonrpc::write_message(&mut *guard, msg)
    }

    fn emit_progress(&self, version: i64, processing: Vec<LeanFileProgressProcessingInfo>) -> io::Result<()> {
        let params = LeanFileProgressParams {
            text_document: VersionedTextDocumentIdentifier {
                uri: self.uri.clone(),
                version: Some(version),
            },
            processing,
        };
        self.write_msg(&Message::notification(
            "$/lean/fileProgress",
            serde_json::to_value(params).expect("serialize LeanFileProgressParams"),
        ))
    }

    fn emit_diagnostics(&self, version: i64, diagnostics: Vec<LeanDiagnostic>, incremental: bool) -> io::Result<()> {
        let mut shown = self.shown.lock().expect("shown diagnostics");
        let replaces = !std::mem::take(&mut shown.running).is_empty();
        if !incremental { shown.accumulated.clear(); }
        shown.accumulated.extend(diagnostics.iter().cloned());
        let adds = self.incremental_diagnostic_support && incremental && !replaces;
        self.publish_diagnostics(version, if adds { diagnostics } else { shown.all() }, adds)
    }

    /// New errors of the running command.
    fn emit_running_errors(&self, version: i64, new: Vec<LeanDiagnostic>) -> io::Result<()> {
        let mut shown = self.shown.lock().expect("shown diagnostics");
        shown.running.extend(new.iter().cloned());
        let adds = self.incremental_diagnostic_support;
        self.publish_diagnostics(version, if adds { new } else { shown.all() }, adds)
    }

    /// The running command has ended. If it sent nothing of its own, its errors so far go.
    fn end_running_errors(&self, version: i64) -> io::Result<()> {
        if self.shown.lock().expect("shown diagnostics").running.is_empty() { return Ok(()); }
        self.emit_diagnostics(version, Vec::new(), true)
    }

    /// The text is another one now: what was shown of the one before isn't sent again.
    fn forget_diagnostics_of_text(&self) {
        let mut shown = self.shown.lock().expect("shown diagnostics");
        (shown.accumulated, shown.running) = Default::default();
    }

    fn publish_diagnostics(&self, version: i64, diagnostics: Vec<LeanDiagnostic>, adds: bool) -> io::Result<()> {
        let params = PublishDiagnosticsParams {
            uri: self.uri.clone(),
            version: Some(version),
            is_incremental: self.incremental_diagnostic_support.then_some(adds),
            diagnostics,
        };
        self.write_msg(&Message::notification(
            "textDocument/publishDiagnostics",
            serde_json::to_value(params).expect("serialize PublishDiagnosticsParams"),
        ))
    }

    fn emit_setup_progress(&self, version: i64, file_map: &FileMap, message: &str) -> io::Result<()> {
        let diag = LeanDiagnostic {
            range: Range {
                start: Position { line: 0, character: 0 },
                end: Position { line: 1, character: 0 },
            },
            full_range: Some(Range {
                start: Position { line: 0, character: 0 },
                end: file_map.end_position(),
            }),
            severity: Some(DiagnosticSeverity::Information as u8),
            is_silent: None,
            code: None,
            source: Some("Lean 4".into()),
            message: message.to_owned(),
            tags: None,
            lean_tags: None,
        };
        let params = PublishDiagnosticsParams {
            uri: self.uri.clone(),
            version: Some(version),
            is_incremental: self.incremental_diagnostic_support.then_some(false),
            diagnostics: vec![diag],
        };
        self.write_msg(&Message::notification(
            "textDocument/publishDiagnostics",
            serde_json::to_value(params).expect("serialize setup progress diagnostic"),
        ))
    }

    fn emit_module_refs_json(&self, json_str: &str) -> io::Result<()> {
        let mut guard = self.out.lock().expect("stdout lock");
        jsonrpc::write_raw_notification(&mut *guard, "$/leap/moduleRefs", json_str)
    }

    fn emit_module_refs_failure(&self, version: i64, module: &str) -> io::Result<()> {
        self.write_msg(&Message::notification(
            "$/leap/moduleRefs",
            json!({
                "version": version,
                "module": module,
                "isSetupFailure": true,
                "directImports": [],
                "parts": []
            }),
        ))
    }

    fn append_sticky_diagnostic(&self, version: i64, diagnostic: LeanDiagnostic) -> io::Result<()> {
        let mut shown = self.shown.lock().expect("shown diagnostics");
        shown.sticky.retain(|d| d.message != diagnostic.message);
        shown.sticky.push(diagnostic);
        self.publish_diagnostics(version, shown.all(), false)
    }
}

/// The worker's protocol output.
type Out = Arc<Mutex<BufWriter<Box<dyn io::Write + Send>>>>;

/// Target end position required before answering a `textDocument/codeAction` or
/// `codeAction/resolve` request (`None` when the whole document is required, as in
/// `source` / `source.organizeImports` / `allUnknownIdentifiers`).
fn code_action_end_pos(method: &str, params: &Value) -> Option<Position> {
    let parse_pos = |v: &Value| -> Option<Position> {
        Some(Position {
            line: v.get("line")?.as_u64()? as u32,
            character: v.get("character")?.as_u64()? as u32,
        })
    };
    match method {
        "textDocument/codeAction" => {
            if params
                .pointer("/context/only")
                .and_then(Value::as_array)
                .is_some_and(|only| {
                    only.iter()
                        .filter_map(Value::as_str)
                        .any(|k| k == "source" || k == "source.organizeImports")
                })
            {
                return None;
            }
            Some(
                params
                    .pointer("/range/end")
                    .and_then(parse_pos)
                    .unwrap_or_default(),
            )
        }
        "codeAction/resolve" => {
            if params
                .pointer("/data/providerName")
                .and_then(Value::as_str)
                == Some("allUnknownIdentifiers")
            {
                return None;
            }
            Some(
                params
                    .pointer("/data/params/range/end")
                    .and_then(parse_pos)
                    .unwrap_or_default(),
            )
        }
        _ => Some(Position::default()),
    }
}

/// Target end byte offset required before answering a `textDocument/codeAction` or
/// `codeAction/resolve` request (`None` when the whole document is required).
fn code_action_end_byte(method: &str, params: &Value, file_map: &FileMap) -> Option<usize> {
    code_action_end_pos(method, params).map(|pos| file_map.lsp_to_utf8(pos))
}

/// Whether a queued `textDocument/codeAction` or `codeAction/resolve` request can be answered
/// from the snapshots elaborated up to `elaborated_end` bytes.
fn code_action_ready_at(method: &str, params_json: &str, file_map: &FileMap, elaborated_end: usize) -> bool {
    let Ok(val) = serde_json::from_str::<Value>(params_json) else {
        return true;
    };
    if method == "codeAction/resolve"
        && val.pointer("/data/providerName").and_then(Value::as_str) == Some("unknownIdentifiers")
    {
        return true;
    }
    match code_action_end_byte(method, &val, file_map) {
        None => elaborated_end >= file_map.text().len(),
        Some(end_byte) => end_byte <= elaborated_end,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PendingEdit {
    /// Earliest byte offset in the pre-edit document modified by a subsequent `didChange`.
    min_byte: usize,
    /// Whether the post-edit text at `min_byte` starts with whitespace or a Lean comment
    /// (`--` / `/-`), which can extend a preceding command's trailing trivia.
    starts_trivia: bool,
}

fn starts_with_lean_trivia(text: &str, byte: usize) -> bool {
    let Some(tail) = text.get(byte..) else {
        return false;
    };
    tail.starts_with(char::is_whitespace) || tail.starts_with("--") || tail.starts_with("/-")
}

/// Whether a command whose last token ends at `token_end` and whose trailing trivia ends at
/// `raw_end` is changed by an edit starting at `edit` in the same document version.
/// An edit at `raw_end` leaves the command unchanged when it already has trailing whitespace
/// (`token_end < raw_end`) and the edit does not introduce new trailing trivia, except when
/// the edit inserts a continuation token (e.g. `+ 2`, `where`, `|`, `termination_by`, `deriving`)
/// that would extend this command on reparse (bounded to one command; tracked in #893).
fn command_changed_by_edit(token_end: usize, raw_end: usize, edit: PendingEdit) -> bool {
    edit.min_byte < raw_end
        || (edit.min_byte == raw_end && (token_end == raw_end || edit.starts_trivia))
}

/// Apply `changes` to `file_map` and return the earliest byte offset modified across them
/// (`None` if `changes` is empty or leaves the text byte-for-byte identical).
fn apply_changes_earliest_edit(
    file_map: &mut FileMap,
    changes: &[TextDocumentContentChangeEvent],
) -> Option<PendingEdit> {
    let mut min_byte: Option<usize> = None;
    for change in changes {
        let byte = if let Some(range) = change.range {
            Some(file_map.lsp_to_utf8(range.start))
        } else {
            let old = file_map.text();
            let new = change.text.as_str();
            let ob = old.as_bytes();
            let nb = new.as_bytes();
            let first_diff = ob
                .iter()
                .zip(nb.iter())
                .position(|(a, b)| a != b)
                .or_else(|| (ob.len() != nb.len()).then_some(ob.len().min(nb.len())));
            first_diff.map(|mut i| {
                while i > 0 && !old.is_char_boundary(i) {
                    i -= 1;
                }
                i
            })
        };
        if let Some(b) = byte {
            min_byte = Some(min_byte.map_or(b, |prev| prev.min(b)));
        }
        file_map.apply_changes(std::slice::from_ref(change));
    }
    min_byte.map(|b| PendingEdit {
        min_byte: b,
        starts_trivia: starts_with_lean_trivia(file_map.text(), b),
    })
}

#[derive(Clone, Copy, Debug)]
struct ActiveCommand {
    version: i64,
    token_end: usize,
    raw_end: usize,
}

#[derive(Clone, Debug)]
struct CodeActionHold {
    id: RequestId,
    version: i64,
    end_byte: Option<usize>,
    /// Earliest edit recorded after `version`, in `version`'s byte coordinates.
    pending_edit: Option<PendingEdit>,
    /// Set once the main loop has pulled the request into `PendingRequests`, so idle consistency
    /// assertions never race with a fresh request still in transit on `rx`.
    accepted: bool,
}

#[derive(Default)]
struct CodeActionHoldsState {
    holds: Vec<CodeActionHold>,
    active_cmd: Option<ActiveCommand>,
}

/// In-flight `textDocument/codeAction` and `codeAction/resolve` requests keyed by the document
/// version active when each arrived in `read_events`, bounded by each request's target command.
///
/// Stock Lean (`Lean/Server/Requests.lean:179-182`, `Lean/Server/FileWorker.lean:833-863`,
/// `Lean/Language/Lean.lean:607-615`) cancels an old document from the first changed command onward
/// and waits only for the command containing the code action's range. Holding edit cancellation
/// until that command is elaborated — and releasing immediately as soon as an edit touches that
/// command (even after the request's range) while preserving holds when an edit starts at an
/// unchanged command's trailing boundary — reproduces that behavior without delaying edits behind
/// stale work.
#[derive(Clone, Default)]
struct CodeActionHolds(Arc<Mutex<CodeActionHoldsState>>);

impl CodeActionHolds {
    fn add(&self, id: RequestId, version: i64, end_byte: Option<usize>) {
        self.0
            .lock()
            .expect("code_action_holds lock")
            .holds
            .push(CodeActionHold { id, version, end_byte, pending_edit: None, accepted: false });
    }

    fn mark_accepted(&self, id: &RequestId) {
        let mut st = self.0.lock().expect("code_action_holds lock");
        if let Some(h) = st.holds.iter_mut().find(|h| &h.id == id) {
            h.accepted = true;
        }
    }

    fn remove(&self, id: &RequestId) -> Option<i64> {
        let mut st = self.0.lock().expect("code_action_holds lock");
        let idx = st.holds.iter().position(|h| &h.id == id)?;
        Some(st.holds.remove(idx).version)
    }

    fn clear(&self) {
        let mut st = self.0.lock().expect("code_action_holds lock");
        st.holds.clear();
        st.active_cmd = None;
    }

    /// Record an edit for `edit_version` and release holds on older versions whose target command
    /// is already known to be changed: either `edit` starts strictly before `end_byte` (or at
    /// `end_byte` with leading trivia), or the command currently being elaborated in that version
    /// is invalidated by `edit`.
    fn record_edit(&self, edit_version: i64, edit: PendingEdit) {
        let mut st = self.0.lock().expect("code_action_holds lock");
        let active = st.active_cmd;
        st.holds.retain_mut(|h| {
            if h.version >= edit_version {
                return true;
            }
            let merged = match h.pending_edit {
                None => edit,
                Some(prev) if edit.min_byte < prev.min_byte => edit,
                Some(prev) if edit.min_byte == prev.min_byte => PendingEdit {
                    min_byte: prev.min_byte,
                    starts_trivia: prev.starts_trivia || edit.starts_trivia,
                },
                Some(prev) => prev,
            };
            h.pending_edit = Some(merged);
            let Some(end) = h.end_byte else {
                return false;
            };
            if merged.min_byte < end || (merged.min_byte == end && merged.starts_trivia) {
                return false;
            }
            if let Some(cmd) = active
                && cmd.version == h.version
                && command_changed_by_edit(cmd.token_end, cmd.raw_end, merged)
            {
                return false;
            }
            true
        });
    }

    /// Notify that `version` has parsed the next command `[cmd_start, raw_end)` (last token ending
    /// at `token_end`), before elaborating it. Releases any hold on `version` whose pending edit
    /// invalidates this command and returns whether any hold on `version` still remains.
    fn enter_command(&self, version: i64, token_end: usize, raw_end: usize) -> bool {
        let mut st = self.0.lock().expect("code_action_holds lock");
        st.active_cmd = Some(ActiveCommand { version, token_end, raw_end });
        st.holds.retain(|h| {
            if h.version != version {
                return true;
            }
            match h.pending_edit {
                Some(edit) if command_changed_by_edit(token_end, raw_end, edit) => false,
                _ => true,
            }
        });
        st.holds.iter().any(|h| h.version == version)
    }

    fn clear_active_command(&self) {
        self.0.lock().expect("code_action_holds lock").active_cmd = None;
    }

    /// Release all holds on versions older than `min_version` (used after fatal header errors).
    fn drop_before(&self, min_version: i64) {
        self.0
            .lock()
            .expect("code_action_holds lock")
            .holds
            .retain(|h| h.version >= min_version);
    }

    fn holds_version(&self, version: i64) -> bool {
        self.0
            .lock()
            .expect("code_action_holds lock")
            .holds
            .iter()
            .any(|h| h.version == version)
    }

    fn holds_before(&self, version: i64) -> bool {
        self.0
            .lock()
            .expect("code_action_holds lock")
            .holds
            .iter()
            .any(|h| h.version < version)
    }

    fn has_accepted_not_in(&self, items: &[QueuedRequest]) -> bool {
        self.0
            .lock()
            .expect("code_action_holds lock")
            .holds
            .iter()
            .any(|h| h.accepted && !items.iter().any(|r| &r.id == &h.id))
    }

    #[cfg(test)]
    fn is_empty(&self) -> bool {
        self.0.lock().expect("code_action_holds lock").holds.is_empty()
    }
}

struct QueuedRequest {
    id: RequestId,
    method: String,
    params_json: String,
    arrived_at: Instant,
}

/// Queue of worker requests paired with `CodeActionHolds` so every removal releases any hold in
/// one place (and dropping the queue clears any remaining holds).
struct PendingRequests {
    items: Vec<QueuedRequest>,
    holds: CodeActionHolds,
}

impl PendingRequests {
    fn new(holds: CodeActionHolds) -> Self {
        Self { items: Vec::new(), holds }
    }

    fn push(&mut self, item: (RequestId, String, String), arrived_at: Instant) {
        self.holds.mark_accepted(&item.0);
        self.items.push(QueuedRequest {
            id: item.0,
            method: item.1,
            params_json: item.2,
            arrived_at,
        });
    }

    fn debug_assert_idle_consistent(&self, version: i64) {
        debug_assert!(
            !self.holds.holds_before(version) && !self.holds.has_accepted_not_in(&self.items),
            "leaked code-action hold for version <= {version} while worker is idle"
        );
    }

    fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    fn iter(&self) -> std::slice::Iter<'_, QueuedRequest> {
        self.items.iter()
    }

    fn remove(&mut self, idx: usize) -> QueuedRequest {
        let item = self.items.remove(idx);
        self.holds.remove(&item.id);
        item
    }

    /// Pop a request for cooperative dispatch inside `elaborate`; ownership of any active hold
    /// transfers to `send_response`, which releases it once the response is written.
    fn take_for_coop(&mut self, idx: usize) -> QueuedRequest {
        self.items.remove(idx)
    }

    fn remove_by_id(&mut self, id: &RequestId) -> Option<QueuedRequest> {
        let idx = self.items.iter().position(|r| &r.id == id)?;
        Some(self.remove(idx))
    }

    fn drain_all(&mut self) -> Vec<QueuedRequest> {
        let drained: Vec<_> = self.items.drain(..).collect();
        for r in &drained {
            self.holds.remove(&r.id);
        }
        drained
    }
}

impl Drop for PendingRequests {
    fn drop(&mut self) {
        self.holds.clear();
    }
}

/// Read the protocol `input`: answer what needs no session at once, track the newest document version and
/// cancellation, and pass the rest to `tx`.
/// The reader's side of [`quiet`]: held except while it waits for input.
static READING: Mutex<()> = Mutex::new(());

/// Run `f`, which forks the process, while the reader thread does nothing but wait for input: the copy doesn't have that
/// thread, and nothing it holds then is half done.
pub(crate) fn quiet<T>(f: impl FnOnce() -> T) -> T {
    let _held = READING.lock().unwrap();
    f()
}

/// The reader's input.
struct Input {
    from: Box<dyn io::BufRead + Send>,
    held: Option<std::sync::MutexGuard<'static, ()>>,
}

impl Input {
    fn wait<T>(&mut self, read: impl FnOnce(&mut dyn io::BufRead) -> T) -> T {
        self.held = None;
        let r = read(&mut *self.from);
        self.held = Some(READING.lock().unwrap());
        r
    }
}

impl io::Read for Input {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> { self.wait(|from| from.read(out)) }
}

impl io::BufRead for Input {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        self.wait(|from| from.fill_buf().map(|_| ()))?;
        self.from.fill_buf()
    }
    fn consume(&mut self, n: usize) { self.from.consume(n) }
}

fn read_events(
    input: Box<dyn io::BufRead + Send>,
    tx: mpsc::Sender<WorkerEvent>,
    reader_latest: Arc<AtomicI64>,
    reader_exiting: Arc<AtomicBool>,
    code_action_holds: CodeActionHolds,
    mut reader_file_map: FileMap,
    reader_out: Out,
) {
    let mut input = Input { from: input, held: Some(READING.lock().unwrap()) };
    loop {
        let read = jsonrpc::read_message(&mut input);
        match read {
            Ok(Some(Message::Notification { method, params })) => match method.as_str() {
                "exit" => {
                    reader_exiting.store(true, Ordering::Release);
                    crate::lsp::cancel_all();
                    let _ = tx.send(WorkerEvent::Exit);
                    break;
                }
                "textDocument/didChange" => {
                    if let Ok(change) = serde_json::from_value::<DidChangeTextDocumentParams>(params) {
                        let next_v = change
                            .text_document
                            .version
                            .unwrap_or_else(|| reader_latest.load(Ordering::Acquire) + 1);
                        if let Some(edit) = apply_changes_earliest_edit(&mut reader_file_map, &change.content_changes) {
                            code_action_holds.record_edit(next_v, edit);
                        }
                        reader_latest.store(next_v, Ordering::Release);
                        if !code_action_holds.holds_before(next_v) {
                            crate::lsp::cancel_before(next_v);
                        }
                        if tx.send(WorkerEvent::DidChange(change)).is_err() {
                            break;
                        }
                    }
                }
                "$/cancelRequest" => {
                    if let Ok(cancel) = serde_json::from_value::<CancelParams>(params) {
                        if let Some(held_v) = code_action_holds.remove(&cancel.id)
                            && reader_latest.load(Ordering::Acquire) > held_v
                            && !code_action_holds.holds_before(held_v + 1)
                        {
                            crate::lsp::cancel_before(held_v + 1);
                        }
                        let _ = tx.send(WorkerEvent::Cancel(cancel.id));
                    }
                }
                "$/lean/staleDependency" => {
                    let _ = tx.send(WorkerEvent::StaleDependency);
                }
                "$/lean/rpc/keepAlive" => {
                    let _ = tx.send(WorkerEvent::RpcKeepAlive(params.to_string()));
                }
                "$/lean/rpc/release" => {
                    let _ = tx.send(WorkerEvent::RpcRelease(params.to_string()));
                }
                "textDocument/didSave" => {}
                _ => {}
            },
            Ok(Some(Message::Request { id, method, params })) => match method.as_str() {
                "textDocument/documentColor" => {
                    let mut guard = reader_out.lock().expect("stdout lock");
                    let _ = jsonrpc::write_message(&mut *guard, &Message::response(id, Value::Array(Vec::new())));
                }
                "textDocument/waitForDiagnostics" => {
                    match serde_json::from_value::<WaitForDiagnosticsParams>(params) {
                        Ok(wait) => {
                            if tx.send(WorkerEvent::WaitForDiagnostics { id, version: wait.version }).is_err() {
                                break;
                            }
                        }
                        Err(e) => {
                            let mut guard = reader_out.lock().expect("stdout lock");
                            let _ = jsonrpc::write_message(
                                &mut *guard,
                                &Message::error(id, ErrorCode::InvalidParams, format!("invalid waitForDiagnostics params: {e}")),
                            );
                        }
                    }
                }
                "textDocument/hover"
                | "textDocument/definition"
                | "textDocument/declaration"
                | "textDocument/typeDefinition"
                | "textDocument/completion"
                | "completionItem/resolve"
                | "textDocument/documentHighlight"
                | "textDocument/documentSymbol"
                | "textDocument/foldingRange"
                | "textDocument/signatureHelp"
                | "textDocument/semanticTokens/full"
                | "textDocument/semanticTokens/range"
                | "textDocument/inlayHint"
                | "textDocument/codeAction"
                | "codeAction/resolve"
                | "$/leap/finishCodeAction"
                | "$/leap/finishCodeActionResolve"
                | "$/lean/plainGoal"
                | "$/lean/plainTermGoal"
                | "$/lean/rpc/connect"
                | "$/lean/rpc/call" => {
                    if matches!(method.as_str(), "textDocument/codeAction" | "codeAction/resolve") {
                        code_action_holds.add(
                            id.clone(),
                            reader_latest.load(Ordering::Acquire),
                            code_action_end_byte(&method, &params, &reader_file_map),
                        );
                    }
                    if tx
                        .send(WorkerEvent::Request { id, method, params_json: params.to_string() })
                        .is_err()
                    {
                        break;
                    }
                }
                _ => {
                    let mut guard = reader_out.lock().expect("stdout lock");
                    let _ = jsonrpc::write_message(
                        &mut *guard,
                        &Message::error(id, ErrorCode::MethodNotFound, format!("No request handler found for '{method}'")),
                    );
                }
            },
            Ok(Some(_)) => {}
            Ok(None) | Err(_) => {
                reader_exiting.store(true, Ordering::Release);
                crate::lsp::cancel_all();
                let _ = tx.send(WorkerEvent::Exit);
                break;
            }
        }
    }
}

/// What an `lsp-worker` hands the watchdog once its template is listening, before draining its stdin pipe and exiting.
#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct HandoffReady {
    pub(super) socket: String,
    pub(super) init: WorkerInitParams,
    pub(super) config: SessionConfig,
    /// The modules its session restores over the base ([`Opening::modules`]).
    pub(super) modules: Vec<(String, crate::artifact::Hash)>,
    pub(super) module_name: String,
    pub(super) src_search_path: String,
    pub(super) workspace_module_names: Vec<String>,
    pub(super) emitted_setup_progress: bool,
}

/// The final events `lsp-worker` drained from its stdin pipe after the watchdog closed it for handoff.
#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct HandoffDrain {
    pub(super) latest_version: i64,
    pub(super) pending: Vec<WorkerEvent>,
}

/// What the watchdog hands the worker a template forked for its file: the session to open, the document at the
/// version it opens, and the events read meanwhile.
#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct Handoff {
    /// Where this worker leaves the message of a cache failure it ends on, for the watchdog (`build::partial::fatal`).
    pub(super) cache_failure: std::path::PathBuf,
    /// Where it records the artifact of that failure, which the watchdog evicts before it starts the file's worker again.
    pub(super) cache_evict: std::path::PathBuf,
    pub(super) init: WorkerInitParams,
    pub(super) config: SessionConfig,
    /// The modules its session restores over the base ([`Opening::modules`]).
    pub(super) modules: Vec<(String, crate::artifact::Hash)>,
    pub(super) module_name: String,
    pub(super) src_search_path: String,
    pub(super) workspace_module_names: Vec<String>,
    pub(super) latest_version: i64,
    pub(super) pending: Vec<WorkerEvent>,
    pub(super) emitted_setup_progress: bool,
}

/// `lsp-worker`: the worker of a file. It resolves the file's workspace (and rebuilds stale dependencies when asked)
/// like stock's `FileWorker.lean:setupImports`, then hands the session over to a worker the template of its base
/// forks for it ([`super::template`]) and relays the protocol between the watchdog and that worker; a file whose
/// header fails, here or in the template, it serves itself, with no session.
pub fn run(_args: &[String]) -> i32 {
    let protocol_out: Out = match crate::lsp::take_protocol_stdout() {
        Ok(w) => Arc::new(Mutex::new(BufWriter::new(Box::new(w) as Box<dyn io::Write + Send>))),
        Err(e) => {
            eprintln!("leap-lsp-worker: failed to detach protocol stdout: {e}");
            return 1;
        }
    };
    let mut stdin = BufReader::new(io::stdin());

    let init: WorkerInitParams = match jsonrpc::read_message(&mut stdin) {
        Ok(Some(Message::Notification { method, params })) if method == "$/leap/workerInit" => {
            match serde_json::from_value(params) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("leap-lsp-worker: invalid workerInit params: {e}");
                    return 1;
                }
            }
        }
        Ok(None) => return 0,
        _ => return 1,
    };

    let latest_version = Arc::new(AtomicI64::new(init.version));
    let exiting = Arc::new(AtomicBool::new(false));
    let code_action_holds = CodeActionHolds::default();
    let (tx, rx) = mpsc::channel::<WorkerEvent>();
    // Dedicated stdin reader thread so `didChange` preempts in-flight elaboration immediately
    // and `textDocument/documentColor` never blocks on elaboration.
    {
        let (latest, exiting, holds, reader_map, out) = (
            latest_version.clone(),
            exiting.clone(),
            code_action_holds.clone(),
            FileMap::new(&init.text),
            protocol_out.clone(),
        );
        thread::spawn(move || read_events(Box::new(stdin), tx, latest, exiting, holds, reader_map, out));
    }

    let io_out = WorkerIo {
        out: protocol_out.clone(),
        uri: init.uri.clone(),
        incremental_diagnostic_support: init.incremental_diagnostic_support,
        shown: Default::default(),
    };
    let file_map = FileMap::new(&init.text);
    let version = init.version;

    // Resolve active Lean patch from the workspace (or file directory), defaulting to the newest listed patch.
    let patch_dir = if !init.workspace_dir.is_empty() {
        PathBuf::from(&init.workspace_dir)
    } else {
        uri_to_path(&init.uri)
            .and_then(|p| p.parent().map(Path::to_path_buf))
            .unwrap_or_else(|| std::env::current_dir().unwrap_or_default())
    };
    if let Err(e) = crate::cli::init_lean_patch_for_dir(&patch_dir) {
        eprintln!("leap-lsp-worker: {e}");
        return 1;
    }

    // Resolve workspace setup (and rebuild stale dependencies when requested) inside the worker,
    // streaming progress diagnostics to the editor just like stock `FileWorker.lean:setupImports`.
    crate::build::lsp_env::lsp_phase("worker: start");
    let mut emitted_setup_progress = false;
    let setup = {
        let exiting_ref = &exiting;
        let is_cancelled = || exiting_ref.load(Ordering::Acquire);
        let mut on_progress = |line: &str| {
            emitted_setup_progress = true;
            let _ = io_out.emit_setup_progress(version, &file_map, line);
        };
        crate::cli::resolve_lsp_document_with_progress(
            &init.uri,
            &init.text,
            Path::new(&init.workspace_dir),
            init.lake_mode,
            init.dependency_build_mode,
            &mut on_progress,
            &is_cancelled,
        )
    };
    if exiting.load(Ordering::Acquire) {
        return 0;
    }

    crate::build::lsp_env::lsp_phase("worker: workspace setup");
    let toolchain_override = (!setup.toolchain_dir.as_os_str().is_empty()).then_some(setup.toolchain_dir.as_path());
    let src_search_path = setup.src_search_path.clone();
    let workspace_module_names: Vec<String> = setup.workspace_modules.iter().map(|m| m.name.clone()).collect();
    let src_search_override = (!src_search_path.is_empty()).then_some(src_search_path.clone());

    let setup_notif = WorkerSetupParams {
        uri: init.uri.clone(),
        module_name: setup.module_name.clone(),
        src_search_path: setup.src_search_path,
        import_closure: setup.import_closure,
        workspace_modules: setup.workspace_modules,
    };
    let _ = io_out.write_msg(&Message::notification(
        "$/leap/workerSetup",
        serde_json::to_value(setup_notif).expect("serialize WorkerSetupParams"),
    ));
    let module_name = setup.module_name;
    let failed_diag = |io_out: &mut WorkerIo, diag: LeanDiagnostic| {
        let _ = io_out.emit_diagnostics(version, vec![diag], false);
        let _ = io_out.emit_progress(
            version,
            vec![LeanFileProgressProcessingInfo {
                range: Range { start: Position { line: 0, character: 0 }, end: file_map.end_position() },
                kind: LeanFileProgressKind::FatalError as u8,
            }],
        );
        let _ = io_out.emit_module_refs_failure(version, &module_name);
    };
    let serve_failed_diag = |mut io_out: WorkerIo, rx: mpsc::Receiver<WorkerEvent>, diag: LeanDiagnostic| {
        failed_diag(&mut io_out, diag);
        serve(Loop { io_out, file_map: FileMap::new(&init.text), imports: ImportCompleter::new(src_search_path.clone(), workspace_module_names.clone()),
            version, processed_version: version, latest_version: latest_version.clone(),
            exiting: exiting.clone(), code_action_holds: code_action_holds.clone(), rx, module_name: module_name.clone() }, None)
    };
    if let Some(err) = setup.startup_error {
        return serve_failed_diag(io_out, rx, setup_header_diagnostic(&file_map, err));
    }
    let config = SessionConfig {
        set_dir: setup.set_dir,
        uri: init.uri.clone(),
        file_path: setup.file_path,
        module_name: module_name.clone(),
        settings: setup.module_settings,
        natives: setup.natives.iter().map(|(k, v)| (k.clone(), PathBuf::from(v))).collect(),
        precompiled: setup.precompiled,
        plugins: setup.plugins,
        olean_search_path: setup.olean_search_path,
        workspace_roots: setup.workspace_roots,
        silent_diagnostic_support: init.silent_diagnostic_support,
        init_params_json: init.init_params_json.clone(),
        has_widgets: init.has_widgets,
    };
    let opening = LspSession::opening(&config, &init.text).and_then(|Opening { base, set, modules, lease }| {
        let socket = super::template::ensure(base, set, toolchain_override, src_search_override.as_deref(), &mut || {
            emitted_setup_progress = true;
            let _ = io_out.emit_setup_progress(version, &file_map, "Loading the workspace's dependencies...");
        })
        .map_err(|e| (0, e))?;
        Ok((socket, modules, lease))
    });
    // The lease is this process's until it ends; the template has its own from before it listens.
    let (socket, modules, _lease) = match opening {
        Ok(opening) => opening,
        Err((pos, err)) => return serve_failed_diag(io_out, rx, fatal_header_diagnostic(&file_map, pos, err)),
    };
    // Tell the watchdog the template is listening so it can close our stdin pipe, receive any drained
    // events, and connect directly to the template — letting this setup process exit immediately.
    let ready = HandoffReady { socket, init, config, modules, module_name, src_search_path, workspace_module_names, emitted_setup_progress };
    if io_out.write_msg(&Message::notification(
        "$/leap/handoffReady",
        serde_json::to_value(ready).expect("serialize HandoffReady"),
    )).is_err() {
        return 1;
    }
    let mut pending = Vec::new();
    for event in rx {
        if matches!(event, WorkerEvent::Exit) {
            break;
        }
        pending.push(event);
    }
    let drain = HandoffDrain {
        latest_version: latest_version.load(Ordering::Acquire),
        pending,
    };
    let _ = io_out.write_msg(&Message::notification(
        "$/leap/handoffDrain",
        serde_json::to_value(drain).expect("serialize HandoffDrain"),
    ));
    0
}

/// The worker a template forked for a file over `base`, serving it on `stream` from its `lsp-worker`'s handoff.
pub(crate) fn run_forked(base: crate::build::lsp_env::LspBase, stream: UnixStream) -> i32 {
    let mut to_worker = stream.try_clone().expect("the worker's stream");
    if jsonrpc::write_message(&mut to_worker, &Message::notification("$/leap/forked", Value::Null)).is_err() {
        return 1;
    }
    let mut input = BufReader::new(stream.try_clone().expect("the worker's stream"));
    let handoff: Handoff = match jsonrpc::read_message(&mut input) {
        Ok(Some(Message::Notification { method, params })) if method == "$/leap/handoff" => match serde_json::from_value(params) {
            Ok(h) => h,
            Err(e) => {
                eprintln!("leap-lsp-worker: invalid handoff: {e}");
                return 1;
            }
        },
        _ => return 1,
    };
    let Handoff { cache_failure, cache_evict, init, config, modules, module_name, src_search_path, workspace_module_names, latest_version, pending, emitted_setup_progress } = handoff;
    // This worker's, which the template forked it from does not share.
    crate::build::partial::report_failures_to(cache_failure, cache_evict);
    let protocol_out: Out = Arc::new(Mutex::new(BufWriter::new(Box::new(stream) as Box<dyn io::Write + Send>)));
    let latest_version = Arc::new(AtomicI64::new(latest_version));
    let exiting = Arc::new(AtomicBool::new(false));
    let code_action_holds = CodeActionHolds::default();
    let (tx, rx) = mpsc::channel::<WorkerEvent>();
    let mut pending_version = init.version;
    let mut reader_file_map = FileMap::new(&init.text);
    for event in pending {
        match &event {
            WorkerEvent::DidChange(change) => {
                pending_version = change.text_document.version.unwrap_or(pending_version + 1);
                if let Some(edit) = apply_changes_earliest_edit(&mut reader_file_map, &change.content_changes) {
                    code_action_holds.record_edit(pending_version, edit);
                }
            }
            WorkerEvent::Request { id, method, params_json }
                if matches!(method.as_str(), "textDocument/codeAction" | "codeAction/resolve") =>
            {
                let end_byte = serde_json::from_str::<Value>(params_json)
                    .map_or(Some(0), |v| code_action_end_byte(method, &v, &reader_file_map));
                code_action_holds.add(id.clone(), pending_version, end_byte);
            }
            WorkerEvent::Cancel(id) => {
                code_action_holds.remove(id);
            }
            _ => {}
        }
        let _ = tx.send(event);
    }
    {
        let (latest, exiting, holds, out) = (
            latest_version.clone(),
            exiting.clone(),
            code_action_holds.clone(),
            protocol_out.clone(),
        );
        thread::spawn(move || read_events(Box::new(input), tx, latest, exiting, holds, reader_file_map, out));
    }
    let mut io_out = WorkerIo {
        out: protocol_out,
        uri: init.uri.clone(),
        incremental_diagnostic_support: init.incremental_diagnostic_support,
        shown: Default::default(),
    };
    let file_map = FileMap::new(&init.text);
    let version = init.version;
    let mut processed_version: i64 = -1;
    let session = match LspSession::enter(base, config, &modules, &file_map) {
        Ok(s) => {
            // Clear any transient setup/build/snapshot progress diagnostics before elaboration
            // starts (matching stock `FileWorker.lean:406`).
            if emitted_setup_progress {
                let _ = io_out.emit_diagnostics(version, Vec::new(), false);
            }
            Some(s)
        }
        Err((pos, err)) => {
            let diag = fatal_header_diagnostic(&file_map, pos, err);
            let _ = io_out.emit_diagnostics(version, vec![diag], false);
            let _ = io_out.emit_progress(
                version,
                vec![LeanFileProgressProcessingInfo {
                    range: Range { start: Position { line: 0, character: 0 }, end: file_map.end_position() },
                    kind: LeanFileProgressKind::FatalError as u8,
                }],
            );
            let _ = io_out.emit_module_refs_failure(version, &module_name);
            processed_version = version;
            None
        }
    };
    let imports = ImportCompleter::new(src_search_path, workspace_module_names);
    serve(Loop { io_out, file_map, imports, version, processed_version, latest_version, exiting, code_action_holds, rx, module_name }, session)
}

/// What a worker's loop runs over: its protocol output, the document, and the events its reader passes it.
struct Loop {
    io_out: WorkerIo,
    file_map: FileMap,
    imports: ImportCompleter,
    version: i64,
    processed_version: i64,
    latest_version: Arc<AtomicI64>,
    exiting: Arc<AtomicBool>,
    code_action_holds: CodeActionHolds,
    rx: mpsc::Receiver<WorkerEvent>,
    module_name: String,
}

/// Backend operations used by `serve_with`, implemented by `LspSession` in production and mocked
/// in unit tests to verify worker scheduling deterministically.
trait SessionBackend {
    #[allow(clippy::too_many_arguments)]
    fn elaborate(
        &mut self,
        file_map: &FileMap,
        version: i64,
        is_cancelled: &dyn Fn() -> bool,
        emit: impl FnMut(ElaborateEvent),
        on_command_parsed: impl FnMut(usize, usize, usize),
        poll_action: impl FnMut(usize) -> Option<CooperativeAction>,
        send_response: impl FnMut(RequestId, Result<String, String>),
    ) -> ElaborateOutcome;
    /// Tell `told` from now on of new errors of a command of `file_map` that isn't finished.
    fn tell_running_errors(&mut self, _file_map: FileMap, _told: Box<dyn FnMut(Vec<LeanDiagnostic>)>) {}
    fn kernel_failure(&self) -> Option<&str>;
    fn save_learned(&self);
    fn step_module_refs(&mut self, version: i64) -> Result<ModuleRefsStep, String>;
    /// The finished pass is also the one over `version`, whose text is the same.
    fn adopt_version(&mut self, _version: i64) {}
    fn add_sticky_diagnostic(&mut self, msg: String);
    fn rpc_keep_alive(&mut self, params_json: &str) -> Result<(), String>;
    fn rpc_release(&mut self, params_json: &str) -> Result<(), String>;
    fn drop_code_action_doc(&mut self, _id: &RequestId) {}
    fn on_inlay_hints_did_change(&mut self, _pre_edit_text: &str, _params_json: &str) -> bool { false }
    fn handle_inlay_hints_cancelled(&mut self, _pre_edit_text: &str) -> Result<String, String> {
        Ok(r#"{"ok":[],"isComplete":false}"#.to_owned())
    }
    fn handle_semantic_tokens_full_cancelled(
        &mut self,
        _pre_edit_file_map: &FileMap,
        _prev_version: i64,
    ) -> Result<String, String> {
        Ok(r#"{"ok":{"data":[]},"isComplete":false}"#.to_owned())
    }
    fn dispatch_request(&mut self, id: &RequestId, method: &str, params_json: &str) -> Result<String, String>;
    fn finish_run() {}
    fn release_memory() {}
    fn log_stats(&self, _uri: &str, _version: i64, _reused: usize, _elaborated: usize, _resubmitted: usize) {}
}

impl SessionBackend for LspSession {
    fn elaborate(
        &mut self,
        file_map: &FileMap,
        version: i64,
        is_cancelled: &dyn Fn() -> bool,
        emit: impl FnMut(ElaborateEvent),
        on_command_parsed: impl FnMut(usize, usize, usize),
        poll_action: impl FnMut(usize) -> Option<CooperativeAction>,
        send_response: impl FnMut(RequestId, Result<String, String>),
    ) -> ElaborateOutcome {
        LspSession::elaborate(
            self,
            file_map,
            version,
            is_cancelled,
            emit,
            on_command_parsed,
            poll_action,
            send_response,
        )
    }

    fn tell_running_errors(&mut self, file_map: FileMap, told: Box<dyn FnMut(Vec<LeanDiagnostic>)>) {
        LspSession::tell_running_errors(self, file_map, told)
    }

    fn kernel_failure(&self) -> Option<&str> {
        LspSession::kernel_failure(self)
    }

    fn save_learned(&self) {
        LspSession::save_learned(self)
    }

    fn step_module_refs(&mut self, version: i64) -> Result<ModuleRefsStep, String> {
        LspSession::step_module_refs(self, version)
    }

    fn adopt_version(&mut self, version: i64) {
        LspSession::adopt_version(self, version)
    }

    fn add_sticky_diagnostic(&mut self, msg: String) {
        LspSession::add_sticky_diagnostic(self, msg)
    }

    fn rpc_keep_alive(&mut self, params_json: &str) -> Result<(), String> {
        LspSession::rpc_keep_alive(self, params_json)
    }

    fn rpc_release(&mut self, params_json: &str) -> Result<(), String> {
        LspSession::rpc_release(self, params_json)
    }

    fn drop_code_action_doc(&mut self, id: &RequestId) {
        LspSession::drop_code_action_doc(self, id)
    }

    fn on_inlay_hints_did_change(&mut self, pre_edit_text: &str, params_json: &str) -> bool {
        LspSession::on_inlay_hints_did_change(self, pre_edit_text, params_json)
    }

    fn handle_inlay_hints_cancelled(&mut self, pre_edit_text: &str) -> Result<String, String> {
        LspSession::handle_inlay_hints_cancelled(self, pre_edit_text)
    }

    fn handle_semantic_tokens_full_cancelled(
        &mut self,
        pre_edit_file_map: &FileMap,
        prev_version: i64,
    ) -> Result<String, String> {
        LspSession::handle_semantic_tokens_full_cancelled(self, pre_edit_file_map, prev_version)
    }

    fn dispatch_request(&mut self, id: &RequestId, method: &str, params_json: &str) -> Result<String, String> {
        LspSession::dispatch_request(self, id, method, params_json)
    }

    fn finish_run() {
        crate::elab::lean_meta::finish_run::<crate::meta::Meta>();
    }

    fn release_memory() {
        lean_rt::obj::release_unused_small_objects();
        crate::elab::return_freed_memory();
    }

    fn log_stats(&self, uri: &str, version: i64, reused: usize, elaborated: usize, resubmitted: usize) {
        let counts = crate::elab::lean_meta::memory_counts::<crate::meta::Meta>();
        let exts = &counts["extensions"];
        let ctxs = exts["realizationContexts"].as_u64().unwrap_or(0);
        let active_vers = exts["versions"].as_u64().unwrap_or(0)
            .saturating_sub(exts["freeVersions"].as_u64().unwrap_or(0));
        let memo_cells = exts["memoCells"].as_u64().unwrap_or(0);
        eprintln!(
            "leap-lsp-stats: uri={uri} version={version} reused={reused} elaborated={elaborated} kernel_resubmitted={resubmitted} realization_contexts={ctxs} active_versions={active_vers} memo_cells={memo_cells}"
        );
    }
}

/// The worker's loop over `session` (none for a file whose header failed): elaborate each new version, answer
/// requests, until the file closes or its header changes.
fn serve(l: Loop, session: Option<LspSession>) -> i32 {
    serve_with(l, session)
}

fn serve_with<S: SessionBackend>(l: Loop, mut session: Option<S>) -> i32 {
    let Loop { mut io_out, mut file_map, mut imports, mut version, mut processed_version, latest_version, exiting, code_action_holds, rx, module_name } = l;
    let mut waiters: Vec<(RequestId, i64)> = Vec::new();
    let mut pending_requests = PendingRequests::new(code_action_holds.clone());
    let mut deferred_events: Vec<WorkerEvent> = Vec::new();
    let mut elaborated_end_for_version: (i64, usize) = (-1, 0);
    let refresh_tracker = RefCell::new(PartialRefreshTracker::new(Instant::now()));
    let inlay_schedule = RefCell::new(InlayHintSchedule::default());
    let stats_enabled = std::env::var_os("LEAP_LSP_STATS").is_some();
    // Background housekeeping queued after elaboration completes; interactive requests and new edits
    // preempt every step so goals, hover, and completion never wait behind refs or cleanup.
    let mut learned_saved = false;
    let mut pending_refs_version: Option<i64> = None;
    // Whether the last pass ended without references.
    let mut refs_failed = false;
    let mut pending_save_learned = false;
    let mut pending_initial_finish = false;
    let mut pending_memory_release = false;

    let flush_waiters = |io_out: &WorkerIo, waiters: &mut Vec<(RequestId, i64)>, processed: i64| -> io::Result<()> {
        let mut remaining = Vec::new();
        for (id, target) in waiters.drain(..) {
            if target <= processed {
                io_out.write_msg(&Message::response(id, json!({})))?;
            } else {
                remaining.push((id, target));
            }
        }
        *waiters = remaining;
        Ok(())
    };

    crate::build::lsp_env::lsp_phase("worker: session open");
    let mut need_elaborate = session.is_some();
    // Whether the text as it is now has no pass that got to its end.
    let mut unfinished = false;
    let mut is_initial = true;

    loop {
        if need_elaborate {
            let superseded = || {
                latest_version.load(Ordering::Acquire) > version
                    && !code_action_holds.holds_version(version)
            };
            if superseded() || exiting.load(Ordering::Acquire) {
                need_elaborate = false;
                unfinished = true;
            }
        }

        if need_elaborate {
            let outcome = if let Some(sess) = session.as_mut() {
                let my_version = version;
                let latest_ref = &latest_version;
                let exiting_ref = &exiting;
                let holds_ref = &code_action_holds;
                let is_cancelled = || {
                    exiting_ref.load(Ordering::Acquire)
                        || (latest_ref.load(Ordering::Acquire) > my_version
                            && !holds_ref.holds_version(my_version))
                };
                let out_for_coop = io_out.out.clone();
                let uri_for_coop = io_out.uri.clone();
                let mut coop_notifications: std::collections::VecDeque<CooperativeAction> =
                    std::collections::VecDeque::new();
                let coop_active: RefCell<Option<(RequestId, String, Instant)>> = RefCell::new(None);
                sess.tell_running_errors(file_map.clone(), Box::new({
                    let (io_out, latest) = (io_out.clone(), latest_version.clone());
                    move |errors| if latest.load(Ordering::Acquire) <= my_version { let _ = io_out.emit_running_errors(my_version, errors); }
                }));
                let mut outcome = sess.elaborate(
                    &file_map,
                    my_version,
                    &is_cancelled,
                    |ev| match ev {
                        ElaborateEvent::Progress { start_byte, end_byte } => {
                            if latest_ref.load(Ordering::Acquire) > my_version {
                                return;
                            }
                            let range = Range {
                                start: file_map.utf8_to_lsp(start_byte),
                                end: file_map.utf8_to_lsp(end_byte),
                            };
                            let _ = io_out.end_running_errors(my_version);
                            let _ = io_out.emit_progress(
                                my_version,
                                vec![LeanFileProgressProcessingInfo {
                                    range,
                                    kind: LeanFileProgressKind::Processing as u8,
                                }],
                            );
                        }
                        ElaborateEvent::Diagnostics { diagnostics, is_incremental } => {
                            if latest_ref.load(Ordering::Acquire) > my_version {
                                return;
                            }
                            let _ = io_out.emit_diagnostics(my_version, diagnostics, is_incremental);
                        }
                        ElaborateEvent::Fatal { diagnostics } => {
                            if latest_ref.load(Ordering::Acquire) > my_version {
                                return;
                            }
                            let _ = io_out.emit_diagnostics(my_version, diagnostics, false);
                            let _ = io_out.emit_progress(
                                my_version,
                                vec![LeanFileProgressProcessingInfo {
                                    range: Range { start: Position { line: 0, character: 0 }, end: file_map.end_position() },
                                    kind: LeanFileProgressKind::FatalError as u8,
                                }],
                            );
                        }
                    },
                    |_cmd_start, token_end, raw_end| {
                        let still_held = holds_ref.enter_command(my_version, token_end, raw_end);
                        if !still_held && latest_ref.load(Ordering::Acquire) > my_version {
                            crate::lsp::cancel_before(my_version + 1);
                        }
                    },
                    |elaborated_end| {
                        let now = Instant::now();
                        let mut saw_did_change = deferred_events
                            .iter()
                            .any(|e| matches!(e, WorkerEvent::DidChange(_)));
                        while let Ok(ev) = rx.try_recv() {
                            match ev {
                                WorkerEvent::RpcKeepAlive(p) => {
                                    coop_notifications.push_back(CooperativeAction::RpcKeepAlive(p));
                                }
                                WorkerEvent::RpcRelease(p) => {
                                    coop_notifications.push_back(CooperativeAction::RpcRelease(p));
                                }
                                WorkerEvent::Request { id, method, params_json } => {
                                    if !saw_did_change
                                        || matches!(
                                            method.as_str(),
                                            "$/lean/rpc/connect"
                                                | "$/leap/finishCodeAction"
                                                | "$/leap/finishCodeActionResolve"
                                        )
                                    {
                                        refresh_tracker.borrow_mut().on_request_queued(&method);
                                        pending_requests.push((id, method, params_json), now);
                                    } else {
                                        deferred_events.push(WorkerEvent::Request { id, method, params_json });
                                    }
                                }
                                WorkerEvent::Cancel(cancel_id) => {
                                    let removed_hold = holds_ref.remove(&cancel_id).is_some();
                                    coop_notifications.push_back(CooperativeAction::DropCodeActionDoc(cancel_id.clone()));
                                    if let Some(req) = pending_requests.remove_by_id(&cancel_id) {
                                        refresh_tracker.borrow_mut().on_request_cancelled(&req.method, now);
                                        let mut guard = out_for_coop.lock().expect("stdout lock");
                                        let _ = jsonrpc::write_message(
                                            &mut *guard,
                                            &Message::error(req.id, ErrorCode::RequestCancelled, ""),
                                        );
                                    }
                                    if removed_hold
                                        && latest_ref.load(Ordering::Acquire) > my_version
                                        && !holds_ref.holds_version(my_version)
                                    {
                                        crate::lsp::cancel_before(my_version + 1);
                                    }
                                    // Always defer so `drop_code_action_doc` runs even if elaboration exits
                                    // before `coop_notifications` is drained.
                                    deferred_events.push(WorkerEvent::Cancel(cancel_id));
                                }
                                WorkerEvent::DidChange(change) => {
                                    saw_did_change = true;
                                    deferred_events.push(WorkerEvent::DidChange(change));
                                }
                                other => deferred_events.push(other),
                            }
                        }
                        if let Some(act) = coop_notifications.pop_front() {
                            return Some(act);
                        }
                        let edit_pending = latest_ref.load(Ordering::Acquire) > my_version;
                        let cur_inlay = *inlay_schedule.borrow();
                        let is_ready = |r: &QueuedRequest| {
                            if edit_pending {
                                matches!(
                                    r.method.as_str(),
                                    "$/lean/rpc/connect"
                                        | "$/leap/finishCodeAction"
                                        | "$/leap/finishCodeActionResolve"
                                ) || (matches!(r.method.as_str(), "textDocument/codeAction" | "codeAction/resolve")
                                    && code_action_ready_at(&r.method, &r.params_json, &file_map, elaborated_end))
                            } else {
                                request_ready_at(
                                    &r.method,
                                    &r.params_json,
                                    &file_map,
                                    elaborated_end,
                                    r.arrived_at,
                                    now,
                                    cur_inlay,
                                )
                            }
                        };
                        while let Some(idx) = pending_requests
                            .iter()
                            .position(|r| is_interactive_request(&r.method) && is_ready(r))
                            .or_else(|| pending_requests.iter().position(is_ready))
                        {
                            let req = pending_requests.take_for_coop(idx);
                            if req.method == "textDocument/completion"
                                && let Some(list) = imports.try_complete(&uri_for_coop, &file_map, &req.params_json)
                            {
                                holds_ref.remove(&req.id);
                                let mut guard = out_for_coop.lock().expect("stdout lock");
                                let _ = jsonrpc::write_message(&mut *guard, &Message::response(req.id, list));
                                continue;
                            }
                            *coop_active.borrow_mut() = Some((req.id.clone(), req.method.clone(), req.arrived_at));
                            return Some(CooperativeAction::Request {
                                id: req.id,
                                method: req.method,
                                params_json: req.params_json,
                            });
                        }
                        if !edit_pending {
                            let tmp = WorkerIo {
                                out: out_for_coop.clone(),
                                uri: String::new(),
                                incremental_diagnostic_support: false,
                                shown: Default::default(),
                            };
                            let _ = emit_due_refreshes(&tmp, &mut refresh_tracker.borrow_mut(), now);
                        }
                        None
                    },
                    |id, raw| {
                        let tmp = WorkerIo {
                            out: out_for_coop.clone(),
                            uri: String::new(),
                            incremental_diagnostic_support: false,
                            shown: Default::default(),
                        };
                        let hold_id = id.clone();
                        let active_method = coop_active.borrow_mut().take().map(|(_, m, _)| m);
                        let is_complete = send_server_envelope(&tmp, id, raw).unwrap_or(false);
                        if let Some(method) = active_method {
                            refresh_tracker.borrow_mut().on_response_sent(&method, is_complete, Instant::now());
                            if method == "textDocument/inlayHint" {
                                inlay_schedule.borrow_mut().on_dispatched();
                            }
                        }
                        if holds_ref.remove(&hold_id).is_some()
                            && latest_ref.load(Ordering::Acquire) > my_version
                            && !holds_ref.holds_version(my_version)
                        {
                            crate::lsp::cancel_before(my_version + 1);
                        }
                    },
                );
                if let ElaborateOutcome::Cancelled { ref mut interrupted_request, .. } = outcome
                    && let Some(req) = interrupted_request.take()
                {
                    let arrived_at = coop_active.borrow_mut().take().map_or_else(Instant::now, |(_, _, t)| t);
                    // Preserve original `in_flight` accounting (already incremented when queued).
                    pending_requests.push(req, arrived_at);
                } else {
                    coop_active.borrow_mut().take();
                }
                outcome
            } else {
                ElaborateOutcome::HeaderChanged
            };

            code_action_holds.clear_active_command();

            // An import or BeginModule failure can leave the endpoint without a usable
            // module transaction. A fresh session on the next edit rebuilds the entire prefix.
            if session.as_ref().is_some_and(|s| s.kernel_failure().is_some()) {
                session = None;
            }
            let was_initial = is_initial;
            is_initial = false;
            need_elaborate = false;
            unfinished = matches!(outcome, ElaborateOutcome::Cancelled { .. });
            refs_failed = matches!(outcome, ElaborateOutcome::Fatal);

            match outcome {
                ElaborateOutcome::Done { reused_commands, elaborated_commands, kernel_resubmitted } => {
                    if stats_enabled && let Some(sess) = session.as_ref() {
                        sess.log_stats(&io_out.uri, version, reused_commands, elaborated_commands, kernel_resubmitted);
                    }
                    let edit_pending = latest_version.load(Ordering::Acquire) > version;
                    if !edit_pending && io_out.emit_progress(version, Vec::new()).is_err() {
                        return 1;
                    }
                    processed_version = version;
                    if flush_waiters(&io_out, &mut waiters, processed_version).is_err() {
                        return 1;
                    }
                    pending_refs_version = (!edit_pending).then_some(version);
                    if !learned_saved {
                        pending_save_learned = true;
                    }
                    if was_initial {
                        pending_initial_finish = true;
                    }
                    pending_memory_release = !edit_pending;
                }
                ElaborateOutcome::Fatal => {
                    code_action_holds.drop_before(version + 1);
                    elaborated_end_for_version = (-1, 0);
                    let _ = io_out.emit_module_refs_failure(version, &module_name);
                    processed_version = version;
                    if flush_waiters(&io_out, &mut waiters, processed_version).is_err() {
                        return 1;
                    }
                    pending_refs_version = None;
                    pending_memory_release = false;
                    if was_initial {
                        pending_initial_finish = true;
                    }
                }
                ElaborateOutcome::HeaderChanged => {
                    let params = HeaderChangedParams {
                        uri: io_out.uri.clone(),
                        version,
                        text: file_map.text().to_owned(),
                    };
                    let _ = io_out.write_msg(&Message::notification(
                        "$/leap/headerChanged",
                        serde_json::to_value(params).expect("serialize HeaderChangedParams"),
                    ));
                    S::finish_run();
                    return 0;
                }
                ElaborateOutcome::Cancelled { valid_end, .. } => {
                    elaborated_end_for_version = (version, valid_end);
                    pending_refs_version = None;
                    pending_memory_release = false;
                }
            }
        }

        // Drain all currently available events (deferred from elaboration plus anything in `rx`)
        // before dispatching requests or running any background housekeeping.
        let mut events = std::mem::take(&mut deferred_events);
        let mut disconnected = false;
        loop {
            match rx.try_recv() {
                Ok(ev) => events.push(ev),
                Err(mpsc::TryRecvError::Empty) => break,
                Err(mpsc::TryRecvError::Disconnected) => {
                    disconnected = true;
                    break;
                }
            }
        }

        // Process cancels for requests already queued (including any request interrupted mid-drain
        // when `DidChange` was already deferred ahead of `Cancel`) so `DidChange` never answers a
        // cancelled request with `[]` or code actions instead of `RequestCancelled`.
        let mut remaining_events = Vec::with_capacity(events.len());
        for ev in events {
            if let WorkerEvent::Cancel(ref cancel_id) = ev
                && let Some(req) = pending_requests.remove_by_id(cancel_id)
            {
                refresh_tracker.borrow_mut().on_request_cancelled(&req.method, Instant::now());
                if let Some(sess) = session.as_mut() {
                    sess.drop_code_action_doc(cancel_id);
                }
                let _ = io_out.write_msg(&Message::error(req.id, ErrorCode::RequestCancelled, ""));
                continue;
            }
            remaining_events.push(ev);
        }
        let events = remaining_events;

        let mut restart_for_header = false;
        let mut ev_iter = events.into_iter();
        while let Some(ev) = ev_iter.next() {
            match ev {
                WorkerEvent::Exit => {
                    S::finish_run();
                    return 0;
                }
                WorkerEvent::DidChange(change) => {
                    if need_elaborate
                        && !change.content_changes.is_empty()
                        && code_action_holds.holds_version(version)
                    {
                        deferred_events.push(WorkerEvent::DidChange(change));
                        deferred_events.extend(ev_iter);
                        break;
                    }
                    let prev_version = version;
                    if let Some(v) = change.text_document.version {
                        version = v;
                    }
                    if !change.content_changes.is_empty() {
                        // Stock `FileWorker` dispatches `codeAction` / `codeAction/resolve` on the
                        // pre-edit document snapshot before processing a subsequent `didChange`,
                        // and finishes in-flight unknown-identifier queries against that snapshot
                        // (`Lean/Server/Requests.lean:179-182`). If an edit above the range
                        // cancelled elaboration before reaching the target command, stock returns
                        // an empty code action list (or snapshot-not-found on resolve) rather than
                        // ContentModified (`Lean/Server/CodeActions/Basic.lean:126,155`).
                        let now = Instant::now();
                        let mut keep_reqs = Vec::new();
                        for req in pending_requests.drain_all() {
                            if matches!(
                                req.method.as_str(),
                                "$/lean/rpc/connect"
                                    | "$/leap/finishCodeAction"
                                    | "$/leap/finishCodeActionResolve"
                            ) {
                                keep_reqs.push(req);
                            } else if matches!(req.method.as_str(), "textDocument/codeAction" | "codeAction/resolve") {
                                let snap_ready = session.is_some()
                                    && ((!need_elaborate && processed_version >= prev_version)
                                        || (elaborated_end_for_version.0 == prev_version
                                            && code_action_ready_at(
                                                &req.method,
                                                &req.params_json,
                                                &file_map,
                                                elaborated_end_for_version.1,
                                            )));
                                if snap_ready {
                                    let _ = dispatch_worker_request(
                                        session.as_mut(),
                                        &file_map,
                                        &mut imports,
                                        &io_out,
                                        req.id,
                                        &req.method,
                                        &req.params_json,
                                    );
                                } else if req.method == "textDocument/codeAction" {
                                    let _ = io_out.write_msg(&Message::response(req.id, json!([])));
                                } else {
                                    let _ = io_out.write_msg(&Message::error(
                                        req.id,
                                        ErrorCode::InternalError,
                                        "snapshot not found",
                                    ));
                                }
                            } else if req.method == "textDocument/semanticTokens/full" {
                                // Stock `SemanticHighlighting.lean:937-938` returns the partial
                                // `SemanticTokens` for the finished pre-edit prefix and arms
                                // `workspace/semanticTokens/refresh`.
                                let raw = match session.as_mut() {
                                    Some(sess) => sess.handle_semantic_tokens_full_cancelled(&file_map, prev_version),
                                    None => Ok(r#"{"ok":{"data":[]},"isComplete":false}"#.to_owned()),
                                };
                                let _ = send_server_envelope(&io_out, req.id, raw);
                                refresh_tracker
                                    .borrow_mut()
                                    .on_response_sent(&req.method, false, now);
                            } else if req.method == "textDocument/inlayHint" {
                                // Stock `InlayHints.lean:154-164` responds with `oldInlayHints`
                                // and arms `workspace/inlayHint/refresh` when interrupted by an
                                // edit rather than returning `ContentModified`.
                                let raw = match session.as_mut() {
                                    Some(sess) => sess.handle_inlay_hints_cancelled(file_map.text()),
                                    None => Ok(r#"{"ok":[],"isComplete":false}"#.to_owned()),
                                };
                                let _ = send_server_envelope(&io_out, req.id, raw);
                                refresh_tracker
                                    .borrow_mut()
                                    .on_response_sent(&req.method, false, now);
                            } else {
                                let _ = io_out.write_msg(&Message::error(
                                    req.id,
                                    ErrorCode::ContentModified,
                                    "File changed.",
                                ));
                            }
                        }
                        if let Some(sess) = session.as_mut()
                            && let Ok(change_json) = serde_json::to_string(&change)
                        {
                            let is_insertion = sess.on_inlay_hints_did_change(file_map.text(), &change_json);
                            *inlay_schedule.borrow_mut() = InlayHintSchedule {
                                first_after_edit: true,
                                delay_until: (!is_insertion).then(|| now + INLAY_HINT_EDIT_DELAY),
                            };
                        }
                        file_map.apply_changes(&change.content_changes);
                        io_out.forget_diagnostics_of_text();
                        elaborated_end_for_version = (-1, 0);
                        for req in keep_reqs {
                            pending_requests.push((req.id, req.method, req.params_json), req.arrived_at);
                        }
                        pending_refs_version = None;
                        pending_memory_release = false;
                        if session.is_none() {
                            restart_for_header = true;
                        } else {
                            need_elaborate = true;
                        }
                    } else if unfinished && session.is_some() && !restart_for_header {
                        // The new version cancelled the pass, or kept it from starting, without changing the text.
                        need_elaborate = true;
                    } else if version > processed_version && !need_elaborate && !restart_for_header {
                        processed_version = version;
                        // Clients wait for the references of a version, too.
                        match session.as_mut().filter(|_| !refs_failed) {
                            Some(sess) => {
                                sess.adopt_version(version);
                                pending_refs_version = Some(version);
                            }
                            None => { let _ = io_out.emit_module_refs_failure(version, &module_name); }
                        }
                        let _ = flush_waiters(&io_out, &mut waiters, processed_version);
                    }
                }
                WorkerEvent::WaitForDiagnostics { id, version: target } => {
                    if target <= processed_version && !need_elaborate && !restart_for_header {
                        if io_out.write_msg(&Message::response(id, json!({}))).is_err() {
                            return 1;
                        }
                    } else {
                        waiters.push((id, target));
                    }
                }
                WorkerEvent::StaleDependency => {
                    let diag = LeanDiagnostic {
                        range: Range {
                            start: Position { line: 0, character: 0 },
                            end: Position { line: 1, character: 0 },
                        },
                        full_range: Some(Range {
                            start: Position { line: 0, character: 0 },
                            end: file_map.end_position(),
                        }),
                        severity: Some(DiagnosticSeverity::Information as u8),
                        is_silent: None,
                        code: None,
                        source: Some("Lean 4".into()),
                        message: STALE_DEPENDENCY_MESSAGE.to_owned(),
                        tags: None,
                        lean_tags: None,
                    };
                    if let Some(sess) = session.as_mut() {
                        sess.add_sticky_diagnostic(STALE_DEPENDENCY_MESSAGE.to_owned());
                    }
                    if io_out.append_sticky_diagnostic(version, diag).is_err() {
                        return 1;
                    }
                }
                WorkerEvent::RpcKeepAlive(params_json) => {
                    if let Some(sess) = session.as_mut() {
                        let _ = sess.rpc_keep_alive(&params_json);
                    }
                }
                WorkerEvent::RpcRelease(params_json) => {
                    if let Some(sess) = session.as_mut() {
                        let _ = sess.rpc_release(&params_json);
                    }
                }
                WorkerEvent::Request { id, method, params_json } => {
                    refresh_tracker.borrow_mut().on_request_queued(&method);
                    pending_requests.push((id, method, params_json), Instant::now());
                }
                WorkerEvent::Cancel(cancel_id) => {
                    code_action_holds.remove(&cancel_id);
                    if let Some(sess) = session.as_mut() {
                        sess.drop_code_action_doc(&cancel_id);
                    }
                    if let Some(idx) = waiters.iter().position(|(id, _)| *id == cancel_id) {
                        let (id, _) = waiters.remove(idx);
                        let _ = io_out.write_msg(&Message::error(id, ErrorCode::RequestCancelled, ""));
                    } else if let Some(req) = pending_requests.remove_by_id(&cancel_id) {
                        refresh_tracker
                            .borrow_mut()
                            .on_request_cancelled(&req.method, Instant::now());
                        let _ = io_out.write_msg(&Message::error(req.id, ErrorCode::RequestCancelled, ""));
                    }
                }
            }
        }
        if restart_for_header {
            let params = HeaderChangedParams {
                uri: io_out.uri.clone(),
                version,
                text: file_map.text().to_owned(),
            };
            let _ = io_out.write_msg(&Message::notification(
                "$/leap/headerChanged",
                serde_json::to_value(params).expect("serialize HeaderChangedParams"),
            ));
            S::finish_run();
            return 0;
        }
        if need_elaborate {
            // Answer any `$/lean/rpc/connect` immediately before entering elaboration.
            while let Some(idx) = pending_requests.iter().position(|r| r.method == "$/lean/rpc/connect") {
                let req = pending_requests.remove(idx);
                if dispatch_worker_request(session.as_mut(), &file_map, &mut imports, &io_out, req.id, &req.method, &req.params_json).is_err() {
                    return 1;
                }
            }
            continue;
        }

        // Dispatch one ready request per turn, prioritizing interactive cursor/RPC queries ahead of
        // whole-file requests and re-draining `rx` between requests so edits cancel stale work immediately.
        let now = Instant::now();
        let cur_inlay = *inlay_schedule.borrow();
        let post_ready = |r: &QueuedRequest| {
            if session.is_some() && r.method == "textDocument/inlayHint" {
                cur_inlay.ready_at(now)
            } else {
                true
            }
        };
        let next_req = if processed_version >= version {
            pending_requests
                .iter()
                .position(|r| is_interactive_request(&r.method) && post_ready(r))
                .or_else(|| pending_requests.iter().position(post_ready))
        } else {
            pending_requests.iter().position(|r| r.method == "$/lean/rpc/connect")
        };
        if let Some(idx) = next_req {
            let req = pending_requests.remove(idx);
            let is_complete = match dispatch_worker_request(
                session.as_mut(),
                &file_map,
                &mut imports,
                &io_out,
                req.id,
                &req.method,
                &req.params_json,
            ) {
                Ok(c) => c,
                Err(_) => return 1,
            };
            refresh_tracker
                .borrow_mut()
                .on_response_sent(&req.method, is_complete, Instant::now());
            if req.method == "textDocument/inlayHint" {
                inlay_schedule.borrow_mut().on_dispatched();
            }
            continue;
        }

        if session.is_some()
            && emit_due_refreshes(&io_out, &mut refresh_tracker.borrow_mut(), now).is_err()
        {
            return 1;
        }

        // Only when no edits or requests are pending, advance background housekeeping by one step
        // and loop back to check `rx` before the next step.
        let stale = latest_version.load(Ordering::Acquire) > version || exiting.load(Ordering::Acquire);
        if stale {
            pending_refs_version = None;
            pending_memory_release = false;
        } else if !disconnected {
            if pending_refs_version == Some(version)
                && let Some(sess) = session.as_mut()
            {
                match sess.step_module_refs(version) {
                    Ok(ModuleRefsStep::Pending) => continue,
                    Ok(ModuleRefsStep::Ready(refs_json)) => {
                        pending_refs_version = None;
                        if io_out.emit_module_refs_json(&refs_json).is_err() {
                            return 1;
                        }
                        continue;
                    }
                    Err(err) => {
                        pending_refs_version = None;
                        if stats_enabled || crate::cli::is_verbose() {
                            eprintln!("leap-lsp: step_module_refs failed: {err}");
                        }
                        if io_out.emit_module_refs_failure(version, &module_name).is_err() {
                            return 1;
                        }
                        continue;
                    }
                }
            }
            if pending_save_learned {
                pending_save_learned = false;
                learned_saved = true;
                if let Some(sess) = session.as_ref() {
                    sess.save_learned();
                }
                continue;
            }
            if pending_initial_finish {
                pending_initial_finish = false;
                S::finish_run();
                continue;
            }
            if pending_memory_release {
                pending_memory_release = false;
                S::release_memory();
                continue;
            }
        }

        if disconnected {
            S::finish_run();
            return 0;
        }
        if pending_requests.is_empty() && deferred_events.is_empty() && !need_elaborate {
            pending_requests.debug_assert_idle_consistent(version);
        }
        let next_wake = if session.is_some() {
            let refresh_deadline = refresh_tracker.borrow().next_deadline();
            let inlay_deadline = pending_requests
                .iter()
                .any(|r| r.method == "textDocument/inlayHint")
                .then(|| inlay_schedule.borrow().next_deadline())
                .flatten();
            match (refresh_deadline, inlay_deadline) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (Some(a), None) | (None, Some(a)) => Some(a),
                (None, None) => None,
            }
        } else {
            None
        };
        if let Some(deadline) = next_wake {
            match rx.recv_timeout(deadline.saturating_duration_since(Instant::now())) {
                Ok(ev) => deferred_events.push(ev),
                Err(mpsc::RecvTimeoutError::Timeout) => {}
                Err(mpsc::RecvTimeoutError::Disconnected) => {
                    S::finish_run();
                    return 0;
                }
            }
        } else {
            match rx.recv() {
                Ok(ev) => deferred_events.push(ev),
                Err(_) => {
                    S::finish_run();
                    return 0;
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::build::lsp_env::request_needs_diagnostics;
    use serde_json::{Value, json};
    use std::io::Cursor;

    #[test]
    fn header_error_returns_neutral_responses_for_editor_queries() {
        assert_eq!(empty_response_for_header_error("textDocument/documentSymbol"), Some(json!([])));
        assert_eq!(empty_response_for_header_error("textDocument/codeAction"), Some(json!([])));
        assert_eq!(empty_response_for_header_error("textDocument/foldingRange"), Some(json!([])));
        assert_eq!(empty_response_for_header_error("textDocument/inlayHint"), Some(json!([])));
        assert_eq!(
            empty_response_for_header_error("textDocument/semanticTokens/full"),
            Some(json!({ "data": [] }))
        );
        assert_eq!(empty_response_for_header_error("textDocument/hover"), Some(Value::Null));
        assert_eq!(empty_response_for_header_error("$/lean/plainGoal"), Some(Value::Null));
        assert_eq!(empty_response_for_header_error("$/lean/rpc/call"), None);
    }

    #[test]
    fn request_needs_diagnostics_and_eof_ready_at() {
        assert!(!request_needs_diagnostics("$/lean/plainGoal", "{}"));
        assert!(!request_needs_diagnostics("$/lean/plainTermGoal", "{}"));
        assert!(!request_needs_diagnostics("textDocument/hover", "{}"));
        assert!(!request_needs_diagnostics("textDocument/completion", "{}"));
        assert!(!request_needs_diagnostics("$/lean/rpc/connect", "{}"));
        assert!(!request_needs_diagnostics(
            "$/lean/rpc/call",
            r#"{"method":"Lean.Widget.getInteractiveGoals","position":{"line":0,"character":0}}"#
        ));
        assert!(request_needs_diagnostics(
            "$/lean/rpc/call",
            r#"{"method":"Lean.Widget.getInteractiveDiagnostics","position":{"line":0,"character":0}}"#
        ));
        assert!(request_needs_diagnostics("textDocument/codeAction", "{}"));

        let fm = FileMap::new("def a := 1\ndef b := 2");
        let eof_pos = json!({"position": {"line": 1, "character": 10}}).to_string();
        let now = Instant::now();
        let sched = InlayHintSchedule::default();
        assert!(!request_ready_at("$/lean/plainGoal", &eof_pos, &fm, 11, now, now, sched));
        assert!(request_ready_at("$/lean/plainGoal", &eof_pos, &fm, fm.text().len(), now, now, sched));
    }

    /// Shared buffer backing `WorkerIo` in unit tests so we can parse emitted JSON-RPC messages.
    #[derive(Clone, Default)]
    struct SharedBuf(Arc<Mutex<Vec<u8>>>);
    impl io::Write for SharedBuf {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            self.0.lock().unwrap().extend_from_slice(buf);
            Ok(buf.len())
        }
        fn flush(&mut self) -> io::Result<()> { Ok(()) }
    }

    fn read_all_messages(buf: &SharedBuf) -> Vec<Message> {
        let bytes = buf.0.lock().unwrap().clone();
        let mut cur = BufReader::new(Cursor::new(bytes));
        let mut msgs = Vec::new();
        while let Ok(Some(m)) = jsonrpc::read_message(&mut cur) {
            msgs.push(m);
        }
        msgs
    }

    struct MockSession {
        log: Arc<Mutex<Vec<String>>>,
        total_ref_steps: usize,
        ref_steps_done: usize,
        on_ref_step: Box<dyn FnMut(usize, i64)>,
        on_dispatch: Box<dyn FnMut(&str)>,
        on_elab_done: Box<dyn FnMut(i64)>,
    }

    impl SessionBackend for MockSession {
        fn elaborate(
            &mut self,
            _file_map: &FileMap,
            version: i64,
            _is_cancelled: &dyn Fn() -> bool,
            _emit: impl FnMut(ElaborateEvent),
            _on_command_parsed: impl FnMut(usize, usize, usize),
            _poll_action: impl FnMut(usize) -> Option<CooperativeAction>,
            _send_response: impl FnMut(RequestId, Result<String, String>),
        ) -> ElaborateOutcome {
            self.ref_steps_done = 0;
            self.log.lock().unwrap().push(format!("elab:v{version}"));
            (self.on_elab_done)(version);
            ElaborateOutcome::Done { reused_commands: 0, elaborated_commands: 1, kernel_resubmitted: 0 }
        }
        fn kernel_failure(&self) -> Option<&str> { None }
        fn save_learned(&self) {
            self.log.lock().unwrap().push("save_learned".into());
        }
        fn step_module_refs(&mut self, version: i64) -> Result<ModuleRefsStep, String> {
            self.ref_steps_done += 1;
            let step = self.ref_steps_done;
            self.log.lock().unwrap().push(format!("refs_step:{step}:v{version}"));
            (self.on_ref_step)(step, version);
            if step <= self.total_ref_steps {
                Ok(ModuleRefsStep::Pending)
            } else {
                Ok(ModuleRefsStep::Ready(
                    json!({
                        "version": version,
                        "module": "Test",
                        "isSetupFailure": false,
                        "directImports": [],
                        "parts": []
                    })
                    .to_string(),
                ))
            }
        }
        fn add_sticky_diagnostic(&mut self, _msg: String) {}
        fn rpc_keep_alive(&mut self, _params_json: &str) -> Result<(), String> { Ok(()) }
        fn rpc_release(&mut self, _params_json: &str) -> Result<(), String> { Ok(()) }
        fn dispatch_request(&mut self, _id: &RequestId, method: &str, _params_json: &str) -> Result<String, String> {
            self.log.lock().unwrap().push(format!("req:{method}"));
            (self.on_dispatch)(method);
            Ok(json!({"ok": method}).to_string())
        }
    }

    fn test_loop(tx_out: &SharedBuf) -> (Loop, mpsc::Sender<WorkerEvent>, Arc<AtomicI64>, Arc<AtomicBool>) {
        let (l, tx, latest, exiting, _) = test_loop_with_holds(tx_out);
        (l, tx, latest, exiting)
    }

    fn test_loop_with_holds(
        tx_out: &SharedBuf,
    ) -> (Loop, mpsc::Sender<WorkerEvent>, Arc<AtomicI64>, Arc<AtomicBool>, CodeActionHolds) {
        let (tx, rx) = mpsc::channel();
        let latest = Arc::new(AtomicI64::new(1));
        let exiting = Arc::new(AtomicBool::new(false));
        let holds = CodeActionHolds::default();
        let out: Out = Arc::new(Mutex::new(BufWriter::new(Box::new(tx_out.clone()) as Box<dyn io::Write + Send>)));
        let io_out = WorkerIo {
            out,
            uri: "file:///Test.lean".into(),
            incremental_diagnostic_support: true,
            shown: Default::default(),
        };
        let l = Loop {
            io_out,
            file_map: FileMap::new("def a := 1\n"),
            imports: ImportCompleter::new(String::new(), Vec::new()),
            version: 1,
            processed_version: 0,
            latest_version: latest.clone(),
            exiting: exiting.clone(),
            code_action_holds: holds.clone(),
            rx,
            module_name: "Test".into(),
        };
        (l, tx, latest, exiting, holds)
    }

    #[test]
    fn interactive_requests_preempt_post_edit_module_refs() {
        let buf = SharedBuf::default();
        let (l, tx, _latest, _exiting) = test_loop(&buf);
        let log = Arc::new(Mutex::new(Vec::<String>::new()));

        let tx_refs = tx.clone();
        let tx_end = tx.clone();
        let mock = MockSession {
            log: log.clone(),
            total_ref_steps: 3,
            ref_steps_done: 0,
            on_elab_done: Box::new(|_| {}),
            on_ref_step: Box::new(move |step, _v| {
                if step == 1 {
                    // Hover, goal, and completion arrive mid-moduleRefs collection.
                    tx_refs.send(WorkerEvent::Request {
                        id: RequestId::Int(10),
                        method: "$/lean/plainGoal".into(),
                        params_json: "{}".into(),
                    }).unwrap();
                    tx_refs.send(WorkerEvent::Request {
                        id: RequestId::Int(11),
                        method: "textDocument/hover".into(),
                        params_json: "{}".into(),
                    }).unwrap();
                    tx_refs.send(WorkerEvent::Request {
                        id: RequestId::Int(12),
                        method: "textDocument/completion".into(),
                        params_json: "{}".into(),
                    }).unwrap();
                } else if step == 4 {
                    tx_end.send(WorkerEvent::Exit).unwrap();
                }
            }),
            on_dispatch: Box::new(|_| {}),
        };
        drop(tx);
        assert_eq!(serve_with(l, Some(mock)), 0);

        let events = log.lock().unwrap().clone();
        assert_eq!(
            events,
            vec![
                "elab:v1",
                "refs_step:1:v1",
                "req:$/lean/plainGoal",
                "req:textDocument/hover",
                "req:textDocument/completion",
                "refs_step:2:v1",
                "refs_step:3:v1",
                "refs_step:4:v1",
            ],
            "interactive requests must preempt moduleRefs between snapshots"
        );
        // On the wire, all three interactive responses must arrive BEFORE $/leap/moduleRefs.
        let msgs = read_all_messages(&buf);
        let resp_pos = |id: i64| {
            msgs.iter().position(|m| matches!(m, Message::Response { id: RequestId::Int(i), .. } if *i == id)).unwrap()
        };
        let refs_pos = msgs.iter().position(|m| matches!(m, Message::Notification { method, .. } if method == "$/leap/moduleRefs")).unwrap();
        assert!(resp_pos(10) < refs_pos && resp_pos(11) < refs_pos && resp_pos(12) < refs_pos);
    }

    #[test]
    fn interactive_request_runs_before_whole_file_requests_and_did_change_cancels_stale() {
        let buf = SharedBuf::default();
        let (l, tx, latest, _exiting) = test_loop(&buf);
        let log = Arc::new(Mutex::new(Vec::<String>::new()));

        let tx_elab = tx.clone();
        let tx_disp = tx.clone();
        let latest_disp = latest.clone();
        let tx_done = tx.clone();
        let mock = MockSession {
            log: log.clone(),
            total_ref_steps: 1,
            ref_steps_done: 0,
            on_elab_done: Box::new(move |v| {
                if v == 1 {
                    // Whole-file request queued BEFORE interactive goal request.
                    tx_elab.send(WorkerEvent::Request {
                        id: RequestId::Int(20),
                        method: "textDocument/documentSymbol".into(),
                        params_json: "{}".into(),
                    }).unwrap();
                    tx_elab.send(WorkerEvent::Request {
                        id: RequestId::Int(21),
                        method: "$/lean/plainGoal".into(),
                        params_json: "{}".into(),
                    }).unwrap();
                }
            }),
            on_dispatch: Box::new(move |method| {
                if method == "$/lean/plainGoal" {
                    // A new edit arrives right as plainGoal finishes: documentSymbol must get ContentModified.
                    latest_disp.store(2, Ordering::Release);
                    tx_disp.send(WorkerEvent::DidChange(DidChangeTextDocumentParams {
                        text_document: VersionedTextDocumentIdentifier { uri: "file:///Test.lean".into(), version: Some(2) },
                        content_changes: vec![TextDocumentContentChangeEvent { range: None, text: "def a := 2\n".into() }],
                    })).unwrap();
                }
            }),
            on_ref_step: Box::new(move |step, v| {
                if v == 2 && step == 2 {
                    tx_done.send(WorkerEvent::Exit).unwrap();
                }
            }),
        };
        drop(tx);
        assert_eq!(serve_with(l, Some(mock)), 0);

        let events = log.lock().unwrap().clone();
        assert_eq!(
            events,
            vec!["elab:v1", "req:$/lean/plainGoal", "elab:v2", "refs_step:1:v2", "refs_step:2:v2"],
            "plainGoal must run ahead of documentSymbol, and DidChange must cancel documentSymbol and v1 moduleRefs"
        );
        let msgs = read_all_messages(&buf);
        assert!(msgs.iter().any(|m| matches!(
            m,
            Message::ResponseError { id: RequestId::Int(20), code, .. } if *code == ErrorCode::ContentModified as i32
        )));
    }

    #[test]
    fn did_change_mid_module_refs_drops_stale_refs_and_elaborates_new_version() {
        let buf = SharedBuf::default();
        let (l, tx, latest, _exiting) = test_loop(&buf);
        let log = Arc::new(Mutex::new(Vec::<String>::new()));

        let tx_refs = tx.clone();
        let latest_refs = latest.clone();
        let mock = MockSession {
            log: log.clone(),
            total_ref_steps: 3,
            ref_steps_done: 0,
            on_elab_done: Box::new(|_| {}),
            on_dispatch: Box::new(|_| {}),
            on_ref_step: Box::new(move |step, v| {
                if v == 1 && step == 1 {
                    latest_refs.store(2, Ordering::Release);
                    tx_refs.send(WorkerEvent::DidChange(DidChangeTextDocumentParams {
                        text_document: VersionedTextDocumentIdentifier { uri: "file:///Test.lean".into(), version: Some(2) },
                        content_changes: vec![TextDocumentContentChangeEvent { range: None, text: "def a := 2\n".into() }],
                    })).unwrap();
                } else if v == 2 && step == 4 {
                    tx_refs.send(WorkerEvent::Exit).unwrap();
                }
            }),
        };
        drop(tx);
        assert_eq!(serve_with(l, Some(mock)), 0);

        let events = log.lock().unwrap().clone();
        assert_eq!(
            events,
            vec!["elab:v1", "refs_step:1:v1", "elab:v2", "refs_step:1:v2", "refs_step:2:v2", "refs_step:3:v2", "refs_step:4:v2"]
        );
        let msgs = read_all_messages(&buf);
        let ref_versions: Vec<i64> = msgs.iter().filter_map(|m| match m {
            Message::Notification { method, params } if method == "$/leap/moduleRefs" => params["version"].as_i64(),
            _ => None,
        }).collect();
        assert_eq!(ref_versions, vec![2], "stale v1 moduleRefs must never be emitted");
    }

    #[test]
    fn coalesced_code_action_and_did_change_dispatches_on_pre_edit_snapshot() {
        let buf = SharedBuf::default();
        let (l, tx, latest, _exiting) = test_loop(&buf);
        let log = Arc::new(Mutex::new(Vec::<String>::new()));

        let tx_elab = tx.clone();
        let latest_elab = latest.clone();
        let tx_done = tx.clone();
        let mock = MockSession {
            log: log.clone(),
            total_ref_steps: 1,
            ref_steps_done: 0,
            on_elab_done: Box::new(move |v| {
                if v == 1 {
                    // Queue codeAction, codeAction/resolve, an ordinary request, and a newer-version
                    // DidChange together so all four are drained in one event batch.
                    tx_elab.send(WorkerEvent::Request {
                        id: RequestId::Int(30),
                        method: "textDocument/codeAction".into(),
                        params_json: "{}".into(),
                    }).unwrap();
                    tx_elab.send(WorkerEvent::Request {
                        id: RequestId::Int(31),
                        method: "codeAction/resolve".into(),
                        params_json: "{}".into(),
                    }).unwrap();
                    tx_elab.send(WorkerEvent::Request {
                        id: RequestId::Int(32),
                        method: "textDocument/hover".into(),
                        params_json: "{}".into(),
                    }).unwrap();
                    latest_elab.store(2, Ordering::Release);
                    tx_elab.send(WorkerEvent::DidChange(DidChangeTextDocumentParams {
                        text_document: VersionedTextDocumentIdentifier { uri: "file:///Test.lean".into(), version: Some(2) },
                        content_changes: vec![TextDocumentContentChangeEvent { range: None, text: "def a := 2\n".into() }],
                    })).unwrap();
                }
            }),
            on_dispatch: Box::new(|_| {}),
            on_ref_step: Box::new(move |step, v| {
                if v == 2 && step == 2 {
                    tx_done.send(WorkerEvent::Exit).unwrap();
                }
            }),
        };
        drop(tx);
        assert_eq!(serve_with(l, Some(mock)), 0);

        let events = log.lock().unwrap().clone();
        assert_eq!(
            events,
            vec![
                "elab:v1",
                "req:textDocument/codeAction",
                "req:codeAction/resolve",
                "elab:v2",
                "refs_step:1:v2",
                "refs_step:2:v2",
            ],
            "coalesced codeAction and codeAction/resolve must dispatch on the pre-edit v1 snapshot before v2 elaborates"
        );
        let msgs = read_all_messages(&buf);
        assert!(msgs.iter().any(|m| matches!(m, Message::Response { id: RequestId::Int(30), .. })));
        assert!(msgs.iter().any(|m| matches!(m, Message::Response { id: RequestId::Int(31), .. })));
        assert!(msgs.iter().any(|m| matches!(
            m,
            Message::ResponseError { id: RequestId::Int(32), code, .. } if *code == ErrorCode::ContentModified as i32
        )));
    }

    struct MidElabSession {
        log: Arc<Mutex<Vec<String>>>,
        on_elab: Box<
            dyn FnMut(
                i64,
                &dyn Fn() -> bool,
                &mut dyn FnMut(ElaborateEvent),
                &mut dyn FnMut(usize, usize, usize),
                &mut dyn FnMut(usize) -> Option<CooperativeAction>,
                &mut dyn FnMut(RequestId, Result<String, String>),
            ) -> ElaborateOutcome,
        >,
        on_dispatch: Box<dyn FnMut(&RequestId, &str)>,
    }

    impl SessionBackend for MidElabSession {
        fn elaborate(
            &mut self,
            _file_map: &FileMap,
            version: i64,
            is_cancelled: &dyn Fn() -> bool,
            mut emit: impl FnMut(ElaborateEvent),
            mut on_command_parsed: impl FnMut(usize, usize, usize),
            mut poll_action: impl FnMut(usize) -> Option<CooperativeAction>,
            mut send_response: impl FnMut(RequestId, Result<String, String>),
        ) -> ElaborateOutcome {
            self.log.lock().unwrap().push(format!("elab:v{version}"));
            (self.on_elab)(
                version,
                is_cancelled,
                &mut emit,
                &mut on_command_parsed,
                &mut poll_action,
                &mut send_response,
            )
        }
        fn kernel_failure(&self) -> Option<&str> { None }
        fn save_learned(&self) {}
        fn step_module_refs(&mut self, _version: i64) -> Result<ModuleRefsStep, String> {
            Ok(ModuleRefsStep::Ready(json!({"version": 0, "module": "Test", "isSetupFailure": false, "directImports": [], "parts": []}).to_string()))
        }
        fn add_sticky_diagnostic(&mut self, _msg: String) {}
        fn rpc_keep_alive(&mut self, _params_json: &str) -> Result<(), String> { Ok(()) }
        fn rpc_release(&mut self, _params_json: &str) -> Result<(), String> { Ok(()) }
        fn dispatch_request(&mut self, id: &RequestId, method: &str, _params_json: &str) -> Result<String, String> {
            self.log.lock().unwrap().push(format!("req:{method}"));
            (self.on_dispatch)(id, method);
            Ok(json!({"ok": method}).to_string())
        }
    }

    /// A dependency turns stale right after an edit, before the new text is elaborated: the notice comes with the messages of the text
    /// before only if the edit left the text as it was.
    #[test]
    fn a_stale_dependency_after_an_edit_brings_back_no_old_errors() {
        for (text, kept) in [(Some("def a := 2\n"), &[][..]), (None, &["finished"][..])] {
            let buf = SharedBuf::default();
            let (l, tx, latest, _exiting) = test_loop(&buf);
            let io_out = l.io_out.clone();
            let changes = text.is_some();
            let mock = MidElabSession {
                log: Default::default(),
                on_elab: Box::new(move |v, _, emit, _, _, _| {
                    if v == 2 {
                        tx.send(WorkerEvent::Exit).unwrap();
                        return ElaborateOutcome::Done { reused_commands: 0, elaborated_commands: 1, kernel_resubmitted: 0 };
                    }
                    let error = |message: &str| setup_header_diagnostic(&FileMap::new("def a := 1\n"), message.into());
                    emit(ElaborateEvent::Diagnostics { diagnostics: vec![error("finished")], is_incremental: false });
                    if changes { io_out.emit_running_errors(1, vec![error("running")]).unwrap(); }
                    latest.store(2, Ordering::Release);
                    tx.send(WorkerEvent::DidChange(DidChangeTextDocumentParams {
                        text_document: VersionedTextDocumentIdentifier { uri: "file:///Test.lean".into(), version: Some(2) },
                        content_changes: text.map(|text| TextDocumentContentChangeEvent { range: None, text: text.into() }).into_iter().collect(),
                    })).unwrap();
                    tx.send(WorkerEvent::StaleDependency).unwrap();
                    if changes { return ElaborateOutcome::Cancelled { valid_end: 0, interrupted_request: None }; }
                    tx.send(WorkerEvent::Exit).unwrap();
                    ElaborateOutcome::Done { reused_commands: 0, elaborated_commands: 1, kernel_resubmitted: 0 }
                }),
                on_dispatch: Box::new(|_, _| {}),
            };
            assert_eq!(serve_with(l, Some(mock)), 0);
            let sent: Vec<(i64, Vec<String>)> = read_all_messages(&buf).iter().filter_map(|m| match m {
                Message::Notification { method, params } if method == "textDocument/publishDiagnostics" => Some((
                    params["version"].as_i64().unwrap(),
                    params["diagnostics"].as_array().unwrap().iter().map(|d| d["message"].as_str().unwrap().to_owned()).collect(),
                )),
                _ => None,
            }).collect();
            if changes { assert_eq!(sent[1], (1, vec!["running".to_owned()]), "{sent:?}"); }
            let notice = sent.iter().find(|(v, _)| *v == 2).expect("the notice");
            let expected: Vec<String> = std::iter::once(STALE_DEPENDENCY_MESSAGE).chain(kept.iter().copied()).map(str::to_owned).collect();
            assert_eq!(notice.1, expected, "{text:?}: {sent:?}");
        }
    }

    #[test]
    fn mid_elaboration_code_action_dispatches_at_range_and_cancels_rest_of_stale_file() {
        let buf = SharedBuf::default();
        let (mut l, tx, latest, _exiting, holds) = test_loop_with_holds(&buf);
        l.file_map = FileMap::new("def a := 1\ndef b := 2\n");
        let log = Arc::new(Mutex::new(Vec::<String>::new()));

        let tx_elab = tx.clone();
        let latest_elab = latest.clone();
        let holds_elab = holds.clone();
        let log_elab = log.clone();
        let tx_done = tx.clone();
        let mock = MidElabSession {
            log: log.clone(),
            on_elab: Box::new(move |v, is_cancelled, emit, on_cmd, poll_action, send_response| {
                if v == 1 {
                    let ca_params = r#"{"range":{"start":{"line":0,"character":4},"end":{"line":0,"character":5}}}"#;
                    // Arrive mid-elaboration: codeAction on line 0, hover at byte 0, and didChange v2 on line 1.
                    holds_elab.add(RequestId::Int(40), 1, Some(5));
                    tx_elab.send(WorkerEvent::Request {
                        id: RequestId::Int(40),
                        method: "textDocument/codeAction".into(),
                        params_json: ca_params.into(),
                    }).unwrap();
                    tx_elab.send(WorkerEvent::Request {
                        id: RequestId::Int(41),
                        method: "textDocument/hover".into(),
                        params_json: r#"{"position":{"line":0,"character":0}}"#.into(),
                    }).unwrap();
                    // Edit on line 1 (below line 0) leaves the line-0 codeAction hold intact.
                    holds_elab.record_edit(2, PendingEdit { min_byte: 11, starts_trivia: false });
                    latest_elab.store(2, Ordering::Release);
                    tx_elab.send(WorkerEvent::DidChange(DidChangeTextDocumentParams {
                        text_document: VersionedTextDocumentIdentifier { uri: "file:///Test.lean".into(), version: Some(2) },
                        content_changes: vec![TextDocumentContentChangeEvent { range: None, text: "def a := 1\ndef b := 99\n".into() }],
                    })).unwrap();
                    // Command 0 spans [0, 10, 11); edit at byte 11 leaves command 0 unchanged.
                    on_cmd(0, 10, 11);
                    // Before reaching line 0 char 5: neither hover nor codeAction dispatches, and v1 stays live.
                    assert!(poll_action(3).is_none(), "hover must not run cooperatively after didChange");
                    assert!(!is_cancelled(), "v1 must keep elaborating until codeAction 40's range is reached");
                    // Stale v1 progress/diagnostics after didChange must be suppressed.
                    emit(ElaborateEvent::Progress { start_byte: 0, end_byte: 11 });
                    emit(ElaborateEvent::Diagnostics { diagnostics: Vec::new(), is_incremental: false });
                    // Once command 0 (bytes 0..11) finishes, codeAction 40 dispatches cooperatively and
                    // releasing its hold cancels the rest of v1 immediately (never elaborating line 1).
                    match poll_action(11) {
                        Some(CooperativeAction::Request { id, method, .. }) => {
                            assert_eq!(id, RequestId::Int(40));
                            assert_eq!(method, "textDocument/codeAction");
                            log_elab.lock().unwrap().push(format!("coop:{method}"));
                            send_response(id, Ok(json!({"ok": method}).to_string()));
                        }
                        _ => panic!("expected cooperative dispatch of codeAction 40"),
                    }
                    assert!(is_cancelled(), "is_cancelled() must turn true immediately after held codeAction dispatches");
                    return ElaborateOutcome::Cancelled { valid_end: 11, interrupted_request: None };
                } else if v == 2 {
                    tx_done.send(WorkerEvent::Exit).unwrap();
                }
                ElaborateOutcome::Done { reused_commands: 0, elaborated_commands: 1, kernel_resubmitted: 0 }
            }),
            on_dispatch: Box::new(|_, _| {}),
        };
        drop(tx);
        assert_eq!(serve_with(l, Some(mock)), 0);
        assert!(holds.is_empty(), "all codeAction holds must be released");

        let events = log.lock().unwrap().clone();
        assert_eq!(events, vec!["elab:v1", "coop:textDocument/codeAction", "elab:v2"]);
        let msgs = read_all_messages(&buf);
        assert!(msgs.iter().any(|m| matches!(m, Message::Response { id: RequestId::Int(40), .. })));
        assert!(msgs.iter().any(|m| matches!(
            m,
            Message::ResponseError { id: RequestId::Int(41), code, .. } if *code == ErrorCode::ContentModified as i32
        )));
        assert!(!msgs.iter().any(|m| matches!(
            m,
            Message::Notification { method, params }
                if (method == "$/lean/fileProgress" || method == "textDocument/publishDiagnostics")
                    && (params["textDocument"]["version"].as_i64() == Some(1)
                        || params["version"].as_i64() == Some(1))
        )), "superseded v1 progress/diagnostics must not be emitted after didChange: {msgs:?}");
    }

    /// A new version without a change of a finished file has its references, whether those of the version before were sent
    /// already or not.
    #[test]
    fn a_version_without_a_change_gets_its_references() {
        let buf = SharedBuf::default();
        let (l, tx, latest, _exiting) = test_loop(&buf);
        let log = Arc::new(Mutex::new(Vec::<String>::new()));
        let tx_refs = tx.clone();
        let mock = MockSession {
            log: log.clone(),
            total_ref_steps: 0,
            ref_steps_done: 0,
            on_elab_done: Box::new(|_| {}),
            on_ref_step: Box::new(move |_step, v| {
                if v == 3 {
                    tx_refs.send(WorkerEvent::Exit).unwrap();
                    return;
                }
                latest.store(v + 1, Ordering::Release);
                tx_refs.send(WorkerEvent::DidChange(DidChangeTextDocumentParams {
                    text_document: VersionedTextDocumentIdentifier { uri: "file:///Test.lean".into(), version: Some(v + 1) },
                    content_changes: Vec::new(),
                })).unwrap();
            }),
            on_dispatch: Box::new(|_| {}),
        };
        drop(tx);
        assert_eq!(serve_with(l, Some(mock)), 0);
        let elaborated: Vec<String> = log.lock().unwrap().iter().filter(|e| e.starts_with("elab")).cloned().collect();
        assert_eq!(elaborated, ["elab:v1"]);
        let versions: Vec<i64> = read_all_messages(&buf).iter().filter_map(|m| match m {
            Message::Notification { method, params } if method == "$/leap/moduleRefs" => params["version"].as_i64(),
            _ => None,
        }).collect();
        assert_eq!(versions, [1, 2, 3]);
    }

    /// A new version without a change cancels the pass like any other. The text still needs one that gets to its end before a
    /// client that waits for that version is told so.
    #[test]
    fn a_version_without_a_change_finishes_the_pass_it_cancelled() {
        let buf = SharedBuf::default();
        let (l, tx, latest, _exiting) = test_loop(&buf);
        let log = Arc::new(Mutex::new(Vec::<String>::new()));
        let (tx_elab, waiting) = (tx.clone(), buf.clone());
        let mock = MidElabSession {
            log: log.clone(),
            on_elab: Box::new(move |v, is_cancelled, _emit, _on_cmd, _poll_action, _send_response| {
                if v == 1 {
                    latest.store(2, Ordering::Release);
                    tx_elab.send(WorkerEvent::DidChange(DidChangeTextDocumentParams {
                        text_document: VersionedTextDocumentIdentifier { uri: "file:///Test.lean".into(), version: Some(2) },
                        content_changes: Vec::new(),
                    })).unwrap();
                    tx_elab.send(WorkerEvent::WaitForDiagnostics { id: RequestId::Int(7), version: 2 }).unwrap();
                    assert!(is_cancelled());
                    return ElaborateOutcome::Cancelled { valid_end: 0, interrupted_request: None };
                }
                assert!(read_all_messages(&waiting).iter().all(|m| !matches!(m, Message::Response { .. })), "answered before the pass");
                tx_elab.send(WorkerEvent::Exit).unwrap();
                ElaborateOutcome::Done { reused_commands: 0, elaborated_commands: 1, kernel_resubmitted: 0 }
            }),
            on_dispatch: Box::new(|_, _| {}),
        };
        drop(tx);
        assert_eq!(serve_with(l, Some(mock)), 0);
        assert_eq!(log.lock().unwrap().clone(), ["elab:v1", "elab:v2"]);
        assert!(read_all_messages(&buf).iter().any(|m| matches!(m, Message::Response { id: RequestId::Int(7), .. })));
    }

    #[test]
    fn mid_elaboration_edit_above_code_action_cancels_immediately_and_returns_empty() {
        let buf = SharedBuf::default();
        let (mut l, tx, latest, _exiting, holds) = test_loop_with_holds(&buf);
        l.file_map = FileMap::new("def a := 1\ndef b := 2\n");
        let log = Arc::new(Mutex::new(Vec::<String>::new()));

        let tx_elab = tx.clone();
        let latest_elab = latest.clone();
        let holds_elab = holds.clone();
        let tx_done = tx.clone();
        let mock = MidElabSession {
            log: log.clone(),
            on_elab: Box::new(move |v, is_cancelled, _emit, _on_cmd, poll_action, _send_response| {
                if v == 1 {
                    let ca_params = r#"{"range":{"start":{"line":1,"character":4},"end":{"line":1,"character":5}}}"#;
                    holds_elab.add(RequestId::Int(45), 1, Some(16));
                    tx_elab.send(WorkerEvent::Request {
                        id: RequestId::Int(45),
                        method: "textDocument/codeAction".into(),
                        params_json: ca_params.into(),
                    }).unwrap();
                    // Edit on line 0 (byte 9, above line 1 byte 16) invalidates the hold immediately.
                    holds_elab.record_edit(2, PendingEdit { min_byte: 9, starts_trivia: false });
                    latest_elab.store(2, Ordering::Release);
                    tx_elab.send(WorkerEvent::DidChange(DidChangeTextDocumentParams {
                        text_document: VersionedTextDocumentIdentifier { uri: "file:///Test.lean".into(), version: Some(2) },
                        content_changes: vec![TextDocumentContentChangeEvent { range: None, text: "def a := 9\ndef b := 2\n".into() }],
                    })).unwrap();
                    assert!(is_cancelled(), "edit above codeAction range must cancel v1 immediately");
                    let _ = poll_action(0);
                    return ElaborateOutcome::Cancelled { valid_end: 0, interrupted_request: None };
                } else if v == 2 {
                    tx_done.send(WorkerEvent::Exit).unwrap();
                }
                ElaborateOutcome::Done { reused_commands: 0, elaborated_commands: 1, kernel_resubmitted: 0 }
            }),
            on_dispatch: Box::new(|_, _| {}),
        };
        drop(tx);
        assert_eq!(serve_with(l, Some(mock)), 0);
        assert!(holds.is_empty(), "all codeAction holds must be released");

        let events = log.lock().unwrap().clone();
        assert_eq!(events, vec!["elab:v1", "elab:v2"]);
        let msgs = read_all_messages(&buf);
        assert!(msgs.iter().any(|m| matches!(
            m,
            Message::Response { id: RequestId::Int(45), result } if *result == json!([])
        )), "expected empty codeAction response when edit above range cancelled elaboration, got {msgs:?}");
    }

    #[test]
    fn mid_elaboration_cancelled_code_action_preempts_for_did_change() {
        let buf = SharedBuf::default();
        let (l, tx, latest, _exiting, holds) = test_loop_with_holds(&buf);
        let log = Arc::new(Mutex::new(Vec::<String>::new()));

        let tx_elab = tx.clone();
        let latest_elab = latest.clone();
        let holds_elab = holds.clone();
        let tx_done = tx.clone();
        let mock = MidElabSession {
            log: log.clone(),
            on_elab: Box::new(move |v, is_cancelled, _emit, _on_cmd, poll_action, _send_response| {
                if v == 1 {
                    holds_elab.add(RequestId::Int(50), 1, Some(8));
                    tx_elab.send(WorkerEvent::Request {
                        id: RequestId::Int(50),
                        method: "textDocument/codeAction".into(),
                        params_json: r#"{"range":{"start":{"line":0,"character":4},"end":{"line":0,"character":8}}}"#.into(),
                    }).unwrap();
                    latest_elab.store(2, Ordering::Release);
                    tx_elab.send(WorkerEvent::DidChange(DidChangeTextDocumentParams {
                        text_document: VersionedTextDocumentIdentifier { uri: "file:///Test.lean".into(), version: Some(2) },
                        content_changes: vec![TextDocumentContentChangeEvent { range: None, text: "def a := 2\n".into() }],
                    })).unwrap();
                    assert!(!is_cancelled(), "v1 stays uncancelled while codeAction 50 is active");
                    tx_elab.send(WorkerEvent::Cancel(RequestId::Int(50))).unwrap();
                    let _ = poll_action(5);
                    assert!(is_cancelled(), "cancelling codeAction 50 must immediately cancel v1 for v2");
                    return ElaborateOutcome::Cancelled { valid_end: 0, interrupted_request: None };
                } else if v == 2 {
                    tx_done.send(WorkerEvent::Exit).unwrap();
                }
                ElaborateOutcome::Done { reused_commands: 0, elaborated_commands: 1, kernel_resubmitted: 0 }
            }),
            on_dispatch: Box::new(|_, _| {}),
        };
        drop(tx);
        assert_eq!(serve_with(l, Some(mock)), 0);
        assert!(holds.is_empty(), "all codeAction holds must be released");

        let events = log.lock().unwrap().clone();
        assert_eq!(events, vec!["elab:v1", "elab:v2"]);
        let msgs = read_all_messages(&buf);
        assert!(msgs.iter().any(|m| matches!(
            m,
            Message::ResponseError { id: RequestId::Int(50), code, .. } if *code == ErrorCode::RequestCancelled as i32
        )));
    }

    #[test]
    fn mid_elaboration_post_edit_requests_stay_ordered_after_did_change() {
        let buf = SharedBuf::default();
        let (l, tx, latest, _exiting, holds) = test_loop_with_holds(&buf);
        let log = Arc::new(Mutex::new(Vec::<String>::new()));

        let tx_elab = tx.clone();
        let latest_elab = latest.clone();
        let holds_elab = holds.clone();
        let tx_done = tx.clone();
        let mock = MidElabSession {
            log: log.clone(),
            on_elab: Box::new(move |v, is_cancelled, _emit, _on_cmd, poll_action, _send_response| {
                if v == 1 {
                    // v1 codeAction, then edit to v2, then v2 codeAction, then edit to v3, then v3 hover —
                    // all arriving while v1 is still elaborating.
                    holds_elab.add(RequestId::Int(60), 1, Some(8));
                    tx_elab.send(WorkerEvent::Request {
                        id: RequestId::Int(60),
                        method: "textDocument/codeAction".into(),
                        params_json: r#"{"range":{"start":{"line":0,"character":4},"end":{"line":0,"character":8}}}"#.into(),
                    }).unwrap();
                    latest_elab.store(2, Ordering::Release);
                    tx_elab.send(WorkerEvent::DidChange(DidChangeTextDocumentParams {
                        text_document: VersionedTextDocumentIdentifier { uri: "file:///Test.lean".into(), version: Some(2) },
                        content_changes: vec![TextDocumentContentChangeEvent { range: None, text: "def a := 2\n".into() }],
                    })).unwrap();
                    holds_elab.add(RequestId::Int(61), 2, Some(8));
                    tx_elab.send(WorkerEvent::Request {
                        id: RequestId::Int(61),
                        method: "textDocument/codeAction".into(),
                        params_json: r#"{"range":{"start":{"line":0,"character":4},"end":{"line":0,"character":8}}}"#.into(),
                    }).unwrap();
                    latest_elab.store(3, Ordering::Release);
                    tx_elab.send(WorkerEvent::DidChange(DidChangeTextDocumentParams {
                        text_document: VersionedTextDocumentIdentifier { uri: "file:///Test.lean".into(), version: Some(3) },
                        content_changes: vec![TextDocumentContentChangeEvent { range: None, text: "def a := 3\n".into() }],
                    })).unwrap();
                    tx_elab.send(WorkerEvent::Request {
                        id: RequestId::Int(62),
                        method: "textDocument/hover".into(),
                        params_json: r#"{"position":{"line":0,"character":4}}"#.into(),
                    }).unwrap();
                    assert!(poll_action(4).is_none());
                    assert!(!is_cancelled());
                }
                ElaborateOutcome::Done { reused_commands: 0, elaborated_commands: 1, kernel_resubmitted: 0 }
            }),
            on_dispatch: Box::new(move |_, method| {
                if method == "textDocument/hover" {
                    tx_done.send(WorkerEvent::Exit).unwrap();
                }
            }),
        };
        drop(tx);
        assert_eq!(serve_with(l, Some(mock)), 0);
        assert!(holds.is_empty(), "all codeAction holds must be released");

        let events = log.lock().unwrap().clone();
        assert_eq!(
            events,
            vec![
                "elab:v1",
                "req:textDocument/codeAction",
                "elab:v2",
                "req:textDocument/codeAction",
                "elab:v3",
                "req:textDocument/hover",
            ]
        );
        let msgs = read_all_messages(&buf);
        for id in [60, 61, 62] {
            assert!(
                msgs.iter().any(|m| matches!(m, Message::Response { id: RequestId::Int(rid), .. } if *rid == id)),
                "expected response for request {id}, got {msgs:?}"
            );
        }
    }

    #[test]
    fn code_action_end_pos_and_earliest_edit_pos_match_bounds() {
        assert_eq!(
            code_action_end_pos(
                "textDocument/codeAction",
                &json!({"range":{"start":{"line":2,"character":4},"end":{"line":2,"character":9}},"context":{"diagnostics":[]}})
            ),
            Some(Position { line: 2, character: 9 })
        );
        assert_eq!(
            code_action_end_pos(
                "textDocument/codeAction",
                &json!({"range":{"start":{"line":0,"character":0},"end":{"line":0,"character":5}},"context":{"only":["source.organizeImports"]}})
            ),
            None
        );
        assert_eq!(
            code_action_end_pos(
                "codeAction/resolve",
                &json!({"data":{"providerName":"unknownIdentifiers","params":{"range":{"start":{"line":3,"character":1},"end":{"line":3,"character":7}}}}})
            ),
            Some(Position { line: 3, character: 7 })
        );
        assert_eq!(
            code_action_end_pos(
                "codeAction/resolve",
                &json!({"data":{"providerName":"allUnknownIdentifiers","params":{"range":{"start":{"line":0,"character":0},"end":{"line":0,"character":1}}}}})
            ),
            None
        );

        let mut fm = FileMap::new("def a := 1\ndef b := 2\n");
        let e1 = apply_changes_earliest_edit(
            &mut fm,
            &[TextDocumentContentChangeEvent { range: None, text: "def a := 1\ndef b := 9\n".into() }],
        );
        assert_eq!(e1, Some(PendingEdit { min_byte: 20, starts_trivia: false }));
        let e2 = apply_changes_earliest_edit(
            &mut fm,
            &[TextDocumentContentChangeEvent {
                range: Some(Range { start: Position { line: 0, character: 9 }, end: Position { line: 0, character: 10 } }),
                text: "7".into(),
            }],
        );
        assert_eq!(e2, Some(PendingEdit { min_byte: 9, starts_trivia: false }));
        assert_eq!(fm.text(), "def a := 7\ndef b := 9\n");
    }

    #[test]
    fn command_boundary_rules_cancel_same_command_edit_and_preserve_unchanged_end_pos() {
        // 1. Edit after codeAction range but inside the same command (`def a := foo + bar\n`,
        //    codeAction on `foo` [9..12], edit on `bar` at byte 15, command [0..18, 19)):
        //    (a) when edit arrives before command parses, `enter_command` cancels immediately.
        let holds = CodeActionHolds::default();
        holds.add(RequestId::Int(70), 1, Some(12));
        holds.record_edit(2, PendingEdit { min_byte: 15, starts_trivia: false });
        assert!(holds.holds_version(1), "before command bounds are known, hold waits for parser");
        assert!(!holds.enter_command(1, 18, 19), "edit inside the same command must drop the hold before elaboration");
        assert!(holds.is_empty());

        //    (b) when edit arrives mid-elaboration of the command, `record_edit` cancels immediately.
        holds.add(RequestId::Int(71), 1, Some(12));
        assert!(holds.enter_command(1, 18, 19));
        holds.record_edit(2, PendingEdit { min_byte: 15, starts_trivia: false });
        assert!(!holds.holds_version(1), "edit inside the active command must drop the hold immediately");
        holds.clear_active_command();

        // 2. Edit starting exactly at `end_byte` when the command ends in whitespace (`token_end < raw_end`)
        //    and the edit edits the next command (`!starts_trivia`): hold is preserved.
        holds.add(RequestId::Int(72), 1, Some(19));
        holds.record_edit(2, PendingEdit { min_byte: 19, starts_trivia: false });
        assert!(holds.holds_version(1), "edit at exact end_byte of next command must keep hold");
        assert!(holds.enter_command(1, 18, 19), "unchanged command ending at 19 must keep hold");
        holds.clear_active_command();
        holds.remove(&RequestId::Int(72));

        // 3. Edit at exact `end_byte` with no trailing whitespace (EOF) or with leading trivia
        //    invalidates the command.
        holds.add(RequestId::Int(73), 1, Some(18));
        holds.record_edit(2, PendingEdit { min_byte: 18, starts_trivia: false });
        assert!(!holds.enter_command(1, 18, 18), "edit at token_end == raw_end must invalidate command");
        holds.clear_active_command();

        holds.add(RequestId::Int(74), 1, Some(19));
        holds.record_edit(2, PendingEdit { min_byte: 19, starts_trivia: true });
        assert!(!holds.holds_version(1), "trivia edit at exact end_byte must invalidate hold");
    }

    #[test]
    fn interrupted_coop_request_answers_cancel_ahead_of_deferred_did_change() {
        let buf = SharedBuf::default();
        let (mut l, tx, latest, _exiting, holds) = test_loop_with_holds(&buf);
        l.file_map = FileMap::new("def a := 1\ndef b := 2\n");
        let log = Arc::new(Mutex::new(Vec::<String>::new()));

        let tx_elab = tx.clone();
        let latest_elab = latest.clone();
        let holds_elab = holds.clone();
        let tx_done = tx.clone();
        let mock = MidElabSession {
            log: log.clone(),
            on_elab: Box::new(move |v, _is_cancelled, _emit, _on_cmd, poll_action, _send_response| {
                if v == 1 {
                    let ca_params = r#"{"range":{"start":{"line":0,"character":4},"end":{"line":0,"character":5}}}"#;
                    holds_elab.add(RequestId::Int(80), 1, Some(5));
                    tx_elab.send(WorkerEvent::Request {
                        id: RequestId::Int(80),
                        method: "textDocument/codeAction".into(),
                        params_json: ca_params.into(),
                    }).unwrap();
                    latest_elab.store(2, Ordering::Release);
                    tx_elab.send(WorkerEvent::DidChange(DidChangeTextDocumentParams {
                        text_document: VersionedTextDocumentIdentifier { uri: "file:///Test.lean".into(), version: Some(2) },
                        content_changes: vec![TextDocumentContentChangeEvent { range: None, text: "def a := 1\ndef b := 9\n".into() }],
                    })).unwrap();
                    // Take request 80 cooperatively (leaving DidChange(v2) in deferred_events).
                    let req = match poll_action(11) {
                        Some(CooperativeAction::Request { id, method, params_json }) => (id, method, params_json),
                        _ => panic!("expected cooperative request 80"),
                    };
                    // Cancel arrives mid-drain (after DidChange is already deferred).
                    holds_elab.remove(&RequestId::Int(80));
                    tx_elab.send(WorkerEvent::Cancel(RequestId::Int(80))).unwrap();
                    return ElaborateOutcome::Cancelled {
                        valid_end: 0,
                        interrupted_request: Some(req),
                    };
                } else if v == 2 {
                    tx_done.send(WorkerEvent::Exit).unwrap();
                }
                ElaborateOutcome::Done { reused_commands: 0, elaborated_commands: 1, kernel_resubmitted: 0 }
            }),
            on_dispatch: Box::new(|_, _| {}),
        };
        drop(tx);
        assert_eq!(serve_with(l, Some(mock)), 0);
        assert!(holds.is_empty());

        let msgs = read_all_messages(&buf);
        assert!(
            msgs.iter().any(|m| matches!(
                m,
                Message::ResponseError { id: RequestId::Int(80), code, .. }
                    if *code == ErrorCode::RequestCancelled as i32
            )),
            "expected RequestCancelled for interrupted codeAction 80, got {msgs:?}"
        );
    }

    #[test]
    fn viewport_and_cursor_request_ready_at() {
        let fm = FileMap::new("def a := 1\ndef b := 2\n");
        let now = Instant::now();
        let sched = InlayHintSchedule::default();

        // documentHighlight: ready once cursor byte < elaborated_end
        let hl_top = json!({"position": {"line": 0, "character": 4}}).to_string();
        let hl_bot = json!({"position": {"line": 1, "character": 4}}).to_string();
        assert!(request_ready_at("textDocument/documentHighlight", &hl_top, &fm, 11, now, now, sched));
        assert!(!request_ready_at("textDocument/documentHighlight", &hl_bot, &fm, 11, now, now, sched));

        // semanticTokens/range: ready once range.end <= elaborated_end
        let sr_top = json!({"range": {"start": {"line": 0, "character": 0}, "end": {"line": 1, "character": 0}}}).to_string();
        let sr_bot = json!({"range": {"start": {"line": 0, "character": 0}, "end": {"line": 2, "character": 0}}}).to_string();
        assert!(request_ready_at("textDocument/semanticTokens/range", &sr_top, &fm, 11, now, now, sched));
        assert!(!request_ready_at("textDocument/semanticTokens/range", &sr_bot, &fm, 11, now, now, sched));

        // codeAction & codeAction/resolve
        let ca_top = json!({"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 5}}, "context": {"diagnostics": []}}).to_string();
        let ca_org = json!({"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 5}}, "context": {"diagnostics": [], "only": ["source.organizeImports"]}}).to_string();
        assert!(request_ready_at("textDocument/codeAction", &ca_top, &fm, 11, now, now, sched));
        assert!(!request_ready_at("textDocument/codeAction", &ca_org, &fm, 11, now, now, sched));
        let ca_res_imm = json!({"title": "Import", "data": {"providerName": "unknownIdentifiers", "params": {"range": {"start": {"line": 1, "character": 0}, "end": {"line": 1, "character": 5}}}}}).to_string();
        assert!(request_ready_at("codeAction/resolve", &ca_res_imm, &fm, 0, now, now, sched));

        // completionItem/resolve
        let comp_no_data = json!({"label": "foo"}).to_string();
        let comp_top = json!({"label": "a", "data": {"pos": {"line": 0, "character": 4}, "id": "a", "cPos": 4}}).to_string();
        let comp_bot = json!({"label": "b", "data": {"pos": {"line": 1, "character": 4}, "id": "b", "cPos": 15}}).to_string();
        assert!(request_ready_at("completionItem/resolve", &comp_no_data, &fm, 0, now, now, sched));
        assert!(request_ready_at("completionItem/resolve", &comp_top, &fm, 11, now, now, sched));
        assert!(!request_ready_at("completionItem/resolve", &comp_bot, &fm, 11, now, now, sched));

        // semanticTokens/full: waits 3s during elaboration, then serves finished prefix
        assert!(!request_ready_at("textDocument/semanticTokens/full", "{}", &fm, 11, now, now + Duration::from_millis(2999), sched));
        assert!(request_ready_at("textDocument/semanticTokens/full", "{}", &fm, 11, now, now + Duration::from_millis(3000), sched));

        // inlayHint: immediate on initial open and first_after_edit, delayed 3s after normal edit
        assert!(request_ready_at("textDocument/inlayHint", "{}", &fm, 11, now, now, sched));
        let after_edit = InlayHintSchedule { first_after_edit: true, delay_until: Some(now + INLAY_HINT_EDIT_DELAY) };
        assert!(request_ready_at("textDocument/inlayHint", "{}", &fm, 11, now, now, after_edit));
        let waiting_delay = InlayHintSchedule { first_after_edit: false, delay_until: Some(now + INLAY_HINT_EDIT_DELAY) };
        assert!(!request_ready_at("textDocument/inlayHint", "{}", &fm, 11, now, now + Duration::from_millis(2999), waiting_delay));
        assert!(request_ready_at("textDocument/inlayHint", "{}", &fm, 11, now, now + Duration::from_millis(3000), waiting_delay));

        // Whole-file requests still wait for completion
        assert!(!request_ready_at("textDocument/documentSymbol", "{}", &fm, 11, now, now + Duration::from_secs(10), sched));
        assert!(!request_ready_at("textDocument/foldingRange", "{}", &fm, 11, now, now + Duration::from_secs(10), sched));
    }

    #[test]
    fn partial_refresh_tracker_respects_in_flight_completion_and_cap() {
        let t0 = Instant::now();
        let mut tr = PartialRefreshTracker::new(t0);
        // Nothing due immediately at t0.
        assert!(tr.take_due_refreshes(t0).is_empty());

        // Queueing inlayHint suppresses refresh while in flight.
        tr.on_request_queued("textDocument/inlayHint");
        assert!(tr.take_due_refreshes(t0 + Duration::from_millis(600)).is_empty());

        // Incomplete response arms refresh after 500ms.
        let t1 = t0 + Duration::from_millis(700);
        tr.on_response_sent("textDocument/inlayHint", false, t1);
        assert!(tr.take_due_refreshes(t1 + Duration::from_millis(499)).is_empty());
        let due = tr.take_due_refreshes(t1 + Duration::from_millis(500));
        assert!(due.iter().any(|(_, m)| *m == "workspace/inlayHint/refresh"), "got {due:?}");

        // Complete response clears pending refresh.
        tr.on_request_queued("textDocument/inlayHint");
        tr.on_response_sent("textDocument/inlayHint", true, t1 + Duration::from_millis(600));
        assert!(tr
            .take_due_refreshes(t1 + Duration::from_millis(1200))
            .iter()
            .all(|(_, m)| *m != "workspace/inlayHint/refresh"));

        // Successive refreshes cap at MAX_REFRESH_ATTEMPTS.
        let mut t = t1 + Duration::from_secs(5);
        tr.on_request_queued("textDocument/semanticTokens/full");
        tr.on_response_sent("textDocument/semanticTokens/full", false, t);
        let mut count = 0u32;
        for _ in 0..15 {
            t += SEMANTIC_TOKENS_REFRESH_INTERVAL;
            count += tr
                .take_due_refreshes(t)
                .iter()
                .filter(|(_, m)| *m == "workspace/semanticTokens/refresh")
                .count() as u32;
        }
        assert_eq!(count, MAX_REFRESH_ATTEMPTS);
    }

    #[test]
    fn mid_elab_dispatches_viewport_requests_and_did_change_answers_partial_tokens_and_inlay_hints() {
        let buf = SharedBuf::default();
        let (mut l, tx, latest, _exiting, _holds) = test_loop_with_holds(&buf);
        l.file_map = FileMap::new("def a := 1\ndef b := 2\n");
        let log = Arc::new(Mutex::new(Vec::<String>::new()));

        let tx_elab = tx.clone();
        let latest_elab = latest.clone();
        let log_elab = log.clone();
        let tx_done = tx.clone();
        let mock = MidElabSession {
            log: log.clone(),
            on_elab: Box::new(move |v, _is_cancelled, _emit, _on_cmd, poll_action, send_response| {
                log_elab.lock().unwrap().push(format!("elab:v{v}"));
                if v == 1 {
                    let top_pos = json!({"position": {"line": 0, "character": 4}}).to_string();
                    let top_range = json!({"range": {"start": {"line": 0, "character": 0}, "end": {"line": 1, "character": 0}}}).to_string();
                    let top_ca = json!({"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 5}}, "context": {"diagnostics": []}}).to_string();
                    let comp_res = json!({"label": "a", "data": {"pos": {"line": 0, "character": 4}, "id": "a", "cPos": 4}}).to_string();
                    for (id, method, params_json) in [
                        (101, "textDocument/documentHighlight", top_pos.clone()),
                        (102, "textDocument/semanticTokens/range", top_range.clone()),
                        (103, "textDocument/codeAction", top_ca),
                        (104, "textDocument/inlayHint", top_range),
                        (105, "textDocument/hover", top_pos),
                        (106, "completionItem/resolve", comp_res),
                    ] {
                        tx_elab.send(WorkerEvent::Request {
                            id: RequestId::Int(id),
                            method: method.into(),
                            params_json,
                        }).unwrap();
                    }
                    // Drain all 6 cooperatively at `elaborated_end = 11` (line 0 done, line 1 pending).
                    while let Some(CooperativeAction::Request { id, method, .. }) = poll_action(11) {
                        log_elab.lock().unwrap().push(format!("coop:{method}"));
                        let resp = if method == "textDocument/inlayHint" {
                            json!({"ok": [], "isComplete": false}).to_string()
                        } else {
                            json!({"ok": method}).to_string()
                        };
                        send_response(id, Ok(resp));
                    }
                    // Now queue semanticTokens/full and inlayHint, followed by didChange(v2):
                    // both return partial pre-edit results (not ContentModified) and arm their
                    // respective refresh requests.
                    tx_elab.send(WorkerEvent::Request {
                        id: RequestId::Int(107),
                        method: "textDocument/semanticTokens/full".into(),
                        params_json: "{}".into(),
                    }).unwrap();
                    tx_elab.send(WorkerEvent::Request {
                        id: RequestId::Int(108),
                        method: "textDocument/inlayHint".into(),
                        params_json: "{}".into(),
                    }).unwrap();
                    latest_elab.store(2, Ordering::Release);
                    tx_elab.send(WorkerEvent::DidChange(DidChangeTextDocumentParams {
                        text_document: VersionedTextDocumentIdentifier { uri: "file:///Test.lean".into(), version: Some(2) },
                        content_changes: vec![TextDocumentContentChangeEvent { range: None, text: "def a := 1\ndef b := 9\n".into() }],
                    })).unwrap();
                    // First inlayHint after edit must answer immediately during v2 elaboration.
                    tx_elab.send(WorkerEvent::Request {
                        id: RequestId::Int(109),
                        method: "textDocument/inlayHint".into(),
                        params_json: "{}".into(),
                    }).unwrap();
                    return ElaborateOutcome::Cancelled { valid_end: 11, interrupted_request: None };
                } else if v == 2 {
                    while let Some(CooperativeAction::Request { id, method, .. }) = poll_action(11) {
                        log_elab.lock().unwrap().push(format!("coop_v2:{method}"));
                        send_response(id, Ok(json!({"ok": ["shifted"], "isComplete": false}).to_string()));
                    }
                    tx_done.send(WorkerEvent::Exit).unwrap();
                }
                ElaborateOutcome::Done { reused_commands: 0, elaborated_commands: 1, kernel_resubmitted: 0 }
            }),
            on_dispatch: Box::new(|_, _| {}),
        };
        drop(tx);
        assert_eq!(serve_with(l, Some(mock)), 0);

        let events = log.lock().unwrap().clone();
        // Interactive hover and completionItem/resolve preempted viewport requests mid-elaboration.
        let i_hover = events.iter().position(|e| e == "coop:textDocument/hover").unwrap();
        let i_comp = events.iter().position(|e| e == "coop:completionItem/resolve").unwrap();
        let i_hl = events.iter().position(|e| e == "coop:textDocument/documentHighlight").unwrap();
        let i_sr = events.iter().position(|e| e == "coop:textDocument/semanticTokens/range").unwrap();
        let i_ca = events.iter().position(|e| e == "coop:textDocument/codeAction").unwrap();
        let i_ih = events.iter().position(|e| e == "coop:textDocument/inlayHint").unwrap();
        assert!(i_hover < i_hl && i_comp < i_hl, "interactive requests must run first: {events:?}");
        assert!(i_sr > 0 && i_ca > 0 && i_ih > 0, "all viewport requests must run cooperatively: {events:?}");
        assert!(
            events.iter().any(|e| e == "coop_v2:textDocument/inlayHint"),
            "first inlayHint after didChange must dispatch immediately: {events:?}"
        );

        let msgs = read_all_messages(&buf);
        for id in [101, 102, 103, 104, 105, 106, 107, 108, 109] {
            assert!(
                msgs.iter().any(|m| matches!(m, Message::Response { id: RequestId::Int(rid), .. } if *rid == id)),
                "expected ok response (not ContentModified) for request {id}, got {msgs:?}"
            );
        }
    }
}
