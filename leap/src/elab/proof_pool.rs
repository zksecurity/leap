//! Production parallel proof worker pool for intra-module async theorem proofs and stateless frontend linters.
#![forbid(unsafe_code)]
use super::Elab;
use super::branch_result::{BranchAuxDecl, BranchTransientHeader, ModulePrefix, ProofEquations};
use super::branch_scope::BranchNativeScope;
use super::decl::{AsyncProofCommit, DeclBodyInputs, DeclKind, Elaborated, PreDefGroup};
use super::info_tree::{Context, Info, Tree};
use super::lean_meta::{self, BranchInfoTrees, BranchScopeOptions, ProofInfoAssignments, ProofRuntime};
use super::proof_signature::{BranchProofSignature, ProofStepCapture, ProofStepLog};
use super::proof_worker::{ProofGroup, ProofPool};
use crate::branch_terms::{BranchSyntax, BranchTerms, TermRoots};

pub(crate) const MIN_MODULE_BYTES: usize = 4096;

type PublishedMemo = lean_rt::obj::PublishedObj<lean_rt::view::StRef<lean_rt::obj::Any>>;

/// Lean gives all imported constants the same realization context. The
/// environment and options belong to their runtime. The memo, including
/// promises for values still being computed, belongs to the whole module.
#[derive(Clone, Default)]
pub(crate) struct ImportRealizations(Arc<Mutex<Option<PublishedMemo>>>);

impl ImportRealizations {
    pub(super) fn memo(&self, empty: lean_rt::obj::Obj) -> Result<lean_rt::obj::Obj, String> {
        let mut slot = self.0.lock().expect("import realization map");
        if slot.is_none() {
            *slot = Some(lean_rt::obj::PublishedObj::pure_ref(empty)?);
        }
        Ok(slot.as_ref().expect("initialized import realization map").to_obj().erase())
    }
}

/// Fixed deterministic sliding window of pending proofs between barriers.
/// Only the oldest entry at a fixed boundary can commit. Readiness
/// never decides which declarations a later command sees.
pub(crate) const COMMIT_WINDOW: usize = 32;

/// Only constants published by the elaborator cross the branch boundary.
/// Their realization keys allow a later synchronous request to promote a
/// proof-local realization to the command branch's public view.
struct ProofRealization {
    name: u32,
    owner: Option<u32>,
    branch_only: bool,
    private: bool,
    memo: Option<(Vec<u32>, Vec<(bool, serde_json::Value)>)>,
}

struct BranchCompileGroup {
    names: Vec<u32>,
    reference: BranchSyntax,
    errors: super::CompileErrors,
}

struct RealizationEffects {
    realizations: Vec<ProofRealization>,
    names: BranchTerms,
    inline_marks: Vec<(u32, u8, bool)>,
    implemented_by: Vec<(u32, u32)>,
    compile_groups: Vec<BranchCompileGroup>,
    records_bytes: Vec<u8>,
    pending_start: usize,
    auxiliary_start: usize,
}
use crate::core::Core as _;
use crate::env::{Const, Store};
use crate::kernel::worker::CheckLimit;
use crate::expr::Expr;
use crate::meta::{Ex, Meta as NativeMeta, ProofModuleBase, R};
use crate::modules::Exported;
use crate::name::Name;
use crate::syntax::Syntax;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;
use std::sync::mpsc::{Receiver, Sender, TryRecvError, channel};
use std::sync::{Arc, Mutex};

/// Proof trees can reference private matchers and realizations created by
/// the body. The command commit and its linter share their portable terms.
struct ProofDeclarations {
    aux_decls: Vec<BranchAuxDecl>,
    equations: Option<Arc<ProofEquations>>,
    realized_consts: Option<(Vec<u8>, Vec<Exported>)>,
}

impl ProofDeclarations {
    fn realizations<'a>(&'a self, st: &mut Store) -> impl Iterator<Item = (Const, Exported)> + use<'a> {
        let (cs, exports) = if let Some((bytes, exports)) = &self.realized_consts {
            let (next, cs) = crate::ingest::read_module(std::mem::replace(st, Store::empty()), bytes);
            *st = next;
            (cs, exports.as_slice())
        } else {
            (Vec::new(), &[][..])
        };
        cs.into_iter().zip(exports.iter().copied())
    }

    fn install_for_lint(&self, e: &mut Elab<NativeMeta>) {
        for (c, export) in self.realizations(&mut e.m.st) {
            if !e.m.contains_kernel(c.name) {
                e.m.add_aux(c, export);
            }
        }
        for decl in &self.aux_decls {
            let (d, _, _) = decl.replay(&mut e.m.st);
            if !e.m.contains_kernel(d.name) {
                e.install_queued_aux(&d);
            }
        }
        if let Some(eq) = &self.equations { eq.install(e); }
    }
}

/// Logs and trees may both refer to the same runtime-local objects.
/// Preserve them together until the command chooses its linter.
pub(super) struct LocalLintContext {
    epoch: usize,
    references: Vec<LintReference>,
    trees: Vec<super::info_tree::LeanTree>,
    messages: Option<lean_meta::LeanMessageLog>,
}

struct TransferredContext {
    trees: Option<BranchInfoTrees>,
    messages: Option<lean_meta::BranchMessageLog>,
}

impl LocalLintContext {
    fn transfer(&self, e: &mut Elab<NativeMeta>) -> Result<TransferredContext, String> {
        let messages = lean_meta::BranchMessageLog::capture(e, self.messages.as_ref())?;
        let trees = if self.trees.is_empty() { None } else {
            Some(e.lean_meta_transfer_proof_info(&self.trees)?)
        };
        Ok(TransferredContext { trees, messages })
    }
}

impl TransferredContext {
    fn replay(self, e: &mut Elab<NativeMeta>, epoch: usize, proofs: &mut ProofInfoAssignments) -> Result<(), String> {
        if let Some(log) = self.messages { log.replay(e)?; }
        if let Some(trees) = self.trees {
            let body = e.lean_meta_replay_branch_info(&trees, &ProofInfoAssignments::default())?;
            proofs.insert(epoch, body)?;
        }
        Ok(())
    }
}

enum ProofContext {
    OnProducer,
    Transferred(TransferredContext),
}

struct ProofInfo {
    epoch: usize,
    context: ProofContext,
    declarations: Arc<ProofDeclarations>,
}

struct ProofCommitPacket {
    aux_before: Result<usize, String>,
    references: Vec<(crate::expr::syntax_value::SyntaxName, crate::syntax::Info)>,
    declarations: Arc<ProofDeclarations>,
    realization_effects: Option<RealizationEffects>,
    rendered_errors: Vec<String>,
    messages: Vec<String>,
}

struct PendingProof {
    decl_name: Name,
    body: crate::env::proof::ProofValue,
    reference: Syntax,
    private_proof: bool,
    check_limit: crate::kernel::worker::CheckLimit,
    record_revision: usize,
    record_position: usize,
    record_index: usize,
    cmd_id: usize,
    receiver: Receiver<Result<ProofCommitPacket, String>>,
    lint: Option<LintSubmission>,
}

/// A declaration publishes direct effects (including lifted declaration
/// ranges), then pending entries, then auxiliary registrations. Each list
/// starts with the statement's entries and continues with the proof's.
/// The command and its worker can finish in either order.
#[derive(Default)]
struct ProofRecordMove {
    fork: usize,
    end: usize,
    header: [usize; 3],
    body: [usize; 3],
}

impl ProofRecordMove {
    fn apply<T>(self, records: &mut [T]) {
        let count = self.body.iter().sum::<usize>();
        if count == 0 { return; }
        // Move the entire proof before the command, then interleave its
        // statement. Later commands stay in their original relative order.
        records[self.fork..self.end].rotate_right(count);
        let mut start = self.fork;
        let mut end = start + count;
        for (prefix, body) in self.header.into_iter().zip(self.body) {
            end += prefix;
            records[start..end].rotate_right(prefix);
            start += prefix + body;
        }
    }
}

struct LintJobPacket {
    target_step: usize,
    step_log: ProofStepLog,
    transient: BranchTransientHeader,
    native_scope: BranchNativeScope,
    options: BranchScopeOptions,
    stx: BranchSyntax,
    header_info: Option<BranchInfoTrees>,
    header_messages: Option<lean_meta::BranchMessageLog>,
    proof_infos: Vec<Receiver<Result<ProofInfo, String>>>,
    checks: Receiver<LintChecks>,
}

/// The kernel snapshot tasks of this command only. The driver reports the diagnostics,
/// but Lean's runLintersAsync also inherits them after the proof's own messages.
struct LintChecks {
    log: crate::kernel::worker::CheckLog,
    references: Vec<LintReference>,
}

type LintReference = (crate::kernel::worker::WireName, crate::syntax::Info);

/// The command has given its linter the header and proof trees. Only the
/// check for this command's declarations is still outstanding.
struct LintSubmission {
    references: Vec<LintReference>,
    reply: Sender<LintChecks>,
}

impl LintSubmission {
    fn submit(self, e: &mut Elab<NativeMeta>) -> Result<(), String> {
        let checks = LintChecks::submit(e, self.references)?;
        let _ = self.reply.send(checks);
        Ok(())
    }
}

impl LintChecks {
    fn references(e: &Elab<NativeMeta>) -> Vec<LintReference> {
        e.effects.consts.iter().filter(|c| !e.suppressed_decls.contains(&c.name)).map(|c| {
            let at = e.decl_refs.get(&c.name).unwrap_or_else(|| e.get_ref());
            (crate::kernel::worker::wire_name(&e.m.st.names, c.name), at.synth_info())
        }).collect()
    }

    fn submit(e: &mut Elab<NativeMeta>, references: Vec<LintReference>) -> Result<Self, String> {
        // The next proof owns its slot in the kernel queue until its
        // auxiliaries and realizations have been placed around the theorem.
        e.m.submit_kernel_prefix(&e.pending_proof_names, None)?;
        let log = e.m.kernel.as_mut().ok_or("no kernel for the proof's linter")?.observe_checks()?;
        Ok(Self { log, references })
    }

    fn inherit(self, e: &mut Elab<NativeMeta>) -> R<()> {
        let refusals = self.log.read().map_err(Ex::error)?;
        if refusals.is_empty() { return Ok(()); }
        let outer = std::mem::take(&mut e.messages);
        let result: R<()> = (|| {
            for r in refusals {
                let Some((_, span)) = self.references.iter().find(|(name, _)| *name == r.name) else { continue };
                let reference = Syntax::ident(r.name(&mut e.m.st)).quoted_at(*span);
                e.log_kernel_error(&reference, &r)?;
            }
            Ok(())
        })();
        let log = std::mem::replace(&mut e.messages, outer);
        result?;
        if let Some(log) = log.lean { log.inherit_for_lint(e).map_err(Ex::error)?; }
        Ok(())
    }
}

struct LintResultPacket {
    entries: Vec<lean_rt::obj::PublishedObj>,
    errors: Vec<String>,
    messages: Vec<String>,
}

struct PendingLint {
    cmd_id: usize,
    receiver: Receiver<Result<LintResultPacket, String>>,
}

/// A worker awaiting a task published by the command can itself supply
/// that task's input. Service the owner while waiting for this specific
/// reply, then block on the channel once the scheduler has nothing to do.
fn wait_for_worker<T>(
    e: &mut Elab<NativeMeta>, receiver: &Receiver<Result<T, String>>, kind: &str,
) -> Result<T, String> {
    let disconnected = || format!("{kind} worker exited unexpectedly");
    let received = lean_meta::with_proof_runtime(e, |rt| {
        lean_rt::tasks::run_published(rt, || match receiver.try_recv() {
            Ok(reply) => Some(reply),
            Err(TryRecvError::Disconnected) => Some(Err(disconnected())),
            Err(TryRecvError::Empty) => None,
        })
    }).transpose().map_err(|lean_rt::interp::Trap(reason)| reason)?.flatten();
    match received {
        Some(reply) => reply,
        None => receiver.recv().map_err(|_| disconnected())?,
    }
}

/// Ordered per-command message and error buckets so async proofs and async linters emit diagnostics
/// in exact source order at end of file.
#[derive(Default)]
struct CommandBucket {
    main_messages: Vec<String>,
    proof_messages: Vec<String>,
    kernel_messages: Vec<String>,
    lint_messages: Vec<String>,
    lint_index: usize,
    errors: Vec<String>,
    cmd_index: usize,
    cmd_line: usize,
    cmd_kind: Option<String>,
}

/// Kernel replies can arrive after the producer or after the pool has
/// closed. Each declaration belongs to its command's snapshot regardless
/// of the batch that sends it to the kernel.
#[derive(Default)]
pub(super) struct OrderedMessages {
    buckets: Vec<CommandBucket>,
    owners: FxHashMap<Name, usize>,
}

impl OrderedMessages {
    pub(super) fn kernel_messages(&mut self, name: Name) -> Option<&mut Vec<String>> {
        let id = *self.owners.get(&name)?;
        Some(&mut self.buckets.get_mut(id)?.kernel_messages)
    }

    pub(super) fn into_lines(self) -> Vec<String> {
        let mut lines = Vec::new();
        for b in self.buckets {
            lines.extend(b.main_messages);
            lines.extend(b.proof_messages);
            lines.extend(b.kernel_messages);
            lines.extend(b.lint_messages);
        }
        lines
    }
}

/// Error returned when a deferred async proof or async linter produced diagnostics.
pub(crate) struct DeferredCommandError {
    pub command: usize,
    pub line: usize,
    pub kind: Option<String>,
    pub reason: String,
}

/// Per-module production parallel proof and stateless frontend linter worker session.
pub(crate) struct ProofPoolSession {
    base: ProofModuleBase,
    rec_eqn_infos: im::HashMap<Name, Arc<super::predef::fun_ind::RecEqnInfo>>,
    project_options: Vec<(String, String)>,
    module_name: String,
    is_module: bool,
    file_name: String,
    file_text: std::sync::Arc<str>,
    settings: Option<String>,
    max_workers: usize,
    step_log: ProofStepLog,
    capture: ProofStepCapture,
    enabled_in_command: bool,
    captured_runtime: Option<ProofRuntime>,
    step_log_pruned: usize,
    pending_proofs: VecDeque<PendingProof>,
    /// Worker snapshots consume an append-only record log. Only the
    /// final export interleaves a declaration's statement and proof.
    record_moves: Vec<ProofRecordMove>,
    /// Statement entries still in the pending queue at the fork.
    header_records: Option<(Name, usize)>,
    /// Owned by this command's linter, even when an attribute has already
    /// demanded its proof and joined the proof result.
    producers: ProofGroup,
    /// A notification means that this proof's next job is its own linter.
    /// Drop it before closing the pool or receiving trees synchronously.
    /// Keep this field before `pool` so unwinding also releases the producer before joining it.
    local_lint: Option<Sender<()>>,
    command_infos: Vec<Receiver<Result<ProofInfo, String>>>,
    pending_lints: VecDeque<PendingLint>,
    pool: Option<ProofPool>,
    pub(super) messages: OrderedMessages,
    deferred_driver_patches: Vec<(Name, Const, Vec<Name>, Vec<Const>, Vec<Const>)>,
    // Keep joined proof work separate from the current declaration's
    // compiler queue, whose clique offsets must remain valid.
    compile_queue: Vec<super::CompileGroup>,
    inline_marks: Vec<(Name, u8, bool)>,
    implemented_by: Vec<(Name, Name)>,
    current_cmd_id: usize,
    /// Earlier commands can be installed only before this command starts
    /// elaborating or when it returns to the driver.
    expanding: bool,
    async_linter: bool,
    /// Proof results received from workers during this module.
    pub(crate) worker_proofs: usize,
    next_worker_epoch: usize,
    inline_theorems: usize,
    activated: bool,
}

impl ProofPoolSession {
    pub(crate) fn configured_workers() -> usize {
        let cpus = std::thread::available_parallelism().map_or(4, |n| n.get());
        cpus.saturating_sub(2).clamp(1, 3)
    }

    pub(crate) fn prepare(
        e: &mut Elab<NativeMeta>,
        module_name: &str,
        is_module: bool,
        file: &std::path::Path,
        text: &str,
        settings: Option<&str>,
    ) -> Option<Self> {
        let max_workers = Self::configured_workers();
        if text.len() < MIN_MODULE_BYTES {
            return None;
        }
        e.m.st.ex.rewind();
        e.m.st.lv.rewind();
        let base = e.m.snapshot_for_proof_worker();
        e.m.info.proof_simp = Some(Default::default());
        Some(Self {
            base,
            rec_eqn_infos: e.rec_eqn_infos.clone(),
            project_options: e.project_options.clone(),
            module_name: module_name.to_owned(),
            is_module,
            file_name: file.to_string_lossy().into_owned(),
            file_text: std::sync::Arc::from(text),
            settings: settings.map(str::to_owned),
            max_workers,
            step_log: Arc::new(Mutex::new(Vec::new())),
            capture: ProofStepCapture::new(e.m.st.names.len()),
            enabled_in_command: false,
            captured_runtime: None,
            step_log_pruned: 0,
            pool: None,
            pending_proofs: VecDeque::new(),
            record_moves: Vec::new(),
            header_records: None,
            producers: ProofGroup::default(),
            local_lint: None,
            command_infos: Vec::new(),
            pending_lints: VecDeque::new(),
            messages: OrderedMessages::default(),
            deferred_driver_patches: Vec::new(),
            compile_queue: Vec::new(),
            inline_marks: Vec::new(),
            implemented_by: Vec::new(),
            current_cmd_id: 0,
            expanding: false,
            async_linter: false,
            worker_proofs: 0,
            next_worker_epoch: 1 << 26,
            inline_theorems: 0,
            activated: false,
        })
    }

    pub(super) fn note_realization(&mut self, n: Name, prefix: ModulePrefix, context: Result<lean_meta::ProofRealization, String>) {
        self.enabled_in_command = true;
        self.capture.note_realization(n, prefix, context);
    }

    pub(super) fn record_inline_theorem(&mut self) {
        self.inline_theorems += 1;
        // The same signatures must run on workers regardless of machine load.
        if self.inline_theorems >= 4 {
            self.activated = true;
        }
    }

    pub(crate) fn begin_command(&mut self, cmd_index: usize, cmd_line: usize, cmd_kind: Option<String>, async_linter: bool) {
        self.expanding = !self.pending_proofs.is_empty();
        self.async_linter = async_linter;
        self.enabled_in_command = false;
        self.current_cmd_id = self.messages.buckets.len();
        self.messages.buckets.push(CommandBucket {
            cmd_index,
            cmd_line,
            cmd_kind,
            ..Default::default()
        });
    }

    /// The pending queue at the fork is the first part of the entries
    /// flushed by the declaration, before the statement's auxiliaries.
    pub(super) fn publish_header(&mut self, name: Name, before: usize, after: usize) {
        if let Some((decl, pending)) = self.header_records && decl == name {
            let cuts = &mut self.record_moves.last_mut().expect("a dispatched proof").header;
            cuts[1] = before + pending;
            cuts[2] = after;
        }
    }

    pub(super) fn finish_header(&mut self, retained: impl Fn(usize) -> usize) {
        if self.header_records.take().is_some() {
            // Resolve the three cuts against the command's exported layers.
            let order = self.record_moves.last_mut().expect("a dispatched proof");
            let [direct, pending, aux] = order.header.map(retained);
            order.header = [direct, pending - direct, aux - pending];
        }
    }

    pub(super) fn note_added(&mut self, name: Name) {
        self.messages.owners.insert(name, self.current_cmd_id);
    }

    pub(super) fn record_command_messages(&mut self, slot: usize, messages: Vec<String>) {
        self.messages.buckets[slot].main_messages.extend(messages);
    }

    pub(crate) fn record_sync_command_messages(&mut self, messages: Vec<String>) -> usize {
        self.record_command_messages(self.current_cmd_id, messages);
        self.current_cmd_id
    }

    /// A synchronous linter can consume a previously dispatched proof.
    /// Its output follows the proof task's messages, as in runLintersAsync.
    pub(crate) fn record_sync_lint_messages(&mut self, messages: Vec<String>) {
        self.messages.buckets[self.current_cmd_id].lint_messages.extend(messages);
    }

    /// Only the current command's producer has trees for its linter.
    pub(crate) fn has_proof_info(&self) -> bool {
        !self.command_infos.is_empty()
    }

    /// One proof can still be waiting for its linter's kernel reply.
    /// Once the next body has started, that linter must be free to
    /// resolve its inputs before another command can demand the body.
    /// A pool with one worker also has to free the next worker slot.
    pub(crate) fn proof_window(&self) -> usize { usize::from(self.max_workers > 1) }

    fn ensure_worker_capacity(&mut self, e: &mut Elab<NativeMeta>) -> Result<&mut ProofPool, String> {
        let pool = self.pool.get_or_insert_with(|| ProofPool::new(self.max_workers));
        if let Some(min_step) = pool.min_worker_step() && min_step > self.step_log_pruned {
            let mut log = self.step_log.lock().expect("proof step log lock");
            let end = min_step.min(log.len());
            for slot in &mut log[self.step_log_pruned..end] {
                *slot = None;
            }
            self.step_log_pruned = end;
        }
        if pool.needs_worker() {
            if self.captured_runtime.is_none() {
                self.captured_runtime = Some(ProofRuntime::capture(e)?);
            }
            let mut runtime = self.captured_runtime.as_ref().expect("captured proof runtime").clone();
            let import_built = runtime.take_import_built();
            let proof_imports = e.proof_imports.clone();
            let base = self.base.clone();
            let rec_eqn_infos = self.rec_eqn_infos.clone();
            let project_options = self.project_options.clone();
            let module_name = self.module_name.clone();
            let is_module = self.is_module;
            let file_name = self.file_name.clone();
            let file_text = self.file_text.clone();
            let settings = self.settings.clone();
            pool.spawn_worker(move || {
                let lifetime = runtime.install()?;
                let m = base.install();
                let mut elab = Elab::new(m);
                elab.rec_eqn_infos = rec_eqn_infos;
                elab.project_options = project_options;
                let (view, order) = (elab.m.module_view(), elab.m.module_import_order());
                lean_meta::enter_module(&elab, &view, &order);
                let mod_n = elab.m.st.names.of(&module_name);
                elab.new_file(mod_n, is_module);
                elab.proof_imports = proof_imports;
                elab.file_text = file_text.clone();
                elab.file_lines = crate::parse::engine::line_starts(&file_text);
                lean_meta::begin_proof_module(&mut elab, &file_name, &file_text, settings.as_deref(), import_built)?;
                elab.m.project_opts = crate::meta::Opts::default();
                for (k, v) in &elab.project_options { elab.m.project_opts.set(k, v); }
                elab.m.opts = elab.m.project_opts;
                Ok((elab, lifetime))
            })?;
        }
        Ok(self.pool.as_mut().expect("initialized proof pool"))
    }

}

/// Register the theorem's signature immediately. Only an observation of
/// its value waits for the proof producer.
pub(super) fn try_dispatch_eligible_body(
    e: &mut Elab<NativeMeta>,
    inputs: &DeclBodyInputs,
    commit: &AsyncProofCommit,
    exported: Exported,
) -> R<Option<Elaborated>> {
    // A Lean caller can inspect its nested command's snapshot tasks and info
    // trees immediately on return, before the frontend commits this command.
    if lean_meta::in_forwarded_command::<NativeMeta>() || e.in_example || e.m.opts().proof_as_sorry || e.m.opts().in_server {
        return Ok(None);
    }
    let Some(mut session) = e.proof_pool.take() else {
        return Ok(None);
    };
    // A synchronous linter needs this command's complete trees, including
    // custom values that cannot be sent to a different runtime. A single
    // producer owns the immediate linter continuation.
    if !session.activated || !session.async_linter || !session.command_infos.is_empty()
        || !session.capture.portable() || session.enabled_in_command
        || !e.worker_linter_options() || !e.lean_meta_can_async_lint()
    {
        e.proof_pool = Some(session);
        return Ok(None);
    }
    // A user attribute or a Verso elaborator can add values that
    // only the command runtime can read after the body has forked.
    // Keep that linter and both of its inputs in the same runtime.
    if !e.proof_handlers_on_worker(inputs.modifiers.attrs.iter(), inputs.modifiers.doc.as_ref()) {
        e.proof_pool = Some(session);
        return Ok(None);
    }
    let log = e.messages.lean.clone();
    if !BranchInfoTrees::header_portable(e) || lean_meta::BranchMessageLog::capture(e, log.as_ref()).is_err() {
        e.proof_pool = Some(session);
        return Ok(None);
    }
    let captured = BranchProofSignature::capture_incremental(
        e,
        inputs,
        commit,
        &mut session.capture,
        &session.step_log,
    );
    let sig = match captured {
        Ok(ok) => ok,
        Err(_) => {
            e.proof_pool = Some(session);
            return Ok(None);
        }
    };

    let decl_name = commit.decl_name;
    if let Err(ex) = e.ensure_eqn_reserved_names_available(decl_name) {
        e.proof_pool = Some(session);
        return Err(ex);
    }
    let record_revision = lean_meta::record_revision();
    let header_fvar_limit = e.m.fvars.len() as u32;
    let cmd_info_epoch = if commit.info_enabled {
        e.reserve_header_epoch(header_fvar_limit)
    } else {
        0
    };
    let worker_epoch = session.next_worker_epoch;
    session.next_worker_epoch = session.next_worker_epoch.wrapping_add(1);
    let info_enabled = commit.info_enabled;

    let cmd_id = session.current_cmd_id;
    let (proof_tx, proof_rx) = channel::<Result<ProofCommitPacket, String>>();
    let (info_tx, info_rx) = channel();
    let (notify, local_lint) = channel();
    let check_limit = crate::kernel::worker::Limits::from_options(e.m.opts()).check_limit();
    let (writer, value) = match session.capture.module_wm.proofs.reserve() {
        Ok(pair) => pair,
        Err(err) => {
            e.proof_pool = Some(session);
            return Err(Ex::error(err));
        }
    };
    let producers = session.producers.clone();
    let submit_res = session.ensure_worker_capacity(e).and_then(|pool| {
        pool.submit_proof(producers, move |worker, cursor| {
            run_pool_job(
                sig,
                worker,
                cursor,
                info_enabled,
                header_fvar_limit,
                cmd_info_epoch,
                worker_epoch,
                exported,
                check_limit,
                writer,
                proof_tx,
                info_tx,
                local_lint,
            );
        })
    });
    if submit_res.is_err() {
        e.proof_pool = Some(session);
        return Ok(None);
    }

    // A header can publish a task through an initializer. The worker
    // needs its result and can also be the one to resolve its input.
    // Service the command scheduler until either side has finished.
    e.proof_pool = Some(session);
    let published = lean_meta::with_proof_runtime(e, |rt| {
        if !rt.tasks.has_published_work() { return Ok(()); }
        lean_rt::tasks::run_published(rt, value.observe_commit()).map(drop)
    }).expect("dispatched proof has a command runtime");
    if let Err(lean_rt::interp::Trap(reason)) = published {
        return Err(Ex::error(reason));
    }
    let mut session = e.proof_pool.take().expect("active proof pool");

    let private_proof = exported == Exported::Absent;
    let group = PreDefGroup {
        members: vec![(decl_name, inputs.modifiers.attrs.clone())],
        ..Default::default()
    };

    e.proof_branch_starts.insert(decl_name, e.effects.consts.len());
    e.branch_decls.insert(decl_name);
    e.pending_proof_names.insert(decl_name);
    e.open_proof_branch(decl_name, value.clone());

    let header = Elaborated {
        all: crate::env::Block::Alone,
        lparams: commit.lparams.clone(),
        ty: commit.ty,
        value: crate::env::LazyExpr::local(value.clone()),
        kind: DeclKind::Theorem,
        aux_before: e.aux_decls.len(),
        hints: None,
        exported,
        groups: vec![group],
        proof_docs: None, proof_updates: None,
    };

    let record_index = session.record_moves.len();
    session.record_moves.push(ProofRecordMove { header: [e.effects.entries.len(); 3], ..Default::default() });
    session.header_records = Some((decl_name, e.new_entries.iter().count()));
    session.pending_proofs.push_back(PendingProof {
        decl_name,
        body: value,
        reference: commit.decl_id.clone(),
        private_proof,
        check_limit,
        cmd_id,
        record_revision,
        record_position: e.module_records.len(),
        record_index,
        receiver: proof_rx,
        lint: None,
    });
    if info_enabled {
        e.info.trees.push(ProofInfoAssignments::hole(worker_epoch));
    }
    session.local_lint = Some(notify);
    session.command_infos.push(info_rx);
    e.proof_pool = Some(session);
    Ok(Some(header))
}

impl Elab<NativeMeta> {
    pub(super) fn open_proof_branch(&mut self, name: Name, value: crate::env::proof::ProofValue) {
        let user = self.private_to_user(name);
        let private = self.mk_private_name(user);
        self.m.env.proof_branches.push(name, user, private, value);
    }
}

fn syntax_contains_kind(stx: &Syntax, kind: Name) -> bool {
    if stx.kind() == kind {
        return true;
    }
    stx.args().iter().any(|a| syntax_contains_kind(a, kind))
}

impl<C: crate::core::Core> Elab<C> {
    fn worker_linter_options(&self) -> bool {
        let enabled = |k: &str| self.scope_option(k).as_deref() == Some("true");
        self.scope_option("Elab.async").as_deref() != Some("false")
            && !enabled("trace.Elab.info") && !enabled("trace.Elab") && !enabled("trace.all")
    }
}

impl Elab<NativeMeta> {
    /// Decide on the enclosing command, before a local scope can change
    /// its options. The proof and a linter that inspects runtime-local
    /// data have to run together. Like elabCommandTopLevel, look for
    /// guardMsgsCmd anywhere in the original syntax, including quotations.
    pub(crate) fn worker_linter(&mut self, top: &Syntax) -> bool {
        self.proof_pool.is_some() && self.worker_linter_options()
            && !syntax_contains_kind(top, self.m.st.names.of("Lean.guardMsgsCmd"))
    }
}

/// Both ways of running the linter see the command's completed log. A
/// nonportable header stays on the command thread along with its messages.
pub(crate) fn try_offload_command_linters(
    e: &mut Elab<NativeMeta>,
    top_ref: &Syntax,
) -> Result<(bool, Vec<String>), String> {
    let (errors, log) = e.command_log_for_linter();
    let lines = e.take_module_messages();
    if let Some(pool) = &mut e.proof_pool {
        pool.record_sync_command_messages(lines);
    }
    let sent = match lean_meta::BranchMessageLog::capture(e, log.as_ref()) {
        Ok(messages) => submit_command_linter(e, top_ref, messages)?,
        Err(_) => false,
    };
    if !sent && let Some(log) = log {
        log.inherit_for_lint(e)?;
    }
    Ok((sent, errors))
}

/// Enqueue the linter after all of its command's proof producers.
fn submit_command_linter(
    e: &mut Elab<NativeMeta>,
    top_ref: &Syntax,
    header_messages: Option<lean_meta::BranchMessageLog>,
) -> Result<bool, String> {
    if !e.lean_meta_can_async_lint() {
        return Ok(false);
    }
    let Some(mut session) = e.proof_pool.take() else {
        return Ok(false);
    };

    let result = schedule_linter(e, &mut session, top_ref, header_messages);
    e.proof_pool = Some(session);
    result
}

fn schedule_linter(
    e: &mut Elab<NativeMeta>,
    session: &mut ProofPoolSession,
    top_ref: &Syntax,
    header_messages: Option<lean_meta::BranchMessageLog>,
) -> Result<bool, String> {
    let cmd_id = session.current_cmd_id;

    // A linter observes the completed command, including the declaration,
    // its attributes and the command's extension states. This applies even
    // when it runs on the worker that just proved the theorem.
    let env_cap = BranchProofSignature::capture_env(e, &mut session.capture, &session.step_log);
    let (target_step, transient, native_scope, options) = match env_cap {
        Ok(v) => v,
        Err(_) => return Ok(false),
    };
    // A nonportable command environment keeps its linter on this thread.
    // Only consume the command trees once the worker can take that environment.
    let header_info = match e.lean_meta_capture_command_info() {
        Ok(h) => h,
        Err(_) => return Ok(false),
    };
    let stx = BranchSyntax::capture(top_ref, &e.m.st, &e.file_text);
    session.messages.buckets[cmd_id].lint_index = e.lean_meta_record_frontend_lint_cmd(top_ref)?;

    // Attach the linter before a later command advances the workers.
    let producers = std::mem::take(&mut session.producers);
    let proof_infos = std::mem::take(&mut session.command_infos);
    let (reply, checks) = channel();
    let submission = LintSubmission { references: LintChecks::references(e), reply };
    if let Some(pending) = session.pending_proofs.back_mut().filter(|p| p.cmd_id == cmd_id) {
        pending.lint = Some(submission);
    } else {
        submission.submit(e)?;
    }
    let packet = LintJobPacket {
        target_step,
        step_log: Arc::clone(&session.step_log),
        transient,
        native_scope,
        options,
        stx,
        header_info,
        header_messages,
        proof_infos,
        checks,
    };
    let pool = session.pool.as_ref().expect("linter follows its proof");
    let receiver = pool.submit_lint(producers, move |worker, cursor| {
        run_lint_job(packet, worker, cursor)
    })?;
    // A running producer is still attached to its group until it sends
    // its trees. After submit_lint it is guaranteed to run this linter.
    if let Some(notify) = session.local_lint.take() {
        let _ = notify.send(());
    }
    // runLintersAsync uses wrapAsyncAsSnapshot once. The worker starts
    // with the pre-fork generator, while the parent keeps the next index.
    e.with_command_aux_names(|me| me.aux_name_idx += 1);
    session.pending_lints.push_back(PendingLint { cmd_id, receiver });
    Ok(true)
}

#[allow(clippy::too_many_arguments)]
fn run_pool_job(
    sig: BranchProofSignature,
    e: &mut Elab<NativeMeta>,
    cursor: &mut super::proof_worker::WorkerCursor,
    info_enabled: bool,
    header_fvar_limit: u32,
    cmd_info_epoch: u64,
    worker_epoch: usize,
    exported: Exported,
    check_limit: CheckLimit,
    writer: crate::env::proof::ProofPublisher,
    proof_tx: Sender<Result<ProofCommitPacket, String>>,
    info_tx: Sender<Result<ProofInfo, String>>,
    local_lint: Receiver<()>,
) {
    lean_meta::sync_worker_local_registry(e);
    if let Err(err) = BranchProofSignature::advance_worker(&sig.step_log, sig.target_step, e, cursor) {
        let _ = proof_tx.send(Err(err.clone()));
        return;
    }
    let perm_records_len = e.module_records.len();
    let saved_eqn_owner = e.eqn_thm_owner.clone();
    let saved_branches = e.proof_branches.clone();
    let _ = e.with_discarded_environment(|e| {
        let (body, commit, inherited) = match sig.install_transient(e) {
            Ok(v) => v,
            Err(err) => {
                let _ = proof_tx.send(Err(err.clone()));
                return Ok(());
            }
        };
        // The command thread owns the header queue. A rollback in the
        // body can remove entries, so follow its live prefix with a task mark.
        let header = e.mark_task_entries();
        // Transient header records belong to the command. Only the body's
        // additions travel back to the command thread for publication.
        let body_records_start = e.module_records.len();
        let docs_before = e.proof_docs.len();
        e.m.clear_proof_caches();
        let val_stx = body.val.clone();
        e.info.enabled = info_enabled;
        e.info.trees.clear();
        e.info.assignment.clear();
        let info_start = e.info.trees.len();
        let async_start = e.async_log.len();
        let adoptions = e.m.modules.as_ref().expect("proof worker in module").proof_adoptions();
        let inline_before = e.inline_marks.len();
        let impl_before = e.implemented_by.len();
        let compile_before = e.compile_queue.len();
        let entries_before = e.effects.entries.len();
        let new_entries_before = e.new_entries.len();
        let aux_restore_before = e.aux_restore.len();

        let decl_name = commit.decl_name;
        let fallback = commit.decl_id.synth_info();
        let out = inherited.with(|| {
            // The file driver owns the command on the submitting thread.
            // Here its proof still runs in a snapshot task, including its
            // isolated streams, trace log and any nested snapshot tasks.
            let tasks = e.task_logs.len();
            e.commands_running += 1;
            e.info_readers += 1;
            let result = e.in_task_log(|me| {
                me.elaborate_decl_body(body).and_then(|proof| {
                    me.commit_async_decl_body(proof, commit)
                }).or_else(|ex| {
                    me.log_async_exception(ex)?;
                    Err(Ex::abort())
                })
            });
            e.info_readers -= 1;
            e.commands_running -= 1;
            e.report_task_logs(tasks)?;
            result
        });

        // A recursive proof also uses temporary function declarations in
        // the environment and auxiliary overlay. Only published effects and
        // adoptions belong here. Auxiliary declarations travel separately,
        // with their position relative to the theorem and kernel limits.
        let (realized_consts, realized, realized_exports) = {
            let mut cs: Vec<Const> = Vec::new();
            let mut by_name: FxHashMap<Name, Exported> = Default::default();
            let modules = e.m.modules.as_ref().expect("proof worker in module");
            let current = modules.current.expect("proof worker current module");
            for c in &e.effects.consts {
                let i = e.m.env.index_of(c.name).expect("published realization");
                let export = modules.exported_form(current, i).expect("realization export");
                if by_name.insert(c.name, export).is_none() {
                    cs.push(c.clone());
                }
            }
            for (i, exp) in adoptions.additions(modules, current) {
                let c = e.m.env.at(&e.m.st, i);
                if let std::collections::hash_map::Entry::Vacant(slot) = by_name.entry(c.name) {
                    slot.insert(exp);
                    let mut adopted = c.clone();
                    if let Some(ty) = modules.adopted_exact_ty(current, i) {
                        adopted.ty = ty;
                    }
                    cs.push(adopted);
                }
            }
            let packet = if cs.is_empty() {
                None
            } else {
                let refs: Vec<&Const> = cs.iter().collect();
                let (bytes, ordered) = crate::build::write::Writer::transport_ordered_in(&e.m.st, &e.m.env, &refs);
                let ordered_exps: Vec<Exported> = ordered.iter().map(|c| by_name[&c.name]).collect();
                Some((bytes, ordered_exps))
            };
            (packet, cs, by_name)
        };

        let (realization_effects, equations) = {
            let new_inlines = e.inline_marks.split_off(inline_before);
            let new_impls = e.implemented_by.split_off(impl_before);
            let new_compiles = e.compile_queue.split_off(compile_before);
            let mut new_recs: Vec<crate::record::Record> = e.module_records[body_records_start..].to_vec();
            // The body emits declaration ranges before begin_predef_group
            // publishes the recursive tags. Pending registrations follow.
            new_recs.extend(e.effects.entries.visible_since(entries_before).cloned());
            if let Ok(proof) = &out {
                new_recs.extend(proof.groups.iter().flat_map(PreDefGroup::recursion_records));
            }
            let pending_start = new_recs.len();
            new_recs.extend(e.new_entries.visible_since(new_entries_before).cloned());
            let auxiliary_start = new_recs.len();
            for reg in &e.aux_restore[aux_restore_before..] {
                if reg.suspended.is_none()
                    && let Some(rec) = e.aux_record(&reg.restore)
                    && !new_recs.contains(&rec)
                {
                    new_recs.push(rec);
                }
            }
            let realized = &e.async_log[async_start..];
            if realized.is_empty() && new_inlines.is_empty() && new_impls.is_empty() && new_compiles.is_empty() && new_recs.is_empty() {
                (None, None)
            } else {
                let mut names_vec: Vec<Name> = Vec::new();
                let mut name_idx = |n: Name| -> u32 {
                    let i = names_vec.len() as u32;
                    names_vec.push(n);
                    i
                };
                let mut seen = FxHashSet::default();
                let realizations = realized.iter().copied().filter(|&n| seen.insert(n)).map(|n| {
                    let owner = e.realization_owner(n, e.m.env.index_of(n)).map(|o| name_idx(o.name));
                    let memo = e.realized_by.get(&n).map(|r| {
                        let consts = r.consts.iter().copied().map(&mut name_idx).collect();
                        let records = r.records.iter().map(|entry| {
                            let (installed, record) = match entry {
                                super::RealizationRecord::Installed(record) => (true, record),
                                super::RealizationRecord::Pending(record) => (false, record),
                            };
                            (installed, record.to_json(&e.m.st.names))
                        }).collect();
                        (consts, records)
                    });
                    ProofRealization {
                        name: name_idx(n), owner, memo,
                        branch_only: e.branch_only_realized.contains(&n),
                        private: e.private_realizations.contains(&n),
                    }
                }).collect();
                let inline_marks: Vec<(u32, u8, bool)> = new_inlines.iter().map(|&(n, k, a)| (name_idx(n), k, a)).collect();
                let implemented_by: Vec<(u32, u32)> = new_impls.iter().map(|&(n, imp)| (name_idx(n), name_idx(imp))).collect();
                // Only declarations queued for later compilation cross
                // as compiler inputs. A completed call publishes its output.
                let compile_groups = new_compiles.into_iter().map(|group| BranchCompileGroup {
                    names: group.names.iter().copied().map(&mut name_idx).collect(),
                    reference: BranchSyntax::capture(&group.reference, &e.m.st, &e.file_text),
                    errors: group.errors,
                }).collect();
                let names = BranchTerms::capture(&e.m.st, &TermRoots { names: names_vec, levels: Vec::new(), exprs: Vec::new() });
                let records_bytes = if new_recs.is_empty() {
                    Vec::new()
                } else {
                    crate::record_bin::encode(&e.m.st.names, &new_recs)
                };
                let equations = ProofEquations::capture(e, &new_recs);
                (Some(RealizationEffects {
                    realizations,
                    names,
                    inline_marks,
                    implemented_by,
                    compile_groups,
                    records_bytes,
                    pending_start,
                    auxiliary_start,
                }), equations)
            }
        };

        let [header_len, _, _] = header.positions();
        // Lean.logAt reads getPos? and getTailPos? of addDecl's reference.
        // Several auxiliaries can share an entire tactic or declaration.
        let mut references = Vec::new();
        let mut lint_references = Vec::new();
        for n in realized.iter().map(|c| c.name).chain(e.aux_decls[header_len..].iter().map(|a| a.name)) {
            let span = e.decl_refs.get(&n).map(Syntax::synth_info);
            if let Some(span) = span {
                references.push((crate::expr::syntax_value::SyntaxName::capture(&e.m.st.names, n), span));
            }
            if !e.suppressed_decls.contains(&n) {
                lint_references.push((crate::kernel::worker::wire_name(&e.m.st.names, n), span.unwrap_or(fallback)));
            }
        }
        let aux_decls: Vec<BranchAuxDecl> = e.aux_decls[header_len..].iter().map(|a| {
            BranchAuxDecl::capture(
                a,
                &e.m.st,
                e.branch_decls.contains(&a.name),
                e.branch_realized.contains(&a.name),
            )
        }).collect();
        let (rendered_errors, proof_log) = e.command_log_for_linter();
        let messages = e.take_module_messages();

        let updates = out.as_ref().ok().and_then(|el| el.proof_updates.clone());
        let (proof, aux_before) = match out {
            Ok(el) => {
                let value = crate::env::strip_unexported_mdata(&mut e.m.st, el.value.expect_ready());
                let kind = crate::env::Kind::Thm { value: value.into(), all: el.all };
                let proof = Const { name: decl_name, ty: el.ty, lparams: el.lparams, kind, unsafe_: false };
                (proof, Ok(el.aux_before - header_len))
            }
            Err(ex) => {
                // A dropped commitConst promise gives readers the synthetic
                // proof at sorryAx.{1} Prop true (mkFallbackConstInfo).
                let reason = e.failure_text(ex);
                let mut proof = e.sorry_axiom(decl_name);
                let f = e.m.st.cnst(e.m.k.sorry_ax, &[crate::level::LevelStore::ZERO]);
                let tt = e.mk_const_app("Bool.true", &[], &[]);
                let value = e.m.st.apps(f, &[proof.ty, tt]);
                proof.kind = crate::env::Kind::Thm { value: value.into(), all: crate::env::Block::Alone };
                (proof, Err(reason))
            }
        };
        let publish = match aux_before {
            Ok(before) => publish_checked_branch(writer, &mut e.m.st, &e.m.env, &proof, check_limit,
                &realized, &realized_exports, &e.aux_decls[header_len..], &aux_decls, exported, before,
                realization_effects.as_ref().map_or(&[], |fx| fx.records_bytes.as_slice()),
                crate::env::proof::ProofExtensions {
                    docs: e.proof_docs.get(docs_before).cloned(), equations: equations.clone(), updates,
                }),
            Err(_) => writer.abandon(&e.m.st, &e.m.env, &proof),
        };
        if let Err(error) = publish {
            let _ = proof_tx.send(Err(error));
            return Ok(());
        }

        // Run published actions before returning the proof. A suspended
        // action can receive its input from the linter on this scheduler.
        if let Err(error) = lean_meta::finish_worker_tasks(e) {
            let _ = proof_tx.send(Err(error.clone()));
            return Ok(());
        }
        let declarations = Arc::new(ProofDeclarations { aux_decls, realized_consts, equations });
        let _ = proof_tx.send(Ok(ProofCommitPacket {
            aux_before,
            references,
            declarations: Arc::clone(&declarations),
            realization_effects,
            rendered_errors,
            messages,
        }));

        // Wrap proof InfoTrees in `AsyncBody` while still on this worker.
        if info_enabled {
            let children = e.info.trees.split_off(info_start);
            let body_tree = Tree::Node(Info::AsyncBody { stx: val_stx }, children);
            let context = match e.lean_meta_command_info_context() {
                Some(Ok(context)) => Context::SavedCommand(context),
                Some(Err(_)) | None => Context::Command,
            };
            e.info.trees.push(Tree::Context(context, Box::new(body_tree)));
        }

        let info = (|| {
            let trees = if info_enabled {
                e.lean_meta_freeze_proof_info(header_fvar_limit, cmd_info_epoch, worker_epoch)?
            } else {
                Vec::new()
            };
            let local = LocalLintContext { epoch: worker_epoch, trees, messages: proof_log, references: lint_references };
            // Publish the body and its commit packet before waiting. The
            // command can demand either during attribute evaluation. Only
            // a synchronous linter needs a copy of the proof's trees.
            let context = if local_lint.recv().is_ok() {
                cursor.lint_context = Some(local);
                ProofContext::OnProducer
            } else {
                ProofContext::Transferred(local.transfer(e)?)
            };
            Ok(ProofInfo { epoch: worker_epoch, context, declarations })
        })();
        let _ = info_tx.send(info);

        e.info.enabled = false;
        e.info.trees.clear();
        e.info.assignment.clear();
        Ok(())
    });
    e.module_records.truncate(perm_records_len);
    e.eqn_thm_owner = saved_eqn_owner;
    clear_branch_state(e, saved_branches);
}

fn run_lint_job(
    packet: LintJobPacket,
    e: &mut Elab<NativeMeta>,
    cursor: &mut super::proof_worker::WorkerCursor,
) -> Result<LintResultPacket, String> {
    // A producer-local context belongs to this continuation, even if
    // installing the linter's environment fails.
    let mut local_context = cursor.lint_context.take();
    lean_meta::sync_worker_local_registry(e);
    BranchProofSignature::advance_worker(&packet.step_log, packet.target_step, e, cursor)?;
    let perm_records_len = e.module_records.len();
    let saved_eqn_owner = e.eqn_thm_owner.clone();
    let saved_branches = e.proof_branches.clone();
    let res = e.with_discarded_environment(|e| {
        packet.transient.install_transient(e).map_err(Ex::error)?;
        let (options, inherited) = packet.options.install();
        e.scope = packet.native_scope.replay_for_lint(&mut e.m, options);
        e.scope.sync(&mut e.m);
        e.m.clear_branch_arena();
        let stx = packet.stx.replay(&mut e.m.st);
        e.replace_ref(stx.clone());
        if let Some(log) = packet.header_messages {
            log.replay(e).map_err(Ex::error)?;
        }
        let mut proofs = ProofInfoAssignments::default();
        let mut references = Vec::new();
        for info in packet.proof_infos {
            let pf = info.try_recv().map_err(|err| Ex::error(format!("missing proof worker info: {err}")))?.map_err(Ex::error)?;
            pf.declarations.install_for_lint(e);
            match pf.context {
                ProofContext::OnProducer => {
                    let local = local_context.take().filter(|l| l.epoch == pf.epoch)
                        .ok_or_else(|| Ex::error("missing local proof context"))?;
                    references.extend(local.references);
                    if let Some(log) = local.messages {
                        log.inherit_for_lint(e).map_err(Ex::error)?;
                    }
                    if !local.trees.is_empty() {
                        let body = e.lean_meta_local_proof_info(local.trees).map_err(Ex::error)?;
                        proofs.insert(pf.epoch, body).map_err(Ex::error)?;
                    }
                }
                ProofContext::Transferred(context) => context.replay(e, pf.epoch, &mut proofs).map_err(Ex::error)?,
            }
        }
        let trees = match &packet.header_info {
            Some(hdr) => e.lean_meta_replay_branch_info(hdr, &proofs).map_err(Ex::error)?,
            None => Vec::new(),
        };
        drop(proofs);
        let mut checks = packet.checks.recv().map_err(|_| Ex::error("command ended before kernel submission"))?;
        checks.references.extend(references);
        checks.inherit(e)?;
        let mut errors = Vec::new();
        e.start_output(e.command_pos);
        let linted = inherited.with(|| e.with_command_aux_names(|me| me.lean_meta_run_preconverted_linters(&stx, trees)));
        lean_meta::finish_worker_tasks(e).map_err(Ex::error)?;
        match linted {
            Ok(()) => {
                errors = e.command_logged_errors();
            }
            Err(ex) => {
                errors.push(e.failure_text(ex));
            }
        }
        let messages = e.take_module_messages();
        Ok(LintResultPacket {
            entries: e.take_lint_entries().map_err(Ex::error)?,
            errors,
            messages,
        })
    });
    e.module_records.truncate(perm_records_len);
    e.eqn_thm_owner = saved_eqn_owner;
    clear_branch_state(e, saved_branches);
    res.map_err(|ex| e.failure_text(ex))
}

fn clear_branch_state(e: &mut Elab<NativeMeta>, branches: super::TheoremBranches) {
    // Each job owns a speculative command on the worker's kernel.
    // It may have checked an auxiliary that the command thread installs.
    e.m.retract_all_pending_decide();
    e.info.lazy.clear();
    e.m.env.proof_branches.clear();
    e.replace_ref(Syntax::missing());
    e.suppress_elab_errors = false;
    e.term_reader = Default::default();
    e.proof_mod_uses.clear();
    e.realized_by.clear();
    e.realized_consts.clear();
    e.realizations_enabled = Default::default();
    e.held_realizations.clear();
    e.realized_for.clear();
    e.realizations_of.clear();
    e.realizations_off.clear();
    e.realization_barriers.clear();
    e.dropped_realized.clear();
    e.replayed.clear();
    e.branch_decls.clear();
    e.branch_realized.clear();
    e.async_realized.clear();
    e.async_log.clear();
    e.async_linted = 0;
    e.branch_only_realized.clear();
    e.private_realizations.clear();
    e.unsafe_cliques.clear();
    e.superseded.clear();
    e.proof_branches = branches;
    e.proof_branch_starts.clear();
    e.decl_refs.clear();
    e.suppressed_decls.clear();
    e.aux_name_base = Name::ANON;
    e.aux_name_idx = 1;
    e.aux_name_parents.clear();
}

/// Drain completed pending proofs in exact source order.
pub(crate) fn drain_pending_proofs(
    e: &mut Elab<NativeMeta>,
    mut driver_consts: Option<&mut Vec<Const>>,
    keep_at_most: usize,
) -> Result<(), String> {
    let Some(mut session) = e.proof_pool.take() else {
        return Ok(());
    };
    let res = (|| -> Result<(), String> {
        if let Some(cs) = driver_consts.as_deref_mut() {
            for (decl_name, updated_thm, pulled_names, before_consts, after_consts) in session.deferred_driver_patches.drain(..) {
                let _ = patch_consts_vec(cs, decl_name, &updated_thm, &pulled_names, &before_consts, &after_consts);
            }
        }
        while session.pending_proofs.len() > keep_at_most {
            let Some(front) = session.pending_proofs.front() else { break };
            let packet = wait_for_worker(e, &front.receiver, "proof")?;
            session.worker_proofs += 1;
            let pending = session.pending_proofs.pop_front().expect("checked front");
            e.pending_proof_names.remove(&pending.decl_name);
            e.m.env.proof_branches.remove(pending.decl_name);

            commit_one_proof(
                e,
                pending,
                packet,
                driver_consts.as_deref_mut(),
                &mut session,
            )?;
        }
        // A synchronous linter takes completed trees at the file boundary.
        // Never replay them inside a nested Lean callback or reset.
        if driver_consts.is_some() && keep_at_most == 0 {
            session.local_lint = None;
            session.producers = ProofGroup::default();
            let mut proofs = ProofInfoAssignments::default();
            let sync_lint = session.has_proof_info();
            for info in session.command_infos.drain(..) {
                let pf = info.recv().map_err(|_| "proof worker info exited".to_string())??;
                let ProofContext::Transferred(context) = pf.context else {
                    return Err("misdirected proof context".into());
                };
                context.replay(e, pf.epoch, &mut proofs)?;
            }
            proofs.fill(&mut e.info.trees);
            if sync_lint {
                let references = LintChecks::references(e);
                LintChecks::submit(e, references)?.inherit(e).map_err(|ex| e.failure_text(ex))?;
            }
        }
        // Bound outstanding lints even across long stretches without theorems.
        while let Some(front) = session.pending_lints.front() {
            let result = if session.pending_lints.len() > COMMIT_WINDOW {
                Ok(wait_for_worker(e, &front.receiver, "linter"))
            } else {
                front.receiver.try_recv()
            };
            match result {
                Ok(res) => {
                    let lint = session.pending_lints.pop_front().expect("checked front");
                    let pkt = res?;
                    if let Some(b) = session.messages.buckets.get_mut(lint.cmd_id) {
                        e.commit_lint_entries(b.lint_index, pkt.entries)?;
                        b.lint_messages.extend(pkt.messages);
                        b.errors.extend(pkt.errors);
                    }
                }
                Err(TryRecvError::Empty) => break,
                Err(TryRecvError::Disconnected) => return Err("linter worker exited unexpectedly".into()),
            }
        }
        Ok(())
    })();
    e.proof_pool = Some(session);
    res?;
    if driver_consts.is_some() {
        e.compile_committed_proofs().map_err(|ex| e.failure_text(ex))?;
    }
    Ok(())
}

impl<C: crate::core::Core> Elab<C> {
    /// getConstInfo in a declaration attribute can demand the body
    /// before the driver reaches its next commit boundary. In that case
    /// the preceding linter needs its reply inside this command.
    pub(super) fn prepare_attribute_read(&mut self, n: Name) -> R<()> {
        let Some(pool) = &self.proof_pool else { return Ok(()) };
        let mut pending = pool.pending_proofs.iter().rev();
        let (Some(current), Some(earlier)) = (pending.next(), pending.next()) else { return Ok(()) };
        if current.decl_name != n || earlier.lint.is_none() || !current.body.is_pending() { return Ok(()) }
        let body = earlier.body.clone();
        if body.is_pending() {
            lean_meta::with_proof_runtime(self, |rt| {
                if !rt.tasks.has_published_work() { return Ok(()); }
                lean_rt::tasks::run_published(rt, body.observe_commit()).map(drop)
            }).expect("dispatched proof has a command runtime").map_err(|lean_rt::interp::Trap(reason)| Ex::error(reason))?;
            body.wait_for_publication().map_err(Ex::error)?;
        }
        self.service_proof_linters().map_err(Ex::error)
    }

    /// A linter can resolve a promise read by the next command. Let
    /// completed proofs supply their kernel replies while this command
    /// waits, without committing code or declarations inside a checkpoint.
    pub(super) fn service_proof_linters(&mut self) -> Result<(), String> {
        if self.proof_pool.is_none() { return Ok(()); }
        let e = (self as &mut dyn std::any::Any).downcast_mut::<Elab<NativeMeta>>().expect("native proof pool");
        let session = e.proof_pool.as_mut().expect("active proof pool");
        for pending in &mut session.pending_proofs {
            if pending.body.is_pending() { break; }
            if pending.lint.is_none() { continue; }
            let Some(pos) = e.m.kernel_pending.iter().position(|&n| n == pending.decl_name) else { break };
            if !e.m.check_pending_prefix(pos + 1)? { break; }
            let log = e.m.kernel.as_mut().expect("checked prefix").observe_checks()?;
            let LintSubmission { references, reply } = pending.lint.take().expect("pending linter");
            let _ = reply.send(LintChecks { log, references });
        }
        Ok(())
    }

    fn proof_handlers_on_worker<'a>(&mut self, mut attrs: impl Iterator<Item = &'a Syntax>, doc: Option<&Syntax>) -> bool {
        attrs.all(|a| self.native_theorem_attr(a))
            && !doc.is_some_and(|d| d.arg(1).kind() == self.m.n("Lean.Parser.Command.versoCommentBody"))
    }

    /// Keep a prefix of plain theorem commands in flight. Inspect a
    /// command under `in` before pushing its scope: that scope's compiler
    /// options and extension entries belong only to the nested command.
    /// A macro or option change in the prefix can select a synchronous
    /// body, which needs the preceding compiler output before it starts.
    fn follows_pending_proofs(&mut self, mut command: &Syntax) -> bool {
        while command.kind() == self.k.in_cmd {
            let [prefix, _, next, ..] = command.args() else { return false };
            if ![self.k.open, self.k.omit, self.k.include].contains(&prefix.kind()) { return false; }
            command = next;
        }
        if command.kind() != self.k.declaration || command.arg(1).kind() != self.k.theorem { return false; }
        let modifiers = command.arg(0);
        let doc = modifiers.arg(0);
        let attrs = modifiers.arg(1).arg(0).arg(1);
        self.proof_handlers_on_worker(attrs.args().iter().filter(|a| a.atom_val().is_none()), doc.args().first())
    }

    /// Decide at the end of macro expansion, before entering any scopes.
    /// Inside the command, speculative callbacks can query a publication
    /// but must never commit one into state that they can roll back.
    pub(super) fn enter_expanded_command(&mut self, syntax: &Syntax) -> R<()> {
        let Some(pool) = self.proof_pool.as_mut() else { return Ok(()) };
        if !pool.expanding || lean_meta::in_forwarded_command::<C>() { return Ok(()) }
        pool.expanding = false;
        if self.follows_pending_proofs(syntax) { return Ok(()) }
        // A definition can reuse a closed term that a previous proof
        // realized. Install and compile that prefix before its elaboration.
        let native = (self as &mut dyn std::any::Any).downcast_mut::<Elab<NativeMeta>>().expect("native proof pool");
        drain_pending_proofs(native, None, 0).map_err(Ex::error)?;
        native.compile_committed_proofs()
    }

    /// A sibling or handler can still append runtime-local data to the
    /// enclosing command's messages and info trees. Only the final command
    /// can pass its linter to a proof producer.
    pub(super) fn with_command_continuation<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.proof_pool.as_mut().map(|pool| {
            (std::mem::take(&mut pool.async_linter), std::mem::take(&mut pool.expanding))
        });
        let result = f(self);
        if let Some((linter, expanding)) = saved {
            // A sequence produced by a macro can set options before its
            // last declaration. A local option cannot grant a linter that
            // the enclosing command did not have.
            let linter = linter && self.worker_linter_options();
            let pool = self.proof_pool.as_mut().expect("active command");
            pool.async_linter = linter;
            pool.expanding = expanding;
        }
        result
    }

    /// Keep the command's queue intact, including the offsets of its cliques.
    /// A sliding-window commit compiles only the prefix it has joined.
    fn compile_committed_proofs(&mut self) -> R<()> {
        let Some(session) = self.proof_pool.as_mut() else { return Ok(()) };
        if session.compile_queue.is_empty() && session.inline_marks.is_empty() && session.implemented_by.is_empty() {
            return Ok(());
        }
        let groups = std::mem::take(&mut session.compile_queue);
        let inlines = std::mem::take(&mut session.inline_marks);
        let impls = std::mem::take(&mut session.implemented_by);
        self.compile_groups(groups, inlines, impls)
    }
}

/// Join the proofs and linters before end of input. The ordered log stays
/// open for kernel diagnostics until the driver consumes the module.
pub(crate) fn finish_commands(
    e: &mut Elab<NativeMeta>,
    driver_consts: &mut Vec<Const>,
) -> Result<Option<DeferredCommandError>, String> {
    drain_pending_proofs(e, Some(driver_consts), 0)?;
    let Some(mut session) = e.proof_pool.take() else {
        return Ok(None);
    };
    let res = (|| -> Result<Option<DeferredCommandError>, String> {
        while let Some(lint) = session.pending_lints.pop_front() {
            let pkt = wait_for_worker(e, &lint.receiver, "linter")?;
            if let Some(b) = session.messages.buckets.get_mut(lint.cmd_id) {
                e.commit_lint_entries(b.lint_index, pkt.entries)?;
                b.lint_messages.extend(pkt.messages);
                b.errors.extend(pkt.errors);
            }
        }
        if let Some(pool) = session.pool.take() {
            pool.finish(e)?;
        }
        for order in session.record_moves.drain(..) {
            order.apply(&mut e.module_records);
        }
        Ok(session.finish_messages(e))
    })();
    e.proof_pool = Some(session);
    res
}

impl ProofPoolSession {
    fn finish_messages(&mut self, e: &mut Elab<NativeMeta>) -> Option<DeferredCommandError> {
        if self.messages.buckets.is_empty() { return None }
        let messages = std::mem::take(&mut self.messages);
        let first = messages.buckets.iter().find(|b| !b.errors.is_empty()).map(|b| DeferredCommandError {
            command: b.cmd_index,
            line: b.cmd_line,
            kind: b.cmd_kind.clone(),
            reason: b.errors.join("\n"),
        });
        assert!(e.module_messages.ordered.is_none(), "one command sequence per module");
        e.module_messages.ordered = Some(Box::new(messages));
        first
    }
}

/// End the module before the lane reuses the elaborator. On early failure
/// keep diagnostics from completed jobs, but publish none of their effects.
pub(crate) fn close_module(e: &mut Elab<NativeMeta>) -> usize {
    e.proof_imports = None;
    let Some(mut session) = e.proof_pool.take() else { return 0 };
    e.pending_proof_names.clear();
    e.m.env.proof_branches.clear();
    e.m.info.proof_simp = None;
    session.local_lint = None;
    session.producers = ProofGroup::default();
    // The producer can be in its linter waiting on the kernel reply.
    for proof in &mut session.pending_proofs { proof.lint = None; }
    if let Some(pool) = session.pool.take() {
        // An earlier job can still be using a command-owned task. Keep
        // servicing its scheduler until that job has replied.
        for pending in session.pending_proofs.drain(..) {
            if let Ok(packet) = wait_for_worker(e, &pending.receiver, "proof") {
                session.messages.buckets[pending.cmd_id].proof_messages.extend(packet.messages);
                session.worker_proofs += 1;
            }
        }
        for lint in session.pending_lints.drain(..) {
            if let Ok(packet) = wait_for_worker(e, &lint.receiver, "linter") {
                session.messages.buckets[lint.cmd_id].lint_messages.extend(packet.messages);
            }
        }
        drop(pool);
    }
    session.finish_messages(e);
    session.worker_proofs
}

fn commit_one_proof(
    e: &mut Elab<NativeMeta>,
    pending: PendingProof,
    packet: ProofCommitPacket,
    mut driver_consts: Option<&mut Vec<Const>>,
    session: &mut ProofPoolSession,
) -> Result<(), String> {
    let decl_name = pending.decl_name;
    let cmd_id = pending.cmd_id;
    let reported = !packet.rendered_errors.is_empty();
    let bucket = &mut session.messages.buckets[cmd_id];
    bucket.proof_messages.extend(packet.messages);
    bucket.errors.extend(packet.rendered_errors);

    let Some(header) = e.m.env_get(decl_name).cloned() else {
        return Err("pending theorem has no local declaration".into());
    };
    if !matches!(&header.kind, crate::env::Kind::Thm { value, .. }
        if value.local_proof().is_some_and(|p| p.same_producer(&pending.body))) {
        return Err("a different declaration replaced a pending theorem".into());
    }
    let updates = if packet.aux_before.is_ok() { pending.body.updates()? } else { None };
    if let Some(writes) = updates.and_then(|u| u.branch.as_ref()) {
        e.proof_branches.writes.insert(decl_name, writes.clone());
    }
    lean_meta::with_proof_runtime(e, |rt| lean_meta::join_proof_updates(rt, &pending.body, updates))
        .ok_or("proof commit has no Lean runtime")?.map_err(|lean_rt::interp::Trap(t)| t)?;
    match packet.aux_before {
        Ok(worker_aux_before) => {
            // Keep the file-backed body through kernel submission and
            // artifact construction.
            let updated_thm = header;
            if let Some(docs) = pending.body.documentation()? { e.proof_docs.push(Arc::clone(docs)); }
            let default_limit = pending.check_limit;
            let records_before = e.module_records.len();
            let order = &mut session.record_moves[pending.record_index];
            let log_before = lean_meta::record_revision();

            struct StagedConst {
                c: Const,
                export: Exported,
                limit: crate::kernel::worker::CheckLimit,
                replacement: Option<Box<Const>>,
                in_branch_decls: bool,
                realization: bool,
            }
            let mut before_map: FxHashMap<Name, StagedConst> = Default::default();
            let mut before_order_input: Vec<Name> = Vec::new();
            let mut after_staged: Vec<StagedConst> = Vec::new();

            for (c, export) in packet.declarations.realizations(&mut e.m.st) {
                if e.m.contains_kernel(c.name) || before_map.contains_key(&c.name) {
                    continue;
                }
                let cname = c.name;
                before_order_input.push(cname);
                before_map.insert(cname, StagedConst {
                    c,
                    export,
                    limit: default_limit,
                    replacement: None,
                    in_branch_decls: true,
                    realization: true,
                });
            }

            for (idx, baux) in packet.declarations.aux_decls.iter().enumerate() {
                let (aux, in_branch_decls, in_branch_realized) = baux.replay(&mut e.m.st);
                if e.m.contains_kernel(aux.name) {
                    continue;
                }
                let ty = crate::env::strip_unexported_mdata(&mut e.m.st, aux.ty);
                let value = crate::env::strip_unexported_mdata(&mut e.m.st, aux.value);
                let kind = aux.const_kind(value);
                let export = if pending.private_proof && in_branch_decls && !in_branch_realized {
                    Exported::Absent
                } else {
                    aux.exported
                };
                let c = Const {
                    name: aux.name,
                    lparams: aux.lparams,
                    ty,
                    kind,
                    unsafe_: aux.unsafe_,
                };
                let staged = StagedConst {
                    c,
                    export,
                    limit: aux.check_limit.unwrap_or(default_limit),
                    replacement: aux.kernel_replacement,
                    in_branch_decls,
                    realization: in_branch_realized,
                };
                if idx < worker_aux_before {
                    if !before_map.contains_key(&aux.name) {
                        before_order_input.push(aux.name);
                        before_map.insert(aux.name, staged);
                    }
                } else {
                    after_staged.push(staged);
                }
            }

            let before_sorted_names = dependency_order(&e.m.st, &e.m.env, before_order_input,
                |n| before_map.get(&n).map(|d| &d.c));

            let mut references: FxHashMap<_, _> = packet.references.into_iter()
                .map(|(name, reference)| (name.intern(&mut e.m.st.names), reference)).collect();
            // File output includes adopted realizations. Only declarations
            // queued by the installation belong in this kernel transaction.
            let mut members = Vec::new();
            let mut install = |group: Vec<StagedConst>| -> Result<_, String> {
                let queue_start = e.m.kernel_pending.len();
                let mut consts = Vec::with_capacity(group.len());
                for st in group {
                    let name = st.c.name;
                    if e.m.contains_kernel(name) { continue; }
                    let added = if st.realization {
                        e.install_realization(st.c, st.export, st.limit).map_err(|ex| e.failure_text(ex))?
                    } else {
                        e.install_const_with_limit(st.c, st.export, st.limit).map_err(|ex| e.failure_text(ex))?;
                        e.m.env_get(name).cloned().expect("installed proof auxiliary")
                    };
                    let reference = references.remove(&name).map(|span| Syntax::ident(name).quoted_at(span))
                        .unwrap_or_else(|| pending.reference.clone());
                    e.decl_refs.insert(name, reference);
                    session.messages.owners.insert(name, cmd_id);
                    if let Some(axiom) = st.replacement {
                        e.keep_refused_kernel_form(*axiom);
                    }
                    if st.in_branch_decls { members.push(name); }
                    consts.push(added);
                }
                Ok((consts, e.m.kernel_pending.split_off(queue_start)))
            };
            let before = before_sorted_names.into_iter().map(|name| before_map.remove(&name).unwrap()).collect();
            let (before_consts, before_names) = install(before)?;
            let (after_consts, after_names) = install(after_staged)?;
            e.proof_branches.extend(decl_name, members);
            if let Some(eq) = &packet.declarations.equations { eq.install(e); }

            // Install the realization records, compiler hints and deferred work
            // for constants newly installed by this proof commit.
            if let Some(fx) = packet.realization_effects {
                let newly_installed: FxHashSet<Name> = before_consts.iter().chain(&after_consts).map(|c| c.name).collect();
                let replayed = fx.names.replay(&mut e.m.st).names;
                let at = |i: u32| replayed[i as usize];
                for r in fx.realizations {
                    let n = at(r.name);
                    // A later command may already have realized this name on
                    // the main branch while the worker was still running.
                    if !newly_installed.contains(&n) { continue; }
                    e.async_realized.insert(n);
                    if r.branch_only { e.branch_only_realized.insert(n); }
                    if r.private { e.private_realizations.insert(n); }
                    if let Some(owner) = r.owner { e.note_realization_owner(n, at(owner)); }
                    if let Some((consts, records)) = r.memo {
                        let records = records.into_iter().map(|(installed, value)| {
                            let rec = crate::record::Record::from_value(&mut e.m.st.names, &value)?;
                            Ok(if installed { super::RealizationRecord::Installed(rec) }
                               else { super::RealizationRecord::Pending(rec) })
                        }).collect::<Result<Vec<_>, String>>()?;
                        let consts: std::rc::Rc<[Name]> = consts.into_iter().map(at).collect();
                        e.realized_consts.extend(consts.iter().copied());
                        e.realized_by.insert(n, super::Realization { consts, records: records.into() });
                    }
                }
                for (ni, kind, attr) in fx.inline_marks {
                    let n = replayed[ni as usize];
                    if newly_installed.contains(&n) {
                        session.inline_marks.push((n, kind, attr));
                    }
                }
                for (ni, impi) in fx.implemented_by {
                    let n = replayed[ni as usize];
                    let imp = replayed[impi as usize];
                    if newly_installed.contains(&n) {
                        session.implemented_by.push((n, imp));
                    }
                }
                for group in fx.compile_groups {
                    let names: Vec<Name> = group.names.into_iter().map(at).filter(|n| newly_installed.contains(n)).collect();
                    if !names.is_empty() {
                        session.compile_queue.push(super::CompileGroup {
                            names,
                            errors: group.errors,
                            reference: group.reference.replay(&mut e.m.st),
                            realized_for: None,
                        });
                    }
                }
                if !fx.records_bytes.is_empty() {
                    let recs = crate::record_bin::decode(&mut e.m.st.names, &fx.records_bytes)?;
                    for (i, rec) in recs.into_iter().enumerate() {
                        if matches!(rec, crate::record::Record::ExtraModUse { .. }) { continue; }
                        if !e.module_records.contains(&rec) {
                            e.m.add_entry(&rec);
                            e.module_records.push(rec);
                            let stage = usize::from(i >= fx.pending_start) + usize::from(i >= fx.auxiliary_start);
                            order.body[stage] += 1;
                        }
                    }
                }
            }

            // These declarations enter the file driver's output directly,
            // bypassing the command's ordinary add_no_index_records pass.
            for c in before_consts.iter().chain(&after_consts) {
                if matches!(c.kind, crate::env::Kind::Thm { .. }) && crate::meta::discr::contains_noindex(&e.m.st, c.ty) {
                    let records = e.no_index_records(c.name).map_err(|ex| e.failure_text(ex))?;
                    order.body[2] += records.len();
                    e.module_records.extend(records);
                }
            }

            e.proof_record_order.commit(pending.record_revision, log_before, lean_meta::record_revision());
            let end = e.module_records.len();
            if end != records_before {
                let added = end - records_before;
                // FIFO commits: an outstanding header's insertion point
                // follows this proof, even if both forked at the same offset.
                for later in &mut session.pending_proofs { later.record_position += added; }
                order.fork = pending.record_position;
                order.end = end;
                debug_assert_eq!(order.body.iter().sum::<usize>(), added);
            }

            // If a later main-thread command already realized a constant that this proof or its
            // staged realizations reference (e.g. `_sparseCasesOn_1.else_eq`), that constant now sits
            // in `kernel_pending` and `consts` AFTER `decl_name`. Pull it (and its transitive deps
            // in the tail, preserving their relative order) ahead of `before_names`.
            let mut pulled_names: Vec<Name> = Vec::new();
            {
                let pos = e.m.kernel_pending.iter().position(|&n| n == decl_name)
                    .ok_or("pending theorem has no kernel submission")?;
                let tail_slice = &e.m.kernel_pending[pos + 1..];
                if !tail_slice.is_empty() {
                    let tail_set: FxHashSet<Name> = tail_slice.iter().copied().collect();
                    let mut needed: FxHashSet<Name> = Default::default();
                    let mut worklist: Vec<Name> = Vec::new();
                    let mut raw_deps: Vec<Name> = Vec::new();
                    for c in before_consts.iter().chain(std::iter::once(&updated_thm)).chain(after_consts.iter()) {
                        raw_deps.clear();
                        collect_const_deps(&e.m.st, &e.m.env, c, &mut raw_deps);
                        for dep in raw_deps.drain(..) {
                            if tail_set.contains(&dep) && needed.insert(dep) {
                                worklist.push(dep);
                            }
                        }
                    }
                    while let Some(dep) = worklist.pop() {
                        if let Some(dc) = e.m.env_get(dep) {
                            raw_deps.clear();
                            collect_const_deps(&e.m.st, &e.m.env, dc, &mut raw_deps);
                            for sub in raw_deps.drain(..) {
                                if tail_set.contains(&sub) && needed.insert(sub) {
                                    worklist.push(sub);
                                }
                            }
                        }
                    }
                    if !needed.is_empty() {
                        for &n in tail_slice {
                            if needed.contains(&n) {
                                pulled_names.push(n);
                            }
                        }
                    }
                }
                if !pulled_names.is_empty() || !before_names.is_empty() || !after_names.is_empty() {
                    let pulled_set: FxHashSet<Name> = pulled_names.iter().copied().collect();
                    let tail = e.m.kernel_pending.split_off(pos + 1);
                    let thm_name = e.m.kernel_pending.pop().expect("decl_name at pos");
                    e.m.kernel_pending.extend(pulled_names.iter().copied());
                    e.m.kernel_pending.extend(before_names);
                    e.m.kernel_pending.push(thm_name);
                    e.m.kernel_pending.extend(after_names);
                    e.m.kernel_pending.extend(tail.into_iter().filter(|n| !pulled_set.contains(n)));
                }
            }

            let patched = patch_consts_vec(&mut e.effects.consts, decl_name, &updated_thm, &pulled_names, &before_consts, &after_consts)
                || driver_consts.as_deref_mut().is_some_and(|cs| {
                    patch_consts_vec(cs, decl_name, &updated_thm, &pulled_names, &before_consts, &after_consts)
                });
            if !patched {
                session.deferred_driver_patches.push((decl_name, updated_thm, pulled_names, before_consts, after_consts));
            }
        }
        Err(err_msg) => {
            if !reported {
                session.messages.buckets[cmd_id].errors.push(err_msg);
            }
            // The signature remains visible. Lean's checkedEnvPromise
            // defaults to the environment before this declaration.
            e.m.kernel_omit(decl_name);
            e.m.abandon_commit(decl_name);
        }
    }
    if let Some(lint) = pending.lint { lint.submit(e)?; }
    Ok(())
}

/// A kernel query inside a later proof can run before the command thread
/// installs this branch. Publish the entire checked input with the proof.
/// Keep a refused declaration's kernel form out of the elaborated view.
#[allow(clippy::too_many_arguments)]
fn publish_checked_branch(
    writer: crate::env::proof::ProofPublisher, st: &mut Store, env: &crate::env::Env, proof: &Const,
    limit: CheckLimit, realized: &[Const], exports: &FxHashMap<Name, Exported>,
    aux: &[super::decl::AuxDecl], flags: &[BranchAuxDecl], exported: Exported, before: usize, records: &[u8],
    extensions: crate::env::proof::ProofExtensions,
) -> Result<(), String> {
    use crate::env::proof::Child;
    if realized.is_empty() && aux.is_empty() {
        return writer.publish_branch(st, env, proof, &[], 0, records, extensions);
    }
    let helpers: Vec<_> = aux.iter().map(|d| {
        let ty = crate::env::strip_unexported_mdata(st, d.ty);
        let value = crate::env::strip_unexported_mdata(st, d.value);
        Const { name: d.name, lparams: d.lparams.clone(), ty, kind: d.const_kind(value), unsafe_: d.unsafe_ }
    }).collect();
    let helper = |i: usize| {
        let d = &aux[i];
        let f = &flags[i];
        let export = if exported == Exported::Absent && f.in_branch_decls && !f.in_branch_realized {
            Exported::Absent
        } else { d.exported };
        Child { constant: &helpers[i], export, limit: d.check_limit.unwrap_or(limit),
            replacement: d.kernel_replacement.as_deref(), realized: f.in_branch_realized }
    };
    let mut by_name = FxHashMap::default();
    let mut input = Vec::new();
    let realizations = realized.iter().map(|c| Child {
        constant: c, export: exports[&c.name], replacement: None, limit, realized: true,
    });
    for child in realizations.chain((0..before).map(helper)) {
        let n = child.constant.name;
        if let std::collections::hash_map::Entry::Vacant(slot) = by_name.entry(n) {
            input.push(n);
            slot.insert(child);
        }
    }
    let names = dependency_order(st, env, input, |n| by_name.get(&n).map(|d| d.constant));
    let mut children: Vec<_> = names.into_iter().map(|n| by_name[&n]).collect();
    let boundary = children.len();
    children.extend((before..aux.len()).map(helper));
    writer.publish_branch(st, env, proof, &children, boundary, records, extensions)
}

/// Realized lemmas and auxiliaries are collected separately. Traverse
/// dependencies in the same order for the file and every worker kernel.
fn dependency_order<'a>(
    st: &Store, env: &crate::env::Env, input: Vec<Name>, get: impl Fn(Name) -> Option<&'a Const>,
) -> Vec<Name> {
    if input.len() <= 1 { return input; }
    let mut seen = FxHashSet::default();
    let mut order = Vec::with_capacity(input.len());
    let mut stack = Vec::new();
    let mut deps = Vec::new();
    for name in input {
        stack.push((name, false));
        while let Some((n, done)) = stack.pop() {
            if done {
                order.push(n);
            } else if let Some(c) = get(n) && seen.insert(n) {
                // Partial definitions enter the kernel as one declaration.
                // Visit the whole block's dependencies before emitting its
                // members in Lean's order, even on a use of a later member.
                let block = match &c.kind {
                    crate::env::Kind::Def { partial: true, .. } if !c.unsafe_ && c.all().contains(&n) => c.all(),
                    _ => std::slice::from_ref(&n),
                };
                let start = stack.len();
                for &member in block {
                    let d = if member == n { c } else {
                        let Some(d) = get(member) else { continue };
                        if !seen.insert(member) { continue; }
                        d
                    };
                    stack.push((member, true));
                    collect_const_deps(st, env, d, &mut deps);
                }
                stack[start..].reverse();
                stack.extend(deps.drain(..).rev().map(|d| (d, false)));
            }
        }
    }
    order
}

fn collect_const_deps(st: &Store, env: &crate::env::Env, c: &Const, out: &mut Vec<Name>) {
    let mut stack = vec![c.ty];
    if let crate::env::Kind::Thm { value, .. } = &c.kind && let Some(proof) = value.unread_local() {
        out.extend(proof.used_constants(st).expect("local theorem dependencies"));
    } else if let Some(val) = env.value(st, c) {
        stack.push(val);
    }
    let mut seen: FxHashSet<Expr> = Default::default();
    while let Some(expr) = stack.pop() {
        if !seen.insert(expr) {
            continue;
        }
        match st.get(expr) {
            crate::expr::E::Const(n, _) => out.push(n),
            crate::expr::E::App(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            crate::expr::E::Lam(_, _, ty, body) | crate::expr::E::Pi(_, _, ty, body) => {
                stack.push(ty);
                stack.push(body);
            }
            crate::expr::E::Let(_, ty, val, body, _) => {
                stack.push(ty);
                stack.push(val);
                stack.push(body);
            }
            crate::expr::E::Proj(n, _, s) => {
                out.push(n);
                stack.push(s);
            }
            crate::expr::E::MData(_, inner) => stack.push(inner),
            crate::expr::E::BVar(_)
            | crate::expr::E::FVar(_)
            | crate::expr::E::MVar(_)
            | crate::expr::E::Sort(_)
            | crate::expr::E::Nat(_)
            | crate::expr::E::BigNat(_)
            | crate::expr::E::Str(_) => {}
        }
    }
}

fn patch_consts_vec(
    consts: &mut Vec<Const>,
    decl_name: Name,
    updated: &Const,
    pulled_names: &[Name],
    before: &[Const],
    after: &[Const],
) -> bool {
    let Some(pos) = consts.iter().rposition(|c| c.name == decl_name) else {
        return false;
    };
    consts[pos] = updated.clone();
    if !pulled_names.is_empty() || !before.is_empty() || !after.is_empty() {
        let pulled_set: FxHashSet<Name> = pulled_names.iter().copied().collect();
        let tail = consts.split_off(pos + 1);
        let thm = consts.pop().expect("thm at pos");
        let mut pulled = Vec::with_capacity(pulled_set.len());
        let mut rest = Vec::with_capacity(tail.len());
        for c in tail {
            if pulled_set.contains(&c.name) {
                pulled.push(c);
            } else {
                rest.push(c);
            }
        }
        consts.extend(pulled);
        consts.extend_from_slice(before);
        consts.push(thm);
        consts.extend_from_slice(after);
        consts.extend(rest);
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env, Store};
    use crate::info::Info;
    use std::path::Path;

    #[test]
    fn proof_records_interleave_at_each_publication_stage() {
        // Before, during or after the publication of a subsequent command.
        for (mut records, end) in [(*b"_abcABC!", 4), (*b"_ABCabc!", 7), (*b"_ABC!abc", 8)] {
            let order = ProofRecordMove { fork: 1, end, header: [1, 1, 1], body: [1, 1, 1] };
            order.apply(&mut records);
            assert_eq!(&records, b"_AaBbCc!");
        }
    }

    #[test]
    fn partial_helpers_follow_their_dependencies_as_one_block() {
        use crate::env::{Block, Hints, Kind};
        let mut st = Store::empty();
        let env = Env::new(Vec::new());
        let [first, second, helper, user] = ["first", "second", "helper", "user"].map(|s| st.names.of(s));
        let [a, b, h] = [first, second, helper].map(|n| st.cnst(n, &[]));
        let ty = st.prop();
        let def = |name, value, partial| Const {
            name, lparams: vec![], ty, unsafe_: false,
            kind: Kind::Def { value, hints: Hints::Opaque, partial,
                all: if partial { Block::Mutual(vec![first, second]) } else { Block::Alone } },
        };
        let cs = [def(first, b, true), def(second, st.app(a, h), true), def(helper, ty, false), def(user, b, false)];
        for input in [[first, second, helper, user], [user, second, first, helper]] {
            let names = dependency_order(&st, &env, input.into(), |n| cs.iter().find(|c| c.name == n));
            assert_eq!(names, [helper, first, second, user]);
        }
    }

    #[test]
    fn kernel_replies_follow_their_own_tasks_across_the_end_of_input() {
        let mut e = Elab::new(NativeMeta::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let mut session = ProofPoolSession::prepare(&mut e, "A", true, Path::new("A.lean"), &" ".repeat(4096), None).unwrap();
        let a = e.m.st.names.of("a");
        let b = e.m.st.names.of("b");
        session.begin_command(0, 1, None, true);
        session.note_added(a);
        session.record_sync_command_messages(vec!["header".into()]);
        session.messages.buckets[0].proof_messages.push("proof".into());
        session.record_sync_lint_messages(vec!["lint".into()]);
        session.begin_command(1, 2, None, true);
        session.note_added(b);
        session.record_sync_command_messages(vec!["later".into()]);
        session.messages.kernel_messages(a).unwrap().push("refused a".into());
        session.finish_messages(&mut e);
        e.module_messages.push("end of input".into());
        e.module_messages.ordered.as_mut().unwrap().kernel_messages(b).unwrap().push("refused b".into());
        assert_eq!(e.take_module_messages(), ["header", "proof", "refused a", "lint", "later", "refused b", "end of input"]);
        assert!(e.take_module_messages().is_empty());
    }

    #[test]
    fn failed_module_releases_workers_and_keeps_its_messages() {
        let mut e = Elab::new(NativeMeta::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let mut session = ProofPoolSession::prepare(&mut e, "A", true, Path::new("A.lean"), &" ".repeat(4096), None).unwrap();
        session.begin_command(0, 1, None, true);
        session.record_sync_command_messages(vec!["header".into()]);
        let mut pool = ProofPool::new(1);
        pool.spawn_worker(|| {
            Ok((Elab::new(NativeMeta::new(Store::empty(), Env::new(Vec::new()), Info::default())), ()))
        }).unwrap();
        let receiver = pool.submit_lint(ProofGroup::default(), |_, _| {
            Ok(LintResultPacket { entries: Vec::new(), errors: Vec::new(), messages: vec!["lint".into()] })
        }).unwrap();
        session.pending_lints.push_back(PendingLint { cmd_id: 0, receiver });
        session.pool = Some(pool);
        e.proof_pool = Some(Box::new(session));
        e.pending_proof_names.insert(Name::ANON);
        e.module_messages.push("next command".into());

        close_module(&mut e);
        assert!(e.pending_proof_names.is_empty());
        assert!(e.m.info.proof_simp.is_none());
        assert_eq!(e.take_module_messages(), ["header", "lint", "next command"]);
        assert!(ProofPoolSession::prepare(&mut e, "B", true, Path::new("B.lean"), "", None).is_none());
        assert!(e.proof_pool.is_none());
        assert!(e.take_module_messages().is_empty());
    }
}
