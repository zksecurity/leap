//! Proof-body signature transport and source-ordered worker environment updates.
#![forbid(unsafe_code)]
use super::branch_result::{
    BranchModuleStep, BranchModuleWatermark, BranchTheorems, BranchTransientHeader, ModulePrefix,
};
use super::branch_scope::{BranchExtensionScope, BranchNativeScope};
use super::decl::{AsyncProofCommit, BranchBodyInputs, DeclBodyInputs};
use super::lean_meta::{
    self, BranchExtensionStateTracker, BranchExtensionStatesDelta, BranchScopeOptions,
    SavedOptions,
};
use super::proof_worker::WorkerCursor;
use super::syntax_cmds::parser_view::{BranchParserView, ParserCapture};
use super::Elab;
use crate::branch_terms::{BranchSyntax, BranchTerms, TermRoots};
use crate::meta::Meta as NativeMeta;
use crate::name::Name;
use std::sync::{Arc, Mutex};

/// Commit metadata transported alongside a theorem body so the worker validates against the signature.
struct BranchCommitInputs {
    terms: BranchTerms,
    lparam_count: usize,
    fun_local: Option<u32>,
    fun_lctx: crate::meta::Ctx,
    info_enabled: bool,
}

impl BranchCommitInputs {
    fn capture(commit: &AsyncProofCommit, m: &NativeMeta) -> Self {
        let mut names = commit.lparams.clone();
        let lparam_count = names.len();
        names.push(commit.decl_name);
        let roots = TermRoots { names, levels: Vec::new(), exprs: vec![commit.ty] };
        Self {
            terms: BranchTerms::capture(&m.st, &roots),
            lparam_count,
            fun_local: commit.fun_local,
            fun_lctx: commit.fun_lctx,
            info_enabled: commit.info_enabled,
        }
    }

    fn replay(self, m: &mut NativeMeta, body: &DeclBodyInputs) -> AsyncProofCommit {
        let roots = self.terms.replay(&mut m.st);
        let lparams = roots.names[..self.lparam_count].to_vec();
        let decl_name = roots.names[self.lparam_count];
        let ty = roots.exprs[0];
        AsyncProofCommit {
            lparams,
            ty,
            decl_name,
            decl: body.decl.clone(),
            decl_id: body.decl_id.clone(),
            fun_local: self.fun_local,
            fun_lctx: self.fun_lctx,
            info_enabled: self.info_enabled,
        }
    }
}

/// Strictly monotonic permanent module delta shared across all workers in a module.
pub(super) struct ProofStepDelta {
    module: BranchModuleStep,
    ext_scope: BranchExtensionScope,
    ext_states: BranchExtensionStatesDelta,
    view: StepView,
}

enum StepView {
    Enable(lean_meta::ProofRealization),
    Command { parser: Option<BranchParserView>, branches: BranchTheorems },
}

impl ProofStepDelta {
    fn apply_permanent(&self, e: &mut Elab<NativeMeta>, cursor: &mut WorkerCursor) -> Result<(), String> {
        self.module.install_permanent(e)?;
        if let StepView::Command { parser, branches } = &self.view {
            if let Some(parser) = parser {
                e.parser_view = Some(parser.replay(&mut e.m.st.names));
            }
            branches.install(&mut e.m.st, &mut e.proof_branches);
        }
        lean_meta::with_proof_runtime(e, |rt| {
            lean_meta::install_proof_scope_ref(rt, &self.ext_scope);
            self.ext_states.install_incremental(rt, &mut cursor.remapped_nodes)?;
            if let StepView::Enable(context) = &self.view {
                context.install(rt)?;
            }
            Ok::<_, String>(())
        }).ok_or("proof worker has no Lean runtime")??;
        Ok(())
    }
}

/// Append-only log of permanent module deltas shared by all workers in a module.
pub(super) type ProofStepLog = Arc<Mutex<Vec<Option<Arc<Mutex<ProofStepDelta>>>>>>;

/// Command-thread capture state for O(delta) monotonic step emission.
#[derive(Default)]
pub(super) struct ProofStepCapture {
    /// None when the declaration-time environment contains runtime-local
    /// data. Later proofs need that environment and stay on this runtime.
    contexts: Option<Vec<(Name, ModulePrefix, lean_meta::ProofRealization)>>,
    shared_names: usize,
    parser: ParserCapture,
    pub(super) module_wm: BranchModuleWatermark,
    ext_tracker: BranchExtensionStateTracker,
    scope_len: usize,
    branches: super::TheoremBranches,
}

impl ProofStepCapture {
    pub(super) fn new(shared_names: usize) -> Self {
        Self { shared_names, contexts: Some(Vec::new()), ..Self::default() }
    }

    pub(super) fn portable(&self) -> bool { self.contexts.is_some() }

    pub(super) fn note_realization(
        &mut self, n: Name, prefix: ModulePrefix, context: Result<lean_meta::ProofRealization, String>,
    ) {
        if let Some(contexts) = &mut self.contexts {
            match context {
                Ok(shared) => contexts.push((n, prefix, shared)),
                Err(_) => self.contexts = None,
            }
        }
    }

    /// Each enable freezes a distinct environment, even inside one
    /// declaration block. Move the permanent cursor to that prefix before
    /// installing the worker's context, sharing only Lean's memo cell.
    fn record_contexts(
        &mut self,
        e: &mut Elab<NativeMeta>,
        step_log: &ProofStepLog,
        contexts: impl Iterator<Item = (Name, ModulePrefix, lean_meta::ProofRealization)>,
    ) -> Result<(), String> {
        lean_meta::with_proof_runtime(e, |rt| {
            for (name, end, context) in contexts {
                let step = context.with_source(rt, name, |rt| {
                    let (module, update) = BranchModuleStep::capture_prefix(rt.host.elab_held(), &self.module_wm, &end)?;
                    let (ext_scope, len) = lean_meta::capture_proof_scope_from(rt, self.scope_len);
                    if len < self.scope_len {
                        return Err("proof scope log shrank since previous checkpoint".into());
                    }
                    let ext_states = BranchExtensionStatesDelta::capture_frozen(rt, &mut self.ext_tracker)?;
                    self.scope_len = len;
                    self.module_wm.apply(update);
                    Ok((module, ext_scope, ext_states))
                })?;
                if let Some((module, ext_scope, ext_states)) = step {
                    let step = ProofStepDelta { module, ext_scope, ext_states, view: StepView::Enable(context) };
                    step_log.lock().expect("proof step log lock").push(Some(Arc::new(Mutex::new(step))));
                }
            }
            Ok(())
        }).ok_or("realization capture has no Lean runtime")?
    }

    fn append<T>(
        &mut self,
        e: &mut Elab<NativeMeta>,
        step_log: &ProofStepLog,
        capture: impl FnOnce(&mut lean_rt::interp::Rt<lean_meta::MetaHost<NativeMeta>>) -> Result<T, String>,
    ) -> Result<(usize, T), String> {
        // A definition-only module never serializes a worker environment.
        // Every consumer, including a linter after an attribute handler,
        // must publish the enable points before advancing the same cursor.
        if self.contexts.as_ref().is_none_or(|pending| !pending.is_empty()) {
            let mut pending = self.contexts.take().ok_or("runtime-local realization context")?;
            self.record_contexts(e, step_log, pending.drain(..))?;
            self.contexts = Some(pending);
        }
        let (module_step, wm_update) = BranchModuleStep::capture_incremental(e, &self.module_wm)?;
        let prev_scope_len = self.scope_len;
        let (value, ext_scope, new_scope_len, ext_states) = lean_meta::with_proof_runtime(e, |rt| {
            let value = capture(rt)?;
            let (ext_scope, new_scope_len) = lean_meta::capture_proof_scope_from(rt, prev_scope_len);
            if new_scope_len < prev_scope_len {
                return Err("proof scope log shrank since previous checkpoint".into());
            }
            let ext_states = BranchExtensionStatesDelta::capture_incremental(rt, &mut self.ext_tracker)?;
            Ok::<_, String>((value, ext_scope, new_scope_len, ext_states))
        }).ok_or("proof capture has no Lean runtime")??;
        self.module_wm.apply(wm_update);
        self.scope_len = new_scope_len;
        let parser = e.parser_view.as_ref().and_then(|view| self.parser.advance(view, &e.m.st.names, self.shared_names));
        let branches = BranchTheorems::capture(&e.m.st, &self.branches, &e.proof_branches);
        self.branches = e.proof_branches.clone();
        let step = Arc::new(Mutex::new(ProofStepDelta {
            module: module_step, ext_scope, ext_states, view: StepView::Command { parser, branches },
        }));
        let target_step = {
            let mut log = step_log.lock().expect("proof step log lock");
            log.push(Some(step));
            log.len()
        };
        Ok((target_step, value))
    }
}

/// Theorem signature and transient header state needed to elaborate one eligible proof body on a worker thread.
pub(super) struct BranchProofSignature {
    pub(super) target_step: usize,
    pub(super) step_log: ProofStepLog,
    transient: BranchTransientHeader,
    native_scope: BranchNativeScope,
    options: BranchScopeOptions,
    body: BranchBodyInputs,
    commit: BranchCommitInputs,
    reference: BranchSyntax,
    expansions: Vec<(BranchSyntax, BranchSyntax)>,
    decl_terms: BranchTerms,
    scope_level_count: usize,
    level_count: usize,
    extra_level_count: usize,
    aux_rec_fvars: Vec<u32>,
    section_fvar_count: usize,
    next_param_idx: u32,
}

impl BranchProofSignature {

    /// Capture the command view shared by proof and linter jobs.
    pub(super) fn capture_env(
        e: &mut Elab<NativeMeta>,
        cap: &mut ProofStepCapture,
        step_log: &ProofStepLog,
    ) -> Result<(usize, BranchTransientHeader, BranchNativeScope, BranchScopeOptions), String> {
        let transient = BranchTransientHeader::capture(e);
        let native_scope = BranchNativeScope::capture(&e.scope, &e.m, &e.file_text)?;
        let (target_step, options) = cap.append(e, step_log, |rt| {
            BranchScopeOptions::capture(rt).map_err(|lean_rt::interp::Trap(message)| message)
        })?;
        Ok((target_step, transient, native_scope, options))
    }

    pub(super) fn capture_incremental(
        e: &mut Elab<NativeMeta>,
        body: &DeclBodyInputs,
        commit: &AsyncProofCommit,
        cap: &mut ProofStepCapture,
        step_log: &ProofStepLog,
    ) -> Result<Self, String> {
        // A body can roll back its caller's realizations. Only start one
        // at a stable boundary, even when the visible memo did not change.
        if !e.held_realizations.is_empty() || !e.realized_undo.is_empty() || !e.realizing.is_empty() {
            return Err("proof signature has an active realization transaction".into());
        }
        let (target_step, transient, native_scope, options) = Self::capture_env(e, cap, step_log)?;

        let extra_ctxs = [commit.fun_lctx];
        let extra_fvars: Vec<u32> = e.aux_rec_decls.iter().map(|&(fv, _)| fv).collect();
        let mut extra_exprs: Vec<crate::expr::Expr> = Vec::with_capacity(e.section_fvars.len() + e.expr_stx.len() + 1);
        extra_exprs.push(commit.ty);
        extra_exprs.extend(e.section_fvars.iter().map(|&(_, ex)| ex));
        extra_exprs.extend(e.expr_stx.iter().copied());
        let body_pkt = BranchBodyInputs::capture_pruned(body, &e.m, &e.file_text, &extra_ctxs, &extra_fvars, &extra_exprs);
        let commit_pkt = BranchCommitInputs::capture(commit, &e.m);
        let syntax = |s| BranchSyntax::capture(s, &e.m.st, &e.file_text);
        let expansions = e.term_reader.expansions.iter().map(|(a, b)| (syntax(a), syntax(b))).collect();
        let mut names = vec![e.decl_name, e.decl_short];
        let scope_level_count = e.scope_level_names.len();
        names.extend(e.scope_level_names.iter().copied());
        let level_count = e.level_names.len();
        names.extend(e.level_names.iter().copied());
        let extra_level_count = e.extra_level_names.len();
        names.extend(e.extra_level_names.iter().copied());
        let mut aux_rec_fvars = Vec::with_capacity(e.aux_rec_decls.len());
        for &(fv, n) in e.aux_rec_decls.iter() {
            aux_rec_fvars.push(fv);
            names.push(n);
        }
        let section_fvar_count = e.section_fvars.len();
        let mut exprs = Vec::with_capacity(section_fvar_count + e.expr_stx.len());
        for &(n, ex) in &e.section_fvars {
            names.push(n);
            exprs.push(ex);
        }
        exprs.extend(e.expr_stx.iter().copied());
        let decl_terms = BranchTerms::capture(&e.m.st, &TermRoots { names, levels: Vec::new(), exprs });
        Ok(Self {
            target_step,
            step_log: Arc::clone(step_log),
            transient,
            native_scope,
            options,
            body: body_pkt,
            commit: commit_pkt,
            reference: syntax(e.get_ref()),
            expansions,
            decl_terms,
            scope_level_count,
            level_count,
            extra_level_count,
            aux_rec_fvars,
            section_fvar_count,
            next_param_idx: e.next_param_idx,
        })
    }

    pub(super) fn advance_worker(
        step_log: &ProofStepLog,
        target_step: usize,
        e: &mut Elab<NativeMeta>,
        cursor: &mut WorkerCursor,
    ) -> Result<(), String> {
        if cursor.step > target_step {
            return Err(format!("proof worker cursor {} exceeds target step {target_step}", cursor.step));
        }
        if cursor.step == target_step {
            return Ok(());
        }
        let pending: Vec<Arc<Mutex<ProofStepDelta>>> = {
            let log = step_log.lock().expect("proof step log lock");
            log[cursor.step..target_step].iter().map(|s| Arc::clone(s.as_ref().expect("pruned proof step delta"))).collect()
        };
        for step in pending {
            let guard = step.lock().expect("proof step delta lock");
            guard.apply_permanent(e, cursor)?;
            cursor.step += 1;
        }
        Ok(())
    }

    pub(super) fn install_transient(self, e: &mut Elab<NativeMeta>) -> Result<(DeclBodyInputs, AsyncProofCommit, SavedOptions), String> {
        self.transient.install_transient(e)?;
        let (options, inherited) = self.options.install();
        e.scope = self.native_scope.replay(&mut e.m, options);
        e.scope.sync(&mut e.m);
        e.m.clear_branch_arena();
        let body = self.body.replay(&mut e.m);
        let commit = self.commit.replay(&mut e.m, &body);
        let reference = self.reference.replay(&mut e.m.st);
        e.replace_ref(reference);
        e.term_reader.expansions = self.expansions.into_iter()
            .map(|(a, b)| (a.replay(&mut e.m.st), b.replay(&mut e.m.st))).collect();
        let roots = self.decl_terms.replay(&mut e.m.st);
        let mut ni = roots.names.into_iter();
        let mut ei = roots.exprs.into_iter();
        e.decl_name = ni.next().unwrap();
        e.decl_short = ni.next().unwrap();
        e.scope_level_names = ni.by_ref().take(self.scope_level_count).collect();
        e.level_names = ni.by_ref().take(self.level_count).collect();
        e.extra_level_names = ni.by_ref().take(self.extra_level_count).collect();
        let aux_rec: Vec<(u32, Name)> = self.aux_rec_fvars.into_iter().map(|fv| (fv, ni.next().unwrap())).collect();
        e.aux_rec_decls = std::rc::Rc::new(aux_rec);
        e.section_fvars = (0..self.section_fvar_count).map(|_| (ni.next().unwrap(), ei.next().unwrap())).collect();
        e.expr_stx = ei.collect();
        e.next_param_idx = self.next_param_idx;
        Ok((body, commit, inherited))
    }
}

#[cfg(test)]
mod tests {
    use super::{BranchProofSignature, ProofStepDelta};

    #[test]
    fn signature_packet_crosses_a_thread_boundary() {
        fn assert_send<T: Send>() {}
        assert_send::<BranchProofSignature>();
        assert_send::<ProofStepDelta>();
    }
}
