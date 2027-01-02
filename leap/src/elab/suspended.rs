//! The declaration whose term or tactic runs a command (`liftCommandElabM`, `elabCommand`), set aside while the command
//! is elaborated. Lean's `TermElabM` state and context belong to the declaration, and the command's own declarations
//! start with fresh ones. The engine keeps one of each, which a command's declarations clear (`Elab::reset`).
use super::{decl, do_elab, let_rec, level_errors, lean_meta, module_list, mvar_errors};
use super::{AuxRegistration, CommandAuxCommit, Elab, Pending, StuckTCMVars, Synth, SynthRefs};
use crate::{core::Core, expr::Expr, name::Name, syntax::Syntax};
use std::mem::{replace, take};

pub(super) struct SuspendedDeclaration<C: Core> {
    decl_name: Name,
    decl_short: Name,
    level_names: super::level_names::LevelNames,
    next_param_idx: u32,
    section_fvars: Vec<(Name, Expr)>,
    decl_doc_lctx: Option<(crate::meta::Ctx, u64)>,
    let_recs_to_lift: Vec<Vec<let_rec::LetRecToLift>>,
    target_height: Option<(Name, u32)>,
    aux_rec_decls: std::rc::Rc<Vec<(u32, Name)>>,
    pending: Pending,
    level_errors: level_errors::LevelErrors,
    synth: Synth,
    synth_refs: SynthRefs,
    stuck_tc_mvars: StuckTCMVars,
    mvar_errors: mvar_errors::MVarErrors,
    errors: Vec<String>,
    expr_stx: Vec<Expr>,
    fixed_elabs: (usize, Vec<do_elab::FixedElab<C>>),
    do_actions: (usize, Vec<do_elab::DoAction<C>>),
    term_reader: lean_meta::TermReader,
    auto_bound: Option<Vec<Expr>>,
    auto_bound_forbidden: Vec<Name>,
    aux_decls: module_list::SuspendedList<decl::AuxDecl>,
    command_aux_commits: Vec<CommandAuxCommit>,
    aux_restore: Vec<AuxRegistration>,
    pending_matcher: Option<(decl::AuxDecl, Option<crate::info::Red>)>,
    branch_decls: rustc_hash::FxHashSet<Name>,
    branch_realized: rustc_hash::FxHashSet<Name>,
    outer_realized: rustc_hash::FxHashSet<Name>,
    proof_exports: rustc_hash::FxHashMap<Name, crate::modules::Exported>,
    realized_undo: Vec<super::RealizationUndo>,
    replayed: Vec<Name>,
    proof_branch_starts: rustc_hash::FxHashMap<Name, usize>,
    incremental_by: Option<Syntax>,
    tactic_lctx: Option<crate::meta::Ctx>,
    flags: Flags,
}

/// The flags of the declaration's `Term.Context` and `Tactic.Context` that a command's declarations start afresh with.
struct Flags {
    may_postpone: bool,
    err_to_sorry: bool,
    tactic_recover: bool,
    heed_elab_as_elim: bool,
    in_pattern: bool,
    holes_as_synthetic_opaque: bool,
    ignore_tc_failures: bool,
    save_rec_app_syntax: bool,
    tac_incremental: bool,
}

impl<C: Core> Elab<C> {
    /// Set the declaration being elaborated aside for a command that Lean code runs.
    pub(super) fn suspend_declaration(&mut self) -> SuspendedDeclaration<C> {
        let fixed_base = self.fixed_elab_base;
        let action_base = self.do_action_base;
        self.fixed_elab_base += self.fixed_elabs.len();
        self.do_action_base += self.do_actions.len();
        SuspendedDeclaration {
            decl_name: replace(&mut self.decl_name, Name::ANON),
            decl_short: replace(&mut self.decl_short, Name::ANON),
            level_names: take(&mut self.level_names),
            next_param_idx: replace(&mut self.next_param_idx, 1),
            section_fvars: take(&mut self.section_fvars),
            decl_doc_lctx: take(&mut self.decl_doc_lctx),
            let_recs_to_lift: take(&mut self.let_recs_to_lift),
            target_height: take(&mut self.target_height),
            aux_rec_decls: take(&mut self.aux_rec_decls),
            pending: take(&mut self.pending),
            level_errors: take(&mut self.level_errors),
            synth: take(&mut self.synth),
            synth_refs: take(&mut self.synth_refs),
            stuck_tc_mvars: take(&mut self.stuck_tc_mvars),
            mvar_errors: take(&mut self.mvar_errors),
            errors: take(&mut self.errors),
            expr_stx: take(&mut self.expr_stx),
            fixed_elabs: (fixed_base, take(&mut self.fixed_elabs)),
            do_actions: (action_base, take(&mut self.do_actions)),
            term_reader: take(&mut self.term_reader),
            auto_bound: take(&mut self.auto_bound),
            auto_bound_forbidden: take(&mut self.auto_bound_forbidden),
            aux_decls: self.aux_decls.suspend(),
            command_aux_commits: take(&mut self.command_aux_commits),
            aux_restore: take(&mut self.aux_restore),
            pending_matcher: take(&mut self.pending_matcher),
            branch_decls: self.branch_decls.clone(),
            branch_realized: self.branch_realized.clone(),
            outer_realized: {
                let branch = if self.on_proof_branch() { self.branch_realized.clone() } else { Default::default() };
                replace(&mut self.outer_realized, branch)
            },
            // The command starts in the declaration's environment, whose exported view has these: only the declaration's end takes
            // them out of it.
            proof_exports: take(&mut self.proof_exports),
            realized_undo: take(&mut self.realized_undo),
            replayed: take(&mut self.replayed),
            proof_branch_starts: take(&mut self.proof_branch_starts),
            incremental_by: take(&mut self.incremental_by),
            tactic_lctx: take(&mut self.tactic_lctx),
            flags: Flags {
                may_postpone: replace(&mut self.may_postpone, true),
                err_to_sorry: replace(&mut self.err_to_sorry, true),
                tactic_recover: replace(&mut self.tactic_recover, true),
                heed_elab_as_elim: replace(&mut self.heed_elab_as_elim, true),
                in_pattern: replace(&mut self.in_pattern, false),
                holes_as_synthetic_opaque: replace(&mut self.holes_as_synthetic_opaque, false),
                ignore_tc_failures: replace(&mut self.ignore_tc_failures, false),
                save_rec_app_syntax: replace(&mut self.save_rec_app_syntax, true),
                tac_incremental: replace(&mut self.tac_incremental, false),
            },
        }
    }

    /// Go on with the declaration `suspend_declaration` set aside. What the command added to the environment stays: its
    /// realizations are on the declaration's branch, and its registrations are undone with the declaration's.
    pub(super) fn resume_declaration(&mut self, outer: SuspendedDeclaration<C>) {
        self.decl_name = outer.decl_name;
        self.decl_short = outer.decl_short;
        self.level_names = outer.level_names;
        self.next_param_idx = outer.next_param_idx;
        self.section_fvars = outer.section_fvars;
        self.decl_doc_lctx = outer.decl_doc_lctx;
        self.let_recs_to_lift = outer.let_recs_to_lift;
        self.target_height = outer.target_height;
        self.aux_rec_decls = outer.aux_rec_decls;
        self.pending = outer.pending;
        self.level_errors = outer.level_errors;
        self.synth = outer.synth;
        self.synth_refs = outer.synth_refs;
        self.stuck_tc_mvars = outer.stuck_tc_mvars;
        self.mvar_errors = outer.mvar_errors;
        self.errors = outer.errors;
        self.expr_stx = outer.expr_stx;
        (self.fixed_elab_base, self.fixed_elabs) = outer.fixed_elabs;
        (self.do_action_base, self.do_actions) = outer.do_actions;
        self.term_reader = outer.term_reader;
        self.auto_bound = outer.auto_bound;
        self.auto_bound_forbidden = outer.auto_bound_forbidden;
        self.aux_decls.resume(outer.aux_decls);
        self.command_aux_commits = outer.command_aux_commits;
        let registrations = replace(&mut self.aux_restore, outer.aux_restore);
        self.aux_restore.extend(registrations);
        self.pending_matcher = outer.pending_matcher;
        self.branch_decls.extend(outer.branch_decls);
        self.branch_realized.extend(outer.branch_realized);
        self.outer_realized = outer.outer_realized;
        self.proof_exports.extend(outer.proof_exports);
        let realized = replace(&mut self.realized_undo, outer.realized_undo);
        self.realized_undo.extend(realized);
        let replayed = replace(&mut self.replayed, outer.replayed);
        self.replayed.extend(replayed);
        self.proof_branch_starts.extend(outer.proof_branch_starts);
        self.incremental_by = outer.incremental_by;
        self.tactic_lctx = outer.tactic_lctx;
        self.may_postpone = outer.flags.may_postpone;
        self.err_to_sorry = outer.flags.err_to_sorry;
        self.tactic_recover = outer.flags.tactic_recover;
        self.heed_elab_as_elim = outer.flags.heed_elab_as_elim;
        self.in_pattern = outer.flags.in_pattern;
        self.holes_as_synthetic_opaque = outer.flags.holes_as_synthetic_opaque;
        self.ignore_tc_failures = outer.flags.ignore_tc_failures;
        self.save_rec_app_syntax = outer.flags.save_rec_app_syntax;
        self.tac_incremental = outer.flags.tac_incremental;
    }
}
