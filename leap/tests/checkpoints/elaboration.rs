#[test]
fn synchronous_auxiliary_declarations_see_their_checked_prefix() {
    check_project(&[("CompPoly", include_str!("../fixtures/synchronous_auxiliary_declarations.lean"))]);
}

#[test]
fn nested_term_elaborators_see_the_callers_extension_state() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/term_elab_caller_extensions_producer.lean")),
        ("CompPoly", include_str!("../fixtures/term_elab_caller_extensions_consumer.lean")),
    ]);
}

#[test]
fn scoped_reducibility_is_exported_and_ends_with_its_scope() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/scoped_reducibility_producer.lean")),
        ("CompPoly", include_str!("../fixtures/scoped_reducibility_consumer.lean")),
    ]);
}

#[test]
fn by_elab_runs_bracketed_and_indented_sequences() {
    check_project(&[("Aeneas", include_str!("../fixtures/by_elab.lean"))]);
}

#[test]
fn synthesis_scope_keeps_outer_pending_metavariables_out() {
    check_project(&[("CompPoly", include_str!("../fixtures/synthesis_scope_pending.lean"))]);
}

/// A postponed term keeps its info hole for the tactics and variable uses recorded when it resumes.
#[test]
fn postponed_term_keeps_its_info_hole() {
    check_project(&[("CompPoly", include_str!("../fixtures/postponed_term_info_hole.lean"))]);
}

/// AutoTry runs with the metavariable context kept by a native unsolved-goals message.
#[test]
fn auto_try_message_goal() {
    check_project(&[("CompPoly", include_str!("../fixtures/auto_try_message_goal.lean"))]);
}

/// A double-quoted name in an exported declaration resolves outside the exporting scope, as stock's does: it may name
/// a constant the module only meta-imports.
#[test]
fn quoted_names_resolve_outside_the_exporting_scope() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/quoted_name_meta_import_producer.lean")),
        ("CompPoly", include_str!("../fixtures/quoted_name_meta_import.lean")),
    ]);
}

/// A pattern variable a match leaves inaccessible, in a later field's type inside a `let`, is erased of its annotation
/// as Lean's `eraseInaccessibleAnnotations` erases every subterm's: Qq unquotes its occurrences as one term.
#[test]
fn inaccessible_annotations_are_erased_inside_lets() {
    check_project(&[("CompPoly", include_str!("../fixtures/inaccessible_in_let.lean"))]);
}

/// `@(t)` elaborates `t`, a macro's expansion included, without implicit lambdas.
#[test]
fn explicit_terms_expand_macros_without_implicit_lambdas() {
    check_project(&[("CompPoly", include_str!("../fixtures/explicit_macro_expansion.lean"))]);
}

/// Expected type propagation instantiates the function type before the next explicit argument: a function argument
/// keeps the beta redex of an earlier argument substituted into its expected type's unfolding.
#[test]
fn fun_argument_keeps_beta_redex() {
    check_project(&[("CompPoly", include_str!("../fixtures/fun_arg_beta_redex.lean"))]);
}

/// A failing structure command's handlers take up the records logged since it began, not its predecessors': the
/// module fails with the command's own error.
#[test]
fn structure_handlers_take_their_command_records() {
    // The module fails, so it is no reference of its own: it is compared with the pinned project's module of its name,
    // one whose imports are in the project's dependency set.
    let module = "CompPoly.Data.Classes.LawfulBEq";
    let project = fixture_on_stock(&[(module, include_str!("../fixtures/structure_handler_records.lean"))], &[module]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, module, &[]);
    let row = rows(&out).into_iter().find(|r| r["module"] == module).unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!(row["status"], "failed", "{row}\n{stderr}");
    let reason = row["reason"].as_str().unwrap();
    assert!(reason.starts_with("Type mismatch") && !reason.contains("meta layer"), "{reason}");
}

/// A message is formatted in the environment it was logged in, the scoped notation of an `open … in` in force, though
/// it is reported after the scope ends; a message of a branch a backtracking point drops is not reported.
#[test]
fn messages_format_in_their_logged_scope() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/scoped_notation_messages.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert_eq!(messages, include_str!("../fixtures/scoped_notation_messages.messages"));
}

/// An exception a Lean term elaborator throws keeps its message data and reference in the native elaborator: logged at
/// the command for a reference with no position, at its reference otherwise, its terms printed by Lean's formatter. The
/// fixture's `#guard_msgs` hold stock's messages and positions.
#[test]
fn thrown_term_errors_keep_message_and_reference() {
    check_project(&[("CompPoly", include_str!("../fixtures/thrown_term_errors.lean"))]);
}

/// A parser function defined by a `partial def` that refers to itself through the parser it is the function of
/// reads as a cyclic parser, which quotations of it parse with.
#[test]
fn self_referential_parser_fn_reads() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/recursive_parser_fn.lean"))]);
}

/// A nested occurrence whose container's parameter is a lambda has its auxiliary's minor premises, named and kinded as
/// the container's constructors, and the next auxiliary keeps its own: `Star.refl`'s binder stays explicit.
#[test]
fn nested_lambda_parameter_minors() {
    check_project(&[("CompPoly", include_str!("../fixtures/nested_lambda_parameter_minors.lean"))]);
}

/// Compiled code that applies an erased proof gets the erased value back.
#[test]
fn erased_proof_application() {
    check_project(&[("CompPoly", include_str!("../fixtures/erased_proof_application.lean"))]);
}

/// `suppress_compilation`'s local command elaborator of declarations, a dependency's, elaborates the module's
/// declarations as stock does: a declaration named `A.b` inside namespace `A`, each `def` noncomputable, and the local
/// attributes Lean's `elabDeclaration` gives in force.
#[test]
fn suppress_compilation_elaborates_declarations() {
    check_project(&[("CompPoly", include_str!("../fixtures/suppress_compilation.lean"))]);
}

#[test]
fn direct_declaration_uses_the_callers_command_state() {
    check_project(&[("CompPoly", include_str!("../fixtures/forwarded_declaration.lean"))]);
}

/// A synchronous `addDecl` of a decidability instance applied to its arguments in the wrong order is refused, as
/// stock refuses it, for a concrete instance and for an instance hypothesis over a relation; in order, it is accepted.
/// Lean code's synchronous `addDecl` of `Nat.decLt` with its arguments swapped, at a `Π` type and at `DecidableRel`,
/// throws the kernel's refusal at the call, as stock's does; in order it returns.
#[test]
fn swapped_decidability_probe_throws_at_the_call() {
    check_project(&[("CompPoly", include_str!("../fixtures/decidable_swapped_probe.lean"))]);
}

#[test]
fn swapped_decidability_arguments_are_refused() {
    check_project(&[("CompPoly", include_str!("../fixtures/decidable_swapped_arguments.lean"))]);
}

/// A definition's inline proofs compare free, as a theorem's proof does: the fixture's build adopted as stock's, the
/// same definition with another inline proof in its structural recursion's functional (`_f`) is compatible with it,
/// though the proofs mention other definitions and so give the functional and the definition other heights. The other
/// proof runs the same tactics, so the module's extra module uses stay stock's.
#[test]
fn inline_proofs_compare_free() {
    let source = include_str!("../fixtures/inline_proof_free.lean");
    let project = fixture(&[("CompPoly", source)]);
    let variant = source.replace("by have := (inlineProofDown n).2; omega", "by have := (inlineProofDown n).2; have := Nat.zero_le n; omega");
    assert_ne!(variant, source);
    std::fs::write(project.0.join("CompPoly.lean"), variant).unwrap();
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[]);
    let row = rows(&out).into_iter().find(|r| r["module"] == "CompPoly").unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!(row["compatible"], true, "{row}\n{stderr}");
}

/// The instance check after a `CoeFun` answer compares beta-reduced argument types, as Lean's `checkApp` does.
#[test]
fn instance_check_compares_beta_reduced_argument_types() {
    check_project(&[("CompPoly", include_str!("../fixtures/coe_fun_dependent_outer_mvar.lean"))]);
}

/// `isDefEq` fails with the error inferring a type raises in its proof irrelevance check, as Lean's `isProof` does:
/// under an unfolding predicate that hides `DecidableLT`, `inst 1 2` has no type.
#[test]
fn defeq_fails_with_the_type_inference_error() {
    check_project(&[("CompPoly", include_str!("../fixtures/defeq_infer_error.lean"))]);
}

/// The declaration ranges of the macros `macro_rules`, `macro`, `notation` and `infixl` declare: a `macro_rules`'s and
/// a `macro`'s start at their keyword, past their documentation and modifiers; a notation's cover the whole command.
#[test]
fn macro_declaration_ranges() {
    check_project(&[("CompPoly", include_str!("../fixtures/macro_rules_decl_ranges.lean"))]);
}

/// A mutual block's non-recursive first declaration is added before the cliques after it are, as `addNonRec` adds it.
#[test]
fn mutual_non_recursive_first_declaration_is_visible_to_later_cliques() {
    check_project(&[("CompPoly", include_str!("../fixtures/mutual_nonrec_first.lean"))]);
}

/// `getFunInfo` of a constant whose realizations are enabled, at universe metavariables of the caller's context: its
/// realization context sees them as Lean's does (an argument of type `α : Sort ?u` is no proof).
#[test]
fn fun_info_at_level_metavariables() {
    check_project(&[("CompPoly", include_str!("../fixtures/fun_info_level_mvars.lean"))]);
}

/// A syntax command's declarations take the scope's options, not those an earlier `set_option … in` left.
#[test]
fn syntax_command_scope_options() {
    check_project(&[("CompPoly", include_str!("../fixtures/local_notation_scope_options.lean"))]);
}

/// A scoped command keeps free-variable uses in the same info-tree conversion as their binders.
#[test]
fn scoped_variable_use_info() {
    check_project(&[("CompPoly", include_str!("../fixtures/scoped_variable_use.lean"))]);
}

/// A namespaced instance's selection range is its whole `declId`, universe parameters included.
#[test]
fn namespaced_instance_selection_covers_universes() {
    check_project(&[("CompPoly", include_str!("../fixtures/instance_universe_selection.lean"))]);
}

#[test]
fn dotted_declarations_use_their_namespace() {
    check_project(&[("CompPoly", include_str!("../fixtures/dotted_declarations.lean"))]);
}

/// Lean code's `addDecl` exports a private declaration as is under `backward.privateInPublic`: a private definition's
/// `simps` lemma is visible to public declarations.
#[test]
fn private_in_public_lean_add_decl() {
    check_project(&[("CompPoly", include_str!("../fixtures/private_in_public_simps.lean"))]);
}

/// `resolvePrivateName` answers also for a name that no private name in the table begins like: reserved names, constants that
/// Lean code holds, another module's header.
#[test]
fn private_names_without_a_declaration_resolve() {
    check_project(&[("Aeneas", include_str!("../fixtures/private_names_without_a_declaration.lean"))]);
}

/// A private name that the proof of a theorem declares resolves right after the theorem, for Lean code and in a term.
#[test]
fn private_names_of_a_pending_proof_resolve() {
    check_project(&[("Aeneas", include_str!("../fixtures/private_names_of_a_pending_proof.lean"))]);
}

/// A term postpones when its expected type's reducible weak head normal form is a metavariable application.
#[test]
fn postpone_at_reducible_mvar_head() {
    check_project(&[("CompPoly", include_str!("../fixtures/postpone_reducible_mvar_head.lean"))]);
}

/// A metavariable Lean's `elimMVarDeps` declared keeps its `numScopeArgs`, so the engine's constant approximation of
/// an application of it to arguments that differ (`isDefEqMVarSelf`) applies after more abstractions.
#[test]
fn lean_mvar_decl_keeps_scope_args() {
    check_project(&[("CompPoly", include_str!("../fixtures/qq_match_scope_args.lean"))]);
}

/// `Expr.containsFVar` on a term that shares its subterms, directly and as `fun_prop` calls it, agrees with stock's.
#[test]
fn contains_fvar_on_shared_terms() {
    check_project(&[("CompPoly", include_str!("../fixtures/contains_fvar_shared.lean"))]);
}

/// A notation whose right-hand side has a choice node mentioning a variable in each alternative (`{x}`) gets its
/// unexpander: the duplicate-antiquotation check visits a choice's first alternative only.
#[test]
fn notation_unexpander_counts_a_choice_once() {
    check_project(&[("CompPoly", include_str!("../fixtures/notation_unexpander_choice_antiquot.lean"))]);
}

/// `isDefEq`'s offset check looks at the right side only when the left is an offset or a numeral: the instance check
/// of an `Add.add` whose instance waits on the search's own instance problem would throw `isDefEqStuck` there, and
/// type class resolution then report the problem stuck.
#[test]
fn offset_check_leaves_the_right_side_alone() {
    check_project(&[("CompPoly", include_str!("../fixtures/offset_stuck_instance.lean"))]);
}

/// An exposed declaration's body is elaborated in the public scope, where a definition whose body is not exposed does
/// not unfold.
#[test]
fn exposed_body_hides_definitions() {
    check_project(&[("CompPoly", include_str!("../fixtures/exposed_body_hides_definitions.lean"))]);
}

/// A type inferred at transparency `all` is not reused at `default`: the inference cache is keyed by the transparency
/// `withInferTypeConfig` puts in force.
#[test]
fn infer_type_cache_keeps_transparency() {
    check_project(&[("Aeneas", include_str!("../fixtures/infer_type_cache_transparency.lean"))]);
}

/// Unification's quick check compares terms as Lean's `Expr.eqv` does, up to binder names: one `Meta.isDefEq` node.
#[test]
fn defeq_quick_ignores_binder_names() {
    check_project(&[("Aeneas", include_str!("../fixtures/defeq_quick_binder_names.lean"))]);
}

/// A declaration's body context strips its locals' type annotations under the same FVarIds, so instance answers the
/// header found are cached for the body, with the header's binder names.
#[test]
fn synth_cache_spans_cleaned_locals() {
    check_project(&[("Aeneas", include_str!("../fixtures/synth_cache_cleaned_locals.lean"))]);
}

/// `simp`'s comparisons see through the local definitions of its `zetaDeltaSet`, not through those it unfolds.
#[test]
fn simp_compares_under_its_own_zeta_delta_set() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/simp_zeta_delta_set.lean"))]);
}

/// Typeclass search stays within the default heartbeat budget when a local `let` or `have` carries a delayed proof.
#[test]
fn delayed_let_value_does_not_exhaust_synth_heartbeats() {
    check_project(&[("Aeneas", include_str!("../fixtures/delayed_let_synth_budget.lean"))]);
}

/// Instance retrieval keeps a goal's candidates per reduction settings: a let-bound type a search under simp's
/// `zetaDelta := false` left folded unfolds in a later search under `zetaDelta := true`.
#[test]
fn instance_candidates_follow_zeta_delta() {
    check_project(&[("CompPoly", include_str!("../fixtures/instance_candidates_zeta_delta.lean"))]);
}

/// `instantiateMVars` and `instantiateLevelMVars` rebuild a level Lean code made with the C++ `mk_max`, which keeps
/// `max 1 (u+1)`.
#[test]
fn instantiate_level_mvars_keeps_cpp_max() {
    check_project(&[("Aeneas", include_str!("../fixtures/instantiate_level_mvars_cpp_max.lean"))]);
}

/// An `Elab.step` trace prints a missing expected type as `<not-available>`.
#[test]
fn elab_step_trace_prints_missing_expected_type() {
    check_project(&[("CompPoly", include_str!("../fixtures/elab_step_trace_no_expected_type.lean"))]);
}

/// `open _root_.A in` opens the root namespace `A`.
#[test]
fn open_root_namespace_in() {
    check_project(&[("CompPoly", include_str!("../fixtures/open_root_namespace.lean"))]);
}

/// A scoped instance named `A.b` outside any namespace is declared in namespace `A`.
#[test]
fn scoped_instance_with_namespaced_name() {
    check_project(&[("CompPoly", include_str!("../fixtures/scoped_instance_namespaced_name.lean"))]);
}

/// A macro's `Macro.trace` messages are traced after its expansion.
#[test]
fn macro_trace_messages_are_traced() {
    check_project(&[("Aeneas", include_str!("../fixtures/macro_trace_messages.lean"))]);
}

/// A constructor's unassigned metavariables become fields (`extraCtorParams`), the constructor's own parameters
/// excepted: a field whose type is such a parameter's metavariable keeps it, and the declaration reports what it could
/// not synthesize.
#[test]
fn extra_ctor_params_except_ctor_params() {
    check_project(&[("CompPoly", include_str!("../fixtures/ctor_param_mvar_field.lean"))]);
}

/// The hypotheses of a match's equations are about the parameters in force, whichever of them their types depend on.
#[test]
fn overlapping_patterns_on_dependent_families_have_equations() {
    check_project(&[("CompPoly", include_str!("../fixtures/match_overlap_types.lean"))]);
}

/// `match`'s `withToClear` keeps a generalized variable the alternative's type may depend on through a metavariable.
#[test]
fn match_keeps_variables_the_type_may_depend_on() {
    check_project(&[("CompPoly", include_str!("../fixtures/match_keeps_generalized_var.lean"))]);
}

/// `deprecated_syntax`'s warning at each elaboration step of a deprecated kind, in terms, tactics and commands: at the
/// syntax the user wrote, else at the macro that produced it.
#[test]
fn deprecated_syntax_warns_at_each_step() {
    check_project(&[("Aeneas", include_str!("../fixtures/deprecated_syntax_steps.lean"))]);
}

/// The native elaborator's info trees name their universe metavariables `_uniq.n`, as Lean's name generator does.
#[test]
fn info_tree_variables_take_uniq_names() {
    check_project(&[("CompPoly", include_str!("../fixtures/info_tree_uniq_names.lean"))]);
}

/// `isExprDefEqAuxImpl`'s `Meta.isDefEq` trace node for each unification, with a metavariable application's
/// assignability.
#[test]
fn is_def_eq_traces() {
    check_project(&[("Aeneas", include_str!("../fixtures/is_def_eq_traces.lean"))]);
}

/// A `let rec`'s parameters are the variables its value uses, for the unused variables linter.
#[test]
fn let_rec_parameter_info() {
    check_project(&[("CompPoly", include_str!("../fixtures/let_rec_parameter_info.lean"))]);
}

/// Syntax commands (`elab`, `elab_rules`) wrap their bodies in `BodyInfo` like `def`, so `let rec` parameters
/// inside `do` with tactics match stock's `unusedVariables` linter while genuine unused variables still warn.
#[test]
fn elab_let_rec_body_info() {
    check_project(&[("CompPoly", include_str!("../fixtures/elab_let_rec_body_info.lean"))]);
}

/// A delayed let value records the uses of its binders when it is elaborated after the body.
#[test]
fn let_delayed_binder_info() {
    check_project(&[("CompPoly", include_str!("../fixtures/let_delayed_binder_info.lean"))]);
}

/// An erased variable without a type ascription: `withErasedProj` instantiates its carried binding's type.
#[test]
fn erased_variable_without_ascription() {
    check_project(&[("CompPoly", include_str!("../fixtures/erased_unannotated.lean"))]);
}

/// Lean code's `elabTerm` resolves names in its Core reader's `currNamespace`.
#[test]
fn lean_code_elaborates_in_its_namespace() {
    check_project(&[("Aeneas", include_str!("../fixtures/caller_namespace.lean"))]);
}

/// A term macro's expansion is elaborated under a term node of the macro, and an elaborator that does not take the
/// syntax leaves no node.
#[test]
fn macro_expansion_under_its_term_node() {
    check_project(&[("CompPoly", include_str!("../fixtures/macro_term_info.lean"))]);
}

/// The delaborator's syntax, whose synthetic positions grow beyond 32 bits with a term's depth, elaborates.
#[test]
fn delaborated_syntax_with_large_positions() {
    check_project(&[("Aeneas", include_str!("../fixtures/delab_large_positions.lean"))]);
}

/// The trees the native elaborator hands Lean code (`#check`'s `elabTerm`) show their terms' types under the
/// assignments Lean code's later synthesis makes (the coercions' `Int`).
#[test]
fn handed_tree_types() {
    check_project(&[("CompPoly", include_str!("../fixtures/handed_tree_types.lean"))]);
}

/// `method_specs` on a definition whose type is not a class names that type, as `getMethodSpecsInfo` does.
#[test]
fn method_specs_non_class() {
    check_project(&[("CompPoly", include_str!("../fixtures/method_specs_non_class.lean"))]);
}

/// An example elaborates the section variables in the scope's universe names, a `universe` among them.
#[test]
fn example_section_variables_take_scope_universes() {
    check_project(&[("CompPoly", include_str!("../fixtures/example_section_universe.lean"))]);
}

/// A body's own universe names are free again once it ends: a universe that the header leaves open can get the same one.
#[test]
fn a_body_and_its_header_can_share_a_universe_name() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/body_universe_names.lean"))]);
}

/// Each part of a declaration knows the universe names of its own scope, no more and no fewer.
#[test]
fn universe_names_end_with_their_scope() {
    check_project(&[("CompPoly", include_str!("../fixtures/universe_names_scope.lean"))]);
}

/// `decreasing_by` and `where … finally` run in term elaborations of their own, which know no universe names and number theirs anew.
#[test]
fn proofs_after_a_declaration_start_without_universe_names() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/universe_names_fresh.lean"))]);
}

/// `instantiateMVars` of a metavariable Lean code assigned is the value it assigned, the same object wherever the
/// metavariable occurs; a term's own subterms and the values the unifier assigned stay the objects Lean holds, in
/// `instantiateMVars` and in the body `mkLambdaFVars` closes (grind's pointer-keyed tables rely on it).
#[test]
fn instantiate_mvars_sharing() {
    check_project(&[("CompPoly", include_str!("../fixtures/instantiate_mvars_sharing.lean"))]);
}

/// The fast import parser and the state parser agree on names, flags and diagnostic positions.
#[test]
fn parse_imports() {
    check_project(&[("CompPoly", include_str!("../fixtures/parse_imports.lean"))]);
}

#[test]
fn unassigned_metavariables_follow_the_callers_assignments() {
    check_project(&[("CompPoly", include_str!("../fixtures/unassigned_metavariables.lean"))]);
}

/// `inferType` of a free variable outside the local context throws: a variable that escaped its `withLetDecl` has no type.
#[test]
fn infer_fvar_scope() {
    check_project(&[("Aeneas", include_str!("../fixtures/infer_fvar_scope.lean"))]);
}

/// `pp.macroStack` adds the macro stack an error was thrown under to its message.
#[test]
fn macro_stack() {
    check_project(&[("CompPoly", include_str!("../fixtures/macro_stack.lean"))]);
}

/// A syntax-extending command traces the commands it expands to and their definitions' bodies.
#[test]
fn syntax_command_traces() {
    check_project(&[("Aeneas", include_str!("../fixtures/syntax_command_traces.lean"))]);
}

/// An instance found through a local instance whose type leaves a universe open fixes that universe (`check` in
/// `applyAbstractResult?`), also when the answer comes from another declaration's search.
#[test]
fn xcache_hit_fixes_local_instance_levels() {
    check_project(&[("CompPoly", include_str!("../fixtures/xcache_hit_level_check.lean"))]);
}

/// A `let rec` whose body elaboration postponed records its value as a metavariable delayed-assigned over the
/// parameters; the unused variables linter instantiates it through the info trees' metavariable context, so the
/// variables the body uses are used, as in stock. Its inferred type mentions no `let` of the enclosing body.
#[test]
fn postponed_let_rec_bodies_use_their_variables() {
    let project = check_project(&[("AeneasMeta", include_str!("../fixtures/let_rec_postponed_uses.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/AeneasMeta.messages")).unwrap_or_default();
    assert!(!messages.contains("is not explicitly referenced"), "{messages}");
}

/// A Lean command elaborator of a module the build compiled elaborates a parser declaration it made
/// (`elabCommand` of an `@[term_parser]` definition), as StrataDDM's `declare_tagged_region` does.
#[test]
fn lean_command_elaborates_parser_declaration() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/tagged_region_a.lean")),
        ("CompPoly", include_str!("../fixtures/tagged_region_root.lean")),
    ]);
}

/// Unifying a `let`-bound structure through a projection chain must reuse `defeq_local` across
/// rolled-back speculative checkpoints instead of re-evaluating the chain exponentially.
#[test]
fn let_subalgebra_tc_stays_within_stock_budget() {
    check_project(&[("CompPoly", include_str!("../fixtures/let_subalgebra_tc_budget.lean"))]);
}

/// `cmd₁ in cmd₂` and `mutual` preambles run their inner commands with nested deriving handlers so
/// instances derived in `cmd₁` (e.g. `deriving instance Repr for ModuleDoc in inductive … deriving Repr`)
/// are visible to `cmd₂` and its deriving handlers.
#[test]
fn deriving_instance_in_command_visible_to_body_deriving() {
    check_project(&[("CompPoly", include_str!("../fixtures/deriving_in_cmd.lean"))]);
}

/// Rolling back speculative environment checkpoints (`mk_instance_name`, `with_discarded_environment`) must also
/// roll back `marked_meta` so re-declaring an auto-param `_auto_N` on the real declaration still emits its
/// `meta` record.
#[test]
fn section_auto_param_anon_instance_keeps_meta_record() {
    check_project(&[("CompPoly", include_str!("../fixtures/section_auto_param_anon_instance.lean"))]);
}

/// `Nat` options beyond a machine word (`synthInstance.maxSize`, `maxHeartbeats`, `maxRecDepth`) are limits nothing
/// reaches, as Lean's unbounded `Nat`s are.
#[test]
fn nat_options_beyond_u64() {
    check_project(&[("CompPoly", include_str!("../fixtures/nat_options_beyond_u64.lean"))]);
}

/// `sparseCasesOnCacheExt` keys on `isModule && !isExporting` rather than `isPrivateName`, so private
/// declarations in non-`module` files share their `_sparseCasesOn` and matcher, while `module` files isolate
/// non-exporting and exporting sparse `casesOn` combinators.
#[test]
fn private_sparse_cases_on_cache_privacy() {
    check_project(&[("CompPoly", include_str!("../fixtures/private_sparse_cases_on_reuse.lean"))]);
    check_project(&[("CompPoly", include_str!("../fixtures/private_sparse_cases_on_module.lean"))]);
}

/// `ident.` and `(term).` (`Term.completion`, `Term.pipeCompletion`): the missing field's error, as stock reports it.
#[test]
fn dangling_dot_completion() {
    check_project(&[("CompPoly", include_str!("../fixtures/dangling_dot_completion.lean"))]);
}

/// `warn.classDefReducibility` is reported at the declaration's whole command, doc comment and modifiers included, or
/// at the `mutual` block, as `elabMutualDef` logs it.
#[test]
fn class_def_warning_at_command() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/class_def_warning_ref.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    let starts: Vec<&str> = messages.lines().filter(|l| l.contains("of class type is semireducible"))
        .filter_map(|l| l.split('-').next()).collect();
    assert_eq!(starts, ["4:0", "8:0", "11:0", "11:0"], "{messages}");
}

/// The parameters a mutual `partial def`'s `let rec` uses only in its `do` block are used: no unused-variable warning,
/// as stock gives none (StrataDDM.Format's `formatArguments`).
#[test]
fn let_rec_do_block_uses_parameters() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/let_rec_do_uses.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap_or_default();
    assert!(!messages.contains("is not explicitly referenced"), "{messages}");
}

/// A mutual block declared under the kernel's copies of names another module also declares (`Tree`) refers to its
/// members by their display names: its `_unsafe_rec` clique builds and kernel-checks.
#[test]
fn a_mutual_block_under_copied_names_refers_to_its_members_by_their_copies() {
    check_project(&[("CompPoly", include_str!("../fixtures/nested_structural_unsafe_rec.lean"))]);
}

#[test]
fn hygienic_structure_helpers_are_named_before_the_macro_scopes() {
    check_project(&[("Aeneas", include_str!("../fixtures/hygienic_structure_names.lean"))]);
}

/// A term elaborator that declines after elaborating a subterm takes the subterm's pending instance problem and logged
/// error with it.
#[test]
fn declining_term_elaborator_restores_pending_work() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/term_elab_decline_producer.lean")),
        ("CompPoly", include_str!("../fixtures/term_elab_decline_consumer.lean")),
    ]);
}

/// The expansions of Lean's core macros have the positions Lean gives them, and code that a deriving handler makes expands as code from a file.
#[test]
fn core_macros_expand_with_their_positions() {
    check_project(&[("CompPoly", include_str!("../fixtures/core_macro_positions.lean"))]);
}

/// The tactics that Lean defines as macros, and `match`, `intro` and others that elaborate a quotation, leave Lean's
/// goals and report their errors where Lean does.
#[test]
fn tactic_macros_expand_with_their_positions() {
    check_project(&[("CompPoly", include_str!("../fixtures/tactic_macro_positions.lean"))]);
}

/// Long chains and deep nests of notations and tactics that Lean's macros expand cost what they are long.
#[test]
fn macros_cost_what_they_are_long() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/macros_cost_what_they_are_long.lean"))]);
}

/// The syntax the `have`, `let` and `suffices` tactics elaborate has the positions of the quotations that make it: an
/// error about a placeholder left in a `have`'s value is reported at the tactic.
#[test]
fn refine_lift_syntax_has_its_reference_positions() {
    check_project(&[("CompPoly", include_str!("../fixtures/tactic_refine_lift_positions.lean"))]);
}

/// A macro's expansion has the coercions its definition was elaborated with, Lean's and the project's.
#[test]
fn macro_expansions_have_their_quotations_coercions() {
    let project = fixture(&[("AeneasMeta", include_str!("../fixtures/macro_coercions.lean"))]);
    let out = project.0.join("out");
    let macros = project.0.join("macros");
    let stderr = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_NATIVE_MACROS", macros.clone())]);
    assert_eq!(statuses(&out, &stderr), ["AeneasMeta"], "{stderr}");
    let macros = std::fs::read_to_string(macros).unwrap();
    let kinds = |how: &str| -> Vec<String> { macros.lines().filter_map(|l| l.strip_suffix(how)).map(|k| k.trim_end().to_owned()).collect() };
    // Quotations as they are written: of a variable whose kind is the one asked for, or only changed to it.
    assert_eq!(kinds(" native"), ["tacticFun₁_", "tacticFun₂_", "tacticTerm₁_", "tacticTerm₂_", "_private.AeneasMeta.0.tacticTerm₃_", "annotAnnotOf_"]);
    // A coercion that adds nodes or takes some away, by Lean's quotation, a project's or the constructor, in all
    // alternatives or one, and a variable alone.
    assert_eq!(kinds(" code"), ["tacticPat₁_", "tacticPat₂_", "pat₃", "tacticIntro₁_", "commandDefine__", "tacticBoth_", "tacticMarked_", "tacticMarked₁_", "tacticMarked₂_", "tacticMarked₃___", "termSame_", "tacticIpure_:_"]);
}

/// A `·` function's expansion rebuilds the nodes it passes through as synthetic: a deprecated syntax inside one is
/// reported at the macro.
#[test]
fn cdot_expansion_nodes_are_synthetic() {
    check_project(&[("CompPoly", include_str!("../fixtures/cdot_deprecated_syntax.lean"))]);
}

/// A `Simp.mainCore` run on the state an earlier one returned finds what that one simplified in its cache.
#[test]
fn simp_state_carries_its_cache() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_state_cache.lean"))]);
}

/// `instantiateMVars` visits a shared subterm once at whatever binder depths it occurs.
#[test]
fn instantiate_visits_shared_subterms_once() {
    check_project(&[("CompPoly", include_str!("../fixtures/instantiate_shared_subterms.lean"))]);
}

/// The engine's `maxRecDepth` error reaches Lean code as Lean's runtime exception: a plain `catch` lets it through.
#[test]
fn engine_rec_depth_is_a_runtime_exception() {
    check_project(&[("CompPoly", include_str!("../fixtures/runtime_limit_exceptions.lean"))]);
}

/// `constructorApp'?`'s `catch` of a failed `whnf` lets a runtime exception through to the caller.
#[test]
fn constructor_app_lets_runtime_exceptions_through() {
    check_project(&[("CompPoly", include_str!("../fixtures/constructor_app_runtime.lean"))]);
}

/// Hygienic names are stock's exactly: derived instances' names (`mkInstName` elaborates their binders and type),
/// an inductive type's constructions and default header, compilation in the declaration's quotation context (and
/// under `Elab.async` in its task), an anonymous instance's name taking no scopes, `c₁ in c₂` as its expansion,
/// `DecidableEq`'s field names, a `syntax` command's parser definition and section variables, rules commands'
/// definitions in their own quotation contexts, an unnamed initializer, and the injectivity proof of a structure whose
/// field depends on two earlier fields. The fixture prints its macro-scoped constants; stock's `lean` prints this line.
#[test]
fn hygienic_names_take_stocks_scopes() {
    let project = check_project(&[("Aeneas", include_str!("../fixtures/macro_scope_parity.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/Aeneas.messages")).unwrap();
    let stock = "hygienic: #[Shape.sides._@.Aeneas.3548809076._hygCtx._hyg.9, \
        Shape.sides.match_1._@.Aeneas.3548809076._hygCtx._hyg.9, \
        _private.Aeneas.0.initFn._@.Aeneas.1612109336._hygCtx._hyg.47, \
        _private.Aeneas.0.initFn._@.Aeneas.2067713595._hygCtx._hyg.29, \
        _private.Aeneas.0.initFn._@.Aeneas.2067713595._hygCtx._hyg.5, inst._@.Aeneas.1612109336._hygCtx._hyg.52, \
        inst._@.Aeneas.2856133654._hygCtx._hyg.16, inst._@.Aeneas.3280892102._hygCtx._hyg.24, \
        inst._@.Aeneas.3548809076._hygCtx._hyg.25, inst._@.Aeneas.3683263797._hygCtx._hyg.55, \
        inst._@.Aeneas.968124086._hygCtx._hyg.21, instImpl._@.Aeneas.1612109336._hygCtx._hyg.52, \
        instImpl._@.Aeneas.2856133654._hygCtx._hyg.16, instImpl._@.Aeneas.3280892102._hygCtx._hyg.24, \
        instImpl._@.Aeneas.3548809076._hygCtx._hyg.25, instImpl._@.Aeneas.3683263797._hygCtx._hyg.55, \
        instImpl._@.Aeneas.968124086._hygCtx._hyg.21]";
    assert!(messages.contains(stock), "{messages}");
}

/// The parts of a public declaration stock elaborates with exporting on (headers, constructor and field types,
/// default values, axioms, opaques, theorem statements, class parameters, instance types) see a definition whose body
/// is not exposed as an axiom.
#[test]
fn exporting_scopes_hide_definitions() {
    check_project(&[("CompPoly", include_str!("../fixtures/exporting_scopes_hide_definitions.lean"))]);
}

/// Native term elaboration that Lean code calls with exporting on sees a definition whose body is not exposed as an
/// axiom, as stock does, also outside any declaration's header.
#[test]
fn exporting_lean_callback_hides_definitions() {
    check_project(&[("CompPoly", include_str!("../fixtures/exporting_lean_callback.lean"))]);
}

/// Consecutive `let` and `have` declarations, which elaborate as one chain, elaborate as stock's: plain ones, with
/// binders, anonymous, dependent, under a lambda, in a proof and an instance, and where a chain stops and resumes.
#[test]
fn let_have_chains() {
    check_project(&[("CompPoly", include_str!("../fixtures/let_have_chains.lean"))]);
}

/// Errors and postponement in `let` and `have` chains a macro makes, which elaborate as one chain: the module fails with
/// stock's messages, an error inside a value or a type and one outside its elaboration, which makes the rest of its
/// chain `sorry`, each at its macro's call.
#[test]
fn let_have_chain_errors() {
    // The module fails, so it is no reference of its own: it is compared with the pinned project's module of its name.
    let module = "CompPoly.Data.Classes.LawfulBEq";
    let project = fixture_on_stock(&[(module, include_str!("../fixtures/let_have_chain_errors.lean"))], &[module]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, module, &[]);
    let row = rows(&out).into_iter().find(|r| r["module"] == module).unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!(row["status"], "failed", "{row}\n{stderr}");
    let messages = std::fs::read_to_string(out.join(format!("{module}.messages"))).unwrap();
    assert_eq!(messages, include_str!("../fixtures/let_have_chain_errors.messages"));
}

/// Steps that fail in one proof have stock's messages, each with the goals, assignments and names of its own failure:
/// many alike, before and after an assignment, a renamed goal and a restored state, under a binder, and the failures of
/// `first`, `try` and `repeat`.
#[test]
fn failed_steps_show_their_own_state() {
    // The module fails, so it is no reference of its own: it is compared with the pinned project's module of its name.
    let module = "CompPoly.Data.Classes.LawfulBEq";
    let project = fixture_on_stock(&[(module, include_str!("../fixtures/failed_steps_context.lean"))], &[module]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, module, &[]);
    let row = rows(&out).into_iter().find(|r| r["module"] == module).unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!(row["status"], "failed", "{row}\n{stderr}");
    let messages = std::fs::read_to_string(out.join(format!("{module}.messages"))).unwrap_or_default();
    assert_eq!(messages, include_str!("../fixtures/failed_steps_context.messages"), "{row}\n{stderr}");
}

/// Recursive definitions Lean code adds (a command elaborator's `addPreDefinitions` on a pre-definition it builds, as
/// derive handlers do) have stock's equation lemmas: a structural one's one per constructor, which `simp` rewrites
/// with, and a well-founded one's unfolding.
#[test]
fn lean_code_recursive_definition_equations() {
    let project = check_project(&[("Aeneas", include_str!("../fixtures/lean_code_recursive_eqns.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/Aeneas.messages")).unwrap();
    assert_eq!(messages, include_str!("../fixtures/lean_code_recursive_eqns.messages"));
}

/// A computed field of a nested inductive whose value folds the field over an `Array` of the inductive (Metalean's
/// `FExpr.data`) is defined as stock defines it.
#[test]
fn computed_field_folds_over_a_nested_array() {
    check_project(&[("CompPoly", include_str!("../fixtures/computed_field_nested_array.lean"))]);
}

/// Replaying the engine journal during a read of an earlier environment keeps uncommitted auxiliary registrations
/// (matcher, sparse casesOn, reducibility) made after the journal base.
#[test]
fn read_select_preserves_uncommitted_aux_registrations() {
    check_project(&[("Aeneas", include_str!("../fixtures/read_select_splitter.lean"))]);
}

/// Re-selecting a layer that modifies reducibility after a read of an earlier environment hid it rebuilds the
/// instance cache from the outer answers instead of discarding them.
#[test]
fn read_select_rebuilds_synth_cache_from_outer() {
    check_project(&[("Aeneas", include_str!("../fixtures/read_select_synth_cache.lean"))]);
}

#[test]
fn nested_projections_reduce_before_assigning_the_structure() {
    check_project(&[("Aeneas", include_str!("../fixtures/projection_dependent_width.lean"))]);
}

/// A pattern's unknowns, which are undone when it is refused, keep numbers of their own in the error.
#[test]
fn refused_patterns_number_their_unknowns() {
    check_project(&[("CompPoly", include_str!("../fixtures/pattern_unknowns.lean"))]);
}

#[test]
fn application_mismatches_keep_local_and_private_bindings() {
    check_project(&[("Aeneas", include_str!("../fixtures/builder_mismatch.lean"))]);
}

#[test]
fn forwarded_tactic_info_survives_the_next_declaration() {
    let project = check_project(&[("Aeneas", include_str!("../fixtures/forwarded_tactic_info.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/Aeneas.messages")).unwrap();
    assert!(messages.contains("Variable name `unused` is not explicitly referenced"), "{messages}");
    assert_eq!(messages.matches("is not explicitly referenced").count(), 1, "{messages}");
}

#[test]
fn outer_tactic_info_resumes_after_nested_commands() {
    let project = check_project(&[("Aeneas", include_str!("../fixtures/resumed_tactic_info.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/Aeneas.messages")).unwrap_or_default();
    assert!(!messages.contains("is not explicitly referenced"), "{messages}");
}

#[test]
fn focused_tactic_goals_keep_shared_assignments() {
    check_project(&[("Aeneas", include_str!("../fixtures/focused_tactic_assignments.lean"))]);
}

/// Lean starts each liftTermElabM with its own Core budget, including native Meta calls.
#[test]
fn lifted_term_uses_its_own_heartbeat_origin() {
    check_project(&[("Aeneas", include_str!("../fixtures/lift_term_budget.lean"))]);
}

#[test]
fn class_test_respects_reducibility_and_draws_the_telescope_names() {
    check_project(&[("Aeneas", include_str!("../fixtures/class_telescope.lean"))]);
}

#[test]
fn variable_binders_use_scoped_instances() {
    check_project(&[("Aeneas", include_str!("../fixtures/variable_scoped_instance.lean"))]);
}

#[test]
fn syntax_match_splices_keep_generated_references() {
    check_project(&[("Aeneas", include_str!("../fixtures/quotation_splice_references.lean"))]);
}

#[test]
fn kernel_check_closes_over_the_current_declaration_of_a_dependency() {
    check_project(&[("Aeneas", include_str!("../fixtures/kernel_check_local_alias.lean"))]);
}

#[test]
fn instantiated_local_contexts_keep_their_own_types_and_let_values() {
    check_project(&[("CompPoly", include_str!("../fixtures/instantiated_local_contexts.lean"))]);
}

#[test]
fn metavariable_types_and_assignments_use_the_callers_local_declarations() {
    check_project(&[("CompPoly", include_str!("../fixtures/indirect_local_contexts.lean"))]);
}

#[test]
fn unresolvable_delayed_pending_compression_applies_pass1_and_pass2() {
    check_project(&[("CompPoly", include_str!("../fixtures/unresolvable_delayed_compression.lean"))]);
}

/// Lean linters read the terms of a declaration's info trees uninstantiated, as Lean records them: the index variable
/// linter flags no variable that unification put in place after the term was recorded, as stock flags none.
#[test]
fn info_tree_terms_keep_their_metavariables() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/info_terms_uninstantiated.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap_or_default();
    assert!(!messages.contains("Forbidden variable"), "{messages}");
}

/// Metaprograms can see the value and original header before an asynchronous
/// proof completes. Synchronous bodies also record their auxiliary locals.
#[test]
fn declaration_values_use_source_headers_and_proof_local_contexts() {
    check_project(&[("CompPoly", include_str!("../fixtures/declaration_values.lean"))]);
}

/// Forwarded commands (`elabCommand` inside `withNewMCtxDepth`, such as `ToJson`/`FromJson` deriving)
/// must preserve the caller's metavariable context depth across `reset_settings`.
#[test]
fn nested_command_preserves_mctx_depth() {
    check_project(&[("Aeneas", include_str!("../fixtures/nested_command_mctx_depth.lean"))]);
}

#[test]
fn tactic_diagnostics_keep_enclosing_term_and_command_macros() {
    check_project(&[("Aeneas", include_str!("../fixtures/term_macro_diagnostics.lean"))]);
}

#[test]
fn commands_and_proof_tasks_capture_their_own_output() {
    let project = check_project(&[("Aeneas", include_str!("../fixtures/isolated_output.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/Aeneas.messages")).unwrap();
    assert_eq!(messages, concat!(
        "20:21-20:32: info: logged\n20:0: info: first second\n\n",
        " second\n23:21-23:32: info: logged\n23:0: info: first\n",
    ));
}

#[test]
fn custom_eqns_extension_and_reused_eqns_attribute_name_are_generic() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/custom_eqns_ext_def.lean")),
        ("CompPoly.Bivariate.Kronecker", include_str!("../fixtures/custom_eqns_ext_producer.lean")),
        ("CompPoly", include_str!("../fixtures/custom_eqns_ext_consumer.lean")),
    ]);
}

/// Deprecated declarations preserve deprecation-warning suppression across deferred attributes (`@[simp]`)
/// and nested commands preserve outer declaration compile work (`SavedCommandWork`).
#[test]
fn deprecated_decl_attrs_and_nested_commands() {
    check_project(&[("Aeneas", include_str!("../fixtures/deprecated_simp_and_nested_cmd.lean"))]);
}

/// Forwarded `syntax` commands register parser entries once and Verso doc comments elaborate in
/// the pre-`addDecl` section-variable local context.
#[test]
fn forwarded_syntax_and_verso_section_var_docs() {
    check_project(&[("Aeneas", include_str!("../fixtures/forwarded_syntax_and_verso_doc.lean"))]);
}

/// Native scope operations (`section`, `end`, `open`, `… in`) running inside forwarded Lean commands
/// (including Verso doc blocks) update scoped extensions already present in `forwarded_exts`.
#[test]
fn forwarded_scope_ops() {
    check_project(&[("Aeneas", include_str!("../fixtures/forwarded_scope_ops.lean"))]);
}

/// `instantiateMVars` matches stock's single-pass write-back without re-checking resolvability,
/// and `elab` commands run the post-`elabFunValues` / pre-decl `instantiateMVars` passes like
/// stock `elabMutualDef` so nested delayed metavariables resolve before the metavariable check.
#[test]
fn delayed_mvar_elab_matches_stock() {
    check_project(&[("Aeneas", include_str!("../fixtures/delayed_mvar_elab.lean"))]);
}

/// `elab` compares its category as written, with the macro scopes an identifier in a quotation has.
#[test]
fn elab_compares_the_category_with_its_macro_scopes() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/elab_category_scopes.lean"))]);
}

/// Direct `maxRecDepth` reporting in `decide`, pointer-identity preservation in `instantiateMVars`,
/// mutual-clique smart unfolding, and caller message scope in `mkAuxTheorem`.
#[test]
fn decide_rec_depth_and_meta_boundary_fixes() {
    check_project(&[("Aeneas", include_str!("../fixtures/decide_rec_depth_and_meta_fixes.lean"))]);
}

/// Without `Elab.async`, the linters of a command whose theorem is elaborated under `set_option Elab.async true in`
/// run in place (`runLintersAsync`), also `#guard_msgs`'s and in trees frozen early: they see the proof's info trees
/// as the hole `elabAsync` leaves, and their messages come before the proof's, as stock's.
#[test]
fn in_place_linters_see_async_proofs_as_holes() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/async_option_linters.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert_eq!(messages, include_str!("../fixtures/async_option_linters.messages"));
}

/// `set_option trace.Elab.do true` (and `trace.Elab.do.step`, `trace.Elab.do.match`) emits the same traces as stock.
#[test]
fn do_elaborator_traces_match_stock() {
    check_project(&[("CompPoly", include_str!("../fixtures/do_trace.lean"))]);
}

/// List and array literals of 64+ elements-and-separators expand to `listTreeLit` (`%[ ... ]`) and elaborate to
/// Lean 4.37's balanced `let x : List α := ...` tree, matching stock on definitions and `.eq_1` equation lemmas.
#[test]
fn list_tree_lit_matches_stock_let_tree() {
    check_project(&[("CompPoly", include_str!("../fixtures/list_tree_lit.lean"))]);
}

/// The type, constructor and recursor are published before compilation. A synchronous
/// compiler exception stops the remaining constructions. An async task reports its
/// exception independently of the elaborator building the projections.
#[test]
fn compiler_failure_stops_synchronous_inductive_constructions() {
    let mut source = String::from("import Lean.Elab.BuiltinCommand\nopen Lean Elab Command\n");
    let fields = (0..129).map(|i| format!("  field{i} : UInt64\n")).collect::<String>();
    for (name, asynchronous) in [("SyncFields", false), ("AsyncFields", true)] {
        source.push_str(&format!(r#"
set_option Elab.async {asynchronous}
/-- error: constructor '{name}.mk' has too many scalar fields -/
#guard_msgs in
structure {name} where
{fields}
run_cmd do
  let env ← getEnv
  let n := `{name}
  for decl in #[n, n ++ `mk, n ++ `rec] do
    unless env.contains decl do throwError "missing {{decl}}"
  for suffix in #[`casesOn, `ctorIdx, `mk.inj, `field0, `field128] do
    unless env.contains (n ++ suffix) == {asynchronous} do
      throwError "unexpected visibility of {{n ++ suffix}}"
"#));
    }
    check_project(&[("CompPoly", &source)]);
}

/// A definition whose compiler raises is in the environment. Its after-compilation
/// work, including publication of its source range, has not run.
#[test]
fn compiler_failure_keeps_the_definition_without_its_range() {
    check_project(&[("CompPoly", r#"import Lean.Elab.BuiltinCommand
open Lean Elab Command
set_option Elab.async false
noncomputable def unavailable (n : Nat) : Nat := n
/--
error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'unavailable', which is 'noncomputable'
-/
#guard_msgs in
def failedCode (n : Nat) : Nat := unavailable n
run_cmd do
  unless (← getEnv).contains `failedCode do throwError "definition missing"
  unless (← findDeclarationRangesCore? `unavailable).isSome do throwError "missing source range"
  unless (← findDeclarationRangesCore? `failedCode).isNone do throwError "unexpected source range"
"#)]);
}

/// `addDecl` registers prefixes and protected constructors before compiling. The
/// records are immediately visible in a nested command and belong to its environment.
#[test]
fn compiler_failure_publishes_records_in_the_declaring_environment() {
    let args = "UInt64 → ".repeat(129);
    let source = format!(r#"import Lean.Elab.BuiltinCommand
open Lean Elab Command
set_option Elab.async false
set_option hygiene false

inductive Published where | protected mk : {args}Published
run_cmd do
  let env ← getEnv
  unless env.isNamespace `Published && isProtected env `Published.mk do
    throwError "missing top-level records"

run_cmd do
  withoutModifyingEnv do
    elabCommand (← `(command| inductive LocalOnly where | protected mk : {args}LocalOnly))
    let env ← getEnv
    unless env.isNamespace `LocalOnly && isProtected env `LocalOnly.mk do
      throwError "missing nested records"
  let env ← getEnv
  if env.isNamespace `LocalOnly || isProtected env `LocalOnly.mk then
    throwError "records escaped withoutModifyingEnv"

run_cmd do
  let env ← getEnv
  if env.isNamespace `LocalOnly || isProtected env `LocalOnly.mk then
    throwError "records escaped into the next command"
  logInfo "checked both environments"
"#);
    let project = fixture_failing(&[("CompPoly", &source)]);
    let out = project.0.join("out");
    run_build(&project, &out, "CompPoly", &[]);
    let messages = std::fs::read_to_string(out.join("CompPoly.messages")).unwrap();
    assert_eq!(messages.matches("error:").count(), 2, "{messages}");
    for name in ["Published", "LocalOnly"] {
        assert!(messages.contains(&format!("constructor '{name}.mk' has too many scalar fields")), "{messages}");
    }
    assert!(messages.contains("checked both environments"), "{messages}");
}

/// The frontend reports the completed tree after the command's own messages and
/// isolated output. An asynchronous linter contributes a tree and a later snapshot.
#[test]
fn frontend_info_report_preserves_linter_locals_and_message_order() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/frontend_info_report.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    let mut reports = messages.split("command message").skip(1);
    let asynchronous = reports.next().unwrap();
    let synchronous = reports.next().unwrap();
    assert!(reports.next().is_none(), "{messages}");
    let ordered = |mut text: &str, parts: &[&str]| {
        for part in parts {
            text = text.split_once(part).unwrap_or_else(|| panic!("missing {part} in {text}")).1;
        }
    };
    ordered(asynchronous, &["captured output", "[Elab.info]", "[Term] localIndex.succ : Nat", "linter message"]);
    ordered(synchronous, &["linter message", "captured output", "[Elab.info]"]);
    assert!(!synchronous.contains("localIndex"), "{messages}");
}
/// Reusing reductions inside UTF-8 decoding and encoding keeps both decisions within the default recursion depth.
#[test]
fn decide_utf8_length_and_prefix() {
    check_project(&[("CompPoly", include_str!("../fixtures/decide_utf8.lean"))]);
}

/// Projection targets and smart unfolding steps share completed reductions at the caller's transparency.
#[test]
fn whnf_caches_projection_targets_and_smart_unfolding_steps() {
    check_project(&[("CompPoly", include_str!("../fixtures/whnf_projection_cache.lean"))]);
}

#[test]
fn deep_inference_shares_arguments_and_respects_the_cache_setting() {
    check_project(&[("CompPoly", include_str!("../fixtures/deep_infer_sharing.lean"))]);
}

#[test]
fn budgeted_equality_visits_children_before_binder_names() {
    check_project(&[("CompPoly", include_str!("../fixtures/budgeted_equality.lean"))]);
}
/// `elabAppArgs` enables `resultIsOutParamSupport` only when `Lean.Internal.coeM` is in scope, matching
/// stock Lean's expected-type propagation of `@&` (`borrowed`) metadata in prelude modules.
#[test]
fn result_out_param_support_requires_coe_m() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/out_param_coe_m_prelude.lean")),
        ("CompPoly", include_str!("../fixtures/out_param_coe_m_check.lean")),
    ]);
}

/// Native `let_expr`-based simprocs (`reduceIte`, `reduceDIte`, `reduceCtorEq`, `USize.reduceToNat`,
/// `Nat.reducePow`, etc.) clean up annotations (`MData`), while `isAppOfArity` simprocs preserve outer `MData`.
#[test]
fn native_simprocs_match_mdata_like_stock() {
    check_project(&[("Aeneas", include_str!("../fixtures/simproc_mdata.lean"))]);
}

/// Parser and macro output can be leaves. Missing elaborators and elaborators that
/// decline also have distinct diagnostics. In all cases the next command still runs.
#[test]
fn command_recovery_matches_lean_for_leaves_and_unhandled_nodes() {
    let project = fixture_failing(&[("CompPoly", include_str!("../fixtures/command_recovery.lean"))]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[]);
    let row = rows(&out).into_iter().find(|r| r["module"] == "CompPoly").unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!(row["status"], "failed", "{row}\n{stderr}");
    let messages = std::fs::read_to_string(out.join("CompPoly.messages")).unwrap();
    let errors: Vec<_> = messages.lines().filter_map(|s| s.split_once(": error: ").map(|(_, msg)| msg)).collect();
    assert_eq!(errors, [
        "elaboration function for `unhandledCommand` has not been implemented",
        "unexpected command",
        "unexpected command",
        "unexpected command",
        "unexpected syntax",
        "elaboration function for `declinedMacro` has not been implemented",
    ], "{messages}");
    assert!(messages.contains("unexpected syntax\n  declined\n"), "{messages}");
    assert_eq!(messages.matches("elaborator tried").count(), 1, "{messages}");
    assert_eq!(messages.matches("macro tried").count(), 1, "{messages}");
    assert!(messages.contains(": info: List.{u}"), "{messages}");
}

/// Lazily compiled imported `Lean.ParserDescr` parsers match stock Lean when forced via
/// `runParserCategory`, `collectTokens`, and `collectKinds`.
#[test]
fn lazy_imported_parsers_match_stock_when_forced() {
    check_project(&[("Aeneas", include_str!("../fixtures/lazy_imported_parser.lean"))]);
}

/// A bare delayed metavariable survives `instantiateMVars` unchanged while Pass 1 still compresses its
/// pending assignment back into `MetavarContext.eAssignment`.
#[test]
fn bare_delayed_pending_compression_normalizes_in_pass1() {
    check_project(&[("CompPoly", include_str!("../fixtures/bare_delayed_pending_compression.lean"))]);
}

/// Lazy imported parsers over a cached dependency snapshot must still fail like stock Lean when a
/// second target in the same workspace lacks a required helper constant visibility or a required
/// syntax category.
#[test]
fn lazy_imported_parser_refuses_invisible_helper_and_missing_category() {
    use std::fs;
    let fixture = Project::temporary("lazy_parser_refused");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");

    let dep_lakefile = "name = \"dep\"\ndefaultTargets = [\"Dep\", \"DepCat\", \"DepCatParser\"]\n\
        [[lean_lib]]\nname = \"Dep\"\n\
        [[lean_lib]]\nname = \"DepCat\"\n\
        [[lean_lib]]\nname = \"DepCatParser\"\n";
    let app_lakefile = "name = \"app\"\ndefaultTargets = [\"AppAll\"]\n\
        [[require]]\nname = \"dep\"\npath = \"packages/dep\"\n\
        [[lean_lib]]\nname = \"AppAll\"\n\
        [[lean_lib]]\nname = \"AppPub\"\n\
        [[lean_lib]]\nname = \"AppPubNative\"\n\
        [[lean_lib]]\nname = \"AppPubOk\"\n\
        [[lean_lib]]\nname = \"AppWithCat\"\n\
        [[lean_lib]]\nname = \"AppNoCat\"\n\
        [[lean_lib]]\nname = \"AppNoCatNative\"\n\
        [[lean_lib]]\nname = \"AppNoCatOk\"\n\
        [[lean_lib]]\nname = \"AppPretty\"\n\
        [[lean_lib]]\nname = \"AppNoLean\"\n";

    let dep_src = r#"module
public import Lean.Parser.Types
public import Lean.Parser.Extension
meta import Lean.Elab.Command

meta def depPrivHelper : Lean.ParserDescr := .symbol "priv_kw_refused_test"

public meta def pubParser : Lean.ParserDescr :=
  .parser (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr .anonymous "_private") "Dep") 0) "depPrivHelper")

run_cmd Lean.Elab.Command.liftCoreM <| do
  let st := Lean.Parser.parserExtension.getState (← Lean.getEnv)
  let (leading, p) ← Lean.ofExcept <| ← (Lean.Parser.mkParserOfConstant st.categories `pubParser).run { env := ← Lean.getEnv, opts := {} } |>.toBaseIO
  Lean.Parser.parserExtension.add (.token "priv_kw_refused_test") .global
  Lean.Parser.parserExtension.add (.parser `term `pubParser leading p 1024) .global
"#;
    let dep_cat_src = r#"module
public section
declare_syntax_cat myRefusedCat
end
"#;
    let dep_cat_parser_src = r#"module
public import Lean.Parser.Types
meta import DepCat

public meta def pubCatParser : Lean.ParserDescr :=
  .binary `andthen (.symbol "cat_kw_refused_test") (.cat `myRefusedCat 0)
attribute [term_parser] pubCatParser
"#;
    let app_all_seed = "module\nimport all Dep\ndef seedAll : Nat := 0\n";
    let app_all_src = "module\nimport all Dep\nmeta import Lean.Elab.Command\nrun_cmd do Lean.logInfo m!\"hasTerm={(Lean.Parser.parserExtension.getState (← Lean.getEnv)).categories.contains `term}\"\ndef okAll : Nat := 1\n";
    let app_pub_src = r#"module
public import Dep
meta import Lean.Elab.Command
run_cmd do
  let env ← Lean.getEnv
  let st := Lean.Parser.parserExtension.getState env
  let some cat := st.categories.find? `term | throwError "no term"
  let (p, _) :: _ := cat.tables.leadingTable.getD `priv_kw_refused_test [] | throwError "no pubParser"
  let ictx := Lean.Parser.mkInputContext "priv_kw_refused_test" "<test>"
  let s := p.fn.run ictx { env, options := {} } st.tokens (Lean.Parser.mkParserState ictx.inputString)
  if let some err := s.errorMsg then throwError err.toString
"#;
    let app_pub_native_src = "module\npublic import Dep\ndef failPub : Nat := priv_kw_refused_test\n";
    let app_pub_ok_src = "module\npublic import Dep\ndef okPub : Nat := 1\n";
    let app_with_cat_seed = "module\nmeta import DepCat\npublic import DepCatParser\ndef seedCat : Nat := 0\n";
    let app_with_cat_src = "module\nmeta import DepCat\npublic import DepCatParser\nmeta import Lean.Elab.Command\nrun_cmd do Lean.logInfo m!\"hasTerm={(Lean.Parser.parserExtension.getState (← Lean.getEnv)).categories.contains `term}\"\ndef okCat : Nat := 1\n";
    let app_no_cat_src = r#"module
public import DepCatParser
meta import Lean.Elab.Command
run_cmd do
  let env ← Lean.getEnv
  let st := Lean.Parser.parserExtension.getState env
  let some cat := st.categories.find? `term | throwError "no term"
  let (p, _) :: _ := cat.tables.leadingTable.getD `cat_kw_refused_test [] | throwError "no pubCatParser"
  let ictx := Lean.Parser.mkInputContext "cat_kw_refused_test 1" "<test>"
  let s := p.fn.run ictx { env, options := {} } st.tokens (Lean.Parser.mkParserState ictx.inputString)
  if let some err := s.errorMsg then throwError err.toString
"#;
    let app_no_cat_native_src = "module\npublic import DepCatParser\ndef failCat : Nat := cat_kw_refused_test 1\n";
    let app_no_cat_ok_src = "module\npublic import DepCatParser\ndef okCat : Nat := 1\n";
    let app_pretty_src = "module\npublic import Dep\n#check (Nat.zero : Nat)\n";
    let app_no_lean_src = "module\npublic section\ntheorem mod_without_lean (n k : Nat) : n + k = k + n := Nat.add_comm n k\n";

    for (name, bin) in [("stock", elan.join("toolchains").join(toolchain).join("bin/lake")), ("leap", leap)] {
        let workspace = root.join(name);
        fs::create_dir_all(workspace.join("packages/dep")).unwrap();
        for (path, source) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.toml", app_lakefile),
            ("packages/dep/lakefile.toml", dep_lakefile),
            ("packages/dep/Dep.lean", dep_src),
            ("packages/dep/DepCat.lean", dep_cat_src),
            ("packages/dep/DepCatParser.lean", dep_cat_parser_src),
            ("AppAll.lean", if name == "leap" { app_all_seed } else { app_all_src }),
            ("AppPub.lean", app_pub_src),
            ("AppPubNative.lean", app_pub_native_src),
            ("AppPubOk.lean", app_pub_ok_src),
            ("AppWithCat.lean", if name == "leap" { app_with_cat_seed } else { app_with_cat_src }),
            ("AppNoCat.lean", app_no_cat_src),
            ("AppNoCatNative.lean", app_no_cat_native_src),
            ("AppNoCatOk.lean", app_no_cat_ok_src),
            ("AppPretty.lean", app_pretty_src),
            ("AppNoLean.lean", app_no_lean_src),
        ] {
            fs::write(workspace.join(path), source).unwrap();
        }
        let run = |target: &str| {
            let mut command = Command::new(&bin);
            if name == "leap" {
                command.env("HOME", &leap_home).env("ELAN_HOME", &elan);
            }
            command
                .current_dir(&workspace)
                .args(["build", target])
                .env("LAKE_NO_CACHE", "1")
                .env("LEAP_BUILD_LANES", "1")
                .env_remove("LEAN_PATH")
                .env_remove("LEAP_LEAN_PATH")
                .env_remove("LEAP_BUILD_CACHE");
            run_fixture_command(&mut command)
        };
        let run_many = |targets: &[&str]| {
            let mut command = Command::new(&bin);
            if name == "leap" {
                command.env("HOME", &leap_home).env("ELAN_HOME", &elan);
            }
            command
                .current_dir(&workspace)
                .arg("build")
                .args(targets)
                .env("LAKE_NO_CACHE", "1")
                .env("LEAP_BUILD_LANES", "1")
                .env_remove("LEAN_PATH")
                .env_remove("LEAP_LEAN_PATH")
                .env_remove("LEAP_BUILD_CACHE");
            run_fixture_command(&mut command)
        };
        let log_of = |out: &std::process::Output| {
            format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
        };

        // 1. Sub-scenario A: invisible private helper over shared `{Dep}` snapshot.
        let out = run("AppAll");
        assert!(out.status.success(), "{name} AppAll (seed/first) must succeed:\n{}", log_of(&out));
        if name == "leap" {
            fs::write(workspace.join("AppAll.lean"), app_all_src).unwrap();
            let out2 = run("AppAll");
            let log2 = log_of(&out2);
            assert!(out2.status.success(), "leap AppAll (cached dep set) must succeed:\n{log2}");
            assert!(
                log2.contains("Dependencies cached (1 module).") && !log2.contains("Building dependency set"),
                "expected AppAll second build to reuse cached Dep snapshot:\n{log2}",
            );
        }

        let pub_out = run("AppPub");
        let pub_msg = log_of(&pub_out);
        assert!(!pub_out.status.success(), "{name} AppPub must fail when depPrivHelper is not visible:\n{pub_msg}");
        if name == "leap" {
            assert!(
                pub_msg.contains("Dependencies cached (1 module).") && !pub_msg.contains("Building dependency set"),
                "expected AppPub to run over the same cached Dep snapshot:\n{pub_msg}",
            );
        }
        assert!(pub_msg.contains("depPrivHelper"), "{name} AppPub error should mention depPrivHelper:\n{pub_msg}");

        let pub_ok_out = run("AppPubOk");
        assert!(pub_ok_out.status.success(), "{name} AppPubOk must succeed without invoking pubParser:\n{}", log_of(&pub_ok_out));

        let pub_nat_out = run("AppPubNative");
        let pub_nat_msg = log_of(&pub_nat_out);
        assert!(!pub_nat_out.status.success(), "{name} AppPubNative must fail in native source parsing:\n{pub_nat_msg}");
        if name == "leap" {
            assert!(
                pub_nat_msg.contains("Dependencies cached (1 module).") && !pub_nat_msg.contains("Building dependency set"),
                "expected AppPubNative to run over the same cached Dep snapshot:\n{pub_nat_msg}",
            );
        }
        assert!(
            pub_nat_msg.contains("failed to load parser `pubParser`: Unknown constant `_private.Dep.0.depPrivHelper`"),
            "{name} AppPubNative error mismatch:\n{pub_nat_msg}",
        );

        // 2. Sub-scenario B: missing category over shared `{DepCat, DepCatParser}` snapshot.
        let out = run("AppWithCat");
        assert!(out.status.success(), "{name} AppWithCat (seed/first) must succeed:\n{}", log_of(&out));
        if name == "leap" {
            fs::write(workspace.join("AppWithCat.lean"), app_with_cat_src).unwrap();
            let out2 = run("AppWithCat");
            let log2 = log_of(&out2);
            assert!(out2.status.success(), "leap AppWithCat (cached dep set) must succeed:\n{log2}");
            assert!(
                log2.contains("Dependencies cached (") && !log2.contains("Building dependency set"),
                "expected AppWithCat second build to reuse cached DepCat+DepCatParser snapshot:\n{log2}",
            );
        }

        let cat_out = run("AppNoCat");
        let cat_msg = log_of(&cat_out);
        assert!(!cat_out.status.success(), "{name} AppNoCat must fail when myRefusedCat is absent:\n{cat_msg}");
        if name == "leap" {
            assert!(
                cat_msg.contains("Dependencies cached (") && !cat_msg.contains("Building dependency set"),
                "expected AppNoCat to run over the same cached DepCat+DepCatParser snapshot:\n{cat_msg}",
            );
        }
        assert!(cat_msg.contains("myRefusedCat"), "{name} AppNoCat error should mention myRefusedCat:\n{cat_msg}");

        let cat_ok_out = run("AppNoCatOk");
        assert!(cat_ok_out.status.success(), "{name} AppNoCatOk must succeed without invoking pubCatParser:\n{}", log_of(&cat_ok_out));

        let cat_nat_out = run("AppNoCatNative");
        let cat_nat_msg = log_of(&cat_nat_out);
        assert!(!cat_nat_out.status.success(), "{name} AppNoCatNative must fail in native source parsing:\n{cat_nat_msg}");
        if name == "leap" {
            assert!(
                cat_nat_msg.contains("Dependencies cached (") && !cat_nat_msg.contains("Building dependency set"),
                "expected AppNoCatNative to run over the same cached DepCat+DepCatParser snapshot:\n{cat_nat_msg}",
            );
        }
        assert!(
            cat_nat_msg.contains("failed to load parser `pubCatParser`: unknown parser category `myRefusedCat`"),
            "{name} AppNoCatNative error mismatch:\n{cat_nat_msg}",
        );

        // 3. Sub-scenario C: a `module` file that does not import `Lean` built on the same lane after a
        // module that pretty-prints an identifier must still dispatch builtin `Lean.Parser.Term.ident`.
        let no_lean_out = run_many(&["AppPretty", "AppNoLean"]);
        assert!(
            no_lean_out.status.success(),
            "{name} AppPretty + AppNoLean must succeed without importing Lean:\n{}",
            log_of(&no_lean_out),
        );
    }
}

#[test]
fn inference_shares_deep_arguments_and_respects_disabled_caching() {
    check_project(&[("CompPoly", include_str!("../fixtures/deep_infer_sharing.lean"))]);
}

#[test]
fn inference_and_checking_report_the_constant_with_its_universe_arguments() {
    check_project(&[("CompPoly", include_str!("../fixtures/constant_universes.lean"))]);
}

/// `set_option smartUnfolding false` holds for what the elaborator itself compares and reduces.
#[test]
fn declarations_elaborate_with_their_smart_unfolding() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/smart_unfolding_option.lean"))]);
}

/// Reducing a `match` fails where its matcher is no constant of the view, as that of a definition whose body isn't exposed.
#[test]
fn a_matcher_outside_the_view_is_unknown() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/matcher_out_of_view.lean"))]);
}

#[test]
fn exporting_unknown_constant_preserves_exporting_reader() {
    check_project(&[("CompPoly", include_str!("../fixtures/exporting_unknown_constant.lean"))]);
}

/// Lean callbacks in a realization take hygienic names from the
/// realization's anonymous quotation context and private scope counter.
#[test]
fn a_realization_has_its_own_macro_scopes() {
    check_project(&[("Aeneas", include_str!("../fixtures/realization_scope.lean"))]);
}

/// Native Meta and simp entries take over environment additions and erasures a metaprogram made in the same command.
#[test]
fn metaprogram_environment_overlay_reaches_native_meta_and_simp() {
    check_project(&[("Aeneas", include_str!("../fixtures/meta_env_overlay.lean"))]);
}

/// An instance answer found through a `local unif_hint` ends with the hint, also when its search took the comparison
/// that used the hint from an earlier one.
#[test]
fn instance_answers_end_with_the_unification_hint_they_used() {
    check_project(&[("CompPoly", include_str!("../fixtures/local_unification_hint.lean"))]);
}

/// A comparison that ran an instance search depends on the instances it found, and so does an answer that reuses it.
#[test]
fn instance_answers_end_with_the_local_instance_their_unification_hint_used() {
    check_project(&[("CompPoly", include_str!("../fixtures/local_instance_of_a_unification_hint.lean"))]);
}

/// A comparison of closed terms that ran an instance search is not reused where the local instances differ.
#[test]
fn comparisons_with_instance_searches_follow_the_local_instances() {
    check_project(&[("CompPoly", include_str!("../fixtures/instance_search_in_a_comparison.lean"))]);
}

/// An instance's size is the one Lean counts, whatever answers earlier searches left for its parts.
#[test]
fn an_instance_has_the_same_size_after_a_search_for_a_part_of_it() {
    check_project(&[("CompPoly", include_str!("../fixtures/instance_size_limit.lean"))]);
}

/// A comparison's results end with its call in the caches of every setting, those the call switches to among them.
#[test]
fn comparisons_forget_an_earlier_calls_results_in_every_setting() {
    check_project(&[("Aeneas", include_str!("../fixtures/comparison_cache_sets.lean"))]);
}

/// Two scoped registrations of one instance, before and after its type's constant became reducible, have different
/// keys, and an answer found with one is no answer for the other.
#[test]
fn instance_answers_tell_registrations_with_other_keys_apart() {
    check_project(&[("CompPoly", include_str!("../fixtures/scoped_instance_keys.lean"))]);
}

/// The keys of a local instance follow the reducibility statuses at each of its attributes, not only at the first.
#[test]
fn local_instances_have_the_keys_of_their_own_attribute() {
    check_project(&[("CompPoly", include_str!("../fixtures/local_instance_keys.lean"))]);
}

/// Erasures of different instances are told apart also where the instances' type no longer unfolds to their class.
#[test]
fn erased_instances_leave_the_class_they_were_registered_for() {
    check_project(&[("CompPoly", include_str!("../fixtures/erased_instances_of_a_folded_class.lean"))]);
}

/// An instance answer keeps the binder names of the goal it was found for: a proof's answers are not those of later
/// declarations.
#[test]
fn instance_answers_of_a_proof_end_with_it() {
    check_project(&[("CompPoly", include_str!("../fixtures/instance_answers_of_a_proof.lean"))]);
}

/// A bare root in a renaming declaration needs the anonymous namespace from imports.
#[test]
fn open_root_renaming() {
    check_project(&[("CompPoly", include_str!("../fixtures/open_root_renaming.lean"))]);
}

/// Stock `addAuxRecs` (`Lean/Elab/MutualInductive.lean`) walks `T.rec_1`, `T.rec_2`, ... in
/// `env.toKernelEnv` for every non-coinductive inductive type until a name is absent and commits
/// each as `.recursor`, rejecting any pre-existing non-recursor at the next index (#644).
#[test]
fn inductive_aux_rec_name_collision() {
    let fixture = Project::temporary("ind_aux_rec_collision");
    let root = &fixture.0;
    let (leap, home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");
    let lakefile = "name = \"auxrec\"\ndefaultTargets = [\"Test\"]\n\n[[lean_lib]]\nname = \"Test\"\nglobs = [\"Test.+\"]\n";
    let defs = concat!(
        "def T.rec_2 : Nat := 0\n",
        "def U.rec_1 : Nat := 0\n",
        "axiom V.rec_2 : Nat\n",
        "def C.rec_1 : Nat := 0\n",
        "def S.rec_1 : Nat := 0\n",
        "def B.rec_1 : Nat := 0\n",
    );
    let consumer = concat!(
        "import Test.Defs\n",
        "inductive T | mk (xs : List T)\n",
        "#check T\n",
        "#check @T.rec_1\n",
        "#check @T.casesOn\n",
        "#check @T.mk.injEq\n",
        "#check (sizeOf : T → Nat)\n",
        "#check @T.sizeOf\n",
        "inductive U | mk\n",
        "inductive V | mk (xs : List V)\n",
        "structure S where x : Nat\n",
        "mutual\n",
        "inductive A | mk (b : B)\n",
        "inductive B | mk (a : A)\n",
        "end\n",
        "def LocalT.rec_2 : Nat := 0\n",
        "inductive LocalT | mk (xs : List LocalT)\n",
        "coinductive C : Prop where | mk : C → C\n",
        "def cOk : Prop := C\n",
    );
    let mod_defs = concat!(
        "module\n",
        "public def M.rec_2 : Nat := 0\n",
        "@[expose] public def E.rec_2 : Nat := 0\n",
        "private def P.rec_2 : Nat := 0\n",
    );
    let mod_consumer = concat!(
        "module\n",
        "import Test.ModDefs\n",
        "public inductive M | mk (xs : List M)\n",
        "public inductive E | mk (xs : List E)\n",
        "public inductive P | mk (xs : List P)\n",
    );
    let write_ws = |dir: &std::path::Path| {
        std::fs::create_dir_all(dir.join("Test")).unwrap();
        for (rel, src) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.toml", lakefile),
            ("Test/Defs.lean", defs),
            ("Test/Use.lean", consumer),
            ("Test/ModDefs.lean", mod_defs),
            ("Test/ModUse.lean", mod_consumer),
        ] {
            std::fs::write(dir.join(rel), src).unwrap();
        }
    };

    let extract_errors = |text: &str, ws: &std::path::Path| -> Vec<String> {
        let prefix = format!("{}/", ws.display());
        text.lines()
            .filter_map(|s| {
                let rest = s.strip_prefix("error: ")?;
                if rest == "build failed" {
                    return None;
                }
                Some(rest.replace(&prefix, ""))
            })
            .collect()
    };
    let extract_info = |text: &str, ws: &std::path::Path| -> Vec<String> {
        let prefix = format!("{}/", ws.display());
        text.lines()
            .filter_map(|s| {
                let rest = s.strip_prefix("info: ")?.replace(&prefix, "");
                if !rest.starts_with("Test/") || rest.contains("PANIC at ") {
                    return None;
                }
                Some(rest)
            })
            .collect()
    };

    // 1. Verify stock Lean's errors (file, line, column, message) and post-error state probes.
    let ws_stock = root.join("stock");
    write_ws(&ws_stock);
    let lake = elan.join("toolchains").join(toolchain).join("bin/lake");
    let run_lake = |target: &str| {
        let mut cmd = Command::new(&lake);
        cmd.current_dir(&ws_stock)
            .args(["build", target])
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        run_fixture_command(&mut cmd)
    };
    let s_use = run_lake("Test.Use");
    assert!(!s_use.status.success(), "stock Test.Use unexpectedly succeeded");
    let s_use_out = format!("{}\n{}", String::from_utf8_lossy(&s_use.stdout), String::from_utf8_lossy(&s_use.stderr));
    let s_use_errors = extract_errors(&s_use_out, &ws_stock);
    let s_use_info = extract_info(&s_use_out, &ws_stock);
    assert_eq!(s_use_errors.len(), 9, "stock Test.Use:\n{s_use_out}");

    let s_mod = run_lake("Test.ModUse");
    assert!(!s_mod.status.success(), "stock Test.ModUse unexpectedly succeeded");
    let s_mod_out = format!("{}\n{}", String::from_utf8_lossy(&s_mod.stdout), String::from_utf8_lossy(&s_mod.stderr));
    let s_mod_errors = extract_errors(&s_mod_out, &ws_stock);
    assert_eq!(s_mod_errors.len(), 2, "stock Test.ModUse:\n{s_mod_out}");

    // 2. Verify Leap matches stock's exact error lines (including positions) and probes on both files.
    let ws_leap = root.join("leap");
    write_ws(&ws_leap);
    let run_leap = |target: &str| {
        let mut cmd = Command::new(&leap);
        cmd.current_dir(&ws_leap)
            .args(["build", target])
            .env("HOME", &home)
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_CACHE_URL", "http://127.0.0.1:9")
            .env("LEAP_BUILD_LANES", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .env_remove("LEAP_BUILD_CACHE");
        run_fixture_command(&mut cmd)
    };
    let l_use = run_leap("Test.Use");
    assert!(!l_use.status.success(), "leap Test.Use unexpectedly succeeded");
    let l_use_out = format!("{}\n{}", String::from_utf8_lossy(&l_use.stdout), String::from_utf8_lossy(&l_use.stderr));
    assert_eq!(extract_errors(&l_use_out, &ws_leap), s_use_errors, "leap Test.Use:\n{l_use_out}");
    assert_eq!(extract_info(&l_use_out, &ws_leap), s_use_info, "leap Test.Use:\n{l_use_out}");

    let l_mod = run_leap("Test.ModUse");
    assert!(!l_mod.status.success(), "leap Test.ModUse unexpectedly succeeded");
    let l_mod_out = format!("{}\n{}", String::from_utf8_lossy(&l_mod.stdout), String::from_utf8_lossy(&l_mod.stderr));
    assert_eq!(extract_errors(&l_mod_out, &ws_leap), s_mod_errors, "leap Test.ModUse:\n{l_mod_out}");
}

/// An attribute forwarding `@[deprecated]` via `AttributeImpl.forwardedAttrs` suppresses
/// deprecation warnings (`Attribute.marksDeprecated`).
#[test]
fn forwarded_deprecated_attribute_suppresses_warnings() {
    check_project(&[
        ("AeneasMeta", include_str!("../fixtures/forwarded_deprecated_attr_producer.lean")),
        ("Aeneas", include_str!("../fixtures/forwarded_deprecated_attr_consumer.lean")),
    ]);
}

/// Lean 4.38 `ComputedFields`: constructors with only erased `Prop` fields are scalar,
/// generated `_override` declarations carry `@[nospecialize]`, and `@[macro_inline]` /
/// `@[specialize]` on computed fields are rejected.
#[test]
fn computed_fields_follow_438_rules() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/computed_fields_438.lean"))]);
}

/// Lean 4.38 `PartialFixpoint.Induction` (`fix_strong_induct` + `mkSomeLeHyp`), `do←` mutable
/// variable shadowing, and `set_option meta.restrict` rejection.
#[test]
fn partial_fixpoint_and_do_follow_438_rules() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/partial_fixpoint_and_do_438.lean"))]);
}

/// Lean 4.38 `meta.restrict`: blocks `#eval` and `@[init]` in a restricted library without
/// leaking the process restriction to an unrestricted dependent module built on the same lane.
#[test]
fn meta_restrict_blocks_eval_and_init_without_leaking_across_modules() {
    let fixture = Project::temporary("meta_restrict_438");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let ws = root.join("ws");
    std::fs::create_dir_all(&ws).unwrap();
    std::fs::write(ws.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    std::fs::write(
        ws.join("lakefile.toml"),
        concat!(
            "name = \"mr\"\n",
            "defaultTargets = [\"Restricted\", \"Unrestricted\"]\n\n",
            "[[lean_lib]]\n",
            "name = \"Restricted\"\n",
            "leanOptions = { meta.restrict = true }\n\n",
            "[[lean_lib]]\n",
            "name = \"Unrestricted\"\n",
        ),
    )
    .unwrap();
    std::fs::write(ws.join("Restricted.lean"), include_str!("../fixtures/meta_restrict_438.lean")).unwrap();
    std::fs::write(
        ws.join("Unrestricted.lean"),
        "import Restricted\ndef okEval438 : Nat := 7\n/-- info: 7 -/\n#guard_msgs in\n#eval okEval438\n",
    )
    .unwrap();
    let mut command = Command::new(&leap);
    command
        .current_dir(&ws)
        .args(["build", "Restricted", "Unrestricted"])
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_BUILD_CACHE", run_cache())
        .env("LAKE_NO_CACHE", "1")
        .env("LEAP_BUILD_LANES", "1")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let output = run_fixture_command(&mut command);
    assert!(
        output.status.success(),
        "meta.restrict multi-module build failed:\n{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
}

/// Throwing deriving handlers stop subsequent clauses, `mkElimApp` checks targets with `ensureHasType`,
/// `unifyEq?` recognizes `Fin` literals via `litToCtor`, `applyCoe` calls `mkCoe` directly, and batched
/// `do` `let`/`let mut`/reassignment chains match stock elaboration.
#[test]
fn elab_general_compat_matches_stock() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/elab_general_compat_handler.lean")),
        ("CompPoly", include_str!("../fixtures/elab_general_compat.lean")),
    ]);
}

/// leap's output for the file `source` and its exit status are stock's, but for the numbers of metavariables: these
/// depend on how many an implementation makes. Stock's output contains `expected`, and its exit status is `status`.
#[track_caller]
fn check_output_is_stocks(name: &'static str, source: &str, expected: &str, status: i32) {
    let fixture = Project::temporary(name);
    let root = &fixture.0;
    let (leap, home, elan) = leap_install(root);
    std::fs::write(root.join("Test.lean"), source).unwrap();
    let run = |command: &mut Command| {
        let out = run_fixture_command(command.current_dir(root).arg("Test.lean").env("ELAN_HOME", &elan).env("LEAP_NATIVE", "off").env("LEAP_NO_INSTR", "1")
            .env_remove("LEAP_BUILD_CACHE").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH"));
        let mut text = String::new();
        let mut number = false;
        for c in String::from_utf8(out.stdout).unwrap().chars() {
            if number && (c.is_ascii_digit() || c == '.') { continue; }
            text.push(c);
            number = ["?m.", "?u.", "_fvar."].iter().any(|prefix| text.ends_with(prefix));
        }
        (text, out.status.code())
    };
    let stock = run(&mut Command::new(elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lean")));
    assert!(stock.0.contains(expected) && stock.1 == Some(status), "{:?}: {}", stock.1, stock.0);
    let leap = run(Command::new(&leap).args(["env", "lean"]).env("HOME", &home));
    assert_eq!(leap.0, stock.0);
    assert_eq!(leap.1, stock.1);
}

/// The identifiers and projections of a pattern have the info that stock gives them, which linters and the editor read: functions with their
/// arguments, projections in inaccessible terms, and what binds a variable (#1243).
#[test]
fn terms_of_patterns_have_stocks_info() {
    check_output_is_stocks("pattern_terms", include_str!("../fixtures/pattern_terms.lean"), "2: Bar.b false", 0);
}

/// The body of an `elab`, `macro`, `macro_rules` or `elab_rules` command that fails has stock's errors at their places,
/// and no others (#1460).
#[test]
fn bodies_of_syntax_commands_have_stocks_errors() {
    check_output_is_stocks("syntax_command_errors", include_str!("../fixtures/syntax_command_errors.lean"), "failed to infer `let` declaration type", 1);
}

/// A declaration that the kernel refuses has stock's errors, and leaves in the environment what stock leaves: a structure's default value, an
/// opaque constant, a mutual block (#1460).
#[test]
fn refused_declarations_are_stocks() {
    check_output_is_stocks("refused_declarations", include_str!("../fixtures/refused_declarations.lean"), "declaration has free variables 'OpenDefault.y._default'", 1);
}

/// A `match` and what its elaboration expands to have stock's info: types, elaborators and positions, and the types a
/// linter infers once the declaration is over, an `example`'s too (#1439).
#[test]
fn matches_have_stocks_info() {
    check_output_is_stocks("match_info", include_str!("../fixtures/match_info.lean"), "Lean.Elab.Term.elabMatch : Option Nat", 0);
}

/// A function in an inaccessible pattern doesn't hide a number's offset: the equations, values and binder names of definitions with
/// `succ _` in a pattern are stock's.
#[test]
fn terms_of_functions_in_patterns_are_stocks() {
    check_output_is_stocks("pattern_offsets", include_str!("../fixtures/pattern_offsets.lean"), "truncate.eq_def", 0);
}

/// The info of an identifier's parts has the syntax that stock gives them, also when a macro made the identifier.
#[test]
fn parts_of_identifiers_have_stocks_syntax() {
    check_output_is_stocks("ident_info", include_str!("../fixtures/ident_info.lean"), "raw=alias width=5", 0);
}

/// A type mismatch names the sort that the elaborator has for a type: for an instance's output not the sort of its value (#1553).
#[test]
fn sorts_in_type_mismatches_are_stocks() {
    check_output_is_stocks("mismatch_sorts", include_str!("../fixtures/mismatch_sorts.lean"), "fun P Q => P + Q", 0);
}

/// Restoring after a postponed synthetic metavariable re-postpones (`resumePostponed`,
/// `SavedState.restore (restoreInfo := true)`) drops the partial info written by `withInfoHole`,
/// so enclosing `withSaveParentDeclInfoContext` (`let rec` / `where`) does not substitute a stale
/// `PartialTerm` into the hole and trigger false `linter.unusedVariables` warnings (#751).
#[test]
fn postponed_let_rec_unused_variables_match_stock() {
    let fixture = Project::temporary("postponed_let_rec_unused_vars");
    let root = &fixture.0;
    let (leap, home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");
    let stock_lean = elan.join("toolchains").join(toolchain).join("bin/lean");
    let file = root.join("Test.lean");
    let src = "\
set_option linter.unusedVariables true

inductive Q | all | exist

inductive E where
  | c (n : Nat)
  | q (k : Q) (e : E)

def letRecFmt (e : E) : Std.Format :=
  let rec go : E → Std.Format
    | .c n => f!\"{n}\"
    | .q k e =>
      let s := match k with | .all => \"a\" | .exist => \"e\"
      f!\"{s} ({go e})\"
  go e

instance : Repr E where
  reprPrec e prec :=
    let rec go : E → Std.Format
      | .c n => f!\"{n}\"
      | .q k e =>
        let s := match k with | .all => \"a\" | .exist => \"e\"
        f!\"{s} ({go e})\"
    if prec > 0 then Std.Format.paren (go e) else go e

def whereAppend (x : Option (String × Nat)) (needed : Bool) : List String :=
  go x needed
where
  go (procExc : Option (String × Nat)) (needed : Bool) : List String :=
    if needed then
      [\"a\"] ++
      (match procExc with | some (v, n) => [v ++ toString n] | none => []) ++
      [\"b\"]
    else []

def withGenuineUnused (e : E) : Std.Format :=
  let rec go : E → Std.Format
    | .c n => f!\"{n}\"
    | .q k e =>
      let unusedVar := 1
      let s := match k with | .all => \"a\" | .exist => \"e\"
      f!\"{s} ({go e})\"
  go e
";
    std::fs::write(&file, src).unwrap();

    let mut stock_cmd = Command::new(&stock_lean);
    stock_cmd
        .current_dir(root)
        .arg("Test.lean")
        .env("ELAN_HOME", &elan)
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let stock_out = run_fixture_command(&mut stock_cmd);
    assert!(
        stock_out.status.success(),
        "stock lean failed:\n{}\n{}",
        String::from_utf8_lossy(&stock_out.stdout),
        String::from_utf8_lossy(&stock_out.stderr)
    );

    let mut leap_cmd = Command::new(&leap);
    leap_cmd
        .current_dir(root)
        .args(["lean", "Test.lean"])
        .env("HOME", &home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_BUILD_CACHE")
        .env_remove("LEAP_BUILD_ERROR_FD")
        .env_remove("LEAP_RUN_CACHE_DIR")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let leap_out = run_fixture_command(&mut leap_cmd);
    assert!(
        leap_out.status.success(),
        "leap lean failed:\n{}\n{}",
        String::from_utf8_lossy(&leap_out.stdout),
        String::from_utf8_lossy(&leap_out.stderr)
    );

    let extract_warnings = |out: &std::process::Output| -> String {
        let prefix = format!("{}/", root.display());
        let combined = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let mut lines = Vec::new();
        let mut in_warning = false;
        for raw in combined.lines() {
            let line = raw.replace(&prefix, "");
            if let Some(rest) = line.strip_prefix("warning: ") {
                in_warning = true;
                lines.push(rest.to_string());
            } else if let Some((loc, rest)) = line.split_once(": warning: ") {
                in_warning = true;
                lines.push(format!("{loc}: {rest}"));
            } else if in_warning {
                lines.push(line);
            }
        }
        lines.join("\n")
    };
    let stock_msgs = extract_warnings(&stock_out);
    let leap_msgs = extract_warnings(&leap_out);
    assert!(stock_msgs.contains("unusedVar"), "expected genuine unusedVar warning in stock:\n{stock_msgs}");
    assert!(!stock_msgs.contains("`k`"), "unexpected warning on `k` in stock:\n{stock_msgs}");
    assert!(!stock_msgs.contains("`procExc`"), "unexpected warning on `procExc` in stock:\n{stock_msgs}");
    assert_eq!(leap_msgs, stock_msgs, "leap warnings differed from stock");
}

/// `declare_config_elab` / `def_eval_config_item` collects missing `EvalTerm` and `EvalExpr` field types in
/// Lean's `ExprSet` (`Std.HashSet Expr`) and derives instances in that set's bucket iteration order (#771).
#[test]
fn config_eval_derives_instances_in_lean_order() {
    let fixture = Project::temporary("config_eval_derive_order");
    let root = &fixture.0;
    let (leap, home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");
    let stock_lean = elan.join("toolchains").join(toolchain).join("bin/lean");
    let file = root.join("Order.lean");
    let src = "\
import Lean.Elab.ConfigEval
import Std.Tactic.BVDecide.Syntax

open Lean

set_option trace.Compiler.saveBase true

declare_config_elab readBVConfig Lean.Elab.Tactic.BVDecide.BVDecideConfig

inductive CfgA | a1 | a2
inductive CfgB | b1 | b2
inductive CfgC | c1 | c2
inductive CfgD | d1 | d2
inductive CfgE | e1 | e2
inductive CfgF | f1 | f2
inductive CfgG | g1 | g2
inductive CfgH | h1 | h2
inductive CfgI | i1 | i2
inductive CfgJ | j1 | j2
inductive CfgK | k1 | k2
inductive CfgL | l1 | l2
inductive CfgM | m1 | m2
inductive CfgN | n1 | n2

structure BigCfg where
  f1 : Option CfgA := none
  f2 : Array CfgB := #[]
  f3 : Option CfgA := some .a1
  f4 : CfgC × CfgD := (.c1, .d1)
  f5 : List (Option CfgE) := []
  f6 : CfgF := .f1
  f7 : CfgG := .g1
  f8 : CfgH := .h1
  f9 : CfgI := .i1
  f10 : CfgJ := .j1
  f11 : CfgK := .k1
  f12 : CfgL := .l1
  f13 : CfgM := .m1
  f14 : CfgN := .n1
  f15 : CfgF := .f2
  f16 : CfgG := .g2
  f17 : Array CfgB := #[.b1]

declare_config_elab readBigConfig BigCfg
";
    std::fs::write(&file, src).unwrap();

    let mut stock_cmd = Command::new(&stock_lean);
    stock_cmd
        .current_dir(root)
        .arg("Order.lean")
        .env("ELAN_HOME", &elan)
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let stock_out = run_fixture_command(&mut stock_cmd);
    assert!(
        stock_out.status.success(),
        "stock lean failed:\n{}\n{}",
        String::from_utf8_lossy(&stock_out.stdout),
        String::from_utf8_lossy(&stock_out.stderr)
    );

    let mut leap_cmd = Command::new(&leap);
    leap_cmd
        .current_dir(root)
        .args(["env", "lean", "Order.lean"])
        .env("HOME", &home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_BUILD_CACHE")
        .env_remove("LEAP_BUILD_ERROR_FD")
        .env_remove("LEAP_RUN_CACHE_DIR")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let leap_out = run_fixture_command(&mut leap_cmd);
    assert!(
        leap_out.status.success(),
        "leap lean failed:\n{}\n{}",
        String::from_utf8_lossy(&leap_out.stdout),
        String::from_utf8_lossy(&leap_out.stderr)
    );

    let extract_eval_defs = |out: &std::process::Output| -> Vec<String> {
        let combined = format!(
            "{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        combined
            .lines()
            .filter_map(|raw| {
                let line = raw.trim();
                let rest = line.strip_prefix("def ")?;
                let name = rest.split_whitespace().next()?;
                if (name.contains("instEvalTerm") && name.ends_with(".evalTerm"))
                    || (name.contains("instEvalExpr") && name.ends_with(".evalExpr"))
                {
                    Some(name.to_owned())
                } else {
                    None
                }
            })
            .collect()
    };

    let stock_defs = extract_eval_defs(&stock_out);
    let leap_defs = extract_eval_defs(&leap_out);
    let epr_pos = stock_defs
        .iter()
        .position(|s| s.contains("instEvalTerm") && s.contains("EprSymBreak"))
        .unwrap_or_else(|| panic!("missing EprSymBreak in stock trace: {stock_defs:?}"));
    let solver_pos = stock_defs
        .iter()
        .position(|s| s.contains("instEvalTerm") && s.contains("SolverMode"))
        .unwrap_or_else(|| panic!("missing SolverMode in stock trace: {stock_defs:?}"));
    assert!(epr_pos < solver_pos, "expected stock to emit EprSymBreak before SolverMode: {stock_defs:?}");
    assert_eq!(leap_defs, stock_defs, "config_eval derived instance order differed from stock");
}

/// `x[r]` for a range `r` uses `GetElem.getElem` when `Init.Data.Slice.Notation` is not imported,
/// and `Std.*.Sliceable.mkSlice` when it is (#795).
#[test]
fn range_index_without_slice_notation_matches_stock() {
    let fixture = Project::temporary("range_index_without_slice_notation");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock_lean = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lean");

    let no_slice_src = concat!(
        "prelude\n",
        "import Init.Data.Range.Polymorphic.PRange\n",
        "import Init.GetElem\n",
        "set_option pp.notation false\n",
        "structure X where\n",
        "  a : Nat\n",
        "instance : GetElem X (Std.Rci Nat) Nat (fun _ _ => True) where\n",
        "  getElem x _ _ := x.a\n",
        "instance : GetElem X (Std.Rco Nat) Nat (fun _ _ => True) where\n",
        "  getElem x _ _ := x.a\n",
        "def readRci (x : X) : Nat := x[1...*]\n",
        "def readRco (x : X) : Nat := x[1...2]\n",
        "#print readRci\n",
        "#print readRco\n",
    );
    let with_slice_src = concat!(
        "prelude\n",
        "import Init.Data.Slice.Notation\n",
        "import Init.GetElem\n",
        "set_option pp.notation false\n",
        "structure X where\n",
        "  a : Nat\n",
        "instance : Std.Rci.Sliceable X Nat Nat where\n",
        "  mkSlice x _ := x.a\n",
        "def sliceRci (x : X) : Nat := x[1...*]\n",
        "#print sliceRci\n",
    );
    let custom_macro_src = concat!(
        "prelude\n",
        "import Init.Data.Slice.Notation\n",
        "import Init.GetElem\n",
        "set_option pp.notation false\n",
        "def customIndex (_ : Nat) (_ : Nat) : Nat := 99\n",
        "macro_rules\n",
        "  | `($x[$i]) => `(customIndex $x $i)\n",
        "def useCustom (x : Nat) : Nat := x[1]\n",
        "#print useCustom\n",
    );

    let init_candidates_src = concat!(
        "import Lean.Elab.Util\n",
        "open Lean Elab in\n",
        "#eval show CoreM Unit from do\n",
        "  let names := (macroAttribute.getEntries (← getEnv) `«term__[_]»).map (·.declName)\n",
        "  IO.println s!\"INIT_GET_ELEM_MACROS:{names}\"\n",
    );

    for (name, src, expected_fn) in [
        ("NoSlice.lean", no_slice_src, "getElem x"),
        ("WithSlice.lean", with_slice_src, "Std.Rci.Sliceable.mkSlice"),
        ("CustomMacro.lean", custom_macro_src, "customIndex"),
        (
            "InitCandidates.lean",
            init_candidates_src,
            "INIT_GET_ELEM_MACROS:[Std.«_aux_Init_Data_Slice_Notation___macroRules_term__[_]_1», «_aux_Init_GetElem___macroRules_term__[_]_1»]",
        ),
    ] {
        let file = root.join(name);
        std::fs::write(&file, src).unwrap();

        let stock_out = run_fixture_command(
            Command::new(&stock_lean)
                .arg(&file)
                .env("ELAN_HOME", &elan)
                .env_remove("LEAN_PATH")
                .env_remove("LEAP_LEAN_PATH"),
        );
        let stock_text = format!(
            "{}{}",
            String::from_utf8_lossy(&stock_out.stdout),
            String::from_utf8_lossy(&stock_out.stderr),
        );
        assert!(stock_out.status.success(), "stock failed on {name}:\n{stock_text}");
        assert!(stock_text.contains(expected_fn), "expected {expected_fn} in stock output for {name}:\n{stock_text}");

        let leap_out = run_fixture_command(
            Command::new(&leap)
                .args(["lean", file.to_str().unwrap()])
                .env("HOME", &leap_home)
                .env("ELAN_HOME", &elan)
                .env("LEAP_NO_INSTR", "1")
                .env_remove("LEAN_PATH")
                .env_remove("LEAP_LEAN_PATH")
                .env_remove("LEAP_BUILD_CACHE"),
        );
        let leap_text = format!(
            "{}{}",
            String::from_utf8_lossy(&leap_out.stdout),
            String::from_utf8_lossy(&leap_out.stderr),
        );
        assert!(leap_out.status.success(), "leap failed on {name}:\n{leap_text}");
        let extract_prints = |text: &str| -> Vec<String> {
            let mut out = Vec::new();
            for line in text.lines() {
                let line = line.trim();
                if line.is_empty()
                    || line.starts_with("Loading ")
                    || line.starts_with("ℹ ")
                    || line.starts_with("✔ ")
                    || line.starts_with("Preparing ")
                {
                    continue;
                }
                let cleaned = if let Some(rest) = line.strip_prefix("info: ")
                    && let Some((_, body)) = rest.split_once(": ")
                {
                    body
                } else {
                    line
                };
                out.push(cleaned.to_owned());
            }
            out
        };
        assert_eq!(
            extract_prints(&leap_text),
            extract_prints(&stock_text),
            "leap output differed from stock on {name}\nleap:\n{leap_text}\nstock:\n{stock_text}"
        );
    }
}

/// Native `expandDoFor` (`core_macros.rs`) matches stock Lean on all single/multi-collection,
/// pattern, hole, proof, nested control-flow, and error forms.
#[test]
fn do_for_macro_matches_stock() {
    check_project(&[("CompPoly", include_str!("../fixtures/do_for_macro_compat.lean"))]);
}

/// Well-founded definitions run `abstractNestedProofs` with `cache = false`; repeated closures
/// under distinct binders or match arms must match stock's auxiliary proof constants.
#[test]
fn nested_proofs_wf_repeated_closure_matches_stock() {
    check_project(&[("CompPoly", include_str!("../fixtures/nested_proofs_wf_compat.lean"))]);
}

/// A Lean `@[term_elab]` returning an assigned metavariable keeps that metavariable across `runTerm`
/// instead of instantiating it before `ensure_has_type`, matching stock `elabUsingElabFnsAux`.
#[test]
fn run_term_preserves_assigned_mvars() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/run_term_assigned_mvar.lean"))]);
}

/// Batched `let [mut] x [: T] ← e` elaboration matches stock Lean on plain/mutable bind runs,
/// `e >>= pure` contraction, `pure` fallback, coercions, partial batches, and deferred metavariables.
#[test]
fn do_bind_batch_matches_stock() {
    check_project(&[("CompPoly", include_str!("../fixtures/do_bind_batch_compat.lean"))]);
}

/// `attribute [-instance]` erases from Lean's `instanceExtension` as well as the native scope,
/// reports missing `[instance]` attributes, and restores on section exit.
#[test]
fn erase_instance_matches_stock() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/erase_instance_compat.lean"))]);
}

/// Non-exporting `Environment.find?` and `Kernel.Environment.constants.find?` must still see a
/// non-exposed definition's body when called from Lean code inside a `module` file's `public section`
/// (e.g. `compileDecl` inside a deriving handler), while exporting `Environment.find?` still masks it.
#[test]
fn public_section_deriving_compile_matches_stock() {
    check_project(&[
        ("Aeneas", include_str!("../fixtures/public_section_deriving_compile_handler.lean")),
        ("AeneasMeta", include_str!("../fixtures/public_section_deriving_compile_user.lean")),
    ]);
}

/// Selecting an environment whose record-layer visibility changes in an outer overlay depth replays that
/// outer journal underneath active overlays and updates each overlay's saved pre-overlay snapshot so the
/// visibility change persists after the overlay exits (#957).
#[test]
fn select_record_layers_outer_journal_matches_stock() {
    let fixture = Project::temporary("outer_layer_select");
    let root = &fixture.0;
    let (leap, home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");
    let stock_lean = elan.join("toolchains").join(toolchain).join("bin/lean");
    let file = root.join("OuterLayer.lean");
    let src = r#"import Lean
open Lean Meta Elab Command Tactic

namespace OuterLayerTest

class Tag (α : Type) where
  val : Nat

@[instance_reducible] def tagNat : Tag Nat := ⟨1⟩
@[instance_reducible] def tagBool : Tag Bool := ⟨2⟩
@[instance_reducible] def tagString : Tag String := ⟨3⟩
@[instance_reducible] def tagInt : Tag Int := ⟨4⟩
@[instance_reducible] def tagUnit : Tag Unit := ⟨5⟩

def f (n : Nat) : Nat := n
axiom f_eq (n : Nat) : f n = n
def g (n : Nat) : Nat := n
axiom g_eq (n : Nat) [Tag Nat] : g n = n
def gStr (s : String) : String := s
axiom gStr_eq (s : String) [Tag String] : gStr s = s

def canSimpG : TermElabM Bool := do
  let goalTy ← mkEq (mkApp (mkConst ``g) (mkNatLit 3)) (mkNatLit 3)
  let m ← mkFreshExprMVar goalTy
  try
    let rem ← Tactic.run m.mvarId! (evalTactic (← `(tactic| simp [g_eq])))
    return rem.isEmpty
  catch _ =>
    return false

-- 1. Hide and restore a depth-0 native record layer from inside an active depth-1 `Simp.main` overlay.
elab "test_outer_layer" : command => do
  let envBefore ← getEnv
  Elab.Command.elabCommand (← `(command| attribute [instance] tagNat))
  let envWithNat ← getEnv
  liftTermElabM do
    let s0 ← canSimpG
    addInstance ``tagBool .global 1000
    let thms ← ({} : SimpTheorems).addConst ``f_eq
    let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let target := mkApp (mkConst ``f) (mkNatLit 0)
    let baseMethods := Simp.mkDefaultMethodsCore #[]
    let methods : Simp.Methods := { baseMethods with
      pre := fun e => do
        if e.isAppOf ``f then
          let _ ← withEnv envBefore <| Term.TermElabM.run' canSimpG
          setEnv envBefore
          return .done { expr := e }
        return .continue
    }
    let _ ← Simp.main target ctx (methods := methods)
    let sAfterHide ← canSimpG
    addInstance ``tagBool .global 1000
    let methods2 : Simp.Methods := { baseMethods with
      pre := fun e => do
        if e.isAppOf ``f then
          setEnv envWithNat
          let _ ← Term.TermElabM.run' canSimpG
          return .done { expr := e }
        return .continue
    }
    let _ ← Simp.main target ctx (methods := methods2)
    let sAfterRestore ← canSimpG
    logInfo m!"outer: before={s0}, afterHide={sAfterHide}, afterRestore={sAfterRestore}"

test_outer_layer

-- 2. Nested `Simp.Methods` callback adding an instance before nested `Simp.simp` inside `run_meta`.
run_meta do
  withoutModifyingEnv do
    let thms ← ({} : SimpTheorems).addConst ``gStr_eq
    let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let target := mkApp (mkConst ``gStr) (mkStrLit "hi")
    let baseMethods := Simp.mkDefaultMethodsCore #[]
    let methods : Simp.Methods := { baseMethods with
      pre := fun e => do
        if e.isAppOf ``gStr then
          if (← synthInstance? (mkApp (mkConst ``Tag) (mkConst ``String))).isNone then
            addInstance ``tagString .global 1000
            let r ← Simp.simp e
            return .done r
        return .continue
    }
    let (res, _) ← Simp.main target ctx (methods := methods)
    logInfo m!"nested: {res.expr}"

def canSplitConst (declName : Name) : TermElabM Bool := do
  let some _ := (← getEnv).find? declName | return false
  let optNat := mkApp (mkConst ``Option [Level.zero]) (mkConst ``Nat)
  let goalTy ← withLocalDeclD `x optNat fun x => do
    let lhs := mkApp (mkConst declName) x
    mkForallFVars #[x] (← mkEq lhs (mkNatLit 0))
  let m ← mkFreshExprMVar goalTy
  try
    let rem ← Tactic.run m.mvarId! do
      evalTactic (← `(tactic| intro x))
      evalTactic (← `(tactic| unfold $(mkIdent declName)))
      evalTactic (← `(tactic| split))
    return rem.length == 2
  catch _ =>
    return false

def elabCmdInMeta (stx : TSyntax `command) : MetaM Unit := do
  let ctx : Command.Context := {
    fileName := "<test>", fileMap := FileMap.ofString "", snap? := none, cancelTk? := none
  }
  let st := Command.mkState (← getEnv) {} (← getOptions)
  let ((), st') ← ((Elab.Command.elabCommand stx).run ctx).run st
  setEnv st'.env

-- 3. Auxiliary matcher elaborated in a depth-0 layer, hidden and restored from inside an overlay, checked after exit.
elab "test_aux_matcher_outer" : command => do
  let envBefore ← getEnv
  Elab.Command.elabCommand (← `(command| attribute [instance] tagInt))
  Elab.Command.elabCommand (← `(command|
    def $(mkIdent `auxM1) (x : Option Nat) : Nat := match x with | some n => n + 1 | none => 0))
  let envWithM1 ← getEnv
  liftTermElabM do
    let s0 ← canSplitConst `OuterLayerTest.auxM1
    addInstance ``tagBool .global 1000
    let thms ← ({} : SimpTheorems).addConst ``f_eq
    let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let target := mkApp (mkConst ``f) (mkNatLit 0)
    let baseMethods := Simp.mkDefaultMethodsCore #[]
    let methodsHide : Simp.Methods := { baseMethods with
      pre := fun e => do
        if e.isAppOf ``f then
          setEnv envBefore
          return .done { expr := e }
        return .continue
    }
    let _ ← Simp.main target ctx (methods := methodsHide)
    let sAfterHide ← canSplitConst `OuterLayerTest.auxM1
    addInstance ``tagBool .global 1000
    let methodsRestore : Simp.Methods := { baseMethods with
      pre := fun e => do
        if e.isAppOf ``f then
          setEnv envWithM1
          return .done { expr := e }
        return .continue
    }
    let _ ← Simp.main target ctx (methods := methodsRestore)
    let sAfterRestore ← canSplitConst `OuterLayerTest.auxM1
    logInfo m!"aux_outer: before={s0}, afterHide={sAfterHide}, afterRestore={sAfterRestore}"

test_aux_matcher_outer

-- 4. Matcher registered inside overlay A outlives A, then survives a depth-0 replay inside overlay B and B's exit.
elab "test_aux_outlives_overlay" : command => do
  let env0 ← getEnv
  Elab.Command.elabCommand (← `(command| attribute [instance] tagUnit))
  liftTermElabM do
    let thms ← ({} : SimpTheorems).addConst ``f_eq
    let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let target := mkApp (mkConst ``f) (mkNatLit 0)
    let baseMethods := Simp.mkDefaultMethodsCore #[]
    let methodsA : Simp.Methods := { baseMethods with
      pre := fun e => do
        if e.isAppOf ``f then
          elabCmdInMeta (← `(command|
            def $(mkIdent `auxOutlive) (x : Option Nat) : Nat := match x with | some n => n + 2 | none => 1))
          return .done { expr := e }
        return .continue
    }
    let _ ← Simp.main target ctx (methods := methodsA)
    let sAfterA ← canSplitConst `auxOutlive
    let methodsB : Simp.Methods := { baseMethods with
      pre := fun e => do
        if e.isAppOf ``f then
          let _ ← withEnv env0 <| Term.TermElabM.run' canSimpG
          return .done { expr := e }
        return .continue
    }
    let _ ← Simp.main target ctx (methods := methodsB)
    let sAfterB ← canSplitConst `auxOutlive
    logInfo m!"aux_outlive: afterA={sAfterA}, afterB={sAfterB}"

test_aux_outlives_overlay

-- 5. Registration-only layer (matcher, no instance/simp records) hidden and restored from inside an overlay.
elab "test_aux_reg_only" : command => do
  let envBefore ← getEnv
  Elab.Command.elabCommand (← `(command|
    def $(mkIdent `auxRegOnly) (x : Option Nat) : Nat := match x with | some n => n + 3 | none => 2))
  let envWithM ← getEnv
  liftTermElabM do
    let s0 ← canSplitConst `OuterLayerTest.auxRegOnly
    let thms ← ({} : SimpTheorems).addConst ``f_eq
    let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let target := mkApp (mkConst ``f) (mkNatLit 0)
    let baseMethods := Simp.mkDefaultMethodsCore #[]
    let methodsHide : Simp.Methods := { baseMethods with
      pre := fun e => do
        if e.isAppOf ``f then
          setEnv envBefore
          return .done { expr := e }
        return .continue
    }
    let _ ← Simp.main target ctx (methods := methodsHide)
    let sAfterHide ← canSplitConst `OuterLayerTest.auxRegOnly
    let methodsRestore : Simp.Methods := { baseMethods with
      pre := fun e => do
        if e.isAppOf ``f then
          setEnv envWithM
          return .done { expr := e }
        return .continue
    }
    let _ ← Simp.main target ctx (methods := methodsRestore)
    let sAfterRestore ← canSplitConst `OuterLayerTest.auxRegOnly
    logInfo m!"aux_reg_only: before={s0}, afterHide={sAfterHide}, afterRestore={sAfterRestore}"

test_aux_reg_only

end OuterLayerTest
"#;
    std::fs::write(&file, src).unwrap();

    let mut stock_cmd = Command::new(&stock_lean);
    stock_cmd
        .current_dir(root)
        .arg("OuterLayer.lean")
        .env("ELAN_HOME", &elan)
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let stock_out = run_fixture_command(&mut stock_cmd);
    assert!(
        stock_out.status.success(),
        "stock lean failed:\n{}\n{}",
        String::from_utf8_lossy(&stock_out.stdout),
        String::from_utf8_lossy(&stock_out.stderr)
    );

    let mut leap_cmd = Command::new(&leap);
    leap_cmd
        .current_dir(root)
        .args(["env", "lean", "OuterLayer.lean"])
        .env("HOME", &home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_BUILD_CACHE")
        .env_remove("LEAP_BUILD_ERROR_FD")
        .env_remove("LEAP_RUN_CACHE_DIR")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let leap_out = run_fixture_command(&mut leap_cmd);
    assert!(
        leap_out.status.success(),
        "leap lean failed:\n{}\n{}",
        String::from_utf8_lossy(&leap_out.stdout),
        String::from_utf8_lossy(&leap_out.stderr)
    );

    let stock_stdout = String::from_utf8_lossy(&stock_out.stdout);
    let leap_stdout = String::from_utf8_lossy(&leap_out.stdout);
    assert_eq!(leap_stdout, stock_stdout, "leap output differed from stock");
    for expected in [
        "outer: before=true, afterHide=false, afterRestore=true",
        "nested: \"hi\"",
        "aux_outer: before=true, afterHide=false, afterRestore=true",
        "aux_outlive: afterA=true, afterB=true",
        "aux_reg_only: before=true, afterHide=false, afterRestore=true",
    ] {
        assert!(
            stock_stdout.contains(expected),
            "missing `{expected}` in stock output:\n{stock_stdout}"
        );
    }
}

/// The definitions that `macro_rules`, `elab_rules`, `notation` and their like make have stock's macro scopes (#969).
#[test]
fn generated_syntax_definitions_have_stocks_scopes() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/generated_definition_scopes.lean"))]);
}

/// Commands that declare a helper take a quotation context for it, as stock's do (#940).
#[test]
fn syntax_commands_take_stocks_quotation_contexts() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/quotation_contexts_of_commands.lean"))]);
}

#[test]
fn syntax_command_expose_attributes_match_stock() {
    // 1. Minimal module-file repro (#1147) plus all syntax-extending commands with @[expose]/@[no_expose],
    //    warning parity across module sections/local/options, attribute macro expansion, and error parity.
    let minimal = r##"module
public meta import Lean.Elab.Command

@[expose] elab "#hello" : command => pure ()
"##;

    let mod_defs = r##"module
public meta import Lean.Elab.Command

private meta def secretCmd : Lean.Elab.Command.CommandElab := fun _ => pure ()
macro "my_expose" : attr => `(attr| expose)

@[expose] syntax (name := expStx) "#expStx" : command
syntax (name := hidStx) "#hidStx" : command
@[no_expose] syntax (name := noExpStx) "#noExpStx" : command
@[expose] local syntax (name := locExpStx) "#locExpStx" : command
@[no_expose] local syntax (name := locNoExpStx) "#locNoExpStx" : command

@[expose] elab (name := expElab) "#expElab" : command => do
  secretCmd (← pure Lean.Syntax.missing)
elab (name := hidElab) "#hidElab" : command => pure ()
@[no_expose] elab (name := noExpElab) "#noExpElab" : command => pure ()
@[expose] local elab "#locExpElab" : command => pure ()
@[my_expose] elab (name := macExpElab) "#macExpElab" : command => pure ()

@[expose] macro (name := expMac) "#expMac" : command => `(def _m1 := 1)
macro (name := hidMac) "#hidMac" : command => `(def _m2 := 1)
@[no_expose] macro (name := noExpMac) "#noExpMac" : command => `(def _m3 := 1)
@[expose] local macro "#locExpMac" : command => `(def _m4 := 1)

@[expose] notation (name := expNot) "⟪" x "⟫" => x
notation (name := hidNot) "⟨⟨" x "⟩⟩" => x
@[no_expose] notation (name := noExpNot) "⦃" x "⦄" => x
@[expose] local notation "⟦" x "⟧" => x

@[expose] infixl:65 (name := expInf) " ⊕₁ " => Nat.add
infixl:65 (name := hidInf) " ⊕₂ " => Nat.add
@[no_expose] infixl:65 (name := noExpInf) " ⊕₃ " => Nat.add
@[expose] prefix:75 (name := expPref) "♯₁" => Nat.succ

@[expose] elab_rules : command | `(expStx| #expStx) => pure ()
@[no_expose] elab_rules : command | `(hidStx| #hidStx) => pure ()
@[expose] local elab_rules : command | `(locExpStx| #locExpStx) => pure ()
elab_rules : command | `(noExpStx| #noExpStx) => do
  secretCmd (← pure Lean.Syntax.missing)

/--
error: Unknown identifier `secretCmd`

Note: A private declaration `secretCmd` (from the current module) exists but would need to be public to access here.
-/
#guard_msgs in
@[expose] elab_rules : command | `(expStx| #expStx) => do
  secretCmd (← pure Lean.Syntax.missing)

@[expose] macro_rules | `(expStx| #expStx) => `(def _r1 := 1)
@[no_expose] macro_rules | `(hidStx| #hidStx) => `(def _r2 := 1)
@[expose] local macro_rules | `(locExpStx| #locExpStx) => `(def _r3 := 1)
@[expose] macro_rules (kind := expStx) | _x => `(def _r4 := 1)
@[no_expose] macro_rules (kind := hidStx) | _x => `(def _r5 := 1)
@[expose] local macro_rules (kind := expStx) | _x => `(def _r6 := 1)

@[expose] public meta section
@[expose] elab (name := secExpElab) "#secExpElab" : command => pure ()
@[no_expose] elab (name := secNoExpElab) "#secNoExpElab" : command => pure ()
@[expose, no_expose] elab (name := secBothElab) "#secBothElab" : command => pure ()
elab (name := secDefElab) "#secDefElab" : command => pure ()
end

@[expose] public section
@[expose] elab "#pubSecExpElab" : command => pure ()
@[no_expose] elab "#pubSecNoExpElab" : command => pure ()
end

set_option warn.exposeOnPrivate false in
@[expose] local elab "#optPriv" : command => pure ()

set_option warn.redundantExpose false in
@[no_expose] elab "#optRed" : command => pure ()

/-- error: Scoped attributes must be used inside namespaces -/
#guard_msgs in
@[scoped expose] elab "#scopedOutside" : command => pure ()

/-- error: Cannot add attribute `[expose]`: This attribute can only be added when declaring a `def` -/
#guard_msgs in
@[expose] axiom badAx : Nat

/-- error: Cannot add attribute `[expose]`: This attribute can only be added when declaring a `def` -/
#guard_msgs in
@[expose] theorem badThm : True := trivial

/-- error: Cannot add attribute `[expose]`: This attribute can only be added when declaring a `def` -/
#guard_msgs in
@[expose] inductive BadInd where | mk

/-- error: Cannot add attribute `[expose]`: This attribute can only be added when declaring a `def` -/
#guard_msgs in
@[expose] structure BadStr where x : Nat

def badTarget : Nat := 1

/-- error: Cannot add attribute `[expose]`: This attribute can only be added when declaring a `def` -/
#guard_msgs in
attribute [expose] badTarget

/-- error: Cannot add attribute `[no_expose]`: This attribute can only be added when declaring a `def` -/
#guard_msgs in
attribute [no_expose] badTarget
"##;

    // 2. Non-module file: @[expose]/@[no_expose] warn outside a `module` file on all syntax commands.
    let non_module = r##"import Lean.Elab.Command

@[expose] syntax (name := nmStx) "#nmStx" : command
@[no_expose] syntax (name := nmStx2) "#nmStx2" : command
@[expose] elab "#nmElab" : command => pure ()
@[no_expose] elab "#nmElab2" : command => pure ()
@[expose] macro "#nmMac" : command => `(def _nm1 := 1)
@[expose] notation "⟪" x "⟫" => x
@[expose] infixl:65 " ⊕₄ " => Nat.add
@[expose] elab_rules : command | `(nmStx| #nmStx) => pure ()
@[expose] macro_rules
  | `(nmStx| #nmStx) => `(def _nm2 := 1)
  | `(nmStx2| #nmStx2) => `(def _nm3 := 1)
"##;

    // 3. Consumer module checking which generated definitions actually exposed their bodies.
    let consumer = r##"module
public meta import CompPoly.Fields.BLS12_377
public meta import CompPoly.Fields.BLS12_381

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let names := [
    `expStx, `hidStx, `noExpStx,
    `expElab, `hidElab, `noExpElab, `macExpElab,
    `expMac, `hidMac, `noExpMac,
    `expNot, `hidNot, `noExpNot,
    `expInf, `hidInf, `noExpInf, `expPref,
    `secExpElab, `secNoExpElab, `secBothElab, `secDefElab
  ]
  for n in names do
    let hasVal : Bool := match env.find? n with
      | some (.defnInfo _) => true
      | _ => false
    logInfo m!"{n}={hasVal}"
"##;

    let project = check_project(&[
        ("CompPoly.Fields.BLS12_377", minimal),
        ("CompPoly.Fields.BLS12_381", mod_defs),
        ("CompPoly", consumer),
    ]);
    check_project(&[("CompPoly", non_module)]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    for expected in [
        "expStx=true",
        "hidStx=false",
        "noExpStx=false",
        "expElab=true",
        "hidElab=false",
        "macExpElab=true",
        "expMac=true",
        "hidMac=false",
        "expNot=true",
        "hidNot=false",
        "expInf=true",
        "hidInf=false",
        "expPref=true",
        "secExpElab=true",
        "secNoExpElab=false",
        "secBothElab=false",
        "secDefElab=true",
    ] {
        assert!(messages.contains(expected), "missing `{expected}` in:\n{messages}");
    }
}

/// Leaf-kind syntax handlers (`@[term_elab ident]`, `@[macro ident]`, `macro_rules (kind := ident)`,
/// and `expandMacro?` on leaf syntax) dispatch on Lean's `Syntax.getKind` rather than `Name::ANON`
/// (#1164). Covers both imported/scoped handlers (as in Iris's `local stepindex`) and same-module
/// handlers.
#[test]
fn leaf_syntax_kind_elaborators_and_macros_match_stock() {
    check_project(&[
        ("Aeneas", include_str!("../fixtures/leaf_syntax_kind_defs.lean")),
        ("AeneasMeta", include_str!("../fixtures/leaf_syntax_kind_user.lean")),
    ]);
}

/// Expressions returned from Lean frames (`run_term`, `register_pending` coercions, `simp`/`cbv`
/// callbacks, `do` handlers, `native_decide_proof`, and `term_reader` section variables) must
/// project aliased free variables into the active local context rather than returning stale root
/// `FVarId`s (#1168).
#[test]
fn run_term_aliased_fvar_in_context_matches_stock() {
    check_project(&[
        ("Aeneas", include_str!("../fixtures/run_term_aliased_fvar_defs.lean")),
        ("AeneasMeta", include_str!("../fixtures/run_term_aliased_fvar_user.lean")),
    ]);
}

/// Native `TermElabM` entries (`elabTerm`, `elabDo`, `runFixedTerm`, `synthesizeSyntheticMVars`)
/// mirror newly registered and still-postponed typeclass metavariables into Lean's
/// `Term.State.pendingMVars` and `syntheticMVars` so Lean term elaborators (such as Iris's
/// `fillStepIndex`) observe them as in stock Lean (#1169).
#[test]
fn pending_typeclass_mvars_sync_across_elab_term_matches_stock() {
    check_project(&[
        ("Aeneas", include_str!("../fixtures/pending_typeclass_mvars_defs.lean")),
        ("AeneasMeta", include_str!("../fixtures/pending_typeclass_mvars_user.lean")),
    ]);
}

/// Formatting messages logged inside rolled-back Verso docstring blocks, `withoutModifyingEnv`
/// commands, or backtracking tactics (`LiveEnvironment::with`) must not re-select the rolled-back
/// record layers (`DeclRanges`, `SimpThm`, etc.) onto the module's native record stores (#1204).
#[test]
fn verso_doc_rollback_records_match_stock() {
    check_project(&[
        ("Aeneas", include_str!("../fixtures/verso_doc_rollback_records.lean")),
    ]);
}

/// Nested commands (`variable ... in cmd`, macro-expanded command sequences, and their forwarded
/// forms under `#guard_msgs`) discard scratch metavariables before the next sibling runs so
/// `MetavarContext.mvarCounter` matches stock Lean (#1170), without clobbering exceptions logged
/// outside `elab_nested_command` or outer state during `liftCommandElabM`.
#[test]
fn nested_command_mvar_reset_matches_stock() {
    check_project(&[(
        "Aeneas",
        include_str!("../fixtures/nested_command_mvar_reset.lean"),
    )]);

    // Also test non-forwarded throwing nested commands (`variable (n : Nat) in #check (n : String)`
    // and a macro expanding to a failing `#check` over a local followed by `#my_synth`): the
    // error message must still render local `n` cleanly and the following sibling must see `c0=2 c1=9`.
    let non_forwarded_fail = r##"
import Lean
open Lean Elab Command Meta

class MyBI (P : Type u)
class MyEmbed (P1 P2 : Type u) [MyBI P1] [MyBI P2]
inductive MyIO | in | out
@[reducible] def mySemi (_ : MyIO) (α : Sort u) : Sort u := α
class MyFrom (io : MyIO) {P1 : mySemi io (Type u)} {P2 : Type u} {α : outParam (Type u)}
    [mySemi io (MyBI P1)] [MyBI P2] (M : mySemi io Nat) (φ : outParam Prop) (sel : outParam α) (x : P2) (y : outParam P1)

syntax (name := my_synth) "#my_synth " term : command
@[command_elab my_synth]
def mySynthElab : CommandElab
  | `(#my_synth $t) =>
    withoutModifyingEnv <| Command.runTermElabM fun _ => Term.withDeclName `_my_synth do
      let mc0 ← getMCtx
      let _ ← Term.elabTerm t none
      let mc1 ← getMCtx
      logInfo m!"c0={mc0.mvarCounter} c1={mc1.mvarCounter}"
  | _ => throwUnsupportedSyntax

macro "pair_fail_then_synth " p1:ident p2:ident : command => `(
  variable (n : Nat) in #check (n : String)
  #my_synth MyFrom (P1 := $p1) .out _ _ (sorry : $p2) (sorry : $p1) _
)

variable (n : Nat) in #check (n : String)

section S
variable {P1 P2 : Type u} [MyBI P1] [MyBI P2] [MyEmbed P1 P2]
pair_fail_then_synth P1 P2
end S
"##;
    let project = fixture_failing(&[("Aeneas", non_forwarded_fail)]);
    let out = project.0.join("out");
    let _ = build(&project, &out, "Aeneas", &[]);
    let messages = std::fs::read_to_string(out.join("Aeneas.messages")).unwrap();
    assert!(
        messages.contains("Type mismatch\n  n\nhas type\n  Nat\nbut is expected to have type\n  String"),
        "expected intact local-n Type mismatch diagnostic in:\n{messages}"
    );
    assert!(
        messages.contains("Type mismatch\n  n✝\nhas type\n  Nat\nbut is expected to have type\n  String"),
        "expected intact macro-local Type mismatch diagnostic in:\n{messages}"
    );
    assert!(messages.contains("c0=2 c1=9"), "expected reset mvarCounter c0=2 c1=9 after failing sibling in:\n{messages}");
}

/// Native `deriving Ord` matches stock Lean's `Lean.Elab.Deriving.Ord` across enums, structures,
/// proof/dependent fields, recursive/mutual/nested/empty inductives, linear construction, private
/// constructors under `@[expose]`, and non-inductive rejection.
#[test]
fn deriving_ord_matches_stock() {
    check_project(&[("CompPoly", include_str!("../fixtures/deriving_ord_native.lean"))]);
}

/// A `Prop`-valued `unsafe instance` matches stock Lean (`thmInfo`, `isUnsafe = false`), rejects
/// an unsafe proof body like stock Lean, and serializes without the unsafe bit in `.oleap`.
#[test]
fn unsafe_prop_instance_matches_stock_and_oleap() {
    let fixture = Project::temporary("unsafe_prop_instance");
    let root = &fixture.0;
    let (leap, home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");
    let stock_lean = elan.join("toolchains").join(toolchain).join("bin/lean");
    let tc_str = format!("leanprover/lean4:v{}\n", env!("LEAN_VERSION"));
    std::fs::write(root.join("lean-toolchain"), &tc_str).unwrap();

    let ok_src = "\
import Lean
set_option linter.defProp false
class P : Prop where
unsafe instance instSafe : P := ⟨⟩
unsafe def defProp : True := trivial

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [`instSafe, `defProp] do
    let some c := env.find? nm | throwError \"missing\"
    let k := match c with
      | .axiomInfo _ => \"axiom\" | .defnInfo _ => \"defn\" | .thmInfo _ => \"thm\"
      | .opaqueInfo _ => \"opaque\" | .quotInfo _ => \"quot\" | .inductInfo _ => \"induct\"
      | .ctorInfo _ => \"ctor\" | .recInfo _ => \"rec\"
    IO.println s!\"{nm}: kind={k} isUnsafe={c.isUnsafe}\"
";
    std::fs::write(root.join("Ok.lean"), ok_src).unwrap();

    let mut stock_cmd = Command::new(&stock_lean);
    stock_cmd
        .current_dir(root)
        .arg("Ok.lean")
        .env("ELAN_HOME", &elan)
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let stock_out = run_fixture_command(&mut stock_cmd);
    assert!(
        stock_out.status.success(),
        "stock lean failed:\n{}\n{}",
        String::from_utf8_lossy(&stock_out.stdout),
        String::from_utf8_lossy(&stock_out.stderr)
    );

    let mut leap_cmd = Command::new(&leap);
    leap_cmd
        .current_dir(root)
        .args(["lean", "Ok.lean"])
        .env("HOME", &home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_BUILD_CACHE")
        .env_remove("LEAP_BUILD_ERROR_FD")
        .env_remove("LEAP_RUN_CACHE_DIR")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let leap_out = run_fixture_command(&mut leap_cmd);
    assert!(
        leap_out.status.success(),
        "leap lean failed:\n{}\n{}",
        String::from_utf8_lossy(&leap_out.stdout),
        String::from_utf8_lossy(&leap_out.stderr)
    );
    let stock_stdout = String::from_utf8_lossy(&stock_out.stdout);
    let leap_stdout = String::from_utf8_lossy(&leap_out.stdout);
    assert_eq!(leap_stdout, stock_stdout, "declaration kind/isUnsafe must match stock");
    assert!(leap_stdout.contains("instSafe: kind=thm isUnsafe=false"), "{leap_stdout}");
    assert!(leap_stdout.contains("defProp: kind=defn isUnsafe=true"), "{leap_stdout}");

    // An `unsafe instance` of a `Prop` class whose body uses an unsafe axiom must still be rejected by the kernel.
    let bad_src = "\
class P : Prop where
unsafe axiom u : P
unsafe instance instUsesUnsafe : P := u
";
    std::fs::write(root.join("Bad.lean"), bad_src).unwrap();
    let mut leap_bad = Command::new(&leap);
    leap_bad
        .current_dir(root)
        .args(["lean", "Bad.lean"])
        .env("HOME", &home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_BUILD_CACHE")
        .env_remove("LEAP_BUILD_ERROR_FD")
        .env_remove("LEAP_RUN_CACHE_DIR")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let bad_out = run_fixture_command(&mut leap_bad);
    assert!(
        !bad_out.status.success(),
        "unsafe Prop instance referencing unsafe axiom must fail kernel check"
    );

    // Build a tiny package with `leap build` and verify the `.oleap` `Section::Constants` theorem
    // record has bit 8 (`unsafe`) cleared.
    let pkg = root.join("pkg");
    std::fs::create_dir_all(&pkg).unwrap();
    let tc_str = format!("leanprover/lean4:v{}\n", env!("LEAN_VERSION"));
    std::fs::write(pkg.join("lean-toolchain"), &tc_str).unwrap();
    std::fs::write(
        pkg.join("lakefile.toml"),
        "name = \"unsafe_prop_pkg\"\ndefaultTargets = [\"Pkg\"]\n\n[[lean_lib]]\nname = \"Pkg\"\n",
    )
    .unwrap();
    std::fs::write(
        pkg.join("Pkg.lean"),
        "class P : Prop where\nunsafe instance instSafe : P := ⟨⟩\n",
    )
    .unwrap();
    let mut build_cmd = Command::new(&leap);
    build_cmd
        .current_dir(&pkg)
        .args(["build", "Pkg"])
        .env("HOME", &home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_BUILD_CACHE")
        .env_remove("LEAP_BUILD_ERROR_FD")
        .env_remove("LEAP_RUN_CACHE_DIR")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let build_out = run_fixture_command(&mut build_cmd);
    assert!(
        build_out.status.success(),
        "leap build Pkg failed:\n{}\n{}",
        String::from_utf8_lossy(&build_out.stdout),
        String::from_utf8_lossy(&build_out.stderr)
    );

    // Read the built `.oleap` artifact's `Section::Constants` directly and inspect every theorem record's flags.
    let leap_dir = pkg.join(".lake/leap");
    let mut found = None;
    for entry in std::fs::read_dir(&leap_dir).unwrap().filter_map(Result::ok) {
        if entry.path().join("status.jsonl").is_file() {
            if let Some(row) = rows(&entry.path()).into_iter().find(|r| r["module"] == "Pkg") {
                let hash_hex = row["artifact"].as_str().expect("Pkg artifact hash").to_owned();
                found = Some((entry.path().join("artifacts"), hash_hex));
                break;
            }
        }
    }
    let (artifacts_dir, hash_hex) = found.expect("Pkg artifact row in .lake/leap/*/status.jsonl");
    let hash = leap_elab::artifact::of_hex(&hash_hex).expect("artifact hash hex");
    let art = leap_elab::artifact::Artifact::open(&artifacts_dir, &hash).unwrap();
    let sec = art.section(leap_elab::artifact::Section::Constants).unwrap();
    let u32_at = |off: usize| u32::from_le_bytes(sec[off..off + 4].try_into().unwrap()) as usize;
    let num_consts = u32_at(8 + 1 * 4);
    let off_const_offsets = u32_at(8 + 20 * 4);
    let off_const_records = u32_at(8 + 21 * 4);
    let mut thm_count = 0usize;
    for i in 0..num_consts {
        let rec_off = off_const_records + u32_at(off_const_offsets + i * 4);
        let n_lparams = u32_at(rec_off + 4);
        let flags = u32_at(rec_off + 8 + (n_lparams + 1) * 4);
        let kind_tag = flags & 0xff;
        let unsafe_bit = (flags & (1 << 8)) != 0;
        if kind_tag == 2 {
            thm_count += 1;
            assert!(!unsafe_bit, "theorem record {i} in Pkg .oleap unexpectedly has unsafe bit set (flags={flags:#x})");
        }
    }
    assert!(thm_count >= 1, "expected at least one theorem record (instSafe) in Pkg .oleap");
}

/// The proof of nested goals is instantiated once, also when many of its assignments are shorter in the engine than in
/// the caller's context.
#[test]
fn instantiating_nested_goals_takes_time_linear_in_their_number() {
    check_project(&[("Aeneas", include_str!("../fixtures/instantiate_nested_goals.lean"))]);
}

/// A syntax made of an imported parser adds that parser's tokens to its module, as in stock, also when the build read the
/// parser from its built module: here the parser is scoped and leap runs its function in Lean, so that an importer of the
/// syntax has the parser's symbol from the syntax alone. The modules before the parser get the build to use lanes. A function to
/// parsers that leap runs in Lean gets its argument with the argument's tokens. A quotation that names the scoped parser reads its symbol
/// too (`parserOfStack`).
#[test]
fn a_syntax_has_the_tokens_of_an_imported_parser() {
    let fixture = Project::temporary("imported_parser_tokens");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let dir = root.join("project");
    std::fs::create_dir_all(dir.join("T")).unwrap();
    let write = |path: &str, text: &str| std::fs::write(dir.join(path), text).unwrap();
    write("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n"));
    write("lakefile.toml", "name = \"t\"\ndefaultTargets = [\"T\"]\n[[lean_lib]]\nname = \"T\"\nglobs = [\"T.+\"]\n");
    let mut before = String::new();
    for i in 1..=16 {
        write(&format!("T/Before{i}.lean"), &format!("module\npublic import Lean\npublic theorem before{i} : {i} = {i} := rfl\n"));
        before += &format!("public import T.Before{i}\n");
    }
    write("T/Parser.lean", &include_str!("../fixtures/imported_parser_tokens.lean").replace("public import Lean\n", &format!("public import Lean\n{before}")));
    write("T/Between.lean", "module\npublic import T.Parser\n");
    write("T/Syntax.lean", include_str!("../fixtures/imported_parser_tokens_syntax.lean"));
    write("T/Argument.lean", include_str!("../fixtures/imported_parser_tokens_argument.lean"));
    write("T/Use.lean", "module\nimport T.Syntax\ntheorem use : (sub∘⊠⊠3) = 3 := rfl\n");
    write("T/Quote.lean", "module\nimport T.Parser\nimport T.Argument\nopen Lean\nmeta def quoted : MacroM Syntax := `(Hidden.boxed| ⊠⊠3)\n");
    let mut command = Command::new(&leap);
    command.args(["build", "--no-olean"]).current_dir(&dir).env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_LANES", "4")
        .env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH").env_remove("LEAP_BUILD_CACHE");
    let out = run_fixture_command(&mut command);
    assert!(out.status.success(), "{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
}

/// A `variable` whose type is a notation for an earlier section variable is no error, and has no message where a declaration, an inductive
/// type or an axiom elaborates it again (#1632).
#[test]
fn a_variable_can_have_a_notation_for_another_as_its_type() {
    let project = check_project(&[("Aeneas", include_str!("../fixtures/section_variable_notation.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/Aeneas.messages")).unwrap();
    assert!(!messages.contains("Unknown constant"), "{messages}");
    assert_eq!(messages.matches("declaration uses `sorry`").count(), 2, "{messages}");
    for said in ["A : List sorry", "'used' depends on axioms: [sorryAx]", "ax : ∀ (x : List sorry), x = x", "i : Inhabited sorry"] {
        assert!(messages.contains(said), "{said}: {messages}");
    }
}

/// Of elaborating the section variables again for a declaration, only the messages are dropped: a snapshot task's error is reported, and an
/// instance binder whose type is no class then refuses every kind of declaration.
#[test]
fn errors_of_section_variables_elaborated_again_refuse_a_declaration() {
    let project = fixture_failing(&[("Aeneas", include_str!("../fixtures/section_variables_again_errors.lean"))]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "Aeneas", &[]);
    let row = rows(&out).into_iter().find(|r| r["module"] == "Aeneas").unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!(row["status"], "failed", "{row}\n{stderr}");
    let messages = std::fs::read_to_string(out.join("Aeneas.messages")).unwrap();
    // An inductive type elaborates the section variables twice.
    for (said, times) in [("from a snapshot", 6), ("Unknown constant `F✝`", 4), ("invalid binder annotation", 5)] {
        assert_eq!(messages.matches(said).count(), times, "{said}: {messages}");
    }
    for refused in ["four", "five", "Six", "Seven", "eight", "nine", "Ten", "Eleven"] {
        assert!(messages.contains(&format!("Unknown identifier `{refused}`")), "{refused}: {messages}");
    }
}

/// The section variables of every kind of declaration are elaborated outside its `withDeclName`.
#[test]
fn section_variables_are_elaborated_outside_the_declaration() {
    check_project(&[("Aeneas", include_str!("../fixtures/section_variables_outside_declaration.lean"))]);
}

/// A declaration elaborates the section variables in its command's visibility and with the scope's universe names.
#[test]
fn section_variables_are_elaborated_in_the_visibility_of_the_command() {
    let project = check_project(&[("Aeneas", include_str!("../fixtures/section_variables_visibility.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/Aeneas.messages")).unwrap();
    let said: Vec<&str> = messages.lines().filter_map(|line| line.strip_suffix(" [w]")?.split_whitespace().last()).collect();
    // Two of each inductive type and structure, in the order of the fixture's commands.
    let public_section = ["true", "true", "false", "false", "true"];
    let expected = ["true", "true", "false", "false", "true", "true", "false", "false", "false", "false", "true", "false", "false", "false", "false"];
    assert_eq!(said, [&expected[..], &public_section[..]].concat(), "{messages}");
}

/// A file's own elaborators and macros for the syntax of Lean's terms take Lean's place, `local` ones as long as their scope is open.
#[test]
fn local_elaborators_of_leans_syntax_apply() {
    check_project(&[("Aeneas", include_str!("../fixtures/local_term_elabs.lean"))]);
}

/// A dependency's macro is asked once for a term, and one that declines leaves nothing behind.
#[test]
fn a_macro_that_declines_is_asked_once() {
    check_project(&[
        ("Aeneas", include_str!("../fixtures/declining_macro_defs.lean")),
        ("AeneasMeta", include_str!("../fixtures/declining_macro.lean")),
    ]);
}

/// Recursors, dependent and inherited fields, expected types, matches that leave cases out, list syntax, the reducibility of well-founded recursion
/// and the principles of functional induction.
#[test]
fn declarations_of_each_kind_are_stocks() {
    check_project(&[("CompPoly", include_str!("../fixtures/elaboration_cases.lean"))]);
}

/// `AbstractNestedProofs` does not abstract `Lean.Grind.nestedProof` wrappers, matching stock's `_proof_N` numbering.
#[test]
fn grind_nested_proof_not_abstracted() {
    check_project(&[("Aeneas", include_str!("../fixtures/nested_proof_grind.lean"))]);
}
