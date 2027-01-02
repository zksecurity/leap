/// Lean code that restores the state from before a cached auxiliary theorem and makes it again gets one its restored
/// environment has, in a declaration's tactic and in a command.
#[test]
fn restored_lean_code_remakes_cached_aux_theorem() {
    check_project(&[("CompPoly", include_str!("../fixtures/aux_theorem_restore.lean"))]);
}

/// Lean code that makes a cached auxiliary theorem, makes it again in a state from before it and returns to the later
/// state finds the first one there, and the proof using it checks.
#[test]
fn returning_lean_code_finds_its_aux_theorem() {
    check_project(&[("CompPoly", include_str!("../fixtures/aux_theorem_forward.lean"))]);
}

/// Lean tactic code that realizes a definition's equations natively, restores the state from before it and uses them
/// natively again finds the realization.
#[test]
fn restored_lean_code_finds_realized_equations() {
    check_project(&[("CompPoly", include_str!("../fixtures/equations_restore.lean"))]);
}

/// The equations and splitters `grind` realizes for the matchers of a `#check` term leave with those matchers, as the
/// `#check`'s environment does, and a later `grind` in the file checks.
#[test]
fn realizations_leave_with_their_matchers() {
    check_project(&[("CompPoly", include_str!("../fixtures/check_matchers_realized.lean"))]);
}

/// Two modules that do not import each other, built one after the other in one process, each realize the congruence
/// theorem of a dependency's function, natively and from Lean code, with its argument kinds entry, as stock realizes
/// it in each.
#[test]
fn sibling_modules_realize_on_their_own() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/sibling_congr_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/sibling_congr_b.lean")),
        ("CompPoly", include_str!("../fixtures/sibling_congr_root.lean")),
    ]);
}

/// A structure default filled by `aesop` over an instance's locals, also in declarations Lean's `elabDeclaration`
/// elaborates: the declaration's own local reaches Lean code with its full name, so instantiating the metavariables
/// of a goal keeps the goal's local context.
#[test]
fn aux_decls_reach_lean_code_with_their_full_names() {
    check_project(&[("CompPoly", include_str!("../fixtures/aesop_struct_default.lean"))]);
}

/// Two modules whose environments do not have each other realize the same equation of an imported definition, each
/// its own copy (Lean merges them on import), and a module importing both sees one.
#[test]
fn sibling_modules_realize_their_own_equation() {
    check_project(&[
        ("CompPoly.Fields.BLS12_377", include_str!("../fixtures/sibling_realization_base.lean")),
        ("CompPoly.Fields.BLS12_381", include_str!("../fixtures/sibling_realization_a.lean")),
        ("CompPoly.Fields.BN254", include_str!("../fixtures/sibling_realization_b.lean")),
        ("CompPoly", include_str!("../fixtures/sibling_realization_importer.lean")),
    ]);
}

/// A message keeps the environment it was logged in: `#check`'s rendering sees the matcher its elaboration made.
#[test]
fn check_message_sees_its_matcher() {
    check_project(&[("CompPoly", include_str!("../fixtures/check_match_message.lean"))]);
}

/// A realization first made in an environment Lean code leaves, and then found memoized by a kept theorem's `simp`,
/// is the module's: an importer finds it among the module's constants.
#[test]
fn replayed_realization_is_exported() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/held_realization_producer.lean")),
        ("CompPoly", include_str!("../fixtures/held_realization_importer.lean")),
    ]);
}

/// The matcher a Lean deriving handler registers (`deriving Ord`'s `mkCasesOnSameCtor`) is the module's, for its
/// importers, as the one a native handler makes is.
#[test]
fn derived_matchers_reach_importers() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/deriving_ord_producer.lean")),
        ("CompPoly", include_str!("../fixtures/deriving_ord_importer.lean")),
    ]);
}

/// Lean code in an `example` that matches with a fallback (`let some x := e | alt`) compiles, sparse `casesOn`
/// auxiliary of the `example`'s private name included.
#[test]
fn example_lean_code_with_a_sparse_match_compiles() {
    check_project(&[("CompPoly", include_str!("../fixtures/example_sparse_cases.lean"))]);
}

/// A realization is one unit of constants and records: a command that leaves its environment holds a congruence
/// theorem with its argument kinds and an unfolding lemma with its `eq_def`, and later requests replay them.
/// A later declaration replays the realization an earlier declaration's asynchronous proof made of an imported
/// function's induction principle.
#[test]
fn imported_functional_induction_is_replayed() {
    check_project(&[("CompPoly", include_str!("../fixtures/fun_induction_replay.lean"))]);
}

#[test]
fn realizations_replay_their_constants_and_records() {
    check_project(&[("CompPoly", include_str!("../fixtures/realization_replay.lean"))]);
}

/// An equation getter can return a previously declared theorem. Using it on a proof branch
/// leaves the theorem visible from other branches.
#[test]
fn registered_equation_remains_visible_after_async_proof() {
    check_project(&[("CompPoly", include_str!("../fixtures/registered_equation_visibility.lean"))]);
}

/// Natively realized equation lemmas are visible to Lean code's `contains` and `find?` where Lean's `realizeConst`
/// makes them visible: not after the command that realized them left its environment, and once Lean code asks.
#[test]
fn realizations_visible_where_lean_realizes_them() {
    check_project(&[("CompPoly", include_str!("../fixtures/realization_visibility.lean"))]);
}

/// Unrelated modules each realize `repeatedRealizationCast.congr_simp`. A module whose closure loads the first one's
/// copy without seeing it realizes the theorem itself and so adopts that copy. A module that sees the adopter finds the
/// adopted copy, not one an unrelated module built just before it, and realizes nothing: its export is the one a build
/// of its own closure makes.
#[test]
fn repeated_realization_resolves_to_the_seen_theorem() {
    let importer = "CompPoly.Bivariate.Kronecker";
    let project = fixture(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/repeated_realization_base.lean")),
        ("CompPoly.Bivariate.CMvEquiv", include_str!("../fixtures/repeated_realization_producer1.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan", include_str!("../fixtures/repeated_realization_hider.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan.Interpolation", include_str!("../fixtures/repeated_realization_adopter.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan.Interpolation.ApproximantBasis", include_str!("../fixtures/repeated_realization_producer3.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan.Interpolation.Hybrid", include_str!("../fixtures/repeated_realization_producer2.lean")),
        (importer, include_str!("../fixtures/repeated_realization_importer.lean")),
        ("CompPoly", include_str!("../fixtures/repeated_realization_root.lean")),
    ]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[]);
    for row in rows(&out) {
        assert_eq!((&row["status"], &row["compatible"]), (&serde_json::json!("built"), &serde_json::json!(true)), "{row}\n{stderr}");
    }
    let messages = std::fs::read_to_string(out.join(format!("{importer}.messages"))).unwrap();
    assert!(messages.contains("repeatedRealizationImporter") && !messages.contains("congr_simp"), "{messages}");
}

#[test]
fn functional_induction_of_imported_recursion() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/fun_induction_producer.lean")),
        ("CompPoly", include_str!("../fixtures/fun_induction_importer.lean")),
    ]);
}

/// A module restored from another lane's checkpoint keeps its recursive functions' equation information: an importer
/// derives their functional induction principles as in a build that elaborated them.
#[test]
fn restored_module_keeps_functional_induction() {
    let project = fixture(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/fun_induction_producer.lean")),
        ("CompPoly", include_str!("../fixtures/fun_induction_importer.lean")),
    ]);
    let checkpoints = project.0.join("checkpoints");
    std::fs::create_dir(&checkpoints).unwrap();
    let first = project.0.join("out1");
    let stderr = run_build(&project, &first, "CompPoly.Bivariate.Bytes", &[("LEAP_BUILD_STRIPE", "1/2".into()), ("LEAP_BUILD_CHECKPOINTS", checkpoints.clone())]);
    assert_eq!(statuses(&first, &stderr), ["CompPoly.Bivariate.Bytes"]);
    let second = project.0.join("out0");
    let stderr = run_build(&project, &second, "CompPoly", &[("LEAP_BUILD_STRIPE", "0/2".into()), ("LEAP_BUILD_CHECKPOINTS", checkpoints)]);
    assert_eq!(statuses(&second, &stderr), ["CompPoly"], "Bytes is restored, not elaborated");
}

/// `#check` of a realized equation lemma prints the lemma its environment saw, though the command goes back from that
/// environment before the message is reported, with the scoped notation of the `open … in` it was logged under.
#[test]
fn messages_print_realized_constants_of_their_environment() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/realized_equation_messages.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert_eq!(messages, include_str!("../fixtures/realized_equation_messages.messages"));
}

/// The splitter of a matcher Lean code made and compiled (a linear `BEq`'s `match_on_same_ctor`) compiles in that
/// matcher's realization environment.
#[test]
fn linear_beq_splitter_compiles() {
    check_project(&[("CompPoly", include_str!("../fixtures/linear_beq_splitter.lean"))]);
}

/// `set_option genSizeOfSpec false` keeps the `SizeOf` instance and leaves out the constructors' `sizeOf_spec`
/// theorems, as stock's `mkSizeOfInstances` does.
#[test]
fn size_of_spec_theorems_follow_gen_size_of_spec() {
    check_project(&[("CompPoly", include_str!("../fixtures/size_of_spec_option.lean"))]);
}

/// Lean's `grind norm` handler and the native `simp` attribute make a preprocessed or inverted statement's auxiliary
/// lemma as stock does: Lean code's lemmas are the module's, the two share the lemma cache, and each names its new
/// lemmas past those the other made.
#[test]
fn grind_and_simp_share_aux_lemmas() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/inverted_aux_lemmas.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert_eq!(messages, include_str!("../fixtures/inverted_aux_lemmas.messages"));
}

/// An instance's generated name elaborates its type as the declaration does, on the command's name generator.
#[test]
fn instance_name_private_matcher() {
    check_project(&[("CompPoly", include_str!("../fixtures/instance_name_private_matcher.lean"))]);
}

/// `SizeOf`'s auxiliary lemmas recurse under `withIncRecDepth`, and their recursion limit is not prefixed as a failure
/// to generate the instance.
#[test]
fn size_of_aux_lemma_counts_recursion_depth() {
    check_project(&[("CompPoly", include_str!("../fixtures/size_of_aux_lemma_rec_depth.lean"))]);
}

/// An inductive predicate whose type is a definition of a proposition-valued function has no `noConfusionType`.
#[test]
fn prop_former_inductive_has_no_no_confusion() {
    check_project(&[("CompPoly", include_str!("../fixtures/prop_former_inductive_no_confusion.lean"))]);
}

/// Equation statements are made under the options of the caller that first asks for them, with only the equation
/// options reset (`withEqnOptions`); their proofs under the definition's options.
#[test]
fn eqn_statements_use_caller_options() {
    check_project(&[("CompPoly", include_str!("../fixtures/eqn_statement_caller_options.lean"))]);
}

/// `reduceCtorEq` reads literals of a type that reduces to `Int` as `Int` constructors.
#[test]
fn ctor_eq_reads_literals_of_a_reduced_type() {
    check_project(&[("CompPoly", include_str!("../fixtures/ctor_eq_literal_reduced_type.lean"))]);
}

/// A realization Lean code asks for reports its messages at the caller's reference.
#[test]
fn realization_messages_at_caller_reference() {
    check_project(&[("Aeneas", include_str!("../fixtures/realization_message_reference.lean"))]);
}

/// A `partial_fixpoint` monotonicity term is elaborated without the definition's parameters in context.
#[test]
fn partial_fixpoint_hint_outside_parameters() {
    check_project(&[("CompPoly", include_str!("../fixtures/partial_fixpoint_hint_context.lean"))]);
}

/// Each guarded check can render its saved matcher before the next check reuses its name.
#[test]
fn guarded_checks_reuse_matcher_names() {
    check_project(&[("CompPoly", include_str!("../fixtures/guarded_check_matchers.lean"))]);
}

/// The existential form of a coinductive predicate's functor is traced under `trace.Meta.MkIffOfInductiveProp`.
#[test]
fn mk_iff_of_inductive_prop_traces() {
    check_project(&[("CompPoly", include_str!("../fixtures/mk_iff_traces.lean"))]);
}

/// An `#eval`'s matcher is gone with the environment `#eval` goes back from: the next `#eval` makes its own under the
/// same name.
#[test]
fn eval_matcher_reuse() {
    check_project(&[("CompPoly", include_str!("../fixtures/eval_matcher_reuse.lean"))]);
}

/// Constants Lean code copies from a branch with `Environment.replayConsts` keep their realizations' records
/// (`congrKindsExt`'s argument kinds of a congruence theorem) in the export, as `replayKernel` replays them.
#[test]
fn replayed_constants_keep_realization_records() {
    check_project(&[("CompPoly", include_str!("../fixtures/replayed_realization_records.lean"))]);
}

/// An importer's Lean code finds a build module's definitions by well-founded recursion in `WF.eqnInfoExt`, private
/// ones included, with their clique, non-recursive definition, argument packer and fixed parameters.
#[test]
fn imported_wf_eqn_info() {
    let project = check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/wf_eqn_info_a.lean")),
        ("CompPoly", include_str!("../fixtures/wf_eqn_info_root.lean")),
    ]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    assert!(messages.contains("half: #[wfHalf] wfHalf #[#[n]] 0 []"), "{messages}");
    assert!(messages.contains("down: #[_private.CompPoly.Data.Bytes.Bias.0.wfDown] _private.CompPoly.Data.Bytes.Bias.0.wfDown #[#[n]] 1 []"), "{messages}");
}

/// Lean code's `mkEmptyEnvironment` (Duper's `main` builds its problem's environment from it) is the engine's
/// environment of no imports: declarations added to it, and Lean code run over it, see them.
/// `SizeOf` of a structure with a private constructor over a private structure's field, and of an inductive with
/// private constructors, in a module: the spec theorems' statements and proofs agree.
#[test]
fn size_of_specs_of_private_constructors() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/size_of_private_ctor.lean"))]);
}

/// A module that realizes a reserved name another module of the build already holds, behind a private import it
/// cannot see, lists the realization among its own constants, as stock's own realization of it is.
#[test]
fn hidden_realization_is_the_realizers_own() {
    let project = check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/adopted_realization_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/adopted_realization_middle.lean")),
        ("CompPoly.Data.Option.Lemmas", include_str!("../fixtures/adopted_realization_last.lean")),
        ("CompPoly.Multilinear.Unique", include_str!("../fixtures/adopted_realization_hidden.lean")),
        ("CompPoly", include_str!("../fixtures/adopted_realization_root.lean")),
    ]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    assert!(messages.contains("CompPoly.Data.Classes.LawfulBEq: true"), "{messages}");
    assert!(messages.contains("CompPoly.Multilinear.Unique: true"), "{messages}");
}

/// An importer's Lean code finds a build module's `partial_fixpoint` definition in `PartialFixpoint.eqnInfoExt`, with
/// its clique, packed non-recursive definition and fixed parameters.
#[test]
fn imported_partial_fixpoint_eqn_info() {
    let project = check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/pf_eqn_info_a.lean")),
        ("CompPoly", include_str!("../fixtures/pf_eqn_info_root.lean")),
    ]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    assert!(messages.contains("pf: [pfLoop] pfLoop 1 1 []"), "{messages}");
}

/// `fun_induction` of a private function defined by structural recursion through a nested inductive (a list of a
/// structure of the type), in a module, as of a public one.
#[test]
fn private_nested_structural_fun_induction() {
    check_project(&[("CompPoly", include_str!("../fixtures/funind_private_nested.lean"))]);
}

/// Two modules that realize a function's match congruence equations (`fun_induction`) independently name the
/// auxiliary sparse `casesOn` their realizations make each under their own module, so that an importer of both has
/// no two declarations of one name.
#[test]
fn diamond_realizations_keep_auxiliary_names_apart() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/sparse_diamond_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/sparse_diamond_b.lean")),
        ("CompPoly.Multilinear.Unique", include_str!("../fixtures/sparse_diamond_c.lean")),
        ("CompPoly", include_str!("../fixtures/sparse_diamond_root.lean")),
    ]);
}

/// An exposed definition's equation, whose statement takes an instance its module imports only privately (re-synthesized
/// in a theorem's proof), is proved in the realization's exporting environment: `rfl` fails there, so the equation is
/// no `rfl` theorem to validate against the public view.
#[test]
fn equations_of_exposed_definitions_are_proved_in_the_public_view() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/private_instance_eqn_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/private_instance_eqn_b.lean")),
        ("CompPoly.Multilinear.Unique", include_str!("../fixtures/private_instance_eqn_c.lean")),
        ("CompPoly", include_str!("../fixtures/private_instance_eqn_root.lean")),
    ]);
}

/// Cross-module `.eq_def` and `.fixpoint_induct` realizations for `partial_fixpoint` definitions
/// with non-prefix fixed parameters and mutual cliques read `PartialFixpoint.eqnInfoExt`, in an importer the lanes
/// build in a process of its own, from the defining module's artifact.
#[test]
fn imported_partial_fixpoint_eq_def_non_prefix_and_mutual() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/pf_eq_def_a.lean")),
        ("CompPoly", include_str!("../fixtures/pf_eq_def_root.lean")),
    ]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into())]);
    assert_eq!(statuses(&out, &stderr).len(), 2, "{stderr}");
}

/// In a module file, a `congr_simp` theorem the flexible linter's `simp` realizes after the command, in a tactic's
/// saved context (the proof's, not exporting), is exported with its theorem, as stock exports it, not as an axiom.
#[test]
fn linter_realized_congr_simp_is_a_theorem() {
    check_project(&[("CompPoly", include_str!("../fixtures/flexible_linter_congr_simp.lean"))]);
}

/// A match splitter this module realizes for an imported function, with a sparse `casesOn` of its own: the sparse
/// `casesOn` is recorded reducible in this module, as stock records it.
#[test]
fn a_realized_splitter_records_its_sparse_cases_on_reducible() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/sparse_splitter_source.lean")),
        ("CompPoly", include_str!("../fixtures/sparse_splitter_user.lean")),
    ]);
}

/// The same in module files: a private theorem unfolds a function imported with `import all`, and the sparse `casesOn`
/// of its realized splitter, private to this module, is recorded reducible here.
#[test]
fn a_private_proof_s_realized_splitter_records_its_sparse_cases_on_reducible() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/sparse_splitter_module_source.lean")),
        ("CompPoly", include_str!("../fixtures/sparse_splitter_module_user.lean")),
    ]);
}

/// Lean code's auxiliary lemmas are local to the theorem body that makes them (`auxLemmasExt` is
/// `asyncMode := .local`): a second theorem doing the same makes its own.
#[test]
fn lean_code_s_aux_lemmas_are_local_to_each_theorem_body() {
    check_project(&[("CompPoly", include_str!("../fixtures/aux_lemma_branch_local.lean"))]);
}

/// A realization the native elaborator replays after Lean code's `evalExpr` added its `_tmp` to the environment after
/// import (`importEnv?`) and went back extends the declaration's constants epoch, not that dropped branch: the constants
/// Lean code added before stay in view of the declaration and the kernel.
#[test]
fn replay_after_eval_in_import_env() {
    check_project(&[("CompPoly", include_str!("../fixtures/eval_import_env_replay.lean"))]);
}

/// A realization sees the realization contexts of the constants enabled before its own: the unfolding equation of the
/// first function of a mutual block cannot realize the second's `congr_simp`, which stock then realizes nowhere here.
#[test]
fn a_realization_sees_only_the_contexts_enabled_before_its_constant() {
    check_project(&[("CompPoly", include_str!("../fixtures/realization_context_order.lean"))]);
}

/// The splitter of an overlapping match (a constructor of the second argument, then a catch-all destructuring the
/// first), realized for an imported function in a private theorem after `cases`: its sparse `casesOn` is recorded
/// reducible in this module, as stock records it.
#[test]
fn an_overlapping_match_s_realized_splitter_records_its_sparse_cases_on_reducible() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/sparse_splitter_overlap_source.lean")),
        ("CompPoly", include_str!("../fixtures/sparse_splitter_overlap_user.lean")),
    ]);
}

/// The splitter that a public definition's proof realizes is private: the exported environment does not contain it, and
/// its compiled code is not public.
#[test]
fn a_definition_s_realized_splitter_keeps_its_code_private() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/private_splitter_visibility.lean"))]);
}

/// Under `backward.privateInPublic`, a function's realized splitter is exported, whoever realizes it: the option counts
/// where the function is defined.
#[test]
fn a_realized_splitter_is_exported_under_private_in_public() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/private_splitter_in_public.lean"))]);
}

/// The option of an imported function is the one the module is imported with, and that of a function declared again after
/// its first declaration was discarded is its own.
#[test]
fn private_in_public_counts_in_the_selected_realization_context() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/private_splitter_context.lean"))]);
}

/// The splitter of a well-founded function's match with an equation hypothesis and an overlapping catch-all, realized
/// for the imported function by a public theorem's `simp only`: its sparse `casesOn` is recorded reducible here.
#[test]
fn a_well_founded_match_s_realized_splitter_records_its_sparse_cases_on_reducible() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/sparse_splitter_wf_source.lean")),
        ("CompPoly", include_str!("../fixtures/sparse_splitter_wf_user.lean")),
    ]);
}

/// `unfold` of a non-recursive definition whose `eq_def` an earlier theorem's proof realized delta-expands it, as Lean's
/// `getUnfoldEqnFor?` finds no `eq_def` on this branch.
#[test]
fn unfold_does_not_take_an_eq_def_another_proof_realized() {
    check_project(&[("CompPoly", include_str!("../fixtures/unfold_eq_def_other_branch.lean"))]);
}

/// A mutual clique's `induct` principles and a structural function's `eq_def` are realized for the clique's first
/// function, whose realization context sees the others' (`projectMutualInduct`, structural `mkUnfoldEq`).
#[test]
fn a_clique_s_functional_induction_is_realized_for_its_first_function() {
    check_project(&[("CompPoly", include_str!("../fixtures/funind_clique_realization_owner.lean"))]);
}

/// The unfolding theorem realized inside a numbered equation keeps its own visibility when
/// publication waits for the private proof's pending matcher auxiliaries.
#[test]
fn nested_realization_keeps_its_export_form() {
    check_project(&[("CompPoly", include_str!("../fixtures/nested_realization_export.lean"))]);
}

/// `fun_induction` and `fun_cases` of a `module`'s public definitions whose bodies are not exposed, one well-founded
/// recursive: the realization's environment does not export, as the definitions were added in, so the principles are
/// derived from the bodies the module sees.
#[test]
fn unexposed_module_definitions_fun_induction() {
    check_project(&[("CompPoly", include_str!("../fixtures/funind_unexposed_module.lean"))]);
}

/// A congruence theorem two proofs of a module realize is exported as one constant, as stock exports it.
#[test]
fn a_constant_realized_twice_has_one_exported_axioms_entry() {
    let project = check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/exported_axioms_twice_a.lean")),
        ("CompPoly", include_str!("../fixtures/exported_axioms_twice_root.lean")),
    ]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    assert!(messages.contains("names 1, constants 1"), "{messages}");
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "CompPoly", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert!(log.contains("proof reader: completed=2 resumed=0 "), "{log}");
    let from_readers = std::fs::read_to_string(out.join("CompPoly.messages")).unwrap();
    assert_eq!(messages, from_readers, "{log}");
}

/// The splitter an attribute realizes after its definition compiles (`@[grind]`'s equations of an overlapping match)
/// compiles, as within stock's realization, and code that uses it compiles.
#[test]
fn attribute_realized_splitter_compiles() {
    check_project(&[("CompPoly", include_str!("../fixtures/attr_realized_splitter.lean"))]);
}

/// A definition realizes a congruence theorem whose first installation is hidden behind a private import.
/// Its importer sees the theorem as an axiom, but exports its dependencies from the visible holder's entries.
#[test]
fn exported_axioms_use_the_visible_realization() {
    let project = check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/repeated_realization_base.lean")),
        ("CompPoly.Bivariate.CMvEquiv", include_str!("../fixtures/repeated_realization_producer3.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan", include_str!("../fixtures/repeated_realization_hider.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan.Interpolation", include_str!("../fixtures/exported_axioms_holder.lean")),
        ("CompPoly.Bivariate.Kronecker", include_str!("../fixtures/exported_axioms_use.lean")),
        ("CompPoly", include_str!("../fixtures/exported_axioms_root.lean")),
    ]);
    for module in ["CompPoly.Bivariate.Kronecker", "CompPoly"] {
        let messages = std::fs::read_to_string(project.0.join(format!("out/{module}.messages"))).unwrap();
        assert!(messages.contains("axiomProbe") && !messages.contains("congr_simp"), "{messages}");
    }
}

/// An importer can realize both forms of induction using the recursion metadata
/// of definitions restored before the importing file begins.
#[test]
fn imported_recursion_keeps_induction_principles() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/imported_induct_source.lean")),
        ("CompPoly", include_str!("../fixtures/imported_induct_use.lean")),
    ]);
}

/// `@[method_specs]` (used by `deriving BEq` and `deriving Ord`) is recorded and restored across modules so
/// downstream modules can realize `inst.op_spec` theorems and rewrite with `reduceBEq`.
#[test]
fn imported_method_specs_realizes_across_modules() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/imported_method_specs_source.lean")),
        ("CompPoly", include_str!("../fixtures/imported_method_specs_use.lean")),
    ]);
}

/// A module restored from another lane's checkpoint keeps its `@[method_specs]` records so importers can realize
/// `inst.op_spec` theorems and use `reduceBEq` without re-elaborating the producer.
#[test]
fn restored_module_keeps_method_specs() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/imported_method_specs_source.lean")),
        ("CompPoly", include_str!("../fixtures/imported_method_specs_use.lean")),
    ]);
    let checkpoints = project.0.join("checkpoints");
    std::fs::create_dir(&checkpoints).unwrap();
    let first = project.0.join("out1");
    let stderr = run_build(&project, &first, "CompPoly.Data.Bytes.Bias", &[
        ("LEAP_BUILD_STRIPE", "1/2".into()),
        ("LEAP_BUILD_CHECKPOINTS", checkpoints.clone()),
    ]);
    assert_eq!(statuses(&first, &stderr), ["CompPoly.Data.Bytes.Bias"]);
    let second = project.0.join("out0");
    let stderr = run_build(&project, &second, "CompPoly", &[
        ("LEAP_BUILD_STRIPE", "0/2".into()),
        ("LEAP_BUILD_CHECKPOINTS", checkpoints),
    ]);
    assert_eq!(statuses(&second, &stderr), ["CompPoly"], "Bias is restored from checkpoint, not re-elaborated");
}

/// A declaration's type can have its own auxiliaries. An attribute can also
/// generate new declarations using the proof. Check the owner, readers,
/// kernel and frontend linters together across both ordering boundaries.
#[test]
fn shared_proof_versions_match_owner_messages_and_checked_output() {
    let source = include_str!("../fixtures/published_proofs.lean");
    let project = fixture(&[("CompPoly", source)]);
    let owner = project.0.join("owner");
    let workers = project.0.join("readers");
    let run = |out: &std::path::Path, width: &str| {
        let stderr = run_build(&project, out, "CompPoly", &[("LEAP_TEST_PROOF_WORKERS", width.into())]);
        assert_eq!(statuses(out, &stderr), ["CompPoly"], "{stderr}");
        (stderr, rows(out).remove(0))
    };
    let (_, reference) = run(&owner, "0");
    let (stderr, actual) = run(&workers, "2");
    for key in ["irCompatible", "irDifference"] {
        assert_eq!(actual[key], reference[key], "{key}: {stderr}");
    }
    assert!(stderr.contains("proof reader: completed=15 "), "{stderr}");
    let messages = |out: &std::path::Path| std::fs::read_to_string(out.join("CompPoly.messages")).unwrap();
    let expected = messages(&owner);
    assert!(expected.contains("from the proof"), "{expected}");
    assert_eq!(expected.matches("is not explicitly referenced").count(), 1, "{expected}");
    assert_eq!(messages(&workers), expected);
    for filename in ["CompPoly.jsonl", "CompPoly.bin"] {
        let a = std::fs::read(owner.join(filename)).unwrap();
        let b = std::fs::read(workers.join(filename)).unwrap();
        if a != b {
            let at = a.iter().zip(b.iter()).position(|(x, y)| x != y).unwrap_or(a.len());
            panic!("different {filename} from byte {at} out of {} and {}: {stderr}", a.len(), b.len());
        }
    }
    assert_eq!(actual["selfDigests"], reference["selfDigests"]);
}

/// A proof can run user-defined metaprograms. Its writes are visible
/// exactly once, including through an explicit demand for the proof.
#[test]
fn a_proof_with_an_initialized_reference_finishes_on_the_owner() {
    let source = r#"import Lean
open Lean Elab Tactic

initialize observations : IO.Ref Nat ← IO.mkRef 0

elab "observeProof" : tactic => do
  observations.modify (· + 1)
  logInfo "observed proof"

elab "checkedType " n:ident : term => do
  let .thmInfo info ← getConstInfo n.getId | throwError "expected theorem"
  if info.value.hasSorry then throwError "missing proof in the next header"
  return info.type
"#;
    let use_proof = r#"import Aeneas
open Lean Elab Command

theorem beforeEffect : True := by trivial
theorem effectful : True := by
  observeProof
  exact beforeEffect
theorem afterEffect (p : True) : checkedType effectful := p

run_cmd do
  let .thmInfo info ← getConstInfo `effectful | throwError "expected theorem"
  if info.value.hasSorry then throwError "missing proof"
  logInfo m!"observations {← observations.get}"
"#;
    let files = [("Aeneas", source), ("AeneasMeta", use_proof)];
    let project = fixture(&files);
    let uses = |path: &std::path::Path| {
        std::fs::read_to_string(path.join("AeneasMeta.jsonl")).unwrap().lines()
            .map(|line| serde_json::from_str::<serde_json::Value>(line).unwrap())
            .filter(|record| record.get("extraModUse").is_some()).collect::<Vec<_>>()
    };
    let expected = uses(&scratch().join("fixture-stock").join(stock_key(&project, &files)));
    let run = |width: &str| {
        let out = project.0.join(width);
        let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", width.into())]);
        let row = rows(&out).into_iter().find(|r| r["module"] == "AeneasMeta").unwrap();
        assert_eq!(row["status"], "built", "{row}\n{log}");
        let messages = std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap();
        assert!(messages.contains("observations 1"), "{messages}");
        assert_eq!(messages.matches("observed proof").count(), 1, "{messages}");
        if width == "2" { assert!(log.contains("command reader retired: initialized reference write"), "{log}"); }
        let actual = uses(&out);
        assert_eq!(actual, expected, "proof readers {width}");
        (messages, row["selfDigests"].clone())
    };
    assert_eq!(run("0"), run("2"));
}

/// An initialized reference can hold expressions from a native lookup.
/// After an owner update the next proof must read those same Lean terms.
#[test]
fn proof_readers_resume_after_owner_caches_terms() {
    let source = r#"import Lean
open Lean Elab Tactic

initialize cachedTypes : IO.Ref (Array Expr) ← IO.mkRef #[]

elab "checkCached " n:ident : tactic => do
  let some type := (← cachedTypes.get).back? | throwError "empty cache"
  unless type == (← getConstInfo n.getId).type do throwError "different cached type"
  evalTactic (← `(tactic| trivial))
"#;
    let use_cache = r#"import Aeneas
open Lean Elab Command

theorem beforeCache : True := by trivial
run_cmd do
  let type := (← getConstInfo ``List.map).type
  cachedTypes.modify (·.push type)
theorem firstRead : True := by checkCached List.map
run_cmd do
  let type := (← getConstInfo ``Nat.add).type
  cachedTypes.modify (·.push type)
theorem secondRead : True := by checkCached Nat.add
"#;
    let project = check_project(&[("Aeneas", source), ("AeneasMeta", use_cache)]);
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert!(log.contains("proof reader: completed=3 resumed=0 "), "{log}");
    let row = rows(&out).into_iter().find(|r| r["module"] == "AeneasMeta").unwrap();
    assert_eq!(row["status"], "built", "{row}\n{log}");
    for file in ["AeneasMeta.jsonl", "AeneasMeta.bin"] {
        assert_eq!(std::fs::read(project.0.join("out").join(file)).unwrap(), std::fs::read(out.join(file)).unwrap());
    }
}

/// A declaration attribute can use the proof immediately, including the
/// matchers that were created inside the theorem's asynchronous branch.
#[test]
fn an_attribute_sees_the_proofs_nested_declarations() {
    let source = r#"import Lean
open Lean

syntax (name := check_nested) "check_nested" : attr

initialize registerBuiltinAttribute {
  name := `check_nested
  descr := "read a matcher's declaration from the proof"
  add := fun decl _ _ => do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    let mut found := false
    for name in info.value.getUsedConstants do
      if (privateToUserName decl).isPrefixOf (privateToUserName name) then
        let _ ← getConstInfo name
        if (← Meta.getMatcherInfo? name).isSome then
          found := true
    unless found do throwError "missing matcher metadata"
}
"#;
    let use_attr = r#"import Aeneas

@[check_nested] theorem casesNat (n : Nat) : n = n :=
  match n with
  | 0 => rfl
  | k+1 => congrArg Nat.succ (Eq.refl k)

@[check_nested] private theorem casesBool (b : Bool) : b = b :=
  match b with
  | true => rfl
  | false => rfl
"#;
    let project = check_project(&[("Aeneas", source), ("AeneasMeta", use_attr)]);
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert!(log.contains("proof reader: completed=2 resumed=0 "), "{log}");
    let row = rows(&out).into_iter().find(|r| r["module"] == "AeneasMeta").unwrap();
    assert_eq!(row["status"], "built", "{row}\n{log}");
    for file in ["AeneasMeta.jsonl", "AeneasMeta.bin"] {
        assert_eq!(std::fs::read(project.0.join("out").join(file)).unwrap(), std::fs::read(out.join(file)).unwrap());
    }
}

/// A tactic can catch an immediate kernel refusal. The branch keeps
/// the preliminary declaration while the kernel retains its axiom.
#[test]
fn an_interrupted_proof_keeps_the_checked_auxiliary() {
    let source = r#"import Lean
open Lean Elab Tactic

elab "refuseAux" : tactic => do
  let some parent ← Term.getDeclName? | throwError "expected declaration"
  let name := parent ++ `bad
  let check : CoreM Unit := do
    let returned ← try
      withOptions (Elab.async.set · false) do
        addDecl (.thmDecl { name, levelParams := [], type := mkConst ``True, value := mkNatLit 0 })
      pure true
    catch _ => pure false
    if returned then throwError "accepted invalid declaration"
    unless (← getEnv).contains name do throwError "missing preliminary constant"
  liftM check
"#;
    let use_aux = r#"import Aeneas
open Lean

theorem catches : True := by
  refuseAux
  trivial

run_meta do
  let some (.axiomInfo _) := (← getEnv).toKernelEnv.find? `catches.bad
    | throwError "missing checked axiom"
"#;
    let project = check_project(&[("Aeneas", source), ("AeneasMeta", use_aux)]);
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert!(log.contains("proof reader: completed=0 resumed=1 "), "{log}");
    let row = rows(&out).into_iter().find(|r| r["module"] == "AeneasMeta").unwrap();
    assert_eq!(row["status"], "built", "{row}\n{log}");
    for file in ["AeneasMeta.jsonl", "AeneasMeta.bin"] {
        assert_eq!(std::fs::read(project.0.join("out").join(file)).unwrap(), std::fs::read(out.join(file)).unwrap());
    }
}

/// A proof first requests a congruence theorem. An attribute on its
/// statement then requests the same name on the main branch.
#[test]
fn an_attribute_promotes_a_realization_read_from_a_proof() {
    let source = r#"module
public import Init
public section

namespace CheckedIndex

def descend (n : Nat) (i : Nat) (_h : i < n) : Nat :=
  if step : i + 1 < n then descend n (i + 1) step else n
termination_by n - i
decreasing_by exact Nat.sub_succ_lt_self _ _ _h

@[simp, grind =]
theorem descend_eq (n i : Nat) (h : i < n) : descend n i h = n := by
  induction i, h using descend.induct with
  | case1 i h step ih =>
    unfold descend
    simp [step, ih]
  | case2 i h step =>
    unfold descend
    simp [step]

end CheckedIndex
"#;
    let project = check_project(&[("CompPoly", source)]);
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "CompPoly", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert!(log.contains("proof reader: completed=1 resumed=0 "), "{log}");
    assert_eq!(statuses(&out, &log), ["CompPoly"], "{log}");
    let expected = rows(&project.0.join("out")).remove(0);
    let actual = rows(&out).remove(0);
    assert_eq!(actual["selfDigests"], expected["selfDigests"], "{log}");
}

/// A macro can leave exactly one theorem or introduce declarations that
/// need to finish together. The syntax before expansion is only a hint.
#[test]
fn proof_admission_checks_macro_expansions() {
    let source = r#"import Lean
open Lean Parser Command

syntax (name := claim) declModifiers group("claim " declId ppIndent(declSig) declVal) : command
@[macro «claim»] def expandClaim : Macro := fun stx => do
  let stx := stx.modifyArg 1 fun stx =>
    let stx := stx.modifyArg 0 (mkAtomFrom · "theorem" (canonical := true))
    stx.setKind ``Parser.Command.theorem
  pure <| stx.setKind ``Parser.Command.declaration

syntax (name := pairCmd) declModifiers group("pairOf " declId ppIndent(declSig) declVal) : command
macro_rules
  | `(pairOf $n:ident : $ty := $t) => `(theorem $n : $ty := helper where helper : $ty := $t)

open Lean.Elab.Command
initialize claims : StatefulLinter Nat Unit ←
  registerStatefulLinter (init := 0) (τ := Unit)
    (post := fun stx n _ _ _ => pure (if stx.isOfKind ``«claim» then n+1 else n))

def visitedClaims : CommandElabM Nat := do
  let prev ← prevLinterStatesTask (← get).prevLinterStates
  return claims.prevState prev.get

syntax (name := observeCmd) declModifiers group("observeAs " declId ppIndent(declSig) declVal) : command
@[command_elab observeCmd] def observeDeclared : CommandElab := fun _ => do
  logInfo m!"elaborator saw {← visitedClaims} claims"

syntax (name := reportCmd) declModifiers group("reportAs " declId ppIndent(declSig) declVal) : command
macro_rules
  | `(reportAs $_:ident : $_ := $_) => `(run_cmd do logInfo m!"macro saw {← visitedClaims} claims")
"#;
    let use_macro = r#"import Aeneas

claim one : True := by trivial
claim two : True := one
observeAs seen : True := two
pairOf three : True := two
claim four : True := three
reportAs again : True := four
"#;
    let project = fixture(&[("Aeneas", source), ("AeneasMeta", use_macro)]);
    let run = |width: &str| {
        let out = project.0.join(width);
        let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", width.into())]);
        let row = rows(&out).into_iter().find(|r| r["module"] == "AeneasMeta").unwrap();
        assert_eq!(row["status"], "built", "{row}\n{log}");
        if width == "2" { assert!(log.contains("proof reader: completed=3 resumed=0 "), "{log}"); }
        let messages = std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap();
        assert!(messages.contains("elaborator saw 2 claims"), "{messages}");
        assert!(messages.contains("macro saw 3 claims"), "{messages}");
        (messages, row["selfDigests"].clone(), std::fs::read(out.join("AeneasMeta.jsonl")).unwrap())
    };
    assert_eq!(run("0"), run("2"));
}

/// An attribute can submit a synchronous check against both a preceding
/// proof's auxiliaries and the declaration receiving the attribute.
#[test]
fn an_attribute_can_check_against_the_current_proof() {
    let source = r#"import Lean
open Lean Parser Command

syntax (name := claim) declModifiers group("claim " declId ppIndent(declSig) declVal) : command
@[macro «claim»] def expandClaim : Macro := fun stx => do
  let stx := stx.modifyArg 1 fun stx =>
    let stx := stx.modifyArg 0 (mkAtomFrom · "theorem" (canonical := true))
    stx.setKind ``Parser.Command.theorem
  pure <| stx.setKind ``Parser.Command.declaration

syntax (name := mirror) "mirror" : attr

initialize registerBuiltinAttribute {
  name := `mirror
  descr := "check a theorem derived from this one"
  add := fun decl _ _ => do
    let .thmInfo info ← getConstInfo decl | throwError "expected theorem"
    let thm := { info with name := decl ++ `copy, value := info.value }
    withOptions (Elab.async.set · false) do
      addDecl (.thmDecl thm)
      addDecl (.thmDecl { thm with name := decl ++ `aliasOf, value := mkConst decl })
}
"#;
    let use_attr = r#"import Aeneas

private claim earlier (n : Nat) : n = n :=
  match n with
  | 0 => rfl
  | k+1 => congrArg Nat.succ (Eq.refl k)

@[mirror] claim outer (n : Nat) : n = n := earlier n
theorem afterCopy (n : Nat) : n = n := (outer.copy n).trans (outer.aliasOf n)
"#;
    let project = check_project(&[("Aeneas", source), ("AeneasMeta", use_attr)]);
    for width in ["1", "2"] {
        let out = project.0.join(width);
        let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", width.into())]);
        assert!(log.contains("proof reader: completed=3 resumed=0 "), "{log}");
        let row = rows(&out).into_iter().find(|r| r["module"] == "AeneasMeta").unwrap();
        assert_eq!(row["status"], "built", "{row}\n{log}");
        for file in ["AeneasMeta.jsonl", "AeneasMeta.bin"] {
            assert_eq!(std::fs::read(project.0.join("out").join(file)).unwrap(), std::fs::read(out.join(file)).unwrap());
        }
    }
}

/// A lookup below a pending theorem's namespace can wait on an
/// interrupted proof just as a lookup of the full constant can.
#[test]
fn interrupted_proof_resolves_nested_lookups() {
    let source = r#"import Lean
open Lean Elab Tactic

initialize observations : IO.Ref Nat ← IO.mkRef 0

elab "recordObservation" : tactic => do
  observations.modify (· + 1)

elab "probeNested " n:ident : term => do
  if (← getEnv).contains (n.getId ++ `missing) then throwError "unexpected auxiliary"
  let .thmInfo info ← getConstInfo n.getId | throwError "expected theorem"
  if info.value.hasSorry then throwError "unresolved proof"
  return info.type
"#;
    let use_proof = r#"import Aeneas
open Lean

theorem observed : 1 = 1 := by
  recordObservation
  rfl
theorem consumer : probeNested observed := observed.symm

run_cmd do
  unless (← observations.get) == 1 do throwError "proof effect count"
"#;
    let project = check_project(&[("Aeneas", source), ("AeneasMeta", use_proof)]);
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert_eq!(statuses(&out, &log), ["Aeneas", "AeneasMeta"], "{log}");
    assert!(log.contains("resumed=1 ") || log.contains("resumed=2 "), "{log}");
}

/// A proof requested before the end of its command sequence can ask
/// the kernel to check an auxiliary built from an earlier theorem.
#[test]
fn interrupted_proof_checks_against_earlier_pending_declarations() {
    let source = r#"import Lean
open Lean Elab Tactic

elab "checkEarlier " n:ident : tactic => do
  let some parent ← Term.getDeclName? | throwError "expected declaration"
  let name := parent ++ `checked
  let check : CoreM Unit := withOptions (Elab.async.set · false) do
    addDecl (.thmDecl { name, levelParams := [], type := mkConst ``True, value := mkConst n.getId })
  liftM check

elab "readChecked " n:ident : term => do
  let .thmInfo info ← getConstInfo n.getId | throwError "expected theorem"
  if info.value.hasSorry then throwError "missing checked proof"
  return info.type
"#;
    let use_proof = r#"import Aeneas
open Lean

theorem earlier : True := by
  have : 1 + 1 = 2 := by decide
  trivial
theorem dependent : True := by
  checkEarlier earlier
  exact earlier
theorem demand : readChecked dependent := dependent

run_meta do
  let some (.thmInfo _) := (← getEnv).toKernelEnv.find? `dependent.checked
    | throwError "missing checked theorem"
"#;
    let project = check_project(&[("Aeneas", source), ("AeneasMeta", use_proof)]);
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert_eq!(statuses(&out, &log), ["Aeneas", "AeneasMeta"], "{log}");
    assert!(log.contains("resumed=1 ") || log.contains("resumed=2 ") || log.contains("resumed=3 "), "{log}");
}

/// An immediate kernel operation in the next header reads the checked
/// prefix even if it never asked for a theorem's value.
#[test]
fn an_immediate_kernel_check_in_a_header_sees_the_proof_prefix() {
    let source = r#"import Lean
open Lean Elab

elab "checkStatement " n:ident : term => do
  let check : CoreM Unit := withOptions (Elab.async.set · false) do
    addDecl (.thmDecl { name := `checked, levelParams := [], type := mkConst ``True, value := mkConst n.getId })
  liftM check
  return mkConst ``True
"#;
    let use_proof = r#"import Aeneas

theorem earlier : True := by
  have : 1 + 1 = 2 := by decide
  trivial
theorem consumer : checkStatement earlier := earlier
"#;
    let project = check_project(&[("Aeneas", source), ("AeneasMeta", use_proof)]);
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert_eq!(statuses(&out, &log), ["Aeneas", "AeneasMeta"], "{log}");
    assert!(log.contains("proof reader: completed="), "{log}");
}

/// A realization can read a proof from a declaration-time environment.
/// Completing that proof belongs to the enclosing module, even when
/// the first demand comes from the saved context.
#[test]
fn frozen_lookup_of_an_interrupted_proof() {
    let source = r#"import Lean
open Lean Elab Tactic

deriving instance TypeName for Nat
initialize observations : IO.Ref Nat ← IO.mkRef 0

elab "observeProof" : tactic => do
  observations.modify (· + 1)

elab "checkInContext " n:ident : term => do
  let env ← (← getEnv).enableRealizationsForConst (← getOptions) n.getId
  let checked ← withEnv env do
    Meta.realizeValue n.getId (0 : Nat) do
      let .thmInfo info ← getConstInfo n.getId | throwError "expected theorem"
      if info.value.hasSorry then throwError "unresolved proof"
      return (1 : Nat)
  unless checked == 1 do throwError "missing result"
  return mkConst ``True
"#;
    let use_proof = r#"import Aeneas
open Lean

theorem earlier : True := by
  observeProof
  trivial
theorem consumer : checkInContext earlier := earlier

run_cmd do
  unless (← observations.get) == 1 do throwError "proof effect count"
  unless (← getEnv).contains `earlier do throwError "lost proof"
"#;
    let project = check_project(&[("Aeneas", source), ("AeneasMeta", use_proof)]);
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert_eq!(statuses(&out, &log), ["Aeneas", "AeneasMeta"], "{log}");
    assert!(log.contains("resumed=1 ") || log.contains("resumed=2 "), "{log}");
}

/// A speculative header checks both the earlier theorem and a helper
/// produced by its proof, rolls back, then needs the same prefix again.
/// Neither the previous command's records nor its checks belong to the header.
#[test]
fn restoring_a_header_keeps_the_earlier_proofs_checked_branch() {
    let source = r#"import Lean
open Lean Elab Tactic

elab "makeHelper" : tactic => do
  let some parent ← Term.getDeclName? | throwError "expected declaration"
  let name := parent ++ `helper
  let check : CoreM Unit := do
    addDecl (.thmDecl { name, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro })
  liftM check
  closeMainGoalUsing `makeHelper fun _ _ => pure (mkConst name)

elab "checkBacktracked " n:ident : term => do
  let check : CoreM Unit := withOptions (Elab.async.set · false) do
    for (name, value) in [(`checkHelper, n.getId ++ `helper), (`checkProof, n.getId)] do
      addDecl (.thmDecl { name, levelParams := [], type := mkConst ``True, value := mkConst value })
  let saved ← Term.saveState
  liftM check
  saved.restore
  liftM check
  return mkConst ``True
"#;
    let use_proof = r#"import Aeneas

theorem earlier : True := by makeHelper
theorem consumer : checkBacktracked earlier := earlier
"#;
    let project = check_project(&[("Aeneas", source), ("AeneasMeta", use_proof)]);
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert_eq!(statuses(&out, &log), ["Aeneas", "AeneasMeta"], "{log}");
    assert!(log.contains("proof reader: completed="), "{log}");
}

/// An initialized reference belongs to the whole runtime. A write in a
/// saved context still follows the effects of earlier source commands,
/// including a theorem that is absent from that context.
#[test]
fn an_owner_write_in_a_saved_scope_resumes_the_proof_queue_in_order() {
    let source = r#"import Lean
open Lean Elab Tactic

deriving instance TypeName for Nat
initialize observations : IO.Ref Nat ← IO.mkRef 0

elab "writeProof" : tactic => do
  observations.modify (· * 10 + 1)

elab "writeInContext " n:ident : term => do
  let _ ← Meta.realizeValue n.getId (0 : Nat) do
    if (← getEnv).contains `earlier then throwError "expected the saved environment"
    if let .ok _ := Kernel.check (← getEnv) {} (mkConst `earlier) then
      throwError "kernel accepted a theorem from another branch"
    observations.modify (· * 10 + 2)
    return (3 : Nat)
  let .ok _ := Kernel.check (← getEnv) {} (mkConst `earlier)
    | throwError "missing theorem in the current environment"
  return mkConst ``True
"#;
    let use_proof = r#"import Aeneas
open Lean

def anchor := 1
theorem earlier (n : Nat) : True := by
  have h : 37 + 5 = 42 := by decide
  writeProof
  match n with
  | 0 => trivial
  | _ + 1 => trivial
theorem consumer : writeInContext anchor := earlier 0

run_cmd do logInfo m!"observations {← observations.get}"
"#;
    let project = fixture(&[("Aeneas", source), ("AeneasMeta", use_proof)]);
    for width in ["0", "2"] {
        let out = project.0.join(width);
        let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", width.into())]);
        assert_eq!(statuses(&out, &log), ["Aeneas", "AeneasMeta"], "{log}");
        let messages = std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap();
        assert!(messages.contains("observations 12"), "{width}: {messages}");
        if width == "2" { assert!(log.contains("resumed=1 ") || log.contains("resumed=2 "), "{log}"); }
    }
}

/// Checking a native tactic in a later signature demands the earlier
/// installations even when the tactic never unfolds the theorem.
#[test]
fn a_native_kernel_check_in_a_header_sees_the_proof_prefix() {
    let source = r#"import Lean

theorem p0 : 0 < 1 := by
  have h : 2 ^ 10 = (1024 : Nat) := by decide
  exact Nat.zero_lt_succ 0
theorem consumer : (fun (_ : (⟨0, p0⟩ : Fin 1) = ⟨0, p0⟩) => True) (by decide +kernel) := trivial
"#;
    let project = check_project(&[("Aeneas", source)]);
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "Aeneas", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert_eq!(statuses(&out, &log), ["Aeneas"], "{log}");
    assert!(log.contains("proof reader: completed="), "{log}");
}

/// Functional induction and `mutual_induct` on recursive functions defined in a dependency package
/// resolve through the dependency snapshot's lazy `set-data.bin` (`LSDT0003`) recursion index,
/// matching stock Lean.
#[test]
fn dependency_set_functional_and_mutual_induction() {
    use std::fs;
    let fixture = Project::temporary("dep_set_fun_ind");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");

    let dep_src = r#"def depWf (n : Nat) : Nat :=
  if h : n < 2 then n else depWf (n - 2) + 1
termination_by n

def depStruct : List Nat → Nat
  | [] => 0
  | x :: xs => x + depStruct xs

mutual
  def depEven : Nat → Bool
    | 0 => true
    | n + 1 => depOdd n

  def depOdd : Nat → Bool
    | 0 => false
    | n + 1 => depEven n
end
"#;
    let app_src = r#"import Dep

theorem depWf_self (n : Nat) : depWf n = depWf n := by
  fun_induction depWf n <;> rfl

theorem depStruct_self (xs : List Nat) : depStruct xs = depStruct xs := by
  fun_induction depStruct xs <;> rfl

theorem depEven_mutual_self :
    (∀ n, depEven n = depEven n) ∧ (∀ n, depOdd n = depOdd n) :=
  depEven.mutual_induct
    (motive_1 := fun n => depEven n = depEven n)
    (motive_2 := fun n => depOdd n = depOdd n)
    rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)

theorem depEven_mutual_unfold_self :
    (∀ n, depEven n = depEven n) ∧ (∀ n, depOdd n = depOdd n) :=
  depEven.mutual_induct_unfolding
    (motive_1 := fun n r => depEven n = r)
    (motive_2 := fun n r => depOdd n = r)
    rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)
"#;
    let seed_app_src = "import Dep\ndef seed : Nat := 0\n";
    let dep_lakefile = "name = \"dep\"\ndefaultTargets = [\"Dep\"]\n[[lean_lib]]\nname = \"Dep\"\n";
    let app_lakefile = "name = \"app\"\ndefaultTargets = [\"App\"]\n[[require]]\nname = \"dep\"\npath = \"packages/dep\"\n[[lean_lib]]\nname = \"App\"\n";

    for (name, bin) in [("stock", elan.join("toolchains").join(toolchain).join("bin/lake")), ("leap", leap)] {
        let workspace = root.join(name);
        fs::create_dir_all(workspace.join("packages/dep")).unwrap();
        for (path, source) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.toml", app_lakefile),
            ("packages/dep/lakefile.toml", dep_lakefile),
            ("packages/dep/Dep.lean", dep_src),
            ("App.lean", if name == "leap" { seed_app_src } else { app_src }),
        ] {
            fs::write(workspace.join(path), source).unwrap();
        }
        let run_app = || {
            let mut command = Command::new(&bin);
            if name == "leap" {
                command.env("HOME", &leap_home).env("ELAN_HOME", &elan);
            }
            command.current_dir(&workspace).args(["build", "App"]).env("LAKE_NO_CACHE", "1")
                .env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH")
                .env_remove("LEAP_BUILD_CACHE");
            run_fixture_command(&mut command)
        };
        let first = run_app();
        assert!(
            first.status.success(),
            "{name} (first):\n{}\n{}",
            String::from_utf8_lossy(&first.stdout),
            String::from_utf8_lossy(&first.stderr),
        );
        if name == "leap" {
            // Second build: overwrite App.lean with the induction theorems so App is elaborated
            // over the cached `Dep` dependency snapshot (`BaseRecEqnIndex` from `set-data.bin`),
            // not the cold same-process build.
            fs::write(workspace.join("App.lean"), app_src).unwrap();
            let second = run_app();
            let second_log = format!(
                "{}\n{}",
                String::from_utf8_lossy(&second.stdout),
                String::from_utf8_lossy(&second.stderr),
            );
            assert!(second.status.success(), "leap (cached dep set):\n{second_log}");
            assert!(
                second_log.contains("Dependencies cached (1 module).")
                    && !second_log.contains("Building dependency set"),
                "expected second build to reuse the cached Dep dependency set:\n{second_log}",
            );
            let status_rows = rows(&workspace.join(".lake/leap/build"));
            let app_row = status_rows
                .iter()
                .find(|r| r["module"] == "App")
                .unwrap_or_else(|| panic!("missing App status row:\n{second_log}"));
            assert_eq!(app_row["status"], "built", "{app_row}\n{second_log}");
            assert_ne!(app_row["cached"], true, "App must elaborate fresh over cached Dep:\n{app_row}\n{second_log}");
        }
    }

    // Confirm the dependency snapshot wrote `set-data.bin` in LSDT0003 format.
    let snaps = leap_home.join(".cache/leap/snapshots");
    let mut found_lsdt3 = false;
    if let Ok(rd) = fs::read_dir(&snaps) {
        for entry in rd.flatten() {
            let p = entry.path().join("set-data.bin");
            if let Ok(bytes) = fs::read(&p) && bytes.starts_with(b"LSDT0003") {
                found_lsdt3 = true;
            }
        }
    }
    assert!(found_lsdt3, "expected an LSDT0003 set-data.bin snapshot under {}", snaps.display());
}

/// `#check` requests the induction principle and discards its environment.
/// Both proofs replay the same realizations. Only the first kept request
/// contributes the splitters and their generated code to the module.
#[test]
fn proof_replay_compiles_a_held_splitter_once() {
    let definition = r#"def pairLists {α β} : List α → List β → List (α × β)
  | [], _ => []
  | _, [] => []
  | x::xs, y::ys => (x, y) :: pairLists xs ys
termination_by structural x => x

#guard_msgs (drop info) in
#check pairLists.induct
"#;
    let discarded = check_project(&[("Aeneas", definition)]);
    let splitter = |name: &&String| name.ends_with(".pairLists.match_1.splitter");
    assert_eq!(ir_names(&discarded, "Aeneas").iter().filter(splitter).count(), 0);

    let proofs = r#"
theorem pairLength {α β} (xs : List α) (ys : List β) :
    (pairLists xs ys).length = xs.length.min ys.length := by
  induction xs, ys using pairLists.induct <;> simp [pairLists, *]

theorem pairBound {α β} (xs : List α) (ys : List β) :
    (pairLists xs ys).length ≤ xs.length := by
  induction xs, ys using pairLists.induct <;> simp [pairLists, *]
"#;
    let project = check_project(&[("Aeneas", &[definition, proofs].concat())]);
    let ir = ir_names(&project, "Aeneas");
    assert_eq!(ir.iter().filter(splitter).count(), 1, "{ir:?}");
    let reference = rows(&project.0.join("out")).remove(0);
    for mode in ["1", "2", "3"] {
        let out = project.0.join(mode);
        let log = run_build(&project, &out, "Aeneas", &[("LEAP_TEST_PROOF_WORKERS", mode.into())]);
        assert_eq!(statuses(&out, &log), ["Aeneas"], "{log}");
        let actual = rows(&out).remove(0);
        assert!(log.contains("proof reader: completed=2 "), "{mode}: {log}");
        assert_eq!(actual["artifact"], reference["artifact"], "{mode}: {log}");
    }
}

/// What a proof asks for is on its branch, also when a discarded command had it made first. What a discarded command asks for stays
/// out of the module, also when a proof had it made first. A name that only Lean's own predicates reserve is exported either way.
/// The artifact is the same whether proofs run inline or on proof readers.
#[test]
fn realizations_stay_on_the_branches_that_keep_them() {
    for source in [include_str!("../fixtures/realizations_by_branch.lean"), include_str!("../fixtures/realizations_reserved_by_lean.lean")] {
        let project = check_project(&[("Aeneas", source)]);
        let reference = rows(&project.0.join("out")).remove(0);
        for mode in ["1", "2"] {
            let out = project.0.join(mode);
            let log = run_build(&project, &out, "Aeneas", &[("LEAP_TEST_PROOF_WORKERS", mode.into())]);
            assert_eq!(statuses(&out, &log), ["Aeneas"], "{log}");
            assert_eq!(rows(&out).remove(0)["artifact"], reference["artifact"], "{mode}: {log}");
        }
    }
}

/// A guarded check realizes an equation on a discarded environment. A later command can use its equations.
#[test]
fn guarded_equations_keep_their_kernel_dependencies() {
    check_project(&[("Aeneas", r#"def find42 : Nat → Bool
  | 42 => true
  | n => find42 (n + 1)
partial_fixpoint

#guard_msgs (drop info) in
#check find42.eq_def

#guard_msgs (drop info) in
#print equations find42
"#)]);
}

/// The equations a check realizes and discards depend on each other. The module keeps none of them, and the kernel
/// still checks the theorem that was layered above them.
#[test]
fn a_discarded_equation_leaves_with_its_splitter() {
    let project = check_project(&[("Aeneas", r#"def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

#guard_msgs (drop info) in
#check fact.eq_def

#guard_msgs (drop info) in
#check fact.eq_2

theorem factZero : fact 0 = 1 := rfl
"#)]);
    let names = ir_names(&project, "Aeneas");
    assert!(!names.iter().any(|n| n.ends_with(".splitter")), "{names:?}");
}

/// Two proofs realize a theorem whose name is not reserved. It stays on their branches, so the extensions keyed by the
/// module's declarations export no entry of it, for the proof that made it or for the one that found it.
#[test]
fn proofs_sharing_a_branch_realization_export_no_entries() {
    let project = check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/branch_realization_entries_a.lean")),
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/branch_realization_entries_b.lean")),
        ("CompPoly", include_str!("../fixtures/branch_realization_entries_root.lean")),
    ]);
    let expected = "constant true, congruence entries 0, induction entries 0";
    for width in ["0", "1", "2"] {
        let out = project.0.join(width);
        let log = run_build(&project, &out, "CompPoly", &[("LEAP_TEST_PROOF_WORKERS", width.into())]);
        assert_eq!(log.contains("proof reader: completed=2 resumed=0 "), width != "0", "{log}");
        let messages = std::fs::read_to_string(out.join("CompPoly.messages")).unwrap();
        assert!(messages.contains(expected), "{width}: {messages}");
        let records = std::fs::read_to_string(out.join("CompPoly.Data.Bytes.Bias.jsonl")).unwrap();
        let entries: Vec<_> = records.lines()
            .filter(|line| (line.contains("congrKinds") || line.contains("funIndInfo")) && line.contains(r#"["base","entry"]"#)).collect();
        assert!(entries.is_empty(), "{width}: {entries:?}");
    }
}

/// Top-level theorem proof bodies run in a schedule-independent Lean run-ID slice, so commands and attributes
/// that iterate a `Std.HashSet FVarId` observe the same binder order and produce the same artifact whether proofs
/// run inline, on proof readers, or resume on the owner.
#[test]
fn proof_body_runs_keep_fvar_hashset_order_schedule_independent() {
    let probe = r#"
run_cmd liftTermElabM do
  let mut order := #[]
  for _ in [:10] do
    let pair ← withLocalDeclD `x (mkConst ``Nat) fun x =>
      withLocalDeclD `y (mkConst ``Nat) fun y => do
        let ids : Std.HashSet FVarId := ({} : Std.HashSet FVarId).insert x.fvarId! |>.insert y.fvarId!
        return ids.toArray.map fun id => if id == x.fvarId! then 0 else 1
    order := order.push pair
  logInfo m!"binder order {order}"
"#;
    let completed = [r#"import Lean
open Lean Elab Command Meta Tactic

elab "probe_order" : tactic => do
  let mut order := #[]
  for _ in [:5] do
    let pair ← withLocalDeclD `x (mkConst ``Nat) fun x =>
      withLocalDeclD `y (mkConst ``Nat) fun y => do
        let ids : Std.HashSet FVarId := ({} : Std.HashSet FVarId).insert x.fvarId! |>.insert y.fvarId!
        return ids.toArray.map fun id => if id == x.fvarId! then 0 else 1
    order := order.push pair
  logInfo m!"proof order {order}"

theorem self_imp (p : Prop) : p → p := by
  probe_order
  intro h; exact h
theorem self_imp2 (p : Prop) : p → p := by
  probe_order
  intro h; exact h
"#, probe].concat();
    let project = fixture_header_references(&[("Aeneas", &completed)]);
    let mut reference = None;
    for width in ["0", "1", "2"] {
        let out = project.0.join(width);
        let log = run_build_header_references(&project, &out, "Aeneas", &[("LEAP_TEST_PROOF_WORKERS", width.into())]);
        let row = rows(&out).remove(0);
        assert_eq!(row["status"], "built", "{width}: {log}");
        assert_eq!(log.contains("proof reader: completed=2 resumed=0 "), width != "0", "{width}: {log}");
        let messages = std::fs::read_to_string(out.join("Aeneas.messages")).unwrap();
        assert!(messages.contains("proof order ") && messages.contains("binder order "), "{width}: {messages}");
        match &reference {
            None => reference = Some((messages, row["artifact"].clone())),
            Some((ref_messages, ref_artifact)) => {
                assert_eq!(&messages, ref_messages, "{width}: messages differed from inline");
                assert_eq!(&row["artifact"], ref_artifact, "{width}: artifact differed from inline");
            }
        }
    }

    // Two proofs sharing an on-demand `fun_induction` realization (`pairLists.induct`): inline warms the
    // realization in the first proof while parallel proof readers realize it independently; isolating realization
    // frames keeps the second proof's `probe_order` identical across widths 0, 1, 2.
    let shared_realization = [r#"import Lean
open Lean Elab Command Meta Tactic

elab "probe_order" : tactic => do
  let mut order := #[]
  for _ in [:5] do
    let pair ← withLocalDeclD `x (mkConst ``Nat) fun x =>
      withLocalDeclD `y (mkConst ``Nat) fun y => do
        let ids : Std.HashSet FVarId := ({} : Std.HashSet FVarId).insert x.fvarId! |>.insert y.fvarId!
        return ids.toArray.map fun id => if id == x.fvarId! then 0 else 1
    order := order.push pair
  logInfo m!"proof order {order}"

def pairLists {α β} : List α → List β → List (α × β)
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a, b) :: pairLists as bs
termination_by structural x => x

theorem pairLength {α β} (xs : List α) (ys : List β) :
    (pairLists xs ys).length = xs.length.min ys.length := by
  induction xs, ys using pairLists.induct <;> simp [pairLists, *]

theorem pairBound {α β} (xs : List α) (ys : List β) :
    (pairLists xs ys).length ≤ xs.length := by
  induction xs, ys using pairLists.induct
  · probe_order; simp [pairLists]
  · simp [pairLists]
  · simp [pairLists, *]
"#, probe].concat();
    let project = fixture_header_references(&[("Aeneas", &shared_realization)]);
    let mut reference = None;
    for width in ["0", "1", "2"] {
        let out = project.0.join(width);
        let log = run_build_header_references(&project, &out, "Aeneas", &[("LEAP_TEST_PROOF_WORKERS", width.into())]);
        let row = rows(&out).remove(0);
        assert_eq!(row["status"], "built", "{width}: {log}");
        assert_eq!(log.contains("proof reader: completed=2 resumed=0 "), width != "0", "{width}: {log}");
        let messages = std::fs::read_to_string(out.join("Aeneas.messages")).unwrap();
        assert!(messages.contains("proof order ") && messages.contains("binder order "), "{width}: {messages}");
        match &reference {
            None => reference = Some((messages, row["artifact"].clone())),
            Some((ref_messages, ref_artifact)) => {
                assert_eq!(&messages, ref_messages, "{width}: shared-realization messages differed from inline");
                assert_eq!(&row["artifact"], ref_artifact, "{width}: shared-realization artifact differed from inline");
            }
        }
    }

    let resumed = [r#"import Lean
open Lean Elab Command Meta Tactic

elab "probe_order" : tactic => do
  let mut order := #[]
  for _ in [:5] do
    let pair ← withLocalDeclD `x (mkConst ``Nat) fun x =>
      withLocalDeclD `y (mkConst ``Nat) fun y => do
        let ids : Std.HashSet FVarId := ({} : Std.HashSet FVarId).insert x.fvarId! |>.insert y.fvarId!
        return ids.toArray.map fun id => if id == x.fvarId! then 0 else 1
    order := order.push pair
  logInfo m!"proof order {order}"

theorem needs_kernel : 1 + 1 = 2 := by
  probe_order
  decide +kernel
"#, probe].concat();
    let project = fixture_header_references(&[("Aeneas", &resumed)]);
    let mut reference = None;
    for width in ["0", "1", "2"] {
        let out = project.0.join(width);
        let log = run_build_header_references(&project, &out, "Aeneas", &[("LEAP_TEST_PROOF_WORKERS", width.into())]);
        let row = rows(&out).remove(0);
        assert_eq!(row["status"], "built", "{width}: {log}");
        assert_eq!(log.contains("resumed=1 "), width != "0", "{width}: {log}");
        let messages = std::fs::read_to_string(out.join("Aeneas.messages")).unwrap();
        assert!(messages.contains("proof order ") && messages.contains("binder order "), "{width}: {messages}");
        match &reference {
            None => reference = Some((messages, row["artifact"].clone())),
            Some((ref_messages, ref_artifact)) => {
                assert_eq!(&messages, ref_messages, "{width}: messages differed from inline");
                assert_eq!(&row["artifact"], ref_artifact, "{width}: artifact differed from inline");
            }
        }
    }
}

/// Realizations executed inside `isolated_scope` (such as `Lean.Meta.realizeValue`) must produce the same `_uniq`
/// names and `Std.HashSet FVarId` iteration order whether earlier proofs realized declarations inline on the owner
/// or on separate proof readers, both inside a later proof and in a subsequent top-level command.
#[test]
fn isolated_realization_scope_keeps_fvar_hashset_order_schedule_independent() {
    let source = r#"import Lean
open Lean Elab Command Meta Tactic

structure ProbeKey where
  tag : Nat
  deriving BEq, Hashable, TypeName

structure ProbeVal where
  order : String
  deriving TypeName

def probeOrder : MetaM (Array (Array Nat)) := do
  let mut order := #[]
  for _ in [:5] do
    let pair ← withLocalDeclD `x (mkConst ``Nat) fun x =>
      withLocalDeclD `y (mkConst ``Nat) fun y => do
        let ids : Std.HashSet FVarId := ({} : Std.HashSet FVarId).insert x.fvarId! |>.insert y.fvarId!
        return ids.toArray.map fun id => if id == x.fvarId! then 0 else 1
    order := order.push pair
  return order

elab "probe_term" : term => do
  let order ← probeOrder
  return mkStrLit (toString order)

def runProbeTerm : MetaM String := do
  let e ← (Lean.Elab.Term.elabTerm (← `(probe_term)) none).run'
  match e with
  | .lit (.strVal s) => return s
  | _ => return toString e

elab "probe_first_fvar" : term => do
  let n ← withLocalDeclD `x (mkConst ``Nat) fun x => return toString x.fvarId!.name
  return mkStrLit n

def runFirstFVar : MetaM String := do
  let e ← (Lean.Elab.Term.elabTerm (← `(probe_first_fvar)) none).run'
  match e with
  | .lit (.strVal s) => return s
  | _ => return toString e

structure ProbeTask where
  first : String
  task : Task String
  deriving TypeName

def pairLists {α β} : List α → List β → List (α × β)
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a, b) :: pairLists as bs
termination_by structural x => x

def anchorT1 : Nat := 0
def anchorA : Nat := 1
def anchorB : Nat := 2
def anchorInner : Nat := 3
def anchorExit : Nat := 4

run_cmd liftCoreM do
  enableRealizationsForConst ``anchorT1
  enableRealizationsForConst ``anchorA
  enableRealizationsForConst ``anchorB
  enableRealizationsForConst ``anchorInner
  enableRealizationsForConst ``anchorExit

elab "warm_realize_in_t1" : tactic => do
  let _ : ProbeVal ← Lean.Meta.realizeValue ``anchorT1 (ProbeKey.mk 0) do
    return ⟨← runProbeTerm⟩

elab "probe_realize_in_proof" : tactic => do
  let val : ProbeVal ← Lean.Meta.realizeValue ``anchorA (ProbeKey.mk 1) do
    let first ← runFirstFVar
    let ctx ← readThe Core.Context
    let st ← getThe Core.State
    let task ← BaseIO.asTask do
      match ← (runFirstFVar.run').toIO ctx st |>.toBaseIO with
      | .ok (s, _) => return s
      | .error _ => return "err"
    let inner : ProbeVal ← Lean.Meta.realizeValue ``anchorInner (ProbeKey.mk 10) do
      return ⟨← runProbeTerm⟩
    let taskFVar := task.get
    if taskFVar == first || taskFVar == "err" then
      throwError "task inside isolated_scope repeated or failed: first={first} task={taskFVar}"
    let outer ← runProbeTerm
    return ⟨inner.order ++ "|" ++ outer ++ "|" ++ toString (first != taskFVar)⟩
  logInfo m!"proof realize order {val.order}"

theorem t1 {α β} (xs : List α) (ys : List β) :
    (pairLists xs ys).length = xs.length.min ys.length := by
  warm_realize_in_t1
  induction xs, ys using pairLists.induct <;> simp [pairLists, *]

theorem t2 : 1 = 1 := by
  probe_realize_in_proof
  rfl

run_cmd do
  let val : ProbeVal ← liftTermElabM <| Lean.Meta.realizeValue ``anchorB (ProbeKey.mk 2) do
    return ⟨← runProbeTerm⟩
  let pt : ProbeTask ← liftTermElabM <| Lean.Meta.realizeValue ``anchorExit (ProbeKey.mk 3) do
    let first ← runFirstFVar
    let ctx ← readThe Core.Context
    let st ← getThe Core.State
    let task ← BaseIO.asTask do
      match ← (runFirstFVar.run').toIO ctx st |>.toBaseIO with
      | .ok (s, _) => return s
      | .error _ => return "err"
    return ⟨first, task⟩
  let afterExit := pt.task.get
  if afterExit == pt.first || afterExit == "err" then
    throwError "post-exit task inside isolated_scope repeated or failed: first={pt.first} task={afterExit}"
  logInfo m!"cmd realize order {val.order} postExitDistinct={pt.first != afterExit}"
"#;
    let project = fixture_header_references(&[("Aeneas", source)]);
    let mut reference = None;
    for width in ["0", "1", "2"] {
        let out = project.0.join(width);
        let log = run_build_header_references(&project, &out, "Aeneas", &[("LEAP_TEST_PROOF_WORKERS", width.into())]);
        let row = rows(&out).remove(0);
        let messages = std::fs::read_to_string(out.join("Aeneas.messages")).unwrap_or_default();
        assert_eq!(row["status"], "built", "{width}: {messages}\n{log}");
        assert_eq!(log.contains("proof reader: completed=2 resumed=0 "), width != "0", "{width}: {log}");
        assert!(messages.contains("proof realize order ") && messages.contains("cmd realize order "), "{width}: {messages}");
        match &reference {
            None => reference = Some((messages, row["artifact"].clone())),
            Some((ref_messages, ref_artifact)) => {
                assert_eq!(&messages, ref_messages, "{width}: isolated-scope messages differed from inline");
                assert_eq!(&row["artifact"], ref_artifact, "{width}: isolated-scope artifact differed from inline");
            }
        }
    }
}

/// Independent `Lean.Elab.process` runs over the same `importModules` environment keep their
/// realized constant extension snapshots separate under `Elab.async := true`.
#[test]
fn realized_extension_snapshots_isolated_across_elab_process_runs() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/realization_exts_process_isolation.lean"))]);
}

/// Catching and formatting an exception thrown inside `realizeValue` keeps the cyclic
/// `Exception -> MessageData -> Environment -> RealizationContext -> Task -> Exception` graph intact instead
/// of rebuilding the converted task's result.
#[test]
fn realize_value_error_cycle_formats_message_without_panicking() {
    let source = r#"import Lean
open Lean Meta

structure MyKey where
  x : Nat
deriving BEq, Hashable, TypeName

def foo : Nat := 1

#eval show MetaM Unit from do
  let opts ← getOptions
  let env ← getEnv
  setEnv (← env.enableRealizationsForConst opts ``foo)
  try
    let _ : MyKey ← realizeValue ``foo ({ x := 1 } : MyKey) do
      throwError "intentional realization failure"
  catch e =>
    let s ← e.toMessageData.toString
    IO.println s!"caught: {s}"
"#;
    let project = fixture_header_references(&[("Aeneas", source)]);
    let out = project.0.join("out");
    let log = run_build_header_references(&project, &out, "Aeneas", &[]);
    let row = rows(&out).remove(0);
    let messages = std::fs::read_to_string(out.join("Aeneas.messages")).unwrap_or_default();
    assert_eq!(row["status"], "built", "{messages}\n{log}");
    assert!(messages.contains("caught: intentional realization failure"), "{messages}\n{log}");
}

/// A `module` file that publicly imports `f` and privately imports a module that already realized
/// `f.congr_simp` / `f.hcongr_2` does not re-declare them when `simp` or `grind` runs in an exporting
/// context (matching stock Lean's `realizeConst`, whose `importRealizationCtx?` sees private imports),
/// and a subsequent theorem proof (outside the exporting scope) still resolves and uses the private
/// import's realized theorems.
#[test]
fn private_import_realization_not_redeclared_in_exporting_context() {
    let base = r#"module
public section
def depPick (n : Nat) (_h : n = n) : Nat := n
def depPickH (n : Nat) (_h : n = n) : Nat := n
"#;
    let priv_realizer = r#"module
public import CompPoly.Fields.BLS12_377
public section
@[expose] def realizeDepPick (n : Nat) (h : n + 0 = n + 0) :
    { k : Nat // depPick (n + 0) h = k } :=
  ⟨depPick n rfl, by simp [Nat.add_zero]⟩

@[expose] def realizeDepPickHCongr (a b : Nat) (ha : a = a) (hb : b = b) (hab : a = b) :
    { _u : Unit // depPickH a ha = depPickH b hb } :=
  ⟨(), by grind⟩
"#;
    let consumer = r#"module
public import CompPoly.Fields.BLS12_377
import CompPoly.Fields.BLS12_381
public section
@[expose] def useDepPick (n : Nat) (h : n + 0 = n + 0) :
    { k : Nat // depPick (n + 0) h = k } :=
  ⟨depPick n rfl, by simp [Nat.add_zero]⟩

theorem useDepPickThm (n : Nat) (h : n + 0 = n + 0) :
    depPick (n + 0) h = depPick n rfl := by
  simp [Nat.add_zero]

@[expose] def useDepPickHCongr (a b : Nat) (ha : a = a) (hb : b = b) (hab : a = b) :
    { _u : Unit // depPickH a ha = depPickH b hb } :=
  ⟨(), by grind⟩

theorem useDepPickHCongrThm (a b : Nat) (ha : a = a) (hb : b = b) (hab : a = b) :
    depPickH a ha = depPickH b hb := by
  grind
"#;
    check_project(&[
        ("CompPoly.Fields.BLS12_377", base),
        ("CompPoly.Fields.BLS12_381", priv_realizer),
        ("CompPoly", consumer),
    ]);
}

/// A realization adopted from an imported module's hidden copy keeps that module in `module_of`,
/// so `core_env_hides` must still inspect the rolled-back `Core.State` environment (both on the
/// main engine and inside a forked engine such as `isolated_scope` / proof tasks). When Lean code
/// realizes and adopts a `congr_simp` inside a failing `try`, rolls back `Core.State.env`, and
/// requests it again within the same Lean frame, the realization must replay into `Core.State.env`
/// so `finish_environment` does not hold it and drop its `CongrKinds` record.
#[test]
fn adopted_realization_replays_after_tactic_rollback() {
    let base = r#"module
public section
def depPick (n : Nat) (_h : n = n) : Prop := n = 0
def depPickForked (n : Nat) (_h : n = n) : Prop := n = 0
"#;
    let mid = r#"module
public import CompPoly.Fields.BLS12_377
public section
theorem midRealize (n : Nat) (h : n + 0 = n + 0) :
    depPick (n + 0) h → depPick n rfl := by
  simp only [Nat.add_zero]
  intro hp; exact hp

theorem midRealizeForked (n : Nat) (h : n + 0 = n + 0) :
    depPickForked (n + 0) h → depPickForked n rfl := by
  simp only [Nat.add_zero]
  intro hp; exact hp
"#;
    let inter = r#"module
public import CompPoly.Fields.BLS12_377
import CompPoly.Fields.BLS12_381
public section
def interDummy : Nat := 0
"#;
    let leaf = r#"module
public import CompPoly.Fields.BLS12_377
public import CompPoly.Fields.BN254
public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.CongrTheorems
public section

open Lean Elab Tactic in
elab "try_fail_then_succeed" : tactic => do
  let s ← saveState
  try
    evalTactic (← `(tactic| simp only [Nat.add_zero] at $(mkIdent `h_step):ident))
    throwError "forced rollback"
  catch _ =>
    s.restore
  let envAfterRestore ← getEnv
  logInfo m!"after_restore={envAfterRestore.contains `depPick.congr_simp (skipRealize := true)}"
  evalTactic (← `(tactic| simp only [Nat.add_zero]))
  let env ← getEnv
  logInfo m!"after_ok={env.contains `depPick.congr_simp (skipRealize := true)}"

set_option linter.unusedVariables false in
theorem leafUse (n : Nat) (h : n + 0 = n + 0) (h_step : depPick (n + 0) h) :
    depPick (n + 0) h → depPick n rfl := by
  try_fail_then_succeed
  intro hp; exact hp

def forkedOwner : Nat := 0

open Lean Meta in
run_meta do
  enableRealizationsForConst ``forkedOwner
  realizeConst ``forkedOwner `forkedOwner.probe do
    withoutExporting do
      let s ← saveState
      try
        let _ ← MetaM.run' do
          let some _ ← mkCongrSimpForConst? ``depPickForked [] | failure
        throwError "forced rollback"
      catch _ =>
        s.restore
      let envAfterRestore ← getEnv
      if envAfterRestore.contains `depPickForked.congr_simp (skipRealize := true) then
        throwError "forked_after_restore unexpectedly true"
      let _ ← MetaM.run' do
        let some _ ← mkCongrSimpForConst? ``depPickForked [] | failure
      let env ← getEnv
      if !(env.contains `depPickForked.congr_simp (skipRealize := true)) then
        throwError "forked_after_ok unexpectedly false"
    addDecl (.axiomDecl {
      name := `forkedOwner.probe
      levelParams := []
      type := .const ``Nat []
      isUnsafe := false
    })
  let env ← getEnv
  logInfo m!"forked_probe={env.contains `forkedOwner.probe (skipRealize := true)}"
"#;
    let project = check_project(&[
        ("CompPoly.Fields.BLS12_377", base),
        ("CompPoly.Fields.BLS12_381", mid),
        ("CompPoly.Fields.BN254", inter),
        ("CompPoly", leaf),
    ]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert!(messages.contains("after_restore=false"), "{messages}");
    assert!(messages.contains("after_ok=true"), "{messages}");
    assert!(messages.contains("forked_probe=true"), "{messages}");
}

/// A tactic that restores its state forgets the realizations it reused from an earlier proof as well as those it made:
/// the next request takes a number from the name generator again.
#[test]
fn restored_states_forget_reused_realizations() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/reused_realizations_after_restore.lean"))]);
}

/// A Lean task that pauses goes on with the elaborator it works for, not with the one of a scope open by then, such as a
/// command's linters, and one that is logged goes on before its declaration's terms go.
#[test]
fn tasks_go_on_in_the_scope_they_work_for() {
    let project = fixture(&[
        ("Aeneas", include_str!("../fixtures/tasks_in_scopes_defs.lean")),
        ("AeneasMeta", include_str!("../fixtures/tasks_in_scopes.lean")),
    ]);
    for width in ["0", "2"] {
        let out = project.0.join(width);
        let stderr = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", width.into())]);
        assert_eq!(statuses(&out, &stderr), ["Aeneas", "AeneasMeta"], "{width}: {stderr}");
        let messages = std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap();
        assert_eq!(messages, include_str!("../fixtures/tasks_in_scopes.messages"), "{width}");
    }
}

/// The equations of a `match` are proved where a sparse `casesOn` is applied to an offset such as `n + 1`, a constructor application.
#[test]
fn a_match_with_a_literal_and_an_offset_has_its_equations() {
    check_project(&[("CompPoly", include_str!("../fixtures/match_literal_equations.lean"))]);
}

/// Realizations executed inside `Meta.realizeValue`'s isolated scope run with the enclosing build's
/// `in_file` mode and flush kernel checks before the temporary elaborator exits: native matcher
/// equations are proved as theorems (not axioms) in both preliminary and checked views, valid
/// realizations survive into a subsequent scope-0 build, and ill-typed `realizeConst` or direct
/// `addDecl` theorems are rejected by the kernel instead of escaping unchecked.
#[test]
fn isolated_realization_scope_proves_match_eqns_and_checks_kernel() {
    let valid_source = r#"import Lean
open Lean Meta

structure IsoKey where
  tag : Nat
deriving BEq, Hashable, TypeName

structure EnvBox where
  env : Environment
  names : Array Name
deriving TypeName

def h : Nat → Nat
  | 0 => 10
  | n + 1 => n

def ciKind (o : Option ConstantInfo) : String :=
  match o with
  | none => "none"
  | some (.thmInfo _) => "thm"
  | some (.axiomInfo _) => "axiom"
  | some (.defnInfo _) => "defn"
  | some _ => "other"

def extractFrozen (env : Environment) (decl : Name) (tag : Nat) : IO Environment := do
  let dyn ← env.realizeValue decl ({ tag } : IsoKey) fun rEnv _ =>
    return .mk ({ env := rEnv, names := #[] } : EnvBox)
  let some box := dyn.get? EnvBox | throw (IO.userError "bad dyn")
  return box.env

def freezeHere (e : Environment) (opts : Options) (tagName : Name) : MetaM Environment := do
  let .ok e1 := e.addDeclCore 0 0 (.axiomDecl {
    name := tagName
    levelParams := []
    type := mkConst ``Nat
    isUnsafe := false
  }) none | throwError "addDeclCore failed"
  e1.enableRealizationsForConst opts tagName

def runValidIso : MetaM Unit := do
  let env ← getEnv
  let matchName := if env.contains `h.match_1 then `h.match_1 else mkPrivateName env `h.match_1
  setEnv (← env.enableRealizationsForConst (← getOptions) ``h)
  let box1 : EnvBox ← Meta.realizeValue ``h ({ tag := 1 } : IsoKey) do
    let eqns ← Match.getEquationsForImpl matchName
    let some defEqns ← getEqnsFor? ``h | throwError "no eqns for h"
    let allEqns := eqns.eqnNames ++ defEqns
    let e ← getEnv
    let mut parts := #[]
    for n in allEqns do
      parts := parts.push s!"{ciKind (e.find? n)}/{ciKind (e.checked.get.find? n)}"
    IO.println s!"inside_match: {String.intercalate "," parts.toList}"
    pure ⟨← freezeHere e (← getOptions) `hDummy1, allEqns⟩
  let froz1 ← extractFrozen box1.env `hDummy1 10
  let mut outParts := #[]
  for n in box1.names do
    let lvls := (froz1.find? n).map (·.levelParams.map Level.param) |>.getD []
    let c := mkConst n lvls
    let kc := match Kernel.check froz1 {} c with | .ok _ => "ok" | .error _ => "err"
    let kd := match Kernel.isDefEq froz1 {} c c with | .ok true => "ok" | _ => "err"
    outParts := outParts.push s!"{ciKind (froz1.find? n)}/{ciKind (froz1.checked.get.find? n)}/{kc}/{kd}"
  IO.println s!"outside_match: {String.intercalate "," outParts.toList}"
  let box2 : EnvBox ← Meta.realizeValue ``h ({ tag := 2 } : IsoKey) do
    Meta.realizeConst ``h `h.goodInIso do
      addDecl (.thmDecl {
        name := `h.goodInIso
        levelParams := []
        type := mkConst ``True
        value := mkConst ``True.intro
      })
    let e ← getEnv
    IO.println s!"inside_good: {ciKind (e.find? `h.goodInIso)}/{ciKind (e.checked.get.find? `h.goodInIso)}"
    pure ⟨← freezeHere e (← getOptions) `hDummy2, #[]⟩
  let froz2 ← extractFrozen box2.env `hDummy2 11
  IO.println s!"outside_good: {ciKind (froz2.find? `h.goodInIso)}/{ciKind (froz2.checked.get.find? `h.goodInIso)}"

#eval runValidIso

theorem okAfterIso : h 0 = 10 := by
  simp [h]
"#;
    let project = fixture_header_references(&[("Aeneas", valid_source)]);
    let out = project.0.join("out");
    let log = run_build_header_references(&project, &out, "Aeneas", &[]);
    let row = rows(&out).remove(0);
    let messages = std::fs::read_to_string(out.join("Aeneas.messages")).unwrap_or_default();
    assert_eq!(row["status"], "built", "{messages}\n{log}");
    assert!(messages.contains("inside_match: thm/thm,thm/thm,thm/thm,thm/thm"), "{messages}");
    assert!(messages.contains("outside_match: thm/thm/ok/ok,thm/thm/ok/ok,thm/thm/ok/ok,thm/thm/ok/ok"), "{messages}");
    assert!(messages.contains("inside_good: thm/thm"), "{messages}");
    assert!(messages.contains("outside_good: thm/thm"), "{messages}");

    // Fable point 1: `realizeConst` inside `Meta.realizeValue` whose theorem is proved by a tactic
    // block creating an auxiliary declaration (`by decide` + `mkAuxLemma`), both checked in the
    // returned frozen environment; plus an ill-typed version rejected by the kernel.
    let valid_aux_source = r#"import Lean
open Lean Meta Elab

structure IsoKey where
  tag : Nat
deriving BEq, Hashable, TypeName

structure EnvBox where
  env : Environment
  names : Array Name
deriving TypeName

def h : Nat → Nat := fun n => n

def freezeHere (e : Environment) (opts : Options) (tagName : Name) : MetaM Environment := do
  let .ok e1 := e.addDeclCore 0 0 (.axiomDecl {
    name := tagName
    levelParams := []
    type := mkConst ``Nat
    isUnsafe := false
  }) none | throwError "addDeclCore failed"
  e1.enableRealizationsForConst opts tagName

def extractFrozen (env : Environment) (decl : Name) (tag : Nat) : IO Environment := do
  let dyn ← env.realizeValue decl ({ tag } : IsoKey) fun rEnv _ =>
    return .mk ({ env := rEnv, names := #[] } : EnvBox)
  let some box := dyn.get? EnvBox | throw (IO.userError "bad dyn")
  return box.env

def runAuxValid : MetaM Unit := do
  let env ← getEnv
  setEnv (← env.enableRealizationsForConst (← getOptions) ``h)
  let box : EnvBox ← Meta.realizeValue ``h ({ tag := 1 } : IsoKey) do
    let auxNames ← IO.mkRef (#[] : Array Name)
    Meta.realizeConst ``h `h.withAux do
      let ty ← Term.TermElabM.run' do
        let stx ← `(term| 1 + 1 = 2)
        let e ← Term.elabTerm stx (some (mkSort .zero))
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      let pf ← Term.TermElabM.run' do
        let stx ← `(term| by decide)
        let e ← Term.elabTerm stx (some ty)
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      let aux ← mkAuxLemma [] ty pf
      auxNames.set #[aux, `h.withAux]
      addDecl (.thmDecl {
        name := `h.withAux
        levelParams := []
        type := ty
        value := mkConst aux
      })
    let e ← getEnv
    pure ⟨← freezeHere e (← getOptions) `hDummyAux, ← auxNames.get⟩
  let froz ← extractFrozen box.env `hDummyAux 10
  let mut parts := #[]
  for n in box.names do
    let k := match froz.checked.get.find? n with
      | some (.thmInfo _) => "thm"
      | some (.axiomInfo _) => "axiom"
      | none => "none"
      | _ => "other"
    let lvls := (froz.find? n).map (·.levelParams.map Level.param) |>.getD []
    let kc := match Kernel.check froz {} (mkConst n lvls) with | .ok _ => "ok" | .error _ => "err"
    parts := parts.push s!"{k}/{kc}"
  IO.println s!"aux_valid: {String.intercalate "," parts.toList}"

#eval runAuxValid
"#;
    let project = fixture_header_references(&[("Aeneas", valid_aux_source)]);
    let out = project.0.join("out");
    let log = run_build_header_references(&project, &out, "Aeneas", &[]);
    let row = rows(&out).remove(0);
    let messages = std::fs::read_to_string(out.join("Aeneas.messages")).unwrap_or_default();
    assert_eq!(row["status"], "built", "aux_valid\n{messages}\n{log}");
    assert!(messages.contains("aux_valid: thm/ok,thm/ok"), "aux_valid\n{messages}");

    let bogus_aux_source = r#"import Lean
open Lean Meta

structure IsoKey where
  tag : Nat
deriving BEq, Hashable, TypeName

structure EnvBox where
  env : Environment
  names : Array Name
deriving TypeName

def h : Nat → Nat := fun n => n

def freezeHere (e : Environment) (opts : Options) (tagName : Name) : MetaM Environment := do
  let .ok e1 := e.addDeclCore 0 0 (.axiomDecl {
    name := tagName
    levelParams := []
    type := mkConst ``Nat
    isUnsafe := false
  }) none | throwError "addDeclCore failed"
  e1.enableRealizationsForConst opts tagName

def extractFrozen (env : Environment) (decl : Name) (tag : Nat) : IO Environment := do
  let dyn ← env.realizeValue decl ({ tag } : IsoKey) fun rEnv _ =>
    return .mk ({ env := rEnv, names := #[] } : EnvBox)
  let some box := dyn.get? EnvBox | throw (IO.userError "bad dyn")
  return box.env

def runAuxBogus : MetaM Unit := do
  let env ← getEnv
  setEnv (← env.enableRealizationsForConst (← getOptions) ``h)
  let box : EnvBox ← Meta.realizeValue ``h ({ tag := 1 } : IsoKey) do
    let auxNames ← IO.mkRef (#[] : Array Name)
    Meta.realizeConst ``h `h.withBogusAux do
      let aux ← mkAuxLemma [] (mkConst ``False) (mkConst ``True.intro)
      auxNames.set #[aux, `h.withBogusAux]
      addDecl (.thmDecl {
        name := `h.withBogusAux
        levelParams := []
        type := mkConst ``False
        value := mkConst aux
      })
    let e ← getEnv
    pure ⟨← freezeHere e (← getOptions) `hDummyBogusAux, ← auxNames.get⟩
  let froz ← extractFrozen box.env `hDummyBogusAux 10
  let mut parts := #[]
  for n in box.names do
    let k := match froz.checked.get.find? n with
      | some (.thmInfo _) => "thm"
      | none => "none"
      | _ => "other"
    let kc := match Kernel.check froz {} (mkConst n) with | .ok _ => "ok" | .error _ => "err"
    parts := parts.push s!"{k}/{kc}"
  IO.println s!"aux_bogus: {String.intercalate "," parts.toList}"

#eval runAuxBogus
"#;
    let project = fixture_header_references(&[("Aeneas", bogus_aux_source)]);
    let out = project.0.join("out");
    let log = run_build_header_references(&project, &out, "Aeneas", &[]);
    let row = rows(&out).remove(0);
    let messages = std::fs::read_to_string(out.join("Aeneas.messages")).unwrap_or_default();
    assert_eq!(row["status"], "failed", "aux_bogus\n{messages}\n{log}");
    assert!(messages.contains("(kernel)"), "aux_bogus\n{messages}\n{log}");
    assert!(messages.contains("aux_bogus: none/err,none/err"), "aux_bogus\n{messages}");

    // Astra's negative case: discarding snapshot tasks inside `realizeConst` must still fail the
    // build because `isolated_scope` transfers `pending_kernel_markers` to the outer elaborator.
    let discarded_snapshot_source = r#"import Lean
open Lean Meta

structure IsoKey where
  tag : Nat
deriving BEq, Hashable, TypeName

def h : Nat := 0

def runDiscardedSnapshot : MetaM Unit := do
  setEnv (← (← getEnv).enableRealizationsForConst (← getOptions) ``h)
  let _ : IsoKey ← Meta.realizeValue ``h ({ tag := 0 } : IsoKey) do
    Meta.realizeConst ``h `h.badDiscarded do
      addDecl (.thmDecl {
        name := `h.badDiscarded
        levelParams := []
        type := mkConst ``False
        value := mkConst ``True.intro
      })
      discard Core.getAndEmptySnapshotTasks
    return ⟨0⟩

#eval runDiscardedSnapshot
"#;
    let project = fixture_header_references(&[("Aeneas", discarded_snapshot_source)]);
    let out = project.0.join("out");
    let log = run_build_header_references(&project, &out, "Aeneas", &[]);
    let row = rows(&out).remove(0);
    let messages = std::fs::read_to_string(out.join("Aeneas.messages")).unwrap_or_default();
    assert_eq!(row["status"], "failed", "discarded snapshot\n{messages}\n{log}");

    // Fable point 2: running program (`--run-main`) using `importModules` + `Meta.realizeValue`
    // directly outside `run_in_command_scope`.
    let run_main_source = r#"import Lean
open Lean Meta

structure IsoKey where
  tag : Nat
deriving BEq, Hashable, TypeName

structure ProgOut where
  env : Environment
  summary : String
deriving TypeName

def ciKind (o : Option ConstantInfo) : String :=
  match o with
  | none => "none"
  | some (.thmInfo _) => "thm"
  | some (.axiomInfo _) => "axiom"
  | some _ => "other"

def runProgramIso : MetaM String := do
  let env ← getEnv
  let .ok env := env.addDeclCore 0 0 (.defnDecl {
    name := `progH
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 0
    hints := .abbrev
    safety := .safe
  }) none | throwError "addDeclCore progH failed"
  let env ← env.enableRealizationsForConst (← getOptions) `progH
  setEnv env
  let out : ProgOut ← Meta.realizeValue `progH ({ tag := 1 } : IsoKey) do
    Meta.realizeConst `progH `progH.good do
      addDecl (.thmDecl {
        name := `progH.good
        levelParams := []
        type := mkConst ``True
        value := mkConst ``True.intro
      })
    let mut caughtKernel := false
    try
      Meta.realizeConst `progH `progH.bogus do
        addDecl (.thmDecl {
          name := `progH.bogus
          levelParams := []
          type := mkConst ``False
          value := mkConst ``True.intro
        })
    catch e =>
      if ((← e.toMessageData.toString).splitOn "(kernel)").length > 1 then
        caughtKernel := true
    let e ← getEnv
    let kcGood := match Kernel.check e {} (mkConst `progH.good) with | .ok _ => "ok" | .error _ => "err"
    let kcBogus := match Kernel.check e {} (mkConst `progH.bogus) with | .ok _ => "ok" | .error _ => "err"
    pure ⟨e, s!"prog_good={ciKind (e.checked.get.find? `progH.good)}/{kcGood} prog_bogus={ciKind (e.checked.get.find? `progH.bogus)}/{kcBogus} caught={caughtKernel}"⟩
  return out.summary

unsafe def main : IO Unit := do
  enableInitializersExecution
  let env ← importModules (loadExts := true) #[{ module := `Lean }] {}
  let ctx : Core.Context := { fileName := "<run>", fileMap := default }
  let (summary, st) ← (runProgramIso.run').toIO ctx { env }
  IO.println summary
  let mut hasKernelErr := false
  for msg in st.messages.toList do
    if ((← msg.toString).splitOn "(kernel)").length > 1 then
      hasKernelErr := true
  for t in st.snapshotTasks do
    for snap in t.task.get.getAll do
      for msg in snap.diagnostics.msgLog.toList do
        if ((← msg.toString).splitOn "(kernel)").length > 1 then
          hasKernelErr := true
  IO.println s!"prog_kernel_err={hasKernelErr}"
"#;
    let project = fixture_header_references(&[("Aeneas", run_main_source)]);
    let out = project.0.join("out-run");
    let output = build_with(&project, &out, &["--header-references", "Aeneas", "--run-main"], &[]);
    assert!(
        output.status.success(),
        "run-main build failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let run_out = std::fs::read_to_string(out.join("Aeneas.run")).expect("Aeneas.run");
    let run_exit = std::fs::read_to_string(out.join("Aeneas.run-exit")).expect("Aeneas.run-exit");
    assert_eq!(run_exit.trim(), "0", "run-main exit={run_exit}\n{run_out}");
    assert!(run_out.contains("prog_good=thm/ok prog_bogus=none/err"), "run-main\n{run_out}");
    assert!(
        run_out.contains("prog_kernel_err=true") || run_out.contains("caught=true"),
        "run-main\n{run_out}"
    );

    for (label, opt_line) in [("async_true", ""), ("async_false", "set_option Elab.async false\n")] {
        let bogus_realize = format!(
            r#"import Lean
open Lean Meta
{opt_line}
structure IsoKey where
  tag : Nat
deriving BEq, Hashable, TypeName

structure EnvBox where
  env : Environment
deriving TypeName

def h : Nat → Nat
  | 0 => 10
  | n + 1 => n

def ciKind (o : Option ConstantInfo) : String :=
  match o with
  | none => "none"
  | some (.thmInfo _) => "thm"
  | some (.axiomInfo _) => "axiom"
  | some _ => "other"

def extractFrozen (env : Environment) (decl : Name) (tag : Nat) : IO Environment := do
  let dyn ← env.realizeValue decl ({{ tag }} : IsoKey) fun rEnv _ =>
    return .mk ({{ env := rEnv }} : EnvBox)
  let some box := dyn.get? EnvBox | throw (IO.userError "bad dyn")
  return box.env

def freezeHere (e : Environment) (opts : Options) (tagName : Name) : MetaM Environment := do
  let .ok e1 := e.addDeclCore 0 0 (.axiomDecl {{
    name := tagName
    levelParams := []
    type := mkConst ``Nat
    isUnsafe := false
  }}) none | throwError "addDeclCore failed"
  e1.enableRealizationsForConst opts tagName

def runBogusRealize : MetaM Unit := do
  let env ← getEnv
  setEnv (← env.enableRealizationsForConst (← getOptions) ``h)
  let box : EnvBox ← Meta.realizeValue ``h ({{ tag := 1 }} : IsoKey) do
    Meta.realizeConst ``h `h.bogusInIso do
      addDecl (.thmDecl {{
        name := `h.bogusInIso
        levelParams := []
        type := mkConst ``False
        value := mkConst ``True.intro
      }})
    let e ← getEnv
    IO.println s!"inside_bogus: {{ciKind (e.find? `h.bogusInIso)}}/{{ciKind (e.checked.get.find? `h.bogusInIso)}}"
    pure ⟨← freezeHere e (← getOptions) `hDummy⟩
  let froz ← extractFrozen box.env `hDummy 10
  let kc := match Kernel.check froz {{}} (mkConst `h.bogusInIso) with | .ok _ => "ok" | .error _ => "err"
  let kd := match Kernel.isDefEq froz {{}} (mkConst `h.bogusInIso) (mkConst ``True.intro) with | .ok true => "true" | .ok false => "false" | .error _ => "err"
  IO.println s!"outside_bogus: {{ciKind (froz.find? `h.bogusInIso)}}/{{ciKind (froz.checked.get.find? `h.bogusInIso)}}/{{kc}}/{{kd}}"

#eval runBogusRealize
"#
        );
        let project = fixture_header_references(&[("Aeneas", &bogus_realize)]);
        let out = project.0.join("out");
        let log = run_build_header_references(&project, &out, "Aeneas", &[]);
        let row = rows(&out).remove(0);
        let messages = std::fs::read_to_string(out.join("Aeneas.messages")).unwrap_or_default();
        assert_eq!(row["status"], "failed", "{label}: expected failed build\n{messages}\n{log}");
        assert!(messages.contains("(kernel)"), "{label}: expected kernel error\n{messages}\n{log}");
        assert!(messages.contains("inside_bogus: thm/none"), "{label}\n{messages}");
        assert!(messages.contains("outside_bogus: thm/none/err/err"), "{label}\n{messages}");
    }

    let bogus_direct_async = r#"import Lean
open Lean Meta

structure IsoKey where
  tag : Nat
deriving BEq, Hashable, TypeName

structure EnvBox where
  env : Environment
deriving TypeName

def h : Nat → Nat := fun n => n

def ciKind (o : Option ConstantInfo) : String :=
  match o with
  | none => "none"
  | some (.thmInfo _) => "thm"
  | some (.axiomInfo _) => "axiom"
  | some _ => "other"

def extractFrozen (env : Environment) (decl : Name) (tag : Nat) : IO Environment := do
  let dyn ← env.realizeValue decl ({ tag } : IsoKey) fun rEnv _ =>
    return .mk ({ env := rEnv } : EnvBox)
  let some box := dyn.get? EnvBox | throw (IO.userError "bad dyn")
  return box.env

def freezeHere (e : Environment) (opts : Options) (tagName : Name) : MetaM Environment := do
  let .ok e1 := e.addDeclCore 0 0 (.axiomDecl {
    name := tagName
    levelParams := []
    type := mkConst ``Nat
    isUnsafe := false
  }) none | throwError "addDeclCore failed"
  e1.enableRealizationsForConst opts tagName

def runBogusDirect : MetaM Unit := do
  let env ← getEnv
  setEnv (← env.enableRealizationsForConst (← getOptions) ``h)
  let box : EnvBox ← Meta.realizeValue ``h ({ tag := 1 } : IsoKey) do
    addDecl (.thmDecl {
      name := `h.bogusDirect
      levelParams := []
      type := mkConst ``False
      value := mkConst ``True.intro
    })
    let e ← getEnv
    IO.println s!"inside_direct: {ciKind (e.find? `h.bogusDirect)}/{ciKind (e.checked.get.find? `h.bogusDirect)}"
    pure ⟨← freezeHere e (← getOptions) `hDummy⟩
  let froz ← extractFrozen box.env `hDummy 10
  IO.println s!"outside_direct: {ciKind (froz.find? `h.bogusDirect)}/{ciKind (froz.checked.get.find? `h.bogusDirect)}"

#eval runBogusDirect
"#;
    let project = fixture_header_references(&[("Aeneas", bogus_direct_async)]);
    let out = project.0.join("out");
    let log = run_build_header_references(&project, &out, "Aeneas", &[]);
    let row = rows(&out).remove(0);
    let messages = std::fs::read_to_string(out.join("Aeneas.messages")).unwrap_or_default();
    assert_eq!(row["status"], "failed", "direct async: expected failed build\n{messages}\n{log}");
    assert!(messages.contains("(kernel)"), "direct async: expected kernel error\n{messages}\n{log}");
    assert!(messages.contains("inside_direct: thm/axiom"), "direct async\n{messages}");
    assert!(messages.contains("outside_direct: thm/axiom"), "direct async\n{messages}");

    let bogus_direct_sync = r#"import Lean
open Lean Meta
set_option Elab.async false

structure IsoKey where
  tag : Nat
deriving BEq, Hashable, TypeName

structure BoolBox where
  val : Bool
deriving TypeName

def h : Nat → Nat := fun n => n

def runBogusDirectSync : MetaM Unit := do
  let env ← getEnv
  setEnv (← env.enableRealizationsForConst (← getOptions) ``h)
  let caught : BoolBox ← Meta.realizeValue ``h ({ tag := 1 } : IsoKey) do
    try
      addDecl (.thmDecl {
        name := `h.bogusDirectSync
        levelParams := []
        type := mkConst ``False
        value := mkConst ``True.intro
      })
      pure ⟨false⟩
    catch e =>
      IO.println s!"caught_sync: {← e.toMessageData.toString}"
      pure ⟨true⟩
  IO.println s!"direct_sync_caught={caught.val}"

#eval runBogusDirectSync
"#;
    let project = fixture_header_references(&[("Aeneas", bogus_direct_sync)]);
    let out = project.0.join("out");
    let log = run_build_header_references(&project, &out, "Aeneas", &[]);
    let row = rows(&out).remove(0);
    let messages = std::fs::read_to_string(out.join("Aeneas.messages")).unwrap_or_default();
    assert_eq!(row["status"], "built", "direct sync\n{messages}\n{log}");
    assert!(messages.contains("caught_sync: (kernel)"), "direct sync\n{messages}");
    assert!(messages.contains("direct_sync_caught=true"), "direct sync\n{messages}");

    // Direct native `aux_decl` queued in `Meta.realizeValue` outside `realizeConst`:
    // - `proof1` is queued via `by decide` before `realizeConst` and referenced by `h.usesPreAux`
    //   (`commit_aux_since(0)` must commit the earlier aux before checking `h.usesPreAux`).
    // - `proof2` is queued via `by decide` after `realizeConst` and frozen via `freezeHere`
    //   (`flush_isolated_pending` must commit and kernel-check it before `freeze_context`).
    let direct_native_aux_source = r#"import Lean
open Lean Meta Elab

structure IsoKey where
  tag : Nat
deriving BEq, Hashable, TypeName

structure EnvExprBox where
  env : Environment
  expr1 : Expr
  expr2 : Expr
deriving TypeName

def h : Nat := 0

def ciKind (o : Option ConstantInfo) : String :=
  match o with
  | none => "none"
  | some (.thmInfo _) => "thm"
  | some (.axiomInfo _) => "axiom"
  | some _ => "other"

def extractFrozen (env : Environment) (decl : Name) (tag : Nat) : IO Environment := do
  let dyn ← env.realizeValue decl ({ tag } : IsoKey) fun rEnv _ =>
    return .mk ({ env := rEnv, expr1 := mkConst ``True, expr2 := mkConst ``True } : EnvExprBox)
  let some box := dyn.get? EnvExprBox | throw (IO.userError "bad dyn")
  return box.env

def freezeHere (e : Environment) (opts : Options) (tagName : Name) : MetaM Environment := do
  let .ok e1 := e.addDeclCore 0 0 (.axiomDecl {
    name := tagName
    levelParams := []
    type := mkConst ``Nat
    isUnsafe := false
  }) none | throwError "addDeclCore failed"
  e1.enableRealizationsForConst opts tagName

def runAuxOutside : MetaM Unit := do
  setEnv (← (← getEnv).enableRealizationsForConst (← getOptions) ``h)
  let box : EnvExprBox ← Meta.realizeValue ``h ({ tag := 1 } : IsoKey) do
    let eq1 ← mkEq (mkNatLit 2) (mkNatLit 2)
    let stx1 ← `(by decide)
    let proof1 ← (do
      let p ← Term.elabTerm stx1 (some eq1)
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars p).run'
    Meta.realizeConst ``h `h.usesPreAux do
      addDecl (.thmDecl {
        name := `h.usesPreAux
        levelParams := []
        type := eq1
        value := proof1
      })
    let eq2 ← mkEq (mkNatLit 3) (mkNatLit 3)
    let stx2 ← `(by decide)
    let proof2 ← (do
      let p ← Term.elabTerm stx2 (some eq2)
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars p).run'
    let e ← getEnv
    pure ⟨← freezeHere e (← getOptions) `hDummyA, proof1, proof2⟩
  let froz ← extractFrozen box.env `hDummyA 10
  let kc1 := match Kernel.check froz {} box.expr1 with | .ok _ => "ok" | .error _ => "err"
  let kc2 := match Kernel.check froz {} box.expr2 with | .ok _ => "ok" | .error _ => "err"
  let kcUses := match Kernel.check froz {} (mkConst `h.usesPreAux) with | .ok _ => "ok" | .error _ => "err"
  IO.println s!"neonA: p1={kc1} p2={kc2} uses={ciKind (froz.checked.get.find? `h.usesPreAux)}/{kcUses}"

#eval runAuxOutside
"#;
    let project = fixture_header_references(&[("Aeneas", direct_native_aux_source)]);
    let out = project.0.join("out");
    let log = run_build_header_references(&project, &out, "Aeneas", &[]);
    let row = rows(&out).remove(0);
    let messages = std::fs::read_to_string(out.join("Aeneas.messages")).unwrap_or_default();
    assert_eq!(row["status"], "built", "direct native aux\n{messages}\n{log}");
    assert!(messages.contains("neonA: p1=ok p2=ok uses=thm/ok"), "direct native aux\n{messages}");

    // Caught aborted nested `realizeConst` (both ill-typed and well-typed inner) inside a valid
    // outer `realizeConst`, plus a caught aborted outermost `realizeConst`: aborted declarations
    // must be cleaned out of `effects.consts`, `aux_decls`, and `m.aux` without tainting the outer
    // realization or leaking into the frozen environment.
    let nested_abort_source = r#"import Lean
open Lean Meta

structure IsoKey where
  tag : Nat
deriving BEq, Hashable, TypeName

structure EnvBox where
  env : Environment
deriving TypeName

def h : Nat := 0

def ciKind (o : Option ConstantInfo) : String :=
  match o with
  | none => "none"
  | some (.thmInfo _) => "thm"
  | some (.axiomInfo _) => "axiom"
  | some _ => "other"

def extractFrozen (env : Environment) (decl : Name) (tag : Nat) : IO Environment := do
  let dyn ← env.realizeValue decl ({ tag } : IsoKey) fun rEnv _ =>
    return .mk ({ env := rEnv } : EnvBox)
  let some box := dyn.get? EnvBox | throw (IO.userError "bad dyn")
  return box.env

def freezeHere (e : Environment) (opts : Options) (tagName : Name) : MetaM Environment := do
  let .ok e1 := e.addDeclCore 0 0 (.axiomDecl {
    name := tagName
    levelParams := []
    type := mkConst ``Nat
    isUnsafe := false
  }) none | throwError "addDeclCore failed"
  e1.enableRealizationsForConst opts tagName

def runNestedAbort : MetaM Unit := do
  setEnv (← (← getEnv).enableRealizationsForConst (← getOptions) ``h)
  let box : EnvBox ← Meta.realizeValue ``h ({ tag := 1 } : IsoKey) do
    Meta.realizeConst ``h `h.outerOk do
      try
        Meta.realizeConst ``h `h.innerBad do
          addDecl (.thmDecl {
            name := `h.innerBad
            levelParams := []
            type := mkConst ``False
            value := mkConst ``True.intro
          })
          throwError "abort inner bad"
      catch _ => pure ()
      try
        Meta.realizeConst ``h `h.innerGoodAborted do
          addDecl (.thmDecl {
            name := `h.innerGoodAborted
            levelParams := []
            type := mkConst ``True
            value := mkConst ``True.intro
          })
          throwError "abort inner good"
      catch _ => pure ()
      addDecl (.thmDecl {
        name := `h.outerOk
        levelParams := []
        type := mkConst ``True
        value := mkConst ``True.intro
      })
    try
      Meta.realizeConst ``h `h.outerAborted do
        addDecl (.thmDecl {
          name := `h.outerAborted
          levelParams := []
          type := mkConst ``True
          value := mkConst ``True.intro
        })
        throwError "abort outer"
    catch _ => pure ()
    let e ← getEnv
    pure ⟨← freezeHere e (← getOptions) `hDummyB⟩
  let froz ← extractFrozen box.env `hDummyB 10
  let chk (n : Name) : String :=
    let k1 := ciKind (froz.find? n)
    let k2 := ciKind (froz.checked.get.find? n)
    let kc := match Kernel.check froz {} (mkConst n) with | .ok _ => "ok" | .error _ => "err"
    s!"{k1}/{k2}/{kc}"
  IO.println s!"neonB: outer={chk `h.outerOk} innerBad={chk `h.innerBad} innerGood={chk `h.innerGoodAborted} outerAbort={chk `h.outerAborted}"

#eval runNestedAbort
"#;
    let project = fixture_header_references(&[("Aeneas", nested_abort_source)]);
    let out = project.0.join("out");
    let log = run_build_header_references(&project, &out, "Aeneas", &[]);
    let row = rows(&out).remove(0);
    let messages = std::fs::read_to_string(out.join("Aeneas.messages")).unwrap_or_default();
    assert_eq!(row["status"], "built", "nested abort\n{messages}\n{log}");
    assert!(
        messages.contains("neonB: outer=thm/thm/ok innerBad=none/none/err innerGood=none/none/err outerAbort=none/none/err"),
        "nested abort\n{messages}"
    );

    // `IO.processCommandsIncrementally` on a non-import-root frozen environment inside a file
    // build: realized equations are proved theorems checked by the kernel, and ill-typed
    // realizations / declarations are kernel-rejected and reported.
    let proc_inc_ok_source = r#"import Lean
open Lean Meta Elab

structure IsoKey where
  tag : Nat
deriving BEq, Hashable, TypeName

structure EnvBox where
  env : Environment
deriving TypeName

def h : Nat := 0

def ciKind (o : Option ConstantInfo) : String :=
  match o with
  | none => "none"
  | some (.thmInfo _) => "thm"
  | some (.axiomInfo _) => "axiom"
  | some _ => "other"

def extractFrozen (env : Environment) (decl : Name) (tag : Nat) : IO Environment := do
  let dyn ← env.realizeValue decl ({ tag } : IsoKey) fun rEnv _ =>
    return .mk ({ env := rEnv } : EnvBox)
  let some box := dyn.get? EnvBox | throw (IO.userError "bad dyn")
  return box.env

def runProcInc : MetaM Unit := do
  let env ← (← getEnv).enableRealizationsForConst (← getOptions) ``h
  let froz ← extractFrozen env ``h 1
  let src := "
def procRec : Nat → Nat
  | 0 => 1
  | n + 1 => procRec n + 1
theorem procThm : procRec 1 = 2 := by simp [procRec]
"
  let ictx := Parser.mkInputContext src "Nested.lean"
  let r ← Elab.IO.processCommandsIncrementally ictx {} (Elab.Command.mkState froz {} {}) none
  let outEnv := r.commandState.env
  let kcRec := match Kernel.check outEnv {} (mkConst `procRec.eq_1) with | .ok _ => "ok" | .error _ => "err"
  let kcThm := match Kernel.check outEnv {} (mkConst `procThm) with | .ok _ => "ok" | .error _ => "err"
  let mut hasErr := false
  for m in r.commandState.messages.toList do
    if m.severity == .error then hasErr := true
  IO.println s!"neonC_ok: eq1={ciKind (outEnv.checked.get.find? `procRec.eq_1)}/{kcRec} thm={ciKind (outEnv.checked.get.find? `procThm)}/{kcThm} err={hasErr}"

#eval runProcInc
"#;
    let project = fixture_header_references(&[("Aeneas", proc_inc_ok_source)]);
    let out = project.0.join("out");
    let log = run_build_header_references(&project, &out, "Aeneas", &[]);
    let row = rows(&out).remove(0);
    let messages = std::fs::read_to_string(out.join("Aeneas.messages")).unwrap_or_default();
    assert_eq!(row["status"], "built", "proc_inc ok\n{messages}\n{log}");
    assert!(messages.contains("neonC_ok: eq1=thm/ok thm=thm/ok err=false"), "proc_inc ok\n{messages}");

    let proc_inc_bad_source = r#"import Lean
open Lean Meta Elab

structure IsoKey where
  tag : Nat
deriving BEq, Hashable, TypeName

structure EnvBox where
  env : Environment
deriving TypeName

def h : Nat := 0

def ciKind (o : Option ConstantInfo) : String :=
  match o with
  | none => "none"
  | some (.thmInfo _) => "thm"
  | some (.axiomInfo _) => "axiom"
  | some _ => "other"

def extractFrozen (env : Environment) (decl : Name) (tag : Nat) : IO Environment := do
  let dyn ← env.realizeValue decl ({ tag } : IsoKey) fun rEnv _ =>
    return .mk ({ env := rEnv } : EnvBox)
  let some box := dyn.get? EnvBox | throw (IO.userError "bad dyn")
  return box.env

def runProcIncBad : MetaM Unit := do
  let env ← (← getEnv).enableRealizationsForConst (← getOptions) ``h
  let froz ← extractFrozen env ``h 1
  let src := "
open Lean Meta Elab Command
run_cmd liftTermElabM do
  Meta.realizeConst ``h `h.badInProc do
    addDecl (.thmDecl {
      name := `h.badInProc
      levelParams := []
      type := mkConst ``False
      value := mkConst ``True.intro
    })
  addDecl (.thmDecl {
    name := `h.badDirectInProc
    levelParams := []
    type := mkConst ``False
    value := mkConst ``True.intro
  })
"
  let ictx := Parser.mkInputContext src "NestedBad.lean"
  let r ← Elab.IO.processCommandsIncrementally ictx {} (Elab.Command.mkState froz {} {}) none
  let outEnv := r.commandState.env
  let kcBad := match Kernel.check outEnv {} (mkConst `h.badInProc) with | .ok _ => "ok" | .error _ => "err"
  let kcDir := match Kernel.check outEnv {} (mkConst `h.badDirectInProc) with | .ok _ => "ok" | .error _ => "err"
  let mut kernelErrs : Nat := 0
  for m in r.commandState.messages.toList do
    if ((← m.toString).splitOn "(kernel)").length > 1 then kernelErrs := kernelErrs + 1
  for t in r.commandState.snapshotTasks do
    for snap in t.task.get.getAll do
      for m in snap.diagnostics.msgLog.toList do
        if ((← m.toString).splitOn "(kernel)").length > 1 then kernelErrs := kernelErrs + 1
  IO.println s!"neonC_bad: rel={ciKind (outEnv.checked.get.find? `h.badInProc)}/{kcBad} dir={ciKind (outEnv.checked.get.find? `h.badDirectInProc)}/{kcDir} kernelErrs={kernelErrs}"

#eval runProcIncBad
"#;
    let project = fixture_header_references(&[("Aeneas", proc_inc_bad_source)]);
    let out = project.0.join("out");
    let log = run_build_header_references(&project, &out, "Aeneas", &[]);
    let row = rows(&out).remove(0);
    let messages = std::fs::read_to_string(out.join("Aeneas.messages")).unwrap_or_default();
    assert_eq!(row["status"], "built", "proc_inc bad\n{messages}\n{log}");
    assert!(messages.contains("neonC_bad: rel=none/err dir=axiom/ok kernelErrs=2"), "proc_inc bad\n{messages}");

    // Fable point 1: inside `run_in_command_scope`, a tactic calling `addDecl` during a native
    // declaration (`first | (aux; tac_adding_decl; fail) | (aux; exact trivial)`) must queue into
    // `aux_decls` rather than publishing early, so backtracking truncates cleanly without name
    // collisions on retry.
    let tactic_backtrack_in_session = r#"import Lean
open Lean Meta Elab

structure IsoKey where
  tag : Nat
deriving BEq, Hashable, TypeName

structure EnvBox where
  env : Environment
deriving TypeName

elab "addAuxThenFail" : tactic => do
  let some parent ← Term.getDeclName? | throwError "no decl"
  let n := parent ++ `tacAux
  liftM (m := CoreM) <| addDecl (.thmDecl {
    name := n
    levelParams := []
    type := mkConst ``True
    value := mkConst ``True.intro
  })
  throwError "intentional tactic fail"

def h : Nat := 0

def extractFrozen (env : Environment) (decl : Name) (tag : Nat) : IO Environment := do
  let dyn ← env.realizeValue decl ({ tag } : IsoKey) fun rEnv _ =>
    return .mk ({ env := rEnv } : EnvBox)
  let some box := dyn.get? EnvBox | throw (IO.userError "bad dyn")
  return box.env

def runFable1 : MetaM Unit := do
  let env ← (← getEnv).enableRealizationsForConst (← getOptions) ``h
  let froz ← extractFrozen env ``h 1
  let src := "
theorem tRetry : True := by
  have h1 : 1 + 1 = 2 := by decide
  first
  | (have h2 : 2 + 2 = 4 := by decide
     addAuxThenFail)
  | (have h2 : 2 + 2 = 4 := by decide
     exact trivial)
"
  let ictx := Parser.mkInputContext src "Retry.lean"
  let r ← Elab.IO.processCommandsIncrementally ictx {} (Elab.Command.mkState froz {} {}) none
  let mut hasErr := false
  for m in r.commandState.messages.toList do
    if m.severity == .error then
      IO.println s!"ERR: {← m.toString}"
      hasErr := true
  let ok := match Kernel.check r.commandState.env {} (mkConst `tRetry) with | .ok _ => "ok" | .error _ => "err"
  IO.println s!"fable1: ok={ok} err={hasErr}"

#eval runFable1
"#;
    let project = fixture_header_references(&[("Aeneas", tactic_backtrack_in_session)]);
    let out = project.0.join("out");
    let log = run_build_header_references(&project, &out, "Aeneas", &[]);
    let row = rows(&out).remove(0);
    let messages = std::fs::read_to_string(out.join("Aeneas.messages")).unwrap_or_default();
    assert_eq!(row["status"], "built", "fable1 tactic backtrack\n{messages}\n{log}");
    assert!(messages.contains("fable1: ok=ok err=false"), "fable1 tactic backtrack\n{messages}");

    // Fable point 2: freezing an environment inside an active `realizeConst` body and escaping it
    // via an `IO.Ref` before aborting must flush and omit the ill-typed declaration before
    // `freeze_context` snapshots it and must still fail the build.
    let freeze_in_realize_const_body = r#"import Lean
open Lean Meta

structure IsoKey where
  tag : Nat
deriving BEq, Hashable, TypeName

structure EnvBox where
  env : Environment
deriving TypeName

def h : Nat := 0

def ciKind (o : Option ConstantInfo) : String :=
  match o with
  | none => "none"
  | some (.thmInfo _) => "thm"
  | some (.axiomInfo _) => "axiom"
  | some _ => "other"

def extractFrozen (env : Environment) (decl : Name) (tag : Nat) : IO Environment := do
  let dyn ← env.realizeValue decl ({ tag } : IsoKey) fun rEnv _ =>
    return .mk ({ env := rEnv } : EnvBox)
  let some box := dyn.get? EnvBox | throw (IO.userError "bad dyn")
  return box.env

def runFable2 : MetaM Unit := do
  let escapedEnvRef ← IO.mkRef (none : Option Environment)
  setEnv (← (← getEnv).enableRealizationsForConst (← getOptions) ``h)
  let _ : IsoKey ← Meta.realizeValue ``h ({ tag := 1 } : IsoKey) do
    try
      Meta.realizeConst ``h `h.escapeInBody do
        addDecl (.thmDecl {
          name := `h.escapeInBody
          levelParams := []
          type := mkConst ``False
          value := mkConst ``True.intro
        })
        let froz ← (← getEnv).enableRealizationsForConst (← getOptions) `h.escapeInBody
        escapedEnvRef.set (some froz)
        throwError "abort after escape"
    catch _ => pure ()
    return ⟨0⟩
  let some escaped ← escapedEnvRef.get | throwError "missing escaped env"
  let froz ← extractFrozen escaped `h.escapeInBody 10
  let kc := match Kernel.check froz {} (mkConst `h.escapeInBody) with | .ok _ => "ok" | .error _ => "err"
  IO.println s!"fable2: checked={ciKind (froz.checked.get.find? `h.escapeInBody)}/{kc}"

#eval runFable2
"#;
    let project = fixture_header_references(&[("Aeneas", freeze_in_realize_const_body)]);
    let out = project.0.join("out");
    let log = run_build_header_references(&project, &out, "Aeneas", &[]);
    let row = rows(&out).remove(0);
    let messages = std::fs::read_to_string(out.join("Aeneas.messages")).unwrap_or_default();
    assert_eq!(row["status"], "failed", "fable2 freeze in realizeConst\n{messages}\n{log}");
    assert!(messages.contains("fable2: checked=none/err"), "fable2 freeze in realizeConst\n{messages}");

    // Neon point 1: unsubmitted outer `def`s in `kernel_pending` must be staged lazily on every
    // kernel entry point inside `isolated_scope` and `run_in_command_scope` (`Kernel.check`,
    // `checked.get.find?`, sync `addDecl`, `by decide`, and `IO.processCommandsIncrementally`).
    // Use five distinct pending outer defs so each path independently hits an unsubmitted entry.
    let outer_pending_kernel_paths = r#"import Lean
open Lean Meta Elab Command

structure IsoKey where
  tag : Nat
deriving BEq, Hashable, TypeName

structure EnvBox where
  env : Environment
deriving TypeName

structure StrBox where
  s : String
deriving TypeName

def ciKind (o : Option ConstantInfo) : String :=
  match o with
  | none => "none"
  | some (.defnInfo _) => "defn"
  | some (.thmInfo _) => "thm"
  | some (.axiomInfo _) => "axiom"
  | some _ => "other"

def extractFrozen (env : Environment) (decl : Name) (tag : Nat) : IO Environment := do
  let dyn ← env.realizeValue decl ({ tag } : IsoKey) fun rEnv _ =>
    return .mk ({ env := rEnv } : EnvBox)
  let some box := dyn.get? EnvBox | throw (IO.userError "bad dyn")
  return box.env

def addOuterPending (n : Name) (v : Nat) : MetaM Unit := do
  addDecl (.defnDecl {
    name := n
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit v
    hints := .abbrev
    safety := .safe
  })
  setEnv (← (← getEnv).enableRealizationsForConst (← getOptions) n)

run_cmd liftTermElabM do
  addOuterPending `outerPending1 7
  let s1 : StrBox ← Meta.realizeValue `outerPending1 ({ tag := 1 } : IsoKey) do
    let e ← getEnv
    let kc := match Kernel.check e {} (mkConst `outerPending1) with | .ok _ => "ok" | .error _ => "err"
    return ⟨s!"kc={kc}"⟩

  addOuterPending `outerPending2 7
  let s2 : StrBox ← Meta.realizeValue `outerPending2 ({ tag := 2 } : IsoKey) do
    let e ← getEnv
    return ⟨s!"chk={ciKind (e.checked.get.find? `outerPending2)}"⟩

  addOuterPending `outerPending3 7
  let s3 : StrBox ← Meta.realizeValue `outerPending3 ({ tag := 3 } : IsoKey) do
    withOptions (Elab.async.set · false) do
      let eqTy ← mkEq (mkConst `outerPending3) (mkNatLit 7)
      addDecl (.thmDecl {
        name := `outerPending3.useSync
        levelParams := []
        type := eqTy
        value := ← mkEqRefl (mkNatLit 7)
      })
    return ⟨"sync=ok"⟩

  addOuterPending `outerPending4 7
  let s4 : StrBox ← Meta.realizeValue `outerPending4 ({ tag := 4 } : IsoKey) do
    let eqTy ← mkEq (mkConst `outerPending4) (mkNatLit 7)
    let stx ← `(by decide)
    let _ ← (do
      let p ← Term.elabTerm stx (some eqTy)
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars p).run'
    return ⟨"decide=ok"⟩

  addOuterPending `outerPending5 7
  let froz ← extractFrozen (← getEnv) `outerPending5 5
  let src := "theorem useOuterProc : outerPending5 = 7 := rfl\n"
  let ictx := Parser.mkInputContext src "OuterProc.lean"
  let r ← Elab.IO.processCommandsIncrementally ictx {} (Elab.Command.mkState froz {} {}) none
  let mut procErr := false
  for m in r.commandState.messages.toList do
    if m.severity == .error then
      IO.println s!"PROC_ERR: {← m.toString}"
      procErr := true
  let kcProc := match Kernel.check r.commandState.env {} (mkConst `useOuterProc) with | .ok _ => "ok" | .error _ => "err"
  IO.println s!"outer_pending: {s1.s} {s2.s} {s3.s} {s4.s} proc={kcProc}/err={procErr}"
"#;
    let project = fixture_header_references(&[("Aeneas", outer_pending_kernel_paths)]);
    let out = project.0.join("out");
    let log = run_build_header_references(&project, &out, "Aeneas", &[]);
    let row = rows(&out).remove(0);
    let messages = std::fs::read_to_string(out.join("Aeneas.messages")).unwrap_or_default();
    assert_eq!(row["status"], "built", "outer_pending kernel paths\n{messages}\n{log}");
    assert!(
        messages.contains("outer_pending: kc=ok chk=defn sync=ok decide=ok proc=ok/err=false"),
        "outer_pending kernel paths\n{messages}"
    );
}

/// Lean 4.38 stops exporting proof-triggered reserved equation theorems (`fooNat.eq_1`) while still
/// keeping equations realized in exposed definitions and intentionally exposed (`forceExpose := true`)
/// theorems under reserved equation names. Compares the A -> B -> C chain (`sawIt`, `usesIt`, owner,
/// and `Box.eq_1` proof-shape rebuild) directly against stock Lean 4.38.
#[test]
fn proof_triggered_equations_not_exported_matches_stock() {
    let fixture = Project::temporary("proof_triggered_eqns_438");
    let root = &fixture.0;
    let (leap, home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");
    let lakefile = "name = \"eqexport\"\ndefaultTargets = [\"Test\"]\n\n[[lean_lib]]\nname = \"Test\"\nglobs = [\"Test.+\"]\n";
    let a_template = |box_val: &str| {
        format!(
            r#"module
public import Lean
open Lean

@[expose] public def fooNat (n : Nat) := n + 2
public theorem test (x : Nat) : fooNat x = x + 2 := by simp only [fooNat]

@[expose] public def fooExp (n : Nat) := n + 3
@[expose] public def expUser : {{k : Nat // fooExp 1 = k}} := ⟨4, fooExp.eq_1 1⟩

@[expose] public def fooChk (n : Nat) := n + 4
#check fooChk.eq_1

@[expose] public def fooForced (n : Nat) := n + 5
run_meta do
  let nat := mkConst ``Nat
  let lhs := mkApp (mkConst `fooForced) (mkBVar 0)
  let addNat := mkApp2 (mkConst ``instHAdd [0]) nat (mkConst ``instAddNat)
  let rhs := mkAppN (mkConst ``HAdd.hAdd [0, 0, 0]) #[nat, nat, nat, addNat, mkBVar 0, mkNatLit 5]
  let eqTy := mkForall `n .default nat (mkApp3 (mkConst ``Eq [1]) nat lhs rhs)
  let eqVal := mkLambda `n .default nat (mkApp2 (mkConst ``Eq.refl [1]) nat lhs)
  addDecl (forceExpose := true) (.thmDecl {{
    name := `fooForced.eq_1
    levelParams := []
    type := eqTy
    value := eqVal
  }})

run_meta do
  addDecl (forceExpose := true) (.thmDecl {{
    name := `Box.eq_1
    levelParams := []
    type := mkConst ``True
    value := {box_val}
  }})
"#
        )
    };
    let b_src = r#"module
public import Test.A
open Lean Elab Term

elab "seen" : term => do
  let e ← getEnv
  let some (.thmInfo _) := e.find? (skipRealize := true) `fooNat.eq_1 | return mkNatLit 0
  return mkNatLit 1

@[expose] public def sawIt : Nat := seen
@[expose] public def usesIt : {k : Nat // fooNat 1 = k} := ⟨3, fooNat.eq_1 1⟩

elab "proofShape" : term => do
  let .thmInfo t ← getConstInfo `Box.eq_1 | throwError "expected a theorem"
  return mkNatLit (if t.value.isConstOf ``True.intro then 1 else 2)

@[expose] public def boxOutcome : Nat := proofShape

run_meta do
  let e ← getEnv
  let kindOf (n : Name) : String :=
    match e.find? (skipRealize := true) n with
    | none => "none"
    | some (.axiomInfo _) => "axiom"
    | some (.thmInfo _) => "thm"
    | some (.defnInfo _) => "defn"
    | some _ => "other"
  let ownerOf (n : Name) : String :=
    match e.getModuleIdxFor? n with
    | none => "local"
    | some idx => toString (e.allImportedModuleNames[idx.toNat]!)
  let natOf (n : Name) : String :=
    match e.find? n with
    | some (.defnInfo d) => toString d.value
    | _ => "?"
  IO.println s!"B_PROBE: sawIt={natOf `sawIt} boxOutcome={natOf `boxOutcome} fooNat={kindOf `fooNat.eq_1}/{ownerOf `fooNat.eq_1} fooExp={kindOf `fooExp.eq_1}/{ownerOf `fooExp.eq_1} fooChk={kindOf `fooChk.eq_1}/{ownerOf `fooChk.eq_1} fooForced={kindOf `fooForced.eq_1}/{ownerOf `fooForced.eq_1}"
"#;
    let c_src = r#"module
public import Test.B
open Lean

run_meta do
  let e ← getEnv
  let kindOf (n : Name) : String :=
    match e.find? (skipRealize := true) n with
    | none => "none"
    | some (.axiomInfo _) => "axiom"
    | some (.thmInfo _) => "thm"
    | some (.defnInfo _) => "defn"
    | some _ => "other"
  let ownerOf (n : Name) : String :=
    match e.getModuleIdxFor? n with
    | none => "local"
    | some idx => toString (e.allImportedModuleNames[idx.toNat]!)
  let natOf (n : Name) : String :=
    match e.find? n with
    | some (.defnInfo d) => toString d.value
    | _ => "?"
  IO.println s!"C_PROBE: sawIt={natOf `sawIt} boxOutcome={natOf `boxOutcome} fooNat={kindOf `fooNat.eq_1}/{ownerOf `fooNat.eq_1} fooForced={kindOf `fooForced.eq_1}/{ownerOf `fooForced.eq_1}"
"#;

    let a_v1 = a_template("mkConst ``True.intro");
    let a_v2 = a_template("mkApp2 (mkConst ``id [Level.zero]) (mkConst ``True) (mkConst ``True.intro)");
    let extract_probes = |out: &str| -> Vec<String> {
        out.lines()
            .filter_map(|line| {
                let pos = line.find("B_PROBE:").or_else(|| line.find("C_PROBE:"))?;
                Some(line[pos..].trim().to_owned())
            })
            .collect()
    };

    let mut results: Vec<(&str, Vec<String>, Vec<String>)> = Vec::new();
    let lake = elan.join("toolchains").join(toolchain).join("bin/lake");
    for (label, is_leap) in [("stock", false), ("leap", true)] {
        let ws = root.join(label);
        std::fs::create_dir_all(ws.join("Test")).unwrap();
        for (rel, src) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.toml", lakefile),
            ("Test/A.lean", a_v1.as_str()),
            ("Test/B.lean", b_src),
            ("Test/C.lean", c_src),
        ] {
            std::fs::write(ws.join(rel), src).unwrap();
        }
        let run_build_cmd = || {
            let mut cmd = Command::new(if is_leap { &leap } else { &lake });
            cmd.current_dir(&ws)
                .args(["build", "Test.C"])
                .env("ELAN_HOME", &elan)
                .env("LAKE_NO_CACHE", "1")
                .env_remove("LEAN_PATH")
                .env_remove("LEAP_LEAN_PATH");
            if is_leap {
                cmd.env("HOME", &home)
                    .env("LEAP_CACHE_URL", "http://127.0.0.1:9")
                    .env("LEAP_BUILD_LANES", "1")
                    .env_remove("LEAP_BUILD_CACHE");
            }
            run_fixture_command(&mut cmd)
        };
        let r1 = run_build_cmd();
        let o1 = format!("{}\n{}", String::from_utf8_lossy(&r1.stdout), String::from_utf8_lossy(&r1.stderr));
        assert!(r1.status.success(), "{label} build 1 failed:\n{o1}");
        let p1 = extract_probes(&o1);

        // Second build: change only the axiom-free proof shape of the intentionally exposed `Box.eq_1`.
        std::fs::write(ws.join("Test/A.lean"), &a_v2).unwrap();
        let r2 = run_build_cmd();
        let o2 = format!("{}\n{}", String::from_utf8_lossy(&r2.stdout), String::from_utf8_lossy(&r2.stderr));
        assert!(r2.status.success(), "{label} build 2 failed:\n{o2}");
        let p2 = extract_probes(&o2);
        results.push((label, p1, p2));
    }

    let (_, stock_p1, stock_p2) = &results[0];
    let (_, leap_p1, leap_p2) = &results[1];
    assert_eq!(leap_p1, stock_p1, "build 1 probes diverged from stock");
    assert_eq!(leap_p2, stock_p2, "build 2 probes diverged from stock");
    assert_eq!(
        stock_p1,
        &[
            "B_PROBE: sawIt=OfNat.ofNat.{0} Nat 0 (instOfNatNat 0) boxOutcome=OfNat.ofNat.{0} Nat 1 (instOfNatNat 1) fooNat=thm/local fooExp=axiom/Test.A fooChk=none/local fooForced=thm/Test.A".to_owned(),
            "C_PROBE: sawIt=OfNat.ofNat.{0} Nat 0 (instOfNatNat 0) boxOutcome=OfNat.ofNat.{0} Nat 1 (instOfNatNat 1) fooNat=axiom/Test.B fooForced=thm/Test.A".to_owned(),
        ],
        "unexpected stock build 1 probes: {stock_p1:?}"
    );
    assert_eq!(
        stock_p2,
        &[
            "B_PROBE: sawIt=OfNat.ofNat.{0} Nat 0 (instOfNatNat 0) boxOutcome=OfNat.ofNat.{0} Nat 2 (instOfNatNat 2) fooNat=thm/local fooExp=axiom/Test.A fooChk=none/local fooForced=thm/Test.A".to_owned(),
            "C_PROBE: sawIt=OfNat.ofNat.{0} Nat 0 (instOfNatNat 0) boxOutcome=OfNat.ofNat.{0} Nat 2 (instOfNatNat 2) fooNat=axiom/Test.B fooForced=thm/Test.A".to_owned(),
        ],
        "unexpected stock build 2 probes: {stock_p2:?}"
    );
}

/// Two modules whose theorems, elaborated synchronously, asked for the induction principle of an imported function each
/// export it as an axiom, as any declaration's request does: a `module` that imports both is refused, as by Lean.
#[test]
fn import_refuses_principles_that_synchronous_proofs_realized_twice() {
    let importer = "CompPoly";
    let asks = |theorem: &str| format!("module\npublic import CompPoly.Bivariate.Bytes\npublic section\nset_option Elab.async false in\n\
        theorem {theorem} : True := by have := @countdown.induct; trivial\n");
    let project = fixture_header_references(&[
        ("CompPoly.Bivariate.Bytes", "module\n@[expose] public section\ndef countdown (n : Nat) : Nat := if n = 0 then 0 else countdown (n - 1)\n\
            termination_by n\ndecreasing_by all_goals (simp_wf; omega)\n"),
        ("CompPoly.Bivariate.CMvEquiv", &asks("first")),
        ("CompPoly.Bivariate.Kronecker", &asks("second")),
        (importer, "module\nimport CompPoly.Bivariate.CMvEquiv\nimport CompPoly.Bivariate.Kronecker\n"),
    ]);
    let out = project.0.join("out");
    let stderr = run_build_header_references(&project, &out, importer, &[]);
    let all = rows(&out);
    for dep in ["CompPoly.Bivariate.Bytes", "CompPoly.Bivariate.CMvEquiv", "CompPoly.Bivariate.Kronecker"] {
        let r = all.iter().find(|r| r["module"] == dep).unwrap_or_else(|| panic!("{dep}: {stderr}"));
        assert_eq!((&r["status"], &r["onStandIns"]), (&"built".into(), &false.into()), "{r}\n{stderr}");
    }
    let row = all.into_iter().find(|r| r["module"] == importer).unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!((&row["status"], &row["stage"]), (&"failed".into(), &"import".into()), "{row}\n{stderr}");
    assert_eq!(row["reason"], "import CompPoly.Bivariate.Kronecker failed, environment already contains 'countdown.induct' \
        from CompPoly.Bivariate.CMvEquiv", "{row}");
}

/// The records of induction principles (`funIndInfoExt`) that a module exports, by the kind of declaration that asks
/// for the principle, of its own functions and of imported ones: the unary helper's principle has one unless only
/// theorems' proofs asked. Their importer reads the same from the files, whichever process elaborated the proofs.
#[test]
fn induction_principle_records_by_asking_declaration() {
    let files = [
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/induction_records_producer.lean")),
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/induction_records_consumer.lean")),
        ("CompPoly", include_str!("../fixtures/induction_records_root.lean")),
    ];
    let project = check_project(&files);
    let out = project.0.join("readers");
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert_eq!(statuses(&out, &stderr), files.map(|(name, _)| name), "{stderr}");
    // The seven asynchronous theorems of the producer, and those of the consumer.
    assert_eq!(stderr.matches("proof reader: completed=7 resumed=0 ").count(), 2, "{stderr}");
}
