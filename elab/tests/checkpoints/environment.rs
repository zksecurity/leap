#[test]
fn coercion_unfolding_tags_reach_lean_importers() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/coe_decl_producer.lean")),
        ("CompPoly", include_str!("../fixtures/coe_decl_consumer.lean")),
    ]);
}

#[test]
fn instance_reducibility_is_visible_from_header_onward() {
    check_project(&[("CompPoly", include_str!("../fixtures/instance_header_reducibility.lean"))]);
}

/// Lean code that restores earlier environments thousands of times sees the declarations it kept and none it dropped.
#[test]
fn backtracking_lean_code_sees_what_it_kept() {
    check_project(&[("CompPoly", include_str!("../fixtures/epoch_backtracking.lean"))]);
}

/// Lean code's declarations in the environment right after import (`Environment.importEnv?`, a value of its own) are
/// that environment's: replaying the module's constants into it gives them back there, and the module's environment
/// stays as it was. An inductive type Lean code adds, drops with its environment and adds again is the type of the
/// name, recursors included.
#[test]
fn import_env_takes_declarations_of_its_own() {
    check_project(&[("CompPoly", include_str!("../fixtures/import_env_replay.lean"))]);
}

/// Of the entries two imports make for one key (a custom eliminator, a default instance, an alias, an ext theorem), a
/// module sees them in its import order, as Lean's import adds them, not in the order the build loaded them: the build
/// loads `Bivariate.CMvEquiv` (B) before `Data.Bytes.Bias` (A), which the module imports first, so B's come later.
#[test]
fn entries_follow_the_import_order() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/entries_order_base.lean")),
        ("CompPoly.Bivariate.CMvEquiv", include_str!("../fixtures/entries_order_b.lean")),
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/entries_order_a.lean")),
        ("CompPoly", include_str!("../fixtures/entries_import_order.lean")),
    ]);
}

/// Of the copies of a name two imports declare, a module's environment holds the one later in its import order, as
/// Lean's import replaces an earlier copy with a later one that subsumes it, not the one the build loaded later: the
/// build loads `CMvEquiv` before `Bias`, and the two importers import them in the two orders.
#[test]
fn repeated_names_follow_the_import_order() {
    check_project(&[
        ("CompPoly.Bivariate.CMvEquiv", include_str!("../fixtures/repeated_name_trivial.lean")),
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/repeated_name_sorry.lean")),
        ("CompPoly.Data.Option.Lemmas", include_str!("../fixtures/repeated_name_b_then_a.lean")),
        ("CompPoly", include_str!("../fixtures/repeated_name_a_then_b.lean")),
    ]);
}

/// Lean code's `importModules` is the environment of its imports alone: a constant of the importing module is neither
/// found nor listed there, its extensions have their initial states without `loadExts` and the imported ones with it,
/// and an import of the importing module itself is an error.
#[test]
fn import_modules_is_the_environment_of_its_imports() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/import_modules_env.lean"))]);
}

/// An attribute's handler that adds a declaration under `Elab.async := false` gets the kernel's refusal as an exception
/// at once, and the corrected declaration it adds next under the same name is the constant of the name, for importers
/// too.
#[test]
fn attribute_sees_the_kernel_refuse_its_declaration() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/retried_attribute_producer.lean")),
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/retried_attribute_consumer.lean")),
        ("CompPoly", include_str!("../fixtures/retried_attribute_import.lean")),
    ]);
}

/// Lean code that catches the kernel's refusal of declarations it adds under `Elab.async := false` goes on in an
/// environment that keeps their names, and the module builds; a corrected declaration it adds under a refused name in
/// the environment from before is the constant its importers see.
#[test]
fn caught_kernel_refusal_leaves_the_module_building() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/caught_kernel_refusal.lean")),
        ("CompPoly", include_str!("../fixtures/caught_kernel_refusal_use.lean")),
    ]);
}

/// A file that sets `Elab.async` itself runs Lean code outside the native elaborator's frames (its linters' tasks).
#[test]
fn file_setting_elab_async_builds() {
    check_project(&[("CompPoly", include_str!("../fixtures/elab_async_option.lean"))]);
}

/// Under `Elab.async` the messages of the steps Lean runs in tasks (a theorem's body, a definition's `addDecl`) follow
/// the command's own, attribute errors included; `#guard_msgs` checks the order.
#[test]
fn async_steps_report_after_their_command() {
    check_project(&[("CompPoly", include_str!("../fixtures/elab_async_snapshots.lean"))]);
}

#[test]
fn lazy_expression_constant_lasts_across_commands() {
    check_project(&[("CompPoly", include_str!("../fixtures/lazy_expr_constant_lasts.lean"))]);
}

/// A command elaborated by Lean code contributes its tasks after the enclosing command's messages.
#[test]
fn nested_command_returns_async_messages_to_lean() {
    check_project(&[("CompPoly", include_str!("../fixtures/nested_command_task_order.lean"))]);
}

/// A goal a task closes stays closed when Lean code runs a `MetaM` on a fresh metavariable context before or after
/// the task and then restores the task's state (`try?` with `exact?` indexing the module's constants).
#[test]
fn fresh_context_keeps_restorable_states() {
    check_project(&[("CompPoly", include_str!("../fixtures/fresh_context_restore.lean"))]);
}

/// A newer metavariable context Lean code still holds comes back whole after it restored an older one: around a task,
/// inside one, after `observing?`, after `withoutModifyingElabMetaStateWithInfo`, and back and forth between saved states.
#[test]
fn held_contexts_stay_restorable() {
    check_project(&[("CompPoly", include_str!("../fixtures/held_context_restore.lean"))]);
}

#[test]
fn a_tasks_metavariables_keep_their_identity_when_restored() {
    check_project(&[("CompPoly", include_str!("../fixtures/task_mvar_restore.lean"))]);
}

/// A section variable's instance of a universe-polymorphic class is closed in the local context Lean code checks a
/// term in with `Kernel.check`.
#[test]
fn section_instances_check_with_kernel() {
    check_project(&[("CompPoly", include_str!("../fixtures/section_instance_kernel_check.lean"))]);
}

#[test]
fn kernel_rejects_projection_indices_wider_than_u32() {
    check_project(&[("CompPoly", include_str!("../fixtures/wide_projection_index.lean"))]);
}

/// A fresh `MetaM` names its metavariables from its own context's counters, as stock's does (`#eval`, `run_meta`).
#[test]
fn fresh_contexts_name_metavariables_from_their_counters() {
    check_project(&[("CompPoly", include_str!("../fixtures/fresh_context_names.lean"))]);
}

/// Restoring a saved state brings back its pending synthetic metavariables when the metavariable context is unchanged
/// (`#eval`'s retry of a term in an unknown monad with `CommandElabM`).
#[test]
fn restored_states_bring_back_their_pending_metavariables() {
    check_project(&[("CompPoly", include_str!("../fixtures/restored_term_state.lean"))]);
}

/// The info trees of a command Lean code elaborates are read in their contexts' metavariable contexts once the
/// declaration has ended.
#[test]
fn frozen_info_trees_keep_their_contexts_assignments() {
    check_project(&[("CompPoly", include_str!("../fixtures/frozen_info_context.lean"))]);
}

/// The proof of an async theorem records the body and its binders under `AsyncBodyInfo`.
#[test]
fn async_proof_info() {
    check_project(&[("CompPoly", include_str!("../fixtures/async_proof_info.lean"))]);
}

/// Lean code keeps the states of sibling applications made from one restored state: each keeps its own assignments.
#[test]
fn sibling_branch_states_keep_their_assignments() {
    check_project(&[("CompPoly", include_str!("../fixtures/sibling_branch_states.lean"))]);
}

/// A frame's Lean and native records reach importers in the order they were made.
#[test]
fn frame_order_reaches_importers() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/frame_order_producer.lean")),
        ("CompPoly", include_str!("../fixtures/frame_order_importer.lean")),
    ]);
}

/// An `example`'s Lean attributes see `_example`: `to_additive` translates it.
#[test]
fn example_lean_attribute_sees_the_example() {
    check_project(&[("CompPoly", include_str!("../fixtures/example_lean_attribute.lean"))]);
}

/// A one-lane build's trace: the startup unit, a lane-startup unit for each module's process, then each module's stages
/// in its process, the importer's elaboration waiting for its import's restore from the artifact.
#[test]
fn one_lane_trace_orders_modules_by_imports() {
    let project = fixture(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/compiler_producer.lean")),
        ("CompPoly", include_str!("../fixtures/compiler_importer.lean")),
    ]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "1".into())]);
    assert_eq!(statuses(&out, &stderr), ["CompPoly.Bivariate.Bytes", "CompPoly"]);
    let units = trace(&out);
    assert_eq!(units[0]["unit"], "startup");
    assert!(units[0].get("perModule").is_none());
    assert!(units[0]["instructions"].as_u64().unwrap() > 0);
    let unit = |name: &str| units.iter().find(|u| u["unit"] == name).unwrap_or_else(|| panic!("{name}: {units:?}"));
    assert_eq!(unit("lane-startup")["perModule"], true);
    assert_eq!(unit("CompPoly.Bivariate.Bytes/elaborate")["after"], serde_json::json!(["startup"]));
    assert_eq!(unit("CompPoly/elaborate")["after"], serde_json::json!(["CompPoly.Bivariate.Bytes/restore"]));
    assert_eq!(unit("CompPoly/check")["after"], serde_json::json!(["CompPoly.Bivariate.Bytes/restore"]));
    assert_eq!(unit("CompPoly/write")["after"], serde_json::json!(["CompPoly/elaborate", "CompPoly/check", "CompPoly/compile"]));
    for module in ["CompPoly.Bivariate.Bytes", "CompPoly"] {
        assert!(unit(&format!("{module}/elaborate"))["instructions"].as_u64().unwrap() > 0);
        assert!(unit(&format!("{module}/check"))["instructions"].as_u64().unwrap() > 0);
        // Each unit also weighs its user and kernel cycles, the speed number's weight.
        assert!(unit(&format!("{module}/elaborate"))["cycles"].as_u64().unwrap() > 0);
        assert!(unit(&format!("{module}/check"))["cycles"].as_u64().unwrap() > 0);
    }
    let names: std::collections::HashSet<&str> = units.iter().filter_map(|u| u["unit"].as_str()).collect();
    for u in &units {
        for after in u["after"].as_array().into_iter().flatten() {
            assert!(names.contains(after.as_str().unwrap()), "{} waits on {after}, which the trace lacks: {units:?}", u["unit"]);
        }
    }
}

/// Two sibling modules declare the same constant, as Lean lets modules outside each other's import closures do (and
/// as realized constructions often are). Each lane builds one (`LEAP_TEST_LANE_BARRIER`), and the zygote restores both
/// for their importer: each restored module keeps its own copy, which its kernel view sees, rather than taking up its
/// sibling's, which it does not import.
#[test]
fn restored_module_keeps_its_own_copy_of_a_sibling_constant() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/checkpoint_duplicate_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/checkpoint_duplicate_b.lean")),
        ("CompPoly", include_str!("../fixtures/checkpoint_duplicate_importer.lean")),
    ]);
    let out = project.0.join("out");
    let barrier = project.0.join("barrier");
    std::fs::create_dir(&barrier).unwrap();
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into()), ("LEAP_TEST_LANE_BARRIER", barrier)]);
    assert!(!stderr.contains("checkpoint restore"), "{stderr}");
    let mut built = statuses(&out, &stderr);
    built.sort();
    assert_eq!(built, ["CompPoly", "CompPoly.Data.Bytes.Bias", "CompPoly.Data.Classes.LawfulBEq"]);
    let units = trace(&out);
    let mut restores: Vec<&str> = units.iter().filter_map(|u| u["unit"].as_str()).filter(|n| n.ends_with("/restore")).collect();
    restores.sort();
    assert_eq!(restores, ["CompPoly.Data.Bytes.Bias/restore", "CompPoly.Data.Classes.LawfulBEq/restore"], "{units:?}");
}

/// The stand-in tests stand stock's `CompPoly.Data.Classes.LawfulBEq` in: it imports only `Mathlib.Init`, which the
/// fixture's kernel base has.
/// A module that fails is stood in for by stock's version, whose artifact (origin stand-in) another lane restores
/// instead of installing stock's export again; its importer builds on it, measured on stand-ins.
#[test]
fn stand_in_restores_from_its_artifact() {
    let project = fixture_on_stock(&[
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/stand_in_failing.lean")),
        ("CompPoly", include_str!("../fixtures/stand_in_importer.lean")),
    ], &["CompPoly.Data.Classes.LawfulBEq"]);
    let checkpoints = project.0.join("checkpoints");
    std::fs::create_dir(&checkpoints).unwrap();
    let first = project.0.join("out1");
    run_build(&project, &first, "CompPoly.Data.Classes.LawfulBEq", &[("LEAP_BUILD_STRIPE", "1/2".into()), ("LEAP_BUILD_CHECKPOINTS", checkpoints.clone())]);
    let first_rows = rows(&first);
    assert_eq!(first_rows.len(), 1, "{first_rows:?}");
    assert_eq!(first_rows[0]["standIn"], true, "{first_rows:?}");
    let hash = leap_elab::artifact::of_hex(first_rows[0]["artifact"].as_str().unwrap()).unwrap();
    let artifact = leap_elab::artifact::Artifact::open(&checkpoints.join("artifacts"), &hash).unwrap();
    assert_eq!(artifact.header.origin, leap_elab::artifact::Origin::StandIn);
    let second = project.0.join("out0");
    let stderr = run_build(&project, &second, "CompPoly", &[("LEAP_BUILD_STRIPE", "0/2".into()), ("LEAP_BUILD_CHECKPOINTS", checkpoints)]);
    let rows = rows(&second);
    assert_eq!(rows.len(), 1, "the stand-in is restored, not installed again: {rows:?}\n{stderr}");
    assert_eq!(rows[0]["module"], "CompPoly");
    assert_eq!(rows[0]["status"], "built", "{rows:?}\n{stderr}");
    assert_eq!(rows[0]["onStandIns"], true);
    let restores: Vec<_> = trace(&second).into_iter().filter(|u| u["stage"] == "restore").collect();
    assert_eq!(restores.len(), 1, "{restores:?}");
    assert_eq!(restores[0]["module"], "CompPoly.Data.Classes.LawfulBEq");
}

/// A module that builds but differs from stock's is stood in for by stock's version: the row keeps that its own build
/// was incompatible, and its importer builds on imports equivalent to stock's.
#[test]
fn incompatible_module_is_stood_in() {
    let project = fixture_on_stock(&[
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/stand_in_incompatible.lean")),
        ("CompPoly", include_str!("../fixtures/stand_in_importer.lean")),
    ], &["CompPoly.Data.Classes.LawfulBEq"]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[]);
    let rows = rows(&out);
    let row = |m: &str| rows.iter().find(|r| r["module"] == m).unwrap_or_else(|| panic!("{m}: {rows:?}\n{stderr}"));
    let bias = row("CompPoly.Data.Classes.LawfulBEq");
    assert_eq!((&bias["status"], &bias["compatible"], &bias["standIn"]), (&"built".into(), &false.into(), &true.into()), "{bias}");
    let hash = leap_elab::artifact::of_hex(bias["artifact"].as_str().unwrap()).unwrap();
    let artifact = leap_elab::artifact::Artifact::open(&out.join("artifacts"), &hash).unwrap();
    assert_eq!(artifact.header.origin, leap_elab::artifact::Origin::StandIn);
    let root = row("CompPoly");
    assert_eq!((&root["status"], &root["onStandIns"]), (&"built".into(), &true.into()), "{root}");
    let imports = leap_elab::artifact::Artifact::open(&out.join("artifacts"), &leap_elab::artifact::of_hex(root["artifact"].as_str().unwrap()).unwrap()).unwrap();
    assert_eq!(imports.manifest().unwrap().iter().find(|i| i.module == "CompPoly.Data.Classes.LawfulBEq").map(|i| (i.hash, i.stand_in)), Some((hash, true)));
}

/// A project module that imports only Lean sees Lean's notations alone, as stock does, though modules of its project
/// import Mathlib.
#[test]
fn module_sees_only_its_imports_notations() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/lean_only_notation.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert_eq!(messages, include_str!("../fixtures/lean_only_notation.messages"));
}

/// A scoped syntax declared through nested Lean elaborators' `elabCommand` is registered once: its notation is not
/// ambiguous in its namespace or where that is opened.
#[test]
fn scoped_syntax_from_nested_lean_commands_is_registered_once() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/scoped_syntax_nested_lean_commands.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert_eq!(messages, include_str!("../fixtures/scoped_syntax_nested_lean_commands.messages"));
}

/// An import's initializer supplies the aliases used by native syntax elaboration and parsing.
#[test]
fn parser_aliases_registered_by_import_initializers() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/parser_alias_producer.lean")),
        ("CompPoly", include_str!("../fixtures/parser_alias_importer.lean")),
    ]);
}

/// A syntax command applies user attributes before its generated parser attribute registers the new category kind.
#[test]
fn syntax_user_attributes_precede_parser_registration() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/syntax_user_attribute_order.lean"))]);
}

/// A fixture imports any module of its pinned project's environment, aggregators such as `Lean` included.
#[test]
fn fixture_imports_lean() {
    let project = check_project(&[("AeneasMeta", include_str!("../fixtures/lean_import.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/AeneasMeta.messages")).unwrap();
    assert_eq!(messages, include_str!("../fixtures/lean_import.messages"));
}

/// A fixture importing a module its pinned environment does not have is refused before it builds.
#[test]
#[should_panic(expected = "fixture CompPoly imports Lean, which the pinned comppoly environment does not have")]
fn fixture_import_outside_its_environment_is_refused() {
    fixture(&[("CompPoly", include_str!("../fixtures/lean_import.lean"))]);
}

/// Lanes build the modules between them: one status row and one set of trace units per module, and a startup unit
/// charged per module. The importer's two imports wait for each other (`LEAP_TEST_LANE_BARRIER`), so each lane builds
/// one, and the zygote restores both before it forks the importer's process.
#[test]
fn lanes_build_each_module_once() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/lanes_split_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/lanes_split_b.lean")),
        ("CompPoly", include_str!("../fixtures/checkpoint_duplicate_importer.lean")),
    ]);
    let out = project.0.join("out");
    let barrier = project.0.join("barrier");
    std::fs::create_dir(&barrier).unwrap();
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into()), ("LEAP_TEST_LANE_BARRIER", barrier.clone())]);
    // The lanes are forked from the process that loaded the dependencies once. Each lane's log reaches the build's
    // whole: no line of one lane runs into another's.
    let loaded: Vec<&str> = stderr.lines().filter(|l| l.contains("dependencies loaded:")).collect();
    assert_eq!(loaded.len(), 1, "{stderr}");
    // A process per module.
    let built_lines: Vec<&str> = stderr.lines().filter(|l| l.contains("file build: ")).collect();
    assert_eq!(built_lines.len(), 3, "{stderr}");
    for line in built_lines {
        let rest = line.strip_prefix("file build: ").unwrap_or_else(|| panic!("an interleaved line: {line}"));
        assert!(rest.strip_suffix(" G instructions").is_some_and(|g| g.parse::<f64>().is_ok()), "{line}");
    }
    let mut built = statuses(&out, &stderr);
    built.sort();
    assert_eq!(built, ["CompPoly", "CompPoly.Data.Bytes.Bias", "CompPoly.Data.Classes.LawfulBEq"]);
    let units = trace(&out);
    // The shared load once, then a lane process's own setup, charged to every module.
    assert_eq!(units[0]["unit"], "startup");
    assert_eq!(units[0].get("perModule"), None);
    assert_eq!(units[1]["unit"], "lane-startup");
    assert_eq!(units[1]["perModule"], true);
    for module in ["CompPoly.Data.Bytes.Bias", "CompPoly.Data.Classes.LawfulBEq", "CompPoly"] {
        for stage in ["elaborate", "check", "compile", "write"] {
            let name = format!("{module}/{stage}");
            assert_eq!(units.iter().filter(|u| u["unit"] == name.as_str()).count(), 1, "{name}: {units:?}");
        }
    }
    // The importer waits for the zygote's restores of its imports.
    let importer = units.iter().find(|u| u["unit"] == "CompPoly/elaborate").expect("the importer's unit");
    let mut after: Vec<&str> = importer["after"].as_array().unwrap().iter().map(|a| a.as_str().unwrap()).collect();
    after.sort();
    assert_eq!(after, ["CompPoly.Data.Bytes.Bias/restore", "CompPoly.Data.Classes.LawfulBEq/restore"], "{units:?}");
    for module in ["CompPoly.Data.Bytes.Bias", "CompPoly.Data.Classes.LawfulBEq"] {
        let restore = units.iter().find(|u| u["unit"] == format!("{module}/restore").as_str()).unwrap_or_else(|| panic!("{module}: {units:?}"));
        assert_eq!(restore["resource"], "zygote");
    }
    // The merged trace weighs by cycles as well: every unit keeps its process's.
    assert!(units.iter().all(|u| u["cycles"].as_u64().is_some()), "{units:?}");
    assert!(out.join("CompPoly.bin").is_file());
    // Lanes import each other's modules from their artifacts. A sequential build elaborates every module in one
    // process, and each module's artifact is byte-identical either way.
    let sequential = project.0.join("sequential");
    let stderr = run_build(&project, &sequential, "CompPoly", &[]);
    assert_eq!(statuses(&sequential, &stderr).len(), 3);
    let hashes = artifacts(&out);
    assert_eq!(artifacts(&sequential), hashes);
    for (module, hash) in hashes {
        let path = PathBuf::from("artifacts").join(format!("{hash}.oleap"));
        assert_eq!(std::fs::read(sequential.join(&path)).unwrap(), std::fs::read(out.join(path)).unwrap(), "{module}");
    }
}

/// Lanes resuming from a checkpoint store build again, once each, a module whose checkpoint is not this build's (its
/// artifact is another build's) and its importer, whose manifest names that artifact, and restore the rest.
#[test]
fn lanes_rebuild_a_stale_checkpoint_once() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/lanes_split_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/lanes_split_b.lean")),
        ("CompPoly", include_str!("../fixtures/checkpoint_duplicate_importer.lean")),
    ]);
    let checkpoints = project.0.join("checkpoints");
    let vars = [("LEAP_BUILD_LANES", "2".into()), ("LEAP_BUILD_CHECKPOINTS", checkpoints.clone())];
    let first = project.0.join("first");
    run_build(&project, &first, "CompPoly", &vars);
    // The checkpoint of `Bias` names `LawfulBEq`'s artifact, as a store of a build of other inputs would have it.
    let rows: Vec<(std::path::PathBuf, serde_json::Value)> = std::fs::read_dir(&checkpoints).unwrap().flatten()
        .filter(|e| e.file_name().to_string_lossy().chars().all(|c| c.is_ascii_digit()))
        .map(|e| { let path = e.path().join("status.json"); let row = serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap(); (path, row) })
        .collect();
    let row = |m: &str| rows.iter().find(|(_, r)| r["module"] == m).unwrap_or_else(|| panic!("{m}: {rows:?}")).clone();
    let (bias_path, mut bias) = row("CompPoly.Data.Bytes.Bias");
    let own = bias["artifact"].clone();
    bias["artifact"] = row("CompPoly.Data.Classes.LawfulBEq").1["artifact"].clone();
    std::fs::write(&bias_path, format!("{bias}\n")).unwrap();
    let second = project.0.join("second");
    let stderr = run_build(&project, &second, "CompPoly", &vars);
    let built_lines: Vec<&str> = stderr.lines().filter(|l| l.contains("file build: ")).collect();
    assert_eq!(built_lines.len(), 2, "{stderr}");
    assert_eq!(stderr.lines().filter(|l| l.contains("withdrew 2 checkpoints")).count(), 1, "{stderr}");
    let mut built = statuses(&second, &stderr);
    built.sort();
    assert_eq!(built, ["CompPoly", "CompPoly.Data.Bytes.Bias", "CompPoly.Data.Classes.LawfulBEq"]);
    let republished: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(&bias_path).unwrap()).unwrap();
    assert_eq!(republished["artifact"], own, "{stderr}");
}

/// Lanes resuming from a checkpoint store build without what an earlier build's lanes learned there: a learned row
/// names a declaration at an address of that build's processes, which no process of this build maps.
#[test]
fn lanes_resuming_a_store_leave_an_earlier_builds_learned_files() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/lanes_split_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/lanes_split_b.lean")),
        ("CompPoly", include_str!("../fixtures/checkpoint_duplicate_importer.lean")),
    ]);
    let checkpoints = project.0.join("checkpoints");
    let vars = [("LEAP_BUILD_LANES", "2".into()), ("LEAP_BUILD_CHECKPOINTS", checkpoints.clone())];
    run_build(&project, &project.0.join("first"), "CompPoly.Data.Classes.LawfulBEq", &vars);
    // A row at an address in the zygote IR pack's range, past what this small build appends to it.
    let learned = checkpoints.join("learned");
    std::fs::create_dir_all(&learned).unwrap();
    let rows: (Vec<(Vec<u8>, usize, bool)>, Vec<(usize, u32)>) = (vec![(b"Nat.add".to_vec(), 0x5800_0008_b2b8, false)], Vec::new());
    std::fs::write(learned.join("CompPoly.Data.Bytes.Bias.bin"), bincode::serialize(&rows).unwrap()).unwrap();
    let second = project.0.join("second");
    let stderr = run_build(&project, &second, "CompPoly", &vars);
    let mut built = statuses(&second, &stderr);
    built.sort();
    assert_eq!(built, ["CompPoly", "CompPoly.Data.Bytes.Bias", "CompPoly.Data.Classes.LawfulBEq"], "{stderr}");
}

/// A lane that crashes in a module, after building another, replays without it: the module fails, and the build's
/// trace still has a unit for everything a unit waits on, the crashed lane's earlier module, the crashed module and the
/// importer it blocks included.
#[test]
fn lane_trace_keeps_its_units_across_a_crash() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/lanes_split_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/lanes_split_b.lean")),
        ("CompPoly.Data.Option.Lemmas", include_str!("../fixtures/lanes_crash_once.lean")),
        ("CompPoly", include_str!("../fixtures/lanes_crash_importer.lean")),
    ]);
    let out = project.0.join("out");
    let (barrier, crash) = (project.0.join("barrier"), project.0.join("crash"));
    std::fs::create_dir(&barrier).unwrap();
    std::fs::create_dir(&crash).unwrap();
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into()), ("LEAP_TEST_LANE_BARRIER", barrier),
        ("LEAP_TEST_CRASH_ONCE", crash.clone())]);
    assert!(crash.join("crashed").is_file(), "{stderr}");
    let rows = rows(&out);
    let crashed = rows.iter().find(|r| r["module"] == "CompPoly.Data.Option.Lemmas").expect("the crashed module's row");
    assert_eq!((&crashed["status"], &crashed["stage"]), (&serde_json::json!("failed"), &serde_json::json!("crash")), "{crashed}\n{stderr}");
    let units = trace(&out);
    let names: std::collections::HashSet<&str> = units.iter().map(|u| u["unit"].as_str().unwrap()).collect();
    for u in &units {
        for after in u["after"].as_array().into_iter().flatten() {
            assert!(names.contains(after.as_str().unwrap()), "{} waits on {after}, which the trace lacks: {units:?}", u["unit"]);
        }
    }
    for module in ["CompPoly.Data.Bytes.Bias", "CompPoly.Data.Classes.LawfulBEq", "CompPoly.Data.Option.Lemmas", "CompPoly"] {
        assert_eq!(units.iter().filter(|u| u["unit"] == format!("{module}/write").as_str()).count(), 1, "{module}: {units:?}");
    }
}

/// A lane that ends for good never stalls the build: lane 0 exits in the module it builds. Its supervisor publishes that
/// module as failed, releases its claims and marks it gone; the other lane builds the rest (the importer, blocked by the
/// failed module) and the build ends, failing.
#[test]
fn a_lane_that_ends_for_good_leaves_its_modules_to_the_others() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/lanes_split_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/lanes_split_b.lean")),
        ("CompPoly", include_str!("../fixtures/checkpoint_duplicate_importer.lean")),
    ]);
    let out = project.0.join("out");
    let barrier = project.0.join("barrier");
    std::fs::create_dir(&barrier).unwrap();
    let result = build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into()), ("LEAP_TEST_LANE_BARRIER", barrier),
        ("LEAP_TEST_LANE_EXIT", "1".into())]);
    let stderr = String::from_utf8_lossy(&result.stderr);
    assert_eq!(result.status.code(), Some(3), "{stderr}");
    assert!(stderr.contains("lane 0 ended for good with exit code 3"), "{stderr}");
    let rows = rows(&out);
    let row = |m: &str| rows.iter().find(|r| r["module"] == m).unwrap_or_else(|| panic!("{m}: {rows:?}\n{stderr}")).clone();
    let (a, b) = (row("CompPoly.Data.Bytes.Bias"), row("CompPoly.Data.Classes.LawfulBEq"));
    let [failed, built]: [&serde_json::Value; 2] = if a["status"] == "failed" { [&a, &b] } else { [&b, &a] };
    assert_eq!((&failed["status"], &failed["stage"]), (&"failed".into(), &"lane".into()), "{rows:?}");
    assert_eq!(built["status"], "built", "{rows:?}");
    assert_eq!(row("CompPoly")["status"], "blocked", "{rows:?}");
    let units = trace(&out);
    let names: std::collections::HashSet<&str> = units.iter().map(|u| u["unit"].as_str().unwrap()).collect();
    for u in &units {
        for after in u["after"].as_array().into_iter().flatten() {
            assert!(names.contains(after.as_str().unwrap()), "{} waits on {after}, which the trace lacks: {units:?}", u["unit"]);
        }
    }
}

#[test]
fn fixture_header_reads_imports_after_comments() {
    let (is_module, imports) = header("/- Copyright /- nested -/ -/\nmodule\nprelude\n\
        public /- import modifiers -/ meta import Lean.Elab.Command -- body follows\n\
        import all Lean.Meta\npublic section\n/-! import Ignored -/");
    assert!(is_module);
    let imports: Vec<_> = imports.iter().map(|i| (i.module.as_str(), i.exported, i.all, i.meta)).collect();
    assert_eq!(imports, [("Lean.Elab.Command", true, false, true), ("Lean.Meta", false, true, false)]);
}

/// Lean code reads an imported module's constants off its `ModuleData` (`constNames`), the module one of the
/// dependency set's artifacts.
#[test]
fn imported_module_data_lists_its_constants() {
    let project = check_project(&[("CompPoly", include_str!("../fixtures/imported_const_names.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    assert!(messages.contains("toPerm listed: true"), "{messages}");
}

/// Lean code that imports a module the current module does not see (`importModules`) reads that module's constants
/// off its `ModuleData`, the module one of the dependency set's artifacts: they are the module's whoever reads them.
#[test]
fn imported_module_data_is_the_modules_own() {
    let project = check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/import_root_unseen_middle.lean")),
        ("CompPoly", include_str!("../fixtures/import_root_unseen_root.lean")),
    ]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    assert!(messages.contains("toPerm listed: true true"), "{messages}");
}

/// Lean code that imports a build module the current module does not see (`importModules`) reads that module's
/// constants off its `ModuleData`: they are the module's whoever reads them, as for an artifact module.
#[test]
fn build_module_data_is_the_modules_own() {
    let project = check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/build_module_data_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/build_module_data_middle.lean")),
        ("CompPoly", include_str!("../fixtures/build_module_data_root.lean")),
    ]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    assert!(messages.contains("listed: true true"), "{messages}");
}

/// Lean code reads `Environment.const2ModIdx` as a map: its size, its keys and a lookup.
#[test]
fn const2modidx_reads_as_a_map() {
    check_project(&[("CompPoly", include_str!("../fixtures/const2modidx_keys.lean"))]);
}

/// A constant's `FunInfo` is the environment's, made in a fresh `Meta.Context` (`realizeValue`): the caller's
/// unfolding predicate does not hide a `Decidable` instance parameter behind `DecidableLT`.
#[test]
fn fun_info_of_a_constant_is_made_in_a_fresh_context() {
    check_project(&[("CompPoly", include_str!("../fixtures/fun_info_default_context.lean"))]);
}

/// A structure named `A.B` elaborates inside namespace `A` through its last attribute: `mk_iff` names its theorem
/// there.
#[test]
fn structure_attributes_run_in_its_namespace() {
    check_project(&[("CompPoly", include_str!("../fixtures/structure_namespace_attrs.lean"))]);
}

/// In the public scope a default instance of a privately imported module is not tried (`getDefaultInstances`).
#[test]
fn public_scope_skips_privately_imported_default_instances() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/default_instance_private_producer.lean")),
        ("CompPoly", include_str!("../fixtures/default_instance_private_consumer.lean")),
    ]);
}

/// A source with CRLF line endings parses as its LF form.
#[test]
fn crlf_sources_parse_as_lf() {
    check_project(&[("CompPoly", include_str!("../fixtures/crlf_source.lean"))]);
}

/// `Meta.check`'s application type mismatch prints in the local context it was thrown in.
#[test]
fn check_app_type_mismatch_in_its_context() {
    check_project(&[("CompPoly", include_str!("../fixtures/check_app_type_mismatch_context.lean"))]);
}

/// An eta argument for a left-out explicit parameter has a fresh name: a named argument's value refers to the outer
/// local of the parameter's name.
#[test]
fn eta_arguments_take_fresh_names() {
    check_project(&[("CompPoly", include_str!("../fixtures/eta_arg_fresh_name.lean"))]);
}

/// A match alternative's constraints are solved in the goal's local context, where its discriminants are.
#[test]
fn match_leaf_goal_context() {
    check_project(&[("CompPoly", include_str!("../fixtures/match_leaf_goal_context.lean"))]);
}

/// Lean code's `Kernel.check` runs the kernel on the term itself, and a refusal is the kernel's structured exception
/// (`Kernel.Exception.invalidProj` for an out-of-range projection), as `addDecl`'s is.
#[test]
fn kernel_check_exception() {
    check_project(&[("CompPoly", include_str!("../fixtures/kernel_check_exception.lean"))]);
}

/// `leap` as an install under `root` has it: `ROOT/bin/leap`, and a home whose user cache holds the toolchain set this
/// checkout's revision reads (and the host's native objects); with Lean's toolchains' `ELAN_HOME`.
fn leap_install(root: &std::path::Path) -> (PathBuf, PathBuf, PathBuf) {
    use std::{fs, os::unix::fs::symlink};
    let home = PathBuf::from(std::env::var_os("HOME").unwrap());
    let elan = std::env::var_os("ELAN_HOME").map_or_else(|| home.join(".elan"), PathBuf::from);
    let key_script = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../bench/remote/leapmeta-key.py");
    let key = Command::new("python3").args(["-B", key_script.to_str().unwrap(), "dir", "HEAD"]).output().unwrap();
    assert!(key.status.success(), "{}", String::from_utf8_lossy(&key.stderr));
    let set = scratch().join("deps/leap").join(String::from_utf8_lossy(&key.stdout).trim());
    assert!(set.join("modules.txt").is_file(), "{}", set.display());
    let leap = root.join("bin/leap");
    fs::create_dir(leap.parent().unwrap()).unwrap();
    symlink(env!("CARGO_BIN_EXE_leap-elab"), &leap).unwrap();
    let leap_home = root.join("home");
    let cache = leap_home.join(".cache/leap");
    fs::create_dir_all(cache.join("toolchains")).unwrap();
    symlink(set, cache.join("toolchains").join(env!("LEAN_ELAN"))).unwrap();
    symlink(home.join(".cache/leap/native"), cache.join("native")).unwrap();
    (leap, leap_home, elan)
}

/// Each lakefile elaborates with its own declarations, including Lake's generated `_package`.
#[test]
fn frontend_lakefiles_check_in_separate_environments() {
    use std::fs;
    let fixture = Project::temporary("lakefiles");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");

    for (name, bin) in [("stock", elan.join("toolchains").join(toolchain).join("bin/lake")), ("leap", leap)] {
        let workspace = root.join(name);
        fs::create_dir_all(workspace.join("dependency")).unwrap();
        for (path, source) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.lean", include_str!("../fixtures/frontend_lakefiles/lakefile.lean")),
            ("dependency/lakefile.lean", include_str!("../fixtures/frontend_lakefiles/dependency/lakefile.lean")),
            ("Root.lean", "import Dep\nexample : dependencyValue = 2 := rfl\n"),
            ("dependency/Dep.lean", "def dependencyValue : Nat := 2\n"),
        ] {
            fs::write(workspace.join(path), source).unwrap();
        }
        let mut command = Command::new(bin);
        if name == "leap" {
            command.env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache());
        }
        command.current_dir(&workspace).args(["build", "Root"]).env("LAKE_NO_CACHE", "1")
            .env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        let output = run_fixture_command(&mut command);
        assert!(output.status.success(), "{name}:\n{}\n{}", String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr));
    }
}

/// A workspace whose `lakefile.lean` declares a `script update` (colliding with a root-level helper name if
/// `LakeOptions.lean` were un-namespaced) resolves options both on the cold run that writes `lakefile.olean`
/// and on the warm run that reads the cached `lakefile.olean` back.
#[test]
fn lake_options_reads_cached_script_named_update() {
    let fixture = Project::temporary("lake_script_update");
    let root = &fixture.0;
    let (_leap, leap_home, elan) = leap_install(root);
    let workspace = root.join("ws");
    std::fs::create_dir_all(&workspace).unwrap();
    for (path, source) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("lakefile.lean", "import Lake\nopen Lake DSL\n\npackage testpkg\n\nscript update do\n  return 0\n\n@[default_target]\nlean_lib TestLib\n"),
        ("TestLib.lean", "def x : Nat := 1\n"),
    ] {
        std::fs::write(workspace.join(path), source).unwrap();
    }
    let run_once = |label: &str| {
        let _ = std::fs::remove_dir_all(leap_home.join(".cache/leap/options"));
        let mut command = Command::new(env!("CARGO_BIN_EXE_leap-elab"));
        command.current_dir(&workspace)
            .args(["lake-options", workspace.to_str().unwrap(), "TestLib"])
            .env("HOME", &leap_home)
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        let output = run_fixture_command(&mut command);
        assert!(
            output.status.success(),
            "{label}:\n{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        );
        let parsed: serde_json::Value = serde_json::from_slice(&output.stdout)
            .unwrap_or_else(|e| panic!("{label}: parse stdout JSON ({e}): {}", String::from_utf8_lossy(&output.stdout)));
        assert!(parsed.get("TestLib").is_some(), "{label}: missing TestLib in {parsed}");
    };
    run_once("cold (writes lakefile.olean)");
    let has_olean = std::fs::read_dir(workspace.join(".lake/config"))
        .into_iter().flatten().flatten()
        .any(|e| e.path().join("lakefile.olean").is_file());
    assert!(has_olean, "expected cold lake-options run to write a cached lakefile.olean");
    run_once("warm (reads cached lakefile.olean)");
}

#[test]
fn empty_environment_is_the_engines() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/empty_environment.lean"))]);
}

/// An import root of a running program may not import a module of the build its own module does not import: the
/// process building a module holds only its imports, so it has neither that module's constants nor its kernel section,
/// and `importModules` says so. Stock imports any module built before.
#[test]
fn an_import_root_refuses_a_build_module_its_module_does_not_import() {
    let files = [
        ("Aeneas", include_str!("../fixtures/root_build_module_producer.lean")),
        ("AeneasMeta", include_str!("../fixtures/root_build_module_consumer.lean")),
    ];
    let project = fixture(&files);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "AeneasMeta", &[]);
    let status = std::fs::read_to_string(out.join("status.jsonl")).unwrap_or_default();
    assert!(stderr.contains("importModules: Aeneas is not loaded in this process") || status.contains("importModules: Aeneas is not loaded in this process"),
        "{stderr}\n{status}");
}

/// An importer's `#print axioms` of a structure reads the axioms its module exported for it, which stock collects
/// walking the module's constants in its constant map's order: a structure first reached from its constructor's
/// type has none of its fields' axioms (`S9`, `S15` and `S27` of the fixture's).
#[test]
fn exported_axioms_in_stocks_walk_order() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/exported_axioms_order_a.lean")),
        ("CompPoly", include_str!("../fixtures/exported_axioms_order_root.lean")),
    ]);
}

/// `leap exe` runs a program that imports Lean and whose imports' initializers run a task before its `main` runs: the
/// task begins and ends with no elaborator.
#[test]
fn leap_exe_runs_a_program_whose_initializer_runs_a_task() {
    use std::fs;
    let fixture = Project::temporary("exe");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let workspace = root.join("workspace");
    fs::create_dir_all(&workspace).unwrap();
    for (path, source) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("lakefile.lean", "import Lake\nopen Lake DSL\n\npackage prog\n\nlean_lib Prog\n\nlean_exe prog where\n  root := `Main\n"),
        // `IO.Process.output` reads the child's output in a task it waits for, as Mathlib's `Cache.IO` does in one.
        ("Prog.lean", "initialize answer : Nat ← do\n  let out ← IO.Process.output { cmd := \"echo\", args := #[\"41\"] }\n  return out.stdout.trimAscii.toString.toNat!\n"),
        ("Main.lean", "import Lean\nimport Prog\n\ndef main : IO Unit :=\n  IO.println s!\"task said {answer + 1}\"\n"),
    ] {
        fs::write(workspace.join(path), source).unwrap();
    }
    let mut command = Command::new(leap);
    command.env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache())
        .current_dir(&workspace).args(["exe", "prog"]).env("LAKE_NO_CACHE", "1")
        .env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
    let output = run_fixture_command(&mut command);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(output.status.success() && stdout.contains("task said 42"), "{stdout}\n{}", String::from_utf8_lossy(&output.stderr));
}

/// A lanes build whose kernel worker restages after every module it installs (`LEAP_KERNEL_RESTAGE_BYTES`) builds
/// what a build that never restages builds, artifact for artifact: the importer's lane takes its kernel worker from a
/// worker that maps an image of its imports.
#[test]
fn a_restaged_kernel_worker_builds_what_one_that_never_restages_builds() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/lanes_split_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/lanes_split_b.lean")),
        ("CompPoly", include_str!("../fixtures/checkpoint_duplicate_importer.lean")),
    ]);
    let build = |name: &str, bytes: &str| {
        let out = project.0.join(name);
        let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into()), ("LEAP_KERNEL_RESTAGE_BYTES", bytes.into())]);
        assert_eq!(statuses(&out, &stderr).len(), 3);
        (out, stderr)
    };
    let (restaged, stderr) = build("restaged", "1");
    assert!(stderr.lines().any(|l| l.starts_with("kernel restage 1: ")), "{stderr}");
    assert!(!stderr.contains("skipped"), "{stderr}");
    let (unrestaged, stderr) = build("unrestaged", "18446744073709551615");
    assert!(!stderr.contains("kernel restage"), "{stderr}");
    let hashes = artifacts(&restaged);
    assert_eq!(artifacts(&unrestaged), hashes);
    for (module, hash) in hashes {
        let path = PathBuf::from("artifacts").join(format!("{hash}.oleap"));
        assert_eq!(std::fs::read(unrestaged.join(&path)).unwrap(), std::fs::read(restaged.join(path)).unwrap(), "{module}");
    }
}

/// Restoring a module artifact in a lanes build keeps imported theorem proofs lazy (`K_THM_VAL`) and
/// materializes the exact proof expression when Lean meta code projects `TheoremVal.value`.
#[test]
fn restored_artifact_materializes_lazy_theorem_proof_on_value_projection() {
    let producer = "\
theorem lazy_proof_thm (a b : Nat) (h : a = b) : b = a := Eq.symm h
";
    let consumer = "\
import CompPoly.Data.Bytes.Bias
import Lean.Elab.Command

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let some (.thmInfo val) := env.find? `lazy_proof_thm
    | throwError \"missing lazy_proof_thm\"
  unless val.levelParams.isEmpty do
    throwError \"unexpected levelParams\"
  -- Projecting `val.value` forces the lazy `K_THM_VAL` handle to decode the proof from the mapped `.oleap`.
  let proof := val.value
  let mut hasSymm := false
  for c in proof.getUsedConstants do
    if c == ``Eq.symm then hasSymm := true
  unless hasSymm do
    throwError \"materialized theorem proof missing Eq.symm: {proof}\"
  -- Add a renamed theorem using the materialized proof so the kernel also checks it.
  liftCoreM <| addDecl <| .thmDecl {
    name := `lazy_proof_thm_copy
    levelParams := val.levelParams
    type := val.type
    value := proof
  }

example (x y : Nat) (h : x = y) : y = x := lazy_proof_thm_copy x y h
";
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", producer),
        ("CompPoly", consumer),
    ]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into())]);
    assert_eq!(statuses(&out, &stderr).len(), 2, "{stderr}");
}

/// A module sees the initializers of its import closure alone. In one lane, a module built after a sibling it does not
/// import sees neither the option the sibling registers nor what the dependency modules the sibling imports register
/// (a parser alias, an option, a simp set), and their importer sees them.
#[test]
fn a_sibling_module_s_initializers_do_not_leak() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/initializers_sibling_a.lean")),
        ("CompPoly.Bivariate.CMvEquiv", include_str!("../fixtures/initializers_sibling_b.lean")),
        ("CompPoly", include_str!("../fixtures/initializers_sibling_c.lean")),
    ]);
}

/// The build's kernel process killed mid-build (a module's `#eval` kills it once): the zygote starts another from its
/// sources, the lanes that lost their sessions build their modules again, and every module builds.
#[test]
fn a_killed_kernel_process_costs_no_module() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/lanes_split_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/lanes_split_b.lean")),
        ("CompPoly.Data.Option.Lemmas", include_str!("../fixtures/kernel_host_killed_once.lean")),
        ("CompPoly", include_str!("../fixtures/lanes_crash_importer.lean")),
    ]);
    let out = project.0.join("out");
    let killed = project.0.join("killed");
    std::fs::create_dir(&killed).unwrap();
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into()), ("LEAP_TEST_KILL_KERNEL_ONCE", killed.clone())]);
    assert!(killed.join("killed").is_file(), "{stderr}");
    assert!(stderr.contains("starting one from its sources"), "{stderr}");
    let rows = rows(&out);
    assert_eq!(rows.len(), 4, "{rows:?}\n{stderr}");
    for row in &rows {
        assert_eq!(row["status"], "built", "{row}\n{stderr}");
    }
}

/// Lean metaprograms query string literals in the imported String environment.
#[test]
fn kernel_queries_accept_string_literals() {
    check_project(&[("CompPoly", include_str!("../fixtures/kernel_query_string.lean"))]);
}

#[test]
fn kernel_queries_follow_the_checked_environment() {
    check_project(&[("CompPoly", include_str!("../fixtures/checked_query_environment.lean"))]);
}

#[test]
fn staged_kernel_queries_use_the_declarations_budget() {
    check_project(&[("CompPoly", include_str!("../fixtures/staged_query.lean"))]);
}

#[test]
fn pending_auxiliary_times_out_before_publication() {
    let source = concat!(include_str!("../fixtures/staged_query.lean"), r#"
theorem pendingLow : True := by stageQuery 100 deferred

run_meta do
  let env ← getEnv
  let _ ← getConstInfo `pendingLow.auxiliary
  if (env.toKernelEnv.find? `pendingLow.auxiliary).isSome || (Kernel.check env {} (mkConst `pendingLow.auxiliary)).isOk then
    throwError "published exhausted auxiliary"
"#);
    let module = "CompPoly.Data.Classes.LawfulBEq";
    let project = fixture_on_stock(&[(module, source)], &[module]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, module, &[]);
    let messages = std::fs::read_to_string(out.join(format!("{module}.messages"))).unwrap_or_default();
    assert_eq!(messages.matches("error:").count(), 1, "{messages}\n{stderr}");
    assert!(messages.contains("error: (kernel) deterministic timeout"), "{messages}\n{stderr}");
}

#[test]
fn fallback_spends_only_the_remaining_declaration_budget() {
    check_project(&[("CompPoly", include_str!("../fixtures/recovery_remainder.lean"))]);
}

#[test]
fn async_recovery_preserves_the_original_refusal() {
    let source = concat!(include_str!("../fixtures/recovery_remainder.lean"), r#"
run_meta do
  let eq ← mkEq (mkApp (mkConst ``remainderCountdown) (mkNatLit 3000)) (mkNatLit 0)
  let ty := mkApp (mkLambda `h .default eq (mkConst ``False)) (← mkEqRefl (mkNatLit 0))
  withOptions (fun o => Elab.async.set (maxHeartbeats.set o 60) true) do
    addDecl (.thmDecl { name := `deferredMismatch, levelParams := [], type := ty, value := mkConst ``True.intro })
  let _ ← getConstInfo `deferredMismatch
  let env ← getEnv
  if (env.toKernelEnv.find? `deferredMismatch).isSome || (Kernel.check env {} (mkConst `deferredMismatch)).isOk then
    throwError "exhausted fallback installed a declaration"
"#);
    let module = "CompPoly.Data.Classes.LawfulBEq";
    let project = fixture_on_stock(&[(module, source)], &[module]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, module, &[]);
    let messages = std::fs::read_to_string(out.join(format!("{module}.messages"))).unwrap_or_default();
    assert_eq!(messages.matches("error:").count(), 1, "{messages}\n{stderr}");
    assert!(messages.contains("(kernel) declaration type mismatch, 'deferredMismatch'"), "{messages}\n{stderr}");
}
