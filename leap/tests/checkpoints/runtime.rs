#[test]
fn wide_naturals_do_not_alias_expression_indices_or_parameter_counts() {
    check_project(&[("CompPoly", include_str!("../fixtures/wide_meta_nat.lean"))]);
}

#[test]
fn native_simp_preserves_callback_import_dependencies() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_callback_import_dependencies.lean"))]);
}

#[test]
fn runtime_pointer_sharing_references_floats_and_eval_errors() {
    for (module, source) in [
        ("CompPoly", include_str!("../fixtures/runtime_sharecommon_state.lean")),
        ("Aeneas", include_str!("../fixtures/runtime_sharecommon_mpz.lean")),
        ("CompPoly", include_str!("../fixtures/runtime_st_ref_identity.lean")),
        ("CompPoly", include_str!("../fixtures/runtime_float_nan_bits.lean")),
        ("Aeneas", include_str!("../fixtures/runtime_eval_const_sorry.lean")),
    ] {
        check_project(&[(module, source)]);
    }
}

/// `#eval` of a command action elaborating the commands it generates runs them in the environment it restored, and
/// the next `#eval` adds its own `_eval`.
#[test]
fn evaluated_command_actions_elaborate_in_the_restored_environment() {
    check_project(&[("CompPoly", include_str!("../fixtures/eval_generated_commands.lean"))]);
}

/// A forwarded declaration gives the module an epoch of its own before `include_str` evaluates a path in a
/// temporary environment.
#[test]
fn evaluated_file_paths_discard_their_records() {
    let modules = extra_mod_use_modules(include_str!("../fixtures/extra_mod_uses_include_str.lean"));
    assert!(!modules.iter().any(|module| module == "Init.System.FilePath"), "{modules:?}");
}

/// Proofs and definitions that run within about 15% of the heartbeats stock spends on them, the first of the module
/// to read the simp, grind and instance extensions among them.
#[test]
fn heartbeats_stay_within_stock_limits() {
    check_project(&[("CompPoly", include_str!("../fixtures/near_heartbeat_limit.lean"))]);
}

/// Attribute expansion and generated equations accept Lean's unbounded recursion-depth option.
#[test]
fn unbounded_recursion_depth_in_attributes() {
    check_project(&[("CompPoly", include_str!("../fixtures/unbounded_rec_depth_attributes.lean"))]);
}

/// Lean code that adds an extension entry and then runs native work adding another to the same extension, in one
/// frame, leaves both in the module, each once: an instance, a class and a matcher.
#[test]
fn frame_keeps_lean_and_native_records() {
    check_project(&[("CompPoly", include_str!("../fixtures/frame_mixed_records.lean"))]);
}

/// `#eval`'s Lean `elabTermForEval` reports the metavariables the native term elaborator left, with their argument
/// names, through the term state's error registry.
#[test]
fn eval_reports_unassigned_mvars() {
    check_project(&[("CompPoly", include_str!("../fixtures/eval_mvar_errors.lean"))]);
}

/// Lean code goes on after native work that dropped an alternative in which Lean code added a declaration.
#[test]
fn lean_code_goes_on_after_native_backtracking_drops_its_declarations() {
    check_project(&[("CompPoly", include_str!("../fixtures/epoch_restored_branch.lean"))]);
}

#[test]
fn declarations_compile_in_their_own_module() {
    let project = check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/compiler_producer.lean")),
        ("CompPoly", include_str!("../fixtures/compiler_importer.lean")),
    ]);
    let producer = ir_names(&project, "CompPoly.Bivariate.Bytes");
    let importer = ir_names(&project, "CompPoly");
    for name in ["compilerFixtureProducer", "compilerFixtureDirect", "compilerFixtureUnused"] {
        assert!(producer.iter().any(|n| n == name), "{name}: {producer:?}");
    }
    for name in ["compilerFixtureImporter", "compilerFixtureLocal", "compilerFixtureEvaluated", "compilerFixtureUnusedLean"] {
        assert!(importer.iter().any(|n| n == name), "{name}: {importer:?}");
    }
    assert!(!importer.iter().any(|name| name.starts_with("compilerFixtureProducer") || name.starts_with("compilerFixtureDirect")), "{importer:?}");
}

/// The formatter and parenthesizer the parser attribute hooks generate for a parser compile with the `where` helper
/// they call.
#[test]
fn parser_hooks_where_helper_compiles() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/parser_hooks_where_helper.lean"))]);
}

/// A module's initializers run from its IR when its importer imports only its IR: here the ref of a `meta section`
/// reached through a private import of a `meta import`ed module (Aesop's of Batteries' unreachable-tactic linter), which a
/// `meta initialize` of another import writes. Each lane imports the others' modules from their artifacts, so the
/// importer's lane runs the ref's initializer only as the importer's own imports reach it.
#[test]
fn initializers_of_imports_with_ir_alone_run_in_every_lane() {
    let project = fixture(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/meta_init_ref.lean")),
        ("CompPoly.Bivariate.CMvEquiv", include_str!("../fixtures/meta_init_private_import.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan", include_str!("../fixtures/meta_init_meta_import.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan.Interpolation", include_str!("../fixtures/meta_init_writer.lean")),
        ("CompPoly", include_str!("../fixtures/meta_init_importer.lean")),
    ]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "5".into())]);
    assert_eq!(statuses(&out, &stderr).len(), 5, "{stderr}");
}

/// A definition's compiler errors are logged at its declaration name, where Lean compiles it.
#[test]
fn compile_errors_at_the_declaration_reference() {
    check_project(&[("CompPoly", include_str!("../fixtures/compile_error_reference.lean"))]);
}

/// `interpreter.prefer_native` is a known option.
#[test]
fn interpreter_prefer_native_is_an_option() {
    check_project(&[("CompPoly", include_str!("../fixtures/interpreter_prefer_native_option.lean"))]);
}

/// `#guard_msgs` around an `#eval` that derives the instance it needs restores the scope state the deriving added.
#[test]
fn guard_msgs_eval_deriving() {
    check_project(&[("CompPoly", include_str!("../fixtures/guard_msgs_eval_deriving.lean"))]);
}

/// `#eval` of a term with `let rec`s: Lean code's `elabTerm` runs the native `let rec` elaborator, which registers
/// them in Lean code's term state for its `elabMutualDef` to lift.
#[test]
fn eval_let_rec() {
    check_project(&[("CompPoly", include_str!("../fixtures/eval_let_rec.lean"))]);
}

/// A discrimination key names its constant so that the name reads back, a name with macro scopes and a digit-only
/// component included: its instances are found.
#[test]
fn key_names_read_back() {
    check_project(&[("Aeneas", include_str!("../fixtures/key_name_escapes.lean"))]);
}

/// A native operation Lean code calls traces in Lean code's trace options, before Lean code's next own trace node.
#[test]
fn native_call_traces() {
    check_project(&[("Aeneas", include_str!("../fixtures/native_call_traces.lean"))]);
}

#[test]
fn native_binding_uses_the_core_name_generator() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/native_binding_mvar_names.lean"))]);
}

/// The code Lean compiles does not depend on the Lean runs before it in the module: code whose compilation follows the
/// hashes of the compiler's free variables compiles to the same IR after one, two or three extra runs.
#[test]
fn compiled_code_is_independent_of_earlier_runs() {
    let source = include_str!("../fixtures/join_point_context.lean");
    let (header, rest) = source.split_once('\n').unwrap();
    let ir = |runs: usize| {
        let project = check_project(&[("AeneasMeta", &format!("{header}\n{}{rest}", "run_cmd pure ()\n".repeat(runs)))]);
        ir_decls(&project, "AeneasMeta", |d| (d.field(0).downcast::<lean_rt::views::Name>().unwrap().to_string(), object_text(d)))
    };
    let plain = ir(0);
    assert!(plain.iter().any(|(n, _)| n == "postDefaultCopy"), "{plain:?}");
    for runs in 1..=3 {
        assert_eq!(ir(runs), plain, "after {runs} extra runs");
    }
}

/// Each command Lean code elaborates (`elabCommand`) runs its steps on a heartbeat budget of their own, as
/// `Command.liftCoreM` starts one: many small generated declarations within one command stay within `maxHeartbeats`.
#[test]
fn nested_commands_have_their_own_heartbeat_budget() {
    check_project(&[("CompPoly", include_str!("../fixtures/nested_command_heartbeats.lean"))]);
}

/// The zygote computes only the constants a module's process computed: a closed term of a function the process only
/// prepared (`pick`'s `loop ()`, which never terminates) stays uncomputed, as Lean's interpreter computes a constant at
/// its first use.
#[test]
fn zygote_leaves_constants_no_process_computed() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/uncomputed_constant_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/uncomputed_constant_b.lean")),
        ("CompPoly.Multilinear.Unique", include_str!("../fixtures/uncomputed_constant_c.lean")),
        ("CompPoly", include_str!("../fixtures/uncomputed_constant_root.lean")),
    ]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into())]);
    assert_eq!(statuses(&out, &stderr).len(), 4, "{stderr}");
}

/// Closing a kernel worker's stdin at a request boundary (e.g. when a `--run-main` program exits)
/// ends the worker quietly without writing `kernel worker read: io error: failed to fill whole buffer`
/// to stderr.
#[test]
fn kernel_worker_clean_eof_produces_no_stderr() {
    use std::io::Read;
    use std::process::Stdio;

    let bin = env!("CARGO_BIN_EXE_leap-elab");
    for i in 0..40 {
        let mut child = Command::new(bin)
            .arg("kernel-worker")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn kernel-worker");
        let stdin = child.stdin.take().unwrap();
        let mut stdout = child.stdout.take().unwrap();
        // Wait for the worker's startup ready response so it is blocked reading its first request.
        let mut header = [0u8; 4];
        stdout.read_exact(&mut header).expect("worker ready response");
        // Drop stdin abruptly without sending `Quit`, simulating process exit.
        drop(stdin);
        let output = child.wait_with_output().expect("wait kernel-worker");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "iter {i}: status={:?} stderr={stderr}", output.status);
        assert!(stderr.is_empty(), "iter {i}: unexpected worker stderr: {stderr}");
    }
}

/// A `--run-main` program that opens an import root (`mkEmptyEnvironment`, as `docparse/run_test.lean`
/// does) shuts down its root kernel cleanly and never leaks kernel-worker diagnostics into `M.run`.
#[test]
fn run_main_import_root_clean_exit_repeated() {
    let source = r#"import Lean
open Lean

def main : List String → IO UInt32
  | ["exit"] => do
    let env ← mkEmptyEnvironment
    let ctx : Core.Context := { fileName := "<empty>", fileMap := default }
    let _ ← (addDecl (.axiomDecl { name := `leapP, levelParams := [], type := .sort 0, isUnsafe := false })).toIO ctx { env }
    IO.print "All input consumed."
    IO.Process.exit 0
  | _ => do
    let env ← mkEmptyEnvironment
    let ctx : Core.Context := { fileName := "<empty>", fileMap := default }
    let _ ← (addDecl (.axiomDecl { name := `leapP, levelParams := [], type := .sort 0, isUnsafe := false })).toIO ctx { env }
    IO.print "All input consumed."
    return 0
"#;
    let project = fixture(&[("AeneasMeta", source)]);
    let scratch = scratch();
    let lean_path = project.lean_path(&scratch);
    let bin = env!("CARGO_BIN_EXE_leap-elab");

    for (i, arg) in (0..12).map(|i| (i, if i % 2 == 0 { "normal" } else { "exit" })) {
        let out = project.0.join(format!("out-{i}"));
        let mut command = Command::new(bin);
        command
            .arg("build")
            .arg(&project.0)
            .arg(scratch.join(format!("deps/{}", project.1)))
            .arg(project.0.join("export"))
            .arg(project.0.join("meta"))
            .arg(project.0.join("parse.jsonl"))
            .arg(&out)
            .arg("AeneasMeta")
            .arg("--run-main")
            .arg(arg)
            .env("LEAP_LEAN_PATH", &lean_path)
            .env("LEAP_TOOLCHAIN", toolchain_set())
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LEAP_BUILD_LANES", "1");
        let output = run_fixture_command(&mut command);
        assert!(
            output.status.success(),
            "iter {i} ({arg}): build failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let run_out = std::fs::read_to_string(out.join("AeneasMeta.run")).expect("AeneasMeta.run");
        let run_exit = std::fs::read_to_string(out.join("AeneasMeta.run-exit")).expect("AeneasMeta.run-exit");
        assert_eq!(run_exit.trim(), "0", "iter {i} ({arg}): exit={run_exit}");
        assert_eq!(run_out, "All input consumed.", "iter {i} ({arg}): output={run_out:?}");
    }
}

/// Non-reducing `whnf` on stuck projections charges stock's light cost rather than a reducing step's, so `isDefEq` on
/// deep `PProdN.proj` chains stays within stock's heartbeat budget.
#[test]
fn non_reducing_whnf_stays_within_stock_heartbeats() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/deep_proj_whnf_heartbeats.lean"))]);
}

/// A build's lanes hand the code they prepared to the zygote, which writes the prepared-code store at the build's end:
/// a lane build with the interpreter alone leaves the store holding code.
#[test]
fn a_lane_build_s_prepared_code_reaches_the_store() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/uncomputed_constant_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/uncomputed_constant_b.lean")),
        ("CompPoly.Multilinear.Unique", include_str!("../fixtures/uncomputed_constant_c.lean")),
        ("CompPoly", include_str!("../fixtures/uncomputed_constant_root.lean")),
    ]);
    let (out, home) = (project.0.join("out"), project.0.join("home"));
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into()), ("LEAP_NATIVE", "off".into()), ("HOME", home.clone())]);
    assert_eq!(statuses(&out, &stderr).len(), 4, "{stderr}");
    let store = home.join(".cache/leap/prepared");
    let bytes: u64 = std::fs::read_dir(&store).unwrap_or_else(|e| panic!("{}: {e}\n{stderr}", store.display()))
        .map(|f| f.unwrap().metadata().unwrap().len()).sum();
    assert!(bytes > 0, "an empty prepared-code store\n{stderr}");
}

/// Imported definition and theorem lazy value roots keep their pointer identity across `Expr.app`, `getAppFn`,
/// `find?`, and `grind`'s alpha-sharing pass.
#[test]
fn lazy_value_roots_preserve_identity_across_app_spine_and_grind() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/lazy_value_identity_producer.lean")),
        ("CompPoly", include_str!("../fixtures/lazy_value_identity_consumer.lean")),
    ]);
}

/// A typeclass loop whose goals nest a type deeper at each step stops at `synthInstance.maxHeartbeats` with Lean's
/// error, its search within a bounded memory: each step's work, keys and restores cost what the step does, not the
/// depth reached.
#[test]
fn a_typeclass_loop_stops_at_its_budget_in_bounded_memory() {
    let module = "CompPoly.Data.Classes.LawfulBEq";
    let project = fixture_on_stock(&[(module, include_str!("../fixtures/typeclass_loop_stops_at_its_budget.lean"))], &[module]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, module, &[]);
    let messages = std::fs::read_to_string(out.join(format!("{module}.messages"))).unwrap_or_default();
    assert!(messages.contains("(deterministic) timeout at `typeclass`, maximum number of heartbeats (20000) has been reached"),
        "{messages}\n{stderr}");
    let row = rows(&out).into_iter().find(|r| r["module"] == module).unwrap_or_else(|| panic!("no status row\n{stderr}"));
    let peak = row["memory"]["peakPrivate"].as_u64().unwrap_or_else(|| panic!("no peak memory: {row}"));
    assert!(peak < 1 << 30, "peak private memory {peak} bytes\n{row}");
}

#[test]
fn compiler_types_follow_the_saved_environment() {
    check_project(&[("CompPoly", include_str!("../fixtures/compiler_base_type_restore.lean"))]);
}

#[test]
fn lowering_inlines_a_matcher_lean_code_registers() {
    check_project(&[("CompPoly", include_str!("../fixtures/compiler_lean_matcher.lean"))]);
}

/// Recursive calls' syntax in expression metadata shares the module's source text across conversions between native
/// and Lean expressions: a recursive clique in a module of 16 MiB takes far less memory at its build's peak than a copy of
/// the text per recursive call.
#[test]
fn recursive_calls_share_the_module_text() {
    let source = format!("{}\n/-{}-/\n", include_str!("../fixtures/rec_app_long_source.lean"), " ".repeat(16 << 20));
    let project = check_project(&[("CompPoly", &source)]);
    let memory = &rows(&project.0.join("out"))[0]["memory"];
    let peak = memory["peakPrivate"].as_u64().unwrap() - memory["before"]["private"].as_u64().unwrap();
    assert!(peak < 256 << 20, "the module's build took {} MiB more at its peak", peak >> 20);
}

/// Lean code's terms keep meaning what their metavariables name across restores of the metavariable context, which
/// retire, undo and declare again expression and universe metavariables, with native terms inside them too.
#[test]
fn held_terms_follow_restored_metavariable_contexts() {
    check_project(&[("CompPoly", include_str!("../fixtures/conversion_memo_restore.lean"))]);
}

/// A scoped declaration budget reaches the kernel and expires before the next theorem.
#[test]
fn native_declaration_limits_follow_the_scope() {
    let module = "CompPoly.Data.Classes.LawfulBEq";
    let project = fixture_on_stock(&[(module, include_str!("../fixtures/native_declaration_limits.lean"))], &[module]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, module, &[]);
    let messages = std::fs::read_to_string(out.join(format!("{module}.messages"))).unwrap_or_default();
    assert!(messages.contains("17:8-17:15: error: (kernel) deterministic timeout"), "{messages}\n{stderr}");
    for line in ["37:", "38:"] {
        assert!(messages.lines().any(|m| m.starts_with(line) && m.ends_with("error: (kernel) deterministic timeout")), "{messages}");
    }
    assert_eq!(messages.matches("error:").count(), 3, "{messages}");
}

/// A module whose kernel refusal has its Lean diagnostic suppressed (`Lean.logAt` drops messages containing synthetic
/// `sorryAx`) must still fail `leap build` (non-zero exit) with no artifact written, on both async and sync `addDecl` paths.
#[test]
fn suppressed_kernel_refusal_fails_build_without_artifact() {
    use std::fs;
    let base_src = include_str!("../fixtures/suppressed_kernel_refusal_fails_build.lean");
    let sync_src = base_src.replacen(
        "open Lean Elab Command in",
        "set_option Elab.async false in\nopen Lean Elab Command in",
        1,
    );
    let lakefile = "import Lake\nopen Lake DSL\n\npackage suppressed\n\n@[default_target]\nlean_lib Bad\n";
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    for (label, src) in [("async", base_src.to_owned()), ("sync", sync_src)] {
        let fixture = Project::temporary("suppressed-kernel-refusal");
        let root = &fixture.0;
        let (leap, leap_home, elan) = leap_install(root);
        let ws = root.join(format!("ws-{label}"));
        fs::create_dir_all(&ws).unwrap();
        fs::write(ws.join("lean-toolchain"), toolchain).unwrap();
        fs::write(ws.join("lakefile.lean"), lakefile).unwrap();
        fs::write(ws.join("Bad.lean"), &src).unwrap();

        let mut command = Command::new(&leap);
        command
            .env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_BUILD_LANES", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .current_dir(&ws)
            .args(["build"]);
        let output = run_fixture_command(&mut command);
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{label}: leap build must fail (non-zero exit)\nstdout:\n{stdout}\nstderr:\n{stderr}");
        assert!(!ws.join(".lake/build/lib/lean/Bad.olean").exists(), "{label}: .olean must not be written");
        assert!(stdout.contains("error: build failed"), "{label}: expected build failure summary:\nstdout:\n{stdout}\nstderr:\n{stderr}");

        // Verify no user-cache entry for `Bad` and no build output artifact was published.
        let user_index = leap_home.join(".cache/leap/index");
        for entry in fs::read_dir(&user_index).into_iter().flatten().filter_map(Result::ok) {
            let text = fs::read_to_string(entry.path()).unwrap_or_default();
            assert!(!text.contains("\"Bad\""), "{label}: Bad must not be cached in user cache ({}): {text}", entry.path().display());
        }

        let leap_dir = ws.join(".lake/leap");
        let mut status_row = None;
        for entry in fs::read_dir(&leap_dir).unwrap().filter_map(Result::ok) {
            let status_path = entry.path().join("status.jsonl");
            if status_path.is_file() {
                let messages = fs::read_to_string(entry.path().join("Bad.messages")).unwrap_or_default();
                assert!(!messages.contains("error:"), "{label}: expected suppressed diagnostic in Bad.messages: {messages}");
                let artifacts_dir = entry.path().join("artifacts");
                let written_artifacts = fs::read_dir(&artifacts_dir)
                    .into_iter()
                    .flatten()
                    .filter_map(Result::ok)
                    .count();
                assert_eq!(written_artifacts, 0, "{label}: no artifact file should be written in {}", artifacts_dir.display());
                status_row = rows(&entry.path()).into_iter().find(|r| r["module"] == "Bad");
            }
        }
        let row = status_row.unwrap_or_else(|| panic!("{label}: no status.jsonl row for Bad\nstdout:\n{stdout}\nstderr:\n{stderr}"));
        assert_eq!(row["status"], "failed", "{label}: expected failed status, got {row}");
        assert!(row.get("artifact").is_none() || row["artifact"].is_null(), "{label}: artifact must not be published: {row}");
        let reason = row["reason"].as_str().unwrap_or("");
        assert!(
            reason.contains("badSuppressedKernelRefusal") || reason.contains("type mismatch") || reason.contains("value does not have the declared type"),
            "{label}: unexpected failure reason: {row}"
        );
    }
}

/// A module whose kernel refusal is suppressed by caller-set `suppressElabErrors` (`withReader`) must still
/// fail `leap build` (non-zero exit) with no artifact written, on both async and sync `addDecl` paths, while
/// leaving the module's diagnostic messages empty (matching stock's suppressed message output).
#[test]
fn caller_suppressed_kernel_refusal_fails_build_without_artifact() {
    use std::fs;
    let async_src = r##"import Lean
open Lean Elab Command

elab "#add_bad" : command => do
  let d := Declaration.thmDecl {
    name := `suppressedRefusal
    levelParams := []
    type := mkConst ``False
    value := mkConst ``True.intro
  }
  liftCoreM <| addDecl d

elab "#wrap_bad" : command => do
  withReader (fun ctx => { ctx with suppressElabErrors := true }) do
    elabCommand (← `(#add_bad))

#wrap_bad
"##;
    let sync_src = async_src.replace("\n#wrap_bad\n", "\nset_option Elab.async false in\n#wrap_bad\n");
    let use_src = "import Bad\n#print axioms suppressedRefusal\n";
    let lakefile = "import Lake\nopen Lake DSL\n\npackage caller_suppressed\n\n@[default_target]\nlean_lib Bad\n\n@[default_target]\nlean_lib Use\n";
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    for (label, src) in [("async", async_src.to_owned()), ("sync", sync_src)] {
        let fixture = Project::temporary("caller-suppressed-refusal");
        let root = &fixture.0;
        let (leap, leap_home, elan) = leap_install(root);
        let ws = root.join(format!("ws-{label}"));
        fs::create_dir_all(&ws).unwrap();
        fs::write(ws.join("lean-toolchain"), toolchain).unwrap();
        fs::write(ws.join("lakefile.lean"), lakefile).unwrap();
        fs::write(ws.join("Bad.lean"), &src).unwrap();
        fs::write(ws.join("Use.lean"), use_src).unwrap();

        let mut command = Command::new(&leap);
        command
            .env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_BUILD_LANES", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .current_dir(&ws)
            .args(["build"]);
        let output = run_fixture_command(&mut command);
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{label}: leap build must fail (non-zero exit)\nstdout:\n{stdout}\nstderr:\n{stderr}");
        assert!(!ws.join(".lake/build/lib/lean/Bad.olean").exists(), "{label}: Bad.olean must not be written");
        assert!(!ws.join(".lake/build/lib/lean/Use.olean").exists(), "{label}: Use.olean must not be written");
        assert!(stdout.contains("error: build failed"), "{label}: expected build failure summary:\nstdout:\n{stdout}\nstderr:\n{stderr}");

        let user_index = leap_home.join(".cache/leap/index");
        for entry in fs::read_dir(&user_index).into_iter().flatten().filter_map(Result::ok) {
            let text = fs::read_to_string(entry.path()).unwrap_or_default();
            assert!(!text.contains("\"Bad\""), "{label}: Bad must not be cached in user cache ({}): {text}", entry.path().display());
        }

        let leap_dir = ws.join(".lake/leap");
        let mut bad_row = None;
        let mut use_row = None;
        for entry in fs::read_dir(&leap_dir).unwrap().filter_map(Result::ok) {
            let status_path = entry.path().join("status.jsonl");
            if status_path.is_file() {
                let messages = fs::read_to_string(entry.path().join("Bad.messages")).unwrap_or_default();
                assert!(!messages.contains("error:"), "{label}: expected suppressed diagnostic in Bad.messages: {messages}");
                let artifacts_dir = entry.path().join("artifacts");
                let written_artifacts = fs::read_dir(&artifacts_dir)
                    .into_iter()
                    .flatten()
                    .filter_map(Result::ok)
                    .count();
                assert_eq!(written_artifacts, 0, "{label}: no artifact file should be written in {}", artifacts_dir.display());
                for r in rows(&entry.path()) {
                    if r["module"] == "Bad" { bad_row = Some(r); }
                    else if r["module"] == "Use" { use_row = Some(r); }
                }
            }
        }
        let bad = bad_row.unwrap_or_else(|| panic!("{label}: no status.jsonl row for Bad\nstdout:\n{stdout}\nstderr:\n{stderr}"));
        assert_eq!(bad["status"], "failed", "{label}: expected failed status for Bad, got {bad}");
        assert!(bad.get("artifact").is_none() || bad["artifact"].is_null(), "{label}: Bad artifact must not be published: {bad}");
        let use_r = use_row.unwrap_or_else(|| panic!("{label}: no status.jsonl row for Use\nstdout:\n{stdout}\nstderr:\n{stderr}"));
        assert_eq!(use_r["status"], "blocked", "{label}: expected blocked status for Use, got {use_r}");
    }
}

/// Restoring the message log (and awaited snapshot tasks under `Elab.async true`, as `#guard_msgs`
/// does) after a kernel refusal was logged leaves the module building, publishing the fallback axiom
/// so an importer's `#print axioms` reports it. Under `Elab.async true`, restoring only `messages`
/// leaves the async checking task in `snapshotTasks`, so the build fails with the kernel error just
/// as stock Lean does.
#[test]
fn captured_kernel_refusal_leaves_module_building() {
    use std::fs;
    let base = r##"import Lean
open Lean Elab Command

elab "#add_bad" : command => do
  let d := Declaration.thmDecl {
    name := `suppressedRefusal
    levelParams := []
    type := mkConst ``False
    value := mkConst ``True.intro
  }
  liftCoreM <| addDecl d

elab "#drop_bad" : command => do
  let saved := (← get).messages
  elabCommand (← `(#add_bad))
  modify fun st => { st with messages := saved }

elab "#drop_bad_captured" : command => do
  let saved := (← get).messages
  let savedTasks := (← get).snapshotTasks
  elabCommand (← `(#add_bad))
  let newTasks := (← get).snapshotTasks
  for t in newTasks[savedTasks.size:] do
    let _ := t.task.get
  modify fun st => { st with messages := saved, snapshotTasks := savedTasks }

"##;
    let cases = [
        ("drop-async", false, format!("{base}#drop_bad\n")),
        ("drop-async-captured", true, format!("{base}#drop_bad_captured\n")),
        ("drop-sync", true, format!("{base}set_option Elab.async false in\n#drop_bad\n")),
        ("guard-async", true, format!("{base}/-- error: (kernel) declaration type mismatch, 'suppressedRefusal' has type\n  True\nbut it is expected to have type\n  False -/\n#guard_msgs in\n#add_bad\n")),
        ("guard-sync", true, format!("{base}set_option Elab.async false in\n/-- error: (kernel) declaration type mismatch, 'suppressedRefusal' has type\n  True\nbut it is expected to have type\n  False -/\n#guard_msgs in\n#add_bad\n")),
    ];
    let use_src = "import Bad\n#print axioms suppressedRefusal\n";
    let lakefile = "import Lake\nopen Lake DSL\n\npackage captured_refusal\n\n@[default_target]\nlean_lib Bad\n\n@[default_target]\nlean_lib Use\n";
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    for (label, expect_ok, src) in cases {
        let fixture = Project::temporary("captured-kernel-refusal");
        let root = &fixture.0;
        let (leap, leap_home, elan) = leap_install(root);
        let ws = root.join(format!("ws-{label}"));
        fs::create_dir_all(&ws).unwrap();
        fs::write(ws.join("lean-toolchain"), toolchain).unwrap();
        fs::write(ws.join("lakefile.lean"), lakefile).unwrap();
        fs::write(ws.join("Bad.lean"), &src).unwrap();
        fs::write(ws.join("Use.lean"), use_src).unwrap();

        let mut command = Command::new(&leap);
        command
            .env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_BUILD_LANES", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .current_dir(&ws)
            .args(["build"]);
        let output = run_fixture_command(&mut command);
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);

        let leap_dir = ws.join(".lake/leap");
        let mut bad_row = None;
        let mut use_row = None;
        let mut bad_msgs = String::new();
        let mut use_msgs = String::new();
        let mut written_artifacts = 0usize;
        for entry in fs::read_dir(&leap_dir).unwrap().filter_map(Result::ok) {
            if entry.path().join("status.jsonl").is_file() {
                bad_msgs = fs::read_to_string(entry.path().join("Bad.messages")).unwrap_or_default();
                use_msgs = fs::read_to_string(entry.path().join("Use.messages")).unwrap_or_default();
                written_artifacts = fs::read_dir(entry.path().join("artifacts"))
                    .into_iter()
                    .flatten()
                    .filter_map(Result::ok)
                    .count();
                for r in rows(&entry.path()) {
                    if r["module"] == "Bad" { bad_row = Some(r); }
                    else if r["module"] == "Use" { use_row = Some(r); }
                }
            }
        }
        if !expect_ok {
            assert!(!output.status.success(), "{label}: leap build must fail when async task survives message-only restore\nstdout:\n{stdout}\nstderr:\n{stderr}");
            assert!(
                bad_msgs.contains("(kernel) declaration type mismatch"),
                "{label}: expected kernel type mismatch in Bad.messages, got {bad_msgs:?}"
            );
            let bad = bad_row.unwrap_or_else(|| panic!("{label}: no status.jsonl row for Bad"));
            assert_eq!(bad["status"], "failed", "{label}: expected failed status for Bad, got {bad}");
            assert_eq!(written_artifacts, 0, "{label}: failed build must not publish artifacts");
            continue;
        }
        assert!(output.status.success(), "{label}: leap build must exit 0\nstdout:\n{stdout}\nstderr:\n{stderr}");
        assert!(bad_msgs.is_empty(), "{label}: expected empty Bad.messages, got {bad_msgs:?}");
        assert!(
            use_msgs.contains("'suppressedRefusal' depends on axioms: [suppressedRefusal]"),
            "{label}: expected fallback axiom in Use.messages, got {use_msgs:?}"
        );
        assert_eq!(written_artifacts, 2, "{label}: expected published artifacts for Bad and Use");
        let bad = bad_row.unwrap_or_else(|| panic!("{label}: no status.jsonl row for Bad"));
        assert_eq!(bad["status"], "built", "{label}: expected built status for Bad, got {bad}");
        let use_r = use_row.unwrap_or_else(|| panic!("{label}: no status.jsonl row for Use"));
        assert_eq!(use_r["status"], "built", "{label}: expected built status for Use, got {use_r}");
    }
}

/// A single build lane can still dispatch proofs to multiple runtimes.
fn proof_pool_module(imports: &str) -> String {
    let mut source = format!("module\n{imports}\npublic section\n");
    for i in 0..64 {
        source.push_str(&format!(
            "theorem poolAdd{i} (n : Nat) : n + {i} = {i} + n := by exact Nat.add_comm _ _\n"
        ));
    }
    source
}

fn check_pool_output(project: &Project, module: &str) {
    let out = project.0.join("out");
    let status = std::fs::read_to_string(out.join("status.jsonl")).unwrap();
    let row = status.lines().map(|line| serde_json::from_str::<serde_json::Value>(line).unwrap())
        .find(|row| row["module"] == module).unwrap();
    assert!(row["workerProofs"].as_u64().unwrap_or_default() >= 60, "{row}");
    let file = out.join(format!("{module}.messages"));
    if file.exists() {
        let messages = std::fs::read_to_string(file).unwrap();
        assert!(messages.is_empty(), "{messages}");
    }
}

#[test]
fn proof_pool_exports_public_theorems_and_transfers_header_matchers() {
    let mut source = proof_pool_module("public import Init");
    source.push_str(r#"
theorem poolAddZero : (n : Nat) → 0 + n = n
  | 0 => rfl
  | n+1 => congrArg Nat.succ (poolAddZero n)

abbrev poolDenote (p : Nat × Nat) : Prop := p.1 = p.2
set_option allowUnsafeReducibility true in
attribute [semireducible] poolDenote
theorem poolDenote_self (n : Nat) : poolDenote (n, n) := by simp [poolDenote]

section
def poolLocalValue (n : Nat) : Nat := 0 + n
@[local simp] theorem poolLocal (n : Nat) : poolLocalValue n = n := Nat.zero_add n
theorem poolLocalUse (n : Nat) : poolLocalValue n = n := by simp
end

def poolHead : List Nat → Nat
  | [] => 0
  | n :: _ => n
@[simp, grind =] theorem poolHead_nil : poolHead [] = 0 := by simp [poolHead]
def poolHeadNext (xs : List Nat) := poolHead xs + 1

structure PoolPoint where
  x : Nat

@[ext] theorem PoolPoint.ext {a b : PoolPoint} (h : a.x = b.x) : a = b := by
  cases a; cases b; exact congrArg PoolPoint.mk h

inductive Choice where
  | yes | no | unknown | missing

theorem poolMatch (c : Choice) :
    match c with
    | .yes => c = .yes
    | .no => c = .no
    | _ => c ≠ .yes ∧ c ≠ .no := by
  split <;> simp_all
"#);
    let project = check_project(&[
        ("CompPoly.Bivariate.Bytes", &source),
        ("CompPoly", "module\npublic import CompPoly.Bivariate.Bytes\npublic section\ntheorem usePool (n : Nat) : n + 63 = 63 + n := poolAdd63 n\nexample := poolMatch Choice.no\n"),
    ]);
    // The local simp and ext attributes run on the command thread
    // while their bodies and the following uses still run on workers.
    let row = rows(&project.0.join("out")).into_iter().find(|row| row["module"] == "CompPoly.Bivariate.Bytes").unwrap();
    assert!(row["workerProofs"].as_u64().unwrap_or_default() >= 66, "{row}");
    check_pool_output(&project, "CompPoly.Bivariate.Bytes");
}

/// The header tactic instantiates the section variable's type in its local
/// context. The proof worker must bind every version of that variable.
#[test]
fn proof_pool_binds_section_variables_after_header_tactics() {
    let mut source = proof_pool_module("public import Init");
    source.push_str(r#"
variable {x : Option Nat}
theorem poolBind (n : Nat) (h : x = (by exact some n : Option Nat)) : x = some n := h
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

/// Both the signature and the well-founded recursion tactic create an
/// auxiliary theorem under the declaration's name.
#[test]
fn proof_pool_decreasing_proofs_keep_header_auxiliaries() {
    let mut source = proof_pool_module("public import Init");
    source.push_str(r#"
private theorem poolDecrease (n m : Nat) (h : n < m) :
    (⟨n, by omega⟩ : Fin (m + 1)).val = n := by
  cases n with
  | zero => rfl
  | succ k => exact congrArg Nat.succ (poolDecrease k m (by omega))
termination_by n + 1
decreasing_by omega
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

#[test]
fn proof_pool_kernel_queries_see_imports_and_prior_signatures() {
    let mut source = proof_pool_module("public import Mathlib.Algebra.Group.Defs\npublic meta import Lean.Elab.Tactic.BuiltinTactic");
    source.push_str(r#"
open Lean
theorem poolChecked : True := by
  run_tac
    let env ← getEnv
    for name in [`Nat.add_comm, `poolAdd0, `poolAdd63] do
      unless (Kernel.check env {} (mkConst name)).isOk do
        throwError "kernel could not check {name}"
    if (Kernel.check env {} (mkConst `poolFuture)).isOk then
      throwError "kernel saw a future theorem"
    Elab.Tactic.closeMainGoal `run_tac (mkConst ``True.intro)
theorem poolFuture : True := by trivial

@[to_additive]
theorem pool_mul_one {M : Type} [Monoid M] (a : M) : a * 1 = a := by simp

theorem poolAfterAttr {M : Type} [AddMonoid M] (a : M) : a + 0 = a := by exact pool_add_zero a
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

/// A worker can consume a mapped result whose source belongs to the
/// header, or itself provide the input to the header's continuation.
#[test]
fn proof_pool_runs_tasks_published_by_a_theorem_header() {
    let store = r#"module
public meta import Lean.Elab.Tactic.BuiltinTactic
public meta section
initialize storedTask : IO.Ref (Task Nat) ← IO.mkRef (Task.pure 0)
initialize mappedTask : IO.Ref (Task Nat) ← IO.mkRef (Task.pure 0)
initialize promisedTask : IO.Ref (Task Nat) ← IO.mkRef (Task.pure 0)
initialize waitingTask : IO.Ref (Task Nat) ← IO.mkRef (Task.pure 0)
initialize signalRef : IO.Ref (Option (IO.Promise Nat)) ← IO.mkRef none
"#;
    let mut source = proof_pool_module("public meta import CompPoly.Bivariate.Bytes");
    source.push_str(r#"
open Lean
theorem readTask : (by
    run_tac storedTask.set (Task.spawn fun _ => 971)
    exact True) := by
  run_tac do
    let x := (← storedTask.get).get
    if x != 971 then throwError "expected the header's task result, got {x}"
  trivial

theorem readMapped : (by
    run_tac do
      let some result := (← getEnv).findAsync? ``readTask | throwError "expected previous proof"
      mappedTask.set (result.constInfo.map fun t => if t.name == ``readTask then 23 else 2)
    exact True) := by
  run_tac do
    unless (← mappedTask.get).get == 23 do throwError "wrong mapped constant"
  trivial

theorem resolveInput : (by
    run_tac do
      let signal ← IO.Promise.new
      signalRef.set (some signal)
      promisedTask.set (signal.result?.map fun r => r.getD 2)
      let task ← BaseIO.asTask do return (← IO.wait signal.result?).getD 1
      waitingTask.set task
    exact True) := by
  run_tac do
    let some signal ← signalRef.get | throwError "expected the header's promise"
    signal.resolve 37
    unless (← promisedTask.get).get == 37 do throwError "wrong mapped promise"
    unless (← waitingTask.get).get == 37 do throwError "wrong waiting task"
  trivial
"#);
    let project = check_project(&[("CompPoly.Bivariate.Bytes", store), ("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

/// The linter resolves inputs to both a command-thread continuation
/// and a suspended task on its own proof worker.
#[test]
fn proof_pool_services_tasks_resolved_by_the_linter() {
    let store = r#"module
public meta import Lean.Elab.Command
public meta import Lean.Linter.Util
public meta import Lean.Elab.Tactic.BuiltinTactic
public meta section
open Lean Elab Command Linter
initialize headerInput : IO.Ref (Option (IO.Promise Nat)) ← IO.mkRef none
initialize headerResult : IO.Ref (Task Nat) ← IO.mkRef (Task.pure 0)
initialize bodyInput : IO.Ref (Option (IO.Promise Nat)) ← IO.mkRef none
initialize bodyResult : IO.Ref (Task Nat) ← IO.mkRef (Task.pure 0)
initialize earlierInput : IO.Ref (Option (IO.Promise Nat)) ← IO.mkRef none
elab "use_earlier_lint" : tactic => do
  let some p ← earlierInput.get | throwError "expected the earlier command's promise"
  unless p.result?.get == some 19 do throwError "expected the earlier linter's result"
elab "inspect_consumer" : tactic => do
  let env := (← getEnv).setExporting false
  let some (.thmInfo _) := env.find? `consumer | throwError "missing consumer"
def taskLinter : Linter where
  run := fun stx => do
    unless stx.isOfKind ``Lean.Parser.Command.declaration do return
    if stx[1][1][0].getId == `producer then
      let some p ← earlierInput.get | throwError "expected producer input"
      p.resolve 19
      return
    unless stx[1][1][0].getId == `withTasks do return
    let some header ← headerInput.get | throwError "expected header promise"
    let some body ← bodyInput.get | throwError "expected proof promise"
    header.resolve 11
    body.resolve 37
    unless (← headerResult.get).get == 11 do throwError "wrong header result"
    unless (← bodyResult.get).get == 37 do throwError "wrong body result"
initialize addLinter taskLinter
"#;
    let mut source = proof_pool_module("public meta import CompPoly.Bivariate.Bytes");
    source.push_str(r#"
theorem withTasks : (by
    run_tac do
      let p ← IO.Promise.new
      headerInput.set (some p)
      headerResult.set (p.result?.map fun r => r.getD 0)
    exact True) := by
  run_tac do
    let p ← IO.Promise.new
    bodyInput.set (some p)
    let t ← BaseIO.asTask do return (← IO.wait p.result?).getD 0
    bodyResult.set t
  trivial

theorem following : (by
    run_tac do
      unless (← headerResult.get).get == 11 do throwError "expected the result from the preceding linter"
    exact True) := by
  run_tac do
    unless (← bodyResult.get).get == 37 do throwError "expected the preceding proof task"
  trivial

theorem producer : (by
    run_tac do earlierInput.set (some (← IO.Promise.new))
    exact True) := by trivial
theorem consumer : True := by
  use_earlier_lint
  trivial
theorem inspect : (by
    inspect_consumer
    exact True) := by trivial
"#);
    let project = check_project(&[("CompPoly.Bivariate.Bytes", store), ("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

#[test]
fn proof_pool_runs_a_linter_registered_by_an_import_initializer() {
    let linter = r#"module
public meta import Lean.Elab.Command
public meta import Lean.Linter.Util
public meta import Lean.Elab.Tactic.BuiltinTactic
public meta section
open Lean Elab Command Linter
syntax (name := provePair) "prove_pair " ident ident : command
elab_rules : command
  | `(command| prove_pair $a:ident $b:ident) => do
    for name in #[a, b] do
      elabCommand (← `(command| theorem $name : True := by exact True.intro))

initialize poolTask : IO.Ref (Task Nat) ← IO.mkRef (Task.pure 1)
def poolLinter : Linter where
  run := fun stx => do
    if stx.isMissing then throwError "expected command syntax"
    unless (← poolTask.get).get == 1 do throwError "wrong task result"
    poolTask.set (Task.spawn fun _ => 1)
    if stx.isOfKind ``provePair then
      let names := (← getInfoTrees).toList.flatMap getDeclsByBody
      unless names == [stx[1].getId, stx[2].getId] do
        throwError "expected both forwarded proof bodies, got {names}"
    if stx.isOfKind ``Lean.Parser.Command.declaration then
      let name := stx[1][1][0].getId
      let env ← getEnv
      if env.isExporting then throwError "expected the private command view"
      let ts ← getInfoTrees
      unless ts.size == 1 && ts.toList.flatMap getDeclsByBody == [name] do
        throwError "expected the proof inside the declaration tree"
      unless env.contains name do throwError "missing declaration {name}"
      if name != `poolAdd63 && env.contains `poolAdd63 then throwError "saw a later declaration"
def poolModuleLinter : ModuleLinter where
  run := fun cmds => do
    let decls := cmds.filter (·.isOfKind ``Lean.Parser.Command.declaration)
    unless decls.size == 64 do throwError "expected 64 declarations, got {decls.size}"
    let positions : Array Nat := decls.map fun stx => (stx.getPos?.getD 0).byteIdx
    for i in [1:positions.size] do
      unless positions[i-1]! < positions[i]! do throwError "commands out of order"
initialize addLinter poolLinter
initialize addModuleLinter poolModuleLinter
"#;
    let mut source = proof_pool_module("public meta import CompPoly.Bivariate.Bytes");
    source.push_str("prove_pair firstLeft firstRight\nprove_pair nextLeft nextRight\n");
    let project = check_project(&[("CompPoly.Bivariate.Bytes", linter), ("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

#[test]
fn native_evaluation_can_retry_after_state_restore() {
    check_project(&[("Aeneas", include_str!("../fixtures/retry_native_evaluation.lean"))]);
}

/// A limit belongs to the failing proof, even when the same worker
/// immediately goes on to prove the remaining declarations.
#[test]
fn proof_pool_reports_a_runtime_limit_once() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic");
    source.push_str("\nopen Lean\ntheorem poolLimit : True := by trivial\n");
    for i in 0..8 {
        source.push_str(&format!("theorem afterLimit{i} : True := by trivial\n"));
    }
    let project = fixture(&[("CompPoly", &source)]);
    let failing = source.replace("poolLimit : True := by trivial", "poolLimit : True := by run_tac (throwMaxRecDepthAt (← getRef) : Elab.Tactic.TacticM Unit)");
    std::fs::write(project.0.join("CompPoly.lean"), failing).unwrap();
    let out = project.0.join("out");
    let result = build(&project, &out, "CompPoly", &[]);
    let stderr = String::from_utf8_lossy(&result.stderr);
    let row = rows(&out).into_iter().find(|r| r["module"] == "CompPoly").unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!(row["status"], "failed", "{row}\n{stderr}");
    assert!(row["workerProofs"].as_u64().unwrap_or_default() >= 69, "{row}");
    assert_eq!(row["runtimeSwallowed"], 0, "{row}");
    let reason = row["reason"].as_str().unwrap();
    assert_eq!(reason.matches("maximum recursion depth has been reached").count(), 1, "{row}");
}

/// A tactic compiles a private auxiliary definition in the proof's
/// environment. The module must retain its executable code.
#[test]
fn proof_pool_publishes_auxiliary_code_compiled_by_tactics() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic");
    source.push_str(r#"
open Lean
theorem poolCompile : True := by
  run_tac
    let name ← mkAuxDeclName (kind := `_compiled)
    withOptions (fun opts => opts.set `compiler.extract_closed false) do
      addAndCompile (.defnDecl {
        name, levelParams := [], type := mkApp (mkConst ``List [.zero]) (mkConst ``Nat),
        value := toExpr ([2, 3, 5, 7] : List Nat), hints := .abbrev, safety := .safe
      })
  trivial
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
    let names = ir_names(&project, "CompPoly");
    assert!(names.iter().any(|n| n.contains("poolCompile._compiled")), "{names:?}");
    assert!(!names.iter().any(|n| n.contains("poolCompile._compiled") && n.contains("._closed_")), "{names:?}");
}

/// A following example joins the earlier proof, then compiles in its own
/// discarded environment. The proof's splitter belongs to the module.
#[test]
fn proof_pool_preserves_queued_compilation_across_examples() {
    let mut source = proof_pool_module("public import Init");
    source.push_str(r#"
@[expose] def poolFlip (b : Bool) : Nat :=
  match b with
  | true => 1
  | false => 0

theorem poolFlip_le (b : Bool) : poolFlip b ≤ 1 := by
  unfold poolFlip
  split <;> decide

example : True := by trivial
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
    let names = ir_names(&project, "CompPoly");
    assert!(names.iter().any(|n| n.contains("poolFlip.") && n.ends_with(".splitter")), "{names:?}");
}

/// The constructor-name linter reduces the type of the binder in the
/// proof's info tree. The matcher only exists in that proof's environment.
#[test]
fn proof_pool_linter_can_reduce_a_proof_local_matcher() {
    let mut source = proof_pool_module("public import Init");
    source.push_str(r#"
theorem poolMatchBinder (b : Bool) : True := by
  have f : (match b with | true => Nat | false => Bool) → True :=
    fun x => by clear x; trivial
  clear f
  trivial
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

/// A private import loads induction principles without exposing them.
/// A proof that realizes them again adopts the checked declarations.
#[test]
fn proof_pool_adopts_imported_realizations() {
    let mut source = proof_pool_module("public import CompPoly.Bivariate.Bytes\nimport CompPoly.Bivariate.GuruswamiSudan");
    source.push_str(r#"
theorem poolSum_nonneg (xs : List Nat) : 0 ≤ funIndFixtureSum xs := by
  induction xs using funIndFixtureSum.induct <;> omega
theorem poolLoop_nonneg (n acc : Nat) : 0 ≤ funIndFixtureLoop n acc := by
  fun_induction funIndFixtureLoop <;> omega
"#);
    let project = check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/fun_induction_producer.lean")),
        ("CompPoly.Bivariate.CMvEquiv", include_str!("../fixtures/fun_induction_importer.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan", include_str!("../fixtures/repeated_realization_hider.lean")),
        ("CompPoly", &source),
    ]);
    check_pool_output(&project, "CompPoly");
}

/// A proof's snapshot task collects stdout and stderr together and reports
/// them after the messages logged by the tactic, at the command reference.
#[test]
fn proof_pool_preserves_the_snapshot_output_and_macro_context() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic");
    source.push_str(r#"
open Lean Elab Tactic

elab "pool_write" : tactic => do
  IO.print "first"
  dbg_trace " second"
  logInfo "logged"

theorem poolWrite : True := by pool_write; trivial

macro (name := poolWrapped) "pool_wrapped " n:ident t:term : command =>
  `(theorem $n : True := $t)
elab "pool_stack" : tactic => do
  let stack := (← readThe Term.Context).macroStack
  unless stack.any (fun e => e.before.getKind == ``poolWrapped) do
    throwError "missing command macro"

pool_wrapped poolNested (by pool_stack; trivial)
theorem poolAfter : True := by pool_write; trivial
"#);
    let project = check_project(&[("CompPoly", &source)]);
    let out = project.0.join("out");
    let row = rows(&out).into_iter().find(|r| r["module"] == "CompPoly").unwrap();
    assert_eq!(row["workerProofs"], 63, "{row}");
    let messages = std::fs::read_to_string(out.join("CompPoly.messages")).unwrap();
    assert_eq!(messages, concat!(
        "76:31-76:41: info: logged\n76:0: info: first second\n\n",
        "86:31-86:41: info: logged\n86:0: info: first second\n\n",
    ));
}

/// A proof realizes a splitter whose closed term takes precedence over
/// the original definition's when the compiler lifts the same value again.
#[test]
fn proof_pool_compiles_realizations_before_later_definitions() {
    let mut source = proof_pool_module("public import Init");
    source.push_str(r#"
@[expose] def poolSign : Int → Int
  | 0 => 0
  | .ofNat n => .ofNat (n + 1)
  | .negSucc n => .negSucc n

theorem poolSign_zero : poolSign 0 = 0 := by simp [poolSign]
theorem poolSign_eq : 0 = poolSign 0 := by simp [poolSign]

def poolOrZero (x : Int) (b : Bool) : Int := if b then x else 0
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
    let status = rows(&project.0.join("out"));
    assert_eq!(status[0]["workerProofs"], 62);
    let decls = ir_decls(&project, "CompPoly", |d| {
        let name = d.field(0).downcast::<lean_rt::views::Name>().unwrap().to_string();
        (name, object_text(d.field(0)), object_text(d))
    });
    // A realization requested on both proof branches must replay
    // through the compiler extension's filter on the destination.
    let mut names = std::collections::HashSet::new();
    for (name, _, _) in &decls {
        assert!(names.insert(name), "repeated compiler declaration {name}");
    }
    let (_, helper, _) = decls.iter().find(|(n, _, _)| n == "_private.CompPoly.0.poolSign.match_1.splitter._redArg._closed_0").unwrap();
    let (_, _, body) = decls.iter().find(|(n, _, _)| n == "poolOrZero").unwrap();
    assert!(body.contains(helper), "{body}");
}

#[test]
fn proof_pool_publishes_header_records_once() {
    let mut source = proof_pool_module("public import Init");
    source.push_str(r#"
private theorem optionDefault (n : Option Nat) : (match n with
    | some m => m
    | none => 0) = n.getD 0 := by cases n <;> rfl
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
    let records = std::fs::read_to_string(project.0.join("out/CompPoly.jsonl")).unwrap();
    let matchers: Vec<_> = records.lines()
        .map(|line| serde_json::from_str::<serde_json::Value>(line).unwrap())
        .filter(|row| row["matcher"].is_array())
        .collect();
    assert_eq!(matchers.len(), 1, "{matchers:?}");
}

/// A checked environment includes proof writes in declaration order. The
/// local view belongs to the branch doing the read, including at a fork.
#[test]
fn proof_pool_preserves_checked_extension_updates() {
    let extension = r#"module
public meta import Lean.Elab.Tactic.BuiltinTactic
public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Match.MatchEqsExt
public meta import Lean.Meta.Eqns
public meta import Lean.Elab.Tactic.Split
public import Lean.Environment

@[expose] public def importedReplay (v : Option Nat) (b : Bool) : Nat :=
  match v, b with
  | some 0, true => 1
  | some _, _ => 2
  | none, true => 3
  | _, _ => 4

public meta section
open Lean
initialize replayNames : EnvExtension (Array (Name × Nat × Nat)) ←
  registerEnvExtension (pure #[]) (asyncMode := .sync)
    (replay? := some fun before after names dest =>
      dest ++ (names.map fun n => (n, before.size, after.size)).toArray)

def checkSplitterReplay (name : Name) (count : Nat) : CoreM Unit := do
  let env ← getEnv
  let n := mkPrivateName env name
  let hits := (replayNames.getState env).filter (·.1 == n)
  let own := (replayNames.getState (asyncMode := .local) env).filter (·.1 == n)
  unless hits.size == count && own.isEmpty do
    throwError "expected {count} checked replays of {n}, saw {hits.size} checked and {own.size} local"

def checkEquationReplay : CoreM Unit := do
  let env ← getEnv
  let eqs := #[`replayDirect.match_1.eq_1, `replayDirect.match_1.eq_2,
    `replayDirect.match_1.eq_3, `replayDirect.match_1.eq_4, `replayDirect.match_1.splitter]
  let want := eqs.map fun n => (mkPrivateName env n, 0, 1)
  let seen := (replayNames.getState env).filter fun t => want.any (·.1 == t.1)
  unless seen == want do throwError "expected {want}, saw {seen}"

initialize replayLog : EnvExtension (Array Nat) ←
  registerEnvExtension (pure #[]) (asyncMode := .sync)
    (replay? := some fun before after names dest =>
      if names.contains `replayOwner.test || names.contains `replayOwner.direct then
        dest ++ #[before.size, after.size]
      else dest)

def checkReplay (want : Array Nat) : CoreM Unit := do
  let env ← getEnv
  let checked := replayLog.getState env
  let own := replayLog.getState (asyncMode := .local) env
  unless checked == want && own == #[7] do
    throwError "expected {want} and #[7], saw {checked} and {own}"

elab "realize_helper" : tactic => do
  Meta.realizeConst `replayOwner `replayOwner.test do
    if (← getEnv).contains `replayLater then throwError "later definition visible during realization"
    modifyEnv fun e => replayLog.modifyState e (·.push 1)
    addDecl <| .thmDecl { name := `replayOwner.test, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro }
  checkReplay #[7, 0, 1]

initialize replayInputs : IO.Ref (Option (Environment × Environment × Environment)) ← IO.mkRef none

elab "replay_helper" : tactic => do
  let before ← getEnv
  let (after, both) ← withoutModifyingEnv do
    addDecl <| .thmDecl { name := `replayOwner.direct, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro }
    let after ← getEnv
    addDecl <| .thmDecl { name := `replayOwner.other, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro }
    return (after, ← getEnv)
  replayInputs.set (some (before, after, both))
  setEnv (← before.replayConsts before after (skipExisting := true))
  checkReplay #[7, 0, 1, 3, 3]

def checkReplayInputs : CoreM Unit := do
  let dest := (← getEnv).setExporting false
  let some (before, after, both) ← replayInputs.get | throwError "missing replay inputs"
  let first := `replayOwner.direct
  let second := `replayOwner.other
  unless !before.contains first && after.contains first && !after.contains second && both.contains second do
    throwError "saved environments lost their local declarations"
  let direct ← both.getLocalConstantInfos (skipTheoremSubDecls := true)
  let names := (direct.map (·.name)).filter fun n => n == first || n == second
  unless names == #[first, second] && (Kernel.check both {} (mkConst second)).isOk do
    throwError "saved declarations missing from enumeration or kernel query"
  let merged ← dest.replayConsts before both
  unless merged.containsOnBranch first && merged.containsOnBranch second && (merged.find? second).isSome do
    throwError "replay did not add direct async declarations"
  unless (merged.constants.find? first).isSome && (merged.constants.find? second).isNone &&
      !(Kernel.check merged {} (mkConst second)).isOk && replayLog.getState merged == #[7, 0, 1, 3, 3] do
    throwError "failed replay changed the checked environment"
  let stillRejected ← merged.replayConsts before before
  let subset ← stillRejected.replayConsts before after (skipExisting := true)
  unless subset.contains second && (subset.constants.find? second).isNone &&
      !(Kernel.check subset {} (mkConst second)).isOk do
    throwError "a later replay exposed an unchecked declaration"
  let later := `replayOwner.later
  let extended ← withoutModifyingEnv do
    setEnv both.unlockAsync
    addDecl <| .thmDecl { name := later, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro }
    getEnv
  let next ← both.replayConsts both extended (skipExisting := true)
  unless extended.contains later && (next.constants.find? later).isSome && next.contains second do
    throwError "a saved environment lost a new declaration"
  let retried ← merged.replayConsts before both (skipExisting := true)
  unless (retried.constants.find? second).isSome && (Kernel.check retried {} (mkConst second)).isOk &&
      replayLog.getState retried == #[7, 0, 1, 3, 3, 3, 3] do
    throwError "replay did not extend the checked environment"

def checkAlternateReplay : CoreM Unit := do
  let dest := (← getEnv).setExporting false
  let some (before, after, _) ← replayInputs.get | throwError "missing replay inputs"
  let n := `replayOwner.direct
  let alt ← withoutModifyingEnv do
    setEnv before.unlockAsync
    let t := mkConst ``True
    let pf := mkConst ``True.intro
    addDecl <| .thmDecl { name := n, levelParams := [], type := mkApp2 (mkConst ``And) t t,
                          value := mkApp4 (mkConst ``And.intro) t t pf pf }
    getEnv
  let altFirst ← alt.replayConsts before after (skipExisting := true)
  let split ← dest.replayConsts before alt (skipExisting := true)
  let head := fun (c : Option ConstantInfo) => c.map (·.type.getAppFn.constName?)
  let altType := some (some ``And)
  let original := some (some ``True)
  unless head (altFirst.find? n) == altType && head (altFirst.constants.find? n) == altType do
    throwError "a direct declaration was replaced by a proof helper"
  unless head (split.find? n) == altType && head (split.constants.find? n) == original &&
      head (dest.constants.find? n) == original && split.containsOnBranch n && !before.contains n do
    throwError "the checked and direct maps selected the same declaration"

initialize proofEntries : EnvExtension (Array Nat) ←
  registerEnvExtension (pure #[]) (asyncMode := .sync)
def checkEntries (expected here : Array Nat) : CoreM Unit := do
  let env ← getEnv
  let checked := proofEntries.getState env
  let own := proofEntries.getState (asyncMode := .local) env
  unless checked == expected && own == here do
    throwError "expected {expected} and {here}, saw {checked} and {own}"

initialize savedModule : IO.Ref (Option ModuleData) ← IO.mkRef none

def importedData (env : Environment) : CoreM ModuleData := do
  let some i := env.getModuleIdx? `CompPoly.Bivariate.Bytes | throwError "missing imported module"
  return env.header.moduleData[i.toNat]!

initialize savedView : IO.Ref (Option Environment) ← IO.mkRef none
initialize savedTask : IO.Ref (Option (Task Environment)) ← IO.mkRef none
initialize localTask : EnvExtension (Option (Task Environment)) ←
  registerEnvExtension (pure none) (asyncMode := .local)
initialize localPromise : EnvExtension (Option (IO.Promise Environment)) ←
  registerEnvExtension (pure none) (asyncMode := .local)
initialize savedPromise : IO.Ref (Option (IO.Promise Environment)) ← IO.mkRef none
initialize savedClosure : IO.Ref (Option (Bool → CoreM Environment)) ← IO.mkRef none

def checkView (env : Environment) : CoreM Unit := do
  let checked := proofEntries.getState env
  let own := proofEntries.getState (asyncMode := .local) env
  unless checked == #[1, 2] && own == #[2] do
    throwError "saved environment has {checked} and {own}"
  unless env.contains `replaced && !env.contains `observeWorker do
    throwError "wrong constants in the saved environment"

def checkSaved : CoreM Unit := do
  let some env ← savedView.get | throwError "missing environment"
  let some task ← savedTask.get | throwError "missing task"
  let some data ← savedModule.get | throwError "missing module data"
  unless data.constNames.contains `proofEntries && (← importedData env).constNames == data.constNames do
    throwError "saved environment has the wrong module data"
  checkView env
  checkView task.get
  let some f ← savedClosure.get | throwError "missing closure"
  checkView (← f true)

elab "push_one" : tactic => do
  modifyEnv fun e => proofEntries.modifyState e (·.push 1)
elab "save_view" : tactic => do
  modifyEnv fun e => proofEntries.modifyState e (·.push 2)
  let env ← getEnv
  savedModule.set (some (← importedData env))
  savedView.set (some env)
  savedTask.set (some (Task.pure env))
  let ref ← IO.mkRef (none : Option (Bool → CoreM Environment))
  let act : Bool → CoreM Environment := fun again => do
    if again then
      let some f ← ref.get | throwError "missing reference"
      f false
    else return env
  ref.set (some act)
  savedClosure.set (some act)
  modifyEnv fun e => proofEntries.modifyState e (·.push 3)
elab "check_view" : tactic => do checkSaved
elab "await_view" : tactic => do
  let some (.thmInfo _) := (← getEnv).setExporting false |>.find? `saveWorker | failure
  checkSaved
"#;
    let mut source = proof_pool_module("public meta import CompPoly.Bivariate.Bytes");
    source.push_str(r#"
open Lean
@[expose] def replayDirect (v : Option Nat) (b : Bool) : Nat :=
  match v, b with
  | some 0, true => 1
  | some _, _ => 2
  | none, true => 3
  | _, _ => 4

@[expose] def replayInc (n : Nat) := n + 1

run_meta modifyEnv fun e => replayNames.modifyState e (·.push (.anonymous, 9, 9))

@[expose] def replayNative (v : Nat) : Nat :=
  match v with | 0 => 1 | _ + 1 => 2

theorem requestSplitter : True := by
  run_tac do
    let original ← getEnv
    let _ ← Meta.Match.getEquationsFor `replayDirect.match_1
    checkSplitterReplay `replayDirect.match_1.splitter 1
    checkEquationReplay
    setEnv original
    checkSplitterReplay `replayDirect.match_1.splitter 0
    let _ ← Meta.Match.getEquationsFor `replayDirect.match_1
    checkSplitterReplay `replayDirect.match_1.splitter 1
    checkEquationReplay
  trivial

theorem replayNested : True := by
  run_tac do
    let _ ← Meta.Match.getEquationsFor `importedReplay.match_1
    let names ← Meta.Match.genMatchCongrEqns `importedReplay.match_1
    let env ← getEnv
    let hits := (replayNames.getState env).filter fun t => names.contains t.1
    let want := names.map fun n => (n, 0, 1)
    unless hits == want do throwError "expected {want}, saw {hits}"
  trivial

theorem replayNumbered : True := by
  run_tac do
    let some _ ← Meta.getEqnsFor? `replayInc | failure
    let some _ ← Meta.getUnfoldEqnFor? `replayInc (nonRec := true) | failure
    let hits := (replayNames.getState (← getEnv)).filter fun t => t.1.getPrefix == `replayInc
    unless hits == #[(`replayInc.eq_1, 0, 0), (`replayInc.eq_def, 0, 0)] do
      throwError "unexpected equation replays {hits}"
  trivial

theorem nativeSplitter (v : Nat) : replayNative v ≤ 2 := by
  unfold replayNative
  split <;> decide

run_meta do
  checkSplitterReplay `replayDirect.match_1.splitter 1
  checkSplitterReplay `replayNative.match_1.splitter 1

def replayOwner : Nat := 7
run_meta modifyEnv fun e => replayLog.modifyState e (·.push 7)
def replayLater := true
theorem realizeWithExtension : True := by realize_helper; trivial
run_meta checkReplay #[7, 0, 1]
theorem replayWithoutEdits : True := by replay_helper; trivial
theorem readReplay : True := by
  run_tac do
    let env := (← getEnv).setExporting false
    let n := `replayOwner.direct
    unless (env.constants.find? n).isSome && (Kernel.check env {} (mkConst n)).isOk &&
        (← env.getLocalConstantInfos).any (·.name == n) do
      throwError "the checked proof branch is missing a helper"
    if env.containsOnBranch n || env.contains n then throwError "a nested helper became a direct declaration"
    checkAlternateReplay
  trivial
run_meta do
  checkReplay #[7, 0, 1, 3, 3]
  let env ← getEnv
  unless (env.constants.find? `replayOwner.direct).isSome do throwError "missing checked helper"
  if (env.find? `replayOwner.direct).isSome || env.contains `replayOwner.direct then
    throwError "helper outside the proof prefix is visible"
  checkReplayInputs
  checkAlternateReplay
run_meta do
  let env := (← getEnv).setExporting false
  let n := `replayOwner.direct
  unless (env.constants.find? n).any (·.type.isConstOf ``True) && !env.contains n do
    throwError "the temporary declaration escaped into the next command"

run_meta modifyEnv fun e => proofEntries.modifyState e (·.push 1)
theorem firstWrite : True := by
  run_tac do
    modifyEnv fun e => proofEntries.modifyState e (·.push 2)
    checkEntries #[1, 2] #[1, 2]
  trivial
theorem secondWrite : True := by
  run_tac do
    checkEntries #[1, 2] #[1]
    modifyEnv fun e => proofEntries.modifyState e (·.push 3)
    withoutModifyingEnv do
      modifyEnv fun e => proofEntries.setState e #[99]
      checkEntries #[99] #[99]
    checkEntries #[1, 2, 3] #[1, 3]
  trivial
theorem readBoth : True := by
  run_tac checkEntries #[1, 2, 3] #[1]
  trivial
run_meta do
  checkEntries #[1, 2, 3] #[1]
  modifyEnv fun e => proofEntries.modifyState e (·.push 4)
theorem replaceChecked : True := by
  run_tac do
    checkEntries #[1, 2, 3, 4] #[1, 4]
    modifyEnv fun e => proofEntries.setState e #[5]
  trivial
theorem readReplacement : True := by
  run_tac checkEntries #[5] #[1, 4]
  trivial
run_meta checkEntries #[5] #[1, 4]

theorem thirdWrite : True := by
  run_tac modifyEnv fun e => proofEntries.modifyState e (·.push 6)
  trivial
theorem headerWrite : (by
    run_tac modifyEnv fun e => proofEntries.modifyState e (·.push 7)
    exact True) := by
  run_tac do
    checkEntries #[5, 6, 7] #[1, 4, 7]
    modifyEnv fun e => proofEntries.modifyState e (·.push 8) (asyncMode := .local)
    checkEntries #[5, 6, 7] #[1, 4, 7, 8]
  trivial
theorem readHeader : True := by
  run_tac checkEntries #[5, 6, 7] #[1, 4, 7]
  trivial
run_meta checkEntries #[5, 6, 7] #[1, 4, 7]

theorem beforeEdits : True := by
  run_tac modifyEnv fun e => proofEntries.modifyState e (·.push 9)
  trivial
theorem betweenEdits : (by
    run_tac modifyEnv fun e => proofEntries.modifyState e (·.push 10)
    exact True) := by
  run_tac modifyEnv fun e => proofEntries.modifyState e (·.push 11)
  trivial
theorem afterEdits : (by
    run_tac do
      modifyEnv fun e => proofEntries.modifyState e (·.push 12)
      checkEntries #[5, 6, 7, 9, 10, 11, 12] #[1, 4, 7, 10, 12]
    exact True) := by
  run_tac checkEntries #[5, 6, 7, 9, 10, 11, 12] #[1, 4, 7, 10, 12]
  trivial
theorem replaced : (by
    run_tac modifyEnv fun e => proofEntries.setState e #[13]
    exact True) := by
  run_tac modifyEnv fun e => proofEntries.modifyState e (·.push 14)
  trivial
run_meta checkEntries #[13, 14] #[13]

run_meta modifyEnv fun e => proofEntries.setState e #[]
theorem beforeSave : True := by push_one; trivial
theorem saveHeader : (by save_view; check_view; exact True) := by check_view; trivial
theorem observeSaved : True := by check_view; trivial
run_meta checkSaved

run_meta do
  savedView.set none
  savedTask.set none
  savedClosure.set none
  modifyEnv fun e => proofEntries.setState e #[]
theorem beforeWorker : True := by push_one; trivial
theorem saveWorker : True := by save_view; trivial
theorem observeWorker : True := by await_view; trivial
run_meta checkSaved
run_meta do
  let p ← IO.Promise.new
  let env ← getEnv
  p.resolve env
  modifyEnv fun e => localTask.setState e (some (Task.pure env))
  modifyEnv fun e => localPromise.setState e (some p)
run_meta do
  let some p := localPromise.getState (← getEnv) | throwError "missing local promise"
  let some t := localTask.getState (← getEnv) | throwError "missing local task"
  savedPromise.set (some p)
  savedTask.set (some t)
  modifyEnv fun e => localTask.setState e none
  modifyEnv fun e => localPromise.setState e none
theorem promotedView : True := by
  run_tac do
    let some p ← savedPromise.get | throwError "missing shared promise"
    let some t ← savedTask.get | throwError "missing shared task"
    let some captured := p.result?.get | throwError "unresolved promise"
    for env in [captured, t.get] do
      unless env.contains `observeWorker && !env.contains `promotedView do
        throwError "bad environment in completed task"
  trivial
"#);
    let project = check_project(&[("CompPoly.Bivariate.Bytes", extension), ("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

#[test]
fn proof_pool_selects_declaration_extension_branches() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic\npublic meta import Lean.Elab.Tactic.Grind.Main\npublic meta import Lean.Elab.Command\npublic meta import Lean.Compiler.InlineAttrs\npublic meta import Lean.Compiler.IR.CompilerM\npublic meta import Lean.Meta.Match.MatchEqsExt\npublic meta import Lean.Compiler.ClosedTermCache");
    source.push_str(r#"
open Lean
meta def checkBranch (n : Name) (here parent body : Bool) : CoreM Unit := do
  let env ← getEnv
  let ext := Compiler.inlineAttrs.ext
  unless ((ext.getState (asyncMode := .local) env).contains n == here) do throwError "unexpected local state for {n}"
  unless ((ext.getState (asyncMode := .async .mainEnv) (asyncDecl := n) env).contains n == parent) do throwError "unexpected parent state for {n}"
  unless ((ext.getState (asyncMode := .async .asyncEnv) (asyncDecl := n) env).contains n == body) do throwError "unexpected proof state for {n}"
  unless ((ext.getState (asyncMode := .sync) env).contains n) do throwError "unexpected checked state for {n}"

@[expose] def signOf : Int → Int
  | 0 => 0
  | .ofNat n => .ofNat (n + 1)
  | .negSucc n => .negSucc n

theorem atZero : signOf 0 = 0 := by simp [signOf]

theorem observeSplitter : True := by
  run_tac do
    let env ← getEnv
    let n := mkPrivateName env `signOf.match_1.splitter
    checkBranch n false true true
    guard ((IR.declMapExt.getState env).contains n)
    guard (!(IR.declMapExt.getState (asyncMode := .local) env).contains n)
    guard (closedTermCacheExt.getState (asyncMode := .local) env).revExprs.isEmpty
  trivial

@[expose] def selectNat (a : Array Nat) (fallback : Nat) : Nat :=
  if let some v := a.back? then v else fallback

theorem restoreSplitter : True := by
  run_tac do
    let original ← getEnv
    let n := mkPrivateName original `selectNat.match_1.splitter
    let compiled := fun (e : Environment) => (IR.declMapExt.getState e).contains n
    let _ ← Meta.Match.getEquationsFor `selectNat.match_1
    guard (compiled (← getEnv))
    setEnv original
    guard (!compiled (← getEnv))
    let _ ← Meta.Match.getEquationsFor `selectNat.match_1
    guard (compiled (← getEnv))
    checkBranch n false true true
  trivial

@[expose, inline, grind] def pickBool (a : Array Bool) (d : Bool) : Bool :=
  if let some v := a.back? then v else d

@[grind =] theorem pickBoolPush (x : Bool) (a : Array Bool) : pickBool (a.push x) false = x := by grind

run_meta do
  let env ← getEnv
  let n := mkPrivateName env `pickBool.match_1.splitter
  unless (IR.declMapExt.getState env).contains n do throwError "missing compiled splitter {n}"
  checkBranch n false true true

@[expose] def pickCase (x : Option Nat) (b : Bool) : Nat :=
  match x, b with
  | some 0, true => 1
  | some _, _ => 2
  | none, true => 3
  | _, _ => 4

theorem pickCaseBound (x : Option Nat) (b : Bool) : pickCase x b ≤ 4 := by
  unfold pickCase
  run_tac do Lean.Elab.Tactic.evalTactic (← `(tactic| grind))

run_meta do
  let env ← getEnv
  let n := mkPrivateName env `pickCase.match_1.splitter
  guard (env.toKernelEnv.constants.contains n)
  guard ((IR.declMapExt.getState env).contains n)
  checkBranch n false true true

theorem withHelper (b : Nat) : True := by
  let _ := helper b
  trivial
where
  @[inline] helper (v : Nat) : Nat := v + 1

theorem writer : True := by
  run_tac do
    checkBranch (mkPrivateName (← getEnv) `withHelper.helper) false true true
    modifyEnv (Compiler.inlineAttrs.ext.addEntry (asyncMode := .async .asyncEnv)
      (asyncDecl := `writer) · (`writer, .inline))
    checkBranch `writer true true true
  trivial
theorem reader : True := by
  run_tac checkBranch `writer false false true
  trivial
run_meta do
  checkBranch `writer false false true
  checkBranch (mkPrivateName (← getEnv) `withHelper.helper) false true true
  checkBranch (mkPrivateName (← getEnv) `signOf.match_1.splitter) false true true

run_meta do
  modifyEnv (Compiler.inlineAttrs.ext.addEntry (asyncMode := .async .mainEnv)
    (asyncDecl := `reader) · (`reader, .inline))
  checkBranch `reader true true false

theorem afterParentWrite : True := by
  run_tac checkBranch `reader true true false
  trivial

run_meta do
  checkBranch `reader true true false
  let ext := Compiler.inlineAttrs.ext
  let env ← getEnv
  let seenAt (n : Name) := (ext.getState (asyncMode := .async .asyncEnv) (asyncDecl := n) env).contains `reader
  guard (!seenAt `writer && seenAt `afterParentWrite)
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
    let inline = project.0.join("inline");
    let stderr = run_build(&project, &inline, "CompPoly", &[("LEAP_PROFILE_BUILD", "1".into())]);
    assert_eq!(statuses(&inline, &stderr), ["CompPoly"], "{stderr}");
    assert_eq!(artifacts(&inline), artifacts(&project.0.join("out")));
}


#[test]
fn proof_pool_reconstructs_lazy_extension_state() {
    let extension = r#"module
public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic.BuiltinTactic
public import Lean.EnvExtension
public meta section
open Lean Elab Command
initialize lazyValues : SimplePersistentEnvExtension Nat (Array (Thunk Nat)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun xs n => xs.push (Thunk.mk fun _ => n + 1)
    addImportedFn := fun _ => #[]
  }
elab "push_lazy " n:num : command => do
  modifyEnv fun env => lazyValues.addEntry env n.getNat
"#;
    let mut source = proof_pool_module("public meta import CompPoly.Bivariate.Bytes");
    let start = source.find("theorem").unwrap();
    source.insert_str(start, "push_lazy 41\n");
    source.push_str(r#"
open Lean
theorem forceInProof : True := by
  run_tac
    let values := lazyValues.getState (← getEnv)
    unless values.map (·.get) == #[42] do throwError "wrong lazy state"
  trivial
run_meta do
  let values := lazyValues.getState (← getEnv)
  unless values.map (·.get) == #[42] do throwError "wrong command state"
push_lazy 99
theorem forceBoth : True := by
  run_tac
    let values := lazyValues.getState (← getEnv)
    unless values.map (·.get) == #[42, 100] do throwError "wrong extended state"
  trivial
"#);
    let project = check_project(&[("CompPoly.Bivariate.Bytes", extension), ("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

#[test]
fn proof_pool_decodes_imported_types_in_the_receiving_store() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic");
    source.push_str(r#"
private theorem headerUse : (show Prop from by
    run_tac Lean.recordExtraModUse `Init.Omega false
    exact True) := by trivial
theorem bodyUse : True := by
  run_tac Lean.recordExtraModUse `Init.Data.Bool false
  trivial
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

/// Only declaration-time environments of surviving constants can advance a worker.
/// An example and a command that restores its environment can both reuse names.
#[test]
fn proof_pool_discards_realizations_with_their_owners() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic\npublic meta import Lean.Elab.Command");
    source.push_str(r#"
open Lean Elab Command
example : Nat := 7
run_cmd do
  let inside ← withoutModifyingEnv do
    elabCommand (← `(command| def $(mkIdent `temporary):ident : Nat := 3))
    getEnv
  unless inside.areRealizationsEnabledForConst `temporary do throwError "lost temporary context"
  if (← getEnv).areRealizationsEnabledForConst `temporary then throwError "leaked temporary context"
run_meta do
  let env ← getEnv
  for n in [mkPrivateName env `_example, mkPrivateName env `_eval, `temporary] do
    if env.areRealizationsEnabledForConst n then throwError "leaked {n} on command thread"
def firstAfter : Nat := 1
theorem checkFirst : True := by
  run_tac do
    let env ← getEnv
    for n in [mkPrivateName env `_example, mkPrivateName env `_eval, `temporary] do
      if env.contains n || env.areRealizationsEnabledForConst n then throwError "leaked {n}"
    unless env.contains ``firstAfter do throwError "lost definition"
  trivial
example : Bool := true
run_cmd do
  withoutModifyingEnv <| elabCommand (← `(command| def $(mkIdent `temporary):ident : Bool := false))
def temporary : Bool := true
theorem checkSecond : True := by
  run_tac do
    let env ← getEnv
    if env.contains (mkPrivateName env `_example) then throwError "leaked example"
    unless env.areRealizationsEnabledForConst ``temporary do throwError "missing realization context"
  trivial
example : True := by trivial
theorem checkThird : True := by trivial
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
    assert_eq!(rows(&project.0.join("out"))[0]["workerProofs"], 63);
}

#[test]
fn proof_pool_selects_the_restored_declaration_context() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic\npublic meta import Lean.Elab.Command");
    source.push_str(r#"
open Lean Elab Command
meta section
deriving instance TypeName for String
end
run_cmd do
  let first ← withoutModifyingEnv do
    elabCommand (← `(command| def $(mkIdent `selected):ident : Nat := 7))
    getEnv
  let base ← getEnv
  elabCommand (← `(command| def $(mkIdent `selected):ident : Bool := true))
  setEnv base
  elabCommand (← `(command| def $(mkIdent `selected):ident : String := "other"))
  setEnv first
  withoutModifyingEnv <| elabCommand (← `(command| def $(mkIdent `sibling):ident : Nat := 9))
  elabCommand (← `(command| def $(mkIdent `retained):ident : Nat := 8))

meta def inspectBranch (key : String) : MetaM Unit := do
  if (← getEnv).contains `sibling then throwError "published a temporary declaration"
  for n in [`selected, `retained] do
    let view ← Meta.realizeValue n key do
      let env ← getEnv
      let some d := env.find? `selected | throwError "lost selected"
      let some k := env.toKernelEnv.find? `selected | throwError "lost kernel entry"
      let some a := env.findAsync? `selected | throwError "lost async entry"
      unless k.type == d.type && a.sig.get.type == d.type && a.constInfo.get.type == d.type do
        throwError "inconsistent views of selected"
      let missing := mkConst `sibling
      let .error (.unknownConstant checked who) := Kernel.check env {} (mkApp missing (mkConst `other))
        | throwError "expected an unknown constant"
      unless who == `sibling && (checked.find? `sibling).isNone &&
          (checked.find? `retained).isSome == (n == `retained) do
        throwError "kernel error in the wrong environment"
      let .error (.funExpected ..) := Kernel.check env {} (mkApp (mkConst ``Nat.zero) missing)
        | throwError "checked the argument before the function"
      unless (Kernel.whnf env {} missing).toOption == some missing &&
          (Kernel.isDefEq env {} missing missing).toOption == some true do
        throwError "unexpected lookup of a missing constant"
      return s!"{d.type.isConstOf ``Nat} {env.contains `sibling} {env.contains `retained}"
    let expected := if n == `selected then "true false false" else "true false true"
    unless view == expected do throwError "wrong environment for {n}: {view}"

theorem checkWorker : True := by
  run_tac inspectBranch "worker"
  trivial
run_meta inspectBranch "command"
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
    assert_eq!(rows(&project.0.join("out"))[0]["workerProofs"], 61);
}

#[test]
fn proof_pool_keeps_helpers_across_temporary_declarations() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic");
    source.push_str(r#"
theorem smallNat (n : Nat) (h : n < 1) : n = 0 := by omega
run_meta pure ()
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

#[test]
fn proof_pool_reserves_linter_names_on_the_command_thread() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic");
    source.push_str(r#"
run_meta do Lean.logInfo (toString (← Lean.mkAuxDeclName `match))
set_option Elab.async false
set_option Elab.async true in
theorem innerAsync : 0 < 1 := by omega
run_meta do Lean.logInfo (toString (← Lean.mkAuxDeclName `match))
set_option Elab.async true
run_meta do Lean.logInfo (toString (← Lean.mkAuxDeclName `match))
"#);
    let project = check_project(&[("CompPoly", &source)]);
    let out = project.0.join("out");
    assert_eq!(rows(&out)[0]["workerProofs"], 60);
    let messages = std::fs::read_to_string(out.join("CompPoly.messages")).unwrap();
    assert_eq!(messages, concat!(
        "69:0-69:8: info: _private.CompPoly.0.match_66\n",
        "73:0-73:8: info: _private.CompPoly.0.match_67\n",
        "75:0-75:8: info: _private.CompPoly.0.match_68\n",
    ));
}

/// Two proof branches and the command thread each record the use once.
/// A later proof sees the command's entry even if its worker ran a sibling.
#[test]
fn proof_pool_keeps_extra_module_uses_local_until_export() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic");
    source.push_str(r#"
theorem useFirst (n : Nat) (h : n < 1) : n = 0 := by omega
run_meta pure ()
theorem useSecond (n : Nat) (h : n < 1) : n = 0 := by omega
private def useMain (n : Nat) (h : n < 1) : Nat := by
  have hn : n = 0 := by omega
  exact (⟨n, hn⟩ : { x : Nat // x = 0 }).val
theorem useAfter (n : Nat) (h : n < 1) : n = 0 := by omega
"#);
    let module = "CompPoly.Data.Bytes.Bias";
    let project = check_project(&[
        (module, &source),
        ("CompPoly", include_str!("../fixtures/proof_branch_mod_use_root.lean")),
    ]);
    check_pool_output(&project, module);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert!(messages.contains("private Init.Omega uses 3"), "{messages}");
}

/// A command can wait for preceding proof entries without inheriting them in
/// its branch. The importer sees all three writes in declaration order.
#[test]
fn proof_pool_checked_module_uses_follow_declaration_order() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic\npublic meta import Lean.Elab.Command\npublic meta import Lean.Elab.Term\nimport all Lean.ExtraModUses");
    source.push_str(r#"
theorem firstRead : True := by
  run_tac Lean.recordExtraModUse `First false
  trivial

open Lean in
run_meta do
  let env ← getEnv
  let localUses := extraModUses.getEntries (asyncMode := .local) env
  let syncUses := extraModUses.getEntries (asyncMode := .sync) env
  if localUses.any (·.module == `First) then throwError "unexpected local dependency"
  unless (syncUses.filter (·.module == `First)).length == 1 do throwError "missing checked dependency"
  recordExtraModUse `Middle false

open Lean in
theorem rolledBackRead : ([] : List Nat).length = 0 := by
  run_tac do
    let before ← getEnv
    recordExtraModUse `Dropped false
    Elab.Tactic.evalTactic (← `(tactic| simp only [List.length_nil]))
    setEnv before

open Lean in
run_meta do
  let uses := extraModUses.getEntries (asyncMode := .sync) (← getEnv)
  if uses.any fun u => !u.isExported && [`Dropped, `Init.Data.List.Basic].contains u.module then
    throwError "a restored proof published a dependency"

open Lean in
theorem lastRead : ([] : List Nat).length = 0 := by
  run_tac do
    recordExtraModUse `Last false
    Elab.Tactic.evalTactic (← `(tactic| simp only [List.length_nil]))

open Lean in
run_meta do
  let uses := extraModUses.getEntries (asyncMode := .sync) (← getEnv)
  let kept := uses.filterMap fun u =>
    if !u.isExported && [`Dropped, `Last, `Init.Data.List.Basic].contains u.module then some u.module else none
  unless kept == [`Init.Data.List.Basic, `Last] do throwError m!"unexpected proof dependencies {kept}"

open Lean Elab
elab "nestedRead" : term => do
  recordExtraModUse `NestedCallback false
  return mkConst ``Name.anonymous

elab "elaborate_nested " t:term : command => Command.liftTermElabM do
  let _ ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
"#);
    let module = "CompPoly.Data.Bytes.Bias";
    let project = check_project(&[
        (module, &source),
        ("CompPoly", r#"module
import all CompPoly.Data.Bytes.Bias
public meta import Lean.Elab.Command
import all Lean.ExtraModUses

open Lean in
run_meta do
  let env ← getEnv
  let some i := env.getModuleIdx? `CompPoly.Data.Bytes.Bias | throwError "no module"
  let uses := getExtraModUses env i
  let modules := uses.filterMap fun u => if [`First, `Middle, `Last].contains u.module then some u.module else none
  unless modules == #[`First, `Middle, `Last] do throwError m!"unexpected dependency order {modules}"

open Lean
elaborate_nested (do
  let _ := nestedRead
  let _ := ``List.length_nil
  pure () : CoreM Unit)
run_meta do
  let env ← getEnv
  for mode in [EnvExtension.AsyncMode.local, .sync] do
    let uses := extraModUses.getEntries (asyncMode := mode) env
    let nested := uses.filter (·.module == `NestedCallback)
    unless nested.length == 1 do throwError "expected one dependency from nested elaboration"
"#),
    ]);
    check_pool_output(&project, module);
}

/// Specializations are shared through the checked compiler state even
/// when neither the caller nor a later proof has a local cache entry.
#[test]
fn proof_pool_specializations_follow_the_checked_environment() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic\npublic meta import Lean.Compiler.LCNF.Specialize");
    source.push_str(r#"
open Lean Compiler.LCNF.Specialize
run_meta do
  let branch ← (← getEnv).promiseChecked
  setEnv branch.asyncEnv
  cacheSpec (mkConst `myKey) `mySpec
  branch.commitChecked (← getEnv)
  setEnv branch.mainEnv
run_meta do
  unless (← findSpecCache? (mkConst `myKey)) == some `mySpec do
    throwError "missing checked specialization"
theorem writeSpec : True := by
  run_tac cacheSpec (mkConst `proofKey) `proofSpec
  trivial
theorem readSpec : True := by
  run_tac do
    unless (← findSpecCache? (mkConst `myKey)) == some `mySpec do
      throwError "proof lost a compiler specialization"
    unless (← findSpecCache? (mkConst `proofKey)) == some `proofSpec do
      throwError "proof lost a sibling specialization"
  trivial
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

/// A promiseChecked branch contributes to the checked list without
/// populating the local membership set, on both sides of a proof join.
#[test]
fn proof_pool_checked_dependencies_keep_their_branch() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic\nimport all Lean.ExtraModUses");
    source.push_str(r#"
open Lean
theorem beforeCompile : True := by
  run_tac recordExtraModUse `First false
  trivial

inductive Choice where
  | yes | no | unknown | missing

run_meta do
  let env ← getEnv
  let hasPrelude := fun (e : ExtraModUse) => e.isExported && e.module == `Init.Prelude
  if (extraModUses.getEntries (asyncMode := .local) env).any hasPrelude then
    throwError "compiler dependency on main branch"
  unless (extraModUses.getEntries (asyncMode := .sync) env).any hasPrelude do
    throwError "missing compiler dependency"
  recordExtraModUse `LeftMain false
  let branch ← (← getEnv).promiseChecked
  setEnv branch.asyncEnv
  recordExtraModUse `Compiler false
  branch.commitChecked (← getEnv)
  setEnv branch.mainEnv
  recordExtraModUse `RightMain false

theorem afterCompile : True := by
  run_tac do
    let env ← getEnv
    if (extraModUses.getEntries (asyncMode := .local) env).any (·.module == `Compiler) then
      throwError "proof inherited a checked-only dependency"
    unless (extraModUses.getEntries (asyncMode := .sync) env).any (·.module == `Compiler) do
      throwError "proof lost a checked dependency"
    let branch ← env.promiseChecked
    setEnv branch.asyncEnv
    recordExtraModUse `Nested false
    branch.commitChecked (← getEnv)
    setEnv branch.mainEnv
  trivial

theorem sibling : True := by
  run_tac do
    let env ← getEnv
    let entries := extraModUses.getEntries (asyncMode := .sync) env
    unless entries.any (·.module == `Nested) do
      throwError "sibling did not observe the checked proof"
  trivial

run_meta do
  let env ← getEnv
  let tracked := [`First, `LeftMain, `Compiler, `RightMain, `Nested]
  let selected := fun (entries : List ExtraModUse) => (entries.map (·.module)).filter tracked.contains
  let here := selected (extraModUses.getEntries (asyncMode := .local) env)
  unless here.reverse == [`LeftMain, `RightMain] do
    throwError "unexpected local dependencies {here}"
  let checked := selected (extraModUses.getEntries (asyncMode := .sync) env)
  unless checked.reverse == tracked do
    throwError "unexpected checked dependencies {checked}"
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

/// `Nat.shiftLeft` with base `0` and `Nat.pow` with base `0`/`1` or exponent `0` take fast paths
/// without overflowing `usize` on huge `BigInt` shift/exponent operands.
#[test]
fn nat_shift_left_and_pow_fast_paths() {
    check_project(&[("Aeneas", include_str!("../fixtures/nat_shift_pow_fast_paths.lean"))]);
}

/// Dynamically added `@[extern]` IR declarations link against imported `@[export]` symbols.
#[test]
fn dynamic_extern_links_imported_export_symbol() {
    check_project(&[("Aeneas", include_str!("../fixtures/export_extern_link.lean"))]);
}

/// The defProp linter needs the private command view to see a private
/// definition at all and to see a public definition as more than an axiom.
#[test]
fn proof_pool_linter_sees_the_command_definitions() {
    let mut source = proof_pool_module("public import Init");
    source.push_str("private def poolPrivate : True := by trivial\ndef poolPublic : True := by trivial\n");
    let project = check_project(&[("CompPoly", &source)]);
    let out = project.0.join("out");
    assert_eq!(rows(&out)[0]["workerProofs"], 60);
    let messages = std::fs::read_to_string(out.join("CompPoly.messages")).unwrap();
    let expected = ["poolPrivate", "poolPublic"].map(|name| {
        format!("Definition `{name}` is a proposition; use `theorem` instead of `def`")
    });
    let warnings: Vec<_> = messages.lines().filter_map(|line| line.split_once("warning: ").map(|(_, m)| m)).collect();
    assert_eq!(warnings, expected, "{messages}");
}

/// Records replayed from earlier commands precede the current proof's
/// native callbacks, even when both use the same persistent extension.
#[test]
fn proof_pool_local_records_start_at_the_command_boundary() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic\nimport all Lean.ExtraModUses");
    source.push_str(r#"
theorem firstRead : True := by
  run_tac Lean.recordExtraModUse `First false
  trivial
run_meta pure ()
run_meta Lean.recordExtraModUse `Middle false
def project (x : Option Nat) : Option Nat :=
  match x with | some n => some n | none => none
theorem testSome {a : Nat} {x : Option Nat} : (project x = some a) ↔ x = some a := by
  cases x <;> grind [project]
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

/// A doc elaborator in a later command revisits a term whose dependency
/// is already in a checked proof, but is new to its own branch.
#[test]
fn proof_pool_doc_terms_diff_the_local_extension() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic\nimport all Lean.ExtraModUses");
    source.push_str(r#"
theorem useWF : True := by
  run_tac Lean.recordExtraModUse `Init.WF false
  trivial
run_meta pure ()
run_meta Lean.recordExtraModUse `Middle false
set_option doc.verso true
/-- See {lean}`Acc Nat.lt 0` and {lean}`Acc Nat.lt 0`. -/
def wfTest : Prop := True
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

/// A worker expanding a syntax quotation uses the parser view of its
/// command, including a syntax kind registered after the pool started.
#[test]
fn proof_pool_quoted_tactic_sees_command_syntax() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic");
    source.push_str(r#"
theorem beforeSyntax : True := by
  run_tac do Lean.Elab.Tactic.evalTactic (← `(tactic|trivial))
macro "finishGoal" : tactic => `(tactic|trivial)
theorem afterSyntax : True := by
  run_tac do Lean.Elab.Tactic.evalTactic (← `(tactic|finishGoal))
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

#[test]
fn proof_pool_reads_the_elaborated_and_checked_proof() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic\npublic meta import Lean.Util.CollectAxioms");
    source.push_str(r#"
open Lean
axiom proofPoolAxiom : True
theorem proofPoolPrior : True := proofPoolAxiom
theorem proofPoolRead : True := by
  run_tac do
    let .thmInfo thm ← getConstInfo ``proofPoolPrior | throwError "expected theorem"
    unless thm.value.isConstOf ``proofPoolAxiom do throwError "wrong proof {thm.value}"
    let axs ← collectAxioms ``proofPoolPrior
    unless axs == #[``proofPoolAxiom] do throwError "wrong axioms {axs}"
  trivial
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

/// Lean's unused-variables linter skips a command whose proof logged an
/// error. The next command still gets its own warning.
#[test]
fn proof_pool_linter_inherits_only_this_commands_messages() {
    let source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic");
    let project = fixture(&[("CompPoly", &source)]);
    let mut failing = source;
    failing.push_str(r#"
theorem wrong (h : True) (n : Nat) : n = n := by exact nope
theorem fine (h : True) (n : Nat) : n = n := by rfl
#check missingOnLaterCommand
"#);
    std::fs::write(project.0.join("CompPoly.lean"), failing).unwrap();
    let out = project.0.join("out");
    let result = build(&project, &out, "CompPoly", &[]);
    let stderr = String::from_utf8_lossy(&result.stderr);
    let row = rows(&out).into_iter().find(|r| r["module"] == "CompPoly").unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!(row["status"], "failed", "{row}\n{stderr}");
    assert_eq!(row["line"], 69, "{row}");
    assert!(row["workerProofs"].as_u64().unwrap_or_default() >= 62, "{row}");
    let log = std::fs::read_to_string(out.join("CompPoly.messages")).unwrap();
    assert_eq!(log.matches("Unknown identifier `nope`").count(), 1, "{log}");
    assert!(log.contains("missingOnLaterCommand"), "{log}");
    assert_eq!(log.matches("is not explicitly referenced").count(), 1, "{log}");
    assert!(log.contains("70:14-70:15: warning: Variable name `h`"), "{log}");
}

/// The checked branch adds a proof dependency before an elaborator
/// forwards several declarations sharing a compiler specialization.
#[test]
fn proof_pool_checked_extensions_keep_forwarded_ir() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic\npublic meta import Lean.Elab.Command\nimport all Lean.ExtraModUses");
    source.push_str(r#"
open Lean Elab Command
theorem poolUses : True := by
  run_tac Lean.recordExtraModUse `First false
  trivial
run_cmd do
  for i in [0:3] do
    let name := mkIdent <| Name.mkSimple s!"many{i}"
    elabCommand (← `(command| @[expose] def $name (x : List Nat) := x.map Nat.succ))
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

#[test]
fn proof_pool_checked_prefix_includes_private_dependencies() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic");
    source.push_str(r#"
theorem earlier : 1 < 3 := by decide +kernel
theorem later : 2 < 5 := by decide +kernel
private theorem header : (by
  first
  | have _h : 14 < 19 := by decide +kernel
    fail "rollback"
  | skip
  have _h : 2 < 5 := by decide +kernel
  exact 11 < 19) := by decide +kernel
theorem paired : 8 < 13 ∧ 4 < 11 := by
  constructor
  · decide +kernel
  · decide +kernel
theorem arithmetic (n : Nat) : n < n + 2 := by omega
run_meta pure ()
theorem joined : 3 < 7 := by decide +kernel
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

#[test]
fn proof_pool_lints_runtime_local_custom_info() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic");
    source.push_str(r#"
structure ProofNote where
  cell : IO.Ref Nat
  deriving TypeName
theorem withNote : True := by
  run_tac do
    let cell ← IO.mkRef 0
    Lean.Elab.pushInfoLeaf (.ofCustomInfo { stx := ← Lean.getRef, value := Dynamic.mk (ProofNote.mk cell) })
  trivial
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

/// A header and proof may both hold runtime-local values. The proof's
/// diagnostics precede the linter's, including on the command runtime.
#[test]
fn proof_pool_lints_local_headers_and_lazy_diagnostics() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic");
    source.push_str(r#"
open Lean
structure ProofNote where
  cell : IO.Ref Nat
  deriving TypeName
theorem twoNotes (h : True) : (by
  run_tac do
    let cell ← IO.mkRef 0
    Elab.pushInfoLeaf (.ofCustomInfo { stx := ← getRef, value := Dynamic.mk (ProofNote.mk cell) })
  exact True) := by
  run_tac do
    let cell ← IO.mkRef 0
    Elab.pushInfoLeaf (.ofCustomInfo { stx := ← getRef, value := Dynamic.mk (ProofNote.mk cell) })
    logWarning "proof with custom info"
  trivial
theorem lazyDiagnostic (k : True) : True := by
  run_tac do
    let cell ← IO.mkRef (7 : Nat)
    logWarning <| MessageData.ofLazyM do
      let n ← cell.get
      return m!"proof with cell {n}"
  trivial
"#);
    let project = check_project(&[("CompPoly", &source)]);
    let out = project.0.join("out");
    let row = rows(&out).pop().unwrap();
    assert!(row["workerProofs"].as_u64().unwrap_or_default() >= 61, "{row}");
    let log = std::fs::read_to_string(out.join("CompPoly.messages")).unwrap();
    let warnings: Vec<_> = log.lines().filter_map(|line| line.split_once(": warning: ").map(|(_, text)| text)).collect();
    assert_eq!(warnings, [
        "proof with custom info", "Variable name `h` is not explicitly referenced.",
        "proof with cell 7", "Variable name `k` is not explicitly referenced.",
    ], "{log}");
}

/// A command's attribute and its proof can each keep a runtime-local value.
/// The linter reads the diagnostics from both, in declaration order.
#[test]
fn proof_pool_linters_see_helpers_on_their_theorems_branch() {
    let linter = r#"module
public import Lean.Elab.Command
public meta import Lean.Elab.Command
public meta section
open Lean Elab

initialize Command.addLinter {
  name := `checkBranches
  run := fun stx => do
    if stx.isOfKind ``Lean.Parser.Command.declaration && stx[1][1][0].getId ∈ [`beforeCommit, `afterCommit] then
      let env ← getEnv
      let some (.thmInfo t) := env.find? `earlier | throwError "expected earlier"
      let mut found := false
      for n in t.value.getUsedConstants do
        if !env.containsOnBranch n then
          unless env.contains n && (env.find? n).isSome do throwError "missing helper {n}"
          found := true
      unless found do throwError "expected a helper on the proof branch"
      logInfo m!"checked {stx[1][1][0].getId}"
}
"#;
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic\npublic meta import CompPoly.Bivariate.Bytes");
    source.push_str(r#"
theorem earlier (n : Nat) : True := by
  match n with
  | 0 => trivial
  | _ => trivial
theorem beforeCommit : True := by trivial
run_meta pure ()
theorem afterCommit : True := by trivial
"#);
    let project = check_project(&[("CompPoly.Bivariate.Bytes", linter), ("CompPoly", &source)]);
    let output = project.0.join("out");
    let row = rows(&output).into_iter().find(|row| row["module"] == "CompPoly").unwrap();
    assert!(row["workerProofs"].as_u64().unwrap_or_default() >= 60, "{row}");
    let log = std::fs::read_to_string(output.join("CompPoly.messages")).unwrap();
    let lines: Vec<_> = log.lines().filter_map(|line| line.split_once(": ").map(|(_, text)| text)).collect();
    assert_eq!(lines, ["info: checked beforeCommit", "info: checked afterCommit"]);
}

#[test]
fn proof_pool_lints_an_attribute_and_a_proof_with_local_values() {
    let attributes = r#"module
public import Lean.Elab.Command
public meta import Lean.Elab.Command
public meta section
open Lean Elab

syntax (name := lazyHeader) "lazy_header" : attr
initialize registerBuiltinAttribute {
  name := `lazyHeader
  descr := "capture a private reference in an attribute diagnostic"
  add := fun _ _ _ => do
    let cell ← IO.mkRef (41 : Nat)
    logWarning <| MessageData.ofLazyM do
      let x ← cell.get
      return m!"attribute cell {x}"
}

initialize Command.addLinter {
  name := `readMessages
  run := fun _ => do
    for m in (← get).messages.reportedPlusUnreported.toList do
      if m.severity == .warning then
        logInfo m!"inherited: {← m.data.toString}"
}
"#;
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic\npublic meta import CompPoly.Bivariate.Bytes");
    source.push_str(r#"
open Lean
structure ProofNote where
  cell : IO.Ref Nat
  deriving TypeName
@[lazy_header]
theorem withAttribute (n : Nat) : n = n := by
  run_tac do
    let cell ← IO.mkRef 0
    Elab.pushInfoLeaf (.ofCustomInfo { stx := ← getRef, value := Dynamic.mk (ProofNote.mk cell) })
    logWarning m!"proof target {← Elab.Tactic.getMainTarget}"
  rfl

macro "addAttributedProof" : command => `(
  theorem lateAttribute : True := by
    run_tac do
      let cell ← IO.mkRef 0
      Elab.pushInfoLeaf (.ofCustomInfo { stx := ← getRef, value := Dynamic.mk (ProofNote.mk cell) })
      logWarning "macro proof"
    trivial
  attribute [lazy_header] lateAttribute)
addAttributedProof
"#);
    let project = check_project(&[("CompPoly.Bivariate.Bytes", attributes), ("CompPoly", &source)]);
    let output = project.0.join("out");
    let row = rows(&output).into_iter().find(|row| row["module"] == "CompPoly").unwrap();
    assert!(row["workerProofs"].as_u64().unwrap_or_default() >= 60, "{row}");
    let log = std::fs::read_to_string(output.join("CompPoly.messages")).unwrap();
    let lines: Vec<_> = log.lines().filter_map(|line| line.split_once(": ").map(|(_, text)| text)).collect();
    assert_eq!(lines, [
        "warning: attribute cell 41",
        "warning: proof target n = n",
        "info: inherited: attribute cell 41",
        "info: inherited: proof target n = n",
        "warning: attribute cell 41",
        "warning: macro proof",
        "info: inherited: attribute cell 41",
        "info: inherited: macro proof",
    ], "{log}");
}

/// A theorem's signature is committed before the body is elaborated. When
/// commitConst fails, Lean keeps that signature, supplies fallback info
/// for the full declaration, and leaves the checked environment alone.
#[test]
fn proof_pool_abandoned_theorem_has_only_a_signature() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic\npublic meta import Lean.Util.CollectAxioms");
    source.push_str(r#"
open Lean
universe u
theorem earlier : True := by trivial
theorem later : True := by
  run_tac do
    let e ← getEnv
    let some sig := e.findConstVal? ``earlier | throwError "no signature"
    logInfo m!"sig {sig.levelParams} {sig.type}"
    let some (.thmInfo t) := e.find? ``earlier | throwError "no theorem"
    logInfo m!"info {t.levelParams} {t.type} {t.value}"
    let some a := e.findAsync? ``earlier | throwError "no async theorem"
    logInfo m!"async {a.sig.get.type} {a.constInfo.get.type}"
    logInfo m!"axioms {← collectAxioms ``earlier}"
  trivial
#check earlier
theorem usesEarlier (h : True) : True := by
  run_tac logWarning "proof warning"
  exact earlier
#check usesEarlier
set_option Elab.async false
theorem inlineDecl : True := by
  run_tac logInfo "inline"
  exact earlier
#check inlineDecl
"#);
    let project = fixture(&[("CompPoly", &source)]);
    let failing = source.replace("earlier : True := by trivial",
        "earlier : True := (fun (_ : Type u) => True.intro) (ULift.{u} Unit)");
    std::fs::write(project.0.join("CompPoly.lean"), failing).unwrap();
    let out = project.0.join("out");
    let result = build(&project, &out, "CompPoly", &[]);
    let row = rows(&out).pop().unwrap_or_else(|| panic!("{}", String::from_utf8_lossy(&result.stderr)));
    assert_eq!(row["status"], "failed", "{row}");
    assert!(row["workerProofs"].as_u64().unwrap_or_default() >= 62, "{row}");
    assert_eq!(row["runtimeSwallowed"], 0, "{row}");
    let log = std::fs::read_to_string(out.join("CompPoly.messages")).unwrap();
    let lines: Vec<_> = log.lines().filter_map(|line| line.split_once(": ").map(|(_, text)| text)).collect();
    assert_eq!(lines, [
        "error: AddConstAsyncResult.commitConst: constant has level params [u] but expected []",
        "info: sig [] True",
        "info: info [] sorry sorry",
        "info: async True sorry",
        "info: axioms []",
        "info: earlier : True",
        "warning: proof warning",
        "error: (kernel) unknown constant 'earlier'",
        "info: usesEarlier (h : True) : True",
        "info: inline",
        "error: (kernel) unknown constant 'earlier'",
        "info: inlineDecl : True",
    ], "{log}");
}

/// Instance keys depend on the signature even when full information is
/// unavailable. The exported axiom also keeps its type for attribute checks.
#[test]
fn proof_pool_preserves_the_two_instance_views_after_commit_failure() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic");
    source.push_str(r#"open Lean
universe u

class PoolClass : Prop where done : True

@[instance] private theorem inst : PoolClass :=
  PoolClass.mk True.intro
#synth PoolClass

@[default_instance] private theorem privateDefault : PoolClass :=
  PoolClass.mk True.intro
@[default_instance] theorem publicDefault : PoolClass :=
  PoolClass.mk True.intro
#check privateDefault
#check publicDefault
"#);
    let project = fixture(&[("CompPoly", &source)]);
    let failing = source.replace("PoolClass.mk True.intro",
        "(fun (_ : Type u) => PoolClass.mk True.intro) (ULift.{u} Unit)");
    std::fs::write(project.0.join("CompPoly.lean"), failing).unwrap();
    let out = project.0.join("out");
    let result = build(&project, &out, "CompPoly", &[]);
    let row = rows(&out).pop().unwrap_or_else(|| panic!("{}", String::from_utf8_lossy(&result.stderr)));
    assert_eq!(row["status"], "failed", "{row}");
    assert!(row["workerProofs"].as_u64().unwrap_or_default() >= 63, "{row}");
    let log = std::fs::read_to_string(out.join("CompPoly.messages")).unwrap();
    let commit = "error: AddConstAsyncResult.commitConst: constant has level params [u] but expected []";
    let lines: Vec<_> = log.lines().filter_map(|line| line.split_once(": ").map(|(_, text)| text)).collect();
    assert_eq!(lines, [
        commit,
        "info: inst",
        "error: invalid default instance `privateDefault`, it has type `(sorryAx ...)`, but `sorryAx` is not a type class",
        commit,
        commit,
        "info: privateDefault : PoolClass",
        "info: publicDefault : PoolClass",
    ], "{log}");
}

/// Generated evaluation code and named meta declarations share the declaration's realization memo.
#[test]
fn scoped_evaluations_preserve_specialized_realizations() {
    check_project(&[("CompPoly", r#"module
public meta import Lean.Elab.Tactic.BuiltinTactic
public section
open Lean
meta section
deriving instance TypeName for String
deriving instance TypeName for Nat
end
def subject := 42
run_meta do
  let v ← Meta.realizeValue `subject "key" (pure 11 : MetaM Nat)
  let w ← Meta.realizeValue `subject "key" (pure 22 : MetaM Nat)
  unless v == 11 && w == v do throwError "expected the same cached value"
@[noinline] meta def realizeNat (n : Nat) : MetaM Nat :=
  Meta.realizeValue `subject "key" (pure n)
run_meta do
  unless (← realizeNat 33) == 11 do throwError "lost the cached value in a later evaluation"
"#)]);
}

/// The proof's local equation options and realization environment do not enter the command branch.
#[test]
fn proof_pool_keeps_theorem_realizations_on_the_proof_branch() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic\npublic meta import Lean.Meta.Eqns");
    source.push_str(r#"
open Lean
set_option backward.defeqAttrib.useBackward true in
theorem subject : True := by trivial
meta def checkBranch : MetaM Unit := do
  for n in [`poolAdd0, `subject] do
    if (← getEnv).areRealizationsEnabledForConst n then throwError "unexpected realization context {n}"
    Meta.withEqnOptions n do
      if (← getOptions).getBool `backward.defeqAttrib.useBackward false then
        throwError "unexpected equation options {n}"
run_meta checkBranch
theorem observeSubject : True := by
  run_tac checkBranch
  trivial
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

#[test]
fn proof_pool_keeps_checked_children_through_header_rollback() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic\npublic meta import Lean.Util.CollectAxioms");
    source.push_str(r#"
open Lean
axiom proofBranchAxiom : True
theorem earlier (n : Nat) : True := by
  match n with
  | 0 => exact proofBranchAxiom
  | _ => trivial
private theorem header : (by
  first
  | run_tac do
      let e ← getEnv
      unless (Kernel.check e {} (mkConst ``earlier)).isOk do failure
      let _ ← collectAxioms ``earlier
    fail "rollback"
  | skip
  run_tac do
    let e ← getEnv
    let .thmInfo t ← getConstInfo ``earlier | failure
    unless (Kernel.check e {} (mkConst ``earlier)).isOk do throwError "bad kernel prefix"
    for n in t.value.getUsedConstants do
      unless (e.find? n).isSome && (e.toKernelEnv.find? n).isSome do throwError "lost {n}"
    let axs ← collectAxioms ``earlier
    unless axs == #[``proofBranchAxiom] do throwError "wrong axioms {axs}"
  exact True) := by trivial
theorem afterRollback : True := by
  run_tac do
    let axs ← collectAxioms ``earlier
    unless axs == #[``proofBranchAxiom] do throwError "lost dependency {axs}"
  trivial
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

#[test]
fn proof_pool_retains_matcher_info_in_a_header_message() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic");
    source.push_str(r#"
open Lean
theorem earlier (n : Nat) : True := by
  match n with
  | 0 => trivial
  | _ => trivial
private theorem later : (by
  run_tac do
    let .thmInfo t ← getConstInfo ``earlier | failure
    logInfo m!"header {t.value}"
  exact True) := by trivial
"#);
    let project = check_project(&[("CompPoly", &source)]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert!(messages.contains("match n with"), "{messages}");
}

#[test]
fn proof_pool_shares_the_declaration_realization_map() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic");
    source.push_str(r#"
open Lean
deriving instance TypeName for String
deriving instance TypeName for Nat
deriving instance TypeName for Lean.Expr
structure SharedValue where
  cell : IO.Ref Nat
  deriving TypeName

set_option pp.universes true in
def origin : Nat := 7
def laterDecl : Nat := origin

run_meta do
  for n in [`origin, `Nat.succ] do
    let _ ← Meta.realizeValue n "byCommand" (pure 11 : MetaM Nat)

theorem readMaps : True := by
  run_tac do
    for n in [`origin, `Nat.succ] do
      let x ← Meta.realizeValue n "byCommand" (pure 22 : MetaM Nat)
      unless x == 11 do throwError "command memo lost for {n}"
      let s ← Meta.realizeValue n "byWorker" do
        return SharedValue.mk (← IO.mkRef 0)
      s.cell.set 77
      let _ ← Meta.realizeValue n "expression" (pure (mkNatLit 33) : MetaM Expr)
    let view ← Meta.realizeValue `origin "view" do
      let env ← getEnv
      let opts ← getOptions
      return s!"{env.contains `origin} {env.contains `laterDecl} {opts.getBool `pp.universes false}"
    unless view == "true false true" do throwError "wrong environment {view}"
  trivial

run_meta do
  let _ ← getConstInfo ``readMaps
  for n in [`origin, `Nat.succ] do
    let s ← Meta.realizeValue n "byWorker" do
      return SharedValue.mk (← IO.mkRef 0)
    unless (← s.cell.get) == 77 do throwError "worker memo lost for {n}"
    let e ← Meta.realizeValue n "expression" (pure (mkNatLit 44) : MetaM Expr)
    unless e == mkNatLit 33 do throwError "worker expression lost for {n}"
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

#[test]
fn proof_pool_looks_up_reserved_names_across_branches() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic\npublic meta import Lean.Meta.Match.MatchEqsExt\npublic meta import Lean.Meta.Eqns\npublic meta import Lean.Compiler.IR.CompilerM");
    source.push_str(r#"
open Lean
@[expose] def subject (x : Nat) := x + 1
meta def checkLookup : MetaM Unit := do
  let env ← getEnv
  let n := `subject.eq_1
  for e in [env, env.setExporting true] do
    for skip in [true, false, true] do
      let visible := !skip
      guard (e.contains n skip == visible)
      guard ((e.find? n skip).isSome == visible)
      guard ((e.findAsync? n skip).isSome == visible)
      guard ((e.findConstVal? n skip).isSome == visible)
      guard ((e.findTask n skip).get.isSome == visible)
theorem makeEquation : True := by
  run_tac do
    let some _ ← Meta.getEqnsFor? `subject | failure
  trivial
theorem readEquation : (by
  run_tac checkLookup
  exact True) := by
  run_tac checkLookup
  trivial
run_meta checkLookup

run_meta do
  let some _ ← Meta.getEqnsFor? `subject | failure

theorem adoptedEquation : True := by
  run_tac do
    let env ← getEnv
    let n := `subject.eq_1
    unless env.containsOnBranch n && env.contains n && (env.find? n).isSome do
      throwError "main-branch realization lost after command reset"
  trivial

meta def checkSplit (splitter : Name) (direct reserved : Bool) : MetaM Unit := do
  let env ← getEnv
  let n := mkPrivateName env splitter
  for e in [env, env.setExporting true] do
    guard (!e.containsOnBranch n)
    for skip in [true, false, true] do
      let visible := (direct && !e.isExporting) || (reserved && !skip)
      guard (e.contains n skip == visible)
      guard ((e.find? n skip).isSome == visible)
      guard ((e.findConstVal? n skip).isSome == visible)
      guard ((e.findAsync? n skip).isSome == visible)

set_option backward.privateInPublic true in
private theorem privateHeader (n : Nat) : (match n with | 0 => True | _ => True) := by
  split
  · run_tac do
      let e := (← getEnv).setExporting true
      let n := mkPrivateName e `privateHeader.match_1.splitter
      guard (e.containsOnBranch n && e.contains n && Compiler.LCNF.isDeclPublic e n)
    trivial
  · trivial

theorem afterPrivate : True := by
  run_tac checkSplit `privateHeader.match_1.splitter false false
  run_tac do
    let e ← getEnv
    let n := mkPrivateName e `privateHeader.match_1.splitter
    guard (Compiler.LCNF.isDeclPublic e n && (IR.getDecls e).any (·.name == n))
  trivial

theorem publicHeader (n : Nat) : (match n with | 0 => True | _ => True) := by
  split <;> trivial

theorem afterPublic : True := by
  run_tac checkSplit `publicHeader.match_1.splitter false true
  trivial

theorem proofMatch (n : Nat) : True := by
  have _h : (match n with | 0 => True | 1 => True | _ => True) := by split <;> trivial
  trivial

theorem afterProof : True := by
  run_tac checkSplit `proofMatch.match_1_1.splitter true false
  trivial

run_meta do
  checkSplit `privateHeader.match_1.splitter false false
  checkSplit `publicHeader.match_1.splitter false true
  checkSplit `proofMatch.match_1_1.splitter true false
  let e ← getEnv
  let n := mkPrivateName e `privateHeader.match_1.splitter
  guard (Compiler.LCNF.isDeclPublic e n)
  for view in [e, e.setExporting true] do
    guard (!(view.contains n false) && (view.findAsync? n).isNone)

@[expose] def selectBranch (n : Nat) : Nat := match n with
  | 0 => 2
  | k+1 => k

theorem resumeCaller : True := by
  run_tac do
    let x ← Meta.mkFreshExprMVar (mkConst `Nat)
    let _ ← Meta.Match.getEquationsFor `selectBranch.match_1
    guard (← Meta.isDefEq x (mkNatLit 2))
    guard ((← instantiateMVars x) == mkNatLit 2)
  trivial
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

#[test]
fn proof_pool_applies_lifted_attributes_in_the_proof_context() {
    let attributes = r#"module
public import Lean.Elab.Command
public meta import Lean.Elab.Command
public meta import Lean.Meta.Eqns
public meta section
open Lean Elab Meta

syntax (name := observeLocal) "observeLocal" : attr
initialize registerBuiltinAttribute {
  name := `observeLocal
  descr := "read a lifted declaration's realization context"
  applicationTime := .afterCompilation
  add := fun decl _ _ => MetaM.run' do
    let _ ← getConstInfo decl
    let saved ← Meta.withEqnOptions decl do
      return (← getOptions).getBool `backward.defeqAttrib.useBackward false
    logInfo m!"realizations {(← getEnv).areRealizationsEnabledForConst decl} options {saved}"
}
"#;
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic\npublic meta import CompPoly.Bivariate.Bytes");
    source.push_str(r#"
open Lean
set_option backward.defeqAttrib.useBackward true in
theorem withWhere : True := localProof
where
  @[observeLocal] localProof : True := by trivial
set_option backward.defeqAttrib.useBackward true in
theorem withLet : True := by
  let rec @[observeLocal] localProof : True := by trivial
  exact localProof
run_meta do
  for n in [``withWhere.localProof, ``withLet.localProof] do
    if (← getEnv).areRealizationsEnabledForConst n then throwError "context escaped for {n}"
    Meta.withEqnOptions n do
      if (← getOptions).getBool `backward.defeqAttrib.useBackward false then throwError "options escaped for {n}"
"#);
    let project = check_project(&[("CompPoly.Bivariate.Bytes", attributes), ("CompPoly", &source)]);
    let out = project.0.join("out");
    let row = rows(&out).into_iter().find(|row| row["module"] == "CompPoly").unwrap();
    assert!(row["workerProofs"].as_u64().unwrap_or_default() >= 62, "{row}");
    let log = std::fs::read_to_string(out.join("CompPoly.messages")).unwrap();
    let lines: Vec<_> = log.lines().filter_map(|line| line.split_once(": ").map(|(_, text)| text)).collect();
    assert_eq!(lines, ["info: realizations true options true"; 2], "{log}");
}

#[test]
fn proof_pool_keeps_compiler_hints_with_their_cliques() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic\npublic meta import Lean.Elab.Command\npublic meta import Lean.Compiler.IR.CompilerM\npublic meta import Lean.Compiler.InlineAttrs\nimport all Lean.ExtraModUses");
    source.push_str(r#"
open Lean
@[specialize] def halveLoop (f : Nat → Nat) (k x : Nat) : Nat :=
  if k = 0 then x else halveLoop f (k-1) (f (x / 2))
termination_by k

def useLoop (k x : Nat) : Nat := halveLoop Nat.succ k x

run_meta do
  let env ← getEnv
  let ir := IR.declMapExt.getState env
  unless ir.contains `halveLoop._at_.useLoop.spec_0 do
    throwError "expected the recursive loop to specialize"
  let uses := extraModUses.getEntries (asyncMode := .sync) env
  unless uses.any (fun u => u.module == `Init.Data.Nat.Bitwise.Basic && u.isExported && !u.isMeta) do
    throwError "expected the compiler's public import for the division by two"

mutual
def scalar (x : Nat) : Nat := x + 1
def segment (xs : List Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => scalar x + segment rest
termination_by sizeOf xs
end

run_meta do
  let env ← getEnv
  let mut found := false
  for (n, _) in env.constants.map₂.toList do
    if let .str _ "splitter" := n then
      unless (Compiler.getInlineAttribute? env n).isSome do throwError "missing inline attribute on {n}"
      found := true
  unless found do throwError "expected a generated splitter"

@[expose] def descendInt (n : Nat) (k : Int) : Int :=
  match n with
  | 0 => 0
  | j+1 => match k with
    | 0 => 0
    | .ofNat m => descendInt j (Int.ofNat (m+1))
    | .negSucc m => descendInt j (Int.ofNat m)
termination_by n

run_meta do
  let env ← getEnv
  let ir := IR.declMapExt.getState env
  let splitter := mkPrivateName env `descendInt.match_1.splitter._redArg._closed_0
  unless ir.contains `descendInt._closed_0 && ir.contains splitter do
    throwError "expected independent closed terms for the recursive definition and its splitter"
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

#[test]
fn proof_pool_compiles_lifted_cliques_once() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic");
    source.push_str(r#"
set_option trace.compiler.ir.result true
theorem outerChain (x : Nat) : True := by
  let _ := chain x
  trivial
where
  twice : Nat → Nat
    | 0 => 0
    | n + 1 => twice n + 2
  grow (n : Nat) : Nat := twice n + 4
  chain (n : Nat) : Nat := twice n + grow n
"#);
    let project = check_project(&[("CompPoly", &source)]);
    let out = project.0.join("out");
    let inline = project.0.join("inline");
    let stderr = run_build(&project, &inline, "CompPoly", &[("LEAP_PROFILE_BUILD", "1".into())]);
    assert_eq!(statuses(&inline, &stderr), ["CompPoly"], "{stderr}");
    assert_eq!(rows(&out)[0]["workerProofs"], 61);
    let messages = |d: &std::path::Path| std::fs::read_to_string(d.join("CompPoly.messages")).unwrap();
    let log = messages(&out);
    assert_eq!(log.matches("[Compiler.IR] [result]").count(), 3, "{log}");
    assert_eq!(log, messages(&inline));
    assert_eq!(artifacts(&out), artifacts(&inline));
}

#[test]
fn proof_pool_publishes_lifted_equation_info() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic\npublic meta import Lean.Elab.Command\npublic meta import Lean.Elab.PreDefinition.Structural.Eqns\npublic meta import Lean.Elab.PreDefinition.WF.Eqns\npublic meta import Lean.Elab.PreDefinition.PartialFixpoint.Eqns");
    source.push_str(r#"
open Lean

def initial : Nat → Nat
  | 0 => 0
  | n + 1 => initial n + 1

theorem structural (x : Nat) : True := by
  let _ := twice x
  trivial
where
  twice : Nat → Nat
    | 0 => 0
    | n + 1 => other n + 1
  other : Nat → Nat
    | 0 => 0
    | n + 1 => twice n + 1

theorem sibling (x : Nat) : True := by
  let _ := helper x
  trivial
where
  helper : Nat → Nat
    | 0 => 0
    | n + 1 => helper n + 1

theorem wellFounded (x : Nat) : True := by
  run_tac do
    let env ← getEnv
    for name in [`structural.twice, `structural.other] do
      unless Elab.Structural.eqnInfoExt.contains env (mkPrivateName env name) do
        throwError "missing structural equations for {name}"
    let n := mkPrivateName env `structural.twice
    let m := mkPrivateName env `sibling.helper
    let ext := Elab.Structural.eqnInfoExt.toPersistentEnvExtension
    let first := ext.getState env (asyncMode := .async .mainEnv) (asyncDecl := n)
    let second := ext.getState env (asyncMode := .async .asyncEnv) (asyncDecl := `sibling)
    let both := ext.getState env (asyncMode := .sync)
    unless first.contains n && !first.contains m && !second.contains n && second.contains m
        && both.contains n && both.contains m
        && !Elab.Structural.eqnInfoExt.contains env n (asyncMode := .local) do
      throwError "incorrect proof branch during elaboration"
  let _ := twice x
  trivial
where
  twice (n : Nat) : Nat :=
    if h : n = 0 then 0 else twice (n - 1) + 2
  termination_by n
  decreasing_by exact Nat.sub_lt (Nat.zero_lt_of_ne_zero h) (by decide)

theorem part (x : Nat) : True := by
  run_tac do
    let env ← getEnv
    unless Elab.WF.eqnInfoExt.contains env (mkPrivateName env `wellFounded.twice) do
      throwError "missing well-founded equations"
  let _ := loop x
  trivial
where
  loop (n : Nat) : Option Nat := if n == 0 then some 0 else loop (n - 1)
  partial_fixpoint

theorem readFixpoint : True := by
  run_tac do
    let env ← getEnv
    unless Elab.PartialFixpoint.eqnInfoExt.contains env (mkPrivateName env `part.loop) do
      throwError "missing partial fixpoint equations"
  trivial

def following : Nat → Nat
  | 0 => 0
  | n + 1 => following n + 1

def editedMarker (x : Nat) := x

run_cmd do
  let env ← getEnv
  unless Elab.Structural.eqnInfoExt.contains env (mkPrivateName env `structural.twice)
      && Elab.WF.eqnInfoExt.contains env (mkPrivateName env `wellFounded.twice)
      && Elab.PartialFixpoint.eqnInfoExt.contains env (mkPrivateName env `part.loop) do
    throwError "missing committed equations"
  let n := mkPrivateName env `structural.twice
  let m := mkPrivateName env `sibling.helper
  let ext := Elab.Structural.eqnInfoExt.toPersistentEnvExtension
  let here := ext.getState env (asyncMode := .local)
  let parent := ext.getState env (asyncMode := .async .mainEnv) (asyncDecl := `sibling)
  let first := ext.getState env (asyncMode := .async .asyncEnv) (asyncDecl := n)
  let second := ext.getState env (asyncMode := .async .mainEnv) (asyncDecl := m)
  let all := ext.getState env (asyncMode := .sync)
  for state in [here, parent] do
    unless state.contains `initial && state.contains `following &&
        !state.contains n && !state.contains m do
      throwError "a local read saw another proof's equations"
  unless first.contains n && !first.contains m && !second.contains n && second.contains m
      && first.contains `initial && !first.contains `following
      && all.contains n && all.contains m && all.contains `following
      && (Elab.Structural.eqnInfoExt.find? env m (asyncMode := .local)).isNone do
    throwError "incorrect committed proof branch"
  let some info := here.find? `initial | throwError "missing initial equations"
  let edited := Elab.Structural.eqnInfoExt.insert env `editedMarker info
  for (current, present) in [(env, false), (edited, true), (env, false)] do
    let localState := ext.getState current (asyncMode := .local)
    let main := ext.getState current (asyncMode := .async .mainEnv) (asyncDecl := `editedMarker)
    let checked := ext.getState current (asyncMode := .sync)
    let child := ext.getState current (asyncMode := .async .asyncEnv) (asyncDecl := n)
    unless localState.contains `editedMarker == present && main.contains `editedMarker == present
        && checked.contains `editedMarker == present && !child.contains `editedMarker
        && !localState.contains n && checked.contains n && child.contains n do
      throwError "incorrect visibility of a local extension update"
  let tagged := Meta.recExt.tag env `editedMarker
  unless Meta.recExt.isTagged tagged `editedMarker (asyncMode := .local)
      && !Meta.recExt.isTagged tagged n (asyncMode := .local)
      && !Meta.recExt.isTagged env `editedMarker (asyncMode := .sync) do
    throwError "incorrect visibility of a local tag"
  setReducibilityStatus `editedMarker .reducible
  unless getReducibilityStatusCore (← getEnv) `editedMarker matches .reducible do
    throwError "missing reducibility change during command"

run_cmd do
  unless getReducibilityStatusCore (← getEnv) `editedMarker matches .reducible do
    throwError "missing recorded reducibility change"
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
}

#[test]
fn proof_pool_freezes_cliques_at_their_own_enable_points() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic");
    source.push_str(r#"
open Lean
meta section
deriving instance TypeName for String
end
mutual
  def firstD : Nat := 1
  def secondD : Nat := firstD
end

meta def checkView (key : String) : MetaM Unit := do
  let first ← Meta.realizeValue `firstD key do
    let e ← getEnv
    return toString (e.contains `firstD, e.contains `secondD, e.areRealizationsEnabledForConst `secondD)
  let second ← Meta.realizeValue `secondD key do
    let e ← getEnv
    return toString (e.contains `firstD, e.contains `secondD, e.areRealizationsEnabledForConst `firstD)
  unless first == "(true, (false, false))" && second == "(true, (true, true))" do
    throwError "incorrect realization environments {first} {second}"

theorem fromWorker : True := by
  run_tac checkView "proof"
  trivial
theorem fromHeader : (by
  run_tac checkView "header"
  exact True) := by trivial
run_meta checkView "command"
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
    assert_eq!(rows(&project.0.join("out"))[0]["workerProofs"], 62);
}

#[test]
fn proof_pool_keeps_proof_documentation_on_its_own_branch() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic\npublic meta import Lean.DocString");
    source.push_str(r#"
open Lean
meta def checkDocs (n : Name) : MetaM Unit := do
  let env ← getEnv
  let expected := some "A proof."
  unless (← findDocString? env n) == expected &&
      (docStringExt.find? env n (asyncMode := .local)).isNone &&
      (docStringExt.find? env n (asyncMode := .async .mainEnv)).isNone &&
      docStringExt.find? env n (asyncMode := .async .asyncEnv) == expected &&
      docStringExt.find? env n (asyncMode := .sync) == expected &&
      docStringExt.contains env n do
    throwError "incorrect documentation for {n}"

/-- A proof. -/
theorem documented : True := by trivial
theorem proofView : True := by
  run_tac checkDocs ``documented
  trivial
theorem headerView : (by
  run_tac checkDocs ``documented
  exact True) := by trivial
run_meta checkDocs ``documented

theorem withAlias : True := borrowed
where
  @[inherit_doc documented] borrowed : True := by trivial
set_option doc.verso true
theorem withVerso : True := by
  let rec /-- A *helper*. -/ nested : True := by trivial
  exact nested
meta def checkHelpers : MetaM Unit := do
  let env ← getEnv
  unless (← findDocString? env ``withAlias.borrowed) == some "A proof." do
    throwError "missing inherited documentation"
  let n := ``withVerso.nested
  unless (versoDocStringExt.find? env n (asyncMode := .local)).isNone &&
      (versoDocStringExt.find? env n (asyncMode := .async .mainEnv)).isSome &&
      (versoDocStringExt.find? env n (asyncMode := .async .asyncEnv)).isSome &&
      (versoDocStringExt.find? env n (asyncMode := .sync)).isSome do
    throwError "incorrect documentation for {n}"
theorem helperView : True := by
  run_tac checkHelpers
  trivial
run_meta checkHelpers
"#);
    let consumer = r#"module
import all CompPoly.Bivariate.Bytes
public meta import Lean.DocString
open Lean
run_meta do
  unless (← findDocString? (← getEnv) ``documented) == some "A proof." do
    throwError "missing imported documentation"
  unless (← findDocString? (← getEnv) ``withAlias.borrowed) == some "A proof." do
    throwError "missing imported alias"
  unless (← findDocString? (← getEnv) ``withVerso.nested).isSome do
    throwError "missing imported Verso document"
"#;
    let project = check_project(&[("CompPoly.Bivariate.Bytes", &source), ("CompPoly", consumer)]);
    check_pool_output(&project, "CompPoly.Bivariate.Bytes");
}

#[test]
fn proof_pool_uses_the_header_owner_for_matcher_visibility_and_record_order() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic");
    source.push_str(r#"
open Lean
deriving instance TypeName for String
def origin : Nat := 7
theorem earlier (n : Nat) : True := by
  match n with
  | 0 => trivial
  | _ => trivial
open Nat in
theorem later : True := by
  run_tac do
    let e ← getEnv
    let .thmInfo t ← getConstInfo ``earlier | failure
    let mut found := false
    for n in t.value.getUsedConstants do
      unless e.containsOnBranch n do
        found := true
        unless e.contains n && (e.find? n).isSome do throwError "missing helper {n}"
        let view ← Meta.realizeValue `origin "helper" do
          let old ← getEnv
          return toString (old.contains ``earlier, old.contains n, (old.find? n).isSome)
        unless view == "(false, (false, false))" do throwError "future declaration visible: {view}"
    unless found do throwError "expected a helper on a different branch"
  trivial
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
    let inline = project.0.join("inline");
    let stderr = run_build(&project, &inline, "CompPoly", &[("LEAP_PROFILE_BUILD", "1".into())]);
    assert_eq!(statuses(&inline, &stderr), ["CompPoly"], "{stderr}");
    assert!(rows(&inline)[0].get("workerProofs").is_none());
    assert_eq!(artifacts(&inline), artifacts(&project.0.join("out")));
}

#[test]
fn proof_pool_exports_body_matchers_before_later_statement_matchers() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic");
    source.push_str(r#"
theorem bodyMatch (n : Nat) : True := by
  match n with
  | 0 => trivial
  | _ => trivial

open Lean in
theorem bothMatch (n m : Nat) : (match n with | 0 => True | _ => True) := by
  let _ := helper m
  match m with
  | 0 =>
    split
    · run_tac do
        let e := (← getEnv).setExporting true
        let n := Lean.mkPrivateName e `bothMatch.match_1.splitter
        guard (!(e.contains n) && (e.findAsync? n).isSome)
      trivial
    · trivial
  | _ => split <;> trivial
where
  helper (n : Nat) := match n with | 0 => 2 | _ => 1

theorem headerMatch (n : Nat) : (match n with | 0 => True | _ => True) := by
  split <;> trivial
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
    let inline = project.0.join("inline");
    let stderr = run_build(&project, &inline, "CompPoly", &[("LEAP_PROFILE_BUILD", "1".into())]);
    assert_eq!(statuses(&inline, &stderr), ["CompPoly"], "{stderr}");
    let entries = |out: &std::path::Path| {
        let hash = leap_elab::artifact::of_hex(&artifacts(out)["CompPoly"]).unwrap();
        let artifact = leap_elab::artifact::Artifact::open(&out.join("artifacts"), &hash).unwrap();
        use leap_elab::artifact::Section;
        [Section::Records, Section::Entries].map(|section| artifact.place(section).unwrap().2)
    };
    assert_eq!(entries(&inline), entries(&project.0.join("out")));
}

#[test]
fn proof_pool_keeps_local_proof_info_with_the_enclosing_linter() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic");
    source.push_str(r#"
open Lean
structure ProofNote where
  cell : IO.Ref Nat
  deriving TypeName

theorem quotedGuard (k : True) : True := by
  run_tac do
    let _ ← `(command| #guard_msgs in #check True)
    let cell ← IO.mkRef 0
    Elab.pushInfoLeaf (.ofCustomInfo { stx := ← getRef, value := Dynamic.mk (ProofNote.mk cell) })
    logWarning "quoted guard"
  trivial

set_option trace.Elab.info true
set_option trace.Elab.info false in
theorem tracedFromOutside : True := by
  run_tac do
    let cell ← IO.mkRef 0
    Elab.pushInfoLeaf (.ofCustomInfo { stx := ← getRef, value := Dynamic.mk (ProofNote.mk cell) })
  trivial
"#);
    let project = check_project(&[("CompPoly", &source)]);
    let out = project.0.join("out");
    let row = rows(&out).pop().unwrap();
    assert_eq!(row["workerProofs"], 60);
    let log = std::fs::read_to_string(out.join("CompPoly.messages")).unwrap();
    let warnings: Vec<_> = log.lines().filter_map(|line| line.split_once(": warning: ").map(|(_, text)| text)).collect();
    assert_eq!(warnings, ["quoted guard"], "{log}");
    assert!(log.contains("[Elab.info]") && log.contains("tracedFromOutside"), "{log}");
}

#[test]
fn proof_pool_compiles_lifted_definitions_with_their_own_options() {
    let mut source = proof_pool_module("public meta import Lean.DocString");
    source.push_str(r#"
@[expose] def signOf : Int → Int
  | 0 => 0
  | .ofNat n => .ofNat (n + 1)
  | .negSucc n => .negSucc n

/-- Zero is fixed. -/
theorem atZero : signOf 0 = 0 := by simp [signOf]

open Nat in
set_option trace.compiler.ir.result true in
theorem withHelper (b : Bool) : True := by
  let _ := helper b
  trivial
where
  helper (b : Bool) : Int := if b then 2 else 0

@[inherit_doc atZero]
theorem sameZero : signOf 0 = 0 := by simp [signOf]

set_option Elab.async false in
theorem inlineBody (b : Bool) : True := by
  let _ := helper b
  trivial
where
  helper (b : Bool) : Int := if b then 3 else 0
"#);
    let project = check_project(&[("CompPoly", &source)]);
    let out = project.0.join("out");
    let inline = project.0.join("inline");
    let stderr = run_build(&project, &inline, "CompPoly", &[("LEAP_PROFILE_BUILD", "1".into())]);
    assert_eq!(statuses(&inline, &stderr), ["CompPoly"], "{stderr}");
    assert_eq!(rows(&out)[0]["workerProofs"], 62);
    let messages = |d: &std::path::Path| std::fs::read_to_string(d.join("CompPoly.messages")).unwrap_or_default();
    let log = messages(&out);
    assert_eq!(log.matches("[Compiler.IR] [result]").count(), 1, "{log}");
    assert!(log.contains("withHelper.helper") && !log.contains("def _private.CompPoly.0.signOf"), "{log}");
    assert_eq!(log, messages(&inline));
    assert_eq!(artifacts(&inline), artifacts(&out));
}

/// A deferred goal uses the checked compiler extension when its
/// delaborator returns syntax declared in the same file.
#[test]
fn proof_pool_diagnostics_keep_checked_syntax() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic\nimport all Lean.ExtraModUses\npublic meta import Lean.Elab.GuardMsgs\npublic meta import Lean.PrettyPrinter");
    source.push_str(r#"
theorem retained : True := by
  run_tac Lean.recordExtraModUse `First false
  trivial

namespace ShowGoal
open Lean PrettyPrinter Delaborator
def marker : Prop := True
scoped syntax (name := goalStx) "showGoal!" : term
@[scoped delab app.ShowGoal.marker]
meta def showMarker : Delab := `(showGoal!)
/-- error: unsolved goals
⊢ showGoal! -/
#guard_msgs in example : marker := by done
end ShowGoal
"#);
    let project = check_project(&[("Aeneas", &source)]);
    check_pool_output(&project, "Aeneas");
}

/// A second proof reads a realized induction rule through the declaration
/// extension both before and after the rule enters its own async map.
#[test]
fn proof_pool_reads_realized_declaration_entries() {
    let mut source = proof_pool_module("public meta import Lean.Elab.Tactic.BuiltinTactic\npublic meta import Lean.Elab.Tactic.Induction\npublic meta import Lean.Meta.Tactic.FunIndInfo");
    source.push_str(r#"
open Lean Meta
def descend : Nat → Nat
  | 0 => 0
  | .succ n => descend n

def climb : Nat → Nat
  | 0 => 0
  | .succ n => climb n

meta def checkEntries (e : Environment) (first second : Bool) : MetaM Unit := do
  let a := getFunInductName ``descend true
  let b := getFunInductName ``climb true
  let view := fun (n : Name) (mode : EnvExtension.AsyncMode) =>
    let m := funIndInfoExt.toPersistentEnvExtension.getState e (asyncMode := mode) (asyncDecl := n)
    (m.contains a, m.contains b)
  guard (view a .local == (false, false))
  guard (view a .sync == (first, second))
  for mode in [EnvExtension.AsyncMode.async .mainEnv, .async .asyncEnv] do
    guard (view a mode == (first, false))
    guard (view b mode == (false, second))

meta def checkRule (direct : Bool) : MetaM Unit := do
  let e ← getEnv
  checkEntries e true true
  let n := getFunInductName ``descend true
  guard (e.containsOnBranch n == direct)
  guard ((funIndInfoExt.find? e n (asyncMode := .local)).isNone)
  for mode in [EnvExtension.AsyncMode.async .mainEnv, .async .asyncEnv, .sync] do
    unless (funIndInfoExt.find? e n (asyncMode := mode)).isSome do
      throwError "missing declaration metadata for {n}"

private theorem inductionA (n : Nat) : descend n = 0 := by
  run_tac do
    let originalEnv ← getEnv
    let some _ ← getFunInduct? true false ``descend | failure
    let first ← getEnv
    let some _ ← getFunInduct? true false ``climb | failure
    checkEntries originalEnv false false
    checkEntries first true false
    checkEntries (← getEnv) true true
  fun_induction descend n <;> simp_all
private theorem inductionB (n : Nat) : descend n = 0 := by
  run_tac checkRule false
  fun_induction descend n <;> simp_all

run_meta checkRule false
private theorem inductionC (n : Nat) : descend n = 0 := by
  run_tac do
    checkRule false
    let some _ ← getFunInduct? true false ``descend | failure
    checkRule true
  fun_induction descend n <;> simp_all
run_meta do
  let some _ ← getFunInduct? true false ``descend | failure
  checkRule true
"#);
    let project = check_project(&[("CompPoly", &source)]);
    check_pool_output(&project, "CompPoly");
    let inline = project.0.join("inline");
    let stderr = run_build(&project, &inline, "CompPoly", &[("LEAP_PROFILE_BUILD", "1".into())]);
    assert_eq!(statuses(&inline, &stderr), ["CompPoly"], "{stderr}");
    assert_eq!(artifacts(&inline), artifacts(&project.0.join("out")));
}
