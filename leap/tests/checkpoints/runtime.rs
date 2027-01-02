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

/// Two concurrent `BaseIO.asTask` jobs running compiled native code (here `IO.Process.run`) from `lean --run` keep
/// their own `NativeCtx.rt` and `NativeCtx.cell_context`: when the first task exits native code, the second task
/// resuming into native callbacks still sees a live runtime pointer instead of null. The staggered sleep durations
/// keep both tasks suspended inside native code at once so the first exits while the second is still suspended.
#[test]
fn run_main_concurrent_as_task_native_calls() {
    use std::{fs, os::unix::fs::symlink};
    let source = r#"def main : IO UInt32 := do
  let t1 ← BaseIO.asTask (IO.Process.run { cmd := "sh", args := #["-c", "sleep 0.05; exit 1"] }).toBaseIO
  let t2 ← BaseIO.asTask (IO.Process.run { cmd := "sh", args := #["-c", "sleep 0.1; exit 1"] }).toBaseIO
  let r1 ← IO.wait t1
  let r2 ← IO.wait t2
  let tag : Except IO.Error String → String
    | .ok _ => "ok"
    | .error _ => "err"
  IO.println s!"{tag r1},{tag r2}"
  return 0
"#;
    let fixture = Project::temporary("as-task-native");
    let root = &fixture.0;
    let (_leap, leap_home, elan) = leap_install(root);
    let lean = root.join("bin/lean");
    symlink(env!("CARGO_BIN_EXE_leap-elab"), &lean).unwrap();
    fs::write(root.join("Main.lean"), source).unwrap();
    let mut command = Command::new(&lean);
    command
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_TOOLCHAIN", toolchain_set())
        .env("LEAP_BUILD_CACHE", run_cache())
        .env_remove("XDG_CACHE_HOME")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH")
        .current_dir(root)
        .args(["--run", "Main.lean"]);
    let output = run_fixture_command(&mut command);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "lean --run failed: status={:?}\nstdout={stdout}\nstderr={stderr}", output.status);
    assert_eq!(stdout.trim(), "err,err", "stdout={stdout:?}\nstderr={stderr}");
}

/// Process operations inside a `Std.Internal.UV.Timer` synchronous callback (`IO.mapTask (sync := true)`):
/// waiting on a running child and calling `IO.Process.output` both fail with the event-loop error instead of
/// blocking or panicking (including while concurrent tasks spawn and pipe processes), `tryWait` on a child
/// spawned in the same callback returns `none`, and waiting on a child already known to have exited succeeds.
#[test]
fn run_main_process_wait_and_output_in_timer_callback() {
    use std::{fs, os::unix::fs::symlink};
    let source = r#"import Std.Internal.UV

open IO.Process

def check (cond : Bool) (msg : String) : IO Unit :=
  unless cond do throw <| IO.userError msg

def onTimerCallback (act : IO α) : IO (Except IO.Error α) := do
  let timer ← Std.Internal.UV.Timer.mk 50 false
  let task ← IO.mapTask (sync := true) (t := (← timer.next).result!) fun _ => do
    act.toBaseIO
  for _ in [0:1000] do
    if ← IO.hasFinished task then break
    IO.sleep 10
  unless ← IO.hasFinished task do
    throw <| IO.userError "the event loop thread is blocked"
  IO.ofExcept task.get

def main : IO UInt32 := do
  let child ← spawn { cmd := "cat", stdin := .piped }
  match ← onTimerCallback child.wait with
  | .ok code => throw <| IO.userError s!"`wait` returned {code}"
  | .error e => IO.println s!"wait-running: {e}"
  child.kill
  let code ← child.wait
  check (code == 137) s!"killed child exited with {code}"

  let child2 ← spawn { cmd := "sh", args := #["-c", "exit 3"] }
  check ((← child2.wait) == 3) "`wait`"
  match ← onTimerCallback child2.wait with
  | .ok code => check (code == 3) s!"exited wait returned {code}"
  | .error e => throw e
  IO.println "wait-exited: ok"

  match ← onTimerCallback (output { cmd := "sh", args := #["-c", "exit 0"] }) with
  | .ok out => throw <| IO.userError s!"`output` returned {out.exitCode}"
  | .error e => IO.println s!"output-cb: {e}"

  let spawned ← match ← onTimerCallback (do
      let c ← spawn { cmd := "sh", args := #["-c", "exit 5"], stdout := .piped }
      let _ ← c.stdout.readToEnd
      let tw ← c.tryWait
      return (c, tw)) with
    | .ok r => pure r
    | .error e => throw e
  check spawned.2.isNone s!"tryWait in same callback returned {spawned.2}"
  check ((← spawned.1.wait) == 5) "wait after callback failed"
  IO.println "trywait-same-cb: ok"

  let childKill ← spawn { cmd := "cat", stdin := .piped, stdout := .piped }
  let (twKill, waitKill) ← match ← onTimerCallback (do
      childKill.kill
      let _ ← childKill.stdout.readToEnd
      let tw ← childKill.tryWait
      let w ← childKill.wait.toBaseIO
      return (tw, w)) with
    | .ok r => pure r
    | .error e => throw e
  check twKill.isNone s!"tryWait after kill in callback returned {twKill}"
  match waitKill with
  | .ok code => throw <| IO.userError s!"`wait` after kill in callback returned {code}"
  | .error e => IO.println s!"kill-in-cb: {e}"
  check ((← childKill.wait) == 137) "wait after kill callback failed"

  let tasks ← (List.range 16).mapM fun i => IO.asTask (prio := .dedicated) do
    let out ← output { cmd := "cat" } (input? := some s!"line {i}\n")
    check (out.exitCode == 0 && out.stdout == s!"line {i}\n") s!"task {i} got {repr out.stdout}"
  let child3 ← spawn { cmd := "cat", stdin := .piped }
  match ← onTimerCallback child3.wait with
  | .ok code => throw <| IO.userError s!"under load `wait` returned {code}"
  | .error e => IO.println s!"wait-load: {e}"
  child3.kill
  let _ ← child3.wait
  for t in tasks do
    IO.ofExcept t.get
  IO.println "load: ok"
  return 0
"#;
    let fixture = Project::temporary("proc-timer-cb");
    let root = &fixture.0;
    let (_leap, leap_home, elan) = leap_install(root);
    let lean = root.join("bin/lean");
    symlink(env!("CARGO_BIN_EXE_leap-elab"), &lean).unwrap();
    fs::write(root.join("Main.lean"), source).unwrap();
    let mut command = Command::new(&lean);
    command
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_TOOLCHAIN", toolchain_set())
        .env("LEAP_BUILD_CACHE", run_cache())
        .env_remove("XDG_CACHE_HOME")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH")
        .current_dir(root)
        .args(["--run", "Main.lean"]);
    let output = run_fixture_command(&mut command);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "lean --run failed: status={:?}\nstdout={stdout}\nstderr={stderr}", output.status);
    let expected = "\
wait-running: cannot wait for a child process on the event loop thread
wait-exited: ok
output-cb: cannot wait for a child process on the event loop thread
trywait-same-cb: ok
kill-in-cb: cannot wait for a child process on the event loop thread
wait-load: cannot wait for a child process on the event loop thread
load: ok";
    assert_eq!(stdout.trim(), expected, "stdout={stdout:?}\nstderr={stderr}");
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

#[test]
fn native_evaluation_can_retry_after_state_restore() {
    check_project(&[("Aeneas", include_str!("../fixtures/retry_native_evaluation.lean"))]);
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

#[test]
fn duplicate_extension_registration_leaves_the_registry_unchanged() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/duplicate_extension.lean")),
        ("CompPoly", include_str!("../fixtures/duplicate_extension_import.lean")),
    ]);
}

/// Shared thunks retain heartbeat isolation through reference writes, task and promise results, and in-place updates.
#[test]
fn task_thunk_sharing() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/task_thunk_edits.lean")),
        ("CompPoly", include_str!("../fixtures/task_thunk_sharing.lean")),
    ]);
}

#[test]
fn trim_ascii_preserves_slice_offsets_and_shared_input() {
    check_project(&[("Aeneas", include_str!("../fixtures/slice_trim_ascii.lean"))]);
}

#[test]
fn syntax_left_preserves_edits_and_shared_parents() {
    check_project(&[("Aeneas", include_str!("../fixtures/syntax_left.lean"))]);
}

#[test]
fn formatter_concat_preserves_structure_and_state() {
    check_project(&[("Aeneas", include_str!("../fixtures/formatter_concat.lean"))]);
}

#[test]
fn pp_category_native_matches_stock() {
    check_project(&[("Aeneas", include_str!("../fixtures/pp_category_native.lean"))]);
}

/// A checked compiler result affects both the next compilation and any
/// command that executes the generated code. Exercise both consumers
/// across a switch to an in-place command, with the same closed terms.
#[test]
fn command_reader_publishes_compiler_results_in_order() {
    let source = r#"import Lean
def prefixTable : List Nat := [3, 5, 8]
def shift (x : Nat) := x + prefixTable.length
@[noinline] def twice (x : Nat) := shift (shift x)
def withDefault (x : Nat) := ([3, 5, 8] : List Nat).getD x (twice x)
#eval withDefault 10
set_option Elab.async false
def immediate (n : Nat) := twice n + 4
#eval immediate 2
set_option Elab.async true
def lastStep (n : Nat) := withDefault (immediate n)
#eval lastStep 2
"#;
    let project = fixture(&[("AeneasMeta", source)]);
    let run = |mode: &str| {
        let out = project.0.join(mode);
        let stderr = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_LINT_MODE", mode.into())]);
        assert_eq!(statuses(&out, &stderr), ["AeneasMeta"]);
        if mode == "worker" {
            let count = stderr.lines().filter(|l| l.starts_with("compiler worker: AeneasMeta:")).count();
            assert!(count >= 3, "only {count} compiler jobs reached the reader: {stderr}");
        }
        let row = rows(&out).pop().unwrap();
        assert!(row["artifact"].is_string(), "{row}");
        (std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap(), row["artifact"].clone())
    };
    let expected = run("sync");
    for n in ["16", "12", "18"] { assert!(expected.0.contains(n), "{}", expected.0); }
    assert_eq!(run("worker"), expected);
}

/// A realization compiles the splitter with the cache its matcher saw.
/// Intervening compiler results extend the history of the same module.
#[test]
fn command_reader_keeps_the_matcher_cache_for_later_realizations() {
    let source = r#"import Lean

def earlier (a b : Nat) : String :=
  match a, b with
  | 0, 0 => "at zero"
  | _, _ => "otherwise"

def unrelated (n : Nat) : String := toString n ++ "otherwise"
def nextGroup : List String := ["at zero", "otherwise"]
#print equations earlier
def earlierSplit := @earlier.match_1.splitter
#eval earlier 0 0
#eval earlier 9 2
"#;
    let project = fixture(&[("AeneasMeta", source)]);
    let run = |mode: &str| {
        let out = project.0.join(mode);
        let stderr = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_LINT_MODE", mode.into())]);
        assert_eq!(statuses(&out, &stderr), ["AeneasMeta"], "{stderr}");
        if mode == "worker" {
            for i in 0..3 {
                assert!(stderr.contains(&format!("compiler worker: AeneasMeta:{i}\n")), "{stderr}");
            }
            assert!(!stderr.contains("compiler owner:"), "{stderr}");
        }
        let row = rows(&out).pop().unwrap();
        assert!(row["artifact"].is_string(), "{row}");
        (std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap(), row["artifact"].clone())
    };
    let expected = run("sync");
    assert!(expected.0.contains("earlier.eq_2"), "{}", expected.0);
    assert_eq!(run("worker"), expected);
}

/// A compiler task inherits the command log with its messages already
/// reported. It must return only the diagnostics of the task itself.
#[test]
fn command_reader_keeps_diagnostics_before_command_output() {
    let source = r#"import Lean
set_option Elab.inServer true
def priorDiagnostic : Nat := by
  trace "before compilation"
  exact 9
class HasValue where
  value : Nat
def logged : HasValue := by
  run_tac IO.println "from body"
  exact ⟨priorDiagnostic⟩
#eval logged.value
"#;
    let project = fixture(&[("AeneasMeta", source)]);
    let run = |mode: &str| {
        let out = project.0.join(mode);
        let stderr = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_LINT_MODE", mode.into())]);
        assert_eq!(statuses(&out, &stderr), ["AeneasMeta"], "{stderr}");
        if mode == "worker" {
            assert!(stderr.contains("compiler worker: AeneasMeta:"), "{stderr}");
            assert!(!stderr.contains("compiler owner:"), "{stderr}");
        }
        std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap()
    };
    let messages = run("sync");
    assert_eq!(messages.matches("before compilation").count(), 1);
    let warning = messages.find("of class type is semireducible").unwrap();
    let printed = messages.find("from body").unwrap();
    assert!(warning < printed, "{messages}");
    assert_eq!(run("worker"), messages);
}

/// An error reported before the task is part of its input. Returning the
/// compiler snapshot must neither reject nor report that error again.
#[test]
fn command_reader_preserves_an_invalid_implementation_diagnostic() {
    let source = r#"import Lean
def wrong (a : String) := a
@[implemented_by wrong] def original (a : Nat) := a + 1
def stillComputes (n : Nat) := n + 3
#eval stillComputes 5
"#;
    let project = fixture_failing(&[("AeneasMeta", source)]);
    let run = |mode: &str| {
        let out = project.0.join(mode);
        let stderr = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_LINT_MODE", mode.into())]);
        let row = rows(&out).pop().unwrap();
        assert_eq!(row["status"], "failed", "{row}\n{stderr}");
        if mode == "worker" {
            assert!(stderr.contains("compiler worker: AeneasMeta:1"), "{stderr}");
            assert!(!stderr.contains("compiler owner:"), "{stderr}");
        }
        let messages = std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap();
        assert_eq!(messages.matches("Invalid `implemented_by`").count(), 1);
        (messages, row["reason"].clone())
    };
    assert_eq!(run("worker"), run("sync"));
}

/// The compiler records noncomputability before the declaration's
/// source ranges. A later command must see the entries in that order.
#[test]
fn command_reader_publishes_compiler_records_before_ranges() {
    let source = r#"import Lean
noncomputable section
abbrev chosen : Nat := Classical.choice ⟨7⟩
def anotherChoice (x : Nat) := chosen + x
end
"#;
    let project = fixture(&[("AeneasMeta", source)]);
    let run = |mode: &str| {
        let out = project.0.join(mode);
        let stderr = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_LINT_MODE", mode.into())]);
        assert_eq!(statuses(&out, &stderr), ["AeneasMeta"]);
        if mode == "worker" {
            assert!(stderr.contains("compiler worker: AeneasMeta:"), "{stderr}");
        }
        let entries = std::fs::read_to_string(out.join("AeneasMeta.jsonl")).unwrap();
        let tag = entries.find(r#""noncomputable":["chosen"]"#).expect("compiler tag");
        let range = entries.find(r#""declRanges":["chosen"]"#).expect("declaration range");
        assert!(tag < range, "{entries}");
        (entries, rows(&out).pop().unwrap()["artifact"].clone())
    };
    assert_eq!(run("worker"), run("sync"));
}

/// A failed compiler task retains its source reference and sets the
/// noncomputable tag before the next definition is compiled.
#[test]
fn command_reader_reports_compiler_failures_in_order() {
    let source = r#"import Lean
set_option compiler.postponeCompile false
noncomputable def seed : Nat := Classical.choice ⟨7⟩
def firstFailure : Nat := seed + 1
def secondFailure : Nat := firstFailure + 2
def stillComputes (n : Nat) := n + 1
#eval stillComputes 8
"#;
    let project = fixture_failing(&[("AeneasMeta", source)]);
    let run = |mode: &str| {
        let out = project.0.join(mode);
        let stderr = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_LINT_MODE", mode.into())]);
        let row = rows(&out).pop().unwrap();
        assert_eq!(row["status"], "failed", "{row}\n{stderr}");
        let log = std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap();
        assert_eq!(log.matches("failed to compile definition").count(), 2, "{log}\n{stderr}");
        (log, row["reason"].clone())
    };
    assert_eq!(run("worker"), run("sync"));
}

#[test]
fn command_reader_keeps_nested_compilation_and_class_checks_in_scope() {
    let source = r#"import Lean
class Stage5Class where
  x : Nat
def stage5First := 1 in def stage5Second := stage5First + 1
#eval stage5Second
set_option warn.classDefReducibility false in def stage5Quiet : Stage5Class := ⟨1⟩
def stage5Loud : Stage5Class := ⟨2⟩
def stage5After := stage5Second + 3
#eval stage5After
"#;
    let project = fixture(&[("AeneasMeta", source)]);
    let run = |mode: &str| {
        let out = project.0.join(format!("nested-{mode}"));
        let stderr = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_LINT_MODE", mode.into())]);
        assert_eq!(statuses(&out, &stderr), ["AeneasMeta"]);
        let row = rows(&out).pop().unwrap();
        (std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap(), row["artifact"].clone())
    };
    let expected = run("sync");
    assert!(expected.0.contains("stage5Loud"), "{}", expected.0);
    assert!(!expected.0.contains("stage5Quiet"), "{}", expected.0);
    assert!(expected.0.contains("2") && expected.0.contains("5"), "{}", expected.0);
    assert_eq!(run("worker"), expected);
}

/// An imported compiler pass writes an initialized reference. The reader
/// yields before the first write. The owner resumes with the declaration's
/// non-exporting environment and quotation scope, then restores the caller.
#[test]
fn command_reader_resumes_an_effectful_compiler_pass() {
    let source = r#"module
public meta import Lean
public meta section

open Lean Compiler LCNF

initialize passStates : IO.Ref (Array (Name × Bool × Nat)) ← IO.mkRef #[]

@[cpass] def recordPass : PassInstaller :=
  .installAtEnd .base {
    name := `recordPass
    phase := .base
    run := fun decls => do
      for decl in decls do
        let exporting := (← getEnv).isExporting
        let scope ← getCurrMacroScope
        passStates.modify fun entries => entries.push (decl.name, exporting, scope)
      return decls
  }
"#;
    let target = r#"module
meta import Aeneas
import Lean

open Lean
public def testDefault (x : Nat) := x + ([4, 5, 6] : List Nat).length
public def testUse (x : Nat) := testDefault x + 5

run_cmd do
  let entries ← passStates.get
  logInfo m!"passes: {entries.extract 0 2}"
  logInfo m!"next scope: {(← get).nextMacroScope}"
#eval testUse 2
"#;
    let project = fixture(&[("Aeneas", source), ("AeneasMeta", target)]);
    let run = |mode: &str| {
        let out = project.0.join(mode);
        let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_LINT_MODE", mode.into())]);
        let row = rows(&out).into_iter().find(|r| r["module"] == "AeneasMeta").unwrap();
        assert_eq!(row["status"], "built", "{row}\n{log}");
        if mode == "worker" {
            assert!(log.contains("compiler worker: AeneasMeta:"), "{log}");
            assert!(log.contains("compiler owner: reader retired:"), "{log}");
        }
        let messages = std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap();
        assert!(messages.contains("passes: [(testDefault, (false, 1)), (testUse, (false, 1))]"), "{messages}");
        assert!(messages.contains("next scope:"), "{messages}");
        (messages, row["artifact"].clone())
    };
    assert_eq!(run("worker"), run("sync"));
}

/// A compiler pass runs in the child of the declaration generator. Its
/// parent continues on the command, independently of the compiler's own
/// generator for ordinary names.
#[test]
fn command_reader_forks_the_declaration_generator() {
    let source = r#"import Lean
open Lean Compiler LCNF

@[cpass] def reportGenerator : PassInstaller :=
  .installAtEnd .base {
    name := `reportGenerator
    phase := .base
    run := fun decls => do
      let g ← getDeclNGen
      logInfo m!"compiler generator {g.namePrefix} {g.idx} {g.parentIdxs}"
      return decls
  }
"#;
    let target = r#"import Aeneas
open Lean
def firstGenerator (x : Nat) := x + ([4, 5, 6] : List Nat).length
theorem basic (x : Nat) : firstGenerator x = x + 3 := by rfl
def secondGenerator (x : Nat) := firstGenerator (x + 5)
run_cmd do
  let g ← getDeclNGen
  logInfo m!"command generator {g.namePrefix} {g.idx} {g.parentIdxs}"
syntax "passthrough%" term : term
macro_rules
  | `(passthrough% $x) => do
    let rec loop (n : Nat) : MacroM (TSyntax `term) := do
      match n with
      | 0 => pure x
      | k+1 => loop k
    loop 3
def generated : Nat := passthrough% 6
def distinct (x y : Nat) := match x, y with
  | 0, 0 => 10
  | 0, k+1 => k
  | k+1, _ => k
def overlap (x y : Nat) := match x, y with
  | 0, 0 => 10
  | _, _ => 5
def split1 := @distinct.match_1.splitter
def split2 := @overlap.match_1.splitter
run_cmd do
  let g ← getDeclNGen
  logInfo m!"command generator {g.namePrefix} {g.idx} {g.parentIdxs}"
"#;
    let project = fixture(&[("Aeneas", source), ("AeneasMeta", target)]);
    let run = |mode: &str| {
        let out = project.0.join(mode);
        let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_LINT_MODE", mode.into())]);
        assert_eq!(statuses(&out, &log), ["Aeneas", "AeneasMeta"]);
        if mode == "worker" {
            assert!(log.matches("compiler worker: AeneasMeta:").count() >= 2, "{log}");
            assert!(!log.contains("compiler owner:"), "{log}");
        }
        std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap()
    };
    let expected = run("sync");
    let generators: Vec<_> = expected.lines().filter_map(|line| line.split_once(": info: ").map(|(_, g)| g)).collect();
    // Lean's addDecl and compiler each take a child at the declaration.
    // The macro's lifted group compiles once, and the two splitters each
    // use their realization's private generator after the equations.
    assert_eq!(generators, [
        "compiler generator _private.AeneasMeta.0 1 [3]",
        "compiler generator _private.AeneasMeta.0 1 [7]",
        "command generator _private.AeneasMeta.0 9 []",
        "compiler generator _private.AeneasMeta.0._eval 1 [2]",
        "compiler generator _private.AeneasMeta.0 1 [11]",
        "compiler generator _private.AeneasMeta.0 1 [20]",
        "compiler generator _private.AeneasMeta.0 1 [23]",
        "compiler generator _private.AeneasMeta.0 1 [26]",
        "compiler generator _private.AeneasMeta.0 1 [29]",
        "compiler generator _private.AeneasMeta.0 1 [32]",
        "compiler generator _private.AeneasMeta.0.distinct.match_1.splitter 1 [5]",
        "compiler generator _private.AeneasMeta.0 1 [35]",
        "compiler generator _private.AeneasMeta.0.overlap.match_1.splitter 1 [5]",
        "compiler generator _private.AeneasMeta.0 1 [38]",
        "command generator _private.AeneasMeta.0 40 []",
        "compiler generator _private.AeneasMeta.0._eval 1 [2]",
    ], "{expected}");
    assert_eq!(run("worker"), expected);
}

/// Release-binary checkpoint covering `dependency-set.bin` `fast_key` cross-check (`LEAP_VERIFY_DEP_MEMO_KEY`)
/// across real Lake workspace flows: cold/warm `leap build`, warm source edit, restricted target `leap build App.A`,
/// `leap lean App/A.lean`, and dependency invalidation.
#[test]
fn dep_memo_fast_key_verified_across_cached_restricted_and_lean_flows() {
    use std::fs;
    let fixture = Project::temporary("dep-memo-fast-key");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");

    let dep_dir = root.join("dep");
    let app_dir = root.join("app");
    fs::create_dir_all(dep_dir.join("Dep")).unwrap();
    fs::create_dir_all(app_dir.join("App")).unwrap();

    fs::write(dep_dir.join("lean-toolchain"), toolchain).unwrap();
    fs::write(
        dep_dir.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage dep\n\n@[default_target]\nlean_lib Dep\n",
    ).unwrap();
    fs::write(dep_dir.join("Dep.lean"), "import Dep.Core\n").unwrap();
    fs::write(dep_dir.join("Dep/Core.lean"), "def depVal : Nat := 41\n").unwrap();

    fs::write(app_dir.join("lean-toolchain"), toolchain).unwrap();
    fs::write(
        app_dir.join("lakefile.lean"),
        format!(
            "import Lake\nopen Lake DSL\n\npackage app\n\nrequire dep from \"{}\"\n\n@[default_target]\nlean_lib App\n",
            dep_dir.display()
        ),
    ).unwrap();
    fs::write(app_dir.join("App.lean"), "import App.A\nimport App.B\n").unwrap();
    fs::write(app_dir.join("App/A.lean"), "import Dep.Core\ndef aVal : Nat := depVal + 1\n#eval aVal\n").unwrap();
    fs::write(app_dir.join("App/B.lean"), "import Dep.Core\ndef bVal : Nat := depVal + 2\n").unwrap();

    // Backdate files beyond plan_cache's RACY window (2s) so initial memo and plan stamps are immediately settled.
    let old = std::time::SystemTime::now() - std::time::Duration::from_secs(10);
    for p in [
        dep_dir.join("lean-toolchain"),
        dep_dir.join("lakefile.lean"),
        dep_dir.join("Dep.lean"),
        dep_dir.join("Dep/Core.lean"),
        app_dir.join("lean-toolchain"),
        app_dir.join("lakefile.lean"),
        app_dir.join("App.lean"),
        app_dir.join("App/A.lean"),
        app_dir.join("App/B.lean"),
    ] {
        fs::OpenOptions::new().write(true).open(&p).unwrap().set_modified(old).unwrap();
    }

    let run = |args: &[&str]| -> (String, String) {
        let mut command = Command::new(&leap);
        command
            .env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_BUILD_LANES", "1")
            .env("LEAP_VERIFY_DEP_MEMO_KEY", "log")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .current_dir(&app_dir)
            .args(args);
        let out = run_fixture_command(&mut command);
        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "leap {args:?} failed\nstdout:\n{stdout}\nstderr:\n{stderr}");
        (stdout, stderr)
    };

    // 1. Cold build writes `dependency-set.json` and `dependency-set.bin` (with `fast_key`).
    let (stdout1, stderr1) = run(&["build"]);
    let both1 = format!("{stdout1}\n{stderr1}");
    assert!(both1.contains("42"), "expected #eval 42 on cold build:\n{both1}");
    assert!(app_dir.join(".lake/leap/dependency-set.bin").is_file(), "expected dependency-set.bin after cold build");

    // 2. Warm no-change build hits cached plan + `fast_key` and runs the full-inputs cross-check.
    let (stdout2, stderr2) = run(&["build"]);
    let both2 = format!("{stdout2}\n{stderr2}");
    assert!(both2.contains("Using cached workspace plan."), "expected cached plan:\n{both2}");
    assert!(stderr2.contains("[verify-dep-memo-key] fast_key hit verified"), "expected fast_key hit verified:\n{stderr2}");

    // 3. Warm edit below header in `App/A.lean` still hits cached plan + `fast_key` and rebuilds `App.A`.
    fs::write(app_dir.join("App/A.lean"), "import Dep.Core\ndef aVal : Nat := depVal + 10\n#eval aVal\n").unwrap();
    let (stdout3, stderr3) = run(&["build"]);
    let both3 = format!("{stdout3}\n{stderr3}");
    assert!(both3.contains("51"), "expected #eval 51 after warm edit:\n{both3}");
    assert!(stderr3.contains("[verify-dep-memo-key] fast_key hit verified"), "expected fast_key hit on warm edit:\n{stderr3}");

    // 4. Single-file checks (`leap lean` and `lake env lean` via `leap env lean`) take the cached default plan,
    //    restrict it to `App.A` while keeping external dependencies untouched, and must hit `fast_key`
    //    (both on an unchanged file and after editing the checked file below its header).
    let (stdout4, stderr4) = run(&["lean", "App/A.lean"]);
    let both4 = format!("{stdout4}\n{stderr4}");
    assert!(both4.contains("51"), "expected #eval 51 from leap lean:\n{both4}");
    assert!(
        stderr4.contains("[verify-dep-memo-key] fast_key hit verified"),
        "expected fast_key hit on leap lean:\n{stderr4}"
    );
    fs::write(app_dir.join("App/A.lean"), "import Dep.Core\ndef aVal : Nat := depVal + 11\n#eval aVal\n").unwrap();
    let (stdout4b, stderr4b) = run(&["env", "lean", "App/A.lean"]);
    let both4b = format!("{stdout4b}\n{stderr4b}");
    assert!(both4b.contains("52"), "expected #eval 52 from leap env lean:\n{both4b}");
    assert!(
        stderr4b.contains("[verify-dep-memo-key] fast_key hit verified"),
        "expected fast_key hit on leap env lean:\n{stderr4b}"
    );

    // 5. Restricted target `leap build App.A`: first run resolves/caches the restricted plan and refreshes
    //    `dependency-set.bin`'s `fast_key`; second run hits `fast_key` on the restricted plan and cross-checks.
    let _ = run(&["build", "App.A"]);
    let (_, stderr5b) = run(&["build", "App.A"]);
    assert!(stderr5b.contains("[verify-dep-memo-key] fast_key hit verified"), "expected fast_key hit on restricted plan:\n{stderr5b}");

    // 6. Editing a dependency invalidates the dependency-set memo cleanly even when `fast_key` matches.
    fs::write(dep_dir.join("Dep/Core.lean"), "def depVal : Nat := 100\n").unwrap();
    let (stdout6, stderr6) = run(&["build"]);
    let both6 = format!("{stdout6}\n{stderr6}");
    assert!(both6.contains("111"), "expected #eval 111 after dependency edit:\n{both6}");
}

/// Without `LEAP_VERIFY_DEP_MEMO_KEY`, a small workspace (<64 dependency files) keeps the production JSON-only
/// dependency memo path: no `dependency-set.bin` is written, and warm builds still report dependencies as cached.
#[test]
fn dep_memo_small_workspace_uses_json_without_bin_when_unverified() {
    use std::fs;
    let fixture = Project::temporary("dep-memo-small-json");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");

    let dep_dir = root.join("dep");
    let app_dir = root.join("app");
    fs::create_dir_all(&dep_dir).unwrap();
    fs::create_dir_all(&app_dir).unwrap();

    fs::write(dep_dir.join("lean-toolchain"), toolchain).unwrap();
    fs::write(
        dep_dir.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\n\npackage dep\n\n@[default_target]\nlean_lib Dep\n",
    ).unwrap();
    fs::write(dep_dir.join("Dep.lean"), "def depVal : Nat := 7\n").unwrap();

    fs::write(app_dir.join("lean-toolchain"), toolchain).unwrap();
    fs::write(
        app_dir.join("lakefile.lean"),
        format!(
            "import Lake\nopen Lake DSL\n\npackage app\n\nrequire dep from \"{}\"\n\n@[default_target]\nlean_lib App\n",
            dep_dir.display()
        ),
    ).unwrap();
    fs::write(app_dir.join("App.lean"), "import Dep\ndef appVal : Nat := depVal + 1\n").unwrap();

    let old = std::time::SystemTime::now() - std::time::Duration::from_secs(10);
    for p in [
        dep_dir.join("lean-toolchain"),
        dep_dir.join("lakefile.lean"),
        dep_dir.join("Dep.lean"),
        app_dir.join("lean-toolchain"),
        app_dir.join("lakefile.lean"),
        app_dir.join("App.lean"),
    ] {
        fs::OpenOptions::new().write(true).open(&p).unwrap().set_modified(old).unwrap();
    }

    let run = || -> String {
        let mut command = Command::new(&leap);
        command
            .env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_BUILD_LANES", "1")
            .env_remove("LEAP_VERIFY_DEP_MEMO_KEY")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .current_dir(&app_dir)
            .args(["build"]);
        let out = run_fixture_command(&mut command);
        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "leap build failed\nstdout:\n{stdout}\nstderr:\n{stderr}");
        format!("{stdout}\n{stderr}")
    };

    let _ = run();
    assert!(app_dir.join(".lake/leap/dependency-set.json").is_file(), "expected dependency-set.json");
    assert!(!app_dir.join(".lake/leap/dependency-set.bin").exists(), "small workspace must not write dependency-set.bin");

    let out2 = run();
    assert!(out2.contains("Dependencies cached (1 module)."), "expected cached dependency set via JSON:\n{out2}");
    assert!(!app_dir.join(".lake/leap/dependency-set.bin").exists(), "warm small workspace must stay JSON-only");
}

/// A constant's message (`dbg_trace`, `panic!`) is part of each module that computes it, also through another constant,
/// and also once a lane learned that other constant after its own module had the first one's value.
#[test]
fn messages_of_constants_reach_every_module_of_a_lanes_build() {
    use std::fs;
    let fixture = Project::temporary("constant-messages");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    let (dep_dir, app_dir) = (root.join("dep"), root.join("app"));
    fs::create_dir_all(&dep_dir).unwrap();
    fs::create_dir_all(app_dir.join("App")).unwrap();
    for dir in [&dep_dir, &app_dir] { fs::write(dir.join("lean-toolchain"), toolchain).unwrap(); }
    fs::write(dep_dir.join("lakefile.toml"), "name = \"dep\"\ndefaultTargets = [\"Dep\"]\n[[lean_lib]]\nname = \"Dep\"\n").unwrap();
    fs::write(app_dir.join("lakefile.toml"), "name = \"app\"\ndefaultTargets = [\"App\"]\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n[[lean_lib]]\nname = \"App\"\n").unwrap();
    fs::write(dep_dir.join("Dep.lean"), "\
def tracedInner : Nat := dbg_trace \"computing inner\"; 5
def tracedOuter : Nat := tracedInner + 10
def panicInner : Nat := panic! \"inner panicked\"
def panicOuter : Nat := panicInner + 10
").unwrap();
    // `First` has the inner constants' values when it computes the outer ones. The last modules start after the lanes
    // that built the ones before them ended.
    let uses = "#eval tracedOuter\n#eval panicOuter\n";
    let modules = [
        ("First", format!("import Dep\n#eval tracedInner\n#eval panicInner\n{uses}")),
        ("UseA", format!("import App.First\n{uses}")),
        ("UseB", format!("import App.First\n{uses}")),
        ("LateA", format!("import App.UseA\nimport App.UseB\n{uses}")),
        ("LateB", format!("import App.UseA\nimport App.UseB\n{uses}")),
    ];
    fs::write(app_dir.join("App.lean"), "import App.LateA\nimport App.LateB\n").unwrap();
    // The first build makes the dependency set; the second one's zygote has the constants' code from it.
    for build in ["-- first\n", "-- second\n"] {
        for (name, text) in &modules { fs::write(app_dir.join(format!("App/{name}.lean")), format!("{text}{build}")).unwrap(); }
        let mut command = Command::new(&leap);
        command
            .env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_BUILD_LANES", "2")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .current_dir(&app_dir)
            .args(["build"]);
        let out = run_fixture_command(&mut command);
        let text = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "leap build failed\n{text}");
        for (name, _) in &modules {
            for message in ["computing inner", "inner panicked"] {
                assert!(text.lines().any(|l| l.contains(&format!("App/{name}.lean:")) && l.contains(message)),
                    "{name} lost {message:?} in the build after {build:?}:\n{text}");
            }
        }
    }
}

/// A folder of leap's own cache that cannot be written ends a build with one error that names it and says what to do,
/// not with a crash.
#[test]
fn an_unwritable_cache_folder_is_a_plain_error() {
    use std::{fs, os::unix::fs::{PermissionsExt, symlink}};
    let fixture = Project::temporary("cache-folder");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let cache = leap_home.join(".cache/leap");
    let app = root.join("app");
    fs::create_dir(&app).unwrap();
    fs::write(app.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    fs::write(app.join("lakefile.toml"), "name = \"app\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\n").unwrap();
    fs::write(app.join("App.lean"), "def one := 1\n").unwrap();
    let run = |program: &std::path::Path, args: &[&str]| {
        let mut command = Command::new(program);
        command.env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_TOOLCHAIN", toolchain_set())
            .env("LEAP_BUILD_CACHE", run_cache()).env("LAKE_NO_CACHE", "1").env_remove("XDG_CACHE_HOME")
            .env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH").current_dir(&app).args(args);
        let out = run_fixture_command(&mut command);
        (out.status.code(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    };
    let refused = |(code, text): (Option<i32>, String), folder: &std::path::Path| {
        assert!(code.is_some_and(|c| c != 0 && c < 128), "exit {code:?}\n{text}");
        assert!(!text.contains("panicked"), "{text}");
        assert_eq!(text.matches("cannot use leap's folder").count(), 1, "{text}");
        assert!(text.contains(&format!("Make {} a folder your user can read and write, or remove it", folder.display())), "{text}");
    };

    let startup = cache.join("startup");
    fs::create_dir(&startup).unwrap();
    // One that cannot be written, and one that cannot be listed.
    for mode in [0o500, 0o300] {
        fs::set_permissions(&startup, fs::Permissions::from_mode(mode)).unwrap();
        refused(run(&leap, &["build"]), &startup);
    }
    fs::set_permissions(&startup, fs::Permissions::from_mode(0o700)).unwrap();
    // The last build made its own folder in there: one that cannot be opened, and one that cannot be filled.
    let keys: Vec<_> = fs::read_dir(&startup).unwrap().map(|e| e.unwrap().path()).collect();
    let [key] = &keys[..] else { panic!("one build's startup folder: {keys:?}") };
    for mode in [0o000, 0o500] {
        fs::set_permissions(key, fs::Permissions::from_mode(mode)).unwrap();
        refused(run(&leap, &["build"]), key);
    }
    fs::set_permissions(key, fs::Permissions::from_mode(0o700)).unwrap();

    let native = cache.join("native");
    fs::remove_file(&native).unwrap();
    symlink(root.join("missing"), &native).unwrap();
    let native_env = || run(std::path::Path::new(env!("CARGO_BIN_EXE_leap-elab")), &["native-env", "--cache"]);
    refused(native_env(), &native);
    // The folders the compiler writes in, below a cache that is otherwise fine.
    fs::remove_file(&native).unwrap();
    for (folder, broken) in [("objects", true), ("work", false)] {
        let dir = native.join(folder);
        fs::create_dir_all(&native).unwrap();
        if broken { symlink(root.join("missing"), &dir).unwrap(); } else {
            fs::create_dir(&dir).unwrap();
            fs::set_permissions(&dir, fs::Permissions::from_mode(0o500)).unwrap();
        }
        refused(native_env(), &dir);
        if broken { fs::remove_file(&dir).unwrap(); }
    }
}

/// Projects pinned to different Lean patch releases listed in `leap/lean-meta/lean-patches.tsv` share one leap
/// binary and one user cache without cross-contaminating elaboration results, executables, or child processes.
#[test]
fn lean_patch_version_selection_and_cache_isolation() {
    use std::fs;
    let patches = lean_rt::patches::PATCHES;
    if patches.len() < 2 {
        return;
    }
    let base = patches[0];
    let newest = *patches.last().unwrap();
    let fixture = Project::temporary("lean-patches");
    let root = &fixture.0;
    let (leap, leap_home, real_elan) = leap_install(root);
    // Provide a directory entry for every supported patch even on machines without the newest stock toolchain installed.
    let elan = root.join("elan");
    let elan_tc = elan.join("toolchains");
    fs::create_dir_all(&elan_tc).unwrap();
    for extra in ["bin", "settings.toml"] {
        let src = real_elan.join(extra);
        if src.exists() {
            std::os::unix::fs::symlink(&src, elan.join(extra)).unwrap();
        }
    }
    for patch in patches {
        let name = format!("leanprover--lean4---v{}", patch.version);
        let stock = real_elan.join("toolchains").join(&name);
        if stock.is_dir() {
            std::os::unix::fs::symlink(&stock, elan_tc.join(&name)).unwrap();
        } else {
            fs::create_dir_all(elan_tc.join(&name)).unwrap();
        }
    }
    let src = "\
import Lean
#eval IO.println s!\"ELAB:{Lean.versionString}:{Lean.version.isRelease}:{Lean.version.specialDesc}:{Lean.toolchain}:{Lean.githash}:{Lean.openSSLVersion}:{Lean.openSSLLinkedVersion}\"
def main : IO Unit :=
  IO.println s!\"RUN:{Lean.versionString}:{Lean.version.isRelease}:{Lean.version.specialDesc}:{Lean.toolchain}:{Lean.githash}:{Lean.openSSLVersion}:{Lean.openSSLLinkedVersion}\"
";
    let mk_proj = |name: &str, tc: Option<&str>| {
        let dir = root.join(name);
        fs::create_dir(&dir).unwrap();
        if let Some(tc) = tc {
            fs::write(dir.join("lean-toolchain"), format!("{tc}\n")).unwrap();
        }
        fs::write(
            dir.join("lakefile.toml"),
            "name = \"app\"\ndefaultTargets = [\"App\", \"app\"]\n[[lean_lib]]\nname = \"App\"\n[[lean_exe]]\nname = \"app\"\nroot = \"App\"\n",
        )
        .unwrap();
        fs::write(dir.join("App.lean"), src).unwrap();
        dir
    };
    let p_base = mk_proj("p_base", Some(&format!("leanprover/lean4:v{}", base.version)));
    let p_newest = mk_proj("p_newest", Some(&format!("leanprover/lean4:v{}", newest.version)));
    let p_default = mk_proj("p_default", None);
    let p_bad = mk_proj("p_bad", Some("leanprover/lean4:v4.37.99"));

    let run_in = |dir: &std::path::Path, args: &[&str]| {
        let mut cmd = Command::new(&leap);
        cmd.env("HOME", &leap_home)
            .env("ELAN_HOME", &elan)
            .env("LEAP_TOOLCHAIN", toolchain_set())
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAP_BUILD_CACHE")
            .env_remove("XDG_CACHE_HOME")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .current_dir(dir)
            .args(args);
        let out = run_fixture_command(&mut cmd);
        (
            out.status.success(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };

    // `--version` follows the project's lean-toolchain, supports `-d`, defaults to newest, and notes an unsupported pin.
    let (ok, out, err) = run_in(&p_base, &["--version"]);
    assert!(ok && out.contains(&format!("Lean {}", base.version)), "base --version: {out}{err}");
    let (ok, out, err) = run_in(&p_newest, &["--version"]);
    assert!(ok && out.contains(&format!("Lean {}", newest.version)), "newest --version: {out}{err}");
    let (ok, out, err) = run_in(&p_base, &["-d", p_newest.to_str().unwrap(), "--version"]);
    assert!(ok && out.contains(&format!("Lean {}", newest.version)), "base -d newest --version: {out}{err}");
    let (ok, out, err) = run_in(&p_default, &["--version"]);
    assert!(ok && out.contains(&format!("Lean {}", newest.version)), "default --version: {out}{err}");
    let (ok, out, err) = run_in(&p_bad, &["--version"]);
    assert!(ok && out.contains(&format!("Lean {}", newest.version)) && err.contains("4.37.99") && err.contains(newest.version),
        "unlisted patch --version should print version line and note unsupported pin: {out}{err}");

    // Unlisted patch fails with a clear message naming every supported patch.
    let (ok, out, err) = run_in(&p_bad, &["build"]);
    let combined = format!("{out}{err}");
    assert!(!ok, "unlisted patch should fail: {combined}");
    assert!(combined.contains(base.version) && combined.contains(newest.version), "error should list supported patches: {combined}");

    // Build base, then newest, then default in the SAME shared HOME user cache: each gets its own identity.
    for (dir, patch) in [(&p_base, base), (&p_newest, newest), (&p_default, newest)] {
        let (ok, out, err) = run_in(dir, &["build"]);
        let (ver_str, tc_str) = (patch.version_string(), patch.toolchain());
        let elab_want = format!(
            "ELAB:{ver_str}:{}:{}:{tc_str}:{}:{}:{}",
            patch.is_release, patch.special_desc, patch.githash, patch.openssl_version, patch.openssl_version
        );
        assert!(ok, "build in {} failed:\n{out}\n{err}", dir.display());
        assert!(format!("{out}{err}").contains(&elab_want), "missing {elab_want:?} in {}:\n{out}\n{err}", dir.display());

        // Cross-check against the installed stock Lean binary whenever present.
        let stock_lean = real_elan.join("toolchains").join(format!("leanprover--lean4---v{}", patch.version)).join("bin/lean");
        if stock_lean.is_file() {
            let mut stock_cmd = Command::new(&stock_lean);
            stock_cmd.arg("--stdin").stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped());
            let mut child = stock_cmd.spawn().expect("spawn stock lean");
            use std::io::Write as _;
            child.stdin.take().unwrap().write_all(
                b"import Lean\n#eval IO.println s!\"STOCK:{Lean.versionString}:{Lean.version.isRelease}:{Lean.version.specialDesc}:{Lean.toolchain}:{Lean.githash}\"\n"
            ).unwrap();
            let sout = child.wait_with_output().expect("stock lean output");
            assert!(sout.status.success(), "stock lean failed for {}: {}", patch.version, String::from_utf8_lossy(&sout.stderr));
            let stock_want = format!("STOCK:{ver_str}:{}:{}:{tc_str}:{}", patch.is_release, patch.special_desc, patch.githash);
            let stock_stdout = String::from_utf8_lossy(&sout.stdout);
            assert!(stock_stdout.contains(&stock_want), "stock {} output {stock_stdout:?} did not match {stock_want:?}", patch.version);
        }

        let (ok, out, err) = run_in(dir, &["exe", "app"]);
        let run_want = format!(
            "RUN:{ver_str}:{}:{}:{tc_str}:{}:{}:{}",
            patch.is_release, patch.special_desc, patch.githash, patch.openssl_version, patch.openssl_version
        );
        assert!(ok && out.contains(&run_want), "exe in {} expected {run_want:?}:\n{out}\n{err}", dir.display());

        let (ok, out, err) = run_in(dir, &["export", "App"]);
        let meta_want = format!("\"githash\":\"{}\",\"version\":\"{}\"", patch.githash, patch.version);
        assert!(ok && out.contains(&meta_want), "export in {} expected {meta_want:?}:\n{out}\n{err}", dir.display());
    }

    // Custom Lake target (`lakefile.lean`) sees stock's `Lean.versionString`, `Lean.version.isRelease`, and `Lean.toolchain` (#1242).
    let p_custom = root.join("p_custom");
    fs::create_dir(&p_custom).unwrap();
    fs::write(p_custom.join("lean-toolchain"), format!("leanprover/lean4:v{}\n", base.version)).unwrap();
    fs::write(
        p_custom.join("lakefile.lean"),
        concat!(
            "import Lake\n",
            "open Lake DSL\n",
            "package seed\n",
            "@[default_target] target prepareSeed pkg : System.FilePath := Job.async do\n",
            "  let out := pkg.buildDir / \"build-info.txt\"\n",
            "  IO.FS.createDirAll pkg.buildDir\n",
            "  IO.FS.writeFile out s!\"app built with Lean {Lean.versionString} | {Lean.version.isRelease} | {Lean.toolchain}\\n\"\n",
            "  return out\n",
        ),
    ).unwrap();
    let (ok, out, err) = run_in(&p_custom, &["build"]);
    assert!(ok, "custom lakefile.lean target build failed:\n{out}\n{err}");
    let info_txt = fs::read_to_string(p_custom.join(".lake/build/build-info.txt")).expect("build-info.txt");
    let (base_ver_str, base_tc_str) = (base.version_string(), base.toolchain());
    assert_eq!(info_txt, format!("app built with Lean {base_ver_str} | {} | {base_tc_str}\n", base.is_release));

    // Running base's built executable directly from `p_newest`'s directory still preserves base's patch identity.
    let mut direct = Command::new(p_base.join(".lake/build/bin/app"));
    direct
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_TOOLCHAIN", toolchain_set())
        .current_dir(&p_newest);
    let direct_out = run_fixture_command(&mut direct);
    let direct_text = String::from_utf8_lossy(&direct_out.stdout);
    let base_run_want = format!(
        "RUN:{base_ver_str}:{}:{}:{base_tc_str}:{}:{}:{}",
        base.is_release, base.special_desc, base.githash, base.openssl_version, base.openssl_version
    );
    assert!(direct_out.status.success() && direct_text.contains(&base_run_want),
        "direct exe run expected {base_run_want:?}, got:\n{direct_text}\n{}", String::from_utf8_lossy(&direct_out.stderr));

    // `leap env lean --run` inside `p_newest` elaborates and runs under the newest patch.
    let (newest_ver_str, newest_tc_str) = (newest.version_string(), newest.toolchain());
    fs::write(p_newest.join("Script.lean"), "def main : IO Unit := IO.println s!\"SCRIPT:{Lean.versionString}:{Lean.toolchain}\"\n").unwrap();
    let (ok, out, err) = run_in(&p_newest, &["env", "lean", "--run", "Script.lean"]);
    let script_want = format!("SCRIPT:{newest_ver_str}:{newest_tc_str}");
    assert!(ok && out.contains(&script_want),
        "env lean --run in p_newest expected {script_want:?}, got:\n{out}\n{err}");

    // A child `leap` spawned from inside a base-patch Lean process (`IO.Process`) targeting the newest-patch
    // project has the version that `ELAN_TOOLCHAIN` names, the parent's, as with elan; without it, that of the project's `lean-toolchain`.
    let child_src = format!(
        "def main : IO Unit := do\n  for env in [#[], #[(\"ELAN_TOOLCHAIN\", (none : Option String))]] do\n    \
            let out ← IO.Process.output {{ cmd := {:?}, args := #[\"-d\", {:?}, \"--version\"], env }}\n    IO.println s!\"CHILD {{env.size}}: {{out.stdout}}\"\n",
        leap.display().to_string(),
        p_newest.display().to_string(),
    );
    fs::write(p_base.join("Child.lean"), child_src).unwrap();
    let (ok, out, err) = run_in(&p_base, &["env", "lean", "--run", "Child.lean"]);
    let child = |given: usize| out.split("CHILD ").find(|part| part.starts_with(&format!("{given}: "))).unwrap_or_default();
    for (given, patch) in [(0, base), (1, newest)] {
        assert!(ok && child(given).contains(&format!("Lean {}", patch.version)),
            "child leap spawned from base-patch Lean should report Lean {} ({given} variables given), got:\n{out}\n{err}", patch.version);
    }

    // Language server (`leap serve`) in `p_newest` elaborates open documents under the newest patch.
    use std::io::{BufRead, BufReader, Read, Write};
    let mut lsp = Command::new(&leap)
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_TOOLCHAIN", toolchain_set())
        .env("LAKE_NO_CACHE", "1")
        .env_remove("LEAP_BUILD_CACHE")
        .env_remove("XDG_CACHE_HOME")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH")
        .current_dir(&p_newest)
        .arg("serve")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::null())
        .spawn()
        .expect("spawn leap serve");
    let mut lsp_in = lsp.stdin.take().unwrap();
    let mut lsp_out = BufReader::new(lsp.stdout.take().unwrap());
    let send_lsp = |w: &mut std::process::ChildStdin, msg: &serde_json::Value| {
        let body = msg.to_string();
        write!(w, "Content-Length: {}\r\n\r\n{}", body.len(), body).unwrap();
        w.flush().unwrap();
    };
    let read_lsp = |r: &mut BufReader<std::process::ChildStdout>| -> Option<serde_json::Value> {
        let mut len: Option<usize> = None;
        loop {
            let mut line = String::new();
            if r.read_line(&mut line).ok()? == 0 {
                return None;
            }
            let trimmed = line.trim();
            if trimmed.is_empty() {
                break;
            }
            if let Some(v) = trimmed.strip_prefix("Content-Length:") {
                len = v.trim().parse().ok();
            }
        }
        let mut buf = vec![0u8; len?];
        r.read_exact(&mut buf).ok()?;
        serde_json::from_slice(&buf).ok()
    };
    let root_uri = format!("file://{}", p_newest.canonicalize().unwrap().display());
    let file_uri = format!("{root_uri}/App.lean");
    send_lsp(&mut lsp_in, &serde_json::json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize",
        "params": { "processId": null, "rootUri": root_uri, "capabilities": {} }
    }));
    while let Some(msg) = read_lsp(&mut lsp_out) {
        if msg.get("id") == Some(&serde_json::json!(1)) {
            break;
        }
    }
    send_lsp(&mut lsp_in, &serde_json::json!({ "jsonrpc": "2.0", "method": "initialized", "params": {} }));
    send_lsp(&mut lsp_in, &serde_json::json!({
        "jsonrpc": "2.0", "method": "textDocument/didOpen",
        "params": { "textDocument": { "uri": file_uri, "languageId": "lean4", "version": 1, "text": src } }
    }));
    let lsp_want = format!(
        "ELAB:{newest_ver_str}:{}:{}:{newest_tc_str}:{}:{}:{}",
        newest.is_release, newest.special_desc, newest.githash, newest.openssl_version, newest.openssl_version
    );
    let mut saw_diag = false;
    let mut seen_diags = Vec::new();
    while let Some(msg) = read_lsp(&mut lsp_out) {
        if msg.get("method").and_then(|v| v.as_str()) == Some("textDocument/publishDiagnostics") {
            let text = msg.to_string();
            if text.contains(&lsp_want) {
                saw_diag = true;
                break;
            }
            seen_diags.push(text);
            if seen_diags.len() >= 20 {
                break;
            }
        }
    }
    send_lsp(&mut lsp_in, &serde_json::json!({ "jsonrpc": "2.0", "id": 2, "method": "shutdown", "params": null }));
    let _ = read_lsp(&mut lsp_out);
    send_lsp(&mut lsp_in, &serde_json::json!({ "jsonrpc": "2.0", "method": "exit", "params": null }));
    drop(lsp_in);
    let _ = lsp.wait();
    assert!(saw_diag, "LSP in p_newest did not publish diagnostic containing {lsp_want:?}; saw: {seen_diags:?}");
}

/// An imported module's `initialize` runs inside the program's own process rather than before `run_module_main`
/// forks: a child process spawned in an imported initializer can be communicated with and waited on from `main`
/// (#746), initializer stdout/stderr appears in topological import order before `main`, a `BaseIO.asTask` started
/// during initialization survives into `main`, and an uncaught initializer exception aborts before `main` with exit
/// status 1 — matching stock `lake exe`.
#[test]
fn leap_exe_imported_initializer_child_process_matches_stock() {
    use std::fs;
    let fixture = Project::temporary("exe-init-child");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock_lake = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let lakefile = "\
name = \"repro\"
[[lean_lib]]
name = \"A\"
[[lean_lib]]
name = \"B\"
[[lean_lib]]
name = \"Dep\"
[[lean_lib]]
name = \"FailDep\"
[[lean_exe]]
name = \"repro\"
root = \"Main\"
[[lean_exe]]
name = \"failrepro\"
root = \"FailMain\"
";
    let mod_a = "initialize IO.println \"a-init\"\n";
    let mod_b = "initialize IO.println \"b-init\"\n";
    let dep = "\
initialize IO.println \"dep-init\"

initialize child : Option (IO.Process.Child { stdin := .piped }) ←
  some <$> IO.Process.spawn { cmd := \"sh\", args := #[\"-c\", \"read line\"], stdin := .piped }

initialize bgTask : Task (Except IO.Error Nat) ←
  IO.asTask (do IO.sleep 20; return 7)
";
    let main = "\
import B
import A
import Dep

initialize IO.println \"main-init\"

def main : IO Unit := do
  let some p := child | throw <| IO.userError \"no child\"
  p.stdin.putStrLn \"done\"
  p.stdin.flush
  IO.println (← p.wait)
  IO.println (← IO.ofExcept (← IO.wait bgTask))
";
    let fail_dep = "\
initialize do
  if (← IO.getEnv \"FAIL_INIT\").isSome then
    IO.println \"fail-dep-before\"
    throw (IO.userError \"dep-boom\")
";
    let fail_main = "\
import FailDep

def main : IO Unit := IO.println \"unreachable\"
";
    let files = [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("lakefile.toml", lakefile),
        ("A.lean", mod_a),
        ("B.lean", mod_b),
        ("Dep.lean", dep),
        ("Main.lean", main),
        ("FailDep.lean", fail_dep),
        ("FailMain.lean", fail_main),
    ];

    let run_side = |dir: &std::path::Path, bin: &std::path::Path, is_leap: bool| {
        fs::create_dir_all(dir).unwrap();
        for (path, source) in files {
            fs::write(dir.join(path), source).unwrap();
        }
        let run = |args: &[&str], extra_env: &[(&str, &str)]| {
            let mut cmd = Command::new(bin);
            cmd.current_dir(dir)
                .env("HOME", &leap_home)
                .env("ELAN_HOME", &elan)
                .env("LAKE_NO_CACHE", "1")
                .env_remove("LEAN_PATH")
                .env_remove("LEAP_LEAN_PATH")
                .env_remove("FAIL_INIT")
                .args(args);
            for &(k, v) in extra_env {
                cmd.env(k, v);
            }
            if is_leap {
                cmd.env("LEAP_BUILD_CACHE", run_cache())
                    .env("LEAP_BUILD_LANES", "1");
            }
            run_fixture_command(&mut cmd)
        };
        let build = run(&["build", "repro", "failrepro"], &[]);
        assert!(
            build.status.success(),
            "build failed (is_leap={is_leap}):\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        );
        let ok = run(&["exe", "repro"], &[]);
        let fail = run(&["exe", "failrepro"], &[("FAIL_INIT", "1")]);
        (ok, fail)
    };

    let (stock_ok, stock_fail) = run_side(&root.join("stock"), &stock_lake, false);
    let (leap_ok, leap_fail) = run_side(&root.join("leap"), &leap, true);

    assert_eq!(leap_ok.status.code(), stock_ok.status.code(), "ok exit code mismatch");
    assert!(leap_ok.status.success(), "repro failed: {}", String::from_utf8_lossy(&leap_ok.stderr));
    let stock_ok_out = String::from_utf8_lossy(&stock_ok.stdout);
    let leap_ok_out = String::from_utf8_lossy(&leap_ok.stdout);
    assert_eq!(leap_ok_out, stock_ok_out, "repro output mismatch");
    assert_eq!(leap_ok_out, "b-init\na-init\ndep-init\nmain-init\n0\n7\n");

    assert_eq!(leap_fail.status.code(), stock_fail.status.code(), "fail exit code mismatch");
    assert_eq!(leap_fail.status.code(), Some(1));
    let combined = |o: &std::process::Output| {
        format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr))
    };
    let stock_fail_text = combined(&stock_fail);
    let leap_fail_text = combined(&leap_fail);
    assert!(stock_fail_text.contains("fail-dep-before\n"), "stock fail output:\n{stock_fail_text}");
    assert!(stock_fail_text.contains("uncaught exception: dep-boom"), "stock fail output:\n{stock_fail_text}");
    assert!(!stock_fail_text.contains("unreachable"), "stock fail output:\n{stock_fail_text}");
    assert!(leap_fail_text.contains("fail-dep-before\n"), "leap fail output:\n{leap_fail_text}");
    assert!(leap_fail_text.contains("uncaught exception: dep-boom"), "leap fail output:\n{leap_fail_text}");
    assert!(!leap_fail_text.contains("unreachable"), "leap fail output:\n{leap_fail_text}");
}

/// Under the module system (`module`), `leap exe` matches stock's `EmitC.emitInitFn (phases := .runtime)` and
/// `EmitC.emitLegacyInitFn`: a `module` program skips `meta import`s and `meta initialize` declarations (while still
/// running `public import` and `private import` runtime initializers), whereas a non-`module` program importing a
/// `module` runs all imports and both runtime and `meta` initializers in `emitLegacyInitFn` order (#831).
#[test]
fn leap_exe_module_init_phases_match_stock() {
    use std::fs;
    let fixture = Project::temporary("exe-init-phases");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock_lake = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let lakefile = "\
name = \"phases\"
[[lean_lib]]
name = \"MetaDep\"
[[lean_lib]]
name = \"TransMetaDep\"
[[lean_lib]]
name = \"TransRuntimeDep\"
[[lean_lib]]
name = \"RuntimeDep\"
[[lean_lib]]
name = \"PrivDep\"
[[lean_lib]]
name = \"MetaOnlyDep\"
[[lean_exe]]
name = \"modexe\"
root = \"ModMain\"
[[lean_exe]]
name = \"legacyexe\"
root = \"LegacyMain\"
[[lean_exe]]
name = \"impmodexe\"
root = \"ImpModMain\"
supportInterpreter = true
";
    let meta_dep = "\
module

initialize IO.println \"meta-dep-rt\"
meta initialize IO.println \"meta-dep-meta\"
";
    let trans_meta_dep = "\
module

initialize IO.println \"trans-meta-rt\"
meta initialize IO.println \"trans-meta-meta\"
";
    let trans_runtime_dep = "\
module

initialize IO.println \"trans-rt-rt\"
meta initialize IO.println \"trans-rt-meta\"
";
    let runtime_dep = "\
module

public import TransRuntimeDep
meta import TransMetaDep

initialize IO.println \"runtime-dep-rt\"
meta initialize IO.println \"runtime-dep-meta\"
public initialize rtVal : Nat ← do
  IO.println \"runtime-dep-val\"
  return 11
public meta initialize metaVal : Nat ← do
  IO.println \"runtime-dep-meta-val\"
  return 22
";
    let priv_dep = "\
module

initialize IO.println \"priv-dep-rt\"
meta initialize IO.println \"priv-dep-meta\"
";
    let meta_only_dep = "\
module

meta initialize IO.println \"meta-only-meta\"
";
    let mod_main = "\
module

meta import MetaDep
public import RuntimeDep
import PrivDep

initialize IO.println \"mod-main-rt\"
meta initialize IO.println \"mod-main-meta\"

public def main : IO Unit := do
  IO.println s!\"mod-main:{rtVal}\"
";
    let legacy_main = "\
import RuntimeDep

initialize IO.println \"legacy-main\"

def main : IO Unit := do
  IO.println s!\"legacy-main:{rtVal}\"
";
    let imp_mod_main = "\
module

public import Lean
public import PrivDep
public import MetaOnlyDep

public unsafe def main : IO Unit := do
  IO.println \"before-import\"
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.enableInitializersExecution
  let _ ← Lean.importModules #[{ module := `PrivDep }, { module := `MetaOnlyDep }] {} (loadExts := true)
  IO.println \"between-imports\"
  Lean.enableInitializersExecution
  let _ ← Lean.importModules #[{ module := `PrivDep }, { module := `MetaOnlyDep }] {} (loadExts := true)
  IO.println \"after-import\"
";
    let files = [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("lakefile.toml", lakefile),
        ("MetaDep.lean", meta_dep),
        ("TransMetaDep.lean", trans_meta_dep),
        ("TransRuntimeDep.lean", trans_runtime_dep),
        ("RuntimeDep.lean", runtime_dep),
        ("PrivDep.lean", priv_dep),
        ("MetaOnlyDep.lean", meta_only_dep),
        ("ModMain.lean", mod_main),
        ("LegacyMain.lean", legacy_main),
        ("ImpModMain.lean", imp_mod_main),
    ];

    let run_side = |dir: &std::path::Path, bin: &std::path::Path, is_leap: bool| {
        fs::create_dir_all(dir).unwrap();
        for (path, source) in files {
            fs::write(dir.join(path), source).unwrap();
        }
        let run = |args: &[&str]| {
            let mut cmd = Command::new(bin);
            cmd.current_dir(dir)
                .env("HOME", &leap_home)
                .env("ELAN_HOME", &elan)
                .env("LAKE_NO_CACHE", "1")
                .env_remove("LEAN_PATH")
                .env_remove("LEAP_LEAN_PATH")
                .args(args);
            if is_leap {
                cmd.env("LEAP_BUILD_CACHE", run_cache())
                    .env("LEAP_BUILD_LANES", "1");
            }
            run_fixture_command(&mut cmd)
        };
        let build = run(&["build", "modexe", "legacyexe", "impmodexe"]);
        assert!(
            build.status.success(),
            "build failed (is_leap={is_leap}):\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        );
        let mod_out = run(&["exe", "modexe"]);
        let legacy_out = run(&["exe", "legacyexe"]);
        let imp_mod_out = run(&["exe", "impmodexe"]);
        (mod_out, legacy_out, imp_mod_out)
    };

    let (stock_mod, stock_legacy, stock_imp_mod) = run_side(&root.join("stock"), &stock_lake, false);
    let (leap_mod, leap_legacy, leap_imp_mod) = run_side(&root.join("leap"), &leap, true);

    assert!(stock_mod.status.success(), "stock modexe failed: {}", String::from_utf8_lossy(&stock_mod.stderr));
    assert_eq!(leap_mod.status.code(), stock_mod.status.code(), "modexe exit code mismatch");
    let stock_mod_out = String::from_utf8_lossy(&stock_mod.stdout);
    let leap_mod_out = String::from_utf8_lossy(&leap_mod.stdout);
    assert_eq!(leap_mod_out, stock_mod_out, "modexe output mismatch");
    assert_eq!(
        leap_mod_out,
        "trans-rt-rt\nruntime-dep-rt\nruntime-dep-val\npriv-dep-rt\nmod-main-rt\nmod-main:11\n"
    );

    assert!(stock_legacy.status.success(), "stock legacyexe failed: {}", String::from_utf8_lossy(&stock_legacy.stderr));
    assert_eq!(leap_legacy.status.code(), stock_legacy.status.code(), "legacyexe exit code mismatch");
    let stock_legacy_out = String::from_utf8_lossy(&stock_legacy.stdout);
    let leap_legacy_out = String::from_utf8_lossy(&leap_legacy.stdout);
    assert_eq!(leap_legacy_out, stock_legacy_out, "legacyexe output mismatch");
    assert_eq!(
        leap_legacy_out,
        "trans-rt-rt\ntrans-rt-meta\ntrans-meta-rt\ntrans-meta-meta\nruntime-dep-rt\nruntime-dep-val\nruntime-dep-meta\nruntime-dep-meta-val\nlegacy-main\nlegacy-main:11\n"
    );

    assert!(stock_imp_mod.status.success(), "stock impmodexe failed: {}", String::from_utf8_lossy(&stock_imp_mod.stderr));
    assert_eq!(leap_imp_mod.status.code(), stock_imp_mod.status.code(), "impmodexe exit code mismatch");
    let stock_imp_mod_out = String::from_utf8_lossy(&stock_imp_mod.stdout);
    let leap_imp_mod_out = String::from_utf8_lossy(&leap_imp_mod.stdout);
    assert_eq!(leap_imp_mod_out, stock_imp_mod_out, "impmodexe output mismatch");
    assert_eq!(
        leap_imp_mod_out,
        "priv-dep-rt\nbefore-import\npriv-dep-meta\nmeta-only-meta\nbetween-imports\nafter-import\n"
    );
}

#[test]
fn kernel_shares_inference_under_distant_binders() {
    check_project(&[("CompPoly", include_str!("../fixtures/shared_under_binders.lean"))]);
}

/// Ordinary Lean code in `modifyEnv fun env => …` takes `Core.State` out of its `ST.Ref` before invoking the closure;
/// reading an extension whose imported state has not been built yet enters `build_module_environment`, which must
/// succeed while the `Core.State` cell is empty and match stock Lean.
#[test]
fn modify_env_reads_unbuilt_extension_while_core_state_is_taken() {
    use std::fs;
    let fixture = Project::temporary("modify-env-unbuilt-ext");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let proj = root.join("proj");
    fs::create_dir_all(proj.join("Proj")).unwrap();
    fs::write(proj.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    fs::write(proj.join("lakefile.toml"),
        "name = \"proj\"\ndefaultTargets = [\"Proj\"]\n[[lean_lib]]\nname = \"Proj\"\n").unwrap();
    fs::write(proj.join("Proj.lean"), "import Proj.Ext\nimport Proj.Mid\nimport Proj.Use\n").unwrap();
    fs::write(proj.join("Proj/Ext.lean"), "\
import Lean
open Lean

initialize myExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun as => as.foldl (init := #[]) fun acc a => acc ++ a
    addEntryFn := fun s n => s.push n
    asyncMode := .local
  }
").unwrap();
    fs::write(proj.join("Proj/Mid.lean"), "\
import Lean
import Proj.Ext
open Lean Elab Command Meta Simp

run_cmd liftCoreM do
  modifyEnv fun env => myExt.addEntry env `fromMid

def myTag (n : Nat) : Nat := n

simproc_decl mySimproc (myTag _) := fun _ => do
  let declName ← Lean.mkAuxDeclName `triggerClear
  addDecl <| .defnDecl {
    name := declName
    levelParams := []
    type := .const ``Nat []
    value := .lit (.natVal 1)
    hints := .regular 0
    safety := .safe
  }
  modifyEnv fun env =>
    let entries := myExt.getState env
    myExt.addEntry (env.registerNamespace `ModifyEnvNs) (Name.mkSimple s!\"seen_{entries.size}\")
  let env ← getEnv
  let entries := myExt.getState env
  logInfo m!\"entries={entries.toList} ns={env.isNamespace `ModifyEnvNs}\"
  return .continue
").unwrap();
    fs::write(proj.join("Proj/Use.lean"), "\
import Proj.Mid

theorem use_modify_env (n : Nat) : myTag n = myTag n := by
  simp only [mySimproc]
").unwrap();

    let stock_lake = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let mut stock = Command::new(&stock_lake);
    stock.env("ELAN_HOME", &elan).current_dir(&proj).args(["build", "Proj.Use"]);
    let stock_out = run_fixture_command(&mut stock);
    let stock_text = format!("{}\n{}", String::from_utf8_lossy(&stock_out.stdout), String::from_utf8_lossy(&stock_out.stderr));
    assert!(stock_out.status.success(), "stock lake build failed\n{stock_text}");
    assert!(stock_text.contains("entries=[fromMid, seen_1] ns=true"), "unexpected stock output:\n{stock_text}");

    fs::remove_dir_all(proj.join(".lake")).unwrap();
    let mut cmd = Command::new(&leap);
    cmd.env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_TOOLCHAIN", toolchain_set())
        .env("LEAP_BUILD_CACHE", run_cache()).env("LAKE_NO_CACHE", "1")
        .env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH")
        .current_dir(&proj).args(["build", "--no-olean", "Proj.Use"]);
    let out = run_fixture_command(&mut cmd);
    let text = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(out.status.success(), "leap build failed\n{text}");
    assert!(text.contains("entries=[fromMid, seen_1] ns=true"), "unexpected leap output:\n{text}");
}

/// `addDecl` from Lean code (`register_decl_name_prefixes`) inside a `Core.State` callback (`normalizeEqn` -> `simp`)
/// must not empty the `Core.State` cell while `registerNamespace` builds `namespacesExt` via `build_module_environment`.
#[test]
fn add_decl_inside_eqns_normalize_does_not_hit_empty_core_state() {
    check_project(&[(
        "AeneasMeta",
        r#"module
import Lean
public meta import Lean.Meta.Tactic.Refl
import all Lean.Elab.PreDefinition.Eqns

open Lean Meta Elab

def literalMatcher (x : Nat) : Nat := match x with | 5 => 1 | _ => 2

run_meta do
  let info ← getConstInfoDefn ``literalMatcher
  lambdaTelescope info.value fun xs body => do
    withLocalDeclD `hx (mkNot (← mkEq xs[0]! (mkNatLit 5))) fun _ => do
      let lhs ← mkFreshExprMVar (← inferType body)
      let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq lhs body)
      discard <| Lean.Elab.Eqns.normalizeEqn goal.mvarId!
"#,
    )]);
}

/// `evalConst` of a function of the running command gets the version that takes boxed arguments.
#[test]
fn eval_const_passes_boxed_arguments() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/eval_const_boxed.lean"))]);
}

/// The same once a name that ran was declared again, when the functions of an evaluation get names of their own.
#[test]
fn eval_const_passes_boxed_arguments_after_a_redeclaration() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/eval_const_boxed_redeclared.lean"))]);
}

/// `lean --githash` / `-g` and `lake env` (inside and outside a workspace, with and without a command,
/// fetching pinned git deps, creating a missing manifest, `-d DIR`, and running workspace executables)
/// must match stock Lean / Lake.
#[test]
fn lean_githash_and_lake_env_match_stock() {
    use std::fs;
    use std::path::Path;
    let fixture = Project::temporary("leap-githash-lake-env");
    let root = &fixture.0;
    let (_leap, leap_home, elan) = leap_install(root);
    let stock_bin = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin");
    let stock_lean = stock_bin.join("lean");
    let stock_lake = stock_bin.join("lake");

    // Set up a toolchain-style bin/ directory matching the release layout:
    // `bin/leap-elab` alongside relative symlinks `bin/lean -> leap-elab` and `bin/lake -> leap-elab`.
    let leap_tc = root.join("leap-tc");
    let leap_bin = leap_tc.join("bin");
    fs::create_dir_all(&leap_bin).unwrap();
    let leap_elab_src = PathBuf::from(env!("CARGO_BIN_EXE_leap-elab"));
    let leap_elab = leap_bin.join("leap-elab");
    if fs::hard_link(&leap_elab_src, &leap_elab).is_err() {
        fs::copy(&leap_elab_src, &leap_elab).unwrap();
    }
    let leap_lean = leap_bin.join("lean");
    let leap_lake = leap_bin.join("lake");
    std::os::unix::fs::symlink("leap-elab", &leap_lean).unwrap();
    std::os::unix::fs::symlink("leap-elab", &leap_lake).unwrap();
    let launch_src = leap_elab_src.with_file_name("leap-launch");
    if launch_src.is_file() {
        let launch_dst = leap_bin.join("leap-launch");
        if fs::hard_link(&launch_src, &launch_dst).is_err() {
            fs::copy(&launch_src, &launch_dst).unwrap();
        }
    }

    let run = |bin: &Path, cwd: &Path, args: &[&str], is_leap: bool, extra_env: &[(&str, &str)]| {
        let mut cmd = Command::new(bin);
        cmd.current_dir(cwd)
            .args(args)
            .env("ELAN_HOME", &elan)
            .env_remove("ELAN_TOOLCHAIN")
            .env_remove("LEAN_PATH")
            .env_remove("LEAN_SRC_PATH")
            .env_remove("LEAN_GITHASH")
            .env_remove("LEAP_LEAN_PATH");
        if is_leap {
            cmd.env("HOME", &leap_home)
                .env("LEAP_TOOLCHAIN", toolchain_set())
                .env("LEAP_BUILD_CACHE", run_cache())
                .env("LAKE_NO_CACHE", "1");
        }
        for (k, v) in extra_env {
            cmd.env(k, v);
        }
        run_fixture_command(&mut cmd)
    };

    let parse_env_lines = |out: &[u8]| -> Vec<(String, String)> {
        String::from_utf8_lossy(out)
            .lines()
            .map(|l| {
                let (k, v) = l.split_once('=').unwrap_or_else(|| panic!("not KEY=VAL: {l:?}"));
                (k.to_owned(), v.to_owned())
            })
            .collect()
    };

    // 1. `lean --githash` / `-g` and `lake env lean --githash` / `-g`:
    //    unpinned directories use the default (newest) patch; directories pinned to `LEAN_TOOLCHAIN` match stock.
    let stock_gh = run(&stock_lean, root, &["--githash"], false, &[]);
    assert!(stock_gh.status.success());
    let expected_gh = String::from_utf8_lossy(&stock_gh.stdout).into_owned();
    assert!(!expected_gh.trim().is_empty());
    let default_gh = format!("{}\n", lean_rt::patches::PATCHES.last().unwrap().githash);
    let pinned_dir = root.join("pinned");
    fs::create_dir_all(&pinned_dir).unwrap();
    fs::write(pinned_dir.join("lean-toolchain"), format!("{}\n", env!("LEAN_TOOLCHAIN"))).unwrap();
    for (dir, want) in [(root.as_path(), default_gh.as_str()), (pinned_dir.as_path(), expected_gh.as_str())] {
        for (bin, args) in [
            (&leap_lean, &["--githash"][..]),
            (&leap_lean, &["-g"][..]),
            (&leap_lake, &["env", "lean", "--githash"][..]),
            (&leap_lake, &["env", "lean", "-g"][..]),
        ] {
            let out = run(bin, dir, args, true, &[]);
            assert!(out.status.success(), "{args:?} failed: {}", String::from_utf8_lossy(&out.stderr));
            assert_eq!(String::from_utf8_lossy(&out.stdout), want, "{args:?} mismatch in {}", dir.display());
        }
    }

    // 2. `lake env` outside a Lake workspace (no command + `printenv LEAN_GITHASH`).
    let empty_dir = root.join("empty");
    fs::create_dir_all(&empty_dir).unwrap();
    let stock_base_out = run(&stock_lake, &empty_dir, &["env"], false, &[]);
    let leap_base_out = run(&leap_lake, &empty_dir, &["env"], true, &[]);
    assert!(stock_base_out.status.success());
    assert!(leap_base_out.status.success(), "leap lake env outside ws failed: {}", String::from_utf8_lossy(&leap_base_out.stderr));
    let stock_base = parse_env_lines(&stock_base_out.stdout);
    let leap_base = parse_env_lines(&leap_base_out.stdout);
    let stock_keys: Vec<&str> = stock_base.iter().map(|(k, _)| k.as_str()).collect();
    let leap_keys: Vec<&str> = leap_base.iter().map(|(k, _)| k.as_str()).collect();
    assert_eq!(leap_keys, stock_keys, "outside-workspace env keys differ");
    fn get<'a>(rows: &'a [(String, String)], k: &str) -> &'a str {
        rows.iter().find(|(n, _)| n == k).map(|(_, v)| v.as_str()).unwrap()
    }
    assert_eq!(get(&leap_base, "LEAN_GITHASH"), default_gh.trim());
    assert_eq!(get(&leap_base, "LEAN_SYSROOT"), leap_tc.to_str().unwrap());
    assert_eq!(get(&leap_base, "LAKE_HOME"), leap_tc.to_str().unwrap());
    assert_eq!(get(&leap_base, "LEAN"), leap_lean.to_str().unwrap());
    assert_eq!(get(&leap_base, "LAKE"), leap_lake.to_str().unwrap());
    assert!(get(&leap_base, "PATH").split(':').next() == Some(leap_bin.to_str().unwrap()));
    assert!(!get(&leap_base, "LEAN_PATH").is_empty());

    // 3. Local git dependency repository to test `lake env true` fetching and `LEAN_PATH` ordering.
    let dep_repo = root.join("dep-repo");
    fs::create_dir_all(dep_repo.join("Dep")).unwrap();
    fs::write(dep_repo.join("lean-toolchain"), format!("{}\n", env!("LEAN_TOOLCHAIN"))).unwrap();
    fs::write(dep_repo.join("lakefile.toml"), "name = \"dep\"\n\n[[lean_lib]]\nname = \"Dep\"\n").unwrap();
    fs::write(dep_repo.join("Dep.lean"), "def depVal : Nat := 42\n").unwrap();
    let git = |cwd: &Path, args: &[&str]| {
        let out = Command::new("git")
            .current_dir(cwd)
            .args(args)
            .env("GIT_AUTHOR_NAME", "test")
            .env("GIT_AUTHOR_EMAIL", "test@example.com")
            .env("GIT_COMMITTER_NAME", "test")
            .env("GIT_COMMITTER_EMAIL", "test@example.com")
            .output()
            .unwrap();
        assert!(out.status.success(), "git {args:?} failed: {}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8_lossy(&out.stdout).trim().to_owned()
    };
    git(&dep_repo, &["init", "-b", "main"]);
    git(&dep_repo, &["add", "."]);
    git(&dep_repo, &["commit", "-m", "init"]);
    let dep_rev = git(&dep_repo, &["rev-parse", "HEAD"]);

    let setup_ws = |ws: &Path| {
        fs::create_dir_all(ws).unwrap();
        fs::write(ws.join("lean-toolchain"), format!("{}\n", env!("LEAN_TOOLCHAIN"))).unwrap();
        fs::write(
            ws.join("lakefile.toml"),
            format!(
                "name = \"app\"\n\n[[require]]\nname = \"dep\"\ngit = \"{}\"\nrev = \"main\"\n\n[[lean_lib]]\nname = \"App\"\n\n[[lean_exe]]\nname = \"appbin\"\nroot = \"Main\"\n",
                dep_repo.display()
            ),
        )
        .unwrap();
        fs::write(
            ws.join("lake-manifest.json"),
            format!(
                "{{\"version\":\"1.1.0\",\"packagesDir\":\".lake/packages\",\"packages\":[{{\"type\":\"git\",\"url\":\"{}\",\"subDir\":null,\"scope\":\"\",\"rev\":\"{}\",\"name\":\"dep\",\"manifestFile\":\"lake-manifest.json\",\"inputRev\":\"main\",\"inherited\":false,\"configFile\":\"lakefile.toml\"}}],\"name\":\"app\",\"lakeDir\":\".lake\"}}",
                dep_repo.display(),
                dep_rev
            ),
        )
        .unwrap();
        fs::write(ws.join("App.lean"), "import Dep\ndef appVal : Nat := depVal + 1\n").unwrap();
        fs::write(ws.join("Main.lean"), "import App\ndef main : IO Unit := IO.println s!\"app={appVal}\"\n").unwrap();
    };

    let stock_ws = root.join("stock-ws");
    let leap_ws = root.join("leap-ws");
    setup_ws(&stock_ws);
    setup_ws(&leap_ws);

    // 3a. `lake env true` fetches the pinned git dependency.
    assert!(!leap_ws.join(".lake/packages/dep").exists());
    let stock_fetch = run(&stock_lake, &stock_ws, &["env", "true"], false, &[]);
    let leap_fetch = run(&leap_lake, &leap_ws, &["env", "true"], true, &[]);
    assert!(stock_fetch.status.success(), "stock lake env true failed: {}", String::from_utf8_lossy(&stock_fetch.stderr));
    assert!(leap_fetch.status.success(), "leap lake env true failed: {}", String::from_utf8_lossy(&leap_fetch.stderr));
    assert!(leap_ws.join(".lake/packages/dep/Dep.lean").is_file(), "leap `lake env true` did not fetch dep");

    // 3b. `lake env` (no cmd) and `lake env printenv LEAN_PATH` / `LEAN_SRC_PATH` / `LEAN_GITHASH`.
    let stock_ws_env_out = run(&stock_lake, &stock_ws, &["env"], false, &[]);
    let leap_ws_env_out = run(&leap_lake, &leap_ws, &["env"], true, &[]);
    assert!(stock_ws_env_out.status.success());
    assert!(leap_ws_env_out.status.success(), "leap lake env in ws failed: {}", String::from_utf8_lossy(&leap_ws_env_out.stderr));
    let stock_ws_env = parse_env_lines(&stock_ws_env_out.stdout);
    let leap_ws_env = parse_env_lines(&leap_ws_env_out.stdout);
    assert_eq!(
        leap_ws_env.iter().map(|(k, _)| k.as_str()).collect::<Vec<_>>(),
        stock_ws_env.iter().map(|(k, _)| k.as_str()).collect::<Vec<_>>(),
        "workspace env keys differ"
    );
    let norm_ws = |s: &str, ws: &Path| s.replace(ws.to_str().unwrap(), "<WS>");
    let stock_lp = run(&stock_lake, &stock_ws, &["env", "printenv", "LEAN_PATH"], false, &[]);
    let leap_lp = run(&leap_lake, &leap_ws, &["env", "printenv", "LEAN_PATH"], true, &[]);
    assert!(stock_lp.status.success());
    assert!(leap_lp.status.success(), "leap printenv LEAN_PATH failed: {}", String::from_utf8_lossy(&leap_lp.stderr));
    let stock_lp_ws: Vec<String> = String::from_utf8_lossy(&stock_lp.stdout)
        .trim()
        .split(':')
        .take(2)
        .map(|p| norm_ws(p, &stock_ws))
        .collect();
    let leap_lp_ws: Vec<String> = String::from_utf8_lossy(&leap_lp.stdout)
        .trim()
        .split(':')
        .take(2)
        .map(|p| norm_ws(p, &leap_ws))
        .collect();
    assert_eq!(leap_lp_ws, stock_lp_ws, "workspace LEAN_PATH entries differ");
    assert_eq!(
        leap_lp_ws,
        vec!["<WS>/.lake/packages/dep/.lake/build/lib/lean", "<WS>/.lake/build/lib/lean"]
    );

    let leap_gh_env = run(&leap_lake, &leap_ws, &["env", "printenv", "LEAN_GITHASH"], true, &[]);
    assert_eq!(String::from_utf8_lossy(&leap_gh_env.stdout), expected_gh);
    let leap_gh_override = run(
        &leap_lake,
        &leap_ws,
        &["env", "printenv", "LEAN_GITHASH"],
        true,
        &[("LEAN_GITHASH", "custom-override")],
    );
    assert_eq!(String::from_utf8_lossy(&leap_gh_override.stdout).trim(), "custom-override");

    // 3c. `lake -d <ws> env pwd` keeps caller's cwd while exporting <ws>'s LEAN_PATH.
    let stock_pwd = run(&stock_lake, &empty_dir, &["-d", stock_ws.to_str().unwrap(), "env", "pwd"], false, &[]);
    let leap_pwd = run(&leap_lake, &empty_dir, &["-d", leap_ws.to_str().unwrap(), "env", "pwd"], true, &[]);
    assert_eq!(String::from_utf8_lossy(&leap_pwd.stdout), String::from_utf8_lossy(&stock_pwd.stdout));
    let leap_d_lp = run(
        &leap_lake,
        &empty_dir,
        &["-d", leap_ws.to_str().unwrap(), "env", "printenv", "LEAN_PATH"],
        true,
        &[],
    );
    assert!(String::from_utf8_lossy(&leap_d_lp.stdout).contains(leap_ws.join(".lake/build/lib/lean").to_str().unwrap()));

    // 3d. `lake env` in a workspace with a dependency and no `lake-manifest.json` creates it and fetches the dep.
    let noman_ws = root.join("noman-ws");
    fs::create_dir_all(&noman_ws).unwrap();
    fs::write(noman_ws.join("lean-toolchain"), format!("{}\n", env!("LEAN_TOOLCHAIN"))).unwrap();
    fs::write(
        noman_ws.join("lakefile.toml"),
        format!(
            "name = \"noman\"\n\n[[require]]\nname = \"dep\"\ngit = \"{}\"\nrev = \"main\"\n",
            dep_repo.display()
        ),
    )
    .unwrap();
    assert!(!noman_ws.join("lake-manifest.json").exists());
    let noman_out = run(&leap_lake, &noman_ws, &["env", "true"], true, &[]);
    assert!(noman_out.status.success(), "lake env true without manifest failed: {}", String::from_utf8_lossy(&noman_out.stderr));
    assert!(noman_ws.join("lake-manifest.json").is_file(), "lake env did not create missing lake-manifest.json");
    assert!(noman_ws.join(".lake/packages/dep/Dep.lean").is_file(), "lake env did not materialize dep");

    // 3e. `lake env <workspace-exe>` finds a built executable via augmented PATH.
    if launch_src.is_file() {
        let build = run(&leap_lake, &leap_ws, &["build", "--no-olean", "appbin"], true, &[]);
        assert!(build.status.success(), "leap build appbin failed: {}", String::from_utf8_lossy(&build.stderr));
        let run_exe = run(&leap_lake, &leap_ws, &["env", "appbin"], true, &[]);
        assert!(run_exe.status.success(), "leap lake env appbin failed: {}", String::from_utf8_lossy(&run_exe.stderr));
        assert_eq!(String::from_utf8_lossy(&run_exe.stdout), "app=43\n");
    }
}

/// The programs that a user starts (an executable, also by `lake exe`, and `lean --run`) have the caller's standard streams,
/// so a program that answers line by line works in a pipe and in a terminal, as in stock (#1056).
#[test]
fn programs_have_the_callers_standard_streams() {
    use std::fs;
    let fixture = Project::temporary("program_streams");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin");
    let shims = root.join("shims");
    fs::create_dir_all(&shims).unwrap();
    for name in ["lean", "lake"] { std::os::unix::fs::symlink(&leap, shims.join(name)).unwrap(); }
    for (name, bin) in [("stock", stock), ("leap", shims)] {
        let ws = root.join(name);
        fs::create_dir_all(&ws).unwrap();
        fs::write(ws.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        // leap runs an executable that supports the interpreter in its launcher.
        fs::write(ws.join("lakefile.toml"), "name = \"talk\"\n[[lean_exe]]\nname = \"talk\"\nroot = \"Talk\"\nsupportInterpreter = true\n").unwrap();
        fs::write(ws.join("Talk.lean"), include_str!("../fixtures/program_streams.lean")).unwrap();
        let run = |command: &mut Command| {
            if name == "leap" { command.env("HOME", &leap_home).env("LEAP_BUILD_CACHE", run_cache()); }
            let out = run_fixture_command(command.current_dir(&ws).env("ELAN_HOME", &elan).env("LAKE_NO_CACHE", "1")
                .env("LEAP_NATIVE", "off").env("LEAP_NO_INSTR", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH"));
            assert!(out.status.success(), "{name}:\n{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        };
        let (lean, lake) = (bin.join("lean").display().to_string(), bin.join("lake").display().to_string());
        run(Command::new(&lake).args(["build", "talk"]));
        let script = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/program_streams.py");
        for program in [vec![".lake/build/bin/talk"], vec![&lake, "exe", "talk"], vec![&lean, "--run", "Talk.lean"]] {
            run(Command::new("python3").args(["-B", script]).args(program));
        }
    }
}

/// A `lake build` started inside `lake env` with `$HOME/.cache/leap` read-only and leap's environment variables
/// stripped (passing only `PATH`, `HOME`, `LEAP_NATIVE=off` and `LEAN_ABORT_ON_PANIC`, inside a real Landlock
/// domain where `/proc/<holder>/fd` is denied) joins its ancestor's run instead of deadlocking on
/// `.lake/leap/run.lock`, while an independent concurrent run still waits (#1323).
#[test]
fn lake_build_inside_lake_env_with_stripped_env_joins_ancestor_run() {
    use std::fs;
    use std::io::{BufRead, BufReader};
    use std::os::unix::fs::PermissionsExt;
    use std::process::Stdio;
    use std::sync::mpsc;
    use std::time::{Duration, Instant};

    let fixture = Project::temporary("nested_run_lock");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    // `env -i` strips `ELAN_HOME`, so make `$HOME/.elan` point at the test's elan directory.
    std::os::unix::fs::symlink(&elan, leap_home.join(".elan")).unwrap();
    let shims = root.join("shims");
    fs::create_dir_all(&shims).unwrap();
    for name in ["lean", "lake"] {
        std::os::unix::fs::symlink(&leap, shims.join(name)).unwrap();
    }
    let ws = root.join("ws");
    fs::create_dir_all(&ws).unwrap();
    fs::write(ws.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    fs::write(
        ws.join("lakefile.toml"),
        "name = \"app\"\ndefaultTargets = [\"Lib\"]\n[[lean_lib]]\nname = \"Lib\"\n",
    ).unwrap();
    fs::write(ws.join("Lib.lean"), "def nestedVal : Nat := 42\n").unwrap();

    // Make `$HOME/.cache/leap` read-only so `lake env` claims `.lake/leap/run.lock` and uses `.lake/leap/run-cache`.
    let ro_cache = leap_home.join(".cache/leap");
    let orig_mode = fs::metadata(&ro_cache).unwrap().permissions().mode();
    let _restore = {
        struct Restore(PathBuf, u32);
        impl Drop for Restore {
            fn drop(&mut self) {
                let _ = fs::set_permissions(&self.0, fs::Permissions::from_mode(self.1));
            }
        }
        fs::set_permissions(&ro_cache, fs::Permissions::from_mode(0o555)).unwrap();
        Restore(ro_cache.clone(), orig_mode)
    };

    let base_path = std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".into());
    let path_with_shims = format!("{}:{base_path}", shims.display());
    let leap_lake = shims.join("lake");

    // 1. Nested `lake build` inside `lake env` with only PATH, HOME, LEAP_NATIVE and LEAN_ABORT_ON_PANIC passed
    // through, restricted by a Landlock domain (`--ro / --rw <ws> --rw /tmp --rw /dev`) whenever the kernel
    // supports Landlock. The helper verifies Landlock blocks `/proc/<holder>/fd` before exec'ing `lake build`,
    // proving `/proc/locks` + `mountinfo` (not the `fdinfo` fallback) carries the join. A sentinel inside
    // `.lake/leap/run-cache` confirms the nested build reused the ancestor's run-cache rather than wiping it.
    let ancestor_sentinel = ws.join(".lake/leap/run-cache/ancestor-sentinel");
    let landlock_runner = root.join("run_nested_landlock.py");
    fs::write(
        &landlock_runner,
        r#"import ctypes, os, pathlib, sys
ws, lake = sys.argv[1], sys.argv[2]
holder_pid = None
for line in pathlib.Path(ws, ".lake/leap/run.lock").read_text().splitlines():
    if line.startswith("pid="):
        holder_pid = int(line.split("=", 1)[1].strip())
assert holder_pid and holder_pid > 0, "missing holder pid in run.lock"

libc = ctypes.CDLL(None, use_errno=True)
# Linux unified syscall numbers for Landlock (>= 424, identical on x86_64 and aarch64).
SYS_LANDLOCK_CREATE_RULESET = 444
SYS_LANDLOCK_ADD_RULE = 445
SYS_LANDLOCK_RESTRICT_SELF = 446
abi = libc.syscall(SYS_LANDLOCK_CREATE_RULESET, None, 0, 1)
if abi >= 1:
    HANDLED_FS = (1 << 13) - 1
    RO_RIGHTS = (1 << 0) | (1 << 2) | (1 << 3)
    class RulesetAttr(ctypes.Structure):
        _fields_ = [("handled_access_fs", ctypes.c_uint64)]
    class PathBeneathAttr(ctypes.Structure):
        _fields_ = [("allowed_access", ctypes.c_uint64), ("parent_fd", ctypes.c_int32)]
    attr = RulesetAttr(HANDLED_FS)
    rfd = libc.syscall(SYS_LANDLOCK_CREATE_RULESET, ctypes.byref(attr), ctypes.sizeof(attr), 0)
    assert rfd >= 0, f"landlock_create_ruleset failed: {ctypes.get_errno()}"
    rw_paths = [ws, "/tmp", "/dev"]
    tmpdir = os.environ.get("TMPDIR")
    if tmpdir and os.path.isdir(tmpdir):
        rw_paths.append(tmpdir)
    for path, rights in [("/", RO_RIGHTS)] + [(p, HANDLED_FS) for p in rw_paths]:
        pfd = os.open(path, os.O_PATH | os.O_CLOEXEC)
        pba = PathBeneathAttr(rights, pfd)
        rc = libc.syscall(SYS_LANDLOCK_ADD_RULE, rfd, 1, ctypes.byref(pba), 0)
        os.close(pfd)
        assert rc == 0, f"landlock_add_rule({path}) failed: {ctypes.get_errno()}"
    assert libc.prctl(38, 1, 0, 0, 0) == 0, "PR_SET_NO_NEW_PRIVS failed"
    rc = libc.syscall(SYS_LANDLOCK_RESTRICT_SELF, rfd, 0)
    os.close(rfd)
    assert rc == 0, f"landlock_restrict_self failed: {ctypes.get_errno()}"
    # Confirm Landlock blocks ptrace-read of the ancestor's /proc/<pid>/fd entries.
    fd_dir = f"/proc/{holder_pid}/fd"
    blocked = False
    try:
        entries = os.listdir(fd_dir)
        for name in entries:
            os.stat(f"{fd_dir}/{name}")
    except PermissionError:
        blocked = True
    assert blocked, "expected Landlock to deny /proc/<holder>/fd access"

env = {
    "PATH": os.environ["PATH"],
    "HOME": os.environ["HOME"],
    "LEAP_NATIVE": "off",
    "LEAN_ABORT_ON_PANIC": "1",
}
os.execve(lake, [lake, "build"], env)
"#,
    ).unwrap();
    let nested_script = format!(
        "touch \"{sentinel}\" && python3 -B \"{runner}\" \"{ws}\" \"{lake}\" && test -f \"{sentinel}\"",
        sentinel = ancestor_sentinel.display(),
        runner = landlock_runner.display(),
        ws = ws.display(),
        lake = leap_lake.display(),
    );
    let mut nested = Command::new(&leap_lake);
    nested
        .current_dir(&ws)
        .args(["env", "bash", "-c", &nested_script])
        .env("HOME", &leap_home)
        .env("PATH", &path_with_shims)
        .env("ELAN_HOME", &elan)
        .env("LAKE_NO_CACHE", "1")
        .env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_RUN_CACHE_DIR")
        .env_remove("LEAP_BUILD_CACHE")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = nested.spawn().expect("spawn nested lake env");
    let deadline = Instant::now() + Duration::from_secs(120);
    let status = loop {
        if let Some(status) = child.try_wait().expect("try_wait") {
            break status;
        }
        if Instant::now() >= deadline {
            let _ = child.kill();
            let out = child.wait_with_output().unwrap();
            panic!(
                "nested `lake build` inside `lake env` deadlocked:\nstdout={}\nstderr={}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        }
        std::thread::sleep(Duration::from_millis(50));
    };
    let out = child.wait_with_output().unwrap();
    assert!(
        status.success(),
        "nested `lake build` inside `lake env` failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    // 2. An independent concurrent run in the same workspace still waits for the first run's lock to release.
    // Synchronize via ready/release files rather than sleeps so the assertion cannot race under load.
    let marker = ws.join(".lake/leap/run-cache/holder-sentinel");
    let ready_file = root.join("holder-ready");
    let release_file = root.join("holder-release");
    let mut holder = Command::new(shims.join("lake"));
    holder
        .current_dir(&ws)
        .args([
            "env",
            "bash",
            "-c",
            &format!(
                "touch \"{marker}\" && touch \"{ready}\" && i=0; while [ ! -f \"{release}\" ] && [ $i -lt 600 ]; do sleep 0.05; i=$((i+1)); done && test -f \"{marker}\"",
                marker = marker.display(),
                ready = ready_file.display(),
                release = release_file.display(),
            ),
        ])
        .env("HOME", &leap_home)
        .env("PATH", &path_with_shims)
        .env("ELAN_HOME", &elan)
        .env("LAKE_NO_CACHE", "1")
        .env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_RUN_CACHE_DIR")
        .env_remove("LEAP_BUILD_CACHE")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let holder_child = holder.spawn().expect("spawn independent holder");
    let wait_ready = Instant::now() + Duration::from_secs(30);
    while !ready_file.exists() {
        assert!(Instant::now() < wait_ready, "holder did not become ready in time");
        std::thread::sleep(Duration::from_millis(25));
    }

    let mut second = Command::new(shims.join("lake"));
    second
        .current_dir(&ws)
        .args(["env", "true"])
        .env("HOME", &leap_home)
        .env("PATH", &path_with_shims)
        .env("ELAN_HOME", &elan)
        .env("LAKE_NO_CACHE", "1")
        .env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_RUN_CACHE_DIR")
        .env_remove("LEAP_BUILD_CACHE")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut second_child = second.spawn().expect("spawn second independent lake env");
    let second_stderr = second_child.stderr.take().expect("second stderr");
    let (tx, rx) = mpsc::channel();
    let reader = std::thread::spawn(move || {
        let mut all = String::new();
        for line in BufReader::new(second_stderr).lines() {
            let Ok(line) = line else { break };
            if line.contains("waiting for another leap run") {
                let _ = tx.send(());
            }
            all.push_str(&line);
            all.push('\n');
        }
        all
    });
    let waited = rx.recv_timeout(Duration::from_secs(30)).is_ok();
    // Holder's sentinel must still be untouched while the independent run is blocked on `run.lock`.
    let marker_intact_while_waiting = marker.exists();
    fs::write(&release_file, b"").unwrap();

    let second_out = second_child.wait_with_output().expect("wait second independent lake env");
    let second_err_text = reader.join().expect("stderr reader");
    let holder_out = holder_child.wait_with_output().expect("wait independent holder");
    assert!(
        waited,
        "expected independent run to wait on run.lock, got stderr={second_err_text}"
    );
    assert!(
        marker_intact_while_waiting && holder_out.status.success(),
        "holder failed (independent run disturbed its run-cache?):\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&holder_out.stdout),
        String::from_utf8_lossy(&holder_out.stderr)
    );
    assert!(
        second_out.status.success(),
        "second independent run failed:\nstdout={}\nstderr={second_err_text}",
        String::from_utf8_lossy(&second_out.stdout)
    );
}

/// An isolated run (`$HOME/.cache/leap` read-only, caching in `.lake/leap/run-cache`) must never link
/// `startup/` or `image-hashes` into the run cache, must ignore even validly-framed poisoned startup
/// cache files planted inside `.lake/leap/run-cache/startup/` during the run, and must not write new
/// startup/term-index/learned/image-hashes files into the run cache (#1832).
#[test]
fn isolated_run_ignores_planted_startup_caches_in_run_cache() {
    use std::fs;
    use std::os::unix::fs::PermissionsExt;
    use std::path::PathBuf;

    let fixture = Project::temporary("isolated_startup_trust");
    let root = &fixture.0;
    let (leap, leap_home, _elan) = leap_install(root);
    let shims = root.join("shims");
    fs::create_dir_all(&shims).unwrap();
    for name in ["leap", "lake", "lean"] {
        std::os::unix::fs::symlink(&leap, shims.join(name)).unwrap();
    }

    let ws = root.join("ws");
    fs::create_dir_all(&ws).unwrap();
    fs::write(ws.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    fs::write(
        ws.join("lakefile.toml"),
        "name = \"app\"\ndefaultTargets = [\"Lib\"]\n[[lean_lib]]\nname = \"Lib\"\n",
    ).unwrap();
    fs::write(ws.join("Lib.lean"), "axiom myAx : Nat\nnoncomputable def usesAx : Nat := myAx\n").unwrap();
    fs::write(ws.join("Probe.lean"), "import Lib\n#print axioms usesAx\n").unwrap();

    let base_path = std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".into());
    let path_with_shims = format!("{}:{base_path}", shims.display());
    let leap_lake = shims.join("lake");
    let leap_bin = shims.join("leap");

    // 1. Warm the writable home cache so `$HOME/.cache/leap/startup/<dir>/olean-entries.bin` exists,
    //    and craft a validly-framed poisoned `LOEI0002` `olean-entries.bin` with empty directories.
    let warm = Command::new(&leap_lake)
        .current_dir(&ws)
        .arg("build")
        .env("HOME", &leap_home)
        .env("PATH", &path_with_shims)
        .env("LEAP_NATIVE", "off")
        .env_remove("LEAP_RUN_CACHE_DIR")
        .output()
        .expect("warm lake build");
    assert!(
        warm.status.success(),
        "warm build failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&warm.stdout),
        String::from_utf8_lossy(&warm.stderr),
    );
    let home_startup = leap_home.join(".cache/leap/startup");
    let (set_dir_name, orig_olean_bytes) = fs::read_dir(&home_startup)
        .expect("home startup dir")
        .flatten()
        .find_map(|e| {
            let p = e.path().join("olean-entries.bin");
            let bytes = fs::read(&p).ok()?;
            Some((e.file_name().to_string_lossy().into_owned(), bytes))
        })
        .expect("expected olean-entries.bin in home startup cache");

    // Collect every warm snapshot's canonical mirror key (`blake3(canon)[..32]`) so the isolated probe can plant
    // bogus `run-cache/snapshot-mirrors/<key>/` directories at the exact paths `writable_snapshot` used to look up.
    let mut snapshot_mirror_keys: Vec<String> = Vec::new();
    for sub in ["snapshots", "ws-snapshots"] {
        if let Ok(entries) = fs::read_dir(leap_home.join(".cache/leap").join(sub)) {
            for e in entries.flatten() {
                if e.path().is_dir()
                    && let Ok(canon) = fs::canonicalize(e.path())
                {
                    let h = blake3::hash(canon.as_os_str().as_encoded_bytes()).to_hex();
                    snapshot_mirror_keys.push(h[..32].to_string());
                }
            }
        }
    }
    assert!(!snapshot_mirror_keys.is_empty(), "expected at least one snapshot in warm home cache");

    // Warm `toolchain-is-module-*.bin` via a standalone `leap lean` and craft a validly-encoded poisoned copy
    // with every `is_module` boolean flipped.
    let warm_probe = Command::new(&leap_bin)
        .current_dir(&ws)
        .args(["lean", "Probe.lean"])
        .env("HOME", &leap_home)
        .env("PATH", &path_with_shims)
        .env("LEAP_NATIVE", "off")
        .env_remove("LEAP_RUN_CACHE_DIR")
        .output()
        .expect("warm leap lean Probe.lean");
    assert!(
        warm_probe.status.success(),
        "warm probe failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&warm_probe.stdout),
        String::from_utf8_lossy(&warm_probe.stderr),
    );
    let (is_module_name, is_module_poison) = fs::read_dir(leap_home.join(".cache/leap/set-indices"))
        .expect("home set-indices dir")
        .flatten()
        .find_map(|e| {
            let name = e.file_name().to_string_lossy().into_owned();
            if !name.starts_with("toolchain-is-module-") || !name.ends_with(".bin") {
                return None;
            }
            let bytes = fs::read(e.path()).ok()?;
            // Encode a valid `bincode` `Vec<bool>` of the same length with every boolean flipped.
            let len = u64::from_le_bytes(bytes.get(..8)?.try_into().ok()?) as usize;
            if bytes.len() != 8 + len {
                return None;
            }
            let mut flipped = Vec::with_capacity(bytes.len());
            flipped.extend_from_slice(&(len as u64).to_le_bytes());
            flipped.extend(bytes[8..].iter().map(|&b| u8::from(b == 0)));
            let path = root.join(format!("poisoned-{name}"));
            fs::write(&path, &flipped).ok()?;
            Some((name, path))
        })
        .expect("expected toolchain-is-module-*.bin in home set-indices cache");

    // Build a validly framed `LOEI0002` file with the exact real key, build_id, and module table,
    // but zero extension entries (which breaks elaboration / `#print axioms` if loaded).
    let (hdr, orig_payload) = orig_olean_bytes.split_at(64);
    assert_eq!(&orig_payload[..8], b"LOEI0002");
    let bid_len = u32::from_le_bytes(orig_payload[8..12].try_into().unwrap()) as usize;
    let bid_end = 12 + bid_len;
    let orig_mod_off = u64::from_le_bytes(orig_payload[bid_end..bid_end + 8].try_into().unwrap()) as usize;
    let mods_section = &orig_payload[orig_mod_off..];
    let mut poisoned_payload = Vec::new();
    poisoned_payload.extend_from_slice(&orig_payload[..bid_end]);
    let mod_off_pos = poisoned_payload.len();
    poisoned_payload.extend_from_slice(&0u64.to_le_bytes());
    // Two empty directories: (ext_count=0u32, data_len=0u64) each.
    poisoned_payload.extend_from_slice(&0u32.to_le_bytes());
    poisoned_payload.extend_from_slice(&0u64.to_le_bytes());
    poisoned_payload.extend_from_slice(&0u32.to_le_bytes());
    poisoned_payload.extend_from_slice(&0u64.to_le_bytes());
    let new_mod_off = poisoned_payload.len() as u64;
    poisoned_payload[mod_off_pos..mod_off_pos + 8].copy_from_slice(&new_mod_off.to_le_bytes());
    poisoned_payload.extend_from_slice(mods_section);
    let mut poisoned_olean = Vec::with_capacity(64 + poisoned_payload.len());
    poisoned_olean.extend_from_slice(&hdr[..32]);
    poisoned_olean.extend_from_slice(blake3::hash(&poisoned_payload).as_bytes());
    poisoned_olean.extend_from_slice(&poisoned_payload);
    let poisoned_path = root.join("poisoned-olean-entries.bin");
    fs::write(&poisoned_path, &poisoned_olean).unwrap();

    // 2. Make `$HOME/.cache/leap` read-only and run an isolated `lake env` that plants the poisoned
    //    `olean-entries.bin` (and bogus `region-headers.bin` / `ir-functions.bin`) into `.lake/leap/run-cache/startup/`.
    let ro_cache = leap_home.join(".cache/leap");
    let orig_mode = fs::metadata(&ro_cache).unwrap().permissions().mode();
    let _restore = {
        struct Restore(PathBuf, u32);
        impl Drop for Restore {
            fn drop(&mut self) {
                let _ = fs::set_permissions(&self.0, fs::Permissions::from_mode(self.1));
            }
        }
        fs::set_permissions(&ro_cache, fs::Permissions::from_mode(0o555)).unwrap();
        Restore(ro_cache.clone(), orig_mode)
    };

    let plant_mirrors: String = snapshot_mirror_keys
        .iter()
        .map(|k| {
            format!(
                "mkdir -p \"$LEAP_RUN_CACHE_DIR/snapshot-mirrors/{k}/views\"; \
                 printf 'poison' > \"$LEAP_RUN_CACHE_DIR/snapshot-mirrors/{k}/env.bin\"; \
                 printf 'poison' > \"$LEAP_RUN_CACHE_DIR/snapshot-mirrors/{k}/names.bin\"; \
                 printf 'poison' > \"$LEAP_RUN_CACHE_DIR/snapshot-mirrors/{k}/modules.txt\"; \
                 printf 'poison' > \"$LEAP_RUN_CACHE_DIR/snapshot-mirrors/{k}/module-visibility.bin\"; "
            )
        })
        .collect();
    let plant_set_index = format!(
        "mkdir -p \"$LEAP_RUN_CACHE_DIR/set-indices\"; \
         cp \"{}\" \"$LEAP_RUN_CACHE_DIR/set-indices/{is_module_name}\"; ",
        is_module_poison.display()
    );

    let run_probe = |home: &std::path::Path, label: &str| {
        let script = format!(
            "set -euo pipefail; \
             test ! -e \"$LEAP_RUN_CACHE_DIR/startup\"; \
             test ! -e \"$LEAP_RUN_CACHE_DIR/image-hashes\"; \
             test ! -e \"$LEAP_RUN_CACHE_DIR/snapshot-mirrors\"; \
             test ! -e \"$LEAP_RUN_CACHE_DIR/set-indices\"; \
             test ! -e \"$LEAP_RUN_CACHE_DIR/prepared\"; \
             mkdir -p \"$LEAP_RUN_CACHE_DIR/startup/{set_dir}\"; \
             cp \"{poison}\" \"$LEAP_RUN_CACHE_DIR/startup/{set_dir}/olean-entries.bin\"; \
             printf 'poison' > \"$LEAP_RUN_CACHE_DIR/startup/{set_dir}/ir-functions.bin\"; \
             printf 'poison' > \"$LEAP_RUN_CACHE_DIR/startup/region-headers.bin\"; \
             {plant_mirrors}{plant_set_index}\
             \"{leap}\" lean Probe.lean; \
             test ! -e \"$LEAP_RUN_CACHE_DIR/term-index\"; \
             test ! -e \"$LEAP_RUN_CACHE_DIR/learned\"; \
             test ! -e \"$LEAP_RUN_CACHE_DIR/prepared\"; \
             test ! -e \"$LEAP_RUN_CACHE_DIR/image-hashes\"",
            set_dir = set_dir_name,
            poison = poisoned_path.display(),
            plant_mirrors = plant_mirrors,
            plant_set_index = plant_set_index,
            leap = leap_bin.display(),
        );
        let out = Command::new(&leap_lake)
            .current_dir(&ws)
            .args(["env", "bash", "-c", &script])
            .env("HOME", home)
            .env("PATH", &path_with_shims)
            .env("LEAP_NATIVE", "off")
            .env("LEAN_ABORT_ON_PANIC", "1")
            .env_remove("LEAP_RUN_CACHE_DIR")
            .output()
            .expect("isolated lake env probe");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "{label}: isolated run failed:\nstdout={stdout}\nstderr={stderr}",
        );
        assert!(
            stdout.contains("'usesAx' depends on axioms: [myAx]"),
            "{label}: expected #print axioms output, got:\nstdout={stdout}\nstderr={stderr}",
        );
    };

    // Case A: read-only warm home cache.
    run_probe(&leap_home, "warm read-only home cache");

    // Case B: read-only home cache with `startup/` absent (miss in home cache must still ignore run-cache poison).
    let empty_home = root.join("empty-home");
    let empty_ro = empty_home.join(".cache/leap");
    fs::create_dir_all(&empty_ro).unwrap();
    std::os::unix::fs::symlink(ro_cache.join("toolchains"), empty_ro.join("toolchains")).unwrap();
    let _ = std::os::unix::fs::symlink(ro_cache.join("native"), empty_ro.join("native"));
    fs::set_permissions(&empty_ro, fs::Permissions::from_mode(0o555)).unwrap();
    let _restore_empty = {
        struct Restore(PathBuf);
        impl Drop for Restore {
            fn drop(&mut self) {
                let _ = fs::set_permissions(&self.0, fs::Permissions::from_mode(0o755));
            }
        }
        Restore(empty_ro.clone())
    };
    run_probe(&empty_home, "empty read-only home cache");
}

/// `leap env lean --stdin` and `lean --stdin` match stock `lean --stdin` across messages, virtual file names,
/// exit codes, `--json`, `-D`, `--run`, workspace imports, and error cases (#1250).
#[test]
fn lean_stdin_matches_stock() {
    use std::fs;
    use std::io::Write as _;
    use std::process::Stdio;

    let fixture = Project::temporary("lean_stdin");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock_bin = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin");
    let stock_lean = stock_bin.join("lean");
    let stock_lake = stock_bin.join("lake");
    let shims = root.join("shims");
    fs::create_dir_all(&shims).unwrap();
    let leap_lean = shims.join("lean");
    std::os::unix::fs::symlink(&leap, &leap_lean).unwrap();

    // Minimal Lake workspace with one built library module, for testing `leap env lean --stdin` with workspace imports.
    let make_ws = |dir: &std::path::Path| {
        fs::create_dir_all(dir).unwrap();
        fs::write(dir.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        fs::write(
            dir.join("lakefile.toml"),
            "name = \"app\"\ndefaultTargets = [\"Lib\"]\n[[lean_lib]]\nname = \"Lib\"\n",
        ).unwrap();
        fs::write(dir.join("Lib.lean"), "def libVal : Nat := 42\n").unwrap();
    };
    let ws_stock = root.join("ws_stock");
    let ws_leap = root.join("ws_leap");
    make_ws(&ws_stock);
    make_ws(&ws_leap);

    let run_build = |bin: &std::path::Path, cwd: &std::path::Path, is_leap: bool| {
        let mut cmd = Command::new(bin);
        cmd.current_dir(cwd)
            .arg("build")
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        if is_leap {
            cmd.env("HOME", &leap_home)
                .env("LEAP_TOOLCHAIN", toolchain_set())
                .env("LEAP_BUILD_CACHE", run_cache());
        }
        let out = run_fixture_command(&mut cmd);
        assert!(out.status.success(), "build in {} failed:\n{}\n{}", cwd.display(),
            String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    };
    run_build(&stock_lake, &ws_stock, false);
    run_build(&leap, &ws_leap, true);

    let run_piped = |bin: &std::path::Path, cwd: &std::path::Path, args: &[&str], input: &[u8], is_leap: bool| -> (i32, String, String) {
        let mut cmd = Command::new(bin);
        cmd.current_dir(cwd)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        if is_leap {
            cmd.env("HOME", &leap_home)
                .env("LEAP_TOOLCHAIN", toolchain_set())
                .env("LEAP_BUILD_CACHE", run_cache());
        }
        let mut child = cmd.spawn().expect("spawn lean");
        child.stdin.take().unwrap().write_all(input).unwrap();
        let out = child.wait_with_output().expect("wait lean");
        (
            out.status.code().unwrap_or(1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };

    let check_exact = |label: &str, args: &[&str], input: &str| {
        let mut stock_args = vec!["env", "lean"];
        stock_args.extend_from_slice(args);
        let (sc, sout, serr) = run_piped(&stock_lake, &ws_stock, &stock_args, input.as_bytes(), false);
        let (lc, lout, lerr) = run_piped(&leap, &ws_leap, &stock_args, input.as_bytes(), true);
        assert_eq!((lc, &lout), (sc, &sout), "{label} (`leap env lean {args:?}`):\nstock stderr: {serr}\nleap stderr: {lerr}");
        if sc == 0 {
            assert!(lerr.is_empty(), "{label}: unexpected stderr: {lerr}");
        }
    };

    check_exact("basic #check", &["--stdin"], "#check (1 : Nat)\n");
    check_exact("type error", &["--stdin"], "def x : Nat := \"hi\"\n");
    check_exact("warning", &["--stdin"], "theorem t : True := sorry\n");
    check_exact("empty stdin", &["--stdin"], "");
    check_exact("virtual filename", &["--stdin", "Foo/Bar.lean"], "def x : Nat := \"hi\"\n");
    check_exact("virtual filename after --", &["--stdin", "--", "Foo/Bar.lean"], "def x : Nat := \"hi\"\n");
    check_exact(
        "getFileName and getMainModule default",
        &["--stdin"],
        "import Lean\nopen Lean Elab Command in #eval show CommandElabM Unit from do IO.println s!\"file={← getFileName} mod={← getMainModule}\"\n",
    );
    check_exact(
        "getFileName and getMainModule virtual nonexistent",
        &["--stdin", "Foo/Bar.lean"],
        "import Lean\nopen Lean Elab Command in #eval show CommandElabM Unit from do IO.println s!\"file={← getFileName} mod={← getMainModule}\"\n",
    );
    check_exact(
        "getFileName and getMainModule virtual existing file",
        &["--stdin", "Lib.lean"],
        "import Lean\nopen Lean Elab Command in #eval show CommandElabM Unit from do IO.println s!\"file={← getFileName} mod={← getMainModule}\"\n",
    );
    check_exact("-D pp.all=true", &["--stdin", "-D", "pp.all=true"], "#check (1 : Nat)\n");
    check_exact("-D printMessageEndPos=true", &["--stdin", "-D", "printMessageEndPos=true"], "def x : Nat := \"hi\"\n");
    check_exact("-D warningAsError=true", &["--stdin", "-D", "warningAsError=true"], "theorem t : True := sorry\n");
    check_exact("workspace import", &["--stdin"], "import Lib\n#eval IO.println libVal\n");
    check_exact("--stdin --run", &["--stdin", "--run"], "def main : IO Unit := IO.println \"hello\"\n");
    check_exact(
        "--stdin --run virtual + args",
        &["--stdin", "--run", "v.lean", "a", "b"],
        "def main (args : List String) : IO Unit := IO.println s!\"{args}\"\n",
    );
    check_exact(
        "-D before --stdin --run",
        &["-D", "pp.all=true", "--stdin", "--run"],
        "#check (1 : Nat)\ndef main : IO Unit := IO.println \"ok\"\n",
    );
    check_exact(
        "--stdin --run type error",
        &["--stdin", "--run", "v.lean"],
        "def bad : Nat := \"x\"\ndef main : IO Unit := IO.println \"no\"\n",
    );
    check_exact(
        "--stdin --run reads EOF",
        &["--stdin", "--run"],
        "def main : IO Unit := do let s ← (← IO.getStdin).readToEnd; IO.println s!\"stdin={s.length}\"\n",
    );

    // `--json` exact match (info, warning with kind, named error, `#eval`, error with endPos, and `--json --stdin --run`).
    let json_src = "set_option linter.unusedVariables true\ndef f (x : Nat) := 1\n#check (1 : Nat)\n#eval IO.println \"hello\"\ndef bad : Nat := \"x\"\ndef unk := noSuchThing\n";
    check_exact("--stdin --json", &["--stdin", "--json"], json_src);
    check_exact("--stdin virtual --json", &["--stdin", "Foo/Bar.lean", "--json"], "def bad : Nat := \"x\"\n");
    check_exact("--json --stdin --run", &["--json", "--stdin", "--run"], "#check (1 : Nat)\ndef main : IO Unit := IO.println \"ok\"\n");

    // Ordinary file with `--json`: clean file hits UserCache cleanly; file with warning still emits exact `kind`
    // even when already in UserCache.
    check_exact("ordinary clean file --json (1st)", &["--json", "Lib.lean"], "");
    check_exact("ordinary clean file --json (cached)", &["--json", "Lib.lean"], "");
    for dir in [&ws_stock, &ws_leap] {
        fs::write(dir.join("Warn.lean"), "set_option linter.unusedVariables true\ndef w (x : Nat) := 1\n").unwrap();
    }
    check_exact("ordinary warn file --json (1st)", &["--json", "Warn.lean"], "");
    check_exact("ordinary warn file --json (2nd)", &["--json", "Warn.lean"], "");

    // File before `--run` matches stock glibc `getopt_long`: `--run` takes its file from after `--run`.
    for dir in [&ws_stock, &ws_leap] {
        fs::write(dir.join("ScriptA.lean"), "def main (args : List String) : IO Unit := IO.println s!\"A={args}\"\n").unwrap();
    }
    check_exact("file before --run with script after", &["Lib.lean", "--run", "ScriptA.lean", "arg1"], "");
    check_exact("--stdin file before --run", &["--stdin", "Lib.lean", "--run"], "def x : Nat := \"hi\"\n");
    let (lc, _, _) = run_piped(&leap, &ws_leap, &["env", "lean", "Lib.lean", "--run"], b"", true);
    assert_eq!(lc, 1);

    // `LEAP_STDIN_FILE` must not leak to `--stdin --run` programs or nested `lean --stdin` invocations.
    let nested_script = format!(
        "def main : IO Unit := do\n  \
         let leaked ← IO.getEnv \"LEAP_STDIN_FILE\"\n  \
         IO.println s!\"leaked={{leaked}}\"\n  \
         let child ← IO.Process.spawn {{ cmd := \"{}\", args := #[\"--stdin\"], stdin := .piped, stdout := .piped, stderr := .piped }}\n  \
         let child ← do\n    \
           let (stdin, child) ← child.takeStdin\n    \
           stdin.putStr \"#eval IO.println 777\\n\"\n    \
           stdin.flush\n    \
           pure child\n  \
         let out ← child.stdout.readToEnd\n  \
         let code ← child.wait\n  \
         IO.println s!\"nested={{code}}:{{out}}\"\n",
        leap_lean.display()
    );
    let (lc, lout, lerr) = run_piped(&leap, &ws_leap, &["env", "lean", "--stdin", "--run"], nested_script.as_bytes(), true);
    assert_eq!((lc, lerr.as_str()), (0, ""), "nested --stdin failed: stdout={lout}\nstderr={lerr}");
    assert_eq!(lout, "leaked=none\nnested=0:777\n\n");

    // Direct `lean` shim (`lean --stdin`) outside a workspace, plus a repeat `--json` run on a standalone file whose
    // message carries a tag (exercises the standalone `--check-only` cache lookup path).
    let empty = root.join("empty");
    fs::create_dir_all(&empty).unwrap();
    let (sc, sout, _) = run_piped(&stock_lean, &empty, &["--stdin"], b"#check (1 : Nat)\n", false);
    let (lc, lout, lerr) = run_piped(&leap_lean, &empty, &["--stdin"], b"#check (1 : Nat)\n", true);
    assert_eq!((lc, lout, lerr), (sc, sout, String::new()));

    let standalone_warn = empty.join("StandaloneWarn.lean");
    fs::write(&standalone_warn, "set_option linter.unusedVariables true\ndef sw (x : Nat) := 1\n").unwrap();
    let (sc, sout, _) = run_piped(&stock_lean, &empty, &["--json", "StandaloneWarn.lean"], b"", false);
    assert!(sout.contains("\"kind\":\"linter.unusedVariables\""), "expected tagged JSON from stock: {sout}");
    for run in ["1st", "2nd"] {
        let (lc, lout, lerr) = run_piped(&leap_lean, &empty, &["--json", "StandaloneWarn.lean"], b"", true);
        assert_eq!((lc, &lout), (sc, &sout), "standalone warn --json ({run}): stderr={lerr}");
        assert!(lerr.is_empty(), "standalone warn --json ({run}) unexpected stderr: {lerr}");
    }

    // Error & edge cases: >1 positional fails, `--stdin --version` exits 0, `--run --stdin` treats `--stdin` as file.
    let (lc, _, _) = run_piped(&leap, &ws_leap, &["env", "lean", "--stdin", "a.lean", "b.lean"], b"#check 1\n", true);
    assert_eq!(lc, 1);
    let (lc, lout, _) = run_piped(&leap, &ws_leap, &["env", "lean", "--stdin", "--version"], b"", true);
    assert_eq!(lc, 0);
    assert!(lout.contains("Lean (version "), "unexpected version: {lout}");
    let (lc, _, _) = run_piped(&leap, &ws_leap, &["env", "lean", "--run", "--stdin"], b"def main : IO Unit := pure ()\n", true);
    assert_eq!(lc, 1);
}

/// `leap env lean` and the `lean` shim match stock `lean` on `-o` (rejected early without writing),
/// `-c`, `-i`, `-R`, `--deps`, `--src-deps`, `-q`, `-j`, `-M`, `-T`, `-s`, and `-t` (#1254).
#[test]
fn lean_cli_options_match_stock() {
    use std::fs;
    use std::io::Write as _;
    use std::process::Stdio;

    let fixture = Project::temporary("lean_cli_opts");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock_bin = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin");
    let stock_lean = stock_bin.join("lean");
    let shims = root.join("shims");
    fs::create_dir_all(&shims).unwrap();
    let leap_lean = shims.join("lean");
    std::os::unix::fs::symlink(&leap, &leap_lean).unwrap();

    let src_root = root.join("src");
    let other_root = root.join("other");
    fs::create_dir_all(src_root.join("Foo")).unwrap();
    fs::create_dir_all(&other_root).unwrap();
    fs::write(root.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();

    let bar_lean = src_root.join("Foo/Bar.lean");
    fs::write(
        &bar_lean,
        "import Init.Data.List.Basic\ndef hello (x : Nat) : Nat := x + 1\n",
    ).unwrap();
    let opts_lean = src_root.join("Foo/Opts.lean");
    fs::write(
        &opts_lean,
        "import Lean\nopen Lean Elab Command in #eval show CommandElabM Unit from do let o ← getOptions; IO.println s!\"mod={← getMainModule} verbose={o.get `verbose true} max_memory={o.get `max_memory 999} timeout={o.get `timeout 999}\"\n",
    ).unwrap();
    let bad_lean = src_root.join("Foo/Bad.lean");
    fs::write(&bad_lean, "def bad : Nat := \"x\"\n").unwrap();

    let run = |bin: &std::path::Path, cwd: &std::path::Path, args: &[&str], input: Option<&[u8]>, is_leap: bool| -> (i32, String, String) {
        let mut cmd = Command::new(bin);
        cmd.current_dir(cwd)
            .args(args)
            .stdin(if input.is_some() { Stdio::piped() } else { Stdio::null() })
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        if is_leap {
            cmd.env("HOME", &leap_home)
                .env("LEAP_TOOLCHAIN", toolchain_set())
                .env("LEAP_BUILD_CACHE", run_cache());
        }
        let mut child = cmd.spawn().expect("spawn lean");
        if let Some(bytes) = input {
            child.stdin.take().unwrap().write_all(bytes).unwrap();
        }
        let out = child.wait_with_output().expect("wait lean");
        (
            out.status.code().unwrap_or(1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };

    let bar_s = bar_lean.to_str().unwrap();
    let opts_s = opts_lean.to_str().unwrap();
    let bad_s = bad_lean.to_str().unwrap();
    let src_s = src_root.to_str().unwrap();
    let other_s = other_root.to_str().unwrap();

    // 1. `-o` / `--o`: rejected early before elaboration, exit 1, never writes file.
    let olean_out = root.join("Bar.olean");
    let (lc, lout, lerr) = run(&leap_lean, root, &["-o", olean_out.to_str().unwrap(), bar_s], None, true);
    assert_eq!(lc, 1, "expected -o rejection, stdout={lout}");
    assert!(lerr.contains(".olean") && lerr.contains("leap build"), "unexpected -o stderr: {lerr}");
    assert!(!olean_out.exists(), "-o must not create output file");

    // 2. `-R`, `-q`, `-j`, `-M`, `-T`, `-s`, `-t`: match stock options and module name.
    let args = ["-R", src_s, "-q", "-j2", "-M", "4096", "-T", "2000", "-s", "8192", "-t", "0", opts_s];
    let (sc, sout, serr) = run(&stock_lean, root, &args, None, false);
    let (lc, lout, lerr) = run(&leap_lean, root, &args, None, true);
    assert_eq!((lc, &lout), (sc, &sout), "-R/-q/-j/-M/-T/-s/-t mismatch:\nstock err: {serr}\nleap err: {lerr}");
    assert!(lout.contains("mod=Foo.Opts verbose=false max_memory=4096 timeout=2000"), "{lout}");

    // 3. `-R` outside root: falls back to `_stdin` without `-c`, errors with stock's exact message with `-c`.
    let (sc, sout, _) = run(&stock_lean, root, &["-R", other_s, opts_s], None, false);
    let (lc, lout, _) = run(&leap_lean, root, &["-R", other_s, opts_s], None, true);
    assert_eq!((lc, &lout), (sc, &sout));
    assert!(lout.contains("mod=_stdin"), "{lout}");

    let out_c_bad_root = root.join("bad_root.c");
    let (sc, _, serr) = run(&stock_lean, root, &["-R", other_s, "-c", out_c_bad_root.to_str().unwrap(), bar_s], None, false);
    let (lc, _, lerr) = run(&leap_lean, root, &["-R", other_s, "-c", out_c_bad_root.to_str().unwrap(), bar_s], None, true);
    assert_eq!((lc, lerr.trim()), (sc, serr.trim()));
    assert!(!out_c_bad_root.exists());

    // 4. `-c` and `-i`: match stock's emitted C and `.ilean` v6 bytes; neither writes on error.
    let sc_path = root.join("stock_Bar.c");
    let lc_path = root.join("leap_Bar.c");
    let si_path = root.join("stock_Bar.ilean");
    let li_path = root.join("leap_Bar.ilean");
    let (sc, sout, serr) = run(&stock_lean, root, &["-R", src_s, "-c", sc_path.to_str().unwrap(), "-i", si_path.to_str().unwrap(), bar_s], None, false);
    let (lc, lout, lerr) = run(&leap_lean, root, &["-R", src_s, "-c", lc_path.to_str().unwrap(), "-i", li_path.to_str().unwrap(), bar_s], None, true);
    assert_eq!((lc, &lout, &lerr), (sc, &sout, &serr));
    assert_eq!(fs::read_to_string(&lc_path).unwrap(), fs::read_to_string(&sc_path).unwrap(), "-c output differs from stock");
    assert_eq!(fs::read_to_string(&li_path).unwrap(), fs::read_to_string(&si_path).unwrap(), "-i .ilean bytes differ from stock");

    let serr_c = root.join("stock_err.c");
    let serr_i = root.join("stock_err.ilean");
    let lerr_c = root.join("leap_err.c");
    let lerr_i = root.join("leap_err.ilean");
    let (sc, _, _) = run(&stock_lean, root, &["-R", src_s, "-c", serr_c.to_str().unwrap(), "-i", serr_i.to_str().unwrap(), bad_s], None, false);
    let (lc, _, _) = run(&leap_lean, root, &["-R", src_s, "-c", lerr_c.to_str().unwrap(), "-i", lerr_i.to_str().unwrap(), bad_s], None, true);
    assert_eq!((lc, sc), (1, 1));
    assert!(!serr_c.exists() && !serr_i.exists(), "stock wrote output on elaboration error");
    assert!(!lerr_c.exists() && !lerr_i.exists(), "-c/-i must not write output on elaboration error");

    // 5. `--deps` and `--src-deps` (file, prelude, unparseable header, root-present nonexistent file, missing root, workspace) match stock bytes.
    let (sc, sout, serr) = run(&stock_lean, root, &["--deps", bar_s], None, false);
    let (lc, lout, lerr) = run(&leap_lean, root, &["--deps", bar_s], None, true);
    assert_eq!((lc, &lout, &lerr), (sc, &sout, &serr), "--deps file mismatch");

    let (sc, sout, serr) = run(&stock_lean, root, &["--src-deps", bar_s], None, false);
    let (lc, lout, lerr) = run(&leap_lean, root, &["--src-deps", bar_s], None, true);
    assert_eq!((lc, &lout, &lerr), (sc, &sout, &serr), "--src-deps file bytes mismatch");

    let (sc, sout, serr) = run(&stock_lean, root, &["--stdin", "--deps"], Some(b"prelude\n"), false);
    let (lc, lout, lerr) = run(&leap_lean, root, &["--stdin", "--deps"], Some(b"prelude\n"), true);
    assert_eq!((lc, &lout, &lerr), (sc, &sout, &serr), "--deps prelude mismatch");

    let mods_src = b"public import Init.Data.List.Basic\nmeta import Init.Data.Nat.Basic\nimport all Init.Data.Option.Basic\nimport Init.Data.Bool\n";
    for flag in ["--deps", "--src-deps"] {
        let (sc, sout, serr) = run(&stock_lean, root, &["--stdin", flag], Some(mods_src), false);
        let (lc, lout, lerr) = run(&leap_lean, root, &["--stdin", flag], Some(mods_src), true);
        assert_eq!((lc, &lout, &lerr), (sc, &sout, &serr), "{flag} bad modifiers without `module` mismatch");
    }

    // Real header parse errors: stock's `HeaderSyntax.imports` hits `unreachable!` (`PANIC` + backtrace
    // on stderr) and then rejects the missing ident as `[anonymous]` (exit 1) or prints nothing on a
    // pre-header error (exit 0). Leap matches exit code, stdout bytes, and the `[anonymous]` error text.
    let strip_stock_panic = |s: &str| -> String {
        match s.find("unknown module prefix") {
            Some(i) => s[i..].to_owned(),
            None => String::new(),
        }
    };
    for (label, src) in [
        ("bad-ident", &b"import Init.Data.List.Basic\nimport 5\nimport Init.Data.Nat.Basic\n"[..]),
        ("import-eof", &b"import Init.Data.List.Basic\nimport"[..]),
        ("unterminated-comment", &b"/- unterminated\nimport Init.Data.List.Basic\n"[..]),
        ("tab-after-import", &b"import Init.Data.List.Basic\n\tdef x := 1\n"[..]),
        ("unterminated-after-import", &b"import Init.Data.List.Basic\n/- unterminated\n"[..]),
        ("trailing-dot", &b"import Init.\n"[..]),
        ("trailing-dot-more", &b"import Init.Data.\nimport Init.Data.Nat.Basic\n"[..]),
    ] {
        for flag in ["--deps", "--src-deps"] {
            let (sc, sout, serr) = run(&stock_lean, root, &["--stdin", flag], Some(src), false);
            let (lc, lout, lerr) = run(&leap_lean, root, &["--stdin", flag], Some(src), true);
            assert_eq!((lc, &lout, &lerr), (sc, &sout, &strip_stock_panic(&serr)), "{flag} {label} mismatch");
        }
    }

    let (sc, sout, serr) = run(&stock_lean, root, &["--stdin", "--src-deps"], Some(b"import Init.NoSuchFileXYZ\n"), false);
    let (lc, lout, lerr) = run(&leap_lean, root, &["--stdin", "--src-deps"], Some(b"import Init.NoSuchFileXYZ\n"), true);
    assert_eq!((lc, &lout, &lerr), (sc, &sout, &serr), "--src-deps existing-root missing-file mismatch");

    let (sc, sout, serr) = run(&stock_lean, root, &["--stdin", "--deps"], Some(b"import NoSuchModuleXYZ\n"), false);
    let (lc, lout, lerr) = run(&leap_lean, root, &["--stdin", "--deps"], Some(b"import NoSuchModuleXYZ\n"), true);
    assert_eq!((lc, &lout, &lerr), (sc, &sout, &serr), "--deps missing import mismatch");

    // Workspace `lake env lean --deps` resolves built workspace modules via leap's virtual `.olean` roots.
    let ws_stock = root.join("ws_stock");
    let ws_leap = root.join("ws_leap");
    for ws in [&ws_stock, &ws_leap] {
        fs::create_dir_all(ws.join("MyPkg")).unwrap();
        fs::write(ws.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        fs::write(ws.join("lakefile.toml"), "name = \"mypkg\"\n[[lean_lib]]\nname = \"MyPkg\"\n").unwrap();
        fs::write(ws.join("MyPkg/Helper.lean"), "def myHelper : Nat := 1\n").unwrap();
        fs::write(ws.join("MyPkg/Main.lean"), "import MyPkg.Helper\ndef myMain : Nat := myHelper\n").unwrap();
    }
    let stock_lake = stock_bin.join("lake");
    let (sc, _, serr) = run(&stock_lake, &ws_stock, &["build", "MyPkg.Helper"], None, false);
    assert_eq!(sc, 0, "stock lake build failed: {serr}");
    let (lc, _, lerr) = run(&leap, &ws_leap, &["build", "MyPkg.Helper"], None, true);
    assert_eq!(lc, 0, "leap build failed: {lerr}");
    let norm_ws = |s: &str, ws: &std::path::Path| s.replace(ws.to_str().unwrap(), "<WS>");
    for flag in ["--deps", "--src-deps"] {
        let (sc, sout, serr) = run(&stock_lake, &ws_stock, &["env", "lean", flag, "MyPkg/Main.lean"], None, false);
        let (lc, lout, lerr) = run(&leap, &ws_leap, &["env", "lean", flag, "MyPkg/Main.lean"], None, true);
        assert_eq!((lc, norm_ws(&lout, &ws_leap), &lerr), (sc, norm_ws(&sout, &ws_stock), &serr), "workspace {flag} mismatch");
    }

    // Large (>64-bit) Nat values for `-M` and `-T` are accepted like stock `String.toNat?`.
    let big = "99999999999999999999999";
    let (sc, sout, serr) = run(&stock_lean, root, &["-M", big, "-T", big, opts_s], None, false);
    let (lc, lout, lerr) = run(&leap_lean, root, &["-M", big, "-T", big, opts_s], None, true);
    assert_eq!((lc, &lout, &lerr), (sc, &sout, &serr), ">64-bit -M/-T mismatch");

    // 6. Invalid numeric/overflow arguments match stock's exact error message and exit code.
    for bad_args in [
        &["-j", "abc", bar_s][..],
        &["-M", "abc", bar_s][..],
        &["-T", "abc", bar_s][..],
        &["-s", "abc", bar_s][..],
        &["-t", "abc", bar_s][..],
        &["-j", "999999999999", bar_s][..],
        &["-t", "999999999999", bar_s][..],
    ] {
        let (sc, _, serr) = run(&stock_lean, root, bad_args, None, false);
        let (lc, _, lerr) = run(&leap_lean, root, bad_args, None, true);
        assert_eq!((lc, lerr.trim()), (sc, serr.trim()), "bad args {bad_args:?}");
    }

    // 7. File-count errors print stock's exact first line (no `error:` prefix) plus usage text on stderr.
    for bad_args in [&[bar_s, opts_s][..], &["--run"][..]] {
        let (sc, sout, serr) = run(&stock_lean, root, bad_args, None, false);
        let (lc, lout, lerr) = run(&leap_lean, root, bad_args, None, true);
        assert_eq!((lc, &lout, lerr.lines().next()), (sc, &sout, serr.lines().next()), "usage error {bad_args:?}");
        assert!(lerr.lines().count() > 5, "expected usage text on stderr for {bad_args:?}: {lerr}");
    }
}

/// Random bytes are real wherever leap runs Lean code: in a program (started directly, by `leap exe` and by `lean --run`), in a
/// script that is the test driver, in `#eval` and in the editor, two calls and two runs give different ones. So do an initializer and a task.
/// In programs, `IO.rand` draws other numbers in each run, the monotonic clock is the system's, and a thread has its id.
#[test]
fn random_bytes_differ_between_calls_and_runs() {
    use std::fs;
    let fixture = Project::temporary("random-bytes");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let dir = root.join("p");
    fs::create_dir(&dir).unwrap();
    for (path, text) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("lakefile.lean", "import Lake\nopen Lake DSL\npackage p\nlean_lib Draw\nlean_lib First\nlean_lib Second\nlean_exe draw where\n  root := `Main\n\
            @[test_driver]\nscript drawing do\n  IO.println s!\"drawn {(← IO.getRandomBytes 8).toList} {(← IO.getRandomBytes 8).toList}|{← IO.rand 0 (2^60)}|{← IO.monoNanosNow}|{← IO.getTID}\"\n  return 0\n"),
        ("Draw.lean", "initialize atStart : List UInt8 ← return (← IO.getRandomBytes 8).toList\n\
            def draw : IO Unit := do\n  let task ← IO.asTask do return (← IO.getRandomBytes 8).toList\n  let made ← IO.ofExcept (← IO.wait task)\n  \
            IO.println s!\"drawn {atStart} {(← IO.getRandomBytes 8).toList} {(← IO.getRandomBytes 8).toList} {made}|{← IO.rand 0 (2^60)}|{← IO.monoNanosNow}|{← IO.getTID}\"\n"),
        ("Main.lean", "import Draw\ndef main : IO Unit := draw\n"),
        ("Eval.lean", "import Draw\n#eval draw\n"), ("First.lean", "import Draw\n#eval draw\n"), ("Second.lean", "import Draw\n#eval draw\n"),
    ] { fs::write(dir.join(path), text).unwrap(); }
    let run = |program: &std::path::Path, args: &[&str]| {
        let mut command = Command::new(program);
        command.args(args).current_dir(&dir).env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false")
            .env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH").env_remove("LEAP_BUILD_CACHE");
        let out = run_fixture_command(&mut command);
        let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "{} {args:?}:\n{text}", program.display());
        text.lines().filter_map(|l| l.split_once("drawn ")).map(|(_, l)| l.to_owned()).collect::<Vec<_>>()
    };
    let twice = |program: &std::path::Path, args: &[&str]| [run(program, args), run(program, args)].concat();
    let built = run(&leap, &["build", "First", "Second", "draw"]);
    let editor = std::fs::canonicalize("tests/fixtures/random_bytes_editor.py").unwrap();
    let editor = [editor.to_str().unwrap(), leap.to_str().unwrap(), dir.to_str().unwrap(), "Eval.lean"];
    let is_program = [true, true, true, true, false, false, false];
    let mut seen = std::collections::BTreeSet::new();
    for ((what, lines), is_program) in [
        ("the program", twice(&dir.join(".lake/build/bin/draw"), &[])), ("leap exe", twice(&leap, &["exe", "draw"])),
        ("lean --run", twice(&leap, &["env", "lean", "--run", "Main.lean"])), ("a script of the lakefile", twice(&leap, &["test"])),
        ("#eval in a file", twice(&leap, &["env", "lean", "Eval.lean"])), ("#eval in a build", built),
        ("#eval in the editor", run(std::path::Path::new("python3"), &[&["-B"][..], &editor].concat())),
    ].into_iter().zip(is_program) {
        assert_eq!(lines.len(), 2, "{what}: {lines:?}");
        let of: Vec<Vec<&str>> = lines.iter().map(|l| l.split('|').collect()).collect();
        for bytes in of.iter().flat_map(|f| f[0].split_inclusive(']')) {
            assert!(seen.insert(bytes.trim().to_owned()), "{what}: {bytes} twice");
        }
        assert_eq!(of[0][1] == of[1][1], !is_program, "{what}: IO.rand gives {} and {}", of[0][1], of[1][1]);
        let clock = |i: usize| of[i][2].parse::<u64>().unwrap();
        assert!(clock(0) > 1_000_000_000 && clock(0) != clock(1), "{what}: the clock gives {} and {}", clock(0), clock(1));
        assert!(of.iter().all(|f| f[3].trim() != "0"), "{what}: {lines:?}");
    }
}

/// Adding an inductive via `addDecl` or `Kernel.Environment.addDeclCore` succeeds after restoring past an earlier
/// declaration of its type, constructor, or generated recursor name, while still rejecting a visible duplicate.
#[test]
fn add_inductive_supersedes_hidden_names_after_restore() {
    use std::fs;
    let fixture = Project::temporary("add-inductive-supersede-hidden");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let src = r#"import Lean
open Lean Meta

run_meta do
  let nat := mkConst ``Nat
  let seven := mkRawNatLit 7
  let saved ← Meta.saveState
  let id := mkLambda `n .default nat (mkBVar 0)
  addDecl <| .defnDecl (← mkDefinitionValInferringUnsafe `D.rec [] (← mkArrow nat nat) id .abbrev)
  guard ((← whnfCore (mkApp (mkConst `D.rec) seven)) == mkApp (mkConst `D.rec) seven)
  saved.restore

  let d := mkConst `D
  addDecl <| .inductDecl [] 0 [{
    name := `D, type := mkSort 1, ctors := [{ name := `D.mk, type := d }] }] false
  let motive := mkLambda `_ .default d nat
  let e := mkApp3 (mkConst `D.rec [1]) motive seven (mkConst `D.mk)
  unless (← whnfCore e) == seven do
    throwError "D.rec failed to reduce after rollback"

run_meta do
  let nat := mkConst ``Nat
  let saved ← Meta.saveState
  let id := mkLambda `n .default nat (mkBVar 0)
  addDecl <| .defnDecl (← mkDefinitionValInferringUnsafe `K.rec [] (← mkArrow nat nat) id .abbrev)
  saved.restore

  let k := mkConst `K
  let decl := Declaration.inductDecl [] 0 [{
    name := `K, type := mkSort 1, ctors := [{ name := `K.mk, type := k }] }] false
  let _ ← ofExceptKernelException ((← getEnv).toKernelEnv.addDeclCore 0 0 decl none)

run_meta do
  let nat := mkConst ``Nat
  let id := mkLambda `n .default nat (mkBVar 0)
  addDecl <| .defnDecl (← mkDefinitionValInferringUnsafe `Live.rec [] (← mkArrow nat nat) id .abbrev)
  let live := mkConst `Live
  let decl := Declaration.inductDecl [] 0 [{
    name := `Live, type := mkSort 1, ctors := [{ name := `Live.mk, type := live }] }] false
  match (← getEnv).toKernelEnv.addDeclCore 0 0 decl none with
  | .error (.alreadyDeclared _ `Live.rec) => pure ()
  | .error ex => throwError "unexpected kernel error: {ex.toMessageData {}}"
  | .ok _ => throwError "expected alreadyDeclared for visible Live.rec"

run_meta do
  let nat := mkConst ``Nat
  let saved ← Meta.saveState
  let id := mkLambda `n .default nat (mkBVar 0)
  addDecl <| .defnDecl (← mkDefinitionValInferringUnsafe `N.rec_1 [] (← mkArrow nat nat) id .abbrev)
  saved.restore

  let n := mkConst `N
  let listN := mkApp (mkConst ``List [0]) n
  addDecl <| .inductDecl [] 0 [{
    name := `N, type := mkSort 1, ctors := [{ name := `N.mk, type := ← mkArrow listN n }] }] false

run_meta do
  let nat := mkConst ``Nat
  let id := mkLambda `n .default nat (mkBVar 0)
  let s0 ← Meta.saveState
  addDecl <| .defnDecl (← mkDefinitionValInferringUnsafe `V.rec [] (← mkArrow nat nat) id .abbrev)
  let s1 ← Meta.saveState
  s0.restore
  addDecl <| .defnDecl (← mkDefinitionValInferringUnsafe `V.rec [] (← mkArrow nat nat) id .abbrev)
  s1.restore

  let v := mkConst `V
  let decl := Declaration.inductDecl [] 0 [{
    name := `V, type := mkSort 1, ctors := [{ name := `V.mk, type := v }] }] false
  match (← getEnv).toKernelEnv.addDeclCore 0 0 decl none with
  | .error (.alreadyDeclared _ `V.rec) => pure ()
  | .error ex => throwError "unexpected kernel error for V.rec: {ex.toMessageData {}}"
  | .ok _ => throwError "expected alreadyDeclared for restored visible V.rec"
"#;
    fs::write(root.join("Test.lean"), src).unwrap();
    let mut command = Command::new(&leap);
    command
        .args(["env", "lean", "Test.lean"])
        .current_dir(root)
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_TOOLCHAIN", toolchain_set())
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH")
        .env_remove("LEAP_BUILD_CACHE");
    let out = run_fixture_command(&mut command);
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(out.status.success(), "Test.lean failed:\n{text}");
}

/// A C FFI shared library compiled against stock Lean's `lean.h` with eager symbol resolution (`-Wl,-z,now`)
/// resolves every callable `LEAN_EXPORT` symbol in `leap-elab` and matches stock `lean` across big numbers,
/// arrays, strings, byte/float arrays, floats, once-cells, thunks, tasks, `ST.Ref`, `apply_5`/`apply_m`,
/// IO errors, panics, and `LEAN_ABORT_ON_NONLINEAR=1` (#1738).
#[test]
fn capi_dynlib_matches_stock_lean() {
    let fixture = Project::temporary("capi-dynlib");
    let root = &fixture.0;
    let (_leap, leap_home, elan) = leap_install(root);
    let mut cmd = Command::new("bash");
    cmd.arg("capi-regress.sh")
        .arg(env!("CARGO_BIN_EXE_leap-elab"))
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env_remove("LEAP_TOOLCHAIN");
    let out = run_fixture_command(&mut cmd);
    assert!(
        out.status.success(),
        "capi-regress.sh failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

/// Kept startup initializers save a two-segment image on cold start, hit it on warm start while re-running
/// deferred `Observe`-only initializers against the warm process's environment (`LEAN_MANUAL_ROOT`), match
/// `LEAP_NO_KEPT_INITS=1` output byte-for-byte, and recover cleanly in-process when a deferred initializer
/// traps on warm fallback (removing the bad image so subsequent runs do not repeat the fallback).
#[test]
fn kept_inits_saves_reuses_recomputes_deferred_and_recovers_on_warm_fallback() {
    use std::fs;
    let fixture = Project::temporary("kept-inits-e2e");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let xdg_cache = leap_home.join(".cache");
    fs::write(root.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    fs::write(
        root.join("lakefile.toml"),
        "name = \"kept_inits_e2e\"\ndefaultTargets = [\"Test\"]\n\n[[lean_lib]]\nname = \"InitMod\"\n\n[[lean_lib]]\nname = \"Test\"\n",
    )
    .unwrap();
    fs::write(
        root.join("InitMod.lean"),
        r#"import Lean
open Lean

initialize projRef : IO.Ref Nat ← IO.mkRef 41
initialize projRef.modify (· + 1)
initialize projExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
    addEntryFn := fun s n => s.push n
  }
"#,
    )
    .unwrap();
    let base_src = r#"import Lean
import InitMod
#eval Lean.manualRoot
#eval projRef.get
open Lean Elab Command in
run_cmd do
  modifyEnv fun env => projExt.addEntry env `fromTest
  logInfo m!"ext={projExt.getState (← getEnv)}"
theorem ok : 1 + 1 = 2 := rfl
"#;

    let run = |tag: &str, manual_root: &str, disable_kept: bool| {
        fs::write(root.join("Test.lean"), format!("{base_src}-- {tag}\n")).unwrap();
        let mut cmd = Command::new(&leap);
        cmd.args(["build", "--no-olean", "--offline"])
            .current_dir(root)
            .env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", &xdg_cache)
            .env("ELAN_HOME", &elan)
            .env("LEAP_TOOLCHAIN", toolchain_set())
            .env("LEAP_LOG_STARTUP", "1")
            .env("LEAN_MANUAL_ROOT", manual_root)
            .env("LEAP_BUILD_LANES", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .env_remove("LEAP_BUILD_CACHE");
        if disable_kept {
            cmd.env("LEAP_NO_KEPT_INITS", "1");
        } else {
            cmd.env_remove("LEAP_NO_KEPT_INITS");
        }
        run_fixture_command(&mut cmd)
    };

    let collect_logs = |dir: &std::path::Path| -> String {
        let mut out = String::new();
        let mut stack = vec![dir.join(".lake")];
        while let Some(d) = stack.pop() {
            let Ok(rd) = fs::read_dir(&d) else { continue };
            for e in rd.flatten() {
                let p = e.path();
                if p.is_dir() {
                    stack.push(p);
                } else if p.extension().and_then(|s| s.to_str()) == Some("log")
                    && let Ok(t) = fs::read_to_string(&p)
                {
                    out.push_str(&t);
                    out.push('\n');
                }
            }
        }
        out
    };
    let clear_logs = |dir: &std::path::Path| {
        let mut stack = vec![dir.join(".lake")];
        while let Some(d) = stack.pop() {
            let Ok(rd) = fs::read_dir(&d) else { continue };
            for e in rd.flatten() {
                let p = e.path();
                if p.is_dir() {
                    stack.push(p);
                } else if p.extension().and_then(|s| s.to_str()) == Some("log") {
                    let _ = fs::remove_file(&p);
                }
            }
        }
    };

    // 1. Cold run: records and saves initialized-*.bin.
    let cold = run("cold", "https://cold.example", false);
    let cold_stdout = String::from_utf8_lossy(&cold.stdout);
    let cold_stderr = String::from_utf8_lossy(&cold.stderr);
    assert!(cold.status.success(), "cold run failed:\n{cold_stdout}\n{cold_stderr}");
    assert!(cold_stdout.contains("https://cold.example/"), "expected cold manualRoot:\n{cold_stdout}");
    assert!(cold_stdout.contains("42") && cold_stdout.contains("ext=[fromTest]"), "expected project initialize state:\n{cold_stdout}");

    let mut kept_files = Vec::new();
    let startup_dir = xdg_cache.join("leap/startup");
    for entry in fs::read_dir(&startup_dir).expect("startup cache dir") {
        let sub = entry.unwrap().path();
        if sub.is_dir() {
            for f in fs::read_dir(&sub).unwrap() {
                let p = f.unwrap().path();
                if p.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with("initialized-") && n.ends_with(".bin")) {
                    kept_files.push(p);
                }
            }
        }
    }
    assert_eq!(kept_files.len(), 1, "expected 1 kept-init image under {}, found {kept_files:?}", startup_dir.display());
    let kept_path = &kept_files[0];

    // 2. Warm run with changed LEAN_MANUAL_ROOT: hits kept image and recomputes deferred Lean.manualRoot.
    clear_logs(root);
    let warm = run("warm", "https://warm.example", false);
    let warm_stdout = String::from_utf8_lossy(&warm.stdout);
    let warm_stderr = String::from_utf8_lossy(&warm.stderr);
    let warm_logs = format!("{warm_stderr}\n{}", collect_logs(root));
    assert!(warm.status.success(), "warm run failed:\n{warm_stdout}\n{warm_logs}");
    assert!(warm_stdout.contains("https://warm.example/"), "expected warm manualRoot:\n{warm_stdout}");
    assert!(warm_stdout.contains("42") && warm_stdout.contains("ext=[fromTest]"), "expected warm project initialize state:\n{warm_stdout}");
    assert!(!warm_stdout.contains("https://cold.example/"), "stale cold manualRoot leaked:\n{warm_stdout}");
    assert!(warm_logs.contains("meta.kept_inits: warm hit"), "expected warm hit log:\n{warm_logs}");

    // 3. Cold reference with LEAP_NO_KEPT_INITS=1 matches warm diagnostic output byte-for-byte.
    let warm_msgs = fs::read_to_string(root.join(".lake/leap/build/Test.messages")).unwrap_or_default();
    let reference = run("ref", "https://warm.example", true);
    let ref_stdout = String::from_utf8_lossy(&reference.stdout);
    let ref_stderr = String::from_utf8_lossy(&reference.stderr);
    assert!(reference.status.success(), "reference run failed:\n{ref_stdout}\n{ref_stderr}");
    let ref_msgs = fs::read_to_string(root.join(".lake/leap/build/Test.messages")).unwrap_or_default();
    assert_eq!(warm_msgs, ref_msgs, "warm kept messages differed from cold reference");

    // 3b. Isolated run (`LEAP_RUN_CACHE_DIR` set) with an empty home cache must ignore a kept-init image
    //     planted in `.lake/leap/run-cache/startup/` and write nothing there.
    let iso_home = root.join("iso-home");
    fs::create_dir_all(iso_home.join(".cache/leap")).unwrap();
    let iso_run = fs::canonicalize(root).unwrap().join(".lake/leap/run-cache");
    let set_rel = kept_path.strip_prefix(&startup_dir).unwrap();
    let planted = iso_run.join("startup").join(set_rel);
    fs::create_dir_all(planted.parent().unwrap()).unwrap();
    fs::copy(kept_path, &planted).unwrap();
    let planted_before = fs::read(&planted).unwrap();
    clear_logs(root);
    fs::write(
        root.join("Test.lean"),
        "import Lean\nimport Helper\n#eval Lean.manualRoot\n#eval Helper.val\n#eval Helper.extVal\ntheorem t : 1 + 1 = 2 := rfl -- iso\n",
    )
    .unwrap();
    let mut iso_cmd = Command::new(&leap);
    iso_cmd
        .args(["build", "--no-olean", "--offline"])
        .current_dir(root)
        .env("HOME", &iso_home)
        .env("XDG_CACHE_HOME", iso_home.join(".cache"))
        .env("LEAP_RUN_CACHE_DIR", &iso_run)
        .env("ELAN_HOME", &elan)
        .env("LEAP_TOOLCHAIN", toolchain_set())
        .env("LEAP_LOG_STARTUP", "1")
        .env("LEAN_MANUAL_ROOT", "https://iso.example")
        .env("LEAP_BUILD_LANES", "1")
        .env_remove("LEAP_NO_KEPT_INITS")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH")
        .env_remove("LEAP_BUILD_CACHE");
    let iso_out = run_fixture_command(&mut iso_cmd);
    let iso_stdout = String::from_utf8_lossy(&iso_out.stdout);
    let iso_logs = format!("{}\n{}", String::from_utf8_lossy(&iso_out.stderr), collect_logs(root));
    assert!(iso_out.status.success(), "isolated run failed:\n{iso_stdout}\n{iso_logs}");
    assert!(iso_stdout.contains("https://iso.example/"), "expected iso manualRoot:\n{iso_stdout}");
    assert!(
        !iso_logs.contains("meta.kept_inits: warm hit")
            && !iso_logs.contains("meta.kept_inits: warm fallback")
            && !iso_logs.contains("meta.kept_inits: saved"),
        "isolated run must ignore planted kept-init image in run cache and write nothing:\n{iso_logs}",
    );
    assert_eq!(fs::read(&planted).unwrap(), planted_before, "planted run-cache file must be untouched");
    let _ = fs::remove_dir_all(&iso_run);

    // 4. Subprocess WarmFallback recovery: patch the deferred list inside the kept image's meta ByteArray
    //    so a deferred initializer writes an older IO.Ref, forcing `WarmFallback` -> in-process cold rebuild.
    let patch_deferred_writer = |path: &std::path::Path| {
        let mut bytes = fs::read(path).expect("read kept image");
        assert_eq!(&bytes[..8], b"LEAPKI01");
        let data_len = usize::from_le_bytes(bytes[16..24].try_into().unwrap());
        let root_ptr = usize::from_le_bytes(bytes[40..48].try_into().unwrap());
        let base = usize::from_le_bytes(bytes[8..16].try_into().unwrap());
        let root_off = root_ptr - base;
        let meta_ptr = usize::from_le_bytes(bytes[root_off + 16..root_off + 24].try_into().unwrap());
        let meta_off = meta_ptr - base;
        let meta_len = usize::from_le_bytes(bytes[meta_off + 8..meta_off + 16].try_into().unwrap());
        let meta_data_off = meta_off + 24;
        assert!(meta_data_off + meta_len <= data_len);
        let rd_u32 = |buf: &[u8], off: usize| u32::from_le_bytes(buf[off..off + 4].try_into().unwrap());
        let mut kept_ids = std::collections::HashSet::new();
        let mut cur = meta_data_off;
        let obj_len = rd_u32(&bytes, cur) as usize;
        cur += 4;
        for i in 0..obj_len {
            kept_ids.insert(rd_u32(&bytes, cur + i * 4));
        }
        cur += obj_len * 4;
        let scalar_len = rd_u32(&bytes, cur) as usize;
        cur += 4;
        for i in 0..scalar_len {
            kept_ids.insert(rd_u32(&bytes, cur + i * 12));
        }
        cur += scalar_len * 12;
        let deferred_len = rd_u32(&bytes, cur) as usize;
        assert!(deferred_len >= 1, "expected at least one deferred initializer in Lean 4.37");
        let deferred_ids_off = cur + 4;
        cur = deferred_ids_off + deferred_len * 4;
        let order_len = rd_u32(&bytes, cur) as usize;
        assert!(order_len > 100, "expected full startup_order, got {order_len}");
        // Pick a Unit-returning `[builtin_init]` (not in kept_ids) from the end of `startup_order`:
        // it registers into an older registry `IO.Ref`, triggering `WarmFallback` -> in-process cold rebuild.
        let writer_id = (0..order_len)
            .rev()
            .map(|i| rd_u32(&bytes, cur + 4 + i * 4))
            .find(|id| !kept_ids.contains(id))
            .expect("a Unit-returning startup initializer in startup_order");
        bytes[deferred_ids_off..deferred_ids_off + 4].copy_from_slice(&writer_id.to_le_bytes());
        let mut hasher = blake3::Hasher::new();
        hasher.update(&bytes[..48]);
        hasher.update(&bytes[80..]);
        let image_hash = *hasher.finalize().as_bytes();
        bytes[48..80].copy_from_slice(&image_hash);
        fs::write(path, &bytes).expect("write patched kept image");
    };
    patch_deferred_writer(kept_path);

    clear_logs(root);
    let fallback = run("fallback", "https://fallback.example", false);
    let fb_stdout = String::from_utf8_lossy(&fallback.stdout);
    let fb_stderr = String::from_utf8_lossy(&fallback.stderr);
    let fb_logs = format!("{fb_stderr}\n{}", collect_logs(root));
    assert!(fallback.status.success(), "warm-fallback recovery failed:\n{fb_stdout}\n{fb_logs}");
    assert!(fb_stdout.contains("https://fallback.example/"), "expected fallback manualRoot after recovery:\n{fb_stdout}");
    assert!(
        fb_logs.contains("meta.kept_inits: warm fallback") && fb_logs.contains("rebuilding cold"),
        "expected warm-fallback in-process rebuild log:\n{fb_logs}",
    );
    assert!(!kept_path.exists(), "bad kept image must be removed on WarmFallback so subsequent runs do not repeat fallback");

    // 5. Next run records a fresh valid image without hitting warm fallback again.
    clear_logs(root);
    let after = run("after-fallback", "https://after.example", false);
    let after_stdout = String::from_utf8_lossy(&after.stdout);
    let after_stderr = String::from_utf8_lossy(&after.stderr);
    let after_logs = format!("{after_stderr}\n{}", collect_logs(root));
    assert!(after.status.success(), "post-fallback run failed:\n{after_stdout}\n{after_logs}");
    assert!(after_stdout.contains("https://after.example/"), "expected fresh manualRoot:\n{after_stdout}");
    assert!(!after_logs.contains("meta.kept_inits: warm fallback"), "post-fallback run must not repeat fallback:\n{after_logs}");

    // 6. Standalone single-file `leap lean` (which scopes active modules via `active_scope`) saves and
    //    loads the kept-init image and recomputes deferred `Lean.manualRoot` against the warm environment.
    let solo = root.join("solo");
    let solo_home = root.join("solo-home");
    let solo_xdg = solo_home.join(".cache");
    fs::create_dir_all(&solo).unwrap();
    fs::create_dir_all(solo_xdg.join("leap")).unwrap();
    let _ = std::os::unix::fs::symlink(xdg_cache.join("leap/native"), solo_xdg.join("leap/native"));
    let run_solo = |tag: &str, manual_root: &str| {
        fs::write(
            solo.join("Solo.lean"),
            format!("import Lean\n#eval Lean.manualRoot\ntheorem ok : 1 + 1 = 2 := rfl -- {tag}\n"),
        )
        .unwrap();
        let mut cmd = Command::new(&leap);
        cmd.args(["lean", "Solo.lean"])
            .current_dir(&solo)
            .env("HOME", &solo_home)
            .env("XDG_CACHE_HOME", &solo_xdg)
            .env("ELAN_HOME", &elan)
            .env("LEAP_TOOLCHAIN", toolchain_set())
            .env("LEAN_MANUAL_ROOT", manual_root)
            .env("LEAP_BUILD_LANES", "1")
            .env_remove("LEAP_NO_KEPT_INITS")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .env_remove("LEAP_BUILD_CACHE");
        run_fixture_command(&mut cmd)
    };
    let solo1 = run_solo("s1", "https://solo1.example");
    let solo1_out = String::from_utf8_lossy(&solo1.stdout);
    let solo1_err = String::from_utf8_lossy(&solo1.stderr);
    assert!(solo1.status.success(), "standalone `leap lean` cold run failed:\n{solo1_out}\n{solo1_err}");
    assert!(solo1_out.contains("https://solo1.example/"), "expected solo1 manualRoot:\n{solo1_out}");
    let mut solo_kept = Vec::new();
    let solo_startup = solo_xdg.join("leap/startup");
    for entry in fs::read_dir(&solo_startup).expect("solo startup cache dir") {
        let sub = entry.unwrap().path();
        if sub.is_dir() {
            for f in fs::read_dir(&sub).unwrap() {
                let p = f.unwrap().path();
                if p.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with("initialized-") && n.ends_with(".bin")) {
                    solo_kept.push(p);
                }
            }
        }
    }
    assert_eq!(solo_kept.len(), 1, "expected standalone `leap lean` to save 1 kept-init image under {}, found {solo_kept:?}", solo_startup.display());
    let solo_kept_path = &solo_kept[0];

    let solo2 = run_solo("s2", "https://solo2.example");
    let solo2_out = String::from_utf8_lossy(&solo2.stdout);
    let solo2_err = String::from_utf8_lossy(&solo2.stderr);
    assert!(solo2.status.success(), "standalone `leap lean` warm run failed:\n{solo2_out}\n{solo2_err}");
    assert!(solo2_out.contains("https://solo2.example/"), "expected solo2 manualRoot:\n{solo2_out}");
    assert!(!solo2_out.contains("https://solo1.example/"), "stale solo1 manualRoot leaked:\n{solo2_out}");
    assert!(solo_kept_path.exists(), "warm standalone run should preserve kept-init image");

    // Patching the saved image triggers WarmFallback -> removal, proving standalone `leap lean` loaded it.
    patch_deferred_writer(solo_kept_path);
    let solo3 = run_solo("s3", "https://solo3.example");
    let solo3_out = String::from_utf8_lossy(&solo3.stdout);
    let solo3_err = String::from_utf8_lossy(&solo3.stderr);
    assert!(solo3.status.success(), "standalone `leap lean` warm-fallback run failed:\n{solo3_out}\n{solo3_err}");
    assert!(solo3_out.contains("https://solo3.example/"), "expected solo3 manualRoot:\n{solo3_out}");
    assert!(!solo_kept_path.exists(), "patched kept-init image must be loaded and removed by standalone `leap lean`");
}

/// On a warm single-file build over `Init`, deferred `Section::Entries` mapping keeps 0 toolchain
/// `.olean` sections mapped during `load_images` and leaves >90% of toolchain modules unmapped
/// through elaboration.
#[test]
fn single_file_defers_unused_olean_mappings() {
    use std::fs;
    let fixture = Project::temporary("lazy_olean_single_file");
    let root = &fixture.0;
    let (_leap, leap_home, elan) = leap_install(root);
    let bin = env!("CARGO_BIN_EXE_leap-elab");
    let file = root.join("Tiny.lean");
    let plan = root.join("plan.json");
    let out_dir = root.join("out");
    let tc = toolchain_set();
    let plan_json = serde_json::json!({
        "root": "lazy_test",
        "targets": [{"target": "Tiny", "modules": ["Tiny"], "exe": null}],
        "modules": [{
            "name": "Tiny",
            "file": file,
            "package": "lazy_test",
            "module": false,
            "imports": [],
            "settings": [],
            "precompile": false,
            "plugins": []
        }],
        "env": [],
        "natives": [],
        "leanVersion": env!("LEAN_VERSION"),
    });
    fs::write(&plan, serde_json::to_vec(&plan_json).unwrap()).unwrap();

    // Warm run populates startup caches (`olean-entries.bin`, `region-headers.bin`, etc.).
    fs::create_dir_all(&out_dir).unwrap();
    fs::write(&file, "theorem tiny_warm (n : Nat) : n + 0 = n := by simp\n").unwrap();
    let warm = run_fixture_command(
        Command::new(bin)
            .args(["build", "--plan"])
            .arg(&plan)
            .arg(&tc)
            .arg(&out_dir)
            .arg("Tiny")
            .current_dir(root)
            .env("HOME", &leap_home)
            .env("ELAN_HOME", &elan)
            .env("LEAP_TOOLCHAIN", &tc)
            .env("LEAP_NATIVE", "off")
            .env("LEAP_NO_REGION_PACK", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .env_remove("LEAP_BUILD_CACHE")
            .env_remove("LEAP_RUN_CACHE_DIR"),
    );
    assert!(
        warm.status.success(),
        "warm build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&warm.stdout),
        String::from_utf8_lossy(&warm.stderr),
    );

    // Second run with edited source and fresh output dir must elaborate with 0 `.olean` sections
    // mapped at `load_images` and <10% mapped after elaboration.
    let _ = fs::remove_dir_all(&out_dir);
    fs::create_dir_all(&out_dir).unwrap();
    fs::write(&file, "theorem tiny_check (n : Nat) : n + 0 = n := by simp\n").unwrap();
    let check = run_fixture_command(
        Command::new(bin)
            .args(["build", "--plan"])
            .arg(&plan)
            .arg(&tc)
            .arg(&out_dir)
            .arg("Tiny")
            .current_dir(root)
            .env("HOME", &leap_home)
            .env("ELAN_HOME", &elan)
            .env("LEAP_TOOLCHAIN", &tc)
            .env("LEAP_NATIVE", "off")
            .env("LEAP_NO_REGION_PACK", "1")
            .env("LEAP_LOG_STARTUP", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .env_remove("LEAP_BUILD_CACHE")
            .env_remove("LEAP_RUN_CACHE_DIR"),
    );
    let stderr = String::from_utf8_lossy(&check.stderr);
    assert!(
        check.status.success(),
        "check build failed:\nstdout:\n{}\nstderr:\n{stderr}",
        String::from_utf8_lossy(&check.stdout),
    );
    assert!(
        stderr.contains("0 olean mapped, 0 ir mapped)"),
        "expected 0 olean and 0 ir mapped during load_images, got stderr:\n{stderr}",
    );
    let parse_pair = |prefix: &str| {
        stderr
            .lines()
            .find_map(|line| {
                let rest = line.trim().strip_prefix(prefix)?;
                let pair = rest.strip_suffix(" modules")?;
                let (m, n) = pair.split_once('/')?;
                Some((m.parse::<usize>().ok()?, n.parse::<usize>().ok()?))
            })
            .unwrap_or_else(|| panic!("missing {prefix} line in stderr:\n{stderr}"))
    };
    let olean_counts = parse_pair("meta.olean_mapped: ");
    assert!(
        olean_counts.1 >= 1000 && olean_counts.0 * 10 < olean_counts.1,
        "expected >90% of toolchain Section::Entries to stay unmapped, got {}/{}:\n{stderr}",
        olean_counts.0,
        olean_counts.1,
    );
    let ir_counts = parse_pair("meta.ir_mapped: ");
    assert!(
        ir_counts.1 >= 1000 && ir_counts.0 * 2 < ir_counts.1,
        "expected >50% of toolchain Section::Ir to stay unmapped, got {}/{}:\n{stderr}",
        ir_counts.0,
        ir_counts.1,
    );
}
