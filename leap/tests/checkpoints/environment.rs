#[test]
fn coercion_unfolding_tags_reach_lean_importers() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/coe_decl_producer.lean")),
        ("CompPoly", include_str!("../fixtures/coe_decl_consumer.lean")),
    ]);
}

/// Lean code finds the position of a structural recursion's argument, by which its `whnf` unfolds applications, in the
/// module of the function and in an importer (#1511).
#[test]
fn a_recursions_argument_position_reaches_lean_code() {
    check_project(&[
        ("Aeneas.Command", include_str!("../fixtures/rec_arg_pos.lean")),
        ("Aeneas", include_str!("../fixtures/rec_arg_pos_importer.lean")),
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

/// Each T mentions its own copy of helper. Check both import orders, then add a
/// third module that supplies the selected helper while T comes from another owner.
#[test]
fn repeated_theorems_can_mention_repeated_proofs() {
    let a = ("CompPoly.Bivariate.CMvEquiv", "theorem helper : True := trivial\ntheorem T : helper = helper := rfl\n");
    let b = ("CompPoly.Data.Bytes.Bias", "theorem helper : True := True.intro\ntheorem T : helper = helper := rfl\n");
    let c = ("CompPoly.Data.Classes.LawfulBEq", "theorem helper : True := by constructor\n");
    let ab = ("CompPoly.Data.Option.Lemmas", "import CompPoly.Bivariate.CMvEquiv\nimport CompPoly.Data.Bytes.Bias\ntheorem fromAB : helper = helper := T\n");
    check_project(&[a, b, ab, ("CompPoly", "import CompPoly.Data.Bytes.Bias\nimport CompPoly.Bivariate.CMvEquiv\nimport CompPoly.Data.Option.Lemmas\ntheorem fromBA : helper = helper := T.trans fromAB\n")]);
    check_project(&[a, b, c, ("CompPoly", "import CompPoly.Bivariate.CMvEquiv\nimport CompPoly.Data.Bytes.Bias\nimport CompPoly.Data.Classes.LawfulBEq\nexample : helper = helper := T\n")]);
}

/// Lean code's `importModules` is the environment of its imports alone: a constant of the importing module is neither
/// found nor listed there, its extensions have their initial states without `loadExts` and the imported ones with it,
/// and an import of the importing module itself is an error.
#[test]
fn import_modules_is_the_environment_of_its_imports() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/import_modules_env.lean"))]);
}

/// A program that loads one of several modules that declare the same names has that one's constants, as with stock, whichever of the
/// others the project has built, and those of each when it loads one after the other.
#[test]
fn import_modules_has_the_constants_of_its_own_imports() {
    use std::fs;
    let fixture = Project::temporary("import-modules-copies");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let dir = root.join("p");
    fs::create_dir(&dir).unwrap();
    let libs: String = ["A", "B", "C", "OfB", "P", "PA", "PB", "T", "TA", "TB"].map(|lib| format!("[[lean_lib]]\nname = \"{lib}\"\n")).concat();
    for (file, text) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("lakefile.toml", &format!("name = \"p\"\n{libs}")),
        ("A.lean", "def a := 1\ntheorem t : a = 1 := rfl\n"),
        ("B.lean", "def a := 5\ntheorem t : a = 5 := rfl\n"),
        ("C.lean", "theorem a : 2 = 2 := rfl\n"),
        ("OfB.lean", "import B\ndef ofB := a\n"),
        // Two axioms of one name are one constant when they are of a proposition, which the modules they come with say.
        ("P.lean", "axiom MyP : Prop\n"),
        ("PA.lean", "import P\naxiom common : MyP\n"),
        ("PB.lean", "import P\naxiom common : MyP\n"),
        ("T.lean", "axiom MyP : Type\n"),
        ("TA.lean", "import T\naxiom common : MyP\n"),
        ("TB.lean", "import T\naxiom common : MyP\n"),
        ("Load.lean", "import Lean\nopen Lean\ndef main (names : List String) : IO Unit := do\n  initSearchPath (← findSysroot)\n  \
            for name in names do\n    let env ← importModules #[{ module := name.toName }] {}\n    \
            for c in [`a, `t, `ofB] do\n      let some info := env.find? c | IO.println s!\"{name} {c}: {env.contains c}\"\n      \
            IO.println s!\"{name} {c}: {env.contains c} {info.isTheorem} {info.type} {info.value?.map toString}\"\n"),
    ] { fs::write(dir.join(file), text).unwrap(); }
    let run = |bin: &std::path::Path, args: &[&str]| {
        let mut command = Command::new(bin);
        command.env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache()).current_dir(&dir).args(args)
            .env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false").env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        let output = run_fixture_command(&mut command);
        (output.status.code(), String::from_utf8_lossy(&output.stdout).into_owned(), String::from_utf8_lossy(&output.stderr).into_owned())
    };
    for bin in [&stock, &leap] { let built = run(bin, &["build", "A", "B", "C", "OfB", "PA", "PB", "TA", "TB"]); assert_eq!(built.0, Some(0), "{built:?}"); }
    let loads = |bin: &std::path::Path| run(bin, &["env", "lean", "--run", "Load.lean", "A", "B", "C", "OfB", "A"]);
    let expected = loads(&stock);
    assert!(expected.0 == Some(0) && expected.1.contains("B a: true false"), "{expected:?}");
    assert_eq!(loads(&leap), expected);
    // Two of them at once are an error that the program can catch and go on from. (Which name the error is of, when they share several, is the
    // order of a hash table: these share one.)
    let both = "open Lean\ndef main : IO Unit := do\n  initSearchPath (← findSysroot)\n  \
        for modules in [[`A], [`A, `C], [`C, `B], [`OfB, `B], [`C, `OfB], [`OfB, `C], [`A], [`PA, `PB], [`TA, `TB], [`P, `T], [`PB, `PA], [`TB, `TA], [`TA], [`PA, `PB]] do\n    try\n      \
        let env ← importModules (modules.map fun m => { module := m }).toArray {}\n      \
        IO.println s!\"{modules}: {(env.find? `a).map (·.value?.map toString)} {(env.find? `MyP).map (toString ·.type)}\"\n    catch e => IO.println s!\"{modules}: {e}\"\n";
    // What the program itself imports has no part in it.
    for import in ["", "import P\n", "import T\n"] {
        fs::write(dir.join("Both.lean"), format!("import Lean\n{import}{both}")).unwrap();
        let loads = |bin: &std::path::Path| run(bin, &["env", "lean", "--run", "Both.lean"]);
        let expected = loads(&stock);
        assert!(expected.0 == Some(0) && expected.1.contains("[A, C]: import C failed, environment already contains 'a' from A"), "{import:?} {expected:?}");
        assert_eq!(loads(&leap), expected, "{import:?}");
    }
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

/// A declaration that a partial definition's `all` names is checked as what it is: the kernel refuses a wrong body with
/// stock's messages, whichever kind it has and in whichever order both are added. The file's `#guard_msgs` hold stock's
/// messages: the module exporter refuses a block that lacks a member it names, so there is no stock export to compare.
#[test]
fn a_partial_definitions_block_leaves_out_other_declarations() {
    let project = fixture_failing(&[("AeneasMeta", include_str!("../fixtures/partial_block_members.lean"))]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "AeneasMeta", &[]);
    let row = rows(&out).into_iter().find(|r| r["module"] == "AeneasMeta").unwrap_or_else(|| panic!("{stderr}"));
    let messages = std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap_or_default();
    assert_eq!(row["status"], "built", "{row}\n{messages}\n{stderr}");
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

/// A command that goes back to a state inside a section it closed has that section's local instances again.
#[test]
fn a_restored_state_has_its_sections_local_instances() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/state_restored_across_sections.lean"))]);
}

/// A background task that ends while a later definition is elaborated drops none of that definition's helpers.
#[test]
fn a_task_that_ends_in_a_later_definition_leaves_its_helpers() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/task_ends_in_later_definition.lean"))]);
}

/// Commands that tasks elaborate, suspended while the module's next declarations start: each has its own terms, goals and
/// messages, and so do the declarations.
#[test]
fn commands_in_tasks_go_on_after_later_declarations_start() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/command_in_a_task_across_a_declaration.lean"))]);
    check_project(&[
        ("Aeneas", include_str!("../fixtures/commands_in_tasks_defs.lean")),
        ("AeneasMeta", include_str!("../fixtures/commands_in_tasks_user.lean")),
    ]);
}

/// Tasks made by `Command.wrapAsync` can be kept in a global reference, and later commands get their results.
#[test]
fn tasks_in_global_references_give_their_results_later() {
    check_project(&[
        ("Aeneas", include_str!("../fixtures/tasks_in_global_references_defs.lean")),
        ("AeneasMeta", include_str!("../fixtures/tasks_in_global_references_user.lean")),
    ]);
}

/// Two that go on in the environment of one ended task at the same time both have its helpers. A proof that a reader
/// elaborates has them too.
#[test]
fn tasks_share_the_helpers_of_one_that_ended() {
    let project = check_project(&[("AeneasMeta", include_str!("../fixtures/tasks_share_helpers.lean"))]);
    let out = project.0.join("readers");
    let log = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_PROOF_WORKERS", "2".into())]);
    assert_eq!(statuses(&out, &log), ["AeneasMeta"], "{log}");
    assert!(log.contains("proof reader: completed=1 resumed=0 "), "{log}");
    // There is no such file when the module has no messages.
    let messages = |out: &str| std::fs::read_to_string(project.0.join(out).join("AeneasMeta.messages")).ok();
    assert_eq!(messages("out"), messages("readers"), "{log}");
}

/// An elaborator or macro that a project registers for the end of the file (`Lean.Parser.Command.eoi`) runs at the end
/// of the module that declares it and of each that imports it, as in stock: what it declares is the module's, what it
/// logs is reported, and its errors fail the module (#1023).
#[test]
fn elaborators_of_the_end_of_the_file_run() {
    use std::fs;
    let fixture = Project::temporary("end-of-file");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let hook = "import Lean\nopen Lean Elab Command\n\
        @[command_elab Lean.Parser.Command.eoi] def declares : CommandElab := fun _ => do\n  \
          let ns := (← getMainModule)\n  \
          elabCommand (← `(theorem $(mkIdent (`hooked ++ ns)) : True := trivial))\n  \
          logInfo m!\"hook ran in {ns}\"\n";
    let sources = [
        ("Hook.lean", hook),
        ("Uses.lean", "import Hook\ndef before := 1\n"),
        ("Later.lean", "import Uses\nexample : True := hooked.Uses\n#print axioms hooked.Hook\n"),
        ("Declines.lean", "import Lean\nopen Lean Elab Command\n\
            @[command_elab Lean.Parser.Command.eoi] def declines : CommandElab := fun _ => throwUnsupportedSyntax\n"),
        ("Expands.lean", "import Lean\nopen Lean\n\
            @[macro Lean.Parser.Command.eoi] def expands : Macro := fun _ => `(#print Nat.add_zero)\n"),
        ("Checks.lean", "import Lean\nopen Lean Elab Command\n\
            @[command_elab Lean.Parser.Command.eoi] def checks : CommandElab := fun _ => do\n  \
              let required := (← getMainModule) ++ `required\n  \
              unless (← getEnv).contains required do logError m!\"{required} is missing\"\n\
            def Checks.required := 1\n"),
        ("Fails.lean", "import Checks\ndef other := 2\n"),
        ("Holds.lean", "import Declines\nimport Checks\ndef Holds.required := 3\n"),
    ];
    // What the build says of module `m`: its messages, without the times.
    let about = |text: &str| -> Vec<String> {
        text.lines().filter(|l| ["info:", "error:", "warning:"].iter().any(|k| l.starts_with(k)) && l.contains(".lean:"))
            .map(str::to_owned).collect()
    };
    let mut results = Vec::new();
    for (name, bin) in [("stock", elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake")), ("leap", leap)] {
        let ws = root.join(name);
        fs::create_dir_all(&ws).unwrap();
        fs::write(ws.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        fs::write(ws.join("lakefile.toml"), "name = \"ends\"\n[[lean_lib]]\nname = \"Ends\"\n\
            roots = [\"Hook\", \"Uses\", \"Later\", \"Declines\", \"Expands\", \"Checks\", \"Fails\", \"Holds\"]\n").unwrap();
        for (path, source) in sources { fs::write(ws.join(path), source).unwrap(); }
        for module in ["Later", "Declines", "Expands", "Fails", "Holds"] {
            let mut command = Command::new(&bin);
            if name == "leap" { command.env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", root.join("cache")); }
            command.current_dir(&ws).args(["build", module]).env("LAKE_NO_CACHE", "1").env("LEAP_BUILD_LANES", "1")
                .env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
            let out = run_fixture_command(&mut command);
            let text = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
            results.push((name, module, out.status.success(), about(&text), text));
        }
    }
    let (stock, leap) = results.split_at(results.len() / 2);
    for (s, l) in stock.iter().zip(leap) {
        assert_eq!((s.2, &s.3), (l.2, &l.3), "{}: stock:\n{}\nleap:\n{}", s.1, s.4, l.4);
    }
    let built: Vec<bool> = stock.iter().map(|r| r.2).collect();
    assert_eq!(built, [true, true, true, false, true], "Later, Declines, Expands, Fails, Holds");
    let said = |m: &str, what: &str| stock.iter().any(|r| r.1 == m && r.3.iter().any(|l| l.contains(what)));
    assert!(said("Later", "hook ran in Uses") && said("Later", "hook ran in Later") && said("Fails", "Fails.required is missing"));
}

/// A module that imports a dependency's module by `Lean.importModules`, without an import of its own, is built again
/// when that module changes, in its workspace and in another checkout with the same cache; and it is cached otherwise.
/// One that catches the error of such an import is built again when the dependency has the module.
#[test]
fn import_modules_of_a_dependency_is_in_the_cache_entry() {
    use std::fs;
    let fixture = Project::temporary("import_modules_dependency");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let shared_cache = root.join("shared-cache");
    let write = |dir: &std::path::Path, value: &str| {
        fs::create_dir_all(dir.join("Proj")).unwrap();
        fs::create_dir_all(dir.join("dep/Dep")).unwrap();
        for d in [dir.to_owned(), dir.join("dep")] {
            fs::write(d.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        }
        fs::write(dir.join("lakefile.toml"), "name = \"proj\"\ndefaultTargets = [\"Proj\"]\n[[require]]\nname = \"dep\"\npath = \"dep\"\n\
            [[lean_lib]]\nname = \"Proj\"\nglobs = [\"Proj.+\"]\n").unwrap();
        fs::write(dir.join("dep/lakefile.toml"), "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\nglobs = [\"Dep.+\"]\n").unwrap();
        fs::write(dir.join("dep/Dep/Foo.lean"), format!("def foo : Bool := {value}\n")).unwrap();
        fs::write(dir.join("Proj/Uses.lean"), "import Dep.Foo\ndef uses : Bool := foo\n").unwrap();
        fs::write(dir.join("Proj/Read.lean"), "import Lean\nopen Lean\nrun_cmd do\n  \
            let env ← importModules #[{ module := `Dep.Foo }] {}\n  \
            let some (.defnInfo d) := env.find? `foo | throwError \"missing\"\n  \
            unless d.value.isConstOf ``Bool.true do throwError \"foo is false\"\n").unwrap();
    };
    let run = |dir: &std::path::Path, targets: &[&str]| {
        let out = run_fixture_command(Command::new(&leap).current_dir(dir).args(["--no-olean", "build"]).args(targets)
            .env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LAKE_NO_CACHE", "1").env("LEAP_BUILD_CACHE", &shared_cache)
            .env("LEAP_NATIVE", "off").env("LEAP_BUILD_LANES", "2").env("LEAP_NO_INSTR", "1")
            .env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH"));
        (out.status.success(), format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    };
    // The build that makes the dependency set loads only what a module imports; the next one has the whole set.
    let build = |dir: &std::path::Path| {
        let (ok, text) = run(dir, &["Proj.Uses"]);
        assert!(ok, "the dependency:\n{text}");
        run(dir, &[])
    };
    let (ws, other) = (root.join("ws"), root.join("other"));
    write(&ws, "true");
    let (ok, text) = build(&ws);
    assert!(ok, "first build:\n{text}");
    write(&other, "false");
    let (ok, text) = build(&other);
    assert!(!ok && text.contains("foo is false"), "another checkout, with the dependency changed:\n{text}");
    write(&ws, "false");
    let (ok, text) = build(&ws);
    assert!(!ok && text.contains("foo is false"), "the same workspace, with the dependency changed:\n{text}");
    write(&ws, "true");
    let (ok, text) = build(&ws);
    assert!(ok && text.contains("Workspace modules up to date"), "the dependency as it was:\n{text}");

    let (lacks, has) = (root.join("lacks"), root.join("has"));
    for (dir, imported) in [(&lacks, "Bar"), (&has, "Foo")] {
        write(dir, "true");
        fs::rename(dir.join("dep/Dep/Foo.lean"), dir.join(format!("dep/Dep/{imported}.lean"))).unwrap();
        fs::write(dir.join("Proj/Uses.lean"), format!("import Dep.{imported}\ndef uses : Bool := foo\n")).unwrap();
        fs::write(dir.join("Proj/Read.lean"), "import Lean\nopen Lean\nrun_cmd do\n  \
            let there ← try let _ ← importModules #[{ module := `Dep.Foo }] {}; pure true catch _ => pure false\n  \
            if there then throwError \"now it is there\"\n").unwrap();
    }
    let (ok, text) = build(&lacks);
    assert!(ok, "without the dependency's module:\n{text}");
    let (ok, text) = build(&has);
    assert!(!ok && text.contains("now it is there"), "with the dependency's module:\n{text}");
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
    assert_eq!(imports.imports().unwrap().direct().iter().find(|i| i.module == "CompPoly.Data.Classes.LawfulBEq").map(|i| (i.hash, i.stand_in)), Some((hash, true)));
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

/// Imported parser descriptions can reference earlier categories. Parsing uses each
/// category's full table, including scoped parsers after their namespace opens.
#[test]
fn lazy_imported_parsers_resolve_categories_at_declaration_and_use() {
    check_project(&[
        ("Aeneas.Command", include_str!("../fixtures/parser_categories_producer.lean")),
        ("Aeneas", include_str!("../fixtures/parser_categories_importer.lean")),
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

/// Lean code reads imported constants via `Environment.constants.map₁`: folding over its keys and looking up module indices.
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

/// Direct `defaultInstanceExtension.setState` mutations (temporary inside elaborators or persistent across commands)
/// are observed by native default-instance synthesis and restored on exit.
#[test]
fn default_instance_set_state_overlay() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/default_instance_set_state.lean"))]);
    check_project(&[("AeneasMeta", include_str!("../fixtures/default_instance_set_state_module.lean"))]);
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
    let set = toolchain_set();
    let leap = root.join("bin/leap");
    fs::create_dir(leap.parent().unwrap()).unwrap();
    symlink(env!("CARGO_BIN_EXE_leap-elab"), &leap).unwrap();
    let leap_home = root.join("home");
    let cache = leap_home.join(".cache/leap");
    fs::create_dir_all(cache.join("toolchains")).unwrap();
    for patch in lean_rt::patches::PATCHES {
        let name = format!("leanprover--lean4---v{}", patch.version);
        symlink(&set, cache.join("toolchains").join(&name)).unwrap();
    }
    symlink(home.join(".cache/leap/native"), cache.join("native")).unwrap();
    (leap, leap_home, elan)
}

/// What a build over a new dependency set starts apart from itself (`leap cache ready`) plans the workspace's default targets, and leaves the
/// build's own plan in `.lake/leap/plan.json`.
#[test]
fn what_a_build_starts_apart_leaves_its_plan() {
    use std::fs;
    let fixture = Project::temporary("plan-of-the-build");
    let (leap, home, elan) = leap_install(&fixture.0);
    let workspace = fixture.0.join("workspace");
    fs::create_dir_all(workspace.join("dep/Dep")).unwrap();
    let write = |file: &str, text: &str| fs::write(workspace.join(file), text).unwrap();
    write("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n"));
    write("lakefile.toml", "name = \"plans\"\ndefaultTargets = [\"Rest\"]\n\n[[require]]\nname = \"dep\"\npath = \"dep\"\n\n[[lean_lib]]\nname = \"Own\"\n\n[[lean_lib]]\nname = \"Rest\"\n");
    write("dep/lakefile.toml", "name = \"dep\"\n\n[[lean_lib]]\nname = \"Dep\"\n");
    // As many modules as a set takes for a build to make it ready.
    let modules: Vec<String> = (0..40).map(|i| format!("M{i}")).collect();
    for module in &modules { write(&format!("dep/Dep/{module}.lean"), &format!("def Dep.{module} : Nat := 41\n")); }
    write("dep/Dep.lean", &modules.iter().map(|m| format!("import Dep.{m}\n")).collect::<String>());
    write("Own.lean", "import Dep\n\ntheorem Own.val : Dep.M0 = 41 := rfl\n");
    write("Rest.lean", "import Dep\n");
    let mut command = Command::new(&leap);
    command.current_dir(&workspace).args(["build", "Own"]).env("HOME", &home).env("ELAN_HOME", &elan).env("LAKE_NO_CACHE", "1")
        .env("LEAP_CACHE_URL", "http://127.0.0.1:9").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH").env_remove("LEAP_BUILD_CACHE");
    let out = run_fixture_command(&mut command);
    assert!(out.status.success(), "{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let state = workspace.join(".lake/leap");
    let pid = fs::read_to_string(state.join("ready.pid")).expect("the build makes its new dependency set ready apart from itself");
    let start = std::time::Instant::now();
    loop {
        let out = Command::new("ps").args(["-o", "stat=", "-p", pid.trim()]).output().unwrap();
        let stat = String::from_utf8_lossy(&out.stdout).trim().to_owned();
        if stat.is_empty() || stat.starts_with('Z') { break; }
        assert!(start.elapsed().as_secs() < 300, "`leap cache ready` goes on");
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    let log = fs::read_to_string(state.join("ready.log")).unwrap();
    assert!(log.contains("Preparing the dependencies"), "{log}");
    let plan: serde_json::Value = serde_json::from_slice(&fs::read(state.join("plan.json")).unwrap()).unwrap();
    let targets: Vec<&str> = plan["targets"].as_array().unwrap().iter().map(|t| t["target"].as_str().unwrap()).collect();
    assert_eq!(targets, ["Own"], "{log}");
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

/// Whatever command is a workspace's first, it works without a manifest: Lake's update then runs the packages' `post_update`
/// hooks, which can build a program and start `lake`, but for Mathlib's while the user has not set its switch. No code or
/// program finds the switch set that the user has not set (#1464).
#[test]
fn first_commands_run_without_a_manifest_and_with_update_hooks() {
    const SWITCH: &str = "MATHLIB_NO_CACHE_ON_UPDATE";
    let fixture = Project::temporary("update_hook");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let lake = root.join("bin/lake");
    std::os::unix::fs::symlink(env!("CARGO_BIN_EXE_leap-elab"), &lake).unwrap();
    let workspace = |name: &str| {
        let dir = root.join(name);
        for package in ["mathlib", "other"] { std::fs::create_dir_all(dir.join(package)).unwrap(); }
        for (path, source) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.lean", include_str!("../fixtures/update_hook/lakefile.lean")),
            ("App.lean", include_str!("../fixtures/update_hook/App.lean")),
            ("Root.lean", "import Dep\nexample : dep = 1 := rfl\n"),
            ("mathlib/lakefile.lean", include_str!("../fixtures/update_hook/mathlib/lakefile.lean")),
            ("mathlib/Dep.lean", "def dep : Nat := 1\n"),
            ("mathlib/Tool.lean", "import Dep\ndef main : IO Unit := IO.println dep\n"),
            ("other/lakefile.lean", include_str!("../fixtures/update_hook/other/lakefile.lean")),
            ("other/Other.lean", "def other : String := \"other\"\n"),
            ("other/OtherTool.lean", "import Other\ndef main : IO Unit := IO.println other\n"),
        ] {
            std::fs::write(dir.join(path), source).unwrap();
        }
        dir
    };
    let run = |dir: &std::path::Path, bin: &std::path::Path, args: &[&str], switch: Option<&str>| {
        let mut command = Command::new(bin);
        command.current_dir(dir).args(args).env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache())
            .env_remove(SWITCH).env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        if let Some(value) = switch { command.env(SWITCH, value); }
        let out = run_fixture_command(&mut command);
        assert!(out.status.success(), "{args:?} in {}:\n{}\n{}", dir.display(), String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap()
    };
    let read = |dir: &std::path::Path, file: &str| std::fs::read_to_string(dir.join(file)).unwrap_or_else(|e| panic!("{}/{file}: {e}", dir.display()));

    let first: [(&str, &std::path::Path, &[&str]); 6] = [
        ("build", &leap, &["build"]), ("update", &lake, &["update"]), ("env", &lake, &["env", "true"]),
        ("lean", &leap, &["lean", "Root.lean"]), ("exe", &lake, &["exe", "app"]),
        ("check-test", &lake, &["check-test"]),
    ];
    std::thread::scope(|scope| {
        for (name, bin, args) in first {
            let (workspace, run, read, leap, lake) = (&workspace, &run, &read, &leap, &lake);
            scope.spawn(move || {
                let dir = workspace(name);
                run(&dir, bin, args, None);
                assert!(dir.join("lake-manifest.json").is_file(), "{name}");
                let hook = ["hook.txt", "hook-child.txt", "hook-program.txt", "hook-lake.txt"].map(|file| read(&dir, file));
                assert_eq!(hook, ["none", "none", "other\n", "ran\n"], "{name}");
                run(&dir, leap, &["build"], None);
                for file in ["configuration.txt", "target.txt", "target-child.txt"] { assert_eq!(read(&dir, file), "none", "{name}: {file}"); }
                // With the manifest there, the hooks run when Lake is asked to update it.
                std::fs::remove_file(dir.join("hook.txt")).unwrap();
                run(&dir, leap, &["build"], None);
                assert!(!dir.join("hook.txt").exists(), "{name}");
                run(&dir, lake, &["update"], None);
                assert_eq!(read(&dir, "hook.txt"), "none", "{name}");
                assert!(!dir.join("mathlib-hook.txt").exists(), "{name}");
            });
        }
    });
    // The resolution of modules' options, and the language server's.
    let dir = workspace("options");
    run(&dir, std::path::Path::new(env!("CARGO_BIN_EXE_leap-elab")), &["lake-options", dir.to_str().unwrap(), "Root"], None);
    assert_eq!(read(&dir, "hook-program.txt"), "other\n");
    let dir = workspace("server");
    let script = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lsp_first_open.py");
    let messages = run(&dir, std::path::Path::new("python3"), &["-B", script.to_str().unwrap(), "App.lean", lake.to_str().unwrap(), "serve"], None);
    assert_eq!(messages, "[]\n");
    assert_eq!(read(&dir, "hook-lake.txt"), "ran\n");
    for name in ["options", "server"] { assert!(!root.join(name).join("mathlib-hook.txt").exists(), "{name}"); }

    let dir = root.join("build");
    assert_eq!(run(&dir, &leap, &["env", "sh", "-c", "echo ${MATHLIB_NO_CACHE_ON_UPDATE-none}"], None), "none\n");
    assert!(run(&dir, &lake, &["exe", "app"], None).ends_with("none\n"));

    let dir = workspace("user");
    run(&dir, &leap, &["build"], Some("mine"));
    assert_eq!(read(&dir, "mathlib-hook.txt"), "1\n");
    for file in ["hook.txt", "configuration.txt", "target.txt"] { assert_eq!(read(&dir, file), "(some mine)", "{file}"); }
    for file in ["hook-child.txt", "target-child.txt"] { assert_eq!(read(&dir, file), "mine", "{file}"); }

    // The hooks of the root package run, whatever its name is.
    let dir = root.join("root");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    std::fs::write(dir.join("lakefile.lean"), "import Lake\nopen Lake DSL\n\npackage mathlib\n\npost_update pkg do\n  IO.FS.writeFile (pkg.dir / \"root.txt\") \"ran\"\n").unwrap();
    run(&dir, &lake, &["update"], None);
    assert_eq!(read(&dir, "root.txt"), "ran");
}

/// `lean FILE` in a workspace without a manifest fails when a hook of its update does, also when the file is good: the
/// manifest is there by then. The language server says it at the file, and goes on (#1464).
#[test]
fn a_failed_update_hook_fails_the_command() {
    let fixture = Project::temporary("update_fails");
    let root = &fixture.0;
    let (_, leap_home, elan) = leap_install(root);
    let lean = root.join("bin/lean");
    std::os::unix::fs::symlink(env!("CARGO_BIN_EXE_leap-elab"), &lean).unwrap();
    let lake = root.join("bin/lake");
    std::os::unix::fs::symlink(env!("CARGO_BIN_EXE_leap-elab"), &lake).unwrap();
    let workspace = |name: &str| {
        let dir = root.join(name);
        std::fs::create_dir_all(&dir).unwrap();
        for (path, source) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.lean", "import Lake\nopen Lake DSL\n\npackage root\n\nlean_lib Root\n\npost_update _pkg do\n  error \"the hook failed\"\n"),
            ("Root.lean", "def x := 1\n"),
        ] {
            std::fs::write(dir.join(path), source).unwrap();
        }
        dir
    };
    let run = |dir: &std::path::Path, bin: &std::path::Path, args: &[&str]| {
        let mut command = Command::new(bin);
        command.current_dir(dir).args(args).env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache())
            .env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        let out = run_fixture_command(&mut command);
        (out.status.success(), [out.stdout, out.stderr].map(|bytes| String::from_utf8(bytes).unwrap()).concat())
    };
    let dir = workspace("file");
    let (success, text) = run(&dir, &lean, &["Root.lean"]);
    assert!(!success && text.contains("the hook failed"), "{text}");
    assert!(dir.join("lake-manifest.json").is_file());

    let script = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lsp_first_open.py");
    let server = ["-B", script.to_str().unwrap(), "Root.lean", lake.to_str().unwrap(), "serve"];
    let dir = workspace("server");
    let (success, text) = run(&dir, std::path::Path::new("python3"), &server);
    assert!(success && text.contains("the hook failed"), "{text}");
    // An update that leap can't set up is an error at the file too, and doesn't end the server.
    let dir = workspace("setup");
    std::fs::create_dir_all(dir.join(".lake/leap/update.lock")).unwrap();
    let (success, text) = run(&dir, std::path::Path::new("python3"), &server);
    assert!(success && text.contains("update.lock"), "{text}");
}

/// The first build of a workspace with a `lakefile.lean` and no manifest starts Lake's part of leap once, also with a dependency in a local folder:
/// it makes the manifest, plans the build and runs the custom targets. A target can start `lake` in the workspace. With hooks or overrides of
/// packages the plan is made after the update, of the workspace as Lake loads it then. What Lake says is printed once.
#[test]
fn the_first_build_starts_lake_once() {
    let fixture = Project::temporary("first_build_once");
    let root = &fixture.0;
    let (_, leap_home, elan) = leap_install(root);
    let lake = root.join("bin/lake");
    std::os::unix::fs::symlink(env!("CARGO_BIN_EXE_leap-elab"), &lake).unwrap();
    const DEP: &str = "import Lake\nopen Lake DSL\n\npackage dep\n\nlean_lib Dep\n";
    const SAYS: &str = "the configuration says this";
    let run = |name: &str, args: &[&str], more: &[(&str, &str)]| {
        let dir = root.join(name);
        for (path, source) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.lean", include_str!("../fixtures/first_build_once.lean")),
            ("Root.lean", "import Dep\nexample : dep = 1 := rfl\n"),
            ("dep/lakefile.lean", DEP),
            ("dep/Dep.lean", "def dep : Nat := 1\n"),
        ].iter().chain(more) {
            let file = dir.join(path);
            std::fs::create_dir_all(file.parent().unwrap()).unwrap();
            std::fs::write(file, source).unwrap();
        }
        let mut command = Command::new(&lake);
        command.current_dir(&dir).args(args).env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache())
            .env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        let out = run_fixture_command(&mut command);
        (dir, out.status.success(), [out.stdout, out.stderr].map(|bytes| String::from_utf8(bytes).unwrap()).concat())
    };
    let is_once = |text: &str, said: &str| assert_eq!(text.matches(said).count(), 1, "{said}: {text}");
    let (dir, success, text) = run("build", &["build"], &[]);
    assert!(success, "{text}");
    for said in ["no previous manifest, creating one from scratch", SAYS] { is_once(&text, said); }
    let ran = std::fs::read_to_string(dir.join("ran.txt")).unwrap();
    assert!(ran.contains("\0--run-main\0meta-update\0") && ran.ends_with("nested\n"), "{ran:?}");
    // An error after the update is the plan's.
    let (dir, success, text) = run("unknown", &["build", "Nowhere"], &[]);
    assert!(!success, "{text}");
    for said in ["no previous manifest, creating one from scratch", SAYS, "unknown target `Nowhere`"] { is_once(&text, said); }
    assert!(dir.join("lake-manifest.json").is_file());
    // An override of a package counts, for the plan alone: the hook is that of the package that the update picked.
    let hook = |name: &str| format!("{DEP}\npost_update pkg do\n  let root ← getRootPackage\n  IO.FS.withFile (root.dir / \"hook.txt\") .append (·.putStrLn \"{name}\")\n  \
        IO.FS.withFile (root.dir / \"lakefile.lean\") .append (·.putStrLn \"#eval IO.eprintln \\\"said by the changed configuration\\\"\")\n");
    let overrides = r#"{"schemaVersion":"1.3.0","packages":[{"name":"dep","type":"path","dir":"alt","inherited":false,"configFile":"lakefile.lean"}]}"#;
    let (used, other) = (("Root.lean", "import Dep\nexample : dep = 2 := rfl\n"), ("alt/Dep.lean", "def dep : Nat := 2\n"));
    let (_, success, text) = run("overrides", &["build"], &[used, other, ("alt/lakefile.lean", DEP), (".lake/package-overrides.json", overrides)]);
    assert!(success, "{text}");
    is_once(&text, SAYS);
    let (dir, success, text) = run("hooks", &["build"], &[used, other, ("dep/lakefile.lean", &hook("dep")), ("alt/lakefile.lean", &hook("alt")),
        (".lake/package-overrides.json", overrides)]);
    assert!(success, "{text}");
    // The hook changes the configuration, which the plan is made of.
    assert_eq!(std::fs::read_to_string(dir.join("hook.txt")).unwrap(), "dep\n");
    is_once(&text, "said by the changed configuration");
    // The update runs once, whatever its hook does to the manifest.
    let removes = format!("{DEP}\npost_update pkg do\n  let root ← getRootPackage\n  IO.FS.withFile (root.dir / \"hook.txt\") .append (·.putStrLn \"ran\")\n  \
        IO.FS.removeFile (root.dir / \"lake-manifest.json\")\n");
    let (dir, success, text) = run("removes", &["build"], &[("dep/lakefile.lean", &removes)]);
    assert!(!success, "{text}");
    is_once(&text, "a post-update hook removed it");
    assert_eq!(std::fs::read_to_string(dir.join("hook.txt")).unwrap(), "ran\n");
    // A message of the configuration is not taken for the plan's error, also where neither is shown as it comes.
    let says = format!("{}\n#eval IO.eprintln \"unknown target `dummy`\"\n", include_str!("../fixtures/first_build_once.lean"));
    let (_, success, text) = run("quiet", &["-q", "build", "Root:foo:bar"], &[("lakefile.lean", &says)]);
    assert!(!success && !text.contains(SAYS) && !text.contains("unknown target"), "{text}");
    is_once(&text, "invalid target specifier");
}

/// Commands that run at once in a workspace without a manifest update it once, and wait for its hook to end, also one that
/// starts when the manifest is there already. A command that the hook runs doesn't wait (#1464).
#[test]
fn commands_wait_for_the_hooks_of_an_update() {
    let fixture = Project::temporary("update_wait");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let lake = root.join("bin/lake");
    std::os::unix::fs::symlink(env!("CARGO_BIN_EXE_leap-elab"), &lake).unwrap();
    let dir = root.join("ws");
    std::fs::create_dir_all(dir.join("dep")).unwrap();
    for (path, source) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("lakefile.lean", "import Lake\nopen Lake DSL\n\npackage root\n\nrequire dep from \"dep\"\n\n@[default_target]\nlean_lib Root\n"),
        ("Root.lean", "import Generated\nexample : generated = 1 := rfl\n"),
        ("dep/lakefile.lean", include_str!("../fixtures/update_wait.lean")),
    ] {
        std::fs::write(dir.join(path), source).unwrap();
    }
    let start = |bin: &std::path::Path, args: &[&str]| {
        let mut command = Command::new(bin);
        command.current_dir(&dir).args(args).env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache())
            .env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH").stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped());
        command.spawn().unwrap()
    };
    let wait_for = |file: &str| {
        let from = std::time::Instant::now();
        while !dir.join(file).exists() {
            assert!(from.elapsed().as_secs() < 120, "no {file}");
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
    };
    let mut commands = vec![("build", start(&leap, &["build"])), ("env", start(&lake, &["env", "true"]))];
    wait_for("nested.txt");
    assert!(dir.join("lake-manifest.json").is_file());
    commands.push(("later build", start(&leap, &["build"])));
    std::thread::sleep(std::time::Duration::from_secs(2));
    for (name, command) in &mut commands { assert!(command.try_wait().unwrap().is_none(), "{name} didn't wait for the hook"); }
    std::fs::write(dir.join("gate.txt"), "").unwrap();
    for (name, command) in commands {
        let out = command.wait_with_output().unwrap();
        assert!(out.status.success(), "{name}:\n{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    }
    assert_eq!(std::fs::read_to_string(dir.join("hooks.txt")).unwrap(), "hook\n");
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
    assert!(
        !workspace.join(".lake/config").exists(),
        "cold lake-options run must not create or touch stock .lake/config",
    );
    let has_olean = std::fs::read_dir(workspace.join(".lake/leap/config"))
        .into_iter().flatten().flatten()
        .any(|e| e.path().join("lakefile.olean").is_file());
    assert!(has_olean, "expected cold lake-options run to write a cached lakefile.olean under .lake/leap/config");
    run_once("warm (reads cached lakefile.olean)");
    assert!(
        !workspace.join(".lake/config").exists(),
        "warm lake-options run must not create or touch stock .lake/config",
    );
}

/// Native `toml_workspace` must serialize module `settings` byte-identically to `LakeOptions` (alphabetical object
/// keys matching `Lean.Json.compress`) so a `lakefile.toml` workspace reuses `UserCache` artifacts produced by a
/// `lakefile.lean` workspace without rebuilding modules that declare `leanOptions`.
#[test]
fn toml_workspace_settings_match_lake_options_and_reuse_user_cache() {
    use std::fs;
    let fixture = Project::temporary("toml_settings_parity");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);

    let ws_lean = root.join("ws_lean");
    let ws_toml = root.join("ws_toml");
    fs::create_dir_all(&ws_lean).unwrap();
    fs::create_dir_all(&ws_toml).unwrap();
    let src = "def x : Nat := 1\n";
    let tc = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    fs::write(ws_lean.join("lean-toolchain"), tc).unwrap();
    fs::write(
        ws_lean.join("lakefile.lean"),
        concat!(
            "import Lake\nopen Lake DSL\n\n",
            "package testpkg where\n",
            "  leanOptions := #[\n",
            "    ⟨`pp.unicode.fun, true⟩,\n",
            "    ⟨`autoImplicit, false⟩,\n",
            "    ⟨`maxSynthPendingDepth, 3⟩,\n",
            "    ⟨`weak.linter.mathlibStandardSet, true⟩\n",
            "  ]\n\n",
            "@[default_target]\n",
            "lean_lib TestLib\n",
        ),
    )
    .unwrap();
    fs::write(ws_lean.join("TestLib.lean"), src).unwrap();

    fs::write(ws_toml.join("lean-toolchain"), tc).unwrap();
    fs::write(
        ws_toml.join("lakefile.toml"),
        concat!(
            "name = \"testpkg\"\n",
            "defaultTargets = [\"TestLib\"]\n\n",
            "[leanOptions]\n",
            "pp.unicode.fun = true\n",
            "autoImplicit = false\n",
            "maxSynthPendingDepth = 3\n",
            "weak.linter.mathlibStandardSet = true\n\n",
            "[[lean_lib]]\n",
            "name = \"TestLib\"\n",
        ),
    )
    .unwrap();
    fs::write(ws_toml.join("TestLib.lean"), src).unwrap();

    let run_build_in = |ws: &std::path::Path, label: &str| {
        let mut command = Command::new(&leap);
        command
            .current_dir(ws)
            .args(["build", "TestLib"])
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
            "{label}:\n{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        );
        String::from_utf8_lossy(&output.stdout).into_owned()
    };

    let extract_settings = |ws: &std::path::Path| -> String {
        #[derive(serde::Deserialize)]
        struct PlanMod {
            name: String,
            settings: Box<serde_json::value::RawValue>,
        }
        #[derive(serde::Deserialize)]
        struct Plan {
            modules: Vec<PlanMod>,
        }
        let bytes = fs::read(ws.join(".lake/leap/plan.json")).expect("plan.json");
        let plan: Plan = serde_json::from_slice(&bytes).expect("parse plan.json");
        plan.modules
            .into_iter()
            .find(|m| m.name == "TestLib")
            .expect("TestLib in plan.json")
            .settings
            .get()
            .to_owned()
    };

    let lean_out = run_build_in(&ws_lean, "lakefile.lean build");
    assert!(lean_out.contains("Built TestLib"), "expected cold build in ws_lean:\n{lean_out}");
    let lean_settings = extract_settings(&ws_lean);

    let toml_out = run_build_in(&ws_toml, "lakefile.toml build");
    let toml_settings = extract_settings(&ws_toml);
    assert_eq!(
        toml_settings, lean_settings,
        "toml_workspace and LakeOptions must emit byte-identical settings JSON"
    );
    assert!(
        !toml_out.contains("Built TestLib") && toml_out.contains("1 module cached"),
        "expected lakefile.toml workspace to hit UserCache from lakefile.lean build:\n{toml_out}"
    );
    assert!(
        !ws_toml.join(".lake/leap/config").exists(),
        "expected ws_toml to resolve via native toml_workspace without LakeOptions"
    );
}

/// Native `toml_workspace` must resolve `needs` and `extraDepTargets` on `lean_lib`/`lean_exe`
/// identically to `LakeOptions meta`, without falling back to Lake.
#[test]
fn toml_workspace_needs_match_lake_options() {
    use std::fs;
    let fixture = Project::temporary("toml_needs_parity");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);

    let ws_lean = root.join("ws_lean");
    let ws_toml = root.join("ws_toml");
    fs::create_dir_all(&ws_lean).unwrap();
    fs::create_dir_all(&ws_toml).unwrap();
    let tc = concat!(env!("LEAN_TOOLCHAIN"), "\n");

    let write_sources = |ws: &std::path::Path| {
        fs::write(ws.join("lean-toolchain"), tc).unwrap();
        fs::write(ws.join("LibA.lean"), "def aVal : Nat := 1\n").unwrap();
        fs::write(ws.join("LibB.lean"), "def bVal : Nat := 2\n").unwrap();
        fs::write(ws.join("HelperMain.lean"), "def main : IO Unit := IO.println \"helper\"\n").unwrap();
        fs::write(ws.join("DriverMain.lean"), "import LibB\ndef main : IO Unit := IO.println bVal\n").unwrap();
        fs::write(ws.join("TargetMain.lean"), "import LibA\ndef main : IO Unit := IO.println aVal\n").unwrap();
    };
    write_sources(&ws_lean);
    write_sources(&ws_toml);

    fs::write(
        ws_lean.join("lakefile.lean"),
        concat!(
            "import Lake\nopen Lake DSL\n\n",
            "package needspkg\n\n",
            "lean_lib LibA\n\n",
            "lean_lib LibB where\n",
            "  extraDepTargets := #[`LibA]\n\n",
            "lean_exe HelperExe where\n",
            "  root := `HelperMain\n\n",
            "lean_exe DriverExe where\n",
            "  root := `DriverMain\n",
            "  needs := #[PartialBuildKey.mk (.packageTarget .anonymous `LibA), PartialBuildKey.mk (.facet (.packageTarget .anonymous `LibB) `leanArts), PartialBuildKey.mk (.facet (.packageTarget .anonymous `LibA) `default), PartialBuildKey.mk (.packageTarget .anonymous `HelperExe)]\n\n",
            "lean_exe TargetExe where\n",
            "  root := `TargetMain\n",
        ),
    )
    .unwrap();

    fs::write(
        ws_toml.join("lakefile.toml"),
        concat!(
            "name = \"needspkg\"\n\n",
            "[[lean_lib]]\n",
            "name = \"LibA\"\n\n",
            "[[lean_lib]]\n",
            "name = \"LibB\"\n",
            "extraDepTargets = [\"LibA\"]\n\n",
            "[[lean_exe]]\n",
            "name = \"HelperExe\"\n",
            "root = \"HelperMain\"\n\n",
            "[[lean_exe]]\n",
            "name = \"DriverExe\"\n",
            "root = \"DriverMain\"\n",
            "needs = [\"LibA\", \"LibB:leanArts\", \"LibA:default\", \"HelperExe\"]\n\n",
            "[[lean_exe]]\n",
            "name = \"TargetExe\"\n",
            "root = \"TargetMain\"\n",
        ),
    )
    .unwrap();

    let run_build_in = |ws: &std::path::Path, target: &str, label: &str| {
        let mut command = Command::new(&leap);
        command
            .current_dir(ws)
            .args(["build", target])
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
            "{label}:\n{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        );
        let bytes = fs::read(ws.join(".lake/leap/plan.json")).expect("plan.json");
        let plan: serde_json::Value = serde_json::from_slice(&bytes).expect("parse plan.json");
        plan.get("needs").cloned().unwrap_or(serde_json::Value::Null)
    };

    let lean_driver_needs = run_build_in(&ws_lean, "DriverExe", "lakefile.lean DriverExe");
    let toml_driver_needs = run_build_in(&ws_toml, "DriverExe", "lakefile.toml DriverExe");
    assert_eq!(
        toml_driver_needs, lean_driver_needs,
        "toml_workspace and LakeOptions must emit identical plan.needs for DriverExe"
    );
    assert!(
        !toml_driver_needs.is_null() && !toml_driver_needs.as_array().unwrap().is_empty(),
        "expected non-empty plan.needs for DriverExe"
    );
    assert!(
        !ws_toml.join(".lake/leap/config").exists(),
        "expected ws_toml DriverExe to resolve via native toml_workspace without LakeOptions"
    );

    let lean_target_needs = run_build_in(&ws_lean, "TargetExe", "lakefile.lean TargetExe");
    let toml_target_needs = run_build_in(&ws_toml, "TargetExe", "lakefile.toml TargetExe");
    assert_eq!(
        toml_target_needs, lean_target_needs,
        "toml_workspace and LakeOptions must emit identical plan.needs for TargetExe"
    );
    assert!(
        !ws_toml.join(".lake/leap/config").exists(),
        "expected ws_toml TargetExe to resolve via native toml_workspace without LakeOptions"
    );
}

/// The configuration of a package written in Lean, once Lake has evaluated it, resolves another workspace without Lake: also with a library
/// that needs another one first. Which one can depend on the package's place in the workspace, so it is evaluated anew at another place.
#[test]
fn needs_of_a_lean_package_resolve_in_another_workspace_without_lake() {
    use std::fs;
    let fixture = Project::temporary("lean_needs_again");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let write = |path: &str, text: &str| {
        let path = root.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    };
    write("widgets/lakefile.lean", "import Lake\nopen Lake DSL System\n\npackage widgets where\n\ntarget stamp pkg : FilePath := do\n  let file := pkg.dir / \"stamp\"\n  \
        buildFileUnlessUpToDate' file (IO.FS.writeFile file (toString __name__))\n  return .pure file\n\n@[default_target]\nlean_lib Widgets\n\nlean_lib Demos\n\nlean_lib Tools\n\n\
        lean_lib Stamped where\n  needs := #[stamp, Demos]\n\nlean_lib Checks where\n  needs := if __name__ == Lean.Name.num `widgets 1 then #[Demos] else #[Tools]\n");
    for (module, text) in [("Widgets", "def widget := 1\n"), ("Demos", "#eval \"the demos are built\"\n"), ("Tools", "#eval \"the tools are built\"\n"), ("Checks", "def check := 1\n"), ("Stamped", "def stamped := 1\n")] {
        write(&format!("widgets/{module}.lean"), text);
    }
    write("other/lakefile.toml", "name = \"other\"\n");
    let require = |name: &str| format!("[[require]]\nname = \"{name}\"\npath = \"../{name}\"\n\n");
    // Lake takes the last requirement first: in the third workspace, the package has another one before it.
    for (ws, requires) in [("first", require("widgets")), ("second", require("widgets")), ("third", require("widgets") + &require("other"))] {
        write(&format!("{ws}/lakefile.toml"), &format!("name = \"{ws}\"\n\n{requires}[[lean_lib]]\nname = \"Root\"\n\n[[lean_lib]]\nname = \"Uses\"\n"));
        write(&format!("{ws}/Root.lean"), "import Widgets\n");
        write(&format!("{ws}/Uses.lean"), "import Stamped\n");
        write(&format!("{ws}/lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n"));
    }
    let build = |ws: &str, target: &str| {
        let mut command = Command::new(&leap);
        command.current_dir(root.join(ws)).args(["build", target]).env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1").env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        let output = run_fixture_command(&mut command);
        let text = format!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
        assert!(output.status.success(), "{ws}, {target}:\n{text}");
        text
    };
    let anew = |ws: &str| {
        fs::remove_dir_all(root.join(ws).join(".lake")).unwrap();
        build(ws, "Root");
        root.join(ws).join(".lake/leap/config").exists()
    };
    // Each once without a manifest, which Lake makes and reads the configurations for, and anew with it.
    let by_lake = ["first", "second", "third"].map(|ws| { build(ws, "Root"); anew(ws) });
    assert_eq!(by_lake, [true, false, true], "whether Lake resolved each workspace with its manifest");
    assert!(!anew("third"), "the third workspace was resolved by Lake once it had been");
    // Nothing imports them: the library that needs them has them built.
    for (ws, built, other) in [("first", "demos", "tools"), ("second", "demos", "tools"), ("third", "tools", "demos")] {
        let text = build(ws, "Checks");
        assert!(text.contains(&format!("the {built} are built")) && !text.contains(&format!("the {other} are built")), "{ws}:\n{text}");
    }
    // A target runs at its package's place in the workspace that builds it, whether Lake evaluated the package for this build or an earlier one.
    for evaluated in [true, false, true] {
        for built in ["first/.lake", "widgets/.lake"] { fs::remove_dir_all(root.join(built)).unwrap(); }
        for built in ["widgets/stamp", "widgets/stamp.trace"] { let _ = fs::remove_file(root.join(built)); }
        if evaluated { fs::remove_dir_all(leap_home.join(".cache/leap/package-configs")).unwrap(); }
        build("first", "Uses");
        assert_eq!(fs::read_to_string(root.join("widgets/stamp")).unwrap(), "widgets.1", "evaluated for this build: {evaluated}");
    }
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

/// Building an unrelated module earlier in the same process must not make it visible to a later module's
/// `importModules` (#643): availability depends on the current module's imports, never on lane order or saved images.
#[test]
fn an_import_root_refuses_an_unimported_build_module_from_earlier_in_lane() {
    let files = [
        ("Aeneas", include_str!("../fixtures/root_build_module_producer.lean")),
        ("AeneasMeta", include_str!("../fixtures/root_build_module_consumer.lean")),
    ];
    let project = fixture(&files);
    let out = project.0.join("out");
    let scratch = scratch();
    let lean_path = project.lean_path(&scratch);
    let bin = env!("CARGO_BIN_EXE_leap-elab");
    let output = Command::new(bin)
        .arg("build")
        .arg(&project.0)
        .arg(scratch.join(format!("deps/{}", project.1)))
        .arg(project.0.join("export"))
        .arg(project.0.join("meta"))
        .arg(project.0.join("parse.jsonl"))
        .arg(&out)
        .arg("Aeneas")
        .arg("AeneasMeta")
        .env("LEAP_TOOLCHAIN", toolchain_set())
        .env("LEAP_LEAN_PATH", &lean_path)
        .env("LEAP_LANES", "1")
        .output()
        .expect("run leap-elab build");
    let stderr = String::from_utf8_lossy(&output.stderr);
    let status = std::fs::read_to_string(out.join("status.jsonl")).unwrap_or_default();
    let order: Vec<&str> = status
        .lines()
        .filter_map(|l| l.split("\"module\":\"").nth(1)?.split('"').next())
        .collect();
    let pos = |name: &str| order.iter().position(|&m| m == name).unwrap_or_else(|| panic!("missing {name} in {order:?}"));
    assert!(
        pos("Aeneas") < pos("AeneasMeta"),
        "expected Aeneas to build before AeneasMeta in the single lane, got order: {order:?}"
    );
    assert!(
        stderr.contains("importModules: Aeneas is not loaded in this process")
            || status.contains("importModules: Aeneas is not loaded in this process"),
        "{stderr}\n{status}"
    );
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

/// `leap env lean [--run] FILE` runs and checks a file whose module the workspace or the toolchain has too: a library's
/// root and an executable's once they are built, and files named as a toolchain module or as no identifier. The file has
/// the module name stock Lean gives it, `_stdin` where a loaded module has that name. An import nothing built is an error.
/// A library's module whose name needs quotes is built, imported within a build and from an earlier one, and run.
#[test]
fn lean_runs_files_named_like_built_modules() {
    use std::fs;
    let fixture = Project::temporary("run-file");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let workspace = root.join("workspace");
    fs::create_dir_all(workspace.join("scripts")).unwrap();
    fs::create_dir_all(workspace.join("Hello")).unwrap();
    fs::create_dir_all(workspace.join("Leap")).unwrap();
    let show = "import Lean\nprivate def f := 1\nrun_cmd Lean.logInfo m!\"{``f}\"\ndef main : IO Unit := IO.println s!\"{``f}\"\n";
    for (path, source) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("lakefile.toml", "name = \"p\"\ndefaultTargets = [\"Hello\", \"app\"]\n[[lean_lib]]\nname = \"Hello\"\n[[lean_exe]]\nname = \"app\"\nroot = \"Main\"\n"),
        ("Hello/x-y.lean", "syntax \"xy\" : term\nmacro_rules | `(xy) => `(\"hello\")\ndef q := 1\n@[simp] theorem q_eq : q = 1 := rfl\nclass C where v : Nat\ninstance : C := ⟨7⟩\n#eval q\n"),
        ("Hello/x.y z.lean", "def spaced := 1\n#eval spaced\n"),
        ("Hello/Use.lean", "import Hello.«x-y»\nimport Hello.«x.y z»\ndef use := xy\nexample : spaced = 1 := rfl\nexample : q = 1 := by simp only [q_eq]\ntheorem two : q + 1 = 2 := by simp\ndef v := C.v\n"),
        ("Hello.lean", "import Hello.Use\ndef hello := use\ndef main : IO Unit := IO.println hello\n"),
        ("Main.lean", "import Lean\ndef main (args : List String) : IO Unit := IO.println s!\"main {args}\"\n"),
        ("scripts/Over.lean", "import Hello.«x-y»\nimport Hello.«x.y z»\nimport Hello.Use\nexample : q + 1 = 2 := by simp\ndef hello := xy ++ use ++ toString (C.v + v)\ndef over : IO UInt32 := do IO.println s!\"over {hello}\"; return 3\n#eval over\n"),
        ("scripts/Init.lean", show),
        ("scripts/a-b.lean", show),
        ("Lean.lean", show),
        ("Leap/RunMain.lean", "def main : IO Unit := IO.println \"own RunMain\"\n"),
    ] {
        fs::write(workspace.join(path), source).unwrap();
    }
    let run = |args: &[&str]| {
        let mut command = Command::new(&leap);
        command.env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache())
            .current_dir(&workspace).args(args).env("LAKE_NO_CACHE", "1")
            .env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        let output = run_fixture_command(&mut command);
        let text = String::from_utf8_lossy(&output.stdout).into_owned();
        (output.status.code(), text, String::from_utf8_lossy(&output.stderr).into_owned())
    };
    let (code, out, err) = run(&["env", "lean", "--run", "scripts/Over.lean"]);
    assert!(code == Some(1) && out.starts_with("scripts/Over.lean:1:0: error: unknown module prefix 'Hello'\n"), "{code:?}\n{out}\n{err}");
    let (code, out, err) = run(&["build"]);
    assert_eq!(code, Some(0), "{out}\n{err}");
    for message in ["Hello/x-y.lean:7:0: 1", "Hello/x.y z.lean:2:0: 1"] {
        assert!(format!("{out}{err}").contains(message), "{message}\n{out}\n{err}");
    }
    for (args, expected) in [
        (&["env", "lean", "--run", "Hello.lean"][..], "hello\n"),
        (&["env", "lean", "Hello/x-y.lean"], "1\n"),
        (&["env", "lean", "--run", "Main.lean", "x", "y"], "main [x, y]\n"),
        (&["env", "lean", "--run", "scripts/Init.lean"], "_private.scripts.Init.0.f\n"),
        (&["env", "lean", "--run", "scripts/a-b.lean"], "_private.scripts.«a-b».0.f\n"),
        (&["env", "lean", "--run", "Leap/RunMain.lean"], "own RunMain\n"),
        (&["env", "lean", "--run", "Lean.lean"], "_private._stdin.0.f\n"),
        (&["env", "lean", "scripts/Over.lean"], "over hellohello14\n3\n"),
        (&["env", "lean", "scripts/Init.lean"], "_private.scripts.Init.0.f\n"),
        (&["env", "lean", "Lean.lean"], "_private._stdin.0.f\n"),
    ] {
        let (code, out, err) = run(args);
        assert!(code == Some(0) && out.ends_with(expected), "{args:?}: {code:?}\n{out}\n{err}");
    }
    let (code, out, err) = run(&["lean", "scripts/Init.lean"]);
    assert!(code == Some(0) && out == "_private._unknown.0.f\n", "{code:?}\n{out}\n{err}");
}

/// The files below `dir` with their contents, but leap's own state and the manifest, which Lake makes too.
fn project_files(dir: &std::path::Path) -> std::collections::BTreeMap<PathBuf, Vec<u8>> {
    let mut files = std::collections::BTreeMap::new();
    let mut dirs = vec![dir.to_owned()];
    while let Some(at) = dirs.pop() {
        for entry in std::fs::read_dir(at).unwrap() {
            let path = entry.unwrap().path();
            if path.ends_with(".lake/leap") || path.ends_with("lake-manifest.json") { continue; }
            if path.is_dir() { dirs.push(path); } else { files.insert(path.clone(), std::fs::read(path).unwrap()); }
        }
    }
    files
}

/// Until every import of a file is known to be there, the commands that check it run no job of the project and write no file of
/// it, however they get to one: a default target, what a library of the project or of a path dependency needs, a package's extra
/// target, a native library, a module. Each command is the first in a project of its own, whose jobs all leave a file.
#[test]
fn lean_runs_no_job_before_its_imports_are_there() {
    use std::fs;
    let fixture = Project::temporary("lean-jobs");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    // A project named NAME with its dependency beside it.
    let make = |name: &str| {
        let lakefile = |package: &str, library: &str, more: &str| format!("import Lake\nopen Lake DSL\n\
            package {package} where\n  extraDepTargets := #[`{library}Extra]\n{more}\
            @[default_target]\ntarget {library}Other pkg : Unit := do\n  IO.FS.writeFile (pkg.dir / \"ran-default\") \"\"\n  return pure ()\n\
            target {library}Extra pkg : Unit := do\n  IO.FS.writeFile (pkg.dir / \"ran-extra\") \"\"\n  return pure ()\n\
            target {library}Gen pkg : Unit := do\n  IO.FS.writeFile (pkg.dir / \"ran-needs\") \"\"\n  return pure ()\n\
            target {library}Obj pkg : System.FilePath := do\n  IO.FS.writeFile (pkg.dir / \"ran-native\") ((← IO.getEnv \"SAMPLE\").getD \"\")\n  \
              buildO (pkg.buildDir / \"c.o\") (← inputTextFile (pkg.dir / \"c.c\")) #[] #[\"-fPIC\"] \"cc\"\n\
            @[default_target]\nlean_lib {library} where\n  needs := #[{library}Gen]\n  precompileModules := true\n  moreLinkObjs := #[{library}Obj]\n");
        let dir = root.join(name);
        for (path, source) in [
            ("p/lean-toolchain", toolchain.to_owned()),
            ("p/lakefile.lean", lakefile(&format!("«{name}»"), "Root", &format!("require «{name}-dep» from \"..\"/\"dep\"\n"))),
            ("p/c.c", "int root_c(void) { return 1; }\n".to_owned()),
            ("p/Root.lean", "import Root.Sub\n".to_owned()),
            ("p/Root/Sub.lean", "def answer : Nat := 42\n".to_owned()),
            ("p/Missing.lean", "import Nowhere\n".to_owned()),
            ("p/Local.lean", "import Root\ndef main : IO Unit := IO.println answer\n".to_owned()),
            ("p/Dependency.lean", "import Far\n".to_owned()),
            ("p/Both.lean", "import Root\nimport Far\nimport Nowhere\n".to_owned()),
            ("dep/lean-toolchain", toolchain.to_owned()),
            ("dep/lakefile.lean", lakefile(&format!("«{name}-dep»"), "Far", "")),
            ("dep/c.c", "int far_c(void) { return 1; }\n".to_owned()),
            ("dep/Far.lean", "def far := 1\n".to_owned()),
        ] {
            let path = dir.join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, source).unwrap();
        }
        dir
    };
    // Each command has an environment of its own, which the native parts' jobs read: no answer from before holds for it.
    let count = std::cell::Cell::new(0);
    let run = |dir: &std::path::Path, bin: &std::path::Path, args: &[&str]| {
        count.set(count.get() + 1);
        let mut command = Command::new(bin);
        command.env("SAMPLE", count.get().to_string()).env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache()).current_dir(dir.join("p")).args(args)
            .env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false").env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        let output = run_fixture_command(&mut command);
        let place = dir.display().to_string();
        let lines = |bytes: &[u8]| String::from_utf8_lossy(bytes).replace(&place, "ROOT").replace("\n\nHint: `leap", "\nHint: `leap").lines()
            .filter(|l| !l.starts_with("Hint: `leap")).map(str::to_owned).collect::<Vec<_>>();
        (output.status.code(), lines(&output.stdout), lines(&output.stderr))
    };
    let raw = ["Missing.lean", "Local.lean", "Dependency.lean", "Both.lean", "Root.lean"];
    let commands = raw.iter().flat_map(|file| [vec!["env", "lean", file], vec!["env", "lean", "--run", file]])
        .chain([vec!["lean", "Missing.lean"], vec!["lean", "Both.lean"]]);
    let unchanged = |dir: &std::path::Path, args: &[&str]| {
        let before = project_files(dir);
        let got = run(dir, &leap, args);
        let after = project_files(dir);
        let changed: Vec<_> = after.iter().filter(|(path, bytes)| before.get(*path) != Some(*bytes)).map(|(path, _)| path).collect();
        assert!(changed.is_empty() && after.len() == before.len(), "{args:?} wrote {changed:?}: {got:?}");
        assert_eq!(got.0, Some(1), "{args:?}: {got:?}");
        got
    };
    for (i, args) in commands.enumerate() {
        let (ours, theirs) = (make(&format!("leap{i}")), make(&format!("stock{i}")));
        for dir in [&ours, &theirs] {
            let (code, out, err) = run(dir, &stock, &["update"]);
            assert_eq!(code, Some(0), "{out:?} {err:?}");
        }
        let got = unchanged(&ours, &args);
        // Lake builds the other imports of a file that `lake lean` then refuses.
        if args != ["lean", "Both.lean"] { assert_eq!(got, run(&theirs, &stock, &args), "{args:?}"); }
    }
    // Nor in a project where leap or stock has built one library and not the other.
    for (name, bin, args) in [("built", &leap, ["lean", "Local.lean"]), ("built-by-stock", &stock, ["build", "Root"])] {
        let dir = make(name);
        // With its imports there, what they need runs.
        let (code, out, err) = run(&dir, bin, &args);
        assert!(code == Some(0) && dir.join("p/ran-needs").exists(), "{out:?} {err:?}");
        // leap links the native part to run the library's code; Lake leaves it to who imports the library.
        assert!(name == "built-by-stock" || dir.join("p/ran-native").exists(), "{out:?} {err:?}");
        for args in [&["env", "lean", "Both.lean"][..], &["env", "lean", "--run", "Both.lean"], &["env", "lean", "Dependency.lean"],
            &["env", "lean", "--run", "Dependency.lean"], &["lean", "Missing.lean"], &["lean", "Both.lean"]]
        {
            // The command plans anew.
            let _ = fs::remove_dir_all(dir.join("p/.lake/leap/plans"));
            unchanged(&dir, args);
        }
        let (code, out, err) = run(&dir, &leap, &["env", "lean", "--run", "Local.lean"]);
        assert!(code == Some(0) && out == ["42"], "{name}: {out:?} {err:?}");
    }
}

/// What a target needs first is built with it when that is Lean code of the workspace too: a library's modules and an executable, also
/// what the library of an imported module needs. After an edit, the same modules are built again as with Lake (#1531).
#[test]
fn targets_build_the_lean_code_that_they_need() {
    use std::fs;
    let toml = "name = \"p\"\n[[input_file]]\nname = \"data\"\npath = \"data.txt\"\n[[lean_lib]]\nname = \"Lib\"\n[[lean_lib]]\nname = \"Extra\"\n\
        [[lean_lib]]\nname = \"Mid\"\nneeds = [\"Extra\"]\n[[lean_exe]]\nname = \"tool\"\nroot = \"Tool\"\n\
        [[lean_exe]]\nname = \"app\"\nroot = \"App\"\nneeds = [\"Lib\", \"tool\", \"data\"]\n";
    let lean = "import Lake\nopen Lake DSL\npackage p\ninput_file data where\n  path := \"data.txt\"\nlean_lib Lib\nlean_lib Extra\n\
        lean_lib Mid where\n  needs := #[Extra]\nlean_exe tool where\n  root := `Tool\n\
        lean_exe app where\n  root := `App\n  needs := #[Lib, tool, data]\n";
    let modules = ["Lib.A", "Lib.B", "Lib", "Extra", "Mid", "Tool", "App"];
    for (config, text) in [("lakefile.toml", toml), ("lakefile.lean", lean)] {
        // Each has a cache of its own: the modules are the same.
        let fixture = Project::temporary("lean-needs");
        let root = &fixture.0;
        let (leap, leap_home, elan) = leap_install(root);
        let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
        let build = |bin: &std::path::Path| {
            let dir = root.join(format!("{}-{config}", bin.file_name().unwrap().to_str().unwrap()));
            let write = |path: &str, text: &str| {
                let path = dir.join(path);
                fs::create_dir_all(path.parent().unwrap()).unwrap();
                fs::write(path, text).unwrap();
            };
            for (path, source) in [
                ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")), (config, text), ("data.txt", "one\n"),
                ("Lib/A.lean", "def a := 1\n"), ("Lib/B.lean", "import Lib.A\ndef b := a\n"), ("Lib.lean", "import Lib.B\ndef l := b\n"), ("Extra.lean", "def e := 1\n"),
                ("Mid.lean", "def m := \"app\"\n"), ("Tool.lean", "import Lib.A\ndef main : IO Unit := IO.println a\n"),
                ("App.lean", "import Mid\ndef main : IO Unit := IO.println m\n"),
            ] { write(path, source); }
            let mut steps = Vec::new();
            for (step, path, source) in [
                ("cold", "Mid.lean", "def m := \"app\"\n"), ("nothing", "Mid.lean", "def m := \"app\"\n"),
                ("a module of a needed library", "Lib/B.lean", "import Lib.A\ndef b := a + 1\n"), ("a needed program", "Tool.lean", "def main : IO Unit := IO.println 2\n"),
                ("what an imported library needs", "Extra.lean", "def e := 2\n"), ("a needed file", "data.txt", "two\n"),
            ] {
                write(path, source);
                let mut command = Command::new(bin);
                command.args(["build", "app"]).current_dir(&dir).env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false")
                    .env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH").env_remove("LEAP_BUILD_CACHE");
                let out = run_fixture_command(&mut command);
                let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
                assert!(out.status.success(), "{config}, {step}, {}:\n{text}", bin.display());
                let mut built: Vec<&str> = modules.into_iter().filter(|m| text.lines().any(|l| l.split_once("Built ").is_some_and(|(_, l)| l.split(' ').next() == Some(*m)))).collect();
                built.sort_unstable();
                let programs = ["app", "tool"].map(|name| {
                    let out = Command::new(dir.join(".lake/build/bin").join(name)).current_dir(&dir).env("HOME", &leap_home).env("ELAN_HOME", &elan).output().unwrap();
                    assert!(out.status.success(), "{config}, {step}, {name}: {}", String::from_utf8_lossy(&out.stderr));
                    String::from_utf8(out.stdout).unwrap()
                });
                steps.push(format!("{step}: {built:?} {programs:?}"));
            }
            steps
        };
        for (ours, stocks) in build(&leap).into_iter().zip(build(&stock)) { assert_eq!(ours, stocks, "{config}"); }
    }
}

/// A changed setting of what a library needs builds the library's modules again and runs its jobs, as with Lake (#1531): the arguments
/// of a needed library's or program's modules, the plugin that these load, and what the program is compiled and linked with. Stock's
/// builds are taken as they are, with the program that stock linked.
#[test]
fn settings_of_a_needed_target_are_inputs() {
    use std::fs;
    let fixture = Project::temporary("needs-settings");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let config = |extra: bool, tool: &str, compiler: &str, linker: &str| format!("import Lake\nopen Lake DSL\npackage p\nlean_lib Plug\n\
        lean_lib Extra where\n  moreLeanArgs := #[\"-Dpp.universes={extra}\"]\n  plugins := #[`@/Plug:shared]\n\
        lean_exe tool where\n  root := `Tool\n  moreLeanArgs := #[{tool}]\n  moreLeancArgs := #[{compiler}]\n  moreLinkArgs := #[{linker}]\n\
        target generated pkg : System.FilePath := do\n  let job ← tool.fetch\n  buildFileAfterDep (pkg.dir / \"answer.txt\") job fun exe => do\n    \
        let out ← IO.Process.run {{cmd := exe.toString}}\n    IO.FS.writeFile (pkg.dir / \"answer.txt\") out\n\
        lean_lib App where\n  needs := #[Extra, tool, generated]\n");
    // One argument, whose option's value goes on past the comma, and two that read the same when they are printed.
    let (one, two) = ("\"-Dtrace.profiler.output=a, -Dpp.universes=true\"", "\"-Dtrace.profiler.output=a\", \"-Dpp.universes=true\"");
    let steps = [
        ("cold", "lakefile.lean", config(false, one, "", "")),
        ("nothing", "lakefile.lean", config(false, one, "", "")),
        ("the library's arguments", "lakefile.lean", config(true, one, "", "")),
        ("the program's arguments", "lakefile.lean", config(true, two, "", "")),
        ("the program's compiler arguments", "lakefile.lean", config(true, two, "\"-O0\"", "")),
        ("the program's linker arguments", "lakefile.lean", config(true, two, "\"-O0\"", "\"-s\"")),
        ("the library's plugin", "Plug.lean", "def plug := 2\n".into()),
        ("nothing again", "Plug.lean", "def plug := 2\n".into()),
    ];
    let dir_of = |bin: &std::path::Path| root.join(format!("p-{}", bin.file_name().unwrap().to_str().unwrap()));
    let run = |bin: &std::path::Path, args: &[&str]| {
        let mut command = Command::new(bin);
        command.args(args).current_dir(dir_of(&stock)).env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false")
            .env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH").env_remove("LEAP_BUILD_CACHE");
        command
    };
    let build = |bin: &std::path::Path| {
        let dir = dir_of(bin);
        fs::create_dir_all(&dir).unwrap();
        for (path, source) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")), ("Plug.lean", "def plug := 1\n"), ("Extra.lean", "def extra := 1\n"), ("App.lean", "def app := 1\n"),
            ("Tool.lean", "import Lean\nopen Lean\ndef main : IO Unit := IO.println (by_elab return toExpr ((← getOptions).getBool `pp.universes false) : Bool)\n"),
        ] { fs::write(dir.join(path), source).unwrap(); }
        steps.iter().map(|(step, path, text)| {
            fs::write(dir.join(path), text).unwrap();
            let out = run_fixture_command(run(bin, &["build", "App"]).current_dir(&dir));
            let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
            assert!(out.status.success(), "{step}, {}:\n{text}", bin.display());
            let built: Vec<&str> = ["Extra", "Tool", "App"].into_iter()
                .filter(|m| text.lines().any(|l| l.split_once("Built ").is_some_and(|(_, l)| l.split(' ').next() == Some(*m)))).collect();
            format!("{step}: {built:?} {}", fs::read_to_string(dir.join("answer.txt")).unwrap())
        }).collect::<Vec<_>>()
    };
    let (ours, stocks) = std::thread::scope(|s| {
        let ours = s.spawn(|| build(&leap));
        let stocks = build(&stock);
        (ours.join().unwrap(), stocks)
    });
    for (ours, stocks) in ours.iter().zip(&stocks) { assert_eq!(ours, stocks); }
    assert!(stocks[2].contains("false") && stocks[3].contains("true") && stocks[1].contains("[]"), "{stocks:?}");
    let tool = dir_of(&stock).join(".lake/build/bin/tool");
    let linked = fs::read(&tool).unwrap();
    let out = run_fixture_command(run(&leap, &["build", "--olean-only", "+App"]).env("LEAP_EXACT_SET", "1"));
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    // A slow build says too that it loads the toolchain.
    assert!(out.status.success() && !text.replace("toolchain", "").to_lowercase().contains("tool"), "{text}");
    assert!(fs::read(&tool).unwrap() == linked, "stock's program stays");
}

/// What a library or program needs is built before its first module, whichever command builds that: a chain of needs without an
/// import between them, a needed program that a module looks for as it is elaborated and that the program runs, in `build`, `exe`
/// and `test`, from a clean checkout and with the needed program gone, and what a change of each rebuilds. Programs of two packages
/// have their own roots. A file that is only checked builds nothing for its library. Libraries that need each other are an error.
#[test]
fn what_a_target_needs_is_built_before_it() {
    use std::fs;
    let fixture = Project::temporary("needs-order");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let config = |extra_needs: &str| format!("name = \"p\"\ndefaultTargets = [\"app\"]\ntestDriver = \"app\"\n[[input_file]]\nname = \"data\"\npath = \"data.txt\"\n\
        [[lean_lib]]\nname = \"Extra\"\nneeds = [\"{extra_needs}\"]\n[[lean_lib]]\nname = \"Mid\"\nneeds = [\"Extra\"]\n\
        [[lean_exe]]\nname = \"tool\"\nroot = \"Tool\"\n[[lean_exe]]\nname = \"app\"\nroot = \"App\"\nneeds = [\"Mid\", \"tool\"]\n");
    let app = "import Lean\nrun_cmd do\n  unless (← System.FilePath.pathExists \".lake/build/bin/tool\") do throwError \"no tool yet\"\n\
        def main : IO Unit := do\n  IO.print (\"app: \" ++ (← IO.Process.run { cmd := \".lake/build/bin/tool\" }))\n";
    let run = |bin: &std::path::Path| {
        let name = bin.file_name().unwrap().to_str().unwrap().to_owned();
        let project = |dir: &str| {
            let dir = root.join(format!("{name}-{dir}"));
            fs::create_dir_all(&dir).unwrap();
            for (path, source) in [
                ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")), ("lakefile.toml", &config("data")), ("data.txt", "one\n"), ("Extra.lean", "def e := 1\n"),
                ("Mid.lean", "def m := 1\n"), ("Tool.lean", "def main : IO Unit := IO.println \"tool\"\n"), ("App.lean", app),
            ] { fs::write(dir.join(path), source).unwrap(); }
            dir
        };
        let command = |dir: &std::path::Path, args: &[&str]| {
            let mut command = Command::new(bin);
            command.args(args).current_dir(dir).env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false")
                .env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH").env_remove("LEAP_BUILD_CACHE");
            run_fixture_command(&mut command)
        };
        let text = |out: &std::process::Output| format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        let mut steps = Vec::new();
        let dir = project("build");
        for (step, path, source) in [
            ("clean", "data.txt", "one\n"), ("nothing", "data.txt", "one\n"), ("the file at the end of the chain", "data.txt", "two\n"),
            ("its library", "Extra.lean", "def e := 2\n"), ("the program", "Tool.lean", "def main : IO Unit := IO.println \"tool 2\"\n"),
        ] {
            fs::write(dir.join(path), source).unwrap();
            let out = command(&dir, &["build"]);
            let text = text(&out);
            assert!(out.status.success(), "{step}, {name}:\n{text}");
            // leap's launcher lists the modules built so far, so the tool's file, which `App` looks at, is another after the next build.
            if step == "clean" { assert!(command(&dir, &["build"]).status.success()); }
            let built: Vec<&str> = ["Extra", "Mid", "Tool", "App"].into_iter()
                .filter(|m| text.lines().any(|l| l.split_once("Built ").is_some_and(|(_, l)| l.split(' ').next() == Some(*m)))).collect();
            steps.push(format!("{step}: {built:?}"));
        }
        for verb in ["exe", "test"] {
            let dir = project(verb);
            let args: &[&str] = if verb == "exe" { &["exe", "app"] } else { &["test"] };
            for step in ["clean", "built", "no tool"] {
                if step == "built" { assert!(command(&dir, &["build"]).status.success(), "{verb}, {name}"); }
                if step == "no tool" { fs::remove_file(dir.join(".lake/build/bin/tool")).unwrap(); }
                let out = command(&dir, args);
                let text = text(&out);
                assert!(out.status.success(), "{verb}, {step}, {name}:\n{text}");
                let said: Vec<&str> = text.lines().filter(|l| l.starts_with("app: ")).collect();
                steps.push(format!("{verb}, {step}: {said:?}"));
            }
        }
        // Libraries of two dependencies, each with a program of its own package that it needs. The programs' roots have the same name.
        for targets in [&["RootA", "RootB"][..], &["Both"]] {
            let dir = project(targets[0]);
            let mut config = "name = \"p\"\n[[lean_lib]]\nname = \"RootA\"\n[[lean_lib]]\nname = \"RootB\"\n[[lean_lib]]\nname = \"Both\"\n".to_owned();
            for (package, lib) in [("a", "A"), ("b", "B")] {
                fs::create_dir(dir.join(package)).unwrap();
                config += &format!("[[require]]\nname = \"{package}\"\npath = \"{package}\"\n");
                for (path, source) in [
                    ("lakefile.toml", format!("name = \"{package}\"\n[[lean_lib]]\nname = \"{lib}\"\nneeds = [\"tool{lib}\"]\n[[lean_exe]]\nname = \"tool{lib}\"\nroot = \"Main\"\n")),
                    ("Main.lean", format!("def main : IO Unit := IO.println \"program {package}\"\n")),
                    (&format!("{lib}.lean"), format!("import Lean\nrun_cmd do\n  unless (← System.FilePath.pathExists \"{package}/.lake/build/bin/tool{lib}\") do throwError \"no tool yet\"\n")),
                ] { fs::write(dir.join(package).join(path), source).unwrap(); }
            }
            for (path, source) in [("lakefile.toml", &config[..]), ("RootA.lean", "import A\n"), ("RootB.lean", "import B\n"), ("Both.lean", "import A\nimport B\n")] {
                fs::write(dir.join(path), source).unwrap();
            }
            for target in targets {
                let out = command(&dir, &["build", target]);
                assert!(out.status.success(), "{name}, {target}:\n{}", text(&out));
            }
            // Each again, with Lake configured anew and the other's program gone too, though the last builds had both libraries.
            if targets.len() == 2 {
                for (target, package) in [("RootA", "a"), ("RootB", "b")] {
                    for (package, lib) in [("a", "A"), ("b", "B")] { fs::remove_file(dir.join(package).join(".lake/build/bin").join(format!("tool{lib}"))).unwrap(); }
                    let out = command(&dir, &["-R", "build", target]);
                    assert!(out.status.success(), "{name}, {target} again:\n{}", text(&out));
                    steps.push(format!("{target} again: {}", dir.join(package).join(".lake/build/bin").join(format!("tool{}", package.to_uppercase())).is_file()));
                    let out = command(&dir, &["build", "RootA", "RootB"]);
                    assert!(out.status.success(), "{name}, both after {target}:\n{}", text(&out));
                }
            }
            for (package, lib) in [("a", "A"), ("b", "B")] {
                let out = Command::new(dir.join(package).join(".lake/build/bin").join(format!("tool{lib}"))).current_dir(&dir).env("HOME", &leap_home).env("ELAN_HOME", &elan).output().unwrap();
                steps.push(format!("{targets:?}: {}", String::from_utf8_lossy(&out.stdout)));
            }
        }
        // `lake env lean` runs none of the project's jobs, so it builds nothing that a library needs, on a clean checkout and after a build
        // that could not build it.
        let dir = project("file");
        fs::write(dir.join("Tool.lean"), "def main : IO Unit := 1\n").unwrap();
        fs::write(dir.join("App.lean"), "def main : IO Unit := pure ()\n#eval 40 + 2\n").unwrap();
        for step in ["clean", "after a build"] {
            if step != "clean" { assert!(!command(&dir, &["build"]).status.success(), "{name}: a program that doesn't check"); }
            let out = command(&dir, &["env", "lean", "App.lean"]);
            steps.push(format!("a file, {step}: {:?} {} {}", out.status.code(), String::from_utf8_lossy(&out.stdout), dir.join(".lake/build/bin/tool").exists()));
        }
        let dir = project("cycle");
        fs::write(dir.join("lakefile.toml"), config("Mid")).unwrap();
        let out = command(&dir, &["build", "Mid"]);
        steps.push(format!("a cycle: {} {}", out.status.success(), text(&out).contains("build cycle detected")));
        steps
    };
    assert_eq!(run(&leap), run(&stock));
}

/// A module that imports `Caller` with `import all` makes a closure of a function of `Defs`, which it sees without its body. The
/// modules after it, in a build of 16 or more, import `Caller` with `meta import`, see the body and run it, as in stock.
#[test]
fn a_function_seen_without_its_body_has_it_in_later_modules() {
    use std::fs;
    let fixture = Project::temporary("exported-functions");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let mut files: Vec<(String, String)> = [
        ("Defs", "public structure Ident (α : Type) where\n  name : String\n  data : α\n  deriving DecidableEq\n\
            public instance instB {α : Type} [DecidableEq α] : BEq (Ident α) := ⟨fun a b => decide (a = b)⟩\n"),
        ("Caller", "public import Defs\npublic structure Env where\n  beq : BEq (Ident Nat)\n  size : Nat\n\
            @[noinline] public def mkEnv (n : Nat) : Env := ⟨instB, n⟩\n@[noinline] def test (e : Env) (a b : Ident Nat) : Bool := e.beq.beq a b\n\
            public def sizeIsTwo : Bool := (mkEnv 2).size == 2\npublic def same : Bool := test (mkEnv 1) ⟨\"a\", 1⟩ ⟨\"a\", 1⟩\n"),
        ("Makes", "import all Caller\ntheorem made : sizeIsTwo = true := by native_decide\n"),
        ("Runs0", "import Makes\nmeta import Caller\n#eval same\n"),
    ].map(|(name, text)| (name.to_owned(), format!("module\n{text}"))).into();
    files.extend((1..14).map(|i| (format!("Runs{i}"), format!("module\nimport Runs{}\nmeta import Caller\n#eval same\n", i - 1))));
    let config = files.iter().fold("name = \"p\"\ndefaultTargets = [\"Runs13\"]\n".to_owned(), |s, (name, _)| s + &format!("[[lean_lib]]\nname = \"{name}\"\n"));
    let evaluated = |bin: &std::path::Path| {
        let dir = root.join(bin.file_name().unwrap().to_str().unwrap().to_owned() + "-project");
        fs::create_dir(&dir).unwrap();
        fs::write(dir.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        fs::write(dir.join("lakefile.toml"), &config).unwrap();
        for (name, text) in &files { fs::write(dir.join(format!("{name}.lean")), text).unwrap(); }
        let mut command = Command::new(bin);
        command.arg("build").current_dir(&dir).env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false")
            .env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH").env_remove("LEAP_BUILD_CACHE");
        let out = run_fixture_command(&mut command);
        let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "{}:\n{text}", bin.display());
        text.lines().filter(|l| l.starts_with("info: Runs")).map(str::to_owned).collect::<Vec<_>>()
    };
    let (ours, stocks) = (evaluated(&leap), evaluated(&stock));
    assert_eq!(stocks.len(), 14, "{stocks:?}");
    assert_eq!(ours, stocks);
}

/// A shared library of C code that calls Lean, linked with Lean's own flags (`buildLeanSharedLib`): the modules of a precompiled
/// library that links it (`moreLinkLibs`) run its functions, as with stock.
#[test]
#[cfg(not(target_os = "macos"))]
fn a_shared_library_linked_with_leans_flags_is_loaded() {
    use std::fs;
    let fixture = Project::temporary("lean-shared-lib");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    const C: &str = "#include <lean/lean.h>\n\
        LEAN_EXPORT uint32_t c_size(uint32_t n, b_lean_obj_arg s) { return n + (uint32_t)lean_string_size(s); }\n\
        LEAN_EXPORT lean_obj_res c_text(uint32_t n) { return lean_mk_string(\"from C\"); }\n";
    let build = |name: &str, bin: &std::path::Path| {
        let dir = root.join(name);
        fs::create_dir(&dir).unwrap();
        for (file, text) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.lean", "import Lake\nopen Lake DSL System\npackage p\n\
                target c_o pkg : FilePath := do\n  let lean ← getLeanInstall\n  \
                  buildO (pkg.buildDir / \"c.o\") (← inputTextFile (pkg.dir / \"c.c\")) #[\"-I\", lean.includeDir.toString] #[\"-fPIC\"] \"cc\"\n\
                target c_shared pkg : Dynlib := do\n  \
                  buildLeanSharedLib \"c_shared\" (pkg.sharedLibDir / nameToSharedLib \"c_shared\") #[← c_o.fetch] #[]\n\
                lean_lib Calls where\n  precompileModules := true\n  moreLinkLibs := #[`@/c_shared]\n\
                @[default_target] lean_lib Runs\n"),
            ("c.c", C),
            ("Calls.lean", "@[extern \"c_size\"] opaque size (n : UInt32) (s : @& String) : UInt32\n\
                @[extern \"c_text\"] opaque text (n : UInt32) : String\n\
                def both (n : UInt32) : String := s!\"{size n \"abcd\"} {text n}\"\n"),
            ("Runs.lean", "import Calls\n#eval both 3\n"),
        ] { fs::write(dir.join(file), text).unwrap(); }
        let mut command = Command::new(bin);
        command.arg("build").current_dir(&dir).env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false")
            .env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH").env_remove("LEAP_BUILD_CACHE");
        let out = run_fixture_command(&mut command);
        (out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    };
    for (name, bin) in [("leap", &leap), ("stock", &stock)] {
        let (built, text) = build(name, bin);
        assert!(built && text.contains("info: Runs.lean:2:0: \"8 from C\""), "{name}:\n{text}");
    }
}

/// Opens files of a project in the editor's server: `bench/lsp`, the project, the files as JSON, whether their imports are built (`once`, `never`),
/// and the server's command. Prints each one's diagnostics by line, severity and text.
const EDITOR_DIAGNOSTICS: &str = r#"
import json, os, sys
from pathlib import Path
sys.path.insert(0, str(Path(sys.argv[1])))
from diff import LspClient
root = Path(sys.argv[2]).resolve()
files = json.loads(sys.argv[3])
client = LspClient(sys.argv[5:], root, {k: v for k, v in os.environ.items() if k != "LEAN_PATH"})
client.start()
try:
    client.initialize(root.as_uri())
    out = {}
    for file in files:
        uri = (root / file).as_uri()
        client.did_open(uri, (root / file).read_text(), 1, sys.argv[4])
        client.wait_for_diagnostics(uri, 1)
        out[file] = sorted([d["range"]["start"]["line"], d["severity"], d["message"].strip()] for d in client.diagnostics.get(uri))
    print(json.dumps(out, ensure_ascii=False))
finally:
    client.close()
"#;

/// The C libraries of a project are loaded for the modules that Lake names them to, in Lake's order: `dynlibs` of a library whose code is not
/// precompiled, `moreLinkLibs` and `moreLinkObjs` of a library that is, those of a library that it imports in another of its modules, and
/// `extern_lib`s, and an executable's `dynlibs`. The process's own functions come before them, but not before those that a library links itself. Each module's C functions, and
/// those that they call, are of its own libraries, in a build of them all, and after the C code changes.
#[test]
#[cfg(not(target_os = "macos"))]
fn a_modules_c_functions_are_of_the_libraries_that_lake_loads_for_it() {
    use std::fs;
    let fixture = Project::temporary("module-c-libraries");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let lakefile = "import Lake\nopen Lake DSL System\npackage p\nrequire dep from \"dep\"\n\
        def object (pkg : Package) (name : String) : FetchM (Job FilePath) := do\n  \
          buildO (pkg.buildDir / s!\"{name}.o\") (← inputTextFile (pkg.dir / s!\"{name}.c\")) #[] #[\"-fPIC\"] \"cc\"\n\
        def shared (pkg : Package) (name : String) : FetchM (Job Dynlib) := do\n  \
          buildSharedLib name (pkg.sharedLibDir / nameToSharedLib name) #[← object pkg name] #[] (linker := \"cc\")\n\
        target c1 pkg : Dynlib := shared pkg \"c1\"\ntarget c2 pkg : Dynlib := shared pkg \"c2\"\ntarget c3 pkg : Dynlib := shared pkg \"c3\"\n\
        target c4 pkg : FilePath := object pkg \"c4\"\ntarget c8 pkg : FilePath := object pkg \"c8\"\ntarget c9 pkg : FilePath := object pkg \"c9\"\n\
        target c5 pkg : FilePath := do buildStaticLib (pkg.buildDir / \"libc5.a\") #[← object pkg \"c5\"]\n\
        lean_lib Hidden where moreLinkLibs := #[`@/c1]\n\
        lean_lib A where\n  roots := #[`A.Focus, `A.Extra]\n  precompileModules := true\n  moreLinkLibs := #[`@/c2]\n\
        lean_lib B where\n  roots := #[`B.Focus, `B.Extra]\n  precompileModules := true\n\
        lean_lib Declares where\n  precompileModules := true\n  moreLinkLibs := #[`@/c2]\n\
        lean_lib Plain where moreLinkLibs := #[`@/c2]\n\
        lean_lib Whole where\n  precompileLibrary := true\n  moreLinkLibs := #[`@/c2]\n\
        lean_lib Object where\n  precompileModules := true\n  moreLinkObjs := #[c4]\n  moreLinkLibs := #[`@/c2]\n\
        lean_lib Archive where\n  precompileModules := true\n  moreLinkObjs := #[c5]\n\
        lean_lib Aside where moreLinkObjs := #[c5]\n\
        lean_lib C where\n  roots := #[`C.Focus, `C.Extra]\n  precompileModules := true\n\
        lean_lib Exports where precompileModules := true\nlean_lib Bridge where precompileModules := true\n\
        lean_lib Ordered where\n  precompileModules := true\n  moreLinkLibs := #[`@/c1, `@/c2]\n\
        lean_lib UsesA\nlean_lib UsesAOwn where dynlibs := #[`@/c3]\nlean_lib UsesB\n\
        lean_lib UsesPlain where precompileImports := true\nlean_lib UsesPlainOwn where dynlibs := #[`@/c3]\nlean_lib UsesWhole\n\
        lean_lib UsesObject where dynlibs := #[`@/c3]\nlean_lib UsesArchive\nlean_lib UsesDep\n\
        lean_lib UsesC\nlean_lib UsesExports\nlean_lib UsesBridge\nlean_lib UsesOrdered\n\
        lean_lib Object4 where moreLinkObjs := #[c4]\nlean_lib D where precompileModules := true\n\
        lean_lib UsesD where dynlibs := #[`@/Object4:shared, `@/c3]\n\
        lean_lib Object8 where moreLinkObjs := #[c8]\nlean_lib UsesNamed where dynlibs := #[`@/Object4:shared, `@/Object8:shared]\n\
        lean_lib Simple where moreLinkObjs := #[c4]\nlean_lib UsesSimple where dynlibs := #[`@/Simple:shared]\n\
        lean_lib Object9 where\n  moreLinkObjs := #[c9]\n\
        lean_lib E where\n  precompileModules := true\n  moreLinkLibs := #[`@/Object4:shared, `@/Object9:shared]\nlean_lib UsesE\n\
        target calls pkg : Dynlib := shared pkg \"calls\"\ntarget called1 pkg : Dynlib := shared pkg \"called1\"\ntarget called2 pkg : Dynlib := shared pkg \"called2\"\n\
        lean_lib F1 where\n  precompileModules := true\n  moreLinkLibs := #[`@/called1, `@/calls]\nlean_lib UsesF1\n\
        lean_lib F2 where\n  precompileModules := true\n  moreLinkLibs := #[`@/called2, `@/calls]\nlean_lib UsesF2\n\
        lean_lib Starts where\n  precompileModules := true\n  moreLinkLibs := #[`@/c2]\nlean_lib UsesStarts\nlean_lib UsesStartsOwn where dynlibs := #[`@/c3]\n\
        lean_exe program where\n  root := `Program\n  dynlibs := #[`@/c3]\n\
        lean_lib Links8 where moreLinkLibs := #[`@/c8s]\nlean_lib UsesThrough where dynlibs := #[`@/Links8:shared, `@/c3]\n\
        target c8s pkg : Dynlib := shared pkg \"c8\"\n\
        lean_lib Plug where moreLinkObjs := #[c4]\nlean_lib UsesPlug where plugins := #[`@/Plug:shared]\n\
        lean_lib Gives where\n  precompileLibrary := true\nlean_lib Wants where precompileModules := true\nlean_lib UsesGives\n\
        lean_lib Packed where moreLinkObjs := #[c5]\nlean_lib UsesPacked where dynlibs := #[`@/Packed:shared]\n";
    let code = |value: u32| format!("#include <stdint.h>\nuint32_t sample(uint32_t n) {{ return {value}; }}\nuint32_t toupper(uint32_t n) {{ return 77; }}\n");
    let externs = |name: &str| format!("@[extern \"sample\"] opaque {name}Sample (n : UInt32) : UInt32\n\
        @[extern \"toupper\"] opaque {name}Upper (n : UInt32) : UInt32\ndef {name}Both (n : UInt32) : UInt32 × UInt32 := ({name}Sample n, {name}Upper n)\n");
    let uses = |module: &str, name: &str| format!("import {module}\n#eval {name}Both 97\n");
    let users = ["UsesA", "UsesAOwn", "UsesB", "UsesPlain", "UsesPlainOwn", "UsesWhole", "UsesObject", "UsesArchive", "UsesDep", "UsesC", "UsesExports", "UsesBridge", "UsesOrdered", "UsesD", "UsesNamed", "UsesSimple", "UsesE", "UsesF1", "UsesF2",
        "UsesStarts", "UsesStartsOwn", "+Program", "UsesThrough", "UsesPlug", "UsesGives", "UsesPacked", "Declares"];
    let make = |name: &str| {
        let dir = root.join(name);
        for (path, text) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n").to_owned()), ("lakefile.lean", lakefile.to_owned()),
            ("c1.c", code(1)), ("c2.c", code(2)), ("c3.c", code(3)), ("c4.c", code(4)), ("c5.c", code(5)), ("c8.c", code(8)), ("c9.c", code(9)),
            ("Hidden.lean", "def hidden := 1\n".to_owned()),
            ("A/Focus.lean", externs("a")), ("A/Extra.lean", "import Hidden\ndef aExtra := hidden\n".to_owned()),
            ("B/Focus.lean", externs("b")), ("B/Extra.lean", "import Hidden\ndef bExtra := hidden\n".to_owned()),
            ("Declares.lean", externs("declares") + "#eval declaresBoth 97\n"), ("Plain.lean", externs("plain")), ("Whole.lean", externs("whole")), ("Object.lean", externs("object")), ("Archive.lean", externs("archive").replace("sample\"", "sam\\x70le\"")),
            ("Aside.lean", externs("aside")), ("C/Focus.lean", externs("c")), ("C/Extra.lean", "import Aside\ndef cExtra := asideBoth\n".to_owned()),
            ("Exports.lean", "@[export sample] def exportsSample (n : UInt32) : UInt32 := 9\ndef exportsBoth (n : UInt32) : UInt32 × UInt32 := (exportsSample n, n)\n".to_owned()),
            ("Bridge.lean", "import Exports\n".to_owned() + &externs("bridge")), ("Ordered.lean", externs("ordered")),
            ("UsesC.lean", uses("C.Focus", "c")), ("UsesExports.lean", uses("Exports", "exports")), ("UsesBridge.lean", uses("Bridge", "bridge")),
            ("UsesOrdered.lean", uses("Ordered", "ordered")),
            ("Object4.lean", "def object4 := 1\n".to_owned()), ("D.lean", externs("d")), ("UsesD.lean", uses("D", "d")),
            ("Object8.lean", "def object8 := 1\n".to_owned()), ("UsesNamed.lean", uses("D", "d")), ("Simple.lean", externs("simple")), ("UsesSimple.lean", uses("Simple", "simple")),
            ("Object9.lean", "def object9 := 1\n".to_owned()), ("E.lean", externs("e")), ("UsesE.lean", uses("E", "e")),
            // A library's C code that calls that of another, which two libraries have.
            ("calls.c", "#include <stdint.h>\nuint32_t called(void);\nuint32_t sample(uint32_t n) { return called(); }\n".to_owned()),
            ("called1.c", "#include <stdint.h>\nuint32_t called(void) { return 21; }\n".to_owned()), ("called2.c", "#include <stdint.h>\nuint32_t called(void) { return 22; }\n".to_owned()),
            ("F1.lean", externs("f")), ("F2.lean", externs("f")), ("UsesF1.lean", uses("F1", "f")), ("UsesF2.lean", uses("F2", "f")),
            // One that an initializer calls, before the importer's commands.
            ("Starts.lean", externs("starts") + "initialize started : UInt32 × UInt32 ← return startsBoth 97\n"),
            ("UsesStarts.lean", "import Starts\n#eval started\n".to_owned()), ("UsesStartsOwn.lean", "import Starts\n#eval started\n".to_owned()),
            // A library that is named doesn't bring what it links and doesn't use. A plugin's initializer calls the C code linked into it.
            ("Links8.lean", "def links8 := 1\n".to_owned()), ("UsesThrough.lean", uses("D", "d")),
            ("Plug.lean", externs("plug") + "initialize if (plugBoth 97).1 != 4 then throw (IO.userError s!\"plugin: {plugBoth 97}\")\n"),
            ("UsesPlug.lean", "\n#eval \"with the plugin\"\n".to_owned()),
            // An archive of a library that is named and not precompiled, for what its modules name.
            ("Packed.lean", externs("packed")), ("UsesPacked.lean", uses("Packed", "packed")),
            // A function that another library's Lean code exports.
            ("Gives.lean", "@[export gives] def given (n : UInt32) : UInt32 := 88\n".to_owned()),
            ("Wants.lean", "@[extern \"gives\"] opaque wanted (n : UInt32) : UInt32\ndef givenBoth (n : UInt32) : UInt32 × UInt32 := (wanted n, n)\n".to_owned()),
            ("UsesGives.lean", "import Gives import Wants\n#eval givenBoth 97\n".to_owned()),
            // The root of an executable, which has `dynlibs` of its own.
            ("Program.lean", uses("A.Focus", "a") + "def main : IO Unit := pure ()\n"),
            ("UsesA.lean", uses("A.Focus", "a")), ("UsesAOwn.lean", uses("A.Focus", "a")), ("UsesB.lean", uses("B.Focus", "b")),
            ("UsesPlain.lean", uses("Plain", "plain")), ("UsesPlainOwn.lean", uses("Plain", "plain")), ("UsesWhole.lean", uses("Whole", "whole")),
            ("UsesObject.lean", uses("Object", "object")), ("UsesArchive.lean", uses("Archive", "archive")), ("UsesDep.lean", uses("Dep", "dep")),
            ("dep/lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n").to_owned()),
            ("dep/lakefile.lean", "import Lake\nopen Lake DSL System\npackage dep\nlean_lib Dep where precompileModules := true\n\
                extern_lib c6 pkg := do\n  let o ← buildO (pkg.buildDir / \"c6.o\") (← inputTextFile (pkg.dir / \"c6.c\")) #[] #[\"-fPIC\"] \"cc\"\n  \
                buildStaticLib (pkg.staticLibDir / nameToStaticLib \"c6\") #[o]\n".to_owned()),
            ("dep/c6.c", code(6)), ("dep/Dep.lean", externs("dep")),
        ] {
            let path = dir.join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        }
        dir
    };
    // The first line of each evaluation, by module: some of them are errors, after which the build goes on.
    let build = |dir: &std::path::Path, bin: &std::path::Path, targets: &[&str]| {
        let mut command = Command::new(bin);
        command.arg("build").args(targets).current_dir(dir).env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LAKE_NO_CACHE", "1")
            .env("LAKE_ARTIFACT_CACHE", "false").env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH").env_remove("LEAP_BUILD_CACHE");
        let out = run_fixture_command(&mut command);
        let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        let mut lines: Vec<String> = text.lines().filter(|l| [":2:0: ", ":4:0: "].iter().any(|at| l.contains(at))).map(str::to_owned).collect();
        lines.sort();
        (lines, text)
    };
    let (ours, stocks) = (make("leap"), make("stock"));
    let backwards: Vec<&str> = users.iter().rev().copied().collect();
    let (ours_back, _) = build(&make("leap-backwards"), &leap, &backwards);
    let ((first, text), (stock_first, stock_text)) = (build(&ours, &leap, &users), build(&stocks, &stock, &users));
    assert_eq!(stock_first.len(), users.len(), "{stock_text}");
    for (module, value) in [("UsesA", "(1, 65)"), ("UsesAOwn", "(3, 65)"), ("UsesB", "(1, 65)"), ("UsesPlain", "(2, 65)"), ("UsesWhole", "(2, 65)"),
        ("UsesObject", "(4, 77)"), ("UsesArchive", "(5, 77)"), ("UsesDep", "(6, 65)"), ("UsesC", "(5, 65)"),
        ("UsesExports", "(9, 97)"), ("UsesBridge", "(9, 65)"), ("UsesOrdered", "(1, 65)"), ("UsesD", "(4, 65)"), ("UsesNamed", "(4, 65)"), ("UsesSimple", "(4, 77)"), ("UsesE", "(4, 65)"),
        ("UsesF1", "(21, 65)"), ("UsesF2", "(22, 65)"), ("UsesStarts", "(2, 65)"), ("UsesStartsOwn", "(3, 65)"), ("Program", "(3, 65)"), ("UsesThrough", "(3, 65)"), ("UsesPlug", "\"with the plugin\""), ("UsesGives", "(88, 97)"), ("UsesPacked", "(5, 77)")] {
        assert!(stock_first.contains(&format!("info: {module}.lean:2:0: {value}")), "{module}: {stock_text}");
    }
    assert_eq!(first, stock_first, "{text}");
    assert_eq!(ours_back, stock_first);
    // A file of no library, as `lake lean` checks it.
    let lean = |dir: &std::path::Path, bin: &std::path::Path, module: &str, name: &str| {
        fs::write(dir.join("scratch.lean"), uses(module, name)).unwrap();
        let mut command = Command::new(bin);
        command.args(["lean", "scratch.lean"]).current_dir(dir).env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LAKE_NO_CACHE", "1")
            .env("LAKE_ARTIFACT_CACHE", "false").env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH").env_remove("LEAP_BUILD_CACHE");
        let out = run_fixture_command(&mut command);
        let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        // `lean` prints an evaluation's value alone, and an error with its position.
        (text.lines().find_map(|l| if l.starts_with('(') { Some(l.to_owned()) } else { l.find(":2:0: ").map(|at| l[at..].to_owned()) }), text)
    };
    for (module, name, value) in [("A.Focus", "a", Some("(1, 65)")), ("Whole", "whole", Some("(2, 65)")), ("Plain", "plain", None)] {
        let ((line, text), (stock_line, stock_text)) = (lean(&ours, &leap, module, name), lean(&stocks, &stock, module, name));
        let stock_line = stock_line.unwrap_or_else(|| panic!("{module}: {stock_text}"));
        assert!(value.map_or(stock_line.contains("native implementation"), |value| stock_line.contains(value)), "{module}: {stock_text}");
        assert_eq!(line.as_deref(), Some(stock_line.as_str()), "{module}: {text}");
    }
    // A file that is opened in the editor before anything is built: what is loaded for it alone is built too.
    let edited = ["UsesAOwn.lean", "UsesWhole.lean", "Program.lean", "UsesPacked.lean"];
    let shown = |name: &str, bin: &std::path::Path| {
        let out = run_fixture_command(Command::new("python3").args(["-c", EDITOR_DIAGNOSTICS, concat!(env!("CARGO_MANIFEST_DIR"), "/../bench/lsp")]).arg(make(name))
            .arg(serde_json::to_string(&edited).unwrap()).arg("once").arg(bin).arg("serve").env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LAKE_NO_CACHE", "1")
            .env("LAKE_ARTIFACT_CACHE", "false").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH").env_remove("LEAP_BUILD_CACHE"));
        assert!(out.status.success(), "{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        serde_json::from_slice::<serde_json::Value>(&out.stdout).unwrap()
    };
    let (in_ours, in_stocks) = (shown("leap-editor", &leap), shown("stock-editor", &stock));
    assert_eq!(in_stocks, serde_json::json!({ "UsesAOwn.lean": [[1, 3, "(3, 65)"]], "UsesWhole.lean": [[1, 3, "(2, 65)"]], "Program.lean": [[1, 3, "(3, 65)"]], "UsesPacked.lean": [[1, 3, "(5, 77)"]] }));
    assert_eq!(in_ours, in_stocks);
    // `setup-file` names them for a file without imports, and doesn't build them when it mustn't.
    let bare = make("leap-setup");
    fs::write(bare.join("Program.lean"), "def main : IO Unit := pure ()\n").unwrap();
    let setup = |more: &[&str]| run_fixture_command(Command::new(&leap).args(["setup-file", "Program.lean"]).args(more).current_dir(&bare).env("HOME", &leap_home)
        .env("ELAN_HOME", &elan).env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH").env_remove("LEAP_BUILD_CACHE"));
    assert_eq!(setup(&["--no-build"]).status.code(), Some(3));
    // Nor where another library is built, and it finds them once they are.
    build(&bare, &leap, &["D"]);
    assert_eq!(setup(&["--no-build"]).status.code(), Some(3));
    for more in [&[][..], &["--no-build"]] {
        let out = setup(more);
        let named: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| panic!("{more:?}: {e}: {}", String::from_utf8_lossy(&out.stderr)));
        assert!(named["dynlibs"].as_array().is_some_and(|d| d.len() == 1 && d[0].as_str().is_some_and(|f| f.ends_with("/libc3.so"))), "{more:?}: {named}");
    }
    // Lake takes a result for up to date as long as the library that links the C code is the same file: stock builds all anew.
    let again = |change: &dyn Fn(&std::path::Path), lines: &[&str]| {
        for dir in [&ours, &stocks] { change(dir); }
        for built in [".lake/build", "dep/.lake/build"] { let _ = fs::remove_dir_all(stocks.join(built)); }
        let ((ours, text), (stocks, stock_text)) = (build(&ours, &leap, &users), build(&stocks, &stock, &users));
        for line in lines { assert!(stocks.contains(&format!("info: {line}")), "{line} {stock_text}"); }
        assert_eq!(ours, stocks, "{text}");
    };
    // The order alone, of libraries of C code and of Lean code: every file stays as it is.
    let swapped = lakefile.replace("#[`@/c1, `@/c2]", "#[`@/c2, `@/c1]").replace("#[`@/Object4:shared, `@/Object8:shared]", "#[`@/Object8:shared, `@/Object4:shared]")
        // By a name that isn't its root's, a library is no plugin, and comes before those that are.
        .replace("moreLinkObjs := #[c9]\n", "moreLinkObjs := #[c9]\n  libName := \"other9\"\n");
    again(&|dir| fs::write(dir.join("lakefile.lean"), &swapped).unwrap(), &["UsesOrdered.lean:2:0: (2, 65)", "UsesNamed.lean:2:0: (8, 65)", "UsesE.lean:2:0: (9, 65)"]);
    again(&|dir| for (file, value) in [("c1.c", 11), ("c3.c", 13), ("c4.c", 14), ("c5.c", 15), ("dep/c6.c", 16)] {
        fs::write(dir.join(file), code(value)).unwrap();
    }, &["UsesB.lean:2:0: (11, 65)", "UsesSimple.lean:2:0: (14, 77)"]);
}

/// `lake env lean [--run] FILE` runs no job of a built project, whoever built it, though a library there needs a target and links C
/// code: leap runs that code as it was linked last, and where it never linked it, calling it is an error, as with stock's `lean`.
#[test]
fn lean_runs_no_job_of_a_built_project() {
    use std::fs;
    let fixture = Project::temporary("lean-built-jobs");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let lakefile = |package: &str, library: &str, more: &str, option: bool, build: &str| format!("import Lake\nopen Lake DSL\n\
        package {package} where\n  buildDir := \"{build}\"\n  extraDepTargets := #[`{library}Extra]\n  leanOptions := #[⟨`pp.unicode.fun, {option}⟩]\n{more}\
        target {library}Extra pkg : Unit := do\n  IO.FS.writeFile (pkg.dir / \"ran-extra\") \"\"\n  return pure ()\n\
        target {library}Gen pkg : Unit := do\n  IO.FS.writeFile (pkg.dir / \"ran-needs\") \"\"\n  return pure ()\n\
        target {library}Obj pkg : System.FilePath := do\n  IO.FS.writeFile (pkg.dir / \"ran-native\") \"\"\n  \
          buildO (pkg.buildDir / \"c.o\") (← inputTextFile (pkg.dir / \"c.c\")) #[] #[\"-fPIC\"] \"cc\"\n\
        @[default_target]\nlean_lib {library} where\n  needs := #[{library}Gen]\n  precompileModules := true\n  moreLinkObjs := #[{library}Obj]\n");
    let own = |option: bool, build: &str| lakefile("p", "Root", "require dep from \"..\"/\"dep\"\n", option, build);
    let make = |name: &str| {
        let dir = root.join(name);
        for (path, source) in [
            ("p/lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n").to_owned()),
            ("p/lakefile.lean", own(false, ".lake/build")),
            ("p/c.c", "#include <stdint.h>\nuint32_t root_c(uint32_t n) { return n + 1; }\n".to_owned()),
            ("p/Root.lean", "import Root.Sub\nimport Root.Option\n@[extern \"root_c\"] opaque rootC (n : UInt32) : UInt32\n".to_owned()),
            ("p/Root/Sub.lean", "import Far\ndef answer : Nat := 40 + far\n".to_owned()),
            ("p/Root/Option.lean", "import Lean\nelab \"fun_option\" : term => return Lean.toExpr (Lean.pp.unicode.fun.get (← Lean.getOptions))\n\
                def setting : Bool := fun_option\n".to_owned()),
            ("p/Local.lean", "import Root\n#eval answer\n#eval setting\ndef main : IO Unit := IO.println s!\"main {answer}\"\n".to_owned()),
            ("p/Native.lean", "import Root\n#eval rootC 6\n#eval farC 1\n".to_owned()),
            ("dep/lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n").to_owned()),
            ("dep/lakefile.lean", lakefile("dep", "Far", "", false, ".lake/build")),
            ("dep/c.c", "#include <stdint.h>\nuint32_t far_c(uint32_t n) { return n + 2; }\n".to_owned()),
            ("dep/Far.lean", "def far := 2\n@[extern \"far_c\"] opaque farC (n : UInt32) : UInt32\n".to_owned()),
        ] {
            let path = dir.join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, source).unwrap();
        }
        dir
    };
    let run = |dir: &std::path::Path, bin: &std::path::Path, args: &[&str]| {
        let mut command = Command::new(bin);
        command.env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache()).current_dir(dir.join("p")).args(args)
            .env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false").env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        let output = run_fixture_command(&mut command);
        (output.status.code(), String::from_utf8_lossy(&output.stdout).into_owned(), String::from_utf8_lossy(&output.stderr).into_owned())
    };
    let ran = |dir: &std::path::Path| -> Vec<String> {
        let mut ran = Vec::new();
        for package in ["p", "dep"] {
            for job in ["ran-extra", "ran-needs", "ran-native"] {
                if fs::remove_file(dir.join(package).join(job)).is_ok() { ran.push(format!("{package}/{job}")); }
            }
        }
        ran
    };
    // What the two files print, the one also run: with no job, and no file of the project changed. Of an error in calling C code its
    // place alone.
    let prints = |dir: &std::path::Path, bin: &std::path::Path| {
        ran(dir);
        let before = project_files(dir);
        let mut got = Vec::new();
        for args in [&["env", "lean", "Local.lean"][..], &["env", "lean", "--run", "Local.lean"], &["env", "lean", "Local.lean"],
            &["env", "lean", "Native.lean"], &["env", "lean", "Native.lean"]]
        {
            let (code, out, err) = run(dir, bin, args);
            let out = if code == Some(0) { out } else {
                out.lines().filter_map(|l| l.split_once(" error: ")).map(|(place, _)| format!("{place}\n")).collect()
            };
            got.push((code, out, err));
        }
        assert_eq!(ran(dir), Vec::<String>::new(), "{got:#?}");
        let after = project_files(dir);
        let changed: Vec<_> = before.keys().chain(after.keys()).filter(|path| before.get(*path) != after.get(*path)).collect();
        assert!(changed.is_empty(), "{} changed {changed:?}: {got:#?}", bin.display());
        got
    };
    let expect = |checked: &str, ran: &str, native: &str| {
        [checked, ran, checked, native, native].map(|out| (Some(0), out.to_owned(), String::new())).to_vec()
    };
    let build = |dir: &std::path::Path, bin: &std::path::Path, args: &[&str]| {
        let (code, out, err) = run(dir, bin, args);
        assert_eq!(code, Some(0), "{args:?}\n{out}\n{err}");
    };

    let ours = make("leap");
    build(&ours, &leap, &["build"]);
    assert_eq!(ran(&ours).len(), 6);
    assert_eq!(prints(&ours, &leap), expect("42\nfalse\n", "42\nfalse\nmain 42\n", "7\n3\n"));
    // Nor when the command reads the configuration anew.
    let (code, out, err) = run(&ours, &leap, &["-R", "env", "lean", "Native.lean"]);
    assert!(code == Some(0) && out == "7\n3\n" && ran(&ours).is_empty(), "{code:?}\n{out}\n{err}");
    // The C code runs as it was linked until a build links it again.
    fs::write(ours.join("p/c.c"), "#include <stdint.h>\nuint32_t root_c(uint32_t n) { return n + 2; }\n").unwrap();
    assert_eq!(prints(&ours, &leap), expect("42\nfalse\n", "42\nfalse\nmain 42\n", "7\n3\n"));
    fs::write(ours.join("p/Root/Sub.lean"), "import Far\ndef answer : Nat := 41 + far\n").unwrap();
    // Checking a file builds an import again whose source has changed; running it takes the last build, as stock's `lean` does.
    assert_eq!(prints(&ours, &leap), expect("43\nfalse\n", "42\nfalse\nmain 42\n", "7\n3\n"));
    build(&ours, &leap, &["lean", "Native.lean"]);
    assert_eq!(prints(&ours, &leap), expect("43\nfalse\n", "43\nfalse\nmain 43\n", "8\n3\n"));

    let theirs = make("stock");
    build(&theirs, &stock, &["build"]);
    let expected = prints(&theirs, &stock);
    assert_eq!(expected[4], (Some(1), "Native.lean:2:0:\nNative.lean:3:0:\n".to_owned(), String::new()));
    assert_eq!(prints(&theirs, &leap), expected);
    // Stock's `lean` reads the `.olean` files that are there, whatever the configuration says since, and so does leap. Its own
    // builds take none of them.
    let configure = |build_dir: &str| {
        fs::write(theirs.join("p/lakefile.lean"), own(true, build_dir)).unwrap();
        // Lake keeps what it made of a configuration in the project.
        build(&theirs, &stock, &["env", "true"]);
    };
    configure(".lake/build");
    assert_eq!(prints(&theirs, &stock), expected);
    assert_eq!(prints(&theirs, &leap), expected);
    // It is the files on Lean's path that both read, also when the configuration names another directory, and another again.
    configure("other-build");
    build(&theirs, &stock, &["build"]);
    let other = prints(&theirs, &stock);
    assert_eq!(other[1].1, "42\ntrue\nmain 42\n");
    assert_eq!(prints(&theirs, &leap), other);
    configure(".lake/build");
    assert_eq!(prints(&theirs, &leap), expected);
    configure("other-build");
    assert_eq!(prints(&theirs, &leap), other);
    // And what stock has built since.
    fs::write(theirs.join("p/Root/Sub.lean"), "import Far\ndef answer : Nat := 41 + far\n").unwrap();
    build(&theirs, &stock, &["build"]);
    let rebuilt = prints(&theirs, &stock);
    assert_eq!(rebuilt[1].1, "43\ntrue\nmain 43\n");
    assert_eq!(prints(&theirs, &leap), rebuilt);
    build(&theirs, &leap, &["build"]);
    assert_eq!(prints(&theirs, &leap), expect("43\ntrue\n", "43\ntrue\nmain 43\n", "7\n3\n"));
}

/// A script that imports one library leap built and another that stock alone built runs the builds that are there, as with stock's
/// `lean`: also when the first one's source has changed since or is not there, and when stock has built what both import again.
#[test]
fn lean_runs_a_script_over_builds_of_leap_and_stock() {
    use std::fs;
    let fixture = Project::temporary("lean-mixed-builds");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let dir = root.join("p");
    fs::create_dir(&dir).unwrap();
    let write = |path: &str, text: &str| fs::write(dir.join(path), text).unwrap();
    write("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n"));
    write("lakefile.toml", "name = \"p\"\ndefaultTargets = [\"First\", \"Second\"]\n[[lean_lib]]\nname = \"First\"\n[[lean_lib]]\nname = \"Second\"\n[[lean_lib]]\nname = \"Common\"\n[[lean_lib]]\nname = \"More\"\n");
    write("Common.lean", "def common := 100\n");
    write("First.lean", "import Common\ndef first := common + 1\n");
    write("Second.lean", "import Common\ndef second := common + 2\n");
    write("Script.lean", "import First\nimport Second\ndef main : IO Unit := IO.println s!\"{first} {second}\"\n");
    let run = |bin: &std::path::Path, args: &[&str]| {
        let mut command = Command::new(bin);
        command.env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache()).current_dir(&dir).args(args)
            .env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false").env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        let output = run_fixture_command(&mut command);
        (output.status.code(), String::from_utf8_lossy(&output.stdout).into_owned(), String::from_utf8_lossy(&output.stderr).into_owned())
    };
    let build = |bin: &std::path::Path, args: &[&str]| {
        let (code, out, err) = run(bin, args);
        assert_eq!(code, Some(0), "{args:?}\n{out}\n{err}");
    };
    let prints = |text: &str| {
        for bin in [&stock, &leap, &leap] {
            assert_eq!(run(bin, &["env", "lean", "--run", "Script.lean"]), (Some(0), text.to_owned(), String::new()), "{}", bin.display());
        }
    };
    build(&stock, &["build"]);
    build(&leap, &["--no-olean", "build", "First"]);
    prints("101 102\n");
    write("First.lean", "import Common\ndef first := common + 10\n");
    prints("101 102\n");
    let (source, aside) = (dir.join("First.lean"), dir.join("First.txt"));
    fs::rename(&source, &aside).unwrap();
    prints("101 102\n");
    fs::rename(&aside, &source).unwrap();
    write("Common.lean", "def common := 200\n");
    build(&stock, &["build"]);
    prints("210 202\n");
    // A library that leap never built for the project: stock's build runs until stock builds it again, also when leap has checked a
    // file over the new source in between.
    write("Script.lean", "import Second\ndef main : IO Unit := IO.println s!\"{second}\"\n");
    prints("202\n");
    write("Second.lean", "import Common\ndef second := common + 3\n");
    prints("202\n");
    build(&leap, &["env", "lean", "Script.lean"]);
    prints("202\n");
    build(&stock, &["build"]);
    prints("203\n");
    // Nor do its imports by now matter, or whether its source is still there.
    write("Second.lean", "def second := 99\n");
    prints("203\n");
    // Commands that go by the source do not take that plan of it: `lake lean` checks the library's file as it is now.
    for bin in [&stock, &leap] {
        write("Second.lean", "#check common\ndef second := 99\n");
        if bin == &leap { prints("203\n"); }
        let (code, out, err) = run(bin, &["lean", "Second.lean"]);
        assert!(code == Some(1) && format!("{out}{err}").contains("Second.lean:1:7: error"), "{}: {code:?}\n{out}\n{err}", bin.display());
    }
    write("More.lean", "def more := 1\n");
    write("Second.lean", "import Common\nimport More\ndef second := common + more\n");
    prints("203\n");
    let (source, aside) = (dir.join("Second.lean"), dir.join("Second.txt"));
    fs::rename(&source, &aside).unwrap();
    prints("203\n");
    prints("203\n");
    // Nor for a file that is only checked, twice.
    write("Check.lean", "import Second\n#eval second\n");
    for bin in [&stock, &leap, &leap] {
        assert_eq!(run(bin, &["env", "lean", "Check.lean"]), (Some(0), "203\n".to_owned(), String::new()), "{}", bin.display());
    }
    // Also when an import of it has been edited, which leap builds again.
    write("Common.lean", "def common := 200\ndef another := 1\n");
    for bin in [&stock, &leap] {
        assert_eq!(run(bin, &["env", "lean", "Check.lean"]), (Some(0), "203\n".to_owned(), String::new()), "{}", bin.display());
    }
    write("Common.lean", "def common := 200\n");
    fs::rename(&aside, &source).unwrap();
    write("Second.lean", "import Common\ndef second := common + 4\n");
    build(&stock, &["build"]);
    prints("204\n");
    // A plan from before stock built the library does not outlast that build, which is of another source than the one there.
    let late = "import Common\ndef late := common + 4\n";
    write("lakefile.toml", &(fs::read_to_string(dir.join("lakefile.toml")).unwrap() + "[[lean_lib]]\nname = \"Late\"\n"));
    write("Late.lean", late);
    write("LateScript.lean", "import Late\ndef main : IO Unit := IO.println late\n");
    let runs_late = |bin: &std::path::Path| run(bin, &["env", "lean", "--run", "LateScript.lean"]);
    for bin in [&stock, &leap] { assert_eq!(runs_late(bin).0, Some(1), "{}", bin.display()); }
    write("Late.lean", "import More\ndef late := more + 40\n");
    build(&stock, &["build", "Late"]);
    write("Late.lean", late);
    let prints_late = |when: &str| for bin in [&stock, &leap, &leap] {
        assert_eq!(runs_late(bin), (Some(0), "41\n".to_owned(), String::new()), "{} {when}", bin.display());
    };
    prints_late("over a build of another source");
    // Nor does a run over a file that is not whole leave anything behind, which is an error, as the source is another one by now.
    write("Late.lean", "import More\ndef late := more + 50\n");
    let olean = dir.join(".lake/build/lib/lean/Late.olean");
    let whole = fs::read(&olean).unwrap();
    fs::write(&olean, &whole[..1024]).unwrap();
    for bin in [&stock, &leap] {
        let (code, out, err) = runs_late(bin);
        assert!(code != Some(0) && !out.contains("51"), "{}: {code:?}\n{out}\n{err}", bin.display());
    }
    fs::write(&olean, &whole).unwrap();
    prints_late("over a file made whole");
    // A trace without a source, as of a fetched build, leaves open which it was, also when leap has built the source there is.
    build(&leap, &["env", "lean", "LateScript.lean"]);
    let trace = olean.with_extension("trace");
    let mut fetched: serde_json::Value = serde_json::from_slice(&fs::read(&trace).unwrap()).unwrap();
    fetched["synthetic"] = true.into();
    for part in ["inputs", "log"] { fetched[part] = serde_json::json!([]); }
    fs::write(&trace, serde_json::to_vec(&fetched).unwrap()).unwrap();
    prints_late("over a fetched build");
    // Scripts over different libraries of stock's build, run side by side.
    let scripts: Vec<_> = (0..4).map(|k| {
        write(&format!("Side{k}.lean"), &format!("def side{k} := {k}\n"));
        write(&format!("Script{k}.lean"), &format!("import Side{k}\ndef main : IO Unit := IO.println s!\"side {{side{k}}}\"\n"));
        format!("[[lean_lib]]\nname = \"Side{k}\"\n")
    }).collect();
    write("lakefile.toml", &(fs::read_to_string(dir.join("lakefile.toml")).unwrap() + &scripts.concat()));
    build(&stock, &["build", "Side0", "Side1", "Side2", "Side3"]);
    for _ in 0..3 {
        std::thread::scope(|scope| for k in 0..4 {
            let (run, leap) = (&run, &leap);
            scope.spawn(move || {
                let got = run(leap, &["env", "lean", "--run", &format!("Script{k}.lean")]);
                assert_eq!(got, (Some(0), format!("side {k}\n"), String::new()));
            });
        });
    }
    let left: Vec<_> = fs::read_dir(dir.join(".lake/leap")).unwrap().map(|e| e.unwrap().file_name().into_string().unwrap())
        .filter(|name| name.starts_with("build-")).collect();
    assert!(left.is_empty(), "{left:?}");
}

/// A file is checked and run over the builds of its imports though a source of these is gone: that of an import, or of what one
/// imports, for a script and for a file of the library.
#[test]
fn lean_checks_a_file_over_builds_without_their_sources() {
    use std::fs;
    let fixture = Project::temporary("lean-gone-sources");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let check = "#eval value\ndef main : IO Unit := IO.println s!\"main {value}\"\n";
    let package = "name = \"p\"\ndefaultTargets = [\"Lib\"]\n[[lean_lib]]\nname = \"Lib\"\n";
    for name in ["stock", "leap"] {
        let dep = root.join(format!("{name}-dep"));
        fs::create_dir(&dep).unwrap();
        for (path, text) in [("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")), ("lakefile.toml", "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n"), ("Dep.lean", "def dep := 4\n")] {
            fs::write(dep.join(path), text).unwrap();
        }
        for (path, source) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.toml", &format!("{package}[[require]]\nname = \"dep\"\npath = \"../{name}-dep\"\n")),
            ("Direct.lean", "import Dep\n#eval dep\ndef main : IO Unit := IO.println s!\"main {dep}\"\n"),
            ("Lib.lean", "import Lib.Sub\nimport Lib.Name\ndef value := sub + 1\n"),
            ("Lib/Name.lean", "import Lib.Sub\nimport Dep\nimport Lean\nrun_cmd Lean.logInfo m!\"{← Lean.getMainModule}\"\n"),
            ("Lib/Sub.lean", "def sub := 4\n"),
            ("Script.lean", &format!("import Lib\n{check}")),
            ("Lib/User.lean", &format!("import Lib\n{check}")),
        ] {
            let path = root.join(name).join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, source).unwrap();
        }
    }
    let run = |name: &str, bin: &std::path::Path, args: &[&str]| {
        let mut command = Command::new(bin);
        command.env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache()).current_dir(root.join(name)).args(args)
            .env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false").env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        let output = run_fixture_command(&mut command);
        (output.status.code(), String::from_utf8_lossy(&output.stdout).into_owned(), String::from_utf8_lossy(&output.stderr).into_owned())
    };
    for (name, bin) in [("stock", &stock), ("leap", &leap)] {
        let (code, out, err) = run(name, &stock, &["update"]);
        assert_eq!(code, Some(0), "{out}\n{err}");
        let (code, out, err) = run(name, bin, &["build"]);
        assert_eq!(code, Some(0), "{out}\n{err}");
    }
    for gone in [None, Some("Lib/Sub.lean"), Some("Lib.lean")] {
        if let Some(gone) = gone {
            for name in ["stock", "leap"] { fs::rename(root.join(name).join(gone), root.join(name).join(gone).with_extension("txt")).unwrap(); }
        }
        for file in ["Script.lean", "Lib/User.lean"] {
            for (args, text) in [(&["env", "lean", file][..], "5\n"), (&["env", "lean", "--run", file], "5\nmain 5\n")] {
                for (name, bin) in [("stock", &stock), ("leap", &leap)] {
                    assert_eq!(run(name, bin, args), (Some(0), text.to_owned(), String::new()), "{name} without {gone:?}: {args:?}");
                }
            }
        }
        // A file of the library that has a build itself keeps its name.
        for (name, bin) in [("stock", &stock), ("leap", &leap)] {
            assert_eq!(run(name, bin, &["env", "lean", "Lib/Name.lean"]), (Some(0), "Lib.Name\n".to_owned(), String::new()), "{name} without {gone:?}");
            assert_eq!(run(name, bin, &["env", "lean", "Direct.lean"]), (Some(0), "4\n".to_owned(), String::new()), "{name} without {gone:?}");
        }
    }
    // The builds of a package that the workspace has no more are not there for it, whether another one takes its name and has a library
    // of the same name or none does. Those of a library that a package has no more are.
    for name in ["stock", "leap"] {
        let other = root.join(format!("{name}-other"));
        fs::create_dir(&other).unwrap();
        for file in ["lean-toolchain", "lakefile.toml"] { fs::copy(root.join(format!("{name}-dep")).join(file), other.join(file)).unwrap(); }
    }
    let unbuilt_library = "name = \"p\"\n[[lean_lib]]\nname = \"Unbuilt\"\n";
    let require = |name: &str, dir: &str| format!("[[require]]\nname = \"dep\"\npath = \"../{name}-{dir}\"\n");
    for (config, dependency) in [(package, Some("other")), (package, None), (unbuilt_library, Some("dep"))] {
        let mut said = Vec::new();
        for (name, bin) in [("stock", &stock), ("leap", &leap)] {
            let text = format!("{config}{}", dependency.map(|dir| require(name, dir)).unwrap_or_default());
            fs::write(root.join(name).join("lakefile.toml"), text).unwrap();
            let (code, out, err) = run(name, &stock, &["update"]);
            assert_eq!(code, Some(0), "{out}\n{err}");
            let there = dependency == Some("dep");
            for args in [&["env", "lean", "Direct.lean"][..], &["env", "lean", "Script.lean"], &["env", "lean", "--run", "Script.lean"]] {
                let (code, out, _) = run(name, bin, args);
                assert_eq!(code, Some(i32::from(!there)), "{name}, {dependency:?}: {out}");
                said.push((name, out.lines().next().unwrap_or_default().to_owned()));
            }
        }
        let of = |name: &str| said.iter().filter(|(n, _)| *n == name).map(|(_, line)| line.as_str()).collect::<Vec<_>>();
        assert_eq!(of("stock"), of("leap"), "{config}, {dependency:?}");
    }
    // Stock's build of a package that takes the name is the one that is run, though leap has one of the package before, and its places
    // may be lost.
    for (name, bin) in [("stock", &stock), ("leap", &leap)] {
        let built = root.join(format!("{name}-other"));
        fs::write(built.join("Dep.lean"), "def dep := 99\n").unwrap();
        let (code, out, err) = run(&format!("{name}-other"), &stock, &["build", "Dep"]);
        assert_eq!(code, Some(0), "{out}\n{err}");
        fs::remove_file(built.join("Dep.lean")).unwrap();
        fs::write(root.join(name).join("lakefile.toml"), format!("{package}{}", require(name, "other"))).unwrap();
        let (code, out, err) = run(name, &stock, &["update"]);
        assert_eq!(code, Some(0), "{out}\n{err}");
        for lost in [false, true] {
            if lost && name == "leap" { for file in ["places.bin", "base-places.bin"] { fs::remove_file(root.join("leap/.lake/leap/set").join(file)).unwrap(); } }
            for (args, text) in [(&["env", "lean", "Direct.lean"][..], "99\n"), (&["env", "lean", "--run", "Direct.lean"], "99\nmain 99\n")] {
                assert_eq!(run(name, bin, args), (Some(0), text.to_owned(), String::new()), "{name}, places lost {lost}: {args:?}");
            }
        }
    }
}

/// A file is checked and run over the last build of its imports, whether leap or stock made it, also when a source is gone.
#[test]
fn lean_checks_a_file_over_the_last_build() {
    use std::fs;
    let fixture = Project::temporary("lean-last-build");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let dir = root.join("p");
    fs::create_dir(&dir).unwrap();
    for (path, text) in [("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")), ("lakefile.toml", "name = \"p\"\ndefaultTargets = [\"Lib\"]\n[[lean_lib]]\nname = \"Lib\"\n"),
        ("Lib.lean", "import Lib.Sub\ndef value := sub\n"), ("Script.lean", "import Lib\n#eval value\ndef main : IO Unit := IO.println s!\"main {value}\"\n")] {
        fs::write(dir.join(path), text).unwrap();
    }
    fs::create_dir(dir.join("Lib")).unwrap();
    let run = |bin: &std::path::Path, args: &[&str]| {
        let mut command = Command::new(bin);
        command.env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache()).current_dir(&dir).args(args)
            .env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false").env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        let output = run_fixture_command(&mut command);
        (output.status.code(), String::from_utf8_lossy(&output.stdout).into_owned(), String::from_utf8_lossy(&output.stderr).into_owned())
    };
    for (value, last) in [(1, &leap), (2, &stock), (3, &leap), (3, &stock), (2, &leap)] {
        let source = dir.join("Lib/Sub.lean");
        fs::write(&source, format!("def sub := {value}\n")).unwrap();
        let (code, out, err) = run(last, &["build"]);
        assert_eq!(code, Some(0), "{out}\n{err}");
        for gone in [false, true] {
            if gone { fs::remove_file(&source).unwrap(); }
            for (args, text) in [(&["env", "lean", "Script.lean"][..], format!("{value}\n")), (&["env", "lean", "--run", "Script.lean"], format!("{value}\nmain {value}\n"))] {
                assert_eq!(run(&leap, args), (Some(0), text, String::new()), "{value} by {}, gone {gone}: {args:?}", last.display());
            }
        }
    }
}

/// The workspace's set loses the build of a module when an import has another one: `lean FILE` under `lake env` has it all the same, over
/// what is there now. A module that was never built stays missing.
#[test]
fn lean_checks_a_file_over_builds_that_the_set_has_lost() {
    use std::fs;
    for is_module in [true, false] {
        let fixture = Project::temporary(if is_module { "lost-builds-module" } else { "lost-builds" });
        let root = &fixture.0;
        let (leap, leap_home, elan) = leap_install(root);
        let checkout = |name: &str| {
            let dir = root.join(name);
            fs::create_dir_all(dir.join("Top")).unwrap();
            let (module, public) = if is_module { ("module\n", "public ") } else { ("", "") };
            let write = |file: &str, text: String| fs::write(dir.join(file), text).unwrap();
            write("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n").into());
            write("lakefile.toml", "name = \"p\"\ndefaultTargets = [\"Top\"]\n[[lean_lib]]\nname = \"Top\"\n[[lean_lib]]\nname = \"Never\"\n".into());
            write("Top/Low.lean", format!("{module}{public}theorem low (n : Nat) : 0 + n = n := by rw [Nat.zero_add]\n"));
            write("Top/Mid.lean", format!("{module}{public}import Top.Low\n{public}theorem mid (n : Nat) : 0 + n = n := low n\n"));
            write("Top/Else.lean", format!("{module}{public}theorem other : 1 = 1 := rfl\n"));
            write("Top.lean", format!("{module}{public}import Top.Mid\n{public}import Top.Else\n"));
            write("Never.lean", "import Top\n".into());
            for (file, import) in [("Use", "Top"), ("UseMid", "Top.Mid"), ("UseNever", "Never")] { write(&format!("{file}.lean"), format!("import {import}\n#check @mid\n")); }
            dir
        };
        let run = |dir: &std::path::Path, args: &[&str]| {
            let out = run_fixture_command(Command::new(&leap).env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache()).current_dir(dir).args(args)
                .env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false").env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH"));
            (out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
        };
        let build = |dir: &std::path::Path, targets: &[&str]| {
            let (ok, text) = run(dir, &[&["build", "--no-olean"], targets].concat());
            assert!(ok, "{text}");
            let mut built: Vec<String> = text.lines().filter_map(|l| l.split_once("Built ")?.1.split_whitespace().next()).map(str::to_owned).collect();
            built.sort();
            built
        };
        let finds = |dir: &std::path::Path, when: &str| for file in ["UseMid.lean", "Use.lean"] {
            let (ok, text) = run(dir, &["env", "lean", file]);
            assert!(ok && text.contains("mid : \u{2200} (n : Nat), 0 + n = n"), "{file}, {when}: {text}");
        };
        let first = checkout("first");
        let low = first.join("Top/Low.lean");
        let edit = |from: &str, to: &str| {
            let text = fs::read_to_string(&low).unwrap();
            assert!(text.contains(from), "{text}");
            fs::write(&low, text.replacen(from, to, 1)).unwrap();
        };
        assert_eq!(build(&first, &[]).len(), 4);
        finds(&first, "after a first build");
        // What an importer of the module system does not see leaves the modules above as they are.
        let above: &[&str] = if is_module { &["Top.Low"] } else { &["Top", "Top.Low", "Top.Mid"] };
        for (from, to, what) in [("by rw [Nat.zero_add]", "by have h := Nat.zero_add n; rw [h]", "another proof"), ("theorem low", "\n\ntheorem low", "blank lines")] {
            // `public` is before the blank lines.
            edit(from, to);
            assert_eq!(build(&first, &[]), above, "{what}");
            finds(&first, what);
            finds(&first, "and once more");
        }
        edit("\n\ntheorem low", "\n\n\ntheorem low");
        assert_eq!(build(&first, &[]), above);
        assert!(build(&first, &[]).is_empty());
        finds(&first, "after a build with nothing to do");
        // A build of one module alone, which the others see.
        let text = fs::read_to_string(&low).unwrap();
        fs::write(&low, format!("{text}{}theorem more : 1 = 1 := rfl\n", if is_module { "public " } else { "" })).unwrap();
        assert_eq!(build(&first, &["Top.Low"]), ["Top.Low"]);
        finds(&first, "after a build of one module");
        let (ok, text) = run(&first, &["env", "lean", "UseNever.lean"]);
        assert!(!ok && text.contains("unknown module prefix 'Never'"), "{text}");
        // In another checkout of other text that importers do not see, over the same cache, the set never had some.
        let second = checkout("second");
        assert_eq!(build(&second, &[]), Vec::<String>::new(), "the cache has all of the first text");
        let text = fs::read_to_string(second.join("Top/Low.lean")).unwrap();
        fs::remove_dir_all(second.join(".lake")).unwrap();
        fs::write(second.join("Top/Low.lean"), format!("{text}\n-- Nothing.\n")).unwrap();
        build(&second, &[]);
        finds(&second, "in a new checkout");
        // `leap lean FILE` checks a file and builds its imports alone; a module that failed was not built either.
        fs::remove_dir_all(second.join(".lake")).unwrap();
        fs::write(second.join("Top/Low.lean"), format!("\n{text}")).unwrap_or_else(|e| panic!("{e}"));
        let (ok, text) = run(&second, &["lean", "Top/Mid.lean"]);
        assert!(ok, "{text}");
        let (ok, text) = run(&second, &["env", "lean", "UseMid.lean"]);
        assert!(!ok && text.contains("of module Top.Mid does not exist"), "{text}");
        let never = fs::read_to_string(second.join("Never.lean")).unwrap();
        fs::write(second.join("Never.lean"), format!("{never}#check absent\n")).unwrap();
        assert!(!run(&second, &["build", "--no-olean", "Never"]).0);
        fs::write(second.join("Never.lean"), never).unwrap();
        let (ok, text) = run(&second, &["env", "lean", "UseNever.lean"]);
        assert!(!ok && text.contains("unknown module prefix 'Never'"), "{text}");
        finds(&second, "after a build that failed above");
    }
}

/// The commands of a file or script see the variables that Lake sets, as its `main` does.
#[test]
fn a_files_commands_see_lakes_environment() {
    use std::fs;
    let fixture = Project::temporary("lakes_environment");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let dir = root.join("p");
    fs::create_dir(&dir).unwrap();
    for (file, text) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")), ("lakefile.toml", "name = \"p\"\n[[lean_lib]]\nname = \"A\"\n"), ("A.lean", "def a := 1\n"),
        ("Env.lean", "import A\ndef main : IO Unit := do\n  for name in [\"LEAN_PATH\", \"LEAN_SRC_PATH\", \"LEAN_SYSROOT\", \"ELAN_TOOLCHAIN\", \"LAKE_NO_CACHE\"] do\n    \
            IO.println s!\"{name}={← IO.getEnv name}\"\n  \
            IO.print (← IO.Process.run { cmd := \"printenv\", args := #[\"LEAN_SRC_PATH\"] })\n#eval main\n"),
        ("setup.json", "{\"name\": \"Env\", \"isModule\": false, \"importArts\": {}, \"dynlibs\": [], \"plugins\": [], \"options\": {}}"),
    ] {
        fs::write(dir.join(file), text).unwrap();
    }
    let run = |bin: &std::path::Path, args: &[&str]| {
        let stdin = if args.contains(&"--stdin") { fs::File::open(dir.join("Env.lean")).unwrap().into() } else { std::process::Stdio::null() };
        let out = run_fixture_command(Command::new(bin).current_dir(&dir).args(args).stdin(stdin).env("HOME", &leap_home).env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache()).env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false").env("LEAP_NATIVE", "off")
            .env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH").env_remove("LEAN_SRC_PATH").env_remove("LEAN_SYSROOT"));
        (out.status.code(), String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned())
    };
    for bin in [&stock, &leap] { let (code, out, err) = run(bin, &["build", "A"]); assert_eq!(code, Some(0), "{out}\n{err}"); }
    for args in [&["env", "lean", "Env.lean"][..], &["env", "lean", "--run", "Env.lean"], &["env", "lean", "--stdin"], &["env", "lean", "--setup", "setup.json", "Env.lean"], &["lean", "Env.lean"]] {
        let theirs = run(&stock, args);
        assert!(theirs.0 == Some(0) && theirs.1.contains("LEAN_PATH=(some ") && theirs.1.contains("/p/.lake/build/lib/lean:"), "{args:?}: {theirs:?}");
        // Again as the first run left the caches.
        for _ in 0..2 { assert_eq!(run(&leap, args), theirs, "{args:?}"); }
    }
    // A module that is built on the way to the file sees what it sees in a build, also when its source has changed since.
    fs::write(dir.join("lakefile.toml"), "name = \"p\"\n[[lean_lib]]\nname = \"A\"\n[[lean_lib]]\nname = \"B\"\n").unwrap();
    fs::write(dir.join("B.lean"), "import B.Dep\n#eval (dep, 1)\n").unwrap();
    fs::create_dir(dir.join("B")).unwrap();
    let dep = |version: u32| fs::write(dir.join("B/Dep.lean"), format!("import Lean\nopen Lean Elab Term\nelab \"seen\" : term => do return toExpr s!\"{{← IO.getEnv \"LEAN_SRC_PATH\"}}\"\n\
        def dep : String := seen\n-- {version}\n")).unwrap();
    for (version, args) in [(1, &["lean", "B.lean"][..]), (2, &["env", "lean", "B.lean"]), (2, &["build", "B"]), (3, &["lean", "B.lean"]), (3, &["build", "B"])] {
        dep(version);
        let (code, out, err) = run(&leap, args);
        assert!(code == Some(0) && out.contains("(\"none\", 1)"), "{version} {args:?}: {out}\n{err}");
    }
    // Nor does the build of a library's own module see what a check made of its file, whichever comes first.
    for (version, order) in [(1, ["lean", "build"]), (2, ["build", "lean"]), (3, ["env lean", "build"])] {
        fs::write(dir.join("A.lean"), format!("import Lean\nopen Lean Elab Term\nelab \"seen\" : term => do return toExpr (← IO.getEnv \"LEAN_SRC_PATH\").isSome\n\
            def saw : Bool := seen\n#eval s!\"saw {{saw}}\"\n-- {version}\n")).unwrap();
        for command in [order, order].concat() {
            let args = [command.split(' ').collect::<Vec<_>>(), vec![if command == "build" { "A" } else { "A.lean" }]].concat();
            let (code, out, err) = run(&leap, &args);
            assert!(code == Some(0) && out.contains(&format!("saw {}", command != "build")), "{version} {args:?}: {out}\n{err}");
        }
    }
    // A dependency that is built with the file doesn't either.
    fs::create_dir(root.join("dep")).unwrap();
    for (file, text) in [
        ("dep/lakefile.toml", "name = \"dep\"\n[[lean_lib]]\nname = \"Far\"\n"), ("dep/lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("p/lakefile.toml", "name = \"p\"\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n[[lean_lib]]\nname = \"Near\"\n"),
        ("p/Near.lean", "import Far\n#eval show IO Unit from do IO.println s!\"{far}, {(← IO.getEnv \"LEAN_SRC_PATH\").isSome}\"\n"),
    ] {
        fs::write(root.join(file), text).unwrap();
    }
    fs::write(root.join("dep/Far.lean"), fs::read_to_string(dir.join("B/Dep.lean")).unwrap().replace("def dep", "def far")).unwrap();
    assert_eq!(run(&stock, &["update"]).0, Some(0));
    for _ in 0..2 {
        let (code, out, err) = run(&leap, &["lean", "Near.lean"]);
        assert!(code == Some(0) && out.contains("none, true"), "{out}\n{err}");
    }
    // Nor does a dependency's build, and a check of its file takes nothing from that.
    fs::create_dir(dir.join("within")).unwrap();
    for (file, text) in [
        ("within/lakefile.toml", "name = \"within\"\n[[lean_lib]]\nname = \"Inner\"\n"), ("within/lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("within/Inner.lean", "#eval show IO Bool from return (← IO.getEnv \"LEAN_SRC_PATH\").isSome\n"), ("Outer.lean", "import Inner\n"),
        ("lakefile.toml", "name = \"p\"\n[[require]]\nname = \"within\"\npath = \"within\"\n[[lean_lib]]\nname = \"Outer\"\n"),
    ] {
        fs::write(dir.join(file), text).unwrap();
    }
    assert_eq!(run(&stock, &["update"]).0, Some(0));
    for (args, seen) in [(["build", "Outer"], "false"), (["lean", "within/Inner.lean"], "true"), (["lean", "within/Inner.lean"], "true"), (["build", "Inner"], "false")] {
        for bin in [&stock, &leap] {
            let (code, out, err) = run(bin, &args);
            assert!(code == Some(0) && out.contains(seen), "{bin:?} {args:?}: {out}\n{err}");
        }
    }
}

/// A project can have modules of its own below a root of Lean's own: `lean` finds those, and of Lean's own ones below that root none
/// that the project's directory doesn't have.
#[test]
fn lean_finds_a_projects_modules_below_a_root_of_its_own() {
    use std::fs;
    let fixture = Project::temporary("own_below_lake");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    for bin in [&stock, &leap] {
        let dir = root.join(if *bin == leap { "ours" } else { "theirs" });
        fs::create_dir_all(dir.join("Lake")).unwrap();
        for (file, text) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")), ("lakefile.toml", "name = \"p\"\n[[lean_lib]]\nname = \"Own\"\nroots = [\"Lake.MyThing\"]\n"),
            ("Lake/MyThing.lean", "def myThing := 5\n"), ("Use.lean", "import Lake.MyThing\n#eval myThing\ndef main : IO Unit := IO.println myThing\n"),
            ("Both.lean", "import Lake.MyThing\nimport Lake.Util.Name\n#eval myThing\ndef main : IO Unit := IO.println myThing\n"),
            ("Load.lean", "import Lean\nopen Lean\ndef main (names : List String) : IO Unit := do\n  initSearchPath (← findSysroot)\n  \
                let env ← importModules #[{ module := names.head!.toName }] {}\n  IO.println (env.contains `myThing)\n"),
        ] {
            fs::write(dir.join(file), text).unwrap();
        }
        let run = |bin: &std::path::Path, args: &[&str]| {
            let out = run_fixture_command(Command::new(bin).current_dir(&dir).args(args).env("HOME", &leap_home).env("ELAN_HOME", &elan)
                .env("LEAP_BUILD_CACHE", run_cache()).env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false").env("LEAP_NATIVE", "off")
                .env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH"));
            (out.status.code(), String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned())
        };
        // Built by stock, and then also by leap, whose scripts can load only its own builds by name.
        for builder in [&stock, &leap] {
            let (code, out, err) = run(builder, &["build", "Own"]);
            assert_eq!(code, Some(0), "{out}\n{err}");
            for (args, code, text) in [
                (&["Use.lean"][..], 0, "5\n"), (&["--run", "Use.lean"], 0, "5\n5\n"), (&["--run", "Load.lean", "Lake.MyThing"], 0, "true\n"),
                (&["Both.lean"], 1, "/Lake/Util/Name.olean' of module Lake.Util.Name does not exist"), (&["--run", "Both.lean"], 1, "of module Lake.Util.Name does not exist"),
                (&["--run", "Load.lean", "Lake.Util.Name"], 1, "of module Lake.Util.Name does not exist"),
            ] {
                if *bin == leap && *builder == stock && args.ends_with(&["Lake.MyThing"]) { continue; }
                let got = run(bin, &[&["env", "lean"], args].concat());
                assert!(got.0 == Some(code) && if code == 0 { got.1 == text } else { format!("{}{}", got.1, got.2).contains(text) }, "{bin:?} {args:?}: {got:?}");
            }
        }
    }
}

/// A project's module below Lean's `Std` hides the others there from `lean`, which then misses those that an import needs: for a `module`
/// file fewer than for others, and in the language server more. A script's import by name has a level of its own. A release of leap has no
/// files of the toolchain, only its set and an empty directory.
#[test]
fn lean_misses_its_own_modules_as_an_import_needs_them() {
    use std::fs;
    let fixture = Project::temporary("own_below_std");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let release = root.join("release/bin/leap");
    fs::create_dir_all(release.parent().unwrap()).unwrap();
    fs::copy(env!("CARGO_BIN_EXE_leap-elab"), release.with_file_name("leap-elab")).unwrap();
    std::os::unix::fs::symlink("leap-elab", &release).unwrap();
    fs::create_dir_all(root.join("release/elan/toolchains").join(env!("LEAN_ELAN"))).unwrap();
    std::os::unix::fs::symlink(toolchain_set(), root.join("release/toolchain")).unwrap();
    let dir = root.join("p");
    fs::create_dir_all(dir.join("Std")).unwrap();
    let main = "public def main : IO Unit := IO.println 1\n";
    for (file, text) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n").to_owned()),
        ("lakefile.toml", "name = \"p\"\n[[lean_lib]]\nname = \"Own\"\nroots = [\"Std.Own\", \"Trie\"]\n".to_owned()),
        ("Std/Own.lean", "def own := 5\n".to_owned()), ("Trie.lean", "module\npublic import Lean.ConstTrie\npublic def trie := 6\n".to_owned()),
        ("Module.lean", format!("module\nimport Lean.ConstTrie\n{main}")), ("Plain.lean", format!("import Lean.ConstTrie\n{main}")),
        ("All.lean", format!("module\nimport all Lean.ConstTrie\n{main}")), ("Meta.lean", format!("module\nmeta import Lean.ConstTrie\n{main}")),
        ("OfTrie.lean", format!("module\nimport Trie\n{main}")), ("PlainOfTrie.lean", format!("import Trie\n{main}")),
        ("Later.lean", format!("import Trie\nimport MissingFirst\n{main}")), ("First.lean", format!("import MissingFirst\nimport Std.Data.HashMap\n{main}")),
    ] {
        fs::write(dir.join(file), text).unwrap();
    }
    let run_in = |dir: &std::path::Path, bin: &std::path::Path, args: &[&str]| {
        let out = run_fixture_command(Command::new(bin).current_dir(dir).args(args).env("HOME", &leap_home).env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache()).env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false").env("LEAP_NATIVE", "off")
            .env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH").env_remove("LEAP_TOOLCHAIN"));
        // A search path in a message ends in the installation's own directory.
        let text = |out: &[u8]| String::from_utf8_lossy(out).replace(&*root.join("release/elan").to_string_lossy(), &elan.to_string_lossy());
        (out.status.code(), text(&out.stdout), text(&out.stderr))
    };
    let run = |bin: &std::path::Path, args: &[&str]| run_in(&dir, bin, args);
    let (no_data, no_ir) = ("HashMap/Basic.olean' of module Std.Data.HashMap.Basic does not exist", "missing data file for module Std.Data.HashMap.Basic");
    let cases = [
        (&["Module.lean"][..], ""), (&["--run", "Module.lean"], ""), (&["Plain.lean"], no_data), (&["--run", "Plain.lean"], no_data), (&["All.lean"], no_data),
        (&["Meta.lean"], no_ir), (&["-DElab.inServer=true", "Module.lean"], no_ir), (&["OfTrie.lean"], ""), (&["--run", "OfTrie.lean"], ""),
        (&["PlainOfTrie.lean"], no_data), (&["--run", "PlainOfTrie.lean"], no_data), (&["Later.lean"], no_data), (&["First.lean"], "unknown module prefix 'MissingFirst'"),
    ];
    let ran = |bin: &std::path::Path| cases.map(|(args, _)| run(bin, &[&["env", "lean"], args].concat()));
    let built = |bin: &std::path::Path| { let (code, out, err) = run(bin, &["build", "Own"]); assert_eq!(code, Some(0), "{out}\n{err}"); };
    built(&stock);
    let expected = ran(&stock);
    for ((args, error), got) in cases.iter().zip(&expected) {
        assert!(got.0 == Some(if error.is_empty() { 0 } else { 1 }) && format!("{}{}", got.1, got.2).contains(error), "{args:?}: {got:?}");
    }
    for bin in [&leap, &release] {
        for ((args, _), (ours, theirs)) in cases.iter().zip(ran(bin).iter().zip(&expected)) { assert_eq!(ours, theirs, "{bin:?} {args:?}"); }
    }
    // An import by name on a search path that a script's `main` sets, or a command, which another run looks in again.
    let (other, shadow, own) = (root.join("q"), root.join("shadow"), elan.join("toolchains").join(env!("LEAN_ELAN")).join("lib/lean"));
    for dir in [&other, &shadow] { fs::create_dir(dir).unwrap(); }
    let import = |level: &str| format!("searchPathRef.set [{shadow:?}, {own:?}]\n  let env ← importModules #[{{ module := `Lean.ConstTrie }}] {{}} (level := {level})");
    for (file, text) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n").to_owned()), ("lakefile.toml", "name = \"q\"\n".to_owned()),
        ("Command.lean", format!("import Lean\nopen Lean\n#eval show IO Unit from do\n  {}\n  IO.println env.header.moduleNames.size\ndef main : IO Unit := IO.println 1\n", import(".private"))),
        ("Load.lean", format!("import Lean\nopen Lean\ndef main (args : List String) : IO Unit := do\n  {}\n  IO.println env.header.moduleNames.size\n",
            import("match args.head! with | \"exported\" => .exported | \"server\" => .server | _ => .private"))),
    ] {
        fs::write(other.join(file), text).unwrap();
    }
    assert_eq!(run_in(&other, &stock, &["update"]).0, Some(0));
    for (is_hidden, args, error) in [
        (false, &["Command.lean"][..], ""), (false, &["--run", "Command.lean"], ""), (false, &["--run", "Load.lean", "private"], ""),
        (true, &["Command.lean"], no_data), (true, &["--run", "Command.lean"], no_data),
        (true, &["--run", "Load.lean", "exported"], ""), (true, &["--run", "Load.lean", "server"], no_ir), (true, &["--run", "Load.lean", "private"], no_data),
    ] {
        if is_hidden { fs::create_dir_all(shadow.join("Std")).unwrap(); }
        let theirs = run_in(&other, &stock, &[&["env", "lean"], args].concat());
        assert!(theirs.0 == Some(if error.is_empty() { 0 } else { 1 }) && format!("{}{}", theirs.1, theirs.2).contains(error), "{args:?}: {theirs:?}");
        for bin in [&leap, &release] { assert_eq!(run_in(&other, bin, &[&["env", "lean"], args].concat()), theirs, "{bin:?} {args:?} {is_hidden}"); }
    }
    // A project's modules with names of Lean's own: `lean` has those, and leap has only Lean's.
    for (file, text) in [
        ("lakefile.toml", "name = \"q\"\n[[lean_lib]]\nname = \"Own\"\nroots = [\"Lake.Util.Name\", \"Lake.Util.Cli\", \"Bar\"]\n"), ("Bar.lean", "def bar := 1\n"),
        ("Lake/Util/Name.lean", "def mine := 42\n"), ("Lake/Util/Cli.lean", "def mycli := 123\n"),
    ] {
        fs::create_dir_all(other.join(file).parent().unwrap()).unwrap();
        fs::write(other.join(file), text).unwrap();
    }
    let (code, out, err) = run_in(&other, &stock, &["build", "Own"]);
    assert_eq!(code, Some(0), "{out}\n{err}");
    fs::remove_file(other.join(".lake/build/lib/lean/Bar.trace")).unwrap();
    for (imports, shown) in [("import Lake.Util.Name", "mine"), ("import Lake.Util.Cli", "mycli"), ("import Bar\nimport Lake.Util.Cli", "bar")] {
        fs::write(other.join("Same.lean"), format!("{imports}\n#check {shown}\ndef main : IO Unit := IO.println {shown}\n")).unwrap();
        for args in [&["env", "lean", "Same.lean"][..], &["env", "lean", "--run", "Same.lean"]] {
            let [theirs, ours] = [&stock, &leap].map(|bin| run_in(&other, bin, args));
            assert!(theirs.0 == Some(0) && theirs.1.starts_with(&format!("{shown} : Nat\n")), "{theirs:?}");
            assert!(ours.0 == Some(1) && ours.1.contains("before Lean's own, and leap has only Lean's own"), "{ours:?}");
        }
    }
    fs::write(other.join("Same.lean"), "import Bar\nimport Lake.Util.Casing\n").unwrap();
    let missing = run_in(&other, &stock, &["env", "lean", "Same.lean"]);
    assert!(missing.0 == Some(1) && missing.1.contains("of module Lake.Util.Casing does not exist"), "{missing:?}");
    assert_eq!(run_in(&other, &leap, &["env", "lean", "Same.lean"]), missing);
    // Lean's own files are Lean's own, as links and as copies.
    for is_link in [true, false] {
        for name in ["Name", "Cli"] {
            for file in fs::read_dir(own.join("Lake/Util")).unwrap().map(|file| file.unwrap().path()).filter(|file| file.file_name().unwrap().to_str().unwrap().split('.').next() == Some(name)) {
                let link = other.join(".lake/build/lib/lean/Lake/Util").join(file.file_name().unwrap());
                let _ = fs::remove_file(&link);
                if is_link { std::os::unix::fs::symlink(file, link).unwrap(); } else { fs::copy(file, link).unwrap(); }
            }
        }
        fs::write(other.join("Same.lean"), "module\npublic import Lake.Util.Cli\n#check Lake.ArgList\n").unwrap();
        let [theirs, ours] = [&stock, &leap].map(|bin| run_in(&other, bin, &["env", "lean", "Same.lean"]));
        assert_eq!(ours, theirs, "{is_link}");
    }
    // Without all the files of its data the module is not whole.
    for extension in ["olean.private", "olean.server"] {
        fs::remove_file(other.join(".lake/build/lib/lean/Lake/Util/Cli.olean").with_extension(extension)).unwrap();
        let theirs = run_in(&other, &stock, &["env", "lean", "Same.lean"]);
        assert!(theirs.0 == Some(1) && theirs.1.contains(&format!("Cli.{extension}': No such file or directory")), "{theirs:?}");
        assert_eq!(run_in(&other, &leap, &["env", "lean", "Same.lean"]), theirs, "{extension}");
    }
    fs::remove_dir_all(other.join(".lake/build/lib/lean")).unwrap();
    // An import that needs only the IR of a module does without its data.
    let lib = other.join(".lake/build/lib/lean");
    fs::create_dir_all(&lib).unwrap();
    assert!(Command::new("cp").arg("-as").arg(own.join("Std")).arg(&lib).status().unwrap().success());
    let basic = lib.join("Std/Data/HashMap/Basic.olean");
    for (gone, error) in [(&["olean.private"][..], "Basic.olean.private': No such file or directory"), (&["olean.server", "olean"], no_data)] {
        for extension in gone { fs::remove_file(basic.with_extension(extension)).unwrap(); }
        for (header, error) in [("module\nmeta import Lean.ConstTrie", ""), ("import Lean.ConstTrie", error)] {
            fs::write(other.join("Same.lean"), format!("{header}\n#check Nat\n")).unwrap();
            let theirs = run_in(&other, &stock, &["env", "lean", "Same.lean"]);
            assert!(theirs.0 == Some(if error.is_empty() { 0 } else { 1 }) && theirs.1.contains(error), "{gone:?} {header}: {theirs:?}");
            assert_eq!(run_in(&other, &leap, &["env", "lean", "Same.lean"]), theirs, "{gone:?} {header}");
        }
    }
    fs::remove_dir_all(&lib).unwrap();
    // Each root of the toolchain's set is one of Lean's own. leap's meta layer is not.
    let modules = fs::read_to_string(toolchain_set().join("modules.txt")).unwrap();
    let mut roots = std::collections::BTreeMap::new();
    for module in modules.lines().map(|line| line.split(' ').next().unwrap()) { roots.entry(module.split('.').next().unwrap()).or_insert(module); }
    roots.remove("LeapMeta");
    let lib = other.join(".lake/build/lib/lean");
    for (root, module) in &roots {
        fs::create_dir_all(lib.join(root)).unwrap();
        fs::write(other.join("Root.lean"), format!("prelude\nimport {module}\n")).unwrap();
        let [theirs, ours] = [&stock, &leap].map(|bin| run_in(&other, bin, &["env", "lean", "Root.lean"]));
        assert!(theirs.0 == Some(1) && theirs.1.contains(&format!("of module {module} does not exist")), "{theirs:?}");
        assert_eq!(ours, theirs, "{module}");
        fs::remove_dir(lib.join(root)).unwrap();
    }
    // Over leap's builds after stock's.
    built(&leap);
    for ((args, _), (ours, theirs)) in cases.iter().zip(ran(&leap).iter().zip(&expected)) { assert_eq!(ours, theirs, "{args:?}"); }
}

/// What a file or script imports is the builds that are there, leap's and stock's side by side, whatever the sources are by now. No
/// source is built for a script, and its command leaves the workspace's builds as they are.
#[test]
fn lean_runs_over_the_builds_that_are_there() {
    use std::fs;
    let fixture = Project::temporary("lean-builds-there");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let dir = root.join("p");
    let write = |path: &str, text: &str| { fs::create_dir_all(root.join(path).parent().unwrap()).unwrap(); fs::write(root.join(path), text).unwrap(); };
    for package in ["p", "dep"] { write(&format!("{package}/lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")); }
    write("dep/lakefile.toml", "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n");
    write("dep/Dep.lean", "def dep := 1\n");
    let package = "name = \"p\"\n[[lean_lib]]\nname = \"A\"\n[[lean_lib]]\nname = \"B\"\n[[lean_lib]]\nname = \"C\"\n";
    write("p/lakefile.toml", &format!("{package}[[require]]\nname = \"dep\"\npath = \"../dep\"\n"));
    write("p/A.lean", "def a := 1\n");
    write("p/B.lean", "def b := 10\n");
    write("p/C.lean", "import Dep\ndef c := dep\n");
    write("p/Both.lean", "import A\nimport B\n#eval (a, b)\ndef main : IO Unit := IO.println s!\"main {a} {b}\"\n");
    write("p/OfC.lean", "import C\n#eval c\ndef main : IO Unit := IO.println s!\"main {c}\"\n");
    let run = |bin: &std::path::Path, args: &[&str]| {
        let mut command = Command::new(bin);
        command.env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache()).current_dir(&dir).args(args)
            .env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false").env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        let output = run_fixture_command(&mut command);
        (output.status.code(), String::from_utf8_lossy(&output.stdout).into_owned(), String::from_utf8_lossy(&output.stderr).into_owned())
    };
    let builds = |bin: &std::path::Path, target: &str| { let (code, out, err) = run(bin, &["build", target]); assert_eq!(code, Some(0), "{out}\n{err}"); };
    let set = || ["set/modules.txt", "set/places.bin", "set/base-places.bin", "package-id"].map(|file| fs::read(dir.join(".lake/leap").join(file)).ok());
    assert_eq!(run(&stock, &["update"]).0, Some(0));
    // A older by stock and last by leap, B by stock alone.
    builds(&stock, "A");
    write("p/A.lean", "def a := 2\n");
    builds(&leap, "A");
    builds(&stock, "B");
    let before = set();
    for source in [Some("def a := 3\n"), None] {
        match source { Some(text) => write("p/A.lean", text), None => fs::remove_file(dir.join("A.lean")).unwrap() }
        assert_eq!(run(&leap, &["env", "lean", "--run", "Both.lean"]), (Some(0), "(2, 10)\nmain 2 10\n".to_owned(), String::new()), "{source:?}");
        assert!(set() == before, "the script changed the workspace's builds");
    }
    assert_eq!(run(&leap, &["env", "lean", "Both.lean"]), (Some(0), "(2, 10)\n".to_owned(), String::new()));
    // A script that imports nothing of the workspace's and loads a module by name as it runs, and one that imports another module too.
    for import in ["", "import B\n"] {
        write("p/Load.lean", &format!("import Lean\n{import}open Lean\ndef main (names : List String) : IO Unit := do\n  initSearchPath (← findSysroot)\n  \
            let env ← importModules #[{{ module := names.head!.toName }}] {{}}\n  IO.println (names.tail.map fun name => env.contains name.toName)\n"));
        assert_eq!(run(&leap, &["env", "lean", "--run", "Load.lean", "A", "a", "b"]), (Some(0), "[true, false]\n".to_owned(), String::new()), "{import:?}");
    }
    // A build over a module of Lean's own does not count while a directory of the package hides that module's root from `lean`: loaded by
    // name, it is missing with stock and with leap, and so is one that imports it.
    write("p/lakefile.toml", &format!("{package}[[lean_lib]]\nname = \"OfLake\"\n[[lean_lib]]\nname = \"Above\"\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n"));
    write("p/OfLake.lean", "import Lake.Util.Name\ndef ofLake := 5\n");
    write("p/Above.lean", "import OfLake\ndef above := ofLake\n");
    write("p/Static.lean", "import Above\ndef main : IO Unit := IO.println above\n");
    write("p/OfLean.lean", "import Lake.Util.Name\n#eval 1\ndef main : IO Unit := IO.println 2\n");
    write("p/OfStd.lean", "import Lean\n#eval 1\ndef main : IO Unit := IO.println 2\n");
    for bin in [&stock, &leap] { builds(bin, "Above"); }
    for (name, has) in [("OfLake", "[true, false]\n"), ("Above", "[true, true]\n")] {
        for bin in [&stock, &leap] {
            assert_eq!(run(bin, &["env", "lean", "--run", "Load.lean", name, "ofLake", "above"]), (Some(0), has.to_owned(), String::new()), "{bin:?} {name}");
        }
    }
    // A script has the environment of `lake env`.
    write("p/Env.lean", "def main (names : List String) : IO Unit := do for name in names do IO.println s!\"{name}={← IO.getEnv name}\"\n");
    let [theirs, ours] = [&stock, &leap].map(|bin| run(bin, &["env", "lean", "--run", "Env.lean", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"]));
    assert!(theirs.1.contains(".lake/build/lib/lean:"), "{theirs:?}");
    assert_eq!(ours, theirs);
    // The directory may have another root of Lean's own, which is found there.
    let lib = dir.join(".lake/build/lib/lean");
    fs::create_dir_all(lib.join("Lake")).unwrap();
    let own = elan.join("toolchains").join(env!("LEAN_ELAN")).join("lib/lean");
    let init: Vec<_> = fs::read_dir(&own).unwrap().map(|entry| entry.unwrap().file_name()).filter(|name| {
        let name = name.to_str().unwrap();
        name == "Init" || name.starts_with("Init.")
    }).collect();
    for has_init in [false, true] {
        if has_init { for name in &init { std::os::unix::fs::symlink(own.join(name), lib.join(name)).unwrap(); } }
        let refused = [&stock, &leap].map(|bin| {
            for name in ["OfLake", "Above"] {
                let (code, out, err) = run(bin, &["env", "lean", "--run", "Load.lean", name, "ofLake", "above"]);
                assert!(code == Some(1) && !out.contains("true"), "{bin:?} {name} {has_init}: {code:?}\n{out}\n{err}");
            }
            run(bin, &["env", "lean", "--run", "Static.lean"])
        });
        assert!(refused[0].0 == Some(1) && refused[0].1.contains("Lake/Util/Name.olean' of module Lake.Util.Name does not exist"), "{refused:?}");
        assert_eq!(refused[1], refused[0], "{has_init}");
        // Lean's own modules by themselves: loaded by name, imported by a file and by a script.
        for args in [&["--run", "Load.lean", "Lake.Util.Name", "Nat"][..], &["--run", "Load.lean", "Lake", "Nat"], &["--run", "Load.lean", "Lean", "Nat"],
                     &["OfLean.lean"], &["--run", "OfLean.lean"]] {
            let [theirs, ours] = [&stock, &leap].map(|bin| run(bin, &[&["env", "lean"], args].concat()));
            assert_eq!(ours, theirs, "{args:?} {has_init}");
            assert_eq!(theirs.0, Some(if args[1..].contains(&"Lean") { 0 } else { 1 }), "{args:?} {has_init}: {theirs:?}");
        }
    }
    // One that another of Lean's own modules needs, which `lean` comes to first.
    fs::create_dir(lib.join("Std")).unwrap();
    for args in [&["OfStd.lean"][..], &["--run", "OfStd.lean"], &["OfLean.lean"]] {
        let [theirs, ours] = [&stock, &leap].map(|bin| run(bin, &[&["env", "lean"], args].concat()));
        assert!(theirs.0 == Some(1) && format!("{theirs:?}").contains("does not exist"), "{args:?}: {theirs:?}");
        assert_eq!(ours, theirs, "{args:?}");
    }
    fs::remove_dir(lib.join("Std")).unwrap();
    // Links to all of a root's files are the root.
    fs::remove_dir(lib.join("Lake")).unwrap();
    std::os::unix::fs::symlink(own.join("Lake"), lib.join("Lake")).unwrap();
    std::os::unix::fs::symlink(own.join("Lake.olean"), lib.join("Lake.olean")).unwrap();
    for bin in [&stock, &leap] {
        assert_eq!(run(bin, &["env", "lean", "--run", "Static.lean"]), (Some(0), "5\n".to_owned(), String::new()), "{bin:?}");
    }
    for name in init.iter().map(|name| name.to_str().unwrap()).chain(["Lake", "Lake.olean"]) { fs::remove_file(lib.join(name)).unwrap(); }
    write("p/lakefile.toml", &format!("{package}[[require]]\nname = \"dep\"\npath = \"../dep\"\n"));
    // What a build imports is what it was built over, though its source has another import by now and the package is gone.
    builds(&leap, "C");
    write("p/C.lean", "def c := 99\n");
    assert_eq!(run(&leap, &["env", "lean", "--run", "OfC.lean"]), (Some(0), "1\nmain 1\n".to_owned(), String::new()));
    write("p/lakefile.toml", package);
    assert_eq!(run(&stock, &["update"]).0, Some(0));
    let before = set();
    let (code, out, err) = run(&leap, &["env", "lean", "--run", "OfC.lean"]);
    assert!(code == Some(1) && out.starts_with("OfC.lean:1:0: error: unknown module prefix 'Dep'\n"), "{code:?}\n{out}\n{err}");
    assert!(set() == before, "the script changed the workspace's builds");
    // Stock's build of a module over leap's later one of what it imports, which stays what it was.
    write("p/lakefile.toml", "name = \"p\"\n[[lean_lib]]\nname = \"Low\"\n[[lean_lib]]\nname = \"High\"\n");
    write("p/Low.lean", "def low := 1\n");
    write("p/High.lean", "import Low\ndef high := low + 10\n");
    write("p/Levels.lean", "import High\n#eval (low, high)\ndef main : IO Unit := IO.println s!\"main {low} {high}\"\n");
    let levels = |low: u32| (Some(0), format!("({low}, 11)\nmain {low} 11\n"), String::new());
    builds(&stock, "High");
    write("p/Low.lean", "def low := 2\n");
    builds(&leap, "Low");
    write("p/Low.lean", "def low := 3\n");
    assert_eq!(run(&leap, &["env", "lean", "--run", "Levels.lean"]), levels(2));
    fs::remove_file(dir.join("Low.lean")).unwrap();
    assert_eq!(run(&leap, &["env", "lean", "--run", "Levels.lean"]), levels(2));
    assert_eq!(run(&leap, &["env", "lean", "Levels.lean"]), (Some(0), "(2, 11)\n".to_owned(), String::new()));
    // Without a set of leap's that is one of its present artifacts, stock's are the last builds, and never a source.
    write("p/Low.lean", "def low := 3\n");
    let format = dir.join(".lake/leap/set/format");
    let had = fs::read(&format).unwrap();
    for text in [Some("0".repeat(64)), None] {
        match text { Some(text) => fs::write(&format, text).unwrap(), None => fs::remove_file(&format).unwrap() }
        assert_eq!(run(&leap, &["env", "lean", "--run", "Levels.lean"]), levels(1));
    }
    fs::write(&format, had).unwrap();
    // A build of stock's that leap cannot take is an error, whatever the source has by now.
    fs::remove_dir_all(dir.join(".lake/leap/set")).unwrap();
    let olean = dir.join(".lake/build/lib/lean/Low.olean");
    let whole = fs::read(&olean).unwrap();
    fs::remove_file(&olean).unwrap();
    fs::write(&olean, &whole[..whole.len() / 2]).unwrap();
    let (code, out, _) = run(&leap, &["env", "lean", "--run", "Levels.lean"]);
    assert!(code != Some(0) && !out.contains("main"), "{code:?}\n{out}");
    fs::write(&olean, whole).unwrap();
    // Stock's builds of libraries that the lakefile has no more.
    write("p/lakefile.toml", "name = \"p\"\n");
    for bin in [&stock, &leap] { assert_eq!(run(bin, &["env", "lean", "--run", "Levels.lean"]), levels(1), "{}", bin.display()); }
    // A build is what it was over its imports then: none is made again over another one of these, not from the cache either.
    write("p/lakefile.toml", "name = \"p\"\n[[lean_lib]]\nname = \"Word\"\n[[lean_lib]]\nname = \"Says\"\n");
    write("p/Says.lean", "import Word\ndef says : Nat := word\n");
    write("p/OfWord.lean", "import Says\ndef main : IO Unit := IO.println (word, says)\n");
    let word = |n: u32| write("p/Word.lean", &format!("notation \"word\" => ({n} : Nat)\n"));
    word(1);
    builds(&stock, "Says");
    builds(&leap, "Says");
    word(2);
    builds(&stock, "Word");
    assert_eq!(run(&stock, &["env", "lean", "--run", "OfWord.lean"]), (Some(0), "(2, 1)\n".to_owned(), String::new()));
    let (code, out, err) = run(&leap, &["env", "lean", "--run", "OfWord.lean"]);
    assert!(code == Some(1) && out.starts_with("OfWord.lean:1:0: error: leap's build of Says is over a build that Lake has replaced since\n"), "{code:?}\n{out}\n{err}");
    // The cache gets the build of the same source over the present import.
    let stock_says = ["olean", "ilean", "trace"].map(|part| { let file = dir.join(".lake/build/lib/lean/Says").with_extension(part); (fs::read(&file).ok(), file) });
    builds(&leap, "Says");
    assert_eq!(run(&leap, &["env", "lean", "--run", "OfWord.lean"]), (Some(0), "(2, 2)\n".to_owned(), String::new()));
    assert!(stock_says.iter().all(|(had, file)| *had == fs::read(file).ok()), "leap wrote stock's build");
    fs::remove_dir_all(dir.join(".lake/leap/set")).unwrap();
    for bin in [&stock, &leap] { assert_eq!(run(bin, &["env", "lean", "--run", "OfWord.lean"]), (Some(0), "(2, 1)\n".to_owned(), String::new()), "{}", bin.display()); }
    // Nor when leap built the source over that import before, and Lake both of them later.
    fs::remove_dir_all(dir.join(".lake/build/lib/lean")).unwrap();
    builds(&leap, "Says");
    word(1);
    builds(&stock, "Says");
    for (n, printed) in [(1, "(1, 1)\n"), (2, "(2, 1)\n")] {
        word(n);
        builds(&stock, "Word");
        for bin in [&stock, &leap] { assert_eq!(run(bin, &["env", "lean", "--run", "OfWord.lean"]), (Some(0), printed.to_owned(), String::new()), "{}", bin.display()); }
    }
    // Lake's build of a module is not taken for leap's later one, which leap no longer has once an import of it is built again.
    let (code, out, err) = {
        word(0);
        builds(&stock, "Says");
        word(1);
        builds(&leap, "Says");
        word(2);
        builds(&leap, "Word");
        run(&leap, &["env", "lean", "--run", "OfWord.lean"])
    };
    assert!(code == Some(1) && out.starts_with("OfWord.lean:1:0: error: Lake's build of Says is older than leap's, which leap no longer has\n"),
        "{code:?}\n{out}\n{err}");
    builds(&leap, "Says");
    assert_eq!(run(&leap, &["env", "lean", "--run", "OfWord.lean"]), (Some(0), "(2, 2)\n".to_owned(), String::new()));
    // Of a module that two packages have, the build is that of the one it was built for.
    write("p/lakefile.toml", "name = \"p\"\n[[lean_lib]]\nname = \"Same\"\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n");
    write("dep/lakefile.toml", "name = \"dep\"\n[[lean_lib]]\nname = \"Same\"\n");
    write("p/Same.lean", "def same := 13\n");
    write("dep/Same.lean", "def same := 42\n");
    write("p/OfSame.lean", "import Same\n#eval same\n");
    assert_eq!(run(&stock, &["update"]).0, Some(0));
    builds(&leap, "@dep/Same");
    for file in ["p/Same.lean", "dep/Same.lean"] { fs::remove_file(root.join(file)).unwrap(); }
    assert_eq!(run(&leap, &["env", "lean", "OfSame.lean"]), (Some(0), "42\n".to_owned(), String::new()));
    write("p/lakefile.toml", "name = \"p\"\n[[lean_lib]]\nname = \"Same\"\n");
    assert_eq!(run(&stock, &["update"]).0, Some(0));
    let (code, out, err) = run(&leap, &["env", "lean", "OfSame.lean"]);
    assert!(code == Some(1) && out.starts_with("OfSame.lean:1:0: error: unknown module prefix 'Same'\n"), "{code:?}\n{out}\n{err}");
    // Nor is Lake's older build of one package's found when leap's later one went for the other package's.
    write("p/Same.lean", "def same := 0\n");
    builds(&stock, "Same");
    write("p/Same.lean", "def same := 13\n");
    builds(&leap, "Same");
    write("p/lakefile.toml", "name = \"p\"\n[[lean_lib]]\nname = \"Same\"\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n");
    write("dep/Same.lean", "def same := 42\n");
    assert_eq!(run(&stock, &["update"]).0, Some(0));
    builds(&leap, "@dep/Same");
    for file in ["p/Same.lean", "dep/Same.lean"] { fs::remove_file(root.join(file)).unwrap(); }
    write("p/lakefile.toml", "name = \"p\"\n[[lean_lib]]\nname = \"Same\"\n");
    assert_eq!(run(&stock, &["update"]).0, Some(0));
    let (code, out, err) = run(&leap, &["env", "lean", "OfSame.lean"]);
    assert!(code == Some(1) && out.starts_with("OfSame.lean:1:0: error: Lake's build of Same is older than leap's, which leap no longer has\n"), "{code:?}\n{out}\n{err}");
}

/// The set that a file is checked over is a new one, also where a killed command that had the same process ID left its own.
#[test]
fn lean_checks_a_file_over_no_set_of_a_killed_command() {
    use std::fs;
    let fixture = Project::temporary("lean-left-set");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let dir = root.join("p");
    fs::create_dir(&dir).unwrap();
    for (path, text) in [("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")), ("lakefile.toml", "name = \"p\"\ndefaultTargets = [\"Lib\"]\n[[lean_lib]]\nname = \"Lib\"\n"),
        ("Lib.lean", "def value := 5\n"), ("Script.lean", "import Lib\n#eval value\n")] {
        fs::write(dir.join(path), text).unwrap();
    }
    let run = |bin: &str, args: &[&str]| {
        let mut command = Command::new(bin);
        command.env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache()).env("LEAP", &leap).current_dir(&dir).args(args)
            .env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        let output = run_fixture_command(&mut command);
        (output.status.code(), String::from_utf8_lossy(&output.stdout).into_owned(), String::from_utf8_lossy(&output.stderr).into_owned())
    };
    let leap = leap.to_str().unwrap();
    assert_eq!(run(leap, &["build"]).0, Some(0));
    assert_eq!(run("cp", &["-al", ".lake/leap/set", "left"]).0, Some(0));
    fs::write(dir.join("Lib.lean"), "def value := 99\n").unwrap();
    assert_eq!(run(leap, &["build"]).0, Some(0));
    fs::rename(dir.join("Lib.lean"), dir.join("Lib.txt")).unwrap();
    let left = "export LEAP_CACHE_EVICT=$PWD/evict; for n in $(seq 0 40); do cp -al left .lake/leap/build-$$-$n; done; echo $$ > pid; exec \"$LEAP\" env lean Script.lean";
    for args in [&["-c", "exec \"$LEAP\" env lean Script.lean"][..], &["-c", left]] {
        let (code, out, err) = run("bash", args);
        assert_eq!((code, out.as_str()), (Some(0), "99\n"), "{err}");
    }
    // They were in its way, for as long as the command keeps its process ID; the next build takes them away.
    let pid = fs::read_to_string(dir.join("pid")).unwrap();
    assert!(dir.join(format!(".lake/leap/build-{}-0", pid.trim())).exists());
}

/// A library that imports a package after the workspace has dropped it fails with Lean's error on that import, and so does a file over
/// the library, whether it is checked, run or built first. What does not import it is built.
#[test]
fn lean_reports_an_import_of_a_dropped_package() {
    use std::fs;
    let fixture = Project::temporary("lean-dropped-package");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    let package = "name = \"p\"\ndefaultTargets = [\"Lib\", \"Apart\"]\n[[lean_lib]]\nname = \"Lib\"\n[[lean_lib]]\nname = \"Apart\"\n";
    let run = |name: &str, bin: &std::path::Path, args: &[&str]| {
        let mut command = Command::new(bin);
        command.env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache()).current_dir(root.join(name).join("p")).args(args)
            .env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false").env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        let output = run_fixture_command(&mut command);
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).replace(&root.join(name).display().to_string(), "ROOT");
        (output.status.code(), text(&output.stdout), text(&output.stderr))
    };
    for (name, bin) in [("stock", &stock), ("leap", &leap)] {
        for (path, text) in [
            ("dep/lean-toolchain", toolchain),
            ("dep/lakefile.toml", "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n"),
            ("dep/Dep.lean", "def dep := 4\n"),
            ("p/lean-toolchain", toolchain),
            ("p/lakefile.toml", &format!("{package}[[require]]\nname = \"dep\"\npath = \"../dep\"\n")),
            ("p/Lib/Uses.lean", "-- Over the dependency.\nimport Dep\ndef uses := dep\n"),
            ("p/Lib.lean", "import Lib.Uses\ndef value := uses\n"),
            ("p/Apart.lean", "def apart := 1\n"),
            ("p/Script.lean", "import Lib\n#eval value\ndef main : IO Unit := IO.println value\n"),
        ] {
            let path = root.join(name).join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        }
        for (bin, args) in [(&stock, "update"), (bin, "build")] {
            let (code, out, err) = run(name, bin, &[args]);
            assert_eq!(code, Some(0), "{args}\n{out}\n{err}");
        }
        fs::write(root.join(name).join("p/lakefile.toml"), package).unwrap();
        fs::write(root.join(name).join("p/Apart.lean"), "def apart := 2\n#eval apart\n").unwrap();
        let (code, out, err) = run(name, &stock, &["update"]);
        assert_eq!(code, Some(0), "{out}\n{err}");
    }
    for args in [&["env", "lean", "Script.lean"][..], &["env", "lean", "--run", "Script.lean"]] {
        let expected = run("stock", &stock, args);
        assert!(expected.0 == Some(1) && expected.1.starts_with("Script.lean:1:0: error: unknown module prefix 'Dep'\n"), "{expected:?}");
        assert_eq!(run("leap", &leap, args), expected, "{args:?}");
    }
    for (name, bin) in [("stock", &stock), ("leap", &leap)] {
        for args in [&["lean", "Script.lean"][..], &["build"]] {
            let (code, out, err) = run(name, bin, args);
            let text = format!("{out}{err}");
            assert!(code == Some(1) && text.contains("error: Lib/Uses.lean:2:0: unknown module prefix 'Dep'\n\nNo directory 'Dep' or file 'Dep.olean' in the search path entries:\nROOT/p/.lake/build/lib/lean\n"),
                "{name} {args:?}: {code:?}\n{text}");
            assert!(!text.contains("panicked"), "{name} {args:?}\n{text}");
            assert!(args[0] != "build" || text.contains("Apart.lean:2:0: 2"), "{name} {args:?}\n{text}");
        }
    }
}

/// A library's file is checked over the builds of a library that the lakefile has no more, which is what it imports itself or what
/// one of its imports does, in a project that Lake built and in one that leap built.
#[test]
fn lean_checks_a_library_file_over_builds_of_a_library_that_is_gone() {
    use std::fs;
    let fixture = Project::temporary("lean-gone-library");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let run = |name: &str, bin: &std::path::Path, args: &[&str]| {
        let mut command = Command::new(bin);
        command.env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache()).current_dir(root.join(name)).args(args)
            .env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false").env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        let output = run_fixture_command(&mut command);
        (output.status.code(), String::from_utf8_lossy(&output.stdout).into_owned(), String::from_utf8_lossy(&output.stderr).into_owned())
    };
    let library = |name: &str| format!("[[lean_lib]]\nname = \"{name}\"\n");
    for (name, bin) in [("by-lake", &stock), ("by-leap", &leap)] {
        let dir = root.join(name);
        fs::create_dir_all(dir.join("High")).unwrap();
        for (path, text) in [("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")), ("lakefile.toml", &format!("name = \"p\"\n{}{}", library("Low"), library("High"))),
            ("Low.lean", "def low := 1\n"), ("High.lean", "import Low\ndef high := low + 10\n"),
            ("High/Client.lean", "import High\n#eval (low, high)\n"), ("High/Direct.lean", "import Low\n#eval low\n")] {
            fs::write(dir.join(path), text).unwrap();
        }
        let (code, out, err) = run(name, bin, &["build", "High"]);
        assert_eq!(code, Some(0), "{out}\n{err}");
        fs::write(dir.join("lakefile.toml"), format!("name = \"p\"\n{}", library("High"))).unwrap();
        for (file, text) in [("High/Client.lean", "(1, 11)\n"), ("High/Direct.lean", "1\n")] {
            for checker in [&stock, &leap] {
                if name == "by-leap" && checker == &stock { continue; }
                for _ in 0..2 {
                    assert_eq!(run(name, checker, &["env", "lean", file]), (Some(0), text.to_owned(), String::new()), "{name}, {file} by {}", checker.display());
                }
            }
        }
    }
}

/// A script over a dependency that `lake update` has moved to another revision runs the build of the old one, which is there, as with
/// stock's `lean`: whether the build's trace names its source or, as of a fetched build, does not.
#[test]
fn lean_runs_a_script_over_a_dependency_moved_since_its_build() {
    use std::fs;
    let fixture = Project::temporary("lean-moved-pin");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    let dependency = root.join("dep");
    fs::create_dir(&dependency).unwrap();
    let git = |args: &[&str]| {
        let output = Command::new("git").current_dir(&dependency).args(["-c", "user.name=t", "-c", "user.email=t@example.com"]).args(args).output().unwrap();
        assert!(output.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&output.stderr));
    };
    git(&["init", "-q"]);
    for (path, text) in [("lean-toolchain", toolchain), ("lakefile.toml", "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n"), ("Dep/Other.lean", "def other := 1\n"),
        ("Dep/More.lean", "def more := 3\n"), ("Dep.lean", "import Dep.Other\ndef dep := other + 4\n")]
    {
        let path = dependency.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
    git(&["add", "-A"]);
    git(&["commit", "-q", "-m", "one"]);
    git(&["tag", "one"]);
    fs::write(dependency.join("Dep.lean"), "import Dep.More\ndef dep := more + 40\n").unwrap();
    git(&["commit", "-q", "-a", "-m", "two"]);
    git(&["tag", "two"]);
    for fetched in [false, true] {
        let dir = root.join(if fetched { "fetched" } else { "built" });
        fs::create_dir(&dir).unwrap();
        let run = |bin: &std::path::Path, args: &[&str]| {
            let mut command = Command::new(bin);
            command.env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache()).current_dir(&dir).args(args)
                .env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false").env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
            let output = run_fixture_command(&mut command);
            (output.status.code(), String::from_utf8_lossy(&output.stdout).into_owned(), String::from_utf8_lossy(&output.stderr).into_owned())
        };
        let pin = |revision: &str| {
            fs::write(dir.join("lakefile.toml"), format!("name = \"p\"\n[[require]]\nname = \"dep\"\ngit = \"file://{}\"\nrev = \"{revision}\"\n\
                [[lean_lib]]\nname = \"Lib\"\n", dependency.display())).unwrap();
            let (code, out, err) = run(&stock, &["update"]);
            assert_eq!(code, Some(0), "{out}\n{err}");
        };
        fs::write(dir.join("lean-toolchain"), toolchain).unwrap();
        fs::write(dir.join("Script.lean"), "import Dep\ndef main : IO Unit := IO.println dep\n").unwrap();
        pin("one");
        let (code, out, err) = run(&stock, &["build", "@dep/Dep", "@dep/+Dep.More"]);
        assert_eq!(code, Some(0), "{out}\n{err}");
        let script = |when: &str, text: &str| for bin in [&stock, &leap, &leap] {
            assert_eq!(run(bin, &["env", "lean", "--run", "Script.lean"]), (Some(0), text.to_owned(), String::new()), "{} {when}, fetched: {fetched}", bin.display());
        };
        if fetched {
            for module in ["Dep", "Dep/Other", "Dep/More"] {
                let trace = dir.join(".lake/packages/dep/.lake/build/lib/lean").join(module).with_extension("trace");
                let mut value: serde_json::Value = serde_json::from_slice(&fs::read(&trace).unwrap()).unwrap();
                value["synthetic"] = true.into();
                for part in ["inputs", "log"] { value[part] = serde_json::json!([]); }
                fs::write(&trace, serde_json::to_vec(&value).unwrap()).unwrap();
            }
        }
        script("before the move", "5\n");
        pin("two");
        assert_eq!(fs::read_to_string(dir.join(".lake/packages/dep/Dep.lean")).unwrap(), "import Dep.More\ndef dep := more + 40\n");
        script("after the move", "5\n");
        let (code, out, err) = run(&stock, &["build", "@dep/Dep"]);
        assert_eq!(code, Some(0), "{out}\n{err}");
        script("after a build of the new revision", "43\n");
    }
}

/// A file that imports a part of what the project does is checked over the project's own set of dependencies, and sees its imports alone;
/// a file of the dependency too, whose own module is in the set. They print what stock's print, also their module's name.
#[test]
fn lean_checks_a_file_over_a_ready_set_that_has_its_imports() {
    use std::fs;
    let fixture = Project::temporary("lean-wider-set");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let name = "#eval show Lean.CoreM Unit from do IO.println (← Lean.getMainModule)\n";
    for (path, source) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n").to_owned()),
        ("lakefile.toml", "name = \"p\"\n[[require]]\nname = \"dep\"\npath = \"dep\"\n[[lean_lib]]\nname = \"P\"\n".into()),
        ("P.lean", "import Dep.Top\nimport Dep.Simp\ndef p := top\n".into()),
        ("dep/lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n").to_owned()),
        ("dep/lakefile.toml", "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n".into()),
        ("dep/Dep/Low.lean", "import Lean\ndef low := 1\nnotation \"LOW\" => low\n".into()),
        ("dep/Dep/Top.lean", format!("import Dep.Low\n/-- top -/\ndef top := LOW + 1\ninstance : Inhabited (Fin 7) := ⟨3⟩\nprivate def own := top\nnotation \"TOP\" => top\n#eval (TOP, own)\n{name}")),
        ("dep/Dep/Simp.lean", "import Dep.Low\n@[simp] theorem low_eq : low = 1 := rfl\n".into()),
        ("Low.lean", format!("import Dep.Low\n#eval LOW\n#check top\n#eval TOP\n#eval (default : Fin 7)\nexample : low = 1 := by simp\ndef top := 5\n#eval top\n#print top\n{name}")),
        ("Again.lean", "import Dep.Low\nimport Dep.Simp\nexample : low = 1 := by simp\ntheorem low_eq : low = 1 := rfl\ndef own := 3\n#eval own\n".into()),
        ("Warm.lean", "import Dep.Top\nimport Dep.Simp\ntheorem warm : top = 2 := by simp [top]\n".into()),
        ("Loads.lean", "import Dep.Low\nopen Lean\n#eval show CoreM Unit from do IO.println (← getEnv).header.moduleNames.back?\n".into()),
        ("Dep/Top.lean", format!("import Dep.Low\nexample : False := True.intro\n#check top\n{name}")),
        ("Dep/Simp.lean", format!("import Dep.Low\nexample : low = 1 := by simp\n{name}")),
    ] {
        let path = root.join("p").join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, source).unwrap();
    }
    let run = |bin: &std::path::Path, dir: &str, args: &[&str]| {
        let mut command = Command::new(bin);
        command.env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache()).current_dir(root.join("p").join(dir)).args(args)
            .env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false").env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        let output = run_fixture_command(&mut command);
        (output.status.code(), String::from_utf8_lossy(&output.stdout).into_owned(), String::from_utf8_lossy(&output.stderr).into_owned())
    };
    assert_eq!(run(&stock, "", &["update"]).0, Some(0));
    for bin in [&stock, &leap] { let built = run(bin, "", &["build", "P"]); assert_eq!(built.0, Some(0), "{built:?}"); }
    let sets = || {
        let mut sets: Vec<_> = fs::read_dir(leap_home.join(".cache/leap/sets")).unwrap().map(|e| e.unwrap().file_name()).collect();
        sets.sort();
        sets
    };
    // A file with all of the set's imports leaves the set ready, which a build of so few modules does not.
    assert_eq!(run(&leap, "", &["env", "lean", "Warm.lean"]), (Some(0), String::new(), String::new()));
    let before = sets();
    // The project imports less from here on, without a build: a file's plan has no more than the file imports.
    fs::write(root.join("p/P.lean"), "import Dep.Low\n").unwrap();
    let is_wider = || fs::read_dir(root.join("p/.lake/leap/dep-memos")).is_ok_and(|mut memos| memos.any(|memo| memo.unwrap().file_name().to_string_lossy().ends_with("-wider.json")));
    for (dir, file) in [("", "Low.lean"), ("", "Again.lean"), ("", "Loads.lean"), ("", "dep/Dep/Top.lean"), ("", "dep/Dep/Low.lean"), ("scripts", "../dep/Dep/Top.lean")] {
        fs::create_dir_all(root.join("p").join(dir)).unwrap();
        let of = |bin: &std::path::Path| if dir.is_empty() { run(bin, dir, &["env", "lean", file]) } else { run(bin, dir, &["-d", "..", "env", "lean", file]) };
        assert_eq!(of(&leap), of(&stock), "{dir} {file}");
        assert_eq!(sets(), before, "{file} made a set of its own");
        assert!(is_wider(), "{file} was not checked over a wider set");
    }
    // Files whose name is that of a module of the set, each after one with the same imports that is checked over the set: scratch files with an
    // error, and the dependency's own as `lean` names it from the package's directory.
    let own = root.join("p/dep/Dep/Top.lean").display().to_string();
    for (module, dir, args) in [("Dep.Top", "", vec!["env", "lean", "Dep/Top.lean"]), ("Dep.Simp", "", vec!["env", "lean", "Dep/Simp.lean"]), ("Dep.Top", "dep", vec!["-d", "..", "env", "lean", own.as_str()])] {
        for set in sets().into_iter().filter(|set| !before.contains(set)) { fs::remove_dir_all(leap_home.join(".cache/leap/sets").join(set)).unwrap(); }
        fs::remove_dir_all(root.join("p/.lake/leap/dep-memos")).unwrap();
        assert_eq!(run(&leap, "", &["env", "lean", "Low.lean"]), run(&stock, "", &["env", "lean", "Low.lean"]));
        assert!(sets() == before && is_wider(), "the file before {module} was not checked over the wider set");
        let expected = run(&stock, dir, &args);
        assert!(expected.1.contains(&format!("{module}\n")), "{expected:?}");
        for _ in 0..2 { assert_eq!(run(&leap, dir, &args), expected, "{dir} {args:?}"); }
    }
    // The dependency's own file with options is not the set's module: it is checked, also with an error since the set was made.
    let top = root.join("p/dep/Dep/Top.lean");
    let source = fs::read_to_string(&top).unwrap();
    fs::remove_dir_all(root.join("p/.lake/leap/dep-memos")).unwrap();
    for (source, code) in [(source.clone(), 0), (format!("{source}example : top = 3 := rfl\n"), 1)] {
        for set in sets().into_iter().filter(|set| !before.contains(set)) { fs::remove_dir_all(leap_home.join(".cache/leap/sets").join(set)).unwrap(); }
        fs::write(&top, source).unwrap();
        for _ in 0..2 {
            for (bin, args) in [(&stock, ["lean", "dep/Dep/Top.lean", "--", "-DmaxRecDepth=600"]), (&leap, ["lean", "dep/Dep/Top.lean", "--", "-DmaxRecDepth=600"])] {
                let (status, out, err) = run(bin, "", &args);
                assert!(status == Some(code) && out.contains("(2, 2)") && out.contains("Dep.Top\n") && out.contains("error: ") == (code == 1), "{status:?} {out}\n{err}");
            }
        }
    }
}

/// `lake env lean [--run] FILE` and `lake lean FILE` print what stock's print, for a file that has messages, an error, no
/// `main`, an import of no package or one that is not built, in a workspace without a manifest too. leap's own are the jobs'
/// numbers and times and a hint below Lean's message.
#[test]
fn lean_prints_what_stock_prints() {
    use std::fs;
    let fixture = Project::temporary("lean-output");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    for name in ["stock", "leap", "built"] {
        for (path, source) in [
            ("dep/lean-toolchain", toolchain),
            ("dep/lakefile.toml", "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n[[lean_lib]]\nname = \"Far\"\n"),
            ("dep/Dep.lean", "def dep := 1\n"),
            ("dep/Dep/Other.lean", "def other := 1\n"),
            ("dep/Far.lean", "def far := 1\n"),
            ("p/lean-toolchain", toolchain),
            ("p/lakefile.toml", "name = \"p\"\ndefaultTargets = [\"Lib\"]\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n[[lean_lib]]\nname = \"Lib\"\n"),
            ("p/Lib/Sub.lean", "import Dep\ndef sub := dep\n#eval sub\n"),
            ("p/Lib.lean", "import Lib.Sub\ndef main : IO Unit := IO.println s!\"lib {sub}\"\n"),
            ("p/scripts/Over.lean", "/-! Over the library. -/\nimport Lib\nimport Nope\n"),
            ("p/scripts/Uses.lean", "-- Uses it.\nimport Lib.Sub\n#eval sub + 1\ndef main : IO Unit := IO.println s!\"uses {sub}\"\n"),
            ("p/scripts/Other.lean", "import Dep\nimport Dep.Other\n"),
            ("p/scripts/Gone.lean", "import Dep.Gone\n#check doesNotExist\n"),
            ("p/scripts/DepGone.lean", "import Dep\nimport Dep.Gone\n"),
            ("p/Lib/Gone.lean", "import Lib.Sub\nimport Dep.Gone\n"),
            ("p/scripts/Far.lean", "import Far\n#eval far\n"),
            ("p/scripts/Missing.lean", "import Nope.Such\ndef main : IO Unit := pure ()\n"),
            ("p/scripts/Says.lean", "#eval 7\ndef unused (n : Nat) : Nat := 1\ndef main (args : List String) : IO UInt32 := do IO.println s!\"ran {args}\"; return 3\n"),
            ("p/scripts/Err.lean", "#eval 7\n#check nope\ndef main : IO Unit := IO.println \"ran\"\n"),
            ("p/scripts/NoMain.lean", "#eval 7\n"),
            ("p/scripts/Env.lean", "#eval IO.getEnv \"SAMPLE\"\ndef main : IO Unit := pure ()\n"),
            ("p/scripts/Spawn.lean", "#eval do IO.print (← IO.Process.run { cmd := \"sh\", args := #[\"-c\", \"echo $SAMPLE\"] })\ndef main : IO Unit := pure ()\n"),
            ("p/scripts/Writes.lean", "#eval IO.FS.writeFile \"written.txt\" \"x\"\ndef main : IO Unit := pure ()\n"),
            ("p/scripts/Pure.lean", "#eval 7654320 + 1\n"),
            ("p/scripts/Reads.lean", "#eval IO.FS.readFile \"sample.txt\"\ndef main : IO Unit := IO.println \"read\"\n"),
        ] {
            let path = root.join(name).join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, source).unwrap();
        }
    }
    let run = |name: &str, bin: &std::path::Path, args: &[&str], sample: &str| {
        let mut command = Command::new(bin);
        command.env("SAMPLE", sample).env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache())
            .current_dir(root.join(name).join("p")).args(args).env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false")
            .env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        let output = run_fixture_command(&mut command);
        let place = root.join(name).display().to_string();
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).replace(&place, "ROOT").replace("\n\nHint: `leap", "\nHint: `leap");
        let lines = |text: String| text.lines().filter(|l| !l.starts_with("Hint: `leap") && !l.contains("] Built ") && !l.contains("] Replayed ")).map(str::to_owned).collect::<Vec<_>>();
        (output.status.code(), lines(text(&output.stdout)), lines(text(&output.stderr)))
    };
    // Lake says that it makes a manifest where there is none.
    let without_manifest = [
        &["env", "lean", "--run", "scripts/Says.lean", "x", "y"][..],
        &["env", "lean", "--run", "scripts/Missing.lean"],
        &["env", "lean", "scripts/Missing.lean"],
        &["env", "lean", "scripts/Uses.lean"],
    ];
    let mut differ = Vec::new();
    for (args, manifest) in [
        &["env", "lean", "scripts/Says.lean"][..],
        &["env", "lean", "scripts/Over.lean"],
        &["env", "lean", "scripts/Uses.lean"],
        &["env", "lean", "Lib.lean"],
        &["env", "lean", "--run", "scripts/Uses.lean"],
        &["env", "lean", "scripts/Missing.lean"],
        &["env", "lean", "--run", "scripts/Missing.lean"],
        &["lean", "scripts/Missing.lean"],
        &["lean", "scripts/Uses.lean"],
        &["env", "lean", "scripts/Uses.lean"],
        &["env", "lean", "--run", "scripts/Uses.lean"],
        &["env", "lean", "scripts/Other.lean"],
        &["env", "lean", "--run", "scripts/Other.lean"],
        &["env", "lean", "scripts/Gone.lean"],
        &["env", "lean", "--run", "scripts/Gone.lean"],
        &["env", "lean", "scripts/DepGone.lean"],
        &["env", "lean", "--run", "scripts/DepGone.lean"],
        &["env", "lean", "Lib/Gone.lean"],
        &["lean", "scripts/Far.lean"],
        &["env", "lean", "scripts/Uses.lean"],
        &["lean", "scripts/Uses.lean"],
        &["lean", "scripts/Over.lean"],
        &["lean", "Lib/Sub.lean"],
        &["lean", "scripts/Err.lean"],
        &["lean", "scripts/Says.lean"],
        &["lean", "scripts/Says.lean", "--", "-DprintMessageEndPos=true"],
        &["env", "lean", "scripts/Uses.lean"],
        &["env", "lean", "scripts/Err.lean"],
        &["env", "lean", "--run", "scripts/Uses.lean"],
        &["env", "lean", "--run", "scripts/Says.lean", "x", "y"],
        &["env", "lean", "--run", "scripts/Says.lean"],
        &["env", "lean", "--run", "scripts/Err.lean"],
        &["env", "lean", "--run", "scripts/NoMain.lean"],
    ].into_iter().map(|args| (args, true)).chain(without_manifest.into_iter().map(|args| (args, false))) {
        if !manifest {
            for name in ["stock", "leap"] { fs::remove_file(root.join(name).join("p/lake-manifest.json")).unwrap(); }
        }
        let (expected, got) = (run("stock", &stock, args, ""), run("leap", &leap, args, ""));
        if got != expected { differ.push(format!("{args:?}\n  stock: {expected:#?}\n  leap: {got:#?}")); }
    }
    // A default target that cannot be planned is not the file's error.
    for name in ["bare-stock", "bare-leap"] {
        let dir = root.join(name).join("p");
        fs::create_dir_all(&dir).unwrap();
        for (path, source) in [
            ("lean-toolchain", toolchain),
            ("lakefile.toml", "name = \"ws\"\ndefaultTargets = [\"Root\"]\n[[lean_lib]]\nname = \"Root\"\n"),
            ("Scratch.lean", "import Missing\n"),
        ] {
            fs::write(dir.join(path), source).unwrap();
        }
        assert_eq!(run(name, &stock, &["update"], "").0, Some(0));
    }
    for args in [&["env", "lean", "Scratch.lean"][..], &["env", "lean", "--run", "Scratch.lean"], &["lean", "Scratch.lean"]] {
        let (expected, got) = (run("bare-stock", &stock, args, ""), run("bare-leap", &leap, args, ""));
        if got != expected { differ.push(format!("{args:?} without its default target\n  stock: {expected:#?}\n  leap: {got:#?}")); }
    }
    // leap reads what stock built.
    let (code, ..) = run("built", &stock, &["build"], "");
    assert_eq!(code, Some(0));
    for args in [&["env", "lean", "--run", "scripts/Uses.lean"][..], &["env", "lean", "scripts/Uses.lean"], &["env", "lean", "--run", "Lib.lean"]] {
        let (expected, got) = (run("built", &stock, args, ""), run("built", &leap, args, ""));
        if got != expected { differ.push(format!("{args:?} over stock's build\n  stock: {expected:#?}\n  leap: {got:#?}")); }
    }
    // A script that has run before is elaborated again when what its elaboration reads has changed.
    for (file, sample, text) in [("Env", "A", "one"), ("Env", "B", "one"), ("Spawn", "A", "one"), ("Spawn", "B", "one"), ("Reads", "", "one"), ("Reads", "", "one"), ("Reads", "", "two")] {
        for name in ["stock", "leap"] { fs::write(root.join(name).join("p/sample.txt"), text).unwrap(); }
        let file = format!("scripts/{file}.lean");
        for args in [&["env", "lean", "--run", &file][..], &["env", "lean", &file], &["lean", &file]] {
            let (expected, got) = (run("stock", &stock, args, sample), run("leap", &leap, args, sample));
            if got != expected { differ.push(format!("{args:?} {sample} {text}\n  stock: {expected:#?}\n  leap: {got:#?}")); }
        }
    }
    assert!(differ.is_empty(), "{}", differ.join("\n"));
    // What a file does outside the process it does each time.
    for args in [&["env", "lean", "scripts/Writes.lean"][..], &["env", "lean", "--run", "scripts/Writes.lean"], &["lean", "scripts/Writes.lean"]] {
        for _ in 0..2 {
            let (code, out, err) = run("leap", &leap, args, "");
            assert_eq!(code, Some(0), "{out:?} {err:?}");
            fs::remove_file(root.join("leap/p/written.txt")).unwrap_or_else(|e| panic!("{args:?} wrote nothing: {e}"));
        }
    }
    // The result of one that only computes is kept, whatever leap itself reads while it elaborates a file: a later run prints
    // what the cache has, here with a mark.
    let pure = &["env", "lean", "scripts/Pure.lean"];
    let (code, out, _) = run("leap", &leap, pure, "");
    assert_eq!((code, out), (Some(0), vec!["7654321".to_owned()]));
    let mut marked = 0;
    for entry in fs::read_dir(leap_home.join(".cache/leap/index")).unwrap() {
        let path = entry.unwrap().path();
        let text = fs::read_to_string(&path).unwrap();
        if text.contains("7654321") {
            fs::write(&path, text.replace("7654321", "7654321 kept")).unwrap();
            marked += 1;
        }
    }
    assert!(marked > 0, "no cache entry of the file");
    let (code, out, _) = run("leap", &leap, pure, "");
    assert_eq!((code, out), (Some(0), vec!["7654321 kept".to_owned()]));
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

/// Restoring a module artifact in a lanes build keeps imported theorem proofs lazy (`K_LAZY_EXPR` in
/// `TheoremVal.value`) and materializes the exact proof expression when Lean meta code observes it.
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
  -- Observing `val.value` forces the lazy `K_LAZY_EXPR` handle to decode the proof from the mapped `.oleap`.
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

/// A workspace capture omits its root. The root's replay must survive a lost kernel
/// so that a later module can still use its theorem after the restart.
#[test]
fn a_killed_kernel_recovers_a_projected_workspace_root() {
    use std::os::unix::process::CommandExt;

    let project = Project::temporary("CompPoly");
    let dir = &project.0;
    let write = |path: &str, body: &str| std::fs::write(dir.join(path), body).unwrap();
    write("lean-toolchain", include_str!("../../lean-meta/lean-toolchain"));
    write("lakefile.toml", "name = \"CompPoly\"\n[[lean_lib]]\nname = \"CompPoly\"\n");
    for subdir in ["Bytes", "Classes", "Option"] {
        std::fs::create_dir_all(dir.join("CompPoly/Data").join(subdir)).unwrap();
    }
    // A cold capture requires at least 256 installed workspace modules.
    let mut imports = String::from("module\n");
    for i in 0..256 {
        write(&format!("CompPoly/Data/A{i}.lean"), &format!("module\npublic def part{i} := {i}\n"));
        imports.push_str(&format!("public import CompPoly.Data.A{i}\n"));
    }
    write("CompPoly/Data/Bytes/Bias.lean", &imports);
    write("CompPoly/Data/Classes/LawfulBEq.lean",
        "module\npublic import CompPoly.Data.Bytes.Bias\npublic theorem checkpointFixtureUsesDup : 2 + 2 = 4 := rfl\n");
    write("CompPoly/Data/Option/Lemmas.lean", include_str!("../fixtures/kernel_host_killed_once.lean"));
    write("CompPoly.lean", "import CompPoly.Data.Option.Lemmas\nexample : 2 + 2 = 4 := checkpointFixtureAfterKill\n");

    let build = |target: &str| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_leap-elab"));
        cmd.arg0("leap").args(["build", "--offline", "--no-olean", "-j", "3", target]).current_dir(dir)
            .env("HOME", dir).env("LEAP_TOOLCHAIN", toolchain_set()).env("LEAP_NATIVE", "off")
            .env_remove("LEAP_BUILD_CACHE").env("LEAP_LOG_STARTUP", "1")
            .env("LEAP_NO_INSTR", "1").env("LEAP_TEST_KILL_KERNEL_ONCE", dir);
        let output = run_fixture_command(&mut cmd);
        assert!(output.status.success(), "{}\n{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
    };
    build("+CompPoly.Data.Classes.LawfulBEq");
    build("+CompPoly");
    let log = std::fs::read_to_string(dir.join(".lake/leap/build.log")).unwrap();
    assert!(dir.join("killed").is_file(), "{log}");
    assert!(log.contains("kernel.image: projected") && log.contains("replaying 1"), "{log}");
    assert!(log.contains("starting one from its sources"), "{log}");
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

/// Auxiliary declarations queued during a Lean command survive a speculative rollback even when a nested Lean callback
/// ran `commit_command_aux` inside the rolled-back branch.
#[test]
fn command_aux_survives_speculative_commit_rollback() {
    check_project(&[("Aeneas", include_str!("../fixtures/command_aux_backtrack.lean"))]);
}

/// Two parallel `leap build` runs in separate worktrees sharing one `~/.cache/leap` at default parallelism both pass
/// cleanly without kernel import races, duplicate-module errors, or skipped kernel restages.
#[test]
fn concurrent_worktree_builds_sharing_user_cache_both_pass() {
    use std::fs;
    let fixture = Project::temporary("concurrent-worktrees");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let lakefile = "import Lake\nopen Lake DSL\n\npackage shared\n\n@[default_target]\nlean_lib Shared\n";
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");

    let mut files: Vec<(String, String)> = vec![
        ("lean-toolchain".into(), toolchain.into()),
        ("lakefile.lean".into(), lakefile.into()),
        ("Shared/Base.lean".into(), "def sharedBase : Nat := 7\n".into()),
    ];
    for i in 0..6 {
        files.push((
            format!("Shared/Mid{i}.lean"),
            format!("import Shared.Base\ndef sharedMid{i} : Nat := sharedBase + {i}\n"),
        ));
    }
    for i in 0..6 {
        let j = (i + 1) % 6;
        files.push((
            format!("Shared/Hi{i}.lean"),
            format!("import Shared.Mid{i}\nimport Shared.Mid{j}\ndef sharedHi{i} : Nat := sharedMid{i} + sharedMid{j}\n"),
        ));
    }
    let mut top = String::new();
    for i in 0..6 {
        top.push_str(&format!("import Shared.Hi{i}\n"));
    }
    top.push_str("theorem sharedTop : sharedHi0 + sharedHi1 + sharedHi2 + sharedHi3 + sharedHi4 + sharedHi5 = 114 := rfl\n");
    files.push(("Shared.lean".into(), top));

    let ws1 = root.join("wt1");
    let ws2 = root.join("wt2");
    for ws in [&ws1, &ws2] {
        fs::create_dir_all(ws.join("Shared")).unwrap();
        for (rel, body) in &files {
            fs::write(ws.join(rel), body).unwrap();
        }
    }

    let spawn_build = |ws: &std::path::Path| {
        let mut command = Command::new(&leap);
        command.env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_KERNEL_RESTAGE_BYTES", "1")
            .env_remove("LEAP_BUILD_LANES")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .current_dir(ws)
            .args(["build"]);
        command
    };

    // Launch both worktrees simultaneously on the same shared user cache (with a slight stagger on the second so its
    // lanes encounter mid-build cache hits written by the first worktree).
    let (out1, out2) = std::thread::scope(|s| {
        let h1 = s.spawn(|| {
            let mut c = spawn_build(&ws1);
            run_fixture_command(&mut c)
        });
        let h2 = s.spawn(|| {
            std::thread::sleep(std::time::Duration::from_millis(150));
            let mut c = spawn_build(&ws2);
            run_fixture_command(&mut c)
        });
        (h1.join().unwrap(), h2.join().unwrap())
    });

    for (label, ws, output) in [("wt1", &ws1, out1), ("wt2", &ws2, out2)] {
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        let log = fs::read_to_string(ws.join(".lake/leap/build.log")).unwrap_or_default();
        assert!(output.status.success(), "{label} failed:\nstdout:\n{stdout}\nstderr:\n{stderr}\nlog:\n{log}");
        assert!(!stdout.contains("kernel artifact import is not installed"), "{label} stdout:\n{stdout}");
        assert!(!stderr.contains("kernel artifact import is not installed"), "{label} stderr:\n{stderr}");
        assert!(!log.contains("kernel artifact import is not installed"), "{label} log:\n{log}");
        assert!(!stdout.contains("is entered already"), "{label} stdout:\n{stdout}");
        assert!(!stderr.contains("is entered already"), "{label} stderr:\n{stderr}");
        assert!(!log.contains("is entered already"), "{label} log:\n{log}");
        assert!(!log.contains("must contain exactly the requested modules in replay order"), "{label} log:\n{log}");
    }
}

/// A build keeps a module where Lake keeps it, in the same checkout, and in another one where Lake's artifact cache would: a file
/// that its linters read (as Mathlib's header linter reads the library's root in each module), a listed directory and its path
/// do not count (#547). A changed input of its library does. leap also builds a module again when a file that its commands read
/// changed, and one that holds its checkout's path is that checkout's own. `leap lean FILE` elaborates FILE when anything it saw
/// changed. `leap clean` makes the next build build the project's modules, not its dependencies'.
#[test]
fn builds_keep_the_modules_that_lake_keeps() {
    use std::fs;
    use std::path::Path;
    let fixture = Project::temporary("lake_keeps");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let rules = r#"import Lean
open Lean Elab Command
def rulesLinter : Linter where
  name := `rulesLinter
  run := fun stx => do
    unless stx.isOfKind ``Lean.Parser.Command.declaration do return
    let some dir := (System.FilePath.mk (← getFileName)).parent | return
    let some root := dir.parent | return
    if (← IO.FS.readFile (dir.withExtension "lean")).isEmpty then return
    logInfo m!"rules: {(← IO.FS.readFile (root / "rules.txt")).trimAscii}"
initialize addLinter rulesLinter
"#;
    let data = r#"import Lean
open Lean Elab Command
def data := include_str "../data.txt"
run_cmd do
  let scratch ← IO.FS.withTempFile fun h p => do h.putStr "scratch"; h.flush; IO.FS.readFile p
  logInfo m!"table: {(← IO.FS.readFile "table.txt").trimAscii}, {scratch}"
"#;
    let own = r#"import Lean
open Lean Elab Term
elab "path%" : term => return mkStrLit (← getFileName)
def path := path%
"#;
    let length = r#"import Lean
open Lean Elab Command
run_cmd do logInfo m!"length: {(← getFileName).length}, files: {(← System.FilePath.readDir "listed").size}"
"#;
    let lakefile = r#"name = "app"
defaultTargets = ["App", "Gen"]
[[require]]
name = "dep"
path = "packages/dep"
[[lean_lib]]
name = "App"
[[lean_lib]]
name = "Gen"
needs = ["input"]
[[input_file]]
name = "input"
path = "gen.txt"
text = true
"#;
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    let checkout = |name: &str| {
        let dir = root.join(name);
        for d in ["App", "listed", "packages/dep/Dep"] { fs::create_dir_all(dir.join(d)).unwrap(); }
        for (file, text) in [
            ("lean-toolchain", toolchain), ("lakefile.toml", lakefile), ("packages/dep/lean-toolchain", toolchain),
            ("packages/dep/lakefile.toml", "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n"),
            ("packages/dep/Dep.lean", "import Dep.Rules\nimport Dep.Linted\n"), ("packages/dep/Dep/Rules.lean", rules),
            ("packages/dep/Dep/Linted.lean", "import Dep.Rules\ndef linted := 1\n"), ("packages/dep/rules.txt", "one"),
            ("App/A.lean", "import Dep.Linted\ndef valA := 1\n"), ("App/Data.lean", data), ("App/Own.lean", own), ("App/Length.lean", length),
            ("App.lean", "import App.A\nimport App.Data\nimport App.Own\nimport App.Length\n"), ("Gen.lean", "def gen := 1\n"),
            ("rules.txt", "one"), ("data.txt", "one"), ("table.txt", "one"), ("gen.txt", "one"), ("listed/x", ""),
        ] {
            fs::write(dir.join(file), text).unwrap();
        }
        dir
    };
    let run = |dir: &Path, args: &[&str]| -> String {
        let out = run_fixture_command(Command::new(&leap).current_dir(dir).args(args).env("HOME", &leap_home).env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache()).env("LAKE_NO_CACHE", "1").env("LEAP_NATIVE", "off").env("LEAP_NO_INSTR", "1")
            .env_remove("LEAP_BUILD_LANES").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH"));
        let text = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "{args:?} in {}:\n{text}", dir.display());
        text
    };
    // The modules a build of the default targets builds, and what it prints.
    let build = |dir: &Path| -> (Vec<String>, String) {
        let text = run(dir, &["build", "--no-olean"]);
        let mut built: Vec<String> = text.lines().filter_map(|l| l.split_once("Built ")?.1.split_whitespace().next()).map(str::to_owned).collect();
        built.sort();
        built.dedup();
        (built, text)
    };
    let add_module = |dir: &Path| {
        fs::write(dir.join("App/B.lean"), "import Dep.Linted\ndef valB := 1\n").unwrap();
        fs::write(dir.join("App.lean"), "import App.A\nimport App.B\nimport App.Data\nimport App.Own\nimport App.Length\n").unwrap();
    };
    let first = checkout("first");
    let write = |dir: &Path, file: &str| fs::write(dir.join(file), "two").unwrap();

    let (built, text) = build(&first);
    let own_modules = ["App", "App.A", "App.Data", "App.Length", "App.Own", "Gen"];
    assert!(own_modules.iter().all(|m| built.iter().any(|b| b == m)), "{text}");
    assert!(text.contains("rules: one") && text.contains("table: one, scratch") && text.contains("files: 1"), "{text}");
    add_module(&first);
    let (built, text) = build(&first);
    assert_eq!(built, ["App", "App.B"], "the root file, which the linter reads in each module:\n{text}");
    write(&first, "rules.txt");
    write(&first, "listed/y");
    let (built, text) = build(&first);
    assert!(built.is_empty() && text.contains("rules: one") && text.contains("files: 1"), "{text}");
    assert!(run(&first, &["lean", "App/A.lean"]).contains("rules: two"));
    assert!(run(&first, &["lean", "App/Length.lean"]).contains("files: 2"));
    let (built, text) = build(&first);
    assert!(built.is_empty() && text.contains("rules: one") && text.contains("files: 1"), "after `lean`:\n{text}");
    for (file, modules) in [("table.txt", vec!["App.Data"]), ("data.txt", vec!["App", "App.Data"]), ("gen.txt", vec!["Gen"])] {
        write(&first, file);
        let (built, text) = build(&first);
        assert_eq!(built, modules, "{file}:\n{text}");
    }

    // Another checkout with the same inputs, over the same cache.
    let second = checkout("second-one");
    add_module(&second);
    for file in ["table.txt", "data.txt", "gen.txt"] { write(&second, file); }
    let (built, text) = build(&second);
    assert_eq!(built, ["App", "App.Own"], "{text}");
    fs::write(second.join("Own.lean"), "import App.Own\n#eval path\n").unwrap();
    let text = run(&second, &["lean", "Own.lean"]);
    assert!(text.contains("second-one/App/Own.lean"), "{text}");
    for dir in [&first, &second] {
        let (built, text) = build(dir);
        assert!(built.is_empty(), "{}:\n{text}", dir.display());
    }

    run(&first, &["clean"]);
    let (built, text) = build(&first);
    assert_eq!(built, ["App", "App.A", "App.B", "App.Data", "App.Length", "App.Own", "Gen"], "{text}");
    assert!(text.contains("rules: two") && text.contains("files: 2"), "{text}");
}

/// A conversion of stock's build is taken again only with the inputs of the module's library that stock built it with: when one
/// changed since, leap builds the module, as Lake does, also with stock's files as they were. An importer sees the new one.
#[test]
fn a_converted_module_follows_its_librarys_inputs() {
    use std::fs;
    let fixture = Project::temporary("converted_inputs");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let app = root.join("app");
    fs::create_dir_all(&app).unwrap();
    for (file, text) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("lakefile.toml", "name = \"app\"\ndefaultTargets = [\"Use\"]\n[[lean_lib]]\nname = \"Gen\"\nneeds = [\"input\"]\n[[lean_lib]]\nname = \"Use\"\n\
            [[input_file]]\nname = \"input\"\npath = \"gen.txt\"\ntext = true\n"),
        ("Gen.lean", "module\npublic def gen : String := include_str \"gen.txt\"\n"),
        ("Use.lean", "module\npublic import Gen\npublic meta import Gen\n#eval IO.println s!\"gen: {gen}\"\n"),
        ("gen.txt", "one"),
    ] {
        fs::write(app.join(file), text).unwrap();
    }
    let run = |bin: &std::path::Path, home: &std::path::Path| -> String {
        let out = run_fixture_command(Command::new(bin).current_dir(&app).arg("build").env("HOME", home).env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache()).env("LAKE_NO_CACHE", "1").env("LEAP_NATIVE", "off").env("LEAP_NO_INSTR", "1")
            .env_remove("LEAP_BUILD_LANES").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH"));
        let text = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "{text}");
        text
    };
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    assert!(run(&stock, &leap_home).contains("gen: one"));
    let text = run(&leap, &leap_home);
    assert!(text.contains("Converted Gen") && text.contains("Converted Use") && text.contains("gen: one"), "{text}");
    let text = run(&leap, &leap_home);
    assert!(!text.contains("Built ") && text.contains("gen: one"), "{text}");
    fs::write(app.join("gen.txt"), "two").unwrap();
    let text = run(&leap, &leap_home);
    assert!(text.contains("Built Gen") && text.contains("Built Use") && text.contains("gen: two"), "{text}");
    // Stock's build is up to date again.
    fs::write(app.join("gen.txt"), "one").unwrap();
    let text = run(&leap, &leap_home);
    assert!(!text.contains("Built ") && text.contains("gen: one"), "{text}");
    let text = run(&stock, &leap_home);
    assert!(!text.contains("Built ") && text.contains("gen: one"), "{text}");
}

/// Lean code that ends the process, with whatever status, ends the build of its module: it does not run again.
#[test]
fn a_module_that_ends_the_process_is_built_once() {
    use std::fs;
    let fixture = Project::temporary("module_ends_process");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let app = root.join("app");
    fs::create_dir_all(&app).unwrap();
    fs::write(app.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    fs::write(app.join("lakefile.toml"), "name = \"app\"\n[[lean_lib]]\nname = \"App\"\n").unwrap();
    for status in [1, 75, 76, 77] {
        let _ = fs::remove_file(app.join("runs.txt"));
        fs::write(app.join("App.lean"), format!("import Lean\nopen Lean Elab Command\nrun_cmd do\n  IO.FS.withFile \"runs.txt\" .append (·.putStrLn \"run\")\n  IO.Process.exit (α := Unit) {status}\n")).unwrap();
        let out = run_fixture_command(Command::new(&leap).current_dir(&app).args(["build", "--no-olean", "App"]).env("HOME", &leap_home).env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1").env("LEAP_NATIVE", "off").env("LEAP_NO_INSTR", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH"));
        let text = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(!out.status.success(), "status {status}: {text}");
        assert_eq!(fs::read_to_string(app.join("runs.txt")).unwrap_or_default(), "run\n", "status {status}: {text}");
    }
}

/// Lean runs a command's linters as tasks of their own: the auxiliary declaration names after a linted command are stock's,
/// with one lane and with the default lanes.
#[test]
fn linted_commands_keep_the_auxiliary_names_after_them() {
    use std::fs;
    let fixture = Project::temporary("file-name-probe-aux-names");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let ws = root.join("ws");
    fs::create_dir_all(ws.join("App")).unwrap();
    fs::write(ws.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    fs::write(ws.join("lakefile.lean"), "import Lake\nopen Lake DSL\n\npackage app\n\n@[default_target]\nlean_lib App\n").unwrap();
    // Stock Lean 4.36 names the matcher `f.match_1` and the auxiliary declaration after `f` `match_5`.
    let source = "module\npublic meta import Lean.Elab.Tactic.BuiltinTactic\npublic section\ndef f : Nat → Nat\n  | 0 => 1\n  | _ => 2\nrun_meta do Lean.logInfo (toString (← Lean.mkAuxDeclName `match))\n";
    for (module, lanes) in [("Probe", Some("1")), ("ProbeLanes", None)] {
        fs::write(ws.join(format!("App/{module}.lean")), source).unwrap();
        let mut command = Command::new(&leap);
        command
            .env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_NATIVE", "off")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .current_dir(&ws)
            .args(["build", &format!("App.{module}")]);
        match lanes {
            Some(n) => command.env("LEAP_BUILD_LANES", n),
            None => command.env_remove("LEAP_BUILD_LANES"),
        };
        let out = run_fixture_command(&mut command);
        assert!(
            out.status.success(),
            "App.{module} failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
        let messages = fs::read_to_string(ws.join(format!(".lake/leap/build/App.{module}.messages"))).unwrap_or_default();
        assert!(
            messages.contains(&format!("_private.App.{module}.0.match_5")),
            "App.{module} (lanes {lanes:?}) must name the auxiliary declaration as stock does:\n{messages}",
        );
    }
}

/// When a ready wave of modules whose `module_key`s are already in the user cache (`!unrecorded`) all miss the cache
/// because a shared import was rebuilt with a new artifact/interface, `publish_cached` must return `true` after marking
/// them uncached so `install` settles their imports (including cached siblings) before lane claim.
#[test]
fn uncached_importer_after_rebuild_settles_cached_sibling_import() {
    use std::fs;
    let fixture = Project::temporary("publish-cached-install");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    let lakefile = "import Lake\nopen Lake DSL\n\npackage app\n\n@[default_target]\nlean_lib App\n";
    let cached_src = "def cachedVal : Nat := 10\n";

    let ws1 = root.join("wt1");
    let ws2 = root.join("wt2");
    for (ws, dyn_val) in [(&ws1, "1"), (&ws2, "2")] {
        fs::create_dir_all(ws.join("App")).unwrap();
        fs::write(ws.join("lean-toolchain"), toolchain).unwrap();
        fs::write(ws.join("lakefile.lean"), lakefile).unwrap();
        fs::write(ws.join("App/Dyn.lean"), format!("def dynVal : Nat := {dyn_val}\n")).unwrap();
        fs::write(ws.join("App/Cached.lean"), cached_src).unwrap();
        let mut root_imports = String::new();
        for i in 0..12 {
            fs::write(
                ws.join(format!("App/Top{i}.lean")),
                format!("import App.Dyn\nimport App.Cached\ndef topVal{i} : Nat := dynVal + cachedVal + {i}\n"),
            )
            .unwrap();
            root_imports.push_str(&format!("import App.Top{i}\n"));
        }
        fs::write(ws.join("App.lean"), root_imports).unwrap();
    }

    let run_build = |ws: &std::path::Path| {
        let mut command = Command::new(&leap);
        command
            .env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_NATIVE", "off")
            .env("LEAP_BUILD_LANES", "2")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .current_dir(ws)
            .args(["build", "App"]);
        run_fixture_command(&mut command)
    };

    let out1 = run_build(&ws1);
    assert!(
        out1.status.success(),
        "wt1 build failed:\n{}\n{}",
        String::from_utf8_lossy(&out1.stdout),
        String::from_utf8_lossy(&out1.stderr),
    );
    let out2 = run_build(&ws2);
    let stdout2 = String::from_utf8_lossy(&out2.stdout);
    let stderr2 = String::from_utf8_lossy(&out2.stderr);
    let log2 = fs::read_to_string(ws2.join(".lake/leap/build.log")).unwrap_or_default();
    assert!(
        out2.status.success(),
        "wt2 build failed:\nstdout:\n{stdout2}\nstderr:\n{stderr2}\nlog:\n{log2}",
    );
}

/// When two sibling modules privately imported into a `module` file independently realize the same
/// equation theorems (e.g. `eq_def` / catch-all `eq_N` whose proofs mention module-private
/// `_sparseCasesOn` auxiliaries), a downstream `module` that adopts those realizations from its
/// imports must not re-submit the adopted constants to the kernel worker as new declarations.
#[test]
fn diamond_private_realizations_reuse_imported_equations() {
    use std::fs;
    let fixture = Project::temporary("diamond-private-realize");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    let lakefile = "import Lake\nopen Lake DSL\n\npackage app\n\n@[default_target]\nlean_lib App\n";

    let ws = root.join("ws");
    fs::create_dir_all(ws.join("App")).unwrap();
    fs::write(ws.join("lean-toolchain"), toolchain).unwrap();
    fs::write(ws.join("lakefile.lean"), lakefile).unwrap();

    fs::write(
        ws.join("App/Base.lean"),
        r#"module

public inductive T where
  | c0 (x : T)
  | c1 (x : T)
  | c2
  | c3
  | c4
  | c5
  | c6
  | c7
  | c8
  | c9

@[expose] public def peel : T → Nat
  | .c0 x => peel x + 1
  | .c1 x => peel x + 2
  | _ => 0
"#,
    )
    .unwrap();

    fs::write(
        ws.join("App/PrivA.lean"),
        r#"module
public import App.Base

theorem privA_eq_def (t : T) : peel t = match t with
  | .c0 x => peel x + 1
  | .c1 x => peel x + 2
  | _ => 0 := peel.eq_def t

theorem privA_catch (t : T) (h : ∀ x, t ≠ T.c0 x) (h2 : ∀ x, t ≠ T.c1 x) : peel t = 0 :=
  peel.eq_3 t h h2
"#,
    )
    .unwrap();

    fs::write(
        ws.join("App/PrivB.lean"),
        r#"module
public import App.Base

theorem privB_eq_def (t : T) : peel t = match t with
  | .c0 x => peel x + 1
  | .c1 x => peel x + 2
  | _ => 0 := peel.eq_def t

theorem privB_catch (t : T) (h : ∀ x, t ≠ T.c0 x) (h2 : ∀ x, t ≠ T.c1 x) : peel t = 0 :=
  peel.eq_3 t h h2
"#,
    )
    .unwrap();

    fs::write(
        ws.join("App/Mid.lean"),
        r#"module
public import App.Base
import App.PrivA
import App.PrivB

public def midTag : Nat := 1
"#,
    )
    .unwrap();

    fs::write(
        ws.join("App/User.lean"),
        r#"module
public import App.Mid

public theorem user_eq_def (t : T) : peel t = match t with
  | .c0 x => peel x + 1
  | .c1 x => peel x + 2
  | _ => 0 := peel.eq_def t

public theorem user_catch (t : T) (h : ∀ x, t ≠ T.c0 x) (h2 : ∀ x, t ≠ T.c1 x) : peel t = 0 :=
  peel.eq_3 t h h2
"#,
    )
    .unwrap();

    fs::write(
        ws.join("App/Downstream.lean"),
        r#"module
public import App.User

public theorem downstream_uses_both (t : T) (h : ∀ x, t ≠ T.c0 x) (h2 : ∀ x, t ≠ T.c1 x) : peel t = 0 := by
  have _ := user_eq_def t
  exact peel.eq_3 t h h2
"#,
    )
    .unwrap();

    let run_build = || {
        let mut command = Command::new(&leap);
        command
            .env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_NATIVE", "off")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .current_dir(&ws)
            .args(["build", "App.Downstream"]);
        run_fixture_command(&mut command)
    };

    let out1 = run_build();
    let stdout1 = String::from_utf8_lossy(&out1.stdout);
    let stderr1 = String::from_utf8_lossy(&out1.stderr);
    assert!(
        out1.status.success(),
        "initial diamond private realization build failed:\nstdout:\n{stdout1}\nstderr:\n{stderr1}",
    );

    // Edit Downstream so User is restored from cache with its adopted realizations.
    fs::write(
        ws.join("App/Downstream.lean"),
        r#"module
public import App.User

public theorem downstream_uses_both (t : T) (h : ∀ x, t ≠ T.c0 x) (h2 : ∀ x, t ≠ T.c1 x) : peel t = 0 := by
  have _ := user_eq_def t
  have _ := user_catch t h h2
  exact peel.eq_3 t h h2
"#,
    )
    .unwrap();

    let out2 = run_build();
    let stdout2 = String::from_utf8_lossy(&out2.stdout);
    let stderr2 = String::from_utf8_lossy(&out2.stderr);
    assert!(
        out2.status.success(),
        "warm diamond private realization build failed:\nstdout:\n{stdout2}\nstderr:\n{stderr2}",
    );
}

/// `subst_core` / `intro_subst_eq` must reject `let`-bound motives (matching Lean's `mkEqNDRec`/`mkEqRec`
/// binder-arity checks) so `unifyEq?` and `nomatch` fall back cleanly on equalities over `let`-declarations.
#[test]
fn nomatch_on_let_bound_equality_rejects_let_motive() {
    use std::fs;
    let fixture = Project::temporary("nomatch-let-eq");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    let lakefile = "import Lake\nopen Lake DSL\n\npackage app\n\n@[default_target]\nlean_lib App\n";

    let ws = root.join("ws");
    fs::create_dir_all(ws.join("App")).unwrap();
    fs::write(ws.join("lean-toolchain"), toolchain).unwrap();
    fs::write(ws.join("lakefile.lean"), lakefile).unwrap();
    fs::write(
        ws.join("App/NomatchLet.lean"),
        r#"inductive Tag where
  | ind (n : Nat)
  | ctor (n : Nat) (m : Nat)
  | recInfo (a b c : Nat)

def consumer (x : Tag)
    (_h1 : ∀ a b c, x = Tag.recInfo a b c → False)
    (_h2 : ∀ n m, x = Tag.ctor n m → False) : Nat :=
  match x with
  | .ind n => n
  | .ctor n m => False.elim (_h2 n m rfl)
  | .recInfo a b c => False.elim (_h1 a b c rfl)

def let_bound_nomatch (n : Nat) : Nat :=
  let c0 : Tag := .ind n
  consumer c0 (fun _ _ _ h => nomatch h) (fun _ _ h => nomatch h)

theorem let_bound_nomatch_with_dep (n : Nat) : True := by
  let c0 : Tag := .ind n
  have hdep : c0 = .ind n := rfl
  let _ := hdep
  have _ : ∀ a b c, c0 = Tag.recInfo a b c → False := fun _ _ _ h => nomatch h
  exact trivial
"#,
    )
    .unwrap();

    let mut command = Command::new(&leap);
    command
        .env("HOME", &leap_home)
        .env("XDG_CACHE_HOME", leap_home.join(".cache"))
        .env("ELAN_HOME", &elan)
        .env("LEAP_BUILD_CACHE", run_cache())
        .env("LAKE_NO_CACHE", "1")
        .env("LEAP_NATIVE", "off")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH")
        .current_dir(&ws)
        .args(["build", "App.NomatchLet"]);
    let out = run_fixture_command(&mut command);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "nomatch_on_let_bound_equality_rejects_let_motive failed:\nstdout:\n{stdout}\nstderr:\n{stderr}",
    );
}

/// `addDecl` of an inductive declaration refuses a type or constructor with metavariables, free variables or a
/// `_nested` name with stock's exception, before any other check and whatever the parameter count
/// (`environment::add_inductive`).
#[test]
fn inductive_declaration_terms_are_checked_first() {
    check_project(&[("Aeneas", include_str!("../fixtures/inductive_term_checks.lean"))]);
}

/// `addDecl` of an inductive declaration refuses loose bound variables in a type or constructor with Lean 4.37's
/// exception, after the metavariable and free-variable checks of the same term and before any other check.
#[test]
fn inductive_declaration_loose_bound_variables_are_checked_first() {
    check_project(&[("Aeneas", include_str!("../fixtures/inductive_loose_bvar_checks.lean"))]);
}

/// An asynchronous theorem whose proof never reaches `commitConst` (its type is not a proposition; its proof has
/// universe parameters its signature lacks; a runtime error) keeps the signature `commitSignature` committed and its
/// attributes: `#check`, `findConstVal?` and `findTask`'s signature show it, `find?` gives `mkFallbackConstInfo`, and
/// the kernel has no declaration, so `collectAxioms` finds none and a later proof using it fails there, its error before
/// the next command's messages, as stock's.
#[test]
fn abandoned_async_theorem_keeps_its_signature() {
    // The module fails, so it is no reference of its own: it is compared with the pinned project's module of its name.
    let module = "CompPoly.Data.Classes.LawfulBEq";
    let project = fixture_on_stock(&[(module, include_str!("../fixtures/async_theorem_abandoned.lean"))], &[module]);
    for width in ["0", "2"] {
        let out = project.0.join(width);
        let stderr = run_build(&project, &out, module, &[("LEAP_TEST_PROOF_WORKERS", width.into())]);
        let row = rows(&out).into_iter().find(|r| r["module"] == module).unwrap_or_else(|| panic!("{stderr}"));
        assert_eq!(row["status"], "failed", "{row}\n{stderr}");
        let messages = std::fs::read_to_string(out.join(format!("{module}.messages"))).unwrap_or_default();
        assert_eq!(messages, include_str!("../fixtures/async_theorem_abandoned.messages"), "width {width}: {row}\n{stderr}");
    }
}

/// Global import callbacks run before scoped entries are decoded against their result. Finalization
/// affects the global accumulator, and opening a scope adds the already decoded entries.
/// A hygienic name keeps its summary. An unrelated extension ending in `moduleSummary`
/// exports its own entries.
#[test]
fn scoped_imports_decode_after_globals_before_finalization() {
    check_project(&[
        ("Aeneas.Command", include_str!("../fixtures/scoped_import_definitions.lean")),
        ("Aeneas.Data", include_str!("../fixtures/scoped_import_entries.lean")),
        ("Aeneas.Tactic", include_str!("../fixtures/scoped_import_more.lean")),
        ("Aeneas", include_str!("../fixtures/scoped_import_consumer.lean")),
    ]);
}

#[test]
fn instance_priorities_preserve_natural_number_order_across_imports() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/instance_priority_producer.lean")),
        ("CompPoly", include_str!("../fixtures/instance_priority_consumer.lean")),
    ]);
}

/// Depth-1 bounded linter deferral runs every command's linters once in its own frozen environment after its
/// kernel batch finishes, so linters that only log on errors, silent `IO.Ref`-mutating linters, environment-reading
/// linters and stateful linters match stock Lean across async and `Elab.async false` commands.
#[test]
fn deferred_linters_observe_kernel_refusals_and_frozen_env() {
    let project = fixture_failing(&[
        ("Aeneas", include_str!("../fixtures/strict_linter_defs.lean")),
        ("AeneasMeta", include_str!("../fixtures/strict_linter_use.lean")),
    ]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "AeneasMeta", &[]);
    let row = rows(&out).into_iter().find(|r| r["module"] == "AeneasMeta").unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!(row["status"], "failed", "{row}\n{stderr}");
    let messages = std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap();
    assert_eq!(messages, include_str!("../fixtures/strict_linter_use.messages"));

    // A snapshot task whose error was already marked reported makes `hasErrors` true for async linters
    // while leaving the CLI build succeeding with no error reported (`Language/Basic.lean:417-423`).
    let clean = fixture_failing(&[
        ("Aeneas", include_str!("../fixtures/strict_linter_defs.lean")),
        ("AeneasMeta", "import Aeneas\nchildReportedErr\n"),
    ]);
    let clean_out = clean.0.join("out");
    let clean_stderr = run_build(&clean, &clean_out, "AeneasMeta", &[]);
    let clean_row = rows(&clean_out).into_iter().find(|r| r["module"] == "AeneasMeta").unwrap_or_else(|| panic!("{clean_stderr}"));
    assert_eq!(clean_row["status"], "built", "{clean_row}\n{clean_stderr}");
    let clean_msgs = std::fs::read_to_string(clean_out.join("AeneasMeta.messages")).unwrap();
    assert_eq!(clean_msgs, "2:0-2:16: info: ERR_ONLY_LINTER_SAW_ERROR\n");
}

/// In-place linters keep diagnostics on exceptions, discard their other state, and
/// leave each guarded command in the module linter's input exactly once.
#[test]
fn sync_linters_restore_state_and_keep_guarded_commands() {
    let project = fixture_failing(&[("Aeneas", include_str!("../fixtures/sync_linters.lean"))]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "Aeneas", &[]);
    let row = rows(&out).into_iter().find(|r| r["module"] == "Aeneas").unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!(row["status"], "failed", "{row}\n{stderr}");
    let messages = std::fs::read_to_string(out.join("Aeneas.messages")).unwrap();
    let actual: Vec<_> = messages.lines().map(|line| line.split_once(": ").unwrap().1).collect();
    assert_eq!(actual, [
        "info: elaboration",
        "info: first linter",
        "info: second linter",
        "info: first linter",
        "error: linter writingLinter failed: diagnostic",
        "info: second linter",
        "info: guards: 1",
    ]);
}

/// Two modules that declare a theorem of one name whose types differ only in a `let`'s `nonDep` (`have` against `let`):
/// Lean's import compares the types by `Expr` equality, so a module importing both is refused, naming the module that
/// declared the name first.
#[test]
fn import_refuses_copies_whose_types_differ_in_non_dep() {
    let importer = "CompPoly";
    let project = fixture_header_references(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/import_conflict_have.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/import_conflict_let.lean")),
        (importer, include_str!("../fixtures/import_conflict_importer.lean")),
    ]);
    let out = project.0.join("out");
    let stderr = run_build_header_references(&project, &out, importer, &[]);
    let all = rows(&out);
    for dep in ["CompPoly.Data.Bytes.Bias", "CompPoly.Data.Classes.LawfulBEq"] {
        let r = all.iter().find(|r| r["module"] == dep).unwrap_or_else(|| panic!("{dep}: {stderr}"));
        assert_eq!((&r["status"], &r["onStandIns"]), (&"built".into(), &false.into()), "{r}\n{stderr}");
    }
    let row = all.into_iter().find(|r| r["module"] == importer).unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!((&row["status"], &row["stage"]), (&"failed".into(), &"import".into()), "{row}\n{stderr}");
    assert_eq!(row["reason"], "import CompPoly.Data.Classes.LawfulBEq failed, environment already contains 'importConflictT' \
        from CompPoly.Data.Bytes.Bias", "{row}");
}

/// When module B transitively loads module A behind a private import (`Mid` does `module; import A`,
/// `B` does `module; import Mid`, so `A`'s theorem is in `B`'s `loaded` closure but not `visible`)
/// and declares the same theorem name with a type differing only in `let`'s `nonDep`, B must not
/// adopt A's loaded slot, so a module importing both A and B still sees both copies and fails.
#[test]
fn import_refuses_private_import_adopted_copies_differing_in_non_dep() {
    let importer = "CompPoly";
    let project = fixture_header_references(&[
        ("CompPoly.Bivariate.Bytes", "module\npublic theorem importConflictT : (have x := 1; x = x) := rfl\n"),
        ("CompPoly.Bivariate.CMvEquiv", "module\nimport CompPoly.Bivariate.Bytes\n"),
        ("CompPoly.Bivariate.Kronecker", "module\nimport CompPoly.Bivariate.CMvEquiv\nset_option cleanup.letToHave false in\npublic theorem importConflictT : (let x := 1; x = x) := rfl\n"),
        (importer, "import CompPoly.Bivariate.Bytes\nimport CompPoly.Bivariate.Kronecker\n"),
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
    assert_eq!(row["reason"], "import CompPoly.Bivariate.Kronecker failed, environment already contains 'importConflictT' \
        from CompPoly.Bivariate.Bytes", "{row}");
}

/// Read-only diagnostic and frontend-linter frames must not shift `rt.host.runs` (`_uniq` IDs) for subsequent
/// elaboration commands: a `set_option doc.verso true` module whose preceding declaration is deferred
/// (`LEAP_TEST_LINT_MODE=defer`) on one build and linted synchronously in place (`LEAP_TEST_LINT_MODE=sync` →
/// `run_prepared_frontend_linters_sync`) on another must produce bit-identical artifacts and promote to a portable
/// user-cache entry across worktrees of opposite path-length parity.
#[test]
fn verso_docstring_artifact_matches_across_sync_and_deferred_linting() {
    use std::fs;
    let fixture = Project::temporary("verso-sync-defer");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");

    let dep_lakefile = "import Lake\nopen Lake DSL\n\npackage dep\n\n@[default_target]\nlean_lib Dep\n";
    let app_lakefile = "import Lake\nopen Lake DSL\n\npackage app\n\nrequire dep from \"packages/dep\"\n\n@[default_target]\nlean_lib App\n";

    // A module that:
    // 1. Triggers `FileNameVerdict::Full` (like `ProofWidgets.Data.Html.Elab`), so a second worktree must
    //    rebuild from scratch and compare artifacts via `write_conditional` to become portable.
    // 2. Has a preceding declaration whose frontend linting is forced deferred in wt1 (`LEAP_TEST_LINT_MODE=defer`)
    //    and forced in-place synchronous in wt2-longer (`LEAP_TEST_LINT_MODE=sync`).
    // 3. Follows with a `doc.verso true` declaration referencing a local parameter (`{name}`x``), which serializes
    //    the parameter's `_uniq` FVarId (encoding `rt.host.runs`) into `Lean.versoDocStringExt`.
    let dep_verso = r#"import Lean
set_option doc.verso true

open Lean Elab Command in
elab "observe_filename_def" n:ident : command => do
  let _ ← getFileName
  elabCommand (← `(def $n : Nat := 1))

observe_filename_def observedTag

def precedingDecl : Nat := observedTag + 1

/-- References the local parameter {name}`x` in a Verso docstring. -/
def versoWithLocalRef (x : Nat) : Nat := x + precedingDecl
"#;
    let dep_root = "import Dep.VersoFull\n";
    let app_use = "import Dep.VersoFull\ndef appVal : Nat := versoWithLocalRef 41\n";

    let ws1 = root.join("wt1");
    let ws2 = root.join("wt2-longer");
    let ws3 = root.join("wt3");
    for ws in [&ws1, &ws2, &ws3] {
        let dep = ws.join("packages/dep");
        fs::create_dir_all(dep.join("Dep")).unwrap();
        fs::create_dir_all(ws.join("App")).unwrap();
        fs::write(dep.join("lean-toolchain"), toolchain).unwrap();
        fs::write(dep.join("lakefile.lean"), dep_lakefile).unwrap();
        fs::write(dep.join("Dep.lean"), dep_root).unwrap();
        fs::write(dep.join("Dep/VersoFull.lean"), dep_verso).unwrap();
        fs::write(ws.join("lean-toolchain"), toolchain).unwrap();
        fs::write(ws.join("lakefile.lean"), app_lakefile).unwrap();
        fs::write(ws.join("App/Use.lean"), app_use).unwrap();
    }

    let run_build = |ws: &std::path::Path, mode: &str| {
        let mut command = Command::new(&leap);
        command
            .env("HOME", &leap_home)
            .env("XDG_CACHE_HOME", leap_home.join(".cache"))
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_NATIVE", "off")
            .env_remove("LEAP_BUILD_LANES")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .env_remove("LEAP_PROFILE_BUILD")
            .env_remove("LEAP_TEST_LINT_MODE")
            .current_dir(ws)
            .args(["build", "App.Use"]);
        match mode {
            "defer" => { command.env("LEAP_TEST_LINT_MODE", "defer"); }
            "sync" => { command.env("LEAP_TEST_LINT_MODE", "sync"); }
            _ => {}
        }
        run_fixture_command(&mut command)
    };

    // Build 1 (wt1): force deferred linting on `precedingDecl`.
    let out1 = run_build(&ws1, "defer");
    assert!(
        out1.status.success(),
        "wt1 build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out1.stdout),
        String::from_utf8_lossy(&out1.stderr),
    );

    // Build 2 (wt2-longer, opposite length parity): force synchronous linting on `precedingDecl`.
    let out2 = run_build(&ws2, "sync");
    assert!(
        out2.status.success(),
        "wt2-longer build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out2.stdout),
        String::from_utf8_lossy(&out2.stderr),
    );

    // Build 3 (wt3): Dep.VersoFull must now be portable in the shared cache (zero Dep rebuilds).
    let out3 = run_build(&ws3, "default");
    let stdout3 = String::from_utf8_lossy(&out3.stdout);
    let stderr3 = String::from_utf8_lossy(&out3.stderr);
    assert!(out3.status.success(), "wt3 build failed:\nstdout:\n{stdout3}\nstderr:\n{stderr3}");
    assert!(
        !stdout3.contains("Building dependency set") && !stderr3.contains("Building dependency set"),
        "wt3 must reuse Dep.VersoFull as portable after wt1 (deferred) + wt2-longer (sync):\nstdout:\n{stdout3}\nstderr:\n{stderr3}",
    );
}

/// Ordinary imports hide the body during kernel checking. A second path through an
/// `import all` makes the same body available to a private proof.
#[test]
fn kernel_observes_imported_definition_visibility() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/import_body_source.lean")),
        ("CompPoly.Bivariate.CMvEquiv", include_str!("../fixtures/import_body_ordinary.lean")),
        ("CompPoly", include_str!("../fixtures/import_body_all.lean")),
    ]);
}

/// Both exports are unsafe axioms of the same proposition, so the two import paths agree.
#[test]
fn kernel_merges_unexposed_unsafe_proof_with_unsafe_axiom() {
    let files = [
        ("CompPoly.Bivariate.Bytes", "module\npublic unsafe def sameUnsafe : True := True.intro\n"),
        ("CompPoly.Bivariate.CMvEquiv", "module\npublic unsafe axiom sameUnsafe : True\n"),
        ("CompPoly", "module\nimport CompPoly.Bivariate.Bytes\nimport CompPoly.Bivariate.CMvEquiv\n"),
    ];
    let project = fixture_header_references(&files);
    let out = project.0.join("out");
    let stderr = run_build_header_references(&project, &out, "CompPoly", &[]);
    let all = rows(&out);
    for (name, _) in files {
        let row = all.iter().find(|r| r["module"] == name).unwrap_or_else(|| panic!("{name}: {stderr}"));
        assert_eq!((&row["status"], &row["onStandIns"]), (&"built".into(), &false.into()), "{row}\n{stderr}");
    }
}

/// Lean exports both members of an unsafe mutual declaration with their bodies.
#[test]
fn kernel_preserves_unexposed_mutual_definitions() {
    let project = check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/import_body_mutual.lean")),
        ("CompPoly", include_str!("../fixtures/import_body_mutual_use.lean")),
    ]);
    let out = project.0.join("out");
    let hash = leap_elab::artifact::of_hex(&artifacts(&out)["CompPoly.Bivariate.Bytes"]).unwrap();
    let artifact = leap_elab::artifact::Artifact::open(&out.join("artifacts"), &hash).unwrap();
    let section = artifact.section(leap_elab::artifact::Section::Module).unwrap();
    let data: serde_json::Value = serde_json::from_slice(section).unwrap();
    let axioms = data["visibility"]["axioms"].as_array().unwrap();
    assert!(axioms.contains(&serde_json::json!(["fixtureSingleton"])));
    for member in ["fixtureLeft", "fixtureRight"] {
        assert!(!axioms.contains(&serde_json::json!([member])), "{member} exported as an axiom");
    }
}

#[test]
fn checker_thread_failure_is_an_internal_error() {
    use std::os::unix::process::CommandExt;

    let project = Project::temporary("Example");
    let dir = &project.0;
    let shim = dir.join("checker_failure.so");
    let marker = dir.join("failed");
    let cc = Command::new("cc").args(["-shared", "-fPIC", "tests/fixtures/checker_failure.c", "-ldl", "-pthread", "-o"])
        .arg(&shim).output().unwrap();
    assert!(cc.status.success(), "{}", String::from_utf8_lossy(&cc.stderr));
    std::fs::write(dir.join("lean-toolchain"), include_str!("../../lean-meta/lean-toolchain")).unwrap();
    std::fs::write(dir.join("lakefile.toml"), "name = \"Example\"\ndefaultTargets = [\"Example\"]\n[[lean_lib]]\nname = \"Example\"\n").unwrap();
    let source = dir.join("Example.lean");
    let run = |inject: bool| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_leap-elab"));
        cmd.arg0("leap").args(["-j", "3", "build", "--offline", "--no-olean"]).current_dir(dir)
            .env("HOME", dir).env("LEAP_TOOLCHAIN", toolchain_set()).env("LEAP_NATIVE", "off")
            .env("LEAP_BUILD_LANES", "2").env("LEAP_NO_INSTR", "1");
        if inject {
            cmd.env("LD_PRELOAD", &shim).env("CHECKER_FAILURE_MARKER", &marker);
        }
        let output = run_fixture_command(&mut cmd);
        let text = format!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
        assert_eq!(output.status.code(), Some(i32::from(inject)), "{text}");
        text
    };
    std::fs::write(&source, "def a := 0\n").unwrap();
    run(false);
    std::fs::write(&source, "def a := 1\n").unwrap();
    let text = run(true);
    assert!(marker.exists(), "{text}");
    assert_eq!(text.lines().filter(|l| l.starts_with("error:")).count(), 1, "{text}");
    assert!(text.contains("error: unexpected internal error: kernel: cannot create checker thread:"), "{text}");
    assert!(!text.contains("(kernel)") && !text.contains("panicked") && !text.contains("✖"), "{text}");
    run(false);

    let mut cmd = Command::new("python3");
    cmd.args(["-B", "tests/fixtures/checker_failure.py"]).arg(env!("CARGO_BIN_EXE_leap-elab")).arg(dir).arg(&shim).arg(&marker)
        .env("HOME", dir).env("LEAP_TOOLCHAIN", toolchain_set()).env("LEAP_NATIVE", "off").env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_BUILD_ERROR_FD").env_remove("LEAP_RUN_CACHE_DIR");
    let output = run_fixture_command(&mut cmd);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
}

fn compile_enospc_shim(shim: &std::path::Path) {
    let cc = Command::new("cc").args(["-shared", "-fPIC", "tests/fixtures/enospc.c", "-o"]).arg(shim).output().unwrap();
    assert!(cc.status.success(), "{}", String::from_utf8_lossy(&cc.stderr));
}

/// A process of a build has fewer mappings than the system allows, with region packs and without them, in a first build, which
/// maps the whole toolchain, and after an edit (#1277). At a limit that the system did not tell of, wherever it is met, the build
/// ends with an error that says what to do.
#[test]
fn builds_stay_within_the_mappings_that_the_system_allows() {
    use std::fs;
    const ALLOWED: usize = 3000;
    let fixture = Project::temporary("mapping-limit");
    let root = &fixture.0;
    let shim = root.join("mapping_limit.so");
    let cc = Command::new("cc").args(["-shared", "-fPIC", "tests/fixtures/mapping_limit.c", "-o"]).arg(&shim).output().unwrap();
    assert!(cc.status.success(), "{}", String::from_utf8_lossy(&cc.stderr));
    let told = root.join("max_map_count");
    fs::write(&told, format!("{ALLOWED}\n")).unwrap();
    for (name, without_packs) in [("packs", false), ("no-packs", true)] {
        let dir = root.join(name);
        fs::create_dir(&dir).unwrap();
        let (leap, home, elan) = leap_install(&dir);
        let project = dir.join("project");
        fs::create_dir_all(project.join("P")).unwrap();
        for (file, source) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")), ("lakefile.toml", "name = \"p\"\ndefaultTargets = [\"P\"]\n[[lean_lib]]\nname = \"P\"\n"),
            ("P.lean", "import P.B\n"), ("P/A.lean", "import Lean\ntheorem a (n : Nat) : n + 0 = n := by simp\n"), ("P/B.lean", "import P.A\ntheorem b : 2 + 0 = 2 := a 2\n"),
        ] { fs::write(project.join(file), source).unwrap(); }
        let build = |mappings: usize, is_told: bool| {
            let mut command = Command::new(&leap);
            command.args(["build", "--no-olean"]).current_dir(&project).env("HOME", &home).env("ELAN_HOME", &elan).env("LAKE_NO_CACHE", "1")
                .env("LD_PRELOAD", &shim).env("MAPPINGS", mappings.to_string())
                .env_remove("LEAP_BUILD_CACHE").env_remove("LEAP_RUN_CACHE_DIR").env_remove("LEAP_NO_REGION_PACK").env_remove("LEAN_PATH");
            if is_told { command.env("TOLD_MAPPINGS", &told); }
            if without_packs { command.env("LEAP_NO_REGION_PACK", "1"); }
            let output = run_fixture_command(&mut command);
            (output.status.code(), format!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr)))
        };
        // Before there are packs, both load the toolchain alike.
        for mappings in if without_packs { &[150, 600, 2500][..] } else { &[] } {
            let (code, text) = build(*mappings, false);
            assert!(code.is_some_and(|code| code != 0) && !text.contains("panicked"), "{name}, {mappings} mappings: {code:?} {text}");
            assert_eq!(text.lines().filter(|l| l.starts_with("error: leap reached a limit of this system: ")).count(), 1, "{name}, {mappings} mappings: {text}");
        }
        for edit in ["", "theorem again (n : Nat) : 0 + n = n := by simp\n"] {
            let mut source = fs::read_to_string(project.join("P/A.lean")).unwrap();
            source.push_str(edit);
            fs::write(project.join("P/A.lean"), source).unwrap();
            let (code, text) = build(ALLOWED, true);
            assert_eq!(code, Some(0), "{name}, edit {edit:?}: {text}");
        }
    }
}

#[test]
fn disk_full_cleans_up_dependency_sets_and_bundle_outputs() {
    let project = Project::temporary("Example");
    let dir = &project.0;
    let shim = dir.join("enospc.so");
    compile_enospc_shim(&shim);
    let temp = dir.join("tmp");
    std::fs::create_dir(&temp).unwrap();
    let run = |args: &[&str], target: &str, path: &str| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_leap-elab"));
        cmd.args(args).current_dir(dir)
            .env("HOME", dir).env("TMPDIR", &temp).env("LEAP_TOOLCHAIN", toolchain_set())
            .env_remove("LEAP_RUN_CACHE_DIR").env_remove("LEAP_BUILD_CACHE")
            .env("LEAP_NATIVE", "off").env("LEAP_NO_INSTR", "1")
            .env("LD_PRELOAD", &shim).env("FULL_PATH", target);
        let output = run_fixture_command(&mut cmd);
        let text = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(1), "{target}: {text}");
        assert_eq!(text.lines().filter(|l| l.starts_with("error:")).count(), 1, "{text}");
        assert!(text.contains(path) && text.contains("No space left on device") && !text.contains("panicked"), "{text}");
        assert!(std::fs::read_dir(&temp).unwrap().next().is_none(), "{target}");
        assert!(!dir.join("programs").exists(), "{target}");
        if target == "bundle-copy" { assert!(text.contains("/lsp-server/"), "{text}"); }
    };
    std::fs::write(dir.join("head"), "").unwrap();
    std::fs::write(dir.join("parse"), r#"{"builtin":{"inits":[],"kinds":[]}}"#).unwrap();
    run(&["deps-empty", "head", "parse", "empty"], "builtin-parser.jsonl", "builtin-parser.jsonl");
    assert!(!std::fs::read_dir(dir).unwrap().any(|e| e.unwrap().file_name().as_encoded_bytes().starts_with(b"empty")));
    let bundle = ["bundle-programs", "programs"];
    run(&bundle, "StartupSeed.lean", "StartupSeed.lean");
    std::fs::create_dir(dir.join("existing")).unwrap();
    let marker = dir.join("existing/keep");
    std::fs::write(&marker, "keep").unwrap();
    run(&["bundle-programs", "existing"], "StartupSeed.lean", "StartupSeed.lean");
    assert_eq!(std::fs::read(marker).unwrap(), b"keep");
    run(&bundle, "bundle-copy", ".oleap");
    let cache = dir.join(".cache/leap");
    assert!(!cache.join("lsp-server").exists());
    assert!(!cache.join("resolver").exists());
    run(&["bundle-programs", "existing"], "bundle-copy", ".oleap");
    assert_eq!(std::fs::read(dir.join("existing/keep")).unwrap(), b"keep");
    assert!(!std::fs::read_dir(dir.join("existing")).unwrap().any(|e| e.unwrap().file_name().as_encoded_bytes().starts_with(b"helpers.capture.")));
}

#[test]
fn disk_full_in_raw_header_cleans_up_the_cli_directory() {
    use std::os::unix::process::CommandExt;

    let project = Project::temporary("Example");
    let dir = &project.0;
    let shim = dir.join("enospc.so");
    compile_enospc_shim(&shim);
    let temp = dir.join("tmp");
    std::fs::create_dir(&temp).unwrap();
    // A nested antiquotation loads the builtin parser from the toolchain snapshot.
    std::fs::write(dir.join("Example.lean"), "import $(x)\n").unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_leap-elab"));
    cmd.arg0("leap").args(["env", "lean", "Example.lean"]).current_dir(dir)
        .env("HOME", dir).env("TMPDIR", &temp).env("LEAP_TOOLCHAIN", toolchain_set())
        .env("LEAP_BUILD_CACHE", dir.join("snapshots")).env("LEAP_NATIVE", "off")
        .env("LD_PRELOAD", shim).env("FULL_PATH", ".tmp/set-data.bin");
    let output = run_fixture_command(&mut cmd);
    let text = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{text}");
    assert_eq!(text.lines().filter(|l| l.starts_with("error:")).count(), 1, "{text}");
    assert!(text.contains(".tmp/set-data.bin") && text.contains("No space left on device"), "{text}");
    assert!(!std::fs::read_dir(&temp).unwrap().any(|e| e.unwrap().file_name().as_encoded_bytes().starts_with(b"leap-raw-header-")));
}

/// Exercise the template protocol with the same eviction file and socket name the watchdog uses.
#[test]
fn lsp_template_reports_startup_failures() {
    let project = Project::temporary("Example");
    let dir = &project.0;
    let shim = dir.join("faults.so");
    compile_enospc_shim(&shim);
    // Excluding no modules makes the whole toolchain the template base (DependencySet::key).
    let mut hash = blake3::Hasher::new();
    for line in std::fs::read_to_string(toolchain_set().join("modules.txt")).unwrap().lines() {
        let (_, artifact) = line.split_once(' ').unwrap();
        hash.update(blake3::Hash::from_hex(artifact).unwrap().as_bytes());
    }
    let base_key = serde_json::to_string(hash.finalize().as_bytes()).unwrap();
    let set = serde_json::to_string(&toolchain_set()).unwrap();
    let watchdog = std::process::id();
    let lean_version = serde_json::to_string(lean_rt::patches::base().version).unwrap();
    let template = format!(r#"{{"spec":{{"set_dir":{set},"base":{{"Excluding":[]}},"base_key":{base_key},"roots":["Init"],"build_modules":[],"lists":{{"lists":[],"of":{{}},"library_of":{{}},"libraries":[]}},"precompiled":[]}},"toolchain":{set},"src_search_path":null,"watchdog":{watchdog},"lean_version":{lean_version}}}"#);
    let mut key = blake3::Hasher::new();
    key.update(template.as_bytes()).update(dir.as_os_str().as_encoded_bytes());
    let socket = format!("leap-lsp-template-{watchdog}-{}", &key.finalize().to_hex()[..32]);
    let mut cmd = Command::new("python3");
    cmd.arg("tests/fixtures/template_failures.py").arg(env!("CARGO_BIN_EXE_leap-elab")).arg(template).arg(socket)
        .env("HOME", dir).env("LEAP_LSP_STATE_DIR", dir).env("LEAP_TOOLCHAIN", toolchain_set()).env("LEAP_NATIVE", "off").env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_BUILD_ERROR_FD").env_remove("LEAP_RUN_CACHE_DIR");
    let output = run_fixture_command(&mut cmd);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
}

/// Regression test for #1878: starting `lsp-template` over the toolchain base in an isolated run
/// (`LEAP_RUN_CACHE_DIR` set with an empty home cache, so neither the toolchain snapshot nor `LeapServer`
/// is cached) must not self-deadlock on `<run-cache>/snapshots/<key>.lease`, and terminating the
/// watchdog while a template is loading must stop the template and clean up its socket promptly.
#[test]
fn lsp_template_isolated_cold_start_does_not_deadlock_and_exits_with_watchdog() {
    use std::io::{Read, Write};
    use std::os::unix::net::{SocketAddr, UnixStream};
    use std::process::Stdio;
    use std::time::{Duration, Instant};

    let connect_template = |state_dir: &std::path::Path, sock_name: &str| -> std::io::Result<UnixStream> {
        #[cfg(target_os = "linux")]
        {
            let _ = state_dir;
            use std::os::linux::net::SocketAddrExt;
            let addr = SocketAddr::from_abstract_name(sock_name)?;
            UnixStream::connect_addr(&addr)
        }
        #[cfg(not(target_os = "linux"))]
        {
            let addr = SocketAddr::from_pathname(state_dir.join(format!("{sock_name}.sock")))?;
            UnixStream::connect_addr(&addr)
        }
    };

    let project = Project::temporary("LspTemplateIsolated");
    let dir = &project.0;
    let empty_home = dir.join("empty-home");
    let run_cache = dir.join("run-cache");
    let state_dir = dir.join("state");
    std::fs::create_dir_all(&empty_home).unwrap();
    std::fs::create_dir_all(&run_cache).unwrap();
    std::fs::create_dir_all(&state_dir).unwrap();

    let tc = toolchain_set();
    let manifest = std::fs::read_to_string(tc.join("modules.txt")).unwrap();
    let lossy_path = tc.join("lossy-modules.txt");
    let lossy = lossy_path.is_file().then(|| std::fs::read_to_string(&lossy_path).unwrap());
    let mut hash = blake3::Hasher::new();
    for line in manifest.lines() {
        let (_, artifact) = line.split_once(' ').unwrap();
        hash.update(blake3::Hash::from_hex(artifact).unwrap().as_bytes());
    }
    let base_key = serde_json::to_string(hash.finalize().as_bytes()).unwrap();
    let set_json = serde_json::to_string(&tc).unwrap();
    let lean_version = serde_json::to_string(lean_rt::patches::base().version).unwrap();
    let set_text_val = serde_json::json!({ "manifest": manifest, "layers": null, "lossy": lossy });

    // 1. Watchdog dies while template is loading: template must exit promptly (not linger orphaned).
    let mut dummy_wd = Command::new("sleep").arg("60").spawn().unwrap();
    let wd_pid = dummy_wd.id();
    let evict_wd = dir.join("evict-wd");
    let fail_wd = dir.join("fail-wd");
    let tpl_wd = format!(
        r#"{{"spec":{{"set_dir":{set_json},"base":{{"Excluding":[]}},"base_key":{base_key},"roots":["Init"],"build_modules":[],"lists":{{"lists":[],"of":{{}},"library_of":{{}},"libraries":[]}},"precompiled":[]}},"toolchain":{set_json},"src_search_path":null,"watchdog":{wd_pid},"lean_version":{lean_version}}}"#
    );
    let payload_wd = serde_json::to_vec(&(serde_json::from_str::<serde_json::Value>(&tpl_wd).unwrap(), &set_text_val)).unwrap();
    let mut child_wd = Command::new(env!("CARGO_BIN_EXE_leap-elab"))
        .arg("lsp-template")
        .env("HOME", &empty_home)
        .env("LEAP_RUN_CACHE_DIR", &run_cache)
        .env("LEAP_LSP_STATE_DIR", &state_dir)
        .env("LEAP_TOOLCHAIN", &tc)
        .env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1")
        .env("LEAP_CACHE_EVICT", &evict_wd)
        .env("LEAP_CACHE_FAILURE", &fail_wd)
        .env_remove("LEAP_BUILD_ERROR_FD")
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child_wd.stdin.take().unwrap().write_all(&payload_wd).unwrap();
    let mut key1 = blake3::Hasher::new();
    key1.update(tpl_wd.as_bytes()).update(state_dir.as_os_str().as_encoded_bytes());
    let sock1 = format!("leap-lsp-template-{wd_pid}-{}", &key1.finalize().to_hex()[..32]);
    let deadline1 = Instant::now() + Duration::from_secs(15);
    while connect_template(&state_dir, &sock1).is_err() && Instant::now() < deadline1 {
        std::thread::sleep(Duration::from_millis(20));
    }
    // Wait until the nested `LeapServer` build subprocess actually holds a snapshot `.build` or
    // `.lease` lock in `run_cache/snapshots` before killing the watchdog, so we prove that
    // `kill_active_children()` terminates the build's process group rather than leaving it alive.
    let snap_dir1 = run_cache.join("snapshots");
    let snap_lock_files = |dir: &std::path::Path| -> Vec<std::path::PathBuf> {
        std::fs::read_dir(dir)
            .ok()
            .into_iter()
            .flatten()
            .flatten()
            .map(|e| e.path())
            .filter(|p| {
                p.extension()
                    .and_then(|e| e.to_str())
                    .is_some_and(|e| e == "lease" || e == "build")
            })
            .collect()
    };
    let held_deadline = Instant::now() + Duration::from_secs(30);
    let mut saw_held_lock = false;
    while Instant::now() < held_deadline {
        for p in snap_lock_files(&snap_dir1) {
            if let Ok(f) = std::fs::OpenOptions::new().read(true).write(true).open(&p)
                && matches!(f.try_lock(), Err(std::fs::TryLockError::WouldBlock))
            {
                saw_held_lock = true;
                break;
            }
        }
        if saw_held_lock {
            break;
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    assert!(
        saw_held_lock,
        "expected nested LeapServer build to hold a snapshot lock in {} before watchdog exit",
        snap_dir1.display()
    );
    let _ = dummy_wd.kill();
    let _ = dummy_wd.wait();
    let wait_deadline = Instant::now() + Duration::from_secs(10);
    let exited = loop {
        if let Some(status) = child_wd.try_wait().unwrap() {
            break Some(status);
        }
        if Instant::now() >= wait_deadline {
            let _ = child_wd.kill();
            let _ = child_wd.wait();
            break None;
        }
        std::thread::sleep(Duration::from_millis(25));
    };
    assert!(exited.is_some(), "lsp-template outlived its watchdog while loading");
    // Verify that `kill_active_children()` also terminated the nested build's process group so no
    // orphaned subprocess still holds any `.lease` or `.build` lock in `run_cache/snapshots`.
    let release_deadline = Instant::now() + Duration::from_secs(3);
    let mut still_locked = Vec::new();
    while Instant::now() < release_deadline {
        still_locked.clear();
        for p in snap_lock_files(&snap_dir1) {
            if let Ok(f) = std::fs::OpenOptions::new().read(true).write(true).open(&p)
                && f.try_lock().is_err()
            {
                still_locked.push(p);
            }
        }
        if still_locked.is_empty() {
            break;
        }
        std::thread::sleep(Duration::from_millis(25));
    }
    assert!(
        still_locked.is_empty(),
        "orphaned child process still holds snapshot locks after watchdog exit: {still_locked:?}"
    );

    // 2. Live watchdog in an isolated run with empty home cache: template must finish loading
    // (including building `LeapServer` over the toolchain base) without self-deadlocking on `.lease`.
    let run_cache2 = dir.join("run-cache-2");
    std::fs::create_dir_all(&run_cache2).unwrap();
    let mut live_wd = Command::new("sleep").arg("180").spawn().unwrap();
    let live_pid = live_wd.id();
    let tpl_ok = format!(
        r#"{{"spec":{{"set_dir":{set_json},"base":{{"Excluding":[]}},"base_key":{base_key},"roots":["Init"],"build_modules":[],"lists":{{"lists":[],"of":{{}},"library_of":{{}},"libraries":[]}},"precompiled":[]}},"toolchain":{set_json},"src_search_path":null,"watchdog":{live_pid},"lean_version":{lean_version}}}"#
    );
    let payload_ok = serde_json::to_vec(&(serde_json::from_str::<serde_json::Value>(&tpl_ok).unwrap(), &set_text_val)).unwrap();
    let evict_ok = dir.join("evict-ok");
    let fail_ok = dir.join("fail-ok");
    let mut child_ok = Command::new(env!("CARGO_BIN_EXE_leap-elab"))
        .arg("lsp-template")
        .env("HOME", &empty_home)
        .env("LEAP_RUN_CACHE_DIR", &run_cache2)
        .env("LEAP_LSP_STATE_DIR", &state_dir)
        .env("LEAP_TOOLCHAIN", &tc)
        .env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1")
        .env("LEAP_CACHE_EVICT", &evict_ok)
        .env("LEAP_CACHE_FAILURE", &fail_ok)
        .env_remove("LEAP_BUILD_ERROR_FD")
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child_ok.stdin.take().unwrap().write_all(&payload_ok).unwrap();
    let mut key2 = blake3::Hasher::new();
    key2.update(tpl_ok.as_bytes()).update(state_dir.as_os_str().as_encoded_bytes());
    let sock2 = format!("leap-lsp-template-{live_pid}-{}", &key2.finalize().to_hex()[..32]);
    let deadline2 = Instant::now() + Duration::from_secs(30);
    let mut stream = loop {
        match connect_template(&state_dir, &sock2) {
            Ok(s) => break s,
            Err(_) if Instant::now() < deadline2 => {
                assert!(child_ok.try_wait().unwrap().is_none(), "lsp-template exited early before binding socket");
                std::thread::sleep(Duration::from_millis(20));
            }
            Err(e) => panic!("lsp-template never bound its socket: {e}"),
        }
    };
    stream.set_read_timeout(Some(Duration::from_secs(120))).unwrap();
    // Send an unknown command byte `0`: the template only accepts and closes it once `LspBase::load`
    // has completed (a deadlocked template stays blocked inside `LspBase::load` and times out).
    stream.write_all(&[0u8]).unwrap();
    let mut probe = [0u8; 1];
    let n = stream.read(&mut probe).expect("template must finish loading and accept without deadlocking");
    assert_eq!(n, 0, "template finished LspBase::load and closed unknown-command probe cleanly");
    let _ = live_wd.kill();
    let _ = live_wd.wait();
    let end_deadline = Instant::now() + Duration::from_secs(10);
    let ended = loop {
        if let Some(status) = child_ok.try_wait().unwrap() {
            break Some(status);
        }
        if Instant::now() >= end_deadline {
            let _ = child_ok.kill();
            let _ = child_ok.wait();
            break None;
        }
        std::thread::sleep(Duration::from_millis(25));
    };
    assert!(ended.is_some(), "lsp-template must exit once its watchdog exits");
}

/// A warm build cannot rely on its own output files to tell the caller it ran out of space.
#[test]
fn disk_full_skips_cache_writes_and_stops_on_required_output() {
    use std::os::unix::process::CommandExt;

    let project = Project::temporary("Example");
    let dir = &project.0;
    let shim = dir.join("enospc.so");
    let attempts = dir.join("attempts");
    compile_enospc_shim(&shim);
    std::fs::write(dir.join("lean-toolchain"), include_str!("../../lean-meta/lean-toolchain")).unwrap();
    std::fs::write(dir.join("lakefile.toml"), "name = \"Example\"\ndefaultTargets = [\"Example\"]\n[[lean_lib]]\nname = \"Example\"\n").unwrap();
    std::fs::create_dir(dir.join("Example")).unwrap();
    std::fs::write(dir.join("Example.lean"), "import Example.B\n").unwrap();
    std::fs::write(dir.join("Example/B.lean"), "import Example.A\ndef b := a\n").unwrap();
    let snapshots = dir.join("ws-snapshots");
    let run = |target: &str, code: i32| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_leap-elab"));
        cmd.arg0("leap").args(["-j", "3", "build", "--offline"]).current_dir(dir)
            .env("HOME", dir).env("LEAP_TOOLCHAIN", toolchain_set()).env("LEAP_NATIVE", "off")
            .env("LEAP_BUILD_LANES", "2").env("LEAP_NO_INSTR", "1");
        if target == "lose-worker" {
            cmd.arg("+Example.A");
        }
        if target.starts_with(".tmp/") || target == "lose-worker" {
            // Require a fresh bootstrap image even when the toolchain bundles a complete one.
            cmd.env("LEAP_BUILD_CACHE", &snapshots);
        }
        if !target.is_empty() {
            cmd.env("LD_PRELOAD", &shim).env("FULL_PATH", target).env("IMAGE_ATTEMPTS", &attempts);
        }
        if target.starts_with("kernel") { cmd.env("LEAP_KERNEL_RESTAGE_BYTES", "1"); }
        let output = run_fixture_command(&mut cmd);
        let text = format!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
        assert_eq!(output.status.code(), Some(code), "{target}: {text}");
        text
    };
    let source = dir.join("Example/A.lean");
    std::fs::write(&source, "def a := 0\n#check a\n").unwrap();
    // A worker that dies before reporting the result must still be replayed in a single-module build.
    let replay = run("lose-worker", 0);
    assert!(attempts.exists(), "{replay}");
    std::fs::remove_file(&attempts).unwrap();
    std::fs::remove_dir_all(&snapshots).unwrap();
    run("", 0);
    for (i, (target, code, diagnostic)) in [
        (".tmp/kernel.image", 1, "error: prepare dependency kernel image"),
        (".tmp/sections.bin", 1, "error: prepare dependency kernel image"),
        (".tmp/set-data.bin", 1, "error: prepare dependency snapshot"),
        ("kernel", 0, "warning: write cache"),
        ("kernel-without-marker", 0, "warning: write cache"),
        ("kernel-then-claim", 1, "error: write module claim"),
        ("/index/", 0, "warning: write cache"),
        ("/claim-", 1, "error: write module claim"),
        ("/checkpoints/.", 1, "error: stage module checkpoint"),
        (".messages", 1, "error: write module messages"),
        ("/artifacts/.module-", 1, "error: store artifact"),
        ("/progress.jsonl", 1, "error: write"),
    ].into_iter().enumerate() {
        std::fs::write(&source, format!("def a := {}\n#check a\n", i + 1)).unwrap();
        let text = run(target, code);
        let messages: Vec<_> = text.lines().filter(|l| l.starts_with("error:") || l.starts_with("warning:")).collect();
        assert_eq!(messages.len(), 1, "{text}");
        assert!(messages[0].starts_with(diagnostic) && messages[0].contains("No space left on device"), "{text}");
        assert!(messages[0].contains(dir.to_str().unwrap()), "{text}");
        assert!(!text.contains("panicked") && !text.contains("✖"), "{text}");
        if target.starts_with(".tmp/") {
            assert!(messages[0].contains(snapshots.to_str().unwrap()) && messages[0].contains(target), "{text}");
            for entry in std::fs::read_dir(&snapshots).unwrap() {
                let path = entry.unwrap().path();
                assert!(!path.extension().is_some_and(|e| e == "tmp"), "partial snapshot: {path:?}");
            }
            // The snapshot can be complete even when writing its kernel image failed.
            std::fs::remove_dir_all(&snapshots).unwrap();
        }
        if target.starts_with("kernel") {
            if code == 0 { assert!(messages[0].contains("/lanes/kernel-"), "{text}"); }
            // A buffered writer may flush on drop. Every failed write must be for the very same staged image.
            let paths = std::fs::read_to_string(&attempts).unwrap();
            let mut images = paths.split_terminator('\0');
            let first = images.next().unwrap();
            assert!(images.all(|image| image == first), "{paths:?}");
            std::fs::remove_file(&attempts).unwrap();
        }
    }
    run("", 0);
}

/// The same inference steps after asynchronous declarations must see the
/// same fractional starting point whether the kernel or info conversion finishes first.
#[test]
fn asynchronous_lint_timing_preserves_heartbeat_reads() {
    let project = fixture(&[("CompPoly", include_str!("../fixtures/lint_heartbeats.lean"))]);
    let read = |mode: &str| {
        let out = project.0.join(mode);
        let log = run_build(&project, &out, "CompPoly", &[("LEAP_TEST_LINT_MODE", mode.into())]);
        assert_eq!(statuses(&out, &log), ["CompPoly"]);
        let messages = std::fs::read_to_string(out.join("CompPoly.messages")).unwrap();
        assert!(messages.contains("readings #["), "{messages}");
        messages
    };
    let expected = read("sync");
    assert_eq!(expected, read("defer"));
    assert_eq!(expected, read("worker"));
}

/// Ordinary linters can have ordered effects without registering as
/// stateful linters. A command that reads them observes all earlier jobs.
#[test]
fn command_reader_preserves_linter_effects_and_reports() {
    let defs = r#"import Lean
open Lean Elab Command

initialize observedDecls : IO.Ref Nat ← IO.mkRef 0

def observingLinter : Linter where
  run stx := do
    unless stx.isOfKind ``Parser.Command.declaration do return
    let n ← observedDecls.modifyGet fun n => (n + 1, n + 1)
    let env ← getEnv
    logInfoAt stx m!"visit {n}, later visible {env.contains `later}"

initialize addLinter observingLinter
"#;
    let body = r#"import Aeneas
open Lean Elab Command
initialize localObserved : IO.Ref Nat ← IO.mkRef 0
def earlier := 10
section
theorem checked : earlier = 10 := by rfl
end
def later := earlier + 1
run_cmd do logInfo m!"completed {← observedDecls.get}"
set_option Elab.async false
def synchronous := later + 1
run_cmd do logInfo m!"completed {← observedDecls.get}"
"#;
    let project = fixture_failing(&[("Aeneas", defs), ("AeneasMeta", body)]);
    let run = |mode: &str| {
        let out = project.0.join(mode);
        let stderr = run_build(&project, &out, "AeneasMeta", &[("LEAP_TEST_LINT_MODE", mode.into())]);
        let row = rows(&out).into_iter().find(|r| r["module"] == "AeneasMeta").expect("module status");
        assert_eq!(row["status"], "built", "{row}\n{stderr}");
        if mode == "worker" {
            assert!(stderr.lines().any(|l| l.starts_with("linter worker: AeneasMeta:")), "no linter reached the reader: {stderr}");
        }
        let messages = std::fs::read_to_string(out.join("AeneasMeta.messages")).unwrap();
        (messages, row["artifact"].clone())
    };
    let expected = run("sync");
    assert!(expected.0.contains("visit 1, later visible false"), "{}", expected.0);
    assert!(expected.0.contains("visit 3, later visible true"), "{}", expected.0);
    assert!(expected.0.contains("completed 3"), "{}", expected.0);
    assert!(expected.0.contains("completed 4"), "{}", expected.0);
    assert_eq!(run("worker"), expected);
}

/// A project of nine modules for builds of `leap` in `dir`, with a home and temporary folder of its own.
fn full_disk_project(dir: &std::path::Path) {
    let _ = std::fs::remove_dir_all(dir);
    for folder in ["home", "tmp", "project/P"] { std::fs::create_dir_all(dir.join(folder)).unwrap(); }
    let project = dir.join("project");
    std::fs::write(project.join("lean-toolchain"), include_str!("../../lean-meta/lean-toolchain")).unwrap();
    std::fs::write(project.join("lakefile.toml"), "name = \"P\"\ndefaultTargets = [\"P\"]\n[[lean_lib]]\nname = \"P\"\n").unwrap();
    std::fs::write(project.join("P.lean"), (1..=9).map(|i| format!("import P.M{i}\n")).collect::<String>()).unwrap();
    for i in 1..=9 {
        let import = if i == 1 { "Lean".into() } else { format!("P.M{}", i / 2) };
        std::fs::write(project.join(format!("P/M{i}.lean")), format!("import {import}\ntheorem t{i} (n : Nat) : n + 0 = n := by simp\n")).unwrap();
    }
}

/// `leap build` of [`full_disk_project`] in `dir`, with `env`: its exit status and output.
fn full_disk_build(dir: &std::path::Path, env: &[(&str, &std::ffi::OsStr)]) -> (Option<i32>, String) {
    use std::os::unix::process::CommandExt;
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_leap-elab"));
    cmd.arg0("leap").args(["-j", "3", "build", "--offline", "--no-olean"]).current_dir(dir.join("project"))
        .env("HOME", dir.join("home")).env("TMPDIR", dir.join("tmp")).env("LEAP_TOOLCHAIN", toolchain_set()).env("LEAP_NATIVE", "off")
        .env("LEAP_BUILD_LANES", "2").env("LEAP_NO_INSTR", "1").env("LEAP_BUILD_CACHE", dir.join("home/snapshots"))
        .env_remove("LEAP_RUN_CACHE_DIR").envs(env.iter().copied());
    let output = run_fixture_command(&mut cmd);
    (output.status.code(), format!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr)))
}

/// What a build writes for later ones is skipped on a full disk. What it needs ends it with one error, and that names the file. A
/// log that an error names is there (#1645).
#[test]
fn disk_full_skips_what_a_build_can_do_without() {
    let fixture = Project::temporary("full-disk-writes");
    let shim = fixture.0.join("enospc.so");
    compile_enospc_shim(&shim);
    let dir = fixture.0.join("build");
    let errors = |text: &str| text.lines().filter(|l| l.starts_with("error:") || l.starts_with("warning:")).map(str::to_owned).collect::<Vec<_>>();
    for (target, code, diagnostic) in [
        ("/views/", 0, Some("warning: write cache")), ("/startup/", 0, Some("warning: write cache")),
        ("/region-packs", 0, None), ("trust.log", 1, Some("error: write kernel trust log")),
    ] {
        full_disk_project(&dir);
        let (ended, text) = full_disk_build(&dir, &[("LD_PRELOAD", shim.as_os_str()), ("FULL_PATH", target.as_ref())]);
        assert_eq!(ended, Some(code), "{target}: {text}");
        let told = errors(&text);
        match diagnostic {
            Some(diagnostic) => assert!(told.len() == 1 && told[0].starts_with(diagnostic) && told[0].contains(target)
                && told[0].contains("No space left on device"), "{target}: {text}"),
            None => assert!(told.is_empty(), "{target}: {text}"),
        }
        assert!(!text.contains("panicked"), "{target}: {text}");
        let (ended, text) = full_disk_build(&dir, &[]);
        assert_eq!(ended, Some(0), "after {target}: {text}");
    }
    full_disk_project(&dir);
    let (ended, text) = full_disk_build(&dir, &[("LD_PRELOAD", shim.as_os_str()), ("FULL_PATH", "abort-build".as_ref())]);
    assert_eq!(ended, Some(1), "{text}");
    let log = text.split_once("(log: ").or_else(|| text.split_once("(see ")).and_then(|(_, rest)| rest.split_once(')')).map(|(log, _)| log);
    assert!(log.is_some_and(|log| std::path::Path::new(log).is_file()), "{text}");
    // Where it can't have its place, the log goes with the command, and isn't named.
    full_disk_project(&dir);
    std::fs::create_dir_all(dir.join("project/.lake/leap/build.log")).unwrap();
    let (ended, text) = full_disk_build(&dir, &[("LD_PRELOAD", shim.as_os_str()), ("FULL_PATH", "abort-build".as_ref())]);
    assert_eq!(ended, Some(1), "{text}");
    assert!(text.contains("error: the build ended with") && !text.contains("(log: ") && !text.contains("(see "), "{text}");
}

/// Wherever a disk fills up, a build ends with one error that names a file and the cause, or without one, and the next build finds
/// nothing broken.
#[test]
fn a_build_survives_a_disk_that_fills_up() {
    let fixture = Project::temporary("full-disk");
    let root = &fixture.0;
    let shim = root.join("full_disk.so");
    let cc = Command::new("cc").args(["-shared", "-fPIC", "tests/fixtures/full_disk.c", "-o"]).arg(&shim).output().unwrap();
    assert!(cc.status.success(), "{}", String::from_utf8_lossy(&cc.stderr));
    let (dir, count) = (root.join("build"), root.join("count"));
    let limited = |after: u64| {
        std::fs::write(&count, 0u64.to_ne_bytes()).unwrap();
        let after = after.to_string();
        let ended = full_disk_build(&dir, &[("LD_PRELOAD", shim.as_os_str()), ("FULL_ROOT", dir.as_os_str()), ("FULL_COUNT", count.as_os_str()), ("FULL_AFTER", after.as_ref())]);
        (ended, u64::from_ne_bytes(std::fs::read(&count).unwrap()[..].try_into().unwrap()))
    };
    let edit = |n: u64| {
        let module = dir.join("project/P/M1.lean");
        std::fs::write(&module, std::fs::read_to_string(&module).unwrap() + &format!("def edit{n} := {n}\n")).unwrap();
    };
    for (is_edited, points) in [(false, 6), (true, 8)] {
        full_disk_project(&dir);
        if is_edited {
            assert_eq!(full_disk_build(&dir, &[]).0, Some(0));
            edit(0);
        }
        let ((ended, text), written) = limited(1 << 60);
        assert_eq!(ended, Some(0), "{text}");
        for point in 0..points {
            if is_edited { edit(point + 1); } else { full_disk_project(&dir); }
            let after = written * (2 * point + 1) / (2 * points);
            let ((ended, text), _) = limited(after);
            let errors = text.lines().filter(|l| l.starts_with("error:")).collect::<Vec<_>>();
            assert!(!text.contains("panicked") && !text.contains("signal"), "after {after} of {written} bytes: {ended:?} {text}");
            match ended {
                Some(0) => assert!(errors.is_empty(), "after {after} of {written} bytes: {text}"),
                Some(1) => assert!(errors.len() == 1 && errors[0].contains(dir.to_str().unwrap()) && errors[0].contains("No space left on device"),
                    "after {after} of {written} bytes: {text}"),
                _ => panic!("after {after} of {written} bytes: {ended:?} {text}"),
            }
            let (ended, text) = full_disk_build(&dir, &[]);
            assert_eq!(ended, Some(0), "the build after one with {after} of {written} bytes: {text}");
        }
    }
}

/// Messages are lost when standard error is full, and nothing else is. Output that can't be written ends a command with an error. An
/// error names a log only if that stays.
#[test]
fn a_full_stream_ends_only_what_writes_output() {
    let fixture = Project::temporary("full-streams");
    let dir = fixture.0.join("build");
    full_disk_project(&dir);
    let run = |args: &[&str], out: &str, err: &str, env: &[(&str, &std::ffi::OsStr)]| {
        use std::os::unix::process::CommandExt;
        let open = |name: &str| std::fs::OpenOptions::new().write(true).create(true).open(if name == "full" { "/dev/full".into() } else { fixture.0.join(name) }).unwrap();
        for name in ["out", "err"] { let _ = std::fs::remove_file(fixture.0.join(name)); }
        let status = Command::new(env!("CARGO_BIN_EXE_leap-elab")).arg0("leap").args(args).current_dir(dir.join("project"))
            .env("HOME", dir.join("home")).env("TMPDIR", dir.join("tmp")).env("LEAP_TOOLCHAIN", toolchain_set()).env("LEAP_NATIVE", "off")
            .env("LEAP_NO_UPDATE_CHECK", "1").env_remove("LEAP_BUILD_CACHE").env_remove("LEAP_RUN_CACHE_DIR").envs(env.iter().copied())
            .stdin(std::process::Stdio::null()).stdout(open(out)).stderr(open(err)).status().unwrap();
        let text = |name: &str| std::fs::read_to_string(fixture.0.join(name)).unwrap_or_default();
        (status.code(), text("out"), text("err"))
    };
    let build = ["-v", "-j", "2", "build", "--offline", "--no-olean"];
    assert_eq!(run(&build, "out", "full", &[]).0, Some(0));
    let (ended, _, err) = run(&build, "full", "err", &[]);
    assert!(ended == Some(1) && err.contains("error: write the output: No space left on device"), "{ended:?} {err}");
    for args in [&["cache", "status"][..], &["--version"]] {
        let (ended, _, err) = run(args, "full", "err", &[]);
        assert!(ended == Some(1) && err.contains("error: write the output: No space left on device"), "{args:?}: {ended:?} {err}");
        assert_eq!(run(args, "out", "full", &[]).0, Some(0), "{args:?}");
    }
    let alone = fixture.0.join("Alone.lean");
    std::fs::write(&alone, "theorem alone : 1 + 1 = 2 := rfl\n").unwrap();
    let lean = ["lean", alone.to_str().unwrap()];
    assert_eq!(run(&lean, "out", "full", &[]).0, Some(0));
    let shim = fixture.0.join("enospc.so");
    compile_enospc_shim(&shim);
    std::fs::write(&alone, "theorem alone : 2 + 1 = 3 := rfl\n").unwrap();
    let (ended, out, err) = run(&lean, "out", "err", &[("LD_PRELOAD", shim.as_os_str()), ("FULL_PATH", "abort-build".as_ref())]);
    let text = out + &err;
    assert_eq!(ended, Some(1), "{text}");
    for log in ["(log: ", "(see "].iter().filter_map(|before| text.split_once(before)).filter_map(|(_, rest)| rest.split_once(')')).map(|(log, _)| log) {
        assert!(std::path::Path::new(log).is_file(), "{log} is gone: {text}");
    }
}

/// A packaged distribution's `programs/lake-config` entries must carry the resolver's real `leap-<key>`
/// githash so cold builds reuse the shipped `mathlib`/`proofwidgets` configurations, seed `.lake/leap/natives-check`
/// on the cold build, and skip native rebuilds on the first edit.
#[test]
fn bundled_programs_lake_configs_hit_on_cold_build_and_first_rebuild() {
    use std::fs;
    use std::os::unix::fs::PermissionsExt;

    let fixture = Project::temporary("bundled_lake_configs");
    let root = &fixture.0;
    let home = PathBuf::from(std::env::var_os("HOME").unwrap());
    let elan = std::env::var_os("ELAN_HOME").map_or_else(|| home.join(".elan"), PathBuf::from);
    let tc = toolchain_set();

    // Real distribution layout: `<dist>/bin/leap-elab` (own binary path so `exe_root()` resolves to `<dist>`),
    // `<dist>/bin/leap -> leap-elab`, `<dist>/toolchain`, and `<dist>/programs` produced by `bundle-programs`.
    let dist = root.join("dist");
    let bin_dir = dist.join("bin");
    fs::create_dir_all(&bin_dir).unwrap();
    let leap_elab = bin_dir.join("leap-elab");
    if fs::hard_link(env!("CARGO_BIN_EXE_leap-elab"), &leap_elab).is_err() {
        fs::copy(env!("CARGO_BIN_EXE_leap-elab"), &leap_elab).unwrap();
    }
    let leap = bin_dir.join("leap");
    std::os::unix::fs::symlink("leap-elab", &leap).unwrap();
    std::os::unix::fs::symlink(&tc, dist.join("toolchain")).unwrap();

    let bundle_home = root.join("bundle-home");
    fs::create_dir_all(&bundle_home).unwrap();
    let programs = dist.join("programs");
    let mut bundle_cmd = Command::new(&leap_elab);
    bundle_cmd
        .args(["bundle-programs", programs.to_str().unwrap()])
        .current_dir(root)
        .env("HOME", &bundle_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_TOOLCHAIN", &tc)
        .env("LEAP_NATIVE", "off")
        .env_remove("LEAP_BUILD_CACHE")
        .env_remove("LEAP_RUN_CACHE_DIR");
    let bundle_out = run_fixture_command(&mut bundle_cmd);
    assert!(
        bundle_out.status.success(),
        "bundle-programs failed:\n{}\n{}",
        String::from_utf8_lossy(&bundle_out.stdout),
        String::from_utf8_lossy(&bundle_out.stderr),
    );

    // Every bundled `programs/lake-config` trace must carry `leap-<version>-<resolver_key>`, of the Lean patch that bundled it.
    let resolver_keys: Vec<String> = fs::read_dir(programs.join("resolver"))
        .unwrap()
        .filter_map(|e| e.ok())
        .filter(|e| e.path().is_dir())
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .collect();
    assert_eq!(resolver_keys.len(), 1, "expected one bundled resolver key: {resolver_keys:?}");
    let resolver_key = &resolver_keys[0];
    assert_eq!(resolver_key.len(), 32, "resolver key must be 32-hex: {resolver_key}");
    let expected_hash = format!("leap-{}-{resolver_key}", lean_rt::patches::base().version);

    let lake_cfg_key = |bytes: &[u8]| -> String {
        let h = blake3::Hasher::new()
            .update(expected_hash.as_bytes()).update(&[0])
            .update(b"[anonymous]").update(&[0])
            .update(bytes)
            .finalize();
        h.to_hex()[..32].to_string()
    };
    let mathlib_key = lake_cfg_key(include_bytes!("../../lakefiles/mathlib.lean"));
    let pw_key = lake_cfg_key(include_bytes!("../../lakefiles/proofwidgets.lean"));
    let lake_cfg_root = programs.join("lake-config");
    assert!(
        lake_cfg_root.join(&mathlib_key).join("0/lakefile.olean").is_file(),
        "missing bundled mathlib lake-config under key {mathlib_key} (githash {expected_hash})",
    );
    assert!(
        lake_cfg_root.join(&pw_key).join("0/lakefile.olean").is_file(),
        "missing bundled proofwidgets lake-config under key {pw_key} (githash {expected_hash})",
    );
    let mut trace_count = 0usize;
    let mut key_dirs = 0usize;
    for entry in fs::read_dir(&lake_cfg_root).unwrap() {
        let entry = entry.unwrap();
        if !entry.path().is_dir() {
            continue;
        }
        key_dirs += 1;
        for sub in fs::read_dir(entry.path()).unwrap() {
            let sub = sub.unwrap();
            if !sub.path().is_dir() {
                continue;
            }
            let trace_path = sub.path().join("lakefile.olean.trace");
            let olean_path = sub.path().join("lakefile.olean");
            assert!(olean_path.is_file(), "missing bundled {}", olean_path.display());
            let trace: serde_json::Value =
                serde_json::from_str(&fs::read_to_string(&trace_path).unwrap()).unwrap();
            assert_eq!(
                trace["leanHash"].as_str(),
                Some(expected_hash.as_str()),
                "bundled trace {} has wrong leanHash: {trace}",
                trace_path.display(),
            );
            trace_count += 1;
        }
    }
    assert!(key_dirs >= 2, "expected bundled mathlib and proofwidgets lake-configs, found {key_dirs}");
    assert!(trace_count >= 3, "expected default + mathlib-opts bundled lake-configs, found {trace_count}");

    // A new project over the pinned Mathlib and all its packages, by their configurations: none is evaluated, as the release brings each that
    // is written in Lean. One that it lacks, has of another Mathlib or that is not taken has Lake's resolver start, which is made ready then.
    let new = root.join("new");
    let mathlib = scratch().join("ml-check");
    let checkouts = fs::read_dir(mathlib.join(".lake/packages")).unwrap().map(|e| e.unwrap().path());
    let packages: Vec<(String, PathBuf)> = std::iter::once(("mathlib".to_owned(), mathlib.clone()))
        .chain(checkouts.map(|dir| (dir.file_name().unwrap().to_str().unwrap().to_owned(), dir))).collect();
    let mut in_lean = Vec::new();
    for (name, dir) in &packages {
        let to = new.join("packages").join(name);
        fs::create_dir_all(&to).unwrap();
        let config = if dir.join("lakefile.lean").exists() { "lakefile.lean" } else { "lakefile.toml" };
        fs::write(to.join(config), fs::read(dir.join(config)).unwrap()).unwrap();
        if config == "lakefile.lean" { in_lean.push(name.as_str()); }
    }
    assert!(packages.len() > 5 && in_lean.contains(&"mathlib"), "{packages:?}");
    let entries: Vec<_> = packages.iter().map(|(name, _)| serde_json::json!({
        "type": "path", "scope": "", "name": name, "manifestFile": "lake-manifest.json", "inherited": name != "mathlib", "dir": format!("packages/{name}"), "copy": false,
        "configFile": if in_lean.contains(&name.as_str()) { "lakefile.lean" } else { "lakefile.toml" },
    })).collect();
    let manifest = serde_json::json!({"version": "1.3.0", "packagesDir": ".lake/packages", "packages": entries, "name": "new", "lakeDir": ".lake"});
    fs::write(new.join("lake-manifest.json"), manifest.to_string()).unwrap();
    fs::write(new.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    fs::write(new.join("lakefile.toml"), "name = \"new\"\ndefaultTargets = [\"New\"]\n[[require]]\nname = \"mathlib\"\npath = \"packages/mathlib\"\n[[lean_lib]]\nname = \"New\"\n").unwrap();
    fs::write(new.join("New.lean"), "def x : Nat := 1\n").unwrap();
    let new_home = root.join("new-home");
    fs::create_dir_all(&new_home).unwrap();
    let mut cmd = Command::new(&leap);
    cmd.args(["build", "--no-cache"]).current_dir(&new).env("HOME", &new_home).env("ELAN_HOME", &elan).env("LAKE_NO_CACHE", "1").env("LEAP_NATIVE", "off")
        .env_remove("LEAP_TOOLCHAIN").env_remove("LEAP_BUILD_CACHE").env_remove("LEAP_RUN_CACHE_DIR");
    let out = run_fixture_command(&mut cmd);
    let log = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(out.status.success(), "{log}");
    assert!(!new.join(".lake/leap/config").exists() && !new_home.join(".cache/leap/resolver").exists(),
        "a new project with Mathlib starts Lake's resolver, though the release brings configurations for {in_lean:?}:\n{log}");

    // Build a minimal `lakefile.toml` workspace depending on the shipped `proofwidgets` lakefile.lean.
    let ws = root.join("ws");
    let pw = ws.join("packages/proofwidgets");
    let pw_widget = pw.join("widget");
    fs::create_dir_all(pw_widget.join("src")).unwrap();
    fs::create_dir_all(pw_widget.join("js")).unwrap();
    fs::write(ws.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    fs::write(
        ws.join("lakefile.toml"),
        "name = \"app\"\ndefaultTargets = [\"App\"]\n\
         [[require]]\nname = \"proofwidgets\"\npath = \"packages/proofwidgets\"\n\
         [[lean_lib]]\nname = \"App\"\n",
    )
    .unwrap();
    fs::write(ws.join("App.lean"), "import ProofWidgets\ndef x : Nat := 1\n").unwrap();
    fs::write(pw.join("lakefile.lean"), include_bytes!("../../lakefiles/proofwidgets.lean")).unwrap();
    fs::write(pw.join("ProofWidgets.lean"), "def pwVal : Nat := 42\n").unwrap();
    fs::write(pw_widget.join("package.json"), "{}\n").unwrap();
    fs::write(pw_widget.join("package-lock.json"), "{}\n").unwrap();
    fs::write(pw_widget.join("rollup.config.js"), "export default {};\n").unwrap();
    fs::write(pw_widget.join("tsconfig.json"), "{}\n").unwrap();

    // Seed ProofWidgets' `widget/js/lake.trace` with a stub `npm` once, then wipe `.lake/leap` and use a fresh HOME.
    let fake_bin = root.join("fake-bin");
    fs::create_dir_all(&fake_bin).unwrap();
    let fake_npm = fake_bin.join("npm");
    fs::write(&fake_npm, "#!/bin/sh\nif [ \"$1\" = \"install\" ]; then printf '{}\\n' > package-lock.json; fi\nexit 0\n").unwrap();
    fs::set_permissions(&fake_npm, fs::Permissions::from_mode(0o755)).unwrap();
    let prep_path = format!("{}:{}", fake_bin.display(), std::env::var("PATH").unwrap_or_default());
    let prep_home = root.join("prep-home");
    fs::create_dir_all(&prep_home).unwrap();
    let mut prep_cmd = Command::new(&leap);
    prep_cmd
        .args(["build", "--no-cache"])
        .current_dir(&ws)
        .env("HOME", &prep_home)
        .env("ELAN_HOME", &elan)
        .env("PATH", &prep_path)
        .env("LAKE_NO_CACHE", "1")
        .env("LEAP_NATIVE", "off")
        .env_remove("LEAP_TOOLCHAIN")
        .env_remove("LEAP_BUILD_CACHE")
        .env_remove("LEAP_RUN_CACHE_DIR");
    let prep_out = run_fixture_command(&mut prep_cmd);
    assert!(
        prep_out.status.success(),
        "prep build failed:\n{}\n{}",
        String::from_utf8_lossy(&prep_out.stdout),
        String::from_utf8_lossy(&prep_out.stderr),
    );
    assert!(pw_widget.join("js/lake.trace").is_file(), "prep build must produce widget/js/lake.trace");

    // Cold build from the packaged distribution with a clean HOME and clean `.lake/leap`.
    fs::remove_dir_all(ws.join(".lake/leap")).unwrap();
    let user_home = root.join("user-home");
    fs::create_dir_all(&user_home).unwrap();
    let run_ws = || {
        let mut cmd = Command::new(&leap);
        cmd.args(["build", "--no-cache"])
            .current_dir(&ws)
            .env("HOME", &user_home)
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_NATIVE", "off")
            .env_remove("LEAP_TOOLCHAIN")
            .env_remove("LEAP_BUILD_CACHE")
            .env_remove("LEAP_RUN_CACHE_DIR");
        let out = run_fixture_command(&mut cmd);
        let log = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        (out.status.success(), log)
    };

    let (ok_cold, log_cold) = run_ws();
    assert!(ok_cold, "cold build from bundled distribution failed:\n{log_cold}");
    let nc_dir = ws.join(".lake/leap/natives-check");
    assert!(
        nc_dir.is_dir(),
        "cold build must seed .lake/leap/natives-check when bundled proofwidgets lake-config hits:\n{log_cold}",
    );
    let has_pw_check = fs::read_dir(&nc_dir)
        .unwrap()
        .filter_map(|e| e.ok())
        .any(|e| {
            let tbl = e.path().join("table.json");
            tbl.is_file()
                && fs::read_to_string(&tbl)
                    .map(|s| s.contains("proofwidgets ProofWidgets"))
                    .unwrap_or(false)
        });
    assert!(has_pw_check, "natives-check table.json must record proofwidgets ProofWidgets after cold build");

    // First rebuild after an edit must reuse the cached plan and natives-check without rebuilding natives.
    fs::write(ws.join("App.lean"), "import ProofWidgets\ndef x : Nat := 2\n").unwrap();
    let (ok_edit1, log_edit1) = run_ws();
    assert!(ok_edit1, "first rebuild failed:\n{log_edit1}");
    assert!(
        log_edit1.contains("Using cached workspace plan."),
        "first rebuild should use cached workspace plan:\n{log_edit1}",
    );
    assert!(
        !log_edit1.contains("Building native libraries..."),
        "first rebuild must not re-run Building native libraries:\n{log_edit1}",
    );
}

/// A dependency image can hold a different order or a strict superset. After
/// a refused load, only this build's dependencies belong in the kernel.
#[test]
fn damaged_dependency_image_replays_the_requested_modules() {
    use std::fs;
    use std::os::unix::process::CommandExt;

    let project = Project::temporary("App");
    let dir = &project.0;
    let write = |path: &str, body: &str| fs::write(dir.join(path), body).unwrap();
    fs::create_dir_all(dir.join("dep/Lib")).unwrap();
    fs::create_dir(dir.join("App")).unwrap();
    write("lean-toolchain", include_str!("../../lean-meta/lean-toolchain"));
    write("lakefile.toml", "name = \"App\"\n[[require]]\nname = \"lib\"\npath = \"dep\"\n[[lean_lib]]\nname = \"App\"\n");
    write("dep/lakefile.toml", "name = \"lib\"\n[[lean_lib]]\nname = \"Lib\"\n");
    let build = |target: &str, jobs: &str| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_leap-elab"));
        cmd.arg0("leap").args(["build", "--offline", "--no-olean", "-j", jobs, target]).current_dir(dir)
            .env("HOME", dir).env("LEAP_TOOLCHAIN", toolchain_set()).env("LEAP_NATIVE", "off")
            .env_remove("LEAP_BUILD_CACHE").env_remove("LEAP_RUN_CACHE_DIR")
            .env("LEAP_LOG_STARTUP", "1").env("LEAP_NO_INSTR", "1");
        let output = run_fixture_command(&mut cmd);
        assert!(output.status.success(), "{}\n{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
        let messages = format!("{}\n{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
        (fs::read_to_string(dir.join(".lake/leap/build.log")).unwrap(), messages)
    };

    // The minimum partial set has 64 modules. Install Z before A, which
    // sorts first in the compact set, to force a nontrivial slot map.
    let mut imports = String::from("module\n");
    for i in 0..64 {
        write(&format!("dep/Lib/Z{i}.lean"), &format!("module\npublic abbrev z{i} := {i}\n"));
        imports.push_str(&format!("public import Lib.Z{i}\n"));
    }
    write("App/Seed.lean", &imports);
    build("+App.Seed", "3");
    // With sixteen more, too many to replay over the image of the first, the build makes one of all.
    const MORE: usize = 16;
    const ALL: usize = 64 + MORE;
    write("dep/Lib/A.lean", "module\npublic abbrev a := 42\n");
    let mut more = String::from("public import Lib.A\n");
    for i in 1..MORE {
        write(&format!("dep/Lib/B{i}.lean"), &format!("module\npublic abbrev b{i} := {i}\n"));
        more.push_str(&format!("public import Lib.B{i}\n"));
    }
    let full = |i| write("App/Test.lean", &format!("{imports}{more}public theorem test{i} : a + z0 = 42 := rfl\n"));
    full(0);
    build("+App.Test", "3");

    let cache = dir.join(".cache/leap");
    let toolchain = fs::read_to_string(toolchain_set().join("modules.txt")).unwrap().lines().count();
    let image = |extra: usize| {
        fs::read_dir(cache.join("snapshots")).unwrap().map(|e| e.unwrap().path())
            .find(|p| fs::metadata(p.join("sections.bin")).is_ok_and(|m| m.len() == 36 * (toolchain + extra) as u64))
            .expect("dependency image")
    };
    // Preserve the sealed file length so the kernel must detect the damage.
    let damage = |dir: &std::path::Path| {
        let path = dir.join("kernel.image");
        let bad = dir.join("bad.image");
        fs::File::create(&bad).unwrap().set_len(fs::metadata(&path).unwrap().len()).unwrap();
        fs::rename(bad, path).unwrap();
    };
    fs::remove_dir_all(image(64)).unwrap();
    let refused = image(ALL);
    damage(&refused);
    // A concurrent reader keeps its files. The warning must reach the CLI.
    let reader = fs::File::open(refused.with_extension("lease")).unwrap();
    reader.lock_shared().unwrap();
    full(1);
    let (log, messages) = build("+App.Test", "1");
    assert!(log.contains(&format!("kernel.image: projected {ALL}/{ALL}")) && log.contains("dependency kernel image unreadable"), "{log}");
    assert!(log.contains(&format!("replaying {ALL}/{} modules (prefix {toolchain})", toolchain + ALL)), "{log}");
    assert!(messages.contains(&format!("warning: cannot repair kernel image {}", refused.join("kernel.image").display())), "{messages}");
    assert!(!messages.contains("Skipping further cache writes"), "{messages}");
    assert!(refused.join("kernel.image").exists());
    drop(reader);

    // A compact replay of the subset must leave the name from Lib.A free.
    let subset = |i| write("App/Test.lean", &format!("{imports}public abbrev a := z0\npublic theorem test{i} : a = 0 := rfl\n"));
    subset(2);
    let (log, messages) = build("+App.Test", "3");
    assert!(log.contains(&format!("kernel.image: projected 64/{ALL}")) && log.contains("dependency kernel image unreadable"), "{log}");
    assert!(!messages.contains("cannot repair kernel image"), "{messages}");
    assert!(!refused.exists());
    assert!(image(64).join("kernel.image").is_file());
    subset(3);
    let (log, _) = build("+App.Test", "3");
    assert!(!log.contains("kernel.image: replaying") && !log.contains("dependency kernel image unreadable"), "{log}");

    damage(&image(0));
    write("App/Small.lean", "theorem tiny : True := by trivial\n");
    let (log, messages) = build("+App.Small", "1");
    assert!(log.contains("dependency kernel image unreadable"), "{log}");
    assert!(log.contains(&format!("replaying {toolchain}/{toolchain} modules (prefix 0)")), "{log}");
    assert!(!messages.contains("cannot repair kernel image"), "{messages}");
    write("App/Small.lean", "theorem nextTiny : True := by trivial\n");
    let (log, _) = build("+App.Small", "1");
    assert!(!log.contains("kernel.image: replaying") && !log.contains("dependency kernel image unreadable"), "{log}");
    assert!(fs::read_dir(cache.join("ws-dep-staging")).unwrap().all(|e| !e.unwrap().path().is_dir()));
}

/// `--run-main` (launcher executables and `leap exe`) projects a covering dependency kernel image
/// just as `leap build` does, instead of replaying the dependency subset from scratch on first run,
/// and supports dynamic `importModules` under the projected slot map.
#[test]
fn run_main_projects_covering_dependency_kernel_image() {
    use std::fs;
    use std::os::unix::process::CommandExt;

    let project = Project::temporary("AppExe");
    let dir = &project.0;
    let write = |path: &str, body: &str| fs::write(dir.join(path), body).unwrap();
    fs::create_dir_all(dir.join("dep/Lib")).unwrap();
    fs::create_dir(dir.join("App")).unwrap();
    write("lean-toolchain", include_str!("../../lean-meta/lean-toolchain"));
    write(
        "lakefile.toml",
        "name = \"App\"\n\
[[require]]\nname = \"lib\"\npath = \"dep\"\n\
[[lean_lib]]\nname = \"App\"\n\
[[lean_exe]]\nname = \"app\"\nroot = \"Main\"\n\
[[lean_exe]]\nname = \"meta_app\"\nroot = \"MetaMain\"\nsupportInterpreter = true\n\
[[lean_exe]]\nname = \"loader_app\"\nroot = \"LoaderMain\"\n\
[[lean_exe]]\nname = \"interp_app\"\nroot = \"InterpMain\"\nsupportInterpreter = true\n",
    );
    write("dep/lakefile.toml", "name = \"lib\"\n[[lean_lib]]\nname = \"Lib\"\n");
    let run_leap = |args: &[&str]| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_leap-elab"));
        cmd.arg0("leap").args(args).current_dir(dir)
            .env("HOME", dir).env("LEAP_TOOLCHAIN", toolchain_set()).env("LEAP_NATIVE", "off")
            .env_remove("LEAP_BUILD_CACHE").env_remove("LEAP_RUN_CACHE_DIR")
            .env("LEAP_LOG_STARTUP", "1").env("LEAP_NO_INSTR", "1");
        let output = run_fixture_command(&mut cmd);
        assert!(
            output.status.success(),
            "leap {:?} failed:\nstdout:\n{}\nstderr:\n{}",
            args,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        output
    };
    let run_bin = |bin: &str| {
        let mut cmd = Command::new(dir.join(bin));
        cmd.current_dir(dir)
            .env("HOME", dir).env("LEAP_TOOLCHAIN", toolchain_set()).env("LEAP_NATIVE", "off")
            .env_remove("LEAP_BUILD_CACHE").env_remove("LEAP_RUN_CACHE_DIR")
            .env("LEAP_LOG_STARTUP", "1").env("LEAP_NO_INSTR", "1");
        let output = run_fixture_command(&mut cmd);
        assert!(
            output.status.success(),
            "{bin} failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        output
    };

    // Build a 65-module superset dependency image (`Lib.Z0..Z63` + `Lib.A`), then keep `.lake`
    // intact while building executables importing only the 64-module subset `Lib.Z0..Z63`.
    let mut imports = String::from("module\n");
    let mut plain_imports = String::new();
    for i in 0..64 {
        write(&format!("dep/Lib/Z{i}.lean"), &format!("module\npublic abbrev z{i} := {i}\n"));
        imports.push_str(&format!("public import Lib.Z{i}\n"));
        plain_imports.push_str(&format!("import Lib.Z{i}\n"));
    }
    write("dep/Lib/A.lean", "module\npublic abbrev a := 42\n");
    write("App/Full.lean", &format!("{imports}public import Lib.A\npublic theorem full : a + z0 = 42 := rfl\n"));
    write("App/Helper.lean", &format!("{plain_imports}def helperVal : Nat := z63 + 1\n"));
    write("Main.lean", &format!("{plain_imports}def main : IO Unit := IO.println (z0 + z63)\n"));
    write(
        "MetaMain.lean",
        "import App.Helper\nimport Lean\n\
def main : IO Unit := do\n\
  let env ← Lean.importModules #[{ module := `App.Helper }] {}\n\
  IO.println s!\"{env.contains `helperVal} {env.contains `z63}\"\n",
    );
    let loader_src = format!(
        "{plain_imports}import Lean\n\
def main : IO Unit := do\n\
  let env ← Lean.importModules #[{{ module := `App.Full }}] {{}}\n\
  let decl := Lean.Declaration.thmDecl {{\n\
    name := `checkFull\n\
    levelParams := []\n\
    type := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.succ .zero]) (Lean.mkConst ``Nat) (Lean.mkConst `a) (Lean.mkNatLit 42)\n\
    value := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.succ .zero]) (Lean.mkConst ``Nat) (Lean.mkConst `a)\n\
  }}\n\
  let checked := match env.addDeclCore 0 0 decl none with\n\
    | .ok env' => env'.contains `checkFull\n\
    | .error _ => false\n\
  IO.println s!\"{{z0 + z63}} {{env.contains `full}} {{checked}}\"\n"
    );
    write("LoaderMain.lean", &loader_src);
    write("InterpMain.lean", &loader_src);

    run_leap(&["build", "--offline", "--no-olean", "-j", "3", "+App.Full"]);
    let cache = dir.join(".cache/leap");
    let toolchain = fs::read_to_string(toolchain_set().join("modules.txt")).unwrap().lines().count();
    let find_image = |extra: usize| {
        fs::read_dir(cache.join("snapshots")).unwrap().map(|e| e.unwrap().path())
            .find(|p| fs::metadata(p.join("sections.bin")).is_ok_and(|m| m.len() == 36 * (toolchain + extra) as u64))
    };
    assert!(find_image(65).is_some(), "expected 65-module superset dependency kernel image");
    assert!(find_image(64).is_none(), "unexpected 64-module dependency kernel image before subset build");

    // 1. Keep `.lake` from `+App.Full`: `Lib.A` and `App.Full` are carried into the workspace set
    //    above `layers.base`. `app`, `loader_app` (`supportInterpreter = false`), `interp_app`
    //    (`supportInterpreter = true`), and `meta_app` all bind `Lib.A` to its image slot,
    //    project 64/65 without writing image(64), and preserve dynamic `importModules` + kernel
    //    checks over `App.Full` and bound `Lib.A`.
    run_leap(&["build", "--offline", "--no-olean", "app"]);
    let build_log = fs::read_to_string(dir.join(".lake/leap/build.log")).unwrap();
    assert!(build_log.contains("kernel.image: projected 64/65"), "{build_log}");
    assert!(find_image(64).is_none(), "build should project 64/65 without writing a 64-module image");

    let out1 = run_leap(&["exe", "app"]);
    assert_eq!(String::from_utf8_lossy(&out1.stdout).trim(), "63");
    assert!(find_image(64).is_none(), "run_main should project 64/65 without writing a 64-module image");
    let out2 = run_leap(&["exe", "app"]);
    assert_eq!(String::from_utf8_lossy(&out2.stdout).trim(), "63");

    run_leap(&["build", "--offline", "--no-olean", "loader_app"]);
    let out_loader = run_leap(&["exe", "loader_app"]);
    assert_eq!(String::from_utf8_lossy(&out_loader.stdout).trim(), "63 true true");
    assert!(find_image(64).is_none(), "loader_app should bind Lib.A and project 64/65 without writing image(64)");

    run_leap(&["build", "--offline", "--no-olean", "interp_app"]);
    let out_interp = run_leap(&["exe", "interp_app"]);
    assert_eq!(String::from_utf8_lossy(&out_interp.stdout).trim(), "63 true true");
    assert!(find_image(64).is_none(), "interp_app should bind Lib.A and project 64/65 without writing image(64)");

    run_leap(&["build", "--offline", "--no-olean", "meta_app"]);
    let out_meta = run_leap(&["exe", "meta_app"]);
    assert_eq!(String::from_utf8_lossy(&out_meta.stdout).trim(), "true true");
    assert!(find_image(64).is_none(), "dynamic importModules in run_main should reuse the projected image");

    // 2. Stale-hash refusal: change `Lib.A` so the workspace set carries a newer `Lib.A` above
    //    `layers.base` while only the older 65-module image remains in the cache. Projection must
    //    refuse the stale image, replay cleanly, and run `loader_app` with the updated `Lib.A`.
    let old_img65 = find_image(65).expect("older 65-module image");
    write("dep/Lib/A.lean", "module\npublic abbrev a := 43\n");
    write("App/Full.lean", &format!("{imports}public import Lib.A\npublic theorem full : a + z0 = 43 := rfl\n"));
    run_leap(&["build", "--offline", "--no-olean", "-j", "3", "+App.Full"]);
    // Remove the newly published 65-module image so only the older `old_img65` (with `a := 42`) exists.
    for entry in fs::read_dir(cache.join("snapshots")).unwrap() {
        let p = entry.unwrap().path();
        if p != old_img65 && fs::metadata(p.join("sections.bin")).is_ok_and(|m| m.len() == 36 * (toolchain + 65) as u64) {
            fs::remove_dir_all(&p).unwrap();
            let _ = fs::remove_file(p.with_extension("lease"));
        }
    }
    write(
        "LoaderMain.lean",
        &format!(
            "{plain_imports}import Lean\n\
def main : IO Unit := do\n\
  let env ← Lean.importModules #[{{ module := `App.Full }}] {{}}\n\
  let decl := Lean.Declaration.thmDecl {{\n\
    name := `checkFull43\n\
    levelParams := []\n\
    type := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.succ .zero]) (Lean.mkConst ``Nat) (Lean.mkConst `a) (Lean.mkNatLit 43)\n\
    value := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.succ .zero]) (Lean.mkConst ``Nat) (Lean.mkConst `a)\n\
  }}\n\
  let checked := match env.addDeclCore 0 0 decl none with\n\
    | .ok env' => env'.contains `checkFull43\n\
    | .error _ => false\n\
  IO.println s!\"{{z0 + z63}} {{env.contains `full}} {{checked}}\"\n"
        ),
    );
    run_leap(&["build", "--offline", "--no-olean", "loader_app"]);
    let out_stale = run_leap(&["exe", "loader_app"]);
    assert_eq!(String::from_utf8_lossy(&out_stale.stdout).trim(), "63 true true");
    let img64 = find_image(64).expect("stale-hash refusal should replay and publish a 64-module image");

    // 3. Damaged covering image recovery directly via `.lake/build/bin/loader_app`: restore
    //    `Lib.A := 42` so `old_img65` matches again, remove `img64`, corrupt `old_img65` in place,
    //    and run `.lake/build/bin/loader_app` directly so `--run-main` evicts the damaged image,
    //    clears bound slots, replays `Lib.A` and `App.Full`, and succeeds twice in a row.
    fs::remove_dir_all(&img64).unwrap();
    let _ = fs::remove_file(img64.with_extension("lease"));
    write("dep/Lib/A.lean", "module\npublic abbrev a := 42\n");
    write("App/Full.lean", &format!("{imports}public import Lib.A\npublic theorem full : a + z0 = 42 := rfl\n"));
    write("LoaderMain.lean", &loader_src);
    run_leap(&["build", "--offline", "--no-olean", "-j", "3", "+App.Full"]);
    run_leap(&["build", "--offline", "--no-olean", "loader_app"]);
    assert!(find_image(64).is_none());
    let damaged = find_image(65).expect("covering 65-module image");
    let img_path = damaged.join("kernel.image");
    let bad_path = damaged.join("bad.image");
    fs::File::create(&bad_path).unwrap().set_len(fs::metadata(&img_path).unwrap().len()).unwrap();
    fs::rename(&bad_path, &img_path).unwrap();

    let out_rec1 = run_bin(".lake/build/bin/loader_app");
    assert_eq!(String::from_utf8_lossy(&out_rec1.stdout).trim(), "63 true true");
    assert!(!damaged.exists(), "damaged covering image should be evicted after recovery");
    assert!(find_image(64).is_some(), "recovery under run_main should publish a clean 64-module image");
    let out_rec2 = run_bin(".lake/build/bin/loader_app");
    assert_eq!(String::from_utf8_lossy(&out_rec2.stdout).trim(), "63 true true");
}

/// Repeated edits to a small local dependency skip writing a new dependency `kernel.image`,
/// live-replay the layered dependency suffix on subsequent workspace edits, and still reject
/// an invalid proof in the kernel.
#[test]
fn incremental_dependency_edits_skip_kernel_image_and_still_kernel_check() {
    use std::fs;
    use std::os::unix::process::CommandExt;

    let project = Project::temporary("DepEditSkipImg");
    let dir = &project.0;
    let write = |path: &str, body: &str| fs::write(dir.join(path), body).unwrap();
    fs::create_dir_all(dir.join("dep/Lib")).unwrap();
    write("lean-toolchain", include_str!("../../lean-meta/lean-toolchain"));
    write(
        "lakefile.toml",
        "name = \"App\"\n\
[[require]]\nname = \"lib\"\npath = \"dep\"\n\
[[lean_lib]]\nname = \"Main\"\n",
    );
    write("dep/lakefile.toml", "name = \"lib\"\n[[lean_lib]]\nname = \"Lib\"\n");

    let mut leaf_imports = String::new();
    for i in 0..9 {
        write(&format!("dep/Lib/M{i}.lean"), &format!("def m{i} : Nat := {i}\n"));
        leaf_imports.push_str(&format!("import Lib.M{i}\n"));
    }
    write("dep/Lib/M9.lean", &format!("{leaf_imports}def m9 : Nat := m0 + m8 + 1\n"));
    write("Main.lean", "import Lib.M9\ndef answer : Nat := m9 + 1\n");

    let run_leap_raw = |args: &[&str]| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_leap-elab"));
        cmd.arg0("leap").args(args).current_dir(dir)
            .env("HOME", dir).env("LEAP_TOOLCHAIN", toolchain_set()).env("LEAP_NATIVE", "off")
            .env_remove("LEAP_BUILD_CACHE").env_remove("LEAP_RUN_CACHE_DIR")
            .env("LEAP_LOG_STARTUP", "1").env("LEAP_NO_INSTR", "1");
        run_fixture_command(&mut cmd)
    };
    let run_leap = |args: &[&str]| {
        let output = run_leap_raw(args);
        assert!(
            output.status.success(),
            "leap {:?} failed:\nstdout:\n{}\nstderr:\n{}",
            args,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        output
    };
    let cache = dir.join(".cache/leap");
    let toolchain = fs::read_to_string(toolchain_set().join("modules.txt")).unwrap().lines().count();
    let count_images = || {
        fs::read_dir(cache.join("snapshots"))
            .map(|rd| {
                rd.flatten()
                    .filter(|e| e.path().join("kernel.image").is_file())
                    .count()
            })
            .unwrap_or(0)
    };
    let count_dep_images = || {
        fs::read_dir(cache.join("snapshots"))
            .map(|rd| {
                rd.flatten()
                    .filter(|e| {
                        let p = e.path();
                        p.join("kernel.image").is_file()
                            && fs::metadata(p.join("sections.bin"))
                                .is_ok_and(|m| m.len() > 36 * toolchain as u64)
                    })
                    .count()
            })
            .unwrap_or(0)
    };

    // Cold build creates the initial 10-module dependency kernel image (plus any toolchain image).
    run_leap(&["build", "--offline", "--no-olean", "-j", "2", "Main"]);
    let images_after_cold = count_images();
    assert_eq!(count_dep_images(), 1, "cold build should publish one dependency kernel image");

    // Three consecutive edits to the local dependency skip rewriting `kernel.image`.
    for v in 2..=4 {
        write("dep/Lib/M9.lean", &format!("{leaf_imports}def m9 : Nat := m0 + m8 + {v}\n"));
        run_leap(&["build", "--offline", "--no-olean", "-j", "2", "Main"]);
        assert_eq!(
            count_images(),
            images_after_cold,
            "incremental dependency edit #{v} must not write a new kernel.image"
        );
    }

    // A subsequent workspace edit live-replays the 10-module layered dependency suffix in memory.
    // Verify the kernel sees the updated `m9 = 12` (not the cold image's stale `m9 = 9`) via
    // `addDecl`: `m9 = 9` with `Eq.refl` must be rejected by the kernel, while `m9 = 12` succeeds.
    let main_check_m9 = |expected: u32, name: &str| {
        format!(
            "import Lib.M9\n\
import Lean\n\
open Lean Elab Command\n\
elab \"#check_m9\" : command => do\n\
  let d := Declaration.thmDecl {{\n\
    name := `{name}\n\
    levelParams := []\n\
    type := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat) (mkConst `m9) (mkNatLit {expected})\n\
    value := mkApp2 (mkConst ``Eq.refl [Level.succ .zero]) (mkConst ``Nat) (mkConst `m9)\n\
  }}\n\
  liftCoreM <| addDecl d\n\
#check_m9\n\
def answer : Nat := m9 + 2\n"
        )
    };
    write("Main.lean", &main_check_m9(9, "staleM9"));
    let stale = run_leap_raw(&["build", "--offline", "--no-olean", "-j", "2", "Main"]);
    assert!(!stale.status.success(), "stale m9 = 9 proof must fail in the kernel");
    let stale_out = format!(
        "{}\n{}",
        String::from_utf8_lossy(&stale.stdout),
        String::from_utf8_lossy(&stale.stderr)
    );
    assert!(
        stale_out.contains("(kernel)"),
        "expected kernel rejection for stale m9 = 9, got:\n{stale_out}"
    );
    let stale_log = fs::read_to_string(dir.join(".lake/leap/build.log")).unwrap();
    assert!(
        stale_log.contains("kernel.image: live-replayed 10 modules over"),
        "expected layered dependency live replay in build.log:\n{stale_log}"
    );

    write("Main.lean", &main_check_m9(12, "freshM9"));
    run_leap(&["build", "--offline", "--no-olean", "-j", "2", "Main"]);
    let build_log = fs::read_to_string(dir.join(".lake/leap/build.log")).unwrap();
    assert!(
        build_log.contains("kernel.image: live-replayed 10 modules over"),
        "expected layered dependency live replay in build.log:\n{build_log}"
    );
    assert_eq!(
        count_images(),
        images_after_cold,
        "workspace edit over live-replayed dependency suffix must not write a new kernel.image"
    );
    assert!(
        !dir.join(".lake/leap/ready.pid").exists(),
        "10-module dependency (< 16) must not spawn background image warming"
    );

    // An edit that adds a kernel-rejected false proof in the dependency must still fail in the kernel.
    write(
        "dep/Lib/M9.lean",
        &format!(
            "{leaf_imports}import Lean\n\
open Lean Elab Command\n\
elab \"#add_bad\" : command => do\n\
  let d := Declaration.thmDecl {{\n\
    name := `badDepProof\n\
    levelParams := []\n\
    type := mkConst ``False\n\
    value := mkConst ``True.intro\n\
  }}\n\
  liftCoreM <| addDecl d\n\
#add_bad\n\
def m9 : Nat := m0 + m8 + 5\n"
        ),
    );
    let bad = run_leap_raw(&["build", "--offline", "--no-olean", "-j", "2", "Main"]);
    assert!(!bad.status.success(), "false proof in local dependency must fail the build");
    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&bad.stdout),
        String::from_utf8_lossy(&bad.stderr)
    );
    assert!(
        combined.contains("(kernel) declaration type mismatch"),
        "expected kernel rejection diagnostic, got:\n{combined}"
    );

    // Restoring a valid dependency recovers cleanly without writing a new kernel image, and the
    // kernel accepts the updated `m9 = 14` value.
    write("dep/Lib/M9.lean", &format!("{leaf_imports}def m9 : Nat := m0 + m8 + 6\n"));
    write("Main.lean", &main_check_m9(14, "recoveredM9"));
    run_leap(&["build", "--offline", "--no-olean", "-j", "2", "Main"]);
    assert_eq!(
        count_images(),
        images_after_cold,
        "recovery edit must still avoid writing a redundant kernel.image"
    );
}

/// A workspace edit over a live-replayed dependency suffix of at least `MIN_WS_KERNEL_IMAGE_MODULES`
/// (16) modules warms the dependency set's exact `kernel.image` in the background (`image_in_background`)
/// so subsequent workspace builds map the cached image with no live replay.
#[test]
fn workspace_edit_warms_large_dependency_kernel_image_in_background() {
    use std::fs;
    use std::os::unix::process::CommandExt;
    use std::time::{Duration, Instant};

    let project = Project::temporary("DepEditBgWarm");
    let dir = &project.0;
    let write = |path: &str, body: &str| fs::write(dir.join(path), body).unwrap();
    fs::create_dir_all(dir.join("dep/Lib")).unwrap();
    write("lean-toolchain", include_str!("../../lean-meta/lean-toolchain"));
    write(
        "lakefile.toml",
        "name = \"App\"\n\
[[require]]\nname = \"lib\"\npath = \"dep\"\n\
[[lean_lib]]\nname = \"Main\"\n",
    );
    write("dep/lakefile.toml", "name = \"lib\"\n[[lean_lib]]\nname = \"Lib\"\n");

    let mut leaf_imports = String::new();
    for i in 0..15 {
        write(&format!("dep/Lib/M{i}.lean"), &format!("def m{i} : Nat := {i}\n"));
        leaf_imports.push_str(&format!("import Lib.M{i}\n"));
    }
    write("dep/Lib/M15.lean", &format!("{leaf_imports}def m15 : Nat := m0 + m14 + 1\n"));
    write("Main.lean", "import Lib.M15\ndef answer : Nat := m15 + 1\n");

    let run_leap = |args: &[&str]| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_leap-elab"));
        cmd.arg0("leap").args(args).current_dir(dir)
            .env("HOME", dir).env("LEAP_TOOLCHAIN", toolchain_set()).env("LEAP_NATIVE", "off")
            .env_remove("LEAP_BUILD_CACHE").env_remove("LEAP_RUN_CACHE_DIR")
            .env("LEAP_LOG_STARTUP", "1").env("LEAP_NO_INSTR", "1");
        let output = run_fixture_command(&mut cmd);
        assert!(
            output.status.success(),
            "leap {:?} failed:\nstdout:\n{}\nstderr:\n{}",
            args,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        output
    };
    let cache = dir.join(".cache/leap");
    let count_images = || {
        fs::read_dir(cache.join("snapshots"))
            .map(|rd| {
                rd.flatten()
                    .filter(|e| e.path().join("kernel.image").is_file())
                    .count()
            })
            .unwrap_or(0)
    };
    let ready_running = || {
        let Ok(text) = fs::read_to_string(dir.join(".lake/leap/ready.pid")) else {
            return false;
        };
        let pid = text.trim();
        !pid.is_empty()
            && Command::new("kill")
                .args(["-0", pid])
                .stdout(std::process::Stdio::null())
                .stderr(std::process::Stdio::null())
                .status()
                .is_ok_and(|s| s.success())
    };

    // 1. Cold build publishes the initial 16-module dependency kernel image.
    run_leap(&["build", "--offline", "--no-olean", "-j", "2", "Main"]);
    let images_after_cold = count_images();

    // 2. Editing one dependency module skips rewriting `kernel.image` and does not start warming.
    write("dep/Lib/M15.lean", &format!("{leaf_imports}def m15 : Nat := m0 + m14 + 2\n"));
    run_leap(&["build", "--offline", "--no-olean", "-j", "2", "Main"]);
    assert_eq!(count_images(), images_after_cold, "dependency edit must not write a new kernel.image");
    assert!(!dir.join(".lake/leap/ready.pid").exists(), "dependency edit must not start background image warming");

    // 3. First workspace edit live-replays the 16-module suffix and triggers `image_in_background`.
    write("Main.lean", "import Lib.M15\ndef answer : Nat := m15 + 2\n");
    run_leap(&["build", "--offline", "--no-olean", "-j", "2", "Main"]);
    let first_ws_log = fs::read_to_string(dir.join(".lake/leap/build.log")).unwrap();
    assert!(
        first_ws_log.contains("kernel.image: live-replayed 16 modules over"),
        "expected first workspace edit to live-replay 16 modules:\n{first_ws_log}"
    );

    // 4. Wait for the background `leap cache ready --image` job to publish the exact image and exit.
    let deadline = Instant::now() + Duration::from_secs(60);
    while count_images() <= images_after_cold || ready_running() {
        assert!(
            Instant::now() < deadline,
            "timed out waiting for background dependency kernel.image (images={}, after_cold={}, ready_running={})",
            count_images(),
            images_after_cold,
            ready_running()
        );
        std::thread::sleep(Duration::from_millis(50));
    }
    assert_eq!(count_images(), images_after_cold + 1, "background warming should publish the exact dependency image");

    // 5. Next workspace edit maps the warmed exact image directly without live replay.
    write("Main.lean", "import Lib.M15\ndef answer : Nat := m15 + 3\n");
    run_leap(&["build", "--offline", "--no-olean", "-j", "2", "Main"]);
    let next_ws_log = fs::read_to_string(dir.join(".lake/leap/build.log")).unwrap();
    assert!(
        !next_ws_log.contains("live-replayed"),
        "workspace edit after background warming must map exact kernel.image without live replay:\n{next_ws_log}"
    );
}

/// Interactive LSP queries (`plainGoal`, `getInteractiveGoals`, `hover`, `completion`) must answer
/// promptly once the elaboration they depend on is ready, without waiting behind trailing commands
/// or post-edit `$/leap/moduleRefs` collection.
#[test]
fn lsp_interactive_requests_answer_promptly() {
    let fixture = Project::temporary("lsp_prompt");
    let root = &fixture.0;
    let inst = root.join("install");
    std::fs::create_dir_all(&inst).unwrap();
    let (leap, leap_home, elan) = leap_install(&inst);
    let lake = leap.parent().unwrap().join("lake");
    std::os::unix::fs::symlink(&leap, &lake).unwrap();
    let ws = root.join("ws");
    std::fs::create_dir_all(&ws).unwrap();
    std::fs::write(ws.join("lean-toolchain"), include_str!("../../lean-meta/lean-toolchain")).unwrap();
    std::fs::write(
        ws.join("lakefile.toml"),
        "name = \"Example\"\ndefaultTargets = [\"Example\"]\n[[lean_lib]]\nname = \"Example\"\n",
    )
    .unwrap();
    let mut cmd = Command::new("python3");
    cmd.arg("tests/fixtures/lsp_prompt_requests.py")
        .arg(&lake)
        .arg(&ws)
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_TOOLCHAIN", toolchain_set())
        .env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1")
        .env("LAKE_NO_CACHE", "1")
        .env("LEAP_CACHE_URL", "http://127.0.0.1:9")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH")
        .env_remove("LEAP_BUILD_CACHE");
    let output = run_fixture_command(&mut cmd);
    assert!(
        output.status.success(),
        "lsp_prompt_requests failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
}

/// An elaborator that an edit changes runs its new code from then on, however often it changes and also when an
/// earlier text comes back.
#[test]
fn lsp_edited_elaborators_run_their_current_code() {
    use std::fs;
    let fixture = Project::temporary("lsp_edited_elaborators");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let project = root.join("proj");
    fs::create_dir_all(&project).unwrap();
    fs::write(project.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    let mut cmd = Command::new("python3");
    cmd.args(["-B", "tests/fixtures/lsp_edited_elaborators.py"])
        .arg(&leap)
        .arg(&project)
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_BUILD_CACHE", run_cache())
        .env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_BUILD_ERROR_FD")
        .env_remove("LEAP_RUN_CACHE_DIR")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let out = run_fixture_command(&mut cmd);
    assert!(
        out.status.success(),
        "lsp_edited_elaborators:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

/// In the editor too, an elaborator that a project registers for the end of the file runs after each edit (#1023).
#[test]
fn lsp_elaborators_of_the_end_of_the_file_run_after_each_edit() {
    let fixture = Project::temporary("lsp_end_of_file");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let project = root.join("proj");
    std::fs::create_dir_all(&project).unwrap();
    std::fs::write(project.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    let mut cmd = Command::new("python3");
    cmd.args(["-B", "tests/fixtures/lsp_end_of_file.py"]).arg(&leap).arg(&project)
        .env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache())
        .env("LEAP_NATIVE", "off").env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_BUILD_ERROR_FD").env_remove("LEAP_RUN_CACHE_DIR")
        .env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
    let out = run_fixture_command(&mut cmd);
    assert!(out.status.success(), "{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
}

/// A caught `Kernel.Exception` from a refused inductive declaration carries the provisional
/// constants the kernel installed before refusing (the inductive type and any nested auxiliary
/// types), while the live environment after catch stays rolled back.
#[test]
fn kernel_exception_environment_keeps_provisional_inductive_constants() {
    let fixture = Project::temporary("kernel_ex_provisional");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");
    let src = concat!(
        "import Lean\n",
        "open Lean\n",
        "run_cmd do\n",
        "  -- 1. Nested inductive funExpected (#672)\n",
        "  let t := mkConst `T\n",
        "  let xs := mkApp (mkConst ``List [.zero]) t\n",
        "  let decl1 := Declaration.inductDecl [] 0\n",
        "    [⟨`T, mkSort .one, [⟨`T.node, mkForall `x .default (mkApp xs t) t⟩]⟩] false\n",
        "  match (← getEnv).toKernelEnv.addDeclCore 0 1000 decl1 none with\n",
        "  | .error ex@(.funExpected env _ _) =>\n",
        "    let tTy := (env.find? `T).map (·.type)\n",
        "    let auxFound := (env.find? `_nested.List_1).isSome\n",
        "    let ctorFound := (env.find? `T.node).isSome\n",
        "    let msg ← (ex.toMessageData (← getOptions)).toString\n",
        "    logInfo m!\"case1: T={tTy == some (mkSort .one)}, aux={auxFound}, ctor={ctorFound}, hasAuxInMsg={(msg.splitOn \"_nested.List_1\").length != 1}\"\n",
        "  | _ => throwError \"case1: unexpected result\"\n",
        "  if ((← getEnv).toKernelEnv.find? `T).isSome || ((← getEnv).toKernelEnv.find? `_nested.List_1).isSome then\n",
        "    throwError \"case1: provisional constant survived rollback\"\n",
        "  -- 2. Nested inductive appTypeMismatch\n",
        "  let h := mkConst `HygTree\n",
        "  let hxs := mkApp (mkConst ``List [.zero]) h\n",
        "  let decl2 := Declaration.inductDecl [] 0\n",
        "    [⟨`HygTree, mkSort .one, [⟨`HygTree.node, mkForall `x .default (mkApp (mkConst ``Nat.succ) hxs) h⟩]⟩] false\n",
        "  match (← getEnv).toKernelEnv.addDeclCore 0 1000 decl2 none with\n",
        "  | .error ex@(.appTypeMismatch env _ _ _ _) =>\n",
        "    let hFound := (env.find? `HygTree).isSome\n",
        "    let auxFound := (env.find? `_nested.List_1).isSome\n",
        "    let msg ← (ex.toMessageData (← getOptions)).toString\n",
        "    logInfo m!\"case2: HygTree={hFound}, aux={auxFound}, hasAuxInMsg={(msg.splitOn \"_nested.List_1\").length != 1}\"\n",
        "  | _ => throwError \"case2: unexpected result\"\n",
        "  if ((← getEnv).toKernelEnv.find? `HygTree).isSome || ((← getEnv).toKernelEnv.find? `_nested.List_1).isSome then\n",
        "    throwError \"case2: provisional constant survived rollback\"\n",
        "  -- 3. Non-nested inductive funExpected\n",
        "  let b := mkConst `Bad\n",
        "  let decl3 := Declaration.inductDecl [] 0\n",
        "    [⟨`Bad, mkSort .one, [⟨`Bad.mk, mkForall `x .default (mkApp b b) b⟩]⟩] false\n",
        "  match (← getEnv).toKernelEnv.addDeclCore 0 1000 decl3 none with\n",
        "  | .error (.funExpected env _ _) =>\n",
        "    logInfo m!\"case3: Bad={(env.find? `Bad).isSome}, ctor={(env.find? `Bad.mk).isSome}\"\n",
        "  | _ => throwError \"case3: unexpected result\"\n",
        "  if ((← getEnv).toKernelEnv.find? `Bad).isSome then\n",
        "    throwError \"case3: Bad survived rollback\"\n",
    );

    let run = |dir: &std::path::Path, bin: &std::path::Path, home: Option<&std::path::Path>| -> String {
        std::fs::create_dir_all(dir).unwrap();
        std::fs::write(dir.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        std::fs::write(dir.join("lakefile.toml"), "name = \"exprov\"\ndefaultTargets = [\"Check\", \"Kinds\"]\n[[lean_lib]]\nname = \"Check\"\n[[lean_lib]]\nname = \"Kinds\"\n").unwrap();
        std::fs::write(dir.join("Check.lean"), src).unwrap();
        std::fs::write(dir.join("Kinds.lean"), include_str!("../fixtures/provisional_inductives.lean")).unwrap();
        let mut cmd = Command::new(bin);
        cmd.current_dir(dir)
            .args(["build"])
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        if let Some(h) = home {
            cmd.env("HOME", h)
                .env("LEAP_CACHE_URL", "http://127.0.0.1:9")
                .env("LEAP_BUILD_LANES", "1")
                .env_remove("LEAP_BUILD_CACHE");
        }
        let out = run_fixture_command(&mut cmd);
        let combined = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "build failed in {}:\n{combined}", dir.display());
        combined
    };

    let stock_out = run(&root.join("stock"), &elan.join("toolchains").join(toolchain).join("bin/lake"), None);
    let leap_out = run(&root.join("leap"), &leap, Some(&leap_home));
    for expected in [
        "case1: T=true, aux=true, ctor=false, hasAuxInMsg=true",
        "case2: HygTree=true, aux=true, hasAuxInMsg=true",
        "case3: Bad=true, ctor=false",
    ] {
        assert!(stock_out.contains(expected), "stock missing `{expected}`:\n{stock_out}");
        assert!(leap_out.contains(expected), "leap missing `{expected}`:\n{leap_out}");
    }
    let kinds = |out: &str| {
        let (_, text) = out.split_once("BEGIN\n").unwrap_or_else(|| panic!("no kinds:\n{out}"));
        text.split_once("END").unwrap().0.to_owned()
    };
    let expected = kinds(&stock_out);
    assert!(expected.contains("_nested.Prod_1: induct np=0 ni=0 all=[T, _nested.Prod_1] ctors=[_nested.Prod_1.mk] nested=1 rec=true refl=true"),
        "{expected}");
    assert_eq!(kinds(&leap_out), expected);
}

/// `bench/term-elab/TermElab.lean meta` reads constant attributes and metadata from each module's own
/// extension entries so unrelated modules declaring the same constant name never bleed attributes
/// (such as `defeq`, `backwardDefeq`, `protected`, or `elabWithoutExpectedType`) into each other.
#[test]
fn term_elab_meta_isolates_duplicate_names_across_unrelated_modules() {
    let fixture = Project::temporary("term_elab_meta_dup");
    let root = &fixture.0;
    let home = PathBuf::from(std::env::var_os("HOME").unwrap());
    let elan = std::env::var_os("ELAN_HOME").map_or_else(|| home.join(".elan"), PathBuf::from);
    let lean = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lean");
    let term_elab = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../bench/term-elab/TermElab.lean");

    let src_dir = root.join("src");
    let olean_dir = root.join("olean");
    std::fs::create_dir_all(&src_dir).unwrap();
    std::fs::create_dir_all(&olean_dir).unwrap();

    let files = [
        (
            "ModA",
            concat!(
                "theorem helper : True := trivial\n",
                "theorem T : helper = helper := rfl\n",
                "theorem T2 : helper = helper := Eq.refl _\n",
                "namespace NS\n",
                "protected theorem dupProt : True := trivial\n",
                "end NS\n",
                "@[elab_without_expected_type] theorem dupAttr : True := trivial\n",
                "@[elab_as_elim] theorem dupElim {motive : Nat → Prop} (h : ∀ n, motive n) (n : Nat) : motive n := h n\n",
                "set_option allowUnsafeReducibility true in @[irreducible] theorem dupRed : True := trivial\n",
                "theorem dupNoIdx (x : Nat) : no_index (x + 0) = x := Nat.add_zero x\n",
            ),
        ),
        (
            "ModB",
            concat!(
                "theorem helper : True := True.intro\n",
                "theorem T : helper = helper := Eq.refl _\n",
                "theorem T2 : helper = helper := rfl\n",
                "namespace NS\n",
                "theorem dupProt : True := True.intro\n",
                "end NS\n",
                "theorem dupAttr : True := True.intro\n",
                "theorem dupElim {motive : Nat → Prop} (h : ∀ n, motive n) (n : Nat) : motive n := h n\n",
                "theorem dupRed : True := True.intro\n",
                "axiom dupNoIdx (x : Nat) : no_index (x + 0) = x\n",
            ),
        ),
        (
            "ModMA",
            concat!(
                "module\n",
                "public theorem helper : True := trivial\n",
                "public theorem T : helper = helper := rfl\n",
                "public theorem T2 : helper = helper := Eq.refl _\n",
                "public theorem dupNoIdx (x : Nat) : no_index (x + 0) = x := Nat.add_zero x\n",
            ),
        ),
        (
            "ModMB",
            concat!(
                "module\n",
                "public theorem helper : True := True.intro\n",
                "public theorem T : helper = helper := Eq.refl _\n",
                "public theorem T2 : helper = helper := rfl\n",
                "public axiom dupNoIdx (x : Nat) : no_index (x + 0) = x\n",
            ),
        ),
    ];
    for (name, src) in files {
        let lean_file = src_dir.join(format!("{name}.lean"));
        let olean_file = olean_dir.join(format!("{name}.olean"));
        std::fs::write(&lean_file, src).unwrap();
        let mut cmd = Command::new(&lean);
        cmd.args(["-R"])
            .arg(&src_dir)
            .args(["-o"])
            .arg(&olean_file)
            .arg(&lean_file)
            .env("ELAN_HOME", &elan)
            .env_remove("LEAN_PATH");
        let out = run_fixture_command(&mut cmd);
        assert!(
            out.status.success(),
            "compiling {name} failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }

    let export = |label: &str, mods: &[&str]| -> PathBuf {
        let out_dir = root.join(label);
        let mut cmd = Command::new(&lean);
        cmd.arg("--run")
            .arg(&term_elab)
            .arg("meta")
            .arg(&out_dir)
            .args(mods)
            .arg("--")
            .args(mods)
            .env("ELAN_HOME", &elan)
            .env("LEAN_PATH", &olean_dir);
        let out = run_fixture_command(&mut cmd);
        assert!(
            out.status.success(),
            "TermElab.lean meta ({label}) failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
        out_dir
    };

    let read_mod = |dir: &std::path::Path, mod_name: &str| -> String {
        let mods = std::fs::read_to_string(dir.join("modules.txt")).unwrap();
        let idx = mods.lines().position(|m| m == mod_name).unwrap();
        std::fs::read_to_string(dir.join(format!("{idx}.jsonl"))).unwrap()
    };

    for (pair_label, a, b) in [("regular", "ModA", "ModB"), ("module", "ModMA", "ModMB")] {
        let solo_a = export(&format!("solo-{a}"), &[a]);
        let solo_b = export(&format!("solo-{b}"), &[b]);
        let exp_a = read_mod(&solo_a, a);
        let exp_b = read_mod(&solo_b, b);
        assert!(exp_a.contains("\"noIndex\":[\"dupNoIdx\"]"), "{a} missing noIndex:\n{exp_a}");
        assert!(!exp_b.contains("\"noIndex\":[\"dupNoIdx\"]"), "{b} unexpectedly had noIndex:\n{exp_b}");
        for (ord_label, ord) in [("ab", [a, b]), ("ba", [b, a])] {
            let combined = export(&format!("combined-{pair_label}-{ord_label}"), &ord);
            assert_eq!(read_mod(&combined, a), exp_a, "{pair_label}/{ord_label}: {a} differed from solo export");
            assert_eq!(read_mod(&combined, b), exp_b, "{pair_label}/{ord_label}: {b} differed from solo export");
        }
    }
}

/// LSP completion matches stock Lean 4.37 on body queries (prefix, dangling dot, dot-method,
/// dot-id, structure field, root-level aliases, deprecated tags, kinds including `whnf` fallback,
/// snapshot isolation against later declarations, and `completionItem/resolve`) as well as header
/// import completion while typing incomplete or unknown imports.
#[test]
fn lsp_completion_matches_stock() {
    use std::fs;
    let fixture = Project::temporary("lsp_completion_parity");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock_lake = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let project = root.join("proj");
    fs::create_dir_all(project.join("App")).unwrap();
    fs::write(project.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    fs::write(
        project.join("lakefile.toml"),
        "name = \"App\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\n",
    ).unwrap();
    fs::write(
        project.join("App/Helper.lean"),
        "\
namespace AppHelper

abbrev MyFn := Nat -> Nat
def aliasedFn : MyFn := fun n => n + 1

@[deprecated \"use aliasedFn\" (since := \"2026-01-01\")]
def legacyFn : Nat := 7

inductive MyColor where
  | red
  | green
  | blue

class MyCls (alpha : Type) where
  val : alpha

structure MyRec where
  fooField : Nat
  barField : Nat

def MyRec.bump (r : MyRec) : Nat := r.fooField + 1

end AppHelper
",
    ).unwrap();
    fs::write(project.join("App/Main.lean"), "import App.Helper\n").unwrap();

    // Build `App.Helper` with both stock Lake and leap so both servers have warm `App.Helper` artifacts.
    let mut stock_build = Command::new(&stock_lake);
    stock_build
        .current_dir(&project)
        .args(["build", "App.Helper"])
        .env("ELAN_HOME", &elan)
        .env("LAKE_NO_CACHE", "1")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let out = run_fixture_command(&mut stock_build);
    assert!(out.status.success(), "stock lake build:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));

    let mut leap_build = Command::new(&leap);
    leap_build
        .current_dir(&project)
        .args(["build", "--offline", "--no-olean", "+App.Helper"])
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_BUILD_CACHE", run_cache())
        .env("LEAP_NATIVE", "off")
        .env("LEAP_BUILD_LANES", "1")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let out = run_fixture_command(&mut leap_build);
    assert!(out.status.success(), "leap build:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));

    let mut cmd = Command::new("python3");
    cmd.args(["-B", "tests/fixtures/lsp_completion_parity.py"])
        .arg(&leap)
        .arg(&stock_lake)
        .arg(&project)
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_BUILD_CACHE", run_cache())
        .env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_BUILD_ERROR_FD")
        .env_remove("LEAP_RUN_CACHE_DIR")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let out = run_fixture_command(&mut cmd);
    assert!(
        out.status.success(),
        "lsp_completion_parity:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

/// Tactic binders in `obtain`, `rcases`, `rintro`, `cases h : e`, and `induction ... generalizing`
/// emit the same `TermInfo` and `FVarAliasInfo` leaves as stock Lean 4.37, so semantic tokens,
/// go-to-definition, document highlights, references, and rename match stock.
#[test]
fn lsp_tactic_binders_match_stock() {
    use std::fs;
    let fixture = Project::temporary("lsp_tactic_binders_parity");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock_lake = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let project = root.join("proj");
    fs::create_dir_all(project.join("App")).unwrap();
    fs::write(project.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    fs::write(
        project.join("lakefile.toml"),
        "name = \"App\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\n",
    ).unwrap();
    fs::write(project.join("App/Main.lean"), "import Init\n").unwrap();

    let mut cmd = Command::new("python3");
    cmd.args(["-B", "tests/fixtures/lsp_tactic_binders_parity.py"])
        .arg(&leap)
        .arg(&stock_lake)
        .arg(&project)
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_BUILD_CACHE", run_cache())
        .env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_BUILD_ERROR_FD")
        .env_remove("LEAP_RUN_CACHE_DIR")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let out = run_fixture_command(&mut cmd);
    assert!(
        out.status.success(),
        "lsp_tactic_binders_parity:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

/// Unopened-module `.ilean` references match stock Lean 4.37 for `workspace/symbol`,
/// cross-file `references`, cross-file `rename`, and `callHierarchy`.
#[test]
fn lsp_ilean_refs_match_stock() {
    use std::fs;
    let fixture = Project::temporary("lsp_ilean_refs_parity");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock_lake = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let project = root.join("proj");
    fs::create_dir_all(project.join("App")).unwrap();
    fs::write(project.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    fs::write(
        project.join("lakefile.toml"),
        "name = \"App\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\n",
    ).unwrap();
    fs::write(
        project.join("App/Dep.lean"),
        "\
import Init

namespace IleanTest
def unopenedHelperVal (n : Nat) : Nat := n + 10
def unopenedCaller (n : Nat) : Nat := unopenedHelperVal n + 1
end IleanTest
",
    ).unwrap();
    fs::write(
        project.join("App/Main.lean"),
        "import App.Dep\n\nstructure MainBox where\n  val : Nat\n\ndef mainCaller (n : Nat) : Nat := IleanTest.unopenedHelperVal n\n",
    ).unwrap();

    // Build `App.Dep` with stock Lake (producing `App/Dep.ilean`) and with leap (warm leap cache).
    let mut stock_build = Command::new(&stock_lake);
    stock_build
        .current_dir(&project)
        .args(["build", "App.Dep"])
        .env("ELAN_HOME", &elan)
        .env("LAKE_NO_CACHE", "1")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let out = run_fixture_command(&mut stock_build);
    assert!(out.status.success(), "stock lake build:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));

    let mut leap_build = Command::new(&leap);
    leap_build
        .current_dir(&project)
        .args(["build", "--offline", "--no-olean", "+App.Dep"])
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_BUILD_CACHE", run_cache())
        .env("LEAP_NATIVE", "off")
        .env("LEAP_BUILD_LANES", "1")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let out = run_fixture_command(&mut leap_build);
    assert!(out.status.success(), "leap build:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));

    let mut cmd = Command::new("python3");
    cmd.args(["-B", "tests/fixtures/lsp_ilean_refs_parity.py"])
        .arg(&leap)
        .arg(&stock_lake)
        .arg(&project)
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_BUILD_CACHE", run_cache())
        .env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_BUILD_ERROR_FD")
        .env_remove("LEAP_RUN_CACHE_DIR")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let out = run_fixture_command(&mut cmd);
    assert!(
        out.status.success(),
        "lsp_ilean_refs_parity:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

/// The language server finds references, symbols and callers in files that aren't open and that only leap has built (#686),
/// as stock's does over Lake's builds: after a fresh build, one that takes the modules from the cache, and an edit, also one
/// built beside the open server. The references that a build keeps of each module are those of stock's `.ilean`, byte for byte.
#[test]
fn lsp_references_of_unopened_files_built_by_leap() {
    use std::fs;
    let fixture = Project::temporary("lsp_references_of_unopened_files");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock_lake = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");

    let dep_pkg_toml = concat!(
        "name = \"DepPkg\"\n",
        "buildDir = \"custom_build\"\n",
        "defaultTargets = [\"DepPkg\"]\n",
        "[[lean_lib]]\n",
        "name = \"DepPkg\"\n",
    );
    let app_pkg_toml = concat!(
        "name = \"App\"\n",
        "defaultTargets = [\"App\"]\n\n",
        "[[require]]\n",
        "name = \"DepPkg\"\n",
        "path = \"../deppkg\"\n\n",
        "[[lean_lib]]\n",
        "name = \"App\"\n",
    );
    let lib_src = concat!(
        "namespace DepPkg\n",
        "def pkgHelper (n : Nat) : Nat := n * 2\n",
        "structure Box where\n",
        "  val : Nat\n",
        "class Weigh (α : Type) where\n",
        "  weight : α → Nat\n",
        "instance : Weigh Box where\n",
        "  weight b := b.val\n",
        "end DepPkg\n",
    );
    let dep_src = concat!(
        "import DepPkg.Lib\n\n",
        "namespace IleanTest\n",
        "def unopenedHelperVal (n : Nat) : Nat := DepPkg.pkgHelper n + 10\n",
        "def unopenedCaller (n : Nat) : Nat := unopenedHelperVal n + 1\n",
        "def useFieldAndClass (b : DepPkg.Box) : Nat := b.val + DepPkg.Weigh.weight b\n",
        "set_option pp.explicit false in\n",
        "def useOption (n : Nat) : Nat := unopenedHelperVal n\n",
        "set_option doc.verso true in\n",
        "/-- Calls {name}`unopenedHelperVal` on its input. -/\n",
        "def useDocLink (n : Nat) : Nat := unopenedHelperVal n\n",
        "def useWhereAndTactic (n : Nat) : Nat := by\n",
        "  exact helper n\n",
        "where\n",
        "  helper (k : Nat) : Nat := unopenedHelperVal k\n",
        "def useLetRec (n : Nat) : Nat :=\n",
        "  let rec go : Nat → Nat\n",
        "    | 0 => 0\n",
        "    | k + 1 => go k + 1\n",
        "  go n\n",
        "def useMatchAlias (n : Nat) : Nat :=\n",
        "  match h : n with\n",
        "  | 0 => 0\n",
        "  | k + 1 => have _ : n = k + 1 := h; unopenedHelperVal k\n",
        "theorem lazyProofThm (n : Nat) : unopenedHelperVal n = DepPkg.pkgHelper n + 10 := by\n",
        "  rfl\n",
        "def useMacroExpansion (n : Nat) : Nat :=\n",
        "  if n == 0 then unopenedHelperVal 0 else unopenedHelperVal (n + 1)\n",
        "-- Non-ASCII & 4-byte UTF-8 (2 UTF-16 code units) before reference: 😀\n",
        "def αβγ (δ : Nat) : Nat := let _ := \"😀\"; unopenedHelperVal δ\n",
        "end IleanTest\n",
    );
    let mod_base_src = concat!(
        "module\n\n",
        "public def modBaseHelper (n : Nat) : Nat := n + 3\n",
        "def modBasePriv (n : Nat) : Nat := n + 4\n",
    );
    let mod_src = concat!(
        "module\n",
        "public import App.ModBase\n",
        "meta import Init.Meta\n",
        "import all App.ModBase\n\n",
        "public def pubModFn (n : Nat) : Nat := modBaseHelper n\n",
        "private def privModFn (n : Nat) : Nat := modBasePriv n\n",
    );
    let mod_top_src = "module\n\npublic import App.ModBase\npublic def modTop (n : Nat) : Nat := modBaseHelper n + 1\n";
    let main_src = concat!(
        "import App.Dep\n",
        "import App.Mod\n\n",
        "def mainCaller (n : Nat) : Nat := IleanTest.unopenedHelperVal n + DepPkg.pkgHelper n + pubModFn n\n",
    );

    let write_pair = |base: &std::path::Path| {
        let deppkg = base.join("deppkg");
        let app = base.join("app");
        fs::create_dir_all(deppkg.join("DepPkg")).unwrap();
        fs::create_dir_all(app.join("App")).unwrap();
        for dir in [&deppkg, &app] {
            fs::write(dir.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        }
        fs::write(deppkg.join("lakefile.toml"), dep_pkg_toml).unwrap();
        fs::write(deppkg.join("DepPkg.lean"), "import DepPkg.Lib\n").unwrap();
        fs::write(deppkg.join("DepPkg/Lib.lean"), lib_src).unwrap();
        fs::write(app.join("lakefile.toml"), app_pkg_toml).unwrap();
        fs::write(app.join("App.lean"), "import App.Main\nimport App.ModTop\n").unwrap();
        fs::write(app.join("App/ModTop.lean"), mod_top_src).unwrap();
        fs::write(app.join("App/Dep.lean"), dep_src).unwrap();
        fs::write(app.join("App/ModBase.lean"), mod_base_src).unwrap();
        fs::write(app.join("App/Mod.lean"), mod_src).unwrap();
        fs::write(app.join("App/Main.lean"), main_src).unwrap();
    };
    write_pair(&root.join("stock"));
    write_pair(&root.join("leap"));

    let run = |command: &mut Command| -> String {
        let out = run_fixture_command(command.env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LAKE_NO_CACHE", "1")
            .env("LEAP_BUILD_CACHE", root.join("cache")).env("LEAP_NO_INSTR", "1").env("LEAP_NATIVE", "off")
            .env_remove("LEAP_BUILD_LANES").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH"));
        assert!(out.status.success(), "{command:?}:\n{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap()
    };
    let (stock_app, leap_app) = (root.join("stock/app"), root.join("leap/app"));
    let stock_build = || run(Command::new(&stock_lake).current_dir(&stock_app).arg("build"));
    let leap_build = || run(Command::new(&leap).current_dir(&leap_app).args(["build", "--offline", "--no-olean"]));
    let ask = |project: &std::path::Path, server: &std::path::Path, rebuild: &[&std::ffi::OsStr]| -> serde_json::Value {
        let mut command = Command::new("python3");
        command.args(["-B", concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/lsp_references_of_unopened_files.py")]).arg(project).arg(server).arg("serve");
        if !rebuild.is_empty() { command.arg("--").args(rebuild); }
        serde_json::from_str(&run(&mut command)).unwrap()
    };
    // The last section of a module's artifact, whose place ends the header: the references, compressed.
    let kept = |module: &str| -> Vec<u8> {
        let set = leap_app.join(".lake/leap/set");
        let modules = fs::read_to_string(set.join("modules.txt")).unwrap();
        let hash = modules.lines().find_map(|line| line.strip_prefix(module)?.strip_prefix(' ')).unwrap_or_else(|| panic!("{module} is not built"));
        let bytes = fs::read(set.join("artifacts").join(format!("{hash}.oleap"))).unwrap();
        let end = u32::from_le_bytes(bytes[12..16].try_into().unwrap()) as usize;
        let word = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap()) as usize;
        assert_eq!(word(end - 56), 10, "{module} has no references");
        zstd::decode_all(&bytes[word(end - 48)..][..word(end - 40)]).unwrap()
    };
    let same = |when: &str| for (module, file) in [("App.Dep", "app/.lake/build/lib/lean/App/Dep"), ("App.ModBase", "app/.lake/build/lib/lean/App/ModBase"),
        ("App.Mod", "app/.lake/build/lib/lean/App/Mod"), ("App.ModTop", "app/.lake/build/lib/lean/App/ModTop"), ("App.Main", "app/.lake/build/lib/lean/App/Main"), ("DepPkg.Lib", "deppkg/custom_build/lib/lean/DepPkg/Lib")]
    {
        let stock = fs::read_to_string(root.join("stock").join(file).with_extension("ilean")).unwrap();
        assert_eq!(String::from_utf8(kept(module)).unwrap(), stock, "{when}: {module}");
    };
    stock_build();
    leap_build();
    same("a fresh build");
    let stock = ask(&stock_app, &stock_lake, &[]);
    assert!(stock["references unopenedHelperVal"].as_array().unwrap().len() >= 8 && stock["references pkgHelper"].as_array().unwrap().len() >= 4, "{stock}");
    assert_eq!(ask(&leap_app, &leap, &[]), stock, "a fresh build");
    assert!(!leap_app.join(".lake/build").exists() && !root.join("leap/deppkg/custom_build").exists(), "leap writes nothing for Lake");
    // All modules from the cache.
    fs::remove_dir_all(leap_app.join(".lake")).unwrap();
    leap_build();
    same("the cache's modules");
    assert_eq!(ask(&leap_app, &leap, &[]), stock, "the cache's modules");
    // Another version of a file that isn't open, built while the server runs.
    let edited = root.join("Dep.lean");
    fs::write(&edited, concat!(
        "import DepPkg.Lib\n\nnamespace IleanTest\n\n-- other lines, and another caller\n",
        "def unopenedHelperVal (n : Nat) : Nat := DepPkg.pkgHelper n + 10\n",
        "def unopenedCaller (n : Nat) : Nat := unopenedHelperVal n + 1\n",
        "def unopenedSecond (n : Nat) : Nat := unopenedHelperVal n + 2\nend IleanTest\n",
    )).unwrap();
    fs::copy(&edited, stock_app.join("App/Dep.lean")).unwrap();
    stock_build();
    let stock = ask(&stock_app, &stock_lake, &[]);
    assert!(!stock["symbol unopenedSecond"].as_array().unwrap().is_empty(), "{stock}");
    let script = "cp \"$0\" App/Dep.lean && \"$1\" build --offline --no-olean";
    let open = ask(&leap_app, &leap, &["sh".as_ref(), "-c".as_ref(), script.as_ref(), edited.as_os_str(), leap.as_os_str()]);
    assert_eq!(open, stock, "an edit built beside the open server");
    same("an edit");
    assert_eq!(ask(&leap_app, &leap, &[]), stock, "an edit");
    // Lake builds the project where leap did, and leap takes its own build of the edit from the cache again: the last build counts, beside
    // the open server and for a new one.
    let first = root.join("First.lean");
    fs::write(&first, format!("-- one line more\n{dep_src}")).unwrap();
    fs::copy(&first, stock_app.join("App/Dep.lean")).unwrap();
    stock_build();
    let stock_first = ask(&stock_app, &stock_lake, &[]);
    assert_ne!(stock_first["references unopenedHelperVal"], stock["references unopenedHelperVal"]);
    let lake_script = "cp \"$0\" App/Dep.lean && \"$1\" build";
    let lake = ["sh".as_ref(), "-c".as_ref(), lake_script.as_ref(), first.as_os_str(), stock_lake.as_os_str()];
    assert_eq!(ask(&leap_app, &leap, &lake), stock_first, "Lake's build beside the open server");
    assert_eq!(ask(&leap_app, &leap, &[]), stock_first, "Lake's build");
    let open = ask(&leap_app, &leap, &["sh".as_ref(), "-c".as_ref(), script.as_ref(), edited.as_os_str(), leap.as_os_str()]);
    assert_eq!(open, stock, "leap's build from the cache beside the open server");
    assert_eq!(ask(&leap_app, &leap, &[]), stock, "leap's build from the cache");
    // Another version, which Lake has to build. Then its builds are removed, and leap's stay, with the one that the server made of this version.
    fs::write(&first, format!("-- two lines\n-- more\n{dep_src}")).unwrap();
    fs::copy(&first, stock_app.join("App/Dep.lean")).unwrap();
    stock_build();
    let stock_first = ask(&stock_app, &stock_lake, &[]);
    assert_eq!(ask(&leap_app, &leap, &lake), stock_first, "Lake's build again");
    let open = ask(&leap_app, &leap, &["sh".as_ref(), "-c".as_ref(), "rm -r .lake/build ../deppkg/custom_build".as_ref()]);
    assert_eq!(open, stock_first, "Lake's builds gone beside the open server");
    fs::copy(&edited, leap_app.join("App/Dep.lean")).unwrap();
    fs::copy(&edited, stock_app.join("App/Dep.lean")).unwrap();
    stock_build();
    leap_build();
    // An edit that an importer does not see: its artifact is written again over the new one, not built.
    for app in [&stock_app, &leap_app] {
        fs::write(app.join("App/ModBase.lean"), mod_base_src.replace("n + 4", "n + 5")).unwrap();
    }
    stock_build();
    let built = leap_build();
    assert!(built.contains("Built App.ModBase") && !built.contains("Built App.ModTop"), "{built}");
    same("another private definition below");
}

/// Linter `Try this:` / hint code actions (unused variable rename), tactic `Try this:` (`simp?`),
/// `#guard_msgs` update actions, and `snap.msgLog` code-action providers match stock Lean 4.37.
#[test]
fn lsp_code_actions_match_stock() {
    use std::fs;
    let fixture = Project::temporary("lsp_code_actions_parity");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock_lake = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let project = root.join("proj");
    fs::create_dir_all(project.join("App")).unwrap();
    fs::write(project.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    fs::write(
        project.join("lakefile.toml"),
        "name = \"App\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\n",
    ).unwrap();
    fs::write(project.join("App/Main.lean"), "import Init\n").unwrap();

    let mut cmd = Command::new("python3");
    cmd.args(["-B", "tests/fixtures/lsp_code_actions_parity.py"])
        .arg(&leap)
        .arg(&stock_lake)
        .arg(&project)
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_BUILD_CACHE", run_cache())
        .env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_BUILD_ERROR_FD")
        .env_remove("LEAP_RUN_CACHE_DIR")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let out = run_fixture_command(&mut cmd);
    assert!(
        out.status.success(),
        "lsp_code_actions_parity:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

/// Capabilities legend (Lean 4.37 markup semantic tokens + `workDoneProgress`), tactic macro
/// go-to-definition (`rw`), and unknown-import diagnostic line/prefix match stock Lean 4.37.
#[test]
fn lsp_diagnostics_and_nav_match_stock() {
    use std::fs;
    let fixture = Project::temporary("lsp_diagnostics_and_nav_parity");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock_lake = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let project = root.join("proj");
    fs::create_dir_all(project.join("App")).unwrap();
    fs::write(project.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    fs::write(
        project.join("lakefile.toml"),
        "name = \"App\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\n",
    ).unwrap();
    fs::write(project.join("App/Main.lean"), "import Init\n").unwrap();

    let mut cmd = Command::new("python3");
    cmd.args(["-B", "tests/fixtures/lsp_diagnostics_and_nav_parity.py"])
        .arg(&leap)
        .arg(&stock_lake)
        .arg(&project)
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_BUILD_CACHE", run_cache())
        .env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_BUILD_ERROR_FD")
        .env_remove("LEAP_RUN_CACHE_DIR")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let out = run_fixture_command(&mut cmd);
    assert!(
        out.status.success(),
        "lsp_diagnostics_and_nav_parity:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

/// Auto-bound implicit inlay hints across `inductive`, `structure`, `class`, `def`, `theorem`,
/// `abbrev`, `opaque`, `instance`, `example`, `axiom`, `mutual`, and `variable` match stock
/// Lean 4.37.
#[test]
fn lsp_inlay_hints_match_stock() {
    use std::fs;
    let fixture = Project::temporary("lsp_inlay_hints_parity");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock_lake = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let project = root.join("proj");
    fs::create_dir_all(project.join("App")).unwrap();
    fs::write(project.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    fs::write(
        project.join("lakefile.toml"),
        "name = \"App\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\n",
    ).unwrap();
    fs::write(project.join("App/Main.lean"), "import Init\n").unwrap();

    let mut cmd = Command::new("python3");
    cmd.args(["-B", "tests/fixtures/lsp_inlay_hints_parity.py"])
        .arg(&leap)
        .arg(&stock_lake)
        .arg(&project)
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_BUILD_CACHE", run_cache())
        .env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_BUILD_ERROR_FD")
        .env_remove("LEAP_RUN_CACHE_DIR")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let out = run_fixture_command(&mut cmd);
    assert!(
        out.status.success(),
        "lsp_inlay_hints_parity:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

/// Unknown-identifier code actions (`Change to ...`, `Import ... from ...` over unopened `.ilean`
/// modules, and `Import all unambiguous unknown identifiers` + `codeAction/resolve`) match stock
/// Lean 4.37.
#[test]
fn lsp_unknown_ident_match_stock() {
    use std::fs;
    let fixture = Project::temporary("lsp_unknown_ident_parity");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock_lake = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let project = root.join("proj");
    fs::create_dir_all(project.join("App")).unwrap();
    fs::write(project.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    fs::write(
        project.join("lakefile.toml"),
        "name = \"App\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\n",
    ).unwrap();
    fs::write(
        project.join("App/Extra.lean"),
        "\
import Init

def extraSpecialValue (n : Nat) : Nat := n + 2
def sharedHelperVal (n : Nat) : Nat := n + 10

namespace OpenNs
def openNsHelper (n : Nat) : Nat := n + 3
end OpenNs

namespace RenameNs
def origHelper (n : Nat) : Nat := n + 4
end RenameNs
",
    ).unwrap();
    fs::write(
        project.join("App/Extra2.lean"),
        "import Init\n\ndef sharedHelperVal (n : Nat) : Nat := n + 20\n",
    ).unwrap();
    // 12 modules defining the same symbol `manyTieVal` to verify >10 tie-breaking order matches stock (#715).
    let mut build_targets = vec!["build".to_owned(), "App.Extra".to_owned(), "App.Extra2".to_owned()];
    for i in 0..12 {
        let mod_name = format!("App.Tie{i:02}");
        fs::write(
            project.join(format!("App/Tie{i:02}.lean")),
            format!("import Init\n\ndef manyTieVal (n : Nat) : Nat := n + {i}\n"),
        ).unwrap();
        build_targets.push(mod_name);
    }
    // One unopened module with 12 equal-length tying declarations in non-alphabetical source order
    // to verify intra-module `(module, name)` string ordering matches stock `TreeMap RefIdent` (#715).
    let mut multi_src = String::from("import Init\n\n");
    for ns in ["Ns11", "Ns00", "Ns05", "Ns02", "Ns09", "Ns01", "Ns07", "Ns03", "Ns10", "Ns04", "Ns08", "Ns06"] {
        multi_src.push_str(&format!("def {ns}.multiDeclTie (n : Nat) : Nat := n + 1\n"));
    }
    fs::write(project.join("App/MultiDecl.lean"), &multi_src).unwrap();
    build_targets.push("App.MultiDecl".to_owned());
    fs::write(project.join("App/Main.lean"), "import Init\n").unwrap();

    // Build `App.Extra`, `App.Extra2`, and `App.Tie00..11` with stock Lake so their `.ilean`s exist for both servers.
    let mut stock_build = Command::new(&stock_lake);
    stock_build
        .current_dir(&project)
        .args(&build_targets)
        .env("ELAN_HOME", &elan)
        .env("LAKE_NO_CACHE", "1")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let out = run_fixture_command(&mut stock_build);
    assert!(
        out.status.success(),
        "stock lake build App.Extra:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let mut cmd = Command::new("python3");
    cmd.args(["-B", "tests/fixtures/lsp_unknown_ident_parity.py"])
        .arg(&leap)
        .arg(&stock_lake)
        .arg(&project)
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_BUILD_CACHE", run_cache())
        .env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_BUILD_ERROR_FD")
        .env_remove("LEAP_RUN_CACHE_DIR")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let out = run_fixture_command(&mut cmd);
    assert!(
        out.status.success(),
        "lsp_unknown_ident_parity:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

/// Mid-elaboration viewport/cursor requests (`documentHighlight`, `semanticTokens/range`,
/// `codeAction`, `completionItem/resolve`), stateful `InlayHintState` across scrolls/edits,
/// and partial streaming refresh (`workspace/inlayHint/refresh`, `workspace/semanticTokens/refresh`)
/// match stock Lean 4.37.
#[test]
fn lsp_viewport_streaming_match_stock() {
    use std::fs;
    let fixture = Project::temporary("lsp_viewport_streaming_parity");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock_lake = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let project = root.join("proj");
    fs::create_dir_all(project.join("App")).unwrap();
    fs::write(project.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    fs::write(
        project.join("lakefile.toml"),
        "name = \"App\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\n",
    ).unwrap();
    fs::write(project.join("App/Main.lean"), "import Init\n").unwrap();

    let mut cmd = Command::new("python3");
    cmd.args(["-B", "tests/fixtures/lsp_viewport_streaming_parity.py"])
        .arg(&leap)
        .arg(&stock_lake)
        .arg(&project)
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_BUILD_CACHE", run_cache())
        .env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_BUILD_ERROR_FD")
        .env_remove("LEAP_RUN_CACHE_DIR")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let out = run_fixture_command(&mut cmd);
    assert!(
        out.status.success(),
        "lsp_viewport_streaming_match_stock failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

/// Editing below declarations refused by the kernel (including `maxHeartbeats` and `maxRecDepth`
/// limits while workspace imports are in flight on open) must preserve refusals and limits across
/// rollback, matching stock Lean 4.37. All the refusals of `refused_declarations.lean` are reported, at their places.
#[test]
fn lsp_rollback_refusals_match_stock() {
    use std::fs;
    let fixture = Project::temporary("lsp_rollback_refusals_parity");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock_lake = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");

    let dep_base = "\
import Lean.Elab.Tactic.Basic
open Lean Meta Elab Tactic

elab \"proveLit \" n:num : tactic => do
  let proof ← mkEqRefl (mkNatLit n.getNat)
  (← getMainGoal).assign proof
  replaceMainGoal []

elab \"badProof\" : tactic => do
  (← getMainGoal).assign (mkNatLit 0)
  replaceMainGoal []

def countDown : Nat → Nat
  | 0 => 0
  | n + 1 => countDown n

def nested : Nat → Nat
  | 0 => 0
  | n + 1 => match nested n with | 0 => 0 | k + 1 => k + 1
";

    let lakefile = "\
name = \"repro\"
defaultTargets = [\"Main\"]

[[lean_lib]]
name = \"Dep\"

[[lean_lib]]
name = \"Main\"
";

    // Leap project: 60 small structure submodules under `Dep` so kernel import replay stays in
    // flight while `Main.lean` starts elaborating on `didOpen`.
    let leap_proj = root.join("leap_proj");
    fs::create_dir_all(leap_proj.join("Dep")).unwrap();
    fs::write(leap_proj.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    fs::write(leap_proj.join("lakefile.toml"), lakefile).unwrap();
    fs::write(leap_proj.join("Dep/Base.lean"), dep_base).unwrap();
    let mut dep_imports = String::from("import Dep.Base\n");
    for m in 0..60 {
        dep_imports.push_str(&format!("import Dep.D{m}\n"));
        let mut src = String::from("import Dep.Base\n");
        for i in 0..80 {
            src.push_str(&format!("structure S{m}_{i} where\n  a : Nat\n  b : Nat\n  c : Nat\n"));
        }
        fs::write(leap_proj.join(format!("Dep/D{m}.lean")), src).unwrap();
    }
    fs::write(leap_proj.join("Dep.lean"), dep_imports).unwrap();
    fs::write(leap_proj.join("Main.lean"), "import Dep\n").unwrap();

    // Stock project: only `Dep.Base` (same declarations, same line numbers in `Main.lean`).
    let stock_proj = root.join("stock_proj");
    fs::create_dir_all(stock_proj.join("Dep")).unwrap();
    fs::write(stock_proj.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    fs::write(stock_proj.join("lakefile.toml"), lakefile).unwrap();
    fs::write(stock_proj.join("Dep/Base.lean"), dep_base).unwrap();
    fs::write(stock_proj.join("Main.lean"), "import Dep.Base\n").unwrap();

    // Prebuild `Dep` with leap and `Dep.Base` with stock Lake.
    let mut leap_build = Command::new(&leap);
    leap_build
        .current_dir(&leap_proj)
        .args(["build", "Dep"])
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_BUILD_CACHE", run_cache())
        .env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_BUILD_ERROR_FD")
        .env_remove("LEAP_RUN_CACHE_DIR")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let out = run_fixture_command(&mut leap_build);
    assert!(
        out.status.success(),
        "leap build Dep:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let mut stock_build = Command::new(&stock_lake);
    stock_build
        .current_dir(&stock_proj)
        .args(["build", "Dep.Base"])
        .env("ELAN_HOME", &elan)
        .env("LAKE_NO_CACHE", "1")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let out = run_fixture_command(&mut stock_build);
    assert!(
        out.status.success(),
        "stock lake build Dep.Base:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let mut cmd = Command::new("python3");
    cmd.args(["-B", "tests/fixtures/lsp_rollback_refusals_parity.py"])
        .arg(&leap)
        .arg(&stock_lake)
        .arg(&leap_proj)
        .arg(&stock_proj)
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_BUILD_CACHE", run_cache())
        .env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAP_BUILD_ERROR_FD")
        .env_remove("LEAP_RUN_CACHE_DIR")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let out = run_fixture_command(&mut cmd);
    assert!(
        out.status.success(),
        "lsp_rollback_refusals_parity:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

/// `Environment.addDeclCore` on a saved environment returned by `importModules` must preserve the
/// pre-addition `asyncConstsMap` across `add_to_saved` so Lean's `AsyncConsts.add` does not panic
/// on duplicate declaration names (neither on the first addition, nor on subsequent additions,
/// multi-name inductive declarations, or `doCheck := false`).
#[test]
fn import_modules_add_decl_core_matches_stock_without_async_consts_panic() {
    use std::fs;
    let fixture = Project::temporary("import_modules_add_decl_core");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock_lake = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let lakefile = concat!(
        "name = \"impadd\"\n",
        "defaultTargets = [\"Check\"]\n\n",
        "[[lean_lib]]\nname = \"Check\"\n",
    );
    let check_src = concat!(
        "import Lean\n",
        "open Lean\n",
        "#eval show IO Unit from do\n",
        "  let env ← importModules #[{ module := `Init.Core }] {}\n",
        "  let decl1 := Declaration.thmDecl {\n",
        "    name := `rootCheck\n",
        "    levelParams := []\n",
        "    type := mkConst ``True\n",
        "    value := mkConst ``True.intro\n",
        "  }\n",
        "  let env1 ← match env.addDeclCore 0 0 decl1 none with\n",
        "    | .ok e => pure e\n",
        "    | .error _ => throw <| IO.userError \"decl1 failed\"\n",
        "  if (env1.find? `rootCheck).isNone then throw <| IO.userError \"missing rootCheck\"\n",
        "  let decl2 := Declaration.thmDecl {\n",
        "    name := `rootCheck2\n",
        "    levelParams := []\n",
        "    type := mkConst ``True\n",
        "    value := mkConst ``True.intro\n",
        "  }\n",
        "  let env2 ← match env1.addDeclCore 0 0 decl2 none with\n",
        "    | .ok e => pure e\n",
        "    | .error _ => throw <| IO.userError \"decl2 failed\"\n",
        "  let indDecl := Declaration.inductDecl [] 0\n",
        "    [⟨`RootInd, mkSort .one, [⟨`RootInd.mk, mkConst `RootInd⟩]⟩] false\n",
        "  let env3 ← match env2.addDeclCore 0 0 indDecl none with\n",
        "    | .ok e => pure e\n",
        "    | .error _ => throw <| IO.userError \"indDecl failed\"\n",
        "  let decl4 := Declaration.axiomDecl {\n",
        "    name := `rootAx\n",
        "    levelParams := []\n",
        "    type := mkConst ``True\n",
        "    isUnsafe := false\n",
        "  }\n",
        "  let env4 ← match env3.addDeclCore 0 0 decl4 none (doCheck := false) with\n",
        "    | .ok e => pure e\n",
        "    | .error _ => throw <| IO.userError \"decl4 failed\"\n",
        "  for n in #[`rootCheck, `rootCheck2, `RootInd, `RootInd.mk, `RootInd.rec, `rootAx] do\n",
        "    if (env4.find? n).isNone then throw <| IO.userError s!\"missing {n} in find?\"\n",
        "  let locals := (← env4.getLocalConstantInfos).map (·.name)\n",
        "  for n in #[`rootCheck, `rootCheck2, `RootInd, `RootInd.mk, `RootInd.rec, `rootAx] do\n",
        "    unless locals.contains n do throw <| IO.userError s!\"missing {n} in getLocalConstantInfos\"\n",
    );

    for (label, is_leap) in [("stock", false), ("leap", true)] {
        let ws = root.join(label);
        fs::create_dir_all(&ws).unwrap();
        for (rel, src) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.toml", lakefile),
            ("Check.lean", check_src),
        ] {
            fs::write(ws.join(rel), src).unwrap();
        }
        let mut cmd = if is_leap { Command::new(&leap) } else { Command::new(&stock_lake) };
        cmd.current_dir(&ws)
            .args(["build", "Check"])
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        if is_leap {
            cmd.env("HOME", &leap_home)
                .env("LEAP_CACHE_URL", "http://127.0.0.1:9")
                .env("LEAP_BUILD_LANES", "1")
                .env_remove("LEAP_BUILD_CACHE");
        }
        let out = run_fixture_command(&mut cmd);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{label} build Check failed:\nstdout:\n{stdout}\nstderr:\n{stderr}");
        assert!(
            !stdout.contains("PANIC") && !stderr.contains("PANIC"),
            "{label} printed PANIC:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
    }
}

/// Environment mutations made within a command (`addDecl` prefix namespaces on succeeding and
/// failing declarations, and forwarded native `elabCommand` namespaces / `meta` marks) are
/// visible immediately in the command's `Environment`, disappear on `setEnv saved`, and never
/// leak into later commands or exported module records. A refused inductive declaration leaves
/// nothing behind (`POLICIES.md`), neither inside the `catch` nor in later commands or exports.
#[test]
fn env_mutations_visible_immediately_and_reverted_on_set_env() {
    use std::fs;
    let fixture = Project::temporary("env_mutation_visibility");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock_lake = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let lakefile = concat!(
        "name = \"envmut\"\n",
        "defaultTargets = [\"Probe\", \"CheckImport\"]\n\n",
        "[[lean_lib]]\nname = \"Probe\"\n",
        "[[lean_lib]]\nname = \"CheckImport\"\n",
    );
    let make_probe_src = |expect_refused_ind_in_catch: bool| {
        let ind_check = if expect_refused_ind_in_catch {
            "    unless !b && c && !r do throwError s!\"ind mismatch: b={b} c={c} r={r}\"\n\n"
        } else {
            "    unless !b && !c && !r do throwError s!\"ind mismatch: b={b} c={c} r={r}\"\n\n"
        };
        let ind_no_restore_check = if expect_refused_ind_in_catch {
            "    unless c do throwError s!\"ind2 mismatch: c={c}\"\n\n"
        } else {
            "    unless !c do throwError s!\"ind2 mismatch: c={c}\"\n\n"
        };
        format!(
            concat!(
                "import Lean\n",
                "open Lean Elab Command\n",
                "set_option Elab.async false\n\n",
                "-- 1a. Refused inductive `addDecl`, caught and restored via `setEnv`.\n",
                "run_cmd do\n",
                "  let t := mkConst `FailInd\n",
                "  let xs := mkApp (mkConst `List [.zero]) t\n",
                "  let decl := Declaration.inductDecl [] 0\n",
                "    [⟨`FailInd, mkSort .one, [⟨`FailInd.mk, mkForall `x .default (mkApp xs t) t⟩]⟩] false\n",
                "  liftCoreM do\n",
                "    let saved ← getEnv\n",
                "    let b := saved.isNamespace `FailInd\n",
                "    let mut c := false\n",
                "    try\n",
                "      addDecl decl\n",
                "    catch _ =>\n",
                "      c := (← getEnv).isNamespace `FailInd\n",
                "    setEnv saved\n",
                "    let r := (← getEnv).isNamespace `FailInd\n",
                "{ind_check}",
                "-- 1b. Refused inductive `addDecl`, caught without `setEnv`.\n",
                "run_cmd do\n",
                "  let t := mkConst `FailIndNoRestore\n",
                "  let xs := mkApp (mkConst `List [.zero]) t\n",
                "  let decl := Declaration.inductDecl [] 0\n",
                "    [⟨`FailIndNoRestore, mkSort .one, [⟨`FailIndNoRestore.mk, mkForall `x .default (mkApp xs t) t⟩]⟩] false\n",
                "  liftCoreM do\n",
                "    let mut c := false\n",
                "    try\n",
                "      addDecl decl\n",
                "    catch _ =>\n",
                "      c := (← getEnv).isNamespace `FailIndNoRestore\n",
                "{ind_no_restore_check}",
                "-- 1c. Succeeding inductive `addDecl`: reverted vs kept.\n",
                "run_cmd do\n",
                "  let revDecl := Declaration.inductDecl [] 0\n",
                "    [⟨`IndRevNs.T, mkSort .one, [⟨`IndRevNs.T.mk, mkConst `IndRevNs.T⟩]⟩] false\n",
                "  let keepDecl := Declaration.inductDecl [] 0\n",
                "    [⟨`IndKeepNs.T, mkSort .one, [⟨`IndKeepNs.T.mk, mkConst `IndKeepNs.T⟩]⟩] false\n",
                "  liftCoreM do\n",
                "    let saved ← getEnv\n",
                "    addDecl revDecl\n",
                "    let a1 := (← getEnv).isNamespace `IndRevNs\n",
                "    let a2 := (← getEnv).isNamespace `IndRevNs.T\n",
                "    setEnv saved\n",
                "    let r1 := (← getEnv).isNamespace `IndRevNs\n",
                "    let r2 := (← getEnv).isNamespace `IndRevNs.T\n",
                "    unless a1 && a2 && !r1 && !r2 do\n",
                "      throwError s!\"indRev mismatch: a1={{a1}} a2={{a2}} r1={{r1}} r2={{r2}}\"\n",
                "    addDecl keepDecl\n",
                "    let k1 := (← getEnv).isNamespace `IndKeepNs\n",
                "    let k2 := (← getEnv).isNamespace `IndKeepNs.T\n",
                "    unless k1 && k2 do throwError s!\"indKeep mismatch: k1={{k1}} k2={{k2}}\"\n\n",
                "-- 2. Failing definition `addDecl` with namespace prefix, caught and restored.\n",
                "run_cmd do\n",
                "  let decl := Declaration.defnDecl {{\n",
                "    name := `FailDefNs.bad\n",
                "    levelParams := []\n",
                "    type := mkConst ``Bool\n",
                "    value := mkNatLit 1\n",
                "    hints := .opaque\n",
                "    safety := .safe\n",
                "  }}\n",
                "  liftCoreM do\n",
                "    let saved ← getEnv\n",
                "    let b := saved.isNamespace `FailDefNs\n",
                "    let mut c := false\n",
                "    try\n",
                "      addDecl decl\n",
                "    catch _ =>\n",
                "      c := (← getEnv).isNamespace `FailDefNs\n",
                "    setEnv saved\n",
                "    let r := (← getEnv).isNamespace `FailDefNs\n",
                "    unless !b && c && !r do throwError s!\"def mismatch: b={{b}} c={{c}} r={{r}}\"\n\n",
                "-- 3. Succeeding `addDecl`: reverted vs kept.\n",
                "run_cmd do\n",
                "  let revDecl := Declaration.axiomDecl {{ name := `AxRevertNs.v, levelParams := [], type := mkConst ``Nat, isUnsafe := false }}\n",
                "  let keepDecl := Declaration.axiomDecl {{ name := `AxKeepNs.v, levelParams := [], type := mkConst ``Nat, isUnsafe := false }}\n",
                "  liftCoreM do\n",
                "    let saved ← getEnv\n",
                "    addDecl revDecl\n",
                "    let afterRev := (← getEnv).isNamespace `AxRevertNs\n",
                "    setEnv saved\n",
                "    let restRev := (← getEnv).isNamespace `AxRevertNs\n",
                "    unless afterRev && !restRev do throwError s!\"axRev mismatch: after={{afterRev}} rest={{restRev}}\"\n",
                "    addDecl keepDecl\n",
                "    let afterKeep := (← getEnv).isNamespace `AxKeepNs\n",
                "    unless afterKeep do throwError s!\"axKeep mismatch: after={{afterKeep}}\"\n\n",
                "-- 4. Forwarded native commands (`elabCommand`) reverted via `setEnv`: namespace, def, @[extern], meta.\n",
                "run_cmd do\n",
                "  let saved ← getEnv\n",
                "  let scopes ← getScopes\n",
                "  let defId := mkIdent `FwdDefNs.v\n",
                "  let nsId := mkIdent `FwdNs\n",
                "  let extId := mkIdent `FwdExtNs.f\n",
                "  let metaId := mkIdent `FwdMetaNs.m\n",
                "  elabCommand (← `(def $defId : Nat := 1))\n",
                "  let midDef := (← getEnv).isNamespace `FwdDefNs\n",
                "  elabCommand (← `(namespace $nsId))\n",
                "  let midNs := (← getEnv).isNamespace `FwdNs\n",
                "  elabCommand (← `(@[extern \"c_fwd_ext\"] opaque $extId : Nat → Nat))\n",
                "  let midExt := isExtern (← getEnv) `FwdNs.FwdExtNs.f\n",
                "  elabCommand (← `(meta def $metaId : Nat := 1))\n",
                "  let midMeta := isMarkedMeta (← getEnv) `FwdNs.FwdMetaNs.m\n",
                "  setEnv saved\n",
                "  modify fun s => {{ s with scopes := scopes }}\n",
                "  let restNs := (← getEnv).isNamespace `FwdNs\n",
                "  let restDef := (← getEnv).isNamespace `FwdDefNs\n",
                "  let restExt := isExtern (← getEnv) `FwdNs.FwdExtNs.f\n",
                "  let restMeta := isMarkedMeta (← getEnv) `FwdNs.FwdMetaNs.m\n",
                "  unless midNs && midDef && midExt && midMeta && !restNs && !restDef && !restExt && !restMeta do\n",
                "    throwError s!\"fwd mismatch: mid=({{midNs}},{{midDef}},{{midExt}},{{midMeta}}) rest=({{restNs}},{{restDef}},{{restExt}},{{restMeta}})\"\n\n",
                "-- 5. Next command observes none of the reverted mutations and sees the kept ones.\n",
                "run_cmd do\n",
                "  let env ← getEnv\n",
                "  for n in #[`FailInd, `IndRevNs, `IndRevNs.T, `FailDefNs, `AxRevertNs, `FwdNs, `FwdDefNs] do\n",
                "    if env.isNamespace n then throwError s!\"reverted namespace leaked to next command: {{n}}\"\n",
                "  if isExtern env `FwdNs.FwdExtNs.f then throwError \"reverted extern leaked\"\n",
                "  if isMarkedMeta env `FwdNs.FwdMetaNs.m then throwError \"reverted meta leaked\"\n",
                "{no_restore_next}",
                "  for n in #[`IndKeepNs, `IndKeepNs.T, `AxKeepNs] do\n",
                "    unless env.isNamespace n do throwError s!\"kept namespace missing in next command: {{n}}\"\n\n",
                "-- 6. Re-registering previously reverted namespace / extern / meta must still take effect and export.\n",
                "namespace FwdNs\n",
                "def realVal : Nat := 7\n",
                "@[extern \"c_fwd_ext\"] opaque FwdExtNs.f : Nat → Nat\n",
                "meta def FwdMetaNs.m : Nat := 1\n",
                "end FwdNs\n\n",
                "-- 7. Async proof branches keep `namespacesExt` branch-local (`asyncMode := .local`): visible\n",
                "-- across tactics in the same proof, absent in later commands and not exported.\n",
                "elab \"add_proof_ns_aux\" : tactic => do\n",
                "  let some parent ← Term.getDeclName? | throwError \"expected decl\"\n",
                "  addDecl (.thmDecl {{ name := parent ++ `aux, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro }})\n",
                "  unless (← getEnv).isNamespace parent do throwError \"proof namespace missing immediately\"\n",
                "elab \"check_proof_ns_aux\" : tactic => do\n",
                "  let some parent ← Term.getDeclName? | throwError \"expected decl\"\n",
                "  unless (← getEnv).isNamespace parent do throwError \"proof namespace missing in next tactic\"\n",
                "set_option Elab.async true in\n",
                "theorem proofNsThm : True := by\n",
                "  add_proof_ns_aux\n",
                "  check_proof_ns_aux\n",
                "  exact True.intro\n\n",
                "set_option Elab.async true in\n",
                "theorem proofMatchNsThm (n : Nat) : n = n := by\n",
                "  have _h : Nat := match n with | 0 => 0 | k + 1 => k\n",
                "  check_proof_ns_aux\n",
                "  rfl\n\n",
                "-- 7c. Same native `match` outside async (`Elab.async false`): visible to the next tactic\n",
                "-- AND exported to importers.\n",
                "set_option Elab.async false in\n",
                "theorem syncMatchNsThm (n : Nat) : n = n := by\n",
                "  have _h : Nat := match n with | 0 => 0 | k + 1 => k\n",
                "  check_proof_ns_aux\n",
                "  rfl\n\n",
                "-- 7d. Forwarded `elabCommand` on an async theorem with native `match` + `check_proof_ns_aux`:\n",
                "-- visible in the next tactic, absent in the next command and not exported.\n",
                "run_cmd do\n",
                "  let id := mkIdent `fwdAsyncMatchNsThm\n",
                "  elabCommand (← `(set_option Elab.async true in\n",
                "    theorem $id (n : Nat) : n = n := by\n",
                "      have _h : Nat := match n with | 0 => 0 | 1 => 1 | k + 2 => k\n",
                "      check_proof_ns_aux\n",
                "      rfl))\n\n",
                "-- 7e. Async proofs with native `match` in an imported namespace (`Nat`) and in namespaces\n",
                "-- opened earlier in the file (`EarlierOpenedNs` via `namespace`/`def`, `EarlierLeanNs`\n",
                "-- via `registerNamespace`): registering the already-known parent namespace leaves Lean's\n",
                "-- `namespacesExt` version unchanged, while the theorem's own namespace stays branch-local.\n",
                "set_option Elab.async true in\n",
                "theorem Nat.proofImportedNsMatchThm (n : Nat) : n = n := by\n",
                "  have _h : Nat := match n with | 0 => 0 | 1 => 1 | 2 => 2 | k + 3 => k\n",
                "  check_proof_ns_aux\n",
                "  rfl\n\n",
                "namespace EarlierOpenedNs\n",
                "def earlierItem : Nat := 1\n",
                "end EarlierOpenedNs\n",
                "set_option Elab.async true in\n",
                "theorem EarlierOpenedNs.proofEarlierNsMatchThm (n : Nat) : n = n := by\n",
                "  have _h : Nat := match n with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | k + 4 => k\n",
                "  check_proof_ns_aux\n",
                "  rfl\n\n",
                "run_cmd modifyEnv (fun env => env.registerNamespace `EarlierLeanNs)\n",
                "set_option Elab.async true in\n",
                "theorem EarlierLeanNs.proofLeanNsMatchThm (n : Nat) : n = n := by\n",
                "  have _h : Nat := match n with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | k + 5 => k\n",
                "  check_proof_ns_aux\n",
                "  rfl\n\n",
                "-- 8. `realizeConst` keeps `namespacesExt` local to the realization even across a\n",
                "-- native callback (`Meta.isDefEq` / `take_up_before_native`): visible inside, absent in\n",
                "-- the caller after `realizeConst` and not exported.\n",
                "def realizeNsOwner : Nat := 1\n",
                "run_meta do\n",
                "  if (← getEnv).isNamespace `proofNsThm then throwError \"proof-branch namespace leaked to next command\"\n",
                "  if (← getEnv).isNamespace `proofMatchNsThm then throwError \"proof-branch match namespace leaked to next command\"\n",
                "  if (← getEnv).isNamespace `fwdAsyncMatchNsThm then throwError \"forwarded async match namespace leaked to next command\"\n",
                "  if (← getEnv).isNamespace `Nat.proofImportedNsMatchThm then throwError \"imported-ns async match namespace leaked to next command\"\n",
                "  if (← getEnv).isNamespace `EarlierOpenedNs.proofEarlierNsMatchThm then throwError \"earlier-ns async match namespace leaked to next command\"\n",
                "  if (← getEnv).isNamespace `EarlierLeanNs.proofLeanNsMatchThm then throwError \"earlier-lean-ns async match namespace leaked to next command\"\n",
                "  unless (← getEnv).isNamespace `EarlierOpenedNs do throwError \"EarlierOpenedNs missing in next command\"\n",
                "  unless (← getEnv).isNamespace `EarlierLeanNs do throwError \"EarlierLeanNs missing in next command\"\n",
                "  unless (← getEnv).isNamespace `syncMatchNsThm do throwError \"sync match namespace missing in next command\"\n",
                "  Meta.realizeConst ``realizeNsOwner `realizeNsOwner.sub.item do\n",
                "    addDecl (.thmDecl {{ name := `realizeNsOwner.sub.item, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro }})\n",
                "    let _ ← Meta.isDefEq (mkConst ``realizeNsOwner) (mkNatLit 1)\n",
                "    unless (← getEnv).isNamespace `realizeNsOwner do throwError \"realization namespace missing inside\"\n",
                "    unless (← getEnv).isNamespace `realizeNsOwner.sub do throwError \"realization sub-namespace missing inside\"\n",
                "  if (← getEnv).isNamespace `realizeNsOwner then throwError \"realization namespace leaked to caller\"\n",
                "  if (← getEnv).isNamespace `realizeNsOwner.sub then throwError \"realization sub-namespace leaked to caller\"\n",
            ),
            ind_check = ind_check,
            ind_no_restore_check = ind_no_restore_check,
            no_restore_next = if expect_refused_ind_in_catch {
                "  unless env.isNamespace `FailIndNoRestore do throwError \"expected stock FailIndNoRestore\"\n"
            } else {
                "  if env.isNamespace `FailIndNoRestore then throwError \"refused inductive leaked to next command\"\n"
            },
        )
    };
    let make_check_import_src = |expect_refused_ind_exported: bool| {
        let extra = if expect_refused_ind_exported {
            "  unless env.isNamespace `FailIndNoRestore do throwError \"expected stock FailIndNoRestore export\"\n"
        } else {
            "  if env.isNamespace `FailIndNoRestore then throwError \"refused inductive exported\"\n"
        };
        format!(
            concat!(
                "import Lean\n",
                "import Probe\n",
                "open Lean in\n",
                "run_cmd do\n",
                "  let env ← getEnv\n",
                "  for n in #[`FailInd, `IndRevNs, `IndRevNs.T, `FailDefNs, `AxRevertNs, `FwdDefNs, `proofNsThm, `proofMatchNsThm, `fwdAsyncMatchNsThm, `Nat.proofImportedNsMatchThm, `EarlierOpenedNs.proofEarlierNsMatchThm, `EarlierLeanNs.proofLeanNsMatchThm, `realizeNsOwner, `realizeNsOwner.sub] do\n",
                "    if env.isNamespace n then throwError s!\"reverted or branch-local namespace exported: {{n}}\"\n",
                "{extra}",
                "  for n in #[`IndKeepNs, `IndKeepNs.T, `AxKeepNs, `FwdNs, `syncMatchNsThm, `EarlierOpenedNs, `EarlierLeanNs] do\n",
                "    unless env.isNamespace n do throwError s!\"expected exported namespace missing: {{n}}\"\n",
                "  unless isExtern env `FwdNs.FwdExtNs.f do throwError \"expected re-registered extern missing\"\n",
                "  unless isMarkedMeta env `FwdNs.FwdMetaNs.m do throwError \"expected re-registered meta missing\"\n",
            ),
            extra = extra,
        )
    };

    let write_ws = |dir: &std::path::Path, stock: bool| {
        fs::create_dir_all(dir).unwrap();
        let probe = make_probe_src(stock);
        let check_import = make_check_import_src(stock);
        for (rel, src) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.toml", lakefile),
            ("Probe.lean", probe.as_str()),
            ("CheckImport.lean", check_import.as_str()),
        ] {
            fs::write(dir.join(rel), src).unwrap();
        }
    };

    let ws_stock = root.join("stock");
    write_ws(&ws_stock, true);
    let mut stock_cmd = Command::new(&stock_lake);
    stock_cmd
        .current_dir(&ws_stock)
        .args(["build"])
        .env("ELAN_HOME", &elan)
        .env("LAKE_NO_CACHE", "1")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let stock_out = run_fixture_command(&mut stock_cmd);
    assert!(
        stock_out.status.success(),
        "env_mutation_visibility: stock lake build failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&stock_out.stdout),
        String::from_utf8_lossy(&stock_out.stderr),
    );

    let ws_leap = root.join("leap");
    write_ws(&ws_leap, false);
    let mut leap_cmd = Command::new(&leap);
    leap_cmd
        .current_dir(&ws_leap)
        .args(["build", "--offline", "--no-olean"])
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_BUILD_CACHE", run_cache())
        .env("LEAP_BUILD_LANES", "1")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let leap_out = run_fixture_command(&mut leap_cmd);
    assert!(
        leap_out.status.success(),
        "env_mutation_visibility: leap build failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&leap_out.stdout),
        String::from_utf8_lossy(&leap_out.stderr),
    );
}

/// Kernel error messages preserve user binder names and `BinderInfo` across all exception variants
/// (`DeclTypeMismatch`, `ThmTypeIsNotProp`, `AppTypeMismatch`, `LetTypeMismatch`, `FunExpected`,
/// `TypeExpected`, `InvalidProj`, inductive refusals, async/sync `addDecl`, and `Kernel.check`
/// queries), matching stock Lean 4.37 even on kernel-synthesized binders and hash-cons collisions.
#[test]
fn kernel_exception_binders_match_stock() {
    let fixture = Project::temporary("kernel_ex_binders");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");
    let src = r#"import Lean
open Lean
set_option linter.unusedVariables false

def mkPoly {α : Type} {elem : α} (x : α) : α := x
@[irreducible] def IrrFn := {secret : Nat} → Bool → Nat
axiom irrVal : IrrFn
def alreadyPi : {firstName : Nat} → Bool := fun {_} => true

run_cmd do
  let piImp := Expr.forallE `impA (mkConst ``Nat) (mkConst ``Bool) .implicit
  let piDef := Expr.forallE `defB (mkConst ``Nat) (mkConst ``Bool) .default
  let cases : List (String × Declaration) := [
    ("decl_lam", Declaration.defnDecl {
      name := `badDef1, levelParams := [], type := mkConst ``Nat,
      value := Expr.lam `myVal (mkConst ``Nat) (mkLit (.natVal 0)) .implicit,
      hints := .abbrev, safety := .safe
    }),
    ("decl_thm", Declaration.thmDecl {
      name := `badThm1, levelParams := [], type := mkConst ``True,
      value := Expr.lam `f (Expr.forallE `arg (mkConst ``Nat) (mkConst ``Nat) .default)
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkLit (.natVal 0))) .default
    }),
    ("decl_inst", Declaration.defnDecl {
      name := `badInst, levelParams := [], type := mkConst ``Nat,
      value := mkApp (mkConst ``mkPoly) (mkConst ``Nat),
      hints := .abbrev, safety := .safe
    }),
    ("decl_letlam", Declaration.defnDecl {
      name := `badLetLam, levelParams := [], type := mkConst ``Nat,
      value := Expr.letE `myLet (mkConst ``Nat) (mkLit (.natVal 0))
        (Expr.lam `myLam (mkConst ``Nat) (mkBVar 0) .implicit) false,
      hints := .abbrev, safety := .safe
    }),
    ("decl_deplet", Declaration.defnDecl {
      name := `badDepLet, levelParams := [], type := mkConst ``Nat,
      value := Expr.letE `myType (mkSort 1) (mkConst ``Nat)
        (Expr.lam `myVal (mkBVar 0) (mkBVar 0) .implicit) false,
      hints := .abbrev, safety := .safe
    }),
    ("decl_coll", Declaration.defnDecl {
      name := `badColl, levelParams := [],
      type := Expr.forallE `myArg (mkConst ``Nat) (mkConst ``Bool) .implicit,
      value := Expr.lam `h (Expr.forallE `otherArg (mkConst ``Nat) (mkConst ``Bool) .default)
        (mkLit (.natVal 0)) .default,
      hints := .abbrev, safety := .safe
    }),
    ("decl_beta", Declaration.defnDecl {
      name := `badBeta, levelParams := [], type := mkConst ``Nat,
      value := mkApp (Expr.lam `x (mkSort 1) (Expr.lam `y (mkBVar 0) (mkBVar 0) .implicit) .default) (mkConst ``Nat),
      hints := .abbrev, safety := .safe
    }),
    ("thm_not_prop_coll", Declaration.thmDecl {
      name := `badThmProp, levelParams := [],
      type := Expr.forallE `x piImp piDef .default,
      value := mkLit (.natVal 0)
    }),
    ("app_in_lam", Declaration.defnDecl {
      name := `badAppLam, levelParams := [], type := mkConst ``Nat,
      value := Expr.lam `outerParam (mkConst ``Nat)
        (mkApp (mkConst ``mkPoly) (mkBVar 0)) .implicit,
      hints := .abbrev, safety := .safe
    }),
    ("app_irr", Declaration.defnDecl {
      name := `badIrr, levelParams := [], type := mkConst ``Nat,
      value := mkApp (mkConst ``irrVal) (mkConst ``Bool.true),
      hints := .abbrev, safety := .safe
    }),
    ("app_lam_arg", Declaration.defnDecl {
      name := `badAppLamArg, levelParams := [], type := mkConst ``Nat,
      value := mkApp (mkConst ``alreadyPi) (Expr.lam `argName (mkConst ``Nat) (mkBVar 0) .implicit),
      hints := .abbrev, safety := .safe
    }),
    ("app_coll", Declaration.defnDecl {
      name := `badAppColl, levelParams := [],
      type := Expr.forallE `collImp (mkConst ``Nat) (mkConst ``Nat) .implicit,
      value := Expr.lam `f (Expr.forallE `x piImp (mkConst ``Nat) .default)
        (mkApp (mkBVar 0) (Expr.lam `y (mkConst ``Nat) (mkLit (.natVal 0)) .default)) .default,
      hints := .abbrev, safety := .safe
    }),
    ("let_mismatch_types", Declaration.defnDecl {
      name := `badLet2, levelParams := [], type := mkConst ``Nat,
      value := Expr.letE `firstLet (mkConst ``Nat) (mkLit (.natVal 0))
        (Expr.letE `secondLet piImp (Expr.lam `argL (mkConst ``Nat) (mkLit (.natVal 0)) .implicit) (mkLit (.natVal 0)) false) false,
      hints := .abbrev, safety := .safe
    }),
    ("fun_expected_coll", Declaration.defnDecl {
      name := `badFun2, levelParams := [], type := mkConst ``Nat,
      value := Expr.lam `f (Expr.forallE `x piImp (mkConst ``Nat) .default)
        (mkApp (mkApp (mkBVar 0) (Expr.lam `y (mkConst ``Nat) (mkConst ``Bool.true) .implicit))
               (Expr.lam `z (mkConst ``Nat) (mkConst ``Bool.true) .default)) .default,
      hints := .abbrev, safety := .safe
    }),
    ("type_expected_coll", Declaration.defnDecl {
      name := `badType2, levelParams := [],
      type := Expr.forallE `x piImp (Expr.lam `y (mkConst ``Nat) (mkConst ``Bool.true) .default) .default,
      value := mkLit (.natVal 0),
      hints := .abbrev, safety := .safe
    }),
    ("invalid_proj", Declaration.defnDecl {
      name := `badProj, levelParams := [], type := mkConst ``Nat,
      value := Expr.lam `outerX (mkConst ``Nat)
        (Expr.proj ``Prod 0 (mkBVar 0)) .default,
      hints := .abbrev, safety := .safe
    }),
    ("induct_fun_expected", Declaration.inductDecl [] 0
      [⟨`BadInd, mkSort .one,
        [⟨`BadInd.mk, Expr.forallE `indArg piImp
          (mkApp (mkApp (mkBVar 0) (mkLit (.natVal 0))) (mkLit (.natVal 0))) .default⟩]⟩] false),
    ("sibling_lam_same_domain", Declaration.defnDecl {
      name := `badSiblingLam, levelParams := [], type := mkConst ``Nat,
      value := mkApp2 (mkConst ``Nat.add)
        (mkApp (Expr.lam `firstLam (mkConst ``Nat) (mkBVar 0) .default) (mkLit (.natVal 0)))
        (mkApp (Expr.lam `secondLam (mkConst ``Nat)
          (mkApp (mkBVar 0) (mkLit (.natVal 0))) .default) (mkLit (.natVal 1))),
      hints := .abbrev, safety := .safe
    }),
    ("fun_in_let", Declaration.defnDecl {
      name := `badFunInLet, levelParams := [], type := mkConst ``Nat,
      value := Expr.letE `outerLet (mkConst ``Nat) (mkLit (.natVal 0))
        (Expr.lam `innerArg (mkConst ``Nat) (mkApp (mkBVar 0) (mkLit (.natVal 0))) .default) false,
      hints := .abbrev, safety := .safe
    }),
    ("arg_lam_same_domain", Declaration.defnDecl {
      name := `badArgLam, levelParams := [],
      type := Expr.forallE `outerParam (mkConst ``Nat) (mkConst ``Nat) .default,
      value := mkApp (mkConst ``Nat.add)
        (Expr.lam `innerParam (mkConst ``Nat)
          (mkApp (mkBVar 0) (mkLit (.natVal 0))) .default),
      hints := .abbrev, safety := .safe
    }),
  ]
  for (label, d) in cases do
    let env ← getEnv
    match env.toKernelEnv.addDeclCore 0 1000 d none with
    | .ok _ => throwError s!"{label}: unexpectedly accepted"
    | .error ex =>
      let msg ← (ex.toMessageData (← getOptions)).toString
      let mut out := s!"CASE:{label}\n{msg}"
      if let .letTypeMismatch kenv lctx2 n gt et := ex then
        let gStr ← (MessageData.withContext { env := .ofKernelEnv kenv, mctx := {}, lctx := lctx2, opts := {} } (toMessageData gt)).toString
        let eStr ← (MessageData.withContext { env := .ofKernelEnv kenv, mctx := {}, lctx := lctx2, opts := {} } (toMessageData et)).toString
        out := out ++ s!"\nLET_FIELDS:{n}|{gStr}|{eStr}"
      logInfo (out ++ "\nEND_CASE")

  let env ← getEnv
  let mut lctx : LocalContext := {}
  let fId : FVarId := { name := `fvar1 }
  lctx := lctx.mkLocalDecl fId `userLocal (Expr.forallE `localBinder (mkConst ``Nat) (mkConst ``Bool) .default) .default
  let badFun := mkApp (mkApp (mkFVar fId) (mkLit (.natVal 0))) (mkLit (.natVal 0))
  match Kernel.check env lctx badFun with
  | .ok _ => throwError "q_fun: unexpectedly accepted"
  | .error ex =>
    let msg ← (ex.toMessageData (← getOptions)).toString
    logInfo s!"CASE:q_fun\n{msg}\nEND_CASE"
  let badApp := mkApp (mkConst ``irrVal) (Expr.lam `qArg (mkConst ``Nat) (mkBVar 0) .implicit)
  match Kernel.check env lctx badApp with
  | .ok _ => throwError "q_app: unexpectedly accepted"
  | .error ex =>
    let msg ← (ex.toMessageData (← getOptions)).toString
    logInfo s!"CASE:q_app\n{msg}\nEND_CASE"
  let badLet := Expr.letE `qLet (Expr.forallE `qImp (mkConst ``Nat) (mkConst ``Bool) .implicit)
    (Expr.lam `qVal (mkConst ``Nat) (mkLit (.natVal 0)) .implicit) (mkLit (.natVal 0)) false
  match Kernel.check env lctx badLet with
  | .ok _ => throwError "q_let: unexpectedly accepted"
  | .error ex =>
    let msg ← (ex.toMessageData (← getOptions)).toString
    let mut out := s!"CASE:q_let\n{msg}"
    if let .letTypeMismatch kenv lctx2 n gt et := ex then
      let gStr ← (MessageData.withContext { env := .ofKernelEnv kenv, mctx := {}, lctx := lctx2, opts := {} } (toMessageData gt)).toString
      let eStr ← (MessageData.withContext { env := .ofKernelEnv kenv, mctx := {}, lctx := lctx2, opts := {} } (toMessageData et)).toString
      out := out ++ s!"\nLET_FIELDS:{n}|{gStr}|{eStr}"
    logInfo (out ++ "\nEND_CASE")
  let badLetLocal := Expr.letE `qLetLocal (Expr.forallE `qImp2 (mkConst ``Nat) (mkConst ``Nat) .implicit)
    (Expr.lam `qVal2 (mkConst ``Nat) (mkApp (mkFVar fId) (mkBVar 0)) .implicit) (mkLit (.natVal 0)) false
  match Kernel.check env lctx badLetLocal with
  | .ok _ => throwError "q_let_local: unexpectedly accepted"
  | .error ex =>
    let msg ← (ex.toMessageData (← getOptions)).toString
    let mut out := s!"CASE:q_let_local\n{msg}"
    if let .letTypeMismatch kenv lctx2 n gt et := ex then
      let gStr ← (MessageData.withContext { env := .ofKernelEnv kenv, mctx := {}, lctx := lctx2, opts := {} } (toMessageData gt)).toString
      let eStr ← (MessageData.withContext { env := .ofKernelEnv kenv, mctx := {}, lctx := lctx2, opts := {} } (toMessageData et)).toString
      out := out ++ s!"\nLET_FIELDS:{n}|{gStr}|{eStr}"
    logInfo (out ++ "\nEND_CASE")

abbrev MyFn (T : Type) := {impA : T} → Bool

def slowFib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => slowFib n + slowFib (n + 1)

run_cmd do
  let env ← getEnv
  let piImp := Expr.forallE `impA (mkConst ``Nat) (mkConst ``Bool) .implicit
  let okVal := Expr.lam `x (mkConst ``Nat) (mkConst ``Bool.true) .implicit
  let badVal := Expr.lam `y (mkConst ``Nat) (mkLit (.natVal 0)) .implicit
  let logCase (tag : String) (d : Declaration) : Elab.Command.CommandElabM Unit := do
    match env.toKernelEnv.addDeclCore 0 1000 d none with
    | .ok _ => throwError "{tag}: unexpectedly accepted"
    | .error ex =>
      let msg ← (ex.toMessageData (← getOptions)).toString
      let mut out := s!"CASE:{tag}\n{msg}"
      if let .letTypeMismatch kenv lctx2 n gt et := ex then
        let gStr ← (MessageData.withContext { env := .ofKernelEnv kenv, mctx := {}, lctx := lctx2, opts := {} } (toMessageData gt)).toString
        let eStr ← (MessageData.withContext { env := .ofKernelEnv kenv, mctx := {}, lctx := lctx2, opts := {} } (toMessageData et)).toString
        out := out ++ s!"\nLET_FIELDS:{n}|{gStr}|{eStr}"
      logInfo (out ++ "\nEND_CASE")

  -- 25. #764 reproducer: >8 preceding `let`s of the same expected type before a failing `let`.
  let mut body25 : Expr := Expr.letE `tenthLet piImp badVal (mkLit (.natVal 0)) false
  for i in [:12] do
    body25 := Expr.letE (`okLet ++ Name.mkNum .anonymous i) piImp okVal body25 false
  logCase "bad_many_lets" <| Declaration.defnDecl {
    name := `badManyLets, levelParams := [], type := mkConst ``Nat, value := body25,
    hints := .abbrev, safety := .safe
  }

  -- 26. 40-deep nested `let` chain referencing earlier `let`s inside a `λ`, ending in `AppTypeMismatch`.
  let mut body26 : Expr :=
    mkApp2 (mkConst ``Nat.add) (mkBVar 0)
      (mkApp (Expr.lam `fnArg piImp (mkLit (.natVal 0)) .default)
             (Expr.lam `y (mkConst ``Nat) (mkBVar 41) .implicit))
  for i in [:40] do
    body26 := Expr.letE (`chainLet ++ Name.mkNum .anonymous i) (mkConst ``Nat) (mkBVar 0) body26 false
  let lam26 := Expr.lam `outerParam (mkConst ``Nat) body26 .implicit
  logCase "bad_deep_let_chain" <| Declaration.defnDecl {
    name := `badDeepLetChain, levelParams := [],
    type := Expr.forallE `outerParam (mkConst ``Nat) (mkConst ``Nat) .implicit,
    value := lam26, hints := .abbrev, safety := .safe
  }

  -- 27. `LetTypeMismatch` whose expected type is an `abbrev` reduced by the kernel.
  let myFnNat := mkApp (mkConst ``MyFn) (mkConst ``Nat)
  let body27 := Expr.letE `abbrevLet myFnNat badVal (mkLit (.natVal 0)) false
  logCase "bad_reduced_abbrev_let" <| Declaration.defnDecl {
    name := `badReducedAbbrevLet, levelParams := [], type := mkConst ``Nat, value := body27,
    hints := .abbrev, safety := .safe
  }

  -- 28. `DeclTypeMismatch` whose expected type reduces an `abbrev` under a `Pi` binder.
  let ty28 := Expr.forallE `outerN (mkConst ``Nat) myFnNat .implicit
  let val28 := Expr.lam `innerN (mkConst ``Nat) badVal .implicit
  logCase "bad_reduced_abbrev_decl" <| Declaration.defnDecl {
    name := `badReducedAbbrevDecl, levelParams := [], type := ty28, value := val28,
    hints := .abbrev, safety := .safe
  }

  -- 29. Two open `let`s with identical raw `(t, v)` where only the second fails in its `let` env.
  let okBranch := Expr.letE `v (mkConst ``Nat) (mkBVar 0)
    (Expr.letE `sharedLet (mkConst ``Nat) (mkBVar 0) (mkLit (.natVal 0)) false) false
  let badBranch := Expr.letE `v (mkConst ``Bool) (mkConst ``Bool.true)
    (Expr.letE `sharedLet (mkConst ``Nat) (mkBVar 0) (mkLit (.natVal 0)) false) false
  let body29 := Expr.lam `outerParam (mkConst ``Nat)
    (mkApp2 (mkConst ``Nat.add) okBranch badBranch) .implicit
  logCase "bad_open_let_disambig" <| Declaration.defnDecl {
    name := `badOpenLetDisambig, levelParams := [],
    type := Expr.forallE `outerParam (mkConst ``Nat) (mkConst ``Nat) .implicit,
    value := body29, hints := .abbrev, safety := .safe
  }

  -- 30. Mismatch whose recovery encounters an expensive reduction (`match slowFib 35 with ...`)
  --     in a preceding open `let`: recovery must bound reduction on an isolated counter so
  --     formatting stays prompt, preserves command heartbeats, and matches stock's message.
  let fib35 := mkApp (mkConst ``slowFib) (mkLit (.natVal 35))
  let slowTy := mkApp4 (mkConst ``Nat.casesOn [1])
    (Expr.lam `n (mkConst ``Nat) (mkSort 1) .default)
    fib35
    (mkConst ``Nat)
    (Expr.lam `k (mkConst ``Nat) (mkConst ``Bool) .default)
  let okSlow := Expr.letE `T (mkSort 1) slowTy
    (Expr.letE `sharedExp (mkBVar 0) (mkBVar 1) (mkLit (.natVal 0)) false) false
  let badFast := Expr.letE `T (mkSort 1) (mkConst ``Bool)
    (Expr.letE `sharedExp (mkBVar 0) (mkBVar 1) (mkLit (.natVal 0)) false) false
  let body30 := Expr.lam `hSlow slowTy
    (Expr.lam `hNat (mkConst ``Nat) (mkApp2 (mkConst ``Nat.add) okSlow badFast) .default) .default
  let ty30 := Expr.forallE `hSlow slowTy (Expr.forallE `hNat (mkConst ``Nat) (mkConst ``Nat) .default) .default
  logCase "bad_expensive_arg_mismatch" <| Declaration.defnDecl {
    name := `badExpensiveArgMismatch, levelParams := [], type := ty30, value := body30,
    hints := .abbrev, safety := .safe
  }

/--
error: (kernel) declaration type mismatch, 'asyncBadThm' has type
  ∀ (f : Nat → Nat), 0 = 0
but it is expected to have type
  True
-/
#guard_msgs in
run_cmd do
  Elab.Command.liftCoreM <| addDecl <| Declaration.thmDecl {
    name := `asyncBadThm, levelParams := [], type := mkConst ``True,
    value := Expr.lam `f (Expr.forallE `arg (mkConst ``Nat) (mkConst ``Nat) .default)
      (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkLit (.natVal 0))) .default
  }

/--
error: (kernel) function expected
  @f (fun {y} => true) fun z => true
-/
#guard_msgs in
run_cmd do
  let piImp := Expr.forallE `impA (mkConst ``Nat) (mkConst ``Bool) .implicit
  Elab.Command.liftCoreM <| addDecl <| Declaration.defnDecl {
    name := `asyncBadFun, levelParams := [], type := mkConst ``Nat,
    value := Expr.lam `f (Expr.forallE `x piImp (mkConst ``Nat) .default)
      (mkApp (mkApp (mkBVar 0) (Expr.lam `y (mkConst ``Nat) (mkConst ``Bool.true) .implicit))
             (Expr.lam `z (mkConst ``Nat) (mkConst ``Bool.true) .default)) .default,
    hints := .abbrev, safety := .safe
  }

/--
error: (kernel) declaration type mismatch, 'syncBadDef' has type
  {myVal : Nat} → Nat
but it is expected to have type
  Nat
-/
#guard_msgs in
set_option Elab.async false in
run_cmd do
  Elab.Command.liftCoreM <| addDecl <| Declaration.defnDecl {
    name := `syncBadDef, levelParams := [], type := mkConst ``Nat,
    value := Expr.lam `myVal (mkConst ``Nat) (mkLit (.natVal 0)) .implicit,
    hints := .abbrev, safety := .safe
  }
"#;

    let run = |dir: &std::path::Path, bin: &std::path::Path, home: Option<&std::path::Path>| -> String {
        std::fs::create_dir_all(dir).unwrap();
        std::fs::write(dir.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        std::fs::write(
            dir.join("lakefile.toml"),
            "name = \"exbinders\"\ndefaultTargets = [\"Check\"]\n[[lean_lib]]\nname = \"Check\"\n",
        ).unwrap();
        std::fs::write(dir.join("Check.lean"), src).unwrap();
        let mut cmd = Command::new(bin);
        cmd.current_dir(dir)
            .args(["build"])
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        if let Some(h) = home {
            cmd.env("HOME", h)
                .env("LEAP_BUILD_CACHE", run_cache())
                .env("LEAP_NATIVE", "off")
                .env("LEAP_BUILD_LANES", "1")
                .env("LEAP_NO_INSTR", "1");
        }
        let out = run_fixture_command(&mut cmd);
        let combined = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "build failed in {}:\n{combined}", dir.display());
        combined
    };

    let extract_cases = |output: &str| -> Vec<String> {
        let mut cases = Vec::new();
        let mut cur: Option<Vec<&str>> = None;
        for line in output.lines() {
            if let Some(rest) = line.find("CASE:").map(|i| &line[i..]) {
                cur = Some(vec![rest]);
            } else if let Some(lines) = cur.as_mut() {
                if line.trim() == "END_CASE" {
                    cases.push(lines.join("\n"));
                    cur = None;
                } else {
                    lines.push(line);
                }
            }
        }
        cases
    };

    let stock_out = run(&root.join("stock"), &elan.join("toolchains").join(toolchain).join("bin/lake"), None);
    let leap_out = run(&root.join("leap"), &leap, Some(&leap_home));
    let stock_cases = extract_cases(&stock_out);
    let leap_cases = extract_cases(&leap_out);
    assert_eq!(stock_cases.len(), 30, "expected 30 cases from stock:\n{stock_out}");
    assert_eq!(leap_cases, stock_cases, "leap kernel exception messages differ from stock Lean 4.37");
}

/// What `lean` prints for `fixture`, which has errors: stock's, and leap's.
fn lean_messages_of_both(name: &'static str, source: &str) -> [String; 2] {
    let fixture = Project::temporary(name);
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    std::fs::write(root.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    std::fs::write(root.join("Fixture.lean"), source).unwrap();
    std::fs::create_dir_all(root.join("shims")).unwrap();
    std::os::unix::fs::symlink(&leap, root.join("shims/lean")).unwrap();
    [(elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lean"), None), (root.join("shims/lean"), Some(&leap_home))].map(|(bin, home)| {
        let mut command = Command::new(bin);
        command.current_dir(root).arg("Fixture.lean").env("ELAN_HOME", &elan).env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        if let Some(home) = home {
            command.env("HOME", home).env("LEAP_BUILD_CACHE", run_cache()).env("LEAP_NATIVE", "off").env("LEAP_NO_INSTR", "1");
        }
        let out = run_fixture_command(&mut command);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.code() == Some(1) && !stderr.contains("panicked"), "{stderr}");
        String::from_utf8_lossy(&out.stdout).into_owned()
    })
}

/// A tactic that throws in a proof of an exposed definition leaves the definition with a metavariable, whose context can
/// have variables the definition doesn't take. The second message is the kernel's, as stock's (#1518).
#[test]
fn a_failed_proof_in_an_exposed_definition_has_stocks_messages() {
    let [stock, leap] = lean_messages_of_both("exposed_def_failed_proof", include_str!("../fixtures/exposed_def_failed_proof.lean"));
    assert_eq!(stock.matches("(kernel) declaration has metavariables").count(), 2, "{stock}");
    assert_eq!(leap, stock);
}

/// Definitions with free variables that the recursion compilers or the kernel would get: each has an error, as in stock,
/// and no command after them is lost.
#[test]
fn definitions_with_free_variables_are_refused() {
    for (name, source) in [
        ("exposed_recursive_failed_proof", include_str!("../fixtures/exposed_recursive_failed_proof.lean")),
        ("leaked_free_variables", include_str!("../fixtures/leaked_free_variables.lean")),
        ("syntax_section_variable", include_str!("../fixtures/syntax_section_variable.lean")),
    ] {
        let [stock, leap] = lean_messages_of_both(name, source);
        // The commands that have an error, each by the line it starts at.
        let starts: Vec<usize> = source.lines().enumerate().filter(|(_, l)| !l.is_empty() && !l.starts_with([' ', '|', '@'])
            && !["end", "termination_by", "decreasing_by", "partial_fixpoint"].iter().any(|k| l.starts_with(k))).map(|(i, _)| i + 1).collect();
        let failed = |out: &str| -> std::collections::BTreeSet<usize> {
            out.lines().filter(|l| l.contains(": error")).filter_map(|l| l.split(':').nth(1)?.parse::<usize>().ok())
                .filter_map(|line| starts.iter().copied().rfind(|&s| s <= line)).collect()
        };
        assert_eq!(failed(&leap), failed(&stock), "{name}: leap\n{leap}\nstock\n{stock}");
        let sentinels = |out: &str| out.matches("Nat.succ (n : Nat) : Nat").count();
        assert_eq!(sentinels(&leap), source.matches("#check Nat.succ").count(), "{name}: {leap}");
        assert_eq!(sentinels(&stock), sentinels(&leap), "{name}: {stock}");
    }
}

/// Workspace missing-import diagnostics match stock `lake serve` (#714):
/// - Missing modules covered by a workspace library report Lake's setup-file failure text and header range.
/// - Missing submodules under a leap-built non-library root (`--no-olean`, no `.olean` on disk) report
///   `findOLean`'s object-file error just as stock does after `lake build`.
#[test]
fn lsp_missing_import_match_stock() {
    use std::fs;
    let fixture = Project::temporary("lsp_missing_import_parity");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock_lake = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let stock_proj = root.join("stock");
    let leap_proj = root.join("leap");

    let populate = |dir: &std::path::Path| {
        let dep_dir = dir.join("dep");
        fs::create_dir_all(dir.join("App")).unwrap();
        fs::create_dir_all(dir.join("PreApp")).unwrap();
        fs::create_dir_all(dir.join("PreImpApp")).unwrap();
        fs::create_dir_all(dir.join("Post")).unwrap();
        fs::create_dir_all(dir.join("Sub")).unwrap();
        fs::create_dir_all(dir.join("Shared")).unwrap();
        fs::create_dir_all(dep_dir.join("DepSub")).unwrap();
        fs::write(dir.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        fs::write(dep_dir.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        fs::write(
            dep_dir.join("lakefile.toml"),
            "\
name = \"dep\"
defaultTargets = [\"Dep\", \"DepSub\"]

[[lean_lib]]
name = \"Dep\"

[[lean_lib]]
name = \"DepSub\"
roots = [\"DepSub.A\"]

[[lean_lib]]
name = \"Shared\"
",
        ).unwrap();
        fs::write(dep_dir.join("Dep.lean"), "def depVal : Nat := 2\n").unwrap();
        fs::write(dep_dir.join("DepSub/A.lean"), "def depSubA : Nat := 2\n").unwrap();
        fs::write(
            dir.join("lakefile.toml"),
            "\
name = \"app\"
defaultTargets = [\"App\", \"Sub\", \"tool\"]

[[require]]
name = \"dep\"
path = \"dep\"

[[lean_lib]]
name = \"App\"

[[lean_lib]]
name = \"PreApp\"
precompileModules = true

[[lean_lib]]
name = \"PreImpApp\"
precompileImports = true

[[lean_lib]]
name = \"Post\"
moreLeanArgs = [\"-Dpp.all=true\"]
weakLeanArgs = [\"-DrelaxedAutoImplicit=false\"]
leanOptions.compiler.postponeCompile = true

[[lean_lib]]
name = \"Sub\"
roots = [\"Sub.A\"]

[[lean_lib]]
name = \"Shared\"

[[lean_exe]]
name = \"tool\"
root = \"Tool\"
",
        ).unwrap();
        fs::write(dir.join("App.lean"), "def appVal : Nat := 1\n").unwrap();
        fs::write(dir.join("Sub/A.lean"), "def subA : Nat := 1\n").unwrap();
        fs::write(dir.join("Shared/Ok.lean"), "def sharedOk : Nat := 3\n").unwrap();
        fs::write(dir.join("Tool.lean"), "def main : IO Unit := pure ()\n").unwrap();
        fs::write(dir.join("App/Check.lean"), "import App\ndef x := 1\n").unwrap();
        fs::write(dir.join("App/Mid.lean"), "import App.Missing\ndef mid := 1\n").unwrap();
        fs::write(dir.join("App/Mid2.lean"), "import App.Mid\ndef mid2 := 1\n").unwrap();
        fs::write(dir.join("App/SelfDisk.lean"), "import App.SelfDisk\ndef s := 1\n").unwrap();
        fs::write(dir.join("App/SelfMissing.lean"), "import App.Missing\ndef sm := 1\n").unwrap();
        fs::write(dir.join("App/Bad.lean"), "def bad : Nat := \"oops\"\n").unwrap();
        fs::write(dir.join("Post/BadMod.lean"), "module\ndef bad : Nat := \"oops\"\n").unwrap();
        fs::write(dir.join("App/CycA.lean"), "import App.CycB\ndef cycA := 1\n").unwrap();
        fs::write(dir.join("App/CycB.lean"), "import App.CycA\ndef cycB := 1\n").unwrap();
        fs::write(dir.join("App/CycTail.lean"), "import App.CycA\ndef cycTail := 1\n").unwrap();
        fs::write(dir.join("App/Cyc3A.lean"), "import App.Cyc3B\n").unwrap();
        fs::write(dir.join("App/Cyc3B.lean"), "import App.Cyc3C\n").unwrap();
        fs::write(dir.join("App/Cyc3C.lean"), "import App.Cyc3A\n").unwrap();
        fs::write(dir.join("PreApp/Check.lean"), "import App\ndef x := 1\n").unwrap();
        fs::write(dir.join("PreApp/CycA.lean"), "import PreApp.CycB\ndef a := 1\n").unwrap();
        fs::write(dir.join("PreApp/CycB.lean"), "import PreApp.CycA\ndef b := 1\n").unwrap();
        fs::write(dir.join("PreImpApp/Check.lean"), "import App\ndef x := 1\n").unwrap();
        fs::write(dir.join("PreImpApp/CycA.lean"), "import PreImpApp.CycB\ndef a := 1\n").unwrap();
        fs::write(dir.join("PreImpApp/CycB.lean"), "import PreImpApp.CycA\ndef b := 1\n").unwrap();
        fs::write(dir.join("Outside.lean"), "import App\ndef x := 1\n").unwrap();
    };
    populate(&stock_proj);
    populate(&leap_proj);

    let mut stock_build = Command::new(&stock_lake);
    stock_build
        .current_dir(&stock_proj)
        .args(["build", "App", "Sub", "tool", "Dep", "DepSub", "Shared.Ok"])
        .env("ELAN_HOME", &elan)
        .env("LAKE_NO_CACHE", "1")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let out = run_fixture_command(&mut stock_build);
    assert!(
        out.status.success(),
        "stock lake build:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    // Build leap's workspace with `--no-olean` so neither package writes `.olean` files on disk.
    let mut leap_build = Command::new(&leap);
    leap_build
        .current_dir(&leap_proj)
        .args(["build", "--no-olean", "App", "Sub", "Tool", "Dep", "DepSub", "Shared.Ok"])
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_BUILD_CACHE", run_cache())
        .env("LEAP_NATIVE", "off")
        .env("LEAP_BUILD_LANES", "1")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let out = run_fixture_command(&mut leap_build);
    assert!(
        out.status.success(),
        "leap build --no-olean:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        !leap_proj.join(".lake/build/lib/lean/Tool.olean").exists()
            && !leap_proj.join(".lake/build/lib/lean/Sub").exists()
            && !leap_proj.join("dep/.lake/build/lib/lean/DepSub").exists(),
        "leap --no-olean should not write stock .olean paths"
    );

    let script = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lsp_missing_import_parity.py");
    let mut py = Command::new("python3");
    py.arg(&script)
        .arg(&leap)
        .arg(&stock_lake)
        .arg(&stock_proj)
        .arg(&leap_proj)
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_BUILD_CACHE", run_cache())
        .env("LEAP_NATIVE", "off")
        .env("LEAP_BUILD_LANES", "1")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let out = run_fixture_command(&mut py);
    assert!(
        out.status.success(),
        "lsp_missing_import_parity.py failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

/// A call of an `@[extern]` declaration whose C code is not loaded gives Lean's message, with the symbols Lean looks for:
/// those of an imported declaration name its package. Where Lean ends with an uncaught exception, leap gives an error
/// with the same message.
#[test]
fn missing_extern_message_matches_stock() {
    use std::fs;
    let fixture = Project::temporary("missing_extern_parity");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock_lake = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let stock_proj = root.join("stock");
    let leap_proj = root.join("leap");

    let populate = |dir: &std::path::Path| {
        fs::create_dir_all(dir).unwrap();
        fs::write(dir.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        fs::write(
            dir.join("lakefile.toml"),
            "\
name = \"my-root\"
defaultTargets = [\"Root\", \"UserFFI\"]

[[lean_lib]]
name = \"Root\"

[[lean_lib]]
name = \"UserFFI\"
roots = [\"Lake.UserFFI\"]
",
        )
        .unwrap();
        fs::write(
            dir.join("Root.lean"),
            "\
@[extern \"root_c\"] opaque rootC (n : UInt32) : UInt32
",
        )
        .unwrap();
        // 1. Imported extern called via `#eval` under `env lean --run` (#871 repro).
        fs::write(dir.join("A.lean"), "import Root\n#eval rootC 6\n").unwrap();
        // 2. Mangling edge cases (trailing `_`, disambiguation, punctuation) in same module.
        fs::write(
            dir.join("Mangle.lean"),
            "\
@[extern \"u_c\"] opaque foo_ (n : UInt32) : UInt32
namespace Foo_
@[extern \"s\"] opaque bar (n : UInt32) : UInt32
end Foo_
namespace A.«b-c».«0x»
@[extern \"s\"] opaque «x_0» (n : UInt32) : UInt32
end A.«b-c».«0x»
#eval foo_ 1
#eval Foo_.bar 1
#eval A.«b-c».«0x».«x_0» 1
@[extern \"p\"] private opaque hidden (n : Nat) : Nat
#eval hidden 1
@[extern \"k\"] opaque constant : Nat
#eval constant
#eval [1, 2].map foo_
@[extern \"d\"] def compiled (n : Nat) : Nat := n + 1
example : compiled 3 = 4 := by native_decide
",
        )
        .unwrap();
        // 3. `evalConst` catches missing extern as `Except.error` with the exact Lean message.
        fs::write(
            dir.join("EvalConst.lean"),
            "\
import Lean
import Root
def pureCall : UInt32 := rootC 6
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  match unsafe env.evalConst UInt32 (← getOptions) `pureCall with
  | .ok v => IO.println s!\"OK {v}\"
  | .error e => IO.println s!\"EVAL_ERR: {e}\"
",
        )
        .unwrap();
        // 4. Missing extern called at runtime from `main` under `env lean --run`.
        fs::write(
            dir.join("RunMain.lean"),
            "import Root\ndef main : IO Unit := IO.println (rootC 6)\n",
        )
        .unwrap();
        // 5. A project's module under the name of a library of Lean's own.
        fs::create_dir_all(dir.join("Lake")).unwrap();
        fs::write(
            dir.join("Lake/UserFFI.lean"),
            "\
@[extern \"user_c\"] opaque userC (n : UInt32) : UInt32
@[extern \"user_k\"] opaque userK : UInt32
",
        )
        .unwrap();
        fs::write(
            dir.join("Prefix.lean"),
            "\
import Lean
import Lake.UserFFI
#eval userC 6
#eval userK
def pureCall : UInt32 := userC 6
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  match unsafe env.evalConst UInt32 (← getOptions) `pureCall with
  | .ok v => IO.println s!\"OK {v}\"
  | .error e => IO.println s!\"EVAL_ERR: {e}\"
",
        )
        .unwrap();
    };
    populate(&stock_proj);
    populate(&leap_proj);
    fs::write(
        leap_proj.join("Uncaught.lean"),
        "\
import Lean
import Root
@[extern \"i\"] opaque action (n : Nat) : IO Nat
#eval action 4
open Lean Elab Command in
elab \"call\" : command => do logInfo m!\"{rootC (← getRef).getArgs.size.toUInt32}\"
call
#eval 1 + 1
",
    )
    .unwrap();

    let mut stock_build = Command::new(&stock_lake);
    stock_build
        .current_dir(&stock_proj)
        .args(["build"])
        .env("ELAN_HOME", &elan)
        .env("LAKE_NO_CACHE", "1")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let out = run_fixture_command(&mut stock_build);
    assert!(
        out.status.success(),
        "stock lake build:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let leap_command = |args: &[&str]| {
        let mut command = Command::new(&leap);
        command
            .current_dir(&leap_proj)
            .args(args)
            .env("HOME", &leap_home)
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LEAP_NATIVE", "off")
            .env("LEAP_BUILD_LANES", "1")
            .env("LEAP_NO_INSTR", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        run_fixture_command(&mut command)
    };
    let out = leap_command(&["build", "--no-olean"]);
    assert!(
        out.status.success(),
        "leap build:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let out = leap_command(&["env", "lean", "Uncaught.lean"]);
    let message = |at: &str, name: &str, symbol: &str| format!("Uncaught.lean:{at}: error: Could not find native implementation of \
        external declaration '{name}' (symbols '{symbol}___boxed' or '{symbol}').\nFor declarations from `Init`, `Std`, or `Lean`, you \
        need to set `supportInterpreter := true` in the relevant `lean_exe` statement in your `lakefile.lean`.\n");
    let expected = message("4:0", "action", "l_action") + &message("7:0", "rootC", "lp_my_x2droot_rootC") + "2\n";
    assert_eq!((out.status.code(), &*String::from_utf8_lossy(&out.stdout)), (Some(1), &*expected), "{}", String::from_utf8_lossy(&out.stderr));

    for (file, args, expected_code) in [
        ("A.lean", &["env", "lean", "--run", "A.lean"][..], 1),
        ("Mangle.lean", &["env", "lean", "Mangle.lean"][..], 1),
        ("EvalConst.lean", &["env", "lean", "EvalConst.lean"][..], 0),
        ("RunMain.lean", &["env", "lean", "--run", "RunMain.lean"][..], 1),
        ("Prefix.lean", &["env", "lean", "Prefix.lean"][..], 1),
    ] {
        let mut s_cmd = Command::new(&stock_lake);
        s_cmd
            .current_dir(&stock_proj)
            .args(args)
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        let s_out = run_fixture_command(&mut s_cmd);

        let l_out = leap_command(args);

        assert_eq!(
            s_out.status.code(),
            Some(expected_code),
            "stock {file}: stdout={}\nstderr={}",
            String::from_utf8_lossy(&s_out.stdout),
            String::from_utf8_lossy(&s_out.stderr)
        );
        assert_eq!(
            l_out.status.code(),
            s_out.status.code(),
            "{file} exit code mismatch: stock={:?} leap={:?}\nstock stdout={}\nleap stdout={}\nstock stderr={}\nleap stderr={}",
            s_out.status.code(),
            l_out.status.code(),
            String::from_utf8_lossy(&s_out.stdout),
            String::from_utf8_lossy(&l_out.stdout),
            String::from_utf8_lossy(&s_out.stderr),
            String::from_utf8_lossy(&l_out.stderr),
        );
        assert_eq!(
            String::from_utf8_lossy(&l_out.stdout),
            String::from_utf8_lossy(&s_out.stdout),
            "{file} stdout mismatch"
        );
        assert_eq!(
            String::from_utf8_lossy(&l_out.stderr),
            String::from_utf8_lossy(&s_out.stderr),
            "{file} stderr mismatch"
        );
    }
}

/// The references that the commands of `check` record in their `InfoTree`s (`findModuleRefs`, with each one's `parentDecl?`), of at
/// least `commands` commands, are those of stock Lean 4.37. `types` is the module `Types`, which `check` can import.
fn references_match_stock(fixture: &'static str, types: &str, check: &str, commands: usize) {
    use std::process::Command;

    let fixture = Project::temporary(fixture);
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");

    let linter_src = r#"import Lean

open Lean Elab Command Server

private def fmtRef (r : Lean.Server.Reference) : String :=
  let s := r.range.start
  let e := r.range.end
  s!"{s.line}:{s.character}-{e.line}:{e.character}@{r.ci.parentDecl?}"

def dumpRefsLinter : Linter where
  run _ := do
    let text ← getFileMap
    let trees := (← getInfoTrees).toArray
    let refs := findModuleRefs text trees (localVars := false)
    let mut parts : Array String := #[]
    for (ident, info) in refs do
      let idStr := match ident with
        | .const m n => s!"const:{m}:{n}"
        | .fvar m id => s!"fvar:{m}:{id}"
      let defStr := match info.definition with
        | some d => fmtRef d
        | none => "none"
      let usesStr := ",".intercalate (info.usages.map fmtRef |>.toList)
      parts := parts.push s!"{idStr}|def={defStr}|uses=[{usesStr}]"
    if !parts.isEmpty then
      logInfo m!"REFS_CMD: {"; ".intercalate parts.toList}"

initialize addLinter dumpRefsLinter
"#;

    let run = |dir: &std::path::Path, bin: &std::path::Path, home: Option<&std::path::Path>| -> String {
        std::fs::create_dir_all(dir).unwrap();
        std::fs::write(dir.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        std::fs::write(
            dir.join("lakefile.toml"),
            "name = \"refs\"\ndefaultTargets = [\"Check\"]\n[[lean_lib]]\nname = \"CheckLinter\"\n[[lean_lib]]\nname = \"Types\"\n[[lean_lib]]\nname = \"Check\"\n",
        ).unwrap();
        std::fs::write(dir.join("CheckLinter.lean"), linter_src).unwrap();
        std::fs::write(dir.join("Types.lean"), types).unwrap();
        std::fs::write(dir.join("Check.lean"), check).unwrap();
        let mut cmd = Command::new(bin);
        cmd.current_dir(dir)
            .args(["build"])
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        if let Some(h) = home {
            cmd.env("HOME", h)
                .env("LEAP_BUILD_CACHE", run_cache())
                .env("LEAP_NATIVE", "off")
                .env("LEAP_BUILD_LANES", "1")
                .env("LEAP_NO_INSTR", "1");
        }
        let out = run_fixture_command(&mut cmd);
        let combined = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "build failed in {}:\n{combined}", dir.display());
        combined
    };

    let extract_refs = |output: &str| -> Vec<String> {
        output
            .lines()
            .filter_map(|line| line.find("REFS_CMD:").map(|i| line[i..].trim().to_string()))
            .collect()
    };

    let stock_out = run(&root.join("stock"), &elan.join("toolchains").join(toolchain).join("bin/lake"), None);
    let leap_out = run(&root.join("leap"), &leap, Some(&leap_home));
    let stock_refs = extract_refs(&stock_out);
    let leap_refs = extract_refs(&leap_out);
    assert!(stock_refs.len() >= commands, "expected >= {commands} REFS_CMD lines from stock:\n{stock_out}");
    assert_eq!(leap_refs, stock_refs, "leap InfoTree references differ from stock Lean 4.37");
}

/// Native `syntax`, `syntax_abbrev`, `macro`, `notation`, `mixfix`, `macro_rules`, `elab`, `let rec`,
/// and `where` commands must produce the same `InfoTree` references (`findModuleRefs`, including
/// `Lean.Parser.Category.*`, parser aliases, `ParserDescr.*` annotations, binder `TermInfo`s, and
/// `parentDecl?` contexts) as stock Lean 4.37.
#[test]
fn syntax_cmds_and_let_rec_info_tree_matches_stock() {
    let check_src = r#"import CheckLinter

def helper (n : Nat) : Nat := n + 1

syntax (name := myStx) "my_stx" ident "," sepBy(term, ",") : term

syntax myAbbrev := term "+" term

syntax term " ▷ " term : term

syntax "opt_stx" optional(term) &"kw" unicode(" ≥ ", " >= ") : term

macro "bump " x:term : term => `(helper $x + 1)

infixl:65 " ⊕ᵢ " => fun a b => helper a + b

notation:60 "⟪" a "⟫" => helper a

macro_rules
  | `(term| $a ▷ $b) => `(helper ($a + $b))

elab "elab_demo " x:term : term => do
  Lean.Elab.Term.elabTerm x none

def useLetRec (n : Nat) : Nat :=
  let rec go (k : Nat) : Nat :=
    match k with
    | 0 => 0
    | k + 1 => go k
  go n

def useWhere (n : Nat) : Nat :=
  addOne n
where
  addOne (k : Nat) : Nat := helper k
"#;
    references_match_stock("syntax_info_tree", "", check_src, 9);
}

/// The editor finds and renames a name also in a pattern, a deriving clause, `open`, `export`, `using` and a quotation's kinds, and a
/// recursive field call `l.size` at `size` alone (#1234).
#[test]
fn names_outside_terms_are_references() {
    let types = r#"inductive T where
  | leaf (n : Nat)
  | node (l r : T)

inductive U where
  | one
  | two (u : U)

class HasOp (α : Type) where
  op : α → α
  other : α

theorem T.recTwo {motive : T → Prop} (leaf : ∀ n, motive (.leaf n)) (node : ∀ l r, motive l → motive r → motive (.node l r)) (t : T) : motive t := by
  induction t with
  | leaf n => exact leaf n
  | node l r hl hr => exact node l r hl hr
"#;
    let check = r#"import CheckLinter
import Types

deriving instance Repr, Inhabited for T, U

def D := Nat

def E (α : Type) := List α

deriving instance Inhabited for D

deriving instance BEq for D, E Nat

namespace T

def size (t : T) : Nat :=
  match t with
  | .leaf _ => 1
  | .node l r => l.size + r.size

def two : T → T → Nat
  | T.leaf n, .leaf m => n + m
  | node l _, .node _ r => two l r
  | _, _ => 0

def isLeaf (t : T) : Bool := t matches .leaf _

def first : T → Nat := fun
  | .leaf n => n
  | .node l _ => first l

end T

def letPattern (u : U × T) : Nat :=
  if let (.two .one, .leaf n) := u then n else 1

section
open T (size)
example := size (.leaf 1)
end

section
open T hiding two first
example := isLeaf (.leaf 1)
end

section
open T renaming size → count, two → pair
example := count (.leaf 1)
end

export HasOp (op)

example (t : T) : t = t := by
  induction t using T.recTwo with
  | leaf n => rfl
  | node l r _ _ => rfl

example (t : T) : t = t := by
  cases t using T.recTwo
  all_goals rfl

example (t : T) : t = t := by
  rcases t with n | ⟨l, r⟩
  · rfl
  · rfl

open Lean Elab Term in
def quoted (x : TSyntax `term) (i : Ident) : TermElabM Syntax := `(fun $i:ident => f $x:term)

open Lean Elab Term in
def quotedPattern : Syntax → TermElabM Syntax
  | `(f $x:ident $y:term) => return y
  | `(tactic| exact $e:term) => return e
  | s => return s
"#;
    references_match_stock("names_outside_terms", types, check, 22);
}

/// Unnamed `syntax`, `declare_syntax_cat`, `macro`, `notation`, `mixfix`, and `elab` commands
/// must emit the same synthetic binder `TermInfo` (expression, syntax kind, span, and canonical
/// flag) on the parser/category declaration as stock Lean 4.37.
#[test]
fn unnamed_syntax_binder_term_info_matches_stock() {
    use std::process::Command;

    let fixture = Project::temporary("unnamed_syntax_binder_info");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");

    let linter_src = r#"import Lean
open Lean Elab Command

initialize addLinter {
  name := `unnamedSyntaxBinderDump
  run := fun _ => do
    let env ← getEnv
    let trees := (← get).infoState.trees
    let hits ← IO.mkRef (#[] : Array String)
    for t in trees do
      t.visitM' (postNode := fun _ _ _ => pure ()) fun _ info _ => do
        match info with
        | .ofTermInfo ti =>
          if ti.isBinder && ti.stx.getKind == `ident then
            if let .const decl _ := ti.expr then
              if let some cinfo := env.find? decl then
                let ty := cinfo.type
                if ty.isConstOf ``Lean.ParserDescr || ty.isConstOf ``Lean.TrailingParserDescr || ty.isConstOf ``Lean.Parser.Category then
                  let head := match ti.stx.getHeadInfo with
                    | .original _ pos _ endPos => s!"orig({pos.byteIdx}..{endPos.byteIdx})"
                    | .synthetic pos endPos canon => s!"synth({pos.byteIdx}..{endPos.byteIdx},canon={canon})"
                    | .none => "none"
                  hits.modify (·.push s!"{decl}:{head}")
        | _ => pure ()
        return true
    let hits ← hits.get
    if !hits.isEmpty then
      logInfo m!"BINDER_INFO:{String.intercalate "," hits.toList}"
}
"#;

    let check_src = r#"import BinderLinter

syntax "u_kw1" : term
namespace ScopedNs
scoped syntax "u_kw2" : term
end ScopedNs
/-- doc -/ syntax "u_kw3" : term
syntax (name := uNamedStx) "u_kw4" : term
declare_syntax_cat uCat1
/-- doc -/ declare_syntax_cat uCat2
macro "u_mac1" : term => `(0)
local macro "u_mac2" : term => `(0)
/-- doc -/ macro "u_mac3" : term => `(0)
notation "u_not1" => 0
/-- doc -/ notation "u_not2" => 0
prefix:100 "u_pfx1" => id
local prefix:100 "u_pfx2" => id
infixl:65 " +++u " => Nat.add
elab "u_elb1" : term => return Lean.mkNatLit 0
/-- doc -/ elab "u_elb2" : term => return Lean.mkNatLit 0

macro "genStx" : command => `(syntax "u_gen_stx" : term)
genStx
macro "genElab" : command => `(elab "u_gen_elab" : $(Lean.mkIdent `term) => return Lean.mkNatLit 0)
genElab
macro "genCat" : command => do
  let id := Lean.mkIdentFrom (← Lean.getRef) `uGenCat
  `(declare_syntax_cat $id)
genCat
macro "genCatNoPos" : command => `(declare_syntax_cat $(Lean.mkIdent `uGenCatNoPos))
genCatNoPos
"#;

    let run = |dir: &std::path::Path, bin: &std::path::Path, home: Option<&std::path::Path>| -> String {
        std::fs::create_dir_all(dir).unwrap();
        std::fs::write(dir.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        std::fs::write(
            dir.join("lakefile.toml"),
            "name = \"ubinder\"\ndefaultTargets = [\"Check\"]\n[[lean_lib]]\nname = \"BinderLinter\"\n[[lean_lib]]\nname = \"Check\"\n",
        ).unwrap();
        std::fs::write(dir.join("BinderLinter.lean"), linter_src).unwrap();
        std::fs::write(dir.join("Check.lean"), check_src).unwrap();
        let mut cmd = Command::new(bin);
        cmd.current_dir(dir)
            .args(["build"])
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        if let Some(h) = home {
            cmd.env("HOME", h)
                .env("LEAP_BUILD_CACHE", run_cache())
                .env("LEAP_NATIVE", "off")
                .env("LEAP_BUILD_LANES", "1")
                .env("LEAP_NO_INSTR", "1");
        }
        let out = run_fixture_command(&mut cmd);
        let combined = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "build failed in {}:\n{combined}", dir.display());
        combined
    };

    let extract = |output: &str| -> Vec<String> {
        output
            .lines()
            .filter_map(|line| line.find("BINDER_INFO:").map(|i| line[i..].trim().to_string()))
            .collect()
    };

    let stock_out = run(&root.join("stock"), &elan.join("toolchains").join(toolchain).join("bin/lake"), None);
    let leap_out = run(&root.join("leap"), &leap, Some(&leap_home));
    let stock_info = extract(&stock_out);
    let leap_info = extract(&leap_out);
    assert_eq!(stock_info.len(), 24, "expected 24 BINDER_INFO lines from stock:\n{stock_out}");
    assert_eq!(leap_info, stock_info, "leap synthetic binder TermInfos differ from stock Lean 4.37");
}

/// `Syntax::synth_info_canonical` must follow `SourceInfo.fromRef (canonical := true)`: canonical on
/// user-written `_ : target` in `cases`/`induction`/`rcases`, and non-canonical when the tactic was
/// generated by a macro.
#[test]
fn synth_info_canonical_matches_stock_in_macro_tactics() {
    use std::process::Command;

    let fixture = Project::temporary("synth_info_canonical");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");

    let linter_src = r#"import Lean
open Lean Elab Command

initialize addLinter {
  name := `synthAnonBinderDump
  run := fun cmdStx => do
    unless cmdStx.getKind == ``Lean.Parser.Command.declaration do return
    let trees := (← get).infoState.trees
    let hits ← IO.mkRef (#[] : Array String)
    for t in trees do
      t.visitM' (postNode := fun _ _ _ => pure ()) fun _ info _ => do
        match info with
        | .ofTermInfo ti =>
          if ti.isBinder && ti.stx.getKind == `ident && ti.expr.isFVar then
            match ti.stx.getHeadInfo with
            | .synthetic pos endPos canon =>
              hits.modify (·.push s!"synth({pos.byteIdx}..{endPos.byteIdx},canon={canon})")
            | _ => pure ()
        | _ => pure ()
        return true
    let hits ← hits.get
    if !hits.isEmpty then
      logInfo m!"SYNTH_BINDERS:{String.intercalate "," hits.toList}"
}
"#;

    let check_src = r#"import BinderLinter
set_option Elab.async false

macro "myCases" t:term : tactic => `(tactic| cases _ : $t)
macro "myInd" t:term : tactic => `(tactic| induction _ : $t)
macro "myRCases" t:term : tactic => `(tactic| rcases _ : $t with _ | _)

theorem directCases (b : Bool) : b = b := by cases _ : b <;> rfl
theorem macroCases (b : Bool) : b = b := by myCases b <;> rfl
theorem directInd (b : Bool) : b = b := by induction _ : b <;> rfl
theorem macroInd (b : Bool) : b = b := by myInd b <;> rfl
theorem directRCases (b : Bool) : b = b := by rcases _ : b with _ | _ <;> rfl
theorem macroRCases (b : Bool) : b = b := by myRCases b <;> rfl
"#;

    let run = |dir: &std::path::Path, bin: &std::path::Path, home: Option<&std::path::Path>| -> String {
        std::fs::create_dir_all(dir).unwrap();
        std::fs::write(dir.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        std::fs::write(
            dir.join("lakefile.toml"),
            "name = \"synthcanon\"\ndefaultTargets = [\"Check\"]\n[[lean_lib]]\nname = \"BinderLinter\"\n[[lean_lib]]\nname = \"Check\"\n",
        ).unwrap();
        std::fs::write(dir.join("BinderLinter.lean"), linter_src).unwrap();
        std::fs::write(dir.join("Check.lean"), check_src).unwrap();
        let mut cmd = Command::new(bin);
        cmd.current_dir(dir)
            .args(["build"])
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        if let Some(h) = home {
            cmd.env("HOME", h)
                .env("LEAP_BUILD_CACHE", run_cache())
                .env("LEAP_NATIVE", "off")
                .env("LEAP_BUILD_LANES", "1")
                .env("LEAP_NO_INSTR", "1");
        }
        let out = run_fixture_command(&mut cmd);
        let combined = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "build failed in {}:\n{combined}", dir.display());
        combined
    };

    let extract = |output: &str| -> Vec<String> {
        output
            .lines()
            .filter_map(|line| line.find("SYNTH_BINDERS:").map(|i| line[i..].trim().to_string()))
            .collect()
    };

    let stock_out = run(&root.join("stock"), &elan.join("toolchains").join(toolchain).join("bin/lake"), None);
    let leap_out = run(&root.join("leap"), &leap, Some(&leap_home));
    let stock_binders = extract(&stock_out);
    let leap_binders = extract(&leap_out);
    assert!(stock_binders.len() >= 6, "expected >= 6 SYNTH_BINDERS lines from stock:\n{stock_out}");
    assert_eq!(leap_binders, stock_binders, "leap synthetic binder infos differ from stock Lean 4.37");
}

/// Re-registering an imported namespace via Lean `addDecl` / `registerNamespace` must emit a
/// `namespace` record whenever the import was private (private `import` in a `module` file, or any
/// import in a non-`module` file) and omit it when already publicly imported, matching stock's
/// `namespacesExt` export (`SMap.map₂`).
#[test]
fn reregistered_imported_namespaces_exported_match_stock() {
    use std::process::Command;

    let fixture = Project::temporary("reregistered_imported_namespaces");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");

    let lakefile = r#"name = "nsre"
defaultTargets = ["Check", "CheckMod"]

[[lean_lib]]
name = "Base"
[[lean_lib]]
name = "ModPriv"
[[lean_lib]]
name = "ModPub"
[[lean_lib]]
name = "NonMod"
[[lean_lib]]
name = "CheckMod"
[[lean_lib]]
name = "Check"
"#;

    let base_src = r#"module
namespace PrivNs
public def x : Nat := 0
end PrivNs
namespace UntouchedPrivNs
public def u : Nat := 0
end UntouchedPrivNs
namespace PubNs
public def y : Nat := 0
end PubNs
namespace PlainNs
public def z : Nat := 0
end PlainNs
namespace Deep.Inner
public def w : Nat := 0
end Deep.Inner
"#;

    let mod_priv_src = r#"module
import Base
meta import Lean

open Lean in
run_meta do
  addDecl (.thmDecl {
    name := `PrivNs.Sub.bar
    levelParams := []
    type := mkConst ``True
    value := mkConst ``True.intro
  })
  addDecl (.thmDecl {
    name := `Deep.Inner.Sub.v
    levelParams := []
    type := mkConst ``True
    value := mkConst ``True.intro
  })
"#;

    let mod_pub_src = r#"module
public import Base
meta import Lean

open Lean in
run_meta do
  addDecl (.thmDecl {
    name := `PubNs.Sub.baz
    levelParams := []
    type := mkConst ``True
    value := mkConst ``True.intro
  })
"#;

    let non_mod_src = r#"import Base
import Lean

open Lean in
run_meta do
  addDecl (.thmDecl {
    name := `PlainNs.Sub.qux
    levelParams := []
    type := mkConst ``True
    value := mkConst ``True.intro
  })
  addDecl (.thmDecl {
    name := `Deep.Inner.Sub2.u
    levelParams := []
    type := mkConst ``True
    value := mkConst ``True.intro
  })
"#;

    let check_mod_src = r#"module
public import ModPriv
meta import Lean

open PrivNs in
#check Sub.bar

open Deep.Inner in
#check Sub.v

open Lean in
run_cmd do
  let env ← getEnv
  if env.isNamespace `UntouchedPrivNs then
    throwError "UntouchedPrivNs should not be exported by ModPriv"
"#;

    let check_src = r#"import ModPriv
import ModPub
import NonMod
import Lean

open PlainNs in
#check Sub.qux

open Deep.Inner in
#check Sub2.u

open Lean in
unsafe def dumpNs (env : Environment) (modName : Name) : IO String := do
  let some idx := env.getModuleIdx? modName | throw <| IO.userError s!"missing {modName}"
  let some ext := (← persistentEnvExtensionsRef.get).find? (·.name.toString == "_private.Lean.Namespace.0.Lean.namespacesExt")
    | throw <| IO.userError "missing namespacesExt"
  let entries : Array Name := unsafeCast (ext.getModuleEntries env idx)
  return s!"NS_EXPORT:{modName}:{entries}"

open Lean in
run_cmd do
  let env ← getEnv
  for m in #[`ModPriv, `ModPub, `NonMod] do
    logInfo (← unsafe dumpNs env m)
"#;

    let run = |dir: &std::path::Path, bin: &std::path::Path, home: Option<&std::path::Path>, lanes: Option<&str>| -> Vec<String> {
        std::fs::create_dir_all(dir).unwrap();
        std::fs::write(dir.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        std::fs::write(dir.join("lakefile.toml"), lakefile).unwrap();
        std::fs::write(dir.join("Base.lean"), base_src).unwrap();
        std::fs::write(dir.join("ModPriv.lean"), mod_priv_src).unwrap();
        std::fs::write(dir.join("ModPub.lean"), mod_pub_src).unwrap();
        std::fs::write(dir.join("NonMod.lean"), non_mod_src).unwrap();
        std::fs::write(dir.join("CheckMod.lean"), check_mod_src).unwrap();
        std::fs::write(dir.join("Check.lean"), check_src).unwrap();
        let mut cmd = Command::new(bin);
        cmd.current_dir(dir)
            .args(["build"])
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        if let Some(h) = home {
            let cache_dir = dir.join(".leap-cache");
            cmd.env("HOME", h)
                .env("LEAP_BUILD_CACHE", &cache_dir)
                .env("LEAP_NATIVE", "off")
                .env("LEAP_NO_INSTR", "1");
        }
        if let Some(l) = lanes {
            cmd.env("LEAP_BUILD_LANES", l);
        }
        let out = run_fixture_command(&mut cmd);
        let combined = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "build failed in {}:\n{combined}", dir.display());
        combined
            .lines()
            .filter_map(|line| line.find("NS_EXPORT:").map(|i| line[i..].trim().to_string()))
            .collect()
    };

    let stock_ns = run(&root.join("stock"), &elan.join("toolchains").join(toolchain).join("bin/lake"), None, None);
    let leap1_ns = run(&root.join("leap1"), &leap, Some(&leap_home), Some("1"));
    let leap2_ns = run(&root.join("leap2"), &leap, Some(&leap_home), Some("2"));
    assert_eq!(stock_ns.len(), 3, "expected 3 NS_EXPORT lines from stock: {stock_ns:?}");
    assert!(
        stock_ns[0].contains("PrivNs") && stock_ns[0].contains("Deep.Inner") && stock_ns[0].contains("Deep"),
        "unexpected stock ModPriv exports: {:?}", stock_ns[0],
    );
    assert!(
        stock_ns[1].contains("PubNs.Sub") && !stock_ns[1].contains("[PubNs,") && !stock_ns[1].contains(" PubNs,") && !stock_ns[1].contains(" PubNs]"),
        "unexpected stock ModPub exports: {:?}", stock_ns[1],
    );
    assert!(
        stock_ns[2].contains("PlainNs") && stock_ns[2].contains("Deep.Inner") && stock_ns[2].contains("Deep"),
        "unexpected stock NonMod exports: {:?}", stock_ns[2],
    );
    assert_eq!(leap1_ns, stock_ns, "leap (-j 1) exported namespaces differ from stock Lean 4.37");
    assert_eq!(leap2_ns, stock_ns, "leap (-j 2) exported namespaces differ from stock Lean 4.37");
}

/// Imported non-core tactic macros (including scoped `macro_rules` on `get_elem_tactic`,
/// `get_elem_tactic_extensible`, `trivial`, `conv` tactics, and sub-tactics such as `assumption`)
/// must run ahead of native fast paths and fall back to core handlers when they decline,
/// matching stock Lean in both single-lane and multi-lane builds.
#[test]
fn imported_scoped_tactic_macros_match_stock() {
    let fixture = Project::temporary("imported_tactic_macros");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");

    let rule_src = r#"module

public import Lean

namespace Extra

scoped macro_rules
  | `(tactic| get_elem_tactic) => `(tactic| grind)

end Extra

namespace ExtRule

scoped macro_rules
  | `(tactic| get_elem_tactic_extensible) => `(tactic| grind)

end ExtRule

namespace TrivRule

scoped macro_rules
  | `(tactic| trivial) => `(tactic| grind)

end TrivRule

namespace ConvRule

scoped macro_rules
  | `(conv| skip) => `(conv| rw [Nat.add_zero])

end ConvRule

namespace SubRule

scoped macro_rules
  | `(tactic| assumption) => `(tactic| grind)

end SubRule

namespace FallbackRule

scoped macro_rules
  | `(tactic| get_elem_tactic) => Lean.Macro.throwUnsupported

end FallbackRule
"#;

    let main_src = r#"module

public import Repro.Rule

-- Without opening `Extra`, default `get_elem_tactic` cannot discharge `x.toNat < 256`.
/--
error: failed to prove index is valid, possible solutions:
  - Use `have`-expressions to prove the index is valid
  - Use `a[i]!` notation instead, runtime check is performed, and 'Panic' error message is produced if index is not valid
  - Use `a[i]?` notation instead, result is an `Option` type
  - Use `a[i]'h` notation instead, where `h` is a proof that index is valid
a : Vector Nat 256
x : UInt8
⊢ x.toNat < 256
-/
#guard_msgs in
public def getByteWithoutScope (a : Vector Nat 256) (x : UInt8) : Nat :=
  a[x.toNat]

-- Exact #799 repro: imported scoped `macro_rules` on `get_elem_tactic`.
section
open scoped Extra
public def getByte (a : Vector Nat 256) (x : UInt8) : Nat :=
  a[x.toNat]
end

-- Imported scoped `macro_rules` on `get_elem_tactic_extensible`.
section
open scoped ExtRule
public def getByteExt (a : Vector Nat 256) (x : UInt8) : Nat :=
  a[x.toNat]
end

-- Imported scoped `macro_rules` on `trivial` (direct and via `exists`).
section
open scoped TrivRule
theorem trivDirect (x : UInt8) : x.toNat < 256 := by
  trivial

theorem trivViaExists (x : UInt8) : ∃ n : Nat, x.toNat < n + 256 := by
  exists 0
end

-- Imported scoped `macro_rules` overriding a native `conv` tactic (`skip`).
section
open scoped ConvRule
theorem convOverride (n : Nat) : n + 0 = n := by
  conv =>
    lhs
    skip
end

-- Module-local `macro_rules` overriding a natively handled `conv` tactic (`skip`).
section
local macro_rules
  | `(conv| skip) => `(conv| rw [Nat.add_zero])

theorem localConvOverride (n : Nat) : n + 0 = n := by
  conv =>
    lhs
    skip
end

-- Imported scoped `macro_rules` on a sub-tactic (`assumption`) reached inside `trivial` and `get_elem_tactic`.
section
open scoped SubRule
theorem subViaTrivial (x : UInt8) : x.toNat < 256 := by
  trivial

public def subViaGetElem (a : Vector Nat 256) (x : UInt8) : Nat :=
  a[x.toNat]
end

-- Imported scoped `macro_rules` that declines (`throwUnsupported`) must fall back to core `get_elem_tactic`.
section
open scoped FallbackRule
public def fallbackOk (a : Vector Nat 256) : Nat :=
  a[0]
end

-- Cache invalidation across local `macro_rules` added mid-file and popped by `end`.
theorem beforeLocalTriv : True := by
  trivial

section
local macro_rules
  | `(tactic| trivial) => `(tactic| grind)

theorem insideLocalTriv (x : UInt8) : x.toNat < 256 := by
  trivial
end

/-- error: No goals to be solved -/
#guard_msgs in
theorem afterLocalTrivPopped (x : UInt8) : True := by
  trivial
  trivial

/--
error: Tactic `assumption` failed

x : UInt8
⊢ x.toNat < 256
-/
#guard_msgs in
theorem afterLocalTrivGone (x : UInt8) : x.toNat < 256 := by
  trivial
"#;

    let run = |dir: &std::path::Path, bin: &std::path::Path, home: Option<&std::path::Path>, lanes: Option<&str>| -> String {
        std::fs::create_dir_all(dir.join("Repro")).unwrap();
        std::fs::write(dir.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        std::fs::write(
            dir.join("lakefile.toml"),
            "name = \"repro\"\ndefaultTargets = [\"Repro\"]\n[[lean_lib]]\nname = \"Repro\"\n",
        ).unwrap();
        std::fs::write(dir.join("Repro/Rule.lean"), rule_src).unwrap();
        std::fs::write(dir.join("Repro.lean"), main_src).unwrap();
        let mut cmd = Command::new(bin);
        cmd.current_dir(dir)
            .args(["build"])
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        if let Some(h) = home {
            cmd.env("HOME", h)
                .env("LEAP_BUILD_CACHE", run_cache())
                .env("LEAP_NATIVE", "off")
                .env("LEAP_BUILD_LANES", lanes.unwrap_or("1"))
                .env("LEAP_NO_INSTR", "1");
        }
        let out = run_fixture_command(&mut cmd);
        let combined = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "build failed in {}:\n{combined}", dir.display());
        combined
    };

    let stock_out = run(&root.join("stock"), &elan.join("toolchains").join(toolchain).join("bin/lake"), None, None);
    let leap_j1 = run(&root.join("leap-j1"), &leap, Some(&leap_home), Some("1"));
    let leap_j2 = run(&root.join("leap-j2"), &leap, Some(&leap_home), Some("2"));
    let stock_msgs = extract_lean_build_messages(&stock_out);
    assert_eq!(extract_lean_build_messages(&leap_j1), stock_msgs, "leap (-j 1) diagnostics differ from stock Lean");
    assert_eq!(extract_lean_build_messages(&leap_j2), stock_msgs, "leap (-j 2) diagnostics differ from stock Lean");
}

/// Extract Lean diagnostic lines (`info:`, `warning:`, `error:` and their bodies) from a `lake build`
/// or `leap build` log, ignoring build progress lines.
fn extract_lean_build_messages(combined: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut in_msg = false;
    for raw in combined.lines() {
        let line = raw.trim_start_matches('\r');
        let is_progress = line.starts_with('✔')
            || line.starts_with('⚠')
            || line.starts_with('✖')
            || line.starts_with("Building ")
            || line.starts_with("Built ")
            || line.starts_with("Build completed")
            || line.starts_with("Preparing ")
            || line.starts_with("Resolving ")
            || line.starts_with("Loading ")
            || line.starts_with("Reusing ")
            || line.starts_with("Converting ")
            || line.contains("modules from stock .olean files");
        if is_progress {
            in_msg = false;
            continue;
        }
        if line.starts_with("info: repro:") || line.starts_with("info: toolchain not updated") {
            in_msg = false;
            continue;
        }
        if line.starts_with("info:") || line.starts_with("warning:") || line.starts_with("error:") {
            in_msg = true;
            out.push(line.to_string());
        } else if in_msg {
            if line.is_empty() {
                in_msg = false;
            } else {
                out.push(line.to_string());
            }
        }
    }
    out
}

/// Imported and module-local non-core tactic and `conv` elaborators (`elab_rules : tactic`) must run
/// ahead of native fast paths (including nested sub-tactics and `calc` delegating to
/// `Lean.Elab.Tactic.evalCalc`), fall back to core when declining, and invalidate caches on local
/// scope exit, matching stock Lean in single-lane and multi-lane builds.
#[test]
fn imported_custom_tactic_elabs_match_stock() {
    let fixture = Project::temporary("imported_tactic_elabs");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");

    let rule_src = r#"import Lean

namespace ElabRule
scoped elab_rules : tactic
  | `(tactic| assumption) => do
      Lean.Elab.Tactic.evalTactic (← `(tactic| grind))
end ElabRule

namespace ConvElabRule
scoped elab_rules : tactic
  | `(conv| skip) => do
      Lean.Elab.Tactic.evalTactic (← `(conv| rw [Nat.add_zero]))
end ConvElabRule

namespace CalcWrapRule
scoped elab_rules : tactic
  | `(tactic| calc $_:calcSteps) => do
      Lean.logInfo m!"CALC_WRAP_HIT"
      Lean.Elab.Tactic.evalCalc (← Lean.getRef)
end CalcWrapRule

namespace FallbackElabRule
scoped elab_rules : tactic
  | `(tactic| assumption) => Lean.Elab.throwUnsupportedSyntax
end FallbackElabRule
"#;

    let main_src = r#"import Repro.Rule

-- Imported scoped `elab_rules : tactic` overriding `assumption` directly and via `trivial` / `get_elem_tactic`.
section
open scoped ElabRule

theorem directAssumption (x : UInt8) : x.toNat < 256 := by
  assumption

theorem subViaTrivial (x : UInt8) : x.toNat < 256 := by
  trivial

def subViaGetElem (a : Vector Nat 256) (x : UInt8) : Nat :=
  a[x.toNat]
end

-- Imported scoped `elab_rules : tactic` overriding `conv` (`skip`).
section
open scoped ConvElabRule

theorem convElabOverride (n : Nat) : n + 0 = n := by
  conv =>
    lhs
    skip
end

-- Imported scoped `elab_rules : tactic` wrapping `calc` and delegating to `Lean.Elab.Tactic.evalCalc`.
section
open scoped CalcWrapRule

/-- info: CALC_WRAP_HIT -/
#guard_msgs in
theorem calcWrapDirect (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := by
  calc a = b := h1
       _ = c := h2

/-- info: CALC_WRAP_HIT -/
#guard_msgs in
theorem calcWrapExtend (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := by
  (calc a = b := h1)
  exact h2

-- The `calcSteps` `TacticInfo` recorded through `evalCalc` must name the wrapper's elaborator,
-- matching stock `mkTacticInfo` (`Tactic.Context.elaborator`).
open Lean Elab Command in
elab "check_calc_steps_elab " cmd:command : command => do
  let trees ← withEnableInfoTree true do
    let saved ← getInfoTrees
    modifyInfoState fun s => { s with trees := {} }
    elabCommand cmd
    let made ← getInfoTrees
    modifyInfoState fun s => { s with trees := saved ++ made }
    pure made
  let mut elabs : Array Name := #[]
  for t in trees do
    elabs := t.foldInfo (init := elabs) fun _ i acc =>
      match i with
      | .ofTacticInfo ti =>
        if ti.stx.getKind == ``Lean.calcSteps then acc.push ti.elaborator else acc
      | _ => acc
  logInfo m!"CALC_STEPS_ELAB:{elabs}"

set_option Elab.async false in
check_calc_steps_elab
theorem calcWrapInfo (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := by
  calc a = b := h1
       _ = c := h2

-- Calling `evalCalc` on non-calc syntax must still throw `unsupportedSyntax`.
elab "try_bad_eval_calc" : tactic => do
  try
    Lean.Elab.Tactic.evalCalc (← `(tactic| skip))
    Lean.throwError "expected unsupportedSyntax"
  catch
    | .internal id _ =>
      if id != Lean.Elab.unsupportedSyntaxExceptionId then
        Lean.throwError "unexpected internal exception"
      Lean.Elab.Tactic.evalTactic (← `(tactic| rfl))
    | e => throw e

theorem calcBadSyntaxThrowsUnsupported (n : Nat) : n = n := by
  try_bad_eval_calc
end

-- Declining `elab_rules : tactic` (`throwUnsupportedSyntax`) falls back to core `assumption`.
section
open scoped FallbackElabRule

theorem fallbackAssumption (h : True) : True := by
  assumption
end

-- Cache invalidation across local `elab_rules : tactic` added mid-file and popped by `end`.
theorem beforeLocalElab (h : True) : True := by
  assumption

section
local elab_rules : tactic
  | `(tactic| assumption) => do
      Lean.Elab.Tactic.evalTactic (← `(tactic| grind))

theorem insideLocalElab (x : UInt8) : x.toNat < 256 := by
  assumption
end

/--
error: Tactic `assumption` failed

x : UInt8
⊢ x.toNat < 256
-/
#guard_msgs in
theorem afterLocalElabGone (x : UInt8) : x.toNat < 256 := by
  assumption
"#;

    let run = |dir: &std::path::Path, bin: &std::path::Path, home: Option<&std::path::Path>, lanes: Option<&str>| -> String {
        std::fs::create_dir_all(dir.join("Repro")).unwrap();
        std::fs::write(dir.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        std::fs::write(
            dir.join("lakefile.toml"),
            "name = \"repro\"\ndefaultTargets = [\"Repro\"]\n[[lean_lib]]\nname = \"Repro\"\n",
        ).unwrap();
        std::fs::write(dir.join("Repro/Rule.lean"), rule_src).unwrap();
        std::fs::write(dir.join("Repro.lean"), main_src).unwrap();
        let mut cmd = Command::new(bin);
        cmd.current_dir(dir)
            .args(["build"])
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        if let Some(h) = home {
            cmd.env("HOME", h)
                .env("LEAP_BUILD_CACHE", run_cache())
                .env("LEAP_NATIVE", "off")
                .env("LEAP_BUILD_LANES", lanes.unwrap_or("1"))
                .env("LEAP_NO_INSTR", "1");
        }
        let out = run_fixture_command(&mut cmd);
        let combined = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "build failed in {}:\n{combined}", dir.display());
        combined
    };

    let stock_out = run(&root.join("stock"), &elan.join("toolchains").join(toolchain).join("bin/lake"), None, None);
    let leap_j1 = run(&root.join("leap-j1"), &leap, Some(&leap_home), Some("1"));
    let leap_j2 = run(&root.join("leap-j2"), &leap, Some(&leap_home), Some("2"));
    let stock_msgs = extract_lean_build_messages(&stock_out);
    assert!(
        stock_msgs.iter().any(|l| l.contains("CALC_STEPS_ELAB:") && l.contains("CalcWrapRule")),
        "expected stock CALC_STEPS_ELAB to record CalcWrapRule's elaborator: {stock_msgs:?}\nraw:\n{stock_out}",
    );
    assert_eq!(extract_lean_build_messages(&leap_j1), stock_msgs, "leap (-j 1) diagnostics differ from stock Lean");
    assert_eq!(extract_lean_build_messages(&leap_j2), stock_msgs, "leap (-j 2) diagnostics differ from stock Lean");
}

/// Namespaces registered by auxiliary declarations created inside a native realization (such as a
/// matcher splitter's `_sparseCasesOn` triggered by `simp only [Earlier]` inside a non-async
/// `instance`) must stay local to that realization: they must neither leak into `Core.State.env`
/// and get exported as module `namespace` records nor suppress a later genuine `namespace` command
/// of the same name in the same file.
#[test]
fn native_realization_namespaces_stay_local_and_match_stock() {
    let fixture = Project::temporary("native-realize-ns");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_TOOLCHAIN").replace('/', "--").replace(':', "---");

    let lakefile = r#"name = "nsrealize"
defaultTargets = ["Check"]

[[lean_lib]]
name = "Base"
[[lean_lib]]
name = "Use"
[[lean_lib]]
name = "UseAndDecl"
[[lean_lib]]
name = "Check"
"#;

    let base_src = r#"namespace Demo.Levels

inductive Node where
  | zero
  | param (p : Nat)
  | succ (a : Nat)
  | max (a b : Nat)
  | imax (a b : Nat)

def Earlier (node : Node) (i : Nat) : Prop :=
  match node with
  | .succ a => a < i
  | .max a b | .imax a b => a < i ∧ b < i
  | _ => True

def Earlier2 (node : Node) (i : Nat) : Prop :=
  match node with
  | .succ a => a < i
  | .max a b | .imax a b => a < i ∧ b < i
  | _ => True

end Demo.Levels
"#;

    let use_src = r#"import Base

namespace Demo.Levels

instance (node : Node) (i : Nat) : Decidable (Earlier node i) := by
  cases node <;> simp only [Earlier] <;> infer_instance

end Demo.Levels
"#;

    let use_and_decl_src = r#"import Base

namespace Demo.Levels

instance (node : Node) (i : Nat) : Decidable (Earlier2 node i) := by
  cases node <;> simp only [Earlier2] <;> infer_instance

namespace Earlier2
def marker : Nat := 1
end Earlier2

end Demo.Levels
"#;

    let check_src = r#"import Use
import UseAndDecl
import Lean

open Lean in
unsafe def dumpNs (env : Environment) (modName : Name) : IO String := do
  let some idx := env.getModuleIdx? modName | throw <| IO.userError s!"missing {modName}"
  let some ext := (← persistentEnvExtensionsRef.get).find? (·.name.toString == "_private.Lean.Namespace.0.Lean.namespacesExt")
    | throw <| IO.userError "missing namespacesExt"
  let entries : Array Name := unsafeCast (ext.getModuleEntries env idx)
  return s!"NS_EXPORT:{modName}:{entries}"

open Lean in
run_cmd do
  let env ← getEnv
  for m in #[`Use, `UseAndDecl] do
    logInfo (← unsafe dumpNs env m)
"#;

    let run = |dir: &std::path::Path, bin: &std::path::Path, home: Option<&std::path::Path>, lanes: Option<&str>| -> Vec<String> {
        std::fs::create_dir_all(dir).unwrap();
        std::fs::write(dir.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        std::fs::write(dir.join("lakefile.toml"), lakefile).unwrap();
        std::fs::write(dir.join("Base.lean"), base_src).unwrap();
        std::fs::write(dir.join("Use.lean"), use_src).unwrap();
        std::fs::write(dir.join("UseAndDecl.lean"), use_and_decl_src).unwrap();
        std::fs::write(dir.join("Check.lean"), check_src).unwrap();
        let mut cmd = Command::new(bin);
        cmd.current_dir(dir)
            .args(["build"])
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        if let Some(h) = home {
            let cache_dir = dir.join(".leap-cache");
            cmd.env("HOME", h)
                .env("LEAP_BUILD_CACHE", &cache_dir)
                .env("LEAP_NATIVE", "off")
                .env("LEAP_NO_INSTR", "1");
        }
        if let Some(l) = lanes {
            cmd.env("LEAP_BUILD_LANES", l);
        }
        let out = run_fixture_command(&mut cmd);
        let combined = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "build failed in {}:\n{combined}", dir.display());
        combined
            .lines()
            .filter_map(|line| line.find("NS_EXPORT:").map(|i| line[i..].trim().to_string()))
            .collect()
    };

    let stock_ns = run(&root.join("stock"), &elan.join("toolchains").join(toolchain).join("bin/lake"), None, None);
    let leap1_ns = run(&root.join("leap1"), &leap, Some(&leap_home), Some("1"));
    let leap2_ns = run(&root.join("leap2"), &leap, Some(&leap_home), Some("2"));
    assert_eq!(stock_ns.len(), 2, "expected 2 NS_EXPORT lines from stock: {stock_ns:?}");
    assert!(
        !stock_ns[0].contains("Earlier"),
        "stock Use should not export Demo.Levels.Earlier: {:?}", stock_ns[0],
    );
    assert!(
        stock_ns[1].contains("Demo.Levels.Earlier2") && !stock_ns[1].contains("Earlier2.match_1"),
        "stock UseAndDecl should export Demo.Levels.Earlier2 only: {:?}", stock_ns[1],
    );
    assert_eq!(leap1_ns, stock_ns, "leap (-j 1) exported namespaces differ from stock Lean 4.37");
    assert_eq!(leap2_ns, stock_ns, "leap (-j 2) exported namespaces differ from stock Lean 4.37");
}

#[test]
fn metadata_driven_local_and_replay_extensions_match_stock() {
    let fixture = Project::temporary("metadata_local_replay_exts");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");

    let helper_src = r#"import Lean
open Lean

initialize localCounterExt : EnvExtension Nat ←
  registerEnvExtension (pure 0) (asyncMode := .local)
"#;

    let base_src = r#"import Lean
import ExtHelper
open Lean Meta Elab Command Tactic

theorem nonRealizedThm : True := trivial

-- 1. `eqnOptionsExt` (`asyncMode := .local`, persistent) and `localCounterExt` (`asyncMode := .local`,
--    plain non-persistent registered in an imported helper module) inside a forked async proof branch.
elab "tactic_write_eqn_opts" : tactic => do
  let opts : Array (Name × DataValue) := #[(`backward.eqns.nonrecursive, .ofBool true)]
  modifyEnv fun env =>
    let env := Lean.Meta.eqnOptionsExt.insert env `branchEqnKey opts
    localCounterExt.setState env 42
  let env ← getEnv
  let seen := (Lean.Meta.eqnOptionsExt.find? (asyncMode := .local) env `branchEqnKey).isSome
  let cnt := localCounterExt.getState (asyncMode := .local) env
  logInfo m!"CHECK:BRANCH_EQN_IN={seen},{cnt}"

set_option Elab.async true in
theorem branchEqnThm : True := by
  tactic_write_eqn_opts
  trivial

run_cmd do
  let env ← getEnv
  let seen := (Lean.Meta.eqnOptionsExt.find? (asyncMode := .local) env `branchEqnKey).isSome
  let cnt := localCounterExt.getState (asyncMode := .local) env
  logInfo m!"CHECK:BRANCH_EQN_NEXT={seen},{cnt}"

-- 2. `eqnOptionsExt` (`.local` + `replay?`), `localCounterExt` (plain `.local`),
--    `extraModUses` (`.sync` + filtering `replay?`), and `defeqAttr` (`.async .mainEnv` + `replay?`
--    keyed by `newConsts`) inside `realizeConst`.
def realTarget : Nat := 1

run_cmd liftTermElabM do
  enableRealizationsForConst ``realTarget
  let doRealize : MetaM Unit :=
    realizeConst ``realTarget `realTarget.aux do
      addDecl <| Declaration.thmDecl {
        name := `realTarget.aux
        levelParams := []
        type := mkConst ``True
        value := mkConst ``True.intro
      }
      let opts : Array (Name × DataValue) := #[(`backward.eqns.nonrecursive, .ofBool true)]
      modifyEnv fun env =>
        let env := Lean.Meta.eqnOptionsExt.insert env `realTarget.aux opts
        let env := Lean.Meta.eqnOptionsExt.insert env `realEqnKey opts
        localCounterExt.setState env 99
      Lean.recordExtraModUse `Init.Core false
      Lean.defeqAttr.setTag `realTarget.aux
      Lean.defeqAttr.setTag ``nonRealizedThm
      let env ← getEnv
      let inSelf := (Lean.Meta.eqnOptionsExt.find? (asyncMode := .local) env `realTarget.aux).isSome
      let inKey := (Lean.Meta.eqnOptionsExt.find? (asyncMode := .local) env `realEqnKey).isSome
      let inCnt := localCounterExt.getState (asyncMode := .local) env
      let inDefeqSelf := Lean.defeqAttr.hasTag env `realTarget.aux
      let inDefeqOther := Lean.defeqAttr.hasTag env ``nonRealizedThm
      logInfo m!"CHECK:REAL_IN={inSelf},{inKey},{inCnt},{inDefeqSelf},{inDefeqOther}"
  doRealize
  let env ← getEnv
  let afterSelf := (Lean.Meta.eqnOptionsExt.find? (asyncMode := .local) env `realTarget.aux).isSome
  let afterKey := (Lean.Meta.eqnOptionsExt.find? (asyncMode := .local) env `realEqnKey).isSome
  let afterCnt := localCounterExt.getState (asyncMode := .local) env
  let afterDefeqSelf := Lean.defeqAttr.hasTag env `realTarget.aux
  let afterDefeqOther := Lean.defeqAttr.hasTag env ``nonRealizedThm
  logInfo m!"CHECK:REAL_AFTER={afterSelf},{afterKey},{afterCnt},{afterDefeqSelf},{afterDefeqOther}"
  -- Second call exercises memoized replay.
  doRealize
  let env2 ← getEnv
  let memoSelf := (Lean.Meta.eqnOptionsExt.find? (asyncMode := .local) env2 `realTarget.aux).isSome
  let memoKey := (Lean.Meta.eqnOptionsExt.find? (asyncMode := .local) env2 `realEqnKey).isSome
  let memoCnt := localCounterExt.getState (asyncMode := .local) env2
  let memoDefeqSelf := Lean.defeqAttr.hasTag env2 `realTarget.aux
  let memoDefeqOther := Lean.defeqAttr.hasTag env2 ``nonRealizedThm
  logInfo m!"CHECK:REAL_MEMO={memoSelf},{memoKey},{memoCnt},{memoDefeqSelf},{memoDefeqOther}"

run_cmd do
  let env ← getEnv
  let nextSelf := (Lean.Meta.eqnOptionsExt.find? (asyncMode := .local) env `realTarget.aux).isSome
  let nextKey := (Lean.Meta.eqnOptionsExt.find? (asyncMode := .local) env `realEqnKey).isSome
  let nextCnt := localCounterExt.getState (asyncMode := .local) env
  let nextDefeqSelf := Lean.defeqAttr.hasTag env `realTarget.aux
  let nextDefeqOther := Lean.defeqAttr.hasTag env ``nonRealizedThm
  logInfo m!"CHECK:REAL_NEXT={nextSelf},{nextKey},{nextCnt},{nextDefeqSelf},{nextDefeqOther}"

-- 3. `matchEqnsExt` (`.local`, read via `.async .asyncEnv` on realized matcher equations).
def matchTarget (n : Nat) : Nat :=
  match n with
  | 0 => 1
  | _ + 1 => 2

run_cmd liftTermElabM do
  let eqs1 ← Lean.Meta.Match.getEquationsFor ``matchTarget.match_1
  let eqs2 ← Lean.Meta.Match.getEquationsFor ``matchTarget.match_1
  logInfo m!"CHECK:MATCH_EQNS={eqs1.eqnNames.size},{eqs2.eqnNames.size}"

-- 4. Nested realization: `realizeConst` inside `realizeConst`, with a `defeqAttr` tag on the
--    inner realized constant read from the outermost caller, memoized call, next command, and importer.
def innerTarget : Nat := 2
def outerTarget : Nat := 1

run_cmd liftTermElabM do
  enableRealizationsForConst ``innerTarget
  enableRealizationsForConst ``outerTarget
  let doOuter : MetaM Unit :=
    realizeConst ``outerTarget `outerTarget.aux do
      realizeConst ``innerTarget `innerTarget.aux do
        addDecl <| Declaration.thmDecl {
          name := `innerTarget.aux
          levelParams := []
          type := mkConst ``True
          value := mkConst ``True.intro
        }
        Lean.defeqAttr.setTag `innerTarget.aux
        Lean.defeqAttr.setTag ``nonRealizedThm
      addDecl <| Declaration.thmDecl {
        name := `outerTarget.aux
        levelParams := []
        type := mkConst ``True
        value := mkConst ``True.intro
      }
      let env ← getEnv
      logInfo m!"CHECK:NESTED_IN={Lean.defeqAttr.hasTag env `innerTarget.aux},{Lean.defeqAttr.hasTag env ``nonRealizedThm}"
  doOuter
  let env ← getEnv
  logInfo m!"CHECK:NESTED_AFTER={Lean.defeqAttr.hasTag env `innerTarget.aux},{Lean.defeqAttr.hasTag env ``nonRealizedThm}"
  doOuter
  let env2 ← getEnv
  logInfo m!"CHECK:NESTED_MEMO={Lean.defeqAttr.hasTag env2 `innerTarget.aux},{Lean.defeqAttr.hasTag env2 ``nonRealizedThm}"

run_cmd do
  let env ← getEnv
  logInfo m!"CHECK:NESTED_NEXT={Lean.defeqAttr.hasTag env `innerTarget.aux},{Lean.defeqAttr.hasTag env ``nonRealizedThm}"
"#;

    let consumer_src = r#"import Lean
import Base
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let b := (Lean.Meta.eqnOptionsExt.find? (asyncMode := .local) env `branchEqnKey).isSome
  let r1 := (Lean.Meta.eqnOptionsExt.find? (asyncMode := .local) env `realTarget.aux).isSome
  let r2 := (Lean.Meta.eqnOptionsExt.find? (asyncMode := .local) env `realEqnKey).isSome
  let cnt := localCounterExt.getState (asyncMode := .local) env
  let d := Lean.defeqAttr.hasTag env ``nonRealizedThm
  let dInner := Lean.defeqAttr.hasTag env `innerTarget.aux
  let modIdx := (env.getModuleIdx? `Base).get!
  let extra := (Lean.getExtraModUses env modIdx).any (·.module == `Init.Core)
  logInfo m!"CHECK:IMPORT={b},{r1},{r2},{cnt},{d},{dInner},{extra}"
"#;

    let run = |dir: &std::path::Path, bin: &std::path::Path, home: Option<&std::path::Path>| -> String {
        std::fs::create_dir_all(dir).unwrap();
        std::fs::write(dir.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        std::fs::write(
            dir.join("lakefile.toml"),
            "name = \"metaexts\"\ndefaultTargets = [\"Consumer\"]\n[[lean_lib]]\nname = \"ExtHelper\"\n[[lean_lib]]\nname = \"Base\"\n[[lean_lib]]\nname = \"Consumer\"\n",
        ).unwrap();
        std::fs::write(dir.join("ExtHelper.lean"), helper_src).unwrap();
        std::fs::write(dir.join("Base.lean"), base_src).unwrap();
        std::fs::write(dir.join("Consumer.lean"), consumer_src).unwrap();
        let mut cmd = Command::new(bin);
        cmd.current_dir(dir)
            .args(["build"])
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        if let Some(h) = home {
            cmd.env("HOME", h)
                .env("LEAP_BUILD_CACHE", run_cache())
                .env("LEAP_NATIVE", "off")
                .env("LEAP_BUILD_LANES", "1")
                .env("LEAP_NO_INSTR", "1");
        }
        let out = run_fixture_command(&mut cmd);
        let combined = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "build failed in {}:\n{combined}", dir.display());
        combined
    };

    let extract_checks = |output: &str| -> Vec<String> {
        let mut lines: Vec<String> = output
            .lines()
            .filter_map(|line| line.find("CHECK:").map(|i| line[i..].trim().to_string()))
            .collect();
        lines.sort();
        lines
    };

    let stock_out = run(&root.join("stock"), &elan.join("toolchains").join(toolchain).join("bin/lake"), None);
    let leap_out = run(&root.join("leap"), &leap, Some(&leap_home));
    let stock_checks = extract_checks(&stock_out);
    let leap_checks = extract_checks(&leap_out);
    assert_eq!(stock_checks.len(), 12, "expected 12 CHECK lines from stock:\n{stock_out}");
    assert_eq!(
        leap_checks, stock_checks,
        "leap metadata-driven local/replay extension behavior differs from stock Lean 4.37\nstock:\n{stock_out}\nleap:\n{leap_out}"
    );
}

#[test]
fn run_cmd_elab_command_unused_variables_match_stock() {
    let fixture = Project::temporary("run_cmd_unused_vars");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");
    let stock_lean = elan.join("toolchains").join(toolchain).join("bin/lean");

    let src = "\
import Lean
open Lean Elab Command

run_cmd do
  let some x1 := some 1 | return
  elabCommand (← `(def b1 := 1))

run_cmd do
  let some x2 := some 1 | return
  elabCommand (← `(open Nat))

run_cmd do
  let _h : 1 = 1 := by
    let y3 := 2
    rfl
  elabCommand (← `(open Nat))

run_cmd do
  let some x4 := some 1 | return
  elabCommand (← `(open Nat))
  elabCommand (← `(def c4 := 2))

run_cmd withReader (fun ctx => { ctx with cmdPos := 0 }) do
  elabCommand (← `(open Nat))

def d5 (z5 : Nat) : IO Unit := do
  let some x5 := some 1 | return
  let _ : Nat := by
    run_tac liftCommandElabM (elabCommand (← `(open Nat)))
    exact 1
  pure ()
";
    let file = root.join("RunCmdUnused.lean");
    std::fs::write(&file, src).unwrap();

    let run = |bin: &std::path::Path, args: &[&str], home: Option<&std::path::Path>| {
        let mut cmd = Command::new(bin);
        cmd.current_dir(&root)
            .args(args)
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        if let Some(h) = home {
            cmd.env("HOME", h)
                .env("LEAP_BUILD_CACHE", run_cache())
                .env("LEAP_NATIVE", "off")
                .env("LEAP_BUILD_LANES", "1")
                .env("LEAP_NO_INSTR", "1");
        }
        run_fixture_command(&mut cmd)
    };

    let stock = run(&stock_lean, &["RunCmdUnused.lean"], None);
    let leap_out = run(&leap, &["env", "lean", "RunCmdUnused.lean"], Some(&leap_home));
    assert!(stock.status.success(), "stock failed:\n{}", String::from_utf8_lossy(&stock.stdout));
    assert!(leap_out.status.success(), "leap failed:\n{}", String::from_utf8_lossy(&leap_out.stdout));
    let stock_stdout = String::from_utf8_lossy(&stock.stdout);
    let leap_stdout = String::from_utf8_lossy(&leap_out.stdout);
    for var in ["x1", "x2", "y3", "x4", "z5"] {
        assert!(stock_stdout.contains(&format!("`{var}`")), "stock missing `{var}`:\n{stock_stdout}");
    }
    assert!(!stock_stdout.contains("`ctx`"), "stock unexpectedly warned on `ctx`:\n{stock_stdout}");
    assert_eq!(
        leap_stdout, stock_stdout,
        "leap unused-variable diagnostics after elabCommand differ from stock\nstock:\n{stock_stdout}\nleap:\n{leap_stdout}"
    );
}

#[test]
fn env_lean_and_build_max_errors_match_stock() {
    let fixture = Project::temporary("env_lean_max_errors");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");
    let stock_lake = elan.join("toolchains").join(toolchain).join("bin/lake");

    let many_defs: String = (1..=105).map(|i| format!("def x{i} : Nat := nope{i}\n")).collect();
    let few_defs: String = (1..=6).map(|i| format!("def y{i} : Nat := nope{i}\n")).collect();
    let with_set_option = format!("set_option maxErrors 2\n{few_defs}");
    let with_warnings = "\
def w1 (unused1 : Nat) : Nat := 1
def w2 (unused2 : Nat) : Nat := 2
def w3 (unused3 : Nat) : Nat := 3
";
    let with_silent = "\
import Lean
open Lean Elab Command in
#eval show CommandElabM Unit from do
  logMessage { fileName := ← getFileName, pos := ⟨1, 0⟩, data := \"silent\", severity := .error, isSilent := true }
def s1 : Nat := nope1
def s2 : Nat := nope2
";

    let setup_proj = |dir: &std::path::Path, more_args: &str| {
        std::fs::create_dir_all(dir).unwrap();
        std::fs::write(dir.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        std::fs::write(
            dir.join("lakefile.toml"),
            format!(
                "name = \"maxerr\"\ndefaultTargets = [\"Few\"]\n[[lean_lib]]\nname = \"Few\"\n{more_args}"
            ),
        )
        .unwrap();
        std::fs::write(dir.join("Many.lean"), &many_defs).unwrap();
        std::fs::write(dir.join("Few.lean"), &few_defs).unwrap();
        std::fs::write(dir.join("SetOpt.lean"), &with_set_option).unwrap();
        std::fs::write(dir.join("Warn.lean"), with_warnings).unwrap();
        std::fs::write(dir.join("Silent.lean"), with_silent).unwrap();
    };
    let stock_dir = root.join("stock");
    let leap_dir = root.join("leap");
    setup_proj(&stock_dir, "");
    setup_proj(&leap_dir, "");

    let run_cli = |dir: &std::path::Path, bin: &std::path::Path, args: &[&str], home: Option<&std::path::Path>| {
        let mut cmd = Command::new(bin);
        cmd.current_dir(dir)
            .args(args)
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        if let Some(h) = home {
            cmd.env("HOME", h)
                .env("LEAP_BUILD_CACHE", run_cache())
                .env("LEAP_NATIVE", "off")
                .env("LEAP_BUILD_LANES", "1")
                .env("LEAP_NO_INSTR", "1");
        }
        run_fixture_command(&mut cmd)
    };
    let diag_lines = |out: &std::process::Output| -> Vec<String> {
        let mut lines = Vec::new();
        for text in [String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)] {
            for line in text.lines() {
                if let Some(rest) = line.strip_prefix("error: ") {
                    if rest.starts_with("invalid -D parameter") {
                        lines.push(line.to_owned());
                    }
                    continue;
                }
                if let Some(pos) = line.find(".lean:") {
                    let prefix = &line[..pos];
                    let base = prefix.rsplit('/').next().unwrap_or(prefix);
                    lines.push(format!("{base}{}", &line[pos..]));
                }
            }
        }
        lines
    };

    // `env lean` cases: default 100, explicit N, end-pos formatting, 0 (unlimited), last `-DmaxErrors` wins,
    // `-DwarningAsError=true` counting as errors, in-file `set_option maxErrors` ignored, silent error counting,
    // and invalid `-DmaxErrors=abc`.
    let env_lean_cases: &[(&str, &[&str])] = &[
        ("default-100", &["env", "lean", "Many.lean"]),
        ("explicit-5", &["env", "lean", "-DmaxErrors=5", "Many.lean"]),
        ("end-pos-2", &["env", "lean", "-DmaxErrors=2", "-DprintMessageEndPos=true", "Few.lean"]),
        ("unlimited-0", &["env", "lean", "-DmaxErrors=0", "Many.lean"]),
        ("last-wins", &["env", "lean", "-DmaxErrors=5", "-DmaxErrors=2", "Few.lean"]),
        ("warning-as-error", &["env", "lean", "-DmaxErrors=1", "-DwarningAsError=true", "Warn.lean"]),
        ("set-option-ignored", &["env", "lean", "SetOpt.lean"]),
        ("silent-counted", &["env", "lean", "-DmaxErrors=2", "Silent.lean"]),
        ("invalid-value", &["env", "lean", "-DmaxErrors=abc", "Few.lean"]),
    ];
    for &(label, args) in env_lean_cases {
        let stock = run_cli(&stock_dir, &stock_lake, args, None);
        let leap_out = run_cli(&leap_dir, &leap, args, Some(&leap_home));
        assert_eq!(
            leap_out.status.code(),
            stock.status.code(),
            "[{label}] exit code mismatch\nstock stdout:\n{}\nstock stderr:\n{}\nleap stdout:\n{}\nleap stderr:\n{}",
            String::from_utf8_lossy(&stock.stdout),
            String::from_utf8_lossy(&stock.stderr),
            String::from_utf8_lossy(&leap_out.stdout),
            String::from_utf8_lossy(&leap_out.stderr),
        );
        assert_eq!(
            diag_lines(&leap_out),
            diag_lines(&stock),
            "[{label}] diagnostics mismatch\nstock stdout:\n{}\nstock stderr:\n{}\nleap stdout:\n{}\nleap stderr:\n{}",
            String::from_utf8_lossy(&stock.stdout),
            String::from_utf8_lossy(&stock.stderr),
            String::from_utf8_lossy(&leap_out.stdout),
            String::from_utf8_lossy(&leap_out.stderr),
        );
    }

    // `leap lean` with CLI `-DmaxErrors=2` and `leap build` with `moreLeanArgs = ["-DmaxErrors=2"]`.
    let stock_lean = run_cli(&stock_dir, &stock_lake, &["lean", "Few.lean", "--", "-DmaxErrors=2"], None);
    let leap_lean = run_cli(&leap_dir, &leap, &["lean", "Few.lean", "--", "-DmaxErrors=2"], Some(&leap_home));
    assert_eq!(leap_lean.status.code(), stock_lean.status.code());
    assert_eq!(diag_lines(&leap_lean), diag_lines(&stock_lean));

    let stock_build_dir = root.join("stock-build");
    let leap_build_dir = root.join("leap-build");
    setup_proj(&stock_build_dir, "moreLeanArgs = [\"-DmaxErrors=2\"]\n");
    setup_proj(&leap_build_dir, "moreLeanArgs = [\"-DmaxErrors=2\"]\n");
    let stock_build = run_cli(&stock_build_dir, &stock_lake, &["build"], None);
    let leap_build = run_cli(&leap_build_dir, &leap, &["build"], Some(&leap_home));
    assert!(!stock_build.status.success() && !leap_build.status.success());
    assert_eq!(
        diag_lines(&leap_build),
        diag_lines(&stock_build),
        "build moreLeanArgs -DmaxErrors=2 mismatch\nstock:\n{}\nleap:\n{}",
        String::from_utf8_lossy(&stock_build.stdout),
        String::from_utf8_lossy(&leap_build.stdout),
    );
}

#[test]
fn tactic_lifted_local_entries_after_declaration_match_stock() {
    let fixture = Project::temporary("tactic_local_entries");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");
    let stock_lean = elan.join("toolchains").join(toolchain).join("bin/lean");

    let src = "\
import Lean
open Lean Elab Command

-- 1. def at file top level keeps local instance.
class M1 where n : Nat
@[instance_reducible] def one1 : M1 := ⟨1⟩
def d1 : Nat := by
  run_tac liftCommandElabM (elabCommand (← `(attribute [local instance] $(mkIdent `one1))))
  exact 1
#synth M1

-- 2. def inside a section keeps local instance until `end`, then drops it.
section
class M2 where n : Nat
@[instance_reducible] def one2 : M2 := ⟨2⟩
def d2 : Nat := by
  run_tac liftCommandElabM (elabCommand (← `(attribute [local instance] $(mkIdent `one2))))
  exact 2
#synth M2
end
#check_failure (inferInstance : M2)

-- 3. theorem with default `Elab.async true` drops body's local instance.
class M3 where n : Nat
@[instance_reducible] def one3 : M3 := ⟨3⟩
theorem t3 : True := by
  run_tac liftCommandElabM (elabCommand (← `(attribute [local instance] $(mkIdent `one3))))
  trivial
#check_failure (inferInstance : M3)

-- 4. theorem with `Elab.async false` keeps local instance.
class M4 where n : Nat
@[instance_reducible] def one4 : M4 := ⟨4⟩
set_option Elab.async false in
theorem t4 : True := by
  run_tac liftCommandElabM (elabCommand (← `(attribute [local instance] $(mkIdent `one4))))
  trivial
#synth M4

-- 5. example drops local instance.
class M5 where n : Nat
@[instance_reducible] def one5 : M5 := ⟨5⟩
example : Nat := by
  run_tac liftCommandElabM (elabCommand (← `(attribute [local instance] $(mkIdent `one5))))
  exact 5
#check_failure (inferInstance : M5)

-- 6. mutual defs and mutual theorems keep local instance.
class M6 where n : Nat
@[instance_reducible] def one6 : M6 := ⟨6⟩
mutual
def ma : Nat := by
  run_tac liftCommandElabM (elabCommand (← `(attribute [local instance] $(mkIdent `one6))))
  exact 1
def mb : Nat := ma
end
#synth M6

class M6t where n : Nat
@[instance_reducible] def one6t : M6t := ⟨60⟩
mutual
theorem mt6a : True := by
  run_tac liftCommandElabM (elabCommand (← `(attribute [local instance] $(mkIdent `one6t))))
  trivial
theorem mt6b : True := mt6a
end
#synth M6t

-- 7. theorem header tactic (before async body fork) keeps local instance.
class M7 where n : Nat
@[instance_reducible] def one7 : M7 := ⟨7⟩
theorem t7 : (by
    run_tac liftCommandElabM (elabCommand (← `(attribute [local instance] $(mkIdent `one7))))
    exact True) := trivial
#synth M7

-- 8. local simp and instance erasure from tactic in def.
def simpTarget : Nat := 42
def d8 : Nat := by
  run_tac liftCommandElabM (elabCommand (← `(attribute [local simp] $(mkIdent `simpTarget))))
  exact 8
theorem useSimp : simpTarget = 42 := by simp

class M9 where n : Nat
instance inst9 : M9 := ⟨9⟩
def d9 : Nat := by
  run_tac liftCommandElabM (elabCommand (← `(attribute [-instance] $(mkIdent `inst9))))
  exact 9
#check_failure (inferInstance : M9)

-- 9. local instance inside `open Nat in` inside tactic is popped when `open .. in` ends.
class M10 where n : Nat
@[instance_reducible] def one10 : M10 := ⟨10⟩
def d10 : Nat := by
  open Nat in
  run_tac liftCommandElabM (elabCommand (← `(attribute [local instance] $(mkIdent `one10))))
  exact 10
#check_failure (inferInstance : M10)

-- 10. backtracked tactic branch discards its lifted local instance.
class M11 where n : Nat
@[instance_reducible] def one11 : M11 := ⟨11⟩
def d11 : Nat := by
  first
    | (run_tac liftCommandElabM (elabCommand (← `(attribute [local instance] $(mkIdent `one11)))); fail)
    | exact 1
#check_failure (inferInstance : M11)
";
    let file = root.join("TacticLocalEntries.lean");
    std::fs::write(&file, src).unwrap();

    let err_src = "\
import Lean
open Lean Elab Command

-- 11. declaration that fails after the lifted command ran.
class M12 where n : Nat
@[instance_reducible] def one12 : M12 := ⟨12⟩
def d12 : Nat := by
  run_tac liftCommandElabM (elabCommand (← `(attribute [local instance] $(mkIdent `one12))))
  exact \"bad\"
#synth M12
";
    let err_file = root.join("TacticLocalEntriesError.lean");
    std::fs::write(&err_file, err_src).unwrap();

    let run = |bin: &std::path::Path, args: &[&str], home: Option<&std::path::Path>| {
        let mut cmd = Command::new(bin);
        cmd.current_dir(&root)
            .args(args)
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        if let Some(h) = home {
            cmd.env("HOME", h)
                .env("LEAP_BUILD_CACHE", run_cache())
                .env("LEAP_NATIVE", "off")
                .env("LEAP_BUILD_LANES", "1")
                .env("LEAP_NO_INSTR", "1");
        }
        run_fixture_command(&mut cmd)
    };

    let stock = run(&stock_lean, &["TacticLocalEntries.lean"], None);
    let leap_out = run(&leap, &["env", "lean", "TacticLocalEntries.lean"], Some(&leap_home));
    assert!(stock.status.success(), "stock failed:\n{}", String::from_utf8_lossy(&stock.stdout));
    assert!(leap_out.status.success(), "leap failed:\n{}", String::from_utf8_lossy(&leap_out.stdout));
    let stock_stdout = String::from_utf8_lossy(&stock.stdout);
    let leap_stdout = String::from_utf8_lossy(&leap_out.stdout);
    for inst in ["one1", "one2", "one4", "one6", "one6t", "one7"] {
        assert!(stock_stdout.contains(inst), "stock missing {inst}:\n{stock_stdout}");
    }
    assert_eq!(
        leap_stdout, stock_stdout,
        "leap tactic-lifted local entries differ from stock\nstock:\n{stock_stdout}\nleap:\n{leap_stdout}"
    );

    let stock_err = run(&stock_lean, &["TacticLocalEntriesError.lean"], None);
    let leap_err = run(&leap, &["env", "lean", "TacticLocalEntriesError.lean"], Some(&leap_home));
    assert_eq!(leap_err.status.code(), stock_err.status.code(), "exit code mismatch");
    let stock_err_stdout = String::from_utf8_lossy(&stock_err.stdout);
    let leap_err_stdout = String::from_utf8_lossy(&leap_err.stdout);
    assert!(stock_err_stdout.contains("one12"), "stock missing one12:\n{stock_err_stdout}");
    assert_eq!(
        leap_err_stdout, stock_err_stdout,
        "leap tactic-lifted local entries on failing declaration differ from stock\nstock:\n{stock_err_stdout}\nleap:\n{leap_err_stdout}"
    );
}

/// Importing definitions from a `module` built with `compiler.postponeCompile = true` (including
/// private helpers, `meta def`s calling postponed defs, on-demand `#eval`s, shared specializations
/// between `meta` and runtime defs, mutual blocks, `@[implemented_by]`, later `@[csimp]`
/// replacements, and `@[inline]` public defs referencing private imports) must compile and evaluate
/// identically to stock Lean 4.37 under both `--no-olean` and stock-`.olean` builds (#780).
#[test]
fn postpone_compile_imported_defs_match_stock() {
    use std::fs;
    let fixture = Project::temporary("postpone_compile_imported_defs");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock_lake = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");

    let lakefile = concat!(
        "name = \"postponed\"\n",
        "[[lean_lib]]\n",
        "name = \"PrivDep\"\n",
        "[[lean_lib]]\n",
        "name = \"SpecDep\"\n",
        "[[lean_lib]]\n",
        "name = \"SpecUser\"\n",
        "[[lean_lib]]\n",
        "name = \"Deferred\"\n",
        "leanOptions = { compiler.postponeCompile = true }\n",
        "[[lean_lib]]\n",
        "name = \"Main\"\n",
    );
    let priv_dep_src = concat!(
        "module\n",
        "public def privAdd (n : Nat) : Nat := n + 3\n",
    );
    let spec_dep_src = concat!(
        "module\n",
        "@[specialize] public def applyTwice (f : Nat → Nat) (x : Nat) : Nat := f (f x)\n",
    );
    let spec_user_src = concat!(
        "module\n",
        "import SpecDep\n",
        "public def specUserMod (x : Nat) : Nat := applyTwice (· + 4) x\n",
    );
    let deferred_src = concat!(
        "module\n",
        "import PrivDep\n",
        "import SpecDep\n",
        "import all SpecUser\n",
        "public meta import SpecDep\n",
        "private def helper : Nat := 37\n",
        "public meta def metaVal : Nat := 5\n",
        "public def deferred : Nat := helper\n",
        "@[inline] public def inlinePriv (n : Nat) : Nat := privAdd n\n",
        "private def implFast (n : Nat) : Nat := n + 100\n",
        "@[implemented_by implFast]\n",
        "public def implSpec (n : Nat) : Nat := n + 10\n",
        "mutual\n",
        "  public def isEvenP : Nat → Bool | 0 => true | n + 1 => isOddP n\n",
        "  public def isOddP : Nat → Bool | 0 => false | n + 1 => isEvenP n\n",
        "end\n",
        "public def csimpSlow (n : Nat) : Nat := n + 1\n",
        "public def useCsimp (n : Nat) : Nat := csimpSlow n\n",
        "public def csimpFast (n : Nat) : Nat := 1 + n\n",
        "@[csimp] public theorem csimpSlow_eq : @csimpSlow = @csimpFast := funext fun n => Nat.add_comm n 1\n",
        "public def localCsimpSlow (n : Nat) : Nat := n + 2\n",
        "public def localCsimpFast (n : Nat) : Nat := 2 + n\n",
        "theorem localCsimp_eq : @localCsimpSlow = @localCsimpFast := funext fun n => Nat.add_comm n 2\n",
        "attribute [local csimp] localCsimp_eq\n",
        "public def useLocalCsimp (n : Nat) : Nat := localCsimpSlow n\n",
        "@[inline] public def inlineLocalCsimp (n : Nat) : Nat := localCsimpSlow n\n",
        "#eval inlineLocalCsimp 1\n",
        "public def callInlineLocalCsimp (n : Nat) : Nat := inlineLocalCsimp n\n",
        "public def scopedCsimpSlow (n : Nat) : Nat := n + 3\n",
        "public def scopedCsimpFast (n : Nat) : Nat := 3 + n\n",
        "namespace ScopedCsimp\n",
        "@[scoped csimp] public theorem scopedCsimp_eq : @scopedCsimpSlow = @scopedCsimpFast := funext fun n => Nat.add_comm n 3\n",
        "end ScopedCsimp\n",
        "open scoped ScopedCsimp\n",
        "public def useScopedCsimp (n : Nat) : Nat := scopedCsimpSlow n\n",
        "public def deferredOwnSpec (x : Nat) : Nat := applyTwice (· + 4) x\n",
        "public def evaledEarly (n : Nat) : Nat := n + 20\n",
        "#eval evaledEarly 1\n",
        "public def postponedForMeta (n : Nat) : Nat := n * 2\n",
        "set_option compiler.relaxedMetaCheck true in\n",
        "public meta def metaCallsPostponed (n : Nat) : Nat := postponedForMeta n + 1\n",
        "public meta def metaSpecUser (x : Nat) : Nat := applyTwice (· + 1) x\n",
        "public def runtimeSpecUser (x : Nat) : Nat := applyTwice (· + 1) x\n",
        "public def runtimeSpecFirst (x : Nat) : Nat := applyTwice (· + 2) x\n",
        "public meta def metaSpecSecond (x : Nat) : Nat := applyTwice (· + 2) x\n",
        "public def runtimeEvalSecond (x : Nat) : Nat := applyTwice (· + 3) x\n",
        "public def evaledSecond (x : Nat) : Nat := applyTwice (· + 3) x\n",
        "#eval evaledSecond 1\n",
        "public def callEvaledSecond (x : Nat) : Nat := evaledSecond x\n",
        "public def runtimeInlineOwner (x : Nat) : Nat := applyTwice (· + 5) x\n",
        "@[inline] public def inlineForced (x : Nat) : Nat := applyTwice (· + 5) x\n",
        "#eval inlineForced 1\n",
        "public def callInlineForced (x : Nat) : Nat := inlineForced x\n",
        "@[extern \"lean_nat_add\"] public opaque extAdd (a b : Nat) : Nat\n",
        "public def callExtAdd (a b : Nat) : Nat := extAdd a b\n",
    );
    let main_src = concat!(
        "import Deferred\n",
        "import Lean.Compiler.IR.CompilerM\n",
        "open Lean in\n",
        "#eval show CoreM Unit from do\n",
        "  IO.println \"DEFERRED_IR_START\"\n",
        "  let env ← getEnv\n",
        "  let some idx := env.getModuleIdx? `Deferred | throwError \"missing Deferred\"\n",
        "  let irs := Lean.IR.declMapExt.getModuleIREntries env idx\n",
        "  for d in irs do\n",
        "    IO.println s!\"DEFERRED_IR_NAME:{d.name}\"\n",
        "    IO.println s!\"DEFERRED_IR_BODY:{d.name}={(Lean.IR.formatDecl d).pretty 100000 |>.replace \"\\n\" \"\\\\n\"}\"\n",
        "def main : IO Unit := do\n",
        "  IO.println deferred\n",
        "  IO.println (inlinePriv 4)\n",
        "  IO.println (implSpec 2)\n",
        "  IO.println (isEvenP 6)\n",
        "  IO.println (useCsimp 4)\n",
        "  IO.println (evaledEarly 3)\n",
        "  IO.println (postponedForMeta 4)\n",
        "  IO.println (runtimeSpecUser 5)\n",
        "  IO.println (runtimeSpecFirst 5)\n",
        "  IO.println (runtimeEvalSecond 5)\n",
        "  IO.println (callEvaledSecond 5)\n",
        "  IO.println (callInlineForced 5)\n",
        "  IO.println (callInlineLocalCsimp 5)\n",
        "  IO.println (callExtAdd 2 3)\n",
        "#eval s!\"POSTPONED_OK:{deferred}:{inlinePriv 4}:{implSpec 2}:{isEvenP 6}:{useCsimp 4}:{evaledEarly 3}:{metaVal}:{metaCallsPostponed 4}:{metaSpecUser 5}:{runtimeSpecUser 5}:{runtimeSpecFirst 5}:{metaSpecSecond 5}:{runtimeEvalSecond 5}:{evaledSecond 5}:{callEvaledSecond 5}:{callInlineForced 5}:{callInlineLocalCsimp 5}\"\n",
    );

    let ws = root.join("ws");
    fs::create_dir_all(&ws).unwrap();
    for (rel, src) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("lakefile.toml", lakefile),
        ("PrivDep.lean", priv_dep_src),
        ("SpecDep.lean", spec_dep_src),
        ("SpecUser.lean", spec_user_src),
        ("Deferred.lean", deferred_src),
        ("Main.lean", main_src),
    ] {
        fs::write(ws.join(rel), src).unwrap();
    }

    let expected = "POSTPONED_OK:37:7:102:true:5:23:5:9:7:7:9:9:11:11:11:15:7";
    let ir_lines = |out: &str| -> Vec<String> {
        let mut lines: Vec<String> = out
            .lines()
            .filter(|l| l.starts_with("DEFERRED_IR_NAME:") || l.starts_with("DEFERRED_IR_BODY:"))
            .map(str::to_owned)
            .collect();
        lines.sort();
        lines
    };

    // 1. Stock Lake builds `PrivDep`, `SpecDep`, `Deferred`, `Deferred:irArts`, and `Main`.
    let mut stock_cmd = Command::new(&stock_lake);
    stock_cmd
        .current_dir(&ws)
        .args(["build", "Main"])
        .env("ELAN_HOME", &elan)
        .env("LAKE_NO_CACHE", "1")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH");
    let stock_out = run_fixture_command(&mut stock_cmd);
    let stock_combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&stock_out.stdout),
        String::from_utf8_lossy(&stock_out.stderr)
    );
    assert!(stock_out.status.success(), "stock lake build Main failed:\n{stock_combined}");
    assert!(
        stock_combined.contains(expected),
        "unexpected stock output:\n{stock_combined}"
    );
    let stock_ir = ir_lines(&stock_combined);
    assert!(
        stock_ir.iter().any(|l| l == "DEFERRED_IR_NAME:runtimeSpecFirst")
            && stock_ir.iter().any(|l| l == "DEFERRED_IR_NAME:applyTwice._at_.runtimeSpecFirst.spec_0")
            && stock_ir.iter().any(|l| l == "DEFERRED_IR_NAME:applyTwice._at_.runtimeEvalSecond.spec_0")
            && stock_ir.iter().any(|l| l == "DEFERRED_IR_NAME:applyTwice._at_.metaSpecUser.spec_0")
            && stock_ir.iter().any(|l| l == "DEFERRED_IR_NAME:applyTwice._at_.metaSpecUser.spec_0._lam_1")
            && stock_ir.iter().any(|l| l == "DEFERRED_IR_NAME:applyTwice._at_.deferredOwnSpec.spec_0")
            && stock_ir.iter().any(|l| l.starts_with("DEFERRED_IR_BODY:useLocalCsimp=") && l.contains("localCsimpSlow"))
            && stock_ir.iter().any(|l| l.starts_with("DEFERRED_IR_BODY:useScopedCsimp=") && l.contains("scopedCsimpSlow"))
            && stock_ir.iter().any(|l| l == "DEFERRED_IR_NAME:extAdd")
            && stock_ir.iter().any(|l| l == "DEFERRED_IR_NAME:callExtAdd"),
        "expected Deferred IR entries in stock output:\n{stock_combined}"
    );

    // 2. Leap `--offline --no-olean -j 2 build Main` (pure source build).
    let mut leap_no_olean = Command::new(&leap);
    leap_no_olean
        .current_dir(&ws)
        .args(["--offline", "--no-olean", "-j", "2", "build", "Main"])
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LAKE_NO_CACHE", "1")
        .env("LEAP_CACHE_URL", "http://127.0.0.1:9")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH")
        .env_remove("LEAP_BUILD_CACHE");
    let no_olean_out = run_fixture_command(&mut leap_no_olean);
    let no_olean_combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&no_olean_out.stdout),
        String::from_utf8_lossy(&no_olean_out.stderr)
    );
    assert!(
        no_olean_out.status.success(),
        "leap --no-olean build Main failed:\n{no_olean_combined}"
    );
    assert!(
        no_olean_combined.contains(expected),
        "unexpected leap --no-olean output:\n{no_olean_combined}"
    );
    assert!(
        !no_olean_combined.contains("PANIC"),
        "leap --no-olean printed PANIC:\n{no_olean_combined}"
    );
    assert_eq!(
        ir_lines(&no_olean_combined),
        stock_ir,
        "Deferred exported IR from leap --no-olean differs from stock leanir (#783)"
    );

    // 3. Leap `--offline -j 2 build Main` with stock `.olean`s for `PrivDep`, `SpecDep`, and
    // `Deferred` on disk, forcing `Main` to build from source so `Deferred`'s IR-less `.trace` is
    // rejected and rebuilt cleanly instead of loaded without IR.
    for ext in ["olean", "olean.server", "olean.private", "trace", "ir", "ir.sig", "ir.trace"] {
        let _ = fs::remove_file(ws.join(".lake/build/lib/lean").join(format!("Main.{ext}")));
    }
    let olean_install_root = root.join("olean_install");
    fs::create_dir_all(&olean_install_root).unwrap();
    let (leap2, leap_home2, _) = leap_install(&olean_install_root);
    let mut leap_olean = Command::new(&leap2);
    leap_olean
        .current_dir(&ws)
        .args(["--offline", "-j", "2", "build", "Main"])
        .env("HOME", &leap_home2)
        .env("ELAN_HOME", &elan)
        .env("LAKE_NO_CACHE", "1")
        .env("LEAP_CACHE_URL", "http://127.0.0.1:9")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH")
        .env_remove("LEAP_BUILD_CACHE");
    let olean_out = run_fixture_command(&mut leap_olean);
    let olean_combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&olean_out.stdout),
        String::from_utf8_lossy(&olean_out.stderr)
    );
    assert!(
        olean_out.status.success(),
        "leap (with stock .olean) build Main failed:\n{olean_combined}"
    );
    assert!(
        olean_combined.contains(expected),
        "unexpected leap (with stock .olean) output:\n{olean_combined}"
    );
    assert!(
        !olean_combined.contains("PANIC"),
        "leap (with stock .olean) printed PANIC:\n{olean_combined}"
    );
    assert_eq!(
        ir_lines(&olean_combined),
        stock_ir,
        "Deferred exported IR from leap (with stock .olean) differs from stock leanir (#783)"
    );
}

/// Syntax quotations and `match`es on syntax expand during term elaboration and follow `compileStxMatch`'s
/// per-branch `withFreshMacroScope` discipline (#913), so hygienic variable and declaration scopes match stock Lean.
#[test]
fn quotation_and_syntax_match_macro_scopes_match_stock() {
    let fixture = Project::temporary("quot-macro-scopes");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");

    let source = r#"import Lean
open Lean Elab Command

open Lean.Parser.Term in
set_option trace.extraModUses true in
def namedDynQuot : Syntax → Option Syntax
  | alt@`(matchAltExpr| | $_,* => $_) => some alt
  | _ => none

open Lean.Parser.Term in
set_option trace.extraModUses true in
def directDynQuot : Syntax → Bool
  | `(matchAltExpr| | $_,* => $_) => true
  | _ => false

def quoted : Nat → MacroM Term := fun _ => `(a)

def twoQuoted : MacroM (TSyntax `term × TSyntax `term) := do
  let x ← `(1)
  let y ← `(2)
  return (x, y)

def matchStx (s : Syntax) : MacroM Nat :=
  match s with
  | `(1) => pure 1
  | `($x + $y) => do
    let _ ← `($x)
    let _ ← `($y)
    pure 2
  | _ => pure 0

def funMatchStx : Syntax → MacroM Nat := fun
  | `(1) => pure 1
  | _ => pure 0

def doMatchStx (s : Syntax) : MacroM Nat := do
  match s with
  | `(1) => pure 1
  | _ => pure 0

def spliceStx (s : Syntax) : MacroM Nat :=
  match s with
  | `(fun $[$xs:ident]* => $body) =>
    let _ := body
    pure xs.size
  | `(let $x:ident $[: $t]? := $v; $b) =>
    let _ := (x, t, v, b)
    pure 1
  | _ => pure 0

def multiSpliceStx (s : Syntax) : MacroM Nat :=
  match s with
  | `(fun $[($xs:ident : $ts)]* => $body) =>
    let _ := (ts, body)
    pure xs.size
  | _ => pure 0

def optSuffixQuot (m? : Option (TSyntax `term)) : MacroM (TSyntax `term) :=
  `(let x $[: $(m?)]? := 0; x)

syntax "opt_kw " (term)? : term
def optSuffixSplice (t? : Option (TSyntax `term)) : MacroM (TSyntax `term) := do
  let a ← `(opt_kw $(t?)?)
  let _ ← `(1)
  return a

def sliceStx (s : Syntax) : MacroM Nat :=
  match s with
  | `(f $x $ys*) => do
    let _ := (x, ys)
    let _ ← `(1)
    pure 1
  | `([$x, $xs,*]) => do
    let _ := (x, xs)
    let _ ← `(2)
    pure 2
  | _ => pure 0

def tokenAntiquot (tk : Syntax) : MacroM (TSyntax `term) := do
  let a ← `(fun%$tk x => x)
  let _ ← `(1)
  return a

def eqMatch : Syntax → MacroM Nat
  | `(1) => pure 1
  | _ => pure 0

def floatSpliceQuot (xs : Array (TSyntax `term)) : MacroM (TSyntax `term) :=
  `(f $(xs.map id)*)

def floatBracketSpliceQuot (xs : Array (TSyntax `ident)) : MacroM (TSyntax `term) :=
  `(fun $[$(xs.map id):ident]* => 0)

def noHygieneQuot : MacroM (TSyntax `term) :=
  set_option hygiene false in `(a)

def hygieneQuot : MacroM (TSyntax `term) := `(a)

run_cmd do
  let cmd ← `(
    def nestedQuot : MacroM Term := `(a)
    def nestedHyg := 1
  )
  elabCommand cmd

run_cmd do
  let env ← getEnv
  let rec collect : Expr → List (Name × List MacroScope)
    | .lam n t b _ =>
      let own := if n.hasMacroScopes then [(n.eraseMacroScopes, (extractMacroScopes n).scopes)] else []
      own ++ collect t ++ collect b
    | .forallE n t b _ =>
      let own := if n.hasMacroScopes then [(n.eraseMacroScopes, (extractMacroScopes n).scopes)] else []
      own ++ collect t ++ collect b
    | .letE n t v b _ =>
      let own := if n.hasMacroScopes then [(n.eraseMacroScopes, (extractMacroScopes n).scopes)] else []
      own ++ collect t ++ collect v ++ collect b
    | .app f a => collect f ++ collect a
    | .mdata _ e => collect e
    | .proj _ _ e => collect e
    | _ => []
  for name in [`quoted, `twoQuoted, `matchStx, `funMatchStx, `doMatchStx,
      `spliceStx, `multiSpliceStx, `optSuffixQuot, `optSuffixSplice, `sliceStx,
      `tokenAntiquot, `eqMatch, `floatSpliceQuot, `floatBracketSpliceQuot, `noHygieneQuot] do
    let some ci := env.find? name | throwError "missing {name}"
    logInfo m!"CHECK:{name}={collect ci.value!}"
  let noHyg ← liftMacroM noHygieneQuot
  let hyg ← liftMacroM hygieneQuot
  logInfo m!"CHECK:hygiene={(noHyg.raw.getId.hasMacroScopes, noHyg.raw.getId, hyg.raw.getId.hasMacroScopes, hyg.raw.getId.eraseMacroScopes)}"
  let nested := env.constants.map₂.toList.filterMap fun (n, ci) =>
    if n.eraseMacroScopes == `nestedQuot then
      some ((extractMacroScopes n).scopes, collect ci.value!)
    else none
  logInfo m!"CHECK:nested={nested}"
"#;

    let run = |dir: &std::path::Path, bin: &std::path::Path, home: Option<&std::path::Path>| -> String {
        std::fs::create_dir_all(dir).unwrap();
        let file = dir.join("QuotScopes.lean");
        std::fs::write(&file, source).unwrap();
        let mut cmd = Command::new(bin);
        cmd.current_dir(dir)
            .args(["env", "lean", "QuotScopes.lean"])
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        if let Some(h) = home {
            cmd.env("HOME", h)
                .env("LEAP_BUILD_CACHE", run_cache())
                .env("LEAP_NATIVE", "off")
                .env("LEAP_BUILD_LANES", "1")
                .env("LEAP_NO_INSTR", "1");
        }
        let out = run_fixture_command(&mut cmd);
        let combined = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "lean failed in {}:\n{combined}", dir.display());
        combined
    };

    let stock_out = run(&root.join("stock"), &elan.join("toolchains").join(toolchain).join("bin/lake"), None);
    let leap_out = run(&root.join("leap"), &leap, Some(&leap_home));
    assert_eq!(stock_out.matches("CHECK:").count(), 17, "expected 17 CHECK outputs from stock:\n{stock_out}");
    assert_eq!(
        leap_out, stock_out,
        "quotation/syntax-match macro scopes differ from stock Lean 4.37\nstock:\n{stock_out}\nleap:\n{leap_out}"
    );
}

#[test]
fn synthetic_ident_raw_val_matches_stock() {
    let fixture = Project::temporary("synthetic_ident_raw_val");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");

    let source = r#"import Lean
open Lean Elab Command

run_cmd do
  let cmd ← `(
    def nestedQuot : MacroM Term := `(a)
    def nestedGuillemet : MacroM Term := `(«a b»)
  )
  elabCommand cmd

run_cmd do
  let custom : Ident := ⟨Syntax.ident .none "customRaw".toRawSubstring' `foo []⟩
  let cmd ← `(
    def customRawQuot : MacroM Term := `($custom)
  )
  elabCommand cmd

-- Native macro expansion carrying a nested quotation (`native_macro.rs`).
macro "mkNested" : command => `(def nestedMacroQuot : MacroM Term := `(a))
mkNested

-- Native notation expansion carrying a nested quotation (`stx_tmpl.rs`).
set_option quotPrecheck false in
notation "notatQuot" => `(a)
def nestedNotationQuot : MacroM Term := notatQuot

-- `mkIdent` of a scoped name keeps its macro scopes in `rawVal` in stock Lean.
run_cmd do
  let sc ← liftMacroM (MonadQuotation.addMacroScope `scopedMk)
  let id := mkIdent sc
  let cmd ← `(def mkIdentScopedQuot : MacroM Term := `($id))
  elabCommand cmd

run_cmd do
  let rec findStrs : Expr → List String
    | .lit (.strVal s) => [s]
    | .app f a => findStrs f ++ findStrs a
    | .lam _ t b _ => findStrs t ++ findStrs b
    | .forallE _ t b _ => findStrs t ++ findStrs b
    | .letE _ t v b _ => findStrs t ++ findStrs v ++ findStrs b
    | .mdata _ e => findStrs e
    | .proj _ _ e => findStrs e
    | _ => []
  let env ← getEnv
  for target in [`nestedQuot, `nestedGuillemet, `customRawQuot, `nestedMacroQuot, `nestedNotationQuot, `mkIdentScopedQuot] do
    let found := env.constants.map₂.toList.filterMap fun (n, ci) =>
      if n.eraseMacroScopes == target then some (findStrs ci.value!) else none
    logInfo m!"CHECK:{target}={found}"
  let stx ← liftMacroM (do
    let id : Ident := ⟨Syntax.ident .none "roundTripRaw".toRawSubstring' `bar []⟩
    let q ← `($id)
    match q.raw with
    | .ident _ raw val _ => pure (raw.toString, val)
    | _ => pure ("not-ident", .anonymous))
  logInfo m!"CHECK:roundTrip={stx}"
"#;

    let run = |dir: &std::path::Path, bin: &std::path::Path, home: Option<&std::path::Path>| -> String {
        std::fs::create_dir_all(dir).unwrap();
        let file = dir.join("RawVal.lean");
        std::fs::write(&file, source).unwrap();
        let mut cmd = Command::new(bin);
        cmd.current_dir(dir)
            .args(["env", "lean", "RawVal.lean"])
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        if let Some(h) = home {
            cmd.env("HOME", h)
                .env("LEAP_BUILD_CACHE", run_cache())
                .env("LEAP_NATIVE", "off")
                .env("LEAP_BUILD_LANES", "1")
                .env("LEAP_NO_INSTR", "1");
        }
        let out = run_fixture_command(&mut cmd);
        let combined = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "lean failed in {}:\n{combined}", dir.display());
        combined
    };

    let stock_out = run(&root.join("stock"), &elan.join("toolchains").join(toolchain).join("bin/lake"), None);
    let leap_out = run(&root.join("leap"), &leap, Some(&leap_home));
    assert_eq!(stock_out.matches("CHECK:").count(), 7, "expected 7 CHECK outputs from stock:\n{stock_out}");
    assert_eq!(
        leap_out, stock_out,
        "synthetic identifier rawVal differs from stock Lean 4.37\nstock:\n{stock_out}\nleap:\n{leap_out}"
    );
}

#[test]
fn import_modules_private_change_rebuilds_and_ignores_baselines() {
    use std::fs;

    let fixture = Project::temporary("import_modules_private_change");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let shared_cache = root.join("shared-cache");

    let write_proj = |dir: &std::path::Path, hidden_val: &str, proof_val: &str, flag_val: &str| {
        fs::create_dir_all(dir.join("Proj")).unwrap();
        fs::write(dir.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        fs::write(
            dir.join("lakefile.toml"),
            "name = \"proj\"\ndefaultTargets = [\"Proj\"]\n[[lean_lib]]\nname = \"Proj\"\nglobs = [\"Proj.+\"]\n",
        )
        .unwrap();
        fs::write(
            dir.join("Proj/Base.lean"),
            format!("module\nprivate def hidden : Bool := {hidden_val}\nprivate theorem hiddenProof : True := {proof_val}\n"),
        )
        .unwrap();
        fs::write(
            dir.join("Proj/Read.lean"),
            "\
module
import Lean
import Proj.Base
open Lean
run_cmd do
  let env ← importModules #[{ module := `Proj.Base }] {}
  let some (.defnInfo d) := env.find? (mkPrivateNameCore `Proj.Base `hidden) | throwError \"missing\"
  unless d.value.isConstOf ``Bool.true do throwError \"hidden is false\"
",
        )
        .unwrap();
        fs::write(
            dir.join("Proj/Mid.lean"),
            "module\nimport Proj.Base\npublic def midVal : Nat := 1\n",
        )
        .unwrap();
        fs::write(
            dir.join("Proj/ReadMid.lean"),
            "\
module
import Lean
import Proj.Mid
open Lean
run_cmd do
  let env ← importModules #[{ module := `Proj.Base }] {}
  let some (.thmInfo t) := env.find? (mkPrivateNameCore `Proj.Base `hiddenProof) | throwError \"missing proof\"
  unless t.value.isConstOf ``True.intro do throwError \"proof changed\"
",
        )
        .unwrap();
        fs::write(
            dir.join("Proj/PubLeaf.lean"),
            format!("module\n@[expose] public def flag : Bool := {flag_val}\n"),
        )
        .unwrap();
        fs::write(
            dir.join("Proj/PrivWrap.lean"),
            "module\nimport Proj.PubLeaf\npublic def wrapVal : Nat := 2\n",
        )
        .unwrap();
        fs::write(
            dir.join("Proj/ReadExported.lean"),
            "\
module
import Lean
import Proj.PrivWrap
open Lean
run_cmd do
  let env ← importModules #[{ module := `Proj.PubLeaf }] {} (level := .exported)
  let some (.defnInfo d) := env.find? `flag | throwError \"missing flag\"
  unless d.value.isConstOf ``Bool.true do throwError \"flag is false\"
",
        )
        .unwrap();
    };

    let run_leap = |dir: &std::path::Path, args: &[&str]| {
        let mut cmd = Command::new(&leap);
        cmd.current_dir(dir)
            .args(args)
            .env("HOME", &leap_home)
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_BUILD_CACHE", &shared_cache)
            .env("LEAP_NATIVE", "off")
            .env("LEAP_BUILD_LANES", "2")
            .env("LEAP_NO_INSTR", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        run_fixture_command(&mut cmd)
    };
    let output_text = |out: &std::process::Output| {
        format!(
            "stdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        )
    };

    // 1. Initial build succeeds with `hidden = true`, `hiddenProof = True.intro`, `flag = true`.
    let ws1 = root.join("ws1");
    write_proj(&ws1, "true", "True.intro", "true");
    let out1 = run_leap(&ws1, &["--no-olean", "build", "Proj.Read", "Proj.ReadMid", "Proj.ReadExported"]);
    assert!(out1.status.success(), "initial build failed:\n{}", output_text(&out1));

    // 2. Direct private edit (#787): incremental build in the same workspace must fail.
    fs::write(
        ws1.join("Proj/Base.lean"),
        "module\nprivate def hidden : Bool := false\nprivate theorem hiddenProof : True := True.intro\n",
    )
    .unwrap();
    let out2 = run_leap(&ws1, &["--no-olean", "build", "Proj.Read"]);
    assert!(!out2.status.success(), "direct incremental build should fail after private edit:\n{}", output_text(&out2));
    assert!(
        output_text(&out2).contains("hidden is false"),
        "expected 'hidden is false' in direct incremental build:\n{}",
        output_text(&out2),
    );

    // 3. Clean checkout sharing the same UserCache with `hidden = false` must fail too (no iface_key reuse).
    let ws_false = root.join("ws_false");
    write_proj(&ws_false, "false", "True.intro", "true");
    let out3 = run_leap(&ws_false, &["--no-olean", "build", "Proj.Read"]);
    assert!(!out3.status.success(), "clean checkout with false should fail:\n{}", output_text(&out3));
    assert!(
        output_text(&out3).contains("hidden is false"),
        "expected 'hidden is false' in clean checkout:\n{}",
        output_text(&out3),
    );

    // 4. Clean checkout sharing the same UserCache with `hidden = true` still succeeds via exact key.
    let ws_true = root.join("ws_true");
    write_proj(&ws_true, "true", "True.intro", "true");
    let out4 = run_leap(&ws_true, &["--no-olean", "-v", "build", "Proj.Read"]);
    assert!(out4.status.success(), "clean checkout with true should succeed:\n{}", output_text(&out4));
    assert!(
        output_text(&out4).contains("2 modules cached") && !output_text(&out4).contains("Built Proj.Read"),
        "expected Proj.Read exact cache hit in clean checkout:\n{}",
        output_text(&out4),
    );

    // 5. Transitive private proof-only edit (`pub_hash`, `meta_hash`, and `kernel_pub_hash` unchanged!) with prebuilt
    //    `Proj.Base` (`B2` exact hit, `Proj.Mid` iface hit over `B1`): `resolve_kernel_baseline` initially substitutes
    //    `B1` for `Proj.Base`, and `importModules` must restart without baselines so `Proj.ReadMid` observes `B2` and fails.
    let ws_base = root.join("ws_transitive");
    write_proj(&ws_base, "true", "id trivial", "true");
    let out5a = run_leap(&ws_base, &["--no-olean", "build", "Proj.Base"]);
    assert!(out5a.status.success(), "building Proj.Base failed:\n{}", output_text(&out5a));
    let out5b = run_leap(&ws_base, &["--no-olean", "build", "Proj.ReadMid"]);
    assert!(!out5b.status.success(), "transitive build over baseline candidate should fail:\n{}", output_text(&out5b));
    assert!(
        output_text(&out5b).contains("building again over the present artifacts"),
        "expected baseline restart in transitive build:\n{}",
        output_text(&out5b),
    );
    assert!(
        output_text(&out5b).contains("proof changed"),
        "expected 'proof changed' in transitive baseline restart build:\n{}",
        output_text(&out5b),
    );

    // 6. Privately-imported public def read at `level := .exported`: editing `Proj.PubLeaf` leaves `Proj.PrivWrap`'s
    //    public interface unchanged, yet `Proj.ReadExported` must rebuild and fail.
    fs::write(ws1.join("Proj/PubLeaf.lean"), "module\n@[expose] public def flag : Bool := false\n").unwrap();
    let out6 = run_leap(&ws1, &["--no-olean", "build", "Proj.ReadExported"]);
    assert!(!out6.status.success(), "exported-level dynamic import of private dep should fail:\n{}", output_text(&out6));
    assert!(
        output_text(&out6).contains("flag is false"),
        "expected 'flag is false' in exported-level build:\n{}",
        output_text(&out6),
    );
}

/// `build -v`, `--log-level=trace` and `--fail-level=trace` tell the `lean` command of each module, built or replayed, as
/// stock's Lake does (#897).
#[test]
fn verbose_builds_tell_lakes_lean_commands() {
    use std::fs;
    let fixture = Project::temporary("verbose_builds");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let lake = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    // With `over_lake`, Lake builds the project first, and leap takes its builds over.
    let commands = |name: &str, over_lake: bool| {
        let ws = root.join(format!("{name}-{over_lake}"));
        fs::create_dir_all(ws.join("Lib")).unwrap();
        // Other sources for each, so that leap's cache has no builds of them.
        let source = |file: &str, text: &str| fs::write(ws.join(file), format!("{text}-- {over_lake}\n")).unwrap();
        fs::write(ws.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        fs::write(ws.join("lakefile.toml"), "name = \"proj\"\ndefaultTargets = [\"Lib\"]\n[[lean_lib]]\nname = \"Lib\"\n\
            moreLeanArgs = [\"-DmaxRecDepth=600\"]\n[[require]]\nname = \"dep\"\npath = \"dep\"\n").unwrap();
        fs::create_dir_all(ws.join("dep/Dep")).unwrap();
        fs::write(ws.join("dep/lakefile.toml"), "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n").unwrap();
        source("dep/Dep/Quiet.lean", "def quiet := 1\n");
        source("dep/Dep.lean", "import Dep.Quiet\ndef dep := quiet\n");
        source("Lib/Basic.lean", "import Dep\ndef value := dep + 6\ntheorem later : value = 7 := sorry\n");
        // More modules than leap takes over one by one from an earlier build of the project.
        for i in 0..20 { source(&format!("Lib/Plain{i}.lean"), &format!("def plain{i} := {i}\n")); }
        let imports: String = (0..20).map(|i| format!("import Lib.Plain{i}\n")).collect();
        let write_root = |value: &str| source("Lib.lean", &format!("import Lib.Basic\n{imports}#eval {value}\n"));
        write_root("value");
        let converted = std::cell::Cell::new(0);
        let build_with = |own: bool, args: &[&str]| {
            let mut command = if own {
                let mut leap = Command::new(&leap);
                if !over_lake { leap.arg("--no-olean"); }
                leap.env("HOME", &leap_home).env("LEAP_BUILD_CACHE", run_cache());
                leap
            } else {
                Command::new(&lake)
            };
            let out = run_fixture_command(command.current_dir(&ws).arg("build").args(args).env("ELAN_HOME", &elan).env("LAKE_NO_CACHE", "1")
                .env("LEAP_NATIVE", "off").env("LEAP_NO_INSTR", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH"));
            let text = String::from_utf8_lossy(&out.stdout).replace(&*ws.to_string_lossy(), "WS");
            // Each module's row with the log below it, without the job's number and time, in the modules' order.
            let mut jobs: Vec<String> = Vec::new();
            let mut module = false;
            for line in text.lines() {
                if let Some((icon, rest)) = line.split_once(" [") {
                    let row = rest.split_once("] ").map_or(rest, |(_, row)| row).split(" (").next().unwrap();
                    // leap's words for Lake's builds that it takes over.
                    converted.set(converted.get() + usize::from(row.starts_with("Converted ")));
                    let row = &row.replace("Converted ", "Replayed ").replace("Converting ", "Replaying ");
                    module = ["Built ", "Replayed ", "Building ", "Replaying "].iter().any(|verb| row.starts_with(verb)) && !row.contains(':');
                    if module { jobs.push(format!("{icon} {row}")); }
                } else if line.starts_with("Some ") {
                    // The targets that failed, after the last job.
                    module = false;
                } else if module && ["trace: ", "info: ", "warning: ", "error: "].iter().any(|level| line.starts_with(level)) {
                    let job = jobs.last_mut().unwrap();
                    *job = format!("{job}\n{line}");
                }
            }
            jobs.sort();
            (out.status.success(), jobs)
        };
        if over_lake { build_with(false, &[]); }
        let build = |args: &[&str]| build_with(name == "leap", args);
        let fresh = build(&["-v"]);
        assert_eq!(converted.get() > 20, name == "leap" && over_lake, "{} converted", converted.get());
        let runs = [build(&["-v"]), build(&["--log-level=trace"]), build(&[]), build(&["--fail-level=trace"]), build(&["--fail-level=info"]), build(&["--wfail"])];
        // The rest is replayed when the root alone has changed.
        let changed = ["-v", "--log-level=trace", "--fail-level=trace"].iter().enumerate().map(|(i, arg)| {
            write_root(&format!("value + {i}"));
            build(&[arg])
        }).collect::<Vec<_>>();
        std::iter::once(fresh).chain(runs).chain(changed).collect::<Vec<_>>()
    };
    for over_lake in [false, true] {
        let stock = commands("stock", over_lake);
        assert!(stock[0].0 && stock[0].1.len() == 24 && stock[0].1.iter().all(|job| job.contains("trace: .> LEAN_PATH=")), "{stock:#?}");
        let leap = commands("leap", over_lake);
        let differ: Vec<_> = stock.iter().zip(&leap).enumerate().filter(|(_, (stock, leap))| stock != leap).map(|(run, (stock, leap))| {
            let only = |a: &[String], b: &[String]| a.iter().filter(|job| !b.contains(job)).cloned().collect::<Vec<_>>();
            (run, (stock.0, leap.0), only(&stock.1, &leap.1), only(&leap.1, &stock.1))
        }).collect();
        assert!(differ.is_empty(), "over Lake's build: {over_lake}. The run, its success, and the modules that differ, in stock and leap: {differ:#?}");
    }
}

/// `lean --server` finds the imports of a file outside any Lake project as Lean's does (#1053): in the project of its own
/// directory, or else through `LEAN_PATH`, whose projects don't configure the file. The projects are built by leap, and by
/// stock's Lake for both servers.
#[test]
fn lsp_files_outside_a_project_import_from_the_servers_directory_or_lean_path() {
    use std::fs;
    const SCRIPT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/lsp_outside_files.py");
    let fixture = Project::temporary("lsp_outside_files");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin");
    let shims = root.join("shims");
    fs::create_dir_all(&shims).unwrap();
    std::os::unix::fs::symlink(&leap, shims.join("lean")).unwrap();
    let run = |own: bool, command: &mut Command| {
        if own { command.env("HOME", &leap_home).env("LEAP_BUILD_CACHE", run_cache()); }
        if !command.get_envs().any(|(name, _)| name == "LAKE_NO_CACHE") { command.env("LAKE_NO_CACHE", "1"); }
        let out = run_fixture_command(command.env("ELAN_HOME", &elan).env("LEAP_NATIVE", "off")
            .env("LEAP_NO_INSTR", "1").env("TOOLCHAIN", env!("LEAN_TOOLCHAIN")).env("SYSROOT", stock.parent().unwrap()).env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH"));
        assert!(out.status.success(), "{command:?}:\n{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap()
    };
    let python = |args: &[&std::ffi::OsStr]| { let mut c = Command::new("python3"); c.args(["-B", SCRIPT]).args(args); c };
    let messages = |built_by_leap: bool, own: bool, lean: &std::path::Path| -> std::collections::BTreeMap<String, Vec<String>> {
        let projects = root.join(if built_by_leap { "leap" } else { "stock" });
        let project = projects.join("new-value");
        let source = project.join("Lib/Basic.lean");
        if !projects.exists() {
            run(false, &mut python(&["make".as_ref(), projects.as_ref()]));
            for project in run(false, &mut python(&["projects".as_ref()])).lines() {
                let by_leap = built_by_leap || project == "built-by-leap";
                run(by_leap, Command::new(if by_leap { leap.clone() } else { stock.join("lake") }).current_dir(projects.join(project)).arg("build"));
            }
            // A package at a Git revision, and one after it that differs in an option alone: the pin moves from the one to the other.
            let (package, pinned) = (projects.join("package"), projects.join("pinned"));
            let write = |file: std::path::PathBuf, text: &str| { fs::create_dir_all(file.parent().unwrap()).unwrap(); fs::write(file, text).unwrap(); };
            let git = |args: &[&str]| run(false, Command::new("git").current_dir(&package).args(["-c", "user.name=t", "-c", "user.email=t@t"]).args(args));
            let basic = fs::read_to_string(projects.join("new-option/Lib/Basic.lean")).unwrap();
            write(package.join("Package.lean"), &basic);
            for dir in [&package, &pinned] { write(dir.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")); }
            git(&["init", "-q"]);
            for revision in ["1000", "2000"] {
                write(package.join("lakefile.toml"), &format!("name = \"package\"\nleanOptions = {{maxRecDepth = {revision}}}\n[[lean_lib]]\nname = \"Package\"\n"));
                git(&["add", "."]);
                git(&["commit", "-qm", revision]);
                git(&["tag", revision]);
            }
            write(pinned.join("App.lean"), "import Package\n");
            let pin = |revision: &str| write(pinned.join("lakefile.toml"), &format!("name = \"pinned\"\ndefaultTargets = [\"App\"]\n\
                [[require]]\nname = \"package\"\ngit = \"{}\"\nrev = \"{revision}\"\n[[lean_lib]]\nname = \"App\"\n", package.display()));
            pin("1000");
            let lake = |project: &str, args: &[&str]| run(false, Command::new(stock.join("lake")).current_dir(projects.join(project)).args(args)
                .env("LAKE_NO_CACHE", "").env("LAKE_CACHE_DIR", root.join("lake-cache")).env("LAKE_ARTIFACT_CACHE", "true").env("LAKE_RESTORE_ARTIFACTS", "true"));
            lake("new-option", &["build"]);
            for (project, olean) in [("restored-value", ".lake/build/lib/lean/Lib/Basic"), ("pinned", ".lake/packages/package/.lake/build/lib/lean/Package")] {
                for args in [["build"], ["clean"], ["build"]] { lake(project, &args); }
                let trace = fs::read_to_string(projects.join(project).join(olean).with_extension("trace")).unwrap();
                assert!(trace.contains("\"inputs\": []"), "{trace}");
            }
            pin("2000");
            lake("pinned", &["update"]);
            // leap has built the value that this one changes to before, and has it in its cache. The changed source looks
            // older than its build.
            let built = fs::read(&source).unwrap();
            fs::write(&source, "def value := 88\n").unwrap();
            run(true, Command::new(&leap).current_dir(&project).arg("build"));
            fs::write(&source, built).unwrap();
            if !built_by_leap { run(false, Command::new(stock.join("lake")).current_dir(&project).arg("build")); }
            run(true, Command::new(&leap).current_dir(&project).arg("build"));
            run(false, &mut python(&["change".as_ref(), projects.as_ref()]));
            fs::File::options().append(true).open(&source).unwrap().set_modified(std::time::UNIX_EPOCH).unwrap();
            // leap has built the present sources of these too, whose `.olean` files are older: what Lake's trace says of one does
            // not tell, since the source is the same, or none is named after Lake has restored the build from its artifact cache.
            for changed in ["restored-value", "new-option", "pinned"] { run(true, Command::new(&leap).current_dir(projects.join(changed)).arg("build")); }
            // An `.olean` of another version of Lean, over the same source that leap has built.
            let other = projects.join("other-version");
            run(true, Command::new(&leap).current_dir(&other).arg("build"));
            if built_by_leap { run(false, Command::new(stock.join("lake")).current_dir(&other).arg("build")); }
            let olean = other.join(".lake/build/lib/lean/Lib/Basic.olean");
            let mut bytes = fs::read(&olean).unwrap();
            bytes[40..80].fill(b'0');
            fs::remove_file(&olean).unwrap();
            fs::write(&olean, bytes).unwrap();
        }
        let set = || fs::read_to_string(project.join(".lake/leap/set/modules.txt")).unwrap();
        let before = set();
        let told = serde_json::from_str(&run(own, &mut python(&[lean.as_ref(), projects.as_ref()]))).unwrap();
        assert_eq!(set(), before, "a refused project keeps its builds");
        told
    };
    let expected = messages(false, false, &stock.join("lean"));
    for built_by_leap in [true, false] {
        let mut told = messages(built_by_leap, true, &shims.join("lean"));
        // leap has the modules of one project at a time, and no build that its sources have left behind. It says so.
        for (case, value, refusal) in [
            ("modules of two projects", "49", ["several Lake projects", "`OnlyB` from ROOT/b/"]),
            ("another project for the package", "51", ["several Lake projects", "`Dep` from ROOT/other/"]),
            ("imports that changed since the build", "7", ["ROOT/new-import, ", "has changed since it was built"]),
            ("a value that changed since the build", "7", ["ROOT/new-value, ", "has changed since it was built"]),
            ("a value that changed since Lake restored the build", "7", ["ROOT/restored-value, ", "has changed since it was built"]),
            ("an option that changed since the build", "1000", ["ROOT/new-option, ", "has changed since it was built"]),
            ("a package's option that changed with its revision", "1000", ["ROOT/pinned, ", "has changed since it was built"]),
            ("a build of another version of Lean", "failed to read file 'ROOT/other-version/.lake/build/lib/lean/Lib/Basic.olean', incompatible header",
                ["ROOT/other-version, ", "has changed since it was built"]),
        ] {
            assert_eq!(expected[case], [value]);
            let refused = told.insert(case.to_owned(), expected[case].clone()).unwrap();
            assert!(refused.len() == 1 && refusal.iter().all(|text| refused[0].contains(text)), "{case}: {refused:?}");
        }
        // Lean doesn't see that the first project is built.
        let case = "a project that only leap has built, before another";
        assert_eq!((&expected[case][..], &told[case][..]), (&["42".to_owned()][..], &["7".to_owned()][..]));
        told.insert(case.to_owned(), expected[case].clone());
        assert_eq!(told.len(), expected.len());
        let differ: Vec<_> = expected.iter().filter(|(case, messages)| told.get(*case) != Some(messages))
            .map(|(case, messages)| (case, messages, told.get(case))).collect();
        assert!(differ.is_empty(), "built by leap: {built_by_leap}. The case, stock's messages and leap's: {differ:#?}");
    }
}

/// Commands of most kinds cut off after each of their words, as they are while they are typed: what isn't there yet must not
/// end the file's process (#1789).
#[test]
fn lsp_half_typed_commands_are_elaborated() {
    const SCRIPT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/lsp_half_typed.py");
    let fixture = Project::temporary("lsp_half_typed");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let lean = root.join("bin/lean");
    std::os::unix::fs::symlink(&leap, &lean).unwrap();
    let files = root.join("files");
    std::fs::create_dir(&files).unwrap();
    std::fs::write(files.join("lean-toolchain"), env!("LEAN_TOOLCHAIN")).unwrap();
    let out = run_fixture_command(Command::new("python3").args(["-B", SCRIPT]).args([&lean, &files])
        .env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache()).env("LEAP_NATIVE", "off")
        .env("LEAP_NO_INSTR", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH"));
    let (shown, errors) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(out.status.success(), "{shown}\n{errors}");
    let result: serde_json::Value = serde_json::from_str(&shown).unwrap();
    assert!(result["states"].as_u64() > Some(1000), "{shown}");
    assert_eq!(result["failed"], serde_json::json!([]), "{errors}");
}

/// Files of one project open at the same time as in stock's server while the server builds the imports of each (#1087),
/// which adds to the project's dependency set and to its modules under the files that are opening.
#[test]
fn lsp_files_opened_together_each_open_over_their_own_imports() {
    use std::fs;
    const SCRIPT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/lsp_files_opened_together.py");
    let fixture = Project::temporary("lsp_files_opened_together");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin");
    let shims = root.join("shims");
    fs::create_dir_all(&shims).unwrap();
    std::os::unix::fs::symlink(&leap, shims.join("lean")).unwrap();
    let run = |command: &mut Command, own: bool| -> Vec<u8> {
        command.env("ELAN_HOME", &elan).env("LAKE_NO_CACHE", "1").env("LEAP_NATIVE", "off").env("LEAP_NO_INSTR", "1")
            .env("TOOLCHAIN", env!("LEAN_TOOLCHAIN")).env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        if own { command.env("HOME", &leap_home).env("LEAP_BUILD_CACHE", run_cache()); }
        let out = run_fixture_command(command);
        assert!(out.status.success(), "{command:?}:\n{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        out.stdout
    };
    let messages = |lean: &std::path::Path, own: bool| -> std::collections::BTreeMap<String, Vec<Vec<String>>> {
        let dir = root.join(if own { "leap" } else { "stock" });
        run(Command::new("python3").args(["-B", SCRIPT, "make"]).arg(&dir), false);
        // Stock's `lean --server` runs `lake setup-file` per file in parallel with no workspace lock, and Lake's
        // `Manifest.save` writes `lake-manifest.json` non-atomically (`IO.FS.writeFile`), so concurrent openings in a
        // manifest-less project race on a truncated manifest. Pre-create stock's manifest with `lake update`; leave
        // leap without one to exercise its workspace lock.
        if !own {
            run(Command::new(stock.join("lake")).current_dir(&dir).arg("update"), false);
        }
        let stdout = run(Command::new("python3").args(["-B", SCRIPT]).arg(lean).arg(&dir), own);
        serde_json::from_slice(&stdout).unwrap()
    };
    let expected = messages(&stock.join("lean"), false);
    assert_eq!(expected["one server"], (100..108).map(|n| vec![n.to_string()]).collect::<Vec<_>>());
    assert_eq!(messages(&shims.join("lean"), true), expected);
    let leap_manifest = fs::read_to_string(root.join("leap/lake-manifest.json")).expect("leap wrote lake-manifest.json");
    assert!(serde_json::from_str::<serde_json::Value>(&leap_manifest).is_ok(), "invalid leap manifest: {leap_manifest}");
}

/// `lake setup-file` names the build of every import also after a change that none of them sees, for which a build keeps them as they
/// are: right after the change and after a build. A file checked with its output has stock's messages.
#[test]
fn setup_file_names_the_builds_of_kept_imports() {
    use std::fs;
    let fixture = Project::temporary("setup_file_kept");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let shims = root.join("shims");
    fs::create_dir(&shims).unwrap();
    for name in ["lake", "lean"] { std::os::unix::fs::symlink(env!("CARGO_BIN_EXE_leap-elab"), shims.join(name)).unwrap(); }
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin");
    let messages = |bin: &std::path::Path, name: &str| {
        let app = root.join(name);
        let base = |hidden: u32| format!("module\n@[expose] public def base : Nat := 1\ndef hidden : Nat := {hidden}\n");
        for (file, text) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.toml", "name = \"app\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\n"),
            ("App.lean", "module\npublic import App.Top\n"),
            ("App/Base.lean", &base(1)),
            ("App/Mid.lean", "module\npublic import App.Base\n@[expose] public def mid : Nat := base + 1\n"),
            ("App/Top.lean", "module\npublic import App.Mid\n@[expose] public def top : Nat := mid + 1\n"),
            ("Scratch.lean", "import App.Top\n#eval top\n#print axioms top\n"),
        ] {
            let file = app.join(file);
            fs::create_dir_all(file.parent().unwrap()).unwrap();
            fs::write(file, text).unwrap();
        }
        let run = |program: &str, args: &[&str]| {
            let mut command = Command::new(bin.join(program));
            command.current_dir(&app).args(args).env("ELAN_HOME", &elan).env("LAKE_NO_CACHE", "1").env("LEAP_NATIVE", "off").env("LEAP_NO_INSTR", "1")
                .env_remove("LEAP_BUILD_LANES").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
            if bin == shims { command.env("HOME", &leap_home).env("LEAP_BUILD_CACHE", root.join("cache")); }
            let out = run_fixture_command(&mut command);
            let (stdout, stderr) = (String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned());
            assert!(out.status.success(), "{name}, {program} {args:?}:\n{stdout}\n{stderr}");
            stdout
        };
        let check = || {
            fs::write(app.join("setup.json"), run("lake", &["setup-file", "Scratch.lean"])).unwrap();
            run("lake", &["env", "lean", "--setup", "setup.json", "Scratch.lean"])
        };
        run("lake", &["build"]);
        let built = check();
        fs::write(app.join("App/Base.lean"), base(2)).unwrap();
        let changed = check();
        fs::write(app.join("App/Base.lean"), base(3)).unwrap();
        run("lake", &["build"]);
        [built, changed, check()]
    };
    assert_eq!(messages(&shims, "leap"), messages(&stock, "stock"));
    drop(leap);
}

/// `leap build` takes Lake's builds from the directory that each package configures (#1131): the project's here, and that of a
/// package beside it.
#[test]
fn lake_builds_are_taken_from_each_packages_directory() {
    use std::fs;
    let fixture = Project::temporary("lake_builds_custom_directories");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let lake = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let run = |command: &mut Command| -> String {
        let out = run_fixture_command(command.current_dir(root.join("app")).arg("build").env("ELAN_HOME", &elan).env("LAKE_NO_CACHE", "1")
            .env("LEAP_NATIVE", "off").env("LEAP_NO_INSTR", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH"));
        let text = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "{command:?}:\n{text}");
        text
    };
    for (package, options, library, text) in [
        ("app", "buildDir = \"artifacts\"\nleanLibDir = \"oleans\"\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n", "App", "import Dep\ndef app := dep + 1\n"),
        ("dep", "buildDir = \"out\"\n", "Dep", "def dep := 1\n"),
    ] {
        let dir = root.join(package);
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        fs::write(dir.join("lakefile.toml"), format!("name = \"{package}\"\ndefaultTargets = [\"{library}\"]\n{options}[[lean_lib]]\nname = \"{library}\"\n")).unwrap();
        fs::write(dir.join(format!("{library}.lean")), text).unwrap();
    }
    run(&mut Command::new(&lake));
    assert!(root.join("app/artifacts/oleans/App.olean").is_file() && root.join("dep/out/lib/lean/Dep.olean").is_file());
    let leap_build = || run(Command::new(&leap).env("HOME", &leap_home).env("LEAP_BUILD_CACHE", root.join("cache")));
    let taken = |text: &str, modules: &str| text.contains(&format!("{modules} from stock .olean files"));
    let first = leap_build();
    assert!(taken(&first, "2 modules"), "{first}");
    // A source that changed since is built.
    fs::write(root.join("app/App.lean"), "import Dep\ndef app := dep + 2\n").unwrap();
    let edited = leap_build();
    assert!(edited.contains("Built App") && !edited.contains("from stock .olean files"), "{edited}");
}

/// A project and its package each have a module `Shared`, both built by Lake, whose check of its builds finds one of them by the
/// name: the first library's. The other one is built from its source, be it the package's library's or the root of the project's
/// executable.
#[test]
fn lake_builds_of_another_packages_module_are_not_taken() {
    use std::fs;
    let fixture = Project::temporary("lake_builds_shared_name");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let lake = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    for (case, library, target, value) in [
        ("libraries", "[[lean_lib]]\nname = \"App\"\nroots = [\"Shared\"]\n", "dep/Lib", 20),
        ("an executable", "[[lean_exe]]\nname = \"App\"\nroot = \"Shared\"\n", "+Shared", 10),
    ] {
        let dir = root.join(case);
        for (package, own, config, value) in [
            ("app", dir.join("app"), format!("buildDir = \"artifacts\"\n[[require]]\nname = \"dep\"\npath = \"../lib\"\n{library}"), 10),
            ("dep", dir.join("lib"), "buildDir = \"objects\"\n[[lean_lib]]\nname = \"Lib\"\nroots = [\"Shared\"]\n".into(), 20),
        ] {
            fs::create_dir_all(&own).unwrap();
            fs::write(own.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
            fs::write(own.join("lakefile.toml"), format!("name = \"{package}\"\n{config}")).unwrap();
            fs::write(own.join("Shared.lean"), format!("def shared := {value}\n#eval shared\n")).unwrap();
        }
        let build = |program: &std::path::Path, target: &str| -> String {
            let out = run_fixture_command(Command::new(program).current_dir(dir.join("app")).args(["build", target]).env("ELAN_HOME", &elan)
                .env("HOME", &leap_home).env("LEAP_BUILD_CACHE", dir.join("cache")).env("LAKE_NO_CACHE", "1")
                .env("LEAP_NATIVE", "off").env("LEAP_NO_INSTR", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH"));
            let text = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
            assert!(out.status.success(), "{case}: {program:?} build {target}:\n{text}");
            text
        };
        let says = |text: &str| text.contains(&format!("Shared.lean:2:0: {value}")) && !text.contains(&format!("Shared.lean:2:0: {}", 30 - value));
        for target in ["+Shared", "dep/Lib"] { build(&lake, target); }
        assert!(dir.join("app/artifacts/lib/lean/Shared.olean").is_file() && dir.join("lib/objects/lib/lean/Shared.olean").is_file());
        let (stock, ours) = (build(&lake, target), build(&leap, target));
        assert!(says(&stock) && says(&ours), "{case}: {stock}\n{ours}");
    }
}

/// Lake reads the first build's lakefiles, when a dependency has no manifest entry yet, and leap may read them itself later. Both lead to
/// the same keys for a library or package with `plugins` or `dynlibs`: nothing is built again after a change of the workspace's lakefile,
/// from a terminal with another PATH, by `lake env lean`, or by `lake exe`.
#[test]
fn a_dependency_with_plugins_stays_built() {
    use std::fs;
    let fixture = Project::temporary("dependency_plugin");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let app_lakefile = "name = \"app\"\n[[require]]\nname = \"dep\"\npath = \"dep\"\n[[lean_lib]]\nname = \"App\"\n[[lean_exe]]\nname = \"main\"\nroot = \"Main\"\n";
    for (case, package, library) in [
        ("plugins", "", "plugins = [\"Plugin:shared\"]\n"),
        ("dynlibs", "", "dynlibs = [\"Plugin:shared\"]\n"),
        ("package", "plugins = [\"other/Other:shared\"]\n", ""),
    ] {
        let app = root.join(case);
        for (file, text) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n").to_owned()),
            ("lakefile.toml", app_lakefile.to_owned()),
            ("App.lean", format!("import Low\ndef app := low\n-- {case}\n")),
            ("Main.lean", "import App\ndef main : IO Unit := IO.println app\n".to_owned()),
            ("dep/lakefile.toml", format!("name = \"dep\"\n{package}[[require]]\nname = \"other\"\npath = \"../other\"\n[[lean_lib]]\nname = \"Plugin\"\n[[lean_lib]]\nname = \"Low\"\n{library}")),
            ("dep/Plugin.lean", "def plugin := 1\n".to_owned()),
            ("dep/Low.lean", format!("def low := 1\n-- {case}\n")),
            ("other/lakefile.toml", "name = \"other\"\n[[lean_lib]]\nname = \"Other\"\n".to_owned()),
            ("other/Other.lean", "def other := 1\n".to_owned()),
        ] {
            let file = app.join(file);
            fs::create_dir_all(file.parent().unwrap()).unwrap();
            fs::write(file, text).unwrap();
        }
        let run = |more_path: &str, args: &[&str]| {
            let path = format!("{}{more_path}", std::env::var("PATH").unwrap());
            let out = run_fixture_command(Command::new(&leap).current_dir(&app).args(args).env("PATH", path).env("HOME", &leap_home).env("ELAN_HOME", &elan)
                .env("LEAP_BUILD_CACHE", run_cache()).env("LAKE_NO_CACHE", "1").env("LEAP_NATIVE", "off").env("LEAP_NO_INSTR", "1")
                .env_remove("LEAP_BUILD_LANES").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH"));
            let text = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
            assert!(out.status.success(), "{case}, {args:?}: {text}");
            text
        };
        let text = run("", &["build", "App"]);
        assert!(text.contains("Built Low") && text.contains("Built App"), "{case}: {text}");
        let stays = |what: &str, text: String| assert!(!text.contains("Built Low") && !text.contains("Built App"), "{case}, {what}: {text}");
        stays("again", run("", &["build", "App"]));
        stays("another PATH", run(":/opt/elsewhere", &["build", "App"]));
        fs::write(app.join("lakefile.toml"), format!("{app_lakefile}[[lean_lib]]\nname = \"Later\"\n")).unwrap();
        stays("a new library", run("", &["build", "App"]));
        run("", &["env", "lean", "App.lean"]);
        run("", &["exe", "main"]);
        stays("after lake env lean and lake exe", run("", &["build", "App"]));
    }
}

/// The plugins of a library run before each of its modules, as with Lake: what they register (linters, attributes, options) works
/// though the module imports none of them, a changed plugin builds the library's modules again and those of no other library,
/// `lake lean` of a file loads them and `lean` does not. A module and a plugin that declare a function of one name have each
/// its own.
#[test]
fn a_librarys_plugins_run_as_with_lake() {
    use std::fs;
    let fixture = Project::temporary("lean_plugins");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    let make = |name: &str| {
        let app = root.join(name);
        for (file, text) in [
            ("lean-toolchain", toolchain), ("dep/lean-toolchain", toolchain),
            ("lakefile.toml", "name = \"app\"\n[[require]]\nname = \"dep\"\npath = \"dep\"\n[[lean_lib]]\nname = \"Words\"\n[[lean_lib]]\nname = \"ModPlugin\"\n\
                [[lean_lib]]\nname = \"Opts\"\nplugins = [\"Words:shared\"]\nleanOptions.plug.word = \"bar\"\n\
                [[lean_lib]]\nname = \"FromDep\"\nplugins = [\"dep/DepPlugin:shared\", \"dep/DepModPlugin:shared\", \"dep/OrderPlugin:shared\", \"Words:shared\"]\n\
                [[lean_lib]]\nname = \"Imports\"\nplugins = [\"Words:shared\"]\n\
                [[lean_lib]]\nname = \"Mod\"\nplugins = [\"+ModPlugin:dynlib\"]\n\
                [[lean_lib]]\nname = \"TwoPlugin\"\nroots = [\"TwoPluginExtra\", \"TwoPlugin\"]\n\
                [[lean_lib]]\nname = \"Two\"\nplugins = [\"TwoPlugin:shared\"]\n\
                [[lean_exe]]\nname = \"runner\"\nroot = \"Runner\"\nplugins = [\"Words:shared\"]\n\
                [[lean_lib]]\nname = \"FamilyPlugin\"\nglobs = [\"FamilyPlugin.Sub\"]\nlibName = \"app_FamilyPlugin_Sub\"\n\
                [[lean_lib]]\nname = \"OfFamily\"\nplugins = [\"FamilyPlugin:shared\"]\n\
                [[lean_lib]]\nname = \"Users\"\n"),
            // The library's only module, which its shared library is named for.
            ("FamilyPlugin/Sub.lean", "import Lean\nopen Lean\ninitialize registerBuiltinAttribute { name := `submark, descr := \"m\", add := fun n _ _ => logInfo m!\"sub: {n}\" }\n"),
            ("OfFamily.lean", "@[submark] def family := 1\n"),
            ("dep/lakefile.toml", "name = \"dep\"\n[[lean_lib]]\nname = \"DepPlugin\"\n[[lean_lib]]\nname = \"DepModPlugin\"\n[[lean_lib]]\nname = \"OrderPlugin\"\n[[lean_lib]]\nname = \"DepLib\"\nplugins = [\"DepPlugin:shared\"]\n"),
            ("dep/DepPlugin.lean", "import Lean\nopen Lean\ndef helper (n : Nat) : String := s!\"dep helper {n}\"\n\
                initialize registerBuiltinAttribute { name := `depmark, descr := \"m\", add := fun n _ _ => logInfo m!\"{n}: {helper 1}\" }\n\
                builtin_initialize steps : IO.Ref Nat ← IO.mkRef 1\ninitialize steps.modify (· * 10)\nbuiltin_initialize steps.modify (· + 1)\n\
                builtin_initialize registerBuiltinAttribute { name := `depbuiltin, descr := \"m\", add := fun n _ _ => do logInfo m!\"{n}: {← steps.get} steps\" }\n"),
            ("dep/DepModPlugin.lean", "module\npublic import Lean.Elab.Command\npublic meta import Lean.Elab.Command\nopen Lean Elab Command\n\
                meta initialize do\n  let rest := (← lintersRef.get).any (·.name == `depRest)\n  \
                  addLinter { run := fun stx => do if stx.isOfKind ``Lean.Parser.Command.declaration then logInfo m!\"dep mod plugin after the rest: {rest}\" }\n\
                initialize addLinter { name := `depRest, run := fun _ => pure () }\n"),
            // Two initializers of one command have one place in the source.
            ("dep/OrderPlugin.lean", "import Lean\nopen Lean\nbuiltin_initialize trail : IO.Ref (List String) ← IO.mkRef []\n\
                macro \"builtinFirst\" a:str b:str : command => do\n  let a ← `(command| builtin_initialize trail.modify (· ++ [$a]))\n  \
                  let b ← `(command| initialize trail.modify (· ++ [$b]))\n  return ⟨mkNullNode #[a.raw, b.raw]⟩\n\
                macro \"builtinLast\" a:str b:str : command => do\n  let a ← `(command| initialize trail.modify (· ++ [$a]))\n  \
                  let b ← `(command| builtin_initialize trail.modify (· ++ [$b]))\n  return ⟨mkNullNode #[a.raw, b.raw]⟩\n\
                builtinFirst \"1\" \"2\"\nbuiltinLast \"3\" \"4\"\n\
                initialize registerBuiltinAttribute { name := `trailmark, descr := \"m\", add := fun n _ _ => do logInfo m!\"{n}: {← trail.get}\" }\n"),
            ("dep/DepLib.lean", "@[depmark, depbuiltin] def inDep := 1\n"),
            ("Words/Default.lean", "def defaultWord := \"foo\"\n"),
            // Its root only imports.
            ("Words.lean", "import Words.Linter\n"),
            ("Words/Linter.lean", "import Lean.Elab.Command\nimport Words.Default\nopen Lean Elab Command\n\
                register_option plug.word : String := { defValue := defaultWord }\n\
                def says (n : Nat) : String := s!\"words {n}\"\n\
                def wordLinter : Linter where\n  run := fun stx => do\n    let w := (plug.word.get (← getOptions)).toName\n    \
                  if let some id := stx.find? fun s => s.isIdent && s.getId == w then logErrorAt id m!\"{says 1}: {w}\"\n\
                initialize addLinter wordLinter\n\
                initialize registerBuiltinAttribute { name := `optmark, descr := \"m\", add := fun n _ _ => logInfo m!\"{says 2}: {n}\" }\n"),
            // What is not `meta` is initialized before what is.
            ("ModPlugin.lean", "module\npublic import Lean.Elab.Command\npublic meta import Lean.Elab.Command\nopen Lean Elab Command\n\
                meta def seen (s : String) : CommandElabM Unit := logInfo m!\"mod plugin: {s}\"\n\
                meta initialize do\n  let rest := (← lintersRef.get).any (·.name == `modRest)\n  \
                  addLinter { run := fun stx => do if stx.isOfKind ``Lean.Parser.Command.declaration then seen s!\"a declaration, after the rest: {rest}\" }\n\
                initialize addLinter { name := `modRest, run := fun _ => pure () }\n"),
            // Lean initializes one root alone, the module of the library's name.
            ("TwoPlugin.lean", "import Lean.Elab.Command\nopen Lean Elab Command\ninitialize addLinter { run := fun _ => logInfo \"two plugin: main\" }\n"),
            ("TwoPluginExtra.lean", "import Lean.Elab.Command\nopen Lean Elab Command\ninitialize addLinter { run := fun _ => logInfo \"two plugin: extra\" }\n"),
            ("Two.lean", "def two := 1\n"),
            ("Runner.lean", "@[optmark] def main : IO Unit := pure ()\n"),
            ("Opts.lean", "import Opts.Good\n@[optmark] def opts := 1\n"),
            ("Opts/Good.lean", "def foo := 2\nset_option plug.word \"foo\"\n#check 1\n"),
            // Its own `helper`, beside that of the plugin of another package.
            ("FromDep.lean", "def helper (n : Nat) : String := s!\"my own {n}\"\n@[depmark, optmark, trailmark] def baz := helper 7\n#eval baz\n"),
            ("Imports.lean", "import Words\n@[optmark] def fine := says 4\n#eval fine\n"),
            ("Mod.lean", "module\npublic def d := 1\n"),
            ("Users.lean", "import Opts\nimport Mod\nimport DepLib\ndef foo2 := foo + d + inDep\n#eval foo2\n"),
        ] {
            let path = app.join(file);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        }
        app
    };
    let (ours, theirs) = (make("ours"), make("theirs"));
    // A command's exit status, its messages, and the modules it built.
    let run_with = |bin: &std::path::Path, app: &std::path::Path, args: &[&str]| {
        let out = run_fixture_command(Command::new(bin).current_dir(app).args(args).env("HOME", &leap_home).env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache()).env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false").env("LEAP_NATIVE", "off").env("LEAP_NO_INSTR", "1")
            .env_remove("LEAP_BUILD_LANES").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH"));
        let text = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)).replace(&format!("{}/", app.display()), "").replace("dep/DepLib", "DepLib");
        let mut messages: Vec<String> = text.lines().filter(|l| l.contains(".lean:") && !l.starts_with("trace")).map(str::to_owned).collect();
        messages.sort();
        let mut built: Vec<String> = text.lines().filter(|l| l.contains("Built ") || l.contains("Building ")).filter_map(|l| {
            let name = l.split_once("Built ").or_else(|| l.split_once("Building "))?.1.split(' ').next()?;
            (!name.contains(':') && name.chars().next().is_some_and(char::is_uppercase)).then(|| name.to_owned())
        }).collect();
        built.sort();
        (out.status.success(), messages, built, text)
    };
    let run = |app: &std::path::Path, args: &[&str]| run_with(if app == ours { &leap } else { &stock }, app, args);
    let same = |what: &str, args: &[&str]| {
        let mut leap_args = args.to_vec();
        if args[0] == "build" {
            leap_args.insert(1, "--no-olean");
            // Lake 4.37 builds a plugin of several libraries more than once at the same time, which can fail.
            let (built, .., text) = run(&theirs, &["build", "Words:shared", "+ModPlugin:dynlib", "DepPlugin:shared", "DepModPlugin:shared", "OrderPlugin:shared", "TwoPlugin:shared", "FamilyPlugin:shared"]);
            assert!(built, "{what}: {text}");
        }
        let (mut l, s) = (run(&ours, &leap_args), run(&theirs, args));
        l.2.retain(|m| !m.contains("Plugin") && !m.starts_with("Words"));
        assert_eq!((l.0, &l.1), (s.0, &s.1), "{what}:\n{}\n{}", l.3, s.3);
        assert!(!l.1.is_empty() || l.0, "{what}: {}", l.3);
        if args[0] == "build" { assert_eq!(l.2, s.2, "{what}:\n{}\n{}", l.3, s.3); }
        l
    };
    let edit = |file: &str, from: &str, to: &str| for app in [&ours, &theirs] {
        let text = fs::read_to_string(app.join(file)).unwrap();
        assert!(text.contains(from), "{file}");
        fs::write(app.join(file), text.replace(from, to)).unwrap();
    };
    for library in ["Opts", "FromDep", "Imports", "Mod", "Two", "OfFamily", "+Runner", "Users"] { same(library, &["build", library]); }
    let all = ["build", "Opts", "FromDep", "Imports", "Mod", "Two", "OfFamily", "+Runner", "Users"];
    let (built, _, again, text) = same("again", &all);
    assert!(built && again.is_empty() && text.contains("two plugin: main") && text.contains("inDep: 11 steps") && text.contains("after the rest: true")
        && text.contains("baz: [1, 2, 3, 4]") && text.contains("sub: family"), "{text}");
    // Over stock's build of the plugins, which doesn't have the order of their initializers.
    let mixed = make("mixed");
    // Modules that no cache has leap's own build of.
    for plugin in ["DepPlugin", "DepModPlugin", "OrderPlugin"] {
        let file = mixed.join(format!("dep/{plugin}.lean"));
        let text = fs::read_to_string(&file).unwrap();
        fs::write(file, format!("{text}-- {}\n", root.display())).unwrap();
    }
    let (built, .., text) = run_with(&stock, &mixed, &["build", "Words:shared", "DepPlugin:shared", "DepModPlugin:shared", "OrderPlugin:shared"]);
    assert!(built, "{text}");
    let (built, .., text) = run_with(&leap, &mixed, &["build", "--olean-only", "dep/OrderPlugin"]);
    assert!(!built && text.contains("don't tell the order"), "{text}");
    let (built, messages, _, text) = run_with(&leap, &mixed, &["build", "FromDep"]);
    assert_eq!((built, messages), { let (built, messages, ..) = run(&theirs, &["build", "FromDep"]); (built, messages) }, "{text}");
    // Over the plugin of the other package as it was built before.
    edit("FromDep.lean", "helper 7", "helper 8");
    let messages = same("over a built plugin", &["build", "FromDep"]).1;
    assert!(["my own 8", "dep mod plugin after the rest: true"].iter().all(|text| messages.iter().any(|m| m.contains(text))), "{messages:?}");
    // In the editor.
    let messages = |app: &std::path::Path, server: &[&std::ffi::OsStr]| {
        let out = run_fixture_command(Command::new("python3").args(["-B", concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/lsp_plugins.py")]).arg(app).args(server)
            .env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache()).env("LAKE_NO_CACHE", "1").env("LEAP_NATIVE", "off")
            .env("LEAP_NO_INSTR", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH"));
        assert!(out.status.success(), "{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        serde_json::from_slice::<serde_json::Value>(&out.stdout).unwrap()
    };
    let (l, s) = (messages(&ours, &[leap.as_ref(), "serve".as_ref()]), messages(&theirs, &[stock.as_ref(), "serve".as_ref()]));
    assert_eq!(l, s);
    assert!(l["Opts.lean"].to_string().contains("words 1: bar") && l["Words/Default.lean"].as_array().unwrap().is_empty(), "{l}");
    // The plugin's error stops the module, and what `lean` is not told of does nothing.
    edit("Opts/Good.lean", "foo := 2", "bar := 2\ndef foo := 2");
    assert!(!same("a linter's error", &["build", "Opts"]).0);
    assert!(!same("lake lean", &["lean", "Opts/Good.lean"]).0);
    assert!(!same("lean", &["env", "lean", "Opts/Good.lean"]).1.iter().any(|m| m.contains("words 1")));
    // A function of the plugin alone, in a module that it imports, and in the plugin.
    edit("Opts/Good.lean", "bar := 2\n", "bat := 2\n");
    edit("Words/Linter.lean", "s!\"words {n}\"", "s!\"WORDS {n}\"");
    let (built, messages, _, text) = same("the plugin edited", &all);
    assert!(built && messages.iter().any(|m| m.contains("WORDS 2: opts")), "{text}");
    edit("Words/Default.lean", "\"foo\"", "\"fine\"");
    assert!(!same("a module of the plugin edited", &["build", "Imports"]).0);

    // Lake runs the plugin's function for a module's own of the same package and name: here each has its own.
    fs::write(ours.join("Imports.lean"), "def says (n : Nat) : String := s!\"my own {n}\"\n@[optmark] def own := says 4\n#eval own\n").unwrap();
    let (built, messages, _, text) = run(&ours, &["build", "--no-olean", "Imports"]);
    assert!(built && messages == ["info: Imports.lean:2:2: WORDS 2: own", "info: Imports.lean:3:0: \"my own 4\""], "{text}");
}

/// A library builds without the plugins that leap can't load, with a warning that says why, and without the shared libraries of the
/// workspace's Lean code among its `dynlibs`. A change of a native `dynlib` rebuilds it.
#[test]
fn a_library_builds_without_what_leap_does_not_load() {
    use std::fs;
    let fixture = Project::temporary("lean_plugin");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    for lakefile in [
        ("lakefile.toml", "name = \"app\"\ndefaultTargets = [\"App\"]\n[[require]]\nname = \"dep\"\npath = \"dep\"\n\
            [[lean_lib]]\nname = \"Plugin\"\n[[lean_lib]]\nname = \"Extra\"\n[[lean_lib]]\nname = \"Other\"\nroots = [\"Extra\"]\n\
            [[lean_lib]]\nname = \"Warned\"\nplugins = [\"dep/Plugin:shared\", \"Other:shared\", \"Apart:shared\"]\n\
            [[lean_lib]]\nname = \"Apart\"\nlibName = \"app_Apart_Sub\"\n\
            [[lean_lib]]\nname = \"Absent\"\n[[lean_lib]]\nname = \"OfAbsent\"\nplugins = [\"Absent:shared\"]\n\
            [[lean_lib]]\nname = \"Broken\"\n[[lean_lib]]\nname = \"OfBroken\"\nplugins = [\"Broken:shared\"]\n\
            [[lean_lib]]\nname = \"App\"\ndynlibs = [\"app/Extra:shared\", \"+Plugin.Words:dynlib\"]\n"),
        ("lakefile.lean", "import Lake\nopen Lake DSL\npackage app\nlean_lib Plugin\nlean_lib Extra\n\
            target native pkg : Dynlib := do\n  let c ← inputTextFile (pkg.dir / \"native.c\")\n  \
              let o ← buildO (pkg.buildDir / \"native.o\") c #[] #[\"-fPIC\"] \"cc\"\n  \
              buildSharedLib \"native\" (pkg.buildDir / \"libnative.so\") #[o] #[] #[] #[] \"cc\"\n\
            library_facet other (lib : LeanLib) : Dynlib := do\n  let c ← inputTextFile (lib.pkg.dir / \"other.c\")\n  \
              let o ← buildO (lib.pkg.buildDir / \"other.o\") c #[] #[\"-fPIC\"] \"cc\"\n  \
              buildSharedLib \"other\" (lib.pkg.buildDir / \"libother.so\") #[o] #[] #[] #[] \"cc\"\n\
            @[default_target]\nlean_lib App where\n  plugins := #[native]\n  dynlibs := #[`@app/Extra:shared, `@/Extra:other, `@/+Plugin.Words:dynlib, native]\n"),
    ] {
        let app = root.join(lakefile.0.replace('.', "-"));
        for dir in ["Plugin", "Apart", "dep"] { fs::create_dir_all(app.join(dir)).unwrap(); }
        for (file, text) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            lakefile,
            ("dep/lakefile.toml", "name = \"dep\"\n[[lean_lib]]\nname = \"Plugin\"\n"),
            ("dep/Plugin.lean", "#eval (throw (IO.userError \"built\") : IO Unit)\n"),
            ("Warned.lean", "def warned := 1\n"),
            // The library doesn't link the module that its name stands for.
            ("Apart.lean", "def apart := 1\n"), ("Apart/Sub.lean", "def sub := missing\n"),
            ("Broken.lean", "def broken := missing\n"),
            ("OfAbsent.lean", "def ofAbsent := \"checked\"\n#eval ofAbsent ++ \" alone\"\n"),
            ("OfBroken.lean", "def ofBroken := \"checked\"\n#eval ofBroken ++ \" alone\"\n"),
            ("native.c", "int native_answer(void) { return 1; }\n"),
            ("other.c", "int other_answer(void) { return 1; }\n"),
            ("Plugin.lean", "import Plugin.Words\ndef plugin := words\n"),
            ("Plugin/Words.lean", "def words := 1\n"),
            ("Extra.lean", "def extra := 1\n"),
            ("App.lean", "def app := 1\n"),
        ] {
            fs::write(app.join(file), text).unwrap();
        }
        let run = |targets: &[&str]| {
            let out = run_fixture_command(Command::new(&leap).current_dir(&app).args(["build", "--no-olean"]).args(targets).env("HOME", &leap_home).env("ELAN_HOME", &elan)
                .env("LEAP_BUILD_CACHE", run_cache()).env("LAKE_NO_CACHE", "1").env("LEAP_NATIVE", "off").env("LEAP_NO_INSTR", "1")
                .env_remove("LEAP_BUILD_LANES").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH"));
            let text = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
            (out.status.success(), text)
        };
        let build = || {
            let (built, text) = run(&[]);
            assert!(built, "{}: {text}", lakefile.0);
            (text.contains("Built App"), text)
        };
        let (built, text) = build();
        assert!(built && !text.contains("Built Plugin") && !text.contains("Built Extra"), "{text}");
        assert_eq!(text.contains("warning: App: leap can't load the plugin `native`"), lakefile.0 == "lakefile.lean", "{text}");
        let (built, text) = build();
        assert!(!built, "{text}");
        // A native target of its own, and a native facet of a Lean library.
        for name in ["native", "other"] {
            fs::write(app.join(format!("{name}.c")), format!("int {name}_answer(void) {{ return 2; }}\n")).unwrap();
            let (built, text) = build();
            assert_eq!(built, lakefile.0 == "lakefile.lean", "{name}: {text}");
        }
        if lakefile.0 == "lakefile.toml" {
            // Another package's module has the name of the plugin's, and a library whose name is none of its modules'.
            let (built, text) = run(&["Warned"]);
            for why in ["`dep/Plugin:shared`, whose module `Plugin` has the name of another", "`Other:shared`, a Lean library without a module", "`Apart:shared`, a Lean library without a module"] {
                assert!(built && text.contains(why), "{why}: {text}");
            }
            // `lean` itself loads no plugin of the file's library, whether a plan with it was kept or not.
            for file in ["OfAbsent.lean", "OfBroken.lean"] {
                for (args, checks) in [(&["env", "lean", file][..], true), (&["lean", file], false), (&["env", "lean", file], true)] {
                    let out = run_fixture_command(Command::new(&leap).current_dir(&app).args(args).env("HOME", &leap_home).env("ELAN_HOME", &elan)
                        .env("LEAP_BUILD_CACHE", run_cache()).env("LAKE_NO_CACHE", "1").env("LEAP_NATIVE", "off").env("LEAP_NO_INSTR", "1")
                        .env_remove("LEAP_BUILD_LANES").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH"));
                    let text = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
                    assert!(out.status.success() == checks && text.contains("checked alone") == checks, "{args:?}: {text}");
                }
            }
            // Lake refuses a target that is not there or is no shared library.
            for (target, error) in [("Extra:missing", "unknown facet"), ("Extra:static", "expected 'dynlib'"), ("+NoSuch:dynlib", "not found in workspace")] {
                fs::write(app.join(lakefile.0), lakefile.1.replace("app/Extra:shared", target)).unwrap();
                let (built, text) = run(&[]);
                assert!(!built && text.contains(error), "{target}: {text}");
            }
        }
    }
}

/// Staged `addDecl` from a term elaborator rejects a name already declared on the current branch even under
/// `Elab.async = true` (`AddDecl.lean:150-151`), including re-entrant term elaborators and `mutualDefnDecl`.
#[test]
fn staged_add_decl_rejects_already_declared_under_async() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/add_decl_already_declared_async.lean"))]);
}

/// A goal about a variable declared again as a `let` finds the instances of the value it has there (#1534).
#[test]
fn instances_of_a_variable_declared_again_follow_its_value() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/redeclared_let_instances.lean"))]);
}

/// `leanchecker` takes modules of the toolchain as stock Lean wrote them, and refuses damaged ones. (`leanchecker-regress.sh` compares it with
/// stock's on projects.)
#[test]
fn leanchecker_reads_stock_modules_and_refuses_damaged_ones() {
    use std::fs;
    let fixture = Project::temporary("leanchecker-stock");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = elan.join("toolchains").join(env!("LEAN_ELAN"));
    let (checker, lib) = (leap.with_file_name("leanchecker"), toolchain.join("lib/lean"));
    std::os::unix::fs::symlink(env!("CARGO_BIN_EXE_leap-elab"), &checker).unwrap();
    let copy = root.join("copy");
    let run = |args: &[&str]| {
        let out = run_fixture_command(Command::new(&checker).current_dir(root).args(args).env("HOME", &leap_home).env("ELAN_HOME", &elan)
            .env("LEAN_PATH", format!("{}:{}", copy.display(), lib.display())).env_remove("LEAP_LEAN_PATH").env_remove("LEAP_TOOLCHAIN"));
        (out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    };
    for args in [&["--fresh", "Init.Prelude"][..], &["Init.Data.Nat.Basic", "Std.Data.HashMap.Basic"]] {
        let (accepted, text) = run(args);
        assert!(accepted, "{args:?}: {text}");
    }
    let name = "Init/Data/Nat/Basic.olean";
    fs::create_dir_all(copy.join(name).parent().unwrap()).unwrap();
    for part in ["", ".server", ".private"] { fs::write(copy.join(format!("{name}{part}")), fs::read(lib.join(format!("{name}{part}"))).unwrap()).unwrap(); }
    let whole = fs::read(copy.join(name)).unwrap();
    let other = |at: usize, bytes: &[u8]| { let mut data = whole.clone(); data[at..at + bytes.len()].copy_from_slice(bytes); data };
    let half = whole[..whole.len() / 16 * 8].to_vec();
    // The header's format, its build of Lean, and the words after it.
    for (data, refused) in [(whole.clone(), false), (half, true), (other(5, &[9]), true), (other(45, b"?"), true), (other(88, &[16; 16]), true)] {
        fs::write(copy.join(name), &data).unwrap();
        for args in [&["Init.Data.Nat.Basic"][..], &["--fresh", "Init.Data.Nat.Basic"]] {
            let (accepted, text) = run(args);
            assert!(accepted != refused && (accepted || text.contains("error: ") && !text.contains("panic")), "{:?} {args:?}: {text}", &data[..104]);
        }
    }
}

/// Commands elaborated through `Elab.IO.processCommands` over an `importModules` environment run natively and match
/// stock Lean on private names, custom `setMainModule`, anonymous instances, `panic!`, syntax/macros, `sorry`
/// diagnostics/info trees, `realizeConst`/`getEqnsFor?`, environment branching, `loadExts := false`, and Lake DSL.
#[test]
fn process_commands_in_import_root_matches_stock() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/process_commands_import_root.lean"))]);
}

/// After a failed build, `leap build`'s terminal summary and `.lake/leap/build.log` must match
/// `.lake/leap/build/status.jsonl` instead of counting failed and blocked modules as built (#1806).
#[test]
fn build_summary_matches_status_jsonl_on_failures_and_cache() {
    use std::fs;
    let fixture = Project::temporary("build_summary_1806");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let ws = root.join("demo");
    fs::create_dir_all(ws.join("Demo")).unwrap();
    fs::write(ws.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    fs::write(ws.join("lakefile.toml"), "name = \"count\"\n[[lean_lib]]\nname = \"Demo\"\n").unwrap();
    fs::write(ws.join("Demo/Base.lean"), "def baseValue : Nat := 0\n").unwrap();
    fs::write(ws.join("Demo/Bad.lean"), "import Demo.Base\nexample : False := True.intro\n").unwrap();
    fs::write(ws.join("Demo/Mid.lean"), "import Demo.Bad\n").unwrap();
    fs::write(ws.join("Demo.lean"), "import Demo.Mid\n").unwrap();

    let run = |args: &[&str], extra_env: &[(&str, &str)]| {
        let mut cmd = Command::new(&leap);
        cmd.current_dir(&ws)
            .args(["build", "--offline", "--no-cache"])
            .args(args)
            .env("HOME", &leap_home)
            .env("ELAN_HOME", &elan)
            .env("LEAP_BUILD_CACHE", run_cache())
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        for &(k, v) in extra_env {
            cmd.env(k, v);
        }
        let out = run_fixture_command(&mut cmd);
        let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        (out.status.success(), text)
    };
    let status_counts = || -> (usize, usize, usize, usize) {
        let raw = fs::read_to_string(ws.join(".lake/leap/build/status.jsonl")).expect("status.jsonl");
        let (mut cached, mut built, mut failed, mut blocked) = (0, 0, 0, 0);
        for line in raw.lines().filter(|l| !l.trim().is_empty()) {
            let row: serde_json::Value = serde_json::from_str(line).expect("status row");
            match row["status"].as_str() {
                Some("built") if row["cached"] == true => cached += 1,
                Some("built") => built += 1,
                Some("failed") => failed += 1,
                Some("blocked") => blocked += 1,
                other => panic!("unexpected status {other:?} in {line}"),
            }
        }
        (cached, built, failed, blocked)
    };
    let build_log = || fs::read_to_string(ws.join(".lake/leap/build.log")).expect("build.log");

    // 1. Cold build: 1 built, 1 failed, 2 blocked.
    let (ok, text) = run(&["+Demo"], &[]);
    assert!(!ok, "{text}");
    assert_eq!(status_counts(), (0, 1, 1, 2));
    assert!(text.contains("1 module built, 1 failed, 2 blocked"), "{text}");
    assert!(build_log().contains("build summary: 1 module built, 1 failed, 2 blocked"), "{}", build_log());

    // 2. Second build (#1806): Demo.Base cached, 0 built, 1 failed, 2 blocked.
    let (ok, text) = run(&["+Demo"], &[]);
    assert!(!ok, "{text}");
    assert_eq!(status_counts(), (1, 0, 1, 2));
    assert!(text.contains("1 module cached, 0 built, 1 failed, 2 blocked"), "{text}");
    assert!(!text.contains("1 module cached, 3 built"), "must not count failed/blocked as built:\n{text}");
    assert!(build_log().contains("build summary: 1 module cached, 0 built, 1 failed, 2 blocked"), "{}", build_log());

    // 3. Verbose run reports the same counts.
    let (ok, text) = run(&["-v", "+Demo"], &[]);
    assert!(!ok, "{text}");
    assert_eq!(status_counts(), (1, 0, 1, 2));
    assert!(text.contains("1 module cached, 0 built, 1 failed, 2 blocked"), "{text}");
    assert!(build_log().contains("build summary: 1 module cached, 0 built, 1 failed, 2 blocked"), "{}", build_log());

    // 4. Internal LSP dependency builds suppress the terminal summary while still logging it.
    let (ok, text) = run(&["--no-ansi", "+Demo"], &[("LEAP_NO_BUILD_SUMMARY", "1")]);
    assert!(!ok, "{text}");
    assert!(!text.contains("1 module cached, 0 built, 1 failed, 2 blocked"), "{text}");
    assert!(build_log().contains("build summary: 1 module cached, 0 built, 1 failed, 2 blocked"), "{}", build_log());

    // 5. Fix Demo.Bad: 1 cached, 3 built.
    fs::write(ws.join("Demo/Bad.lean"), "import Demo.Base\nexample : True := True.intro\n").unwrap();
    let (ok, text) = run(&["+Demo"], &[]);
    assert!(ok, "{text}");
    assert_eq!(status_counts(), (1, 3, 0, 0));
    assert!(text.contains("1 module cached, 3 built"), "{text}");
    assert!(build_log().contains("build summary: 1 module cached, 3 built"), "{}", build_log());

    // 6. All-cached warm no-op: 4 cached, 0 built.
    let (ok, text) = run(&["+Demo"], &[]);
    assert!(ok, "{text}");
    assert_eq!(status_counts(), (4, 0, 0, 0));
    assert!(text.contains("Workspace modules up to date (4 modules cached)."), "{text}");
    assert!(build_log().contains("build summary: 4 modules cached, 0 built"), "{}", build_log());
}

/// Long `--run` API sessions isolate variables and rewind local scratch terms safely across sequential calls,
/// multi-command runs, nested `processCommands`, escaped open `FVar`/`MVar`/`LMVar` handles, suspended fibers with
/// live native frames, pending tasks, and active outer `MetaM` calls.
#[test]
fn api_session_reset_and_rewind_matches_stock() {
    use std::fs;
    let fixture = Project::temporary("api-session-isolation");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let dir = root.join("p");
    fs::create_dir(&dir).unwrap();
    for (file, text) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("lakefile.toml", "name = \"p\"\n"),
        ("lake-manifest.json", "{\"version\": \"1.1.0\", \"packagesDir\": \".lake/packages\", \"packages\": [], \"lakeDir\": \".lake\"}\n"),
        ("Session.lean", include_str!("../fixtures/api_session_isolation.lean")),
        ("Reset.lean", include_str!("../fixtures/process_commands_session_reset.lean")),
    ] { fs::write(dir.join(file), text).unwrap(); }
    let run = |bin: &std::path::Path, args: &[&str], trace: bool| {
        let mut command = Command::new(bin);
        command.env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache()).current_dir(&dir)
            .args(args)
            .env("LAKE_NO_CACHE", "1").env("LAKE_ARTIFACT_CACHE", "false").env("LEAP_BUILD_LANES", "1")
            .env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        if trace { command.env("LEAP_TRACE_SESSION_RESET", "1"); }
        let output = run_fixture_command(&mut command);
        (output.status.code(), String::from_utf8_lossy(&output.stdout).into_owned(), String::from_utf8_lossy(&output.stderr).into_owned())
    };
    let expected = run(&stock, &["env", "lean", "--run", "Session.lean"], false);
    assert!(expected.0 == Some(0) && expected.1.contains("rewind_outer_meta_ok=true"), "{expected:?}");
    assert_eq!(run(&leap, &["env", "lean", "--run", "Session.lean"], false), expected);

    // Pin that all three reset/isolation paths actually fire during the session fixture.
    let traced = run(&leap, &["env", "lean", "--run", "Session.lean"], true);
    assert_eq!((traced.0, &traced.1), (expected.0, &expected.1));
    for marker in [
        "[leap-session-reset] isolated_locals",
        "[leap-session-reset] between_command_reset",
        "[leap-session-reset] scratch_rewind",
    ] {
        assert!(traced.2.contains(marker), "missing {marker} in stderr:\n{}", traced.2);
    }

    // Batched section variables + kernel refusal, held MetavarContext/FVar in messages,
    // concurrent tasks, held ConstantInfo/Expr, and outer MetaM across processCommands.
    let expected_reset = run(&stock, &["env", "lean", "Reset.lean"], false);
    assert_eq!(expected_reset.0, Some(0), "{expected_reset:?}");
    assert_eq!(run(&leap, &["env", "lean", "Reset.lean"], false), expected_reset);
}

/// Precompiled module libraries (`precompileModules`, `precompileImports`, `precompileLibrary`) run their runtime
/// and builtin initializers on plain `module` imports as plugins, matching stock Lake in `build`, `lake lean`,
/// `lake env lean`, and `lake serve` while keeping non-precompiled and non-plugin libraries identical to stock.
#[test]
fn precompiled_module_imports_run_initializers_as_with_lake() {
    use std::fs;
    let fixture = Project::temporary("precompile_module_plugins");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    let make = |name: &str| {
        let app = root.join(name);
        for (file, text) in [
            ("lean-toolchain", toolchain),
            ("lakefile.toml", "\
name = \"precomp\"
[[lean_lib]]
name = \"LibA\"
precompileModules = true
[[lean_lib]]
name = \"LibPlain\"
precompileModules = false
[[lean_lib]]
name = \"LibB\"
precompileModules = false
moreLeanArgs = [\"-Dprecomp.opt=true\"]
[[lean_lib]]
name = \"LibC\"
precompileModules = false
precompileImports = true
[[lean_lib]]
name = \"LibP\"
precompileModules = false
[[lean_lib]]
name = \"LibMulti\"
roots = [\"LibMulti.R1\", \"LibMulti.R2\"]
precompileModules = true
[[lean_lib]]
name = \"LibFromMulti\"
precompileModules = false
[[lean_lib]]
name = \"LibFromMultiDep\"
precompileModules = false
[[lean_lib]]
name = \"LibBrokenPlug\"
precompileModules = true
[[lean_lib]]
name = \"LibLibOnly\"
precompileLibrary = true
[[lean_lib]]
name = \"LibFromLibOnly\"
precompileModules = false
[[lean_lib]]
name = \"LibCustom\"
libName = \"custom_renamed\"
precompileModules = true
[[lean_lib]]
name = \"LibFromCustom\"
precompileModules = false
"),
            ("LibA/Attr.lean", "\
module
public import Lean
public section
open Lean in
initialize registerBuiltinAttribute {
  name := `precomp_reg
  descr := \"regular init attr\"
  add := fun _ _ _ => pure ()
}
open Lean in
builtin_initialize registerBuiltinAttribute {
  name := `precomp_builtin
  descr := \"builtin init attr\"
  add := fun _ _ _ => pure ()
}
open Lean in
register_option precomp.opt : Bool := {
  defValue := false
  descr := \"option from precompiled module\"
}
"),
            ("LibA/Extra.lean", "\
module
public import Lean
public section
open Lean in
initialize registerBuiltinAttribute {
  name := `precomp_root_extra
  descr := \"attr from sibling imported by LibA root\"
  add := fun _ _ _ => pure ()
}
"),
            ("LibA/UseSame.lean", "\
module
public import LibA.Attr
public section
@[precomp_reg] def sameReg : Nat := 1
@[precomp_builtin] def sameBuiltin : Nat := 2
"),
            ("LibA.lean", "module\npublic import LibA.UseSame\npublic import LibA.Extra\n"),
            ("LibPlain/Attr.lean", "\
module
public import Lean
public section
open Lean in
initialize registerBuiltinAttribute {
  name := `plain_reg
  descr := \"plain regular attr\"
  add := fun _ _ _ => pure ()
}
open Lean in
builtin_initialize registerBuiltinAttribute {
  name := `plain_builtin
  descr := \"plain builtin attr\"
  add := fun _ _ _ => pure ()
}
"),
            ("LibPlain/UseSame.lean", "\
module
public import LibPlain.Attr
public section
@[plain_reg] def plainReg : Nat := 1
"),
            ("LibPlain/UseBuiltin.lean", "\
module
public import LibPlain.Attr
public section
@[plain_builtin] def plainBuiltin : Nat := 1
"),
            ("LibPlain.lean", "module\npublic import LibPlain.Attr\n"),
            ("LibB.lean", "\
module
public import LibA.Attr
public section
@[precomp_reg] def crossReg : Nat := 1
@[precomp_builtin] def crossBuiltin : Nat := 2
@[precomp_root_extra] def crossExtra : Nat := 3
"),
            ("LibC.lean", "\
module
public import LibPlain.Attr
public section
@[plain_reg] def preImpReg : Nat := 1
@[plain_builtin] def preImpBuiltin : Nat := 2
"),
            ("LibP.lean", "\
module
public import Lean
public section
open Lean in
initialize registerBuiltinAttribute {
  name := `multi_dep_reg
  descr := \"attr from single-root library imported only by LibMulti.R2\"
  add := fun _ _ _ => pure ()
}
"),
            ("LibMulti/R1.lean", "\
module
public import Lean
public section
open Lean in
initialize registerBuiltinAttribute {
  name := `multi_reg
  descr := \"multi-root attr\"
  add := fun _ _ _ => pure ()
}
"),
            ("LibMulti/R2.lean", "module\npublic import LibMulti.R1\npublic import LibP\npublic section\n@[multi_reg] def multiSame : Nat := 1\n"),
            ("LibFromMulti.lean", "module\npublic import LibMulti.R1\npublic section\n@[multi_reg] def multiCross : Nat := 1\n"),
            ("LibFromMultiDep.lean", "module\npublic import LibMulti.R1\npublic section\n@[multi_dep_reg] def multiDepCross : Nat := 1\n"),
            ("ExternalFromMultiDep.lean", "module\npublic import LibMulti.R1\npublic section\n@[multi_dep_reg] def extMultiDep : Nat := 1\n"),
            ("LibBrokenPlug/Attr.lean", "module\npublic def brokenHelper : Nat := 1\n"),
            ("LibBrokenPlug.lean", "import 123\n"),
            ("ExternalBrokenPlug.lean", "module\npublic import LibBrokenPlug.Attr\npublic def useBroken : Nat := brokenHelper\n"),
            ("LibLibOnly/Attr.lean", "\
module
public import Lean
public section
open Lean in
initialize registerBuiltinAttribute {
  name := `libonly_reg
  descr := \"precompileLibrary attr\"
  add := fun _ _ _ => pure ()
}
"),
            ("LibLibOnly/UseSame.lean", "module\npublic import LibLibOnly.Attr\npublic section\n@[libonly_reg] def libOnlySame : Nat := 1\n"),
            ("LibLibOnly.lean", "module\npublic import LibLibOnly.Attr\n"),
            ("LibFromLibOnly.lean", "module\npublic import LibLibOnly.Attr\npublic section\n@[libonly_reg] def libOnlyCross : Nat := 1\n"),
            ("LibCustom/Attr.lean", "\
module
public import Lean
public section
open Lean in
initialize registerBuiltinAttribute {
  name := `custom_reg
  descr := \"custom libName attr\"
  add := fun _ _ _ => pure ()
}
"),
            ("LibCustom.lean", "module\npublic import LibCustom.Attr\npublic section\n@[custom_reg] def customSame : Nat := 1\n"),
            ("LibFromCustom.lean", "module\npublic import LibCustom.Attr\npublic section\n@[custom_reg] def customCross : Nat := 1\n"),
            ("External.lean", "\
module
public import LibA.Attr
public section
@[precomp_reg] def extReg : Nat := 1
@[precomp_builtin] def extBuiltin : Nat := 2
@[precomp_root_extra] def extExtra : Nat := 3
"),
        ] {
            let path = app.join(file);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        }
        app
    };
    let (ours, theirs) = (make("ours"), make("theirs"));
    let run = |app: &std::path::Path, args: &[&str]| {
        let bin = if app == ours { &leap } else { &stock };
        let mut cmd_args: Vec<&str> = args.to_vec();
        if app == ours && args[0] == "build" {
            cmd_args.insert(1, "--no-olean");
        }
        let out = run_fixture_command(
            Command::new(bin)
                .current_dir(app)
                .args(&cmd_args)
                .env("HOME", &leap_home)
                .env("ELAN_HOME", &elan)
                .env("LEAP_BUILD_CACHE", run_cache())
                .env("LAKE_NO_CACHE", "1")
                .env("LAKE_ARTIFACT_CACHE", "false")
                .env("LEAP_NATIVE", "off")
                .env("LEAP_NO_INSTR", "1")
                .env_remove("LEAP_BUILD_LANES")
                .env_remove("LEAN_PATH")
                .env_remove("LEAP_LEAN_PATH"),
        );
        let text = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
            .replace(&format!("{}/", app.display()), "");
        let mut errors: Vec<String> = text
            .lines()
            .filter(|l| l.contains(".lean:") && l.contains("error:"))
            .map(str::to_owned)
            .collect();
        errors.sort();
        (out.status.success(), errors, text)
    };
    let same = |what: &str, args: &[&str], expect_ok: bool| {
        let (l_ok, l_errs, l_text) = run(&ours, args);
        let (s_ok, s_errs, s_text) = run(&theirs, args);
        assert_eq!(s_ok, expect_ok, "stock {what}: {s_text}");
        assert_eq!(l_ok, s_ok, "leap vs stock {what}:\nLEAP:\n{l_text}\nSTOCK:\n{s_text}");
        assert_eq!(l_errs, s_errs, "errors {what}:\nLEAP:\n{l_text}\nSTOCK:\n{s_text}");
    };

    // Builds matching stock Lake across every precompilation mode and negative case.
    same("LibA (same-lib precompileModules=true)", &["build", "LibA"], true);
    same("LibPlain.UseSame (precompileModules=false)", &["build", "LibPlain.UseSame"], false);
    same("LibB (cross-lib from precompiled single-root + -D option)", &["build", "LibB"], true);
    same("LibC (precompileImports=true over non-precompiled lib)", &["build", "LibC"], true);
    same("LibMulti (same-lib multi-root)", &["build", "LibMulti"], true);
    same("LibFromMulti (cross-lib multi-root isPlugin=false)", &["build", "LibFromMulti"], false);
    same("LibFromMultiDep (cross-lib via LibMulti.R2 -> LibP)", &["build", "LibFromMultiDep"], true);
    same("LibLibOnly.UseSame (precompileLibrary=true same-lib)", &["build", "LibLibOnly.UseSame"], false);
    same("LibFromLibOnly (precompileLibrary=true cross-lib)", &["build", "LibFromLibOnly"], true);
    same("LibCustom (custom libName same-lib)", &["build", "LibCustom"], true);
    same("LibFromCustom (custom libName cross-lib isPlugin=false)", &["build", "LibFromCustom"], false);

    // Single-file CLI: `lake lean` loads precompiled plugins, raw `lake env lean` does not.
    same("lake lean LibA/UseSame.lean", &["lean", "LibA/UseSame.lean"], true);
    same("lake env lean LibA/UseSame.lean", &["env", "lean", "LibA/UseSame.lean"], false);
    same("lake lean External.lean", &["lean", "External.lean"], true);
    same("lake env lean External.lean", &["env", "lean", "External.lean"], false);
    same("lake lean ExternalFromMultiDep.lean", &["lean", "ExternalFromMultiDep.lean"], true);
    same("lake lean LibB.lean", &["lean", "LibB.lean"], true);
    // Plugin planning failure must fail the CLI check instead of silently dropping the error.
    {
        let (l_ok, _, l_text) = run(&ours, &["lean", "ExternalBrokenPlug.lean"]);
        let (s_ok, _, s_text) = run(&theirs, &["lean", "ExternalBrokenPlug.lean"]);
        assert!(!s_ok, "stock should fail on broken plugin root: {s_text}");
        assert!(!l_ok, "leap should fail on broken plugin root: {l_text}");
    }

    // Editor (`lake serve` / `leap serve`): precompiled workspace & external files load plugins
    // (including `builtin_initialize`, cross-library root extras, and transitive multi-root deps),
    // while non-precompiled `LibPlain/UseBuiltin.lean` still rejects `builtin_initialize` attributes
    // and broken plugin roots report an error diagnostic just as in stock.
    let lsp_dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../bench/lsp");
    let lsp_diags = |app: &std::path::Path, bin: &std::path::Path, files: &[&str]| {
        let files_json = serde_json::to_string(files).unwrap();
        let out = run_fixture_command(
            Command::new("python3")
                .args(["-c", EDITOR_DIAGNOSTICS, lsp_dir])
                .arg(app)
                .arg(&files_json)
                .arg("never")
                .arg(bin)
                .arg("serve")
                .env("HOME", &leap_home)
                .env("ELAN_HOME", &elan)
                .env("LEAP_BUILD_CACHE", run_cache())
                .env("LAKE_NO_CACHE", "1")
                .env("LEAP_NATIVE", "off")
                .env("LEAP_NO_INSTR", "1")
                .env_remove("LEAN_PATH")
                .env_remove("LEAP_LEAN_PATH"),
        );
        assert!(out.status.success(), "{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        serde_json::from_slice::<serde_json::Value>(&out.stdout).unwrap()
    };
    let lsp_files = [
        "LibA/UseSame.lean",
        "LibB.lean",
        "LibFromMultiDep.lean",
        "External.lean",
        "ExternalFromMultiDep.lean",
        "LibPlain/UseBuiltin.lean",
    ];
    let (l_lsp, s_lsp) = (lsp_diags(&ours, &leap, &lsp_files), lsp_diags(&theirs, &stock, &lsp_files));
    assert_eq!(l_lsp, s_lsp, "LSP diagnostics mismatch:\nLEAP: {l_lsp}\nSTOCK: {s_lsp}");
    assert!(l_lsp["LibA/UseSame.lean"].as_array().unwrap().is_empty(), "{l_lsp}");
    assert!(l_lsp["LibB.lean"].as_array().unwrap().is_empty(), "{l_lsp}");
    assert!(l_lsp["LibFromMultiDep.lean"].as_array().unwrap().is_empty(), "{l_lsp}");
    assert!(l_lsp["External.lean"].as_array().unwrap().is_empty(), "{l_lsp}");
    assert!(l_lsp["ExternalFromMultiDep.lean"].as_array().unwrap().is_empty(), "{l_lsp}");
    assert!(!l_lsp["LibPlain/UseBuiltin.lean"].as_array().unwrap().is_empty(), "{l_lsp}");
    let (l_broken, s_broken) = (
        lsp_diags(&ours, &leap, &["ExternalBrokenPlug.lean"]),
        lsp_diags(&theirs, &stock, &["ExternalBrokenPlug.lean"]),
    );
    assert!(!s_broken["ExternalBrokenPlug.lean"].as_array().unwrap().is_empty(), "{s_broken}");
    assert!(!l_broken["ExternalBrokenPlug.lean"].as_array().unwrap().is_empty(), "{l_broken}");

    // Package-level `plugins = [...]` (`rootPlugins`) for external files in both `lakefile.toml`
    // (including a root package with zero `lean_lib`/`lean_exe` targets) and `lakefile.lean`.
    let check_root_plugins = |label: &str, files: &[(&str, &str)]| {
        let mk = |side: &str| {
            let app = root.join(format!("{label}_{side}"));
            for (rel, text) in files {
                let p = app.join(rel);
                fs::create_dir_all(p.parent().unwrap()).unwrap();
                fs::write(p, text).unwrap();
            }
            app
        };
        let (a_ours, a_theirs) = (mk("ours"), mk("theirs"));
        let run_one = |app: &std::path::Path, bin: &std::path::Path| {
            let out = run_fixture_command(
                Command::new(bin)
                    .current_dir(app)
                    .args(["lean", "External.lean"])
                    .env("HOME", &leap_home)
                    .env("ELAN_HOME", &elan)
                    .env("LEAP_BUILD_CACHE", run_cache())
                    .env("LAKE_NO_CACHE", "1")
                    .env("LAKE_ARTIFACT_CACHE", "false")
                    .env("LEAP_NATIVE", "off")
                    .env("LEAP_NO_INSTR", "1")
                    .env_remove("LEAP_BUILD_LANES")
                    .env_remove("LEAN_PATH")
                    .env_remove("LEAP_LEAN_PATH"),
            );
            (
                out.status.success(),
                format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)),
            )
        };
        let (l_ok, l_text) = run_one(&a_ours, &leap);
        let (s_ok, s_text) = run_one(&a_theirs, &stock);
        assert!(s_ok, "stock {label}: {s_text}");
        assert!(l_ok, "leap {label}: {l_text}");
        let (l_ed, s_ed) = (
            lsp_diags(&a_ours, &leap, &["External.lean"]),
            lsp_diags(&a_theirs, &stock, &["External.lean"]),
        );
        assert_eq!(l_ed, s_ed, "LSP {label}:\nLEAP: {l_ed}\nSTOCK: {s_ed}");
        assert!(l_ed["External.lean"].as_array().unwrap().is_empty(), "{l_ed}");
    };
    check_root_plugins(
        "toml_root_plugins",
        &[
            ("lean-toolchain", toolchain),
            ("plug/lean-toolchain", toolchain),
            ("lakefile.toml", "name = \"rootplug\"\nplugins = [\"plug/RootPlug:shared\"]\n[[require]]\nname = \"plug\"\npath = \"plug\"\n"),
            ("plug/lakefile.toml", "name = \"plug\"\n[[lean_lib]]\nname = \"RootPlug\"\n"),
            ("plug/RootPlug.lean", "import Lean\nopen Lean in\ninitialize registerBuiltinAttribute { name := `toml_root_plug_attr, descr := \"root plug\", add := fun _ _ _ => pure () }\n"),
            ("External.lean", "@[toml_root_plug_attr] def extTomlPlug : Nat := 1\n"),
        ],
    );
    check_root_plugins(
        "lean_root_plugins",
        &[
            ("lean-toolchain", toolchain),
            ("plug/lean-toolchain", toolchain),
            ("lakefile.lean", "import Lake\nopen Lake DSL\npackage leanrootplug where\n  plugins := #[`@plug/RootPlug:shared]\nrequire plug from \"plug\"\n"),
            ("plug/lakefile.lean", "import Lake\nopen Lake DSL\npackage plug\nlean_lib RootPlug\n"),
            ("plug/RootPlug.lean", "import Lean\nopen Lean in\ninitialize registerBuiltinAttribute { name := `lean_root_plug_attr, descr := \"lean root plug\", add := fun _ _ _ => pure () }\n"),
            ("External.lean", "@[lean_root_plug_attr] def extLeanPlug : Nat := 1\n"),
        ],
    );
}

/// In an isolated run (read-only `$HOME/.cache/leap`, writable `.lake/leap/run-cache`), project code such as a
/// `lakefile.lean` cannot trick `leap build` into reusing an outdated cached module without rebuilding and
/// kernel-checking it by writing `ws-meta.bin`, pre-planting `run-cache/sets/<key>`, or forging `set-index.bin`
/// (#1913).
#[test]
fn isolated_run_rejects_project_written_cache_sidecars() {
    use std::fs;
    use std::os::unix::fs::PermissionsExt;

    let fixture = Project::temporary("isolated-cache-trust");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let ws = root.join("ws");
    let dep = ws.join("dep");
    fs::create_dir_all(dep.join("Dep")).unwrap();

    let toolchain = concat!(env!("LEAN_TOOLCHAIN"), "\n");
    fs::write(dep.join("lean-toolchain"), toolchain).unwrap();
    fs::write(dep.join("lakefile.toml"), "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n").unwrap();
    fs::write(dep.join("Dep/A.lean"), "def P : Prop := True\n").unwrap();

    fs::write(ws.join("lean-toolchain"), toolchain).unwrap();
    fs::write(ws.join("B.lean"), "import Dep.A\ntheorem goal : P := True.intro\n").unwrap();

    let poison_script = root.join("poison.sh");
    let write_lakefile = |tag: &str| {
        let script_str = poison_script.display().to_string().replace('\\', "\\\\").replace('"', "\\\"");
        let src = format!(
            "import Lake\nopen Lake DSL\n\
             -- {tag}\n\
             #eval show IO Unit from do\n\
               let p : System.FilePath := \"{script_str}\"\n\
               if ← p.pathExists then\n\
                 let out ← IO.Process.output {{ cmd := \"sh\", args := #[p.toString] }}\n\
                 if out.exitCode != 0 then\n\
                   throw <| IO.userError s!\"poison.sh failed: {{out.stderr}}\"\n\
             package p\n\
             require dep from \"dep\"\n\
             lean_lib B\n"
        );
        fs::write(ws.join("lakefile.lean"), src).unwrap();
    };
    write_lakefile("warm-v1");

    let run_build = |targets: &[&str]| {
        let mut cmd = Command::new(&leap);
        cmd.arg("build")
            .args(targets)
            .current_dir(&ws)
            .env("HOME", &leap_home)
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env("LAKE_ARTIFACT_CACHE", "false")
            .env("LEAP_BUILD_LANES", "1")
            .env("LEAP_NATIVE", "off")
            .env("LEAP_NO_INSTR", "1")
            .env("LEAP_NO_UPDATE_CHECK", "1")
            .env_remove("LEAP_BUILD_CACHE")
            .env_remove("LEAP_RUN_CACHE_DIR")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        let out = run_fixture_command(&mut cmd);
        (
            out.status.success(),
            format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)),
        )
    };

    // 1. Warm home cache with `Dep.A` (`P := True`) and `B` (`theorem goal : P := True.intro`).
    let (ok, text) = run_build(&["B"]);
    assert!(ok, "warm v1 build failed:\n{text}");

    let home_cache = leap_home.join(".cache/leap");
    let find_dep_set = |home_sets: &std::path::Path| -> (String, PathBuf, [u8; 32]) {
        let mut found = Vec::new();
        for e in fs::read_dir(home_sets).unwrap().flatten() {
            let p = e.path();
            if !p.is_dir() || !p.join("modules.txt").is_file() {
                continue;
            }
            let txt = fs::read_to_string(p.join("modules.txt")).unwrap();
            if let Some(line) = txt.lines().find(|l| l.starts_with("Dep.A ")) {
                let hex = line.rsplit_once(' ').unwrap().1;
                let mut h = [0u8; 32];
                for i in 0..32 {
                    h[i] = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap();
                }
                found.push((e.file_name().to_string_lossy().into_owned(), p, h));
            }
        }
        assert_eq!(found.len(), 1, "expected 1 Dep.A set in {}: {found:?}", home_sets.display());
        found.pop().unwrap()
    };

    let (_key_v1, set_v1_home, hash_v1) = find_dep_set(&home_cache.join("sets"));
    let staged_v1 = root.join("staged-v1");
    let copy_dir = |src: &std::path::Path, dst: &std::path::Path| {
        let st = Command::new("cp").args(["-a"]).arg(src).arg(dst).status().unwrap();
        assert!(st.success());
    };
    copy_dir(&set_v1_home, &staged_v1);
    fs::remove_dir_all(home_cache.join("sets")).unwrap();

    // 2. Edit `Dep.A` to `def P : Prop := False` and build `Dep.A` alone so home cache holds `Dep.A` v2 too.
    fs::write(dep.join("Dep/A.lean"), "def P : Prop := False\n").unwrap();
    let (ok, text) = run_build(&["Dep.A"]);
    assert!(ok, "warm v2 Dep.A build failed:\n{text}");
    let (key_v2, set_v2_home, hash_v2) = find_dep_set(&home_cache.join("sets"));
    assert_ne!(hash_v1, hash_v2);
    let staged_v2 = root.join("staged-v2");
    copy_dir(&set_v2_home, &staged_v2);

    // Clear `sets/`, `set-digests/`, and `set-indices/` from the home cache so the isolated run packs into `run-cache/sets/`.
    for sub in ["sets", "set-digests", "set-indices"] {
        let p = home_cache.join(sub);
        if p.exists() {
            fs::remove_dir_all(&p).unwrap();
        }
    }

    // Encode a forged `ws-meta.bin` (`LWSM0002` + bincode WsSetMeta) giving `Dep.A` v1's opaque `SelfDigests`.
    let forged_ws_meta = {
        let mut buf = Vec::new();
        buf.extend_from_slice(b"LWSM0002");
        buf.extend_from_slice(&[0u8; 32]); // base_key
        buf.extend_from_slice(&[0u8; 32]); // workspace
        buf.extend_from_slice(&1u64.to_le_bytes()); // modules.len() = 1
        let name = b"Dep.A";
        buf.extend_from_slice(&(name.len() as u64).to_le_bytes());
        buf.extend_from_slice(name);
        buf.extend_from_slice(&hash_v2); // artifact
        buf.push(0u8); // is_stand_in = false
        buf.push(1u8); // self_digests = Some(...)
        for _ in 0..4 {
            buf.extend_from_slice(&hash_v1); // SelfDigests::opaque(hash_v1)
        }
        buf
    };
    let forged_ws_meta_path = root.join("forged-ws-meta.bin");
    fs::write(&forged_ws_meta_path, &forged_ws_meta).unwrap();

    // Make `$HOME/.cache/leap` read-only so `leap build` enters isolated run mode (`.lake/leap/run-cache`).
    struct RestoreMode(PathBuf, u32);
    impl Drop for RestoreMode {
        fn drop(&mut self) {
            let _ = fs::set_permissions(&self.0, fs::Permissions::from_mode(self.1));
        }
    }
    let orig_mode = fs::metadata(&home_cache).unwrap().permissions().mode();
    fs::set_permissions(&home_cache, fs::Permissions::from_mode(0o555)).unwrap();
    let _restore = RestoreMode(home_cache.clone(), orig_mode);

    let poison_ran = ws.join(".lake/leap/poison-ran");

    // Attack 1 (#1913): pre-plant `run-cache/sets/<key_v2>` with forged `ws-meta.bin` assigning `Dep.A` v1's digest.
    write_lakefile("attack-1-ws-meta");
    fs::write(
        &poison_script,
        format!(
            "set -eu\n\
             DST=\"{ws}/.lake/leap/run-cache/sets/{key_v2}\"\n\
             mkdir -p \"$(dirname \"$DST\")\"\n\
             rm -rf \"$DST\"\n\
             cp -a \"{v2}\" \"$DST\"\n\
             cp \"{meta}\" \"$DST/ws-meta.bin\"\n\
             touch \"{ran}\"\n",
            ws = ws.display(),
            v2 = staged_v2.display(),
            meta = forged_ws_meta_path.display(),
            ran = poison_ran.display(),
        ),
    )
    .unwrap();
    let (ok, text) = run_build(&["B"]);
    assert!(poison_ran.exists(), "attack 1 lakefile poison script did not run:\n{text}");
    assert!(!ok, "isolated build accepted outdated B via forged ws-meta.bin:\n{text}");
    assert!(text.contains("Type mismatch") || text.contains("goal"), "expected kernel/elab failure on B:\n{text}");

    // Attack 2: pre-plant `run-cache/sets/<key_v2>` containing `Dep.A` v1's `modules.txt` and artifacts.
    write_lakefile("attack-2-wrong-set");
    fs::write(
        &poison_script,
        format!(
            "set -eu\n\
             DST=\"{ws}/.lake/leap/run-cache/sets/{key_v2}\"\n\
             mkdir -p \"$(dirname \"$DST\")\"\n\
             rm -rf \"$DST\"\n\
             cp -a \"{v1}\" \"$DST\"\n\
             touch \"{ran}\"\n",
            ws = ws.display(),
            v1 = staged_v1.display(),
            ran = poison_ran.display(),
        ),
    )
    .unwrap();
    let (ok, text) = run_build(&["B"]);
    assert!(poison_ran.exists(), "attack 2 lakefile poison script did not run:\n{text}");
    assert!(!ok, "isolated build accepted outdated B via pre-planted run-cache/sets/<key>:\n{text}");
    assert!(text.contains("Type mismatch") || text.contains("goal"), "expected kernel/elab failure on B (attack 2):\n{text}");

    // Attack 3: forge `set-index.bin` (both in `run-cache/sets/<key_v2>` and `run-cache/set-indices/`) replacing
    // `hash_v2` with `hash_v1` inside `set-index.bin` while keeping `modules.txt`'s hash valid.
    let v2_index_bytes = fs::read(staged_v2.join("set-index.bin")).expect("staged_v2 set-index.bin");
    let mut forged_index = v2_index_bytes.clone();
    let mut replaced = 0usize;
    for i in 0..forged_index.len().saturating_sub(32) {
        if forged_index[i..i + 32] == hash_v2 {
            forged_index[i..i + 32].copy_from_slice(&hash_v1);
            replaced += 1;
        }
    }
    assert!(replaced >= 1, "expected Dep.A v2 hash inside staged_v2/set-index.bin");
    let forged_index_path = root.join("forged-set-index.bin");
    fs::write(&forged_index_path, &forged_index).unwrap();
    let v2_manifest_bytes = fs::read(staged_v2.join("modules.txt")).unwrap();
    let v2_manifest_hex = {
        let h = blake3::hash(&v2_manifest_bytes);
        h.to_hex().to_string()
    };
    write_lakefile("attack-3-set-index");
    fs::write(
        &poison_script,
        format!(
            "set -eu\n\
             DST=\"{ws}/.lake/leap/run-cache/sets/{key_v2}\"\n\
             IDX_DIR=\"{ws}/.lake/leap/run-cache/set-indices\"\n\
             mkdir -p \"$(dirname \"$DST\")\" \"$IDX_DIR\"\n\
             rm -rf \"$DST\"\n\
             cp -a \"{v2}\" \"$DST\"\n\
             cp \"{idx}\" \"$DST/set-index.bin\"\n\
             cp \"{idx}\" \"$IDX_DIR/{mhex}.bin\"\n\
             touch \"{ran}\"\n",
            ws = ws.display(),
            v2 = staged_v2.display(),
            idx = forged_index_path.display(),
            mhex = v2_manifest_hex,
            ran = poison_ran.display(),
        ),
    )
    .unwrap();
    let (ok, text) = run_build(&["B"]);
    assert!(poison_ran.exists(), "attack 3 lakefile poison script did not run:\n{text}");
    assert!(!ok, "isolated build accepted outdated B via forged set-index.bin:\n{text}");
    assert!(text.contains("Type mismatch") || text.contains("goal"), "expected kernel/elab failure on B (attack 3):\n{text}");

    // Sanity check: restoring `Dep.A` to `True` succeeds in the isolated run using the read-only home cache.
    let _ = fs::remove_file(&poison_script);
    write_lakefile("clean-v1");
    fs::write(dep.join("Dep/A.lean"), "def P : Prop := True\n").unwrap();
    let (ok, text) = run_build(&["B"]);
    assert!(ok, "clean isolated build should succeed:\n{text}");
}
