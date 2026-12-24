/// Cross-module sibling name isolation acceptance tests (#530).
///
/// Every test builds two unrelated module families `S.DefA -> S.UseA -> S.LateA` and
/// `S.DefB -> S.UseB -> S.LateB` that declare colliding names in the same package (or in a
/// dependency package), without importing each other. Each family is built in isolation (one
/// process per family) and compared against whole-project builds (`-j 1`, `-j 4`, and warm
/// incremental rebuild): every module's artifact hash and messages must match its isolated
/// build identically, and stock `lake build` must accept the combined project.

struct SiblingCase {
    name: &'static str,
    files_a: &'static [(&'static str, &'static str)],
    files_b: &'static [(&'static str, &'static str)],
    precompile: bool,
}

#[derive(Debug, PartialEq, Eq)]
struct SiblingBuildResult {
    artifacts: std::collections::BTreeMap<String, String>,
    messages: std::collections::BTreeMap<String, String>,
}

fn sibling_build_output(
    leap: &std::path::Path,
    leap_home: &std::path::Path,
    elan: &std::path::Path,
    ws: &std::path::Path,
    lanes: &str,
) -> std::process::Output {
    let mut cmd = Command::new(leap);
    cmd.current_dir(ws)
        .args(["build"])
        .env("HOME", leap_home)
        .env("ELAN_HOME", elan)
        .env("LAKE_NO_CACHE", "1")
        .env("LEAP_CACHE_URL", "http://127.0.0.1:9")
        .env("LEAP_BUILD_LANES", lanes)
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH")
        .env_remove("LEAP_BUILD_CACHE");
    run_fixture_command(&mut cmd)
}

fn run_sibling_leap_build(
    leap: &std::path::Path,
    leap_home: &std::path::Path,
    elan: &std::path::Path,
    ws: &std::path::Path,
    lanes: &str,
    label: &str,
) -> SiblingBuildResult {
    let out = sibling_build_output(leap, leap_home, elan, ws, lanes);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "{label}: leap build failed (exit {:?})\nstdout:\n{stdout}\nstderr:\n{stderr}",
        out.status.code()
    );
    // Find the newest `.lake/leap/*/status.jsonl`.
    let leap_dir = ws.join(".lake/leap");
    let mut best: Option<(std::time::SystemTime, PathBuf)> = None;
    for entry in std::fs::read_dir(&leap_dir).unwrap().filter_map(Result::ok) {
        let status = entry.path().join("status.jsonl");
        if status.is_file() {
            let mtime = status.metadata().unwrap().modified().unwrap();
            if best.as_ref().is_none_or(|(t, _)| mtime >= *t) {
                best = Some((mtime, entry.path()));
            }
        }
    }
    let build_dir = best
        .unwrap_or_else(|| panic!("{label}: no status.jsonl under {}", leap_dir.display()))
        .1;
    let mut artifacts = std::collections::BTreeMap::new();
    let mut messages = std::collections::BTreeMap::new();
    for row in rows(&build_dir) {
        let module = row["module"].as_str().unwrap().to_owned();
        assert_eq!(row["status"], "built", "{label}: module {module} did not build: {row}");
        let art = row["artifact"].as_str().unwrap().to_owned();
        let msg = std::fs::read_to_string(build_dir.join(format!("{module}.messages"))).unwrap_or_default();
        artifacts.insert(module.clone(), art);
        messages.insert(module, msg);
    }
    SiblingBuildResult { artifacts, messages }
}

fn write_sibling_workspace(
    ws: &std::path::Path,
    files: &[(&str, &str)],
    precompile: bool,
) {
    let pre = if precompile { "precompileModules = true\n" } else { "" };
    let lakefile = format!(
        "name = \"sib\"\ndefaultTargets = [\"S\"]\n\n[[lean_lib]]\nname = \"S\"\nglobs = [\"S.+\"]\n{pre}"
    );
    std::fs::create_dir_all(ws.join("S")).unwrap();
    std::fs::write(ws.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    std::fs::write(ws.join("lakefile.toml"), lakefile).unwrap();
    for &(rel, src) in files {
        let path = ws.join(rel);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).unwrap();
        }
        std::fs::write(path, src).unwrap();
    }
}

fn check_sibling_isolation(case: &SiblingCase) {
    let fixture = Project::temporary(case.name);
    let root = &fixture.0;
    let (leap, base_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");

    // Helper: fresh isolated HOME sharing only the read-only toolchain & native symlinks.
    let fresh_home = |tag: &str| {
        let h = root.join(format!("home-{tag}"));
        let cache = h.join(".cache/leap");
        std::fs::create_dir_all(cache.join("toolchains")).unwrap();
        std::os::unix::fs::symlink(
            base_home.join(".cache/leap/toolchains").join(toolchain),
            cache.join("toolchains").join(toolchain),
        ).unwrap();
        std::os::unix::fs::symlink(
            base_home.join(".cache/leap/native"),
            cache.join("native"),
        ).unwrap();
        h
    };

    // 1. Verify stock Lean accepts the combined workspace.
    let mut combined: Vec<(&str, &str)> = Vec::with_capacity(case.files_a.len() + case.files_b.len());
    combined.extend_from_slice(case.files_a);
    combined.extend_from_slice(case.files_b);
    let ws_stock = root.join("stock");
    write_sibling_workspace(&ws_stock, &combined, case.precompile);
    let mut stock_cmd = Command::new(elan.join("toolchains").join(toolchain).join("bin/lake"));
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
        "{}: stock lake build failed\nstdout:\n{}\nstderr:\n{}",
        case.name,
        String::from_utf8_lossy(&stock_out.stdout),
        String::from_utf8_lossy(&stock_out.stderr),
    );

    // 2. Build isolated A and isolated B (ground truth: one process per family).
    let ws_a = root.join("iso-a");
    write_sibling_workspace(&ws_a, case.files_a, case.precompile);
    let res_a = run_sibling_leap_build(&leap, &fresh_home("iso-a"), &elan, &ws_a, "1", &format!("{}/iso-a", case.name));

    let ws_b = root.join("iso-b");
    write_sibling_workspace(&ws_b, case.files_b, case.precompile);
    let res_b = run_sibling_leap_build(&leap, &fresh_home("iso-b"), &elan, &ws_b, "1", &format!("{}/iso-b", case.name));

    let mut expected_artifacts = res_a.artifacts.clone();
    expected_artifacts.extend(res_b.artifacts.clone());
    let mut expected_messages = res_a.messages.clone();
    expected_messages.extend(res_b.messages.clone());

    // 3. Combined build at -j 1 and -j 4 (cold, fresh HOME each).
    for lanes in ["1", "4"] {
        let ws = root.join(format!("comb-j{lanes}"));
        let home = fresh_home(&format!("comb-j{lanes}"));
        write_sibling_workspace(&ws, &combined, case.precompile);
        let got = run_sibling_leap_build(&leap, &home, &elan, &ws, lanes, &format!("{}/comb-j{lanes}", case.name));
        assert_eq!(
            got.artifacts, expected_artifacts,
            "{}/comb-j{lanes}: artifact mismatch against isolated builds",
            case.name
        );
        assert_eq!(
            got.messages, expected_messages,
            "{}/comb-j{lanes}: message mismatch against isolated builds",
            case.name
        );

        // 4. Warm incremental build on the -j 4 workspace: add a fresh downstream module per family
        //    so cached parser/runtime state from the cold build is exercised across siblings.
        if lanes == "4" {
            let warm_a = "import S.UseA\ndef warmSentinelA : Nat := 1\n";
            let warm_b = "import S.UseB\ndef warmSentinelB : Nat := 2\n";
            std::fs::write(ws_a.join("S/WarmA.lean"), warm_a).unwrap();
            let iso_warm_a = run_sibling_leap_build(&leap, &fresh_home("iso-warm-a"), &elan, &ws_a, "1", &format!("{}/iso-warm-a", case.name));
            std::fs::write(ws_b.join("S/WarmB.lean"), warm_b).unwrap();
            let iso_warm_b = run_sibling_leap_build(&leap, &fresh_home("iso-warm-b"), &elan, &ws_b, "1", &format!("{}/iso-warm-b", case.name));

            std::fs::write(ws.join("S/WarmA.lean"), warm_a).unwrap();
            std::fs::write(ws.join("S/WarmB.lean"), warm_b).unwrap();
            let got_warm = run_sibling_leap_build(&leap, &home, &elan, &ws, "4", &format!("{}/warm-j4", case.name));
            let mut exp_warm_art = iso_warm_a.artifacts;
            exp_warm_art.extend(iso_warm_b.artifacts);
            let mut exp_warm_msg = iso_warm_a.messages;
            exp_warm_msg.extend(iso_warm_b.messages);
            assert_eq!(
                got_warm.artifacts, exp_warm_art,
                "{}/warm-j4: artifact mismatch against isolated warm builds",
                case.name
            );
            assert_eq!(
                got_warm.messages, exp_warm_msg,
                "{}/warm-j4: message mismatch against isolated warm builds",
                case.name
            );
        }
    }
}

// =========================================================================
// Layer 1: Native parser tables (active in CI)
// =========================================================================

#[test]
fn sibling_isolation_infix() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_infix",
        files_a: &[
            ("S/DefA.lean", "infixl:65 \" ⊞ \" => Nat.add\n"),
            ("S/UseA.lean", "import S.DefA\ndef useA : Nat := 1 ⊞ 2 * 3\nexample : useA = 7 := rfl\n"),
            ("S/LateA.lean", "import S.UseA\ndef lateA : Nat := 1 ⊞ 2 * 3\nexample : lateA = 7 := rfl\n"),
        ],
        files_b: &[
            ("S/DefB.lean", "infixl:75 \" ⊞ \" => Nat.add\n"),
            ("S/UseB.lean", "import S.DefB\ndef useB : Nat := 1 ⊞ 2 * 3\nexample : useB = 9 := rfl\n"),
            ("S/LateB.lean", "import S.UseB\ndef lateB : Nat := 1 ⊞ 2 * 3\nexample : lateB = 9 := rfl\n"),
        ],
        precompile: false,
    });
}

#[test]
fn sibling_isolation_module_infix() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_mod_infix",
        files_a: &[
            ("S/DefA.lean", "module\npublic section\ninfixl:65 \" ⊞ \" => Nat.add\n"),
            ("S/UseA.lean", "module\npublic import S.DefA\n@[expose] public def useA : Nat := 1 ⊞ 2 * 3\nexample : useA = 7 := rfl\n"),
            ("S/LateA.lean", "module\npublic import S.UseA\n@[expose] public def lateA : Nat := 1 ⊞ 2 * 3\nexample : lateA = 7 := by simp [lateA]\n"),
        ],
        files_b: &[
            ("S/DefB.lean", "module\npublic section\ninfixl:75 \" ⊞ \" => Nat.add\n"),
            ("S/UseB.lean", "module\npublic import S.DefB\n@[expose] public def useB : Nat := 1 ⊞ 2 * 3\nexample : useB = 9 := rfl\n"),
            ("S/LateB.lean", "module\npublic import S.UseB\n@[expose] public def lateB : Nat := 1 ⊞ 2 * 3\nexample : lateB = 9 := by simp [lateB]\n"),
        ],
        precompile: false,
    });
}

#[test]
fn sibling_isolation_syntax() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_syntax",
        files_a: &[
            ("S/DefA.lean", "syntax (name := sibSyn) \"sibkw\" term : term\nmacro_rules | `(sibSyn| sibkw $x) => `($x + 1)\n"),
            ("S/UseA.lean", "import S.DefA\ndef useA : Nat := sibkw 10\nexample : useA = 11 := rfl\n"),
            ("S/LateA.lean", "import S.UseA\ndef lateA : Nat := sibkw 20\nexample : lateA = 21 := rfl\n"),
        ],
        files_b: &[
            ("S/DefB.lean", "syntax (name := sibSyn) \"sibkw\" term \"endk\" : term\nmacro_rules | `(sibSyn| sibkw $x endk) => `($x + 100)\n"),
            ("S/UseB.lean", "import S.DefB\ndef useB : Nat := sibkw 10 endk\nexample : useB = 110 := rfl\n"),
            ("S/LateB.lean", "import S.UseB\ndef lateB : Nat := sibkw 20 endk\nexample : lateB = 120 := rfl\n"),
        ],
        precompile: false,
    });
}

#[test]
fn sibling_isolation_syntax_cat() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_syntax_cat",
        files_a: &[
            ("S/DefA.lean", "declare_syntax_cat sibCat\nsyntax \"ca\" : sibCat\nsyntax \"run_sib_cat \" sibCat : term\nmacro_rules | `(run_sib_cat ca) => `(11)\n"),
            ("S/UseA.lean", "import S.DefA\ndef useA : Nat := run_sib_cat ca\nexample : useA = 11 := rfl\n"),
            ("S/LateA.lean", "import S.UseA\ndef lateA : Nat := useA + 1\nexample : lateA = 12 := rfl\n"),
        ],
        files_b: &[
            ("S/DefB.lean", "declare_syntax_cat sibCat\nsyntax \"cb\" : sibCat\nsyntax \"run_sib_cat \" sibCat : term\nmacro_rules | `(run_sib_cat cb) => `(22)\n"),
            ("S/UseB.lean", "import S.DefB\ndef useB : Nat := run_sib_cat cb\nexample : useB = 22 := rfl\n"),
            ("S/LateB.lean", "import S.UseB\ndef lateB : Nat := useB + 1\nexample : lateB = 23 := rfl\n"),
        ],
        precompile: false,
    });
}

#[test]
fn sibling_isolation_parser_of_stack() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_parser_of_stack",
        files_a: &[
            (
                "S/DefA.lean",
                "import Lean\nopen Lean Parser\n\ndef sibAtom : ParserDescr := .symbol \"atom_a\"\nsyntax \"use_atom \" sibAtom : term\nmacro_rules | `(use_atom atom_a) => `(101)\n",
            ),
            ("S/UseA.lean", "import S.DefA\ndef useA : Nat := use_atom atom_a\nexample : useA = 101 := rfl\n"),
            ("S/LateA.lean", "import S.UseA\ndef lateA : Nat := use_atom atom_a\nexample : lateA = 101 := rfl\n"),
        ],
        files_b: &[
            (
                "S/DefB.lean",
                "import Lean\nopen Lean Parser\n\ndef sibAtom : ParserDescr := .symbol \"atom_b\"\nsyntax \"use_atom \" sibAtom : term\nmacro_rules | `(use_atom atom_b) => `(202)\n",
            ),
            ("S/UseB.lean", "import S.DefB\ndef useB : Nat := use_atom atom_b\nexample : useB = 202 := rfl\n"),
            ("S/LateB.lean", "import S.UseB\ndef lateB : Nat := use_atom atom_b\nexample : lateB = 202 := rfl\n"),
        ],
        precompile: false,
    });
}

/// Two sibling modules inside a dependency package declare colliding parsers (`infixl:65` vs `infixl:75`
/// and colliding `syntax (name := ...)`). Exercises dependency `compile_modules`, `warm`, and `FlatParsers`
/// cache round-trip across separate consumer builds.
#[test]
fn sibling_isolation_dep_parsers() {
    let fixture = Project::temporary("sib_dep_parsers");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");

    let dep_lakefile = "name = \"dep\"\ndefaultTargets = [\"Dep\"]\n\n[[lean_lib]]\nname = \"Dep\"\nglobs = [\"Dep.+\"]\n";
    let app_lakefile = "name = \"app\"\ndefaultTargets = [\"App\"]\n\n[[require]]\nname = \"dep\"\npath = \"packages/dep\"\n\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n";
    let dep_a = "infixl:65 \" ⊞ \" => Nat.add\nsyntax (name := depSyn) \"depkw\" term : term\nmacro_rules | `(depSyn| depkw $x) => `($x + 1)\n";
    let dep_b = "infixl:75 \" ⊞ \" => Nat.add\nsyntax (name := depSyn) \"depkw\" term \"endk\" : term\nmacro_rules | `(depSyn| depkw $x endk) => `($x + 100)\n";
    let app_a = "import Dep.A\ndef appA : Nat := (1 ⊞ 2 * 3) + depkw 5\nexample : appA = 13 := rfl\n";
    let app_b = "import Dep.B\ndef appB : Nat := (1 ⊞ 2 * 3) + depkw 5 endk\nexample : appB = 114 := rfl\n";

    // Stock sanity check.
    let ws_stock = root.join("stock");
    std::fs::create_dir_all(ws_stock.join("packages/dep/Dep")).unwrap();
    std::fs::create_dir_all(ws_stock.join("App")).unwrap();
    for (rel, src) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("lakefile.toml", app_lakefile),
        ("packages/dep/lakefile.toml", dep_lakefile),
        ("packages/dep/Dep/A.lean", dep_a),
        ("packages/dep/Dep/B.lean", dep_b),
        ("App/UseA.lean", app_a),
        ("App/UseB.lean", app_b),
    ] {
        std::fs::write(ws_stock.join(rel), src).unwrap();
    }
    let mut stock_cmd = Command::new(elan.join("toolchains").join(toolchain).join("bin/lake"));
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
        "sib_dep_parsers: stock lake build failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&stock_out.stdout),
        String::from_utf8_lossy(&stock_out.stderr),
    );

    // Leap cold build (-j 1) builds the dependency set and `parsers-base.bin` with both Dep.A and Dep.B.
    let ws_leap = root.join("leap");
    std::fs::create_dir_all(ws_leap.join("packages/dep/Dep")).unwrap();
    std::fs::create_dir_all(ws_leap.join("App")).unwrap();
    for (rel, src) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("lakefile.toml", app_lakefile),
        ("packages/dep/lakefile.toml", dep_lakefile),
        ("packages/dep/Dep/A.lean", dep_a),
        ("packages/dep/Dep/B.lean", dep_b),
        ("App/UseA.lean", app_a),
        ("App/UseB.lean", app_b),
    ] {
        std::fs::write(ws_leap.join(rel), src).unwrap();
    }
    let cold = run_sibling_leap_build(&leap, &leap_home, &elan, &ws_leap, "1", "sib_dep_parsers/cold-j1");
    assert!(cold.artifacts.contains_key("App.UseA") && cold.artifacts.contains_key("App.UseB"));

    // Warm build (-j 4) reloads `parsers-base.bin` (`FlatParsers`) and compiles two new consumers against it.
    std::fs::write(
        ws_leap.join("App/WarmA.lean"),
        "import Dep.A\ndef warmA : Nat := (1 ⊞ 2 * 3) + depkw 10\nexample : warmA = 18 := rfl\n",
    ).unwrap();
    std::fs::write(
        ws_leap.join("App/WarmB.lean"),
        "import Dep.B\ndef warmB : Nat := (1 ⊞ 2 * 3) + depkw 10 endk\nexample : warmB = 119 := rfl\n",
    ).unwrap();
    let warm = run_sibling_leap_build(&leap, &leap_home, &elan, &ws_leap, "4", "sib_dep_parsers/warm-j4");
    assert!(warm.artifacts.contains_key("App.WarmA") && warm.artifacts.contains_key("App.WarmB"));
}

// =========================================================================
// Layer 2: Runtime functions, learned tables, precompiled native, @[export]
// =========================================================================

#[test]
fn sibling_isolation_lean_parser() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_lean_parser",
        files_a: &[
            (
                "S/DefA.lean",
                "import Lean\nopen Lean Parser PrettyPrinter\ndef sibLeanFn : ParserFn := fun c s =>\n  let s := tokenFn [] c s\n  if s.hasError then s else\n  match s.stxStack.back with\n  | .ident _ _ `lpa _ => s\n  | _ => s.mkUnexpectedError \"expected lpa\"\ndef sibLeanP : Parser := { fn := sibLeanFn }\n@[combinator_formatter sibLeanP] def sibLeanP.formatter : Formatter := pure ()\n@[combinator_parenthesizer sibLeanP] def sibLeanP.parenthesizer : Parenthesizer := pure ()\nsyntax (name := sibLpA) \"use_lp \" sibLeanP : term\n@[macro sibLpA] def sibLpMacA : Macro := fun _ => `(11)\n",
            ),
            ("S/UseA.lean", "import S.DefA\ndef useA : Nat := use_lp lpa\nexample : useA = 11 := rfl\n"),
            ("S/LateA.lean", "import S.UseA\ndef lateA : Nat := use_lp lpa\nexample : lateA = 11 := rfl\n"),
        ],
        files_b: &[
            (
                "S/DefB.lean",
                "import Lean\nopen Lean Parser PrettyPrinter\ndef sibLeanFn : ParserFn := fun c s =>\n  let s := tokenFn [] c s\n  if s.hasError then s else\n  match s.stxStack.back with\n  | .ident _ _ `lpb _ => s\n  | _ => s.mkUnexpectedError \"expected lpb\"\ndef sibLeanP : Parser := { fn := sibLeanFn }\n@[combinator_formatter sibLeanP] def sibLeanP.formatter : Formatter := pure ()\n@[combinator_parenthesizer sibLeanP] def sibLeanP.parenthesizer : Parenthesizer := pure ()\nsyntax (name := sibLpB) \"use_lp \" sibLeanP : term\n@[macro sibLpB] def sibLpMacB : Macro := fun _ => `(22)\n",
            ),
            ("S/UseB.lean", "import S.DefB\ndef useB : Nat := use_lp lpb\nexample : useB = 22 := rfl\n"),
            ("S/LateB.lean", "import S.UseB\ndef lateB : Nat := use_lp lpb\nexample : lateB = 22 := rfl\n"),
        ],
        precompile: false,
    });
}

#[test]
fn sibling_isolation_noinline_helper() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_noinline",
        files_a: &[
            (
                "S/DefA.lean",
                "import Lean\nopen Lean\n@[noinline] def sharedFn (n : Nat) : Nat := n + 10\nmacro \"call_shared\" : term => return Syntax.mkNumLit (toString (sharedFn 1))\n",
            ),
            ("S/UseA.lean", "import S.DefA\ndef useA : Nat := call_shared\nexample : useA = 11 := rfl\n"),
            ("S/LateA.lean", "import S.UseA\ndef lateA : Nat := call_shared\nexample : lateA = 11 := rfl\n"),
        ],
        files_b: &[
            (
                "S/DefB.lean",
                "import Lean\nopen Lean\n@[noinline] def sharedFn (n : Nat) : Nat := n + 200\nmacro \"call_shared\" : term => return Syntax.mkNumLit (toString (sharedFn 1))\n",
            ),
            ("S/UseB.lean", "import S.DefB\ndef useB : Nat := call_shared\nexample : useB = 201 := rfl\n"),
            ("S/LateB.lean", "import S.UseB\ndef lateB : Nat := call_shared\nexample : lateB = 201 := rfl\n"),
        ],
        precompile: false,
    });
}

#[test]
fn sibling_isolation_macro() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_macro",
        files_a: &[
            (
                "S/DefA.lean",
                "import Lean\nopen Lean\nsyntax (name := mSynA) \"run_m\" : term\n@[macro mSynA] def myMacro : Macro := fun _ => `(10)\n",
            ),
            ("S/UseA.lean", "import S.DefA\ndef useA : Nat := run_m\nexample : useA = 10 := rfl\n"),
            ("S/LateA.lean", "import S.UseA\ndef lateA : Nat := run_m\nexample : lateA = 10 := rfl\n"),
        ],
        files_b: &[
            (
                "S/DefB.lean",
                "import Lean\nopen Lean\nsyntax (name := mSynB) \"run_m\" : term\n@[macro mSynB] def myMacro : Macro := fun _ => `(20)\n",
            ),
            ("S/UseB.lean", "import S.DefB\ndef useB : Nat := run_m\nexample : useB = 20 := rfl\n"),
            ("S/LateB.lean", "import S.UseB\ndef lateB : Nat := run_m\nexample : lateB = 20 := rfl\n"),
        ],
        precompile: false,
    });
}

#[test]
fn sibling_isolation_precompile_modules() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_precompile",
        files_a: &[
            (
                "S/DefA.lean",
                "import Lean\nopen Lean\n@[noinline] def sharedFn (n : Nat) : Nat := n + 10\nsyntax (name := pmSynA) \"run_pm\" : term\n@[macro pmSynA] def myMacro : Macro := fun _ => return Syntax.mkNumLit (toString (sharedFn 1))\n",
            ),
            ("S/UseA.lean", "import S.DefA\ndef useA : Nat := run_pm\nexample : useA = 11 := rfl\n"),
            ("S/LateA.lean", "import S.UseA\ndef lateA : Nat := run_pm\nexample : lateA = 11 := rfl\n"),
        ],
        files_b: &[
            (
                "S/DefB.lean",
                "import Lean\nopen Lean\n@[noinline] def sharedFn (n : Nat) : Nat := n + 200\nsyntax (name := pmSynB) \"run_pm\" : term\n@[macro pmSynB] def myMacro : Macro := fun _ => return Syntax.mkNumLit (toString (sharedFn 1))\n",
            ),
            ("S/UseB.lean", "import S.DefB\ndef useB : Nat := run_pm\nexample : useB = 201 := rfl\n"),
            ("S/LateB.lean", "import S.UseB\ndef lateB : Nat := run_pm\nexample : lateB = 201 := rfl\n"),
        ],
        precompile: true,
    });
}

#[test]
fn sibling_isolation_export_attr() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_export",
        files_a: &[
            ("S/DefA.lean", "@[export sib_c_sym] def expA (n : Nat) : Nat := n + 1\n"),
            ("S/WrapA.lean", "import S.DefA\n@[extern \"sib_c_sym\"] opaque callExpA (n : Nat) : Nat\n"),
            (
                "S/UseA.lean",
                "import Lean\nimport S.WrapA\nopen Lean\nmacro \"run_exp_a\" : term => return Syntax.mkNumLit (toString (callExpA 5))\ndef useA : Nat := run_exp_a\nexample : useA = 6 := rfl\n",
            ),
            ("S/LateA.lean", "import S.UseA\ndef lateA : Nat := run_exp_a + 1\nexample : lateA = 7 := rfl\n"),
        ],
        files_b: &[
            ("S/DefB.lean", "@[export sib_c_sym] def expB (n : Nat) : Nat := n + 100\n"),
            ("S/WrapB.lean", "import S.DefB\n@[extern \"sib_c_sym\"] opaque callExpB (n : Nat) : Nat\n"),
            (
                "S/UseB.lean",
                "import Lean\nimport S.WrapB\nopen Lean\nmacro \"run_exp_b\" : term => return Syntax.mkNumLit (toString (callExpB 5))\ndef useB : Nat := run_exp_b\nexample : useB = 105 := rfl\n",
            ),
            ("S/LateB.lean", "import S.UseB\ndef lateB : Nat := run_exp_b + 1\nexample : lateB = 106 := rfl\n"),
        ],
        precompile: true,
    });
}

#[test]
fn sibling_isolation_eval_const_unimported() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_eval_unimp",
        files_a: &[
            ("S/DefA.lean", "def onlyInDefA : Nat := 42\n"),
            (
                "S/UseA.lean",
                "import Lean\nimport S.DefA\nopen Lean Elab Term\nelab \"eval_a\" : term => do\n  let env ← getEnv\n  match unsafe env.evalConst Nat {} `onlyInDefA with\n  | .ok n => return mkNatLit n\n  | .error e => throwError e\ndef useA : Nat := eval_a\nexample : useA = 42 := rfl\n",
            ),
            ("S/LateA.lean", "import S.UseA\ndef lateA : Nat := eval_a\nexample : lateA = 42 := rfl\n"),
        ],
        files_b: &[
            ("S/DefB.lean", "def onlyInDefB : Nat := 7\n"),
            (
                "S/UseB.lean",
                "import Lean\nimport S.DefB\nopen Lean Elab Term\nelab \"eval_unimp\" : term => do\n  let env ← getEnv\n  match unsafe env.evalConst Nat {} `onlyInDefA with\n  | .ok n => throwError s!\"leaked unimported constant: {n}\"\n  | .error e =>\n    if e != \"(interpreter) unknown declaration 'onlyInDefA'\" then\n      throwError s!\"unexpected evalConst error: {e}\"\n    logInfo e\n    return mkNatLit 1\ndef useB : Nat := eval_unimp\nexample : useB = 1 := rfl\n",
            ),
            ("S/LateB.lean", "import S.UseB\ndef lateB : Nat := eval_unimp\nexample : lateB = 1 := rfl\n"),
        ],
        precompile: true,
    });
}

/// Two sibling modules inside a precompiled dependency package declare colliding `@[noinline]`
/// helpers and macros. Exercises `rt.ir_dup_collisions`, `dep_dup_fids`, startup `dup_mods`
/// skipping, and warm dependency-set reuse across separate consumers.
#[test]
fn sibling_isolation_dep_runtime() {
    let fixture = Project::temporary("sib_dep_runtime");
    let root = &fixture.0;
    let (leap, base_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");

    let fresh_home = |tag: &str| {
        let h = root.join(format!("home-{tag}"));
        let cache = h.join(".cache/leap");
        std::fs::create_dir_all(cache.join("toolchains")).unwrap();
        std::os::unix::fs::symlink(
            base_home.join(".cache/leap/toolchains").join(toolchain),
            cache.join("toolchains").join(toolchain),
        ).unwrap();
        std::os::unix::fs::symlink(
            base_home.join(".cache/leap/native"),
            cache.join("native"),
        ).unwrap();
        h
    };

    let dep_lakefile = "name = \"dep_pkg\"\ndefaultTargets = [\"DepA\", \"DepB\"]\n\n[[lean_lib]]\nname = \"DepA\"\nprecompileModules = true\n\n[[lean_lib]]\nname = \"DepB\"\nprecompileModules = true\n";
    let app_lakefile = "name = \"app\"\ndefaultTargets = [\"App\"]\n\n[[require]]\nname = \"dep_pkg\"\npath = \"packages/dep_pkg\"\n\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n";
    let dep_a = "import Lean\nopen Lean\n@[noinline] def depShared (n : Nat) : Nat := n + 10\n@[noinline] def depTyped (n : Nat) : Nat := n + 1\ndef depConstA : Nat := depTyped 40\nsyntax (name := dSynA) \"run_dep\" : term\n@[macro dSynA] def depMac : Macro := fun _ => return Syntax.mkNumLit (toString (depShared 1 + depConstA))\n";
    let dep_b = "import Lean\nopen Lean\n@[noinline] def depShared (n : Nat) : Nat := n + 200\n@[noinline] def depTyped (s : String) : String := s.trimAscii.copy\ndef depConstB : String := depTyped \"  hi  \"\nsyntax (name := dSynB) \"run_dep\" : term\n@[macro dSynB] def depMac : Macro := fun _ => return Syntax.mkNumLit (toString (depShared 1 + depConstB.length))\n";
    let app_files = [
        ("App/UseA.lean", "import DepA\ndef useA : Nat := run_dep\nexample : useA = 52 := rfl\n"),
        ("App/UseB.lean", "import DepB\ndef useB : Nat := run_dep\nexample : useB = 203 := rfl\n"),
        ("App/LateA.lean", "import DepA\ndef lateA : Nat := run_dep\nexample : lateA = 52 := rfl\n"),
        ("App/LateB.lean", "import DepB\ndef lateB : Nat := run_dep\nexample : lateB = 203 := rfl\n"),
    ];
    let write_ws = |dir: &std::path::Path| {
        std::fs::create_dir_all(dir.join("packages/dep_pkg")).unwrap();
        std::fs::create_dir_all(dir.join("App")).unwrap();
        for (rel, src) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.toml", app_lakefile),
            ("packages/dep_pkg/lakefile.toml", dep_lakefile),
            ("packages/dep_pkg/DepA.lean", dep_a),
            ("packages/dep_pkg/DepB.lean", dep_b),
        ] {
            std::fs::write(dir.join(rel), src).unwrap();
        }
        for &(rel, body) in &app_files {
            std::fs::write(dir.join(rel), body).unwrap();
        }
    };

    let ws_stock = root.join("stock");
    write_ws(&ws_stock);
    let mut stock_cmd = Command::new(elan.join("toolchains").join(toolchain).join("bin/lake"));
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
        "sib_dep_runtime: stock lake build failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&stock_out.stdout),
        String::from_utf8_lossy(&stock_out.stderr),
    );

    let ws_j1 = root.join("leap-j1");
    write_ws(&ws_j1);
    let r_j1 = run_sibling_leap_build(&leap, &fresh_home("j1"), &elan, &ws_j1, "1", "sib_dep_runtime/j1");
    for m in ["App.UseA", "App.UseB", "App.LateA", "App.LateB"] {
        assert!(r_j1.artifacts.contains_key(m), "missing {m} in sib_dep_runtime/j1");
    }

    let ws_j4 = root.join("leap-j4");
    write_ws(&ws_j4);
    let home_j4 = fresh_home("j4");
    let r_j4 = run_sibling_leap_build(&leap, &home_j4, &elan, &ws_j4, "4", "sib_dep_runtime/j4");
    assert_eq!(r_j1.artifacts, r_j4.artifacts, "sib_dep_runtime: -j 1 and -j 4 artifact hashes must match");
    assert_eq!(r_j1.messages, r_j4.messages, "sib_dep_runtime: -j 1 and -j 4 messages must match");

    // Warm incremental build over the cached dependency set.
    std::fs::write(
        ws_j4.join("App/WarmA.lean"),
        "import DepA\ndef warmA : Nat := run_dep\nexample : warmA = 52 := rfl\n",
    ).unwrap();
    std::fs::write(
        ws_j4.join("App/WarmB.lean"),
        "import DepB\ndef warmB : Nat := run_dep\nexample : warmB = 203 := rfl\n",
    ).unwrap();
    let warm = run_sibling_leap_build(&leap, &home_j4, &elan, &ws_j4, "4", "sib_dep_runtime/warm-j4");
    assert!(warm.artifacts.contains_key("App.WarmA") && warm.artifacts.contains_key("App.WarmB"));
}

// =========================================================================
// Layer 3: Env::tables, DefinitionMetadata, and Info
// =========================================================================

#[test]
fn sibling_isolation_def() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_def",
        files_a: &[
            ("S/DefA.lean", "def sharedVal : Nat := 11\n"),
            ("S/UseA.lean", "import S.DefA\ndef useA : Nat := sharedVal\nexample : useA = 11 := rfl\n"),
            ("S/LateA.lean", "import S.UseA\ndef lateA : Nat := sharedVal + 1\nexample : lateA = 12 := rfl\n"),
        ],
        files_b: &[
            ("S/DefB.lean", "def sharedVal : Nat := 22\n"),
            ("S/UseB.lean", "import S.DefB\ndef useB : Nat := sharedVal\nexample : useB = 22 := rfl\n"),
            ("S/LateB.lean", "import S.UseB\ndef lateB : Nat := sharedVal + 1\nexample : lateB = 23 := rfl\n"),
        ],
        precompile: false,
    });
}

#[test]
fn sibling_isolation_structure() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_structure",
        files_a: &[
            ("S/DefA.lean", "structure SharedFoo where x : Nat\n"),
            ("S/UseA.lean", "import S.DefA\ndef useA : SharedFoo := { x := 1 }\nexample : useA.x = 1 := rfl\n"),
            ("S/LateA.lean", "import S.UseA\ndef lateA (f : SharedFoo) : Nat := f.x\n"),
        ],
        files_b: &[
            ("S/DefB.lean", "structure SharedFoo where y : String\n"),
            ("S/UseB.lean", "import S.DefB\ndef useB : SharedFoo := { y := \"hi\" }\nexample : useB.y = \"hi\" := rfl\n"),
            ("S/LateB.lean", "import S.UseB\ndef lateB (f : SharedFoo) : String := f.y\n"),
        ],
        precompile: false,
    });
}

#[test]
fn sibling_isolation_class_instance() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_class_inst",
        files_a: &[
            ("S/DefA.lean", "class SharedC (α : Type) where val : Nat\ninstance : SharedC Nat := ⟨11⟩\n"),
            ("S/UseA.lean", "import S.DefA\ndef useA : Nat := SharedC.val Nat\nexample : useA = 11 := rfl\n"),
            ("S/LateA.lean", "import S.UseA\ndef lateA : Nat := SharedC.val Nat + 1\nexample : lateA = 12 := rfl\n"),
        ],
        files_b: &[
            ("S/DefB.lean", "class SharedC (α : Type) where val : Nat\ninstance : SharedC Nat := ⟨22⟩\n"),
            ("S/UseB.lean", "import S.DefB\ndef useB : Nat := SharedC.val Nat\nexample : useB = 22 := rfl\n"),
            ("S/LateB.lean", "import S.UseB\ndef lateB : Nat := SharedC.val Nat + 1\nexample : lateB = 23 := rfl\n"),
        ],
        precompile: false,
    });
}

#[test]
fn sibling_isolation_wf_rec() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_wf_rec",
        files_a: &[
            (
                "S/DefA.lean",
                "def sharedWf (n : Nat) : Nat := if h : n = 0 then 1 else 1 + sharedWf (n / 2)\ntermination_by n\n",
            ),
            ("S/UseA.lean", "import S.DefA\ntheorem useA : sharedWf 2 = 3 := by simp [sharedWf]\n"),
            ("S/LateA.lean", "import S.UseA\ntheorem lateA : sharedWf 0 = 1 := by simp [sharedWf]\n"),
        ],
        files_b: &[
            (
                "S/DefB.lean",
                "def sharedWf (n : Nat) : Nat := if h : n = 0 then 10 else 2 + sharedWf (n / 2)\ntermination_by n\n",
            ),
            ("S/UseB.lean", "import S.DefB\ntheorem useB : sharedWf 2 = 14 := by simp [sharedWf]\n"),
            ("S/LateB.lean", "import S.UseB\ntheorem lateB : sharedWf 0 = 10 := by simp [sharedWf]\n"),
        ],
        precompile: false,
    });
}

#[test]
fn sibling_isolation_struct_rec() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_struct_rec",
        files_a: &[
            ("S/DefA.lean", "def sharedSr : Nat → Nat | 0 => 1 | n + 1 => 1 + sharedSr n\n"),
            ("S/UseA.lean", "import S.DefA\ndef useA : Nat := sharedSr 3\nexample : useA = 4 := rfl\n"),
            ("S/LateA.lean", "import S.UseA\ntheorem lateA (n : Nat) : sharedSr (n + 1) = 1 + sharedSr n := by simp [sharedSr]\n"),
        ],
        files_b: &[
            ("S/DefB.lean", "def sharedSr : Nat → Nat | 0 => 10 | n + 1 => 2 + sharedSr n\n"),
            ("S/UseB.lean", "import S.DefB\ndef useB : Nat := sharedSr 3\nexample : useB = 16 := rfl\n"),
            ("S/LateB.lean", "import S.UseB\ntheorem lateB (n : Nat) : sharedSr (n + 1) = 2 + sharedSr n := by simp [sharedSr]\n"),
        ],
        precompile: false,
    });
}

#[test]
fn sibling_isolation_matcher() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_matcher",
        files_a: &[
            ("S/DefA.lean", "def sharedMatch (x : Option Nat) : Nat := match x with | none => 1 | some n => n + 1\n"),
            ("S/UseA.lean", "import S.DefA\ndef useA : Nat := sharedMatch (some 5)\nexample : useA = 6 := rfl\n"),
            ("S/LateA.lean", "import S.UseA\ntheorem lateA : sharedMatch none = 1 := by simp [sharedMatch]\n"),
        ],
        files_b: &[
            ("S/DefB.lean", "def sharedMatch (x : Option Nat) : Nat := match x with | none => 100 | some n => n + 100\n"),
            ("S/UseB.lean", "import S.DefB\ndef useB : Nat := sharedMatch (some 5)\nexample : useB = 105 := rfl\n"),
            ("S/LateB.lean", "import S.UseB\ntheorem lateB : sharedMatch none = 100 := by simp [sharedMatch]\n"),
        ],
        precompile: false,
    });
}

/// Two sibling modules inside a dependency package declare colliding `structure`, `class` + `instance`,
/// well-founded recursion, and structural recursion. Exercises multi-owner `elab.bin`, `lazy_deps.bin`,
/// and `set-data.bin` (`BaseRecEqnIndex`) across `-j 1`, `-j 4`, and warm snapshot reuse.
#[test]
fn sibling_isolation_dep_info() {
    let fixture = Project::temporary("sib_dep_info");
    let root = &fixture.0;
    let (leap, base_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");

    let fresh_home = |tag: &str| {
        let h = root.join(format!("home-{tag}"));
        let cache = h.join(".cache/leap");
        std::fs::create_dir_all(cache.join("toolchains")).unwrap();
        std::os::unix::fs::symlink(
            base_home.join(".cache/leap/toolchains").join(toolchain),
            cache.join("toolchains").join(toolchain),
        ).unwrap();
        std::os::unix::fs::symlink(
            base_home.join(".cache/leap/native"),
            cache.join("native"),
        ).unwrap();
        h
    };

    let dep_lakefile = "name = \"dep_info\"\ndefaultTargets = [\"DepA\", \"DepB\"]\n\n[[lean_lib]]\nname = \"DepA\"\n\n[[lean_lib]]\nname = \"DepB\"\n";
    let app_lakefile = "name = \"app\"\ndefaultTargets = [\"App\"]\n\n[[require]]\nname = \"dep_info\"\npath = \"packages/dep_info\"\n\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n";
    let dep_a = concat!(
        "structure DepFoo where x : Nat\n",
        "class DepCls (α : Type) where v : Nat\n",
        "instance : DepCls Nat := ⟨11⟩\n",
        "def depWf (n : Nat) : Nat := if h : n = 0 then 1 else 1 + depWf (n / 2)\ntermination_by n\n",
        "def depSr : Nat → Nat | 0 => 1 | n + 1 => 1 + depSr n\n",
    );
    let dep_b = concat!(
        "structure DepFoo where y : String\n",
        "class DepCls (α : Type) where v : Nat\n",
        "instance : DepCls Nat := ⟨22⟩\n",
        "def depWf (n : Nat) : Nat := if h : n = 0 then 10 else 2 + depWf (n / 2)\ntermination_by n\n",
        "def depSr : Nat → Nat | 0 => 10 | n + 1 => 2 + depSr n\n",
    );
    let app_files = [
        (
            "App/UseA.lean",
            concat!(
                "import DepA\n",
                "def fooA : DepFoo := { x := 7 }\n",
                "example : fooA.x = 7 := rfl\n",
                "example : DepCls.v Nat = 11 := rfl\n",
                "theorem wfA : depWf 2 = 3 := by simp [depWf]\n",
                "theorem srA (n : Nat) : depSr (n + 1) = 1 + depSr n := by simp [depSr]\n",
                "theorem indA (n : Nat) : depWf n ≥ 1 := by fun_induction depWf n with | case1 => omega | case2 n h ih => omega\n",
            ),
        ),
        (
            "App/UseB.lean",
            concat!(
                "import DepB\n",
                "def fooB : DepFoo := { y := \"ok\" }\n",
                "example : fooB.y = \"ok\" := rfl\n",
                "example : DepCls.v Nat = 22 := rfl\n",
                "theorem wfB : depWf 2 = 14 := by simp [depWf]\n",
                "theorem srB (n : Nat) : depSr (n + 1) = 2 + depSr n := by simp [depSr]\n",
                "theorem indB (n : Nat) : depWf n ≥ 10 := by fun_induction depWf n with | case1 => omega | case2 n h ih => omega\n",
            ),
        ),
    ];
    let write_ws = |dir: &std::path::Path| {
        std::fs::create_dir_all(dir.join("packages/dep_info")).unwrap();
        std::fs::create_dir_all(dir.join("App")).unwrap();
        for (rel, src) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.toml", app_lakefile),
            ("packages/dep_info/lakefile.toml", dep_lakefile),
            ("packages/dep_info/DepA.lean", dep_a),
            ("packages/dep_info/DepB.lean", dep_b),
        ] {
            std::fs::write(dir.join(rel), src).unwrap();
        }
        for &(rel, body) in &app_files {
            std::fs::write(dir.join(rel), body).unwrap();
        }
    };

    let ws_stock = root.join("stock");
    write_ws(&ws_stock);
    let mut stock_cmd = Command::new(elan.join("toolchains").join(toolchain).join("bin/lake"));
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
        "sib_dep_info: stock lake build failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&stock_out.stdout),
        String::from_utf8_lossy(&stock_out.stderr),
    );

    let ws_j1 = root.join("leap-j1");
    write_ws(&ws_j1);
    let r_j1 = run_sibling_leap_build(&leap, &fresh_home("j1"), &elan, &ws_j1, "1", "sib_dep_info/j1");
    assert!(r_j1.artifacts.contains_key("App.UseA") && r_j1.artifacts.contains_key("App.UseB"));

    let ws_j4 = root.join("leap-j4");
    write_ws(&ws_j4);
    let home_j4 = fresh_home("j4");
    let r_j4 = run_sibling_leap_build(&leap, &home_j4, &elan, &ws_j4, "4", "sib_dep_info/j4");
    assert_eq!(r_j1.artifacts, r_j4.artifacts, "sib_dep_info: -j 1 and -j 4 artifact hashes must match");
    assert_eq!(r_j1.messages, r_j4.messages, "sib_dep_info: -j 1 and -j 4 messages must match");

    // Warm incremental build over cached elab.bin / lazy_deps.bin / set-data.bin.
    let warm_a = "import DepA\ndef warmFooA : DepFoo := { x := 9 }\nexample : warmFooA.x = 9 := rfl\ntheorem warmWfA : depWf 0 = 1 := by simp [depWf]\n";
    let warm_b = "import DepB\ndef warmFooB : DepFoo := { y := \"w\" }\nexample : warmFooB.y = \"w\" := rfl\ntheorem warmWfB : depWf 0 = 10 := by simp [depWf]\n";
    std::fs::write(ws_j4.join("App/WarmA.lean"), warm_a).unwrap();
    std::fs::write(ws_j4.join("App/WarmB.lean"), warm_b).unwrap();
    let warm = run_sibling_leap_build(&leap, &home_j4, &elan, &ws_j4, "4", "sib_dep_info/warm-j4");
    assert!(warm.artifacts.contains_key("App.WarmA") && warm.artifacts.contains_key("App.WarmB"));

    // Compare the warm build's artifacts and messages for all four App modules against a fresh cold build.
    let ws_final_cold = root.join("leap-final-cold");
    write_ws(&ws_final_cold);
    std::fs::write(ws_final_cold.join("App/WarmA.lean"), warm_a).unwrap();
    std::fs::write(ws_final_cold.join("App/WarmB.lean"), warm_b).unwrap();
    let cold_final = run_sibling_leap_build(&leap, &fresh_home("final-cold"), &elan, &ws_final_cold, "4", "sib_dep_info/final-cold");
    for m in ["App.UseA", "App.UseB", "App.WarmA", "App.WarmB"] {
        assert_eq!(
            warm.artifacts.get(m),
            cold_final.artifacts.get(m),
            "sib_dep_info: warm vs cold artifact hash mismatch for {m}"
        );
        assert_eq!(
            warm.messages.get(m),
            cold_final.messages.get(m),
            "sib_dep_info: warm vs cold messages mismatch for {m}"
        );
    }
}

// =========================================================================
// Layer 4: Process-wide Lean registries
// =========================================================================

#[test]
fn sibling_isolation_initialize() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_init",
        files_a: &[
            (
                "S/DefA.lean",
                "import Lean\nopen Lean Elab Term\ninitialize sharedRef : IO.Ref Nat ← IO.mkRef 11\nelab \"read_ref%\" : term => do return mkNatLit (← sharedRef.get)\n",
            ),
            ("S/UseA.lean", "import S.DefA\ndef useA : Nat := read_ref%\nexample : useA = 11 := rfl\n"),
            ("S/LateA.lean", "import S.UseA\ndef lateA : Nat := read_ref%\nexample : lateA = 11 := rfl\n"),
        ],
        files_b: &[
            (
                "S/DefB.lean",
                "import Lean\nopen Lean Elab Term\ninitialize sharedRef : IO.Ref Nat ← IO.mkRef 22\nelab \"read_ref%\" : term => do return mkNatLit (← sharedRef.get)\n",
            ),
            ("S/UseB.lean", "import S.DefB\ndef useB : Nat := read_ref%\nexample : useB = 22 := rfl\n"),
            ("S/LateB.lean", "import S.UseB\ndef lateB : Nat := read_ref%\nexample : lateB = 22 := rfl\n"),
        ],
        precompile: false,
    });
}

#[test]
fn sibling_isolation_simp_attr() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_simp_attr",
        files_a: &[
            ("S/DefA.lean", "import Lean\nregister_simp_attr sharedSimp\ndef fA : Nat := 11\n"),
            ("S/UseA.lean", "import S.DefA\n@[sharedSimp] theorem fA_eq : fA = 11 := rfl\n"),
            ("S/LateA.lean", "import S.UseA\ntheorem lateA : fA = 11 := by simp only [sharedSimp]\n"),
        ],
        files_b: &[
            ("S/DefB.lean", "import Lean\nregister_simp_attr sharedSimp\ndef fB : Nat := 22\n"),
            ("S/UseB.lean", "import S.DefB\n@[sharedSimp] theorem fB_eq : fB = 22 := rfl\n"),
            ("S/LateB.lean", "import S.UseB\ntheorem lateB : fB = 22 := by simp only [sharedSimp]\n"),
        ],
        precompile: false,
    });
}

#[test]
fn sibling_isolation_option() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_option",
        files_a: &[
            (
                "S/DefA.lean",
                "import Lean\nopen Lean Elab Term\nregister_option sharedOpt : Nat := { defValue := 11 }\nelab \"read_opt%\" : term => do return mkNatLit (sharedOpt.get (← getOptions))\n",
            ),
            ("S/UseA.lean", "import S.DefA\ndef useA : Nat := read_opt%\nexample : useA = 11 := rfl\n"),
            ("S/LateA.lean", "import S.UseA\ndef lateA : Nat := read_opt%\nexample : lateA = 11 := rfl\n"),
        ],
        files_b: &[
            (
                "S/DefB.lean",
                "import Lean\nopen Lean Elab Term\nregister_option sharedOpt : Nat := { defValue := 22 }\nelab \"read_opt%\" : term => do return mkNatLit (sharedOpt.get (← getOptions))\n",
            ),
            ("S/UseB.lean", "import S.DefB\ndef useB : Nat := read_opt%\nexample : useB = 22 := rfl\n"),
            ("S/LateB.lean", "import S.UseB\ndef lateB : Nat := read_opt%\nexample : lateB = 22 := rfl\n"),
        ],
        precompile: false,
    });
}

#[test]
fn sibling_isolation_env_ext() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_env_ext",
        files_a: &[
            (
                "S/DefA.lean",
                "import Lean\nopen Lean Elab Term\ninitialize sharedExt : SimplePersistentEnvExtension Nat Nat ← registerSimplePersistentEnvExtension { addImportedFn := fun _ => 11, addEntryFn := fun s n => s + n }\nelab \"read_ext%\" : term => do return mkNatLit (sharedExt.getState (← getEnv))\n",
            ),
            ("S/UseA.lean", "import S.DefA\ndef useA : Nat := read_ext%\nexample : useA = 11 := rfl\n"),
            ("S/LateA.lean", "import S.UseA\ndef lateA : Nat := read_ext%\nexample : lateA = 11 := rfl\n"),
        ],
        files_b: &[
            (
                "S/DefB.lean",
                "import Lean\nopen Lean Elab Term\ninitialize sharedExt : SimplePersistentEnvExtension Nat Nat ← registerSimplePersistentEnvExtension { addImportedFn := fun _ => 22, addEntryFn := fun s n => s + n }\nelab \"read_ext%\" : term => do return mkNatLit (sharedExt.getState (← getEnv))\n",
            ),
            ("S/UseB.lean", "import S.DefB\ndef useB : Nat := read_ext%\nexample : useB = 22 := rfl\n"),
            ("S/LateB.lean", "import S.UseB\ndef lateB : Nat := read_ext%\nexample : lateB = 22 := rfl\n"),
        ],
        precompile: false,
    });
}

#[test]
fn sibling_isolation_env_ext_isolated_scope() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_env_ext_iso",
        files_a: &[
            (
                "S/DefA.lean",
                "module\npublic import Lean\npublic def isoHelper (x : Nat) : Nat := x + 10\npublic initialize sharedIsoExt : Lean.EnvExtension Nat ← Lean.registerEnvExtension (pure (isoHelper 1))\n",
            ),
            (
                "S/BridgeA.lean",
                "module\npublic meta import S.DefA\npublic meta def runIsoExt (f : Nat → Nat) : Lean.CoreM Nat := do\n  let e ← Lean.mkEmptyEnvironment\n  let e := sharedIsoExt.modifyState e f\n  return sharedIsoExt.getState e\n",
            ),
            (
                "S/UseA.lean",
                "module\npublic meta import S.BridgeA\npublic meta import Lean\nopen Lean Elab Term\npublic meta def localIsoHelper : Nat := 7\nelab \"read_iso_ext%\" : term => do\n  let n ← runIsoExt (· + localIsoHelper)\n  return mkNatLit n\n@[expose] public def useA : Nat := read_iso_ext%\nexample : useA = 18 := rfl\n",
            ),
            ("S/LateA.lean", "module\nimport S.UseA\ndef lateA : Nat := read_iso_ext%\nexample : useA = 18 ∧ lateA = 18 := ⟨rfl, rfl⟩\n"),
        ],
        files_b: &[
            (
                "S/DefB.lean",
                "module\npublic import Lean\npublic def isoHelper (x : Nat) : Nat := x + 20\npublic initialize sharedIsoExt : Lean.EnvExtension Nat ← Lean.registerEnvExtension (pure (isoHelper 2))\n",
            ),
            (
                "S/BridgeB.lean",
                "module\npublic meta import S.DefB\npublic meta def runIsoExt (f : Nat → Nat) : Lean.CoreM Nat := do\n  let e ← Lean.mkEmptyEnvironment\n  let e := sharedIsoExt.modifyState e f\n  return sharedIsoExt.getState e\n",
            ),
            (
                "S/UseB.lean",
                "module\npublic meta import S.BridgeB\npublic meta import Lean\nopen Lean Elab Term\npublic meta def localIsoHelper : Nat := 9\nelab \"read_iso_ext%\" : term => do\n  let n ← runIsoExt (· + localIsoHelper)\n  return mkNatLit n\n@[expose] public def useB : Nat := read_iso_ext%\nexample : useB = 31 := rfl\n",
            ),
            ("S/LateB.lean", "module\nimport S.UseB\ndef lateB : Nat := read_iso_ext%\nexample : useB = 31 ∧ lateB = 31 := ⟨rfl, rfl⟩\n"),
        ],
        precompile: false,
    });
}

#[test]
fn sibling_isolation_env_ext_isolated_scope_precompiled() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_env_ext_iso_pre",
        files_a: &[
            (
                "S/DefA.lean",
                "module\npublic import Lean\n@[export sib_iso_c_sym] public def expIso (n : Nat) : Nat := n + 10\n",
            ),
            (
                "S/WrapA.lean",
                "module\npublic import S.DefA\npublic import Lean\n@[extern \"sib_iso_c_sym\"] public opaque callExpIso (n : Nat) : Nat\npublic initialize sharedIsoExt : Lean.EnvExtension Nat ← Lean.registerEnvExtension (pure (callExpIso 1))\n",
            ),
            (
                "S/BridgeA.lean",
                "module\npublic meta import S.WrapA\npublic meta def runIsoExt (f : Nat → Nat) : Lean.CoreM Nat := do\n  let e ← Lean.mkEmptyEnvironment\n  let e := sharedIsoExt.modifyState e f\n  return sharedIsoExt.getState e\n",
            ),
            (
                "S/UseA.lean",
                "module\npublic meta import S.BridgeA\npublic meta import Lean\nopen Lean Elab Term\npublic meta def localIsoHelper : Nat := 7\nelab \"read_iso_ext%\" : term => do\n  let n ← runIsoExt (· + localIsoHelper)\n  return mkNatLit n\n@[expose] public def useA : Nat := read_iso_ext%\nexample : useA = 18 := rfl\n",
            ),
            ("S/LateA.lean", "module\nimport S.UseA\ndef lateA : Nat := read_iso_ext%\nexample : useA = 18 ∧ lateA = 18 := ⟨rfl, rfl⟩\n"),
        ],
        files_b: &[
            (
                "S/DefB.lean",
                "module\npublic import Lean\n@[export sib_iso_c_sym] public def expIso (n : Nat) : Nat := n + 20\n",
            ),
            (
                "S/WrapB.lean",
                "module\npublic import S.DefB\npublic import Lean\n@[extern \"sib_iso_c_sym\"] public opaque callExpIso (n : Nat) : Nat\npublic initialize sharedIsoExt : Lean.EnvExtension Nat ← Lean.registerEnvExtension (pure (callExpIso 2))\n",
            ),
            (
                "S/BridgeB.lean",
                "module\npublic meta import S.WrapB\npublic meta def runIsoExt (f : Nat → Nat) : Lean.CoreM Nat := do\n  let e ← Lean.mkEmptyEnvironment\n  let e := sharedIsoExt.modifyState e f\n  return sharedIsoExt.getState e\n",
            ),
            (
                "S/UseB.lean",
                "module\npublic meta import S.BridgeB\npublic meta import Lean\nopen Lean Elab Term\npublic meta def localIsoHelper : Nat := 9\nelab \"read_iso_ext%\" : term => do\n  let n ← runIsoExt (· + localIsoHelper)\n  return mkNatLit n\n@[expose] public def useB : Nat := read_iso_ext%\nexample : useB = 31 := rfl\n",
            ),
            ("S/LateB.lean", "module\nimport S.UseB\ndef lateB : Nat := read_iso_ext%\nexample : useB = 31 ∧ lateB = 31 := ⟨rfl, rfl⟩\n"),
        ],
        precompile: true,
    });
}

/// Closures created inside an isolated `importModules` scope (e.g. `loadExts := true`
/// initializers storing a closure into a shared `IO.Ref`, including nested closures, uncalled
/// helpers, `[init]` refs, and workspace build modules) must keep their creation scope's callees
/// after leaving the isolated scope, even when those callees collide across unrelated sibling
/// dependencies and are not imported by the caller (#635).
#[test]
fn sibling_isolation_escaping_closure() {
    let fixture = Project::temporary("sib_escape_closure");
    let root = &fixture.0;
    let (leap, home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");

    let dep_lakefile = "name = \"dep_esc\"\ndefaultTargets = [\"Dep\"]\n\n[[lean_lib]]\nname = \"Dep\"\nglobs = [\"Dep.+\"]\n";
    let app_lakefile = "name = \"app\"\ndefaultTargets = [\"App\"]\n\n[[require]]\nname = \"dep_esc\"\npath = \"packages/dep_esc\"\n\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n";
    let dep_shared = concat!(
        "import Lean\n",
        "initialize hookRef : IO.Ref (Nat → Nat) ← IO.mkRef id\n",
        "initialize nestedRef : IO.Ref (Nat → Nat → Nat) ← IO.mkRef (fun x y => x + y)\n",
    );
    let dep_target = concat!(
        "import Dep.Shared\n",
        "initialize targetLocalRef : IO.Ref Nat ← IO.mkRef 5\n",
        "def onlyInTarget (x : Nat) : Nat := x + 3\n",
        "def targetHelper (x : Nat) : Nat := onlyInTarget x + 41\n",
        "initialize do\n",
        "  let base ← targetLocalRef.get\n",
        "  hookRef.set (fun x => targetHelper x + base + unsafe (unsafeBaseIO targetLocalRef.get))\n",
        "  nestedRef.set (fun x => fun y => targetHelper (x + y))\n",
    );
    let dep_target2 = concat!(
        "import Dep.Shared\n",
        "def targetHelper (x : Nat) : Nat := x + 99\n",
        "initialize do\n",
        "  hookRef.set (fun x => targetHelper x)\n",
        "  nestedRef.set (fun x => fun y => targetHelper (x + y))\n",
    );
    let app_keep = "import Dep.Target\ndef keepDummy : Nat := 0\n";
    let app_keep2 = "import Dep.Target2\ndef keepDummy2 : Nat := 0\n";
    let app_wave0 = "import Dep.Shared\ndef wave0Dummy : Nat := 0\n";
    let app_use = concat!(
        "import Lean\n",
        "import App.Wave0\n",
        "open Lean Elab Term\n",
        "elab \"run_escaped%\" : term => do\n",
        "  unsafe enableInitializersExecution\n",
        "  let _env1 ← importModules #[{ module := `Dep.Target }] {} (loadExts := true)\n",
        "  let f1 ← hookRef.get\n",
        "  let n1 ← nestedRef.get\n",
        "  unsafe enableInitializersExecution\n",
        "  let _env2 ← importModules #[{ module := `Dep.Target2 }] {} (loadExts := true)\n",
        "  let f2 ← hookRef.get\n",
        "  let n2 ← nestedRef.get\n",
        "  let g1 := n1 1\n",
        "  let g2 := n2 1\n",
        "  return mkNatLit (f1 1 + f2 1 + g1 2 + g2 2)\n",
        "def resEscaped : Nat := run_escaped%\n",
        "example : resEscaped = 304 := rfl\n",
    );

    let write_ws = |dir: &std::path::Path| {
        std::fs::create_dir_all(dir.join("packages/dep_esc/Dep")).unwrap();
        std::fs::create_dir_all(dir.join("App")).unwrap();
        for (rel, src) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.toml", app_lakefile),
            ("packages/dep_esc/lakefile.toml", dep_lakefile),
            ("packages/dep_esc/Dep/Shared.lean", dep_shared),
            ("packages/dep_esc/Dep/Target.lean", dep_target),
            ("packages/dep_esc/Dep/Target2.lean", dep_target2),
            ("App/Keep.lean", app_keep),
            ("App/Keep2.lean", app_keep2),
            ("App/Wave0.lean", app_wave0),
            ("App/Use.lean", app_use),
        ] {
            std::fs::write(dir.join(rel), src).unwrap();
        }
    };

    // Stock Lean builds Dep (via Keep/Keep2), then App.Use.
    let ws_stock = root.join("stock");
    write_ws(&ws_stock);
    let lake = elan.join("toolchains").join(toolchain).join("bin/lake");
    for args in [&["build", "App.Keep", "App.Keep2"][..], &["build", "App.Use"][..]] {
        let mut stock_cmd = Command::new(&lake);
        stock_cmd
            .current_dir(&ws_stock)
            .args(args)
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        let out = run_fixture_command(&mut stock_cmd);
        assert!(
            out.status.success(),
            "sib_escape_closure: stock lake {:?} failed\nstdout:\n{}\nstderr:\n{}",
            args,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }

    // Leap: first build App.Keep/App.Keep2 to populate dep_esc, then rebuild App.Keep/App.Keep2/App.Wave0/App.Use
    // in one process so Dep.Target and Dep.Target2 are loaded in the lane before App.Use runs.
    let ws_leap = root.join("leap");
    write_ws(&ws_leap);
    let mut step1 = Command::new(&leap);
    step1
        .current_dir(&ws_leap)
        .args(["build", "App.Keep", "App.Keep2"])
        .env("HOME", &home)
        .env("ELAN_HOME", &elan)
        .env("LAKE_NO_CACHE", "1")
        .env("LEAP_CACHE_URL", "http://127.0.0.1:9")
        .env("LEAP_BUILD_LANES", "1")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH")
        .env_remove("LEAP_BUILD_CACHE");
    let out1 = run_fixture_command(&mut step1);
    assert!(
        out1.status.success(),
        "sib_escape_closure: leap dep build failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out1.stdout),
        String::from_utf8_lossy(&out1.stderr),
    );
    std::fs::write(ws_leap.join("App/Keep.lean"), format!("{app_keep}def keepBump : Nat := 1\n")).unwrap();
    std::fs::write(ws_leap.join("App/Keep2.lean"), format!("{app_keep2}def keepBump2 : Nat := 1\n")).unwrap();
    std::fs::write(ws_leap.join("App/Wave0.lean"), format!("{app_wave0}def wave0Bump : Nat := 1\n")).unwrap();
    let res = run_sibling_leap_build(&leap, &home, &elan, &ws_leap, "1", "sib_escape_closure/j1");
    assert!(res.artifacts.contains_key("App.Use"));
}

#[test]
fn sibling_isolation_simproc() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_simproc",
        files_a: &[
            (
                "S/DefA.lean",
                "import Lean\nopen Lean Meta Simp\ndef tagA (n : Nat) : Nat := n\nsimproc sharedSimproc (tagA _) := fun e => do\n  match e with\n  | .app _ _ => return .visit { expr := mkNatLit 11, proof? := none }\n  | _ => return .continue\n",
            ),
            ("S/UseA.lean", "import S.DefA\ntheorem useA : tagA 11 = 11 := by simp only [sharedSimproc]\n"),
            ("S/LateA.lean", "import S.UseA\ntheorem lateA : tagA 11 = 11 := by simp only [sharedSimproc]\n"),
        ],
        files_b: &[
            (
                "S/DefB.lean",
                "import Lean\nopen Lean Meta Simp\ndef tagB (n : Nat) : Nat := n\nsimproc sharedSimproc (tagB _) := fun e => do\n  match e with\n  | .app _ _ => return .visit { expr := mkNatLit 22, proof? := none }\n  | _ => return .continue\n",
            ),
            ("S/UseB.lean", "import S.DefB\ntheorem useB : tagB 22 = 22 := by simp only [sharedSimproc]\n"),
            ("S/LateB.lean", "import S.UseB\ntheorem lateB : tagB 22 = 22 := by simp only [sharedSimproc]\n"),
        ],
        precompile: false,
    });
}

/// Realizing a packed well-founded `induct_unfolding` for an imported non-exposed definition in two
/// `module` files, where the second imports the first (mirroring `Init.Data.String.Slice.Pattern` ->
/// `Pattern.Pred` -> `Pattern.Char`): the second module adopts the first's private unary principle copy
/// and must still find its own `FunIndInfo` metadata during `unpack_unary_induction`.
#[test]
fn fun_induction_realizes_imported_packed_unary_across_modules() {
    let fixture = Project::temporary("fun_ind_adopted_unary");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");
    let files: &[(&str, &str)] = &[
        (
            "S/Def.lean",
            "module\npublic def wfPair (a b : Nat) : Nat :=\n  match a, b with\n  | 0, _ => 0\n  | _, 0 => 0\n  | a + 1, b + 1 => wfPair a b + 1\ntermination_by a + b\n",
        ),
        (
            "S/Real1.lean",
            "module\npublic import S.Def\nimport all S.Def\npublic theorem real1_eq (a b : Nat) : wfPair a b = wfPair a b := by\n  fun_induction wfPair a b with\n  | case1 => rfl\n  | case2 => rfl\n  | case3 _ _ _ => rfl\n",
        ),
        (
            "S/Real2.lean",
            "module\npublic import S.Real1\npublic import S.Def\nimport all S.Def\npublic theorem real2_le (a b : Nat) : wfPair a b ≤ a := by\n  fun_induction wfPair a b with\n  | case1 => exact Nat.zero_le _\n  | case2 => exact Nat.zero_le _\n  | case3 a b ih => exact Nat.succ_le_succ ih\n",
        ),
        (
            "S/Down.lean",
            "module\nimport all S.Real2\npublic import S.Def\nimport all S.Def\npublic theorem down_le (a b : Nat) : wfPair a b ≤ b := by\n  fun_induction wfPair a b with\n  | case1 => exact Nat.zero_le _\n  | case2 => exact Nat.zero_le _\n  | case3 a b ih => exact Nat.succ_le_succ ih\n",
        ),
    ];

    let ws_stock = root.join("stock");
    write_sibling_workspace(&ws_stock, files, false);
    let mut stock_cmd = Command::new(elan.join("toolchains").join(toolchain).join("bin/lake"));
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
        "fun_ind_adopted_unary: stock lake build failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&stock_out.stdout),
        String::from_utf8_lossy(&stock_out.stderr),
    );

    let ws_leap = root.join("leap");
    write_sibling_workspace(&ws_leap, files, false);
    let res = run_sibling_leap_build(&leap, &leap_home, &elan, &ws_leap, "1", "fun_ind_adopted_unary/j1");
    assert!(res.artifacts.contains_key("S.Real2") && res.artifacts.contains_key("S.Down"));
}

/// Ordinary declarations and generated recursors can share a display across unrelated imports.
#[test]
fn sibling_isolation_ordinary_recursor_names() {
    check_sibling_isolation(&SiblingCase {
        name: "sib_recursor_names",
        files_a: &[
            ("S/DefA.lean", "def T.rec : Nat := 7\ndef Tree.rec_1 : Nat := 9\n"),
            ("S/UseA.lean", "import S.DefA\nexample : T.rec = 7 := rfl\nexample : Tree.rec_1 = 9 := rfl\n"),
            ("S/LateA.lean", "import S.UseA\nexample : T.rec + 2 = Tree.rec_1 := rfl\n"),
        ],
        files_b: &[
            ("S/DefB.lean", "inductive T where | mk\ninductive Tree where | mk (xs : List Tree)\n"),
            ("S/UseB.lean", "import S.DefB\nnoncomputable def shape : T → Nat := T.rec (motive := fun _ => Nat) 2\n"),
            ("S/LateB.lean", "import S.UseB\nexample : shape T.mk = 2 := rfl\n#check Tree.rec_1\n"),
        ],
        precompile: false,
    });
}

/// Two unrelated `prelude` modules declaring protected kernel names (`True`, `True.intro`, `Eq`,
/// `Eq.refl`, `Iff`, `Iff.intro`, `propext`, `autoParam`) alongside a normal `Init`-importing
/// module must build identically to stock in cold `-j 1`, cold `-j 4`, and warm cached incremental
/// rebuilds, keeping incompatible protected-name modules isolated and out of shared `ws-kernels/`
/// images.
#[test]
fn sibling_isolation_protected_names_cold_and_cached() {
    let fixture = Project::temporary("sib_protected_names");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");

    let prelude_a = concat!(
        "prelude\n",
        "universe u\n",
        "inductive PUnit : Sort (u + 1) where\n",
        "  | unit : PUnit\n",
        "inductive Eq {α : Sort u} (a : α) : α → Prop where\n",
        "  | refl : Eq a a\n",
        "inductive True : Prop where\n",
        "  | intro : True\n",
        "inductive Iff (a b : Prop) : Prop where\n",
        "  | intro (mp : a → b) (mpr : b → a) : Iff a b\n",
        "axiom propext {a b : Prop} : Iff a b → Eq a b\n",
        "def autoParam (α : Sort u) (_ : True) : Sort u := α\n",
        "def tagA : Prop := True\n",
    );
    let use_a = concat!(
        "prelude\n",
        "import S.DefA\n",
        "theorem useA : Eq tagA True := Eq.refl\n",
    );
    let prelude_b = concat!(
        "prelude\n",
        "universe u\n",
        "inductive PUnit : Sort (u + 1) where\n",
        "  | unit : PUnit\n",
        "inductive Eq {α : Sort u} (a : α) : α → Prop where\n",
        "  | refl : Eq a a\n",
        "inductive True : Prop where\n",
        "  | intro : True\n",
        "inductive Iff (a b : Prop) : Prop where\n",
        "  | intro (mp : a → b) (mpr : b → a) : Iff a b\n",
        "axiom propext {a b : Prop} : Iff a b → Eq a b\n",
        "def autoParam (α : Sort u) (_ : True) : Sort u := α\n",
        "def tagB : Prop := Iff True True\n",
    );
    let use_b = concat!(
        "prelude\n",
        "import S.DefB\n",
        "theorem useB : Eq tagB (Iff True True) := Eq.refl\n",
    );
    let normal = "def normalVal : Nat := 42\nexample : normalVal = 42 := rfl\n";

    let files: &[(&str, &str)] = &[
        ("S/DefA.lean", prelude_a),
        ("S/UseA.lean", use_a),
        ("S/DefB.lean", prelude_b),
        ("S/UseB.lean", use_b),
        ("S/Normal.lean", normal),
    ];

    // 1. Stock Lean sanity check.
    let ws_stock = root.join("stock");
    write_sibling_workspace(&ws_stock, files, false);
    let mut stock_cmd = Command::new(elan.join("toolchains").join(toolchain).join("bin/lake"));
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
        "sib_protected_names: stock lake build failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&stock_out.stdout),
        String::from_utf8_lossy(&stock_out.stderr),
    );

    let fresh_home = |tag: &str| {
        let h = root.join(format!("home-{tag}"));
        let cache = h.join(".cache/leap");
        std::fs::create_dir_all(cache.join("toolchains")).unwrap();
        std::os::unix::fs::symlink(
            leap_home.join(".cache/leap/toolchains").join(toolchain),
            cache.join("toolchains").join(toolchain),
        ).unwrap();
        std::os::unix::fs::symlink(
            leap_home.join(".cache/leap/native"),
            cache.join("native"),
        ).unwrap();
        h
    };

    // 2. Cold Leap builds at -j 1 and -j 4, plus warm cached incremental rebuild on -j 4.
    let mut j1_artifacts = None;
    for lanes in ["1", "4"] {
        let ws = root.join(format!("leap-j{lanes}"));
        let home = fresh_home(&format!("j{lanes}"));
        write_sibling_workspace(&ws, files, false);
        let got = run_sibling_leap_build(&leap, &home, &elan, &ws, lanes, &format!("sib_protected_names/j{lanes}"));
        for m in ["S.DefA", "S.UseA", "S.DefB", "S.UseB", "S.Normal"] {
            assert!(got.artifacts.contains_key(m), "j{lanes}: missing artifact for {m}");
        }
        if let Some(ref prev) = j1_artifacts {
            assert_eq!(&got.artifacts, prev, "j{lanes}: artifacts differ from j1");
        } else {
            j1_artifacts = Some(got.artifacts.clone());
        }

        if lanes == "4" {
            // Confirm no ws-kernels image was written with protected-name workspace modules.
            let ws_kernels = home.join(".cache/leap/ws-kernels");
            if ws_kernels.exists() {
                let entries: Vec<_> = std::fs::read_dir(&ws_kernels).unwrap().flatten().collect();
                assert!(entries.is_empty(), "ws-kernels must stay empty when workspace declares protected names: {entries:?}");
            }
            // Warm incremental edit of S.UseB (restoring DefA/DefB/UseA/Normal from UserCache).
            std::fs::write(
                ws.join("S/UseB.lean"),
                format!("{use_b}theorem useB2 : Eq tagB (Iff True True) := Eq.refl\n"),
            ).unwrap();
            let warm = run_sibling_leap_build(&leap, &home, &elan, &ws, "4", "sib_protected_names/warm-j4");
            for m in ["S.DefA", "S.UseA", "S.DefB", "S.UseB", "S.Normal"] {
                assert!(warm.artifacts.contains_key(m), "warm-j4: missing artifact for {m}");
            }
        }
    }

    // 3. Pure-prelude workspace (no `Init` in the build): S.DefA installs into the shared kernel,
    //    and sibling S.DefB collides with S.DefA's protected names on both cold and warm builds.
    let pure_files: &[(&str, &str)] = &[
        ("S/DefA.lean", prelude_a),
        ("S/UseA.lean", use_a),
        ("S/DefB.lean", prelude_b),
        ("S/UseB.lean", use_b),
    ];
    let mut pure_j1 = None;
    for lanes in ["1", "4"] {
        let ws = root.join(format!("pure-j{lanes}"));
        let home = fresh_home(&format!("pure-j{lanes}"));
        write_sibling_workspace(&ws, pure_files, false);
        let got = run_sibling_leap_build(&leap, &home, &elan, &ws, lanes, &format!("sib_protected_names/pure-j{lanes}"));
        for m in ["S.DefA", "S.UseA", "S.DefB", "S.UseB"] {
            assert!(got.artifacts.contains_key(m), "pure-j{lanes}: missing artifact for {m}");
        }
        if let Some(ref prev) = pure_j1 {
            assert_eq!(&got.artifacts, prev, "pure-j{lanes}: artifacts differ from pure-j1");
        } else {
            pure_j1 = Some(got.artifacts.clone());
        }
        if lanes == "4" {
            std::fs::write(
                ws.join("S/UseB.lean"),
                format!("{use_b}theorem useB2 : Eq tagB (Iff True True) := Eq.refl\n"),
            ).unwrap();
            let warm = run_sibling_leap_build(&leap, &home, &elan, &ws, "4", "sib_protected_names/pure-warm-j4");
            for m in ["S.DefA", "S.UseA", "S.DefB", "S.UseB"] {
                assert!(warm.artifacts.contains_key(m), "pure-warm-j4: missing artifact for {m}");
            }
        }
    }
}

/// Kernel error diagnostics for ordinary `T.rec` declarations and sibling-copied declarations must display
/// their user-facing names (`T.rec`, `T`) rather than internal `_leap_copy` names.
#[test]
fn report_display_names_for_recursor_and_sibling_copy_errors() {
    let fixture = Project::temporary("report_copy_display");
    let root = &fixture.0;
    let (leap, home, elan) = leap_install(root);

    let ws = root.join("ws");
    let files: &[(&str, &str)] = &[
        ("S/A.lean", "axiom Sib : Prop\n"),
        (
            "S/B.lean",
            concat!(
                "import Lean\n",
                "axiom Sib : Type\n",
                "axiom X.rec : Type\n",
                "open Lean in\n",
                "run_meta do\n",
                "  let env ← getEnv\n",
                "  let d := Declaration.defnDecl {\n",
                "    name := `Bad.rec\n",
                "    levelParams := []\n",
                "    type := mkConst ``Nat\n",
                "    value := mkConst `Sib\n",
                "    hints := .opaque\n",
                "    safety := .safe\n",
                "  }\n",
                "  match env.addDeclCore 0 0 d none with\n",
                "    | .ok _ => throwError \"unexpected ok\"\n",
                "    | .error ex => throwError \"{ex.toMessageData (← getOptions)}\"\n",
            ),
        ),
    ];
    write_sibling_workspace(&ws, files, false);
    let mut cmd = Command::new(&leap);
    cmd.current_dir(&ws)
        .args(["build"])
        .env("HOME", &home)
        .env("ELAN_HOME", &elan)
        .env("LAKE_NO_CACHE", "1")
        .env("LEAP_CACHE_URL", "http://127.0.0.1:9")
        .env("LEAP_BUILD_LANES", "1")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH")
        .env_remove("LEAP_BUILD_CACHE");
    let out = run_fixture_command(&mut cmd);
    assert!(!out.status.success(), "expected S.B to fail with kernel type mismatch");
    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    assert!(combined.contains("Bad.rec"), "diagnostic must name Bad.rec:\n{combined}");
    assert!(combined.contains("Sib"), "diagnostic must name Sib:\n{combined}");
    assert!(!combined.contains("_leap_copy"), "diagnostic leaked internal _leap_copy:\n{combined}");
}

/// Absorbing learned macros in the zygote under `LEAP_CHECK_OWNERSHIP=1`:
/// 1. A `module` file's public macro (`p2_partial%`) calls a private `meta def` (`shapeOf`, using
///    `Macro.throwError` so `Macro.Context` is borrowed) whose IR lives in `Section::Ir`. After
///    `S.Unrolled` itself (whose `project_imports` strips `current`) or an unrelated module is restored
///    last in the zygote while `e.module == Name::ANON`, absorption must still resolve the unique
///    private callee's signature instead of assuming owned arguments and aborting.
/// 2. A single-owner macro (`call_sib_a%`) calling a colliding multi-owner helper (`sharedBorrow`,
///    declared in both `S.SibA` and `S.SibB`) with a borrowed parameter must defer preparing/checking
///    to lanes (where the visible owner resolves) rather than aborting in the zygote.
/// Includes >= 16 workspace modules so `is_multi_module_build()` enables `ZygotePack` and
/// `warm_module_keyed_decodes`, ensuring the zygote actually absorbs and prepares the macros.
#[test]
fn sibling_isolation_absorb_ownership_check() {
    let fixture = Project::temporary("sib_absorb_rc");
    let root = &fixture.0;
    let stock_inst = root.join("install-stock");
    std::fs::create_dir_all(&stock_inst).unwrap();
    let (_, _, elan) = leap_install(&stock_inst);
    let toolchain = env!("LEAN_ELAN");
    let mut owned_files: Vec<(String, String)> = vec![
        (
            "S/Unrolled.lean".into(),
            concat!(
                "module\n",
                "public meta import Lean\n",
                "open Lean\n",
                "@[noinline] private meta def shapeOf : Name → MacroM Nat\n",
                "  | `a => return 11\n",
                "  | `b => return 22\n",
                "  | f => Macro.throwError s!\"unknown {f}\"\n",
                "@[noinline] private meta def mkLit (k : Nat) : MacroM Term :=\n",
                "  return Syntax.mkNumLit (toString k)\n",
                "macro \"p2_partial%\" f:ident : term => do\n",
                "  mkLit (← shapeOf f.getId)\n",
            ).into(),
        ),
        (
            "S/SibA.lean".into(),
            concat!(
                "module\n",
                "public meta import Lean\n",
                "open Lean\n",
                "@[noinline] public meta def sharedBorrow : Name → MacroM Nat\n",
                "  | `a => return 10\n",
                "  | `b => return 20\n",
                "  | f => Macro.throwError s!\"unknownA {f}\"\n",
            ).into(),
        ),
        (
            "S/SibB.lean".into(),
            concat!(
                "module\n",
                "public meta import Lean\n",
                "open Lean\n",
                "@[noinline] public meta def sharedBorrow : Name → MacroM Nat\n",
                "  | `a => return 100\n",
                "  | `b => return 200\n",
                "  | f => Macro.throwError s!\"unknownB {f}\"\n",
            ).into(),
        ),
        (
            "S/CallA.lean".into(),
            concat!(
                "module\n",
                "public meta import S.SibA\n",
                "public meta import Lean\n",
                "open Lean\n",
                "@[noinline] private meta def mkLitA (k : Nat) : MacroM Term :=\n",
                "  return Syntax.mkNumLit (toString k)\n",
                "macro \"call_sib_a%\" f:ident : term => do\n",
                "  mkLitA (← sharedBorrow f.getId)\n",
            ).into(),
        ),
        (
            "S/CallB.lean".into(),
            concat!(
                "module\n",
                "public meta import S.SibB\n",
                "public meta import Lean\n",
                "open Lean\n",
                "@[noinline] private meta def mkLitB (k : Nat) : MacroM Term :=\n",
                "  return Syntax.mkNumLit (toString k)\n",
                "macro \"call_sib_b%\" f:ident : term => do\n",
                "  mkLitB (← sharedBorrow f.getId)\n",
            ).into(),
        ),
        (
            "S/Warm.lean".into(),
            "module\nimport S.Unrolled\nimport S.CallA\ndef warmVal : Nat := (p2_partial% a) + (call_sib_a% a)\nexample : warmVal = 21 := rfl\n".into(),
        ),
        (
            "S/Use1.lean".into(),
            "module\nimport S.Warm\nimport S.Unrolled\nimport S.CallA\ndef use1 : Nat := (p2_partial% b) + (call_sib_a% b)\nexample : use1 = 42 := rfl\n".into(),
        ),
        (
            "S/Leaf1.lean".into(),
            "module\nimport S.Use1\nimport S.Unrolled\ndef leaf1 : Nat := p2_partial% a\nexample : leaf1 = 11 := rfl\n".into(),
        ),
        (
            "S/Leaf2.lean".into(),
            "module\nimport S.CallB\ndef leaf2 : Nat := call_sib_b% a\nexample : leaf2 = 100 := rfl\n".into(),
        ),
    ];
    for i in 1..=8 {
        owned_files.push((
            format!("S/Pad{i:02}.lean"),
            format!("module\n@[expose] public def pad{i:02} : Nat := {i}\n"),
        ));
    }
    let files: Vec<(&str, &str)> = owned_files.iter().map(|(p, c)| (p.as_str(), c.as_str())).collect();

    let ws_stock = root.join("stock");
    write_sibling_workspace(&ws_stock, &files, false);
    let mut stock_cmd = Command::new(elan.join("toolchains").join(toolchain).join("bin/lake"));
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
        "sib_absorb_rc: stock lake build failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&stock_out.stdout),
        String::from_utf8_lossy(&stock_out.stderr),
    );

    for (label, lanes, interp) in [("j1-rc", "1", false), ("j1-rc-interp", "1", true)] {
        let ws = root.join(label);
        let inst = root.join(format!("install-{label}"));
        std::fs::create_dir_all(&inst).unwrap();
        let (leap, leap_home, elan) = leap_install(&inst);
        write_sibling_workspace(&ws, &files, false);
        let mut cmd = Command::new(&leap);
        cmd.current_dir(&ws)
            .args(["build"])
            .env("HOME", &leap_home)
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_CACHE_URL", "http://127.0.0.1:9")
            .env("LEAP_BUILD_LANES", lanes)
            .env("LEAP_CHECK_OWNERSHIP", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .env_remove("LEAP_BUILD_CACHE");
        if interp {
            cmd.env("LEAP_NATIVE", "off");
        }
        let out = run_fixture_command(&mut cmd);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        let build_log = std::fs::read_to_string(ws.join(".lake/leap/build.log")).unwrap_or_default();
        assert!(
            out.status.success(),
            "sib_absorb_rc/{label}: leap build failed (exit {:?})\nstdout:\n{stdout}\nstderr:\n{stderr}\nbuild.log:\n{build_log}",
            out.status.code()
        );
        let prepared_any = build_log.lines().any(|line| {
            line.starts_with("[learned] ")
                && line.split(" functions prepared").next()
                    .and_then(|lhs| lhs.rsplit(' ').next())
                    .and_then(|n| n.parse::<usize>().ok())
                    .is_some_and(|n| n > 0)
        });
        assert!(
            prepared_any,
            "sib_absorb_rc/{label}: expected zygote learned absorption to prepare functions\nbuild.log:\n{build_log}",
        );
    }
}

/// Import roots (`Lean.importModules`) over an image-backed dependency whose dependency image contains an unrelated
/// protected-name owner, and over a workspace module excluded from the shared kernel because its protected name
/// collides with that unimported dependency owner in the image.
#[test]
fn import_root_over_image_deps_and_excluded_workspace() {
    let fixture = Project::temporary("root_iso_image_excl");
    let root = &fixture.0;
    let (leap, base_home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");

    let fresh_home = |tag: &str| {
        let h = root.join(format!("home-{tag}"));
        let cache = h.join(".cache/leap");
        std::fs::create_dir_all(cache.join("toolchains")).unwrap();
        std::os::unix::fs::symlink(
            base_home.join(".cache/leap/toolchains").join(toolchain),
            cache.join("toolchains").join(toolchain),
        ).unwrap();
        std::os::unix::fs::symlink(
            base_home.join(".cache/leap/native"),
            cache.join("native"),
        ).unwrap();
        h
    };

    let dep_lakefile = "name = \"dep_pkg\"\ndefaultTargets = [\"DepOwner\", \"DepBase\"]\n\n[[lean_lib]]\nname = \"DepOwner\"\n\n[[lean_lib]]\nname = \"DepBase\"\n";
    let app_lakefile = "name = \"app\"\ndefaultTargets = [\"App\"]\n\n[[require]]\nname = \"dep_pkg\"\npath = \"packages/dep_pkg\"\n\n[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n";
    let dep_owner = "import Init\naxiom Lean.trustCompiler : True\ndef depOwnerVal : Nat := 1\n";
    let dep_base = "import Init\ndef depBaseVal : Nat := 7\n";
    let keep_dep = "import DepOwner\ndef keepDep : Nat := depOwnerVal\n";
    let excl_ws = "import DepBase\naxiom Lean.trustCompiler : True\ndef exclVal : Nat := depBaseVal + 3\n";
    let root_image_dep = concat!(
        "import Lean\n",
        "import DepBase\n",
        "open Lean\n",
        "#eval show IO Unit from do\n",
        "  for modName in #[`Init.Core, `DepBase] do\n",
        "    let env ← importModules #[{ module := modName }] {}\n",
        "    let decl := Declaration.axiomDecl {\n",
        "      name := `rootDepCheck\n",
        "      levelParams := []\n",
        "      type := mkConst ``Nat\n",
        "      isUnsafe := false\n",
        "    }\n",
        "    match env.addDeclCore 0 0 decl none with\n",
        "    | .ok env' =>\n",
        "      if (env'.find? `depOwnerVal).isSome then\n",
        "        throw <| IO.userError s!\"leaked depOwnerVal into {modName}\"\n",
        "      if (env'.find? `rootDepCheck).isNone then\n",
        "        throw <| IO.userError s!\"missing rootDepCheck in {modName}\"\n",
        "      if modName == `DepBase && (env'.find? `depBaseVal).isNone then\n",
        "        throw <| IO.userError \"missing depBaseVal\"\n",
        "    | .error _ => throw <| IO.userError s!\"addDeclCore failed for {modName}\"\n",
    );
    let root_excl = concat!(
        "import Lean\n",
        "import App.ExclWs\n",
        "open Lean\n",
        "#eval show IO Unit from do\n",
        "  let env ← importModules #[{ module := `App.ExclWs }] {}\n",
        "  let decl := Declaration.thmDecl {\n",
        "    name := `rootExclCheck\n",
        "    levelParams := []\n",
        "    type := mkConst ``True\n",
        "    value := mkConst ``Lean.trustCompiler\n",
        "  }\n",
        "  match env.addDeclCore 0 0 decl none with\n",
        "  | .ok env' =>\n",
        "    if (env'.find? `exclVal).isNone then\n",
        "      throw <| IO.userError \"missing exclVal\"\n",
        "    if (env'.find? `depOwnerVal).isSome then\n",
        "      throw <| IO.userError \"leaked depOwnerVal\"\n",
        "    if (env'.find? `rootExclCheck).isNone then\n",
        "      throw <| IO.userError \"missing rootExclCheck\"\n",
        "  | .error _ => throw <| IO.userError \"addDeclCore failed for App.ExclWs\"\n",
    );

    let write_ws = |dir: &std::path::Path| {
        std::fs::create_dir_all(dir.join("packages/dep_pkg")).unwrap();
        std::fs::create_dir_all(dir.join("App")).unwrap();
        for (rel, src) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.toml", app_lakefile),
            ("packages/dep_pkg/lakefile.toml", dep_lakefile),
            ("packages/dep_pkg/DepOwner.lean", dep_owner),
            ("packages/dep_pkg/DepBase.lean", dep_base),
            ("App/KeepDep.lean", keep_dep),
            ("App/ExclWs.lean", excl_ws),
            ("App/RootImageDep.lean", root_image_dep),
            ("App/RootExcl.lean", root_excl),
        ] {
            std::fs::write(dir.join(rel), src).unwrap();
        }
    };

    // 1. Stock Lean sanity check.
    let ws_stock = root.join("stock");
    write_ws(&ws_stock);
    let mut stock_cmd = Command::new(elan.join("toolchains").join(toolchain).join("bin/lake"));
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
        "root_iso_image_excl: stock lake build failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&stock_out.stdout),
        String::from_utf8_lossy(&stock_out.stderr),
    );

    // 2. Cold and warm Leap builds at -j 1 and -j 2.
    for lanes in ["1", "2"] {
        let ws = root.join(format!("leap-j{lanes}"));
        let home = fresh_home(&format!("j{lanes}"));
        write_ws(&ws);
        let cold = run_sibling_leap_build(&leap, &home, &elan, &ws, lanes, &format!("root_iso_image_excl/cold-j{lanes}"));
        for m in ["App.KeepDep", "App.ExclWs", "App.RootImageDep", "App.RootExcl"] {
            assert!(cold.artifacts.contains_key(m), "cold-j{lanes}: missing artifact for {m}");
        }
        // Touch the two root-checking modules to force a warm rebuild over the cached dependency image and ExclWs.
        std::fs::write(ws.join("App/RootImageDep.lean"), format!("{root_image_dep}def warmTag1 : Nat := 1\n")).unwrap();
        std::fs::write(ws.join("App/RootExcl.lean"), format!("{root_excl}def warmTag2 : Nat := 2\n")).unwrap();
        let warm = run_sibling_leap_build(&leap, &home, &elan, &ws, lanes, &format!("root_iso_image_excl/warm-j{lanes}"));
        for m in ["App.KeepDep", "App.ExclWs", "App.RootImageDep", "App.RootExcl"] {
            assert!(warm.artifacts.contains_key(m), "warm-j{lanes}: missing artifact for {m}");
        }
        if lanes == "1" {
            let mut cmd = Command::new("python3");
            cmd.args(["-B", "tests/fixtures/lsp_excluded_import.py"])
                .arg(&leap)
                .arg(&ws)
                .env("HOME", &home)
                .env("ELAN_HOME", &elan)
                .env("LEAP_TOOLCHAIN", toolchain_set())
                .env("LEAP_NATIVE", "off")
                .env("LEAP_NO_INSTR", "1")
                .env("LAKE_NO_CACHE", "1")
                .env("LEAP_CACHE_URL", "http://127.0.0.1:9")
                .env_remove("LEAN_PATH")
                .env_remove("LEAP_LEAN_PATH")
                .env_remove("LEAP_BUILD_CACHE");
            let out = run_fixture_command(&mut cmd);
            assert!(out.status.success(), "opening and editing App.RootExcl failed: {}", String::from_utf8_lossy(&out.stderr));
        }

        // A failed import blocks the client even when another import requires an isolated kernel.
        std::fs::write(ws.join("App/Broken.lean"), "def broken : Nat := true\n").unwrap();
        std::fs::write(ws.join("App/RootExcl.lean"), "import App.ExclWs\nimport App.Broken\n#check exclVal\n").unwrap();
        let out = sibling_build_output(&leap, &home, &elan, &ws, lanes);
        assert_eq!(out.status.code(), Some(1), "blocked-j{lanes}: {out:?}");
        let log = std::fs::read_to_string(ws.join(".lake/leap/build.log")).unwrap();
        assert!(!log.contains("panicked at"), "blocked-j{lanes}: {log}");
        let statuses = rows(&ws.join(".lake/leap/build"));
        let row = |name: &str| statuses.iter().find(|r| r["module"] == name)
            .unwrap_or_else(|| panic!("blocked-j{lanes}: no row for {name}: {out:?}"));
        assert_eq!(row("App.ExclWs")["status"], "built");
        assert_eq!(row("App.Broken")["status"], "failed");
        assert_eq!(row("App.RootExcl")["status"], "blocked");
        assert_eq!(row("App.RootExcl")["by"], "App.Broken");
    }
}
