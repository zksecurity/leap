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

/// A HOME of its own for some of a test's builds, sharing only the toolchain and the native libraries with the test's
/// installation (both linked, read alone). It goes with its last build, not with the test: its caches take over a
/// gigabyte, and a test makes up to six, while a dozen tests run at once.
struct SiblingHome(PathBuf);

impl SiblingHome {
    fn fresh(root: &std::path::Path, base_home: &std::path::Path, tag: &str) -> Self {
        let home = root.join(format!("home-{tag}"));
        let cache = home.join(".cache/leap");
        let shared = base_home.join(".cache/leap");
        std::fs::create_dir_all(cache.join("toolchains")).unwrap();
        for link in [std::path::Path::new("toolchains").join(env!("LEAN_ELAN")), "native".into()] {
            std::os::unix::fs::symlink(shared.join(&link), cache.join(&link)).unwrap();
        }
        Self(home)
    }
}

impl std::ops::Deref for SiblingHome {
    type Target = std::path::Path;
    fn deref(&self) -> &std::path::Path { &self.0 }
}

impl Drop for SiblingHome {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn run_sibling_leap_build(
    leap: &std::path::Path,
    leap_home: &std::path::Path,
    elan: &std::path::Path,
    ws: &std::path::Path,
    lanes: &str,
    label: &str,
) -> SiblingBuildResult {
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
    let out = run_fixture_command(&mut cmd);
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

    let fresh_home = |tag: &str| SiblingHome::fresh(root, &base_home, tag);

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

    let fresh_home = |tag: &str| SiblingHome::fresh(root, &base_home, tag);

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

    let fresh_home = |tag: &str| SiblingHome::fresh(root, &base_home, tag);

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
    let app_local_target = concat!(
        "import Dep.Shared\n",
        "def localBuildHelper (x : Nat) : Nat := x + 7\n",
        "initialize\n  hookRef.set (fun x => localBuildHelper x)\n",
    );
    let app_keep = "import Dep.Target\nimport App.LocalTarget\ndef keepDummy : Nat := 0\n";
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
        "  unsafe enableInitializersExecution\n",
        "  let _env3 ← importModules #[{ module := `App.LocalTarget }] {} (loadExts := true)\n",
        "  let f3 ← hookRef.get\n",
        "  let g1 := n1 1\n",
        "  let g2 := n2 1\n",
        "  return mkNatLit (f1 1 + f2 1 + f3 1 + g1 2 + g2 2)\n",
        "def resEscaped : Nat := run_escaped%\n",
        "example : resEscaped = 312 := rfl\n",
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
            ("App/LocalTarget.lean", app_local_target),
            ("App/Keep.lean", app_keep),
            ("App/Keep2.lean", app_keep2),
            ("App/Wave0.lean", app_wave0),
            ("App/Use.lean", app_use),
        ] {
            std::fs::write(dir.join(rel), src).unwrap();
        }
    };

    // Stock Lean builds Dep (via Keep/Keep2) and App.LocalTarget, then App.Use.
    let ws_stock = root.join("stock");
    write_ws(&ws_stock);
    let lake = elan.join("toolchains").join(toolchain).join("bin/lake");
    for args in [&["build", "App.Keep", "App.Keep2", "App.LocalTarget"][..], &["build", "App.Use"][..]] {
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

    // Leap: first build App.Keep/App.Keep2/App.LocalTarget to populate dep_esc and App.LocalTarget,
    // then rebuild App.Keep/App.Keep2/App.Wave0/App.Use in one process so Dep.Target, Dep.Target2,
    // and workspace module App.LocalTarget are all loaded before App.Use runs.
    let ws_leap = root.join("leap");
    write_ws(&ws_leap);
    let mut step1 = Command::new(&leap);
    step1
        .current_dir(&ws_leap)
        .args(["build", "App.Keep", "App.Keep2", "App.LocalTarget"])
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

/// `Lean.importModules` loads an unimported project module once that module (and its workspace imports) have been
/// built, waits cleanly when the target is part of the running build, refuses stale out-of-build targets with an
/// actionable error, and marks the consumer `path_dependent` so it stays out of published binary caches (#652).
#[test]
fn import_modules_loads_unimported_built_workspace_module() {
    let fixture = Project::temporary("import_ws_unimported");
    let root = &fixture.0;
    let (leap, home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");
    let lakefile = concat!(
        "name = \"impws\"\n",
        "defaultTargets = [\"ExtraBase\", \"Extra\", \"Reader\"]\n\n",
        "[[lean_lib]]\nname = \"ExtraBase\"\n",
        "[[lean_lib]]\nname = \"Extra\"\n",
        "[[lean_lib]]\nname = \"Reader\"\n",
    );
    let extra_base = "def baseSecret : Nat := 100\n";
    let extra_v1 = "import ExtraBase\ndef secret : Nat := baseSecret + 11\n";
    let extra_v2 = "import ExtraBase\ndef secret : Nat := baseSecret + 122\n";
    let extra_v3 = "import ExtraBase\ndef secret : Nat := baseSecret + 233\n";
    let reader_src = |expected: u32| format!(concat!(
        "import Lean\n",
        "open Lean in\n",
        "run_meta do\n",
        "  IO.println \"BEFORE_WAIT_MARKER\"\n",
        "  let env ← importModules #[{{ module := `Extra }}] {{}}\n",
        "  match env.find? `secret with\n",
        "  | some (.defnInfo d) =>\n",
        "    let val ← (Meta.whnf d.value).run' {{}} {{}} |>.run' {{ fileName := \"\", fileMap := default }} {{ env }}\n",
        "    let some n := val.rawNatLit? | throwError \"expected nat literal, got {{val}}\"\n",
        "    unless n == {} do throwError \"expected {}, got {{n}}\"\n",
        "  | _ => throwError \"missing secret\"\n",
    ), expected, expected);

    // Stock Lean: `lake build Extra && lake build Reader` succeeds.
    let ws_stock = root.join("stock");
    std::fs::create_dir_all(&ws_stock).unwrap();
    for (rel, src) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("lakefile.toml", lakefile),
        ("ExtraBase.lean", extra_base),
        ("Extra.lean", extra_v1),
        ("Reader.lean", &reader_src(111)),
    ] {
        std::fs::write(ws_stock.join(rel), src).unwrap();
    }
    let lake = elan.join("toolchains").join(toolchain).join("bin/lake");
    // 0. Before `Extra` is built, stock `lake build Reader` also fails with `unknown module prefix 'Extra'`.
    let stock_cold = run_fixture_command(
        Command::new(&lake)
            .current_dir(&ws_stock)
            .args(["build", "Reader"])
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH"),
    );
    assert!(
        !stock_cold.status.success(),
        "import_ws_unimported: stock lake build Reader unexpectedly succeeded before Extra was built"
    );
    let stock_cold_combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&stock_cold.stdout),
        String::from_utf8_lossy(&stock_cold.stderr)
    );
    assert!(
        stock_cold_combined.contains("unknown module prefix 'Extra'"),
        "expected stock unknown module prefix error, got:\n{stock_cold_combined}"
    );
    for args in [&["build", "Extra"][..], &["build", "Reader"][..]] {
        let mut cmd = Command::new(&lake);
        cmd.current_dir(&ws_stock)
            .args(args)
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        let out = run_fixture_command(&mut cmd);
        assert!(
            out.status.success(),
            "import_ws_unimported: stock lake {:?} failed\nstdout:\n{}\nstderr:\n{}",
            args,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }

    // Leap workspace.
    let ws = root.join("leap");
    std::fs::create_dir_all(&ws).unwrap();
    for (rel, src) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("lakefile.toml", lakefile),
        ("ExtraBase.lean", extra_base),
        ("Extra.lean", extra_v1),
        ("Reader.lean", &reader_src(111)),
    ] {
        std::fs::write(ws.join(rel), src).unwrap();
    }
    let run_leap = |lanes: &str, args: &[&str]| {
        let mut cmd = Command::new(&leap);
        cmd.current_dir(&ws)
            .args(args)
            .env("HOME", &home)
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_CACHE_URL", "http://127.0.0.1:9")
            .env("LEAP_BUILD_LANES", lanes)
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .env_remove("LEAP_BUILD_CACHE");
        run_fixture_command(&mut cmd)
    };

    // 1. Before `Extra` is built, `leap build Reader` fails with stock's `unknown module prefix 'Extra'` wording (#719).
    let out = run_leap("1", &["build", "Reader"]);
    assert!(
        !out.status.success(),
        "import_ws_unimported: Reader unexpectedly succeeded before Extra was built\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let combined = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(
        combined.contains("unknown module prefix 'Extra'")
            && combined.contains("No directory 'Extra' or file 'Extra.olean' in the search path entries:")
            && !combined.contains("importModules: "),
        "expected stock unknown module prefix error, got:\n{combined}"
    );

    // 2. Build `Extra` (and its import `ExtraBase`), then `leap build Reader` succeeds and sees `secret = 111`.
    let out = run_leap("1", &["build", "Extra"]);
    assert!(
        out.status.success(),
        "import_ws_unimported: leap build Extra failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let out = run_leap("1", &["build", "Reader"]);
    assert!(
        out.status.success(),
        "import_ws_unimported: leap build Reader failed after Extra was built\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );

    // Verify `Reader`'s cached index entry is marked `on_demand_imports: true` (distinct from `path_dependent`)
    // so published binary caches omit it while local user-cache reuse stays independent of path scoping.
    let status_text = std::fs::read_to_string(ws.join(".lake/leap/build/status.jsonl")).unwrap();
    let reader_art = status_text
        .lines()
        .filter_map(|l| serde_json::from_str::<serde_json::Value>(l).ok())
        .find(|v| v["module"] == "Reader")
        .and_then(|v| v["artifact"].as_str().map(str::to_owned))
        .expect("Reader artifact in status.jsonl");
    let index_dir = home.join(".cache/leap/index");
    let mut found_on_demand = false;
    for entry in std::fs::read_dir(&index_dir).unwrap().flatten() {
        let Ok(txt) = std::fs::read_to_string(entry.path()) else { continue };
        if txt.contains(&reader_art) {
            let v: serde_json::Value = serde_json::from_str(&txt).unwrap();
            assert_eq!(
                v.get("on_demand_imports"),
                Some(&serde_json::Value::Bool(true)),
                "Reader cache entry must be marked on_demand_imports, got: {txt}"
            );
            assert!(
                v.get("path_dependent").is_none() && v.get("source_path").is_none(),
                "Reader cache entry must use on_demand_imports rather than path_dependent, got: {txt}"
            );
            found_on_demand = true;
        }
    }
    assert!(found_on_demand, "expected on_demand_imports UserCache entry for Reader artifact {reader_art}");

    // 3. Edit `Extra.lean` without rebuilding it: both stock `lake build Reader` and `leap build Reader`
    //    succeed using the previously built `Extra` (`secret = 111`) instead of refusing (#718).
    std::fs::write(ws_stock.join("Extra.lean"), extra_v2).unwrap();
    std::fs::write(ws_stock.join("Reader.lean"), format!("{}\n-- stale-body\n", reader_src(111))).unwrap();
    let out = run_fixture_command(
        Command::new(&lake)
            .current_dir(&ws_stock)
            .args(["build", "Reader"])
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH"),
    );
    assert!(
        out.status.success(),
        "import_ws_unimported: stock lake build Reader after editing Extra failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    std::fs::write(ws.join("Extra.lean"), extra_v2).unwrap();
    std::fs::write(ws.join("Reader.lean"), format!("{}\n-- stale-body\n", reader_src(111))).unwrap();
    let out = run_leap("1", &["build", "Reader"]);
    assert!(
        out.status.success(),
        "import_ws_unimported: leap build Reader after editing Extra failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );

    // 3b. Even if `Extra.lean` is edited to add an unbuilt import (without rebuilding `Extra`), and
    //     `ExtraBase.lean` is separately rebuilt (dropping `Extra` from `.lake/leap/set`), `leap build Reader`
    //     still loads the previously built `Extra` (`secret = 111`) over the rebuilt `ExtraBase` (#718).
    let extra_base_v2 = "def baseSecret : Nat := 100\ndef extraBaseAdded : Nat := 7\n";
    let extra_broken_imports = "import NonExistentUnbuiltMod\ndef secret : Nat := 999\n";
    for dir in [&ws_stock, &ws] {
        std::fs::write(dir.join("ExtraBase.lean"), extra_base_v2).unwrap();
        std::fs::write(dir.join("Extra.lean"), extra_broken_imports).unwrap();
        std::fs::write(dir.join("Reader.lean"), format!("{}\n-- stale-imports\n", reader_src(111))).unwrap();
    }
    for args in [&["build", "ExtraBase"][..], &["build", "Reader"][..]] {
        let out = run_fixture_command(
            Command::new(&lake)
                .current_dir(&ws_stock)
                .args(args)
                .env("ELAN_HOME", &elan)
                .env("LAKE_NO_CACHE", "1")
                .env_remove("LEAN_PATH")
                .env_remove("LEAP_LEAN_PATH"),
        );
        assert!(
            out.status.success(),
            "import_ws_unimported: stock lake {:?} after ExtraBase rebuild + broken Extra imports failed\nstdout:\n{}\nstderr:\n{}",
            args,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }
    let out = run_leap("1", &["build", "ExtraBase"]);
    assert!(
        out.status.success(),
        "import_ws_unimported: leap build ExtraBase failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let out = run_leap("1", &["build", "Reader"]);
    assert!(
        out.status.success(),
        "import_ws_unimported: leap build Reader after ExtraBase rebuild + broken Extra imports failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );

    // 4. Plain `leap build` (both `Extra` and `Reader` in the running build) must wait for fresh `Extra` and
    //    succeed at both 1 and 2 lanes, regardless of which module is scheduled first!
    std::fs::write(ws.join("Extra.lean"), extra_v2).unwrap();
    std::fs::write(ws.join("Reader.lean"), format!("{}\n-- bump1\n", reader_src(222))).unwrap();
    let out = run_leap("1", &["build"]);
    assert!(
        out.status.success(),
        "import_ws_unimported: plain leap build (-j 1) after edit failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    std::fs::write(ws.join("Extra.lean"), extra_v3).unwrap();
    std::fs::write(ws.join("Reader.lean"), reader_src(333)).unwrap();
    let out = run_leap("2", &["build"]);
    let stdout_j2 = String::from_utf8_lossy(&out.stdout);
    let stderr_j2 = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "import_ws_unimported: plain leap build (-j 2) after edit failed\nstdout:\n{stdout_j2}\nstderr:\n{stderr_j2}",
    );
    // Confirm the pre-wait attempt's messages and output were dropped when the lane deferred on `Extra`.
    assert_eq!(
        stdout_j2.matches("BEFORE_WAIT_MARKER").count(),
        1,
        "expected BEFORE_WAIT_MARKER exactly once after wait/retry, got:\n{stdout_j2}"
    );
}

/// After a private-body edit in a `module` file (`ExtraBase`), `leap build Extra` hits the interface cache key;
/// `leap build Reader` loading `Extra` via `Lean.importModules` must share the driver's exact + interface lookup
/// and repack if needed rather than refusing.
#[test]
fn import_modules_interface_hit_after_private_edit() {
    let fixture = Project::temporary("import_ws_iface_hit");
    let root = &fixture.0;
    let (leap, home, elan) = leap_install(root);
    let lakefile = concat!(
        "name = \"impiface\"\n",
        "defaultTargets = [\"AReader\", \"ExtraBase\", \"Extra\", \"ClientB\", \"StaticUser\"]\n\n",
        "[[lean_lib]]\nname = \"AReader\"\n",
        "[[lean_lib]]\nname = \"ExtraBase\"\n",
        "[[lean_lib]]\nname = \"Extra\"\n",
        "[[lean_lib]]\nname = \"ClientB\"\n",
        "[[lean_lib]]\nname = \"StaticUser\"\n",
    );
    let base_v1 = "module\npublic def basePub : Nat := 10\ndef privHelper : Nat := 1\n";
    let base_v2 = "module\npublic def basePub : Nat := 10\ndef privHelper : Nat := 2\n";
    let base_v3 = "module\npublic def basePub : Nat := 10\ndef privHelper : Nat := 3\n";
    let base_v4 = "module\npublic def basePub : Nat := 10\ndef privHelper : Nat := 4\n";
    let extra_src = "module\npublic import ExtraBase\npublic def secret : Nat := basePub + 5\n";
    let client_b_src = "module\npublic import Extra\npublic def clientVal : Nat := secret + 10\n";
    let reader_src = concat!(
        "import Lean\n",
        "import ExtraBase\n",
        "open Lean in\n",
        "run_meta do\n",
        "  let env ← importModules #[{ module := `ClientB }] {}\n",
        "  unless (env.find? `secret).isSome do throwError \"missing secret\"\n",
        "  unless (env.find? `clientVal).isSome do throwError \"missing clientVal\"\n",
        "  let ok := (Meta.isDefEq (mkConst `clientVal) (mkNatLit 25)).run' {} {} |>.run' { fileName := \"\", fileMap := default } { env }\n",
        "  unless (← ok) do throwError \"clientVal != 25\"\n",
    );
    let static_user_src = concat!(
        "module\n",
        "import Lean\n",
        "public import AReader\n",
        "public import Extra\n",
        "public def useSecret : Nat := secret + 1\n",
        "open Lean in\n",
        "run_meta do\n",
        "  let env ← importModules #[{ module := `ClientB }] {}\n",
        "  unless (env.find? `clientVal).isSome do throwError \"missing clientVal after Extra adoption\"\n",
    );

    let ws = root.join("leap");
    std::fs::create_dir_all(&ws).unwrap();
    for (rel, src) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("lakefile.toml", lakefile),
        ("AReader.lean", reader_src),
        ("ExtraBase.lean", base_v1),
        ("Extra.lean", extra_src),
        ("ClientB.lean", client_b_src),
        ("StaticUser.lean", static_user_src),
    ] {
        std::fs::write(ws.join(rel), src).unwrap();
    }
    let run_leap = |args: &[&str]| {
        let mut cmd = Command::new(&leap);
        cmd.current_dir(&ws)
            .args(args)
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
    let read_status = |path: &std::path::Path| -> Vec<serde_json::Value> {
        let text = std::fs::read_to_string(path).expect("status.jsonl present");
        text.lines()
            .filter(|l| !l.trim().is_empty())
            .map(|l| serde_json::from_str(l).expect("valid status.jsonl row"))
            .collect()
    };

    // 1. Initial build of ClientB (which builds ExtraBase and Extra too).
    let out = run_leap(&["build", "ClientB"]);
    assert!(out.status.success(), "initial ClientB build failed:\n{}", String::from_utf8_lossy(&out.stderr));
    let extra_v1_artifact = read_status(&ws.join(".lake/leap/build/status.jsonl"))
        .into_iter()
        .find(|r| r["module"] == "Extra")
        .and_then(|r| r["artifact"].as_str().map(str::to_owned))
        .expect("Extra v1 artifact");

    // 2. Edit private body of ExtraBase (interface unchanged), rebuild ClientB (interface hits for Extra and ClientB!).
    std::fs::write(ws.join("ExtraBase.lean"), base_v2).unwrap();
    let out = run_leap(&["build", "ClientB"]);
    assert!(out.status.success(), "ClientB rebuild after private edit failed:\n{}", String::from_utf8_lossy(&out.stderr));

    // 3. Build AReader: must find Extra via interface key and succeed.
    let out = run_leap(&["build", "AReader"]);
    assert!(
        out.status.success(),
        "AReader failed after private-body edit + Extra interface hit\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );

    // 4a. Supervised `leap build StaticUser` after another private-body edit to ExtraBase without pre-building it.
    std::fs::write(ws.join("ExtraBase.lean"), base_v3).unwrap();
    std::fs::write(ws.join("AReader.lean"), format!("{reader_src}-- bump3\n")).unwrap();
    let out = run_leap(&["build", "StaticUser"]);
    assert!(
        out.status.success(),
        "StaticUser after on-demand recheck of Extra failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );

    // 4b. Single-process (`build-worker`) build of StaticUser after another private-body edit: first ensure
    //     `.lake/leap/plan.json` includes `ClientB` alongside `StaticUser` (as a full workspace plan does),
    //     then edit `ExtraBase`: ExtraBase is rebuilt from source, AReader loads ClientB (installing Extra then
    //     ClientB on demand with root recheck), then the same process adopts and repacks Extra statically in
    //     place (preserving topological order before ClientB and refreshing ClientB's direct import hash), and
    //     finally StaticUser builds and calls `importModules #[ClientB]` against the adopted Extra.
    let out = run_leap(&["build", "StaticUser", "ClientB"]);
    assert!(
        out.status.success(),
        "pre-4b full-plan build failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    std::fs::write(ws.join("ExtraBase.lean"), base_v4).unwrap();
    std::fs::write(ws.join("AReader.lean"), format!("{reader_src}-- bump4\n")).unwrap();
    std::fs::write(ws.join("StaticUser.lean"), format!("{static_user_src}-- bump4\n")).unwrap();
    let worker_out = root.join("worker-adopt-out");
    std::fs::create_dir_all(&worker_out).unwrap();
    let mut worker_cmd = Command::new(env!("CARGO_BIN_EXE_leap-elab"));
    worker_cmd
        .current_dir(&ws)
        .arg("build-worker")
        .arg("--plan")
        .arg(ws.join(".lake/leap/plan.json"))
        .arg(toolchain_set())
        .arg(&worker_out)
        .arg("StaticUser")
        .env("HOME", &home)
        .env("ELAN_HOME", &elan)
        .env("LEAP_TOOLCHAIN", toolchain_set())
        .env("LAKE_NO_CACHE", "1")
        .env("LEAP_CACHE_URL", "http://127.0.0.1:9")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH")
        .env_remove("LEAP_BUILD_CACHE");
    let out = run_fixture_command(&mut worker_cmd);
    assert!(
        out.status.success(),
        "build-worker StaticUser adoption build failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let rows = read_status(&worker_out.join("status.jsonl"));
    let pos_base = rows.iter().position(|r| r["module"] == "ExtraBase").expect("ExtraBase row");
    let pos_reader = rows.iter().position(|r| r["module"] == "AReader").expect("AReader row");
    let pos_extra = rows.iter().position(|r| r["module"] == "Extra").expect("Extra row");
    let pos_static = rows.iter().position(|r| r["module"] == "StaticUser").expect("StaticUser row");
    assert!(
        pos_base < pos_reader && pos_reader < pos_extra && pos_extra < pos_static,
        "expected ExtraBase < AReader < Extra < StaticUser in build-worker; rows: {rows:?}"
    );
    assert_eq!(
        rows[pos_extra]["adoptedOnDemand"],
        serde_json::json!(["Extra"]),
        "expected Extra to be adopted from on-demand install before static import; rows: {rows:?}"
    );
    assert_eq!(
        rows[pos_extra]["cached"],
        serde_json::json!(true),
        "expected Extra to come from cache/repack; rows: {rows:?}"
    );
    assert_ne!(
        rows[pos_extra]["artifact"].as_str(),
        Some(extra_v1_artifact.as_str()),
        "expected adopted Extra to be repacked to a new artifact hash; rows: {rows:?}"
    );
}

/// On-demand `Lean.importModules` in one lane preserves `partial def` axioms across an intervening built module,
/// installs recursion metadata (structural and well-founded equations) matching stock, and does not double-install
/// when a later module in the same lane statically imports the same module.
#[test]
fn import_modules_partial_axioms_reverse_order_and_recursion() {
    let fixture = Project::temporary("import_ws_unified");
    let root = &fixture.0;
    let (leap, home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");
    let lakefile = concat!(
        "name = \"impuni\"\n",
        "defaultTargets = [\"Extra\", \"AReader1\", \"BMiddle\", \"CReader2\", \"DStaticUser\"]\n\n",
        "[[lean_lib]]\nname = \"Extra\"\n",
        "[[lean_lib]]\nname = \"AReader1\"\n",
        "[[lean_lib]]\nname = \"BMiddle\"\n",
        "[[lean_lib]]\nname = \"CReader2\"\n",
        "[[lean_lib]]\nname = \"DStaticUser\"\n",
    );
    let extra_src = concat!(
        "partial def pLoop (n : Nat) : Nat := pLoop (n + 1)\n",
        "def srFn : Nat → Nat | 0 => 1 | n + 1 => 1 + srFn n\n",
        "def wfFn (n : Nat) : Nat := if h : n = 0 then 1 else 1 + wfFn (n / 2)\n",
        "termination_by n\n",
    );
    let reader1_src = concat!(
        "import Lean\n",
        "open Lean in\n",
        "run_meta do\n",
        "  let env ← importModules #[{ module := `Extra }] {}\n",
        "  unless (env.find? `pLoop).isSome do throwError \"missing pLoop\"\n",
        "  let hasSr := (Elab.Structural.eqnInfoExt.find? env `srFn).isSome\n",
        "  let hasWf := (Elab.WF.eqnInfoExt.find? env `wfFn).isSome\n",
        "  unless hasSr && hasWf do throwError \"missing rec eqns: sr={hasSr} wf={hasWf}\"\n",
    );
    let middle_src = "import AReader1\ndef midVal : Nat := 42\n";
    let reader2_src = concat!(
        "import BMiddle\n",
        "import Lean\n",
        "open Lean in\n",
        "run_meta do\n",
        "  let env ← importModules #[{ module := `Extra }] {}\n",
        "  unless (env.find? `pLoop).isSome do throwError \"missing pLoop in Reader2\"\n",
    );
    let static_user_src = concat!(
        "import CReader2\n",
        "import Extra\n",
        "import Lean\n",
        "theorem useSr (n : Nat) : srFn (n + 1) = 1 + srFn n := by simp [srFn]\n",
        "theorem useWf : wfFn 2 = 3 := by simp [wfFn]\n",
        "open Lean in\n",
        "run_meta do\n",
        "  let env ← importModules #[{ module := `Extra }] {}\n",
        "  unless (env.find? `pLoop).isSome do throwError \"missing pLoop in StaticUser\"\n",
    );

    let write_ws = |dir: &std::path::Path| {
        std::fs::create_dir_all(dir).unwrap();
        for (rel, src) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.toml", lakefile),
            ("Extra.lean", extra_src),
            ("AReader1.lean", reader1_src),
            ("BMiddle.lean", middle_src),
            ("CReader2.lean", reader2_src),
            ("DStaticUser.lean", static_user_src),
        ] {
            std::fs::write(dir.join(rel), src).unwrap();
        }
    };

    // Stock Lean baseline.
    let ws_stock = root.join("stock");
    write_ws(&ws_stock);
    let lake = elan.join("toolchains").join(toolchain).join("bin/lake");
    for args in [&["build", "Extra"][..], &["build", "DStaticUser"][..]] {
        let mut cmd = Command::new(&lake);
        cmd.current_dir(&ws_stock)
            .args(args)
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH");
        let out = run_fixture_command(&mut cmd);
        assert!(
            out.status.success(),
            "import_ws_unified: stock lake {:?} failed\nstdout:\n{}\nstderr:\n{}",
            args,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }

    // Leap: first build Extra, then build AReader1 -> BMiddle -> CReader2 -> DStaticUser in one lane (`-j 1`).
    let ws = root.join("leap");
    write_ws(&ws);
    let run_leap = |args: &[&str]| {
        let mut cmd = Command::new(&leap);
        cmd.current_dir(&ws)
            .args(args)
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
    let out = run_leap(&["build", "Extra"]);
    assert!(out.status.success(), "Extra failed:\n{}", String::from_utf8_lossy(&out.stderr));
    let out = run_leap(&["build", "DStaticUser"]);
    assert!(
        out.status.success(),
        "DStaticUser chain failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

/// Static (`Root` imports `Tool`, `Tool` calls `importModules #[Root]`) and dynamic (`CycleA` and `CycleB` call
/// `importModules` on each other across lanes) cycles refuse cleanly without hanging or depending on lane order.
#[test]
fn import_modules_cycles_static_and_dynamic() {
    let fixture = Project::temporary("import_ws_cycles");
    let root = &fixture.0;
    let (leap, home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");
    let lake = elan.join("toolchains").join(toolchain).join("bin/lake");

    // --- 1. Static cycle: Root imports Tool; Tool runs importModules #[Root] ---
    let static_lakefile = concat!(
        "name = \"impstatcyc\"\n",
        "defaultTargets = [\"Tool\", \"Root\"]\n\n",
        "[[lean_lib]]\nname = \"Tool\"\n",
        "[[lean_lib]]\nname = \"Root\"\n",
    );
    let tool_v1 = concat!(
        "import Lean\n",
        "open Lean in\n",
        "run_meta do\n",
        "  try\n",
        "    let _ ← importModules #[{ module := `Root }] {}\n",
        "  catch _ => pure ()\n",
    );
    let tool_v2 = concat!(
        "import Lean\n",
        "open Lean in\n",
        "run_meta do\n",
        "  let _ ← importModules #[{ module := `Root }] {}\n",
    );
    let root_v1 = "import Tool\ndef rootVal : Nat := 1\n";
    let root_v2 = "import Tool\ndef rootVal : Nat := 2\n";

    // Stock: after initial full build (where Tool catches), rebuilding Tool while it imports Root fails
    // (Lake removes Tool.olean before compiling Tool, so Root's transitive import of Tool cannot load).
    let ws_stock = root.join("static-stock");
    std::fs::create_dir_all(&ws_stock).unwrap();
    for (rel, src) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("lakefile.toml", static_lakefile),
        ("Tool.lean", tool_v1),
        ("Root.lean", root_v1),
    ] {
        std::fs::write(ws_stock.join(rel), src).unwrap();
    }
    let out = run_fixture_command(
        Command::new(&lake)
            .current_dir(&ws_stock)
            .args(["build"])
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH"),
    );
    assert!(out.status.success(), "stock initial static-cycle build failed:\n{}", String::from_utf8_lossy(&out.stderr));
    std::fs::write(ws_stock.join("Root.lean"), root_v2).unwrap();
    std::fs::write(ws_stock.join("Tool.lean"), tool_v2).unwrap();
    let out = run_fixture_command(
        Command::new(&lake)
            .current_dir(&ws_stock)
            .args(["build"])
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH"),
    );
    assert!(!out.status.success(), "stock static-cycle rebuild should fail cleanly");

    // Leap: static cycle refuses immediately with unified error (no wait / no hang) at >1 lane.
    let ws_static = root.join("static-leap");
    std::fs::create_dir_all(&ws_static).unwrap();
    for (rel, src) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("lakefile.toml", static_lakefile),
        ("Tool.lean", tool_v1),
        ("Root.lean", root_v1),
    ] {
        std::fs::write(ws_static.join(rel), src).unwrap();
    }
    let run_in = |dir: &std::path::Path, lanes: &str, args: &[&str]| {
        let mut cmd = Command::new(&leap);
        cmd.current_dir(dir)
            .args(args)
            .env("HOME", &home)
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_CACHE_URL", "http://127.0.0.1:9")
            .env("LEAP_BUILD_LANES", lanes)
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .env_remove("LEAP_BUILD_CACHE");
        run_fixture_command(&mut cmd)
    };
    let out = run_in(&ws_static, "2", &["build"]);
    assert!(out.status.success(), "leap initial static-cycle build failed:\n{}", String::from_utf8_lossy(&out.stderr));
    std::fs::write(ws_static.join("Root.lean"), root_v2).unwrap();
    std::fs::write(ws_static.join("Tool.lean"), tool_v2).unwrap();
    let out = run_in(&ws_static, "2", &["build"]);
    assert!(!out.status.success(), "leap static-cycle build must fail cleanly");
    let combined = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(
        combined.contains("unknown module prefix 'Tool'")
            && !combined.contains("importModules: "),
        "expected stock unknown module prefix 'Tool' refusal on static cycle, got:\n{combined}"
    );

    // --- 2. Dynamic cycle: CycleA and CycleB load each other without static imports ---
    let dyn_lakefile = concat!(
        "name = \"impdyncyc\"\n",
        "defaultTargets = [\"CycleA\", \"CycleB\"]\n\n",
        "[[lean_lib]]\nname = \"CycleA\"\n",
        "[[lean_lib]]\nname = \"CycleB\"\n",
    );
    let cyc_a = concat!(
        "import Lean\n",
        "open Lean in\n",
        "run_meta do\n",
        "  let _ ← importModules #[{ module := `CycleB }] {}\n",
    );
    let cyc_b = concat!(
        "import Lean\n",
        "open Lean in\n",
        "run_meta do\n",
        "  let _ ← importModules #[{ module := `CycleA }] {}\n",
    );
    // Stock: cold dynamic cycle also fails.
    let ws_dyn_stock = root.join("dyn-stock");
    std::fs::create_dir_all(&ws_dyn_stock).unwrap();
    for (rel, src) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("lakefile.toml", dyn_lakefile),
        ("CycleA.lean", cyc_a),
        ("CycleB.lean", cyc_b),
    ] {
        std::fs::write(ws_dyn_stock.join(rel), src).unwrap();
    }
    let stock_dyn = run_fixture_command(
        Command::new(&lake)
            .current_dir(&ws_dyn_stock)
            .args(["build"])
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH"),
    );
    assert!(!stock_dyn.status.success(), "stock cold dynamic cycle should fail cleanly");
    for lanes in ["2", "1"] {
        let ws_dyn = root.join(format!("dyn-leap-j{lanes}"));
        std::fs::create_dir_all(&ws_dyn).unwrap();
        for (rel, src) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.toml", dyn_lakefile),
            ("CycleA.lean", cyc_a),
            ("CycleB.lean", cyc_b),
        ] {
            std::fs::write(ws_dyn.join(rel), src).unwrap();
        }
        let out = run_in(&ws_dyn, lanes, &["build"]);
        assert!(!out.status.success(), "dynamic cycle (-j {lanes}) must fail cleanly");
        let combined = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(
            combined.contains("unknown module prefix 'CycleA'")
                && combined.contains("unknown module prefix 'CycleB'")
                && !combined.contains("importModules: "),
            "expected stock unknown module prefix refusal on both sides of dynamic cycle (-j {lanes}), got:\n{combined}"
        );
        let status = std::fs::read_to_string(ws_dyn.join(".lake/leap/build/status.jsonl")).unwrap();
        let failed_mods: Vec<String> = status
            .lines()
            .filter_map(|l| serde_json::from_str::<serde_json::Value>(l).ok())
            .filter(|v| v["status"] == "failed")
            .filter_map(|v| v["module"].as_str().map(str::to_owned))
            .collect();
        assert!(
            failed_mods.contains(&"CycleA".to_string()) && failed_mods.contains(&"CycleB".to_string()),
            "both CycleA and CycleB must fail symmetrically (-j {lanes}), got status:\n{status}"
        );
    }
}

/// Two parallel lanes each load a different catalog-discovered module outside the build plan, one through an
/// on-demand recheck (interface hit after a private edit) and one directly from the user cache. Neither writes
/// `begun` or `committed` rows into the build-wide trust log or collides on catalog indices, and a subsequent
/// build importing both modules succeeds cleanly.
#[test]
fn import_modules_two_lanes_catalog_and_repack_isolated() {
    let fixture = Project::temporary("import_ws_two_lanes_cat");
    let root = &fixture.0;
    let (leap, home, elan) = leap_install(root);
    let lakefile = concat!(
        "name = \"imptwocat\"\n",
        "defaultTargets = [\"CatBaseA\", \"CatExtraA\", \"CatExtraB\", \"LaneOneReader\", \"LaneTwoReader\"]\n\n",
        "[[lean_lib]]\nname = \"CatBaseA\"\n",
        "[[lean_lib]]\nname = \"CatExtraA\"\n",
        "[[lean_lib]]\nname = \"CatExtraB\"\n",
        "[[lean_lib]]\nname = \"LaneOneReader\"\n",
        "[[lean_lib]]\nname = \"LaneTwoReader\"\n",
    );
    let base_a_v1 = "module\npublic def basePubA : Nat := 10\ndef privHelperA : Nat := 1\n";
    let base_a_v2 = "module\npublic def basePubA : Nat := 10\ndef privHelperA : Nat := 2\n";
    let extra_a_src = "module\npublic import CatBaseA\npublic def valA : Nat := basePubA + 5\n";
    let extra_b_src = "def valB : Nat := 42\n";
    let reader1_src = concat!(
        "import Lean\n",
        "open Lean in\n",
        "run_meta do\n",
        "  let env ← importModules #[{ module := `CatExtraA }] {}\n",
        "  let ok := (Meta.isDefEq (mkConst `valA) (mkNatLit 15)).run' {} {} |>.run' { fileName := \"\", fileMap := default } { env }\n",
        "  unless (← ok) do throwError \"valA != 15\"\n",
    );
    let reader2_src = concat!(
        "import Lean\n",
        "open Lean in\n",
        "run_meta do\n",
        "  let env ← importModules #[{ module := `CatExtraB }] {}\n",
        "  let ok := (Meta.isDefEq (mkConst `valB) (mkNatLit 42)).run' {} {} |>.run' { fileName := \"\", fileMap := default } { env }\n",
        "  unless (← ok) do throwError \"valB != 42\"\n",
    );

    let ws = root.join("leap");
    std::fs::create_dir_all(&ws).unwrap();
    for (rel, src) in [
        ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
        ("lakefile.toml", lakefile),
        ("CatBaseA.lean", base_a_v1),
        ("CatExtraA.lean", extra_a_src),
        ("CatExtraB.lean", extra_b_src),
        ("LaneOneReader.lean", reader1_src),
        ("LaneTwoReader.lean", reader2_src),
    ] {
        std::fs::write(ws.join(rel), src).unwrap();
    }
    let run_leap = |lanes: &str, args: &[&str]| {
        let mut cmd = Command::new(&leap);
        cmd.current_dir(&ws)
            .args(args)
            .env("HOME", &home)
            .env("ELAN_HOME", &elan)
            .env("LAKE_NO_CACHE", "1")
            .env("LEAP_CACHE_URL", "http://127.0.0.1:9")
            .env("LEAP_BUILD_LANES", lanes)
            .env_remove("LEAN_PATH")
            .env_remove("LEAP_LEAN_PATH")
            .env_remove("LEAP_BUILD_CACHE");
        run_fixture_command(&mut cmd)
    };

    // 1. Build CatExtraA and CatExtraB into the user cache.
    let out = run_leap("2", &["build", "CatExtraA", "CatExtraB"]);
    assert!(out.status.success(), "initial CatExtraA/B build failed:\n{}", String::from_utf8_lossy(&out.stderr));

    // 2. Private-body edit to CatBaseA -> rebuild CatExtraA (interface hit, stale kernel section vs CatBaseA v2).
    std::fs::write(ws.join("CatBaseA.lean"), base_a_v2).unwrap();
    let out = run_leap("1", &["build", "CatExtraA"]);
    assert!(out.status.success(), "CatExtraA interface-hit rebuild failed:\n{}", String::from_utf8_lossy(&out.stderr));

    // 3. Build only LaneOneReader and LaneTwoReader across 2 lanes: neither CatExtraA nor CatExtraB is in the plan.
    //    Lane 1 loads CatExtraA through an on-demand recheck; lane 2 loads CatExtraB from the user cache.
    let out = run_leap("2", &["build", "LaneOneReader", "LaneTwoReader"]);
    assert!(
        out.status.success(),
        "two-lane catalog + on-demand recheck build failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

/// Warm cyclic `Lean.importModules` after an initial build matches stock Lean (#718):
/// - Two mutually `importModules`-referencing modules succeed after an initial build (both one-by-one and together).
/// - A `module` file (`Pkg.Root`) with a private `import Pkg.Tool` can be loaded at `level := .exported` from
///   `Pkg.Tool` during `leap build Pkg.Root` without failing on `Pkg.Tool` being rebuilt.
/// - A previously built `Root` whose prior artifact did not yet import `Tool` loads cleanly when `Root.lean` is
///   later edited to import `Tool` while `Tool` calls `importModules #[Root]`.
#[test]
fn import_modules_warm_cycles_match_stock() {
    let fixture = Project::temporary("import_ws_warm_cycles");
    let root = &fixture.0;
    let (leap, home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");
    let lake = elan.join("toolchains").join(toolchain).join("bin/lake");

    let run_lake = |dir: &std::path::Path, args: &[&str]| {
        run_fixture_command(
            Command::new(&lake)
                .current_dir(dir)
                .args(args)
                .env("ELAN_HOME", &elan)
                .env("LAKE_NO_CACHE", "1")
                .env_remove("LEAN_PATH")
                .env_remove("LEAP_LEAN_PATH"),
        )
    };
    let run_leap = |dir: &std::path::Path, lanes: &str, args: &[&str]| {
        run_fixture_command(
            Command::new(&leap)
                .current_dir(dir)
                .args(args)
                .env("HOME", &home)
                .env("ELAN_HOME", &elan)
                .env("LAKE_NO_CACHE", "1")
                .env("LEAP_CACHE_URL", "http://127.0.0.1:9")
                .env("LEAP_BUILD_LANES", lanes)
                .env_remove("LEAN_PATH")
                .env_remove("LEAP_LEAN_PATH")
                .env_remove("LEAP_BUILD_CACHE"),
        )
    };

    // --- 1. Warm dynamic cycle: CycleA and CycleB built initially, then edited to load each other ---
    let dyn_lakefile = concat!(
        "name = \"warmdyncyc\"\n",
        "defaultTargets = [\"CycleA\", \"CycleB\"]\n\n",
        "[[lean_lib]]\nname = \"CycleA\"\n",
        "[[lean_lib]]\nname = \"CycleB\"\n",
    );
    let cyc_a_v1 = "def valA : Nat := 1\n";
    let cyc_b_v1 = "def valB : Nat := 1\n";
    let cyc_a_v2 = concat!(
        "import Lean\n",
        "def valA : Nat := 2\n",
        "open Lean in\n",
        "run_meta do\n",
        "  let env ← importModules #[{ module := `CycleB }] {}\n",
        "  unless (env.find? `valB).isSome do throwError \"missing valB\"\n",
    );
    let cyc_b_v2 = concat!(
        "import Lean\n",
        "def valB : Nat := 2\n",
        "open Lean in\n",
        "run_meta do\n",
        "  let env ← importModules #[{ module := `CycleA }] {}\n",
        "  unless (env.find? `valA).isSome do throwError \"missing valA\"\n",
    );
    let ws_dyn_stock = root.join("dyn-stock");
    let ws_dyn_leap = root.join("dyn-leap");
    for dir in [&ws_dyn_stock, &ws_dyn_leap] {
        std::fs::create_dir_all(dir).unwrap();
        for (rel, src) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.toml", dyn_lakefile),
            ("CycleA.lean", cyc_a_v1),
            ("CycleB.lean", cyc_b_v1),
        ] {
            std::fs::write(dir.join(rel), src).unwrap();
        }
    }
    assert!(run_lake(&ws_dyn_stock, &["build"]).status.success());
    assert!(run_leap(&ws_dyn_leap, "2", &["build"]).status.success());
    for dir in [&ws_dyn_stock, &ws_dyn_leap] {
        std::fs::write(dir.join("CycleA.lean"), cyc_a_v2).unwrap();
        std::fs::write(dir.join("CycleB.lean"), cyc_b_v2).unwrap();
    }
    assert!(run_lake(&ws_dyn_stock, &["build", "CycleA"]).status.success());
    assert!(run_lake(&ws_dyn_stock, &["build", "CycleB"]).status.success());
    let out = run_leap(&ws_dyn_leap, "1", &["build", "CycleA"]);
    assert!(
        out.status.success(),
        "warm leap build CycleA failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let out = run_leap(&ws_dyn_leap, "1", &["build", "CycleB"]);
    assert!(
        out.status.success(),
        "warm leap build CycleB failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    // Rebuilding both together after an initial build succeeds cleanly at both 1 and 2 lanes.
    for (tag, lanes) in [("j1", "1"), ("j2", "2")] {
        std::fs::write(ws_dyn_leap.join("CycleA.lean"), format!("{cyc_a_v2}-- {tag}\n")).unwrap();
        std::fs::write(ws_dyn_leap.join("CycleB.lean"), format!("{cyc_b_v2}-- {tag}\n")).unwrap();
        let out = run_leap(&ws_dyn_leap, lanes, &["build"]);
        assert!(
            out.status.success(),
            "warm mutual dynamic cycle (-j {lanes}) failed\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }

    // --- 2. Warm static cycle via `module` private import at `level := .exported` ---
    let mod_lakefile = concat!(
        "name = \"warmmodcyc\"\n",
        "[[lean_lib]]\nname = \"Pkg\"\n",
    );
    let pkg_tool_v1 = "module\npublic def toolVal : Nat := 1\n";
    let pkg_root_v1 = "module\nimport Pkg.Tool\npublic def rootVal : Nat := 10\n";
    let pkg_tool_v2 = concat!(
        "module\n",
        "import Lean\n",
        "public def toolVal : Nat := 2\n",
        "open Lean in\n",
        "run_meta do\n",
        "  let env ← importModules #[{ module := `Pkg.Root }] {} (level := .exported)\n",
        "  unless env.contains `rootVal do throwError \"missing rootVal\"\n",
        "  if env.contains `toolVal then throwError \"unexpected private toolVal at .exported\"\n",
    );
    let ws_mod_stock = root.join("mod-stock");
    let ws_mod_leap = root.join("mod-leap");
    for dir in [&ws_mod_stock, &ws_mod_leap] {
        std::fs::create_dir_all(dir.join("Pkg")).unwrap();
        for (rel, src) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.toml", mod_lakefile),
            ("Pkg/Tool.lean", pkg_tool_v1),
            ("Pkg/Root.lean", pkg_root_v1),
        ] {
            std::fs::write(dir.join(rel), src).unwrap();
        }
    }
    assert!(run_lake(&ws_mod_stock, &["build", "Pkg.Root"]).status.success());
    assert!(run_leap(&ws_mod_leap, "2", &["build", "Pkg.Root"]).status.success());
    for dir in [&ws_mod_stock, &ws_mod_leap] {
        std::fs::write(dir.join("Pkg/Tool.lean"), pkg_tool_v2).unwrap();
    }
    let out = run_lake(&ws_mod_stock, &["build", "Pkg.Root"]);
    assert!(out.status.success(), "stock module private-import .exported cycle failed:\n{}", String::from_utf8_lossy(&out.stdout));
    for (tag, lanes) in [("j1", "1"), ("j2", "2")] {
        std::fs::write(ws_mod_leap.join("Pkg/Tool.lean"), format!("{pkg_tool_v2}-- {tag}\n")).unwrap();
        let out = run_leap(&ws_mod_leap, lanes, &["build", "Pkg.Root"]);
        assert!(
            out.status.success(),
            "leap module private-import .exported cycle (-j {lanes}) failed\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }

    // --- 3. Warm static cycle where prior `Root` artifact did not yet import `Tool` ---
    let add_lakefile = concat!(
        "name = \"warmaddcyc\"\n",
        "defaultTargets = [\"Tool\", \"Root\"]\n\n",
        "[[lean_lib]]\nname = \"Tool\"\n",
        "[[lean_lib]]\nname = \"Root\"\n",
    );
    let add_tool_v1 = "def toolVal : Nat := 1\n";
    let add_root_v1 = "def rootVal : Nat := 10\n";
    let add_tool_v2 = concat!(
        "import Lean\n",
        "def toolVal : Nat := 2\n",
        "open Lean in\n",
        "run_meta do\n",
        "  let env ← importModules #[{ module := `Root }] {}\n",
        "  unless env.contains `rootVal do throwError \"missing prior rootVal\"\n",
    );
    let add_root_v2 = "import Tool\ndef rootVal : Nat := toolVal + 20\n";
    let ws_add_stock = root.join("add-stock");
    let ws_add_leap = root.join("add-leap");
    for dir in [&ws_add_stock, &ws_add_leap] {
        std::fs::create_dir_all(dir).unwrap();
        for (rel, src) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.toml", add_lakefile),
            ("Tool.lean", add_tool_v1),
            ("Root.lean", add_root_v1),
        ] {
            std::fs::write(dir.join(rel), src).unwrap();
        }
    }
    assert!(run_lake(&ws_add_stock, &["build"]).status.success());
    assert!(run_leap(&ws_add_leap, "2", &["build"]).status.success());
    for dir in [&ws_add_stock, &ws_add_leap] {
        std::fs::write(dir.join("Tool.lean"), add_tool_v2).unwrap();
        std::fs::write(dir.join("Root.lean"), add_root_v2).unwrap();
    }
    let out = run_lake(&ws_add_stock, &["build"]);
    assert!(out.status.success(), "stock newly-added static cycle build failed:\n{}", String::from_utf8_lossy(&out.stdout));
    let out = run_leap(&ws_add_leap, "2", &["build"]);
    assert!(
        out.status.success(),
        "leap newly-added static cycle build failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

/// Diamond prior load and corruption guards for `last-built.json` (#718):
/// - `Reader` statically imports `ExtraBase` (rebuilt in this run) and loads a prior `Extra` built against the
///   old `ExtraBase`: matches stock Lean, sees both the live rebuilt `ExtraBase` and prior `Extra`, marks `Reader`
///   `on_demand_imports`, and does not write prior `Extra` into the build-wide trust log.
/// - Tampering `last-built.json` so `Extra` points at `ExtraBase`'s artifact hash is refused cleanly.
/// - Deleting the prior artifact from both `.lake/leap/set/artifacts` and `~/.cache/leap/artifacts` falls back
///   to a clean refusal with no panic.
#[test]
fn import_modules_prior_diamond_and_corruption_guards() {
    let fixture = Project::temporary("import_ws_prior_diamond");
    let root = &fixture.0;
    let (leap, home, elan) = leap_install(root);
    let toolchain = env!("LEAN_ELAN");
    let lake = elan.join("toolchains").join(toolchain).join("bin/lake");
    let lakefile = concat!(
        "name = \"impdia\"\n",
        "defaultTargets = [\"ExtraBase\", \"Extra\", \"Reader\"]\n\n",
        "[[lean_lib]]\nname = \"ExtraBase\"\n",
        "[[lean_lib]]\nname = \"Extra\"\n",
        "[[lean_lib]]\nname = \"Reader\"\n",
    );
    let base_v1 = "def baseVal : Nat := 100\n";
    let base_v2 = "def baseVal : Nat := 100\ndef newLiveDef : Nat := 77\n";
    let extra_v1 = "import ExtraBase\ndef secret : Nat := baseVal + 11\ntheorem secret_eq : secret = baseVal + 11 := rfl\n";
    let extra_v2_unbuilt = "import ExtraBase\ndef secret : Nat := baseVal + 999\n";
    let reader_src = concat!(
        "import Lean\n",
        "import ExtraBase\n",
        "def checkLive : Nat := newLiveDef\n",
        "open Lean in\n",
        "run_meta do\n",
        "  let env ← importModules #[{ module := `Extra }] {}\n",
        "  unless env.contains `newLiveDef do throwError \"missing rebuilt newLiveDef\"\n",
        "  match env.find? `secret with\n",
        "  | some (.defnInfo d) =>\n",
        "    let val ← (Meta.whnf d.value).run' {} {} |>.run' { fileName := \"\", fileMap := default } { env }\n",
        "    let some n := val.rawNatLit? | throwError \"expected nat literal, got {val}\"\n",
        "    unless n == 111 do throwError \"expected 111, got {n}\"\n",
        "  | _ => throwError \"missing secret\"\n",
    );

    let ws_stock = root.join("stock");
    let ws = root.join("leap");
    for dir in [&ws_stock, &ws] {
        std::fs::create_dir_all(dir).unwrap();
        for (rel, src) in [
            ("lean-toolchain", concat!(env!("LEAN_TOOLCHAIN"), "\n")),
            ("lakefile.toml", lakefile),
            ("ExtraBase.lean", base_v1),
            ("Extra.lean", extra_v1),
            ("Reader.lean", "import ExtraBase\n"),
        ] {
            std::fs::write(dir.join(rel), src).unwrap();
        }
    }
    let run_lake = |args: &[&str]| {
        run_fixture_command(
            Command::new(&lake)
                .current_dir(&ws_stock)
                .args(args)
                .env("ELAN_HOME", &elan)
                .env("LAKE_NO_CACHE", "1")
                .env_remove("LEAN_PATH")
                .env_remove("LEAP_LEAN_PATH"),
        )
    };
    let run_leap = |args: &[&str]| {
        run_fixture_command(
            Command::new(&leap)
                .current_dir(&ws)
                .args(args)
                .env("HOME", &home)
                .env("ELAN_HOME", &elan)
                .env("LAKE_NO_CACHE", "1")
                .env("LEAP_CACHE_URL", "http://127.0.0.1:9")
                .env("LEAP_BUILD_LANES", "1")
                .env_remove("LEAN_PATH")
                .env_remove("LEAP_LEAN_PATH")
                .env_remove("LEAP_BUILD_CACHE"),
        )
    };

    // 1. Initial build of `Extra` (against `base_v1`).
    assert!(run_lake(&["build", "Extra"]).status.success());
    assert!(run_leap(&["build", "Extra"]).status.success());

    // Capture prior artifact hashes for `Extra` and `ExtraBase` from `last-built.json`.
    let last_built_path = ws.join(".lake/leap/last-built.json");
    let last_built_orig = std::fs::read_to_string(&last_built_path).expect("last-built.json present");
    let lb_json: serde_json::Value = serde_json::from_str(&last_built_orig).unwrap();
    let extra_prior_hex = lb_json["modules"]["Extra"].as_str().expect("Extra in last-built.json").to_owned();

    // 2. Diamond: update `ExtraBase` (rebuilt in this run as Reader's static import), edit `Extra` without
    //    rebuilding it, and build `Reader` on both stock Lean and Leap.
    for dir in [&ws_stock, &ws] {
        std::fs::write(dir.join("ExtraBase.lean"), base_v2).unwrap();
        std::fs::write(dir.join("Extra.lean"), extra_v2_unbuilt).unwrap();
        std::fs::write(dir.join("Reader.lean"), reader_src).unwrap();
    }
    let out = run_lake(&["build", "Reader"]);
    assert!(
        out.status.success(),
        "diamond: stock lake build Reader failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let out = run_leap(&["build", "Reader"]);
    assert!(
        out.status.success(),
        "diamond: leap build Reader failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    // Verify `status.jsonl` built `ExtraBase` and `Reader` (not `Extra`) and marked `Reader`'s
    // `UserCache` entry `on_demand_imports: true` so the prior load stays out of published binary caches.
    let status_text = std::fs::read_to_string(ws.join(".lake/leap/build/status.jsonl"))
        .expect("status.jsonl present after diamond build");
    let built_mods: Vec<String> = status_text
        .lines()
        .filter_map(|l| serde_json::from_str::<serde_json::Value>(l).ok())
        .filter(|v| v["status"] == "built")
        .filter_map(|v| v["module"].as_str().map(str::to_owned))
        .collect();
    assert!(
        built_mods.contains(&"ExtraBase".to_string()) && built_mods.contains(&"Reader".to_string()),
        "expected ExtraBase and Reader built in status.jsonl, got: {status_text}"
    );
    assert!(
        !built_mods.contains(&"Extra".to_string()),
        "prior Extra must not appear as built in status.jsonl: {status_text}"
    );
    let reader_art = status_text
        .lines()
        .filter_map(|l| serde_json::from_str::<serde_json::Value>(l).ok())
        .find(|v| v["module"] == "Reader")
        .and_then(|v| v["artifact"].as_str().map(str::to_owned))
        .expect("Reader artifact in status.jsonl");
    let mut found_on_demand = false;
    for entry in std::fs::read_dir(home.join(".cache/leap/index")).unwrap().flatten() {
        let Ok(txt) = std::fs::read_to_string(entry.path()) else { continue };
        if txt.contains(&reader_art) {
            let v: serde_json::Value = serde_json::from_str(&txt).unwrap();
            assert_eq!(
                v.get("on_demand_imports"),
                Some(&serde_json::Value::Bool(true)),
                "diamond Reader cache entry must be marked on_demand_imports, got: {txt}"
            );
            found_on_demand = true;
        }
    }
    assert!(found_on_demand, "expected UserCache entry for diamond Reader artifact {reader_art}");
    let lb_after_diamond: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(&last_built_path).unwrap()).unwrap();
    let extra_base_v2_hex = lb_after_diamond["modules"]["ExtraBase"]
        .as_str()
        .expect("ExtraBase in last-built.json")
        .to_owned();

    // 3. Tamper `last-built.json` so `Extra` points at `ExtraBase`'s artifact hash (and remove `Extra`
    //    from `.lake/leap/set/modules.txt` if present): must refuse cleanly.
    let mut tampered = lb_after_diamond.clone();
    tampered["modules"]["Extra"] = serde_json::Value::String(extra_base_v2_hex);
    std::fs::write(&last_built_path, serde_json::to_vec(&tampered).unwrap()).unwrap();
    let set_manifest = ws.join(".lake/leap/set/modules.txt");
    if let Ok(txt) = std::fs::read_to_string(&set_manifest) {
        let filtered: String = txt
            .lines()
            .filter(|l| !l.starts_with("Extra "))
            .map(|l| format!("{l}\n"))
            .collect();
        std::fs::write(&set_manifest, filtered).unwrap();
    }
    std::fs::write(ws.join("Reader.lean"), format!("{reader_src}-- tampered-ptr\n")).unwrap();
    let out = run_leap(&["build", "Reader"]);
    assert!(
        !out.status.success(),
        "tampered last-built.json pointing Extra at ExtraBase must be refused\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let combined = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(
        !combined.contains("panicked"),
        "tampered last-built.json must refuse cleanly without panicking:\n{combined}"
    );

    // 4. Restore `Extra`'s hash in `last-built.json`, delete its artifact file from both `.lake/leap/set/artifacts`
    //    and `~/.cache/leap/artifacts`: must fall back to a clean refusal with no panic.
    let mut restored = lb_after_diamond;
    restored["modules"]["Extra"] = serde_json::Value::String(extra_prior_hex.clone());
    std::fs::write(&last_built_path, serde_json::to_vec(&restored).unwrap()).unwrap();
    let art_name = format!("{extra_prior_hex}.oleap");
    let set_art = ws.join(".lake/leap/set/artifacts").join(&art_name);
    let user_art = home.join(".cache/leap/artifacts").join(&art_name);
    let removed_set = std::fs::remove_file(&set_art).is_ok();
    let removed_user = std::fs::remove_file(&user_art).is_ok();
    assert!(
        removed_set || removed_user,
        "expected prior artifact `{art_name}` in set or user cache before deleting"
    );
    std::fs::write(ws.join("Reader.lean"), format!("{reader_src}-- deleted-art\n")).unwrap();
    let out = run_leap(&["build", "Reader"]);
    assert!(
        !out.status.success(),
        "deleted prior artifact from both stores must be refused\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let combined = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(
        !combined.contains("panicked"),
        "deleted prior artifact must refuse cleanly without panicking:\n{combined}"
    );
}

/// Differential LSP test for `Lean.importModules` on unimported workspace modules (#719):
/// - Cold missing module reports stock's `unknown module prefix 'Extra'`.
/// - Missing submodule under a leap-built root (`--no-olean`, no `.olean` on disk) reports stock's
///   `object file '.../Extra/Missing.olean' of module Extra.Missing does not exist`.
/// - After `leap build --no-olean Extra`, `leap serve` loads `Extra` on demand matching `lake serve`,
///   continues loading prior `Extra` after editing `Extra.lean` without rebuilding it, and loads
///   `Reader`'s own previously built artifact when `Reader.lean` calls `importModules #[Reader]`.
#[test]
fn import_modules_lsp_parity_match_stock() {
    let fixture = Project::temporary("import_ws_lsp_parity");
    let root = &fixture.0;
    let (leap, leap_home, elan) = leap_install(root);
    let stock_lake = elan.join("toolchains").join(env!("LEAN_ELAN")).join("bin/lake");
    let stock_proj = root.join("stock");
    let leap_proj = root.join("leap");

    let lakefile = concat!(
        "name = \"implsp\"\n",
        "defaultTargets = [\"ExtraBase\", \"Extra\", \"Reader\"]\n\n",
        "[[lean_lib]]\nname = \"ExtraBase\"\n",
        "[[lean_lib]]\nname = \"Extra\"\n",
        "[[lean_lib]]\nname = \"Reader\"\n",
    );
    for dir in [&stock_proj, &leap_proj] {
        std::fs::create_dir_all(dir.join("Extra")).unwrap();
        std::fs::write(dir.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
        std::fs::write(dir.join("lakefile.toml"), lakefile).unwrap();
        std::fs::write(dir.join("ExtraBase.lean"), "def baseSecret : Nat := 100\n").unwrap();
        std::fs::write(dir.join("Extra/Present.lean"), "def present : Nat := 1\n").unwrap();
        std::fs::write(dir.join("Extra.lean"), "import ExtraBase\ndef secret : Nat := baseSecret + 11\n").unwrap();
        std::fs::write(dir.join("Reader.lean"), "def readerVal : Nat := 55\n").unwrap();
    }

    let script = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lsp_import_modules_parity.py");
    let mut py = Command::new("python3");
    py.arg(&script)
        .arg(&leap)
        .arg(&stock_lake)
        .arg(&stock_proj)
        .arg(&leap_proj)
        .env("HOME", &leap_home)
        .env("ELAN_HOME", &elan)
        .env("LAKE_NO_CACHE", "1")
        .env("LEAP_CACHE_URL", "http://127.0.0.1:9")
        .env("LEAP_NATIVE", "off")
        .env("LEAP_BUILD_LANES", "1")
        .env("LEAP_NO_INSTR", "1")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH")
        .env_remove("LEAP_BUILD_CACHE");
    let out = run_fixture_command(&mut py);
    assert!(
        out.status.success(),
        "lsp_import_modules_parity.py failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}
