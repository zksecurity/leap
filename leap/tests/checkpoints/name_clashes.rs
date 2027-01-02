/// One name declared in every way there is (`fixtures/name_clashes.lean`), in all the places where two declarations of a name can meet
/// without seeing each other: none may notice another (#530, #642, #1105, #1482). A new way to declare a name belongs into the fixture.

/// A way to declare the name `X`: a module that does, and one that imports it.
struct Declaring {
    name: &'static str,
    /// What the fixture says it can't do (`once`, `apart`).
    mark: &'static str,
    declaration: &'static str,
    usage: &'static str,
}

impl Declaring {
    /// Those that don't clash with others today.
    fn together() -> Vec<Self> {
        Self::all().into_iter().filter(|kind| kind.mark != "apart").collect()
    }

    fn all() -> Vec<Self> {
        include_str!("../fixtures/name_clashes.lean").split("--- kind ").skip(1).map(|kind| {
            let (head, text) = kind.split_once('\n').unwrap();
            let (declaration, usage) = text.split_once("--- use\n").unwrap();
            let (name, mark) = head.split_once(' ').unwrap_or((head, ""));
            Self { name, mark, declaration, usage }
        }).collect()
    }

    /// The modules `Def`, `Use` and `Late` of library `library` that declare the name `name`, import that and import both, `edited` with one
    /// more declaration in the first.
    fn write(&self, workspace: &std::path::Path, library: &str, name: &str, edited: bool) {
        let Self { name: kind, declaration, usage, .. } = self;
        let edit = if edited { format!("def edited_{kind} : Nat := 1\n") } else { String::new() };
        for (module, text) in [
            ("Def", format!("{}{edit}", renamed(declaration, name))),
            ("Use", format!("import {library}.Def_{kind}\n{}def used_{kind} : Nat := 1\n", renamed(usage, name))),
            ("Late", format!("import {library}.Use_{kind}\nnamespace Late\n{}end Late\n", renamed(usage, name))),
        ] {
            std::fs::write(workspace.join(format!("{library}/{module}_{kind}.lean")), text).unwrap();
        }
    }

    /// Another module of the library `S` that imports the declaration and uses it. With that of every kind missing in a workspace that is
    /// built, leap loads all the declarations for them at once, into the process that they share.
    fn write_importer(&self, workspace: &std::path::Path, name: &str) {
        let text = format!("import S.Def_{0}\nnamespace New\n{1}end New\ndef new_{0} : Nat := 1\n", self.name, renamed(self.usage, name));
        std::fs::write(workspace.join(format!("S/New_{}.lean", self.name)), text).unwrap();
    }
}

/// `text` with `name` for the identifier component `X`.
fn renamed(text: &str, name: &str) -> String {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = String::with_capacity(text.len());
    let mut before = ' ';
    let mut rest = text.chars().peekable();
    while let Some(c) = rest.next() {
        if c == 'X' && !word(before) && !rest.peek().copied().is_some_and(word) { out.push_str(name); } else { out.push(c); }
        before = c;
    }
    out
}

/// The workspace `directory` with the library `S`, whose modules are for the caller to write, and `more` in its lakefile.
fn clash_workspace(directory: &std::path::Path, more: &str) {
    std::fs::create_dir_all(directory.join("S")).unwrap();
    std::fs::write(directory.join("lean-toolchain"), concat!(env!("LEAN_TOOLCHAIN"), "\n")).unwrap();
    std::fs::write(directory.join("lakefile.toml"), format!("name = \"clash\"\ndefaultTargets = [\"S\"]\n\n[[lean_lib]]\nname = \"S\"\nglobs = [\"S.+\"]\n{more}")).unwrap();
}

/// A module comes out the same, in its artifact and its messages, whether it is built alone or beside modules that declare the same name
/// otherwise: in the workspace, in a dependency, and after an edit, in one lane and in several.
#[test]
fn every_way_to_declare_a_name_is_isolated() {
    let fixture = Project::temporary("name-clashes");
    let root = &fixture.0;
    let (leap, home, elan) = leap_install(root);
    let all = Declaring::together();
    let build = |workspace: &std::path::Path, home: &std::path::Path, lanes: &str, label: &str| run_sibling_leap_build(&leap, home, &elan, workspace, lanes, label);

    // Each alone, before and after the edit.
    let next = std::sync::atomic::AtomicUsize::new(0);
    let alone = std::sync::Mutex::new([(); 2].map(|()| (std::collections::BTreeMap::new(), std::collections::BTreeMap::new())));
    std::thread::scope(|scope| {
        for lane in 0..4 {
            let (next, alone, all, build, home) = (&next, &alone, &all, &build, &home);
            scope.spawn(move || {
                let home = SiblingHome::fresh(root, home, &format!("alone-{lane}"));
                while let Some(kind) = all.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                    let workspace = root.join("alone").join(kind.name);
                    clash_workspace(&workspace, "");
                    for edited in [false, true] {
                        kind.write(&workspace, "S", "X", edited);
                        kind.write_importer(&workspace, "X");
                        let built = build(&workspace, &home, "1", &format!("{} alone", kind.name));
                        let (artifacts, messages) = &mut alone.lock().unwrap()[usize::from(edited)];
                        artifacts.extend(built.artifacts);
                        messages.extend(built.messages);
                    }
                }
            });
        }
    });
    let alone = alone.into_inner().unwrap();
    assert_eq!(alone[0].0.len(), 4 * all.len());
    let check = |built: SiblingBuildResult, edited: bool, label: &str| {
        let (artifacts, messages) = &alone[usize::from(edited)];
        let expected = artifacts.iter().filter(|(module, _)| label == "with new importers" || !module.starts_with("S.New_") || edited);
        for (module, artifact) in expected {
            assert_eq!(built.messages.get(module), messages.get(module), "{label}: messages of {module}");
            assert_eq!(built.artifacts.get(module), Some(artifact), "{label}: artifact of {module}");
        }
    };

    let one = root.join("one-lane");
    clash_workspace(&one, "");
    for kind in &all { kind.write(&one, "S", "X", false); }
    check(build(&one, &SiblingHome::fresh(root, &home, "one-lane"), "1", "one lane"), false, "one lane");

    // The same modules in a dependency too, which the library `R` of the workspace imports.
    let both = root.join("both");
    clash_workspace(&both, "\n[[require]]\nname = \"dependency\"\npath = \"dependency\"\n\n[[lean_lib]]\nname = \"R\"\nglobs = [\"R.+\"]\n");
    std::fs::write(both.join("lakefile.toml"), std::fs::read_to_string(both.join("lakefile.toml")).unwrap().replace("[\"S\"]", "[\"S\", \"R\"]")).unwrap();
    std::fs::create_dir_all(both.join("dependency/D")).unwrap();
    std::fs::create_dir(both.join("R")).unwrap();
    std::fs::write(both.join("dependency/lakefile.toml"), "name = \"dependency\"\n\n[[lean_lib]]\nname = \"D\"\nglobs = [\"D.+\"]\n").unwrap();
    for kind in &all {
        kind.write(&both, "S", "X", false);
        kind.write(&both.join("dependency"), "D", "X", false);
        std::fs::write(both.join(format!("R/Of_{}.lean", kind.name)), format!("import D.Late_{}\n", kind.name)).unwrap();
    }
    let both_home = SiblingHome::fresh(root, &home, "both");
    check(build(&both, &both_home, "4", "beside a dependency"), false, "beside a dependency");
    for kind in &all { kind.write_importer(&both, "X"); }
    check(build(&both, &both_home, "4", "with new importers"), false, "with new importers");
    for kind in &all { kind.write(&both, "S", "X", true); }
    check(build(&both, &both_home, "4", "after an edit"), true, "after an edit");
}

/// Rounds of a tournament: in each, every kind shares a name with one other kind only, all pairs in one workspace. When all declare the same
/// name, leap gives nearly all of them another one internally, which can hide a clash of two. A kind has the same messages whichever it meets.
fn pairs_are_isolated(rounds: impl Iterator<Item = usize>) {
    let fixture = Project::temporary("name-clash-pairs");
    let root = &fixture.0;
    let (leap, home, elan) = leap_install(root);
    let all = Declaring::together();
    // One letter each, so that messages break their lines in the same places.
    let names: Vec<char> = ('\u{1f00}'..='\u{1fff}').filter(|c| c.is_alphabetic()).take(all.len().div_ceil(2)).collect();
    let mut expected = std::collections::BTreeMap::new();
    // Kinds take their seats around a table and move on by one in each round, but for the first; the ones opposite each other meet.
    let seats = all.len().next_multiple_of(2);
    for round in rounds {
        let seat = |i: usize| if i == 0 { 0 } else { 1 + (i - 1 + round) % (seats - 1) };
        let workspace = root.join(format!("round-{round}"));
        clash_workspace(&workspace, "");
        let mut named = Vec::new();
        for (i, &name) in names.iter().enumerate() {
            for kind in [seat(i), seat(seats - 1 - i)].into_iter().filter_map(|k| all.get(k)) {
                kind.write(&workspace, "S", &name.to_string(), false);
                named.push((kind, name));
            }
        }
        let round_home = SiblingHome::fresh(root, &home, &format!("round-{round}"));
        let built = run_sibling_leap_build(&leap, &round_home, &elan, &workspace, "4", &format!("round {round}"));
        for (kind, name) in &named { kind.write_importer(&workspace, &name.to_string()); }
        let later = run_sibling_leap_build(&leap, &round_home, &elan, &workspace, "4", &format!("round {round} with new importers"));
        for (kind, name) in named {
            let messages = [("Def", &built), ("Use", &built), ("New", &later)]
                .map(|(module, build)| build.messages[&format!("S.{module}_{}", kind.name)].replace(name, "X"));
            assert_eq!(expected.entry(kind.name).or_insert_with(|| messages.clone()), &messages, "round {round}: messages of {}", kind.name);
        }
        std::fs::remove_dir_all(&workspace).unwrap();
    }
}

#[test]
fn pairs_of_a_name_are_isolated() {
    pairs_are_isolated([0, 23, 46].into_iter());
}

/// Every kind meets every other. For changes to how leap looks names up; the test above plays three rounds of it.
#[test]
#[ignore = "takes a quarter of an hour"]
fn all_pairs_of_a_name_are_isolated() {
    pairs_are_isolated(0..Declaring::together().len().next_multiple_of(2) - 1);
}

/// A program that loads modules by name gets each one's own declarations, also when it loads several that declare one name, and keeps them all.
#[test]
fn programs_load_modules_that_share_a_name() {
    let fixture = Project::temporary("name-clash-loader");
    let root = &fixture.0;
    let (leap, home, elan) = leap_install(root);
    // Those over Lean itself take a gigabyte of memory for each environment.
    let all: Vec<_> = Declaring::together().into_iter().filter(|kind| !kind.declaration.starts_with("import Lean")).collect();
    let workspace = root.join("loader");
    clash_workspace(&workspace, "");
    for kind in &all { kind.write(&workspace, "S", "X", false); }
    std::fs::write(workspace.join("Loader.lean"), include_str!("../fixtures/name_clash_loader.lean")).unwrap();
    run_sibling_leap_build(&leap, &home, &elan, &workspace, "4", "loader");
    let load = |kinds: &[Declaring]| {
        let mut command = Command::new(&leap);
        command.current_dir(&workspace).args(["env", "lean", "--run", "Loader.lean"]).args(kinds.iter().map(|kind| format!("S.Def_{}", kind.name)))
            .env("HOME", &home).env("ELAN_HOME", &elan).env("LAKE_NO_CACHE", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        let out = run_fixture_command(&mut command);
        let text = String::from_utf8(out.stdout).unwrap();
        assert!(out.status.success(), "{text}\n{}", String::from_utf8_lossy(&out.stderr));
        text
    };
    for kinds in all.chunks(8) {
        let alone: String = kinds.iter().map(|kind| load(std::slice::from_ref(kind))).collect();
        assert_eq!(load(kinds), alone);
    }
}

/// A module that imports two declarations of one name is built when both state the same proposition, as with stock (`subsumesInfo`), by the
/// elaborator and the kernel alike, and refused otherwise.
#[test]
fn imports_of_two_declarations_of_a_name() {
    // Whether each states `1 + 1 = 2`, and declares nothing unsafe.
    let kinds = [
        ("Rfl", "theorem X : 1 + 1 = 2 := rfl", true), ("Decide", "theorem X : 1 + 1 = 2 := by decide", true),
        ("Axiom", "axiom X : 1 + 1 = 2", true), ("Again", "axiom X : 1 + 1 = 2", true),
        ("Unsafe", "unsafe axiom X : 1 + 1 = 2", false), ("Other", "theorem X : 1 + 1 = 3 → True := fun _ => trivial", false),
        ("Data", "axiom X : Nat", false), ("DataAgain", "axiom X : Nat", false), ("Def", "def X : Nat := 1", false), ("Opaque", "opaque X : Nat", false),
    ];
    let fixture = Project::temporary("name-clash-imports");
    let root = &fixture.0;
    let (leap, home, elan) = leap_install(root);
    let workspace = root.join("imports");
    clash_workspace(&workspace, "");
    for (name, declaration, _) in kinds { std::fs::write(workspace.join(format!("S/{name}.lean")), format!("{declaration}\n")).unwrap(); }
    let pairs = || kinds.iter().flat_map(|a| kinds.iter().filter(move |b| b.0 != a.0).map(move |b| (a, b)));
    for (a, b) in pairs() {
        let text = format!("import S.{}\nimport S.{}\n#check X\ndef used : Nat := 1\n", a.0, b.0);
        std::fs::write(workspace.join(format!("S/{}Then{}.lean", a.0, b.0)), text).unwrap();
    }
    // A module above one that has met two of them: with nothing more, by two ways, and with a third declaration.
    std::fs::write(workspace.join("S/Above.lean"), "import S.RflThenDecide\n#check X\n").unwrap();
    std::fs::write(workspace.join("S/Backwards.lean"), "import S.Decide\nimport S.Rfl\n#check X\n").unwrap();
    std::fs::write(workspace.join("S/AboveBoth.lean"), "import S.RflThenDecide\nimport S.Backwards\n#check X\n").unwrap();
    let third = || kinds.iter().filter(|k| !["Rfl", "Decide"].contains(&k.0));
    for (name, ..) in third() { std::fs::write(workspace.join(format!("S/AboveAnd{name}.lean")), format!("import S.Above\nimport S.{name}\n#check X\n")).unwrap(); }
    // Two axioms of one statement that Lean's import can't tell to be a proposition.
    for (name, text) in [("AxiomA", "axiom X : ∀ (P : Prop), P → P"), ("AxiomB", "axiom X : ∀ (P : Prop), P → P"), ("Axioms", "import S.AxiomA\nimport S.AxiomB\n#check X")] {
        std::fs::write(workspace.join(format!("S/{name}.lean")), format!("{text}\n")).unwrap();
    }
    let mut command = Command::new(&leap);
    command.current_dir(&workspace).args(["build"]).env("HOME", &home).env("ELAN_HOME", &elan).env("LAKE_NO_CACHE", "1")
        .env("LEAP_CACHE_URL", "http://127.0.0.1:9").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH").env_remove("LEAP_BUILD_CACHE");
    let out = run_fixture_command(&mut command);
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert_eq!(out.status.code(), Some(1), "{text}");
    let lines: std::collections::HashSet<&str> = text.lines().collect();
    assert!(lines.contains("error: S.Axioms: import S.AxiomB failed, environment already contains 'X' from S.AxiomA"), "{text}");
    for module in ["S.Above", "S.AboveBoth"] { assert!(!text.contains(&format!("error: {module}:")) && !lines.contains(format!("- {module}").as_str()), "{module}:\n{text}"); }
    for (name, _, same) in third() {
        let refusal = format!("error: S.AboveAnd{name}: import S.{name} failed, environment already contains 'X' from S.Rfl");
        assert_eq!(lines.contains(refusal.as_str()), !same, "{name}:\n{text}");
        assert_eq!(lines.contains(format!("- S.AboveAnd{name}").as_str()), !same, "{name}:\n{text}");
    }
    for (a, b) in pairs() {
        let module = format!("S.{}Then{}", a.0, b.0);
        let refusal = format!("error: {module}: import S.{} failed, environment already contains 'X' from S.{}", b.0, a.0);
        let refused = !(a.2 && b.2);
        assert_eq!(lines.contains(refusal.as_str()), refused, "{module}:\n{text}");
        assert_eq!(lines.contains(format!("- {module}").as_str()), refused, "{module}:\n{text}");
    }
}

/// Declarations that a command takes back, by going back to its state before them, leave nothing behind for a later one of the same name:
/// it has the messages it has when the command doesn't declare them at all.
#[test]
fn declarations_that_are_taken_back_leave_nothing() {
    let fixture = Project::temporary("name-clashes-back");
    let root = &fixture.0;
    let (leap, home, elan) = leap_install(root);
    let all: Vec<_> = Declaring::all().into_iter().filter(|kind| kind.mark != "once").collect();
    let workspace = root.join("back");
    clash_workspace(&workspace, "");
    for (library, body) in [("Back", "do\n  let s ← get\n  for c in cs do Lean.Elab.Command.elabCommand c\n  set s\n"), ("Skip", "do\n  let s ← get\n  for _ in cs do pure ()\n  set s\n")] {
        std::fs::write(workspace.join(format!("S/{library}.lean")), format!("import Lean\nelab \"discard% \" cs:command* \" kept%\" : command => {body}")).unwrap();
        for kind in &all {
            let mut text = format!("import S.{library}\n");
            for other in all.iter().filter(|other| other.name != kind.name) {
                text.push_str(&format!("discard%\n{}kept%\n", other.declaration));
            }
            text.push_str(kind.declaration);
            text.push_str(kind.usage);
            std::fs::write(workspace.join(format!("S/{library}_{}.lean", kind.name)), text).unwrap();
        }
    }
    let built = run_sibling_leap_build(&leap, &home, &elan, &workspace, "4", "taken back");
    for kind in &all {
        let messages = |library: &str| built.messages[&format!("S.{library}_{}", kind.name)].replace(library, "");
        assert_eq!(messages("Back"), messages("Skip"), "{} after the others were taken back", kind.name);
    }
}

/// Repeated declarations in a dependency package (`lazy_deps.bin`'s `alike_repeated` path): identical theorems
/// across dependency `module` files succeed, while copies differing in type, level parameters, `all`, or
/// theorem-vs-unsafe-axiom, as well as a workspace clash on a listed dependency name, are refused.
#[test]
fn dependency_imports_of_two_declarations_of_a_name() {
    let fixture = Project::temporary("name-clash-dep-imports");
    let root = &fixture.0;
    let (leap, home, elan) = leap_install(root);
    let workspace = root.join("dep_imports");
    clash_workspace(&workspace, "\n[[require]]\nname = \"dependency\"\npath = \"dependency\"\n");
    std::fs::create_dir_all(workspace.join("dependency/D")).unwrap();
    std::fs::write(
        workspace.join("dependency/lakefile.toml"),
        "name = \"dependency\"\n\n[[lean_lib]]\nname = \"D\"\nglobs = [\"D.+\"]\n",
    )
    .unwrap();

    let dep_modules = [
        ("PrivA", "module\nprivate theorem samePriv : 1 + 1 = 2 := rfl\npublic theorem samePub : 1 + 1 = 2 := rfl\n"),
        ("PrivB", "module\nprivate theorem samePriv : 1 + 1 = 2 := by decide\npublic theorem samePub : 1 + 1 = 2 := by decide\n"),
        ("DiffTyA", "theorem diffTy : 1 + 1 = 2 := rfl\n"),
        ("DiffTyB", "theorem diffTy : 1 + 1 = 3 → True := fun _ => trivial\n"),
        ("DiffLpA", "universe u\ntheorem diffLp : PUnit.{u + 1} = PUnit.{u + 1} := rfl\n"),
        ("DiffLpB", "universe v\ntheorem diffLp : PUnit.{v + 1} = PUnit.{v + 1} := rfl\n"),
        ("DiffAllA", "import Lean\nopen Lean\nrun_meta do\n  addDecl (.thmDecl { name := `diffAll, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro, all := [`diffAll, `diffAll2] })\n"),
        ("DiffAllB", "theorem diffAll : True := trivial\n"),
        ("ThmAxA", "theorem thmAx : 1 + 1 = 2 := rfl\n"),
        ("ThmAxB", "axiom thmAx : 1 + 1 = 2\n"),
        ("ThmUnsafeA", "theorem thmUnsafe : 1 + 1 = 2 := rfl\n"),
        ("ThmUnsafeB", "unsafe axiom thmUnsafe : 1 + 1 = 2\n"),
    ];
    for (name, body) in dep_modules {
        std::fs::write(workspace.join(format!("dependency/D/{name}.lean")), body).unwrap();
    }

    let ws_modules = [
        ("UseAlike", "import D.PrivA\nimport D.PrivB\n#check samePub\n"),
        ("UseDiffTy", "import D.DiffTyA\nimport D.DiffTyB\n#check diffTy\n"),
        ("UseDiffLp", "import D.DiffLpA\nimport D.DiffLpB\n#check @diffLp\n"),
        ("UseDiffAll", "import D.DiffAllA\nimport D.DiffAllB\n#check diffAll\n"),
        ("UseThmAx", "import D.ThmAxA\nimport D.ThmAxB\n#check thmAx\n"),
        ("UseThmUnsafe", "import D.ThmUnsafeA\nimport D.ThmUnsafeB\n#check thmUnsafe\n"),
        ("WsClash", "theorem samePub : True := trivial\n"),
        ("UseWsClash", "import D.PrivA\nimport D.PrivB\nimport S.WsClash\n#check samePub\n"),
    ];
    for (name, body) in ws_modules {
        std::fs::write(workspace.join(format!("S/{name}.lean")), body).unwrap();
    }

    let mut command = Command::new(&leap);
    command
        .current_dir(&workspace)
        .args(["build"])
        .env("HOME", &home)
        .env("ELAN_HOME", &elan)
        .env("LAKE_NO_CACHE", "1")
        .env("LEAP_CACHE_URL", "http://127.0.0.1:9")
        .env_remove("LEAN_PATH")
        .env_remove("LEAP_LEAN_PATH")
        .env_remove("LEAP_BUILD_CACHE");
    let out = run_fixture_command(&mut command);
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert_eq!(out.status.code(), Some(1), "{text}");
    let lines: std::collections::HashSet<&str> = text.lines().collect();
    for ok in ["S.UseAlike", "S.UseThmAx", "S.WsClash"] {
        assert!(!text.contains(&format!("error: {ok}:")) && !lines.contains(format!("- {ok}").as_str()), "{ok}:\n{text}");
    }
    for (module, bad_imp, decl, first_imp) in [
        ("S.UseDiffTy", "D.DiffTyB", "diffTy", "D.DiffTyA"),
        ("S.UseDiffLp", "D.DiffLpB", "diffLp", "D.DiffLpA"),
        ("S.UseDiffAll", "D.DiffAllB", "diffAll", "D.DiffAllA"),
        ("S.UseThmUnsafe", "D.ThmUnsafeB", "thmUnsafe", "D.ThmUnsafeA"),
        ("S.UseWsClash", "S.WsClash", "samePub", "D.PrivA"),
    ] {
        let refusal = format!("error: {module}: import {bad_imp} failed, environment already contains '{decl}' from {first_imp}");
        assert!(lines.contains(refusal.as_str()), "missing {refusal}\n{text}");
        assert!(lines.contains(format!("- {module}").as_str()), "missing failure summary for {module}\n{text}");
    }
}
