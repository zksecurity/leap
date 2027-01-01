# Changelog

## Unreleased

## 4.37-0.20, 4.36-0.20

- A project that uses Mathlib needs about 1 GB less disk space, and each edit opens about 19,000 fewer files: documentation and compiler data that is rarely read is opened when it is first needed. Builds after an edit and files that import Mathlib are about 0.1 s faster (#1389).
- A package's `post_update` hook can build a program with Lake (`runBuild tool.fetch`), run it and start `lake` in the project, as with stock, in `lake update` and in the first command of a project without a manifest (#1464).
- `leap cache get` in a project that depends on Mathlib is about 1 s faster: 13.4 s instead of 14.5 s for a new project (#1408).
- Messages that show a whole command keep its doc comments. With Lean 4.37, `/-- text -/` was shown as `/---/`.
- `leap cache pack` ends with an error when another process changes a module's entry while its package is packed (#1369).
- A tactic that fails in a proof inside an exposed definition no longer ends the whole run when the definition is recursive: leap crashed there and printed none of the file's messages. In other definitions, leap prints the same messages as stock Lean, where some got an error about free variables in place of the kernel's (#1518, #1525).
- A file or script that runs with `leap env lean` or `leap lean` sees Lake's environment variables, such as `LEAN_PATH`, as with stock's `lake env lean` and `lake lean`: in its commands and in a script's `main`. Before, a script that looked for `.olean` files through them found none (#1108, #1399, #1412).
- A build takes about 8 MB less memory, as much as 0.17 had added: leap no longer keeps a second copy of the parser of declarations (#1454).
- A client that waits for a file's references gets its answer also when the last version it sent changed nothing (#1503).
- `lean` no longer finds Lean's own modules when the project's build directory has a folder of their name, such as `Lake`, before them on the search path. Stock's `lean` doesn't either (#1108).
- A file whose imports change while `leap build` runs no longer ends the build, and can no longer pass with imports that it doesn't have any more: it fails with a message that asks to run the build again, and the other modules are built (#1486).
- `leap build` builds the libraries and programs of the project that a library or a program `needs`, as `lake build` does. Before, a program that imports such modules at run time, such as Strata's test driver `StrataTestMain`, failed to build (#1531).
- `lean --setup` takes the imports and `isModule` of the setup file for parsing and elaborating too, as stock's `lean` does. Before, a file that names an import which the setup file leaves out ended with a panic.
- `leap env lean FILE` and `leap lean FILE` no longer build modules of dependencies that the file doesn't import, when the leap cache doesn't have them. In Clean, which uses two packages that the cache lacks, a first file over parts of Mathlib takes 10.6 s instead of 21.4 s. `leap lean FILE` also runs no more jobs of libraries that the file doesn't import, such as those that a library `needs` (#1403).
- `leap env lean --run` runs a script again when a module below its imports has got another build that its imports don't see the difference of, as after an edit of a proof in a file with the module system. Before, it said that the object file of an import does not exist, and another `leap build` didn't help. When the imports have to be built again, the error now says that and names `leap build` (#1312).
- A command written in Lean can take a theorem or a `partial_fixpoint` definition back and declare its name again. Before, leap could still treat the new declaration as holding by `rfl` or as irreducible, and refuse valid code (#1482).
- **leap loads a library's `plugins`,** as `lake build` does: linters, attributes and options of a plugin work in the library's modules, in `leap build`, in `leap lean FILE` and in the editor, and a changed plugin rebuilds the library. Until now leap ignored plugins. **A build that passed with leap can fail now, with the lint errors that `lake build` reports too**, for example in ArkLib. A plugin has to be a Lean library or module of the workspace (`Lib:shared`, `+Module:dynlib`); for any other, leap prints a warning and builds the library without it (#1260).
- Builds after an edit in a project with many modules are about 0.1–0.2 s faster: while the edited modules are built, leap already loads the modules that the project's root imports. A small edit in Strata takes 0.99 s instead of 1.17 s, in CompPoly 0.67 s instead of 0.78 s.
- After an edit in the middle of a long file, the editor shows the edited theorem's result at once: after 0.04 s instead of 0.45 s in the median of edits in two Strata files of 7,000 and 9,800 lines. Before, leap first cleared away the results of everything below it (#1123).
- `leap build` after an undone edit, or after going back to another branch, no longer writes a new image of the project's modules each time. In Strata, undoing an edit of one module took 4.1 s and now takes 2.3 s. The image is written when two builds in a row need the same one.
- Several quick edits no longer leave false errors in the editor, such as a definition further up that is suddenly unknown, or hide the error of the line just edited (#1494).
- `leap export` needs less than half the memory and is twice as fast: an export of all of ArkLib takes 6.2 GB and 1:25 minutes instead of 14.4 GB and 2:54 (#1429).
- "Find references", "rename", symbol search and the call hierarchy also cover files that are not open in the editor: `leap build` records the references of each module, and the language server reads them. In ArkLib, with 12,367 modules, the server then uses 0.6 GB where stock's uses 2.9 GB, and it knows the references as soon as the file is checked, where stock needs 19 s more. A full build takes about 1% longer for it (32.7 s instead of 32.4 s in Clean, 111.3 s instead of 109.9 s in Strata), a rebuild after an edit as long as before. The format of built modules changes, so the first build after the update downloads or builds them once more (#686).
- The `.oleap` files are 20 to 25 % smaller, because the terms in them take less space: Strata's own modules need 1.0 GB instead of 1.34 GB, Clean's 219 MB instead of 288 MB, Mathlib's 4.5 GB instead of 5.9 GB. The first build with this version makes or downloads every module again.
- Typing near the end of a long file no longer waits for work on the whole file. In a Strata file of 9,800 lines, an edit soon after another one took about 0.3 s and now takes 0.04 s (#1123).
- A second checkout of a project no longer keeps the old text of an `include_str` whose absolute path leads into the first checkout, after that file has changed (#1542).
- `leap setup-file` works right after a change that a file's imports don't see, such as one of a private definition. Before, it ended with "missing built artifact for import" in projects that use Lean's module system (#1422).
- `leap build` in a project with many cached modules reads far less when their files are not in memory: 21,800 modules from the cache on a slow disk take 238 s instead of 464 s. It no longer reads every source a second time and no longer opens every artifact to look a module up (`--no-olean`) and to write the project's set. These phases also show how far they are when they take long (#1441, #1442).
- With a git rule that rewrites the URLs of dependencies (`url.<base>.insteadOf`), leap no longer sets the same URLs again and resolves the workspace anew in every command. In a project with one dependency, a `leap build` with nothing to do started 11 git processes and now starts 1 (#1519).
- Functions and projections in the patterns of a `match` have info as in stock Lean: hovers and go to definition find them, and Mathlib's linters see them (#1243).
- After an edit, names that macros make are numbered as when the file is opened anew, also below a command with the same text as another one (#1123).
- An error is shown while a slow command further down still runs. The editor shows it as soon as its own command is done, where it could wait for the next one's end. When a module's build goes on for more than 5 s after an error, `leap build` prints the error before the module is done, up to three errors for each unfinished module. An interrupted build prints those it had found, and keeps them in its log (#1561).
- Proofs in which a tactic tries many steps that fail, as `linarith` does over a type without some of the instances it looks for, are faster: leap no longer builds the whole state of the proof again for every error message that nobody reads (#1273).
- The first hover in a file is faster: in a file with a `module` header that imports Mathlib, 0.02 s instead of 0.24 s, and right after `leap cache get` 0.1 s instead of 26 s. Before, the first hover or "go to definition" there, and in some files without the header, read the documentation or positions of every module that the file imports, and downloaded what was missing for it.
- Under a memory limit, as in a container, on CI or in a systemd slice, `leap build` estimates better how many lanes fit. Before, it counted file cache that the system can take back as used memory, and could build one module at a time to the end (#1500).
- `omega`, `assumption` and other steps that compare a term plus a number of 2^64 or more with a smaller number no longer stop with `maximum recursion depth has been reached` ([#1636](https://github.com/zksecurity/leap/issues/1636)).
- Patterns, `cases`, `contradiction` and `split` take natural number, integer, `Fin` and `BitVec` literals of 2^64 or more ([#1636](https://github.com/zksecurity/leap/issues/1636)).
- **leap compares what it lists with what the kernel checked.** `#print axioms` and every importing file go by a module's list of declarations. When leap stores a module, each declaration in that list must now be the one the kernel recorded: its kind, type and value, and for a theorem's proof the kernel's fingerprint of it. If one differs, the build ends with an error. This is for mistakes in leap such as #983; what the kernel accepts stays the same. A full build does 0.2–0.4% more work. leap builds the modules in its cache again once, since their format has changed (#989).
- **Native executables on Linux compile directly through LLVM** instead of going through C: `leap build` compiles `lean_exe` targets straight from leap's built modules, including programs whose dependencies came prebuilt from the cache (such as Cedar over Batteries, or programs over Mathlib) and programs with C files or `@[extern c inline]` declarations. Before, programs over cached dependencies fell back to the launcher (#1379, #1546).
  - Lake's `moreLeancArgs` and `weakLeancArgs` (`-O`, `-march`/`-mcpu`, `-g`, `-fno-omit-frame-pointer`, and `-I`/`-D`/`-U` for inline C shims) keep their effect; flags that do not apply to Lean modules print a warning instead of being ignored silently (#1546).
  - Rebuilding a program after an edit is faster: editing a proof skips recompiling and relinking that module. In Strata, rebuilding `StrataToCBMC` takes 2.2 s after a theorem edit (3.3 s with stock Lean) and 8.9 s after a definition edit (9.5 s with stock Lean) (#1546).
  - Compiled programs avoid reference-count traffic across module boundaries for functions that only inspect their arguments: Cedar policy authorization runs in 1.2 s instead of 2.9 s with stock Lean (2.4× faster) (#1487).
- Errors in the bodies of `elab`, `macro`, `macro_rules` and `elab_rules` commands are stock Lean's: the full message at its place. Before, leap could say only `elaboration: Application type mismatch` at the start of the command, or add an error such as `the value has metavariables left` (#1460).
- A definition that the kernel refuses because an elaborator returned a wrong term always ends with the kernel's error, as in stock Lean, also a structure field's default value and a mutual `unsafe` block. Before, leap could stay silent or crash (#1460).
- `leap export` exports every module of the last `leap build`. Before, it said `unknown module` for one that the build took from the cache over another build of an import, and `leap build` didn't help (#1530).
- `leanchecker --fresh` and `leap check` hold each module to its own imports: they refuse a module whose constants use one that it doesn't import, and a proof that rests on itself, also when another module proves the same theorem. Only a changed `.olean` file can have these; no build makes them (#1543).
- **Right after `leap cache get` in a project that uses Mathlib, the first completion in the editor and the first `exact?` no longer wait for downloads:** an estimated 0.1 s instead of 79 s, and 5 s instead of 85 s. Both ask every module for the names that completion leaves out, and for that leap downloaded the rest of about 1,000 modules. The names now come with the first download, and what is still downloaded later takes less time (#1560).
- An `.oleap` file names its direct imports and one hash over everything below them, instead of listing every module it is built over. Mathlib's files take about 0.9 GB less, Clean's 34 MB, CompPoly's 65 MB.
- A `syntax` that uses a scoped parser of another module could be exported without that parser's tokens, and a file importing the syntax then failed with `expected token`. Such a module could also be rebuilt with a different result from the same source ([#1611](https://github.com/zksecurity/leap/issues/1611)).
- A hand-written parser combinator with a parser function of its own no longer loses the symbols of the parsers it is applied to ([#1619](https://github.com/zksecurity/leap/issues/1619)).
- Tactic proofs with many nested goals no longer time out at a `maxHeartbeats` that stock Lean stays within, and are faster: `instantiateMVars` could instantiate the same proof hundreds of times in one call. In a file with 154 generated theorems, the largest took 72.4 million heartbeats and takes 4.6 million, less than in stock Lean (#1593).
- **Builds from source do less work per module.** What every module of a build needs of all its modules is computed once instead of once per module, and the references for the editor (`.ilean`) are collected with less copying.
- The info of a `match` has stock Lean's types, elaborators and positions, also in an `example`, where linters could not infer the type of a `match`. The types in info trees no longer show universe levels as unsolved that are solved, and parentheses, `·` functions and `nomatch` are recorded as the macros that they are (#1439).
- Lean code finds the position of a structural recursion's argument (`getStructuralRecArgPos?`), and so Lean's own `isDefEq` no longer takes `f 0 y` for `y` when `f` recurses on `y` (#1511).
- `simp` unfolds a function whose `match` has a natural number literal, a pattern such as `n + 2` and a catch-all, instead of ``failed to generate equality theorems for `match` expression`` ([#1640](https://github.com/zksecurity/leap/issues/1640)).
- The sort that a type mismatch names for an instance's output is stock Lean's, also in its universe levels (`max (u + 1) (v + 1)`, not `(max u v) + 1`). A `#guard_msgs` test of cslib failed on this (#1553).
- Terms with nested matches or subtractions, such as `n - 10 - 1 - 3 - 3 - 10 - 1 - 3 - 3 - 2`, are compared without doing the work twice for each level while instances in them are still to be found. Before, that timed out at `whnf` where stock Lean takes a second ([#1655](https://github.com/zksecurity/leap/issues/1655)).
- `open … in` before a tactic no longer stops the build of a module with "index out of bounds" when that tactic runs inside one written in Lean, for example in a step of `calc` (#1675).
- The language server's messages are those of the text as it is, also when a line is typed in pieces. Before, errors of the unfinished line could stay after it was completed, for example "unsolved goals" after `dsimp o` had become `dsimp only at h`, or errors of the completed line could be missing (#1643).
- **4.37 only**: leap now accepts declarations it used to reject when checking them required reducing a recursor such as `Iff.rec` or `PUnit.rec` on a variable or opaque proof of a structure whose fields are all proofs (#1166).
- A crash of the editor's server is fixed ("a Lean task runs after the realization it works for ended"). It could happen when a tactic had started a Lean task that sleeps or waits for something, as `IO.asTask` can, and an earlier command's linters ran before the task did (#1620).
- When the download of a module's missing part breaks off or stalls, leap makes it again, up to twice. Before, the build ended with an error.
- `rename (_ < _) => h` no longer fails with "typeclass instance problem is stuck" at the end of the proof ([#1653](https://github.com/zksecurity/leap/issues/1653)).
- `decide +kernel` reports the kernel's error, which `first` and `fail_if_success` catch, also when the elaborator reaches `maxRecDepth` while it looks for a better explanation. `constructor`, `contradiction` and `injection` report that limit as stock Lean does ([#1654](https://github.com/zksecurity/leap/issues/1654)).
- A `variable` whose type is a local notation or macro for an earlier section variable, such as `variable {A : Bi}` after `local notation "Bi" => List F`, no longer fails with ``Unknown constant `F✝` `` ([#1632](https://github.com/zksecurity/leap/issues/1632)).
- An `axiom` or inductive type over a section variable with a default, such as `variable (h : a = a := by simp)`, keeps the default in its type, as in stock.
- A proof's result does not depend on when leap drops old versions of the metavariable context. Before, a long run of tactics could fail with a goal that had lost what was already known about it (#1600).

## 4.37-0.19, 4.36-0.19

- **`IO.getRandomBytes` returns random bytes.** In all releases until now, it returned the same bytes in every call and every run where leap itself runs the code. **If you made keys, tokens or other secrets with `lean --run`, a script of the lakefile, `#eval` or a program that got a launcher (before 0.16, any program) under leap, replace them:** see [#1552](https://github.com/zksecurity/leap/issues/1552). Programs that leap compiles to native code were fine. `IO.rand` starts from a new seed in each run of a program, and still repeats where leap elaborates a file.
- `IO.monoNanosNow` and `IO.monoMsNow` read the system's clock where leap runs the code, instead of counting from their first call, and `IO.getTID` returns the thread's id instead of 0 (#1552).
- Modules that use `deriving` or commands inside `@[expose] public section` no longer emit unscoped auxiliary names such as `_proof_4` that collide when both modules are imported, as in cslib (#1551).
- A goal about a variable that is declared again as a `let` finds the instances of the value it has there, as in stock Lean (#1534).

## 4.37-0.18, 4.36-0.18

- The first command in a new Mathlib project without a `lake-manifest.json` works. Since 0.16, `leap cache get`, `leap build` and `lake update` ended there with "failed to execute" or an error of `lean`'s options: Mathlib's update hook built its own cache tool, which leap's users don't need. leap now leaves the hook out unless you set `MATHLIB_NO_CACHE_ON_UPDATE` yourself (#1464).
- A program that leap runs and that imports modules at run time no longer stops now and then with "refusing to import uncommitted kernel section" (#1446).
- Building Mathlib itself takes no more memory at the peak than with 0.16. With 0.17 it took about 5% more (#1454).

## 4.37-0.17, 4.36-0.17

- After an edit, `leap build` no longer loads the whole project into the kernel for a root file that only imports. The kernel checks such a file when something first needs it: a file that imports it, or an executable. That first use takes longer. Imports that clash still fail in the build itself (#987).
- A module stays built whenever Lake would keep it, in the same checkout and, as with Lake's artifact cache, between checkouts. Before, projects that use Mathlib's linters rebuilt every module that their root file imports when a file was added to the root: Mathlib's header linter reads that file in each module. Now only the new file and the root build (#547).
- leap still notices more than Lake: it rebuilds a module when a file that one of its commands read has changed, such as a file of `include_str`. It no longer notices, as Lake doesn't, a change of a file that only a linter read, of a listed directory, of the environment or of the checkout's path. A module's messages can then be those of an earlier build or of another checkout. `leap lean FILE` always checks for these, and `leap clean` makes the next build build all of the project's own modules again (#547).
- A changed input of a library's `needs`, `extraDepTargets` or native `dynlibs` rebuilds the library's modules, and so does a change of `moreLeanArgs`, as in Lake. Before, leap missed such a change when no module read the file (#547).
- The kernel can check proofs with long chains of `let` bindings that used to exhaust memory by checking the same subterms over and over (#827).
- The kernel can compare deeply nested applications of the same definition that used to hit the heartbeat limit in leap and pass in stock Lean (#1021).
- When running a program through leap (`leap exe`, a launcher executable, or `lean --run`) in a terminal falls back to a long one-time dependency kernel replay, leap prints a short notice on stderr after two seconds instead of waiting silently (#1249).
- A project of many thousands of modules builds within Linux's usual limit on the memory mappings of a process (`vm.max_map_count`), also with `LEAP_NO_REGION_PACK`. When leap cannot map a file or open a built module because of a limit of the system, on mappings, open files or memory, the build ends with an error that says what to do, and nothing is deleted from the cache (#1277).
- `leap cache get` in a project that depends on Mathlib uses less time and memory: it no longer resolves each dependency on its own (#1330).
- An executable no longer takes the native libraries of another package that has a module named like the executable's root, such as `Main` (#1344).
- `leap cache get` refuses a downloaded package in which the entry of one module names the build of another (#1332).
- leap works in a sandbox that has a PID namespace of its own but still the outer `/proc`, as some sandboxes for agents do. Before, builds, `leap lean` and the editor's server aborted there at their start with "threads besides the main one when updating environment variables" (#1376).
- Several leap processes in sandboxes that share `~/.cache/leap` can start at the same time. Before, two that each had a PID namespace of their own could take the same name for a temporary cache file, and both builds ended with "save dependency view: File exists" or "No such file or directory" (#1377).
- leap no longer rejects some proofs by reflexivity that Lean accepts. Before, it could hit the recursion depth or the heartbeat limit on them, even when both sides subtracted the same number. An example that subtracts 107,100 on both sides now checks, with both limits as they were (#1322).
- A `leap` that is started inside another one, such as under `lake env`, no longer waits forever for the other's lock in a sandbox that removes leap's environment variables or restricts `/proc/PID/fdinfo` (#1323, #1381).
- Pretty-printing terms and syntax is faster, also inside `open … in`: a file that does little else builds in 4.1 s instead of 9.6 s (#1283, #1315, #1357).
- `bv_decide` is as fast as in stock Lean on problems that need a large SAT certificate: two such files take 11.6 s and 6.9 s with Lean 4.37, the same as with stock. With 0.16 they took about 40% longer than stock, measured with Lean 4.36. The certificate is still checked by Lean's own proved checker (#1352, #1384).
- Builds no longer need named (abstract) Unix sockets, which some sandboxes forbid: leap's processes talk to each other through inherited pipes and socket pairs (#1303).

## 4.37-0.16, 4.36-0.16

- **Native executables.** `leap build` compiles and links `lean_exe` targets to native programs, at the path where Lake puts them. Until now it wrote a launcher that ran the program through leap. Programs in pure Lean need no system C compiler: the first build of an executable downloads a kit of about 125 MB with the compiler and libraries of stock Lean's toolchain. Workspaces with several executables compile each library module once. A program still gets a launcher, and the build says why, when it loads modules or shared libraries while it runs, or when it imports dependencies that came prebuilt from a cache, such as Mathlib (#770, #863, #1082, #1086, #1112, #1143, #1252).
- A program that gets a launcher starts faster the first time when its dependencies come from the cache: with a part of Mathlib, 0.3 s instead of 5 s. In a workspace that has built other targets over the same dependencies, the first start can still take longer (#1249, #1259).
- **4.37 only**: Lean 4.37.1 works beside 4.37.0. One leap release serves both, and a project gets the version its `lean-toolchain` names, with binary caches for each (#765).
- Builds after an edit are faster than with 0.15 (Lean 4.37, 8 cores):
  - An edit in the middle of a project takes about 12% less time: 14.8 s instead of 16.8 s in Clean, and 11.8 s instead of 13.5 s in Strata. Stock Lean needs 32.3 s and 14.9 s.
  - The first two edits after a full build together take 8.1 s instead of 12.3 s in Strata, and 3.9 s instead of 8.2 s in Clean.
  - A rebuild whose files are no longer in memory, as after a restart, reads them from the disk in larger blocks: 2.0 s instead of 4.6 s in Strata, and 2.7 s instead of 5.9 s in Clean (#684, #760).
- Downloads are smaller. The x86-64 release is about 750 MB with Lean 4.37 and 700 MB with Lean 4.36, instead of 1.1 GB, and takes 3.4 GB on disk instead of 3.9: archives are compressed with zstd, and debug information is a separate file. No system zstd is needed. `install.sh` and `leap update` of older versions work with the new archives (#999, #1047).
- `leap cache get` leaves a project's dependencies ready to use: the first file that imports Mathlib takes 1.7 s instead of 4.9 s, where stock Lean needs 2.0 s (#1136). `lean FILE` is as quick for a file inside Mathlib, or one that needs only a part of the dependencies: 1 to 2 s instead of 4 to 7 s (#1183). A download that breaks off goes on where it stopped (#1079).
- A workspace's pinned Git dependencies are fetched up to four at a time (#663).
- Two installers or updates at the same time no longer get in each other's way, and a full or read-only cache is noticed before the default version changes (#676).
- `leap env lean FILE`, with or without `--run`, does what stock's `lean` does with the file:
  - It uses the builds of the imports that stock's `lean` would use, also those of a library that only Lake has built or whose source is gone (#886, #920).
  - It reports an import that is not built as an error, instead of building it, and runs no job of the project: no target, nothing that a library `needs`, no build of C code. `leap build` builds the workspace, and `leap lean FILE` builds the file's imports and then checks it (#775, #850).
  - It prints the messages that stock prints, in the same order and without a build's progress lines (#775).
  - Files of any name can be checked and run, such as `Init.lean`, `x-y.lean` or a library's root file, which crashed before (#762).
  - Programs started through leap read and write the caller's input and output (#1072).
- The command line is closer to stock's: `lean --githash`, `lake env`, the limit on errors per file (`maxErrors`), the compile command that Lake prints when a module fails, the `lean` command of each module in verbose builds, and a warning on each build when a Git dependency has local changes (#737, #895, #954, #1026, #1195).
- The editor answers while a file is still being checked: hovers, goals, completion, code actions, inlay hints and semantic highlighting no longer wait for the end of the file (#678, #689, #935, #966). "Find references" and "rename" work across files that are not open, and find constructors in patterns, classes after `deriving`, and names in `open` commands and quotations. Before, a rename could leave some of them behind (#694, #695, #785, #1240). Inlay hints show the implicit arguments that Lean adds to a declaration (#949). A missing import, or imports in a circle, give Lake's messages (#798, #841, #860). Files that open at the same time no longer fail with "the dependency set changed while the file opened" (#1141), and when the editor's process for a file cannot start, its requests get the error instead of no answer (#1216). `lean --server` finds the imports of files outside a project through `LEAN_PATH` (#1066).
- Modules that Lake has already built are taken from the build directory that a project or package configures (`buildDir`, `leanLibDir`). Before, leap looked only in `.lake/build` and built the others again from source (#1230).
- Less work in builds:
  - A module's precompiled library is reused when only proofs changed (#754), and large native libraries are not checked again in every build: in Veil, a build with nothing to do takes 0.03 s instead of 1.6 s (#721). Building in turn from an editor, a terminal and an agent no longer repeats these checks (#825).
  - `bv_decide` reads and writes solver certificates natively (#1073), and large proofs need less memory on their way to the kernel and into the cache (#1076, #1132).
  - The first build of a `lakefile.lean` project with custom targets no longer runs the project's Lake configuration several times (#1122).
  - The kernel shares the types of theorems that several modules declare alike (#993).
- `bv_decide` uses the version of CaDiCaL that stock Lean ships: 3.0.1 with Lean 4.37 (#1070).
- Crashes and lost builds that are fixed:
  - A cached file or a kernel image that is cut short or damaged is repaired or built from source (#653, #927).
  - A module whose own long kernel check panics, as when the kernel reaches a size limit of its own, fails at once with the declaration's name and the reason. It is no longer checked a second time from the start. When a kernel process ends in any other way, its modules still build again once, and the terminal says so and names the check that was running (#838, #884, #931, #1035).
  - Two leap processes that prepare the same dependencies at once no longer end with "prepare dependency snapshot: … No such file or directory" (#1148).
  - Programs that run compiled code in several tasks at once no longer crash (#667).
  - An import of a package that the workspace no longer has is Lean's error (#934), and so is an `importModules` call whose modules declare the same name (#1127).
- `leap build` names a declaration that the kernel has been checking for over a minute, with the time and the kernel's memory. An interrupted build keeps its log in `.lake/leap/build.log`, with the checks that were running (#931).
- leap's processes check which process they are connected to before they use the kernel (#1180).
- Temporary directories are always newly created and only accessible to their owner (#1255).
- Compatibility fixes, each to stock Lean's behaviour:
  - Generated names, macro scopes and the names in compiled code are those of stock Lean, so that code from leap links with stock's (#817, #912, #925).
  - Elaborators that a project registers for the end of the file run (#1039). `@[expose]` and `@[no_expose]` are accepted on `syntax`, `notation`, `macro` and `elab` commands (#1158, #1201).
  - What an elaborator written in Lean sees of the current state is complete: pending instance problems, aliased local variables, the open section, and the definitions of a command it runs (#947, #962, #971, #1182, #1193). Elaborators and macros for identifiers and other single tokens run, as in Iris (#1179), and `evalConst` calls a function of the running command with the right arguments (#1025).
  - A deriving handler that fails ends its command (#750), and `attribute [-instance]` also holds for metaprograms and reports a declaration that is no instance (#851). What a linter opens or closes ends with the linter (#1029).
  - `Lean.importModules` gives the same result whatever was built before, and has the constants of its own imports where other modules declare the same names (#650, #977, #1117).
  - Kernel errors name variables as in the source (#745, #790).
  - **4.37 only**: `IO.Process.spawn` throws when the program or its working directory does not exist (#738).
  - `Lean.versionString`, `Lean.toolchain` and `Lean.version.isRelease` say what stock's release says (#1247).
  - A name that a tactic declared before it failed can be declared again (#979), and a background task that ends leaves a later definition's helpers alone (#1011).
  - `match` and `if` in proofs report every failed branch, each at its place (#917). A missing `extern` function gets Lean's message (#899). Each proof records the modules it uses, as stock's `.olean` files do (#1153).
  - Slice notation applies only where it is imported (#795), and custom tactics and `conv` steps take precedence over the built-in ones where a project defines them (#803, #889).
  - A module is built again when a module that it imported while it was being checked changes (#1038).
- Releases include `leantar`, as stock Lean's toolchain does, so that Mathlib's `lake exe cache get` works with leap. Before, it ended with "leantar not found in Lean sysroot" (#1052, #1228).
- Releases include the license texts of all software they contain: `LICENSE`, `NOTICE`, stock Lean's `LICENSES`, and `third-party/`. The kits for native executables have theirs too, and `leap-kit-sources-TAG-PLATFORM.tar` has the source code of their GNU libraries.

## 4.37-0.15, 4.36-0.15

**Soundness fix.** leap could accept a definition whose body doesn't match its type. This happened when a metaprogram declared a normal definition as part of a group of `partial` definitions: the kernel then didn't check its body, but `#print axioms` and the environment still listed it as safe. So a `def S : False` could be accepted. We found no way to use such a definition in a theorem or another safe definition, because the kernel refuses that. All versions from 0.6 to 0.14 are affected. leap 0.15 rebuilds everything that older versions stored.

- **4.36 only**: Source builds scale up to sixteen module lanes when memory headroom allows (#419): all of Mathlib from source takes about 440 s on 16 cores instead of 844 s, and its peak memory rises from 1.9 to 2.9 GiB. Elaboration, type inference and incremental builds also do less work (#371, #375, #380, #400, #431), as in 4.37-0.14.
- Releases for Linux on aarch64, beside x86-64: `install.sh`, `leap update` and `leap cache get` work the same on both, with binary caches of their own. Their builds are added to this release a few hours after the x86-64 ones. Kernels with 4, 16 and 64 KiB pages work (#487, #598).
- Sibling modules, which do not import each other, can declare parsers, syntax categories, functions, `@[export]` symbols and precompiled code of the same name: each module gets the ones it imports, whatever the build order and the number of lanes (#542, #568, #634).
- A cached artifact that cannot be used (cut short, changed, or refused by the kernel, as when the cache's files are links to elsewhere) no longer ends the build with a panic: leap removes it from the cache and builds that module from source (#608).
- A cache folder that leap cannot write is reported as one plain error that names the folder and what to do (#531).
- **4.37 only**: `leap cache get` for Mathlib brings every module of it, so that its prepared snapshot is used: with 4.37-0.14 two modules were missing, and a first build made the snapshot itself, which takes minutes (#563, #580).
- On Clean and Strata, a rebuild after an edit is about 10 to 20% faster than with 0.14, at about the same memory; with Lean 4.37 a cold build is also 10 to 13% faster. Builds after an edit do less work:
  - Modules taken from the user's cache are recorded in one file, and their artifacts are read where they are (#624).
  - A changed proof has fewer cached modules checked again, also below an `import all` (#592), and the editor's dependency builds keep the kernel sections of modules whose imports did not change for the kernel (#574).
  - The kernel image of a workspace is written also after short builds, and is used when a few leaf modules are missing from it (#533, #536, #541, #544). The kernel gets the unexposed definitions of consecutive modules in one request (#562).
  - Startup loads the dependency set's data and tables on first use (#430, #433, #452, #456, #461, #471).
- `solve_by_elim`, `apply_assumption`, `apply_rules`, `fun_induction`, `fun_cases`, the transparency wrappers such as `with_unfolding_all`, and the common forms of `@[grind]` and `@[grind inj]` run natively (#467, #470, #490, #502).
- Compatibility fixes, each to stock Lean's behaviour:
  - **4.36 only**: `AlphaShareCommon` hashes and matches the type of a `let` (#434), and `instantiateMVars` shares subterms across scopes as Lean does (#388, #411).
  - What a metaprogram changes in the environment (instances, simp lemmas and erasures, reducibility, unification hints) holds for the `Meta` and `simp` functions it calls in the same command (#523).
  - The instance answers that a proof found end with it, so that a later declaration gets its own binder names, and kept answers are dropped with every change they depend on (#575, #617).
  - A linter sees the assigned goal of a tactic that was focused on a part of it, instead of an unresolved metavariable (#639).
  - `open _root_ renaming` works in an imported module's records (#553).
  - Realized declarations get macro scopes of their own, and their compiled code and attributes come back with them when a later command asks for them again (#504, #505).
  - A module of a parallel build keeps the messages of its constants (`dbg_trace`, `panic!`) (#527), and a declaration's heartbeats no longer depend on the lane that built it (#519).
  - Matcher equations are simplified as stock Lean does where its `if` step leaves the goal unchanged (#488).
- `status.jsonl` reports modules built over a dependency's stock `.olean` files (`onStandIns`) also for cached and incremental builds (#551).
- The kernel compares deep applications faster when their arguments differ only where the definition does not use them, and compares functions by eta without inferring their types first, as Lean's kernel does (#191, #484, #550).

## 4.37-0.14, 4.36-0.14

- **4.37 only**: Support for Lean 4.37.0: elaborator, meta layer, runtime, verified kernel (including Lean 4.37 partial-application structure eta), Mathlib, and binary caches.
- A first build from `leap cache get` is faster for Mathlib (about 0.55 s with Lean 4.36), which removes 4.36-0.13's first-build slowdown: the dependency snapshot ships with both its module visibility cache and its parser import plan, rebuilt automatically if incomplete.
- `leap cache get` downloads 89 MB less for Mathlib: a dependency set's kernel image travels without the parts it shares with the release's own toolchain image, its fixed-width tables byte-transposed, and is rebuilt and checked on arrival.
- Warm single-file edits and targeted incremental `leap build` runs in large workspaces finish faster and use less memory by compiling imported `Lean.ParserDescr` entries lazily on first use, certifying initial scoped-import states, and deferring unopened scoped parser tables (#391), sharing imported reducibility indices across cached module views (#396), and trimming startup, cache-prefix, dependency-snapshot, and elaboration overhead (#327, #341, #357, #363).
- **4.37 only**: Source builds scale up to sixteen module lanes when memory headroom allows (#419). Mathlib from source on 16 cores takes 460 s instead of 839 s with 4.36-0.14, and its peak memory is 3,162 MiB instead of 1,996 MiB. On 8 cores the peak is unchanged at about 2,000 MiB.
- **4.37 only**: Source builds use less kernel-worker memory (#241), with faster elaboration, type inference, and incremental builds (#371, #375, #380, #400, #431).
- Out-of-bounds `Array.set!`, `Array.get!Internal`, and `Array.get!InternalBorrowed` in interpreted code (such as `#eval`) report `Error: index out of bounds` to stderr like stock Lean instead of returning silently, while `Array.setIfInBounds` stays silent.
- Compatibility fixes matching stock Lean: `instantiateMVars` compression write-back, pass-1 delayed-assignment handling, and non-external subterm pointer identity (#370, #378, #387, #388); native simproc `MData` handling and `Lean.Internal.coeM` `resultIsOutParamSupport` gating (#384, #385); `extraModUses` ordering (#376, #383); shadowed-declaration restoration between stock `.olean` conversions (#331); and stdio flushing on fast worker exit (#329).
- **4.37 only**: Further compatibility fixes: `AlphaShareCommon` `LetE.type_` hashing/matching (#434), `instantiateMVars` cross-scope sharing (#411), realized-constant async kernel-check marker propagation (#399), command recovery (#417), and local unification hint and scoped instance cache scoping (#557, #579).

## 4.36-0.13

- `leap cache get --baseline=ID` takes a workspace's dependencies as the published producer ID (the nightly build of main) built them, of the same Lean core and artifact format, as the workspace's dependency set, which builds then use as it is: for comparing binaries over the same dependencies. `leap cache build-baseline` and `leap cache pack-baseline DIR` make a baseline of a workspace.
- What a top package's build derived from its dependency set travels as a pack of the kernel image and one of the snapshot, without the startup caches, and enters a user's cache only for the dependency set the user's own workspace makes of the package's modules, from their sources and the artifacts it took under its own keys, and only when it loads over that set: a kernel image made over it serves a workspace of part of the set only when that workspace imports one of the package's modules.
- On a full disk, `bundle-programs` and dependency-set writes report the failed path and clean up incomplete copies and temporary sets (#232).
- A warm incremental build no longer aborts with `refusing to import uncommitted kernel section` when the kernel process is restarted after elaboration has begun (#242).
- Large incremental builds restore cached modules faster (eliminating repeated `.oleap` verification, redundant kernel freezes, and quadratic visibility/instance scans) and report throttled progress during long restore and dependency-kernel replay phases (#229).
- Incremental builds after a leaf edit in a large workspace start and finish faster (#265).
- Single-file and targeted incremental builds start faster with less fixed overhead across CLI planning, startup prefetch, and module setup (#275).
- Incremental builds cut CLI planning, cache-prefix lookup, and workspace dependency-set update overhead on large workspaces (#285).
- Builds and the language server load dependency snapshots faster using flat binary visibility and module-data caches and lighter single-target view setup (#291).
- Incremental builds cut startup CPU overhead across dependency-set index loading, import image construction, and one-shot module initializers (#299).
- Warm incremental builds skip redundant background startup prefetch reads when files are already resident in the page cache and reduce elaboration overlay and immutability-walk overhead (#305).
- Incremental builds speed up CLI cache lookups with a flat binary file-stamp cache, settled source-digest caching, and typed index reads (#312).
- Incremental builds cut CLI manifest hashing/hex-decoding overhead and startup image-entry, prepared-cache, and native-range lookup overhead (#322).
- Known issue: a first Mathlib build after `leap cache get` takes about 0.6 s longer than with 4.36-0.12: the Mathlib cache no longer carries the module visibility data, which the build then computes. A fix follows in a later release.

## 4.36-0.12

- The leap cache holds a package's build by a binary as a manifest of its index entries, which names the packs of its artifacts and of what its build derived from the dependency set; packs are named by their content, so that a release whose build makes the same artifacts as an earlier one's publishes no packs of them again. A get takes the derived pack of the workspace's top package apart, also after a get for another workspace took the package.
- Incremental builds reusing a cached workspace kernel image no longer abort with `module … is entered already` when the target set changes and a selected module already in the image falls outside the initial workspace prefix.
- Fully cached and partial cached builds preserve `olean` and transitive `onStandIns` provenance in `status.jsonl` consistently with fresh builds, so a fully cached mixed build also reports the count of modules from stock `.olean` files.
- A build reclaims the kernel staging files and build directories an interrupted build left under `~/.cache/leap/ws-kernels` and `.lake/leap`, leaving running builds' files alone.
- When the disk fills during a build, Leap warns once and skips further optional cache writes. A required write failure stops the build and names the affected path (#197).
- The CLI and language server clean up temporary directories when a dependency snapshot fails to load or save. `leap cache get` reports snapshot installation failures without panicking.
- The language server reports startup failures to the editor when a kernel worker dies, a cached module is incomplete, or the server cannot save its dependency set.
- A kernel image of dependencies is taken only as its own binary made it and only over the dependency set it replays, its modules' artifacts as well as their kernel sections: one of another binary, or of a set whose modules' data or import flags differ, is made again rather than reused, also by the language server.
- `inst.op_spec` theorems and `reduceBEq`/`reduceOrd` work for `deriving BEq`/`Ord` instances of imported modules.

## 4.36-0.11, 4.35-0.11

- Builds no longer elaborate a second time the commands that read the file name, such as Mathlib's header linter: a module whose elaboration reads its path is reused in another checkout once its commands up to the last that read it give the same result there, and its cache entry serves every checkout once two checkouts of path lengths of opposite parity agree.
- Builds work where `~/.cache/leap` is read-only, as in a verifier's sandbox: a command that opens a workspace removes its `.lake/leap` first and caches in `.lake/leap/run-cache`, and takes cached modules, snapshots and precompiled module libraries from `~/.cache/leap` alone. `lake env` sets `LEAN_SYSROOT`, and an artifact another user owns is copied where the system refuses a hard link to it.
- `leap cache get` downloads about half as much for Mathlib, and a first build from it is faster: artifacts arrive without their theorem proofs, kernel declarations and cold entries, which a build fetches by range from the release server when it needs them. `leap cache get --full` downloads every artifact whole.
- `leap cache get` downloads an archive per dependency package, the small ones at once and then the largest, which every workspace on that package's revision shares; the modules of a package's archive enter the cache only under the keys the workspace computes for that package's own modules.
- A build that needs a part of a downloaded artifact it cannot fetch (offline, under `--offline` or `--no-cache`, or with the release server down) builds that dependency module from source instead of failing, and so does the language server.
- After a build that succeeds, `leap cache complete` downloads the rest of the artifacts `leap cache get` brought, in the background and at the lowest priority, so that a later build needs no server.
- `leap cache get`, and a build that fetches the deferred parts of artifacts, hold about 120 MB less memory: the leap cache's archives and deferred packs are compressed in a zstd window of 8 MiB, at 2.8% more size for Mathlib's.
- A first build over dependencies whose cache has no kernel image (`leap cache get` brought none) downloads the deferred parts it needs together, each deferred frame once, rather than one artifact at a time; `leap cache get --full` and `leap cache complete` download only the frames their artifacts need.
- A mixed workspace that converted modules from stock `.olean` files (its own or dependencies) keeps using those still-valid conversions even after Leap-built versions enter `~/.cache/leap` from another workspace or `leap cache get`, avoiding mass downstream rebuilds until `--no-olean` is passed or the stock `.olean` changes.
- Builds are faster: a build starts with fewer kernel images loaded, plan-cache and dependency-set checks are quicker, cached module checkpoints publish in parallel, and `grind` runs its E-matching assignment, its builtin simprocs and `Sym.unfoldReducible` natively.
- Compatibility fixes, each matching stock Lean's behaviour:
  - A file's header parse errors are reported as stock Lean's header parser reports them.
  - Completion entries of a frozen info tree keep their expected types as elaborated.
  - The kernel's queries reduce stuck applications and compare terms as stock Lean's kernel does.
  - Linters and diagnostics run apart from the elaboration they report on, so a deferred linter gives the same result wherever the module is built.

## 4.36-0.10, 4.35-0.10

- The installer and `leap update` take the newest release of the Lean version leap's main line builds as the latest release; releases for other Lean versions install by their tag.
- Builds are faster and leaner: source builds keep a smaller resident working set, fewer modules load for a build, the first build of a project with a partial dependency set starts sooner, the LCNF passes run faster, and rebuilding after an edit is quicker.
- The binary cache covers modules whose notation commands have docstrings that read the file name: they are no longer marked as depending on their path.
- Compatibility fixes, each matching stock Lean's behaviour:
  - Private auxiliary declarations (such as `match_N`) of a file built at its canonical path are named as in stock Lean.
  - A command's own output (such as `dbg_trace`) is reported before the messages of the tasks it started, such as an asynchronous declaration's `declaration uses sorry`.
  - `instantiateMVars` keeps Lean's objects once Lean code assigned their values.
  - An inductive declaration's terms are checked first, as stock's `add_inductive` does, whatever its parameter count.
  - A module's exported entries for realizations and the extra module uses of proof branches match stock's.
  - A speculative branch that rolls back a command's auxiliary declarations also takes back their registrations.

## 4.36-0.9, 4.35-0.9

- Releases are published as GitHub Releases of zksecurity/leap, and the installer and `leap update`/`leap toolchain` find them there. An installation older than this release looks for updates on the old release server: run the installer once (`curl -fsSL https://raw.githubusercontent.com/zksecurity/leap/main/install.sh | sh`) to move it over.
- leap's source is public at github.com/zksecurity/leap under the Apache-2.0 license. [bench/projects/README.md](bench/projects/README.md) lists the open-source Lean projects leap is known to build, with compatibility, timings and memory against stock Lean.
- Builds are faster: compiled native code is smaller and quicker to produce, startup loads prebuilt snapshots shipped with the release, `lakefile.toml` workspaces resolve without starting Lake, and `lakefile.lean` configurations are cached by content.
- Small projects build faster: leap reads its own toolchain files ahead in parallel at startup, so short builds such as Plausible, Qq and ProofWidgets now run 1.1–1.5× faster than with stock Lean.
- Edits rebuild faster and with less memory: incremental `leap build` and `leap lean` reuse cached dependency sets and memory-mapped snapshots of the workspace's dependencies, and hold no memory between builds.
- Concurrent `leap build` invocations that share `~/.cache/leap` share one pool of build lanes sized by the machine's available memory, so two builds in different worktrees stay below stock Lean's peak memory.
- A build reuses a cached module from another worktree only when the module's result doesn't depend on its file's path. A module that reads its file name in a way that can reach its output is rebuilt.
- Removing or reinstalling a Leap release no longer breaks a build that is running on it: active releases stay intact until their builds end.
- Commands no longer count more heartbeats than stock Lean.
- Large kernel-verification modules elaborate faster.
- Compatibility fixes, each matching stock Lean's behaviour:
  - **4.35 only**: Private auxiliary declarations (such as `match_N`) of a file built at its canonical path are named as in stock Lean.
  - Tactic subgoal tags (`split`, `refine`, `calc`, `match`, `conv` and others) are appended before hygienic macro scopes, fixing `Case tag not found` errors after hygienic tactics such as `by_cases`.
  - Lean simprocs that simp calls back into, such as Mathlib's `field`, see simp's let-variable unfolding settings; `push_cast` uses the supplied discharger for side conditions; Lean callbacks honor scoped eliminators and contextual lemmas.
  - Equalities over `let`-declarations fall back cleanly in `subst`, `unifyEq?` and `nomatch`.
  - Imported auxiliary declarations, equation lemmas and other realizations are no longer resubmitted to the kernel as conflicting duplicates, and realizations made while reading a module are visible where Lean makes them.
  - `exact?` searches only the modules the build imports.
  - Messages from simp discharge attempts, Lake workspace and configuration diagnostics, and info-tree contents match stock Lean.
- A program that walks every declaration of a project built from source by Leap finds the same declarations as with stock Lean, except one: the walk of one large verification project counts one `NonVacuous` declaration fewer.
- `lake exe cache get` (and `leap exe cache get`) in a project that depends on Mathlib runs Mathlib's own `cache` executable: leap no longer intercepts it. It downloads Mathlib's stock `.olean` files from cache.mathlib.org into `.lake/packages/mathlib/.lake/build`, which `leap build` converts and kernel-checks on its first build (unless `--no-olean` is passed). `leap cache get` downloads leap's own prebuilt dependency cache; `leap build` also tries it before converting `.olean` files or building from source.

## 4.36-0.8

- Switching to a sibling target in the same workspace reuses the cached kernel state of shared modules instead of replaying every upstream module from scratch.
- First-use builds over existing stock `.olean` files batch small modules per lane, compile precompiled dependency modules in parallel, skip redundant initializer and elaboration-view setup when not needed, and check stock `.olean` freshness inside the initial workspace resolver pass.
- Incremental interface-cache repacking resets the kernel worker's name memo across forked sessions so repacked modules resolve constant names cleanly, and withdrawing a stale checkpoint no longer resurrects from queued directory events or loops re-publishing the same cached entry.
- Sibling target switches and single-file edits reuse the workspace dependency set's shared region pack, startup prefetch list, and kernel-equivalent baseline workspace kernel images across private `module` edits without repacking unchanged intermediate modules, preserve header-only tracking for scanned sibling `.lean` files, deduplicate read-only Git queries within a command, canonicalize dependency-set memos, defer full dependency parser compilation for single-module rebuilds, and update `.lake/leap/set` without re-reading unchanged artifacts.
- Incremental interface-cache repacking decodes candidate artifacts and runs kernel checks concurrently across parallel kernel-worker sessions instead of serially on the zygote, while installing repacked modules lazily into the build environment.
- Parallel builds synchronize cached kernel imports inside lanes (forwarding commits across kernel restages and falling back cleanly if a module was already begun), drain replayed lane imports before checking, and propagate pipelined zygote import errors instead of dropping them, fixing concurrent-worktree `kernel artifact import is not installed` and `is entered already` errors.
- Fresh worktrees reuse cached dependency sets (including modules that inspect `getFileName` for package-relative files or local suffixes without embedding their checkout path, multi-segment `include_str` expressions, and `IO.FS.createTempFile` / external toolchain binary reads such as `bv_decide` + `cadical`), and any build lane that terminates records its concrete cause (kernel session error, signal, panic, OOM, or timeout) directly in build output and logs.
- `lake env lean`, `leap env lean`, and the `lean` shim write stock-compatible `lean` diagnostics to stdout with empty stderr on normal runs, omitting Lake progress banners and failure summaries, preserving exact CLI file paths, and matching stock header-error messages.
- Metavariable-context synchronization ignores shadowed delayed assignments on metavariables that also have a direct `eAssignment` (matching Lean 4's `MVarId.assign`), and the task scheduler tracks whether a promise resolver itself was shared across threads and whether another runtime or handoff lives in the same process, fixing async linter hangs when a task awaits a promise whose read-only task handle was stored in a shared `IO.Ref`.
- Public and kernel interface digests hash constants structurally (ignoring store interning IDs, hash-consing sharing, and hygienic macro-scope counters), canonicalize unordered records and exported extension entries, and omit stock's `privateConstKindsExt` in favor of hashing original axiom kinds directly, so the first private edit to a module after converting stock `.olean` files hits the incremental interface cache without cascading downstream rebuilds.
- Parallel builds wake the zygote installer whenever `publish_cached` marks a ready module uncached, a stale checkpoint is withdrawn, or a deferred import settles synchronously, preventing `no lane running and no module ready while some are unpublished` panics on partial-cache worktree builds.
- Auxiliary declaration naming matches stock Lean 4.36's `auxDeclNGen` semantics across `where finally`, `realizeConst` and memoized cross-branch realization replays, `autoParam`, `unsafe` elaboration, `fun_induction`/`fun_cases`, structure/elaborator command-level forks, and MData-preserving `auxLemmasExt` caching, eliminating stock `.olean` conversion mismatches such as `ByteArray.utf8DecodeChar?.assemble₁._proof_3`.
- A program that walks every declaration of a project built from source by Leap can find a few more declarations than with stock Lean: 87 more of about 182,600 on one large verification project. Commands still exit normally; only the declaration count differs.
- Removing an installed release while a build that uses it is running makes that build stop with a panic naming a missing `.oleap` file under the removed release's directory. Run the build again: it resolves the installed release afresh.

## 4.36-0.7

- `leap lean` accepts `-Dname=value` and `-D name=value` for the requested file. Changing these flags keeps the project's default build cache separate.
- Kernel checks retain each declaration's heartbeat and recursion limits through deferred checks and replay. Kernel queries use the checked declarations from the requested environment.
- Workspace builds and the editor track changes to native libraries, symlinked sources and files read during elaboration. Cached stock modules are tied to the workspace and the artifacts used to build them.
- `lean --run` distinguishes scripts by module name and Leap build, including when two scripts have identical contents.
- A kernel query about a staged auxiliary declaration respects its local limits before publication. If the check exhausts its budget, the auxiliary declaration stays out of the checked kernel environment.
- `leap build` honors `-D` options in Lake’s `weakLeanArgs` and `moreLeanArgs`. Like `lake lean`, `leap lean` skips `weakLeanArgs` for the requested file and applies the root package’s settings to scratch files outside declared libraries.
- The editor honors Lake’s `moreServerOptions` and `-D` flags in `moreGlobalServerArgs`. Build-only flags stay out of the editor’s settings.
- `leap env lean`, `lake env lean` and the `lean` command supplied by Leap use Lean’s defaults plus explicit flags for the requested file. They keep these results separate from builds that apply the lakefile’s settings.
- Before publication, each release must compile and load a precompiled Lean module from a cold cache using the LLVM tools in the downloaded archive. The test also checks the result of running the module’s code.
- Leap stores compiled Lake configuration files in `.lake/leap/config`. Switching between Leap and stock Lake in the same workspace leaves stock Lake’s `.lake/config` intact. If an earlier Leap build already caused an incompatible header error in that directory, move `.lake/config` aside and rerun `lake build` to regenerate it.
- When you switch build targets, Leap reuses native libraries compiled for shared imports if the module artifacts and the way they call other functions are unchanged.
- `leap build` and `leap lean` replay cached warnings from dependencies imported by the requested targets. These warnings count toward `--wfail`. The `lean` command and `leap env lean` skip cached dependency warnings.
- Builds invalidate cached modules when files probed via `System.FilePath.pathExists` or `IO.FS.metadata` are created, deleted, or restored, and avoid serving stale hits after directory or `readDir` changes.
- `leap build` supports Lake `:facet` target specifiers (`:olean`, `:leanArts`, `:exe`, `:default`, trailing `:`) alongside paths containing colons, and rejects unknown or unsupported facets with clear diagnostics.
- `guard_hyp` resolves hypotheses with leading implicit or instance binders without prematurely inserting implicit arguments.
- Metavariable instantiation uses Lean 4.36’s two-pass delayed-assignment handling, and `revert`, `assert`, `subst`, and `rw ... at` preserve raw goal metavariables and free-variable aliases across proof segments and `linter.unusedVariables`.
- Non-`module` (legacy) files inherit parser extensions from transitive non-public `meta import` chains behind `module` imports, while `module` files continue to require `public` or `import all`.
- Incremental builds can restore the kernel state of unchanged workspace modules. If a cached module is stale, Leap discards that snapshot and rebuilds the affected state.
- If the kernel process fails to open a session during a parallel build, Leap stops with an error and reports any out-of-memory kills observed during the build.
- A metaprogram that catches a declaration type mismatch can still encounter a difference from stock Lean. If the check used part of its heartbeat budget, Leap can give recovery a fresh budget and introduce a named axiom where stock Lean leaves the name unavailable. The rejected proof is discarded. Use `#print axioms` on a downstream theorem to see whether it depends on that axiom.
- Leap’s kernel can time out on proofs that stock Lean accepts at the same heartbeat limit. When comparing two applications of the same function, Leap can unfold the function body and repeat work for every copy of an argument. This affects some generated proofs. If you hit this timeout, check the unchanged proof with stock Lean.
- Reusing a stock `.olean` checks its declarations under the module’s effective `maxHeartbeats` and `maxRecDepth` settings (keeping explicit `0` unlimited). If the kernel refuses a stock `.olean`, Leap discards it cleanly and builds the module from source instead of accepting partial results or leaking options into later modules.
- When a `module` file declares a constant with a different definition than a same-named constant imported only privately through an intermediate module, Leap rejects the conflicting definition rather than allowing two distinct definitions of the same name in one import closure. When reusing stock `.olean` files, a conflicting non-`Prop` axiom declines reuse and rebuilds from source.
- When you switch between sibling files or build targets, Leap reuses the workspace catalog and checks each native library for changes. Workspaces with more than eight native libraries can reuse those checks across builds.
- Falling back from a stale workspace kernel snapshot clears stale client-side module registrations so subsequent kernel restaging and worker retirement succeed with complete checking.
- Dedicated kernel reconstruction records the active module before starting, and repeated kernel losses without an active module stop after a bounded number of retries with an error instead of replaying indefinitely.
- Leap follows Lean 4.36 when closing auxiliary theorems over local variables. It skips redundant checks when the context has no dependent let bindings, reducing heartbeat use in generated proofs.
- Parallel builds account for cgroup memory limits. When a worker is killed during concurrent builds and the system records an out-of-memory kill, Leap retries the affected module up to twice with fewer workers.
- Simp theorem preprocessing leaves inferred proposition types uninstantiated before matching negation shapes, matching Lean's `preprocessProof` so `by_contra` hypotheses on boolean equalities rewrite via `eq_false` and allow `↓reduceIte` to fire.
- Auxiliary declarations and compilation queue entries created during a Lean command are restored across speculative environment rollbacks and tactic-state replays even when a nested Lean callback commits them inside a rolled-back branch. User command elaborators also run under the module-scoped `_private.<Module>.0` auxiliary name generator, matching Lean's `Command.mkState` and preventing cross-module collisions on `_proof_*` / `match_*` names.
- Tactics that backtrack, including `repeat`, `repeat'`, `try`, `first` and `any_goals`, stop on interrupts and on heartbeat or recursion limits. Leap preserves the diagnostics from the interrupted attempt.
- `leap lean` reuses valid cached workspace plans across targets for owned source files without invoking Lake, stripping unrelated custom targets, executables, and native libraries while keeping default `.lake/leap/` state and dependency memos isolated from `-D` overrides; repeat edits validate unchanged cached inputs via compact per-workspace file stamps.
- Stock `.olean` conversion preserves well-founded and structural recursion metadata so downstream source builds can realize `.induct` and `.mutual_induct` principles, and adopts already-public realized theorems behind private imports cleanly.
- Leap can use more memory than stock Lean. In one large project, a full rebuild peaked at 16 GB where stock Lean peaked at 8 GB, and rebuilding modules that traverse every declaration in a large import closure peaked at 3.9–5.2 GB where stock Lean peaked at 1.5 GB.
- Leap elaborates the proofs within a module one at a time. On modules with many independent proofs, the wait after an edit can be up to twice as long as with stock Lean, which elaborates them in parallel.
- In the editor, opening a file in a large project can take several times longer than with stock Lean: in one project, 50 s instead of 6 s. In files with more than about a thousand lines, the wait after an edit can be two to four times longer than with stock Lean, and after saving an edit, switching to a file that imports it can take four times longer.

## 4.36-0.6

- Lean 4.36.0 toolchain support alongside Lean 4.35.0: `leap` picks each project's toolchain from `lean-toolchain` and installs it on first use.
- Prebuilt dependency cache for Mathlib `v4.36.0` (`fc4f59e577`) and its dependencies; stock `.olean` reuse converts Lean 4.36.0 builds.
- Full Lean 4.36.0 runtime and C ABI support, including in-process CaDiCaL for `bv_decide`, `Float`/`Float32` min/max, `ByteArray` comparison, and updated `Std.Internal.UV` primitives.
- Cross-declaration type-class instance cache persistence matching Lean 4.36.0.

## 4.35-0.6

- Releases are numbered `<Lean version>-0.<n>` (e.g. `4.35-0.6`), with a version-free `leap` front and `leap toolchain` subcommands that select and install each project's Lean version under `~/.leap/toolchains/VERSION`. Users upgrading from `v0.1.5` should re-run `install.sh` once for the new tag scheme.

- Language server: a file opened by an editor that sends no `dependencyBuildMode` builds its imports first, as stock's server does, instead of leaving them unbuilt. The first open resolves the file's own imports before the rest of the workspace, and the server returns the memory its workspace plan took.
- Stock `.olean` reuse over a Mathlib cache converts the ProofWidgets and ImportGraph widget modules and the modules over them, which v0.1.5 built from source: leap now names the declarations that macros, `deriving` clauses and syntax commands generate as stock Lean does.
- Reaching `maxRecDepth` or `maxHeartbeats` inside a tactic that catches it (`first`, `simp`'s loop check, `decide`) recovers as in Lean.
- `leap build`'s launcher holds 31–40 MiB while the build runs, where it grew to 173–211 MiB in a fresh Mathlib project.
- Pruning the snapshot cache no longer fails when another leap process exits meanwhile.

## v0.1.5

- Stock `.olean` files are reused over imports leap built itself, wherever the compiled interfaces match: many more modules convert in projects that mix the two. Switching a stock-built Clean (over a leap-built Mathlib) to `leap build` takes 204 s, down from 427 s.
- The edit loop on a stock-built project no longer stalls: rebuilding after a one-comment edit of a Clean gadget takes 2.7 s warm, where v0.1.4 took 95 s.
- Calls of Mathlib functions' reduced-arity forms are accepted when stock's and leap's builds agree on them.

## v0.1.4

- `leap build` reuses stock Lean 4.35.0's builds: each `.olean` file Lake takes as up to date (built by stock Lean or fetched by `lake exe cache get`) is converted once, checked by leap's kernel and kept in `~/.cache/leap`, instead of building its module. A file leap cannot verify is skipped with the reason printed, and its module is built from source. All of Mathlib converts.
- `leap build --no-olean` takes no stock `.olean` file: leap builds every module itself.
- Module artifacts are `.oleap` files, loaded lazily: a small `import Mathlib` project starts cold in seconds instead of minutes, and the dependency data on disk is much smaller.
- Lower build memory.
- A module's initializers take effect only in the modules that import it.
- Binary cache hits across checkouts of the same project, with download progress and one cached/built summary line.
- A no-op build after a build takes the cached plan; `leap cache status` counts each file once.
- `leap build` builds the default executables, and `leap exe` is faster.
- Builds of all of Mathlib no longer hang, and a build that runs leap again inside it (a package's build programs) no longer crashes.
- Language server: the first open of a file takes about 2 s, and completion is faster.
- The toolchain shims answer `lean --help`, `lean FILE` and `lake env`.
- Releases install into a versioned layout, and the binary cache is read from the release server's directory of the binary's Lean version (`/cache/4.35.0`).

## v0.1.3

Tagged but not released: its changes reach users in v0.1.4.

## v0.1.2

- Quiet Lake-style progress, Lake-compatible flags and log levels, and the `lean-toolchain` check.
- `leap update` (alias `leap self-update`), with update hints.
- File paths and custom Lake targets as build targets, `--targets-file`, and `leap cache status` / `leap cache clean`.
- The installer replaces an earlier install's elan link; language-server restart fixes.

## v0.1.1

- Mathlib's dependencies download from the release server's binary cache instead of building from source.
- Editor support: a language server for VS Code and other LSP clients, with `lean` and `lake` entry points and the elan toolchain link.
- Live build progress, `leap --version` and `--help`; executables written to Lake's `.lake/build/bin`.

## v0.1.0

- First release: `leap build`, `leap exe` and `leap lean` build Lean 4.35 projects (all of Mathlib, CompPoly, CompStark, the Aeneas library, Clean and veil) from source, with nothing from stock Lean, checked by leap's own kernel.
