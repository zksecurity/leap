# Rebuilding after an edit in any file

A project is built, someone edits a file and builds again. That build should cost what the edited file and its dependents cost, whichever file it is, and be clearly faster than stock Lean's.

This page describes what such a build pays today and proposes one prepared base for the whole project, in which rebuilt modules are replaced. It has two halves, the kernel's and the elaborator's, which can be built one after the other.

## Against stock Lean

A working session in Strata (Lean 4.37, 8 cores of a quiet Ryzen server): a small theorem added at the end of each of four files in turn, a second round through them, then two more edits in the first file. Seconds per build; both rebuild the same number of modules.

| Edited file (modules rebuilt) | Stock, first | leap, first | Stock, second round | leap, second round |
|---|---:|---:|---:|---:|
| `RunTargetSound` (2) | 1.5 | 11.9 | 1.2 | 7.8 |
| `BetaReduceCorrect` (4) | 3.0 | 11.9 | 2.6 | 3.0 |
| `PipelinePhaseUnitsProps` (2) | 1.3 | 18.6 | 1.4 | 9.1 |
| `TypeFactoryTesterProps` (2) | 1.0 | 18.1 | 1.0 | 12.1 |

The two edits after that, in `RunTargetSound`, take leap 11.3 s and 1.4 s, and stock 1.1 s each. The 1.4 s are what an edit costs once its base and images exist: close to stock, but not faster. leap is there only when the same file was edited just before.

## What an edit pays today

leap starts a build from a prepared base of unchanged modules and loads the others one by one. The base holds the modules that *every* rebuilt module imports (`common_ws_prefix_hits` in `cli.rs`). The kernel has a saved image of the base, or of a larger part of the project, but takes one only if it holds none of the rebuilt modules (`find_covering_kernel_in` in `checkpoint.rs`).

- **A new file often needs a new base and a new image.** When the rebuilt modules have other imports in common than the last edit's, the build packs a module set, makes its snapshot, replays its kernel sections, and writes an image of the base and one of the rest. Files whose imports a base covers, for the most part, share it.
- **Three bases are kept per project** (`WS_SETS_PER_WORKSPACE`). Someone who moves between four files makes new ones all the time.
- **The root file imports everything.** The modules outside the base are loaded for it alone, one by one, in the elaborator and, without a fitting image, in the kernel. This starts once the edited file is done.

Where the time goes, for an edit of a Strata file with one dependent, the root (863 modules in the project, 2 rebuilt). These are times of a slow virtual machine; only the shares are meant:

| | First edit, file A | First edit, file B | File A again, settled |
|---|---:|---:|---:|
| Whole build | 29.1 s | 24.3 s | 9.3 s |
| Edited file's commands | 3.7 s | 0.8 s | 5.6 s |
| Kernel replay of the root's other imports | 11.2 s (392) | 13.8 s (791) | – |
| Kernel image of the base | 10.3 s, partly parallel | 3.7 s, partly parallel | loaded, 0.5 s |
| Snapshot of the base and loading it | about 4 s | about 3 s | under 1 s |
| Waiting for the image to be written | – | 3.0 s | – |
| Elaborator's loading of the root's other imports | within the replay | within the replay | 0.8 s |

Replaying one module costs the kernel process 11 ms of its own computation and 2 ms of the system's, although nothing is type-checked: it reads the section's terms into its own store, interns names, and selects the module's view of all repeated declarations. No single step stands out, so the cost per module can be trimmed, not cut tenfold. What has to fall is the number of replays. An edit in Strata replays between 390 and 790 modules, 5 to 10 s.

Kernel replay and image writes are most of a first edit. The elaborator's one-by-one loading is under a tenth of a settled one.

## Proposal

Keep one base and one kernel image of the whole built project. In a build, a module is **replaced** if it is rebuilt, if it changed since the base was made, or if it imports a replaced module. The old copies of replaced modules stay in the base, and nothing in the build sees them. Their new copies join beside them: rebuilt ones as they are built, unchanged or already rebuilt ones from their artifacts.

Any file can then be edited over the same base and image. A build loads one by one only what changed since the base was made, and what imports it.

### Kernel

The kernel tells modules apart by name and refuses a name twice. Every revision of a module therefore has a kernel name of its own, made from the module's name and a version, in every build. A rebuilt module is a new module to the kernel, and its old revision is one that nobody imports, as many modules of a library are to any file. The kernel, its rules and its proof stay as they are. [The kernel half](edit-base-kernel.md) has the version, the conditions the build meets and what it does when it can't.

### What it saves, and what it can cost

Both are estimates until they are measured.

- **A first edit in Strata** (12 to 19 s today, 390 to 790 replays) loses the replays, the image of the base and the wait for a new image. What stays is a repeated edit's 1.4 s, making the elaborator's base for this file (1 to 3 s, which step 3 below avoids), and loading the root's other imports in the elaborator, which the replays hide today (about 1 s). That gives 3 to 5 s for a first edit, against stock's 1 to 3 s.
- **A repeated edit** stays as it is.
- **An edit that dependents need not see.** A version covers the source and the versions of the imports. A changed comment therefore gives a new version to the module and to everything above it, although no dependent is rebuilt. Dependents keep their cached artifacts and, in a library build, the old revision of their import. A build that needs exact artifacts has to check their declarations again under the new version (a repack), as it does today when an import's artifact changed. In Clean, a file with 25 dependents would cause up to 26 repacks. How often that happens, and what one costs, decides whether the version should cover less: step 2 below, before the format changes.

### Renewing the image

Modules replaced since the image was made are replayed in every build, 13 ms each. There are two ways to keep that small.

- **A build writes its own final state.** Its kernel holds the image it loaded and everything it added. Written out, that is an ordinary image for the next build, with the old revisions as modules nobody imports. It takes 1 to 2 s for Strata's 400 MB. A build does this once its replays cost more than half a second, about 40 modules. The user waits for it once in many edits, and it pays for itself within three or four.
- **A clean image from current modules alone.** A second kernel process starts from the dependencies' image and replays the project's current sections, 11 s of one core for Strata. A build that rebuilds many modules runs longer than that and does it alongside. A build that would end first does not start it. This drops the old revisions.

Old revisions cost disk space, memory for their tables, and time wherever all copies of a repeated name are scanned. So old revisions may take up to a quarter of the workspace's slots and a quarter of its section bytes in the image, counted without the dependencies: one large module can weigh as much as many small ones. A build that would pass either limit makes a clean image instead, even if the user waits for it. For Strata that is 11 s after about 100 edits in leaf files without a single long build between them, a tenth of a second per edit. One old revision with an axiom that the project does not have today is reason enough for a clean image, as consistency of the whole history is then no longer stated for it.

The build keeps the complete history of an image in its manifest: every slot with its kernel name, section hash, direct imports and masks. Commits made in lanes are imported into the kernel that writes, 13 ms each on top of the write. A build with so many of them that this takes longer than the write itself leaves the renewal to a clean image alongside. No process outlives its build.

### Elaborator

The elaborator has this operation for one case. When a build falls back to stock's file for a module, `Modules::stand_in` adds a module under the same name: every importer takes the new one, the constants of the old one stay its own, and no importer sees them. Visibility by import closure hides the rest, as it hides a dependency's modules that a file doesn't import.

What is new is that the old copy comes from the prepared base instead of the running build, so everything keyed by a module's *name* has to forget it. This happens once, before any module name is interned, the import plan is filled, a startup initializer runs or a fold over imports is shared:

| Table | Today | With replaced modules |
|---|---|---|
| `Modules::by_name`, imports | `stand_in` repoints both for one module, with the old module's imports and kind | all replacements in one construction of the graph, with the current headers; closures dropped once |
| `Exts::module_indices`, `image_by_name` (a name to its prepared entries) | takes the prepared copy | the replaced names are removed, so the module's own data is taken |
| `artifacts.module_names` (`ids`, `images`), `module_id_by_name`, `imported_order`, `visible_rank_cache` | `Exts::intern_module` keeps the first mapping of a name, and scoped imports and visible ranks read it directly | filled only after the replaced names are excluded |
| `ImportPlan` (`modules`, `target_layers`) | lists the prepared modules | the same |
| Functions and exported symbols of prepared modules | `restrict_imported_modules` hides modules out of scope before anything is materialized | replaced modules are out of scope |
| Parser table (`ParserExport::add`) | replaces a module of the same name | unchanged |
| Constants, instances, simp sets, extension entries | filtered by the current module's import closure | unchanged |
| Startup initializers | wait until a module imports theirs | never run for a replaced module |
| Learned functions, by name | prepared ahead from an earlier build's list | an entry whose function a replaced module has is dropped |
| The build plan and artifacts, by index | the base's modules come first | a replaced module has two indices, the plan's names point to the new one |

Private names and compiled function names contain the module's name, so an old and a new copy share *all* of them, where two unrelated modules share few. Lookups that take the first copy of a name and rely on such clashes being rare are the main risk. The tests below aim at them.

## Order of work

1. **Batch the registration of hidden definitions.** For each module already in the image, the build sent the kernel a request of its own, which copied a table that grows with the project. One request carries them all.
2. **Gate: what a version may cost.** Comment, doc string and proof edits in a central file of Strata and of Clean, with the modules checked again counted and timed, in the build and in the next one. This runs as a plain library build, where dependents stay on the old revision of an import whose statements are unchanged, and as a build that needs exact artifacts, as the editor's dependency builds and an executable's modules do. The count tells apart modules checked again today, because an import's artifact changed outside its kernel section, from those a version would add. A version that makes these edits slower than today covers too much. For the version that leaves out comments and doc strings, two more cases count: how often a changed artifact has the exact kernel section, bindings and visibility of the one in the image and can use its slot, and what a build pays when its name is already taken. A taken name loses the whole image, but an ordinary image of a narrower part of the workspace can still cover everything needed; without one, the build replays the modules the edited file imports, 5 to 68 in Clean and 86 to 464 in Strata for a central and a high file. The count keeps images a version would decline beyond today's apart from the saving of a whole image that does not come about ([occupied names](edit-base-kernel.md)). What it covers is a choice of cost alone: a name never stands for equality, and a name already taken falls back to the ordinary image.
3. **The kernel half and the first edit's base, together.** The kernel half is a change of the artifact format: all builds name revisions this way, so sets, packs and images are made again with it, once. It removes replay, both image writes and the wait at the end. For the elaborator, a first edit starts from the dependencies alone, or from a base that holds a part of what is needed, and loads the rest one by one. That takes about 2 ms per module, against 3 to 4 s for making a base. The file's own base is made only by a build that can hide that work behind its own.
4. **The start of every build.** A settled edit in Strata takes 1.4 s, stock's 1.1 s. More than half of it is the edited file's own commands; the rest is the start, preparing the root file and the end. In a project over Mathlib, about 0.3 s are the coordinating process loading its state, and 0.1 s is the same import setup in each rebuilt module. Being clearly faster than stock needs this part to shrink. It depends on nothing above.
5. **Elaborator half, if at all.** Step 3 leaves the cost of loading modules one by one, which grows with the project. This half is worth its risk only if that cost shows in large projects, and only once equal names in unrelated modules are kept apart in every layer.

## Alternatives

- **An image per file, made ahead.** Every file needs another image of hundreds of megabytes. They go stale with each edit.
- **Keep more than three bases.** It helps only when returning to a file, and each takes disk space for its snapshot and images.
- **Load the root's imports while the edited file is built.** The coordinating process is idle then. It hides part of the replay behind the file's own time, but the work remains, and it doesn't help with short files or many dependents.
- **Skip the root file if it only has imports.** Its result is almost known in advance, but its imports can clash and their initializers can fail, which stock reports. It doesn't help files with real dependents.
- **A process that stays alive between builds.** It would save the start as well, but it holds memory while nobody builds, and it needs the same replacement of modules when a file changes.

## Acceptance

- The first edit in any file takes about as long as the next one in the same file, and both are clearly faster than stock, in Strata and Clean, on 8 and 16 cores. The measured session edits four files in turn, returns to each, then keeps editing one.
- Artifacts, messages and rebuilt modules are the same as from a build without the base, for each edit in the kernel half's list.
- After a proof edit that leaves dependents on the old revision of their import, a later build that needs exact artifacts moves them to the new one, and its artifacts are those of a fresh build.
- An edited comment, doc string or proof in a file with dependents does not make this or the next build slower than today.
- Also: a private declaration changed in place, a function whose compiled code changed while its type did not, a removed `initialize`, a removed instance and simp lemma, a renamed syntax, and a module deleted and added again under the same name.
- Peak memory of a build does not grow by more than the replaced modules' own data.
