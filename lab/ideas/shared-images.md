# A fast first edit in any file: shared kernel images

After a build, someone edits a file they have not touched before and builds again. In Strata this takes leap 4.9 s and stock Lean 1.6 s. This page compares ways to bring it close to 1.4 s, which is what leap needs when everything it loads was made before the edit.

It builds on step 1 of [the first-edit work](edit-base.md): a root file that only imports is not sent to the kernel until something needs it. Without step 1 the root needs every module in the kernel, and nothing here helps.

## What is left to remove

Seconds for the whole `leap build`, ax102, 8 cores, mean of four files (Clean today: three). Strata has two rounds, Clean one. Stock comes from an earlier session with one build per file. The numbers will be replaced by a run of current main and stock in the same rounds.

| | today | step 1 | step 1, base and image ready | stock |
|---|---:|---:|---:|---:|
| Strata | 4.86 | 2.65 | 1.4 | 1.59 |
| Clean | 5.4 | 4.4 | 3.4 | 5.29 |

With step 1, the difference between the second and third column is the time before the edited file starts: 0.9 to 1.4 s instead of 0.2 s. Two things happen in it side by side:

- **The kernel replays the edited file's imports,** one after another at about 2.7 ms each. In Strata a file has 128 imports in the project on average, and up to 862.
- **The elaborator's base is made:** packed, written to disk, loaded.

The proposal prepares the first before the edit and leaves the second out: the elaborator loads the modules one by one instead. For a root file that is cheap: 393, 556 and 792 modules took 0.13, 0.18 and 0.29 s in three Strata builds, about 0.35 ms each. A root file has no commands, though. A file with code may also have to compile the project's syntax and run initializers that a base holds ready. Stage 1 measures that, and everything after it depends on the result.

## Proposal: a few images, each for many files

Give every file a height: 0 if it imports nothing from the project, otherwise one more than its highest import. An image holds the modules below some height, over the image of the dependencies. It serves every file at that height or above, because it contains neither the file nor anything that imports it. The build replays only those imports of the file that the image lacks. Modules that no other module of the project imports are left out of every image: no edit needs them, and an edit of one then makes no image outdated. There are few of them, because the root file imports nearly everything: 7 in Strata, 2 in Clean, 1 in CompStark.

There are at most two images per project, and none where they don't pay. They are nested, so one pass over the project makes both. This is one mechanism with the speed worker's halfway image.

Counted from the import graphs, for an edit in each file, with the cuts placed where they leave least to replay:

| Sections to replay, mean / 90% of files / most | no image | 1 image | 2 images | 3 images |
|---|---:|---:|---:|---:|
| Strata, 946 files | 128 / 265 / 862 | 36 / 101 / 417 | 18 / 43 / 275 | 11 / 25 / 169 |
| Clean, 275 files | 34 / 61 / 178 | 10 / 24 / 111 | 6 / 12 / 103 | 3 / 8 / 35 |
| CompStark, 207 files | 39 / 87 / 206 | 14 / 34 / 95 | 7 / 16 / 59 | 5 / 12 / 50 |

A third image would save another 19 ms on average in Strata and 48 ms for 90% of the files, at 2.7 ms per section. It is worth its bytes only if the slowest files turn out to matter. The final cuts are chosen by measured replay time saved, less the time to load the image.

**Using them.** A build takes the image that leaves least to replay, under today's rules: every module in it that the build selects has the artifact the build uses, and it holds none of the modules to check. The elaborator starts from the dependencies alone and loads the other modules one by one. No base is packed for an edit.

**Making them.** Long builds make them: cold builds, builds after a pull, builds that rebuild many files. The image is written from modules the kernel has already taken, alongside the elaboration, without holding back a lane that is ready. The write is finished or cancelled before the command ends. No process outlives its build.

**When they go out of date.** An edit that importers can see changes the artifacts of the edited file and of those above it, and an image that holds one of them is refused. Edits that importers cannot see, such as most changed proofs, leave the images usable where #592's rules allow the earlier artifact. In a simulation of random edits in Strata that importers *all* see, with nothing renewed, the mean number of sections to replay with two images goes from 17 to 84 after two edits and to 110 after five; without images it is 130. Real sessions mix kinds of edits; stage 3 measures them.

## Stages

Each stage starts only when the one before it has shown what it is meant to show.

1. **The ceiling.** For the same files and the same modules in the kernel, compare today's build, a build with everything prepared, and a build whose elaborator starts from the dependencies. First and repeated edits, files that use their project's own syntax and tactics, and root files with declarations of their own; parser and initializers, loading, replay and the end measured apart; Strata, Clean and CompStark. If the elaborator alone misses the target, that comes first. If only repeated edits suffer, a base that already exists is kept for them, with its matching image.
2. **No, one or two images,** made in long builds as above. An image stays only if the edits gain more than it costs in cold build time, memory, disk and bytes written, including cancelled writes. CompPoly is measured as well. Limits: a count per project, and a cap in bytes per project and in total. Images in use are never removed.
3. **What real sessions miss.** 50 mixed edits (proofs, files without importers, interfaces, files with many importers) at realistic intervals, a pull, a changed dependency, and a changed dependency that nothing uses; each measured at once and after a pause. An image's key covers the whole dependency set, while modules are found in the cache by what they import. So a changed dependency that nothing uses loses every image without a long build that could renew them. Losses are counted by cause: no image yet, another base, outdated modules, imports no image covers.
4. **Only what stage 3 shows to be worth it:** one helper per project that renews images after a pause, with a limit on bytes written; and images that hold outdated modules, under the conditions below. A helper cannot help the edit that follows at once.

## Conditions for the correctness of every stage

- An image is written by the kernel, never changed, and leased while in use. The build checks its origin, toolchain, ordered sections, exact dependency base, import bindings and masks under the baselines it really chose.
- A root file that waits for the kernel has its imports checked against the current modules, whatever an image holds.
- Slots are matched by `align_to_ws_kernel`. An order that contradicts the imports is refused.
- Artifacts, messages, failures and fresh imports are compared with builds without images, across renamed modules, changed masks, clashing names, failed restores, repacks and restarted kernels.

## Stage 4: images with outdated modules

The kernel team has answered whether an image may hold an outdated module that nothing in the build needs. Yes for the kernel and its proof: no change, no new premise, no new trust rule. The build is only safe under these conditions; the full text is in their answer.

- **C1. Occupied is not usable.** An image module is usable only if its manifest entry is what the build's plan authorizes for that name and index: the present artifact, or a baseline that #592 allows, with the matching section hash, imports and masks. Only usable modules are recorded as installed. An outdated one has no recorded hash.
- **C2. The needed set is everything the kernel is given,** closed under all imports, private and `meta` ones too: modules to check, installed sections, repacks, stand-ins, the deferred commit of a root file, import roots, exact builds and executables, and what an image capture needs.
- **C3. The build checks before it gives the kernel anything,** not after a failure. When a module outside the set becomes needed, the build leaves the image first. Where there is no way back, the image is declined at the start.
- **C4. A program's `importModules` asks whether a module would be loaded without the image,** and whether the image's copy is usable, not whether the image has a slot for it. This holds for unselected modules too.
- **C5. An outdated module is never described with the current version's data:** no unexposed definitions, no partial axioms.
- **C6. An image's manifest says what its kernel held.** A session with outdated modules keeps their old entries in any image it writes, or writes none.
- **C7. The helper is an ordinary client of the kernel:** the same requests, the same rule for sections it may import, the same staged write under a lease. A root file whose commit waits is in no image.
- **C8. Exact uses stay strict:** an executable, a test or another project takes an image without outdated modules.
- **C9. Occupied names make no difference, or the image is declined.** A module that owns a name the kernel resolves by spelling rules the image out. For names the kernel generates or tests against the whole session, such as `T.rec`, the build establishes beforehand that extra modules change nothing, in either direction, or elaborates the module again without the image. Repeating only after a refusal is not enough.
- **C10. Everything checked today stays checked.**

The set of needed modules also has to contain every module that is checked or repacked itself, not only what it imports, or an image that holds an old copy of the edited file would look perfect.

## The situations asked about

- **First edit in any file, images up to date:** the "ready" column plus the sections left and the elaborator's loading of the file's imports. Expected in Strata: about 1.5 s. Stage 1 measures it.
- **After a pull:** the first build rebuilds what the pull changed, and renews the images if it is long enough. After a short one, images below the lowest changed file still serve.
- **After a dependency change that the project uses:** the whole project is rebuilt, and the images with it.
- **An edit that rebuilds many files above it:** the rebuilt files need their other imports in the kernel too. If all files above are rebuilt, 258 sections remain on average in Strata, instead of 464. Such builds are long, and part of the replay runs beside the elaboration.
- **First use after an edit** (an executable, a test, another project importing this one) needs the current version of every module, so it takes the largest image that is up to date.

## What it costs

To be measured in stage 2; the numbers here are from existing images and estimates.

| | |
|---|---|
| Disk | Two images: about 0.8 GB for Strata (350 to 470 MB each), about 1.1 GB for Clean if they are as large as the one it has now. Projects with more dependencies can have much larger ones. Today's limit of four images covers *all* projects. |
| Disk writes | Two images per long build. |
| Cold build | Two writes of about 1 s each, alongside, and the replay of modules the kernel did not have to take in this build. |
| Memory | The write holds a second copy of what the kernel changed since it loaded the image. |
| Idle processor time | None before stage 4. |

## Other ways

| | Left to replay | Needs | Verdict |
|---|---|---|---|
| **Shared images by height** | 18 (Strata, mean, two images) | step 1 | proposed |
| **One image of the project, rebuilt modules under new names** ([edit-base.md](edit-base.md)) | none | a version in every kernel module name: a new artifact format, all caches made again, more repacks after comment edits | the complete solution, at a much higher price; it was put on hold for that |
| **One image, cut back to just before the edited file** | none for the file itself | loading part of an image. The kernel's rollback stops at the loaded image, and its proof assumes that a loaded image is exactly one written before. So the kernel and its proof change | the best later step: one image instead of two |
| **Check the edited file under a temporary name in an image of the whole project,** as the editor does | none | the build reports a file as built whose real kernel section does not exist yet. Step 1 asks for that only for files without declarations | a much larger question of trust |
| **An image per file, made ahead** | none | about 300 GB for Strata | no |
| **Make today's base faster** | 128 | write the snapshot later, replay in parallel to loading | no: the replay alone is longer than the time left |
| **A process that stays alive** | as the best of the above | the same cutting back or renaming, and memory while nobody builds | no |
