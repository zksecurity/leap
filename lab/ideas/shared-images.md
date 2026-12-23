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

The second can be left out. Loading modules one by one costs the elaborator little: with step 1, loading 393, 556 and 792 modules for the root file took 0.13, 0.18 and 0.29 s in three Strata builds, about 0.35 ms each. So the kernel's replay is what has to be prepared before the edit.

## Proposal: a few images, each for many files

Give every file a height: 0 if it imports nothing from the project, otherwise one more than its highest import. An image holds all modules below some height. It serves every file at that height or above, because it contains neither the file nor anything that imports it. The build replays only those imports of the file that the image lacks.

Few images are enough. This is counted from the import graphs, for an edit in each file of the project, with the cuts placed where they leave least to replay:

| Sections to replay, mean / 90% of files / most | no image | 1 image | 2 images | 3 images | 5 images |
|---|---:|---:|---:|---:|---:|
| Strata, 946 files | 128 / 265 / 862 | 36 / 101 / 417 | 18 / 43 / 275 | 11 / 25 / 169 | 5 / 10 / 93 |
| Clean, 275 files | 34 / 61 / 178 | 10 / 24 / 111 | 6 / 12 / 103 | 3 / 8 / 35 | 2 / 6 / 15 |
| CompStark, 207 files | 39 / 87 / 206 | 14 / 34 / 95 | 7 / 16 / 59 | 5 / 12 / 50 | 3 / 6 / 21 |

With three images, 90% of the files in Strata have at most 25 sections left, about 70 ms. The cuts are computed from each project's own graph.

**Using them.** A build takes the image that leaves least to replay, starts the elaborator from the dependencies alone and loads the other modules one by one. No base is packed for an edit. Whether repeated edits still want one is measured (check 1 below).

**Making them.** A helper process starts from the dependencies' image, replays the project's sections in order of height and writes an image at each cut. The images are nested, so one pass makes all of them. In a long build it runs alongside, as modules finish. After a short build it runs at low priority once the command has ended, and stops when another build starts.

**When they go out of date.** An edit that importers can see changes the edited file's artifact and those of the files above it. Today an image with an outdated module is refused. With step 1 that is stricter than needed: the kernel refuses a module name twice, but it only gets modules that the build has to check, or that those import. An image can therefore hold outdated modules that no such module needs. Edits that importers cannot see, such as a changed proof, make nothing outdated (#592).

The table shows 400 simulated edits in Strata, *all* of them seen by importers, most of them close to the previous one:

| The helper runs after a build that replayed | replayed per edit, mean / 90% | sections the helper replays per edit | images written per edit |
|---|---:|---:|---:|
| (never) | 146 / 419 | – | – |
| more than 100 sections | 86 / 249 | 217 | 0.9 |
| anything, if an image is out of date | 16 / 36 | 396 | 1.5 |

The last row keeps first edits fast and costs about 1.1 s of processor time for the replay plus the writes, after the command. Today the measured session writes 0.8 images per edit, while the user waits.

## The situations asked about

- **First edit in any file, images up to date:** the "ready" column plus the sections left (30 ms on average in Strata) and the elaborator's loading of the file's imports (45 ms on average, 0.3 s for a file that imports everything). Expected in Strata: 1.5 s.
- **After a pull:** the first build has to rebuild what the pull changed; images below the lowest changed file still serve it. The helper then renews the others. An edit after that is like any other.
- **After a dependency change:** every image rests on the dependencies, so all are made again. The whole project is rebuilt in this case, and the helper runs alongside.
- **An edit before the helper is done:** it uses the images that are finished. In the worst case it replays the file's imports, as with step 1 alone, but without packing a base.
- **An edit that rebuilds many files above it:** the rebuilt files need their other imports in the kernel too. If all files above are rebuilt, 240 sections remain on average in Strata instead of 464. This is where the proposal is weakest. Such builds are long, and part of the replay runs beside the elaboration.
- **First use after an edit** (an executable, a test, another project importing this one): it needs the current version of every module, so it takes the highest image without outdated modules, or a renewed one. It no longer packs a base for the whole project.

## What it costs

| | |
|---|---|
| Disk | Three images: about 1.2 GB for Strata (350 to 470 MB each), about 1.7 GB for Clean if its images are as large as the one it has now (570 MB). CompStark has more dependencies and is not measured yet. Today a project in use has up to four such images and several bases with images of their own, so for one project it is about the same. Today's limit of four images covers *all* projects; it has to become a limit per project, with a cap on the total. |
| Disk writes | 1.5 images per edit seen by importers, about 650 MB in Strata, if the helper always runs. |
| Memory | The helper holds one kernel environment while it runs. Estimate for Strata: 0.5 GB, most of it file pages. Nothing stays resident afterwards. |
| Cold build | The helper replays the project once (Strata 2.3 s, Clean 0.6 s, CompStark 0.7 s, all on one core) and writes three images at about 1 s each. If this runs alongside, the command does not wait for it. To be measured. |
| Idle processor time | As above after each edit seen by importers, 2 to 5 s for Strata at low priority. None when nothing is out of date. |

## Other ways

| | Left to replay | Needs | Verdict |
|---|---|---|---|
| **Shared images by height** | 11 (Strata, mean) | step 1; a helper after the command | proposed |
| **One image of the project, rebuilt modules under new names** ([edit-base.md](edit-base.md)) | none | a version in every kernel module name: a new artifact format, all caches made again, more repacks after comment edits | the complete solution, at a much higher price; it was put on hold for that |
| **One image, cut back to just before the edited file** | none for the file itself | loading part of an image. The kernel's rollback stops at the loaded image, and its proof assumes that a loaded image is exactly one written before. So the kernel and its proof change | the best later step: one image instead of three |
| **Check the edited file under a temporary name in an image of the whole project,** as the editor does | none | the build reports a file as built whose real kernel section does not exist yet. Step 1 asks for that only for files without declarations | a much larger question of trust |
| **An image per file, made ahead** | none | about 300 GB for Strata | no |
| **Make today's base faster** | 128 | write the snapshot later, replay in parallel to loading | no: the replay alone is longer than the time left |
| **A process that stays alive** | as the best of the above | the same cutting back or renaming, and memory while nobody builds | no |

The speed worker's halfway image is the one-image column of the first table, and their writer that outlives the command is what the helper needs. The two should become one mechanism.

## Checked in the code

1. **An image may hold modules the build doesn't use.** Yes: `find_covering_kernel_in` (`checkpoint.rs`) accepts them, and the module view hides them.
2. **An image may hold outdated modules.** Not today: any selected module with another artifact rules it out. The rule has to use the modules the kernel will be given, a set that the step 1 prototype already computes. If a module outside that set is needed later in the build, for a repack or after a failed restore, the build has to start again without the image, as #592 does for its baselines.
3. **One image can serve different elaborator bases.** No: its manifest names the exact base (`base_artifacts`). That is why the images rest on the dependencies alone and the edit packs no base.
4. **The kernel's guarantee holds.** Each image is written by the kernel from sections it accepted, and loaded unchanged. This is what the proof assumes today.
5. **The elaborator over a larger base.** Not needed. Today's code avoids bases with modules a file does not import (`common_ws_prefix_hits`), and the proposal leaves that alone.

## Checks before building the rest

1. **The elaborator's cost without a base,** on Strata, Clean and CompStark: first and repeated edits with an image ready and the elaborator starting from the dependencies. If a repeated edit gets slower, a base is still made after it, by the helper. This decides whether the proposal reaches the "ready" column.
2. **The helper's cost:** a cold build with and without it, its memory, and a session of 50 edits.
3. **Results:** the same artifacts and messages as without images, for an edit in every band, after edits that make images outdated, after a pull, and when the helper is killed or two builds run at once.

## Questions for the panel

1. Is a helper that runs after the command acceptable, at low priority and only when an image is out of date?
2. Is the rule in point 2 of "Checked in the code" sound: an outdated module in an image does no harm if no module given to the kernel needs it?
3. Three images, or fewer with more left to replay?
