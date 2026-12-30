# Pull request checks

Open a pull request against `main`. When the PR's branch is in this repository, every push starts the checks of the new head within a minute, once per commit; a newer push cancels the checks of the older head. A draft PR runs no checks; marking it ready for review starts them at its head. A PR from a fork runs once a maintainer approves its head commit in a review, and each new push waits for a new approval. The checks run the PR's own CI plan and scripts (`bench/ci/pr.json`, `bench/ci/job.sh`) on its merge with `main`, each job on a fresh VM without credentials, so a change to the CI is checked by the PR that makes it. GitHub shows the results on the tested commit. A PR lands through GitHub's merge queue: queued (`gh pr merge --auto --merge`), the queue checks its merge with the queue's current head, and GitHub merges it once both checks pass.

- **Leap / Internal CI** runs the landing guards and compilation check on the PR's head. In the merge queue it also runs the [CI gate's shards](bench/gate) on the merge it lands: Lean core, Lean tests, Rust tests, selected CompPoly, CompStark and Aeneas modules with their imports, and the elaborator's checkpoint and fixture tests (`leap/tests/checkpoints.rs`). A checkpoint test whose new fixture has no stock export yet is unchecked until validation makes it. A failed check identifies the failing stage or tests.
- **Leap / CLI smoke and performance** runs in the merge queue, on the merge it lands (the PR's head shows it as such). It tests native calls and invalidation, then measures `leap build` on a [small project](bench/leap-build/root) after an edit and again with no changes. After one unscored pair, four pairs alternate the base and proposed merge on one VM, with separate caches. Its summary shows the median elapsed time and peak memory (the build's cgroup's `memory.peak`) of each build, and its status names the changes beyond noise. A regression found where one arm's four values vary too much is measured again once, and the second set is judged.

A performance regression fails the second check when both the medians and at least three pairs exceed both thresholds. Wall time must grow by more than 10% and 50 ms. The edited build's memory must grow by more than 3% and 16 MiB. The unchanged build's memory is reported but not judged: it takes one of two levels from trial to trial. Ask the maintainer for the raw measurements or additional failure diagnostics.

[POLICIES.md](POLICIES.md) covers how leap is versioned and branched and what compatibility with Lean means for a change.

# Cached packages

`leap cache get` serves the packages listed in [`release/cached-packages.txt`](release/cached-packages.txt). To get a package cached, open a pull request that adds its line there. [release/README.md](release/README.md#binary-cache) explains what the line holds, what the builder does and when the cache appears.

# Changelog

A change that users notice gets its entry in a new file, `changelog.d/TOPIC.md`, named after the branch or the topic. Don't edit [CHANGELOG.md](CHANGELOG.md) for it: the files of two pull requests never conflict. Leave the files of other changes as they are.

The file has one entry or more, each on one line:

```md
- `leap cache get` in a project that depends on Mathlib is about 1 s faster: 13.4 s instead of 14.5 s for a new project (#1408).
```

Say what is different for a user, and before what. Details can follow below an entry, as indented lines that start with `- `. A release moves the entries into its section of the changelog. It marks one with `**4.37 only**` when just that Lean version's release has it.
