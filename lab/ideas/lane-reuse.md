# Lane reuse

A build of many modules runs in a [zygote](../../leap/src/build/checkpoint.rs) that has loaded the dependencies, and [forks a lane process](../../leap/src/build/recovery.rs) for each module it builds. A forked lane starts with a fresh allocator heap. It writes every page it allocates for the first time, runs the startup a lane process runs, and exits after one module. In a cold full Mathlib build, letting a lane process build up to eight modules in turn takes 8.5% off the wall time. It halves the minor faults, cuts kernel cycles by 38% and user instructions by 5%, and raises peak memory by 57%. User cycles stay the same: the gain is the kernel and startup work of forking afresh, not faster user code.

A reused lane must build each module exactly as a lane forked for it alone would. Stock Lean's per-module semantics hold, and a module's artifact, messages, status and heartbeat outcomes are what a fresh lane makes. A lane process takes a next module only when it can show that the process it hands over is the process a fresh fork would have given that module. Otherwise it ends, and the next module gets a fresh fork.

## What a module inherits from the process

A fresh lane is the zygote's process. Its module enters through [`begin_module`](../../leap/src/elab/lean_meta.rs), which clears the per-module caches of the meta layer, prepares the module's options from its Lake settings, and runs the initializers of the imports the zygote has not initialized ([`run_initializers`](../../leap/src/elab/lean_meta/env.rs), each `[init]` declaration at most once in the process). Then its commands run. [`assert_initializers_pending`](../../leap/src/elab/lean_meta.rs) holds the zygote to running none of them, so that each lane's module sees the initializers of its own imports alone.

So a module's starting process is determined by two things.

- Its initializer runs: the `[init]` declarations it runs, in the order `run_initializers` runs them, the modules it marks as run, and the options it runs them under. This is the module's *initializer signature*. A list of module names is not enough: an import's phases, `inServer` and the environment decide which of a module's declarations run (`Leap.initsToRun`), and an image counts as run even when some of its declarations are left out. The zygote computes the signature with the selection the lane itself uses, from its own pending initializers.
- The state the zygote left: the same for every lane of the build.

What its commands change in the process is the rest: writes to references that existed before they ran, external effects, tasks still running, and the environment and caches the build resets between modules.

## When a lane takes a next module

After a module, a lane takes another only if all of these hold.

1. The next module has the same initializer signature as the module the process already ran. Its initializers then already ran, in the same order and under the same options, and none ran that it does not import. A different signature, even a superset, ends the lane: the order and the options of the extra initializers would differ from a fresh fork's.
2. Every reference that existed before the module's commands ran holds its value from then. The lane opens an [`ST.Ref` undo scope](../../leap/lean-rt/src/interp.rs) once the module's initializers have run, and when the module ends it restores every pre-existing reference the module wrote (`rollback_ref_undo`). An effect the scope cannot undo (`non_undoable`: a pre-existing promise resolved, a cell without a restorable value) ends the lane, and so does a failed restoration. The scope opens before the module's options, package and linter state are applied, and the references the initializers created count as pre-existing. A cell allocated in a scope is local to it even when it is allocated in, or later moves to, the escaped context, and a nested scope hands its enclosing one the cells it could not undo, for the enclosing scope to judge by its own locality.
3. The process is as the module found it: its working directory, its environment variables, its priority, its signal handlers and its standard streams, which the runtime's externs that change them record. A child process not waited for, a foreign library loaded or an opaque foreign effect ends the lane.
4. No task the module started is still running, and its readers, compilation, lints and kernel work have ended before anything is restored or freed.
5. The module built. A failed module, a fault or a cache failure ends the lane.
6. The next module's imports were all installed when the zygote forked the lane, in the elaborator and in the kernel session (with [`extra_imports_for`](../../leap/src/build/checkpoint.rs)), and it imports no module the lane built. A module of a batch never imports another.
7. Neither module is being retried (after a fault, an out-of-memory kill or a replay), and neither converts a stock `.olean` file.

8. No constant the module evaluated first holds state of its own: a reference, a thunk, a task, a promise or a handle. Such a constant goes back to unevaluated at the boundary, in the entry table and in the native code's constant slots, or the lane ends. A check for this looks into persistent objects, since every evaluated constant is one. A thunk that existed before the module and that the module forced ends the lane.
9. The initializers had no observable input or output: no file, directory, path or environment variable read, no output, no handle kept. A module's cache entry records what its initializers read, and a module that ran none of its own would lose those dependencies.
10. No initializer ran after the module's entry (a later `importModules`, a plugin).

Every field of the elaborator, meta, host and kernel state that outlives a module is classified at the boundary by an exhaustive destructuring, as reset, restored or the same for every module, so that a new field does not compile until it is classified.

The suites' artifacts, messages, statuses and heartbeat outcomes, compared with fresh lanes' builds of the same modules over recorded orders, batch sizes and positions, check the rule rather than define it.

## Who chooses the next module

The zygote chooses, at each boundary. A lane that finishes a module asks the zygote for another and waits. The zygote answers with the best ready module the lane can take by the rule above, or with none, and the lane ends. The zygote decides with what it knows then: the ready modules and their priorities, the other lanes' demand, fair share among concurrent builds, the proof pool's loans, and the memory available beside what the lane process now holds. No ready module waits behind another module in a lane, and a lane that frees up takes the highest-priority ready module, as a fresh fork would.

## Resources

A reused lane holds one machine slot, as a lane process does: the lane cap counts it as running until the zygote reaps it. It keeps the frontend slot and the kernel session it was forked with, and the kernel session's checker count stays what the zygote chose then. Its proof loan goes to the first module that takes it. Later modules run without one, with the same detached owner boundaries. A loan for each module would need a fresh socket pair or a generation number and an acknowledged release, so that a late grant or recall never reaches the next module. The lane writes its done byte once, when it ends. The zygote then ends its kernel session and claims its lane again.

## Recovery

A lane records the end of each module's status and trace rows in the same publication that makes the module's checkpoint visible, not in a separate marker. When a lane process ends abnormally, its published modules stay published with their rows, and the module it was building is the first unpublished module it took. Recovery blames that module only when the lane's active record names it. The zygote retries it alone and takes back nothing else, since the lane had taken nothing else. An out-of-memory kill of a reused lane's later module makes that module retryable even when the process ran alone, because its earlier modules may have left the memory it lacked. Stopping the lanes after another lane's cache failure ends a reused lane at its current module, with its published modules kept.

## Tests

Sibling modules forced into one lane in both orders:
- one imports a linter, option or attribute provider the other lacks;
- both import an initializer that creates an `IO.Ref`, one writes it and the other reads its initial value;
- one changes the working directory, and the other reads a relative path;
- a shared initializer throws;
- the first fails;
- duplicate declaration names, each module calling its own definition, and the earlier module's declarations invisible to the later one's kernel session;
- one imports a provider plainly and the other with `meta`;
- a shared initializer reads a file, which then changes, with the module cache on;
- a lazily evaluated constant holds an `IO.Ref`, and another a thunk;
- one forces a thunk an initializer created;
- a proof reader retries inside a command;
- one calls foreign code;
- macros and options.

Each must build as it does in a fresh lane. A lane must end where the rule says. Interruptions on either side of a module's publication, during it, and by a peer's cache failure leave no row or trace missing or duplicated, and blame no published or untouched module.

## Measures

The [full-build pairs](../../bench/file-build/mathlib-cold) compare a cold full Mathlib build with and without reuse, under the same binary, in both orders: wall time, minor faults, kernel and user cycles, instructions per cycle, lane processes started, and peak private memory and faults by position in a lane. The other suites' projects compare the same way, with identical outputs. A fresh fork per module whose heap is populated in bulk is the comparison that keeps isolation by construction.
