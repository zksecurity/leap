# Lane reuse

A build of many modules runs in a [zygote](../../leap/src/build/checkpoint.rs) that has loaded the dependencies, and [forks a lane process](../../leap/src/build/recovery.rs) for each module it builds. A forked lane starts with a fresh allocator heap, an empty translation cache and cold data caches. It writes every page it allocates for the first time and exits after one module. A cold full Mathlib build takes about 340 million minor faults, about 37,000 for each of its 9,211 modules, and much of its kernel time goes to them. Its instructions per cycle are 1.11 where stock Lean's are 1.50, with 3.1 times the page-table walks per instruction, a large share of them where the allocator hands out fresh pages.

A reused lane builds several modules in turn. The second module finds the pages the first one used already faulted in, and the allocator hands out blocks the first module freed. The modules still build exactly as each would alone: stock Lean's per-module semantics hold, and each artifact and message stays what a fresh lane makes.

## What a lane builds

When the zygote forks a lane for a source module and more modules are ready than idle lanes can take, it gives the lane a batch: the module, then further ready source modules whose imports are already installed in the zygote, up to eight. This is how the zygote batches small modules it converts from stock `.olean` files today. The lane builds them in order, in one process, with one frontend slot, one kernel session and one proof loan. The batch leaves each idle lane at least one ready module to claim, so batching never holds back work another lane could start.

The zygote never batches a module that is being retried: after a crash, after an out-of-memory kill, after a solo retry, or for a replay. Such a module builds alone as it does now.

## Building the next module

Each module enters the elaborator as the first module of a lane does. [`enter_module`](../../leap/src/build/driver.rs) and the environment's `new_file` start its file state, and the kernel session begins it with `begin_module_start`. The modules of a batch do not import one another, so each sees what the zygote installed, which is exactly what a fresh lane for it would see. The environment holds the earlier modules' declarations, as it holds every installed module that a lane's module does not import, and scoping by imports hides them.

What a lane keeps between modules is either per module and started again at each module's entry, or a cache whose entries do not depend on which module asked. The reuse depends on that audit of the lane's state. The suites' artifacts and messages, compared with fresh lanes' builds of the same modules, are its check.

After each module but the last, the lane records the committed lengths of its status and trace files, as it does after each module of an `.olean` batch. A crash in a later module then leaves the earlier ones published.

Before each module but the first, the lane checks the memory the machine has free. When it is below a lane's reserve, the lane ends the batch and leaves the rest to the zygote. The zygote takes them back when the lane ends, as it takes back the unfinished modules of a crashed lane.

## Resources

A batch holds one machine slot, as a lane process does now: the lane cap counts it as running until the zygote reaps it. Admission checks fair share and memory when the zygote forks it, and the kernel session's checker count stays what the zygote chose then. The lane writes its done byte once, after its last module, and only then does the zygote end its kernel session and claim its lane again.

The proof pool's loan goes to the first module that takes it. Later modules of the batch run without a loan, with the same detached owner boundaries. A loan for each module would need a fresh socket pair or a generation number and an acknowledged release, so that a late grant or recall never reaches the next module.

## Recovery

When a lane process ends abnormally, the modules it published stay published. The zygote retries its first unpublished module alone and takes back the rest. An out-of-memory kill of a batch makes its module retryable even when the process ran alone, because the earlier modules of the batch may have left the memory it lacked. A fresh solo process for it may fit.

## Measures

The [full-build pairs](../../bench/file-build/mathlib-cold) compare a cold full Mathlib build with and without reuse, under the same binary: wall time, minor faults, kernel and user cycles, instructions per cycle, and peak memory by position in a batch. The other suites' projects compare the same way, with identical artifacts and messages.
