# Parallel elaboration within a module

The command thread advances in source order. Each command leaves a version of the environment and work that can finish later. The next command needs the parser extensions and scope changes of its predecessor. It can often proceed with a theorem's statement while the proof and its kernel check are still running.

## What a command publishes

[CommandState](../../leap/src/elab/command_state.rs) holds persistent scope and declaration metadata. The elaborator, editor restart points and deferred linters can each keep their own view. An editor restart also saves the parser and kernel checkpoints. A linter needs the command's options, quotation context, messages and info trees. It can ask for the trees after elaboration has advanced.

A term refers to a constant by name. Its environment version selects a particular [installation](../../leap/src/env.rs) of that name. A theorem occupies one slot from its signature onward. A later proof can cite the theorem using its type. Inspecting its proof or looking up a nested declaration can force the body. Restoring an older environment hides later installations and preserves completed work on earlier ones. Metavariable assignments have a separate restore boundary.

An ordinary definition elaborates its body in order. Even a definition with an explicit type can affect the very next command through reduction. A declaration's kernel check can overlap subsequent elaboration. A synchronous kernel query first submits the earlier declarations visible in the selected branch, in order.

## Running a proof

The [proof job](../../leap/src/elab/lean_meta/proof_worker.rs) captures its input at the signature. The command thread and proof workers run the same body elaborator. Each job has its own binders, assignments and branch of the name generator, including the names used to convert info trees. The number of workers and their completion order cannot choose these names.

A [command runtime](../../leap/src/elab/lean_meta/command_runtime.rs) shares imported code, initialized values and a [read-only view of the command's environment](../../leap/src/elab/lean_meta/env/realize/reader.rs). The worker has a private interpreter stack, elaborator and working storage. [Branch terms](../../leap/src/branch_terms.rs) refer directly to the shared prefix. Only the local part of a term graph needs translation. The worker returns its proof, auxiliary declarations, extension changes and diagnostics. The command thread installs a shared realization once, even when two proofs produced it.

Workers stop before performing an external effect or changing an initialized reference. The command thread waits for readers to release the affected state, discards interrupted attempts and resumes those bodies in order on their original versions. A failed proof leaves its signature available to later commands. Each command owns its diagnostic tasks and kernel answers. The [build driver](../../leap/src/build/driver.rs) publishes them in source order and waits for kernel checking before exporting a successful module.

Compilation and command linters have ordered effects. When they use workers, they share one queue within the same pool. The [compiler](../../leap/src/elab/lean_meta/compilation.rs) uses the name generator reserved when its batch was queued. It returns extension edits, compiler state and task messages before the declaration's final checks. A [linter](../../leap/src/elab/lean_meta/lint_worker.rs) runs on its command's view after the relevant kernel results are available. The next stateful linter also needs the preceding linter's effects.

## Sharing build capacity

The [admission rule](../../leap/src/build/completion.rs) estimates useful overlap from completed theorem bodies. It counts only work that can run together before a barrier or the source-order publication limit. It discounts the cost of transferring each job, excludes the largest single overlap and uses the remaining source span to estimate how much work is left.

Admission selects the proof boundaries from the file and its elaborated prefix. The [build supervisor](../../leap/src/build/recovery/budget.rs) separately chooses where to execute that work. It accounts for module lanes, kernel threads, the requested job limit and available memory. Ready modules have priority. A long import chain breaks ties between requests for spare capacity. A standalone file build registers with the same machine-wide pool.

A reader takes one body at a time. When the graph widens or memory runs short, the command thread stops assigning bodies, joins the readers and returns their slots. Completed results keep their publication positions. A disconnected lane stays charged until the supervisor reaps it. The command thread can finish the module on its own.
