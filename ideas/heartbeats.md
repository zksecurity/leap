# How leap counts heartbeats

Leap's heartbeat count (`IO.getNumHeartbeats`, the `maxHeartbeats` and `synthInstance.maxHeartbeats` budgets) measures leap's own work and stays at or below stock's for the same elaboration. This is the metric `bench/gate/heartbeats.tsv` and WORKER-RULES' heartbeat rule refer to; a change of a heartbeat site moves the count toward it.

## The result in six lines

1. A heartbeat in leap is a fixed amount of leap's own work. Lean code counts the allocations stock's runtime counts, one heartbeat each. Native code counts one work unit per step it executes, and a fixed number `C` of units is one heartbeat.
2. No conversion factor and no charge is fitted against stock's counts, and no site has a weight. What comes from stock is the definition of a counted allocation. The four step constants (160, 35, 5, 26) and the re-charging of cache hits go.
3. The count is a function of the source, the imports, the options and leap's version: no clock, no hardware counter, no dependence on lane scheduling.
4. "At or below stock" is a gate on the compatibility corpus, per aligned scope that completes on both sides. An excess is a performance bug in the path that spent the units; the fix is less work, never a smaller charge.
5. The kernel keeps its own step count and budget, as stock's kernel does. Stock exposes no kernel count, so that one is not compared.
6. Two things are not promised: that leap is below stock on every possible program, and that leap times out where stock does.

## What stock counts (Lean 4.35)

- `IO.getNumHeartbeats` is a thread-local counter. `lean_alloc_small_object` increments it, for every size: constructor objects, thunks, tasks (and the task implementation cell), promises, references, external objects, big-number cells. `lean_alloc_object` does not: closures, arrays, scalar arrays and strings are free. The C++ structural equality of terms adds one per pair of nodes it compares past its fast exits and its cache (`kernel/expr_eq_fn.cpp`). Lean code can read and set the counter; `IO.addHeartbeats` is a read and a set.
- A budget is `now − origin > max` on that counter, with natural-number subtraction, a strict comparison and 0 for no limit: `maxHeartbeats` (×1000) from a command's start, `synthInstance.maxHeartbeats` from an instance query's start, an asynchronous task's from its own start. It is tested where the code calls `checkSystem`. A core timeout is a runtime exception ordinary `try` does not catch; a typeclass timeout becomes an ordinary "failed to synthesize" error, which elaboration can recover from.
- The kernel has a second counter: one per `check_system` call, on its own thread-local, against the maximum `addDecl` passes. It has no public getter, and that budget does not spend the public counter. A kernel check run synchronously on the elaborating thread still allocates into the public counter.

So stock's count stands for work by counting allocations, with one explicit addition where its authors met an allocation-free loop that mattered, and it is zero on any other work that allocates nothing.

## The rules

**1. One counter per thread, in work units.** `IO.getNumHeartbeats` is `floor(units / C)`; the counter is kept as whole heartbeats in 64 bits and a remainder below `C`. A budget test is stock's test on the visible values: `visible_now − visible_origin > max`, natural subtraction, strict, 0 unlimited. A set to `n` makes the whole heartbeats `n mod 2^64`, as Lean's conversion does, and the remainder zero; an add is a read and a set, as in Lean. Those are transfers through the public interface, which stock's own code uses (`withRestoreOrSaveFull` adds a saved count back, `wrapAsync` adds the parent's spent prefix to a child after taking its origin), and they are kept apart from executed work: a monotone tally of executed units sits beside the visible counter for diagnostics. Charges posted in batches are flushed before every read, budget test, task boundary, set and callback into Lean code.

**2. Lean code: stock's allocator family, `C` units each.** lean-rt counts an object when stock's runtime would: by kind, at the point the object is made, whatever its size and whichever tier or entry point made it (interpreter, native code's inline allocation, the C interface, a Rust primitive). Constructor objects, thunks, tasks and their implementation cell, promises, references, externals, big-number cells count; closures, arrays, scalar arrays and strings do not. One event has one owner on every path. In-place reuse and scalars count nothing.

**3. Native code: one unit per work item executed.** A unit is charged when an evaluator, a traversal, a lookup or a work queue consumes one item: a unification pair processed, a `whnf` transition taken, a node visited by a traversal, a probe of a table, a step of a typeclass generator or consumer, a recursive comparison dispatched. The term store charges one unit for a lookup and one more when it makes the node. A primitive that consumes many elements at once charges `blocks(n)`: `n` is the bytes of its logical input that it reads (64-bit words counted as 8 bytes each), summed over the whole traversal whatever chunks or vector widths the implementation uses, and the charge is `ceil(n / 64)` units once, 0 for an empty input, the prefix actually inspected when it exits early. A wrapper that only delegates charges nothing. A cache hit costs the inspection done, not the computation saved.

**4. The increment is private.** Algorithms cannot add a number to the counter. They go through a closed set of primitives: the term store's constructors, the shared traversal and transition dispatch, the work-queue operations, `unit()` for one item and `blocks(n)` for a bulk primitive's element count. There is no API that takes a constant.

**5. Scopes and owners as in stock.** A command, a child proof or realization, a typeclass query and a task each have the origin stock gives them. Import work (an extension's state built at first read, a header's processing) is owned by the import and spends no command's budget; work on the current module's own entries is the command's. Each piece of work is counted once, by its owner. Renaming work as import, moving it to a worker process, or batching it differently does not change who owns it.

**6. Reproducible.** No measured quantity enters the count. A cache whose hits change a count has deterministic contents for a given module: an immutable prefix built in a canonical order and charged once to its own owner, with module-local or task-local overlays. A cache whose contents depend on which lane ran first is scoped that way or removed. An ordinary cache never replays a recorded cost; the only transfers of a count are the public ones of rule 1.

**7. The kernel is separate.** Its budget counts its own inference, reduction and conversion steps and only rejects. It does not spend `IO.getNumHeartbeats`, and since stock has no getter for its kernel's steps, it is not compared with stock.

**The boundary of rule 3.** Units cover the native primitives and the engine. A Lean program that loops without allocating, interpreted or compiled, advances nothing, exactly as in stock, and foreign code is not metered. Cancellation and recursion limits are independent of the count and stay.

## The scale `C`

`C` is how many native units stand for the work lean-rt does per counted allocation when it runs Lean code. It is a convention fixed once: the instructions lean-rt spends executing Lean code divided by its counted allocations, over the instructions native engine code spends divided by its units, both measured in leap on the compatibility corpus on the reference VM and build, as a ratio of disjoint totals (native callbacks and primitives' own work are not on the Lean side, Lean code called from native work is not on the native side; runs are not clipped by a budget that depends on the candidate `C`), rounded to a power of two, at least 1. If a denominator is zero or the attribution cannot be made, `C` stays undecided and nothing is switched. The procedure, the machine, the build, the input mix and the result are recorded with the constant, and the constant carries a metric version. It is chosen before anyone looks at leap against stock, it is the same for every site, and it is not refitted when a gate fails. Only the orchestrator changes it, with a new metric version.

It makes no claim per path: a unit on one path can cost several times a unit on another. It keeps the two kinds of counted work on one scale on average, so that native work is not counted an order of magnitude dearer than the same machine work done by Lean code.

## The checks

| | check | kind |
|---|---|---|
| G1 | A set of Lean programs whose counted events are identical by construction (allocation families, composite helpers, read, set, add, task hand-over) reports exactly stock's count, interpreted and compiled | gate |
| G2 | leap ≤ stock on every aligned scope that completes on both sides. A row is keyed by module, source span and ordinal (several commands can share a line), with the commands a command generates folded into its one inclusive row, and a row for a command is a claim about that command, not about each declaration in it. Scopes: commands, child proofs, and typeclass queries taken from the union of near-limit queries on either side, all timeouts and all recoveries that diverge. No percentage, no aggregate. Scopes that complete on one side only, or that have no partner, are reported in their own rows | gate, with the excesses of the day the gate starts listed as debt, each with an owner; no new excess and no growth of an old one |
| G3 | The same module gives the same counts with 1 and 8 lanes, on two machines, in debug and release | gate |
| G4 | For each family of native work: a test whose allocation-free input of length n makes the count grow with n, and cases for the empty input, a hit, a miss, backtracking and an early exit | gate for a new family |
| G5 | The inventory of calls into the primitives of rule 4 (infra's charge-site record). A new raw increment, or an argument that is not one item or an element count, fails | gate |
| R1 | Instructions per unit by path, and instructions per counted allocation for Lean code, on a fixed VM | report. A large change on one path between two runs, or a path far from the others, gets a written finding: a missing unit, a step that should be several, or legitimate variation in the cost of an item. It never becomes a weight, a change of `C` or an added charge |

G2's stock side is bracketed at matched origins with as little instrumentation as possible; a profiler trace allocates and can change what it measures, so traced numbers are checked against an untraced control.

## When leap counts more than stock

In this order: the join and the instrumentation (same span, same options, same task policy, linters on both sides); the scope (work attributed to the wrong owner); a difference in what the elaboration does (another search order, a cache stock has); then extra work on the path. The meter is changed only when an event's definition or implementation is shown wrong, and then globally with a unit test. Otherwise the path is made cheaper. If stock counts nothing for the work (an allocation-free primitive), the count stays honest and the orchestrator decides the conflict; a counter that clips itself to stock, or waives work, is wrong.

## The change from the earlier count

| earlier | now |
|---|---|
| lean-rt counts every allocation of up to 512 bytes (`obj.rs` `raw_alloc`, `permanent_alloc`, native inline allocation), so closures and short strings count and stock's do not; `capi.rs` `lean_inc_heartbeat` is empty | rule 2, in place: `obj::count_object` at the constructors of the counted kinds (constructor objects, cells for thunks, tasks, promises and references, externals, big numbers), the native inline constructor allocation, and the C interface's `lean_alloc_small_object_core` and `lean_inc_heartbeat`; `raw_alloc`, `permanent_alloc` and `lean_alloc_object` count nothing. G1's first fixture is `elab/tests/fixtures/heartbeats_count_allocation_families.lean` |
| one heartbeat per new term node, added at reads (`Meta::heartbeats`, `local_len` growth) | units charged in the term store when it works, one source of truth across rewinds |
| `DEFEQ_STEP_HEARTBEATS` 160, `WHNF_STEP_HEARTBEATS` 35, `WHNF_NOOP_HEARTBEATS` 5, `AC_LT_STEP_HEARTBEATS` 26 | deleted; the steps charge units |
| `charge_recomputed`, `whnf_cost` | deleted |
| traversals, instantiation, type inference, level arithmetic, discrimination-tree matching, the elaborator's loops: uncharged | units through the shared primitives. In place as a diagnostic beside the count: `elab/src/units.rs` (`unit`, `blocks`, per path) at the term store's lookups and new nodes, the shared traversal cache's probes, whnf's steps and cache probes, unification pairs and binders, inference nodes and binders, typeclass search steps, discrimination-tree matches with their visible candidates and insertion key nodes, and term order steps; the command profile reports them per command, and `elab/src/meta/unit_tests.rs` holds G4's tests. The elaborator's own loops are not covered yet |
| budget tests on raw counts | rule 1's visible arithmetic |
| the fixture test "within about 15% of stock" | G2 |
| `instr::charged_tools`, `kernel::worker::charge` | unchanged: they attribute hardware profiling, they are not heartbeats |
| import work done at a command's first need excluded only the meta layer's allocations; lean-rt's name cache counted its misses; instance answers and candidates survived across modules of a lane | `Meta::import_work_begin`/`import_work_end` take allocations, term nodes, charges and units back out of the command; the runtime's cache objects are not counted; instance answers and candidates start empty in every module (rules 5 and 6) |
| a lane process's history reached a module's count: terms persisted by the modules it ran before, or decoded from imported constants as they were first needed, were found without being made; the instantiation memo dropped entries on collisions that depend on term numbering and on earlier declarations; conversions of Lean terms and constant instantiations outlived the module; lean-rt computed a module's constants at their first use, in whichever command needed one first; the bridge's objects for persisted terms were made once per process; the discrimination tries hold the entries of every module the process loaded, filtered by visibility only at the leaves | a declaration's first use of any persisted term it did not make counts as making it (`Exprs::note_persisted_use`), as it would have made the term had it not been persisted; the instantiation memo is exact; the shared traversal cache still drops entries on such collisions, which changes no heartbeat (a traversal done again makes no node) but does change its traverse and store units, so it is made deterministic before units enter the count; conversions, constant instantiations kept across declarations, instance answers and candidates start empty in each module; computing a compiled module's constant counts nothing (stock computes it at the module's initialization); the objects the bridge makes to present engine terms to Lean code (handles, level lists, literals, metadata) count nothing: they are leap's mechanism, with no stock counterpart, since stock's Lean code holds the terms themselves, and what counts for those terms is the engine's units for making them; a discrimination-tree match counts one unit and one per visible candidate, and what it does inside (its probes, the keys it computes on the way down and their reductions) counts nothing (`Meta::uncounted_match`). That interim count leaves out the probes into visible branches that end in a miss; once each module's tries hold only its imports' entries, a match's probes are counted again (rule 6) |

Order: (1) rule 2 and G1, which stand alone and may already lower leap's count on Lean code; (2) the native primitives and their units, counted beside the old count as a diagnostic, with G4's tests; (3) `C` measured and pinned; (4) the visible counter switched, the constants and the re-charge deleted in the same change, G5 on; (5) the paired table by scope, the debt list, G2 and G3 in CI. The old constants are not removed before the unit count covers the four paths they stood for, so that an unbounded search such as `acLt` always has an advancing budget.

## For someone writing new code

- You cannot charge a number. If your code builds terms, traverses through the shared visitors or runs on the work queues, it is counted already.
- A loop or a recursion of your own that does none of those calls `unit()` once per item, or `blocks(n)` once for a bulk operation. No loop without a unit on its path.
- A new family of native work comes with G4's growth test.
- If a declaration counts more than stock, find the work. Do not look for a constant.

## What is realistic

- **Dominance over stock is checked, not proved.** Stock's `ByteArray.hash` reads any number of bytes for zero heartbeats; any meter that charges work is above it eventually. Different algorithms, caches and search orders give no event-by-event correspondence either. The claim is "every comparable scope we test is at or below stock", and untested inputs are reported as untested.
- **Timeouts will not coincide.** A count of leap's work is not stock's count. A search near its budget can end on different sides in the two, in either direction, and because a typeclass timeout is recoverable, the elaboration after it can differ. Nine Lean tests assert a timeout; each is inspected for whether it tests the mechanism or a threshold. Only the orchestrator approves a documented exception, and the budgets in compatibility inputs are not edited.
- **Not every operation advances the count.** Allocation-free Lean loops and foreign code do not, as in stock.
- **The unit is a model.** One unit is one executed item, not a fixed number of instructions. R1 shows how uneven it is; the remedy is finer units, and beyond that the unevenness is stated, not hidden.

## What is measured, and what the first data will test

Measured:
- **The allocation baseline** (the Mathlib worker, an `#eval` fixture, both sides interpreting the user code; `mathlib-answers.md`). Leap counts 2× stock where the program allocates closures or short strings (20,000 against 10,058 for a list of 10,000 closures; 19,872 against 10,032 for `map toString`), near stock on constructors and big numbers (10,000 against 10,039; 10,002 against 10,052), and below on in-place array and string growth (7 against 90). These are whole-program totals over different compiled helpers, so the small differences are not G1's business: G1 demands exactness on controlled, identical events. With rule 2 the 2× cases count as stock's (10,000 against 10,058 for the closures, 10,000 against 10,032 for `map toString`) and every case of the fixture is at or below stock.
- **The grh-compact case** `(0 : 𝒪[LocField w]) = 0`. Both sides time out on the first `0`'s instance search. Stock times out again on the second; leap's second search succeeds under the same budget. Both reuse cached answers from the first attempt, and an isolated search for the instance fails at a budget of 40,000 and succeeds at 80,000 on both, on the grid tried. It shows that a typeclass timeout is control flow elaboration recovers from, and why totals taken after the two sides diverge cannot be used to set a scale.

To be tested:
- Native paths counting below today's constants, which were set to stock's allocations per step. The two parked grh-compact modules (typeclass timeouts in `KummerLine` and `WitnessCocycles`) are the first place to look. A scope that times out on one side is not an excess: it enters the debt list only if there is a jointly completed comparable scope.
- Whether leap's count depends on lane scheduling today, through a cross-declaration synthesis cache. The worker's two-pass comparison says.
- What a search that fails by timeout costs. With `C` fixed a work item still has no fixed time, so matched failed searches are reported with their counts and their instructions on both sides, and nothing is claimed in advance.

## Decisions

1. **The scale.** Astra: one tick per unit and per allocation, by convention, no denominator from a corpus. Fable: `C` units per heartbeat from a leap-only measurement, because at one to one the same machine work counts about an order of magnitude more natively than as Lean code, and a faster native port could then exceed stock. Settled: one `C`, as a scale convention fixed once before the paired data is consulted, pinned with its procedure, never refitted; and Fable's claims that the count then says "more machine work" per path, or that a budget buys the same machine work, are dropped: a ratio of two means says neither.
2. **Budget arithmetic.** Fable wrote that budgets compare units. Astra: stock's test is on visible values with natural subtraction, and `floor(now/C) − floor(origin/C)` is not `floor((now − origin)/C)`. Settled on stock's test on visible values.
3. **A check from below.** Fable wanted a gate: leap's instructions per unit inside a band around the corpus mean. Astra: an optimization changes instructions and not units, the mix of work gives real outliers, and a band neither proves coverage nor prevents small gaming. Settled: a report with written findings (R1), with coverage carried by the closed increment, the growth tests and review.
4. **Scheduling-dependent caches.** Fable allowed a hit from outside the module's history to charge its recorded cost. Astra: no replay; deterministic contents and an owner, or no cache. Settled on Astra's rule.
5. **Predictions.** Fable stated that native counts fall far below stock's and that failing searches cost as much work as stock's. Astra: unmeasured, and the direction of a timeout difference is not determined. Settled: they are things to test, listed above, with nothing claimed in advance about a failing search's cost.
