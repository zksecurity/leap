# The linked kernel and its host

**Signed by the Astra reviewer and the Fable reviewer.**

2026-12-05 — These signatures cover the host execution graph and the session worker amendment, extraction and executable inventories, checkpoint identity, delivered worker outcomes, native arithmetic and its verifier frame, and the two returning witnesses. The reference extraction is Rust `574a24aeff` at proof image `c3abae55a7`. The mutable cancellation poll is at Rust `1d988be105` (`CancelToken::poll`, `limits.rs:45`, called once, by `Budget::beat` at `:116`). The implementation pin for the affected equations is the production image regenerated and stamped at that revision. The operational interpreter and its two adequacy theorems follow the consuming equations and witnesses.

Milestone 4 connects normally returning executions of a particular deployed kernel to the [session](session-interface.md) and [module](module-interface.md) theorems. Those theorems start at a returned call graph. Here the graph must include the execution of the extracted body, the interpretation of each foreign call at its actual invocation, and the mutations and moves at the public boundary. The two closed returning witnesses use the same interpretation. Semantic obligations about declarations, external sections and query operands remain in the positions fixed by the earlier milestones. The image extension adds operations to this same graph.

## Build and alphabet

Use the Rust consumer surface at `574a24aeff`. Identify a linked instance by the immutable Rust source tree and crate inputs, target and compiler, Charon and Aeneas versions, translation flags and patches, Lean toolchain, generated source digest, and the definitions implementing its external templates. Keep a separate stamp for each deployed executable and invocation mode. It includes the manifest and lock, binary digest, effective profile, features, CPU, layout, overflow, debug and panic settings, codegen units, LTO and PGO inputs. An elaborator worker re-executing the CLI can share a binary stamp; the dispatcher and its worker have different entry paths. For standalone export checking also stamp the kernel binary compiled from its own manifest. A successful build of a library with a different owning profile supplies its own instance only.

The kernel-image stamp, linked definitions and compiled executable inventories are three inputs to the correspondence. The whole unpatched extraction in `c3abae55a7` stamps Rust `574a24aeff`, source digest `d1891534b82cf93e345b496644dbe3d741c70d22d73c30b0cc2eaaaf02a5c988`, generated digest `ba5ff916b9a9b86e47552888f3396a2084c445d1e05195ac29e0afcf369a4e36`, Charon `90d3f8dc`, Aeneas `03c159c3` and Lean `v4.36.0-rc2`. Recheck every transported lemma, including reachable callbacks, model definitions and observers, against that generated tree. This stamp identifies the proof input. Executable correspondence and closure discharge are separate deliveries.

For each mode start the inventory at its actual compiler-resolved consumer roots. Follow indirect targets, monomorphized callbacks and error closures. At the kernel boundary record the operation and argument/return projection. Re-enter the body to inventory its internal dependencies. The elaborator, its worker and the `leap` CLI give `LeapAlphabet b`. The standalone NDJSON checker and its `snapshot EXPORT` mode give a separate extension. Register pool creation/binding and `with_limits` as host effects on the enclosed calls. Include the six lifted naming/inspection cases and the seven additional module cases of the module interface. Snapshot and reader roots can be inventoried before their logical proofs. The deployed corollaries use the predicates `SessionScope` and `ModuleScope` defined below. A missing operation in the inventory would invalidate the coverage argument even if the Lean call type happened to contain it.

## Execution and projection

Let `s` range over concrete model states, including process identity and incarnation, object store, thread-local scopes, checking pools, channels, atomics, open file/mapping identities and owned ABI handles. A value of type `Input` in the session call graph is a projection of this state. For a stateful call retain the returned receiver and the state of surviving aliases in this projection. An execution is parameterized by one legal host schedule for its whole duration. The schedule can supply environmental choices such as a channel delivery, an atomic read or an I/O result at their legal program points. The executed Rust branches determine the kernel verdicts.

Use two presentations. In the operational one, one enabled thread takes one step of the linked code or of a primitive, with an explicit continuation for an outstanding callback. In the equational one, a core consumes the replies recorded by that execution on its own lane. The order and identity constraints on those replies are checked by a common process history. Below, identifiers naming generated types abbreviate their full names at the stamp.

`HostRep b s st` is the following boundary relation.

| Component | Equation |
| --- | --- |
| Inputs and tokens | A live ID names its unique allocation or token-creation event. Lookup returns its current projected value. Moves consume caller possession according to the signature. A borrowed checkpoint remains usable as an argument after a refusal or a successful borrowed commit. |
| Checkpoint owners | Each materialized owner is associated to its actual process and successful atomic draw. Active stacks give the raw input owner and saved parents through that association. Draws burned before a refusal are in the process history. |
| Workers and checking stores | Dispatched handles are the receivers of their own deliveries. Each fork names its base, outstanding lease and returned or still-owned store. Captured job resolutions, limits and map keys come from the dispatch input. A drop may release an alias while a lease still protects the base. |
| Views and sections | On the named receiver, recover its root flag, installation and declaration maps, active view, routes, partial mask, owner map, live marks and section registry from the physical structures. A compound artifact token relates both private owner identities to the same opening event. |
| Resources and immutable data | Thread-local scope, worker captures, cancellation loads and consumption are read at their actual sites. A mapped byte range names a backing incarnation with its immutable contents and live borrow. Each product refers to its creating event or successful destination rename. Other inputs' pre-existing cells, tokens and published bytes satisfy their frame equations. |

Define `project` on a returning execution by projecting the ABI arguments and actual result, keeping the pre-state after caller drops, the returned receiver, input/token moves and ordered public host effects. For a declaration observation compute the map delta by the before/after lookup equations and canonical role order. For an artifact opening compute the embedded settlement and surviving marks by the signed journal. A compiler callback inside an entry has its place in the trace and contributes no separate fabricated public call. Input events do not need to be densely numbered in each receiver's own history.

## Recorded calls

Take `Site` to be the finite enumeration of monomorphized boundary call instructions from the closure, including a distinct constructor for each selected callback instantiation. Generate `Arg : Site → Type` (the tuple of the instruction's actual arguments) and `Reply : Site → Type` (the generated return including mutable outputs). At an in-house coarse seam use the same projections for the return with its outer Aeneas `Result` stripped. Failure of the outer monad has no continuation for the enclosing bind. Give embedded callback bodies a typed entry tag, captured tuple and argument/return types. The recorded poll slice at budget creation is one additional site. Call and return labels use the same invocation ID.

~~~lean
structure ReplyAt where
  site : Site
  arg : Arg site
  val : Reply site
  ticket : Nat
abbrev Cursor := List ReplyAt

def readAt (k : Site) (a : Arg k) (v : Reply k) (q rest : Cursor) : Prop :=
  ∃ ticket, q = ⟨k, a, v, ticket⟩ :: rest

abbrev Core (α : Type) := Cursor → Result (α × Cursor)
def pureCore (v : α) : Core α := fun q => .ok (v, q)
def bindCore (f : Core α) (g : α → Core β) : Core β := fun q => do
  let (x, rest) ← f q
  g x rest
~~~

`takeReply k a q` consumes the first record with that exact tag and arguments via the dependent transport in `readAt`; on mismatch or empty input it fails. Use classical equality in the logical evaluator on captured values, and prove `readAt` by constructor inversion. A witness constructs its records from the actual argument terms, so the dependent equality checks reduce by reflexivity, including at a closure argument. Ticket equality at a later wait is a separate, global constraint. Write `fCore q args` for `(fCoreAux args) q`. Generate the core of a definition by retaining its generated equation, pattern matches and branch order, lifting unchanged subcomputations with `fun q => do let x ← f args; pure (x,q)`, replacing binds by `bindCore` and replacing each selected seam invocation by `takeReply` at that site. Recursive invocations use their cores; generate the same mutual recursion groups and returning induction principles as Aeneas. For returning equations the factorization theorem at each body is by the same bind/loop induction: if the replies on the executed path equal the original generated seam results, that path gives exactly the original result, with the unused cursor suffix. Prove the converse on paths with such matching replies. At a call that observes resource identity, capacity, alias count, enumeration order or a mutable host cell, use the same recorded-reply transformation unless the instantiated model has an extensional result lemma for all reachable representations. Include such sites in the finite set before taking the transitive caller closure. Relate the erased result and writeback to the concrete resource state, including its error branches. A value equation alone cannot justify re-executing a state-sensitive observation.

Use these definitions at the following binds. The result column is the type paired with the remaining cursor under the outer `Result`. `RV α ε` denotes Rust's inner `core.result.Result α ε`.

| Definition and arguments after its cursor | Result and equation at its site |
| --- | --- |
| `installCore inp d value thm fingerprinted` | `RV Unit KernelError × Input`. Take the scoped `Limits` reply exactly at the `Limits.declaring` bind of `parse.Input.install`, including its conditional branch; the stored job retains the cancellation location. |
| `checkpointCore inp` | Generated checkpoint return including the returned receiver. Execute the flush core; only its success takes the next successful/exhausted draw reply for this process and calls the existing `checkpoint_after_flush` with that value. |
| `dispatchCore fnOnce fnMut it inp work dispatched` | `RV (Vec Dispatched) String × Input` as in `Input.dispatch_loop`. Build the worker closure on the returned term fork and selected store, then consume the `run` reply with its ticket; use the existing failed-spawn cleanup and successful append binds. |
| `waitCore h` | `RV T RecvError` on a `Handle T`. Consume the receive reply of this handle's channel. All three join sites use their actual subsequent lease, store, resource and error operations. |
| `catchCore inst s o f` | `RV R Unit × O`. Use the ticket for the executed closure on `(s,o)`, taking its successful output or the written output prefix observed by the unwind handler. |
| `claimCore queues worker` | `Option (Usize × Usize)`. Consume the result of the concrete mutex program in the refinement, tied to these queue identities. |
| `checkLoopCore t env ctx s d value thm lim` | `Terms × Store × RV Unit KernelError`. At each `Budget.from` take a pass token for `lim.cancel`, form the budget with that token, and run the fixed `check_typed` equation on it. Run budget finish, optional authorization and store writeback at that attempt. Recursion uses the original captured limits and the remaining cursor. |

Here `runAt inst f h q rest` and `waitAt h r q rest` mean `readAt` for that run or wait site with its generated argument tuple and respectively `.Ok h` or `r`. Abbreviate the analogous typed relations for the failure branches and catch. `PassTokenAt q lim tok rest` means the pass reply for that `lim`, with `tok` at offset zero and location equal to the captured token's location. Every executed check attempt consumes its own pass reply, including candidates from repeated worker submissions, cold replay and retry. A group of jobs can retain identical `Limits`.

~~~lean
inductive PollToken
  | never
  | atLoc (location : Nat) (answers : Nat → Bool) (offset : Nat)
def poll : PollToken → Bool × PollToken
  | .never => (false, .never)
  | .atLoc l answers i => (answers i, .atLoc l answers (i+1))
theorem poll_never : poll .never = (false, .never) := rfl
~~~

Implement the linked `CancelToken` with this model at the mutable-poll seam. The Rust operation reads the same relaxed atomic; its mutable receiver makes the returned token available to `Budget.beat` on every branch, including timeout, cancellation and unlimited heartbeats. Retain the identity and stream even when the kernel overwrites `reached`. Audit the two callers (`Engine.heartbeat`, `positive_loop`) and all moves of the budget. The only `Budget.from` caller is the declaration loop. `Engine.new` uses `unlimited`, and `without_native` uses `fixed`, each with `never`. Represent a real finite poll sequence by a total stream, with arbitrary unused suffix. The process history relates exactly the consumed prefix, in order, to permitted reads at that atomic by this invocation, interleaved with other readers and writes. Rust memory-order coherence constrains reads at each location; a proof must not assume monotone boolean values. `limitsBefore.cancel` is the recorded pre-call flag, `declaring` reads the TLS scope at install, and the stream belongs to one later check attempt. In each concrete witness take every executed poll false and demonstrate the corresponding legal history. The mutable poll and its linked image are an implementation dependency.

## Event semantics and the graph change

Use the following dependent encoding of an operational state. A thread frame consists of a code tag from the translated bodies, program counter (bind or case position in its equation), its live local values at their generated types and a stack of saved continuations. A pending closure is such a frame at its entry, or a suspended handler with its output slot. Use a typed finite object table: a location has an allocation ID, a tag for its representation, payload of the tag's generated type, ownership and borrow counts. The resource slots are pool/idle lists, task queues, channel send/receive endpoints and optional sent value, mutex protected payload/holder/poison, atomic histories, TLS frames, files/open streams, backing slices, worker leases, and the current public input, token and product handles. Initialize these from the stamped mode with empty public possession, empty work queues, zero checkpoint counter and the process's actual initial TLS. External file/flag values enter by their initial host observations.

Generate `InstrStep b m label m'` on these configurations from the linked equations. The rules reduce a pure bind at its actual value, enter and leave a typed callee or closure, choose the actual case of a match, propagate outer failure, and perform one enabled primitive transition on the named resource. Local computation on one lane preserves the others. A start, poll, lock, send, receive, draw, drop, catch or file step has the precondition and state update in the refinement. An unwind pops a live frame, executes its drops and resumes a handler with the current output location if permitted by the panic strategy. A non-returning thread can leave another runnable thread. Use a labeled finite reflexive transitive closure `Steps` retaining the labels in order (nil is reflexive; cons adds an `InstrStep`). Define `enter` and `leave` as the ABI call and matching ABI return labels for one public invocation and `inside` as absence of another top-level entry or return on that receiver's caller lane before leave. Worker labels may interleave. Between calls allow the recorded caller actions, background worker steps, TLS and external effects from the end statement; define `BetweenTrace b t ls u := Steps b t ls u ∧ ∀ l ∈ ls, BetweenLabel l`. The latter permits caller drops, scope and environmental changes and pending workers with their existing tickets; it excludes a fresh public ABI entry or return. It includes the empty interval.

~~~lean
def ReturnsAt (b : BuildIdentity) (s : Machine) (c : Call) (args : AbiArgs c)
    (r : CallReturn c) (s' : Machine) : Prop :=
  ∃ i tr, inside i tr ∧ Steps b s ([enter i c args] ++ tr ++ [leave i c r]) s'

structure Boundary (b : BuildIdentity) where
  call : Call
  args : AbiArgs call
  ret : CallReturn call
  prior start finish : Machine
  betweenLabels labels : List Label
  ticket : Nat

def HostRep (b : BuildIdentity) (s : Machine) (st : HostState) : Prop :=
  publicFields b s = st ∧ possessionMatches s st ∧ ownersMatch s st ∧
  deliveriesMatch s ∧ leasesMatch s ∧ productsMatch s st

inductive Run (b : BuildIdentity) : Machine → List (Boundary b) → Machine → Prop
  | nil (s) : Run b s [] s
  | snoc : Run b s xs x.prior → BetweenTrace b x.prior x.betweenLabels x.start →
      Steps b x.start ([enter x.ticket x.call x.args] ++ x.labels ++
        [leave x.ticket x.call x.ret]) x.finish →
      inside x.ticket x.labels → Run b s (xs ++ [x]) x.finish
~~~

`AbiArgs c` are the actual arguments to the entry represented by `c`, including typed receiver/borrowed token resolved by the public handle table; entry checks they are those designated by `c`. `publicFields` projects the named stores, active owner event lists, fresh public ID counters, current thread scope and product registry. `possessionMatches`, `ownersMatch`, `deliveriesMatch`, `leasesMatch` and `productsMatch` are respectively the input/token presence/move equations, injective draw association and stack equations, unique channel/closure/outcome relation, live-fork-to-retirement association, and immutable product/alias equations in the boundary relation table. A label includes lane and invocation IDs, typed primitive arguments and result, object names, and ordered effects. `project x` uses its pre/post public fields and original return, caller drops in `x.betweenLabels`, with the entry-state equations checked against `x.start` and the preceding public post-state obtained from `x.prior`, and the actual map delta, moves, limits and file observations specified above.

The equational graph retains a chronological resource trace in `Runtime`, with per-lane cursors and outstanding deliveries. Its records are checked by replaying the primitive resource transitions and their call/return IDs. `CoreGraph b σ st ev σ'` requires `HostFrameBetween st ev.hostObs ev.pre`, the entry's frame/move/update equations from `StepGraph`, and its returning core equation on the projected lane's replies, ending at that lane's suffix. It also checks the closure cores of all execution segments posted to the log, retaining an unfinished frame across a boundary. A completed wait refers to exactly one earlier delivery. A caught unwind matches the *prefix* of that callback's actual reductions up to the unwind; constrain its writes there. For each pass, check its stream against the thread labels and the final budget cursor before `into_parts`. Retain the global ordering across lanes and require every supplied label to have been consumed exactly once by an instruction, or retained as an outstanding continuation. This definition checks core equations against the log; it does not quantify over an operational `Run`.

### The resource log

`ExecPinned` on consuming equations is normative for both witnesses, the two host suppliers and the public soundness statements. The second presentation supplies forward and reverse adequacy for reference executions. Implement it after the first presentation and its witnesses. The two presentations share the following resource transitions. The operational interpreter takes one instruction at a time; the equational checker verifies each lane's complete or suspended call against its body equation and its own projection of a common trace.

Use nominal IDs (natural numbers indexed by process incarnation and kind) for lanes, channels, endpoints, allocations, output slots, invocation tickets, locks and scopes. A resource reference has a type tag from the finite generated signature. `Cell k` below has the type for that tag: for a channel of `T` it contains a FIFO of `T` and the live endpoints, for a mutex of `T` its holder, poison bit and `T`, and for an output slot of `T` the current `T`. `Local` holds the lane's scope stack, bound pool, stack of active invocation tickets and typed continuation at its current return or suspension point. `CellKey` includes the kind, incarnation and type. Fresh allocations consume a monotone per-kind ID even when later released. Store only the externally visible fields of a Rust object that survive the erasure in the host heap, keeping the value itself in the typed cell where needed. A hidden runtime at a public boundary is

~~~lean
structure Resources where
  cell : (k : CellKey) → Option (Cell k)
  lane : LaneId → Option Local
  next : IdKind → Nat
  counter : UInt64
  public : HostState
structure Runtime where
  base : Resources
  now : Resources
  log : List Label
  atom : AtomicExecution
~~~

`base` is the state before any call. `InitialResources b R` requires `R.public = HostState.empty`, zero draws, fresh allocation counters, and the mode's initial main thread with default TLS and its existing process objects (including the never flag at false). Files, pools and externally provided handles are initialized with their stamped representations and permitted outside contents. The represented resources of background threads survive public boundaries. `AtomicExecution` gives the events' location, modification order on writes at each location, reads-from edges and the actual synchronization order of locks, threads and channels. A validity check on a finite prefix admits a restriction of a consistent execution. Require initialized reads, value equality to the source write, sequenced-before and synchronizes-with edges in happens-before, and Rust's read/read, write/read, read/write and write/write coherence at each atomic. Keep this same witness across extensions (a fresh witness for a new finite prefix can restrict to the prior one on recorded events). A poll at the immutable never location always reads its initial false. No assumption of sequential consistency for a relaxed poll enters this relation.

Define `Label` as a tagged sum, with lane and unique event position on every constructor. Entry/return labels carry their `Site`, typed arguments/result and invocation ticket. Primitive labels also give the names and typed values in this table. The `Prim b atom R l R'` constructors have **exactly** the guards and updates in the table: lookup of a named live cell, endpoint, output or scope is required at its declared type. `R[key := value]` updates only the named slot. Extend the table with the stamped per-use linked models in the refinement under `library`. A pure library value case requires its linked equation, and a resource observation executes its corresponding cell transition. There is no constructor accepting an unconstrained library reply.

| Constructor (besides lane and event position) | Guard, result and update |
| --- | --- |
| `draw answer` | Read `n = R.counter`. If `n = UInt64.max`, require `answer = none` and `R' = R`. Otherwise require `answer = some (n+1)` and `R' = {R with counter := n+1}`. The actual fetch-update supplies the linearization point. |
| `channelNew c tx rx`, `cloneSender tx tx'`, `dropEnd e` | Allocate a fresh empty FIFO and its live endpoints, clone only a live sender onto the same channel, or remove that live endpoint. Dropping the receiver drops buffered values and their captures in Rust drop order. |
| `send tx v sent`, `recv rx reply` | Sending on a live sender with a live receiver appends the moved value and returns success; otherwise return the original value as the send error. With a nonempty queue, receive removes and returns its front. At an empty queue, disconnect is enabled exactly when all senders have dropped. Otherwise a waiting lane has no completed receive. Synchronous or try-receive sites use their own rendezvous or empty-return transition. |
| `lock m`, `unlock m value poison` | Acquire only a free mutex, recording holder and its entry poison bit (recover the value where Rust calls `into_inner`). Release only from the holder, with its current protected value. Set poison on the unwind branch according to the panic state recorded by the guard; a normal unlock preserves the bit. |
| `scopePush limits`, `scopePop`, `declaring reply`, `poolBind p` | Push the previous limits and install the new ones on that lane, restore at the guard's drop, read exactly its current limits, or set its bound pool to the live pool. Capturing the limits moves the flag location with them. |
| `flagWrite loc v`, `poll loc source bit`, `pass t loc tok` | A write contributes the named modification at a writable outside flag. A poll reads from its source in the common atomic witness with the returned bit. A pass at `Budget.from` starts the token for that actual location and ticket with offset zero. Each executed poll consumes its next answer and increments the offset, except `never` which stays fixed. Finish checks the entire consumed prefix. |
| `enter t parent code args`, `leave t ret`, `unwind t err`, `drop loc` | Allocate a fresh call ticket, push its typed code/arguments/captures, and enter its body. A normal return pops exactly that frame and writes its result at its parent continuation. An unwind on a permitted build pops frames through their actual drop blocks, recording the writes and released handles. A drop uses its live incarnation once. Abort has no resuming label. |
| `registerWork h chan work`, `spawn lane start res`, `invokeWork h t` | Register the unique delivery with its channel, owned closure and captures. Create the new lane only on successful spawn; refusal follows disposal of the task by the spawning path. An idle thread is selected by the pool's locked last-pop; a failed enqueue preserves the same task. Start a worker closure once on the selected lane from that actual delivered task; retain the association between channel, ticket and captured closure. Pool reuse, idle-before-send and disconnect are the lower-level lock, drop and channel steps of checkers.rs. |
| `slotWrite k value`, `catchEnter t child k`, `catchOk t r`, `catchErr t` | Write the slot only from its exclusive borrower. Catch enters with its actual state and output slot. A normal catch consumes the child's matching normal return and reads the final slot. A panic caught on an unwind-capable build consumes the child's unwinding segment and reads its slot after unwinding. A process abort, or a suspended child, produces no catch return. |
| `claim queues q lo hi` | Check the successful or empty claim against the locked interval reads and writes in the concrete local/split-victim program in the host refinement. The event names the mutex segments that effected the claim; each such segment can be used once. |
| `library site a v`, `external effect` | Execute the selected site's linked resource/representation transition and typed continuation, or one allowed between-call action (caller drop, TLS, external input or file action). File operations name handles and backing incarnations; a rename transfers the object found at the source pathname at that point. Only the affected cells and outside resources may change. |

Implement the primitive relation as a finite tagged instruction family. Here `Spec l` is the row selected by the constructor of `l`; its guard and update are the equations in that row. Check the actual return carried by the label in the guard. Use functional single-cell updates (including typed transitions for moves and the allocation counter). The following Lean equations fix the encoding; `args` and `ans` are dependent on the constructor.

~~~lean
inductive ResourceOp
  | draw | channelNew | cloneSender | dropEnd | send | recv
  | lock | unlock | scopePush | scopePop | declaring | poolBind
  | flagWrite | poll | pass | enter | leave | unwind | drop
  | registerWork | spawn | invokeWork | slotWrite | catchEnter | catchOk | catchErr
  | claim | library (site : Site) | external (kind : OutsideOp)
structure Label where
  lane : LaneId
  invocation : Ticket
  op : ResourceOp
  args : ResourceArgs op
  ans : ResourceAnswer op args
structure EffectSpec (l : Label) where
  enabled : Resources → Prop
  after : Resources → Resources
def Prim (b : BuildIdentity) (a : AtomicExecution) (R : Resources)
    (l : Label) (T : Resources) : Prop :=
  (ruleFor b a l).enabled R ∧ T = (ruleFor b a l).after R
~~~

`ruleFor` is the exhaustive match on `l.op` in the table. For example the draw guard is `l.ans = R.counter.toNat.succ.toUInt64?` (checked conversion, none on overflow) and the update is `{ R with counter := l.ans.getD R.counter }`. The declaring guard is `l.ans = currentLimits R l.lane` and the update is identity. For unwind, the error is in the label; individual frame pops and drops carry their own labels. The run/spawn, channel and file labels carry the selected environment reply, so the update is a function once the label is fixed. Blocked lanes produce no completion labels until enabled. `enterABI` and `leaveABI` are `enter` and `leave` specialized to a public code tag; their typed arguments are the original `Call` arguments and `CallReturn`.

For a primitive implemented as a composition (notably catch, claim and pool run), its entry/exit labels bracket the subevents; the bracket checks the result but performs no second queue, slot or counter mutation. Each ordinary return matches the most recent open call on its lane. The callback’s ticket also names its delivery or handler. A posted task may start, send and even finish before the parent returns its handle.

~~~lean
inductive Replays (b : BuildIdentity) (a : AtomicExecution) :
    Resources → List Label → Resources → Prop
  | nil : Replays b a R [] R
  | cons : Prim b a R l T → Replays b a T ls U → Replays b a R (l :: ls) U

def InitialRuntime (b : BuildIdentity) (σ : Runtime) : Prop :=
  InitialResources b σ.base ∧ σ.now = σ.base ∧ σ.log = [] ∧ AtomicOK σ.atom []

def ValidLog (b : BuildIdentity) (ls : List Label) : Prop :=
  ∃ R a T, InitialResources b R ∧ AtomicOK a ls ∧ Replays b a R ls T ∧
    BodySlices b R ls T

def CoreGraph (b : BuildIdentity) (σ : Runtime) (st : HostState)
    (ev : CallEvent) (τ : Runtime) : Prop :=
  ∃ (w : ArmWitness ev) between inner i,
    let span := between ++ [enterABI i ev.call] ++ inner ++ [leaveABI i ev.call ev.ret]
    σ.now.public = st ∧ τ.base = σ.base ∧ τ.log = σ.log ++ span ∧
    ExtendsOn τ.atom σ.atom σ.log ∧ AtomicOK τ.atom τ.log ∧
    Replays b τ.atom σ.now span τ.now ∧ BodySlices b σ.base τ.log τ.now ∧
    BetweenOnly between ∧ InsideABI i inner ∧
    BoundaryProjection i between inner σ.now τ.now = ev ∧
    HostFrameBetween st ev.hostObs ev.pre ∧ RetainedFrame ev w ∧
    BodyEq b i ev w inner ∧ τ.now.public = ev.post
~~~

`BodyEq` is the dependent match on `ev.call` in the operation table below. Mechanically split each original `StepGraph` arm at the outer entry result equation. `RetainedFrame` is the same arm with that equation deleted: keep the original argument and receiver lookups, result decomposition, state updates, frame and possession equations, including on refusal. The arm’s original existential results and mutable outputs form `w : ArmWitness ev`; both predicates use it. The body equation calls that arm's derived core on the actual entry arguments and the cursor of reached recorded sites in `inner` for the public ticket `i` on its lane, flattening intervening ordinary callees until a replaced seam is reached; the result is `.ok ((ret, mutableOutputs), [])`, in that arm’s original packing. With zero effect sites the only cursor is empty and the equation reduces to the generated call. `BoundaryProjection` reads entry/exit values at those labels and takes the documented moves, limits, ordered deltas and drops there. No proof of a later semantic judgment is an argument.

`BodySlices b R ls T` is the conjunction for all entered invocations in `ls`. Pair their entry/return or unwind by lane, ticket and parent. For each activation flatten ordinary generated callees as in the core transformation and project the completed recorded sites in evaluation order. A compound seam supplies its summary once to the enclosing equation; its interior has its own check. An ordinary nested activation may inspect the same cursor slice in its factorization lemma. The global trace records each event once. For a finished invocation check its generated core with exactly those replies, the entry captures and arguments, the stated normal result and empty suffix. For a suspended or unwound invocation, interpret the same core through the recorded sequence of binds, matches and immediate-child entries only as far as its saved continuation or the first failing/unwinding instruction. Its live locals, outstanding child and output slot equal the frame in `T` or the frame at unwind. A lane at a pure loop can stutter in a suspended prefix. Require a disjoint partition of the labels into typed primitive actions, call brackets, and the allowed external actions; every action belongs to precisely the lane, invocation and site at its program position. This check is by equations over the core and its finite prefixes; a pure call that did not return cannot provide a received value. `BetweenOnly` and `InsideABI` check the same public-lane restrictions as `BetweenTrace` and `inside` above. `ValidLog` can terminate with live workers.

In the worker law quantify over positions bearing the indicated typed labels in this log. `MatchingSuccess ls run wait` matches the successful submission and receive for the very same fresh handle, channel and task. `Delivered ls h t` requires its `registerWork`, `invokeWork` and the send by that invocation consumed by the indicated wait; the handle has one consuming wait. `CallOnceAt ls t f a r` requires at the identified invocation the `enter` label for `f,a` and its matching normal `leave` with `r`. `CaughtOK` analogously requires the catch entry with the child's ticket, its successful return, and the actual pair produced by the handler. All four predicates are projections or equality tests on existing events. They contain no fabricated re-execution of the closure.

~~~lean
def StepPinned (b : BuildIdentity) (σ : Runtime) (st : HostState)
    (ev : CallEvent) (σ' : Runtime) : Prop :=
  b.kernel = extractedImage ∧ CoreGraph b σ st ev σ'
inductive ExecTo (b : BuildIdentity) : RustPrefix → Runtime → Prop
  | nil : InitialRuntime b σ → ExecTo b [] σ
  | snoc : ExecTo b p σ → StepPinned b σ (endState p) ev σ' →
      ExecTo b (p ++ [ev]) σ'
def ExecPinned (b : BuildIdentity) (p : RustPrefix) : Prop := ∃ σ, ExecTo b p σ

theorem returned_step_adequate (pin : b.kernel = extractedImage) (rep : HostRep b s st) (corr : RelRuntime s σ)
    (xb : ReturnedBoundary b s x) :
    ∃ σ', StepPinned b σ st (project x) σ' ∧ RelRuntime x.finish σ' ∧
      HostRep b x.finish (project x).post
theorem returned_prefix_adequate (pin : b.kernel = extractedImage) (hi : InitialMachine b s₀) (h : Run b s₀ xs s) :
    ExecPinned b (xs.map project) ∧ HostRep b s (endState (xs.map project))
theorem linked_prefix_lifts (pin : b.kernel = extractedImage) (h : ExecPinned b p) :
    ∃ s₀ xs s, InitialMachine b s₀ ∧ Run b s₀ xs s ∧ xs.map project = p
~~~

`ReturnedBoundary b s x` is `s = x.prior` together with the recorded between-call trace, the matching entry-to-return trace and the interior-label condition of `Run.snoc`. The initial process is at the boundary before the first caller action and projects to `HostState.empty`. The first between-call segment accounts for scope changes. On a nonempty prefix the previous projected post-state supplies the next segment’s start. `RelRuntime` relates the last resource states of the chronological log to the machine, the current frame at each lane's cursor and corresponding public possession. `InitialRuntime` is the empty log and corresponding initial resource state. The stamped instance throughout these lemmas fixes `b.kernel = extractedImage`. Prove the forward simulation by prefixing one executed bind to the core's consuming equation. Prove the reverse by reconstructing the instruction segment for each consumed reply in its original interleaving, by induction on the finite reduction/callback derivation. The recovered `Run` is an execution of the reference interpreter. Real execution coverage is the separate reviewed Rust, OS and hardware correspondence.

## Amendment of the session and module graphs

Replace `Calls.lean::StepPinned` and `ExecPinned.snoc` by `StepPinned` and `ExecTo.snoc` above, retaining the public `ExecPinned b p` type. Retain every existing handle, ownership, frame and observation constraint at its public boundary. The following table specifies the change in each arm's body premise; it applies also to the corresponding signed session/refinement inversion statements. A body with no executed seam lifts by `pureCore` and the original equation follows by projection.

| Arms | Body equation used by the successor case |
| --- | --- |
| new/new-root, str/num name, level, node, row/name/syntax/count inspections, view read and naming, take-release | Use the generated value computation and its updates. Discharge physical allocation, representation and alias effects at the use sites. No worker, TLS limits, draw or checker-pass reply is consumed. |
| declare | `declareCore` through the real guards, duplicate branch, `installCore` at the captured TLS lookup, possible submit/finish and its callbacks. Invert the same constant/quotient/inductive stage checks at their executed inputs. Use fixed/never budgets at ordinary unscoped engine construction. |
| flush | `flushCore` through submit, dispatch, catch, all waits, settlement and the diagnostic-import closure including cold replay. An accepted check gets its certificate from the recorded attempt. |
| checkpoint, commit, rollback | `checkpointCore`, `commitCore`, `rollbackCore` through the actual owner tests, conditional flush/finish, draw only on open, and actual journal restores. |
| whnf, infer, defeq | Three query cores with their real operand guards, conditional flush core, selected store, retries, actual query return and diagnostic effects. Thread the verifier map between passes. |
| release checking memory | Use its actual release core with the shared/exclusive page and allocation observations. |
| open/close/rollback/import module, root-view entry | Lift the matching module journal binds, including checkpoint cores, embedded flushes and validator closures exactly where they run. The two hashing wrappers specialize the real hasher. Image/reader extensions instantiate their own arms. |

The worker supplier of the session refinement uses a valid common execution segment. Let `Delivered log h ticket` mean the creation of h by that run and its matched receive on that channel. `CallOnceAt log ticket f a r` means the call and normal return labels of the *one actual* closure segment with these captures, arguments and result, whose interior executes its body core. `CaughtOK log ticket f s o r o'` means the catch returned the normal inner result and output there. Then the supplier has type

~~~lean
def ReturnedWorkersAt (b : BuildIdentity) : Prop :=
  (∀ log, ValidLog b log → ∀ run wait, MatchingSuccess log run wait →
    ∃ ticket reusable, Delivered log wait.handle ticket ∧
      CallOnceAt log ticket run.closure () (wait.value, reusable)) ∧
  (∀ log, ValidLog b log → ∀ ticket f s o r o', CaughtOK log ticket f s o r o' →
    CallOnceAt log ticket f (s,o) (r,o'))
~~~

`ValidLog` is the ordered log accepted by `CoreGraph` from an initial state, or a prefix of one ending at the two relevant labels, with their typed continuations. `MatchingSuccess` checks the successful run and wait labels on the same live receiver with the received value. Record a callback result as one of three cases indexed by the ticket and its captured output slot. A normal return carries the initial slot, the matching terminal `call_once` result and final slot. A caught unwind carries the initial slot, the entered callback’s steps through the first unwind and its destructor sequence, the final slot read by the handler and the catch error. A disconnected receive carries the last-sender drop on that channel and the empty buffer at receive. Only the normal case supplies `CallOnceAt`. A suspended callback carries its continuation, lane, slot and execution prefix in the next runtime state. An unwind at a process-aborting site has no matching handler return. Use the same chronology for `OwnersAt ev.pre`. `ReturnedOwners b A` retains its signed telescope with `Reachable` over the common-state `ExecPinned`. Each signed worker, block or query lemma above a coarse seam now takes that invocation's core equation and legal trace; its output carries the actual resulting fields and the same logical postcondition. Lemmas below a seam consume the instantiated generated equation at the actual arguments. In particular W3's `WorkerAttempt` and the returning signature-validation equations apply to the single pass's reified limits, and the induction for `WorkerAttempts` uses `checkLoopCore` for its recursive tail. This amendment covers the concrete premises of `BlockCalls`, `BlockCallsWith`, and their module uses wherever they contain an effected bind. The pure calculus judgments and external-source hypotheses retain their signed types.

Write `SessionScope b c := LeapAlphabet b c ∧ SessionCall c` and `ModuleScope b c := LeapAlphabet b c ∧ ModuleCall c`. In the theorem statements below `b` abbreviates the closed, supported build constant, separately for each deployed mode, with its proved image equality and inventory. Supply the following theorems; `BlockCalls` below denotes the amended telescope. The module theorem instantiates its local block supplier with the home/placed block arms built from the milestone-2 block evidence in the milestone-3 construction. It uses the signed module-arm and codec results, with the two source premises inside `ModuleReturns`. The two transcripts are over the common graph regardless of the restricted A. The reference interpretation and its proved fields are definitions of the instance, rather than new user-supplied operational laws.

~~~lean
theorem session_host_sound {A : Call → Prop} (fullInd : Bool)
    (calls : ∀ c, A c → SessionCall c) (blocks : BlockCalls fullInd b A) :
    M1Witnesses b ∧ SessionReturns fullInd b A
theorem module_host_sound : M1Witnesses b ∧ ModuleReturns b
~~~

Specialize the first theorem to `SessionScope` by the second projection. Apply the second at `ModuleScope` by call inclusion. The full and positional block suppliers come from inductive admission. To go beyond this alphabet one must add the new arms and prove their concrete invariants. Reviewed executable-to-reference coverage for each deployed mode and the translation/checker trust boundaries are external to these Lean derivations.
