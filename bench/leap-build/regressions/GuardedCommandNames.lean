import Lean

open Lean Elab Command

/-! A command under `#guard_msgs in` is a top-level command of its own: its names are in a quotation context of its own,
whose macro scopes start afresh, and the command around it goes on in its own context. -/

/-- The quotation context, by its place among those with the same source, and the next macro scope. -/
elab "scope" : command => do
  let some (.str (.num _ idx) "_hygCtx") := (← read).quotContext? | throwError "no quotation context"
  let first := (hash "scope").toUInt32.toNat
  logInfo m!"{if idx < first + 10 && first ≤ idx then s!"scope #{idx - first}" else "another"}, {← withFreshMacroScope getCurrMacroScope}"

macro "auxiliary" : command => `(def aux := 1)

/-- The hygienic constants of the file, with the macro scopes of their names. -/
elab "auxiliaries" : command => do
  let names := (← getEnv).constants.map₂.toList.map (·.1) |>.filter (·.eraseMacroScopes == `aux)
  logInfo m!"{names.length} constants, {names.eraseDups.length} names, {names.map fun n => (extractMacroScopes n).scopes}"

/--
info: scope #0, 3
-/
#guard_msgs in
scope

/--
info: scope #1, 3
-/
#guard_msgs in
scope

#guard_msgs in
/-- info: scope #2, 3 -/
#guard_msgs in
scope

/--
info: another, 9
-/
#guard_msgs in
set_option pp.all true in
scope

-- Two commands of the same source: their constants do not clash.
#guard_msgs in
auxiliary
#guard_msgs in
auxiliary
auxiliary

/--
info: 3 constants, 3 names, [[3], [3], [3]]
-/
#guard_msgs in
auxiliaries

#guard_msgs in
theorem guarded (p : Nat × Nat) : p = p := by
  have := p
  rfl

/-! `withInitQuotContext` itself: the hint is a `UInt32`, the indices after it are not; the context is in the state's set,
and one that a restored state doesn't have is free again. -/

/-- The index of the current context, and whether the state's set has it. -/
def index : CommandElabM String := do
  let some ctx@(.str (.num _ idx) "_hygCtx") := (← read).quotContext? | return "none"
  return s!"{idx} {(← get).usedQuotCtxts.contains ctx}"

def indexFor (hint : Option UInt64) : CommandElabM String := do
  let out ← IO.mkRef ""
  withInitQuotContext hint do out.set (← index)
  out.get

/--
info: 4294967295 true, 4294967296 true, 0 true, 7 true
-/
#guard_msgs in
run_cmd logInfo m!"{← indexFor (some 4294967295)}, {← indexFor (some 4294967295)}, {← indexFor (some 4294967296)}, {← indexFor (some 4294967303)}"

/--
info: 23 true, 23 true, 24 true, false
-/
#guard_msgs in
run_cmd do
  let saved ← get
  let first ← indexFor (some 23)
  set saved
  let again ← indexFor (some 23)
  logInfo m!"{first}, {again}, {← indexFor (some 23)}, {(← get).usedQuotCtxts.contains (mkPrivateName (← getEnv) `other)}"

-- Later commands have the contexts of earlier ones.
/--
info: 25 true, 4294967297 true
-/
#guard_msgs in
run_cmd logInfo m!"{← indexFor (some 23)}, {← indexFor (some 4294967295)}"

/--
info: 42 true, 50 true
---
info: 40 true, 41 true, 43 true, 51 true
-/
#guard_msgs in
run_cmd withInitQuotContext (some 40) do
  let inner ← indexFor (some 40)
  elabCommand (← `(run_cmd logInfo m!"{← indexFor (some 40)}, {← indexFor (some 50)}"))
  logInfo m!"{← index}, {inner}, {← indexFor (some 40)}, {← indexFor (some 50)}"

-- A state of its own (`liftCommandElabM`) knows of no context.
/--
info: 60 true; none; 60 true, 61 true; 61 true
-/
#guard_msgs in
run_cmd do
  let outer ← indexFor (some 60)
  let lifted ← liftCoreM <| liftCommandElabM do
    let start ← index
    let first ← indexFor (some 60)
    let second ← indexFor (some 60)
    return s!"{start}; {first}, {second}"
  logInfo m!"{outer}; {lifted}; {← indexFor (some 60)}"

/--
info: stop, true, 71 true
-/
#guard_msgs in
run_cmd do
  let outer ← getCurrMacroScope
  let failed ← try withInitQuotContext (some 70) (throwError "stop"); pure "" catch e => e.toMessageData.toString
  logInfo m!"{failed}, {outer == (← getCurrMacroScope)}, {← indexFor (some 70)}"

/--
info: 1, 3
---
info: 0
-/
#guard_msgs in
run_cmd do
  let next := (← get).nextMacroScope
  withInitQuotContext (some 80) do
    discard <| withFreshMacroScope getCurrMacroScope
    logInfo m!"{← getCurrMacroScope}, {(← get).nextMacroScope}"
  logInfo m!"{(← get).nextMacroScope - next}"

-- An elaborator that declines the syntax leaves nothing behind, and a restored state counts for later commands.
syntax (name := attempt) "test_attempt" : command
@[command_elab attempt] def attemptLast : CommandElab := fun _ => do logInfo m!"{← indexFor (some 90)}"
@[command_elab attempt] def attemptFirst : CommandElab := fun _ => do
  discard <| indexFor (some 90)
  throwUnsupportedSyntax

/--
info: 90 true
-/
#guard_msgs in
test_attempt

/--
info: 100 true
-/
#guard_msgs in
run_cmd do
  let saved ← get
  discard <| indexFor (some 100)
  set saved
  elabCommand (← `(run_cmd logInfo m!"{← indexFor (some 100)}"))
  let saved ← get
  discard <| indexFor (some 110)
  discard <| indexFor (some 120)
  set saved
  discard <| indexFor (some 120)

/--
info: 101 true, 110 true, 121 true
-/
#guard_msgs in
run_cmd logInfo m!"{← indexFor (some 100)}, {← indexFor (some 110)}, {← indexFor (some 120)}"

-- A state restored later has its contexts again, for nested and for later commands.
/--
info: 311 true
---
info: 312 true, 330 true
-/
#guard_msgs in
run_cmd do
  let initial ← get
  discard <| indexFor (some 310)
  let chosen ← get
  set initial
  discard <| indexFor (some 330)
  set chosen
  elabCommand (← `(run_cmd logInfo m!"{← indexFor (some 310)}"))
  logInfo m!"{← indexFor (some 310)}, {← indexFor (some 330)}"

#guard_msgs in
run_cmd do
  let initial ← get
  discard <| indexFor (some 350)
  let chosen ← get
  set initial
  discard <| indexFor (some 370)
  set chosen

/--
info: 313 true, 331 true, 351 true, 370 true
-/
#guard_msgs in
run_cmd logInfo m!"{← indexFor (some 310)}, {← indexFor (some 330)}, {← indexFor (some 350)}, {← indexFor (some 370)}"

-- Commands in a lifted state know only its contexts, and leave the outer command's alone.
/--
info: none, 410 true
---
info: 411 true
---
info: 412 true
---
info: 421 true, 413 true
---
info: 410 true, 411 true, 420 true
-/
#guard_msgs in
run_cmd do
  let outer ← indexFor (some 410)
  liftCoreM <| liftCommandElabM do
    elabCommand (← `(run_cmd logInfo m!"{← index}, {← indexFor (some 410)}"))
    elabCommand (← `(run_cmd logInfo m!"{← indexFor (some 410)}"))
    logInfo m!"{← indexFor (some 410)}"
    withInitQuotContext (some 420) do
      elabCommand (← `(run_cmd logInfo m!"{← indexFor (some 420)}, {← indexFor (some 410)}"))
  logInfo m!"{outer}, {← indexFor (some 410)}, {← indexFor (some 420)}"

/--
info: 412 true, 421 true
-/
#guard_msgs in
run_cmd logInfo m!"{← indexFor (some 410)}, {← indexFor (some 420)}"

macro "lifted_auxiliary" : command => `(def auxLifted := 1)
elab "lift " c:command : command => liftCoreM <| liftCommandElabM <| elabCommand c

lift lifted_auxiliary

/--
info: [(1, [4])]
-/
#guard_msgs in
run_cmd do
  let names := (← getEnv).constants.map₂.toList.map (·.1) |>.filter (·.eraseMacroScopes == `auxLifted)
  logInfo m!"{names.map fun n => ((n.toString.splitOn "_hygCtx").length, (extractMacroScopes n).scopes)}"

-- The contexts of the declarations that Lean code elaborates are in its state too.
/--
info: true, true
-/
#guard_msgs in
run_cmd do
  let saved ← get
  elabCommand (← `(axiom $(mkIdent `savedAx) : Nat))
  let kept ← indexFor (some (hash `savedAx))
  set saved
  let first := (hash `savedAx).toUInt32.toNat
  logInfo m!"{kept == s!"{first + 1} true"}, {(← indexFor (some (hash `savedAx))) == s!"{first} true"}"

/--
info: true, true
-/
#guard_msgs in
run_cmd do
  let saved ← get
  elabCommand (← `(def $(mkIdent `savedDef) : Nat := 1))
  let kept ← indexFor (some (hash #[`savedDef]))
  set saved
  let first := (hash #[`savedDef]).toUInt32.toNat
  logInfo m!"{kept == s!"{first + 1} true"}, {(← indexFor (some (hash #[`savedDef]))) == s!"{first} true"}"

/-- How far the index of the current context is from its hint `hash #[n]`. -/
elab "context_of% " n:ident : term => do
  let .str (.num _ idx) "_hygCtx" := (← readThe Core.Context).quotContext | throwError "no quotation context"
  return mkNatLit (idx - (hash #[n.getId]).toUInt32.toNat)

run_cmd do
  let saved ← get
  let probe ← `(def $(mkIdent `probe) : Nat := context_of% $(mkIdent `probe))
  elabCommand probe
  set saved
  elabCommand probe

/--
info: 0
-/
#guard_msgs in
#eval probe

/-- The contexts that `c` takes, and whether it takes the same ones once the state is restored. -/
def contexts (c : Syntax) : CommandElabM String := do
  let saved ← get
  elabCommand c
  let first := (← get).usedQuotCtxts.toList
  set saved
  elabCommand c
  let again := (← get).usedQuotCtxts.toList
  return s!"{first.length - saved.usedQuotCtxts.toList.length}, {first == again}"

/--
info: 1, true
---
info: 5, true
---
info: 2, true
---
info: 1, true
---
info: 1, true
---
info: 1, true
---
info: 1, true
---
info: 1, true
-/
#guard_msgs in
run_cmd do
  logInfo m!"{← contexts (← `(theorem $(mkIdent `savedThm) : 1 = 1 := rfl))}"
  logInfo m!"{← contexts (← `(structure $(mkIdent `SavedS) where (x y : Nat) deriving BEq, Repr))}"
  logInfo m!"{← contexts (← `(inductive $(mkIdent `SavedI) | a | b deriving DecidableEq))}"
  logInfo m!"{← contexts (← `(instance : Inhabited (Nat → Empty → Nat) := ⟨fun _ _ => 0⟩))}"
  logInfo m!"{← contexts (← `(run_cmd do elabCommand (← `(def $(mkIdent `savedInner) : Nat := 1))))}"
  logInfo m!"{← contexts (← `(mutual
    def $(mkIdent `savedA) : Nat := 1
    def $(mkIdent `savedB) : Nat := 2
    end))}"
  -- Their named metavariables are those of each elaboration alone.
  logInfo m!"{← contexts (← `(def $(mkIdent `savedMatch) (a b : Nat) : Nat := match a + b with | 0 => 1 | _ => 2))}"
  logInfo m!"{← contexts (← `(def $(mkIdent `savedDo) (a b : Nat) : Id Nat := do let (x, y) := (a, b); return x + y))}"

-- The macro scopes go on from the restored state's as well.
/--
info: 4, true, 5
-/
#guard_msgs in
run_cmd do
  let saved ← get
  let named : CommandElabM (List Name) := do
    elabCommand (← `(auxiliary))
    return (← getEnv).constants.map₂.toList.map (·.1) |>.filter (·.eraseMacroScopes == `aux)
  let first ← named
  set saved
  logInfo m!"{first.length}, {first == (← named)}, {(← get).nextMacroScope - saved.nextMacroScope}"

-- An elaborator that declines the syntax leaves none of them.
syntax "declared" : command
elab_rules : command | `(declared) => do
  elabCommand (← `(def $(mkIdent `declined) : Nat := context_of% $(mkIdent `declined)))
elab_rules : command | `(declared) => do
  elabCommand (← `(def $(mkIdent `declined) : Nat := context_of% $(mkIdent `declined)))
  throwUnsupportedSyntax
declared

/--
info: 0
-/
#guard_msgs in
#eval declined

-- Later commands have those of the declarations that stay.
/--
info: true
-/
#guard_msgs in
run_cmd do
  let first := (hash #[`declined]).toUInt32.toNat
  logInfo m!"{(← indexFor (some (hash #[`declined]))) == s!"{first + 1} true"}"

-- A command in between that takes no context leaves those of a state that is restored after it.
#guard_msgs in
run_cmd do
  let before ← get
  discard <| indexFor (some 510)
  let after ← get
  set before
  elabCommand (← `(open Lean))
  set after

/--
info: 511 true, 521 true
-/
#guard_msgs in
run_cmd do
  let before ← get
  discard <| indexFor (some 520)
  let after ← get
  set before
  elabCommand (← `(open Lean))
  set after
  logInfo m!"{← indexFor (some 510)}, {← indexFor (some 520)}"

#guard_msgs in
run_cmd do
  let before ← get
  discard <| indexFor (some 530)
  let after ← get
  set before
  elabCommand (← `(run_cmd logInfo m!"{← indexFor (some 530)}"))
  set after
  elabCommand (← `(run_cmd logInfo m!"{← indexFor (some 530)}"))
  set before

/--
info: 512 true, 522 true, 530 true
-/
#guard_msgs in
run_cmd logInfo m!"{← indexFor (some 510)}, {← indexFor (some 520)}, {← indexFor (some 530)}"

/-! The macro scopes a command takes are those of the state it ends in. -/

def takeScopes (n : Nat) : CommandElabM Unit := do for _ in [:n] do discard <| withFreshMacroScope getCurrMacroScope

elab "restore_scope" : command => do
  let before ← get
  takeScopes 10
  withInitQuotContext (some 606) do pure ()
  set before
elab "restore_scope " c:command : command => do
  let before ← get
  takeScopes 10
  elabCommand c
  set before
elab "keep_scopes " c:command : command => do
  takeScopes 10
  elabCommand c
  takeScopes 5
elab "restore_and_take " c:command : command => do
  let before ← get
  takeScopes 10
  elabCommand c
  set before
  takeScopes 3
  elabCommand c

syntax "decline_scopes " command : command
elab_rules : command | `(decline_scopes $c) => do
  takeScopes 2
  elabCommand c
elab_rules : command | `(decline_scopes $c) => do
  takeScopes 20
  elabCommand c
  throwUnsupportedSyntax
elab_rules : command | `(decline_scopes $_) => do
  withInitQuotContext (some 606) do takeScopes 30
  takeScopes 30
  throwUnsupportedSyntax

elab "scopes_of " c:command : command => do
  let before := (← get).nextMacroScope
  elabCommand c
  logInfo m!"{(← get).nextMacroScope - before}"

/--
info: 1
-/
#guard_msgs in
scopes_of restore_scope
#guard_msgs in
scopes_of restore_scope open Lean
/--
info: 17
-/
#guard_msgs in
scopes_of keep_scopes open Lean
/--
info: 19
-/
#guard_msgs in
scopes_of keep_scopes def restoredScopes := 1
/--
info: 5
-/
#guard_msgs in
scopes_of restore_and_take open Lean
/--
info: 4
-/
#guard_msgs in
scopes_of decline_scopes open Lean
/--
info: 8
-/
#guard_msgs in
scopes_of decline_scopes restore_and_take open Lean
/--
info: 17
---
info: 18
-/
#guard_msgs in
scopes_of scopes_of keep_scopes restore_scope

/-! Elaborators that call each other through leap's go on from one counter, whichever of them take scopes. -/

open Lean.Elab.Term Lean.Elab.Tactic Lean.Meta
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- The macro scope a tactic runs in was taken before the next fresh one. -/
elab "check_scope" : tactic => do
  let current ← getCurrMacroScope
  let fresh ← withFreshMacroScope getCurrMacroScope
  unless current < fresh do throwError "macro scope {current} is taken again as {fresh}"
elab "wrapped " t:tacticSeq : tactic => Tactic.evalTactic t
example : True := by wrapped check_scope; exact True.intro
example : True ∧ True := by
  wrapped
    constructor
    · wrapped check_scope; wrapped (first | check_scope; fail | check_scope); trivial
    all_goals wrapped check_scope; simp

elab "zero%" : term => do withFreshMacroScope do return mkNatLit 0
elab "scopes_in " t:term : command => liftTermElabM do
  let before := (← getThe Core.State).nextMacroScope
  discard <| elabTerm t none
  logInfo m!"{(← getThe Core.State).nextMacroScope - before}"

/--
info: 4
-/
#guard_msgs in
scopes_in (by wrapped (have := zero%; exact this) : Nat)

-- The scopes that leap's own elaborators take in between.
/--
info: 5
-/
#guard_msgs in
scopes_in let x := 1; zero%

/--
info: 11
-/
#guard_msgs in
scopes_in let x := 1; let y := 2; let z := 3; zero%

/--
info: 17
-/
#guard_msgs in
scopes_in (zero% + zero%, fun (a, b) => (a + b + zero% : Nat))

/--
info: 39
-/
#guard_msgs in
scopes_in (Id.run do { let mut x := zero%; for y in [1, 2] do { x := x + y + zero% }; return x } : Nat)

-- Lean code that simp calls.
simproc_decl takesScopes (_ + 0) := fun _ => do
  let next ← withFreshMacroScope getCurrMacroScope
  let again ← withFreshMacroScope getCurrMacroScope
  unless next < again do throwError "macro scope {next} is taken twice"
  return .continue
example (a b : Nat) : (a + 0) + (b + 0) = a + b := by simp only [takesScopes, Nat.add_zero]
/--
info: 20
-/
#guard_msgs in
scopes_in fun (a b : Nat) => (by simp only [takesScopes, Nat.add_zero] : (a + 0) + (b + 0) = a + b)

/-! The quotation context is the reader's. -/

elab "command_context" : command => do logInfo m!"{repr (← read).quotContext?}"
elab "term_context%" : term => return mkStrLit (toString (← readThe Core.Context).quotContext)
elab "tactic_context" : tactic => do logInfo m!"{(← readThe Core.Context).quotContext}"

/--
info: none
-/
#guard_msgs in
run_meta liftCommandElabM do elabCommand (← `(command_context))
/--
info: some `Other.context
---
info: "Other.context"
-/
#guard_msgs in
run_cmd withReader (fun ctx => { ctx with quotContext? := some `Other.context }) do
  elabCommand (← `(command_context))
  elabCommand (← `(#eval term_context%))
/--
info: none
-/
#guard_msgs in
run_cmd withReader (fun ctx => { ctx with quotContext? := none }) do elabCommand (← `(command_context))
/--
info: "Other.context"
---
info: Other.context
-/
#guard_msgs in
run_meta withTheReader Core.Context (fun ctx => { ctx with quotContext := `Other.context }) do
  logInfo m!"{← TermElabM.run' do elabTerm (← `(term_context%)) none}"
  discard <| TermElabM.run' do elabTermAndSynthesize (← `((by tactic_context; trivial : True))) none
/-- The hygienic names of terms are in the reader's context. -/
elab "names_in_other_context" : command => liftTermElabM do
  let e ← withTheReader Core.Context (fun ctx => { ctx with quotContext := `Other.context }) do
    elabTermAndSynthesize (← `(fun (a, b) => (a + b : Nat))) none
  logInfo m!"{e.bindingName!.toString}"
/--
info: x._@.Other.context._hyg.5
-/
#guard_msgs in
names_in_other_context

/-! Lean code can set any macro scope. -/

elab "report_scope" : command => do logInfo m!"{← getCurrMacroScope}, {(← get).nextMacroScope}"
/-- Runs `c` from the next macro scope `next`. -/
def runFrom (next : Nat) (c : Syntax) : CommandElabM Unit := do
  modify fun s => { s with nextMacroScope := next }
  elabCommand c
  logInfo m!"{(← get).nextMacroScope}"

/--
info: 1, 2
---
info: 2
-/
#guard_msgs in
run_cmd runFrom 1 (← `(report_scope))
/--
info: 0, 1
---
info: 1
-/
#guard_msgs in
run_cmd runFrom 0 (← `(report_scope))
/--
info: 9223372036854775808, 9223372036854775809
---
info: 9223372036854775809
-/
#guard_msgs in
run_cmd runFrom 9223372036854775808 (← `(report_scope))
/--
info: 9223372036854775806, 9223372036854775807
---
info: 9223372036854775807
-/
#guard_msgs in
run_cmd runFrom 9223372036854775806 (← `(report_scope))
macro "scoped_definition" : command => `(def numbered := 1)
/--
info: 9223372036854775905
---
info: [[9223372036854775901]]
-/
#guard_msgs in
run_cmd do
  runFrom 9223372036854775900 (← `(scoped_definition))
  let names := (← getEnv).constants.map₂.toList.map (·.1) |>.filter (·.eraseMacroScopes == `numbered)
  logInfo m!"{names.map fun n => (extractMacroScopes n).scopes}"
/--
info: [9223372036854775810], 9223372036854775839
-/
#guard_msgs in
run_meta do
  modifyThe Core.State fun s => { s with nextMacroScope := 9223372036854775808 }
  let e ← TermElabM.run' do elabTermAndSynthesize (← `(fun (a, b) => (a + b : Nat))) none
  logInfo m!"{(extractMacroScopes e.bindingName!).scopes}, {(← getThe Core.State).nextMacroScope}"
/--
info: [2], 8
-/
#guard_msgs in
run_meta do
  modifyThe Core.State fun s => { s with nextMacroScope := 1 }
  let e ← TermElabM.run' do elabTermAndSynthesize (← `(fun x => (x : Nat))) none
  logInfo m!"{(extractMacroScopes e.bindingName!).scopes}, {(← getThe Core.State).nextMacroScope}"
