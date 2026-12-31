module

public import VLean.Core
public import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.InfoTree.Main
public meta import Lean.PrettyPrinter.Delaborator.Basic

/-!
# Succinct proofs

A *claim* is a small file that shows that a theorem has a proof that Lean's kernel accepts, without the proof itself. It is made with
[vlean](https://github.com/zksecurity/vlean). This module lets a claim stand where the proof would:

```lean
succinct theorem riemannHypothesis : RiemannHypothesis from "rh.vclaim"

theorem riemannHypothesis : RiemannHypothesis := by
  vlean_verify "rh.vclaim"
```

Both check the file when the theorem is elaborated. leap's kernel hashes the theorem's statement, with every definition it
rests on, and looks for that hash among what the claim proves. The theorem then relies on the axiom `VLean.sound`, and on
those of Lean's standard axioms that the claim permits. `#print axioms` lists them. No other kernel accepts such a theorem.

`set_option trace.vlean true` shows what the verifier says about a claim that it refuses.
-/

public meta section

open Lean Meta Elab Tactic

initialize registerTraceClass `vlean

namespace VLean

/-- A theorem in a claim. -/
structure Proven where
  /-- The hash of its statement. -/
  statement : String
  levelParams : Nat
  deriving Inhabited

/-- A declaration that a claim proves. -/
structure Opening where
  /-- Its name, as vlean writes it. -/
  name : String
  theorem? : Option Proven
  /-- The axioms its hidden proof may rest on, by name or, when leap has no name for one, by address. -/
  axioms : Array String
  deriving Inhabited

/-- A claim whose proof is valid. -/
structure Claim where
  text : String
  openings : Array Opening
  deriving Inhabited

/-- What keeps vlean from hashing a statement. No claim can prove one with such a thing in it. -/
inductive Unhashable where
  /-- It uses this constant, which is `unsafe` or `partial`. -/
  | unsafeConstant (name : Name)
  /-- It rests on this axiom, which is not one of Lean's standard ones. -/
  | otherAxiom (name : Name)
  | tooLarge
  /-- It rests on this constant, which vlean knows by another definition. -/
  | otherDefinition (name : Name)
  deriving Inhabited

/-- Why a claim does not prove a theorem. -/
inductive Problem where
  /-- The file is not called a claim. -/
  | otherName
  /-- The path does not start at the folder of the source file. -/
  | absolute
  /-- There is no such file. `claims` are the claims next to where it was looked for. -/
  | missing (claims : Array String)
  | unreadable (why : String)
  | pointer
  | notAClaim (detail : String)
  /-- The file is a vlean file of this other kind. -/
  | otherKind (kind : String)
  /-- The claim is written in another format than leap reads. Its proof may be good. -/
  | otherFormat (detail : String)
  | otherVersion (detail : String)
  | damaged (detail : String)
  | conditional
  | unproven (detail : String)
  /-- leap has no verifier, whose place this is. -/
  | noVerifier (place : String)
  /-- The verifier gave no answer, or leap-kernel says no where it says yes. -/
  | failed (detail : String)
  /-- leap checks no claims on this system, for the reason `why`. -/
  | otherSystem (why : String)
  /-- The hidden proof rests on these axioms, besides the standard ones. -/
  | axioms (others : Array String)
  /-- The claim has another statement for the theorem's name. -/
  | otherStatement
  /-- The claim proves only these. -/
  | absent (names : Array String)
  | unhashable (why : Unhashable)
  deriving Inhabited

/-- What leap-kernel says about a certificate as the proof of `currentTheorem`. -/
inductive Reply where
  | accepted
  /-- The claim does not prove the theorem's statement, whose hash this is. -/
  | mismatch (statement : String)
  /-- vlean has no hash for the statement. -/
  | unhashable (why : Unhashable)
  /-- The statement has no hash for the name and the axioms in this certificate. -/
  | notFor (detail : String)
  | refused (detail : String)
  deriving Inhabited

/-- A theorem's name, universe parameters and closed statement, as they enter the environment. -/
structure Signature where
  name : Name
  levelParams : Array Name
  type : Expr
  deriving Inhabited

/-- Whether leap runs this code. It replaces this function and implements those below. The value here is false and
computed when it runs: Lean's compiler drops the branch that a constant rules out. -/
@[noinline] def inLeap : BaseIO Bool := return (← IO.monoNanosNow) == 0

/-- The theorem whose proof is being elaborated. -/
@[extern "leap_vlean_current_theorem"] opaque currentTheorem : BaseIO (Option Signature)

/-- Read the claim at `path`, which is relative to the source file, and check its proof. After `cancel` is set the answer means
nothing. -/
@[extern "leap_vlean_open_claim"] opaque openClaim (path : @& String) (cancel : @& Option IO.CancelToken) :
  BaseIO (Except Problem Claim)

/-- Whether leap-kernel takes `certificate` for the whole proof of `sig`. For `currentTheorem`, it is then its proof. -/
@[extern "leap_vlean_ask_kernel"] opaque askKernel (sig : @& Signature) (certificate : @& Expr) : BaseIO Reply

private def code (s : String) : MessageData := m!"`{s}`"

/--
The certificate that leap-kernel takes for a proof of `sig.type`, as the whole proof of a theorem and nowhere else: it
checks `claim` when it reads this term. The axioms that the hidden proof rests on are bound first, so that whatever
collects the axioms of a theorem finds them.
-/
def certificate (sig : Signature) (name claim : String) (axioms : Array Name) : CoreM Expr := do
  let sound := mkApp4 (mkConst ``VLean.sound) (mkStrLit name) (mkStrLit claim) sig.type (mkConst ``True.intro)
  axioms.foldrM (init := sound) fun a body => do
    let info ← getConstInfo a
    let levels := info.levelParams.map fun _ => Level.one
    return .letE a (info.instantiateTypeLevelParams levels) (mkConst a levels) body (nondep := false)

/-- What a claim proves for `sig` when its proof may use the theorems `hypotheses`: that their statements imply that of `sig`.
Without any, it is `sig` itself. -/
def given (sig : Signature) (hypotheses : Array Name) : CoreM Signature := do
  if hypotheses.isEmpty then return sig
  let type ← hypotheses.foldrM (init := sig.type) fun h type => return .forallE `h (← getConstInfo h).type type .default
  return { sig with name := .str sig.name "_given", type }

section
open PrettyPrinter.Delaborator SubExpr

/-! Terms are shown without the text of their claim, which is hundreds of kilobytes. -/

@[app_delab VLean.sound] def delabSound : Delab := do
  guard <| (← getExpr).isAppOfArity ``VLean.sound 4
  `($(mkIdent ``VLean.sound) $(← withNaryArg 0 delab) ⋯ $(← withNaryArg 2 delab) $(← withNaryArg 3 delab))

@[app_delab VLean.Accepted] def delabAccepted : Delab := do
  guard <| (← getExpr).isAppOfArity ``VLean.Accepted 3
  `($(mkIdent ``VLean.Accepted) $(← withNaryArg 0 delab) ⋯ $(← withNaryArg 2 delab))

end

/-- The axioms that a hidden proof may rest on. -/
def standardAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- `n` as vlean writes it, unless it has a component that vlean cannot write: a text component in `«»` where it could be
read as something else, a number bare. -/
def spelling? (n : Name) : Option String :=
  (".".intercalate ·) <$> n.components.mapM fun
    | .num _ k => some (toString k)
    | .str _ s =>
      if s.contains '«' || s.contains '»' then none
      else if s.contains '.' || s.all Char.isDigit then some s!"«{s}»"
      else some s
    | .anonymous => none

/-- A certificate by which leap-kernel accepts `sig`, with the opening of `claim` that it is for.

The theorem's own name is tried first, and then the others: leap-kernel hashes the statement for the name and axioms of one
opening at a time, and can refuse those alone, for a name that the statement itself uses for example. Once it says which hash
the statement has, only the openings with that hash are left. -/
def prove (sig : Signature) (claim : Claim) : CoreM (Except Problem (Opening × Array Name × Expr)) := do
  let own := spelling? sig.name
  let foreign (o : Opening) := o.axioms.filter fun a => !standardAxioms.any (toString · == a)
  let ask (o : Opening) := do
    let axioms := standardAxioms.filter (o.axioms.contains <| toString ·)
    let proof ← certificate sig o.name claim.text axioms
    return ((o, axioms, proof), ← askKernel sig proof)
  let theorems := claim.openings.filter (·.theorem?.any (·.levelParams == sig.levelParams.size))
  let (named, others) := theorems.partition (own == some ·.name)
  let (usable, unusable) := (named ++ others).partition (foreign · |>.isEmpty)
  let elsewhere :=
    if claim.openings.any (own == some ·.name) then .otherStatement else .absent (claim.openings.map (·.name))
  let mut left := (usable ++ unusable).toList
  let mut hash? : Option String := none
  while true do
    let o :: rest := left | break
    left := rest
    let (found, reply) ← ask o
    match reply with
    | .accepted => return .ok found
    | .refused detail => return .error <| .failed detail
    | .unhashable why => return .error <| .unhashable why
    | .notFor _ => continue
    | .mismatch hash =>
      if hash?.isSome then
        return .error <| .failed s!"leap-kernel does not take the opening `{o.name}`, which has the statement's hash"
      hash? := some hash
      let same := (o :: rest).filter (·.theorem?.any (·.statement == hash))
      left := same.filter (foreign · |>.isEmpty)
      if let (o :: _, []) := (same, left) then return .error <| .axioms (foreign o)
  return .error elsewhere

/-- What the verifier says about a claim that it refuses, for `trace.vlean`. -/
def Problem.detail? : Problem → Option String
  | .notAClaim d | .otherFormat d | .otherVersion d | .damaged d | .unproven d | .noVerifier d | .failed d => d
  | .axioms others => s!"the other axioms: {others}"
  | _ => none

/-- The message for a claim that does not prove `sig`. -/
def Problem.message (sig : Signature) (path : String) (problem : Problem) : MessageData :=
  -- The theorem is not in the environment yet, so its name is text.
  let thm := code (toString sig.name)
  let claim := code path
  match problem with
  | .absolute =>
    m!"The path {claim} is absolute. Give the claim's path from the folder of this source file, so that every checkout \
      of the project reads its own claim."
  | .missing claims =>
    let others := if claims.isEmpty then m!"" else
      m!"\n\nClaims in that folder: {MessageData.joinSep (claims.toList.map code) ", "}"
    m!"There is no file {claim}. The path starts at the folder of this source file. If this project has proved {thm} before, \
      `leap succinct open` writes the claim again.{others}"
  | .unreadable why => m!"The claim {claim} cannot be read: {why}"
  | .pointer => m!"{claim} is a Git LFS pointer, not the claim itself. Fetch the claim with `git lfs pull`."
  | .notAClaim _ => m!"{claim} is not a vlean claim."
  | .otherName =>
    let what := if path.endsWith ".vlean" then m!" It holds the complete proof." else m!""
    m!"{claim} is not a claim.{what} Give the claim for {thm} here, a small file whose name ends in `.vclaim`."
  | .otherKind _ =>
    m!"{claim} is not a claim, although it is called one: it holds other data of vlean. Give the claim for {thm} here."
  | .otherFormat _ =>
    m!"{claim} was opened with another version of vlean than this leap has. Open it again from its publication with the \
      matching vlean. The proof stays the same."
  | .otherVersion _ => m!"{claim} is for another version of vlean than this leap has. Make a new claim with the matching vlean."
  | .damaged _ => m!"The claim {claim} is damaged or incomplete. Restore the file, or open the claim again."
  | .conditional =>
    m!"The proof in {claim} builds on declarations that it does not prove. Compose it with the publication it extends, \
      and open the claim from the result."
  | .unproven _ =>
    m!"The proof in {claim} is not valid. The file has been changed, or it is for another version of vlean than this leap \
      has. Restore the file, or open the claim again."
  | .axioms others =>
    let (known, unknown) := others.partition (· == toString ``sorryAx)
    let used := known.toList.map code ++ match unknown.size with
      | 0 => []
      | 1 => [m!"an axiom of its own"]
      | n => [m!"{n} axioms of its own"]
    let next := if known.isEmpty then
        m!"Prove the theorem without them, or make them hypotheses of the theorem, and make a new claim."
      else
        m!"The proof was unfinished when the claim was made. Finish it, and make a new claim."
    m!"{claim} proves {thm}, but the hidden proof uses more than Lean's standard axioms: \
      {MessageData.joinSep used ", "}\n\n{next}"
  | .otherStatement =>
    let order := if sig.levelParams.size > 1 then m!" The order of its universe parameters counts too." else m!""
    m!"{claim} proves a different statement named {thm}. Here it says{indentExpr sig.type}\n\n\
      Either this statement has changed since the claim was made, or a definition it uses has. Undo the change, or \
      bring back the theorem's proof and make a new claim. An update of Lean, leap or a library can also change a definition.{order}"
  | .absent names =>
    let shown := (names.toList.take 5).map code
    let shown := if names.size > 5 then shown ++ [m!"{names.size - 5} more"] else shown
    let given := if names.any (·.endsWith "._given") then m!"\n\nA theorem whose name ends in `_given` is proved from the statements of \
      others. For the theorem without that ending, name those after the claim, all of them and in the order in which the claim was made: \
      `vlean_verify \"FILE.vclaim\" using A, B`." else m!""
    m!"{claim} does not prove {thm}. It proves {MessageData.joinSep shown ", "}. Use the claim that was made for {thm}, \
      or make one.{given}"
  | .unhashable (.unsafeConstant name) =>
    m!"No claim can prove {thm}: its statement uses `{.ofConstName name}`, which is `unsafe` or `partial`."
  | .unhashable (.otherAxiom name) =>
    m!"No claim can prove {thm}: its statement uses the axiom `{.ofConstName name}`. Claims permit only Lean's standard axioms."
  | .unhashable .tooLarge =>
    m!"No claim can prove {thm}: its statement has a number, text or name that is too large for vlean."
  | .unhashable (.otherDefinition name) =>
    m!"No claim can prove {thm} here: its statement rests on `{.ofConstName name}`, which is not defined here as in Lean 4.36, \
      the version that vlean is made for."
  | .noVerifier _ => m!"leap could not verify the claim {claim}: its verifier is missing. If leap was updated \
      while this editor was open, restart the editor. Otherwise install leap again."
  | .failed _ => m!"leap could not verify the claim {claim}. `set_option trace.vlean true` before the theorem shows why."
  | .otherSystem why => m!"{why}, so {claim} cannot stand for a proof here."

/-- The hover of a claim's path: what the claim shows. It stands for the proof of the theorem `name`, by a certificate for `sig`. -/
private def addClaimInfo (path : TSyntax `str) (name : Name) (sig : Signature) (claim : Claim) (used : Opening) (axioms : Array Name) :
    TacticM Unit := do
  let axioms := if axioms.isEmpty then "no standard axioms" else
    "the standard axioms " ++ ", ".intercalate (axioms.toList.map (s!"`{·}`"))
  let provedAs := if used.name == toString sig.name then "" else s!" It was proved as `{used.name}`."
  let others := match claim.openings.size with
    | 1 => ""
    | 2 => " The claim proves one other declaration."
    | n => s!" The claim proves {n - 1} other declarations."
  let doc := s!"leap verified this claim for `{name}`.{provedAs}{others}\n\n\
    The theorem relies on `VLean.sound`. The claim permits {axioms}."
  pushInfoLeaf <| .ofDelabTermInfo {
    elaborator := .anonymous, stx := path, lctx := {}, expectedType? := none, expr := toExpr path.getString
    mkDocString? := some fun _ => pure doc }

/-- The local hypotheses that a proof of `sig` applies to, when the goal is `sig` with its hypotheses introduced. -/
private def wholeGoal? (sig : Signature) : TacticM (Option (Array Expr)) := withMainContext do
  unless (← getGoals).length == 1 do return none
  let xs := (← getLCtx).foldl (init := #[]) fun xs d =>
    if d.isImplementationDetail || d.isLet then xs else xs.push d.toExpr
  let mut type := sig.type
  for x in xs do
    let .forallE _ d b _ := type.consumeMData | return none
    unless ← isDefEq d (← inferType x) do return none
    type := b.instantiate1 x
  return if ← isDefEq type (← getMainTarget) then some xs else none

/--
`vlean_verify "file.vclaim"` proves a theorem by a vlean claim, a small file that shows that the theorem has a proof, without
containing it. The theorem relies on the axiom `VLean.sound`. The path is relative to the source file.

The claim has to be for exactly this statement, with the definitions it rests on. The name of the theorem can differ.
The tactic is the whole proof of a named `theorem`. `succinct theorem` says the same in one line.

`vlean_verify "file.vclaim" using A, B` takes a claim that proves the statement from those of `A` and `B`, which are theorems, or anything
else that proves a proposition. The theorem then relies on what they rely on too.
-/
syntax (name := vleanVerify) "vlean_verify " str (" using " ident,+)? : tactic

/-- The theorem, or other proof of a proposition, that `id` names, for a hypothesis of a claim. -/
private def hypothesis (id : Ident) : TacticM Name := do
  let name ← realizeGlobalConstNoOverloadWithInfo id
  let info ← getConstInfo name
  unless info.levelParams.isEmpty do
    throwErrorAt id "`{.ofConstName name}` is about every universe, and a hypothesis of a claim is about one."
  unless ← isProp info.type do throwErrorAt id "`{.ofConstName name}` does not prove anything, so it cannot be a hypothesis of a claim."
  return name

@[tactic vleanVerify] def evalVLeanVerify : Tactic := fun stx => do
  let path : TSyntax `str := ⟨stx[1]⟩
  unless ← inLeap do
    throwError "Checking a claim takes leap, whose kernel knows vlean. Build this file with `leap build`."
  let some sig ← currentTheorem
    | throwError "`vlean_verify` only proves a named `theorem`, outside a `mutual` block. State this as a `theorem`."
  let some xs ← wholeGoal? sig
    | throwError "`vlean_verify` proves a whole theorem, not a step of its proof. This goal is not the statement of \
        {code (toString sig.name)}:{indentExpr (← getMainTarget)}\n\n\
        State the goal as a theorem of its own, prove that one with a claim, and use it here."
  let hypotheses ← (stx[2][1].getSepArgs.map (⟨·⟩)).mapM hypothesis
  let goal := sig
  let sig ← given sig hypotheses
  let file := path.getString
  let opened ← if file.endsWith ".vclaim" then openClaim file (← readThe Core.Context).cancelTk? else pure (.error .otherName)
  Core.checkInterrupted
  let result ← match opened with
    | .ok claim => (·.map (claim, ·)) <$> prove sig claim
    | .error problem => pure (.error problem)
  match result with
  | .error problem =>
    if let some detail := problem.detail? then
      withRef path do trace[vlean] "{file}: {detail}"
    throwErrorAt path (problem.message { sig with name := goal.name } file)
  | .ok (claim, opening, axioms, proof) =>
    addClaimInfo path goal.name sig claim opening axioms
    let mut proof := proof
    unless hypotheses.isEmpty do
      -- A certificate is the whole proof of a theorem, so the claim's has one of its own.
      addDecl <| .thmDecl { name := sig.name, levelParams := sig.levelParams.toList, type := sig.type, value := proof }
      proof := mkAppN (mkConst sig.name (goal.levelParams.toList.map .param)) (hypotheses.map (mkConst ·))
    (← getMainGoal).assign (mkAppN proof xs)
    replaceMainGoal []

/--
`succinct theorem name : statement from "file.vclaim"` states a theorem whose proof is a vlean claim, a small file that
shows that the theorem has a proof, without containing it. The theorem relies on the axiom `VLean.sound`. The path is relative to the source file.

The claim has to be for exactly this statement, with the definitions it rests on. The name of the theorem can differ.
-/
syntax (name := succinctTheorem) declModifiers
  group("succinct " "theorem " declId ppIndent(declSig) " from " str) : command

@[macro succinctTheorem] def expandSuccinctTheorem : Macro := fun stx => do
  let decl := stx[1]
  let path : TSyntax `str := ⟨decl[5]⟩
  let proof ← withRef path `(tactic| vlean_verify $path)
  let value ← withRef decl[4] `(Parser.Command.declValSimple| := by $proof:tactic)
  let keyword := mkAtomFrom decl[1] "theorem" (canonical := true)
  let decl := .node decl.getHeadInfo ``Parser.Command.theorem #[keyword, decl[2], decl[3], value]
  return .node .none ``Parser.Command.declaration #[stx[0], decl]

end VLean
