"""What `MetaM` finds out about terms with constants whose bodies or parts the exported view of a module doesn't have, asked in the module's own view and
the exported one, in random order, so that an answer kept from one view shows when it is given in the other."""
from random import Random

COMPONENT = 'exported view'

PRELUDE = '''module
public import Lean
meta import Lean
public section
/-! Constants whose bodies or parts the exported view doesn't have. -/
def hiddenDef (n : Nat) : Nat := n + 1
@[expose] def shownDef (n : Nat) : Nat := n + 1
private def privDef (n : Nat) : Nat := n + 2
abbrev hiddenAbbrev (n : Nat) : Type := Fin (n + 1)
def hiddenRec : Nat → Nat | 0 => 0 | n + 1 => hiddenRec n + 1
@[expose] def shownRec : Nat → Nat | 0 => 0 | n + 1 => shownRec n + 1
def hiddenWf (n : Nat) : Nat := if h : n = 0 then 0 else hiddenWf (n / 2) termination_by n decreasing_by omega
def hiddenMatch (o : Option Nat) (b : Bool) : Nat := match o, b with | some n, true => n | _, _ => 0
@[expose] def shownMatch (o : Option Nat) (b : Bool) : Nat := match o, b with | some n, true => n | none, false => 1 | _, _ => 0
structure PrivMk where
  private mk ::
  a : Nat
  b : a = a
structure PrivField where
  a : Nat
  private b : Nat
private structure Priv where
  a : Nat
class Cls (α : Type) where
  op : α → Nat
instance hiddenInst : Cls Nat := ⟨fun n => n + 1⟩
instance shownInst : Cls Bool := ⟨fun _ => 1⟩
private instance privInst : Cls String := ⟨fun _ => 2⟩
inductive Ind | a (n : Nat) | b (i : Ind)
private inductive PrivInd | a (n : Nat) | b (i : PrivInd)
theorem hiddenThm : hiddenDef 1 = 2 := by unfold hiddenDef; rfl
opaque hiddenOpaque : Bool
def hiddenPair : Nat × Nat := (1, 2)
@[irreducible, expose] def irred (n : Nat) : Nat := n + 1
def privMkVal : PrivMk := ⟨3, rfl⟩
@[expose] def viaPriv (n : Nat) : Nat := hiddenDef n + 1
end
open Lean Meta Elab
/-- The subject terms: closed, with the parts of the hidden values that a term can reach. -/
meta def subjects : MetaM (Array (String × Expr)) := withoutExporting do
  let c (n : Name) := mkConst n
  let one := mkNatLit 1
  let value (n : Name) : MetaM Expr := return ((← getConstInfo n).value?.getD (mkConst `none))
  let mut out := #[]
  for n in [``hiddenDef, ``shownDef, ``privDef, ``hiddenAbbrev, ``hiddenRec, ``shownRec, ``hiddenWf, ``irred, ``viaPriv] do
    out := out.push (toString n.componentsRev.head!, mkApp (c n) one)
    out := out.push (s!"{n.componentsRev.head!} alone", c n)
    out := out.push (s!"{n.componentsRev.head!}'s value", (mkApp (← value n) one).headBeta)
  for n in [``hiddenMatch, ``shownMatch] do
    let args := #[mkApp2 (mkConst ``Option.some [0]) (c ``Nat) one, c ``Bool.true]
    out := out.push (toString n, mkAppN (c n) args)
    out := out.push (s!"{n}'s value", (← value n).beta args)
    out := out.push (s!"{n}'s value, stuck", (← value n).beta #[args[0]!, mkConst ``hiddenOpaque])
  for n in [``PrivMk.a, ``PrivMk.b] do out := out.push (toString n, mkApp (c n) (c ``privMkVal))
  out := out.push ("PrivMk.a of mk", mkApp (c ``PrivMk.a) (← value ``privMkVal))
  out := out.push ("PrivMk proj", .proj ``PrivMk 0 (← value ``privMkVal))
  out := out.push ("PrivField.b", mkApp (c ``PrivField.b) (mkApp2 (c ``PrivField.mk) one one))
  out := out.push ("PrivField proj", .proj ``PrivField 1 (mkApp2 (c ``PrivField.mk) one one))
  out := out.push ("Priv.a", mkApp (c ``Priv.a) (mkApp (c ``Priv.mk) one))
  out := out.push ("op hiddenInst", mkApp3 (c ``Cls.op) (c ``Nat) (c ``hiddenInst) one)
  out := out.push ("op shownInst", mkApp3 (c ``Cls.op) (c ``Bool) (c ``shownInst) (c ``Bool.true))
  out := out.push ("op privInst", mkApp3 (c ``Cls.op) (c ``String) (c ``privInst) (mkStrLit ""))
  out := out.push ("Ind.casesOn", mkAppN (mkConst ``Ind.casesOn [1]) #[.lam `x (c ``Ind) (c ``Nat) .default, mkApp (c ``Ind.a) one, .lam `n (c ``Nat) (.bvar 0) .default, .lam `n (c ``Ind) one .default])
  out := out.push ("PrivInd.casesOn", mkAppN (mkConst ``PrivInd.casesOn [1]) #[.lam `x (c ``PrivInd) (c ``Nat) .default, mkApp (c ``PrivInd.a) one, .lam `n (c ``Nat) (.bvar 0) .default, .lam `n (c ``PrivInd) one .default])
  out := out.push ("hiddenThm", c ``hiddenThm)
  out := out.push ("hiddenPair.1", .proj ``Prod 0 (c ``hiddenPair))
  out := out.push ("hiddenPair.fst", mkApp3 (mkConst ``Prod.fst [0, 0]) (c ``Nat) (c ``Nat) (c ``hiddenPair))
  out := out.push ("unknown", mkApp (c `nowhere) one)
  return out
meta def shown (x : MetaM MessageData) : MetaM MessageData := do
  -- The message keeps the context that has its metavariables.
  try withTheReader Core.Context (fun c => { c with maxRecDepth := 200 }) <| withNewMCtxDepth do addMessageContext (← x) catch e => return m!"! {e.toMessageData}"
meta def head (e : Expr) : MetaM Name := do
  let some n := e.getAppFn.constName? | throwError "no constant"
  return n
meta def ofExpr (x : MetaM Expr) : MetaM MessageData := return m!"{← x}"
meta def ofOpt (x : MetaM (Option Expr)) : MetaM MessageData := return m!"{← x}"
meta def reduceM : Expr → MetaM MessageData := fun e => do
    match ← reduceMatcher? e with
    | .reduced e => return m!"reduced {e}" | .stuck e => return m!"stuck {e.getAppFn}" | .notMatcher => return "not" | .partialApp => return "partial"
meta def ops : List (String × (Expr → MetaM MessageData)) := [
  ("inferType", (ofExpr <| inferType ·)), ("check", fun e => do check e; return "ok"),
  ("whnf", (ofExpr <| whnf ·)), ("whnfR", (ofExpr <| whnfR ·)), ("whnfI", (ofExpr <| whnfI ·)), ("whnfCore", (ofExpr <| whnfCore ·)),
  ("whnfAll", fun e => ofExpr <| withTransparency .all <| whnf e), ("reduce", (ofExpr <| reduce ·)),
  ("unfoldDefinition?", (ofOpt <| unfoldDefinition? ·)), ("delta?", (ofOpt <| delta? ·)), ("reduceMatcher?", reduceM),
  ("reduceRecMatcher?", (ofOpt <| reduceRecMatcher? ·)), ("reduceProj?", (ofOpt <| reduceProj? ·)), ("unfoldProjInst?", (ofOpt <| unfoldProjInst? ·)),
  ("isConstructorApp?", fun e => return m!"{(← isConstructorApp? e).map (·.name)}"), ("isConstructorApp'?", fun e => return m!"{(← isConstructorApp'? e).map (·.name)}"),
  ("getFunInfo", fun e => return m!"{(← getFunInfo e.getAppFn).paramInfo.size}"), ("mkCongrSimp?", fun e => return m!"{(← mkCongrSimp? e.getAppFn).map (·.type)}"),
  ("mkHCongr", fun e => return m!"{(← mkHCongr e.getAppFn).type}"),
  ("isDefEq lit", fun e => return m!"{← isDefEq e (mkNatLit 2)}"), ("isDefEq self", fun e => return m!"{← isDefEq e (mkApp (.lam `x (mkConst ``Nat) (e.liftLooseBVars 0 1) .default) (mkNatLit 0))}"),
  ("DiscrTree", fun e => return m!"{repr (← DiscrTree.mkPath e)}"), ("isProp", fun e => return m!"{← isProp e}"), ("isProof", fun e => return m!"{← isProof e}"), ("isTypeFormer", fun e => return m!"{← isTypeFormer e}"),
  ("matchMatcherApp?", fun e => return m!"{(← matchMatcherApp? e (alsoCasesOn := true)).map (·.matcherName)}"), ("simp", fun e => do
    let (r, _) ← Meta.simp e (← Simp.mkContext {} #[] {}); return m!"{r.expr}"),
  ("simp all", fun e => do let (r, _) ← Meta.simp e (← Simp.Context.mkDefault) (← Simp.getSimprocs >>= fun s => pure #[s]); return m!"{r.expr}"),
  ("dsimp", fun e => do let (r, _) ← Meta.dsimp e (← Simp.mkContext {} #[] {}); return m!"{r}"),
  ("simpMatch", fun e => return m!"{(← Split.simpMatch e).expr}"), ("unfold", fun e => return m!"{(← Meta.unfold e (← head e)).expr}"),
  ("getEqnsFor?", fun e => return m!"{← getEqnsFor? (← head e)}"), ("getUnfoldEqnFor?", fun e => return m!"{← getUnfoldEqnFor? (← head e) (nonRec := true)}"),
  ("getEquationsFor", fun e => do
    let n ← head e
    if (← getMatcherInfo? n).isNone then throwError "no matcher"
    return m!"{(← Match.getEquationsFor n).eqnNames}"), ("split", fun e => do
    let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq e e)
    return m!"{(← splitTarget? goal.mvarId!).map (·.map MessageData.ofGoal)}"),
  ("cases", fun e => do
    let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq e e)
    let (xs, goal) ← goal.mvarId!.generalize #[{ expr := e }]
    return m!"{(← goal.cases xs[0]!).map (MessageData.ofGoal ·.mvarId)}"),
  ("rfl", fun e => do let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq e (← whnf e)); goal.mvarId!.refl; return m!"{← instantiateMVars goal}"),
  ("getUnfoldableConst?", fun e => return m!"{(← getUnfoldableConst? (← head e)).map (·.name)}"),
  ("getMatcherInfo?", fun e => return m!"{(← getMatcherInfo? (← head e)).map (·.numAlts)}")]
/-- The operations on the subjects, each in the exported view or the module's own, in one run, so that what an earlier one leaves is there for the next. -/
meta def answers (steps : List (Nat × Nat × Bool)) : MetaM MessageData := do
  let mut m := m!""
  for (i, j, exported) in steps do
    let (n, e) := (← subjects)[i]!
    let (o, f) := ops[j]!
    m := m ++ m!"{n}, {o}{if exported then ", exported" else ""}: {← shown (withExporting (isExporting := exported) (f e))}\\n"
  return m
meta def ask (steps : List (Nat × Nat × Bool)) : MetaM Unit := do logInfo (← answers steps)
/-! Some answers that say the operations do what they are for, in a view that has the constant and in one that doesn't. -/
run_meta
  for (step, part) in [((0, 35, false), "case succ"), ((0, 35, true), "case succ"), ((29, 34, false), "case h_2"), ((29, 1, false), "check: ok"),
      ((29, 1, true), "Unknown constant"), ((29, 10, false), "stuck @Bool.rec"), ((29, 10, true), "Unknown constant"), ((43, 2, true), "whnf, exported: 1")] do
    let said ← (← answers [step]).toString
    unless (said.splitOn part).length > 1 do logError m!"expected {part} in {said}"'''
SUBJECTS, OPERATIONS = 49, 39


def declarations(r: Random, n: int) -> tuple[str, list[str]]:
    def step(subject: int) -> str:
        return f'({subject}, {r.randrange(OPERATIONS)}, {r.choice(["true", "false"])})'

    def declaration() -> str:
        subjects = [r.randrange(SUBJECTS) for _ in range(2)]
        return f'run_meta ask [{", ".join(step(r.choice(subjects)) for _ in range(12))}]'

    return PRELUDE, [declaration() for _ in range(n)]
