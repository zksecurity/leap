import Lean
open Lean Elab Command Term

/-! Term elaborators that run a command, in every kind of place in a declaration. The declaration around them goes on with
its own state: its name, universe names and section variables, its holes, lifted definitions and auxiliary declarations. -/

set_option linter.unusedVariables false
set_option warn.classDefReducibility false

/-- A new name for the declaration that a term elaborator makes: one of the declaration around it, as Lean asks for in a
theorem. -/
def newName (base : String) : TermElabM Ident := do
  let env ← getEnv
  let decl := privateToUserName ((← getDeclName?).getD `outside)
  let mut i := 0
  while env.contains (decl ++ .mkSimple s!"{base}{i}") do i := i + 1
  return mkIdent (decl ++ .mkSimple s!"{base}{i}")

elab "runs" : term => do
  liftCommandElabM (elabCommand (← `(open Nat)))
  return mkNatLit 3
elab "defs" : term => do
  let n ← newName "helper"
  liftCommandElabM (elabCommand (← `(def $n (n : Nat) : Nat := match n with | 0 => 5 | n+1 => $n n)))
  return mkNatLit 3
elab "thms" : term => do
  let n ← newName "lemm"
  liftCommandElabM (elabCommand (← `(theorem $n (n : Nat) : n + 0 = n := by simp)))
  return mkNatLit 3
elab "name!" : term => return toExpr ((← getDeclName?).getD `none).toString

namespace AutoRuns
def a (x : α) : α × Nat := (x, runs)
/--
info: @a : {α : Type u_1} → α → α × Nat
-/
#guard_msgs in
#check @a
end AutoRuns

namespace AutoDefs
def a (x : α) : α × Nat := (x, defs)
/--
info: @a : {α : Type u_1} → α → α × Nat
-/
#guard_msgs in
#check @a
end AutoDefs

namespace AutoThms
def a (x : α) : α × Nat := (x, thms)
/--
info: @a : {α : Type u_1} → α → α × Nat
-/
#guard_msgs in
#check @a
end AutoThms

namespace DoRuns
def a : Nat := Id.run do
  let mut s := 0
  for i in [1,2] do s := s + i + runs
  return s
/--
info: 9
-/
#guard_msgs in
#eval a
end DoRuns

namespace DoDefs
def a : Nat := Id.run do
  let mut s := 0
  for i in [1,2] do s := s + i + defs
  return s
/--
info: 9
-/
#guard_msgs in
#eval a
end DoDefs

namespace DoThms
def a : Nat := Id.run do
  let mut s := 0
  for i in [1,2] do s := s + i + thms
  return s
/--
info: 9
-/
#guard_msgs in
#eval a
end DoThms

namespace EvalRuns
/--
info: 4
-/
#guard_msgs in
#eval (runs : Nat) + 1
/--
info: 3 : Nat
-/
#guard_msgs in
#check (runs : Nat)
example : (runs : Nat) = 3 := by decide
end EvalRuns

namespace EvalDefs
/--
info: 4
-/
#guard_msgs in
#eval (defs : Nat) + 1
/--
info: 3 : Nat
-/
#guard_msgs in
#check (defs : Nat)
example : (defs : Nat) = 3 := by decide
end EvalDefs

namespace EvalThms
/--
info: 4
-/
#guard_msgs in
#eval (thms : Nat) + 1
/--
info: 3 : Nat
-/
#guard_msgs in
#check (thms : Nat)
example : (thms : Nat) = 3 := by decide
end EvalThms

namespace HoleRuns
/--
error: don't know how to synthesize placeholder for argument `head`
context:
⊢ Nat
-/
#guard_msgs in
def a : List Nat := [runs, _]
end HoleRuns

namespace HoleDefs
/--
error: don't know how to synthesize placeholder for argument `head`
context:
⊢ Nat
-/
#guard_msgs in
def a : List Nat := [defs, _]
end HoleDefs

namespace HoleThms
/--
error: don't know how to synthesize placeholder for argument `head`
context:
⊢ Nat
-/
#guard_msgs in
def a : List Nat := [thms, _]
end HoleThms

namespace IndRuns
inductive I : Nat → Type | a (n : Nat) : I (n + runs)
/--
info: inductive IndRuns.I : Nat → Type
number of parameters: 0
constructors:
IndRuns.I.a : (n : Nat) → I (n + 3)
-/
#guard_msgs in
#print I
end IndRuns

namespace IndDefs
inductive I : Nat → Type | a (n : Nat) : I (n + defs)
/--
info: inductive IndDefs.I : Nat → Type
number of parameters: 0
constructors:
IndDefs.I.a : (n : Nat) → I (n + 3)
-/
#guard_msgs in
#print I
end IndDefs

namespace IndThms
inductive I : Nat → Type | a (n : Nat) : I (n + thms)
/--
info: inductive IndThms.I : Nat → Type
number of parameters: 0
constructors:
IndThms.I.a : (n : Nat) → I (n + 3)
-/
#guard_msgs in
#print I
end IndThms

namespace InstRuns
instance : Inhabited String := ⟨toString runs⟩
/--
info: "3"
-/
#guard_msgs in
#eval (default : String)
end InstRuns

namespace InstDefs
instance : Inhabited String := ⟨toString defs⟩
/--
info: "3"
-/
#guard_msgs in
#eval (default : String)
end InstDefs

namespace InstThms
instance : Inhabited String := ⟨toString thms⟩
/--
info: "3"
-/
#guard_msgs in
#eval (default : String)
end InstThms

namespace InstargRuns
def a : Nat := id (α := _) runs + (inferInstance : Inhabited Nat).default
/--
info: 3
-/
#guard_msgs in
#eval a
end InstargRuns

namespace InstargDefs
def a : Nat := id (α := _) defs + (inferInstance : Inhabited Nat).default
/--
info: 3
-/
#guard_msgs in
#eval a
end InstargDefs

namespace InstargThms
def a : Nat := id (α := _) thms + (inferInstance : Inhabited Nat).default
/--
info: 3
-/
#guard_msgs in
#eval a
end InstargThms

namespace LetrecRuns
def a (n : Nat) : Nat :=
  let rec go : Nat → Nat | 0 => n | k+1 => go k + 1
  go 2 + runs
/--
info: 6
-/
#guard_msgs in
#eval a 1
end LetrecRuns

namespace LetrecDefs
def a (n : Nat) : Nat :=
  let rec go : Nat → Nat | 0 => n | k+1 => go k + 1
  go 2 + defs
/--
info: 6
-/
#guard_msgs in
#eval a 1
end LetrecDefs

namespace LetrecThms
def a (n : Nat) : Nat :=
  let rec go : Nat → Nat | 0 => n | k+1 => go k + 1
  go 2 + thms
/--
info: 6
-/
#guard_msgs in
#eval a 1
end LetrecThms

namespace Letrec2Runs
def a (n : Nat) : Nat :=
  runs + let rec go : Nat → Nat | 0 => n | k+1 => go k + runs
  go 2
/--
info: 10
-/
#guard_msgs in
#eval a 1
end Letrec2Runs

namespace Letrec2Defs
def a (n : Nat) : Nat :=
  defs + let rec go : Nat → Nat | 0 => n | k+1 => go k + defs
  go 2
/--
info: 10
-/
#guard_msgs in
#eval a 1
end Letrec2Defs

namespace Letrec2Thms
def a (n : Nat) : Nat :=
  thms + let rec go : Nat → Nat | 0 => n | k+1 => go k + thms
  go 2
/--
info: 10
-/
#guard_msgs in
#eval a 1
end Letrec2Thms

namespace MatchRuns
def a (k : Nat) : Nat := match k, runs with | 0, 3 => 1 | _, _ => 2
/--
info: 1
-/
#guard_msgs in
#eval a 0
/--
info: 'MatchRuns.a' does not depend on any axioms
-/
#guard_msgs in
#print axioms a
end MatchRuns

namespace MatchDefs
def a (k : Nat) : Nat := match k, defs with | 0, 3 => 1 | _, _ => 2
/--
info: 1
-/
#guard_msgs in
#eval a 0
/--
info: 'MatchDefs.a' does not depend on any axioms
-/
#guard_msgs in
#print axioms a
end MatchDefs

namespace MatchThms
def a (k : Nat) : Nat := match k, thms with | 0, 3 => 1 | _, _ => 2
/--
info: 1
-/
#guard_msgs in
#eval a 0
/--
info: 'MatchThms.a' does not depend on any axioms
-/
#guard_msgs in
#print axioms a
end MatchThms

namespace Match2Runs
def a (k : Nat) : Nat := (match k with | 0 => 1 | _ => 2) + runs + (match k with | 0 => 1 | _ => 2)
/--
info: 5
-/
#guard_msgs in
#eval a 0
end Match2Runs

namespace Match2Defs
def a (k : Nat) : Nat := (match k with | 0 => 1 | _ => 2) + defs + (match k with | 0 => 1 | _ => 2)
/--
info: 5
-/
#guard_msgs in
#eval a 0
end Match2Defs

namespace Match2Thms
def a (k : Nat) : Nat := (match k with | 0 => 1 | _ => 2) + thms + (match k with | 0 => 1 | _ => 2)
/--
info: 5
-/
#guard_msgs in
#eval a 0
end Match2Thms

namespace MutualRuns
mutual
def a : Nat → Nat | 0 => runs | n+1 => b n
def b : Nat → Nat | 0 => 1 | n+1 => a n + runs
end
/--
info: 9
-/
#guard_msgs in
#eval a 4
end MutualRuns

namespace MutualDefs
mutual
def a : Nat → Nat | 0 => defs | n+1 => b n
def b : Nat → Nat | 0 => 1 | n+1 => a n + defs
end
/--
info: 9
-/
#guard_msgs in
#eval a 4
end MutualDefs

namespace MutualThms
mutual
def a : Nat → Nat | 0 => thms | n+1 => b n
def b : Nat → Nat | 0 => 1 | n+1 => a n + thms
end
/--
info: 9
-/
#guard_msgs in
#eval a 4
end MutualThms

namespace NameRuns
def a : Nat × String := (runs, name!)
/--
info: "NameRuns.a"
-/
#guard_msgs in
#eval a.2
end NameRuns

namespace NameDefs
def a : Nat × String := (defs, name!)
/--
info: "NameDefs.a"
-/
#guard_msgs in
#eval a.2
end NameDefs

namespace NameThms
def a : Nat × String := (thms, name!)
/--
info: "NameThms.a"
-/
#guard_msgs in
#eval a.2
end NameThms

namespace OverloadRuns
def A.p (n : Nat) := n
def B.p (s : String) := s
open A B in
def a : Nat := p runs + (by exact 2)
/--
info: 5
-/
#guard_msgs in
#eval a
end OverloadRuns

namespace OverloadDefs
def A.p (n : Nat) := n
def B.p (s : String) := s
open A B in
def a : Nat := p defs + (by exact 2)
/--
info: 5
-/
#guard_msgs in
#eval a
end OverloadDefs

namespace OverloadThms
def A.p (n : Nat) := n
def B.p (s : String) := s
open A B in
def a : Nat := p thms + (by exact 2)
/--
info: 5
-/
#guard_msgs in
#eval a
end OverloadThms

namespace PairRuns
def a : Nat × Nat := (by exact 1, runs)
/--
info: (1, 3)
-/
#guard_msgs in
#eval a
end PairRuns

namespace PairDefs
def a : Nat × Nat := (by exact 1, defs)
/--
info: (1, 3)
-/
#guard_msgs in
#eval a
end PairDefs

namespace PairThms
def a : Nat × Nat := (by exact 1, thms)
/--
info: (1, 3)
-/
#guard_msgs in
#eval a
end PairThms

namespace Pair2Runs
def a : Nat × Nat := (runs, by exact 1)
/--
info: (3, 1)
-/
#guard_msgs in
#eval a
end Pair2Runs

namespace Pair2Defs
def a : Nat × Nat := (defs, by exact 1)
/--
info: (3, 1)
-/
#guard_msgs in
#eval a
end Pair2Defs

namespace Pair2Thms
def a : Nat × Nat := (thms, by exact 1)
/--
info: (3, 1)
-/
#guard_msgs in
#eval a
end Pair2Thms

namespace PartialRuns
partial def a (n : Nat) : Nat := if n > 5 then runs else a (n + 1)
/--
info: 3
-/
#guard_msgs in
#eval a 1
end PartialRuns

namespace PartialDefs
partial def a (n : Nat) : Nat := if n > 5 then defs else a (n + 1)
/--
info: 3
-/
#guard_msgs in
#eval a 1
end PartialDefs

namespace PartialThms
partial def a (n : Nat) : Nat := if n > 5 then thms else a (n + 1)
/--
info: 3
-/
#guard_msgs in
#eval a 1
end PartialThms

namespace PrivateRuns
private def a := runs
/--
info: 3
-/
#guard_msgs in
#eval a
end PrivateRuns

namespace PrivateDefs
private def a := defs
/--
info: 3
-/
#guard_msgs in
#eval a
end PrivateDefs

namespace PrivateThms
private def a := thms
/--
info: 3
-/
#guard_msgs in
#eval a
end PrivateThms

namespace ProofRuns
def a (h : 0 < 3) : Fin 4 := ⟨runs, by simp⟩
/--
info: 3
-/
#guard_msgs in
#eval a (by decide)
/--
info: 'ProofRuns.a' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms a
end ProofRuns

namespace ProofDefs
def a (h : 0 < 3) : Fin 4 := ⟨defs, by simp⟩
/--
info: 3
-/
#guard_msgs in
#eval a (by decide)
/--
info: 'ProofDefs.a' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms a
end ProofDefs

namespace ProofThms
def a (h : 0 < 3) : Fin 4 := ⟨thms, by simp⟩
/--
info: 3
-/
#guard_msgs in
#eval a (by decide)
/--
info: 'ProofThms.a' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms a
end ProofThms

namespace Proof2Runs
def a (n : Nat) (h : 0 < n) : Fin (n+4) := ⟨(⟨n, by omega⟩ : Fin (n + 1)).val + runs, by simp⟩
/--
info: 5
-/
#guard_msgs in
#eval a 2 (by decide)
end Proof2Runs

namespace Proof2Defs
def a (n : Nat) (h : 0 < n) : Fin (n+4) := ⟨(⟨n, by omega⟩ : Fin (n + 1)).val + defs, by simp⟩
/--
info: 5
-/
#guard_msgs in
#eval a 2 (by decide)
end Proof2Defs

namespace Proof2Thms
def a (n : Nat) (h : 0 < n) : Fin (n+4) := ⟨(⟨n, by omega⟩ : Fin (n + 1)).val + thms, by simp⟩
/--
info: 5
-/
#guard_msgs in
#eval a 2 (by decide)
end Proof2Thms

namespace RecRuns
def a (n : Nat) : Nat := if n = 0 then runs else a (n - 1) + 1
/--
info: 6
-/
#guard_msgs in
#eval a 3
/--
info: 'RecRuns.a' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms a
end RecRuns

namespace RecDefs
def a (n : Nat) : Nat := if n = 0 then defs else a (n - 1) + 1
/--
info: 6
-/
#guard_msgs in
#eval a 3
/--
info: 'RecDefs.a' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms a
end RecDefs

namespace RecThms
def a (n : Nat) : Nat := if n = 0 then thms else a (n - 1) + 1
/--
info: 6
-/
#guard_msgs in
#eval a 3
/--
info: 'RecThms.a' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms a
end RecThms

namespace StructRuns
structure S where
  x : Nat := runs
  y : Fin (runs + 1) := 0
  deriving Repr
/--
info: { x := 3, y := 0 }
-/
#guard_msgs in
#eval ({} : S)
end StructRuns

namespace StructDefs
structure S where
  x : Nat := defs
  y : Fin (defs + 1) := 0
  deriving Repr
/--
info: { x := 3, y := 0 }
-/
#guard_msgs in
#eval ({} : S)
end StructDefs

namespace StructThms
structure S where
  x : Nat := thms
  y : Fin (thms + 1) := 0
  deriving Repr
/--
info: { x := 3, y := 0 }
-/
#guard_msgs in
#eval ({} : S)
end StructThms

namespace ThmRuns
theorem a : (runs : Nat) = 3 := by have := runs; rfl
/--
info: 'ThmRuns.a' does not depend on any axioms
-/
#guard_msgs in
#print axioms a
end ThmRuns

namespace ThmDefs
theorem a : (defs : Nat) = 3 := by have := defs; rfl
/--
info: 'ThmDefs.a' does not depend on any axioms
-/
#guard_msgs in
#print axioms a
end ThmDefs

namespace ThmThms
theorem a : (thms : Nat) = 3 := by have := thms; rfl
/--
info: 'ThmThms.a' does not depend on any axioms
-/
#guard_msgs in
#print axioms a
end ThmThms

namespace UnivRuns
def a (α : Type u) (x : α) : α × Nat := (x, runs)
/--
info: a : (α : Type u_1) → α → α × Nat
-/
#guard_msgs in
#check @a
end UnivRuns

namespace UnivDefs
def a (α : Type u) (x : α) : α × Nat := (x, defs)
/--
info: a : (α : Type u_1) → α → α × Nat
-/
#guard_msgs in
#check @a
end UnivDefs

namespace UnivThms
def a (α : Type u) (x : α) : α × Nat := (x, thms)
/--
info: a : (α : Type u_1) → α → α × Nat
-/
#guard_msgs in
#check @a
end UnivThms

namespace VariableRuns
variable (k : Nat) (h : 0 < k)
def a := k + runs + k
/--
info: 7
-/
#guard_msgs in
#eval a 2
theorem b : k + runs = k + 3 := rfl
/--
info: VariableRuns.b (k : Nat) : k + 3 = k + 3
-/
#guard_msgs in
#check b
end VariableRuns

namespace VariableDefs
variable (k : Nat) (h : 0 < k)
def a := k + defs + k
/--
info: 7
-/
#guard_msgs in
#eval a 2
theorem b : k + defs = k + 3 := rfl
/--
info: VariableDefs.b (k : Nat) : k + 3 = k + 3
-/
#guard_msgs in
#check b
end VariableDefs

namespace VariableThms
variable (k : Nat) (h : 0 < k)
def a := k + thms + k
/--
info: 7
-/
#guard_msgs in
#eval a 2
theorem b : k + thms = k + 3 := rfl
/--
info: VariableThms.b (k : Nat) : k + 3 = k + 3
-/
#guard_msgs in
#check b
end VariableThms

namespace WfRuns
def a (n : Nat) : Nat := if h : n = 0 then runs else a (n / 2) + 1
termination_by n
/--
info: 7
-/
#guard_msgs in
#eval a 8
end WfRuns

namespace WfDefs
def a (n : Nat) : Nat := if h : n = 0 then defs else a (n / 2) + 1
termination_by n
/--
info: 7
-/
#guard_msgs in
#eval a 8
end WfDefs

namespace WfThms
def a (n : Nat) : Nat := if h : n = 0 then thms else a (n / 2) + 1
termination_by n
/--
info: 7
-/
#guard_msgs in
#eval a 8
end WfThms

namespace WhereRuns
def a : Nat := x + y where
  x := runs
  y := 2
/--
info: 5
-/
#guard_msgs in
#eval a
end WhereRuns

namespace WhereDefs
def a : Nat := x + y where
  x := defs
  y := 2
/--
info: 5
-/
#guard_msgs in
#eval a
end WhereDefs

namespace WhereThms
def a : Nat := x + y where
  x := thms
  y := 2
/--
info: 5
-/
#guard_msgs in
#eval a
end WhereThms

/-! Commands that run others, fail, are undone or declare types and instances, and more places. -/

elab "nests" : term => do
  let n ← newName "outer"
  liftCommandElabM (elabCommand (← `(def $n (n : Nat) : Nat := match n with | 0 => defs + (by exact runs) | k+1 => $n k + thms)))
  elabTerm (← `($n 1)) (some (mkConst ``Nat))
elab "fails" : term => do
  let n ← newName "bad"
  liftCommandElabM (elabCommand (← `(def $n : Nat := "no"))) (throwOnError := false)
  return mkNatLit 3
elab "throws" : term => do
  let n ← newName "bad"
  liftCommandElabM (elabCommand (← `(def $n : Nat := "no")))
  return mkNatLit 3
elab "undone" : term => do
  let n ← newName "undone"
  withoutModifyingEnv (liftCommandElabM (elabCommand (← `(def $n : Nat := 4))))
  return mkNatLit 3
elab "inds" : term => do
  let n ← newName "I"
  liftCommandElabM (elabCommand (← `(inductive $n | a | b (n : Nat) deriving Repr, DecidableEq)))
  return mkNatLit 3
elab "insts" : term => do
  let n ← newName "inst"
  liftCommandElabM (elabCommand (← `(instance $n:ident : Inhabited (Fin 7) := ⟨5⟩)))
  return mkNatLit 3

namespace MoreAutob
#guard_msgs in
def a (x : Fin (n + defs)) : Nat := x.val + n
/--
info: @a : {n : Nat} → Fin (n + 3) → Nat
-/
#guard_msgs in
#check @a
/--
info: 3
-/
#guard_msgs in
#eval a (n := 1) 2
end MoreAutob

namespace MoreBinder
#guard_msgs in
def a (h : (defs : Nat) = 3) (n : Fin (runs + 1)) : Nat := n.val + thms
/--
info: a : 3 = 3 → Fin (3 + 1) → Nat
-/
#guard_msgs in
#check @a
/--
info: 5
-/
#guard_msgs in
#eval a rfl 2
end MoreBinder

namespace MoreCalc
#guard_msgs in
theorem a (n : Nat) (h : n = 3) : n + 0 = defs := calc
  n + 0 = n := thms_eq n
  _ = defs := h
where thms_eq (n : Nat) : n + 0 = n := by have := thms; simp
end MoreCalc

namespace MoreClass
#guard_msgs in
class C (n : Nat) where
  x : Fin (n + defs) := ⟨runs - 1, by omega⟩
/--
info: MoreClass.C (n : Nat) : Type
-/
#guard_msgs in
#check C
/--
info: 'MoreClass.C.mk' does not depend on any axioms
-/
#guard_msgs in
#print axioms C.mk
end MoreClass

namespace MoreCoe
#guard_msgs in
def a (n : Nat) : Int := n + (defs : Nat)
/--
info: 5
-/
#guard_msgs in
#eval a 2
end MoreCoe

namespace MoreDeriv
#guard_msgs in
structure S where
  x : Nat := defs
  h : x = x := by have := thms; rfl
/--
info: 3
-/
#guard_msgs in
#eval ({} : S).x
end MoreDeriv

namespace MoreDodef
#guard_msgs in
def a (n : Nat) : IO Nat := do
  let mut x := defs
  for i in [0:n] do
    if i == runs then continue
    x := x + thms
  return x
/--
info: 15
-/
#guard_msgs in
#eval a 5
end MoreDodef

namespace MoreExample
#guard_msgs in
example : Nat × Nat := (defs, by exact 1)
#guard_msgs in
example : (defs : Nat) + thms = 6 := by rfl
#guard_msgs in
def b := 2
/--
info: 2
-/
#guard_msgs in
#eval b
end MoreExample

namespace MoreFails
/--
error: Type mismatch
  "no"
has type
  String
but is expected to have type
  Nat
-/
#guard_msgs in
def a : Nat × Nat := (fails, by exact 1)
/--
info: (3, 1)
-/
#guard_msgs in
#eval a
end MoreFails

namespace MoreFirst
#guard_msgs in
def a : Nat := by first | exact (throws : Nat) | exact defs + 1
/--
info: 4
-/
#guard_msgs in
#eval a
end MoreFirst

namespace MoreFirstdef
#guard_msgs in
def a : Nat := by
  first
  | exact (defs : String)
  | exact defs + 1
/--
info: 4
-/
#guard_msgs in
#eval a
end MoreFirstdef

namespace MoreFun
#guard_msgs in
def a : List Nat := [1,2].map fun x => x + defs + (by exact x)
/--
info: [5, 7]
-/
#guard_msgs in
#eval a
end MoreFun

namespace MoreInds
#guard_msgs in
def a (n : Nat) : Nat × Nat := (match n with | 0 => inds | _ => 2, by exact 1)
/--
info: (3, 1)
-/
#guard_msgs in
#eval a 0
end MoreInds

namespace MoreInsts
#guard_msgs in
def a : Nat × Fin 7 := (insts, default)
/--
info: 3
-/
#guard_msgs in
#eval a.1
end MoreInsts

namespace MoreLetrecb
/--
warning: unused `termination_by`, function is not recursive
-/
#guard_msgs in
def a (n : Nat) : Nat :=
  let rec f : Nat → Nat | 0 => defs | k+1 => f k + thms
  let rec g (k : Nat) : Nat := f k + n
  g 2 + runs
termination_by n
/--
info: 13
-/
#guard_msgs in
#eval a 1
end MoreLetrecb

namespace MoreNest
#guard_msgs in
def a (n : Nat) : Nat × Nat := (nests + (by exact n), match n with | 0 => nests | _ => 1)
/--
info: (9, 9)
-/
#guard_msgs in
#eval a 0
/--
info: 'MoreNest.a' does not depend on any axioms
-/
#guard_msgs in
#print axioms a
end MoreNest

namespace MoreNestrec
#guard_msgs in
def a (n : Nat) : Nat := if n = 0 then nests else a (n - 1) + nests
/--
info: 27
-/
#guard_msgs in
#eval a 2
end MoreNestrec

namespace MoreOpaque
#guard_msgs in
opaque a (n : Nat) : Fin (n + defs + 1)
#guard_msgs in
abbrev b := defs
/--
info: 3
-/
#guard_msgs in
#eval b
#guard_msgs in
axiom ax : (defs : Nat) = 3
/--
info: MoreOpaque.ax : 3 = 3
-/
#guard_msgs in
#check ax
end MoreOpaque

namespace MoreOver
#guard_msgs in
def A.p (n : Nat) : Nat := n
#guard_msgs in
def B.p (s : String) : Nat := s.length
open A B
#guard_msgs in
def a (k : Nat) : Nat := p defs + p "ab" + (match k with | 0 => p runs | _ => 1) + (by exact 2)
/--
info: 10
-/
#guard_msgs in
#eval a 0
end MoreOver

namespace MorePattern
/--
error: Invalid pattern
-/
#guard_msgs in
def a (n : Nat) : Nat := match n with | runs => 1 | _ => 2
/--
error: Aborting evaluation since the expression depends on the 'sorry' axiom, which can lead to runtime instability and crashes.

To attempt to evaluate anyway despite the risks, use the '#eval!' command.
-/
#guard_msgs in
#eval a 3
end MorePattern

namespace MorePattern2
/--
error: Invalid pattern
-/
#guard_msgs in
def a : Option Nat → Nat | some defs => 1 | some n => n | none => runs
/--
error: Aborting evaluation since the expression depends on the 'sorry' axiom, which can lead to runtime instability and crashes.

To attempt to evaluate anyway despite the risks, use the '#eval!' command.
-/
#guard_msgs in
#eval (a (some 3), a (some 4), a none)
end MorePattern2

namespace MoreSimp
#guard_msgs in
theorem a (n : Nat) : n + defs = n + 3 := by simp
#guard_msgs in
theorem b (n : Nat) (h : n = runs) : n = 3 := by simp [h]
/--
info: 'MoreSimp.b' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms b
end MoreSimp

namespace MoreSyntaxq
#guard_msgs in
macro "m!" x:term : term => `((fun y => y + $x) defs)
#guard_msgs in
def a (n : Nat) : Nat := m! n
/--
info: 5
-/
#guard_msgs in
#eval a 2
end MoreSyntaxq

namespace MoreThrows
/--
error: Type mismatch
  "no"
has type
  String
but is expected to have type
  Nat
-/
#guard_msgs in
def a : Nat × Nat := (throws, by exact 1)
/--
info: 'MoreThrows.a' depends on axioms: [sorryAx]
-/
#guard_msgs in
#print axioms a
#guard_msgs in
def b := 1
/--
info: 1
-/
#guard_msgs in
#eval b
end MoreThrows

namespace MoreUndone
#guard_msgs in
def a (n : Nat) : Nat := match n with | 0 => undone | k+1 => a k + undone
/--
info: 9
-/
#guard_msgs in
#eval a 2
end MoreUndone

namespace MoreUniverse
universe u
variable {α : Type u} (l : List α)
#guard_msgs in
theorem a : l.length + defs = 3 + l.length := by rw [Nat.add_comm]
/--
info: 'MoreUniverse.a' does not depend on any axioms
-/
#guard_msgs in
#print axioms a
#guard_msgs in
def b := (l, thms)
/--
info: @b : {α : Type u_1} → List α → List α × Nat
-/
#guard_msgs in
#check @b
end MoreUniverse

/-! The macro stack of a command that Lean code runs is its context's, not that of the term around it. -/

elab "stackCount" : term => return mkNatLit (← readThe Term.Context).macroStack.length
elab "makeInner" i:ident : term => do
  liftCommandElabM (elabCommand (← `(def $i : Nat := stackCount)))
  return mkNatLit (← readThe Term.Context).macroStack.length
macro "viaMacro" i:ident : term => `(makeInner $i)
macro "viaMacros" i:ident : term => `(viaMacro $i)
macro "cmdMacro" i:ident : command => `(def $i : Nat := stackCount)
macro "cmdMacros" i:ident : command => `(cmdMacro $i)
macro "viaTerm" : term => `(stackCount)
elab "runsMacro" i:ident j:ident : command => do
  elabCommand (← `(cmdMacro $i))
  elabCommand (← `(def $j : Nat := viaTerm))
macro "macroRuns" i:ident j:ident : command => `(runsMacro $i $j)
elab "makeMacro" i:ident : term => do
  liftCommandElabM (elabCommand (← `(cmdMacros $i)))
  return mkNatLit (← readThe Term.Context).macroStack.length
macro "viaMake" i:ident : term => `(makeMacro $i)

namespace MacroStacks
def a1 : Nat := viaMacro b1
/--
info: (1, 0)
-/
#guard_msgs in
#eval (a1, _root_.b1)
def a2 : Nat := viaMacros b2
/--
info: (2, 0)
-/
#guard_msgs in
#eval (a2, _root_.b2)
cmdMacro a3
cmdMacros a4
/--
info: (1, 2)
-/
#guard_msgs in
#eval (a3, a4)
runsMacro a5 a6
macroRuns a7 a8
/--
info: (1, 1, 2, 2)
-/
#guard_msgs in
#eval (a5, a6, a7, a8)
def a9 : Nat := viaMake b9
/--
info: (1, 2)
-/
#guard_msgs in
#eval (a9, _root_.b9)
def a10 : Nat × Nat := (viaMacros b10, viaTerm)
/--
info: ((3, 2), 0)
-/
#guard_msgs in
#eval (a10, _root_.b10)
def a11 : Nat := by
  run_tac liftCommandElabM (elabCommand (← `(cmdMacro b11)))
  exact viaMacro b12
/--
info: 1
-/
#guard_msgs in
#eval a11
run_meta liftCommandElabM (elabCommand (← `(cmdMacros b13)))
end MacroStacks
