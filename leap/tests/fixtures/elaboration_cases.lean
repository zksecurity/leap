module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.ENat.Basic

/-! Declarations that are the same as stock Lean's. -/

/-! The recursors and equations of recursive types. -/

@[expose] public section

universe u v
namespace BRecOn

inductive Tree (α : Type u) where
  | leaf (value : α)
  | node (left right : Tree α)

noncomputable def treeSize {α : Type u} (t : Tree α) : Nat :=
  Tree.brecOn t fun t below =>
    match t with
    | .leaf _ => 1
    | .node _ _ => below.1.1 + below.2.1 + 1

theorem treeSize_node {α : Type u} (l r : Tree α) :
    treeSize (.node l r) = treeSize l + treeSize r + 1 := rfl

theorem treeSize_leaf {α : Type u} (a : α) : treeSize (.leaf a) = 1 := rfl

theorem treeEquation {α : Type u} {motive : Tree α → Sort v} (t : Tree α)
    (f : (t : Tree α) → Tree.below (motive := motive) t → motive t) :
    Tree.brecOn t f = f t (Tree.brecOn.go t f).2 := Tree.brecOn.eq t f

inductive Branch (α : Type u) where
  | leaf
  | node (children : α → Branch α)

inductive EmptyRec : Type where
  | intro (next : EmptyRec)

end BRecOn

end

/-! A projection of a structure from an instance has its type below a lambda. -/

@[expose] public section
namespace ExpectedProjection

class Base (F : Type) where
  marker : Nat
class Extra (F : Type) [Base F] where
  marker : Nat
structure Backend (F : Type) where
  Out : Type
  read : Nat → Out
  chunks : List Out

@[reducible] def backend {F : Type} [Base F] [Extra F] (E : Type) [Membership F E] : Backend F where
  Out := Nat
  read := fun _ => 0
  chunks := [0]

theorem chunks {F : Type} [Base F] [Extra F] (E : Type) [Membership F E] :
    (backend E).chunks = (List.range 1).map fun c => (backend E).read c := rfl

end ExpectedProjection

end

/-! The expected type of indexing proofs and of monadic results. -/

@[expose] public section
namespace ExpectedType
universe u

theorem direct {α : Type u} (xs : Array α) (limit i : Nat)
    (bound : limit ≤ xs.size) (h : i < limit) : Nonempty α :=
  ⟨xs[i]'(Nat.lt_of_lt_of_le h bound)⟩

theorem explicit {α : Type u} (xs : Array α) (limit i : Nat)
    (bound : limit ≤ xs.size) (h : i < limit) : Nonempty α :=
  ⟨getElem xs i (Nat.lt_of_lt_of_le h bound)⟩

theorem separated {α : Type u} (xs : Array α) (limit i : Nat)
    (bound : limit ≤ xs.size) (h : i < limit) : Nonempty α :=
  let proof : i < xs.size := Nat.lt_of_lt_of_le h bound
  ⟨xs[i]'proof⟩

class Checked (C : Type u) (E : Type u) where
  valid : C → Nat → Prop
  read (xs : C) (i : Nat) (h : valid xs i) : E

instance instCheckedArray {α : Type u} : Checked (Array α) α where
  valid xs i := i < xs.size
  read xs i h := xs[i]'h

theorem custom {α : Type u} (xs : Array α) (limit i : Nat)
    (bound : limit ≤ xs.size) (h : i < limit) : Nonempty α :=
  ⟨Checked.read xs i (Nat.lt_of_lt_of_le h bound)⟩

theorem named {α : Type u} (xs : Array α) (limit i : Nat)
    (bound : limit ≤ xs.size) (h : i < limit) : Nonempty α :=
  ⟨getElem xs i (Nat.lt_of_lt_of_le (k := xs.size) h bound)⟩

theorem index_eq {α : Type u} (xs : Array α) (limit i : Nat)
    (bound : limit ≤ xs.size) (h : i < limit) :
    getElem xs i (Nat.lt_of_lt_of_le h bound) = xs[i]'(Nat.lt_of_lt_of_le h bound) := rfl

def monadic_result (n : Nat) : Option Nat :=
  (fun f : Nat → Option Nat => f n) (fun k => pure k)

theorem monadic_result_eq (n : Nat) : monadic_result n = some n := rfl

def monadic_predicate (n : Nat) : Option Bool := pure (n = 0)

theorem monadic_predicate_eq (n : Nat) :
    monadic_predicate n = some (decide (n = 0)) := rfl

end ExpectedType
end

/-! The projections of fields that later fields depend on. -/

@[expose] public section
namespace DependentFields

structure PredicateField where
  predicate : Nat → Prop
  holds : ∀ n, predicate n

class CanonicalRemainder where
  remainder : Nat → Nat
  canonical : Nat → Prop
  remainder_is_canonical : ∀ n, canonical (remainder n)

structure DependentType where
  carrier : Type
  predicate : carrier → Prop
  value : carrier
  holds : predicate value

structure ProofField where
  statement : Prop
  proof : statement

structure DataField where
  carrier : Type
  value : carrier

def proofField : ProofField := ⟨True, True.intro⟩

theorem proofField_holds : proofField.statement := proofField.proof

def dataField : DataField := ⟨Nat, 7⟩

theorem dataField_value : dataField.value = (7 : Nat) := rfl

end DependentFields
end

/-! Matches that leave cases out, public and private. -/

@[expose] public section
namespace SparseCases

def select : Nat → List Nat → Option Nat
  | 0, [x] => some x
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, [x] => some x
  | n + 1, xs => select n xs.tail

def optionTail (xs : List Nat) (x : Option Nat) : Option Nat := do
  let mut sum := 0
  for y in xs do
    sum := sum + y
  if let some y := x then
    sum := sum + y
  return sum

set_option Elab.async false in
private def synchronous : Nat → List Nat → Option Nat
  | 0, [x] => some x
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, [x] => some x
  | n + 1, xs => synchronous n xs.tail

def publicReuse (x : Option Nat) : Nat :=
  if let some y := x then y else 0

private def privateSelect : Nat → List Nat → Option Nat
  | 0, [x] => some x
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, [x] => some x
  | n + 1, xs => privateSelect n xs.tail

theorem select_one : select 1 [7] = some 7 := rfl
theorem select_empty : select 2 [] = none := rfl
theorem optionTail_some : optionTail [2, 3] (some 4) = some 9 := rfl
theorem publicReuse_none : publicReuse none = 0 := rfl
private theorem synchronous_one : synchronous 2 [8] = some 8 := rfl

end SparseCases
end

/-! The goals of the proofs of inherited fields. -/

@[expose] public section
namespace InheritedFields

def zeros : Submodule Nat Nat where
  carrier := {x | x = 0}
  add_mem' := by
    intro a b ha hb
    simp_all
  zero_mem' := by
    simp
  smul_mem' := by
    intro a b hb
    simp_all

end InheritedFields
end

/-! List literals of any length in the code of macros. -/

@[expose] public section
namespace ListSyntax
open Lean

meta def sizeSyntax (xs : List Nat) : MacroM Term :=
  pure (Syntax.mkNumLit (toString xs.length))

macro "emptyListSize%" : term => sizeSyntax []
macro "shortListSize%" : term => sizeSyntax [1, 2, 3,]
macro "longListSize%" : term => sizeSyntax [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
macro "quotedList%" : term => `([4, 5, 6])

theorem emptyListSize_ok : ([] : List Nat).length = 0 := rfl
theorem shortListSize_ok : [1, 2, 3,].length = 3 := rfl
theorem longListSize_ok : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] : List Nat).length = 40 := rfl

end ListSyntax
end

/-! The reducibility of definitions by well-founded recursion. -/

@[expose] public section
namespace WfReducibility

def down (n : Nat) : Nat :=
  if h : n > 0 then down (n - 1) + 1 else 0
termination_by n
decreasing_by omega

@[semireducible] def semi (n : Nat) : Nat :=
  if h : n > 0 then semi (n - 1) + 1 else 0
termination_by n
decreasing_by omega

@[reducible] def red (n : Nat) : Nat :=
  if h : n > 0 then red (n - 1) + 1 else 0
termination_by n
decreasing_by omega

@[instance_reducible] def inst (n : Nat) : Nat :=
  if h : n > 0 then inst (n - 1) + 1 else 0
termination_by n
decreasing_by omega

@[implicit_reducible] def impl (n : Nat) : Nat :=
  if h : n > 0 then impl (n - 1) + 1 else 0
termination_by n
decreasing_by omega

def structural : Nat → Nat
  | 0 => 0
  | n + 1 => structural n + 1

theorem down_zero : down 0 = 0 := by simp [down]
theorem down_two : down 2 = 2 := by simp [down]
theorem semi_two : semi 2 = 2 := by simp [semi]
theorem inst_two : inst 2 = 2 := by simp [inst]
theorem impl_two : impl 2 = 2 := by simp [impl]

end WfReducibility
end

/-! The principles of functional induction and of case analysis, by their names. -/

@[expose] public section
namespace FunctionalInduction

def count : Nat → Nat
  | 0 => 0
  | n + 1 => count n + 1

def structuralInd := @count.induct
def structuralUnfolding := @count.induct_unfolding

theorem structuralUse (n : Nat) : n = n := by
  induction n using count.induct with
  | case1 => rfl
  | case2 n ih => rfl

def down (n : Nat) : Nat :=
  if h : n > 0 then down (n - 1) + 1 else 0
termination_by n
decreasing_by omega

def wfInd := @down.induct
def wfUnfolding := @down.induct_unfolding

def choose (b : Bool) : Nat := if b then 1 else 0

def caseSplit := @choose.fun_cases
def caseUnfolding := @choose.fun_cases_unfolding

def dependent : (n : Nat) → Fin (n + 1) → Nat
  | 0, _ => 0
  | _ + 1, i => i.val

def dependentCases := @dependent.fun_cases_unfolding

def proofCount : List Nat → Nat
  | [] => 0
  | _ :: xs => proofCount xs + 2

theorem asyncPrinciple : True := by
  have principle := @proofCount.induct_unfolding
  trivial

end FunctionalInduction
end
