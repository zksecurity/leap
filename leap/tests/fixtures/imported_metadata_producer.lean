module

public import Aesop
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Option.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Lift
public import Mathlib.Tactic.NormNum
public import Std.Data.ExtTreeMap.Lemmas

/-! What the tactics of imported_metadata_consumer.lean read of another module. -/

/-! `fun_induction` and `fun_cases` over functions of another module. -/

@[expose] public section
namespace FunInduction
universe u

def count {α : Sort u} (_unused : α) (base : Nat) : Nat → Nat
  | 0 => base
  | n + 1 => count _unused base n + 1

def remaining (limit i : Nat) : Nat :=
  if i < limit then remaining limit (i + 1) + 1 else 0
termination_by limit - i

def countdown (n acc : Nat) : Nat :=
  if n = 0 then acc else countdown (n - 1) (acc + 1)
termination_by n

def countdownSync (n acc : Nat) : Nat :=
  if n = 0 then acc else countdownSync (n - 1) (acc + 1)
termination_by n

def choose (n : Nat) : Nat := if n = 0 then 0 else n

end FunInduction
end

/-! `aesop` uses a rule of another module. -/

@[expose] public section
namespace AesopRule
@[irreducible] def Good (n : Nat) : Prop := True
@[aesop safe apply]
theorem good (n : Nat) : Good n := by with_unfolding_all exact True.intro

/-- Without the attribute: `aesop` alone doesn't prove it. -/
@[irreducible] def Plain (n : Nat) : Prop := True
theorem plain (n : Nat) : Plain n := by with_unfolding_all exact True.intro

end AesopRule
end

/-! `grind` uses a theorem of another module that gets its attribute here. -/

@[expose] public section
namespace OriginalKindFixture

def twice (n : Nat) : Nat := n + n

theorem twice_eq (n : Nat) : twice n = n + n := by rfl

end OriginalKindFixture
end

/-! Options set for a section, a command and a tactic. -/

@[expose] public section
namespace TacticOptions

def baseline : Nat → Nat
  | 0 => 0
  | n + 1 => baseline n + 1

def sourceScope : Nat → Nat
  | 0 => 0
  | n + 1 => sourceScope n + 1

def commandScope : Nat → Nat
  | 0 => 0
  | n + 1 => commandScope n + 1

def tacticScope : Nat → Nat
  | 0 => 0
  | n + 1 => tacticScope n + 1

def recovery : Nat → Nat
  | 0 => 0
  | n + 1 => recovery n + 1

end TacticOptions
end

/-! Congruence theorems for proofs as arguments, made in another module and here. -/

namespace Congruence

public def dependent (n : Nat) (_h : 0 < n) : Nat := n

public theorem realize (n : Nat) (h : 0 < n) :
    dependent (0 + n) (by simpa only [Nat.zero_add] using h) = dependent n h := by
  simp only [Nat.zero_add]

end Congruence

/-! Private and public rules of another module, instances found after others are known, patterns of arrays. -/

@[expose] public section
namespace Dependencies.Records

opaque privateValue : Nat → Nat

@[simp, grind .] private axiom privateValue_eq (n : Nat) : privateValue n = n + n

theorem privateValue_three : privateValue 3 = 6 := by grind

opaque publicValue : Nat → Nat

@[grind .] axiom publicValue_eq (n : Nat) : publicValue n = n + n

end Dependencies.Records
end

/-! `norm_num` unfolds definitions of another module by their reducibility. -/

@[expose] public section
namespace Reducibility

@[reducible] def fieldSize : Nat := 3
@[irreducible] def opaqueSize : Nat := 5
@[implicit_reducible] def implicitSize : Nat := 7
@[instance_reducible] def instanceSize : Nat := 11

theorem localValue : fieldSize = 3 := by norm_num [fieldSize]

end Reducibility
end

/-! Patterns of `grind` with instances and constants in them. -/

@[expose] public section
namespace GrindPatterns
universe u
set_option allowUnsafeReducibility true in
attribute [local reducible] instDecidableEqOfLawfulBEq
attribute [local instance 5] instDecidableEqOfLawfulBEq
abbrev Map (R : Type u) := Std.ExtTreeMap Nat R compare
variable {R : Type u}
instance sourceEmpty : EmptyCollection (Map R) := ⟨(∅ : Std.ExtTreeMap Nat R compare)⟩
instance sourceMembership : Membership Nat (Map R) :=
  inferInstanceAs (Membership Nat (Std.ExtTreeMap Nat R compare))
instance sourceGetElem : GetElem? (Map R) Nat R (fun p m => m ∈ p) :=
  inferInstanceAs (GetElem? (Std.ExtTreeMap Nat R compare) Nat R (fun p m => m ∈ p))
@[grind =] def C [BEq R] [LawfulBEq R] [Zero R] (c : R) : Map R :=
  if c = 0 then ∅ else Std.ExtTreeMap.ofList [(0,c)] compare
instance sourceZero [Zero R] [BEq R] [LawfulBEq R] : OfNat (Map R) 0 := ⟨C 0⟩
@[simp, grind =] theorem C_zero [Zero R] [BEq R] [LawfulBEq R] : C (0 : R) = (0 : Map R) := rfl

theorem importedEmpty (m : Nat) : (∅ : Std.ExtTreeMap Nat R compare)[m]? = none := by grind
theorem sourceEmptyLookup (m : Nat) : (∅ : Map R)[m]? = none := by grind
theorem sourceCLookup [Zero R] [BEq R] [LawfulBEq R] (m : Nat) : (C (0 : R))[m]? = none := by grind
@[simp, grind .] theorem not_mem_C_zero [Zero R] [BEq R] [LawfulBEq R] (m : Nat) : m ∉ C (0 : R) := by grind
@[simp, grind .] theorem not_mem_zero [Zero R] [BEq R] [LawfulBEq R] (m : Nat) : m ∉ (0 : Map R) := by rw [← C_zero]; grind
abbrev noZero [Zero R] (p : Map R) := ∀ (m : Nat), p[m]? ≠ some (0 : R)
@[simp, grind .] theorem noZero_zero [Zero R] [BEq R] [LawfulBEq R] : noZero (0 : Map R) := by rw [← C_zero]; grind
theorem sourceZeroLookup [Zero R] [BEq R] [LawfulBEq R] (m : Nat) : (0 : Map R)[m]? = none := by grind
theorem sourceCValid [Zero R] [BEq R] [LawfulBEq R] (c : R) : noZero (C c) := by grind
end GrindPatterns
end
