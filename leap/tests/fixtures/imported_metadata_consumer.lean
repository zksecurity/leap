module

public import CompPoly.Bivariate.Bytes

/-! Tactics that read what another module says of its declarations. -/

/-! `fun_induction` and `fun_cases` over functions of another module. -/

@[expose] public section
namespace FunInduction
universe u

def walk : Nat → Nat
  | 0 => 0
  | n + 1 => walk n + 1

theorem walk_eq (n : Nat) : walk n = n := by
  fun_induction walk n <;> simp_all [walk]

theorem count_eq {α : Sort u} (unused : α) (base n : Nat) :
    count unused base n = base + n := by
  fun_induction count unused base n <;> simp_all [count] <;> omega

theorem count_eq_plain {α : Sort u} (unused : α) (base n : Nat) :
    count unused base n = base + n := by
  induction n using count.induct <;> simp_all [count] <;> omega

theorem remaining_eq (limit i : Nat) : remaining limit i = limit - i := by
  fun_induction remaining limit i <;> simp_all <;> omega

theorem countdown_eq (n acc : Nat) : countdown n acc = n + acc := by
  fun_induction countdown n acc <;> simp_all <;> omega

theorem choose_le (n : Nat) : choose n ≤ n := by
  fun_cases choose n <;> simp_all [choose]

theorem nonrecursive_fallback (n : Nat) : Nat.succ n = n + 1 := by
  first | fun_induction Nat.succ n | rfl

end FunInduction
end

/-! `aesop` uses a rule of another module. -/

@[expose] public section
namespace AesopRule
theorem use (n : Nat) : Good n := by aesop

theorem use_plain (n : Nat) : Plain n := by
  fail_if_success (aesop; done)
  exact plain n

end AesopRule
end

/-! `grind` uses a theorem of another module that gets its attribute here. -/

@[expose] public section

attribute [grind =] OriginalKindFixture.twice_eq

theorem OriginalKindFixture.imported_rule (n : Nat) : twice n = n + n := by grind

end

/-! Options set for a section, a command and a tactic. -/

@[expose] public section
namespace TacticOptions

theorem baseline_eq (n : Nat) : baseline n = n := by
  fun_induction baseline n <;> simp_all [baseline]

section
set_option tactic.fun_induction.unfolding false

theorem sourceScope_eq (n : Nat) : sourceScope n = n := by
  fun_induction sourceScope n <;> simp_all [sourceScope]

end

set_option tactic.fun_induction.unfolding false in
theorem commandScope_eq (n : Nat) : commandScope n = n := by
  fun_induction commandScope n <;> simp_all [commandScope]

set_option tactic.fun_induction.unfolding true in
theorem tacticScope_eq (n : Nat) : tacticScope n = n := by
  set_option tactic.fun_induction.unfolding false in
    fun_induction tacticScope n <;> simp_all [tacticScope]

theorem recovery_eq (n : Nat) : recovery n = n := by
  first
  | set_option tactic.fun_induction.unfolding false in fail "expected failure"
  | fun_induction recovery n <;> simp_all [recovery]

end TacticOptions
end

/-! Congruence theorems for proofs as arguments, made in another module and here. -/

namespace Congruence

public theorem imported (n : Nat) (h : 0 < n) :
    dependent (0 + n) (by simpa only [Nat.zero_add] using h) = dependent n h := by
  grind

public theorem repeated (n : Nat) (h : 0 < n) :
    dependent (0 + n) (by simpa only [Nat.zero_add] using h) = dependent n h := by
  grind

end Congruence

/-! Private and public rules of another module, instances found after others are known, patterns of arrays. -/

@[expose] public section
namespace Dependencies

irreducible_def leapMax (n : Nat) : Nat := Nat.sub (Nat.pow 2 n) 1

opaque leapDouble : Nat → Nat

@[grind .] axiom leapDouble_eq (n : Nat) : @Eq Nat (leapDouble n) (Nat.add n n)

theorem leapDouble_three : @Eq Nat (leapDouble 3) 6 := by grind

theorem leapLift (x : ENat) (h : x ≠ ⊤) : x.toNat = x.toNat := by
  lift x to ℕ using h
  rfl

theorem leapMapProd {Fq : Type*} [Field Fq] [Fintype Fq]
    {L : Type*} [CommRing L] [Algebra Fq L] :
    (∏ c ∈ (Finset.univ : Finset Fq), (Polynomial.X - Polynomial.C (algebraMap Fq L c))) =
      Polynomial.map (algebraMap Fq L) (∏ c ∈ (Finset.univ : Finset Fq), (Polynomial.X - Polynomial.C c)) := by
  rw [Polynomial.map_prod]
  congr! with c
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

namespace InstanceRetry

axiom marker {F M N X Y : Type} {φ : M → N} [SMul M X] [SMul N Y]
    [FunLike F X Y] [MulActionSemiHomClass F φ X Y] (f : F) : f = f

variable {F M N X Y : Type} {φ : M → N} [SMul M X] [SMul N Y]
    [FunLike F X Y] [MulActionSemiHomClass F φ X Y]

include M N X Y φ in
theorem applyMarker (f : F) : f = f := by
  apply marker

theorem rewriteSmul (f : F) (c : M) (x : X) : f (c • x) = φ c • f x := by
  rw [@map_smulₛₗ]

end InstanceRetry

def arrayCases (a : Array Nat) : Nat :=
  match a with
  | #[] => 0
  | #[x] => x
  | #[0, y] => y
  | #[x, 0] => x
  | _ => 42

theorem arrayEmpty : arrayCases #[] = 0 := by rfl
theorem arraySingle : arrayCases #[7] = 7 := by rfl
theorem arrayFirstZero : arrayCases #[0, 9] = 9 := by rfl
theorem arraySecondZero : arrayCases #[9, 0] = 9 := by rfl
theorem arrayFallback : arrayCases #[2, 3] = 42 := by rfl

def arrayPoly {α : Type} (a : Array α) : Option α :=
  match a with
  | #[x] => some x
  | _ => none

theorem arrayPolySingle {α : Type} (x : α) : arrayPoly #[x] = some x := by rfl

def arrayDependent (a : Array Nat) : a.size = a.size :=
  match a with
  | #[] => rfl
  | #[x] => rfl
  | _ => rfl

theorem failedRewrite : (0 : Nat) = 0 := by
  try rw [Unknown.foo]
  rfl

theorem leapPublicRecord : Records.publicValue 3 = 6 := by
  grind

opaque Scalar : Type

@[instance] axiom scalarZero : Zero Scalar

noncomputable abbrev scalarZeroAlias : Zero Scalar := scalarZero

opaque scalarValue : Scalar → Nat

@[grind .] axiom scalarValue_zero : scalarValue (@Zero.zero Scalar scalarZero) = 1

theorem scalarValue_alias : scalarValue (@Zero.zero Scalar scalarZeroAlias) = 1 := by
  grind

@[extern "leap_regress_extern"] opaque leapExtern : Nat → Nat

def leapZero (n : Nat) : Nat := n + 0

theorem leapZero_three (n : Nat) (h : n = 3) : leapZero n = 3 := by
  grind [leapZero]

end Dependencies
end

/-! `norm_num` unfolds definitions of another module by their reducibility. -/

@[expose] public section
namespace Reducibility

theorem importedValue : fieldSize + fieldSize = 6 := by norm_num [fieldSize]
theorem importedOpaque : opaqueSize = 5 := by norm_num [opaqueSize]
theorem importedImplicit : implicitSize = 7 := by norm_num [implicitSize]
theorem importedInstance : instanceSize = 11 := by norm_num [instanceSize]

end Reducibility
end

/-! Patterns of `grind` with instances and constants in them. -/

@[expose] public section
namespace GrindPatterns
universe u
variable {R : Type u} [Zero R] [BEq R] [LawfulBEq R]

theorem importedZeroLookup (m : Nat) : (0 : Map R)[m]? = none := by grind
theorem importedCValid (c : R) : noZero (C c) := by grind
end GrindPatterns
end
