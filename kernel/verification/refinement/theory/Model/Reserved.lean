module

public import Model.Pred

/-!
# Reserved names and `reserved_nat_typed`

The 23 reserved names (`builtins::validate`), their canonical tree types `expectedType`,
`ReservedOK`, `Model.Native.ReservedNatBool`, and `reserved_nat_typed`.
-/

@[expose] public section

namespace Model

/-- Canonical tree type for the 19 non-quotient reserved declarations. -/
def expectedType (n : Name) (ps : List Name) : Term :=
  match n, ps with
  | `False, List.nil => .sort .zero
  | `True, List.nil => .sort .zero
  | `True.intro, List.nil => .const `True List.nil
  | `Eq, [u] =>
      .pi (.sort (.param u)) (.pi (.bound 0) (.pi (.bound 1) (.sort .zero)))
  | `Eq.refl, [u] =>
      .pi (.sort (.param u))
        (.pi (.bound 0)
          (.app (.app (.app (.const `Eq ([.param u])) (.bound 1)) (.bound 0)) (.bound 0)))
  | `Nat, List.nil => .sort (.succ .zero)
  | `Nat.zero, List.nil => .const `Nat List.nil
  | `Nat.succ, List.nil => .pi (.const `Nat List.nil) (.const `Nat List.nil)
  | `Bool, List.nil => .sort (.succ .zero)
  | `Bool.false, List.nil => .const `Bool List.nil
  | `Bool.true, List.nil => .const `Bool List.nil
  | `Nonempty, [u] => .pi (.sort (.param u)) (.sort .zero)
  | `Nonempty.intro, [u] =>
      .pi (.sort (.param u))
        (.pi (.bound 0) (.app (.const `Nonempty ([.param u])) (.bound 1)))
  | `Iff, List.nil => .pi (.sort .zero) (.pi (.sort .zero) (.sort .zero))
  | `Iff.intro, List.nil =>
      .pi (.sort .zero)
        (.pi (.sort .zero)
          (.pi (.pi (.bound 1) (.bound 1))
            (.pi (.pi (.bound 1) (.bound 3))
              (.app (.app (.const `Iff List.nil) (.bound 3)) (.bound 2)))))
  | `propext, List.nil =>
      .pi (.sort .zero)
        (.pi (.sort .zero)
          (.pi (.app (.app (.const `Iff List.nil) (.bound 1)) (.bound 0))
            (.app (.app (.app (.const `Eq ([.succ .zero])) (.sort .zero)) (.bound 2)) (.bound 1))))
  | `Classical.choice, [u] =>
      .pi (.sort (.param u))
        (.pi (.app (.const `Nonempty ([.param u])) (.bound 0)) (.bound 1))
  | `Quot.sound, [u] =>
      .pi (.sort (.param u))
        (.pi (.pi (.bound 0) (.pi (.bound 1) (.sort .zero)))
          (.pi (.bound 1)
            (.pi (.bound 2)
              (.pi (.app (.app (.bound 2) (.bound 1)) (.bound 0))
                (.app
                  (.app
                    (.app (.const `Eq ([.max (.succ .zero) (.param u)]))
                      (.app (.app (.const `Quot ([.param u])) (.bound 4)) (.bound 3)))
                    (.app (.app (.app (.const `Quot.mk ([.param u])) (.bound 4)) (.bound 3)) (.bound 2)))
                  (.app (.app (.app (.const `Quot.mk ([.param u])) (.bound 4)) (.bound 3)) (.bound 1)))))))
  | `Lean.trustCompiler, List.nil => .const `True List.nil
  | _, _ => .sort .zero

/-- The 23 reserved names validated by `builtins::validate`. -/
def isReservedName (n : Name) : Bool :=
  n == `Quot || n == `Quot.mk || n == `Quot.lift || n == `Quot.ind ||
  n == `False || n == `True || n == `True.intro ||
  n == `Eq || n == `Eq.refl ||
  n == `Nat || n == `Nat.zero || n == `Nat.succ ||
  n == `Bool || n == `Bool.false || n == `Bool.true ||
  n == `Nonempty || n == `Nonempty.intro ||
  n == `Iff || n == `Iff.intro ||
  n == `propext || n == `Classical.choice || n == `Quot.sound || n == `Lean.trustCompiler

/-- Reserved-name validation on a row `r` installed after `rows`. Every reserved name must be
safe and carry its exact canonical kind, parameter arity, prerequisites, and type tree. -/
def ReservedOK (rows : List Row) (r : Row) : Prop :=
  if r.name = `Quot then
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ ∃ qk fam eqName, r.kind = .quotient qk fam eqName
  else if r.name = `Quot.mk then
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ ∃ qk fam eqName, r.kind = .quotient qk fam eqName
  else if r.name = `Quot.lift then
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ ∃ qk fam eqName, r.kind = .quotient qk fam eqName
  else if r.name = `Quot.ind then
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ ∃ qk fam eqName, r.kind = .quotient qk fam eqName
  else if r.name = `False then
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 0 ∧
    (∃ rec res idx imp isK hasProj hasEta large, r.kind = .former 0 0 List.nil rec 0 ([`False]) res idx imp isK hasProj hasEta large) ∧
    r.type = expectedType `False r.params
  else if r.name = `True then
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 0 ∧
    (∃ rec res idx imp isK hasProj hasEta large, r.kind = .former 0 0 ([`True.intro]) rec 0 ([`True]) res idx imp isK hasProj hasEta large) ∧
    r.type = expectedType `True r.params
  else if r.name = `True.intro then
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 0 ∧
    r.kind = .ctor `True 0 0 ∧
    r.type = expectedType `True.intro r.params
  else if r.name = `Eq then
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 1 ∧
    (∃ rec res idx imp isK hasProj hasEta large, r.kind = .former 2 1 ([`Eq.refl]) rec 0 ([`Eq]) res idx imp isK hasProj hasEta large) ∧
    r.type = expectedType `Eq r.params
  else if r.name = `Eq.refl then
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 1 ∧
    r.kind = .ctor `Eq 2 0 ∧
    r.type = expectedType `Eq.refl r.params
  else if r.name = `Nat then
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 0 ∧
    (∃ rec res idx imp isK hasProj hasEta large, r.kind = .former 0 0 ([`Nat.zero, `Nat.succ]) rec 0 ([`Nat]) res idx imp isK hasProj hasEta large) ∧
    r.type = expectedType `Nat r.params
  else if r.name = `Nat.zero then
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 0 ∧
    r.kind = .ctor `Nat 0 0 ∧
    r.type = expectedType `Nat.zero r.params
  else if r.name = `Nat.succ then
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 0 ∧
    r.kind = .ctor `Nat 0 1 ∧
    r.type = expectedType `Nat.succ r.params
  else if r.name = `Bool then
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 0 ∧
    (∃ rec res idx imp isK hasProj hasEta large, r.kind = .former 0 0 ([`Bool.false, `Bool.true]) rec 0 ([`Bool]) res idx imp isK hasProj hasEta large) ∧
    r.type = expectedType `Bool r.params
  else if r.name = `Bool.false then
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 0 ∧
    r.kind = .ctor `Bool 0 0 ∧
    r.type = expectedType `Bool.false r.params
  else if r.name = `Bool.true then
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 0 ∧
    r.kind = .ctor `Bool 0 0 ∧
    r.type = expectedType `Bool.true r.params
  else if r.name = `Nonempty then
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 1 ∧
    (∃ rec res idx imp isK hasProj hasEta large, r.kind = .former 1 0 ([`Nonempty.intro]) rec 0 ([`Nonempty]) res idx imp isK hasProj hasEta large) ∧
    r.type = expectedType `Nonempty r.params
  else if r.name = `Nonempty.intro then
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 1 ∧
    r.kind = .ctor `Nonempty 1 1 ∧
    r.type = expectedType `Nonempty.intro r.params
  else if r.name = `Iff then
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 0 ∧
    (∃ rec res idx imp isK hasProj hasEta large, r.kind = .former 2 0 ([`Iff.intro]) rec 0 ([`Iff]) res idx imp isK hasProj hasEta large) ∧
    r.type = expectedType `Iff r.params
  else if r.name = `Iff.intro then
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 0 ∧
    r.kind = .ctor `Iff 2 2 ∧
    r.type = expectedType `Iff.intro r.params
  else if r.name = `propext then
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 0 ∧
    r.kind = Kind.axiom ∧
    `Iff ∈ rows.map (·.name) ∧ `Eq ∈ rows.map (·.name) ∧
    r.type = expectedType `propext r.params
  else if r.name = `Classical.choice then
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 1 ∧
    r.kind = Kind.axiom ∧
    `Nonempty ∈ rows.map (·.name) ∧
    r.type = expectedType `Classical.choice r.params
  else if r.name = `Quot.sound then
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 1 ∧
    r.kind = Kind.axiom ∧
    `Eq ∈ rows.map (·.name) ∧ `Quot ∈ rows.map (·.name) ∧ `Quot.mk ∈ rows.map (·.name) ∧
    r.type = expectedType `Quot.sound r.params
  else if r.name = `Lean.trustCompiler then
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = 0 ∧
    r.kind = Kind.axiom ∧
    `True ∈ rows.map (·.name) ∧
    r.type = expectedType `Lean.trustCompiler r.params
  else
    True

/-- An ordinary constant row (`axiom`, `definition`, `opaque`) satisfying `ReservedOK` cannot take
any reserved inductive, constructor, or quotient name. -/
theorem ReservedOK.const_not_reserved_ind_or_quot {rows : List Row} {r : Row}
    (hok : ReservedOK rows r)
    (hk : r.kind = Kind.axiom ∨ (∃ v h, r.kind = .definition v h) ∨ r.kind = Kind.opaque) :
    r.name ≠ `Quot ∧ r.name ≠ `Quot.mk ∧ r.name ≠ `Quot.lift ∧ r.name ≠ `Quot.ind ∧
    r.name ≠ `Nat ∧ r.name ≠ `Nat.zero ∧ r.name ≠ `Nat.succ ∧
    r.name ≠ `Bool ∧ r.name ≠ `Bool.false ∧ r.name ≠ `Bool.true ∧
    r.name ≠ `Eq ∧ r.name ≠ `Iff ∧ r.name ≠ `Nonempty := by
  unfold ReservedOK at hok
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hn <;>
    rw [hn] at hok <;>
    simp only [↓reduceIte] at hok <;>
    rcases hk with hk | ⟨v, h, hk⟩ | hk <;>
    simp [hk] at hok

/-- A quotient row satisfying `ReservedOK` cannot take any reserved inductive or constructor name. -/
theorem ReservedOK.quot_not_reserved_ind {rows : List Row} {r : Row}
    (hok : ReservedOK rows r)
    (hk : ∃ qk fam eqName, r.kind = .quotient qk fam eqName) :
    r.name ≠ `Nat ∧ r.name ≠ `Nat.zero ∧ r.name ≠ `Nat.succ ∧
    r.name ≠ `Bool ∧ r.name ≠ `Bool.false ∧ r.name ≠ `Bool.true ∧
    r.name ≠ `Eq ∧ r.name ≠ `Iff ∧ r.name ≠ `Nonempty := by
  unfold ReservedOK at hok
  obtain ⟨qk, fam, eqName, hk⟩ := hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hn <;>
    rw [hn] at hok <;>
    simp [hk] at hok

section NativeInterface

open Metalean Metalean.Checker.Value CategoryTheory

/-- Head denotation of a row `r` at universe levels `ls` (used by milestone 1b). -/
noncomputable abbrev roleHead {ζ : Sigs} (_E : Env ζ) {pre : punitEnv.as ⟶ _E.as}
    (ρ : Roles _E pre) (r : Row) {ℓ : Nat} (ls : List (Level ℓ)) : Option (Expr ζ ℓ 0) :=
  ρ.head r.name ls

namespace Native

/-- Reserved `Nat` and `Bool` rows present in `P.rows`, using `roleHead P.E P.ρ`. -/
structure ReservedNatBool (P : Model.Pred) where
  natRows : Row × Row × Row
  natMem : natRows.1 ∈ P.rows ∧ natRows.2.1 ∈ P.rows ∧ natRows.2.2 ∈ P.rows
  natTyped : ∃ nat zero succ : Expr P.ζ 0 0,
    roleHead P.E P.ρ natRows.1 List.nil = some nat ∧
    roleHead P.E P.ρ natRows.2.1 List.nil = some zero ∧
    roleHead P.E P.ρ natRows.2.2 List.nil = some succ ∧
    (P.E[.nil] ⊢ zero : nat) ∧ (P.E[.nil] ⊢ succ : .forallE nat nat.wk)
  boolRows : Option (Row × Row × Row)
  boolMem : ∀ rB rF rT, boolRows = some (rB, rF, rT) →
    rB ∈ P.rows ∧ rF ∈ P.rows ∧ rT ∈ P.rows
  boolHeads : ∀ rB rF rT, boolRows = some (rB, rF, rT) →
    ∃ bool ff tt : Expr P.ζ 0 0,
      roleHead P.E P.ρ rB List.nil = some bool ∧
      roleHead P.E P.ρ rF List.nil = some ff ∧
      roleHead P.E P.ρ rT List.nil = some tt

end Native

def reserved_nat_typed (P : Pred)
    {rNat rZero rSucc : Row}
    (hNat : rNat ∈ P.rows ∧ rNat.name = `Nat)
    (hZero : rZero ∈ P.rows ∧ rZero.name = `Nat.zero)
    (hSucc : rSucc ∈ P.rows ∧ rSucc.name = `Nat.succ)
    (hBool : Option { p : Row × Row × Row //
      p.1 ∈ P.rows ∧ p.1.name = `Bool ∧
      p.2.1 ∈ P.rows ∧ p.2.1.name = `Bool.false ∧
      p.2.2 ∈ P.rows ∧ p.2.2.name = `Bool.true }) :
    Model.Native.ReservedNatBool P where
  natRows := (rNat, rZero, rSucc)
  natMem := ⟨hNat.1, hZero.1, hSucc.1⟩
  natTyped := by
    have hmem : `Nat ∈ P.rows.map (·.name) := hNat.2 ▸ List.mem_map_of_mem hNat.1
    obtain ⟨nat, zero, succ, hN, hZ, hS, hZt, hSt⟩ := P.denotes.reserved.nat hmem
    exact ⟨nat, zero, succ, by simp [roleHead, hNat.2, hN], by simp [roleHead, hZero.2, hZ],
      by simp [roleHead, hSucc.2, hS], hZt, hSt⟩
  boolRows := hBool.map (·.val)
  boolMem := by
    intro rB rF rT h
    cases hBool with
    | none => cases h
    | some s =>
      rcases s with ⟨⟨b, f, t⟩, hp⟩
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hp.1, hp.2.2.1, hp.2.2.2.2.1⟩
  boolHeads := by
    intro rB rF rT h
    cases hBool with
    | none => cases h
    | some s =>
      rcases s with ⟨⟨b, f, t⟩, hBmem, hBnm, _, hFnm, _, hTnm⟩
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have hmem : `Bool ∈ P.rows.map (·.name) := hBnm ▸ List.mem_map_of_mem hBmem
      obtain ⟨bool, tt, ff, hB, hT, hF, -, -⟩ := P.denotes.reserved.bool hmem
      exact ⟨bool, ff, tt, by dsimp [roleHead]; rw [hBnm]; exact hB,
        by dsimp [roleHead]; rw [hFnm]; exact hF, by dsimp [roleHead]; rw [hTnm]; exact hT⟩

end NativeInterface

end Model
