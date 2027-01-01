import Lean
/-! Universe parameters that a body makes, as Mathlib's `Type*` does, and those that a header leaves open. The body's names are free again
once it ends, so that a header's universe can get the same one. -/
open Lean Elab Term Meta
set_option pp.universes true
set_option autoImplicit true
/-- A sort of a new universe parameter, as Mathlib's `Type*`. -/
elab "TypeS" : term => do levelMVarToParam (.sort (.succ (← mkFreshLevelMVar)))
elab "SortS" : term => do levelMVarToParam (.sort (← mkFreshLevelMVar))
structure Lang where
  Fn : Type u
  Rel : Type v
section
variable {L : Lang}
def a1 : Prop := ∃ (M : TypeS), Nonempty (M → L.Fn)
def a2 (L : Lang) : Prop := ∃ (M : TypeS), Nonempty (M → L.Fn)
abbrev a3 (L : Lang) : Prop := ∀ (M : TypeS) (K : SortS), Nonempty (M → K) → Nonempty L.Rel
def a4 : Type _ := (M : TypeS) → (K : Type) → L.Fn → M → PUnit.{2}
def a5 (L : Lang) (n : Nat) : Prop := match n with | 0 => ∃ M : TypeS, Nonempty M | k + 1 => a5 L k ∧ Nonempty L.Fn
opaque a6 (L : Lang) : Nat → Prop := fun _ => ∃ (M : TypeS), Nonempty (M → L.Fn)
instance a9 (L : Lang) : Inhabited (L.Fn → Prop) := ⟨fun _ => ∃ (M : TypeS), Nonempty M⟩
example (L : Lang) : Prop := ∃ (M : TypeS), Nonempty (M → L.Fn)
axiom a10 (L : Lang) : ∃ (M : TypeS), Nonempty (M → L.Fn)
end
mutual
def b1 (L : Lang) : Nat → Prop
  | 0 => ∃ M : TypeS, Nonempty (M → L.Fn)
  | n + 1 => b2 L n
def b2 (L : Lang) : Nat → Prop
  | 0 => ∃ (M : TypeS) (K : TypeS), Nonempty (M → K → L.Rel)
  | n + 1 => b1 L n
end
mutual
def b3 (L : Lang.{x, y}) (K : Type _) : Nat → Prop
  | 0 => Nonempty K
  | n + 1 => b4 L K n
def b4 (L : Lang.{x, y}) (K : Type _) : Nat → Prop
  | 0 => ∃ (M : TypeS), Nonempty (M → K → L.Rel)
  | n + 1 => b3 L K n
end
def c1 (L : Lang) : Prop :=
  let rec go (n : Nat) (K : Type _) : Prop := match n with | 0 => ∃ M : TypeS, Nonempty (M → L.Fn → K) | k + 1 => go k K
  go 3 Nat
def c2 (L : Lang) : Prop := f 2 ∧ g 3
where
  f (n : Nat) : Prop := ∃ (M : TypeS), Nonempty (M → L.Fn) ∧ n = n
  g (n : Nat) : Prop := ∃ (M : TypeS) (K : TypeS), Nonempty (M → K) ∧ f n
def c3 (α : Type _) (β : Type _) : Prop := ∃ (M : TypeS), Nonempty (M → α → β)
def c4 (α : Sort _) : Prop := ∃ (M : SortS) (K : Type), Nonempty (M → α → K)
def c5.{w} (α : Type _) (β : Type w) : Prop := ∃ (M : TypeS), Nonempty (M → α → β)
def c6 (h : ∃ (M : TypeS), Nonempty M) (L : Lang) : Prop := ∃ (M : TypeS), Nonempty (M → L.Fn)
def c7 (L : Lang) : Prop := by exact ∃ (M : TypeS), Nonempty (M → L.Fn)
def c8 (L : Lang) (x := (∃ (M : TypeS), Nonempty M)) : Prop := x ∧ ∃ (M : TypeS), Nonempty (M → L.Fn)
structure d1 (L : Lang) where
  M : TypeS
  f : M → L.Fn
structure d2 (α : Type _) extends Inhabited α where
  M : TypeS
  g : M → α
inductive d3 (L : Lang) : Type _ where
  | mk (M : TypeS) (f : M → L.Fn) : d3 L
  | mk2 (M : TypeS) (f : M → L.Rel) : d3 L
class d4 (α : Type _) where
  op : ∀ M : TypeS, M → α
section
universe z
def e1 (L : Lang) (β : Type z) : Prop := ∃ (M : TypeS), Nonempty (M → β → L.Fn)
variable (γ : TypeS)
def e2 (L : Lang) : Prop := ∃ (M : TypeS), Nonempty (M → γ → L.Fn)
def e3 (δ : Type _) : Prop := ∃ (M : TypeS), Nonempty (M → γ → δ)
run_meta do
  for n in [``a1, ``a2, ``a3, ``a4, ``a5, ``a6, ``a9, ``a10, ``b1, ``b2, ``b3, ``b4, ``c1, ``c1.go, ``c2, ``c2.f, ``c2.g, ``c3, ``c4, ``c5,
      ``c6, ``c7, ``c8, ``d1, ``d1.mk, ``d2, ``d2.mk, ``d3, ``d3.mk, ``d3.mk2, ``d4, ``d4.mk, ``e1, ``e2, ``e3] do
    let c ← getConstInfo n
    logInfo m!"{n} {c.levelParams} : {c.type}{if c.hasValue && !(← isProp c.type) then m!" :=\n{c.value!}" else m!""}"
end
section
mutual
theorem p1 (L : Lang) : ∀ n : Nat, n = n ∧ ∀ x : L.Fn, x = x
  | 0 => by
    have : ∃ M : TypeS, Nonempty M := ⟨PUnit, ⟨⟨⟩⟩⟩
    exact ⟨rfl, fun _ => rfl⟩
  | n + 1 => ⟨rfl, (p2 L n).2⟩
theorem p2 (L : Lang) : ∀ n : Nat, n = n ∧ ∀ x : L.Fn, x = x
  | 0 => ⟨rfl, fun _ => rfl⟩
  | n + 1 => ⟨rfl, (p1 L n).2⟩
end
mutual
def q1 (L : Lang) : Nat → Prop
  | 0 => ∃ M : TypeS, Nonempty (M → L.Fn)
  | n + 1 => q2 L n ∧ aux n
where aux (n : Nat) : Prop := ∃ (M : TypeS) (K : TypeS), Nonempty (M → K → L.Rel) ∧ n = n
def q2 (L : Lang) : Nat → Prop
  | 0 => ∃ (M : TypeS), Nonempty (M → L.Rel)
  | n + 1 => q1 L n
def q3 (L : Lang) : Nat → Prop
  | 0 => ∃ (K : TypeS) (M : TypeS) (N : TypeS), Nonempty (M → N → K → L.Rel)
  | n + 1 => q2 L n
end
unsafe def t1 (L : Lang) (n : Nat) : Prop := (∃ M : TypeS, Nonempty (M → L.Fn)) ∧ t1 L (n + 1)
run_meta do
  for n in [``p1, ``p2, ``q1, ``q2, ``q3, ``q1.aux, ``t1] do
    let c ← getConstInfo n
    logInfo m!"{n} {c.levelParams} : {c.type}{if c.hasValue then m!" :=\n{c.value!}" else m!""}"
end
/-- Definitions that are the same only with the universe shared, and a proof that needs it. -/
def Bad (L : Lang) : Prop := ∃ (M : TypeS), Nonempty (M → L.Fn)
def Good (L : Lang) : Prop := ∀ (M : TypeS), ¬ Nonempty (M → L.Fn)
theorem not_good (L : Lang) : ¬ Good L ↔ Bad L := by simp [Good, Bad]
#check @not_good
