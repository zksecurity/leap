module

public import Init

/-!
# Recursor computation tables

A block's profile fixes its convention. The elimination universe controls the public
telescope independently of how many computation rules the recursor has.
-/

@[expose] public section

namespace Leap.EndStatement

inductive RecursorConvention where
  | legacy
  | checked
deriving DecidableEq

namespace RecursorConvention

/-- Only the checked convention omits rules for a Prop-only recursor. -/
def restricted : RecursorConvention → Bool → Bool
  | .legacy, _ => false
  | .checked, onlyProp => onlyProp

variable {α β : Type} (conv : RecursorConvention) (onlyProp : Bool)

def select (rules : List α) : List α :=
  if conv.restricted onlyProp then [] else rules

/-- The full case includes the constructor count as well as the per-position equations. -/
def Table (rules : List α) (full : Prop) : Prop :=
  if conv.restricted onlyProp then rules = [] else full

/-- Under checked admission the submitted K bit may be false even for an eligible shape. -/
def KMatches (conv : RecursorConvention) (submitted installed : Bool) (shape : Prop) : Prop :=
  match conv with
  | .legacy => installed = true ↔ shape
  | .checked => installed = submitted ∧ (installed = true → shape)

variable {conv onlyProp}

theorem KMatches.shape {submitted installed : Bool} {shape : Prop}
    (h : conv.KMatches submitted installed shape) (hk : installed = true) : shape := by
  cases conv with
  | legacy => exact h.mp hk
  | checked => exact h.2 hk

theorem Table.full_of_mem {xs : List α} {P : Prop} {x : α}
    (h : conv.Table onlyProp xs P) (hx : x ∈ xs) : P := by
  unfold Table at h
  split at h
  · exact False.elim (by simp [h] at hx)
  · exact h

theorem Table.length {xs : List α} {P : Prop} {n : Nat}
    (h : conv.Table onlyProp xs P) (hlen : P → xs.length = n) :
    xs.length = if conv.restricted onlyProp then 0 else n := by
  unfold Table at h
  split at h <;> simp_all

theorem Table.transport {xs : List α} {ys : List β} {P Q : Prop}
    (h : conv.Table onlyProp xs P) (hlen : ys.length = xs.length) (full : P → Q) :
    conv.Table onlyProp ys Q := by
  unfold Table at *
  split at h
  · rename_i hrest
    rw [ite_eq_left hrest, ← List.length_eq_zero_iff, hlen, h]
    rfl
  · simp [*, full h]

theorem select_table {xs : List α} {P : List α → Prop} (h : P xs) :
    conv.Table onlyProp (conv.select onlyProp xs) (P (conv.select onlyProp xs)) := by
  unfold Table select
  split <;> simp_all

end RecursorConvention
end Leap.EndStatement
