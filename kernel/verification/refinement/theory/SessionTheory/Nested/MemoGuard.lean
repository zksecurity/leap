module

public import SessionTheory.Nested.RenameRun

/-!
# Stability of occurrence tests

Append can only add hits. A negative decision needs a check on replay.
For an input whose referenced private heads were already allocated, the
guard is unchanged even if the registry has grown.
-/

@[expose] public section

namespace Leap.SessionTheory.Nested
open Leap.EndStatement (RawUniv)

variable {Hd Pl : Type} {cat : Catalogue Hd Pl} {primary : List Hd} {privAt : Nat → Hd}
    {reg reg' : List (Entry Hd Pl)} {e : Tree Hd}

def Active (primary : List Hd) (privAt : Nat → Hd) (n : Nat) (x : Hd) : Prop :=
  x ∈ primary ∨ ∃ i, i < n ∧ privAt i = x

theorem Active.mono {n m : Nat} {x : Hd} (h : Active primary privAt n x) (le : n ≤ m) :
    Active primary privAt m x := by
  rcases h with hp | ⟨i, hi, hx⟩
  · exact .inl hp
  · exact .inr ⟨i, Nat.lt_of_lt_of_le hi le, hx⟩

theorem Active.stable {n m : Nat} {x : Hd} (le : n ≤ m)
    (old : ∀ i, n ≤ i → i < m → privAt i ≠ x) :
    Active primary privAt m x ↔ Active primary privAt n x := by
  refine ⟨?_, fun h => h.mono le⟩
  rintro (hp | ⟨i, hi, hx⟩)
  · exact .inl hp
  · exact .inr ⟨i, Nat.lt_of_not_ge (fun ge => old i ge hi hx), hx⟩

theorem Tree.occurs_mono {a b : Hd → Prop} (h : e.Occurs a)
    (transfer : ∀ x, e.Occurs (· = x) → a x → b x) : e.Occurs b := by
  have eq : e.Occurs (fun x => a x ∧ b x) ↔ e.Occurs a :=
    occurs_congr (fun x hx => and_iff_left_of_imp (transfer x hx))
  have both := eq.mpr h
  clear h eq transfer
  induction e <;> simp only [Occurs] at * <;> tauto

theorem Hit.transferGuard {hd ls args ci} (h : Hit cat primary privAt reg e hd ls args ci)
    (transfer : ∀ x, e.Occurs (· = x) →
      Active primary privAt reg.length x → Active primary privAt reg'.length x) :
    Hit cat primary privAt reg' e hd ls args ci := by
  obtain ⟨sp, hc, hl, hn, d, hm, ho⟩ := h
  refine ⟨sp, hc, hl, hn, d, hm, Tree.occurs_mono ho fun x hx => transfer x ?_⟩
  apply Tree.spine_occurs _ hx
  rw [sp]
  exact List.mem_of_mem_take hm

theorem Hit.grow {hd ls args ci} (h : Hit cat primary privAt reg e hd ls args ci)
    (le : reg.length ≤ reg'.length) : Hit cat primary privAt reg' e hd ls args ci :=
  h.transferGuard fun _ _ h => h.mono le

def Miss (cat : Catalogue Hd Pl) (primary : List Hd) (privAt : Nat → Hd)
    (reg : List (Entry Hd Pl)) (e : Tree Hd) : Prop :=
  ¬ ∃ hd ls args ci, Hit cat primary privAt reg e hd ls args ci

theorem Miss.stable (h : Miss cat primary privAt reg e) (le : reg.length ≤ reg'.length)
    (old : ∀ x, e.Occurs (· = x) → ∀ i, reg.length ≤ i → i < reg'.length → privAt i ≠ x) :
    Miss cat primary privAt reg' e := by
  rintro ⟨_, _, _, _, hh⟩
  exact h ⟨_, _, _, _, hh.transferGuard fun x hx => (Active.stable le (old x hx)).mp⟩

/-- The erased occurrence test also observes projection owners and literal support.
Its observation set is the same test with a singleton target. -/
theorem mentions_stable {n m : Nat} {lit : LiteralKind → Hd → Prop} {d : DExpr Hd}
    (le : n ≤ m) (old : ∀ x, d.Mentions (· = x) lit → ∀ i, n ≤ i → i < m → privAt i ≠ x) :
    d.Mentions (Active primary privAt m) lit ↔ d.Mentions (Active primary privAt n) lit := by
  induction d <;> simp only [DExpr.Mentions, iff_self] at *
  case const => exact Active.stable le (old _ rfl)
  case app ih ih' | lam ih ih' | pi ih ih' =>
    exact or_congr (ih fun x hx => old x (.inl hx)) (ih' fun x hx => old x (.inr hx))
  case letE ih ih' ih'' =>
    exact or_congr (ih fun x hx => old x (.inl hx))
      (or_congr (ih' fun x hx => old x (.inr (.inl hx))) (ih'' fun x hx => old x (.inr (.inr hx))))
  case proj ih => exact or_congr (Active.stable le (old _ (.inl rfl))) (ih fun x hx => old x (.inr hx))
  case natLit | strLit | byteArrayLit =>
    exact exists_congr fun x => and_congr_right fun hx => Active.stable le (old x ⟨x, hx, rfl⟩)

end Leap.SessionTheory.Nested
