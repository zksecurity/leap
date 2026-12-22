import SessionTheory.Rows

/-!
# Raw support and raw use

A written field in the support of a later field's domain is used by the constructor type: the later domain lies in the body after the field's binder and mentions that binder.
-/

set_option autoImplicit false

open Leap.SessionTheory

namespace Layered.Nbe

variable {H : Type} {index : H → Nat} {nodes : Nat → Option (NodeView H)}

theorem nodesAvoids_pi_inv {e d b : H} {i : Nat} (he : nodes (index e) = some (.pi d b))
    (h : NodesAvoids index nodes e i) : NodesAvoids index nodes d i ∧ NodesAvoids index nodes b (i + 1) := by
  cases h with
  | pi hX hd hb => rw [he] at hX; cases hX; exact ⟨hd, hb⟩
  | bound hX _ => rw [he] at hX; cases hX
  | free hX => rw [he] at hX; cases hX
  | sort hX => rw [he] at hX; cases hX
  | const hX => rw [he] at hX; cases hX
  | nat hX => rw [he] at hX; cases hX
  | str hX => rw [he] at hX; cases hX
  | bytes hX => rw [he] at hX; cases hX
  | app hX _ _ => rw [he] at hX; cases hX
  | lam hX _ _ => rw [he] at hX; cases hX
  | letE hX _ _ _ => rw [he] at hX; cases hX
  | proj hX _ => rw [he] at hX; cases hX

/-- A domain of a later Π of `b` mentioning the variable `i` levels out makes `b` mention `i`. -/
theorem not_avoids_of_domain {b d : H} {k : Nat} (hd : PiDomainAt index nodes b k d) :
    ∀ {i : Nat}, ¬ NodesAvoids index nodes d (i + k) → ¬ NodesAvoids index nodes b i := by
  induction hd with
  | zero he =>
    intro i hn hb
    exact hn (nodesAvoids_pi_inv he hb).1
  | succ he _ ih =>
    intro i hn hb
    exact ih (i := i + 1) (by rwa [Nat.add_assoc, Nat.add_comm 1]) (nodesAvoids_pi_inv he hb).2

/-- The domain of the Π at `n + m + 1` is the domain of the Π at `m` of the body after the Π at `n`. -/
theorem piDomainAt_split {t d : H} :
    ∀ {n m : Nat}, PiDomainAt index nodes t (n + m + 1) d →
      ∃ b, PiBodyAt index nodes t n b ∧ PiDomainAt index nodes b m d
  | 0, m, h => by
    rw [Nat.zero_add] at h
    cases h with
    | succ he hrest => exact ⟨_, .zero he, hrest⟩
  | n + 1, m, h => by
    rw [show n + 1 + m + 1 = (n + m + 1) + 1 by omega] at h
    cases h with
    | succ he hrest =>
      obtain ⟨b, hb, hd⟩ := piDomainAt_split hrest
      exact ⟨b, .succ he hb, hd⟩

/-- A field whose binder a later domain mentions is used. -/
theorem rawUses_of_domain {t d : H} {np j j' : Nat} (hjj : j < j') (hd : PiDomainAt index nodes t (np + j') d)
    (hn : ¬ NodesAvoids index nodes d (j' - 1 - j)) : RawUses index nodes t np j := by
  have hsplit : np + j' = (np + j) + (j' - 1 - j) + 1 := by omega
  rw [hsplit] at hd
  obtain ⟨b, hb, hdb⟩ := piDomainAt_split hd
  exact ⟨b, hb, not_avoids_of_domain hdb (i := 0) (by rwa [Nat.zero_add])⟩

/-- A support field precedes the field it supports. -/
theorem rawSupport_lt {t : H} {np g j : Nat} (h : RawSupport index nodes t np g j) : j < g := by
  induction h with
  | direct hjg _ _ => exact hjg
  | trans _ hjj _ _ ih => omega

/-- Every field in the raw support of a written field is used. -/
theorem rawUses_of_rawSupport {t : H} {np g j : Nat} (h : RawSupport index nodes t np g j) :
    RawUses index nodes t np j := by
  cases h with
  | direct hjg hd hn => exact rawUses_of_domain hjg hd hn
  | trans _ hjj hd hn => exact rawUses_of_domain hjj hd hn

end Layered.Nbe
