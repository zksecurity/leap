module

public import SessionTheory.Nested.Memo

/-!
# State-preserving replay of annotated replacement
-/

@[expose] public section

namespace Leap.SessionTheory.Nested
open Leap.EndStatement (RawUniv)

variable {Hd Pl : Type} {cat : Catalogue Hd Pl} {primary : List Hd} {privAt : Nat → Hd}
    {np : Nat} {lsB : List RawUniv} {σ τ : State Hd Pl}

/-- The extension needs to preserve just the misses on the original path.
A hit can use its completed selection regardless of the pending queue. -/
theorem Body.replay {cb e out} {υ : State Hd Pl}
    (h : Body cat primary privAt np lsB cb e σ out τ)
    (self : ∀ hd ci, cat hd = some ci → ci.siblingOccs[ci.sortIdx]? = some ci.occ)
    (later : τ.1 <+: υ.1)
    (stable : ∀ t r, Tested cat primary privAt np lsB t r cb e σ →
      r <+: τ.1 → Miss cat primary privAt υ.1 t) :
    Body cat primary privAt np lsB cb e υ out υ := by
  induction h with
  | hit hh ha sel =>
    have ext := (Body.hit (np := np) (lsB := lsB) hh ha sel).extendsState.initial
    exact .hit (hh.grow (ext.trans later).length_le) ha (sel.replay (self _ _ hh.2.1) later)
  | app miss hf ha ihf iha =>
    have le := ha.extendsState.initial
    exact .app (stable _ _ (.here rfl rfl miss) (hf.extendsState.initial.trans le))
      (ihf (le.trans later) (fun _ _ h lt => stable _ _ (.fn miss h) (lt.trans le)))
      (iha later (fun _ _ h => stable _ _ (.arg miss hf h)))
  | pi ht hb iht ihb =>
    have le := hb.extendsState.initial
    exact .pi (iht (le.trans later) (fun _ _ h lt => stable _ _ (.piDom h) (lt.trans le)))
      (ihb later (fun _ _ h => stable _ _ (.piBody ht h)))
  | lam ht hb iht ihb =>
    have le := hb.extendsState.initial
    exact .lam (iht (le.trans later) (fun _ _ h lt => stable _ _ (.lamDom h) (lt.trans le)))
      (ihb later (fun _ _ h => stable _ _ (.lamBody ht h)))
  | letE ht hv hb iht ihv ihb =>
    have le := hb.extendsState.initial
    have le' := hv.extendsState.initial.trans le
    exact .letE (iht (le'.trans later) (fun _ _ h lt => stable _ _ (.letType h) (lt.trans le')))
      (ihv (le.trans later) (fun _ _ h lt => stable _ _ (.letValue ht h) (lt.trans le)))
      (ihb later (fun _ _ h => stable _ _ (.letBody ht hv h)))
  | proj _ ih => exact .proj (ih later (fun _ _ h => stable _ _ (.proj h)))
  | mdata _ ih => exact .mdata (ih later (fun _ _ h => stable _ _ (.mdata h)))
  | leaf hl => exact .leaf hl

theorem Body.replay_of_disjoint {cb e out} {υ : State Hd Pl}
    (h : Body cat primary privAt np lsB cb e σ out τ)
    (self : ∀ hd ci, cat hd = some ci → ci.siblingOccs[ci.sortIdx]? = some ci.occ)
    (later : τ.1 <+: υ.1)
    (old : ∀ x, e.Occurs (· = x) → ∀ i, σ.1.length ≤ i → i < υ.1.length → privAt i ≠ x) :
    Body cat primary privAt np lsB cb e υ out υ := by
  apply h.replay self later
  intro t r ht hi
  obtain ⟨lo, miss, seen⟩ := ht.scope
  exact miss.stable (hi.trans later).length_le
    fun x hx i ge => old x (seen x hx) i (Nat.le_trans lo.length_le ge)

/-- On a valid later registry, the state-preserving replay is the only result.
Disjointness of the input from new private heads suffices to keep every miss. -/
theorem Body.reuse {cb e out} {υ : State Hd Pl}
    (h : Body cat primary privAt np lsB cb e σ out τ)
    (coh : Coherent cat) (valid : Valid cat υ.1) (later : τ.1 <+: υ.1)
    (old : ∀ x, e.Occurs (· = x) → ∀ i, σ.1.length ≤ i → i < υ.1.length → privAt i ≠ x) :
    Body cat primary privAt np lsB cb e υ out υ ∧
    ∀ out' υ', Body cat primary privAt np lsB cb e υ out' υ' → out = out' ∧ υ = υ' := by
  have hr := h.replay_of_disjoint (υ := υ) coh.1 later old
  exact ⟨hr, fun _ _ h' => hr.agree h' coh valid (fun _ _ => rfl)⟩

end Leap.SessionTheory.Nested
