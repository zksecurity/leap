import Layered.Nbe.Reads

set_option autoImplicit false

open Kernel

namespace Layered.Nbe

theorem ReadsVal.neutral_shape {R v a head spine} (reading : ReadsVal R v a)
    (raw : R.slotVal v = some (.Neutral head spine)) : ∃ h args, a = .neutral h args := by
  have hn := reading.isNeutral_of_slot raw
  cases a <;> first | exact ⟨_, _, rfl⟩ | cases hn

theorem ReadsVal.sort_shape {R v a l} (reading : ReadsVal R v a)
    (raw : R.slotVal v = some (.Sort l)) : ∃ u, a = .sort u ∧ R.LvlReads l u := by
  cases reading with
  | sort h hl => rw [raw] at h; cases h; exact ⟨_, rfl, hl⟩
  | neutral h _ _ | nat h _ | str h | byteArray h _ | lam h _ | pi h _ | lamType h _ _ | unused h =>
    rw [raw] at h; cases h

theorem ReadsVal.lam_shape {R v a d env body} (reading : ReadsVal R v a)
    (raw : R.slotVal v = some (.Lam d env body)) : ∃ σ, a = .lam d σ body := by
  cases reading with
  | lam h _ => rw [raw] at h; cases h; exact ⟨_, rfl⟩
  | neutral h _ _ | nat h _ | str h | byteArray h _ | sort h _ | pi h _ | lamType h _ _ | unused h =>
    rw [raw] at h; cases h

theorem ReadsVal.nat_shape {R v a i} (reading : ReadsVal R v a)
    (raw : R.slotVal v = some (.Nat i)) :
    ∃ k, a = .nat k ∧ R.NatAt i k := by
  cases reading with
  | nat h hn => rw [raw] at h; cases h; exact ⟨_, rfl, hn⟩
  | neutral h _ _ | lam h _ | str h | byteArray h _ | sort h _ | pi h _ | lamType h _ _ | unused h =>
    rw [raw] at h; cases h

theorem ReadsVal.pi_shape {R v a d env body} (reading : ReadsVal R v a)
    (raw : R.slotVal v = some (.Pi d env body)) : ∃ σ, a = .pi d σ body := by
  cases reading with
  | pi h _ => rw [raw] at h; cases h; exact ⟨_, rfl⟩
  | neutral h _ _ | nat h _ | str h | byteArray h _ | sort h _ | lam h _ | lamType h _ _ | unused h =>
    rw [raw] at h; cases h

theorem ReadsVal.str_shape {R v a e} (reading : ReadsVal R v a)
    (raw : R.slotVal v = some (.Str e)) : a = .str e := by
  cases reading with
  | str h => rw [raw] at h; cases h; rfl
  | neutral h _ _ | lam h _ | nat h _ | byteArray h _ | sort h _ | pi h _ | lamType h _ _ | unused h =>
    rw [raw] at h; cases h

theorem ReadsVal.byteArray_shape {R v a i} (reading : ReadsVal R v a)
    (raw : R.slotVal v = some (.ByteArray i)) :
    ∃ bs, a = .byteArray bs ∧ R.ByteArrayAt i bs := by
  cases reading with
  | byteArray h hb => rw [raw] at h; cases h; exact ⟨_, rfl, hb⟩
  | neutral h _ _ | lam h _ | nat h _ | str h | sort h _ | pi h _ | lamType h _ _ | unused h =>
    rw [raw] at h; cases h

end Layered.Nbe
