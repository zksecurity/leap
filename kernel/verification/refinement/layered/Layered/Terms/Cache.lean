import Layered.Terms.Meta

/-!
# Packed-Key Caches (`verified_cache.rs`)

`verified_cache::Cache` maps a triple of `u32` packed into one `u128` to a `u32`. Packing is
injective, so a property of each stored entry, stated for the triple, survives lookups and
insertions.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

private theorem lt_shift {x k n : Nat} (hx : x < 2 ^ k) : x * 2 ^ n < 2 ^ (k + n) := by
  rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hx (by positivity)

theorem cache_pack_val {a b c : U32} {k : U128} (h : verified_cache.pack a b c = ok k) :
    k.val = a.val * 2 ^ 64 + b.val * 2 ^ 32 + c.val := by
  unfold verified_cache.pack at h
  have h64 : (64#i32 : Std.I32).toNat = 64 := rfl
  have h64' : ((64#i32 : Std.I32) : Int) = 64 := rfl
  have h32 : (32#i32 : Std.I32).toNat = 32 := rfl
  have h32' : ((32#i32 : Std.I32) : Int) = 32 := rfl
  simp only [lift, bind_ok, HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft,
    h64, h64', h32, h32', UScalarTy.numBits] at h
  simp only [show (64 : Int) ≥ 0 by decide, show (32 : Int) ≥ 0 by decide, show 64 < 128 by decide,
    show 32 < 128 by decide, ite_true, bind_ok] at h
  rw [← Result.ok_injective h]
  have ha := a.hBounds; have hb := b.hBounds; have hc := c.hBounds
  simp only [UScalarTy.numBits, UScalar.val] at ha hb hc
  rw [UScalar.val_or, UScalar.val_or]
  simp only [UScalar.val]
  have hca : (UScalar.cast .U128 a).bv.toNat = a.bv.toNat := U32.cast_U128_val_eq a
  have hcb : (UScalar.cast .U128 b).bv.toNat = b.bv.toNat := U32.cast_U128_val_eq b
  have hcc : (UScalar.cast .U128 c).bv.toNat = c.bv.toNat := U32.cast_U128_val_eq c
  have e1 : ((UScalar.cast .U128 a).bv.shiftLeft 64).toNat = a.bv.toNat * 2 ^ 64 := by
    rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, hca, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (lt_trans (lt_shift (n := 64) (k := 32) ha) (by norm_num))]
  have e2 : ((UScalar.cast .U128 b).bv.shiftLeft 32).toNat = b.bv.toNat * 2 ^ 32 := by
    rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, hcb, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (lt_trans (lt_shift (n := 32) (k := 32) hb) (by norm_num))]
  rw [e1, e2, hcc, Nat.lor_assoc]
  have hlo : b.bv.toNat * 2 ^ 32 ||| c.bv.toNat = b.bv.toNat * 2 ^ 32 + c.bv.toNat := by
    rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hc]
  rw [hlo]
  have hhi : a.bv.toNat * 2 ^ 64 ||| (b.bv.toNat * 2 ^ 32 + c.bv.toNat) =
      a.bv.toNat * 2 ^ 64 + (b.bv.toNat * 2 ^ 32 + c.bv.toNat) := by
    have hlt : b.bv.toNat * 2 ^ 32 + c.bv.toNat < 2 ^ 64 := by
      have h1 : b.bv.toNat * 2 ^ 32 + c.bv.toNat < (b.bv.toNat + 1) * 2 ^ 32 := by
        rw [Nat.succ_mul]; omega
      have h2 : (b.bv.toNat + 1) * 2 ^ 32 ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul_right _ hb
      have h3 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by norm_num
      omega
    rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hlt]
  rw [hhi]
  ring

theorem cache_pack_inj {a b c a' b' c' : U32} {k : U128} (h : verified_cache.pack a b c = ok k)
    (h' : verified_cache.pack a' b' c' = ok k) : a = a' ∧ b = b' ∧ c = c' := by
  have e := cache_pack_val h
  have e' := cache_pack_val h'
  have hb := b.hBounds; have hb' := b'.hBounds; have hc := c.hBounds; have hc' := c'.hBounds
  simp only [UScalarTy.numBits] at hb hb' hc hc'
  have h1 : c.val = c'.val := by omega
  have h2 : b.val = b'.val := by omega
  have h3 : a.val = a'.val := by omega
  exact ⟨UScalar.eq_of_val_eq h3, UScalar.eq_of_val_eq h2, UScalar.eq_of_val_eq h1⟩

private theorem eq_u128_spec : KernelModel.EqSpec core.cmp.EqU128 := Leap.Refinement.Models.eqSpec_u128

/-- Cache `c` maps the triple `(a, b, d)` to `v`. -/
def CacheHas (c : verified_cache.Cache) (a b d v : U32) : Prop :=
  ∃ k, verified_cache.pack a b d = ok k ∧ c.data.contents.lookup k = some v

theorem cache_get_some {c : verified_cache.Cache} {a b d v : U32}
    (h : verified_cache.Cache.get c (a, b, d) = ok (some v)) : CacheHas c a b d v := by
  unfold verified_cache.Cache.get at h
  obtain ⟨k, hk, h⟩ := bind_eq_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  unfold std.collections.hash.map.HashMap.get at ho
  rw [KernelModel.search_spec _ _ id ⟨fun _ => rfl, eq_u128_spec⟩] at ho
  simp only [bind_ok] at ho
  cases o with
  | none => cases Result.ok_injective h
  | some v' =>
    cases Result.ok_injective h
    refine ⟨k, hk, ?_⟩
    have := Result.ok_injective ho
    simp only [KernelModel.FiniteMap.lookup, id] at this ⊢
    rw [this]

theorem cache_insert_has {c c' : verified_cache.Cache} {a b d v a' b' d' v' : U32}
    (h : verified_cache.Cache.insert c (a, b, d) v = ok c') (hh : CacheHas c' a' b' d' v') :
    (a' = a ∧ b' = b ∧ d' = d ∧ v' = v) ∨ CacheHas c a' b' d' v' := by
  unfold verified_cache.Cache.insert at h
  obtain ⟨k, hk, h⟩ := bind_eq_ok h
  obtain ⟨⟨old, m'⟩, hins, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hcont : m'.contents = c.data.contents.put k v := by
    unfold std.collections.hash.map.HashMap.insert at hins
    rw [KernelModel.search_identity _ eq_u128_spec] at hins
    simp only [bind_ok] at hins
    obtain ⟨m2, hm2, hins⟩ := bind_eq_ok hins
    cases Result.ok_injective hins
    unfold KernelModel.withContents at hm2
    split at hm2
    · split at hm2
      · cases Result.ok_injective hm2; rfl
      · simp at hm2
    · rename_i p hp
      have hpk : p.1 = k := by
        have := List.find?_some hp
        simpa using this
      split at hm2
      · cases Result.ok_injective hm2; simp only [hpk]
      · simp at hm2
  obtain ⟨k', hk', hl⟩ := hh
  simp only at hl
  rw [hcont] at hl
  by_cases hkk : k' = k
  · subst hkk
    obtain ⟨rfl, rfl, rfl⟩ := cache_pack_inj hk' hk
    rw [KernelModel.FiniteMap.lookup_put_same] at hl
    exact .inl ⟨rfl, rfl, rfl, (Option.some.inj hl).symm⟩
  · rw [KernelModel.FiniteMap.lookup_put_other _ _ _ _ hkk] at hl
    exact .inr ⟨k', hk', hl⟩

#print axioms cache_insert_has

end Layered.Terms
