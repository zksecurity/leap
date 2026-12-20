module

public import LeapRefinement.Reader.NaturalRun

/-! # Decimal evaluation of eight packed lanes -/

@[expose] public section

namespace LeapRefinement.Reader.ExactNat

open Aeneas Aeneas.Std Kernel.ingest Leap.Refinement.Fixpoint

private theorem mask_pairs (v : Nat) :
    v &&& 1095216660735 = v % 256 + 2^32 * (v / 2^32 % 256) := by
  rw [← Nat.mod_add_div (v &&& 1095216660735) (2^32), Nat.and_mod_two_pow, Nat.and_div_two_pow]
  change ((v % 2^32) &&& (2^8 - 1)) + 2^32 * ((v / 2^32) &&& (2^8 - 1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2^8 ∣ 2^32)]
  rfl

private def pairs (w : Nat) := w * 10 + w / 256

private def combine (l h : Nat) :=
  ((l * (100 + 2^32 * 1000000) + h * (1 + 2^32 * 10000)) % 2^64) / 2^32

private theorem combine_eq (a b c d : Nat) (ha : a < 100) (hb : b < 100)
    (hc : c < 100) (hd : d < 100) :
    combine (a + 2^32 * c) (b + 2^32 * d) = 1000000*a + 10000*b + 100*c + d := by
  unfold combine
  have eq : (a + 2^32 * c) * (100 + 2^32 * 1000000) + (b + 2^32 * d) * (1 + 2^32 * 10000) =
      (100*a + b + 2^32 * (1000000*a + 10000*b + 100*c + d)) + 2^64 * (1000000*c + 10000*d) := by
    omega
  rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem pair_step (a b w : Nat) (ha : a < 10) (hb : b < 10)
    (hw : w % 256 < 10) :
    let x := a + 256 * (b + 256 * w)
    pairs x % 256 = 10*a+b ∧ pairs x / 65536 = pairs w := by
  dsimp only [pairs]
  rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega : a < 256), Nat.zero_add]
  have eq : (a + 256 * (b + 256 * w)) * 10 + (b + 256 * w) =
      (10*a+b) + 256 * (10*b + w % 256) + 65536 * (10*w + w/256) := by omega
  rw [eq, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega : 10*a+b + 256*(10*b+w%256) < 65536), Nat.zero_add]
  constructor
  · rw [show 65536 * (10*w + w/256) = 256 * (256 * (10*w+w/256)) by omega,
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · omega

private theorem combine_pairs (a b c d e f g h : Nat)
    (ha : a < 10) (hb : b < 10) (hc : c < 10) (hd : d < 10)
    (he : e < 10) (hf : f < 10) (hg : g < 10) (hh : h < 10) :
    let x := a + 256 * (b + 256 * (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * h))))))
    combine (pairs x &&& 1095216660735) ((pairs x / 65536) &&& 1095216660735) =
      1000000*(10*a+b) + 10000*(10*c+d) + 100*(10*e+f) + (10*g+h) := by
  let w3 := g + 256 * h
  let w2 := e + 256 * (f + 256 * w3)
  let w1 := c + 256 * (d + 256 * w2)
  have last : pairs w3 % 256 = 10*g+h := by
    simpa only [w3, Nat.mul_zero, Nat.add_zero] using (pair_step g h 0 hg hh (by decide)).1
  have third := pair_step e f w3 he hf (by
    unfold w3
    rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)])
  have second := pair_step c d w2 hc hd (by
    unfold w2
    rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)])
  have first := pair_step a b w1 ha hb (by
    unfold w1
    rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)])
  intro x
  rw [mask_pairs, mask_pairs, show (2^32 : Nat) = 65536 * 65536 from rfl,
    ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  unfold x
  rw [first.1, first.2, second.1, second.2, third.1, third.2, last]
  exact combine_eq _ _ _ _ (by omega) (by omega) (by omega) (by omega)

private theorem keep_mask (x k : Nat) (small : 1095216660735 < 2^k) :
    ((x % 2^k) &&& 1095216660735) = (x &&& 1095216660735) := by
  have bound : x &&& 1095216660735 < 2^k := Nat.lt_of_le_of_lt Nat.and_le_right small
  have eq := Nat.and_mod_two_pow (a := x) (b := 1095216660735) (n := k)
  rw [Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt small] at eq
  exact eq.symm

private theorem shr (x : Std.U64) (i : Std.I32) :
    (UScalar.wrapping_shr_IScalar x i).val = x.val / 2^(i.bv.toNat % UScalarTy.U64.numBits) := by
  change (x.bv >>> (i.bv.toNat % UScalarTy.U64.numBits)).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

private theorem combine_val (l h : Std.U64) :
    (UScalar.wrapping_shr_IScalar (core.num.U64.wrapping_add
      (core.num.U64.wrapping_mul l (Std.U64.wrapping_add 100#u64
        (UScalar.wrapping_shl_IScalar 1000000#u64 32#i32)))
      (core.num.U64.wrapping_mul h (Std.U64.wrapping_add 1#u64
        (UScalar.wrapping_shl_IScalar 10000#u64 32#i32)))) 32#i32).val = combine l.val h.val := by
  rw [shr, core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, core.num.U64.wrapping_mul, UScalar.wrapping_mul_val_eq,
    UScalar.wrapping_mul_val_eq, UScalar.size, UScalarTy.U64_numBits_eq, Nat.mod_add_mod, Nat.add_mod_mod]
  rfl

private theorem pair_val (w : Std.U64) :
    (core.num.U64.wrapping_add (core.num.U64.wrapping_mul w 10#u64)
      (UScalar.wrapping_shr_IScalar w 8#i32)).val = pairs w.val % 2^64 := by
  rw [core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, core.num.U64.wrapping_mul,
    UScalar.wrapping_mul_val_eq, Nat.mod_add_mod, UScalar.size, UScalarTy.U64_numBits_eq]
  have shift : (UScalar.wrapping_shr_IScalar w 8#i32).val = w.val / 256 := by
    rw [shr]
    rfl
  rw [shift]
  rfl

private theorem value8_eq {w v : Std.U64} (run : digits_value_8 w = .ok v) :
    v.val = combine (pairs w.val &&& 1095216660735) ((pairs w.val / 65536) &&& 1095216660735) := by
  simp only [digits_value_8, lift, Std.bind_ok] at run
  have mask (x y : Std.U64) : (x &&& y).val = x.val &&& y.val :=
    BitVec.toNat_and x.bv y.bv
  have shift (x : Std.U64) : (UScalar.wrapping_shr_IScalar x 16#i32).val = x.val / 65536 := by
    rw [shr]
    rfl
  rw [← Result.ok_injective run, combine_val, mask, mask, shift, pair_val,
    show (1095216660735#u64).val = 1095216660735 from rfl,
    keep_mask _ 64 (by decide), show (2^64 : Nat) = 65536 * 2^48 from rfl,
    Nat.mod_mul_right_div_self, keep_mask _ 48 (by decide)]

theorem value8 {w v : Std.U64} {xs : List Std.U8} (len : xs.length = 8)
    (good : Digits xs) (eq : w.val = pack xs) (run : digits_value_8 w = .ok v) :
    v.val = natOfDigitBytes xs := by
  have small : ∀ b ∈ xs, b.val - 48 < 10 := by
    intro b mem
    have := (good b mem).2
    omega
  rw [value8_eq run, eq]
  match xs, len with
  | [a,b,c,d,e,f,g,h], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at small
    obtain ⟨ha,hb,hc,hd,he,hf,hg,hh⟩ := small
    simp only [pack, Nat.mul_zero, Nat.add_zero]
    rw [combine_pairs _ _ _ _ _ _ _ _ ha hb hc hd he hf hg hh]
    simp only [natOfDigitBytes, List.foldl_cons, List.foldl_nil]
    omega

end LeapRefinement.Reader.ExactNat
