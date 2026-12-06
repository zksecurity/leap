import Layered.Terms.Builders

/-!
# Exact Term Metadata (`scope_backend.rs`: `Meta`)

`Storage::meta_of` summarises a term's loose de Bruijn indices (their bound, and below 64 a bit
mask), its free variables and whether it is polymorphic. `MetaExact m raw` states that the scope
fields of `m` are exact for the raw term `raw`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

/-- One more than the largest free variable of a raw term, `0` if it has none. -/
def _root_.Leap.Refinement.Terms.RawTerm.freeBound : RawTerm → Nat
  | .free fv => fv.val + 1
  | .app f a | .lam f a | .pi f a => max f.freeBound a.freeBound
  | .letE t v b => max t.freeBound (max v.freeBound b.freeBound)
  | .proj _ _ s => s.freeBound
  | _ => 0

/-- One more than the largest loose de Bruijn index of a raw term, `0` if it is closed. -/
def _root_.Leap.Refinement.Terms.RawTerm.looseBound : RawTerm → Nat
  | .bound j => j + 1
  | .app f a => max f.looseBound a.looseBound
  | .lam d b | .pi d b => max d.looseBound (b.looseBound - 1)
  | .letE t v b => max t.looseBound (max v.looseBound (b.looseBound - 1))
  | .proj _ _ s => s.looseBound
  | _ => 0

/-- Loose de Bruijn index `i` occurs in a raw term. -/
def _root_.Leap.Refinement.Terms.RawTerm.Occurs : RawTerm → Nat → Prop
  | .bound j, i => j = i
  | .app f a, i => f.Occurs i ∨ a.Occurs i
  | .lam d b, i | .pi d b, i => d.Occurs i ∨ b.Occurs (i + 1)
  | .letE t v b, i => t.Occurs i ∨ v.Occurs i ∨ b.Occurs (i + 1)
  | .proj _ _ s, i => s.Occurs i
  | _, _ => False

theorem RawTerm.occurs_lt : ∀ (t : RawTerm) (i : Nat), t.Occurs i → i < t.looseBound
  | .bound j, i, h => by
    simp only [RawTerm.Occurs] at h; simp only [RawTerm.looseBound]; omega
  | .app f a, i, h => by
    simp only [RawTerm.Occurs] at h; simp only [RawTerm.looseBound]
    rcases h with h | h
    · have := occurs_lt f i h; omega
    · have := occurs_lt a i h; omega
  | .lam f a, i, h => by
    simp only [RawTerm.Occurs] at h; simp only [RawTerm.looseBound]
    rcases h with h | h
    · have := occurs_lt f i h; omega
    · have := occurs_lt a (i + 1) h; omega
  | .pi f a, i, h => by
    simp only [RawTerm.Occurs] at h; simp only [RawTerm.looseBound]
    rcases h with h | h
    · have := occurs_lt f i h; omega
    · have := occurs_lt a (i + 1) h; omega
  | .letE f x a, i, h => by
    simp only [RawTerm.Occurs] at h; simp only [RawTerm.looseBound]
    rcases h with h | h | h
    · have := occurs_lt f i h; omega
    · have := occurs_lt x i h; omega
    · have := occurs_lt a (i + 1) h; omega
  | .proj _ _ s, i, h => by
    simp only [RawTerm.Occurs] at h; simp only [RawTerm.looseBound]; exact occurs_lt s i h
  | .free _, _, h => by simp only [RawTerm.Occurs] at h
  | .sort _, _, h => by simp only [RawTerm.Occurs] at h
  | .const _ _, _, h => by simp only [RawTerm.Occurs] at h
  | .natLit _, _, h => by simp only [RawTerm.Occurs] at h
  | .strLit _, _, h => by simp only [RawTerm.Occurs] at h

/-! ### Scalars -/

theorem all_val : scope_backend.ALL_VARIABLES.val = 2 ^ 64 - 1 := by
  unfold scope_backend.ALL_VARIABLES; simp [core.num.U64.MAX, U64.rMax]

theorem u16max_val : (core.num.U16.MAX).val = 65535 := by simp [core.num.U16.MAX, U16.rMax]

theorem u64_testBit_high (x : U64) {i : Nat} (hi : 64 ≤ i) : x.val.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.hBounds (Nat.pow_le_pow_right (by norm_num) hi))

theorem u64_eq_all {x : U64} : x = scope_backend.ALL_VARIABLES ↔ ∀ i < 64, x.val.testBit i = true := by
  constructor
  · rintro rfl i hi
    rw [all_val, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  · intro h
    apply UScalar.eq_of_val_eq
    rw [all_val]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 64
    · rw [h i hi]; exact (decide_eq_true hi).symm
    · rw [u64_testBit_high x (by omega)]; exact (decide_eq_false hi).symm

theorem or_ne_all {x y : U64} (h : (x ||| y) ≠ scope_backend.ALL_VARIABLES) :
    x ≠ scope_backend.ALL_VARIABLES ∧ y ≠ scope_backend.ALL_VARIABLES := by
  constructor <;> rintro rfl <;> apply h <;> rw [u64_eq_all] <;> intro i hi <;>
    simp only [UScalar.val_or, Nat.testBit_or, all_val, Nat.testBit_two_pow_sub_one,
      decide_eq_true hi, Bool.true_or, Bool.or_true]

theorem u64_shr1 {a z : U64} (h : a >>> (1#i32 : I32) = ok z) : z.val = a.val >>> 1 := by
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_IScalar, UScalar.shiftRight] at h
  have h1 : ((1#i32 : I32)).val ≥ 0 := by decide
  have h2 : ((1#i32 : I32)).toNat < UScalarTy.U64.numBits := by decide
  simp only [h1, h2, ↓reduceIte] at h
  cases Result.ok_injective h
  change (a.bv.ushiftRight _).toNat = _
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight]
  rfl

theorem u64_shl_one {a : U32} {z : U64} (ha : a.val < 64)
    (h : U64.Insts.CoreOpsBitShlShared0U32U64.shl 1#u64 a = ok z) : z.val = 2 ^ a.val := by
  unfold U64.Insts.CoreOpsBitShlShared0U32U64.shl at h
  have := UScalar.ShiftLeft_spec (1#u64) a (UScalar.size .U64) (by simpa using ha) rfl
  rw [h, WP.spec_ok] at this
  rw [this.1, show (1#u64 : U64).val = 1 from rfl, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
  rw [show UScalar.size UScalarTy.U64 = 2 ^ 64 by simp [U64.size, U64.numBits]]
  exact Nat.pow_lt_pow_right (by norm_num) ha

theorem u16_sat_sub_val (b x : U16) :
    (core.num.U16.saturating_sub b x).val = b.val - x.val := by
  change (BitVec.ofNat 16 (max 0 (b.val - x.val))).toNat = _
  rw [BitVec.toNat_ofNat]
  have := b.hBounds
  simp only [UScalarTy.numBits] at this
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem u16_sat_sub_le (b x : U16) : (core.num.U16.saturating_sub b x).val ≤ b.val := by
  change (BitVec.ofNat 16 (max 0 (b.val - x.val))).toNat ≤ _
  rw [BitVec.toNat_ofNat]
  have := b.hBounds
  simp only [UScalarTy.numBits] at this
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem u64_to_u16_val {l : U64} (hl : l.val < 65536) : (UScalar.cast .U16 l).val = l.val := by
  change (BitVec.setWidth 16 l.bv).toNat = l.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by change l.val < _; omega)

theorem u16_to_u64_val (x : U16) : (core.convert.num.FromU64U16.from x).val = x.val :=
  core.convert.num.FromU64U16.from_val_eq x

theorem bool_to_u16_true : (core.convert.num.FromU16Bool.from true).val = 1 := rfl

theorem bool_to_u16_false : (core.convert.num.FromU16Bool.from false).val = 0 := rfl

theorem u16_max_val (x y : U16) : (core.cmp.impls.OrdU16.max x y).val = max x.val y.val := by
  unfold core.cmp.impls.OrdU16.max
  split
  · rename_i h; have : y.val < x.val := h; omega
  · rename_i h; have : ¬ y.val < x.val := h; omega

theorem massert_ok {b : Prop} [Decidable b] (h : massert b = ok ()) : b := by
  unfold massert at h; split at h
  · assumption
  · simp at h

/-! ### Masks -/

/-- `mask` is either `ALL_VARIABLES` or has exactly the bits below 64 that satisfy `P`. -/
def MaskP (mask : U64) (P : Nat → Prop) : Prop :=
  mask ≠ scope_backend.ALL_VARIABLES → ∀ i, (i < 64 ∧ mask.val.testBit i = true) ↔ P i

theorem MaskP.all (P : Nat → Prop) : MaskP scope_backend.ALL_VARIABLES P := fun h => absurd rfl h

theorem MaskP.congr {m : U64} {P Q : Nat → Prop} (h : MaskP m P) (hPQ : ∀ i, P i ↔ Q i) :
    MaskP m Q := fun hne i => (h hne i).trans (hPQ i)

theorem MaskP.or {x y : U64} {P Q : Nat → Prop} (hx : MaskP x P) (hy : MaskP y Q) :
    MaskP (x ||| y) (fun i => P i ∨ Q i) := fun hne i => by
  dsimp only
  obtain ⟨hx', hy'⟩ := or_ne_all hne
  rw [← hx hx' i, ← hy hy' i, UScalar.val_or, Nat.testBit_or]
  constructor
  · rintro ⟨hi, hb⟩
    rcases Bool.or_eq_true_iff.mp hb with hb | hb
    · exact .inl ⟨hi, hb⟩
    · exact .inr ⟨hi, hb⟩
  · rintro (⟨hi, hb⟩ | ⟨hi, hb⟩) <;> exact ⟨hi, by simp [hb]⟩

theorem MaskP.shr {x z : U64} {P : Nat → Prop} (hx : MaskP x P)
    (hne : x ≠ scope_backend.ALL_VARIABLES) (hz : z.val = x.val >>> 1) :
    MaskP z (fun i => P (i + 1)) := fun _ i => by
  dsimp only
  rw [← hx hne (i + 1), hz, Nat.testBit_shiftRight, Nat.add_comm 1 i]
  constructor
  · rintro ⟨hi, hb⟩
    refine ⟨?_, hb⟩
    by_contra hge
    rw [u64_testBit_high x (by omega)] at hb
    cases hb
  · rintro ⟨hi, hb⟩
    exact ⟨by omega, hb⟩

theorem union_maskP {x y z : U64} {P Q : Nat → Prop} (h : scope_backend.union x y = ok z)
    (hx : MaskP x P) (hy : MaskP y Q) : MaskP z (fun i => P i ∨ Q i) := by
  unfold scope_backend.union at h
  split at h
  · cases Result.ok_injective h; exact MaskP.all _
  · split at h
    · cases Result.ok_injective h; exact MaskP.all _
    · cases Result.ok_injective h; exact hx.or hy

theorem under_spec {x z : U64} (h : scope_backend.under x = ok z) :
    (x = scope_backend.ALL_VARIABLES → z = scope_backend.ALL_VARIABLES) ∧
      (x ≠ scope_backend.ALL_VARIABLES → z.val = x.val >>> 1) := by
  unfold scope_backend.under at h
  split at h
  · rename_i hx
    cases Result.ok_injective h
    exact ⟨fun _ => hx, fun h' => absurd hx h'⟩
  · rename_i hx
    exact ⟨fun h' => absurd h' hx, fun _ => u64_shr1 h⟩

theorem under_maskP {x z : U64} {P : Nat → Prop} (h : scope_backend.under x = ok z)
    (hx : MaskP x P) : MaskP z (fun i => P (i + 1)) := by
  obtain ⟨h1, h2⟩ := under_spec h
  by_cases hall : x = scope_backend.ALL_VARIABLES
  · rw [h1 hall]; exact MaskP.all _
  · exact hx.shr hall (h2 hall)

/-! ### Exact metadata -/

/-- The scope and free-variable fields of `m` are exact for `raw`. -/
structure MetaExact (m : scope_backend.Meta) (raw : RawTerm) : Prop where
  free : m.free.val = raw.freeBound
  sbound : m.short_bound ≠ core.num.U16.MAX → m.short_bound.val = raw.looseBound
  lbound : m.short_bound = core.num.U16.MAX → m.support_or_bound.val = raw.looseBound
  mask : m.short_bound ≠ core.num.U16.MAX → MaskP m.support_or_bound raw.Occurs
  closed : m.key_support = .Closed ↔ m.short_bound = 0#u16
  masked : m.key_support = .Masked →
    m.short_bound ≠ core.num.U16.MAX ∧ m.support_or_bound ≠ scope_backend.ALL_VARIABLES

theorem MetaExact.congr {m : scope_backend.Meta} {r r' : RawTerm} (h : MetaExact m r)
    (hf : r'.freeBound = r.freeBound) (hl : r'.looseBound = r.looseBound)
    (ho : ∀ i, r'.Occurs i ↔ r.Occurs i) : MetaExact m r' :=
  ⟨h.free.trans hf.symm, fun hne => (h.sbound hne).trans hl.symm, fun he => (h.lbound he).trans hl.symm,
    fun hne => (h.mask hne).congr (fun i => (ho i).symm), h.closed, h.masked⟩

theorem MetaExact.loose_ok {m : scope_backend.Meta} {raw : RawTerm} {x : U64} (h : MetaExact m raw)
    (hx : scope_backend.Meta.loose m = ok x) : x.val = raw.looseBound := by
  unfold scope_backend.Meta.loose at hx
  split at hx
  · rename_i he; cases Result.ok_injective hx; exact h.lbound he
  · rename_i hne; cases Result.ok_injective hx; rw [u16_to_u64_val]; exact h.sbound hne

theorem MetaExact.mask_ok {m : scope_backend.Meta} {raw : RawTerm} {x : U64} (h : MetaExact m raw)
    (hx : scope_backend.Meta.mask m = ok x) : MaskP x raw.Occurs := by
  unfold scope_backend.Meta.mask at hx
  split at hx
  · cases Result.ok_injective hx; exact MaskP.all _
  · rename_i hne; cases Result.ok_injective hx; exact h.mask hne

theorem classify_spec {b : U16} {mk : U64} {ks : scope_backend.KeySupport}
    (h : scope_backend.KeySupport.classify b mk = ok ks) :
    (ks = .Closed ↔ b = 0#u16) ∧ (ks = .Masked → mk ≠ scope_backend.ALL_VARIABLES) := by
  unfold scope_backend.KeySupport.classify at h
  split at h
  · rename_i hb
    cases Result.ok_injective h
    exact ⟨⟨fun _ => hb, fun _ => rfl⟩, fun h' => (by cases h')⟩
  · rename_i hb
    split at h
    · cases Result.ok_injective h
      exact ⟨⟨fun h' => (by cases h'), fun h' => absurd h' hb⟩, fun h' => (by cases h')⟩
    · rename_i hm
      cases Result.ok_injective h
      exact ⟨⟨fun h' => (by cases h'), fun h' => absurd h' hb⟩, fun _ => hm⟩

theorem meta_new_exact {l mk : U64} {f : U32} {p : Bool} {m : scope_backend.Meta} {raw : RawTerm}
    (h : scope_backend.Meta.new l mk f p = ok m) (hl : l.val = raw.looseBound)
    (hmk : MaskP mk raw.Occurs) (hf : f.val = raw.freeBound) : MetaExact m raw := by
  unfold scope_backend.Meta.new at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, hass, h⟩ := bind_eq_ok h
  have hmax : (core.convert.num.FromU64U16.from core.num.U16.MAX).val = 65535 := by
    rw [u16_to_u64_val, u16max_val]
  split at h
  · rename_i hlt
    have hlt' : l.val < 65535 := by
      have : l.val < (core.convert.num.FromU64U16.from core.num.U16.MAX).val := hlt
      omega
    obtain ⟨ks, hks, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hc, hm⟩ := classify_spec hks
    have hsb : (UScalar.cast .U16 l).val = l.val := u64_to_u16_val (by omega)
    have hne : UScalar.cast .U16 l ≠ core.num.U16.MAX := fun he => by
      have := congrArg UScalar.val he
      rw [hsb, u16max_val] at this
      omega
    exact ⟨hf, fun _ => hsb.trans hl, fun h' => absurd h' hne, fun _ => hmk, hc,
      fun hk => ⟨hne, hm hk⟩⟩
  · rename_i hge
    obtain ⟨ks, hks, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hc, hm⟩ := classify_spec hks
    have hall : mk = scope_backend.ALL_VARIABLES := by
      have := massert_ok hass
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      exact this.resolve_left hge
    exact ⟨hf, fun h' => absurd rfl h', fun _ => hl, fun h' => absurd rfl h', hc,
      fun hk => absurd hall (hm hk)⟩

/-! ### Scope arithmetic -/

theorem scope_join_val {a b z : U64} (h : verified_scope.scope_join a b = ok z) :
    z.val = max a.val b.val := by
  unfold verified_scope.scope_join at h
  split at h
  · rename_i hab; cases Result.ok_injective h; have : b.val ≤ a.val := hab; omega
  · rename_i hab; cases Result.ok_injective h; have : ¬ b.val ≤ a.val := hab; omega

theorem binder_bound_val {d b z : U64} (h : verified_scope.binder_bound d b = ok z) :
    z.val = max d.val (b.val - 1) := by
  unfold verified_scope.binder_bound at h
  split at h
  · rename_i hb
    rw [scope_join_val h, hb]; rfl
  · rename_i hb
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have hbv : b.val ≠ 0 := fun h0 => hb (UScalar.eq_of_val_eq (by rw [h0]; rfl))
    have hov : o.val = b.val - 1 := by
      have h1v : (1#u64 : U64).val = 1 := rfl
      have := UScalar.sub_equiv b 1#u64
      rw [ho] at this
      obtain ⟨_, h2, _⟩ := this
      omega
    rw [scope_join_val h, hov]

theorem let_bound_val {d v b z : U64} (h : verified_scope.let_bound d v b = ok z) :
    z.val = max d.val (max v.val (b.val - 1)) := by
  unfold verified_scope.let_bound at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  rw [scope_join_val h, binder_bound_val hi]

theorem variable_bound_val {i : U32} {z : U64} (h : verified_scope.variable_bound i = ok z) :
    z.val = i.val + 1 := by
  unfold verified_scope.variable_bound at h
  simp only [lift, bind_ok] at h
  have hc : (UScalar.cast .U64 i).val = i.val := by
    change (BitVec.setWidth 64 i.bv).toNat = i.bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le i.bv.isLt (by norm_num))
  have := UScalar.add_equiv (UScalar.cast .U64 i) 1#u64
  rw [h] at this
  rw [this.2.1, hc]
  rfl

/-! ### `Meta::combine` -/

private theorem bne_max {x : U16} (h : (x != core.num.U16.MAX) = true) : x ≠ core.num.U16.MAX := by
  simpa using h

private theorem u16_ne_max_lt {x : U16} (h : x ≠ core.num.U16.MAX) : x.val < 65535 := by
  have hb := x.hBounds
  simp only [UScalarTy.numBits] at hb
  have : x.val ≠ 65535 := fun hv => h (UScalar.eq_of_val_eq (by rw [hv, u16max_val]))
  omega

/-- `Meta::combine` (`scope_backend.rs:83-110`): combining exact metadata of the two children is
exact for the parent, with the body one binder deeper when `binder`. -/
theorem meta_combine_exact {a b : scope_backend.Meta} {binder : Bool} {f : U32}
    {m : scope_backend.Meta} {ra rb R : RawTerm}
    (h : scope_backend.Meta.combine a b binder f = ok m) (ha : MetaExact a ra) (hb : MetaExact b rb)
    (hl : R.looseBound = max ra.looseBound (rb.looseBound - (if binder then 1 else 0)))
    (ho : ∀ i, R.Occurs i ↔ ra.Occurs i ∨ rb.Occurs (i + (if binder then 1 else 0)))
    (hf : f.val = R.freeBound) : MetaExact m R := by
  unfold scope_backend.Meta.combine at h
  obtain ⟨sm, hs, h⟩ := bind_eq_ok h
  cases sm with
  | inl _ =>
    cases binder with
    | true =>
      obtain ⟨i, hi, h⟩ := bind_eq_ok h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨lo, hlo, h⟩ := bind_eq_ok h
      refine meta_new_exact h ?_ (MaskP.all _) hf
      rw [binder_bound_val hlo, ha.loose_ok hi, hb.loose_ok hi1, hl]
      rfl
    | false =>
      obtain ⟨i, hi, h⟩ := bind_eq_ok h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨lo, hlo, h⟩ := bind_eq_ok h
      refine meta_new_exact h ?_ (MaskP.all _) hf
      rw [scope_join_val hlo, ha.loose_ok hi, hb.loose_ok hi1, hl]
      rfl
  | inr m' =>
    cases Result.ok_injective h
    split at hs
    · rename_i hsa
      have hsa' := bne_max hsa
      split at hs
      · rename_i hsb
        have hsb' := bne_max hsb
        simp only [lift, bind_ok] at hs
        have hav := ha.sbound hsa'
        have hbv := hb.sbound hsb'
        have hal := u16_ne_max_lt hsa'
        have hbl := u16_ne_max_lt hsb'
        split at hs
        · rename_i hbin
          subst hbin
          obtain ⟨rm, hrm, hs⟩ := bind_eq_ok hs
          obtain ⟨ks, hks, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
          obtain ⟨hc, hm⟩ := classify_spec hks
          have hsbv : (core.cmp.impls.OrdU16.max a.short_bound
              (core.num.U16.saturating_sub b.short_bound
                (core.convert.num.FromU16Bool.from true))).val = R.looseBound := by
            rw [u16_max_val, u16_sat_sub_val, bool_to_u16_true, hav, hbv, hl]
            rfl
          have hne : core.cmp.impls.OrdU16.max a.short_bound
              (core.num.U16.saturating_sub b.short_bound
                (core.convert.num.FromU16Bool.from true)) ≠ core.num.U16.MAX := fun he => by
            have := congrArg UScalar.val he
            rw [u16_max_val, u16_sat_sub_val, bool_to_u16_true, u16max_val] at this
            omega
          refine ⟨hf, fun _ => hsbv, fun he => absurd he hne, fun _ => ?_, hc,
            fun hk => ⟨hne, hm hk⟩⟩
          exact ((ha.mask hsa').or (under_maskP hrm (hb.mask hsb'))).congr
            (fun i => by rw [ho]; rfl)
        · rename_i hbin
          simp only [Bool.not_eq_true] at hbin
          subst hbin
          obtain ⟨ks, hks, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
          obtain ⟨hc, hm⟩ := classify_spec hks
          have hsbv : (core.cmp.impls.OrdU16.max a.short_bound
              (core.num.U16.saturating_sub b.short_bound
                (core.convert.num.FromU16Bool.from false))).val = R.looseBound := by
            rw [u16_max_val, u16_sat_sub_val, bool_to_u16_false, hav, hbv, hl]
            rfl
          have hne : core.cmp.impls.OrdU16.max a.short_bound
              (core.num.U16.saturating_sub b.short_bound
                (core.convert.num.FromU16Bool.from false)) ≠ core.num.U16.MAX := fun he => by
            have := congrArg UScalar.val he
            rw [u16_max_val, u16_sat_sub_val, bool_to_u16_false, u16max_val] at this
            omega
          refine ⟨hf, fun _ => hsbv, fun he => absurd he hne, fun _ => ?_, hc,
            fun hk => ⟨hne, hm hk⟩⟩
          exact ((ha.mask hsa').or (hb.mask hsb')).congr (fun i => by rw [ho]; rfl)
      · simp at hs
    · simp at hs

end Layered.Terms
