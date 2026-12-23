module

public import LeapRefinement.Terms.Arena
import all Aeneas.Std.Scalar.CheckedOps.Add

/-!
# Raw Term Lifting, Simultaneous Substitution, and `verified_scope_engine` Soundness

Pin-independent and `EndStatement`-independent proofs for:
- De Bruijn loose-index upper bound (`RawTerm.maxBound`), lifting (`RawTerm.shift`), simultaneous
  block substitution (`RawTerm.substBlock`), and single substitution (`RawTerm.substOne`), plus
  their algebraic identities (zero-shift, bound-bypass invariance).
- Exact specifications of `verified_scope.{scope_join, binder_bound, let_bound, variable_bound,
  shifted_index, substitution_index}` and `verified_metadata.shape`.
- Partial-correctness soundness via `partial_induct` of the generic scope engines
  `verified_scope_engine.{shift, block, subst}` against `RawTerm.{shift, substBlock, substOne}`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Error
open Kernel Leap.EndStatement Leap.Refinement.Fixpoint

namespace Leap.Refinement.Terms

/-! ### Pure de Bruijn operations on `RawTerm` -/

/-- Strict upper bound on loose de Bruijn indices in a `RawTerm`:
every free occurrence of `.bound i` satisfies `i < t.maxBound`. -/
def RawTerm.maxBound : RawTerm → Nat
  | .bound i => i + 1
  | .free _ | .sort _ | .const _ _ | .natLit _ | .strLit _ | .byteArrayLit _ => 0
  | .app f a => max f.maxBound a.maxBound
  | .lam t b | .pi t b => max t.maxBound (b.maxBound - 1)
  | .letE t v b => max t.maxBound (max v.maxBound (b.maxBound - 1))
  | .proj _ _ s => s.maxBound

/-- De Bruijn lifting of all loose bound indices `≥ cutoff` by `amount`. -/
def RawTerm.shift (cutoff amount : Nat) : RawTerm → RawTerm
  | .bound i => .bound (if i < cutoff then i else i + amount)
  | .free fv => .free fv
  | .sort l => .sort l
  | .const nm us => .const nm us
  | .app f a => .app (f.shift cutoff amount) (a.shift cutoff amount)
  | .lam t b => .lam (t.shift cutoff amount) (b.shift (cutoff + 1) amount)
  | .pi t b => .pi (t.shift cutoff amount) (b.shift (cutoff + 1) amount)
  | .letE t v b => .letE (t.shift cutoff amount) (v.shift cutoff amount) (b.shift (cutoff + 1) amount)
  | .proj nm idx s => .proj nm idx (s.shift cutoff amount)
  | .natLit n => .natLit n
  | .strLit s => .strLit s
  | .byteArrayLit bs => .byteArrayLit bs

/-- Simultaneous block substitution of `args` (with `args[count - 1 - rel]` replacing index
`depth + rel` for `rel < args.length`, matching `verified_scope::substitution_index`) at binder
depth `depth`, shifting substituted arguments by `depth` and shifting higher indices down by
`args.length`. -/
def RawTerm.substBlock (args : List RawTerm) (depth : Nat) : RawTerm → RawTerm
  | .bound i =>
    if i < depth then .bound i
    else
      let rel := i - depth
      if h : rel < args.length then
        (args[args.length - 1 - rel]'(by omega)).shift 0 depth
      else
        .bound (i - args.length)
  | .free fv => .free fv
  | .sort l => .sort l
  | .const nm us => .const nm us
  | .app f a => .app (f.substBlock args depth) (a.substBlock args depth)
  | .lam t b => .lam (t.substBlock args depth) (b.substBlock args (depth + 1))
  | .pi t b => .pi (t.substBlock args depth) (b.substBlock args (depth + 1))
  | .letE t v b =>
    .letE (t.substBlock args depth) (v.substBlock args depth) (b.substBlock args (depth + 1))
  | .proj nm idx s => .proj nm idx (s.substBlock args depth)
  | .natLit n => .natLit n
  | .strLit s => .strLit s
  | .byteArrayLit bs => .byteArrayLit bs

/-- Single-variable substitution `substOne t val depth = substBlock [val] depth t`. -/
def RawTerm.substOne (t : RawTerm) (val : RawTerm) (depth : Nat) : RawTerm :=
  t.substBlock [val] depth

theorem RawTerm.shift_zero (t : RawTerm) (cutoff : Nat) :
    t.shift cutoff 0 = t := by
  induction t generalizing cutoff with
  | bound i => simp [shift]
  | free _ | sort _ | const _ _ | natLit _ | strLit _ | byteArrayLit _ => rfl
  | app _ _ ihf iha => simp [shift, ihf, iha]
  | lam _ _ iht ihb | pi _ _ iht ihb => simp [shift, iht, ihb]
  | letE _ _ _ iht ihv ihb => simp [shift, iht, ihv, ihb]
  | proj _ _ _ ihs => simp [shift, ihs]

theorem RawTerm.shift_of_maxBound_le {t : RawTerm} {cutoff amount : Nat}
    (hle : t.maxBound ≤ cutoff) :
    t.shift cutoff amount = t := by
  induction t generalizing cutoff with
  | bound i =>
    simp only [maxBound] at hle
    have hlt : i < cutoff := by omega
    simp [shift, hlt]
  | free _ | sort _ | const _ _ | natLit _ | strLit _ | byteArrayLit _ => rfl
  | app _ _ ihf iha =>
    simp only [maxBound, Nat.max_le] at hle
    simp [shift, ihf hle.1, iha hle.2]
  | lam _ _ iht ihb | pi _ _ iht ihb =>
    simp only [maxBound, Nat.max_le] at hle
    simp [shift, iht hle.1, ihb (cutoff := cutoff + 1) (by omega)]
  | letE _ _ _ iht ihv ihb =>
    simp only [maxBound, Nat.max_le] at hle
    simp [shift, iht hle.1, ihv hle.2.1, ihb (cutoff := cutoff + 1) (by omega)]
  | proj _ _ _ ihs =>
    simp only [maxBound] at hle
    simp [shift, ihs hle]

theorem RawTerm.substBlock_of_maxBound_le {t : RawTerm} {args : List RawTerm} {depth : Nat}
    (hle : t.maxBound ≤ depth) :
    t.substBlock args depth = t := by
  induction t generalizing depth with
  | bound i =>
    simp only [maxBound] at hle
    have hlt : i < depth := by omega
    simp [substBlock, hlt]
  | free _ | sort _ | const _ _ | natLit _ | strLit _ | byteArrayLit _ => rfl
  | app _ _ ihf iha =>
    simp only [maxBound, Nat.max_le] at hle
    simp [substBlock, ihf hle.1, iha hle.2]
  | lam _ _ iht ihb | pi _ _ iht ihb =>
    simp only [maxBound, Nat.max_le] at hle
    simp [substBlock, iht hle.1, ihb (depth := depth + 1) (by omega)]
  | letE _ _ _ iht ihv ihb =>
    simp only [maxBound, Nat.max_le] at hle
    simp [substBlock, iht hle.1, ihv hle.2.1, ihb (depth := depth + 1) (by omega)]
  | proj _ _ _ ihs =>
    simp only [maxBound] at hle
    simp [substBlock, ihs hle]

/-! ### Exact specifications of `verified_scope` arithmetic -/

theorem scope_join_spec (a b : U64) :
    ∃ r, verified_scope.scope_join a b = ok r ∧ r.val = max a.val b.val := by
  unfold verified_scope.scope_join
  by_cases h : a >= b
  · have hge : b.val ≤ a.val := h
    refine ⟨a, by simp [h], by omega⟩
  · have hlt : a.val < b.val := by
      have : ¬ b.val ≤ a.val := h
      omega
    refine ⟨b, by simp [h], by omega⟩

theorem binder_bound_spec (domain body : U64) :
    ∃ r, verified_scope.binder_bound domain body = ok r ∧
      r.val = max domain.val (body.val - 1) := by
  unfold verified_scope.binder_bound
  by_cases h0 : body = 0#u64
  · subst h0
    obtain ⟨r, hr, hv⟩ := scope_join_spec domain 0#u64
    refine ⟨r, by simp [hr], by simpa using hv⟩
  · have hpos : 1 ≤ body.val := by
      by_contra hlt
      have hb0 : body.val = 0 := by omega
      exact h0 (UScalar.eq_of_val_eq hb0)
    let bsub := U64.wrapping_sub body 1#u64
    obtain ⟨r, hr, hv⟩ := scope_join_spec domain bsub
    have hsub : bsub.val = body.val - 1 := by
      exact (Models.uscalar_wrapping_sub_val body 1#u64 (by simpa using hpos)).trans (by simp)
    exact ⟨r, by simpa [h0, lift, bind_ok, bsub] using hr, by rw [hv, hsub]⟩

theorem let_bound_spec (domain value body : U64) :
    ∃ r, verified_scope.let_bound domain value body = ok r ∧
      r.val = max domain.val (max value.val (body.val - 1)) := by
  unfold verified_scope.let_bound
  obtain ⟨b1, hb1, hv1⟩ := binder_bound_spec value body
  obtain ⟨r, hr, hv⟩ := scope_join_spec domain b1
  exact ⟨r, by simp [hb1, hr], by rw [hv, hv1]⟩

theorem variable_bound_spec (index : U32) :
    ∃ r, verified_scope.variable_bound index = ok r ∧ r.val = index.val + 1 := by
  unfold verified_scope.variable_bound
  have hcast : (UScalar.cast .U64 index).val = index.val := by
    rw [UScalar.cast_val_eq]
    have h : index.val < 2 ^ 32 := index.hBounds
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  refine ⟨U64.wrapping_add (UScalar.cast .U64 index) 1#u64, by simp only [lift, bind_ok], ?_⟩
  rw [U64.wrapping_add_val_eq, hcast, show (1#u64).val = 1 by simp,
    Nat.mod_eq_of_lt]
  have hi : index.val < 2 ^ 32 := index.hBounds
  rw [UScalar.size_def, UScalarTy.U64_numBits_eq]
  omega

private theorem u32_checked_add_val {x y z : U32} (h : U32.checked_add x y = some z) :
    z.val = x.val + y.val := by
  have hsp := U32.checked_add_bv_spec x y
  rw [h] at hsp
  exact hsp.2.1

theorem shifted_index_spec (index cutoff amount : U32) (val : U32)
    (h : verified_scope.shifted_index index cutoff amount = ok (some val)) :
    val.val = if index.val < cutoff.val then index.val else index.val + amount.val := by
  unfold verified_scope.shifted_index at h
  by_cases hlt : index < cutoff
  · have hltNat : index.val < cutoff.val := hlt
    simp only [hlt, ↓reduceIte] at h
    cases Option.some.inj (Result.ok_injective h)
    simp [hltNat]
  · have hnotlt : ¬ index.val < cutoff.val := hlt
    simp only [hlt, ↓reduceIte] at h
    have hadd := Result.ok_injective h
    simp [hnotlt, u32_checked_add_val hadd]

theorem substitution_index_spec (index depth count : U32) (replace : Bool) (out : U32)
    (h : verified_scope.substitution_index index depth count = ok (replace, out)) :
    (index.val < depth.val → replace = false ∧ out.val = index.val) ∧
    (depth.val ≤ index.val → index.val - depth.val < count.val →
      replace = true ∧ out.val = count.val - 1 - (index.val - depth.val)) ∧
    (depth.val ≤ index.val → count.val ≤ index.val - depth.val →
      replace = false ∧ out.val = index.val - count.val) := by
  unfold verified_scope.substitution_index at h
  by_cases hlt : index < depth
  · have hltNat : index.val < depth.val := hlt
    simp only [hlt, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun hge _ => by omega, fun hge _ => by omega⟩
  · have hge : depth.val ≤ index.val := by
      have : ¬ index.val < depth.val := hlt
      omega
    let rel := U32.wrapping_sub index depth
    have hrelVal : rel.val = index.val - depth.val := Models.uscalar_wrapping_sub_val index depth hge
    simp only [hlt, ↓reduceIte, lift, bind_ok] at h
    change (if rel < count then ok (true, U32.wrapping_sub (U32.wrapping_sub count 1#u32) rel)
      else ok (false, U32.wrapping_sub index count)) = ok (replace, out) at h
    by_cases hrc : rel < count
    · have hrcNat : index.val - depth.val < count.val := by
        have : rel.val < count.val := hrc
        omega
      let cm1 := U32.wrapping_sub count 1#u32
      have hcm1Val : cm1.val = count.val - 1 := by
        have hpos : (1#u32).val ≤ count.val := by
          have : rel.val < count.val := hrc
          simp; omega
        exact (Models.uscalar_wrapping_sub_val count 1#u32 hpos).trans (by simp)
      have hresVal := Models.uscalar_wrapping_sub_val cm1 rel (by omega)
      simp only [hrc, ↓reduceIte] at h
      cases Result.ok_injective h
      refine ⟨fun h1 => by omega, fun _ _ => ⟨rfl, ?_⟩, fun _ h2 => by omega⟩
      change (UScalar.wrapping_sub cm1 rel).val = _
      rw [hresVal, hcm1Val, hrelVal]
    · have hrcNat : count.val ≤ index.val - depth.val := by
        have : ¬ rel.val < count.val := hrc
        omega
      have hresVal := Models.uscalar_wrapping_sub_val index count (by omega)
      simp only [hrc, ↓reduceIte] at h
      cases Result.ok_injective h
      exact ⟨fun h1 => by omega, fun _ h1 => by omega, fun _ _ => ⟨rfl, hresVal⟩⟩

/-! ### Generic `scope_store.Store` contract & `verified_scope_engine` soundness -/

/-- A `Proj` shape names the projection of a term the store denotes; the engine rebuilds projections
only from projections it read. -/
def ShapeFrom {S : Type} (denotes : S → U32 → RawTerm → Prop) (s : S) : scope_store.Shape → Prop
  | .Proj n idx _ => ∃ e ta, denotes s e (.proj n idx ta)
  | _ => True

/-- Abstract soundness contract for a `scope_store.Store S` implementation relative to a decoding
`denotes : S → U32 → RawTerm → Prop` and an invariant `inv : S → Prop` (with `extendsSt` ordering):
1. `bound` returns a valid upper bound on `t.maxBound`.
2. `shape` accurately decomposes the top constructor of `t`.
3. `intern` extends the store, preserves `inv`, and installs the exact rebuilt `RawTerm`.
4. `argument_count` / `argument` read the substitution argument list `args : List RawTerm`.
5. `cached_block` / `save_block` / `cached_subst` / `save_subst` preserve cached results. -/
structure ScopeStoreContract {S : Type} (inst : scope_store.Store S) where
  inv : S → Prop
  extendsSt : S → S → Prop
  denotes : S → U32 → RawTerm → Prop
  argsOf : S → List RawTerm
  ext_refl : ∀ s, extendsSt s s
  ext_trans : ∀ {s₁ s₂ s₃}, extendsSt s₁ s₂ → extendsSt s₂ s₃ → extendsSt s₁ s₃
  denotes_mono : ∀ {s₁ s₂ e t}, extendsSt s₁ s₂ → denotes s₁ e t → denotes s₂ e t
  args_mono : ∀ {s₁ s₂}, extendsSt s₁ s₂ → argsOf s₂ = argsOf s₁
  bound_spec : ∀ {s e t b}, inv s → denotes s e t → inst.bound s e = ok b → t.maxBound ≤ b.val
  shape_spec : ∀ {s e t sh}, inv s → denotes s e t → inst.shape s e = ok sh →
    match sh with
    | .Bound i => t = .bound i.val
    | .Rigid _ => t.maxBound = 0
    | .App a b => ∃ ta tb, t = .app ta tb ∧ denotes s a ta ∧ denotes s b tb
    | .Bind true a b => ∃ ta tb, t = .lam ta tb ∧ denotes s a ta ∧ denotes s b tb
    | .Bind false a b => ∃ ta tb, t = .pi ta tb ∧ denotes s a ta ∧ denotes s b tb
    | .Let a v b => ∃ ta tv tb, t = .letE ta tv tb ∧ denotes s a ta ∧ denotes s v tv ∧ denotes s b tb
    | .Proj n idx a => ∃ ta, t = .proj n idx ta ∧ denotes s a ta
  intern_spec : ∀ {s sh o s'}, inv s → inst.intern s sh = ok (o, s') → ShapeFrom denotes s sh →
    inv s' ∧ extendsSt s s' ∧
    (∀ r, o = some r →
      match sh with
      | .Bound i => denotes s' r (.bound i.val)
      | .Rigid _ => True
      | .App a b => ∀ ta tb, denotes s a ta → denotes s b tb → denotes s' r (.app ta tb)
      | .Bind true a b => ∀ ta tb, denotes s a ta → denotes s b tb → denotes s' r (.lam ta tb)
      | .Bind false a b => ∀ ta tb, denotes s a ta → denotes s b tb → denotes s' r (.pi ta tb)
      | .Let a v b => ∀ ta tv tb, denotes s a ta → denotes s v tv → denotes s b tb → denotes s' r (.letE ta tv tb)
      | .Proj n idx a => ∀ ta, denotes s a ta → denotes s' r (.proj n idx ta))
  argCount_spec : ∀ {s n}, inv s → inst.argument_count s = ok n → n.val = (argsOf s).length
  arg_spec : ∀ {s i val}, inv s → inst.argument s i = ok val →
    ∃ hlt : i.val < (argsOf s).length, denotes s val ((argsOf s)[i.val]'hlt)
  cachedBlock_spec : ∀ {s e d r t}, inv s → denotes s e t →
    inst.cached_block s e d = ok (some r) → denotes s r (t.substBlock (argsOf s) d.val)
  saveBlock_spec : ∀ {s e d r s' t}, inv s → denotes s e t →
    denotes s r (t.substBlock (argsOf s) d.val) →
    inst.save_block s e d r = ok s' → inv s' ∧ extendsSt s s'
  cachedSubst_spec : ∀ {s e v d r te tv}, inv s → denotes s e te → denotes s v tv →
    inst.cached_subst s e v d = ok (some r) → denotes s r (te.substOne tv d.val)
  saveSubst_spec : ∀ {s e v d r s' te tv}, inv s → denotes s e te → denotes s v tv →
    denotes s r (te.substOne tv d.val) →
    inst.save_subst s e v d r = ok s' → inv s' ∧ extendsSt s s'

private theorem u32_checked_add_one {x y : U32} (h : U32.checked_add x 1#u32 = some y) :
    y.val = x.val + 1 :=
  u32_checked_add_val h

private theorem u64_of_u32_val (x : U32) :
    (core.convert.num.FromU64U32.from x).val = x.val := by
  simp only [core.convert.num.FromU64U32.from, UScalar.val]
  have h : x.bv.toNat < 2 ^ 32 := x.hBounds
  simp [BitVec.toNat_setWidth]
  exact Nat.lt_trans h (by decide)

/-- Soundness of `verified_scope_engine.shift` via `partial_induct`:
whenever `shift` returns `ok (o, store')`, it preserves `C.inv` and `C.extendsSt`, and if
`o = some r`, then `r` denotes `t.shift cutoff.val amount.val` in `store'`. -/
theorem scope_engine_shift_sound {S : Type} {inst : scope_store.Store S}
    (C : ScopeStoreContract inst) (amount : U32) :
    ∀ (store : S) (e cutoff : U32) (o : Option U32) (store' : S),
      verified_scope_engine.shift inst store e cutoff amount = ok (o, store') →
      ∀ (t : RawTerm), C.inv store → C.denotes store e t →
        C.inv store' ∧ C.extendsSt store store' ∧
        (∀ r, o = some r → C.denotes store' r (t.shift cutoff.val amount.val)) := by
  partial_induct verified_scope_engine.shift
  intro shift ih store e cutoff o store' hcall t hinv hden
  by_cases ham0 : amount = 0#u32
  · simp only [ham0, ↓reduceIte] at hcall
    cases Result.ok_injective hcall
    refine ⟨hinv, C.ext_refl store, fun r hr => ?_⟩
    cases Option.some.inj hr
    subst ham0
    simpa [RawTerm.shift_zero] using hden
  · simp only [ham0, ↓reduceIte] at hcall
    obtain ⟨b, hb, h1⟩ := bind_eq_ok hcall
    obtain ⟨c64, hc64, h2⟩ := bind_eq_ok h1
    have hc64Val : c64.val = cutoff.val := by
      simp only [lift] at hc64
      cases Result.ok_injective hc64
      exact u64_of_u32_val cutoff
    by_cases hle : b <= c64
    · simp only [hle, ↓reduceIte] at h2
      cases Result.ok_injective h2
      have hmb : t.maxBound ≤ cutoff.val := by
        have h1' := C.bound_spec hinv hden hb
        have hleNat : b.val ≤ c64.val := hle
        omega
      refine ⟨hinv, C.ext_refl store, fun r hr => ?_⟩
      cases Option.some.inj hr
      rw [RawTerm.shift_of_maxBound_le hmb]
      exact hden
    · simp only [hle, ↓reduceIte] at h2
      obtain ⟨sh, hsh, h3⟩ := bind_eq_ok h2
      have hshSpec := C.shape_spec hinv hden hsh
      obtain ⟨sVal, hsVal, h4⟩ := bind_eq_ok h3
      have finishShiftIntern : ∀ (st : S) (rebuilt : scope_store.Shape),
          sVal = Sum.inl (st, rebuilt) → inst.intern st rebuilt = ok (o, store') := by
        intro st rebuilt heq
        rw [heq] at h4
        change (do
          let (o1, store2) ← inst.intern st rebuilt
          match o1 with
          | some _ => ok (o1, store2)
          | none => ok (none, store2)) = ok (o, store') at h4
        obtain ⟨⟨o1, store2⟩, hint, hret⟩ := bind_eq_ok h4
        cases o1 <;> (cases Result.ok_injective hret; exact hint)
      cases sh with
      | Bound i2 =>
        subst hshSpec
        obtain ⟨oSh, hoSh, hsRet⟩ := bind_eq_ok hsVal
        cases oSh with
        | none =>
          cases Result.ok_injective hsRet
          cases Result.ok_injective h4
          exact ⟨hinv, C.ext_refl store, fun _ hr => by cases hr⟩
        | some v =>
          have hint := finishShiftIntern store (.Bound v) (Result.ok_injective hsRet).symm
          have hv := shifted_index_spec i2 cutoff amount v hoSh
          obtain ⟨hinv', hext', hintern⟩ := C.intern_spec hinv hint trivial
          refine ⟨hinv', hext', fun r hr => ?_⟩
          have hrDen := hintern r hr
          simp only [RawTerm.shift]
          rw [← hv]
          exact hrDen
      | Rigid _ =>
        cases Result.ok_injective hsVal
        cases Result.ok_injective h4
        refine ⟨hinv, C.ext_refl store, fun r hr => ?_⟩
        cases Option.some.inj hr
        rw [RawTerm.shift_of_maxBound_le (by omega)]
        exact hden
      | App a b =>
        obtain ⟨ta, tb, rfl, hda, hdb⟩ := hshSpec
        obtain ⟨⟨o1, st1⟩, hca, hs1⟩ := bind_eq_ok hsVal
        obtain ⟨hinv1, hext1, hres1⟩ := ih store a cutoff o1 st1 hca ta hinv hda
        cases o1 with
        | none =>
          cases Result.ok_injective hs1; cases Result.ok_injective h4
          exact ⟨hinv1, hext1, fun _ hr => by cases hr⟩
        | some va =>
          obtain ⟨⟨o2, st2⟩, hcb, hs2⟩ := bind_eq_ok hs1
          obtain ⟨hinv2, hext2, hres2⟩ :=
            ih st1 b cutoff o2 st2 hcb tb hinv1 (C.denotes_mono hext1 hdb)
          cases o2 with
          | none =>
            cases Result.ok_injective hs2; cases Result.ok_injective h4
            exact ⟨hinv2, C.ext_trans hext1 hext2, fun _ hr => by cases hr⟩
          | some vb =>
            have hint := finishShiftIntern st2 (.App va vb) (Result.ok_injective hs2).symm
            obtain ⟨hinv3, hext3, hintern⟩ := C.intern_spec hinv2 hint trivial
            refine ⟨hinv3, C.ext_trans (C.ext_trans hext1 hext2) hext3, fun r hr => ?_⟩
            exact hintern r hr _ _ (C.denotes_mono hext2 (hres1 va rfl)) (hres2 vb rfl)
      | Bind k a b =>
        obtain ⟨oc, hoc, hs0⟩ := bind_eq_ok hsVal
        have hocEq : oc = U32.checked_add cutoff 1#u32 := by simp [lift] at hoc; exact hoc.symm
        subst hocEq
        cases hc1 : U32.checked_add cutoff 1#u32 with
        | none =>
          rw [hc1] at hs0; cases Result.ok_injective hs0; cases Result.ok_injective h4
          exact ⟨hinv, C.ext_refl store, fun _ hr => by cases hr⟩
        | some c1 =>
          rw [hc1] at hs0
          have hc1Val := u32_checked_add_one hc1
          cases k with
          | true =>
            obtain ⟨ta, tb, rfl, hda, hdb⟩ := hshSpec
            obtain ⟨⟨o1, st1⟩, hca, hs1⟩ := bind_eq_ok hs0
            obtain ⟨hinv1, hext1, hres1⟩ := ih store a cutoff o1 st1 hca ta hinv hda
            cases o1 with
            | none =>
              cases Result.ok_injective hs1; cases Result.ok_injective h4
              exact ⟨hinv1, hext1, fun _ hr => by cases hr⟩
            | some va =>
              obtain ⟨⟨o2, st2⟩, hcb, hs2⟩ := bind_eq_ok hs1
              obtain ⟨hinv2, hext2, hres2⟩ :=
                ih st1 b c1 o2 st2 hcb tb hinv1 (C.denotes_mono hext1 hdb)
              cases o2 with
              | none =>
                cases Result.ok_injective hs2; cases Result.ok_injective h4
                exact ⟨hinv2, C.ext_trans hext1 hext2, fun _ hr => by cases hr⟩
              | some vb =>
                have hint := finishShiftIntern st2 (.Bind true va vb) (Result.ok_injective hs2).symm
                obtain ⟨hinv3, hext3, hintern⟩ := C.intern_spec hinv2 hint trivial
                refine ⟨hinv3, C.ext_trans (C.ext_trans hext1 hext2) hext3, fun r hr => ?_⟩
                rw [RawTerm.shift, ← hc1Val]
                exact hintern r hr _ _ (C.denotes_mono hext2 (hres1 va rfl)) (hres2 vb rfl)
          | false =>
            obtain ⟨ta, tb, rfl, hda, hdb⟩ := hshSpec
            obtain ⟨⟨o1, st1⟩, hca, hs1⟩ := bind_eq_ok hs0
            obtain ⟨hinv1, hext1, hres1⟩ := ih store a cutoff o1 st1 hca ta hinv hda
            cases o1 with
            | none =>
              cases Result.ok_injective hs1; cases Result.ok_injective h4
              exact ⟨hinv1, hext1, fun _ hr => by cases hr⟩
            | some va =>
              obtain ⟨⟨o2, st2⟩, hcb, hs2⟩ := bind_eq_ok hs1
              obtain ⟨hinv2, hext2, hres2⟩ :=
                ih st1 b c1 o2 st2 hcb tb hinv1 (C.denotes_mono hext1 hdb)
              cases o2 with
              | none =>
                cases Result.ok_injective hs2; cases Result.ok_injective h4
                exact ⟨hinv2, C.ext_trans hext1 hext2, fun _ hr => by cases hr⟩
              | some vb =>
                have hint := finishShiftIntern st2 (.Bind false va vb) (Result.ok_injective hs2).symm
                obtain ⟨hinv3, hext3, hintern⟩ := C.intern_spec hinv2 hint trivial
                refine ⟨hinv3, C.ext_trans (C.ext_trans hext1 hext2) hext3, fun r hr => ?_⟩
                rw [RawTerm.shift, ← hc1Val]
                exact hintern r hr _ _ (C.denotes_mono hext2 (hres1 va rfl)) (hres2 vb rfl)
      | Let a v b =>
        obtain ⟨ta, tv, tb, rfl, hda, hdv, hdb⟩ := hshSpec
        obtain ⟨oc, hoc, hs0⟩ := bind_eq_ok hsVal
        have hocEq : oc = U32.checked_add cutoff 1#u32 := by simp [lift] at hoc; exact hoc.symm
        subst hocEq
        cases hc1 : U32.checked_add cutoff 1#u32 with
        | none =>
          rw [hc1] at hs0; cases Result.ok_injective hs0; cases Result.ok_injective h4
          exact ⟨hinv, C.ext_refl store, fun _ hr => by cases hr⟩
        | some c1 =>
          rw [hc1] at hs0
          have hc1Val := u32_checked_add_one hc1
          obtain ⟨⟨o1, st1⟩, hca, hs1⟩ := bind_eq_ok hs0
          obtain ⟨hinv1, hext1, hres1⟩ := ih store a cutoff o1 st1 hca ta hinv hda
          cases o1 with
          | none =>
            cases Result.ok_injective hs1; cases Result.ok_injective h4
            exact ⟨hinv1, hext1, fun _ hr => by cases hr⟩
          | some va =>
            obtain ⟨⟨o2, st2⟩, hcv, hs2⟩ := bind_eq_ok hs1
            obtain ⟨hinv2, hext2, hres2⟩ :=
              ih st1 v cutoff o2 st2 hcv tv hinv1 (C.denotes_mono hext1 hdv)
            cases o2 with
            | none =>
              cases Result.ok_injective hs2; cases Result.ok_injective h4
              exact ⟨hinv2, C.ext_trans hext1 hext2, fun _ hr => by cases hr⟩
            | some vv =>
              obtain ⟨⟨o3, st3⟩, hcb, hs3⟩ := bind_eq_ok hs2
              obtain ⟨hinv3, hext3, hres3⟩ :=
                ih st2 b c1 o3 st3 hcb tb hinv2 (C.denotes_mono (C.ext_trans hext1 hext2) hdb)
              cases o3 with
              | none =>
                cases Result.ok_injective hs3; cases Result.ok_injective h4
                exact ⟨hinv3, C.ext_trans (C.ext_trans hext1 hext2) hext3, fun _ hr => by cases hr⟩
              | some vb =>
                have hint := finishShiftIntern st3 (.Let va vv vb) (Result.ok_injective hs3).symm
                obtain ⟨hinv4, hext4, hintern⟩ := C.intern_spec hinv3 hint trivial
                refine ⟨hinv4, C.ext_trans (C.ext_trans (C.ext_trans hext1 hext2) hext3) hext4, fun r hr => ?_⟩
                rw [RawTerm.shift, ← hc1Val]
                exact hintern r hr _ _ _
                  (C.denotes_mono (C.ext_trans hext2 hext3) (hres1 va rfl))
                  (C.denotes_mono hext3 (hres2 vv rfl))
                  (hres3 vb rfl)
      | Proj n idx a =>
        obtain ⟨ta, rfl, hda⟩ := hshSpec
        obtain ⟨⟨o1, st1⟩, hca, hs1⟩ := bind_eq_ok hsVal
        obtain ⟨hinv1, hext1, hres1⟩ := ih store a cutoff o1 st1 hca ta hinv hda
        cases o1 with
        | none =>
          cases Result.ok_injective hs1; cases Result.ok_injective h4
          exact ⟨hinv1, hext1, fun _ hr => by cases hr⟩
        | some va =>
          have hint := finishShiftIntern st1 (.Proj n idx va) (Result.ok_injective hs1).symm
          obtain ⟨hinv2, hext2, hintern⟩ := C.intern_spec hinv1 hint ⟨e, ta, C.denotes_mono hext1 hden⟩
          refine ⟨hinv2, C.ext_trans hext1 hext2, fun r hr => ?_⟩
          exact hintern r hr _ (hres1 va rfl)

/-- Soundness of `verified_scope_engine.block` (simultaneous block substitution) via
`partial_induct`: whenever `block` returns `ok (o, store')`, it preserves `C.inv` and
`C.extendsSt`, and if `o = some r`, then `r` denotes `t.substBlock (C.argsOf store) depth.val`. -/
theorem scope_engine_block_sound {S : Type} {inst : scope_store.Store S}
    (C : ScopeStoreContract inst) :
    ∀ (store : S) (e depth : U32) (o : Option U32) (store' : S),
      verified_scope_engine.block inst store e depth = ok (o, store') →
      ∀ t, C.inv store → C.denotes store e t →
        C.inv store' ∧ C.extendsSt store store' ∧
        (∀ r, o = some r → C.denotes store' r (t.substBlock (C.argsOf store) depth.val)) := by
  partial_induct verified_scope_engine.block
  intro blk ih store e depth o store' hcall t hinv hden
  obtain ⟨b, hb, h1⟩ := bind_eq_ok hcall
  obtain ⟨d64, hd64, h2⟩ := bind_eq_ok h1
  have hd64Val : d64.val = depth.val := by
    simp only [lift] at hd64; cases Result.ok_injective hd64; exact u64_of_u32_val depth
  by_cases hle : b <= d64
  · simp only [hle, ↓reduceIte] at h2
    cases Result.ok_injective h2
    have hmb : t.maxBound ≤ depth.val := by
      have h1' := C.bound_spec hinv hden hb
      have hleNat : b.val ≤ d64.val := hle
      omega
    refine ⟨hinv, C.ext_refl store, fun r hr => ?_⟩
    cases Option.some.inj hr
    rw [RawTerm.substBlock_of_maxBound_le hmb]
    exact hden
  · simp only [hle, ↓reduceIte] at h2
    obtain ⟨oc, hoc, h3⟩ := bind_eq_ok h2
    cases oc with
    | some rc =>
      cases Result.ok_injective h3
      refine ⟨hinv, C.ext_refl store, fun r hr => ?_⟩
      cases Option.some.inj hr
      exact C.cachedBlock_spec hinv hden hoc
    | none =>
      obtain ⟨sh, hsh, h4⟩ := bind_eq_ok h3
      have hshSpec := C.shape_spec hinv hden hsh
      obtain ⟨sVal, hsVal, h5⟩ := bind_eq_ok h4
      have finishIntern : ∀ (st1 : S) (rebuilt : scope_store.Shape),
          sVal = Sum.inl (st1, rebuilt) →
          C.inv st1 → ShapeFrom C.denotes st1 rebuilt → C.extendsSt store st1 →
          (∀ r o1 st2, inst.intern st1 rebuilt = ok (o1, st2) → o1 = some r →
            C.denotes st2 r (t.substBlock (C.argsOf store) depth.val)) →
          C.inv store' ∧ C.extendsSt store store' ∧
          (∀ r, o = some r → C.denotes store' r (t.substBlock (C.argsOf store) depth.val)) := by
        intro st1 rebuilt hsEq hinv1 hprov hext1 hres
        rw [hsEq] at h5
        obtain ⟨⟨o1, st2⟩, hint, h6⟩ := bind_eq_ok h5
        obtain ⟨hinv2, hext2, _⟩ := C.intern_spec hinv1 hint hprov
        cases o1 with
        | none =>
          cases Result.ok_injective h6
          exact ⟨hinv2, C.ext_trans hext1 hext2, fun _ hr => by cases hr⟩
        | some r =>
          obtain ⟨st3, hsave, hret⟩ := bind_eq_ok h6
          cases Result.ok_injective hret
          have hrDen := hres r (some r) st2 hint rfl
          have hext12 := C.ext_trans hext1 hext2
          have hargs12 := C.args_mono hext12
          obtain ⟨hinv3, hext3⟩ :=
            C.saveBlock_spec hinv2 (C.denotes_mono hext12 hden) (by rw [hargs12]; exact hrDen) hsave
          refine ⟨hinv3, C.ext_trans hext12 hext3, fun r' hr' => ?_⟩
          cases Option.some.inj hr'
          exact C.denotes_mono hext3 hrDen
      cases sh with
      | Bound i2 =>
        subst hshSpec
        obtain ⟨cnt, hcnt, hs1⟩ := bind_eq_ok hsVal
        have hcntVal := C.argCount_spec hinv hcnt
        obtain ⟨u32max, hu32max, hs2⟩ := bind_eq_ok hs1
        have hu32maxVal : u32max.val = U32.max := by
          simp only [lift] at hu32max; cases Result.ok_injective hu32max
          rw [UScalar.cast_val_eq]
          have h1' : core.num.U32.MAX.val < 2 ^ UScalarTy.Usize.numBits := by
            have := core.num.U32.MAX.hBounds
            rcases System.Platform.numBits_eq with h | h <;>
              simp [UScalarTy.numBits, h] at this ⊢ <;> omega
          rw [Nat.mod_eq_of_lt h1']
          simp [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
        by_cases hgt : cnt > u32max
        · simp only [hgt, ↓reduceIte] at hs2
          cases Result.ok_injective hs2; cases Result.ok_injective h5
          exact ⟨hinv, C.ext_refl store, fun _ hr => by cases hr⟩
        · simp only [hgt, ↓reduceIte] at hs2
          have hcntLe : cnt.val ≤ U32.max := by
            have : ¬ u32max.val < cnt.val := hgt
            omega
          obtain ⟨cnt32, hcnt32, hs3⟩ := bind_eq_ok hs2
          have hcnt32Val : cnt32.val = (C.argsOf store).length := by
            simp only [lift] at hcnt32; cases Result.ok_injective hcnt32
            rw [UScalar.cast_val_eq]
            have hlt : cnt.val < 2 ^ 32 := by simp [U32.max, U32.numBits] at hcntLe; omega
            rw [Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using hlt), hcntVal]
          obtain ⟨⟨repl, idx⟩, hsub, hs4⟩ := bind_eq_ok hs3
          have ⟨hcase1, hcase2, hcase3⟩ := substitution_index_spec i2 depth cnt32 repl idx hsub
          by_cases hrepl : repl = true
          · simp only [hrepl] at hs4
            obtain ⟨idxU, hidxU, hs5⟩ := bind_eq_ok hs4
            have hidxUVal : idxU.val = idx.val := by
              simp only [lift] at hidxU; cases Result.ok_injective hidxU
              rw [UScalar.cast_val_eq]
              have h := idx.hBounds
              have hlt : idx.val < 2 ^ UScalarTy.Usize.numBits := by
                rcases System.Platform.numBits_eq with hb | hb <;>
                  simp [UScalarTy.numBits, hb] at h ⊢ <;> omega
              exact Nat.mod_eq_of_lt hlt
            obtain ⟨valNode, harg, hs6⟩ := bind_eq_ok hs5
            obtain ⟨hltArg, hvalDen⟩ := C.arg_spec hinv harg
            obtain ⟨⟨res, st1⟩, hshift, hs7⟩ := bind_eq_ok hs6
            cases Result.ok_injective hs7; cases Result.ok_injective h5
            obtain ⟨hinv1, hext1, hshRes⟩ :=
              scope_engine_shift_sound C depth store valNode 0#u32 o store' hshift _ hinv hvalDen
            have hgeDepth : depth.val ≤ i2.val := by
              by_contra hlt'
              have := (hcase1 (by omega)).1
              rw [hrepl] at this; cases this
            have hltCnt : i2.val - depth.val < (C.argsOf store).length := by
              by_contra hge'
              have := (hcase3 hgeDepth (by omega)).1
              rw [hrepl] at this; cases this
            have hidxEq : idxU.val = (C.argsOf store).length - 1 - (i2.val - depth.val) := by
              rw [hidxUVal, (hcase2 hgeDepth (by omega)).2, hcnt32Val]
            refine ⟨hinv1, hext1, fun r hr => ?_⟩
            have hrDen := hshRes r hr
            simp only [RawTerm.substBlock, show ¬ i2.val < depth.val by omega, ↓reduceIte, hltCnt, ↓reduceDIte]
            simpa [hidxEq] using hrDen
          · simp only [hrepl] at hs4
            cases Result.ok_injective hs4
            refine finishIntern store (.Bound idx) rfl hinv trivial (C.ext_refl store) ?_
            intro r o1 st2 hint ho1
            obtain ⟨_, _, hintern⟩ := C.intern_spec hinv hint trivial
            have hrDen := hintern r ho1
            by_cases hltD : i2.val < depth.val
            · have hidxEq := (hcase1 hltD).2
              simp only [RawTerm.substBlock, hltD, ↓reduceIte]
              simpa [hidxEq] using hrDen
            · have hgeD : depth.val ≤ i2.val := by omega
              have hgeC : (C.argsOf store).length ≤ i2.val - depth.val := by
                by_contra hltC
                have := (hcase2 hgeD (by omega)).1
                exact hrepl this
              have hidxEq := (hcase3 hgeD (by omega)).2
              have hnotLt : ¬ i2.val - depth.val < (C.argsOf store).length := by omega
              simp only [RawTerm.substBlock, hltD, ↓reduceIte, hnotLt, ↓reduceDIte]
              rw [← hcnt32Val, ← hidxEq]
              exact hrDen
      | Rigid _ =>
        cases Result.ok_injective hsVal; cases Result.ok_injective h5
        refine ⟨hinv, C.ext_refl store, fun r hr => ?_⟩
        cases Option.some.inj hr
        rw [RawTerm.substBlock_of_maxBound_le (by omega)]
        exact hden
      | App a b =>
        obtain ⟨ta, tb, rfl, hda, hdb⟩ := hshSpec
        obtain ⟨⟨o1, st1⟩, hca, hs1⟩ := bind_eq_ok hsVal
        obtain ⟨hinv1, hext1, hres1⟩ := ih store a depth o1 st1 hca ta hinv hda
        cases o1 with
        | none =>
          cases Result.ok_injective hs1; cases Result.ok_injective h5
          exact ⟨hinv1, hext1, fun _ hr => by cases hr⟩
        | some va =>
          obtain ⟨⟨o2, st2⟩, hcb, hs2⟩ := bind_eq_ok hs1
          obtain ⟨hinv2, hext2, hres2⟩ :=
            ih st1 b depth o2 st2 hcb tb hinv1 (C.denotes_mono hext1 hdb)
          cases o2 with
          | none =>
            cases Result.ok_injective hs2; cases Result.ok_injective h5
            exact ⟨hinv2, C.ext_trans hext1 hext2, fun _ hr => by cases hr⟩
          | some vb =>
            cases Result.ok_injective hs2
            refine finishIntern st2 (.App va vb) rfl hinv2 trivial (C.ext_trans hext1 hext2) ?_
            intro r o1 st3 hint ho1
            obtain ⟨_, _, hintern⟩ := C.intern_spec hinv2 hint trivial
            have hargs1 := C.args_mono hext1
            have hbDen := hres2 vb rfl
            rw [hargs1] at hbDen
            exact hintern r ho1 _ _ (C.denotes_mono hext2 (hres1 va rfl)) hbDen
      | Bind k a b =>
        obtain ⟨oc1, hoc1, hs0⟩ := bind_eq_ok hsVal
        have hocEq : oc1 = U32.checked_add depth 1#u32 := by simp [lift] at hoc1; exact hoc1.symm
        subst hocEq
        cases hd1 : U32.checked_add depth 1#u32 with
        | none =>
          rw [hd1] at hs0; cases Result.ok_injective hs0; cases Result.ok_injective h5
          exact ⟨hinv, C.ext_refl store, fun _ hr => by cases hr⟩
        | some d1 =>
          rw [hd1] at hs0
          have hd1Val := u32_checked_add_one hd1
          cases k with
          | true =>
            obtain ⟨ta, tb, rfl, hda, hdb⟩ := hshSpec
            obtain ⟨⟨o1, st1⟩, hca, hs1⟩ := bind_eq_ok hs0
            obtain ⟨hinv1, hext1, hres1⟩ := ih store a depth o1 st1 hca ta hinv hda
            cases o1 with
            | none =>
              cases Result.ok_injective hs1; cases Result.ok_injective h5
              exact ⟨hinv1, hext1, fun _ hr => by cases hr⟩
            | some va =>
              obtain ⟨⟨o2, st2⟩, hcb, hs2⟩ := bind_eq_ok hs1
              obtain ⟨hinv2, hext2, hres2⟩ :=
                ih st1 b d1 o2 st2 hcb tb hinv1 (C.denotes_mono hext1 hdb)
              cases o2 with
              | none =>
                cases Result.ok_injective hs2; cases Result.ok_injective h5
                exact ⟨hinv2, C.ext_trans hext1 hext2, fun _ hr => by cases hr⟩
              | some vb =>
                cases Result.ok_injective hs2
                refine finishIntern st2 (.Bind true va vb) rfl hinv2 trivial (C.ext_trans hext1 hext2) ?_
                intro r o1 st3 hint ho1
                obtain ⟨_, _, hintern⟩ := C.intern_spec hinv2 hint trivial
                have hbDen := hres2 vb rfl
                rw [C.args_mono hext1, hd1Val] at hbDen
                exact hintern r ho1 _ _ (C.denotes_mono hext2 (hres1 va rfl)) hbDen
          | false =>
            obtain ⟨ta, tb, rfl, hda, hdb⟩ := hshSpec
            obtain ⟨⟨o1, st1⟩, hca, hs1⟩ := bind_eq_ok hs0
            obtain ⟨hinv1, hext1, hres1⟩ := ih store a depth o1 st1 hca ta hinv hda
            cases o1 with
            | none =>
              cases Result.ok_injective hs1; cases Result.ok_injective h5
              exact ⟨hinv1, hext1, fun _ hr => by cases hr⟩
            | some va =>
              obtain ⟨⟨o2, st2⟩, hcb, hs2⟩ := bind_eq_ok hs1
              obtain ⟨hinv2, hext2, hres2⟩ :=
                ih st1 b d1 o2 st2 hcb tb hinv1 (C.denotes_mono hext1 hdb)
              cases o2 with
              | none =>
                cases Result.ok_injective hs2; cases Result.ok_injective h5
                exact ⟨hinv2, C.ext_trans hext1 hext2, fun _ hr => by cases hr⟩
              | some vb =>
                cases Result.ok_injective hs2
                refine finishIntern st2 (.Bind false va vb) rfl hinv2 trivial (C.ext_trans hext1 hext2) ?_
                intro r o1 st3 hint ho1
                obtain ⟨_, _, hintern⟩ := C.intern_spec hinv2 hint trivial
                have hbDen := hres2 vb rfl
                rw [C.args_mono hext1, hd1Val] at hbDen
                exact hintern r ho1 _ _ (C.denotes_mono hext2 (hres1 va rfl)) hbDen
      | Let a v b =>
        obtain ⟨ta, tv, tb, rfl, hda, hdv, hdb⟩ := hshSpec
        obtain ⟨oc1, hoc1, hs0⟩ := bind_eq_ok hsVal
        have hocEq : oc1 = U32.checked_add depth 1#u32 := by simp [lift] at hoc1; exact hoc1.symm
        subst hocEq
        cases hd1 : U32.checked_add depth 1#u32 with
        | none =>
          rw [hd1] at hs0; cases Result.ok_injective hs0; cases Result.ok_injective h5
          exact ⟨hinv, C.ext_refl store, fun _ hr => by cases hr⟩
        | some d1 =>
          rw [hd1] at hs0
          have hd1Val := u32_checked_add_one hd1
          obtain ⟨⟨o1, st1⟩, hca, hs1⟩ := bind_eq_ok hs0
          obtain ⟨hinv1, hext1, hres1⟩ := ih store a depth o1 st1 hca ta hinv hda
          cases o1 with
          | none =>
            cases Result.ok_injective hs1; cases Result.ok_injective h5
            exact ⟨hinv1, hext1, fun _ hr => by cases hr⟩
          | some va =>
            obtain ⟨⟨o2, st2⟩, hcv, hs2⟩ := bind_eq_ok hs1
            obtain ⟨hinv2, hext2, hres2⟩ :=
              ih st1 v depth o2 st2 hcv tv hinv1 (C.denotes_mono hext1 hdv)
            cases o2 with
            | none =>
              cases Result.ok_injective hs2; cases Result.ok_injective h5
              exact ⟨hinv2, C.ext_trans hext1 hext2, fun _ hr => by cases hr⟩
            | some vv =>
              obtain ⟨⟨o3, st3⟩, hcb, hs3⟩ := bind_eq_ok hs2
              obtain ⟨hinv3, hext3, hres3⟩ :=
                ih st2 b d1 o3 st3 hcb tb hinv2 (C.denotes_mono (C.ext_trans hext1 hext2) hdb)
              cases o3 with
              | none =>
                cases Result.ok_injective hs3; cases Result.ok_injective h5
                exact ⟨hinv3, C.ext_trans (C.ext_trans hext1 hext2) hext3, fun _ hr => by cases hr⟩
              | some vb =>
                cases Result.ok_injective hs3
                refine finishIntern st3 (.Let va vv vb) rfl hinv3 trivial
                  (C.ext_trans (C.ext_trans hext1 hext2) hext3) ?_
                intro r o1 st4 hint ho1
                obtain ⟨_, _, hintern⟩ := C.intern_spec hinv3 hint trivial
                have hvDen := hres2 vv rfl
                rw [C.args_mono hext1] at hvDen
                have hbDen := hres3 vb rfl
                rw [C.args_mono (C.ext_trans hext1 hext2), hd1Val] at hbDen
                exact hintern r ho1 _ _ _
                  (C.denotes_mono (C.ext_trans hext2 hext3) (hres1 va rfl))
                  (C.denotes_mono hext3 hvDen)
                  hbDen
      | Proj n idx a =>
        obtain ⟨ta, rfl, hda⟩ := hshSpec
        obtain ⟨⟨o1, st1⟩, hca, hs1⟩ := bind_eq_ok hsVal
        obtain ⟨hinv1, hext1, hres1⟩ := ih store a depth o1 st1 hca ta hinv hda
        cases o1 with
        | none =>
          cases Result.ok_injective hs1; cases Result.ok_injective h5
          exact ⟨hinv1, hext1, fun _ hr => by cases hr⟩
        | some va =>
          cases Result.ok_injective hs1
          refine finishIntern st1 (.Proj n idx va) rfl hinv1 ⟨e, ta, C.denotes_mono hext1 hden⟩ hext1 ?_
          intro r o1 st2 hint ho1
          obtain ⟨_, _, hintern⟩ := C.intern_spec hinv1 hint ⟨e, ta, C.denotes_mono hext1 hden⟩
          exact hintern r ho1 _ (hres1 va rfl)

/-- Soundness of `verified_scope_engine.subst` (single-variable substitution) via `partial_induct`. -/
theorem scope_engine_subst_sound {S : Type} {inst : scope_store.Store S}
    (C : ScopeStoreContract inst) (value : U32) :
    ∀ (store : S) (e depth : U32) (o : Option U32) (store' : S),
      verified_scope_engine.subst inst store e value depth = ok (o, store') →
      ∀ (te tv : RawTerm), C.inv store → C.denotes store e te → C.denotes store value tv →
        C.inv store' ∧ C.extendsSt store store' ∧
        (∀ r, o = some r → C.denotes store' r (te.substOne tv depth.val)) := by
  partial_induct verified_scope_engine.subst
  intro sub ih store e depth o store' hcall te tv hinv hde hdv
  obtain ⟨b, hb, h1⟩ := bind_eq_ok hcall
  obtain ⟨d64, hd64, h2⟩ := bind_eq_ok h1
  have hd64Val : d64.val = depth.val := by
    simp only [lift] at hd64; cases Result.ok_injective hd64; exact u64_of_u32_val depth
  by_cases hle : b <= d64
  · simp only [hle, ↓reduceIte] at h2
    cases Result.ok_injective h2
    have hmb : te.maxBound ≤ depth.val := by
      have h1' := C.bound_spec hinv hde hb
      have hleNat : b.val ≤ d64.val := hle
      omega
    refine ⟨hinv, C.ext_refl store, fun r hr => ?_⟩
    cases Option.some.inj hr
    simp only [RawTerm.substOne, RawTerm.substBlock_of_maxBound_le hmb]
    exact hde
  · simp only [hle, ↓reduceIte] at h2
    obtain ⟨oc, hoc, h3⟩ := bind_eq_ok h2
    cases oc with
    | some rc =>
      cases Result.ok_injective h3
      refine ⟨hinv, C.ext_refl store, fun r hr => ?_⟩
      cases Option.some.inj hr
      exact C.cachedSubst_spec hinv hde hdv hoc
    | none =>
      obtain ⟨sh, hsh, h4⟩ := bind_eq_ok h3
      have hshSpec := C.shape_spec hinv hde hsh
      obtain ⟨sVal, hsVal, h5⟩ := bind_eq_ok h4
      have finishIntern : ∀ (st1 : S) (rebuilt : scope_store.Shape),
          sVal = Sum.inl (st1, rebuilt) →
          C.inv st1 → ShapeFrom C.denotes st1 rebuilt → C.extendsSt store st1 →
          (∀ r o1 st2, inst.intern st1 rebuilt = ok (o1, st2) → o1 = some r →
            C.denotes st2 r (te.substOne tv depth.val)) →
          C.inv store' ∧ C.extendsSt store store' ∧
          (∀ r, o = some r → C.denotes store' r (te.substOne tv depth.val)) := by
        intro st1 rebuilt hsEq hinv1 hprov hext1 hres
        rw [hsEq] at h5
        obtain ⟨⟨o1, st2⟩, hint, h6⟩ := bind_eq_ok h5
        obtain ⟨hinv2, hext2, _⟩ := C.intern_spec hinv1 hint hprov
        cases o1 with
        | none =>
          cases Result.ok_injective h6
          exact ⟨hinv2, C.ext_trans hext1 hext2, fun _ hr => by cases hr⟩
        | some r =>
          obtain ⟨st3, hsave, hret⟩ := bind_eq_ok h6
          cases Result.ok_injective hret
          have hrDen := hres r (some r) st2 hint rfl
          have hext12 := C.ext_trans hext1 hext2
          obtain ⟨hinv3, hext3⟩ :=
            C.saveSubst_spec hinv2 (C.denotes_mono hext12 hde) (C.denotes_mono hext12 hdv) hrDen hsave
          refine ⟨hinv3, C.ext_trans hext12 hext3, fun r' hr' => ?_⟩
          cases Option.some.inj hr'
          exact C.denotes_mono hext3 hrDen
      cases sh with
      | Bound i2 =>
        subst hshSpec
        obtain ⟨⟨repl, idx⟩, hsub, hs1⟩ := bind_eq_ok hsVal
        have ⟨hcase1, hcase2, hcase3⟩ := substitution_index_spec i2 depth 1#u32 repl idx hsub
        have h1val : (1#u32 : U32).val = 1 := rfl
        rw [h1val] at hcase2 hcase3
        by_cases hrepl : repl = true
        · simp only [hrepl] at hs1
          obtain ⟨⟨res, st1⟩, hshift, hs2⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs2; cases Result.ok_injective h5
          obtain ⟨hinv1, hext1, hshRes⟩ :=
            scope_engine_shift_sound C depth store value 0#u32 o store' hshift tv hinv hdv
          have hgeD : depth.val ≤ i2.val := by
            by_contra hlt'; have := (hcase1 (by omega)).1; rw [hrepl] at this; cases this
          have hlt1 : i2.val - depth.val < 1 := by
            by_contra hge'; have := (hcase3 hgeD (by omega)).1; rw [hrepl] at this; cases this
          refine ⟨hinv1, hext1, fun r hr => ?_⟩
          simp only [RawTerm.substOne, RawTerm.substBlock, show ¬ i2.val < depth.val by omega,
            ↓reduceIte, List.length_singleton, hlt1, ↓reduceDIte]
          simpa using hshRes r hr
        · simp only [hrepl] at hs1
          cases Result.ok_injective hs1
          refine finishIntern store (.Bound idx) rfl hinv trivial (C.ext_refl store) ?_
          intro r o1 st2 hint ho1
          obtain ⟨_, _, hintern⟩ := C.intern_spec hinv hint trivial
          have hrDen := hintern r ho1
          by_cases hltD : i2.val < depth.val
          · have hidxEq := (hcase1 hltD).2
            simp only [RawTerm.substOne, RawTerm.substBlock, hltD, ↓reduceIte]
            simpa [hidxEq] using hrDen
          · have hgeD : depth.val ≤ i2.val := by omega
            have hge1 : 1 ≤ i2.val - depth.val := by
              by_contra hlt1; exact hrepl (hcase2 hgeD (by omega)).1
            have hidxEq := (hcase3 hgeD (by omega)).2
            have hnotLt : ¬ i2.val - depth.val < 1 := by omega
            simp only [RawTerm.substOne, RawTerm.substBlock, hltD, ↓reduceIte,
              List.length_singleton, hnotLt, ↓reduceDIte]
            simpa [hidxEq] using hrDen
      | Rigid _ =>
        cases Result.ok_injective hsVal; cases Result.ok_injective h5
        refine ⟨hinv, C.ext_refl store, fun r hr => ?_⟩
        cases Option.some.inj hr
        rw [RawTerm.substOne, RawTerm.substBlock_of_maxBound_le (by omega)]
        exact hde
      | App a b =>
        obtain ⟨ta, tb, rfl, hda, hdb⟩ := hshSpec
        obtain ⟨⟨o1, st1⟩, hca, hs1⟩ := bind_eq_ok hsVal
        obtain ⟨hinv1, hext1, hres1⟩ := ih store a depth o1 st1 hca ta tv hinv hda hdv
        cases o1 with
        | none =>
          cases Result.ok_injective hs1; cases Result.ok_injective h5
          exact ⟨hinv1, hext1, fun _ hr => by cases hr⟩
        | some va =>
          obtain ⟨⟨o2, st2⟩, hcb, hs2⟩ := bind_eq_ok hs1
          obtain ⟨hinv2, hext2, hres2⟩ :=
            ih st1 b depth o2 st2 hcb tb tv hinv1 (C.denotes_mono hext1 hdb) (C.denotes_mono hext1 hdv)
          cases o2 with
          | none =>
            cases Result.ok_injective hs2; cases Result.ok_injective h5
            exact ⟨hinv2, C.ext_trans hext1 hext2, fun _ hr => by cases hr⟩
          | some vb =>
            cases Result.ok_injective hs2
            refine finishIntern st2 (.App va vb) rfl hinv2 trivial (C.ext_trans hext1 hext2) ?_
            intro r o1 st3 hint ho1
            obtain ⟨_, _, hintern⟩ := C.intern_spec hinv2 hint trivial
            exact hintern r ho1 _ _ (C.denotes_mono hext2 (hres1 va rfl)) (hres2 vb rfl)
      | Bind k a b =>
        obtain ⟨oc1, hoc1, hs0⟩ := bind_eq_ok hsVal
        have hocEq : oc1 = U32.checked_add depth 1#u32 := by simp [lift] at hoc1; exact hoc1.symm
        subst hocEq
        cases hd1 : U32.checked_add depth 1#u32 with
        | none =>
          rw [hd1] at hs0; cases Result.ok_injective hs0; cases Result.ok_injective h5
          exact ⟨hinv, C.ext_refl store, fun _ hr => by cases hr⟩
        | some d1 =>
          rw [hd1] at hs0
          have hd1Val := u32_checked_add_one hd1
          cases k with
          | true =>
            obtain ⟨ta, tb, rfl, hda, hdb⟩ := hshSpec
            obtain ⟨⟨o1, st1⟩, hca, hs1⟩ := bind_eq_ok hs0
            obtain ⟨hinv1, hext1, hres1⟩ := ih store a depth o1 st1 hca ta tv hinv hda hdv
            cases o1 with
            | none =>
              cases Result.ok_injective hs1; cases Result.ok_injective h5
              exact ⟨hinv1, hext1, fun _ hr => by cases hr⟩
            | some va =>
              obtain ⟨⟨o2, st2⟩, hcb, hs2⟩ := bind_eq_ok hs1
              obtain ⟨hinv2, hext2, hres2⟩ :=
                ih st1 b d1 o2 st2 hcb tb tv hinv1 (C.denotes_mono hext1 hdb) (C.denotes_mono hext1 hdv)
              cases o2 with
              | none =>
                cases Result.ok_injective hs2; cases Result.ok_injective h5
                exact ⟨hinv2, C.ext_trans hext1 hext2, fun _ hr => by cases hr⟩
              | some vb =>
                cases Result.ok_injective hs2
                refine finishIntern st2 (.Bind true va vb) rfl hinv2 trivial (C.ext_trans hext1 hext2) ?_
                intro r o1 st3 hint ho1
                obtain ⟨_, _, hintern⟩ := C.intern_spec hinv2 hint trivial
                have hbDen := hres2 vb rfl
                rw [hd1Val] at hbDen
                exact hintern r ho1 _ _ (C.denotes_mono hext2 (hres1 va rfl)) hbDen
          | false =>
            obtain ⟨ta, tb, rfl, hda, hdb⟩ := hshSpec
            obtain ⟨⟨o1, st1⟩, hca, hs1⟩ := bind_eq_ok hs0
            obtain ⟨hinv1, hext1, hres1⟩ := ih store a depth o1 st1 hca ta tv hinv hda hdv
            cases o1 with
            | none =>
              cases Result.ok_injective hs1; cases Result.ok_injective h5
              exact ⟨hinv1, hext1, fun _ hr => by cases hr⟩
            | some va =>
              obtain ⟨⟨o2, st2⟩, hcb, hs2⟩ := bind_eq_ok hs1
              obtain ⟨hinv2, hext2, hres2⟩ :=
                ih st1 b d1 o2 st2 hcb tb tv hinv1 (C.denotes_mono hext1 hdb) (C.denotes_mono hext1 hdv)
              cases o2 with
              | none =>
                cases Result.ok_injective hs2; cases Result.ok_injective h5
                exact ⟨hinv2, C.ext_trans hext1 hext2, fun _ hr => by cases hr⟩
              | some vb =>
                cases Result.ok_injective hs2
                refine finishIntern st2 (.Bind false va vb) rfl hinv2 trivial (C.ext_trans hext1 hext2) ?_
                intro r o1 st3 hint ho1
                obtain ⟨_, _, hintern⟩ := C.intern_spec hinv2 hint trivial
                have hbDen := hres2 vb rfl
                rw [hd1Val] at hbDen
                exact hintern r ho1 _ _ (C.denotes_mono hext2 (hres1 va rfl)) hbDen
      | Let a v b =>
        obtain ⟨ta, tv', tb, rfl, hda, hdv', hdb⟩ := hshSpec
        obtain ⟨oc1, hoc1, hs0⟩ := bind_eq_ok hsVal
        have hocEq : oc1 = U32.checked_add depth 1#u32 := by simp [lift] at hoc1; exact hoc1.symm
        subst hocEq
        cases hd1 : U32.checked_add depth 1#u32 with
        | none =>
          rw [hd1] at hs0; cases Result.ok_injective hs0; cases Result.ok_injective h5
          exact ⟨hinv, C.ext_refl store, fun _ hr => by cases hr⟩
        | some d1 =>
          rw [hd1] at hs0
          have hd1Val := u32_checked_add_one hd1
          obtain ⟨⟨o1, st1⟩, hca, hs1⟩ := bind_eq_ok hs0
          obtain ⟨hinv1, hext1, hres1⟩ := ih store a depth o1 st1 hca ta tv hinv hda hdv
          cases o1 with
          | none =>
            cases Result.ok_injective hs1; cases Result.ok_injective h5
            exact ⟨hinv1, hext1, fun _ hr => by cases hr⟩
          | some va =>
            obtain ⟨⟨o2, st2⟩, hcv, hs2⟩ := bind_eq_ok hs1
            obtain ⟨hinv2, hext2, hres2⟩ :=
              ih st1 v depth o2 st2 hcv tv' tv hinv1 (C.denotes_mono hext1 hdv') (C.denotes_mono hext1 hdv)
            cases o2 with
            | none =>
              cases Result.ok_injective hs2; cases Result.ok_injective h5
              exact ⟨hinv2, C.ext_trans hext1 hext2, fun _ hr => by cases hr⟩
            | some vv =>
              obtain ⟨⟨o3, st3⟩, hcb, hs3⟩ := bind_eq_ok hs2
              obtain ⟨hinv3, hext3, hres3⟩ :=
                ih st2 b d1 o3 st3 hcb tb tv hinv2
                  (C.denotes_mono (C.ext_trans hext1 hext2) hdb)
                  (C.denotes_mono (C.ext_trans hext1 hext2) hdv)
              cases o3 with
              | none =>
                cases Result.ok_injective hs3; cases Result.ok_injective h5
                exact ⟨hinv3, C.ext_trans (C.ext_trans hext1 hext2) hext3, fun _ hr => by cases hr⟩
              | some vb =>
                cases Result.ok_injective hs3
                refine finishIntern st3 (.Let va vv vb) rfl hinv3 trivial
                  (C.ext_trans (C.ext_trans hext1 hext2) hext3) ?_
                intro r o1 st4 hint ho1
                obtain ⟨_, _, hintern⟩ := C.intern_spec hinv3 hint trivial
                have hbDen := hres3 vb rfl
                rw [hd1Val] at hbDen
                exact hintern r ho1 _ _ _
                  (C.denotes_mono (C.ext_trans hext2 hext3) (hres1 va rfl))
                  (C.denotes_mono hext3 (hres2 vv rfl))
                  hbDen
      | Proj n idx a =>
        obtain ⟨ta, rfl, hda⟩ := hshSpec
        obtain ⟨⟨o1, st1⟩, hca, hs1⟩ := bind_eq_ok hsVal
        obtain ⟨hinv1, hext1, hres1⟩ := ih store a depth o1 st1 hca ta tv hinv hda hdv
        cases o1 with
        | none =>
          cases Result.ok_injective hs1; cases Result.ok_injective h5
          exact ⟨hinv1, hext1, fun _ hr => by cases hr⟩
        | some va =>
          cases Result.ok_injective hs1
          refine finishIntern st1 (.Proj n idx va) rfl hinv1 ⟨e, ta, C.denotes_mono hext1 hde⟩ hext1 ?_
          intro r o1 st2 hint ho1
          obtain ⟨_, _, hintern⟩ := C.intern_spec hinv1 hint ⟨e, ta, C.denotes_mono hext1 hde⟩
          exact hintern r ho1 _ (hres1 va rfl)

end Leap.Refinement.Terms
