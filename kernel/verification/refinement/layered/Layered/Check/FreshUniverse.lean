import Layered.Check.InternName
import Layered.Check.QuoteInv

/-!
# Fresh Universe Names (`inductive.rs`: `fresh_universe`)

`fresh_universe` picks the first of `u`, `u_1`, `u_2`, … that is none of the parameters' names and
interns it. These texts are ASCII, start with `u`, have no dot and need no escaping, so the interned
name is a single component under the root whose display text is the text itself: it is none of the
parameters, the known constants keep their names, the name tables stay well formed and every earlier
lookup is kept.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The native-arithmetic authorization of a name persists when the terms grow and the environment
gains rows and names: the names and keys only grow, every lookup is the earlier one or a new name, each
new answer names its own cell, and every earlier answer is kept. -/
def AuthorizedMono : Prop :=
  ∀ (t t' : term.Terms) (ev ev' : env.Environment) (rs rs' : U32 → Option env.Decl) (n : U32),
    StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → EnvOK t ev synthetic.Context.LIVE rs →
    EnvOK t' ev' synthetic.Context.LIVE rs' →
    ArenaExtends t.scope.nodes t'.scope.nodes → ArenaExtends t.u.levels t'.u.levels →
    (∀ m d, rs m = some d → rs' m = some d) →
    NamesGrow ev ev' → NamesKeep ev ev' → NewCells ev ev' → ArenaExtends ev.name_keys ev'.name_keys →
    (∀ q a, nameGet ev q = ok (some a) → nameGet ev' q = ok (some a)) →
    NativeMatch t ev synthetic.Context.LIVE n →
    NativeMatch t' ev' synthetic.Context.LIVE n

/-- Equal name tables grow trivially. -/
theorem names_eq_steps {ev ev' : env.Environment} (hn : ev'.names = ev.names) (hm : ev'.name_map = ev.name_map)
    (hk : ev'.name_keys = ev.name_keys) :
    NamesGrow ev ev' ∧ NamesKeep ev ev' ∧ NewCells ev ev' ∧ ArenaExtends ev.name_keys ev'.name_keys ∧
      ∀ q a, nameGet ev q = ok (some a) → nameGet ev' q = ok (some a) := by
  have hg : ∀ q, nameGet ev' q = nameGet ev q := fun q => by unfold nameGet; rw [hm]
  exact ⟨⟨by rw [hn], fun q => .inl (hg q)⟩, fun hw => ⟨by rw [hn]; exact hw, by rw [hn]; exact ArenaExtends.refl _⟩,
    fun _ q m hq hne => absurd ((hg q).symm.trans hq) hne, by rw [hk]; exact ArenaExtends.refl _,
    fun q a h => (hg q).trans h⟩

/-! ### ASCII texts as bytes -/

private theorem byte_list_loop (bytes : ByteArray) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop bytes i acc = acc.reverse ++ bytes.data.toList.drop i := by
  rw [ByteArray.toList.loop]
  split
  · next hi =>
    rw [byte_list_loop bytes (i + 1)]
    have hd : bytes.data.toList.drop i = bytes.get! i :: bytes.data.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (show i < bytes.data.toList.length by simpa using hi)]
      simp [ByteArray.get!, hi]
    simp [List.reverse_cons, List.append_assoc, hd]
  · next hi =>
    have he : bytes.data.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt hi)
    simp [he]
termination_by bytes.size - i

theorem byteArray_toList (bytes : ByteArray) : bytes.toList = bytes.data.toList := by
  simpa [ByteArray.toList] using byte_list_loop bytes 0 []

theorem utf8EncodeChar_ascii {c : Char} (h : c.toNat < 128) : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
  simp [String.utf8EncodeChar, show c.toNat ≤ 127 by omega]

/-- The UTF-8 bytes of ASCII characters are their codes. -/
theorem utf8_ascii_map : ∀ l : List Char, (∀ c ∈ l, c.toNat < 128) →
    (l.flatMap String.utf8EncodeChar).map UInt8.toNat = l.map Char.toNat
  | [], _ => rfl
  | c :: cs, hl => by
    have hc : c.toNat < 128 := hl c List.mem_cons_self
    rw [List.flatMap_cons, utf8EncodeChar_ascii hc, List.map_append,
      utf8_ascii_map cs fun d hd => hl d (List.mem_cons_of_mem _ hd)]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    congr 1
    exact UInt8.toNat_ofNat_of_lt' (by have : UInt8.size = 256 := rfl; omega)

/-- The bytes of a fitting ASCII text are its characters' codes. -/
theorem toStr_ascii {s : String} (hs : s.toByteArray.size ≤ U32.max) (ha : ∀ c ∈ s.toList, c.toNat < 128) :
    (toStr s).val.map (·.val) = s.toList.map Char.toNat := by
  rw [toStr_eq s hs]
  simp only [toStrOfLe, Slice.from_val, List.map_map]
  refine (List.map_congr_left (g := UInt8.toNat) (fun _ _ => rfl)).trans ?_
  rw [byteArray_toList, ← String.utf8Encode_toList]
  simp only [List.utf8Encode, List.toList_data_toByteArray]
  exact utf8_ascii_map _ ha

/-- The encoding of an ASCII text is its characters' codes. -/
theorem strOfString_ascii {s : String} {x : Str} (h : StdModel.strOfString s = ok x)
    (ha : ∀ c ∈ s.toList, c.toNat < 128) : x.val.map (·.val) = s.toList.map Char.toNat := by
  unfold StdModel.strOfString at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    simp only [Slice.from_val, List.map_map]
    refine (List.map_congr_left (g := UInt8.toNat) (fun _ _ => rfl)).trans ?_
    rw [byteArray_toList, ← String.utf8Encode_toList]
    simp only [List.utf8Encode, List.toList_data_toByteArray]
    exact utf8_ascii_map _ ha
  · simp at h

/-! ### Escaping -/

/-- The escape scan over bytes that are neither a dot nor a guillemet's lead byte finds nothing. -/
theorem needs_escape_loop_plain :
    ∀ (b : Slice U8) (i : Usize) (f : U8) (out : _root_.Sum Unit Unit), env.needs_escape_loop b i f = ok out →
      (∀ x ∈ b.val, x.val ≠ 46 ∧ x.val ≠ 194) → out = .inr () := by
  partial_induct env.needs_escape_loop
  intro loop ih b i f out h hb
  dsimp only at h
  split at h
  · obtain ⟨x, hx, h⟩ := bind_eq_ok h
    have hxm : x ∈ b.val := List.mem_of_getElem? (slice_index_usize_eq hx)
    obtain ⟨h46, h194⟩ := hb x hxm
    have hx46 : x ≠ 46#u8 := fun he => h46 (by rw [he]; rfl)
    have hx194 : x ≠ 194#u8 := fun he => h194 (by rw [he]; rfl)
    simp only [hx46, hx194, ↓reduceIte, bind_ok] at h
    obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
    obtain ⟨i4, -, hsv⟩ := bind_eq_ok hsv
    cases Result.ok_injective hsv
    exact ih _ _ _ _ h hb
  · cases Result.ok_injective h
    rfl

/-- A nonempty text of bytes other than a dot or a guillemet's lead byte, not starting with `#`, needs
no escaping. -/
theorem needs_escape_plain {part : Str} {e : Bool} (h : env.needs_escape part = ok e) (hne : part.val ≠ [])
    (hh : ∀ x, part.val.head? = some x → x.val ≠ 35) (hb : ∀ x ∈ part.val, x.val ≠ 46 ∧ x.val ≠ 194) :
    e = false := by
  unfold env.needs_escape at h
  obtain ⟨b0, hb0, h⟩ := bind_eq_ok h
  simp only [core.str.Str.as_bytes] at hb0
  cases Result.ok_injective hb0
  obtain ⟨be, hbe, h⟩ := bind_eq_ok h
  simp only [core.slice.Slice.is_empty] at hbe
  cases Result.ok_injective hbe
  split at h
  · rename_i hemp
    exact absurd (List.isEmpty_iff.mp (by simpa using hemp)) hne
  · obtain ⟨x, hx, h⟩ := bind_eq_ok h
    have hx0 : part.val.head? = some x := by
      rw [List.head?_eq_getElem?]
      exact slice_index_usize_eq hx
    have hx35 : x ≠ 35#u8 := fun he => hh x hx0 (by rw [he]; rfl)
    simp only [hx35, ↓reduceIte] at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    rw [needs_escape_loop_plain _ _ _ _ hs hb] at h
    cases Result.ok_injective h
    rfl

/-- The display text of a plain component under the root is the component. -/
theorem keyDisplay_root_plain {ev : env.Environment} {part : Str} {d : alloc.sync.Arc Str}
    (h : keyDisplay ev (.Str 0#u32 part) = ok (some d)) (hne : part.val ≠ [])
    (hh : ∀ x, part.val.head? = some x → x.val ≠ 35) (hb : ∀ x ∈ part.val, x.val ≠ 46 ∧ x.val ≠ 194) :
    d = part := by
  simp only [keyDisplay] at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  simp only [lift, alloc.sync.Arc.deref] at hs1
  cases Result.ok_injective hs1
  obtain ⟨e, he, h⟩ := bind_eq_ok h
  have hef := needs_escape_plain he hne hh hb
  subst hef
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at h
  obtain ⟨d', hd, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold joinDisplay at hd
  simp only [↓reduceIte] at hd
  cases Result.ok_injective hd
  rfl

/-- The whole range of a text is the text. -/
theorem str_index_full {s out : Str} {e : Usize} (he : e.val = s.val.length)
    (h : Str.Insts.CoreOpsIndexIndex.index core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr s
      { start := 0#usize, «end» := e } = ok out) : out = s := by
  simp only [Str.Insts.CoreOpsIndexIndex.index, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
    StdModel.strGet] at h
  split at h
  · simp only [bind_ok] at h
    cases Result.ok_injective h
    apply Slice.ext
    simp [he]
  · simp at h

/-! ### Interning a text without dots -/

/-- `Environment::name`'s walk (`env.rs:429-437`) over a nonempty text without dots interns the whole
text as one component under the root. -/
theorem name_loop_plain (s : Str) (bytes : Slice U8) :
    ∀ (self : env.Environment) (n : U32) (start i : Usize) (r : U32 × env.Environment),
      env.Environment.name_loop s self bytes n start i = ok r → bytes = s → (∀ x ∈ s.val, x.val ≠ 46) →
      0 < s.val.length →
      (s.val.length < i.val → r = (n, self)) ∧
      (i.val ≤ s.val.length → n = 0#u32 → start = 0#usize → env.Environment.str_name self 0#u32 s = ok r) := by
  partial_induct env.Environment.name_loop
  intro loop ih self n start i r h hb hd hpos
  subst hb
  dsimp only at h
  split at h
  · rename_i hle
    have hle' : i.val ≤ bytes.val.length := by scalar_tac
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨⟨self1, n1, start1⟩, hst, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    have hi3v : i3.val = i.val + 1 := by have := usize_add_val hi3; simpa using this
    have hrec := ih _ _ _ _ _ h rfl hd hpos
    refine ⟨fun hlt => absurd hle' (by omega), fun _ hn hs => ?_⟩
    subst hn hs
    split at hs1
    · rename_i hieq
      have hiv : i.val = bytes.val.length := by scalar_tac
      cases Result.ok_injective hs1
      simp only at hst
      have hgt : i > 0#usize := by scalar_tac
      simp only [hgt, ↓reduceIte] at hst
      obtain ⟨⟨self2, n2⟩, hsn, hst⟩ := bind_eq_ok hst
      obtain ⟨s2, hs2, hsn⟩ := bind_eq_ok hsn
      obtain ⟨⟨n3, self3⟩, hstr, hsn⟩ := bind_eq_ok hsn
      cases Result.ok_injective hsn
      obtain ⟨st2, -, hst⟩ := bind_eq_ok hst
      cases Result.ok_injective hst
      rw [str_index_full hiv hs2] at hstr
      rw [(hrec.1 (by omega))]
      exact hstr
    · rename_i hne
      obtain ⟨x, hx, hs1⟩ := bind_eq_ok hs1
      have hx46 : x ≠ 46#u8 := fun he => hd x (List.mem_of_getElem? (slice_index_usize_eq hx)) (by rw [he]; rfl)
      simp only [hx46, ↓reduceIte] at hs1
      cases Result.ok_injective hs1
      simp only at hst
      cases Result.ok_injective hst
      have hilt : i.val < bytes.val.length := by
        have : i.val ≠ bytes.val.length := fun he => hne (by scalar_tac)
        omega
      exact hrec.2 (by omega) rfl rfl
  · rename_i hgt
    cases Result.ok_injective h
    exact ⟨fun _ => rfl, fun hle => absurd hle (by scalar_tac)⟩

/-! ### Decimal texts -/

/-- A text of decimal digits. -/
def DigitText (D : String) : Prop := ∀ c ∈ D.toList, 48 ≤ c.toNat ∧ c.toNat ≤ 57

theorem digitText_append {D E : String} (hD : DigitText D) (hE : DigitText E) : DigitText (D ++ E) := by
  intro c hc
  rw [String.toList_append, List.mem_append] at hc
  exact hc.elim (hD c) (hE c)

theorem digit_table : (toStr "0123456789").val.map (·.val) = [48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
  rw [toStr_ascii (lit_fits _ (by decide)) (by decide)]
  decide

/-- The decimal digit writer (`env.rs:707-710`) appends one decimal digit. -/
theorem push_digit_digit {text out : String} {digit : Usize} (bound : digit.val < 10)
    (run : env.push_digit text digit = ok out) : ∃ D, out = text ++ D ∧ DigitText D := by
  unfold env.push_digit at run
  obtain ⟨i, hi, run⟩ := bind_eq_ok run
  have hiv : i.val = digit.val + 1 := by have := usize_add_val hi; simpa using this
  obtain ⟨sd, hsd, run⟩ := bind_eq_ok run
  simp only [Str.Insts.CoreOpsIndexIndex.index, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
    StdModel.strGet] at hsd
  split at hsd
  · simp only [bind_ok] at hsd
    cases Result.ok_injective hsd
    unfold alloc.string.String.push_str at run
    obtain ⟨R, hR, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    refine ⟨R, rfl, ?_⟩
    have hRs := strOfString_stringOfStr hR
    -- the appended text is the digit's character
    have hdig : ∀ d, d < 10 → ∀ (L : List U8) (hL : L.map (·.val) = [48, 49, 50, 51, 52, 53, 54, 55, 56, 57])
        (x : Str), x.val = (L.take (d + 1)).drop d → ∀ R : String, StdModel.strOfString R = ok x → DigitText R := by
      intro d hd L hL x hx R hR
      have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      have hmap : x.val.map (·.val) = [48 + d] := by
        rw [hx, List.map_drop, List.map_take, hL]
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have hval : ∀ (S : String), S.toByteArray.size ≤ U32.max → (∀ c ∈ S.toList, c.toNat < 128) →
          S.toList.map Char.toNat = [48 + d] → R = S := by
        intro S hS hSa hSl
        refine (strOfString_eq_toStr hR hS).mp (Slice.ext _ _ ?_)
        apply List.map_injective_iff.mpr (fun a b h => UScalar.eq_of_val_eq h)
        rw [hmap, toStr_ascii hS hSa, hSl]
      have hS := hval (String.singleton (Char.ofNat (48 + d)))
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [hS (lit_fits _ (by decide)) (by decide) (by decide)]; unfold DigitText; decide)
    exact hdig digit.val bound _ digit_table _
      (by simp only [Slice.from_val]; rw [hiv]) R hRs
  · simp at hsd

/-- The decimal writer (`env.rs:712-722`) appends decimal digits. -/
theorem push_decimal_digits : ∀ text n out, env.push_decimal text n = ok out → ∃ D, out = text ++ D ∧ DigitText D := by
  intro text
  partial_induct env.push_decimal
  intro decimal ih n out run
  try dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
  have hcast : ∀ r : U64, r.val < 10 → (UScalar.cast .Usize r).val < 10 := fun r hr => by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
    · exact hr
    · cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> omega
  split at run
  · obtain ⟨q, -, run⟩ := bind_eq_ok run
    obtain ⟨wp, hp, run⟩ := bind_eq_ok run
    obtain ⟨r, hr, run⟩ := bind_eq_ok run
    simp only [lift, bind_ok] at run
    have hvr : r.val = n.val % 10 := by
      have hv := UScalar.rem_spec n (y := 10#u64) (by decide)
      rw [hr, WP.spec_ok] at hv
      exact hv
    obtain ⟨D1, rfl, hD1⟩ := ih _ _ hp
    obtain ⟨D2, rfl, hD2⟩ := push_digit_digit (hcast r (by rw [hvr]; omega)) run
    exact ⟨D1 ++ D2, by rw [String.append_assoc], digitText_append hD1 hD2⟩
  · obtain ⟨r, hr, run⟩ := bind_eq_ok run
    simp only [lift, bind_ok] at run
    have hvr : r.val = n.val % 10 := by
      have hv := UScalar.rem_spec n (y := 10#u64) (by decide)
      rw [hr, WP.spec_ok] at hv
      exact hv
    exact push_digit_digit (hcast r (by rw [hvr]; omega)) run

/-! ### The tried texts -/

/-- The texts `fresh_universe` tries: `u` and `u_` followed by decimal digits. -/
def UniverseText (s : String) : Prop := s = "u" ∨ ∃ D, DigitText D ∧ s = "u_" ++ D

theorem universeText_chars {s : String} (h : UniverseText s) :
    s.toList.head? = some 'u' ∧ ∀ c ∈ s.toList, c.toNat < 128 ∧ c.toNat ≠ 46 := by
  rcases h with rfl | ⟨D, hD, rfl⟩
  · decide
  · refine ⟨by simp [String.toList_append], fun c hc => ?_⟩
    rw [String.toList_append, List.mem_append] at hc
    rcases hc with hc | hc
    · have : "u_".toList = ['u', '_'] := by decide
      rw [this] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> decide
    · have := hD c hc
      omega

/-- `fresh_universe`'s loop (`inductive.rs:1396-1400`) returns a tried text that is none of the
parameters' names. -/
theorem fresh_universe_loop_ok (ps : Slice U32) (ev : env.Environment) (hwf : InMemoryArenaWF ev.names) :
    ∀ (s : String) (idx : U64) (out : String), inductive.fresh_universe_loop ps ev s idx = ok out →
      UniverseText s → UniverseText out ∧
        ∀ p ∈ ps.val, ∃ a, arenaCell ev.names p.val = some a ∧ ∀ enc, StdModel.strOfString out = ok enc → a ≠ enc := by
  partial_induct inductive.fresh_universe_loop
  intro loop ih s idx out h hs
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hit
  cases Result.ok_injective hit
  obtain ⟨⟨b, it'⟩, hany, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h
  · obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hs1' : s1 = "u_" := stringOfStr_toStr (lit_fits _ (by decide)) hs1
    subst hs1'
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    obtain ⟨D, rfl, hD⟩ := push_decimal_digits _ _ _ hs2
    obtain ⟨idx1, -, h⟩ := bind_eq_ok h
    exact ih _ _ _ h (.inr ⟨D, hD, rfl⟩)
  · rename_i hb
    have hbf : b = false := by simpa using hb
    subst hbf
    cases Result.ok_injective h
    refine ⟨hs, fun p hp => ?_⟩
    unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any at hany
    exact any_false (Q := fun x => ∃ a, arenaCell ev.names x.val = some a ∧
        ∀ enc, StdModel.strOfString s = ok enc → a ≠ enc) (p0 := (ev, s)) slice_pops
      (fun x b' p' hx => by
        simp only [inductive.fresh_universe.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut] at hx
        obtain ⟨a, ha, hx⟩ := bind_eq_ok hx
        simp only [env.Environment.impl.names] at ha
        cases Result.ok_injective ha
        obtain ⟨i, hi, hx⟩ := bind_eq_ok hx
        simp only [lift] at hi
        cases Result.ok_injective hi
        obtain ⟨a1, ha1, hx⟩ := bind_eq_ok hx
        have hcell := arena_index_cell hwf ha1
        rw [cast_usize_val] at hcell
        obtain ⟨s1, hs1, hx⟩ := bind_eq_ok hx
        simp only [lift, alloc.sync.Arc.as_ref] at hs1
        cases Result.ok_injective hs1
        obtain ⟨b1, hb1, hx⟩ := bind_eq_ok hx
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hx)
        refine ⟨rfl, fun hbf => ⟨a1, hcell, fun enc henc he => ?_⟩⟩
        simp only [Shared0Str.Insts.CoreCmpPartialEqString.eq, henc, bind_ok] at hb1
        cases Result.ok_injective hb1
        simp [he] at hbf) _ _ _ hany rfl p (by simpa [sliceRest] using hp)

/-! ### `fresh_universe` -/

theorem knownTexts_head {K : String} (hK : K ∈ knownTexts) : ((toStr K).val.map (·.val)).head? ≠ some 117 := by
  simp only [knownTexts, List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [toStr_ascii (lit_fits _ (by decide)) (by decide)]; decide)

/-- `inductive::fresh_universe` (`inductive.rs:1393-1402`) interns a name that is none of the parameters:
the known constants are unchanged, the name tables stay well formed and native authorization persists. -/
theorem fresh_universe_ok (hauth : AuthorizedMono) {ev ev' : env.Environment} {ps : Slice U32} {n : U32}
    (hnt : NameTablesOK ev) (h : inductive.fresh_universe ev ps = ok (n, ev')) :
    nbe.Known.new ev' synthetic.Context.LIVE = nbe.Known.new ev synthetic.Context.LIVE ∧ n ∉ ps.val ∧
    NameTablesOK ev' ∧ ∀ (t t' : term.Terms) (rs rs' : U32 → Option env.Decl) (m : U32),
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → EnvOK t ev synthetic.Context.LIVE rs →
      EnvOK t' ev' synthetic.Context.LIVE rs' →
      ArenaExtends t.scope.nodes t'.scope.nodes → ArenaExtends t.u.levels t'.u.levels →
      (∀ m d, rs m = some d → rs' m = some d) →
      NativeMatch t ev synthetic.Context.LIVE m →
      NativeMatch t' ev' synthetic.Context.LIVE m := by
  unfold inductive.fresh_universe at h
  obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
  have hs0' : s0 = "u" := stringOfStr_toStr (lit_fits _ (by decide)) hs0
  subst hs0'
  obtain ⟨out, hout, h⟩ := bind_eq_ok h
  obtain ⟨hU, hfree⟩ := fresh_universe_loop_ok ps ev hnt.1 _ _ _ hout (.inl rfl)
  obtain ⟨enc, henc, h⟩ := bind_eq_ok h
  simp only [alloc.string.String.Insts.CoreOpsDerefDerefStr.deref] at henc
  obtain ⟨hhead, hchars⟩ := universeText_chars hU
  have hmap := strOfString_ascii henc fun c hc => (hchars c hc).1
  have hencHead : (enc.val.map (·.val)).head? = some 117 := by
    rw [hmap, List.head?_map, hhead]; rfl
  have hne : enc.val ≠ [] := fun he => by rw [he] at hencHead; simp at hencHead
  have h35 : ∀ x, enc.val.head? = some x → x.val ≠ 35 := fun x hx => by
    rw [List.head?_map, hx] at hencHead
    simp at hencHead
    omega
  have hb : ∀ x ∈ enc.val, x.val ≠ 46 ∧ x.val ≠ 194 := fun x hx => by
    have hm : x.val ∈ out.toList.map Char.toNat := by rw [← hmap]; exact List.mem_map_of_mem hx
    obtain ⟨c, hc, hcx⟩ := List.mem_map.mp hm
    have := hchars c hc
    omega
  have hfree' : ∀ p ∈ ps.val, ∃ a, arenaCell ev.names p.val = some a ∧ a ≠ enc := fun p hp => by
    obtain ⟨a, ha, hae⟩ := hfree p hp
    exact ⟨a, ha, hae enc henc⟩
  unfold env.Environment.name at h
  obtain ⟨m0, hm0, h⟩ := bind_eq_ok h
  simp only [lift] at hm0
  cases Result.ok_injective hm0
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hget : nameGet ev enc = ok o := ho
  cases o with
  | some n0 =>
    cases Result.ok_injective h
    refine ⟨rfl, fun hn => ?_, hnt, fun t t' rs rs' m hok hlw hE hE' hxN hxL hrs ha => ?_⟩
    · obtain ⟨a, ha, hae⟩ := hfree' n hn
      have hc := hnt.2.2.2.2.2.1 enc n hget
      rw [ha] at hc
      exact hae (Option.some.inj hc)
    · obtain ⟨h1, h2, h3, h4, h5⟩ := names_eq_steps (ev := ev) (ev' := ev) rfl rfl rfl
      exact hauth t t' ev ev rs rs' m hok hlw hE hE' hxN hxL hrs h1 h2 h3 h4 h5 ha
  | none =>
    obtain ⟨bytes, hbytes, h⟩ := bind_eq_ok h
    simp only [core.str.Str.as_bytes] at hbytes
    cases Result.ok_injective hbytes
    have hpos : 0 < enc.val.length := List.length_pos_iff.mpr hne
    have hstr := (name_loop_plain enc enc ev 0#u32 0#usize 0#usize (n, ev') h rfl (fun x hx => (hb x hx).1)
      hpos).2 (Nat.zero_le _) rfl rfl
    obtain ⟨hnt', hgets, hkey, hxk⟩ := str_name_tables hnt hstr
    unfold env.Environment.str_name at hstr
    obtain ⟨a, ha, hstr⟩ := bind_eq_ok hstr
    simp only [core.convert.IntoFrom.into, alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from] at ha
    cases Result.ok_injective ha
    obtain ⟨-, hxN', -⟩ := intern_name_facts hnt hstr
    have hdisp : ∀ ev0 d, keyDisplay ev0 (.Str 0#u32 enc) = ok (some d) → d = enc :=
      fun _ _ hd => keyDisplay_root_plain hd hne h35 hb
    refine ⟨known_new_of_texts (fun K hK => ?_) _, fun hn => ?_, hnt',
      fun t t' rs rs' m hok hlw hE hE' hxN hxL hrs ha => ?_⟩
    · rcases hgets (toStr K) with h1 | ⟨d, hd, hq, -⟩
      · exact h1
      · rw [hdisp _ _ hd] at hq
        exact absurd (by rw [hq]; exact hencHead) (knownTexts_head hK)
    · obtain ⟨a, ha, hae⟩ := hfree' n hn
      have hpos' : 0 < n.val := by
        rcases Nat.eq_zero_or_pos n.val with h0 | h0
        · rw [h0, hnt'.2.2.2.1] at hkey; cases hkey
        · exact h0
      obtain ⟨d, hd, hcd⟩ := hnt'.2.2.2.2.2.2.2.2 n.val _ hpos' hkey
      rw [hdisp _ _ hd, hxN' _ _ ha] at hcd
      exact hae (Option.some.inj hcd)
    · exact hauth t t' ev ev' rs rs' m hok hlw hE hE' hxN hxL hrs (intern_name_grow hstr) (intern_name_keep hstr)
        (intern_name_cells hstr) hxk (fun q a hq => by
          rcases hgets q with h1 | ⟨d, hd, hqd, -⟩
          · rw [h1]; exact hq
          · rw [hdisp _ _ hd] at hqd
            subst hqd
            rw [hget] at hq
            simp at hq) ha

#print axioms fresh_universe_ok

end Layered.Check
