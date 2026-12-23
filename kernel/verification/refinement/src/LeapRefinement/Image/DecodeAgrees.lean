module

public import LeapRefinement.Image.LoaderAgrees
public import LeapRefinement.Image.Catalogue

/-!
# The extracted record decoders agree with the reading

Over an image backed by a `Mapped::read` slice (`Loaded`), each decoder of
`snapshot/decode.rs` as extracted `Matches` its reading in `Records.lean`: it returns exactly when
the reading is `some`, and then the two values correspond. The pool readers are `words_matches`,
`bytes_matches` and `record_matches`; a declaration record is `decl_matches`: `decode_decl_entry`
returns exactly when `decodeDecl` reads a row that `declK` turns into a kernel declaration, and
returns that key and declaration. Its kind payload (`kind_matches`) covers the recursor's rule loop
over `chunks_exact(3)`, and the quotient tag's `String::from_utf8` accepts exactly what Lean's
`String.fromUTF8?` accepts (`utf8_matches`, by `utf8Error_of_fromUTF8`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result

/-- A specified computation returns its witness. -/
theorem spec_eq_ok {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = Result.ok x ∧ p x := by
  cases m using Result.cases with
  | ret a => exact ⟨a, rfl, (WP.spec_ok a).mp h⟩
  | vis i k => exact ((WP.spec_vis i k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

/-- An extracted computation agrees with a reading: it returns exactly when the reading is `some`,
and the two values are related by `R`. -/
def Matches {α β : Type} (r : Result α) (o : Option β) (R : α → β → Prop) : Prop :=
  (∀ x, r = Result.ok x → ∃ y, o = some y ∧ R x y) ∧ (∀ y, o = some y → ∃ x, r = Result.ok x ∧ R x y)

namespace Matches

theorem bind_return {α β γ δ : Type} {r : Result α} {o : Option β} {R : α → β → Prop}
    {f : α → Result γ} {g : β → Option δ} {S : γ → δ → Prop} (h : Matches r o R)
    (hf : ∀ x y, r = Result.ok x → o = some y → R x y → Matches (f x) (g y) S) :
    Matches (do let x ← r; f x) (do let y ← o; g y) S := by
  constructor
  · intro z hz
    obtain ⟨x, hx, hfx⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hz
    obtain ⟨y, hy, hxy⟩ := h.1 x hx
    obtain ⟨w, hw, hzw⟩ := (hf x y hx hy hxy).1 z hfx
    exact ⟨w, by rw [hy]; exact hw, hzw⟩
  · intro w hw
    obtain ⟨y, hy, hgy⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨x, hx, hxy⟩ := h.2 y hy
    obtain ⟨z, hz, hzw⟩ := (hf x y hx hy hxy).2 w hgy
    exact ⟨z, by rw [hx, Std.bind_ok]; exact hz, hzw⟩

theorem bind {α β γ δ : Type} {r : Result α} {o : Option β} {R : α → β → Prop}
    {f : α → Result γ} {g : β → Option δ} {S : γ → δ → Prop} (h : Matches r o R)
    (hf : ∀ x y, o = some y → R x y → Matches (f x) (g y) S) :
    Matches (do let x ← r; f x) (do let y ← o; g y) S :=
  bind_return h (fun x y _ => hf x y)

theorem pure {α β : Type} {x : α} {y : β} {R : α → β → Prop} (h : R x y) :
    Matches (Result.ok x) (some y) R :=
  ⟨fun _ hx => ⟨y, rfl, by cases Result.ok_injective hx; exact h⟩,
    fun _ hy => ⟨x, rfl, by cases Option.some.inj hy; exact h⟩⟩

theorem fail {α β : Type} {e : Error} {R : α → β → Prop} : Matches (Result.fail e) none R :=
  ⟨fun _ hx => by simp at hx, fun _ hy => by cases hy⟩

/-- Agreement from a total specification under a condition both sides imply when they return. -/
theorem of_spec {α β : Type} {r : Result α} {o : Option β} {R : α → β → Prop} (P : Prop)
    (hspec : P → r ⦃ x => ∃ y, o = some y ∧ R x y ⦄) (hr : ∀ x, r = Result.ok x → P)
    (ho : ∀ y, o = some y → P) : Matches r o R := by
  constructor
  · intro x hx
    obtain ⟨x', hx', hy⟩ := spec_eq_ok (hspec (hr x hx))
    rw [hx] at hx'
    cases Result.ok_injective hx'
    exact hy
  · intro y hy
    obtain ⟨x, hx, y', hy', hxy⟩ := spec_eq_ok (hspec (ho y hy))
    rw [hy] at hy'
    cases Option.some.inj hy'
    exact ⟨x, hx, hxy⟩

/-- A computation that agrees with a present reading binds its value. -/
theorem bind_some {α β γ δ : Type} {r : Result α} {y : β} {R : α → β → Prop}
    {f : α → Result γ} {o : Option δ} {S : γ → δ → Prop} (h : Matches r (some y) R)
    (hf : ∀ x, R x y → Matches (f x) o S) : Matches (do let x ← r; f x) o S := by
  obtain ⟨x, hx, hxy⟩ := h.2 y rfl
  rw [hx, Std.bind_ok]
  exact hf x hxy

theorem bind2 {α β γ δ ε : Type} {x : Result α} {f : α → Result β} {g : β → Result γ}
    {o : Option δ} {k : δ → Option ε} {R : β → δ → Prop} {S : γ → ε → Prop}
    (h : Matches (do let a ← x; f a) o R) (hk : ∀ b y, o = some y → R b y → Matches (g b) (k y) S) :
    Matches (do let a ← x; let b ← f a; g b) (do let y ← o; k y) S := by
  constructor
  · intro z hz
    obtain ⟨a, ha, hz⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hz
    obtain ⟨b, hb, hz⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hz
    obtain ⟨y, hy, hby⟩ := h.1 b (by rw [ha, Std.bind_ok]; exact hb)
    obtain ⟨w, hw, hzw⟩ := (hk b y hy hby).1 z hz
    exact ⟨w, by rw [hy]; exact hw, hzw⟩
  · intro w hw
    obtain ⟨y, hy, hky⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨b, hb, hby⟩ := h.2 y hy
    obtain ⟨a, ha, hb⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hb
    obtain ⟨z, hz, hzw⟩ := (hk b y hy hby).2 w hky
    exact ⟨z, by rw [ha, Std.bind_ok, hb, Std.bind_ok]; exact hz, hzw⟩

theorem congr_o {α β : Type} {r : Result α} {o o' : Option β} {R : α → β → Prop}
    (h : o = o') (hm : Matches r o' R) : Matches r o R := h ▸ hm

end Matches

/-- An image backed by a mapping whose `Mapped::read` returns `all`, with a format under which
`loadDirectory` accepts those bytes as `d` and `ImageOf` matches the image's count and section
ranges on the same mapping. -/
def Loaded (all : Slice U8) (d : Directory) (img : alloc.sync.Arc Kernel.flat.Image) : Prop :=
  ∃ (mapped : _root_.flat.mapped.Mapped) (f : ImageFormat),
    _root_.flat.mapped.Mapped.read mapped = Result.ok all ∧
    loadDirectory f (bytesOf all) = .ok d ∧ ImageOf mapped (.Ok img) (.ok d)

theorem section_aligned (d : Directory) (id : Nat) (h : widths.getD (id - 1) 0 % 4 = 0) :
    (d.hi id - d.lo id) % 4 = 0 := by
  simp only [Directory.lo, Directory.hi, Directory.rangeOf, Nat.add_sub_cancel_left]
  rw [Nat.mul_mod, h, Nat.mul_zero, Nat.zero_mod]

theorem WORDS_val : Kernel.flat.WORDS.val = WORDS := by
  unfold Kernel.flat.WORDS; rfl

theorem DECLS_val : Kernel.flat.DECLS.val = DECLS := by
  unfold Kernel.flat.DECLS; rfl

theorem u32_usize_cast_val (w64 : System.Platform.numBits = 64) (x : U32) :
    (UScalar.cast .Usize x).val = x.val := by
  have hs := usize_size_64 w64
  have hx := x.hBounds
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  rw [UScalar.size_def] at hs
  simp only [UScalarTy.numBits] at hx
  omega

/-- The slice `[start, start + len)` of a list, element by element. -/
theorem slice_range {α : Type} [Inhabited α] (l : List α) (start len : Nat)
    (h : start + len ≤ l.length) :
    l.slice start (start + len) = (List.range len).map (fun k => l[start + k]!) := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < len
  · rw [slice_getElem? _ _ _ _ (by omega), List.getElem?_map, List.getElem?_range hk]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show start + k < l.length by omega)]
  · rw [List.getElem?_eq_none (by simp [List.slice]; omega), List.getElem?_eq_none (by simp; omega)]

/-- `decode::words`: the reading's `poolWords`. -/
theorem words_matches (w64 : System.Platform.numBits = 64) {all : Slice U8} {d : Directory}
    {img : alloc.sync.Arc Kernel.flat.Image} (hL : Loaded all d img) (off len : U32) :
    Matches (Kernel.snapshot.decode.words img off len) (poolWords (bytesOf all) d off.val len.val)
      (fun s ws => s.val.map (·.val) = ws) := by
  obtain ⟨mapped, f, hread, hd, himg⟩ := hL
  have hw : (d.hi Kernel.flat.WORDS.val - d.lo Kernel.flat.WORDS.val) % 4 = 0 := by
    rw [WORDS_val]; exact section_aligned d WORDS (by decide)
  obtain ⟨ws, hws, hwl, hwv⟩ := spec_eq_ok (u32s_spec mapped all hread hd himg
    Kernel.flat.WORDS (by rw [WORDS_val]; decide) (by rw [WORDS_val]; decide) hw)
  rw [WORDS_val] at hwl hwv
  have hoff := u32_usize_cast_val w64 off
  have hlen := u32_usize_cast_val w64 len
  have hend : (Usize.wrapping_add (UScalar.cast .Usize off) (UScalar.cast .Usize len)).val =
      off.val + len.val := by
    have hs := usize_size_64 w64
    have := off.hBounds; have := len.hBounds
    simp only [UScalarTy.numBits] at *
    rw [Usize.wrapping_add_val_eq, hoff, hlen, Nat.mod_eq_of_lt (by omega)]
  unfold Kernel.snapshot.decode.words
  simp only [hws, lift, Std.bind_ok, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index]
  unfold poolWords u32Slice
  have hlen' : ws.length = ws.val.length := rfl
  split
  · rename_i hc
    simp only [UScalar.le_equiv, hoff, hend, hlen'] at hc
    rw [ite_eq_left (by omega), mapM_some_map _ (fun k => (ws.val[off.val + k]!).val) _
      (fun k hk => by rw [List.mem_range] at hk; exact hwv _ (by omega))]
    apply Matches.pure
    simp only [Slice.from_val, hoff, hend, slice_range ws.val off.val len.val (by omega), List.map_map]
    rfl
  · rename_i hc
    simp only [UScalar.le_equiv, hoff, hend, hlen'] at hc
    rw [ite_eq_right (by omega)]
    exact Matches.fail

/-- `decode::record`: the reading's `record`, failing exactly where the offset overflows or the
record leaves the section. -/
theorem record_matches (w64 : System.Platform.numBits = 64) {all : Slice U8} {d : Directory}
    {img : alloc.sync.Arc Kernel.flat.Image} (hL : Loaded all d img) (id : Usize) (h1 : 1 ≤ id.val)
    (h17 : id.val ≤ sectionCount) (hw : (d.hi id.val - d.lo id.val) % 4 = 0) (width i : Usize) :
    Matches (Kernel.snapshot.decode.record img id width i)
      (record (bytesOf all) d id.val width.val i.val) (fun s l => s.val.map (·.val) = l) := by
  obtain ⟨mapped, f, hread, hd, himg⟩ := hL
  obtain ⟨ws, hws, hwl, hwv⟩ := spec_eq_ok (u32s_spec mapped all hread hd himg id h1 h17 hw)
  have hs := usize_size_64 w64
  have hmaxv : Usize.max = 2 ^ 64 - 1 := by
    have : UScalar.size .Usize = Usize.max + 1 := by
      simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
      have hpos : 0 < 2 ^ Usize.numBits := by positivity
      omega
    omega
  have hle := rangeOf_le hd h1 h17
  rw [bytesOf_size] at hle
  change d.hi id.val ≤ _ at hle
  have hlen := Slice.length_ineq all
  have hlen' : ws.length = ws.val.length := rfl
  unfold Kernel.snapshot.decode.record record u32Slice
  have hmul := Usize.checked_mul_bv_spec i width
  rcases hm : i.checked_mul width with _ | z
  · rw [hm] at hmul
    simp only [lift, Std.bind_ok, core.option.Option.expect, ofOption, Std.bind_fail]
    rw [ite_eq_right (by omega)]
    exact Matches.fail
  rw [hm] at hmul
  obtain ⟨-, hz, -⟩ := hmul
  simp only [lift, Std.bind_ok, core.option.Option.expect, ofOption, hws,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
  have hend : (Usize.wrapping_add z width).val = (i.val * width.val + width.val) % 2 ^ 64 := by
    rw [Usize.wrapping_add_val_eq, hz, hs]
  have hwb := width.hBounds
  simp only [UScalarTy.numBits] at hwb
  rw [w64] at hwb
  split
  · rename_i hc
    simp only [UScalar.le_equiv, hend, hz, hlen'] at hc
    have hno : i.val * width.val + width.val < 2 ^ 64 := by
      by_contra hn
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hc
      omega
    rw [Nat.mod_eq_of_lt hno] at hc
    rw [ite_eq_left (by omega), mapM_some_map _ (fun k => (ws.val[i.val * width.val + k]!).val) _
      (fun k hk => by rw [List.mem_range] at hk; exact hwv _ (by omega))]
    apply Matches.pure
    simp only [Slice.from_val, hz, hend, Nat.mod_eq_of_lt hno,
      slice_range ws.val (i.val * width.val) width.val (by omega), List.map_map]
    rfl
  · rename_i hc
    simp only [UScalar.le_equiv, hend, hz, hlen'] at hc
    rw [ite_eq_right (by
      intro hr
      apply hc
      rw [Nat.mod_eq_of_lt (by omega)]
      omega)]
    exact Matches.fail

theorem BYTES_val : Kernel.flat.BYTES.val = BYTES := by
  unfold Kernel.flat.BYTES; rfl

/-- A word widened to 64 bits and shifted left by 32 keeps its bits. -/
theorem shl32_val (x : U32) :
    (Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 x) 32#i32).val = x.val * 2 ^ 32 := by
  have hx : x.val < 2 ^ 32 := by have := x.hBounds; simpa [UScalarTy.numBits] using this
  have hc : (UScalar.cast .U64 x).val = x.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hs : (32#i32 : I32).bv.toNat % UScalarTy.U64.numBits = 32 := by decide
  simp only [UScalar.val, UScalar.wrapping_shl_IScalar_bv_eq, hs] at hc ⊢
  change ((UScalar.cast .U64 x).bv <<< 32).toNat = _
  rw [BitVec.toNat_shiftLeft, hc, Nat.shiftLeft_eq]
  apply Nat.mod_eq_of_lt
  simp only [UScalarTy.numBits]
  calc x.bv.toNat * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos 32)
    _ = 2 ^ 64 := by norm_num

theorem slice_slice {α : Type} (l : List α) (a b o n : Nat) (h : a + o + n ≤ b) :
    (l.slice a b).slice o (o + n) = l.slice (a + o) (a + o + n) := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < n
  · rw [slice_getElem? _ _ _ _ (by omega), slice_getElem? _ _ _ _ (by omega),
      slice_getElem? _ _ _ _ (by omega)]
    congr 1; omega
  · rw [List.getElem?_eq_none (by simp [List.slice]; omega),
      List.getElem?_eq_none (by simp [List.slice]; omega)]

/-- `decode::bytes`: the reading's `poolBytes`. -/
theorem bytes_matches (w64 : System.Platform.numBits = 64) {all : Slice U8} {d : Directory}
    {img : alloc.sync.Arc Kernel.flat.Image} (hL : Loaded all d img) (lo hi len : U32) :
    Matches (Kernel.snapshot.decode.bytes img lo hi len)
      (poolBytes (bytesOf all) d lo.val hi.val len.val)
      (fun s l => s.val.map (fun x => UInt8.ofNat x.val) = l) := by
  obtain ⟨mapped, f, hread, hd, himg⟩ := hL
  have h1 : 1 ≤ Kernel.flat.BYTES.val := by rw [BYTES_val]; decide
  have h17 : Kernel.flat.BYTES.val ≤ sectionCount := by rw [BYTES_val]; decide
  obtain ⟨sb, hsb, hsbv⟩ := spec_eq_ok (section_bytes_spec mapped all hread hd himg _ h1 h17)
  have hle := rangeOf_le hd h1 h17
  rw [bytesOf_size] at hle
  rw [BYTES_val] at hle hsbv
  change sb.val = List.slice (d.lo BYTES) (d.hi BYTES) all.val at hsbv
  have hlohi : d.lo BYTES ≤ d.hi BYTES := by simp [Directory.lo, Directory.hi, Directory.rangeOf]
  change d.hi BYTES ≤ _ at hle
  have hlen := Slice.length_ineq all
  have hs := usize_size_64 w64
  have hmaxv : Usize.max = 2 ^ 64 - 1 := by
    have : UScalar.size .Usize = Usize.max + 1 := by
      simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
      have hpos : 0 < 2 ^ Usize.numBits := by positivity
      omega
    omega
  have hlo : lo.val < 2 ^ 32 := by have := lo.hBounds; simpa [UScalarTy.numBits] using this
  have hhi : hi.val < 2 ^ 32 := by have := hi.hBounds; simpa [UScalarTy.numBits] using this
  have hlov : (UScalar.cast .U64 lo).val = lo.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hoffv : (UScalar.cast .U64 lo ||| Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 hi) 32#i32).val =
      lo.val + hi.val * 2 ^ 32 := by
    rw [UScalar.val_or, hlov, shl32_val, ← Nat.shiftLeft_eq, or_shl_add _ _ _ hlo, Nat.shiftLeft_eq]
  obtain ⟨r, hr, hrv⟩ := spec_eq_ok (try_from_usize_spec
    (UScalar.cast .U64 lo ||| Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 hi) 32#i32))
  rw [ite_eq_left (by rw [hoffv, hmaxv]; omega)] at hrv
  obtain ⟨off, rfl, hoff⟩ := hrv
  rw [hoffv] at hoff
  have hlenv := u32_usize_cast_val w64 len
  have hbytes : Kernel.flat.Image.bytes img = Kernel.flat.Image.section_bytes img Kernel.flat.BYTES := rfl
  unfold Kernel.snapshot.decode.bytes
  simp only [lift, Std.bind_ok, hr, core.result.Result.expect, hbytes, hsb]
  unfold poolBytes
  simp only [bytesAt_bytesOf]
  have hadd := Usize.checked_add_bv_spec off (UScalar.cast .Usize len)
  rcases ha : off.checked_add (UScalar.cast .Usize len) with _ | z
  · rw [ha] at hadd
    simp only [core.option.Option.expect, ofOption, Std.bind_fail]
    rw [ite_eq_right (by rw [hoff, hlenv] at hadd; omega)]
    exact Matches.fail
  rw [ha] at hadd
  obtain ⟨-, hz, -⟩ := hadd
  rw [hoff, hlenv] at hz
  simp only [core.option.Option.expect, ofOption, Std.bind_ok, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index]
  have hsbl : sb.length = sb.val.length := rfl
  have hsbl' : sb.val.length = d.hi BYTES - d.lo BYTES := by
    rw [hsbv]; simp only [List.slice, List.length_take, List.length_drop]; omega
  split
  · rename_i hc
    simp only [UScalar.le_equiv, hoff, hz, hsbl, hsbl'] at hc
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    apply Matches.pure
    simp only [Slice.from_val, hoff, hz, hsbv]
    rw [slice_slice _ _ _ _ _ (by omega)]
  · rename_i hc
    simp only [UScalar.le_equiv, hoff, hz, hsbl, hsbl'] at hc
    rw [ite_eq_right (by omega)]
    exact Matches.fail

theorem mapM_option_length {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → r.length = l.length
  | [], r, h => by simp at h; subst h; rfl
  | x :: l, r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys, hys, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [mapM_option_length f l ys hys]

theorem record_length {b : ByteArray} {d : Directory} {id width i : Nat} {l : List Nat}
    (h : record b d id width i = some l) : l.length = width := by
  unfold record u32Slice at h
  split at h
  · simpa using mapM_option_length _ _ _ h
  · cases h

theorem index_matches (s : Slice U32) (l : List Nat) (hl : s.val.map (·.val) = l) (k : Usize) :
    Matches (Slice.index_usize s k) (idx l k.val) (fun x n => x.val = n) := by
  unfold Slice.index_usize idx
  subst hl
  rw [List.getElem?_map, Slice.getElem?_Usize_eq]
  cases s.val[k.val]? with
  | none => exact Matches.fail
  | some x => exact Matches.pure rfl

theorem index_usize_eq {α : Type} (s : Slice α) (k : Usize) :
    Slice.index_usize s k =
      if h : k.val < s.val.length then Result.ok (s.val[k.val]) else Result.fail .arrayOutOfBounds := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq]
  by_cases hk : k.val < s.val.length
  · rw [dite_eq_left hk, List.getElem?_eq_getElem hk]
  · rw [dite_eq_right hk, List.getElem?_eq_none (by omega)]

theorem idx_map_eq (s : Slice U32) (k : Nat) :
    idx (s.val.map (·.val)) k = if h : k < s.val.length then some (s.val[k]).val else none := by
  unfold idx
  rw [List.getElem?_map]
  split
  · rename_i h; rw [List.getElem?_eq_getElem h]; rfl
  · rename_i h; rw [List.getElem?_eq_none (by omega)]; rfl

theorem usize_lit_val (n : Nat) (h : n ≤ UScalar.cMax UScalarTy.Usize) : (Usize.ofNat n h).val = n := by
  rfl

theorem u32_val_some (x : U32) : u32? x.val = some x := by
  have hx : x.val < 2 ^ 32 := by have := x.hBounds; simpa [UScalarTy.numBits] using this
  unfold u32?
  rw [dite_eq_left hx]
  exact congrArg some (UScalar.eq_of_val_eq (by simp))

theorem usize_cast_some (w64 : System.Platform.numBits = 64) (x : U32) :
    usize? x.val = some (UScalar.cast .Usize x) := by
  have hx : x.val < 2 ^ 32 := by have := x.hBounds; simpa [UScalarTy.numBits] using this
  have hb : x.val < 2 ^ UScalarTy.Usize.numBits := by simp only [UScalarTy.numBits, w64]; omega
  unfold usize?
  rw [dite_eq_left hb]
  exact congrArg some (UScalar.eq_of_val_eq (by simp [u32_usize_cast_val w64 x]))

theorem bne_zero (x : U32) : (x != 0#u32) = decide (x.val ≠ 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [bne_val, decide_eq_true_iff]
  simp

theorem uscalar_mk_val {ty : UScalarTy} (b : BitVec ty.numBits) : (UScalar.mk b).val = b.toNat := rfl

theorem mapM_u32 : ∀ l : List U32, (l.map (·.val)).mapM u32? = some l
  | [] => rfl
  | x :: l => by simp [List.mapM_cons, u32_val_some, mapM_u32 l]

/-- `<[u32]>::to_vec`: the reading's `u32Vec?` of the words. -/
theorem to_vec_u32 (s : Slice U32) :
    ∃ v, alloc.slice.Slice.to_vec core.clone.CloneU32 s = Result.ok v ∧
      u32Vec? (s.val.map (·.val)) = some v := by
  obtain ⟨v, hv, hs⟩ := spec_eq_ok (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 s (fun _ _ => rfl))
  refine ⟨v, hv, ?_⟩
  subst hs
  unfold u32Vec?
  rw [mapM_u32]
  change vec? v.slice.val = some v
  unfold vec?
  rw [dite_eq_left (by simp)]
  cases v
  simp [alloc.vec.Vec.from, Slice.val_from]

theorem index_lit_matches (s : Slice U32) (k : Usize) (n : Nat) (hn : k.val = n) :
    Matches (Slice.index_usize s k) (idx (s.val.map (·.val)) n) (fun x m => x.val = m) := by
  subst hn; exact index_matches s _ rfl k

/-- A recursor rule from its three words. -/
def ruleOf (c : List U32) : Kernel.env.Rule :=
  { ctor := c[0]!, nfields := UScalar.cast .Usize c[1]!, rhs := c[2]! }

/-- The exact chunks of three of a list of `3 * n` elements. -/
theorem chunks3 {α : Type} : ∀ (n : Nat) (l : List α), l.length = 3 * n →
    List.toChunksExact 3 (by decide) l = ((List.range n).map (fun k => l.slice (3 * k) (3 * k + 3)), [])
  | 0, l, h => by
    rw [List.toChunksExact, dite_eq_left (by omega)]
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | n + 1, l, h => by
    rw [List.toChunksExact, dite_eq_right (by omega)]
    rw [chunks3 n (l.drop 3) (by simp; omega)]
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Prod.mk.injEq, and_true]
    congr 1
    apply List.map_congr_left
    intro a _
    simp only [Function.comp_apply, List.slice, List.drop_drop]
    congr 1 <;> first | omega | (congr 1; omega)

/-- The rule loop of `decode_decl_entry` pushes one rule per chunk. -/
theorem decl_loop (image : Kernel.flat.Image) (i : Usize) (r p s : Slice U32) (s1 : Str)
    (i1 i2 i3 i4 i5 i6 i7 : U32) (i8 : Usize) :
    ∀ (cs : List (Slice U32)) (rem : Slice U32) (rules : alloc.vec.Vec Kernel.env.Rule),
      (∀ c ∈ cs, c.val.length = 3) → rules.val.length + cs.length ≤ Usize.max →
      ∃ v, Kernel.snapshot.decode.decode_decl_entry_loop { chunks := cs, remainder := rem } image i r
          p rules s s1 i1 i2 i3 i4 i5 i6 i7 i8 = Result.ok v ∧
        v.val = rules.val ++ (cs.map (·.val)).map ruleOf
  | [], rem, rules, _, _ => by
    refine ⟨rules, ?_, by simp⟩
    rw [Kernel.snapshot.decode.decode_decl_entry_loop]
    simp only [core.slice.iter.IteratorChunksExact.next, Std.bind_ok, uncurry_apply_pair]
  | c :: cs, rem, rules, hc, hlen => by
    have h3 := hc c (by simp)
    obtain ⟨v1, hv1, hv1v⟩ := spec_eq_ok (alloc.vec.Vec.push_spec rules
      ({ ctor := c.val[0]'(by omega), nfields := UScalar.cast .Usize (c.val[1]'(by omega)),
         rhs := c.val[2]'(by omega) } : Kernel.env.Rule)
      (by simp at hlen; omega))
    obtain ⟨v, hv, hvv⟩ := decl_loop image i r p s s1 i1 i2 i3 i4 i5 i6 i7 i8 cs rem v1
      (fun c' hc' => hc c' (by simp [hc'])) (by rw [hv1v]; simp at hlen ⊢; omega)
    refine ⟨v, ?_, ?_⟩
    · rw [Kernel.snapshot.decode.decode_decl_entry_loop]
      simp (config := {decide := true}) only [core.slice.iter.IteratorChunksExact.next,
        Std.bind_ok, uncurry_apply_pair, index_usize_eq, h3, usize_lit_val, lift, _root_.dite_true]
      rw [hv1, Std.bind_ok]
      exact hv
    · rw [hvv, hv1v]
      simp [ruleOf, List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem (show 0 < c.val.length by omega),
        List.getElem?_eq_getElem (show 1 < c.val.length by omega),
        List.getElem?_eq_getElem (show 2 < c.val.length by omega)]

theorem decl_loop_eq (image : Kernel.flat.Image) (i : Usize) (r p s : Slice U32) (s1 : Str)
    (i1 i2 i3 i4 i5 i6 i7 : U32) (i8 : Usize) (cs : List (Slice U32)) (rem : Slice U32)
    (rules : alloc.vec.Vec Kernel.env.Rule) (hc : ∀ c ∈ cs, c.val.length = 3)
    (hlen : rules.val.length + cs.length ≤ Usize.max) :
    Kernel.snapshot.decode.decode_decl_entry_loop { chunks := cs, remainder := rem } image i r p rules s
        s1 i1 i2 i3 i4 i5 i6 i7 i8 =
      Result.ok (alloc.vec.Vec.from (rules.val ++ (cs.map (·.val)).map ruleOf) (by simp; omega)) := by
  obtain ⟨v, hv, hvv⟩ := decl_loop image i r p s s1 i1 i2 i3 i4 i5 i6 i7 i8 cs rem rules hc hlen
  rw [hv]
  congr 1
  obtain ⟨sl⟩ := v
  have hsl : sl.val = rules.val ++ (cs.map (·.val)).map ruleOf := hvv
  have e : ∀ (a b : List Kernel.env.Rule) (ha : a.length ≤ Usize.max) (hb : b.length ≤ Usize.max),
      a = b → Slice.from a ha = Slice.from b hb := by
    intro a b ha hb h; subst h; rfl
  change (⟨sl⟩ : alloc.vec.Vec Kernel.env.Rule) = ⟨Slice.from _ _⟩
  congr 1
  exact (Slice.val_from sl sl.property).symm.trans (e _ _ _ _ hsl)

/-- `chunks_exact(3)` of `3 * n` words. -/
theorem chunks_exact3 (sw : Slice U32) (n : Nat) (hlen : sw.val.length = 3 * n) :
    ∃ cs rem, core.slice.Slice.chunks_exact sw 3#usize = Result.ok { chunks := cs, remainder := rem } ∧
      cs.map (·.val) = (List.range n).map (fun k => sw.val.slice (3 * k) (3 * k + 3)) := by
  unfold core.slice.Slice.chunks_exact
  rw [dite_eq_left (by rw [usize_lit_val]; decide)]
  refine ⟨_, _, rfl, ?_⟩
  have key : ∀ (L : List (List U32)) (f : {x // x ∈ L} → Slice U32), (∀ x, (f x).val = x.1) →
      (L.attach.map f).map (·.val) = L := by
    intro L f hf
    rw [List.map_map]
    conv => rhs; rw [← List.attach_map_subtype_val L]
    congr 1
    funext x
    exact hf x
  rw [key _ _ (fun x => by obtain ⟨x, hx⟩ := x; exact Slice.from_val _ _)]
  change (List.toChunksExact 3 (by decide) sw.val).1 = _
  rw [chunks3 n sw.val hlen]

theorem usize_max_64 (w64 : System.Platform.numBits = 64) : Usize.max = 2 ^ 64 - 1 := by
  have hs := usize_size_64 w64
  have : UScalar.size .Usize = Usize.max + 1 := by
    simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
    have hpos : 0 < 2 ^ Usize.numBits := by positivity
    omega
  omega

theorem u32max_eq : U32.max = 2 ^ 32 - 1 := by
  simp [U32.max, U32.numBits]

theorem u8_ofNat_eq {a : U8} {x : Nat} (hx : x < 256) (h : UInt8.ofNat a.val = UInt8.ofNat x) :
    a.val = x := by
  have ha : a.val < 256 := by have := a.hBounds; simpa [UScalarTy.numBits] using this
  have := congrArg UInt8.toNat h
  simp only [UInt8.toNat_ofNat'] at this
  omega

/-- The extracted UTF-8 check consumes one encoded character. -/
theorem utf8Error_char (c : Char) (l1 l2 : List U8)
    (h : l1.map (fun b => UInt8.ofNat b.val) = String.utf8EncodeChar c) (off : Nat) :
    StdModel.utf8Error (l1 ++ l2) off = StdModel.utf8Error l2 (off + l1.length) := by
  have hv : c.val.toNat < 0xd800 ∨ (0xdfff < c.val.toNat ∧ c.val.toNat < 0x110000) := c.valid
  unfold String.utf8EncodeChar at h
  dsimp only at h
  split at h
  · rcases l1 with _ | ⟨a, _ | ⟨x, rest⟩⟩ <;>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, reduceCtorEq, and_false] at h
    have ha := u8_ofNat_eq (by omega) h
    rw [List.cons_append, List.nil_append, StdModel.utf8Error.eq_def]
    simp only
    rw [ite_eq_left (by omega)]
    rfl
  split at h
  · rcases l1 with _ | ⟨a, _ | ⟨b, _ | ⟨x, rest⟩⟩⟩ <;>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, reduceCtorEq, and_false] at h
    obtain ⟨h1, h2⟩ := h
    have ha := u8_ofNat_eq (by omega) h1
    have hb := u8_ofNat_eq (by omega) h2
    rw [List.cons_append, List.cons_append, List.nil_append, StdModel.utf8Error.eq_def]
    simp only
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [ite_eq_left (by omega)]
    rfl
  split at h
  · rcases l1 with _ | ⟨a, _ | ⟨b, _ | ⟨e, _ | ⟨x, rest⟩⟩⟩⟩ <;>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, reduceCtorEq, and_false] at h
    obtain ⟨h1, h2, h3⟩ := h
    have ha := u8_ofNat_eq (by omega) h1
    have hb := u8_ofNat_eq (by omega) h2
    have he := u8_ofNat_eq (by omega) h3
    rw [List.cons_append, List.cons_append, List.cons_append, List.nil_append,
      StdModel.utf8Error.eq_def]
    simp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [ite_eq_left (by split_ifs <;> omega)]
    rw [ite_eq_left (by omega)]
    rfl
  · rcases l1 with _ | ⟨a, _ | ⟨b, _ | ⟨e, _ | ⟨f, _ | ⟨x, rest⟩⟩⟩⟩⟩ <;>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, reduceCtorEq, and_false] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have ha := u8_ofNat_eq (by omega) h1
    have hb := u8_ofNat_eq (by omega) h2
    have he := u8_ofNat_eq (by omega) h3
    have hf := u8_ofNat_eq (by omega) h4
    rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
      StdModel.utf8Error.eq_def]
    simp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [ite_eq_left (by split_ifs <;> omega)]
    rw [ite_eq_left (by omega)]
    rw [ite_eq_left (by omega)]
    rfl

theorem utf8Error_of_encode : ∀ (m : List Char) (l : List U8) (off : Nat),
    l.map (fun b => UInt8.ofNat b.val) = m.flatMap String.utf8EncodeChar →
      StdModel.utf8Error l off = none
  | [], l, off, h => by
    have : l = [] := by simpa using h
    subst this; rfl
  | c :: m, l, off, h => by
    rw [List.flatMap_cons] at h
    have hk := congrArg (List.take (String.utf8EncodeChar c).length) h
    have hd := congrArg (List.drop (String.utf8EncodeChar c).length) h
    rw [List.take_left, ← List.map_take] at hk
    rw [List.drop_left, ← List.map_drop] at hd
    rw [← List.take_append_drop (String.utf8EncodeChar c).length l, utf8Error_char c _ _ hk]
    exact utf8Error_of_encode m _ _ hd

/-- Lean's UTF-8 reading accepts only what the extracted check accepts. -/
theorem utf8Error_of_fromUTF8 (l : List U8) {t : String}
    (h : String.fromUTF8? (ByteArray.mk (l.map (fun b => UInt8.ofNat b.val)).toArray) = some t)
    (off : Nat) : StdModel.utf8Error l off = none := by
  unfold String.fromUTF8? at h
  split at h
  · rename_i hv
    obtain ⟨m, hm⟩ := hv
    apply utf8Error_of_encode m l off
    have := congrArg (fun b : ByteArray => b.data.toList) hm
    simpa [List.utf8Encode] using this
  · cases h

/-- `String::from_utf8(bytes.to_vec()).expect(..)`: the reading's `utf8`. -/
theorem utf8_matches {γ δ : Type} (s : Slice U8) (msg : Str) {f : String → Result γ}
    {g : String → Option δ} {S : γ → δ → Prop} (hfg : ∀ t, Matches (f t) (g t) S) :
    Matches (do
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        let r1 ← alloc.string.String.from_utf8 v
        let s1 ← core.result.Result.expect Kernel.alloc.string.FromUtf8Error.Insts.CoreFmtDebug r1 msg
        f s1)
      (do let t ← utf8 (s.val.map (fun x => UInt8.ofNat x.val)); g t) S := by
  obtain ⟨v, hv, hs⟩ := spec_eq_ok (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (fun _ _ => rfl))
  subst hs
  rw [hv, Std.bind_ok]
  unfold alloc.string.String.from_utf8 core.str.converts.from_utf8
  simp only [Std.bind_ok]
  have hd : (alloc.vec.Vec.deref v).val = v.slice.val := by simp [alloc.vec.Vec.deref, Slice.from_val]; rfl
  unfold utf8
  cases he : StdModel.utf8Error (alloc.vec.Vec.deref v).val 0 with
  | none =>
    simp only [StdModel.stringOfStr, hd]
    cases hu : String.fromUTF8? (ByteArray.mk (v.slice.val.map (fun b => UInt8.ofNat b.val)).toArray) with
    | none =>
      simp only [Std.bind_fail]
      exact Matches.fail
    | some t =>
      simp only [Std.bind_ok, core.result.Result.expect]
      exact hfg t
  | some e =>
    simp only [Std.bind_ok, core.result.Result.expect, Std.bind_fail]
    cases hu : String.fromUTF8? (ByteArray.mk (v.slice.val.map (fun b => UInt8.ofNat b.val)).toArray) with
    | none => exact Matches.fail
    | some t =>
      rw [hd] at he
      rw [utf8Error_of_fromUTF8 _ hu 0] at he
      cases he

private theorem matches_flag {α β : Type} (w : U32) {f : Bool → Result α} {o : Option β}
    {R : α → β → Prop} (h : Matches (f (decide (w.val ≠ 0))) o R) :
    Matches (do
      let b ← Kernel.snapshot.decode.decode_decl_entry.closure.Insts.CoreOpsFunctionFnTupleU32Bool.call () w
      f b) (if w.val > 1 then none else o) R := by
  unfold Kernel.snapshot.decode.decode_decl_entry.closure.Insts.CoreOpsFunctionFnTupleU32Bool.call
  by_cases hle : w.val ≤ 1
  · have hw : (w <= 1#u32) = true := by simp [UScalar.le_equiv]; exact hle
    have hgt : ¬ w.val > 1 := by omega
    simp only [massert, hw, ↓reduceIte, Std.bind_ok, hgt, bne_zero]
    exact h
  · have hw : (w <= 1#u32) = false := by simp [UScalar.le_equiv]; omega
    have hgt : w.val > 1 := by omega
    simp only [massert, hw, Bool.false_eq_true, ↓reduceIte, Std.bind_fail, hgt]
    exact Matches.fail

/-- The kind payload of a declaration record: the reading's `decodeKind` as a kernel kind. -/
theorem kind_matches (w64 : System.Platform.numBits = 64) {all : Slice U8} {d : Directory}
    {image : alloc.sync.Arc Kernel.flat.Image} (hL : Loaded all d image) (i : Usize)
    (r p : Slice U32) (i1 i2 i3 : U32) :
    Matches (open Kernel in
      match i3 with
      | 0#uscalar => Result.ok env.Kind.Axiom
      | 1#uscalar =>
        do
        let i4 ← Slice.index_usize p 0#usize
        let i5 ← Slice.index_usize p 1#usize
        match i5 with
        | 0#uscalar => Result.ok (env.Kind.Definition i4 env.Hints.Opaque)
        | 1#uscalar => Result.ok (env.Kind.Definition i4 env.Hints.Abbrev)
        | 2#uscalar =>
          let i6 ← Slice.index_usize p 2#usize
          Result.ok (env.Kind.Definition i4 (env.Hints.Regular i6))
        | _ => Result.fail Error.panic
      | 2#uscalar => Result.ok env.Kind.Opaque
      | 3#uscalar =>
        do
        let i5 ← Slice.index_usize p 0#usize
        let i6 ← lift (UScalar.cast .Usize i5)
        let i7 ← Slice.index_usize p 1#usize
        let i8 ← lift (UScalar.cast .Usize i7)
        let i9 ← Slice.index_usize p 2#usize
        let b ←
          snapshot.decode.decode_decl_entry.closure.Insts.CoreOpsFunctionFnTupleU32Bool.call
            () i9
        let i10 ← Slice.index_usize p 3#usize
        let i11 ← Slice.index_usize p 4#usize
        let s ← snapshot.decode.words image i10 i11
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
        let i12 ← Slice.index_usize p 5#usize
        let i13 ← Slice.index_usize p 6#usize
        let s1 ← snapshot.decode.words image i12 i13
        let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
        let i14 ← Slice.index_usize p 7#usize
        let i15 ← lift (UScalar.cast .Usize i14)
        let i16 ← Slice.index_usize p 8#usize
        let i17 ← Slice.index_usize p 9#usize
        let i18 ← Slice.index_usize p 10#usize
        let b1 ←
          snapshot.decode.decode_decl_entry.closure.Insts.CoreOpsFunctionFnTupleU32Bool.call
            () i18
        let i19 ← Slice.index_usize p 11#usize
        let b2 ←
          snapshot.decode.decode_decl_entry.closure.Insts.CoreOpsFunctionFnTupleU32Bool.call
            () i19
        let i20 ← Slice.index_usize p 12#usize
        let b3 ←
          snapshot.decode.decode_decl_entry.closure.Insts.CoreOpsFunctionFnTupleU32Bool.call
            () i20
        let i21 ← Slice.index_usize p 13#usize
        let b4 ←
          snapshot.decode.decode_decl_entry.closure.Insts.CoreOpsFunctionFnTupleU32Bool.call
            () i21
        let i22 ← Slice.index_usize p 14#usize
        let b5 ←
          snapshot.decode.decode_decl_entry.closure.Insts.CoreOpsFunctionFnTupleU32Bool.call
            () i22
        Result.ok (env.Kind.Inductive i6 i8 v b i15 v1 i16 i17
          b1 b2 b3 b4 b5)
      | 4#uscalar =>
        do
        let i4 ← Slice.index_usize p 0#usize
        let i5 ← Slice.index_usize p 1#usize
        let i6 ← lift (UScalar.cast .Usize i5)
        let i7 ← Slice.index_usize p 2#usize
        let i8 ← lift (UScalar.cast .Usize i7)
        Result.ok (env.Kind.Constructor i4 i6 i8)
      | 5#uscalar =>
        do
        let i4 ← Slice.index_usize p 7#usize
        let i5 ← lift (UScalar.cast .Usize i4)
        let rules := alloc.vec.Vec.with_capacity env.Rule i5
        let i6 ← Slice.index_usize p 6#usize
        let count ← Slice.index_usize p 7#usize
        let o ← lift (U32.checked_mul count 3#u32)
        let i7 ← core.option.Option.expect o (toStr "rule count overflow")
        let s ← snapshot.decode.words image i6 i7
        let iter ← core.slice.Slice.chunks_exact s 3#usize
        let rules1 ←
          snapshot.decode.decode_decl_entry_loop iter image i r p rules s (toStr
            "rule count overflow") i4 i6 count i3 i3 i1 i2 flat.DECLS
        let i8 ← Slice.index_usize p 0#usize
        let i9 ← lift (UScalar.cast .Usize i8)
        let i10 ← Slice.index_usize p 1#usize
        let i11 ← lift (UScalar.cast .Usize i10)
        let i12 ← Slice.index_usize p 2#usize
        let i13 ← lift (UScalar.cast .Usize i12)
        let i14 ← Slice.index_usize p 3#usize
        let i15 ← lift (UScalar.cast .Usize i14)
        let i16 ← Slice.index_usize p 4#usize
        let i17 ← Slice.index_usize p 5#usize
        Result.ok (env.Kind.Recursor i9 i11 i13 i15 rules1 (i16 != 0#u32) i17)
      | 6#uscalar =>
        do
        let i4 ← Slice.index_usize p 0#usize
        let i5 ← Slice.index_usize p 1#usize
        let i6 ← Slice.index_usize p 2#usize
        let s ← snapshot.decode.bytes image i4 i5 i6
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        let r1 ← alloc.string.String.from_utf8 v
        let s1 ←
          core.result.Result.expect alloc.string.FromUtf8Error.Insts.CoreFmtDebug
            r1 (toStr "base quotient UTF-8")
        Result.ok (env.Kind.Quot s1)
      | _ => Result.fail Error.panic)
      (decodeKind (bytesOf all) d i3.val (p.val.map (·.val))) (fun k kv => kindK kv = some k) := by
  unfold decodeKind
  split
  · exact Matches.pure rfl
  · -- definition
    simp only [uscalar_mk_val, show (1#32 : BitVec 32).toNat = 1 from rfl]
    refine Matches.congr_o (o' := do
        let l0 ← idx (p.val.map (·.val)) 0
        let l1 ← idx (p.val.map (·.val)) 1
        match l1 with
        | 0 => pure (.definition l0 .opaque)
        | 1 => pure (.definition l0 .abbrev)
        | 2 => do let l2 ← idx (p.val.map (·.val)) 2; pure (.definition l0 (.regular l2))
        | _ => none) ?_ ?_
    · generalize idx (p.val.map (·.val)) 0 = o0
      generalize idx (p.val.map (·.val)) 1 = o1
      generalize idx (p.val.map (·.val)) 2 = o2
      rcases o0 with _ | a <;> rcases o1 with _ | (_ | _ | _ | b) <;> rcases o2 with _ | c <;> rfl
    apply Matches.bind (index_lit_matches p 0#usize 0 rfl)
    intro a _ _ ha; subst ha
    apply Matches.bind (index_lit_matches p 1#usize 1 rfl)
    intro b _ _ hb; subst hb
    split
    · exact Matches.pure (by simp [kindK, hintsK, u32_val_some])
    · exact Matches.pure (by simp [kindK, hintsK, u32_val_some])
    · apply Matches.bind (index_lit_matches p 2#usize 2 rfl)
      intro c _ _ hc; subst hc
      exact Matches.pure (by simp [kindK, hintsK, u32_val_some])
    · rename_i h0 h1 h2
      have hv : 3 ≤ b.val := by
        by_contra hc
        have : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
        rcases this with h | h | h
        · exact h0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        · exact h1 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        · exact h2 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      split <;> first | omega | exact Matches.fail
  · exact Matches.pure rfl
  · -- inductive former
    simp only [uscalar_mk_val, show (3#32 : BitVec 32).toNat = 3 from rfl, lift, Std.bind_ok]
    apply Matches.bind (index_lit_matches p 0#usize 0 rfl); intro a0 _ _ h; subst h
    apply Matches.bind (index_lit_matches p 1#usize 1 rfl); intro a1 _ _ h; subst h
    apply Matches.bind (index_lit_matches p 2#usize 2 rfl); intro a2 _ _ h; subst h
    apply matches_flag a2
    apply Matches.bind (index_lit_matches p 3#usize 3 rfl); intro a3 _ _ h; subst h
    apply Matches.bind (index_lit_matches p 4#usize 4 rfl); intro a4 _ _ h; subst h
    apply Matches.bind (words_matches w64 hL a3 a4); intro s1 _ _ h; subst h
    obtain ⟨v1, hv1, hk1⟩ := to_vec_u32 s1
    simp only [hv1, Std.bind_ok]
    apply Matches.bind (index_lit_matches p 5#usize 5 rfl); intro a5 _ _ h; subst h
    apply Matches.bind (index_lit_matches p 6#usize 6 rfl); intro a6 _ _ h; subst h
    apply Matches.bind (words_matches w64 hL a5 a6); intro s2 _ _ h; subst h
    obtain ⟨v2, hv2, hk2⟩ := to_vec_u32 s2
    simp only [hv2, Std.bind_ok]
    apply Matches.bind (index_lit_matches p 7#usize 7 rfl); intro a7 _ _ h; subst h
    apply Matches.bind (index_lit_matches p 8#usize 8 rfl); intro a8 _ _ h; subst h
    apply Matches.bind (index_lit_matches p 9#usize 9 rfl); intro a9 _ _ h; subst h
    apply Matches.bind (index_lit_matches p 10#usize 10 rfl); intro a10 _ _ h; subst h
    apply matches_flag a10
    apply Matches.bind (index_lit_matches p 11#usize 11 rfl); intro a11 _ _ h; subst h
    apply matches_flag a11
    apply Matches.bind (index_lit_matches p 12#usize 12 rfl); intro a12 _ _ h; subst h
    apply matches_flag a12
    apply Matches.bind (index_lit_matches p 13#usize 13 rfl); intro a13 _ _ h; subst h
    apply matches_flag a13
    apply Matches.bind (index_lit_matches p 14#usize 14 rfl); intro a14 _ _ h; subst h
    apply matches_flag a14
    exact Matches.pure (by
      simp [kindK, u32_val_some, usize_cast_some w64, hk1, hk2])
  · -- constructor
    simp only [lift, Std.bind_ok]
    apply Matches.bind (index_lit_matches p 0#usize 0 rfl)
    intro a _ _ ha; subst ha
    apply Matches.bind (index_lit_matches p 1#usize 1 rfl)
    intro b _ _ hb; subst hb
    apply Matches.bind (index_lit_matches p 2#usize 2 rfl)
    intro c _ _ hc; subst hc
    exact Matches.pure (by simp [kindK, u32_val_some, usize_cast_some w64])
  · -- recursor
    simp only [uscalar_mk_val, show (5#32 : BitVec 32).toNat = 5 from rfl, lift, Std.bind_ok]
    apply Matches.bind_return (index_lit_matches p 7#usize 7 rfl); intro n _ read _ h; subst h
    simp only [read, Std.bind_ok]
    apply Matches.bind (index_lit_matches p 6#usize 6 rfl); intro off _ _ h; subst h
    have hmul := U32.checked_mul_bv_spec n 3#u32
    have h3 : (3#u32 : U32).val = 3 := rfl
    rcases hm : n.checked_mul 3#u32 with _ | m
    · rw [hm, u32max_eq, h3] at hmul
      simp only [core.option.Option.expect, ofOption, Std.bind_fail]
      rw [ite_eq_left (by omega)]
      exact Matches.fail
    rw [hm] at hmul
    obtain ⟨-, hmv, -⟩ := hmul
    rw [h3] at hmv
    have hmb : m.val < 2 ^ 32 := by have := m.hBounds; simpa [UScalarTy.numBits] using this
    simp only [core.option.Option.expect, ofOption, Std.bind_ok]
    rw [ite_eq_right (by omega), ← hmv]
    apply Matches.bind (words_matches w64 hL off m); intro sw ws hws hsw; subst hsw
    have hswl : sw.val.length = 3 * n.val := by
      have := mapM_option_length _ _ _ (by
        unfold poolWords u32Slice at hws
        split at hws
        · exact hws
        · cases hws)
      simp at this; omega
    obtain ⟨cs, rem, hcs, hcsv⟩ := chunks_exact3 sw n.val hswl
    rw [hcs, Std.bind_ok]
    have hall : ∀ c ∈ cs, c.val.length = 3 := by
      intro c hc
      have : c.val ∈ cs.map (·.val) := List.mem_map_of_mem hc
      rw [hcsv, List.mem_map] at this
      obtain ⟨k, hk, hck⟩ := this
      rw [List.mem_range] at hk
      rw [← hck]; simp [List.slice]; omega
    have hcsl : cs.length = n.val := by
      have := congrArg List.length hcsv; simpa using this
    have hnb : n.val < 2 ^ 32 := by have := n.hBounds; simpa [UScalarTy.numBits] using this
    rw [decl_loop_eq image i r p sw _ n off n _ _ i1 i2 _ cs rem _ hall ?_, Std.bind_ok]
    swap
    · simp [alloc.vec.Vec.with_capacity, hcsl, usize_max_64 w64]; omega
    rw [mapM_some_map _ (fun k => (⟨(sw.val[3 * k]!).val, (sw.val[3 * k + 1]!).val,
        (sw.val[3 * k + 2]!).val⟩ : SessionTheory.RuleView Nat)) _ (fun k hk => by
      rw [List.mem_range] at hk
      simp only [idx_map_eq, dite_eq_left (show 3 * k < sw.val.length by omega),
        dite_eq_left (show 3 * k + 1 < sw.val.length by omega),
        dite_eq_left (show 3 * k + 2 < sw.val.length by omega)]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show 3 * k < sw.val.length by omega),
        List.getElem?_eq_getElem (show 3 * k + 1 < sw.val.length by omega),
        List.getElem?_eq_getElem (show 3 * k + 2 < sw.val.length by omega)])]
    apply Matches.bind (index_lit_matches p 0#usize 0 rfl); intro a0 _ _ h; subst h
    apply Matches.bind (index_lit_matches p 1#usize 1 rfl); intro a1 _ _ h; subst h
    apply Matches.bind (index_lit_matches p 2#usize 2 rfl); intro a2 _ _ h; subst h
    apply Matches.bind (index_lit_matches p 3#usize 3 rfl); intro a3 _ _ h; subst h
    apply Matches.bind (index_lit_matches p 4#usize 4 rfl); intro a4 _ _ h; subst h
    apply Matches.bind (index_lit_matches p 5#usize 5 rfl); intro a5 _ _ h; subst h
    apply Matches.pure
    have hrule : ∀ k ∈ List.range n.val, ruleOf (sw.val.slice (3 * k) (3 * k + 3)) =
        { ctor := sw.val[3 * k]!, nfields := UScalar.cast .Usize sw.val[3 * k + 1]!,
          rhs := sw.val[3 * k + 2]! } := by
      intro k hk
      rw [List.mem_range] at hk
      simp only [ruleOf, List.getElem!_eq_getElem?_getD, slice_getElem? _ _ _ _ (show 0 < 3 * k + 3 - 3 * k by omega),
        slice_getElem? _ _ _ _ (show 1 < 3 * k + 3 - 3 * k by omega),
        slice_getElem? _ _ _ _ (show 2 < 3 * k + 3 - 3 * k by omega), Nat.add_zero]
    have hL : (alloc.vec.Vec.with_capacity Kernel.env.Rule (UScalar.cast .Usize n)).val ++
        (cs.map (·.val)).map ruleOf = (List.range n.val).map (fun k =>
          ({ ctor := sw.val[3 * k]!, nfields := UScalar.cast .Usize sw.val[3 * k + 1]!,
             rhs := sw.val[3 * k + 2]! } : Kernel.env.Rule)) := by
      rw [hcsv]
      simp only [alloc.vec.Vec.with_capacity, List.map_map]
      rw [show (alloc.vec.Vec.new Kernel.env.Rule).val = [] from rfl, List.nil_append]
      exact List.map_congr_left hrule
    have hvec : ∀ (a b : List Kernel.env.Rule) (ha : a.length ≤ Usize.max) (hb : b.length ≤ Usize.max),
        a = b → alloc.vec.Vec.from a ha = alloc.vec.Vec.from b hb := by
      intro a b ha hb h; subst h; rfl
    rw [hvec _ _ _ (by simp; rw [usize_max_64 w64]; omega) hL]
    simp [kindK, u32_val_some, usize_cast_some w64, bne_zero, vec?, List.mapM_map]
    rw [mapM_some_map _ (fun k => (⟨(sw.val[3 * k]?).getD default,
        UScalar.cast .Usize ((sw.val[3 * k + 1]?).getD default),
        (sw.val[3 * k + 2]?).getD default⟩ : Kernel.env.Rule)) _
      (fun k _ => by simp [u32_val_some, usize_cast_some w64])]
    simp only [Option.bind_some]
    rw [dite_eq_left (by simp; rw [usize_max_64 w64]; omega)]
    rfl
  · -- quotient
    simp only [uscalar_mk_val, show (6#32 : BitVec 32).toNat = 6 from rfl]
    apply Matches.bind (index_lit_matches p 0#usize 0 rfl); intro a0 _ _ h; subst h
    apply Matches.bind (index_lit_matches p 1#usize 1 rfl); intro a1 _ _ h; subst h
    apply Matches.bind (index_lit_matches p 2#usize 2 rfl); intro a2 _ _ h; subst h
    apply Matches.bind (bytes_matches w64 hL a0 a1 a2); intro sb _ _ h; subst h
    exact utf8_matches sb _ (fun t => Matches.pure rfl)
  · rename_i h0 h1 h2 h3 h4 h5 h6
    have hv : 7 ≤ i3.val := by
      by_contra hc
      have : i3.val = 0 ∨ i3.val = 1 ∨ i3.val = 2 ∨ i3.val = 3 ∨ i3.val = 4 ∨ i3.val = 5 ∨
        i3.val = 6 := by omega
      rcases this with h | h | h | h | h | h | h
      · exact h0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact h1 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact h2 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact h3 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact h4 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact h5 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact h6 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    split <;> first | omega | exact Matches.fail

theorem u128_val_some (x : U128) : u128? x.val = some x := by
  have hx : x.val < 2 ^ 128 := by have := x.hBounds; simpa [UScalarTy.numBits] using this
  unfold u128?
  rw [dite_eq_left hx]
  exact congrArg some (UScalar.eq_of_val_eq (by simp))

/-- One step of the theorem-hash fold: `f << 32 | w`. -/
theorem hash_step_val (f : U128) (w : U32) :
    (Std.UScalar.wrapping_shl_IScalar f 32#i32 ||| UScalar.cast .U128 w).val =
      (f.val * 2 ^ 32 + w.val) % 2 ^ 128 := by
  have hw : w.val < 2 ^ 32 := by have := w.hBounds; simpa [UScalarTy.numBits] using this
  have hc : (UScalar.cast .U128 w).val = w.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hs : (32#i32 : I32).bv.toNat % UScalarTy.U128.numBits = 32 := by decide
  have hshl : (Std.UScalar.wrapping_shl_IScalar f 32#i32).val = f.val * 2 ^ 32 % 2 ^ 128 := by
    simp only [UScalar.val, UScalar.wrapping_shl_IScalar_bv_eq, hs]
    change (f.bv <<< 32).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hm : f.val * 2 ^ 32 % 2 ^ 128 = f.val % 2 ^ 96 * 2 ^ 32 := by
    rw [show (2 : Nat) ^ 128 = 2 ^ 96 * 2 ^ 32 by norm_num, Nat.mul_mod_mul_right]
  rw [UScalar.val_or, hshl, hc, hm, Nat.lor_comm, ← Nat.shiftLeft_eq, or_shl_add _ _ _ hw]
  omega

/-- The theorem-hash fold over a slice's words. -/
theorem hash_fold : ∀ (l : List U32) (acc : U128),
    ∃ acc' : U128, l.foldlM (fun (state : U128 × Kernel.snapshot.decode.decode_decl_entry.closure_1) item =>
        Kernel.snapshot.decode.decode_decl_entry.closure_1.Insts.CoreOpsFunctionFnMutPairU128Shared0U32U128.call_mut
          state.2 (state.1, item)) (acc, ()) = Result.ok (acc', ()) ∧
      acc'.val = (l.map (·.val)).foldl (fun f w => (f * 2 ^ 32 + w) % 2 ^ 128) acc.val
  | [], acc => ⟨acc, rfl, rfl⟩
  | x :: l, acc => by
    obtain ⟨acc', h, hv⟩ := hash_fold l
      (Std.UScalar.wrapping_shl_IScalar acc 32#i32 ||| UScalar.cast .U128 x)
    refine ⟨acc', ?_, ?_⟩
    · have hstep : Kernel.snapshot.decode.decode_decl_entry.closure_1.Insts.CoreOpsFunctionFnMutPairU128Shared0U32U128.call_mut
          () (acc, x) = Result.ok (Std.UScalar.wrapping_shl_IScalar acc 32#i32 ||| UScalar.cast .U128 x, ()) := by
        unfold Kernel.snapshot.decode.decode_decl_entry.closure_1.Insts.CoreOpsFunctionFnMutPairU128Shared0U32U128.call_mut
        simp only [lift, Std.bind_ok, uncurry_apply_pair]
      rw [List.foldlM_cons, hstep, bind_tc_ok]
      exact h
    · rw [hv, hash_step_val]; rfl

theorem mapM_none_of_mem {α β : Type} (f : α → Option β) {x : α} (hf : f x = none) :
    ∀ l : List α, x ∈ l → l.mapM f = none
  | [], h => by cases h
  | y :: l, h => by
    rw [List.mapM_cons]
    rcases List.mem_cons.mp h with rfl | h
    · rw [hf]; rfl
    · cases f y with
      | none => rfl
      | some z => simp [mapM_none_of_mem f hf l h]

/-- A decoded identity suffix as the kernel identity it denotes. -/
def identityK? : Option (SessionTheory.IdentityView Nat) → Option (Option Kernel.env.Identity)
  | none => some none
  | some i => (identityK i).map some

/-- The identity suffix of a declaration record: the reading's `decodeIdentity` as a kernel
identity. -/
theorem identity_matches (w64 : System.Platform.numBits = 64) {all : Slice U8} {d : Directory}
    {image : alloc.sync.Arc Kernel.flat.Image} (hL : Loaded all d image) (identity : Slice U32) :
    Matches (open Kernel in do
      let i4 ← Slice.index_usize identity 0#usize
      match i4 with
      | 0#uscalar => Result.ok none
      | 1#uscalar =>
        do
        let i5 ← Slice.index_usize identity 1#usize
        let tag ← Slice.index_usize identity 0#usize
        let a ←
          lift (alloc.sync.Arc.new (env.Identity.Body i5 (decide (tag = 2#u32))))
        Result.ok (some a)
      | 2#uscalar =>
        do
        let i5 ← Slice.index_usize identity 1#usize
        let tag ← Slice.index_usize identity 0#usize
        let a ←
          lift (alloc.sync.Arc.new (env.Identity.Body i5 (decide (tag = 2#u32))))
        Result.ok (some a)
      | 5#uscalar =>
        do
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) identity
            { start := 1#usize, «end» := 5#usize }
        let i5 ← core.slice.Slice.iter s
        let i6 ←
          core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold
            snapshot.decode.decode_decl_entry.closure_1.Insts.CoreOpsFunctionFnMutPairU128Shared0U32U128
            i5 0#u128 ()
        let a ← lift (alloc.sync.Arc.new (env.Identity.Theorem i6))
        Result.ok (some a)
      | 3#uscalar =>
        do
        let i7 ← Slice.index_usize identity 1#usize
        let i8 ← lift (UScalar.cast .Usize i7)
        let i9 ← Slice.index_usize identity 2#usize
        let i10 ← lift (UScalar.cast .Usize i9)
        let i11 ← Slice.index_usize identity 3#usize
        let i12 ← lift (UScalar.cast .Usize i11)
        let i13 ← Slice.index_usize identity 4#usize
        let b ←
          snapshot.decode.decode_decl_entry.closure_2.Insts.CoreOpsFunctionFnTupleU32Bool.call
            () i13
        let i14 ← Slice.index_usize identity 5#usize
        let i15 ← Slice.index_usize identity 6#usize
        let s ← snapshot.decode.words image i14 i15
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
        let i16 ← Slice.index_usize identity 7#usize
        let i17 ← Slice.index_usize identity 8#usize
        let s1 ← snapshot.decode.words image i16 i17
        let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
        let i18 ← Slice.index_usize identity 9#usize
        let b1 ←
          snapshot.decode.decode_decl_entry.closure_2.Insts.CoreOpsFunctionFnTupleU32Bool.call
            () i18
        let i19 ← Slice.index_usize identity 10#usize
        let b2 ←
          snapshot.decode.decode_decl_entry.closure_2.Insts.CoreOpsFunctionFnTupleU32Bool.call
            () i19
        let i20 ← Slice.index_usize identity 11#usize
        let b3 ←
          snapshot.decode.decode_decl_entry.closure_2.Insts.CoreOpsFunctionFnTupleU32Bool.call
            () i20
        let i21 ← Slice.index_usize identity 12#usize
        let b4 ←
          snapshot.decode.decode_decl_entry.closure_2.Insts.CoreOpsFunctionFnTupleU32Bool.call
            () i21
        let i22 ← Slice.index_usize identity 13#usize
        let b5 ←
          snapshot.decode.decode_decl_entry.closure_2.Insts.CoreOpsFunctionFnTupleU32Bool.call
            () i22
        let i23 ← Slice.index_usize identity 14#usize
        let b6 ←
          snapshot.decode.decode_decl_entry.closure_2.Insts.CoreOpsFunctionFnTupleU32Bool.call
            () i23
        let a ←
          lift (alloc.sync.Arc.new (env.Identity.Inductive i8 i10 v v1 i12 b b1
            b2 b3 b4 b5 b6))
        Result.ok (some a)
      | 4#uscalar =>
        do
        let i5 ← Slice.index_usize identity 1#usize
        let i6 ← Slice.index_usize identity 2#usize
        let i7 ← lift (UScalar.cast .Usize i6)
        let i8 ← Slice.index_usize identity 3#usize
        let i9 ← lift (UScalar.cast .Usize i8)
        let i10 ← Slice.index_usize identity 4#usize
        let a ←
          lift (alloc.sync.Arc.new (env.Identity.Constructor i5 i7 i9 (i10 !=
            0#u32)))
        Result.ok (some a)
      | _ => Result.fail Error.panic)
      (decodeIdentity (bytesOf all) d (identity.val.map (·.val)))
      (fun x y => identityK? y = some x) := by
  unfold decodeIdentity
  apply Matches.bind_return (index_lit_matches identity 0#usize 0 rfl)
  intro t _ read _ h; subst h
  simp only [read, Std.bind_ok]
  split
  · exact Matches.pure rfl
  · simp only [uscalar_mk_val, show (1#32 : BitVec 32).toNat = 1 from rfl, lift, Std.bind_ok,
      alloc.sync.Arc.new]
    apply Matches.bind (index_lit_matches identity 1#usize 1 rfl); intro a _ _ h; subst h
    exact Matches.pure (by simp (config := {decide := true}) [identityK?, identityK, u32_val_some])
  · simp only [uscalar_mk_val, show (2#32 : BitVec 32).toNat = 2 from rfl, lift, Std.bind_ok,
      alloc.sync.Arc.new]
    apply Matches.bind (index_lit_matches identity 1#usize 1 rfl); intro a _ _ h; subst h
    exact Matches.pure (by simp (config := {decide := true}) [identityK?, identityK, u32_val_some])
  · -- theorem hash
    simp only [uscalar_mk_val, show (5#32 : BitVec 32).toNat = 5 from rfl,
      core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
    have h1 : (1#usize : Usize).val = 1 := rfl
    have h5 : (5#usize : Usize).val = 5 := rfl
    have hlen' : identity.length = identity.val.length := rfl
    by_cases hl : 5 ≤ identity.val.length
    · rw [ite_eq_left (by simp only [UScalar.le_equiv, h1, h5, hlen']; omega)]
      simp only [Std.bind_ok, core.slice.Slice.iter,
        core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold, List.drop_zero,
        Slice.from_val, h1, h5]
      obtain ⟨acc, hacc, hval⟩ := hash_fold (identity.val.slice 1 5) 0#u128
      rw [hacc]
      simp only [Std.bind_ok, lift, alloc.sync.Arc.new, uncurry_apply_pair]
      rw [mapM_some_map _ (fun k => (identity.val[k + 1]!).val) _ (fun k hk => by
        rw [List.mem_range] at hk
        rw [idx_map_eq, dite_eq_left (by omega)]
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show k + 1 < identity.val.length by omega)])]
      apply Matches.pure
      simp only [identityK?, identityK]
      have hf : (List.map (fun k => (identity.val[k + 1]!).val) (List.range 4)).foldl
          (fun f w => (f * 2 ^ 32 + w) % 2 ^ 128) 0 = acc.val := by
        have hs : identity.val.slice 1 5 = (List.range 4).map (fun k => identity.val[1 + k]!) :=
          slice_range identity.val 1 4 (by omega)
        rw [hval, hs, List.map_map]
        congr 1
      rw [hf, u128_val_some]
      rfl
    · rw [ite_eq_right (by simp only [UScalar.le_equiv, h1, h5, hlen']; omega), Std.bind_fail,
        mapM_none_of_mem _ (x := 3) (by rw [idx_map_eq, dite_eq_right (by omega)]) _ (by simp)]
      exact Matches.fail
  · simp only [uscalar_mk_val, show (3#32 : BitVec 32).toNat = 3 from rfl, lift, Std.bind_ok,
      alloc.sync.Arc.new]
    apply Matches.bind (index_lit_matches identity 1#usize 1 rfl); intro a1 _ _ h; subst h
    apply Matches.bind (index_lit_matches identity 2#usize 2 rfl); intro a2 _ _ h; subst h
    apply Matches.bind (index_lit_matches identity 3#usize 3 rfl); intro a3 _ _ h; subst h
    apply Matches.bind (index_lit_matches identity 4#usize 4 rfl); intro a4 _ _ h; subst h
    apply matches_flag a4
    apply Matches.bind (index_lit_matches identity 5#usize 5 rfl); intro a5 _ _ h; subst h
    apply Matches.bind (index_lit_matches identity 6#usize 6 rfl); intro a6 _ _ h; subst h
    apply Matches.bind (words_matches w64 hL a5 a6); intro s1 _ _ h; subst h
    obtain ⟨v1, hv1, hk1⟩ := to_vec_u32 s1
    simp only [hv1, Std.bind_ok]
    apply Matches.bind (index_lit_matches identity 7#usize 7 rfl); intro a7 _ _ h; subst h
    apply Matches.bind (index_lit_matches identity 8#usize 8 rfl); intro a8 _ _ h; subst h
    apply Matches.bind (words_matches w64 hL a7 a8); intro s2 _ _ h; subst h
    obtain ⟨v2, hv2, hk2⟩ := to_vec_u32 s2
    simp only [hv2, Std.bind_ok]
    apply Matches.bind (index_lit_matches identity 9#usize 9 rfl); intro a9 _ _ h; subst h
    apply matches_flag a9
    apply Matches.bind (index_lit_matches identity 10#usize 10 rfl); intro a10 _ _ h; subst h
    apply matches_flag a10
    apply Matches.bind (index_lit_matches identity 11#usize 11 rfl); intro a11 _ _ h; subst h
    apply matches_flag a11
    apply Matches.bind (index_lit_matches identity 12#usize 12 rfl); intro a12 _ _ h; subst h
    apply matches_flag a12
    apply Matches.bind (index_lit_matches identity 13#usize 13 rfl); intro a13 _ _ h; subst h
    apply matches_flag a13
    apply Matches.bind (index_lit_matches identity 14#usize 14 rfl); intro a14 _ _ h; subst h
    apply matches_flag a14
    exact Matches.pure (by
      simp [identityK?, identityK, usize_cast_some w64, hk1, hk2])
  · simp only [uscalar_mk_val, show (4#32 : BitVec 32).toNat = 4 from rfl, lift, Std.bind_ok,
      alloc.sync.Arc.new]
    apply Matches.bind (index_lit_matches identity 1#usize 1 rfl); intro a1 _ _ h; subst h
    apply Matches.bind (index_lit_matches identity 2#usize 2 rfl); intro a2 _ _ h; subst h
    apply Matches.bind (index_lit_matches identity 3#usize 3 rfl); intro a3 _ _ h; subst h
    apply Matches.bind (index_lit_matches identity 4#usize 4 rfl); intro a4 _ _ h; subst h
    exact Matches.pure (by
      simp [identityK?, identityK, u32_val_some, usize_cast_some w64, bne_zero])
  · rename_i h0 h1 h2 h5 h3 h4
    have hv : t.val ≥ 6 ∨ t.val = 5 → t.val ≥ 6 := by
      intro h
      rcases h with h | h
      · exact h
      · exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h5
    have hv : 6 ≤ t.val := by
      by_contra hc
      have : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ t.val = 4 ∨ t.val = 5 := by omega
      rcases this with h | h | h | h | h | h
      · exact h0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact h1 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact h2 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact h3 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact h4 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact h5 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    split <;> first | omega | exact Matches.fail

theorem decodeKind_tag {b : ByteArray} {d : Directory} {tag : Nat} {p : List Nat}
    {kv : SessionTheory.KindView Nat} (h : decodeKind b d tag p = some kv) : tag ≤ 6 := by
  unfold decodeKind at h
  split at h <;> first | omega | simp at h

/-- The identity prefix of a kind tag. -/
theorem prefix_matches (i3 : U32) (h : i3.val ≤ 6) :
    Matches (open Kernel in
      match i3 with
      | 0#uscalar => Result.ok 0#usize
      | 2#uscalar => Result.ok 0#usize
      | 1#uscalar => Result.ok 3#usize
      | 4#uscalar => Result.ok 3#usize
      | 6#uscalar => Result.ok 3#usize
      | 3#uscalar => Result.ok 15#usize
      | 5#uscalar => Result.ok 8#usize
      | _ => Result.fail Error.panic)
      (some (identityPrefix i3.val)) (fun x n => x.val = n) := by
  split <;> first
    | exact Matches.pure rfl
    | (rename_i h0 h2 h1 h4 h6 h3 h5
       exfalso
       have : i3.val = 0 ∨ i3.val = 1 ∨ i3.val = 2 ∨ i3.val = 3 ∨ i3.val = 4 ∨ i3.val = 5 ∨
         i3.val = 6 := by omega
       rcases this with h | h | h | h | h | h | h
       · exact h0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
       · exact h1 (UScalar.eq_of_val_eq (by rw [h]; rfl))
       · exact h2 (UScalar.eq_of_val_eq (by rw [h]; rfl))
       · exact h3 (UScalar.eq_of_val_eq (by rw [h]; rfl))
       · exact h4 (UScalar.eq_of_val_eq (by rw [h]; rfl))
       · exact h5 (UScalar.eq_of_val_eq (by rw [h]; rfl))
       · exact h6 (UScalar.eq_of_val_eq (by rw [h]; rfl)))

theorem and_not3_bv (x : BitVec 32) : x &&& ~~~3#32 = (x >>> 2) <<< 2 := by
  ext i hi
  have h3 : (3#32)[i] = decide (i < 2) := by
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
    exact Nat.testBit_two_pow_sub_one 2 i
  simp only [BitVec.getElem_and, BitVec.getElem_not, h3, BitVec.getElem_shiftLeft,
    BitVec.getElem_ushiftRight]
  by_cases h : i < 2
  · simp [h]
  · simp only [h, decide_false, Bool.not_false, Bool.and_true]
    congr 1
    omega

/-- `flags & !3`: the flag word without its two flag bits. -/
theorem and_not3_val (x : U32) : (x &&& ~~~3#u32).val = x.val / 4 * 4 := by
  have h3 : (~~~3#u32 : U32).bv = ~~~3#32 := rfl
  simp only [UScalar.val, UScalar.bv_and, h3]
  rw [and_not3_bv, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := x.bv.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

theorem flag_bits (x : U32) (h : x.val < 4) :
    (x &&& 1#u32 != 0#u32) = decide (x.val % 2 = 1) ∧
      (x &&& 2#u32 != 0#u32) = decide (x.val / 2 % 2 = 1) := by
  have : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by omega
  rcases this with hv | hv | hv | hv
  · obtain rfl : x = 0#u32 := UScalar.eq_of_val_eq (by rw [hv]; rfl)
    decide
  · obtain rfl : x = 1#u32 := UScalar.eq_of_val_eq (by rw [hv]; rfl)
    decide
  · obtain rfl : x = 2#u32 := UScalar.eq_of_val_eq (by rw [hv]; rfl)
    decide
  · obtain rfl : x = 3#u32 := UScalar.eq_of_val_eq (by rw [hv]; rfl)
    decide

/-- `decode_decl_entry`: the reading's `decodeDecl` as a kernel declaration. -/
theorem decl_matches (w64 : System.Platform.numBits = 64) {all : Slice U8} {d : Directory}
    {img : alloc.sync.Arc Kernel.flat.Image} (hL : Loaded all d img) (i : Usize) :
    Matches (Kernel.snapshot.decode.decode_decl_entry img i)
      (do let kr ← decodeDecl (bytesOf all) d i.val; let dk ← declK kr.2; pure (kr.1, dk))
      (fun x y => x.1.val = y.1 ∧ x.2 = y.2) := by
  have hDw : (d.hi Kernel.flat.DECLS.val - d.lo Kernel.flat.DECLS.val) % 4 = 0 := by
    rw [DECLS_val]; exact section_aligned d DECLS (by decide)
  unfold Kernel.snapshot.decode.decode_decl_entry decodeDecl
  simp only [bind_assoc]
  have hrm := record_matches w64 hL Kernel.flat.DECLS (by rw [DECLS_val]; decide)
    (by rw [DECLS_val]; decide) hDw 8#usize i
  rw [DECLS_val, show (8#usize : Usize).val = 8 from rfl] at hrm
  apply Matches.bind hrm
  intro r l hrec hrl
  have hl8 : l.length = 8 := record_length hrec
  subst hrl
  apply Matches.bind (index_lit_matches r 6#usize 6 rfl); intro a6 _ _ h; subst h
  apply Matches.bind (index_lit_matches r 7#usize 7 rfl); intro a7 _ _ h; subst h
  apply Matches.bind (words_matches w64 hL a6 a7); intro p _ _ h; subst h
  apply Matches.bind_return (index_lit_matches r 4#usize 4 rfl); intro i3 _ read4 _ h; subst h
  simp only [read4, Std.bind_ok]
  apply Matches.bind (kind_matches w64 hL i r p a6 a7 i3); intro k kv hkv hk
  apply Matches.bind_some (prefix_matches i3 (decodeKind_tag hkv)); intro pre hpre
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  have hplen : p.length = p.val.length := rfl
  by_cases hc : identityPrefix i3.val > (p.val.map (·.val)).length
  · rw [ite_eq_left hc, ite_eq_right (by rw [List.length_map] at hc; omega)]
    simp only [Std.bind_fail]
    exact Matches.fail
  rw [ite_eq_right hc, ite_eq_left (by rw [List.length_map] at hc; omega), Std.bind_ok]
  rw [show List.drop (identityPrefix i3.val) (p.val.map (·.val)) = (p.drop pre).val.map (·.val) by
    rw [Slice.getElem!_val_drop, List.map_drop, hpre]]
  simp only [bind_assoc]
  apply Matches.bind2 (identity_matches w64 hL (p.drop pre)); intro id1 iv _ hid
  apply Matches.bind_return (index_lit_matches r 5#usize 5 rfl); intro i5 _ read5 _ h; subst h
  simp only [read5, Std.bind_ok]
  simp only [lift, Std.bind_ok, massert]
  have hmask : ((i5 &&& ~~~3#u32) = 0#u32) ↔ i5.val / 4 = 0 := by
    constructor
    · intro h
      have := congrArg UScalar.val h
      rw [and_not3_val] at this
      have h0 : (0#u32 : U32).val = 0 := rfl
      omega
    · intro h
      apply UScalar.eq_of_val_eq
      rw [and_not3_val]
      have h0 : (0#u32 : U32).val = 0 := rfl
      rw [h0]; omega
  by_cases hf : i5.val / 4 = 0
  swap
  · rw [ite_eq_right (fun h => hf (hmask.mp h)), Std.bind_fail, ite_eq_left (by omega)]
    exact Matches.fail
  rw [ite_eq_left (hmask.mpr hf), Std.bind_ok, ite_eq_right (by omega)]
  simp only [bind_assoc, pure_bind]
  apply Matches.bind_return (index_lit_matches r 0#usize 0 rfl); intro i8 _ read0 _ h; subst h
  simp only [read0, Std.bind_ok]
  apply Matches.bind (index_lit_matches r 1#usize 1 rfl); intro i9 _ _ h; subst h
  apply Matches.bind (index_lit_matches r 2#usize 2 rfl); intro i10 _ _ h; subst h
  apply Matches.bind (words_matches w64 hL i9 i10); intro s1 _ _ h; subst h
  obtain ⟨v1, hv1, hk1⟩ := to_vec_u32 s1
  simp only [hv1, Std.bind_ok]
  apply Matches.bind (index_lit_matches r 3#usize 3 rfl); intro i11 _ _ h; subst h
  simp only [alloc.sync.Arc.new]
  obtain ⟨hu, hpa⟩ := flag_bits i5 (by omega)
  rw [hu, hpa]
  refine Matches.congr_o (o' := some (i8.val,
    { «name» := i8, params := v1, ty := i11, kind := k, unsafe_ := decide (i5.val % 2 = 1),
      «partial» := decide (i5.val / 2 % 2 = 1), identity := id1 })) ?_ (Matches.pure ⟨rfl, rfl⟩)
  rcases iv with _ | iv0
  · simp only [identityK?, Option.some.injEq] at hid
    subst hid
    simp [declK, u32_val_some, hk1, hk]
  · simp only [identityK?, Option.map_eq_some_iff] at hid
    obtain ⟨x, hx, rfl⟩ := hid
    simp [declK, u32_val_some, hk1, hk, hx]

end Leap.Image
