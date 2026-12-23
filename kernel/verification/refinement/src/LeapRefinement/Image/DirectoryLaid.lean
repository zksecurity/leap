module

public import LeapRefinement.Image.Directory

/-!
# The layout of an accepted directory

A successful load lays the twenty-one sections out in order: each starts at the eight-byte-aligned
end of the previous one (the first at the header's end), occupies its count times its width, and
the aligned end of the last is the file's length. The sections' ranges are therefore disjoint and,
with the padding between them, cover the file after the header.
-/

@[expose] public section

namespace Leap.Image

/-- Sections `i, i+1, …` with counts `ns` lie at offsets `offs`, the first at `e`, each at the
aligned end of the previous, every aligned end within `size`, the last one `last`. -/
def Laid (size : Nat) : (i e : Nat) → List Nat → List Nat → (last : Nat) → Prop
  | _, e, [], [], last => last = e
  | i, e, n :: ns, o :: offs, last =>
    o = e ∧ o % 8 = 0 ∧ alignUp8 (o + n * widths.getD i 0) ≤ size ∧
      Laid size (i + 1) (alignUp8 (o + n * widths.getD i 0)) ns offs last
  | _, _, _, _, _ => False

theorem readEntry_ok {f : ImageFormat} {b : ByteArray} {i e pos n o next pos' : Nat}
    (h : readEntry f b i e pos = .ok ((n, o, next), pos')) :
    o = e ∧ o % 8 = 0 ∧ next = alignUp8 (o + n * widths.getD i 0) ∧ next ≤ b.size := by
  unfold readEntry at h
  simp only [bind, Except.bind, readWord] at h
  repeat' split at h
  all_goals try (cases h; done)
  all_goals simp_all [checkedU64, alignUp8]

theorem readEntries_ok {f : ImageFormat} {b : ByteArray} :
    ∀ {fuel i e pos : Nat} {ns offs : List Nat} {last : Nat},
      readEntries f b fuel i e pos = .ok (ns, offs, last) →
      ns.length = fuel ∧ Laid b.size i e ns offs last
  | 0, i, e, pos, ns, offs, last, h => by
    simp only [readEntries, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | fuel + 1, i, e, pos, ns, offs, last, h => by
    simp only [readEntries, bind, Except.bind] at h
    split at h
    · cases h
    rename_i v hv
    obtain ⟨⟨n, o, next⟩, pos'⟩ := v
    split at h
    · cases h
    rename_i w hw
    obtain ⟨ns', offs', last'⟩ := w
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨ho, h8, hnext, hle⟩ := readEntry_ok hv
    obtain ⟨hlen, hlaid⟩ := readEntries_ok hw
    subst hnext
    exact ⟨by simp [hlen], ho, h8, hle, hlaid⟩

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {r : β}
    (h : (x >>= f) = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem ite_ok {ε β : Type} {c : Prop} [Decidable c] {e : ε} {x : Except ε β} {r : β}
    (h : (if c then Except.error e else x) = .ok r) : ¬ c ∧ x = .ok r := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

/-- A successful load lays the twenty-one sections out from the header's end to the file's end,
and checks the count relations, the hint directory and the table capacities. -/
theorem loadDirectory_ok {f : ImageFormat} {b : ByteArray} {d : Directory}
    (h : loadDirectory f b = .ok d) :
    d.counts.length = sectionCount ∧ Laid b.size 0 headerLen d.counts d.offsets b.size ∧
      countsOK d.countOf (2 ^ 32 - 1) = true ∧
      d.countOf HINT_TABLE = hintKeys (d.countOf PACKED_NODES) (d.countOf NAMES) + 1 ∧
      capacityOK (d.countOf LEVEL_TABLE) (d.countOf LEVELS) = true ∧
      capacityOK (d.countOf NAME_TABLE) (d.countOf NAMES) = true ∧
      capacityOK (d.countOf DISPLAY_TABLE) (d.countOf NAMES) = true := by
  unfold loadDirectory at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := ite_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := ite_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := ite_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := ite_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := ite_ok h
  obtain ⟨⟨count, _⟩, -, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := ite_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := ite_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := ite_ok h
  obtain ⟨⟨counts, offsets, last⟩, he, h⟩ := bind_ok h
  obtain ⟨hc, h⟩ := ite_ok h
  obtain ⟨hk, h⟩ := ite_ok h
  obtain ⟨-, h⟩ := ite_ok h
  obtain ⟨hcap, h⟩ := ite_ok h
  cases h
  obtain ⟨hlen, hlaid⟩ := readEntries_ok he
  simp only [not_or, Decidable.not_not] at hc hk hcap
  obtain ⟨rfl, hc⟩ := hc
  exact ⟨hlen, hlaid, hc, hk, hcap⟩

end Leap.Image