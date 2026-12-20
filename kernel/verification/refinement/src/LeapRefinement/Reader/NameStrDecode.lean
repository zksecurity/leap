module

public import LeapRefinement.Reader.NameStrParse

/-! # General decoding of an exact string name record -/

@[expose] public section

namespace LeapRefinement.Reader.NameStr

open Aeneas Aeneas.Std Kernel.json

private theorem two_members (line : Slice Std.U8) (d : Document)
    (idx first k v l u : Std.U32) {a b : Item} {ka kb : String}
    (root : d.items.val[idx.val]? = some (.Object first 2#u32))
    (bound : first.val + 4 ≤ d.links.val.length)
    (lk : d.links.val[first.val]? = some k)
    (lv : d.links.val[first.val + 1]? = some v)
    (ll : d.links.val[first.val + 2]? = some l)
    (lu : d.links.val[first.val + 3]? = some u)
    (ia : d.items.val[k.val]? = some a) (ib : d.items.val[l.val]? = some b)
    (sa : ScannedStringAt line a ka.toList) (sb : ScannedStringAt line b kb.toList)
    (bv : v.val < d.items.val.length) (bu : u.val < d.items.val.length) :
    ObjectMembersWF ⟨line, d, idx⟩ [(ka, ⟨line, d, v⟩), (kb, ⟨line, d, u⟩)] := by
  refine ⟨first, 2#u32, root, bound, rfl, ?_⟩
  intro i hi
  change i < 2 at hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact ⟨k, v, a, ka.toList, lk, lv, ia, sa, bv, by simp⟩
  · exact ⟨l, u, b, kb.toList, ll, lu, ib, sb, bu, by simp⟩

/-- On the isolated line both parse and decode succeed from any prior document.
The prefix is the raw numeric field, before any name-table lookup. -/
theorem decode_record (w64 : System.Platform.numBits = 64) (doc : Document)
    {line : Slice Std.U8} {ds ps : List Std.U8} {raw : Str} {cs : List Char}
    {id rawPre : Std.U64} (small : line.val.length < U32.max)
    (layout : line.val = record ds ps raw.val)
    (first : Field line.val 6 ds id) (second : Field line.val (20 + ds.length) ps rawPre)
    (bytes : raw.val = bytesOfChars cs) (plain : ∀ ch ∈ cs, PlainChar ch) :
    core.str.converts.from_utf8 line = .ok (.Ok line) ∧
    ∃ d : Document,
      Document.parse doc line = .ok (.Ok ⟨line, d, 8#u32⟩, d) ∧
      Kernel.ingest.decode doc line = .ok (.Ok (.Name (.Small id) (.Small rawPre) (.Str raw)), d) := by
  obtain ⟨d, a, b, f, g, h, j, r, parse, items,_, links, sa, sf, sg, sj, sr, number, pre⟩ :=
    parse_record w64 doc small layout first second bytes plain
  refine ⟨(text_utf8 layout first second bytes).2, d, parse, ?_⟩
  have count : d.items.val.length = 9 := by rw [items]; rfl
  have len : d.links.val.length = 8 := by rw [links]; rfl
  have inner := two_members line d 7#u32 0#u32 3#u32 4#u32 5#u32 6#u32
    (ka := "pre") (kb := "str") (by rw [items]; rfl) (by rw [len]; decide)
    (by rw [links]; rfl) (by rw [links]; rfl) (by rw [links]; rfl) (by rw [links]; rfl)
    (by rw [items]; rfl) (by rw [items]; rfl) sg sj (by rw [count]; decide) (by rw [count]; decide)
  have outer := two_members line d 8#u32 4#u32 0#u32 1#u32 2#u32 7#u32
    (ka := "in") (kb := "str") (by rw [items]; rfl) (by rw [len]; decide)
    (by rw [links]; rfl) (by rw [links]; rfl) (by rw [links]; rfl) (by rw [links]; rfl)
    (by rw [items]; rfl) (by rw [items]; rfl) sa sf (by rw [count]; decide) (by rw [count]; decide)
  have comp : ValueScannedString ⟨line, d, 6#u32⟩ cs := ⟨r, by dsimp only; rw [items]; rfl, sr⟩
  obtain ⟨_, _, str, decode, _, _, val, idSmall, _, preSmall, _⟩ :=
    ingest_decode_name_str_ok w64 parse outer rfl (.head _) (.tail _ (.head _)) number
      inner rfl (.head _) (.tail _ (.head _)) pre comp
  have eq1 := first.2.2.2.1
  have eq2 := second.2.2.2.1
  have max : U64.max = 18446744073709551615 := by rw [U64.max, U64.numBits]; rfl
  obtain ⟨i, hi, vi⟩ := idSmall (by rw [← eq1, max]; exact U64.le_max id)
  obtain ⟨p, hp, vp⟩ := preSmall (by rw [← eq2, max]; exact U64.le_max rawPre)
  rw [hi, hp, show i = id from UScalar.eq_of_val_eq (vi.trans eq1.symm),
    show p = rawPre from UScalar.eq_of_val_eq (vp.trans eq2.symm),
    show str = raw from Slice.ext _ _ (val.trans bytes.symm)] at decode
  exact decode

end LeapRefinement.Reader.NameStr
