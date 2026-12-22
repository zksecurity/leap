import Layered.Check.FreshEngine
import Layered.Check.NameTables
import Layered.Check.InputShape

/-!
# Interning Names

`Environment::intern_name_in` (`env.rs:450-493`) finds a structural key in the interning table or gives
it a fresh name: the key is appended to the key arena and its display text to the name arena; a previously unseen
display text enters the name map when the display is tracked.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem lawfulEq_nameKey : LawfulEq env.NameKey.Insts.CoreCmpEq := by
  intro a b
  cases a <;> cases b <;>
    simp [env.NameKey.Insts.CoreCmpPartialEqNameKey.eq, env.NameKey.read_discriminant, lift, alloc.sync.Arc.eq,
      core.cmp.impls.PartialEqU32.eq, Str.Insts.CoreCmpPartialEqStr.eq, num_bigint.biguint.BigUint.ext_iff] <;>
    split_ifs <;> simp_all

theorem name_map_mut_eq {ev : env.Environment} {m : storage.Map (alloc.sync.Arc Str) U32}
    {back : storage.Map (alloc.sync.Arc Str) U32 → env.Environment}
    (h : env.Environment.name_map_mut ev = Result.ok (m, back)) :
    m = alloc.sync.Arc.deref ev.name_map ∧ ∀ m', (back m').name_map = m' ∧ (back m').names = ev.names ∧
      (back m').name_keys = ev.name_keys ∧ (back m').name_intern = ev.name_intern := by
  unfold env.Environment.name_map_mut at h
  obtain ⟨⟨i, i1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨m0, mb⟩, hmm, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold alloc.sync.Arc.make_mut at hmm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
  exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem names_index_extends {a b : verified_arena.Arena (alloc.sync.Arc Str)} (hx : ArenaExtends a b)
    {i : Usize} {x : alloc.sync.Arc Str}
    (h : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
      a i = Result.ok x) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
      b i = Result.ok x :=
  index_cell_iff.mpr (hx _ _ (index_cell_iff.mp h))

/-- `env::format_str_display` reads the name arena only at the prefix's cell. -/
private theorem format_str_display_extend {a b : verified_arena.Arena (alloc.sync.Arc Str)} (hx : ArenaExtends a b)
    {pre : U32} {part : alloc.sync.Arc Str} {buf : String} {r : alloc.sync.Arc Str × String}
    (h : env.format_str_display a pre part buf = Result.ok r) : env.format_str_display b pre part buf = Result.ok r := by
  unfold env.format_str_display at h ⊢
  split at h
  · rename_i h0
    rw [ite_eq_left h0]
    exact h
  · rename_i h0
    rw [ite_eq_right h0]
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨pf, hpf, h⟩ := bind_eq_ok h
    rw [hi, bind_ok, names_index_extends hx hpf, bind_ok]
    exact h

/-- `env::format_num_display` reads the name arena only at the prefix's cell. -/
private theorem format_num_display_extend {a b : verified_arena.Arena (alloc.sync.Arc Str)} (hx : ArenaExtends a b)
    {pre : U32} {i : num_bigint.biguint.BigUint} {buf : String} {r : alloc.sync.Arc Str × String}
    (h : env.format_num_display a pre i buf = Result.ok r) : env.format_num_display b pre i buf = Result.ok r := by
  unfold env.format_num_display at h ⊢
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  rw [hb1, bind_ok]
  split at h
  · rename_i h0
    rw [ite_eq_left h0]
    obtain ⟨j, hj, h⟩ := bind_eq_ok h
    obtain ⟨pf, hpf, h⟩ := bind_eq_ok h
    rw [hj, bind_ok, names_index_extends hx hpf, bind_ok]
    exact h
  · rename_i h0
    rw [ite_eq_right h0]
    exact h

theorem keyDisplay_extend {ev ev' : env.Environment}
    (hx : ArenaExtends ev.names ev'.names) {k : env.NameKey}
    {d : alloc.sync.Arc Str} (h : keyDisplay ev k = Result.ok (some d)) : keyDisplay ev' k = Result.ok (some d) := by
  cases k with
  | Root => simp [keyDisplay] at h
  | Str pre part =>
    simp only [keyDisplay] at h ⊢
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    rw [format_str_display_extend hx hr, bind_ok]
    exact h
  | Num pre i1 =>
    simp only [keyDisplay] at h ⊢
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    rw [format_num_display_extend hx hr, bind_ok]
    exact h

/-- Interning a key the table lacks under the next name, appending the key and its display text to the
arenas and the text to the name map, keeps the name tables consistent; only the display text's
lookup changes. -/
theorem intern_fresh_tables {ev ev' : env.Environment} (hnt : NameTablesOK ev) {key : env.NameKey} {n : U32}
    {display : alloc.sync.Arc Str} {a : verified_arena.Arena env.NameKey}
    {a2 : verified_arena.Arena (alloc.sync.Arc Str)}
    (hfresh : n.val = arenaLen ev.names) (hb : arenaLen ev.names < Usize.max)
    (hkd : keyDisplay ev key = Result.ok (some display)) (hnone : internGet ev key = Result.ok none)
    (ha : verified_arena.Arena.push ev.name_keys key = Result.ok a)
    (ha2 : verified_arena.Arena.push ev.names display = Result.ok a2)
    (hn' : ev'.names = a2) (hk' : ev'.name_keys = a)
    (hig : ∀ k, internGet ev' k = if k = key then Result.ok (some n) else internGet ev k)
    (hng : ∀ q, nameGet ev' q = nameGet ev q ∨ q = display ∧ nameGet ev' q = Result.ok (some n)) :
    NameTablesOK ev' ∧ (∀ q, nameGet ev' q = nameGet ev q ∨ ∃ d, keyDisplay ev key = Result.ok (some d) ∧ q = d ∧ nameGet ev' q = Result.ok (some n)) ∧
      arenaCell ev'.name_keys n.val = some key ∧ ArenaExtends ev.name_keys ev'.name_keys := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hnt
  obtain ⟨wN, xN, lN, cN, oN⟩ := arena_push_wf h1 hb ha2
  obtain ⟨wK, xK, lK, cK, oK⟩ := arena_push_wf h2 (by rw [← h3]; exact hb) ha
  refine ⟨⟨by rw [hn']; exact wN, by rw [hk']; exact wK, by rw [hn', hk', lN, lK, h3],
    by rw [hk']; exact xK _ _ h4, by rw [hn']; exact xN _ _ h5, fun q m hq => ?_, fun k m hq => ?_,
    fun i k hc => ?_, fun i k hi0 hc => ?_⟩, fun q => ?_, by rw [hk', hfresh, h3, cK], by rw [hk']; exact xK⟩
  · rw [hn']
    rcases hng q with same | ⟨rfl, fresh⟩
    · exact xN _ _ (h6 q m (same.symm.trans hq))
    · rw [fresh] at hq
      cases Option.some.inj (Result.ok_injective hq)
      rw [hfresh, cN]
  · rw [hig] at hq
    rw [hk']
    split_ifs at hq with hkk
    · cases Result.ok_injective hq
      rw [hfresh, h3, cK, hkk]
    · exact xK _ _ (h7 k m hq)
  · rw [hk'] at hc
    by_cases hi : i = arenaLen ev.name_keys
    · subst hi
      rw [cK] at hc
      cases hc
      exact ⟨n, by rw [hfresh, h3], by rw [hig, ite_eq_left_of_eq_true _ _ (eq_self _)]⟩
    · rw [oK i hi] at hc
      obtain ⟨m, hmv, hm⟩ := h8 i k hc
      have hne : k ≠ key := fun he => by rw [he, hnone] at hm; simp at hm
      exact ⟨m, hmv, by rw [hig, ite_eq_right_of_eq_false _ _ (eq_false hne)]; exact hm⟩
  · rw [hk'] at hc
    by_cases hi : i = arenaLen ev.name_keys
    · subst hi
      rw [cK] at hc
      cases hc
      refine ⟨display, keyDisplay_extend (by rw [hn']; exact xN) hkd, ?_⟩
      rw [hn', ← h3, cN]
    · rw [oK i hi] at hc
      obtain ⟨d, hd, hcd⟩ := h9 i k hi0 hc
      exact ⟨d, keyDisplay_extend (by rw [hn']; exact xN) hd,
        by rw [hn']; exact xN _ _ hcd⟩
  · exact (hng q).imp_right fun ⟨eq, hm⟩ => ⟨display, hkd, eq, hm⟩



/-! ### Display texts and the known constants -/

theorem strOfString_toStr {b : String} (hb : b.toByteArray.size ≤ U32.max) : StdModel.strOfString b = Result.ok (toStr b) := by
  obtain ⟨x, hx⟩ : ∃ x, StdModel.strOfString b = Result.ok x := by
    unfold StdModel.strOfString
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · rename_i hh
      have hp := Slice.property (toStr b)
      rw [toStr_eq b hb] at hp
      simp only [toStrOfLe, Slice.from_val, List.length_map] at hp hh
      exact absurd hp hh
  rw [hx, (strOfString_eq_toStr hx hb).mpr rfl]

/-- Text decoding of a literal returns the literal. -/
theorem stringOfStr_toStr {b R : String} (hb : b.toByteArray.size ≤ U32.max)
    (h : StdModel.stringOfStr (toStr b) = Result.ok R) : R = b :=
  (strOfString_eq_toStr (strOfString_stringOfStr h) hb).mp rfl

/-- Two texts encoding to the same small bytes are equal. -/
theorem strOfString_inj {R S : String} {x : Str} (hS : S.toByteArray.size ≤ U32.max)
    (hR : StdModel.strOfString R = Result.ok x) (hS' : StdModel.strOfString S = Result.ok x) : R = S :=
  (strOfString_eq_toStr hR hS).mp ((strOfString_eq_toStr hS' hS).mpr rfl)

theorem known_call_eq {ev ev' : env.Environment} {t : Str} (h : nameGet ev' t = nameGet ev t) :
    synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev' t =
      synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev t := by
  unfold synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call env.Environment.impl.name_map
  unfold nameGet at h
  simp only [bind_ok]
  rw [h]

/-- The known constants of an environment depend only on the lookups of the known texts. -/
theorem known_new_of_texts {ev ev' : env.Environment} (h : ∀ K ∈ knownTexts, nameGet ev' (toStr K) = nameGet ev (toStr K))
    (ctx : synthetic.Context) : nbe.Known.new ev' ctx = nbe.Known.new ev ctx := by
  have k := fun K (hK : K ∈ knownTexts) => known_call_eq (h K hK)
  unfold nbe.Known.new synthetic.known nbe.Known.resolved
  simp only [nbe.EAGER_REDUCE_NAME, k "eagerReduce" (by simp [knownTexts]), k "Nat" (by simp [knownTexts]), k "Nat.zero" (by simp [knownTexts]), k "Nat.succ" (by simp [knownTexts]),
    k "String" (by simp [knownTexts]), k "String.ofList" (by simp [knownTexts]), k "Char" (by simp [knownTexts]),
    k "Char.ofNat" (by simp [knownTexts]), k "List" (by simp [knownTexts]), k "List.nil" (by simp [knownTexts]),
    k "List.cons" (by simp [knownTexts]), k "Bool.true" (by simp [knownTexts]), k "Bool.false" (by simp [knownTexts]),
    k "And" (by simp [knownTexts]), k "Array" (by simp [knownTexts]), k "Array.mk" (by simp [knownTexts]),
    k "ByteArray" (by simp [knownTexts]), k "ByteArray.mk" (by simp [knownTexts]),
    k "UInt8" (by simp [knownTexts]), k "UInt8.ofNat" (by simp [knownTexts])]

theorem guillemet_open_size : ("«" : String).toByteArray.size ≤ 4 := by
  rw [String.size_toByteArray, show ("«" : String) = "".push '«' from rfl]
  simp only [String.utf8ByteSize_push, String.utf8ByteSize_empty]
  have := Char.utf8Size_le_four '«'
  omega

theorem guillemet_close_size : ("»" : String).toByteArray.size ≤ 4 := by
  rw [String.size_toByteArray, show ("»" : String) = "".push '»' from rfl]
  simp only [String.utf8ByteSize_push, String.utf8ByteSize_empty]
  have := Char.utf8Size_le_four '»'
  omega

/-- The display text `Environment::intern_name_in` gives the structural key `pre.p` for a literal component
`p`: the component, possibly escaped, alone under the root, or after the prefix's text and a dot. -/
theorem keyDisplay_lit {ev : env.Environment} {pre : U32} {p : String} {d : alloc.sync.Arc Str}
    (hp : p.toByteArray.size + 8 ≤ U32.max) (h : keyDisplay ev (.Str pre (toStr p)) = Result.ok (some d)) :
    ∃ S : String, (S = p ∨ S = "«" ++ p ++ "»") ∧
      (StdModel.strOfString S = Result.ok d ∨ ∃ P : String, StdModel.strOfString (P.push '.' ++ S) = Result.ok d) := by
  have hp0 : p.toByteArray.size ≤ U32.max := by omega
  have hesc : ∀ P : String, ((P.push (Char.ofNat 171)) ++ p).push (Char.ofNat 187) = P ++ ("«" ++ p ++ "»") :=
    fun P => by
      simp only [String.push_eq_append, String.append_assoc]
      rfl
  simp only [keyDisplay] at h
  obtain ⟨⟨d', b'⟩, hd, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain rfl : d' = d := Option.some.inj (Result.ok_injective h)
  unfold env.format_str_display at hd
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone, alloc.string.String.clear,
    alloc.string.String.push, alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, bind_ok] at hd
  split at hd
  · obtain ⟨b, -, hd⟩ := bind_eq_ok hd
    split at hd
    · obtain ⟨buf3, hb3, hd⟩ := bind_eq_ok hd
      unfold alloc.string.String.push_str at hb3
      obtain ⟨R, hR, hb3⟩ := bind_eq_ok hb3
      simp only [Result.ok.injEq] at hb3
      subst hb3
      rw [stringOfStr_toStr hp0 hR] at hd
      obtain ⟨s2, hs2, hd⟩ := bind_eq_ok hd
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hd)
      unfold alloc.string.String.as_str at hs2
      rw [hesc, String.empty_append] at hs2
      exact ⟨"«" ++ p ++ "»", .inr rfl, .inl hs2⟩
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hd)
      exact ⟨p, .inl rfl, .inl (strOfString_toStr hp0)⟩
  · obtain ⟨pf, -, hd⟩ := bind_eq_ok hd
    obtain ⟨buf2, hb2, hd⟩ := bind_eq_ok hd
    unfold alloc.string.String.push_str at hb2
    obtain ⟨P0, -, hb2⟩ := bind_eq_ok hb2
    simp only [Result.ok.injEq] at hb2
    subst hb2
    obtain ⟨b, -, hd⟩ := bind_eq_ok hd
    split at hd
    · obtain ⟨buf5, hb5, hd⟩ := bind_eq_ok hd
      unfold alloc.string.String.push_str at hb5
      obtain ⟨R, hR, hb5⟩ := bind_eq_ok hb5
      simp only [Result.ok.injEq] at hb5
      subst hb5
      rw [stringOfStr_toStr hp0 hR] at hd
      obtain ⟨s3, hs3, hd⟩ := bind_eq_ok hd
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hd)
      unfold alloc.string.String.as_str at hs3
      rw [hesc, String.empty_append] at hs3
      exact ⟨"«" ++ p ++ "»", .inr rfl, .inr ⟨P0, hs3⟩⟩
    · obtain ⟨buf4, hb4, hd⟩ := bind_eq_ok hd
      unfold alloc.string.String.push_str at hb4
      obtain ⟨R, hR, hb4⟩ := bind_eq_ok hb4
      simp only [Result.ok.injEq] at hb4
      subst hb4
      rw [stringOfStr_toStr hp0 hR] at hd
      obtain ⟨s3, hs3, hd⟩ := bind_eq_ok hd
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hd)
      unfold alloc.string.String.as_str at hs3
      rw [String.empty_append] at hs3
      exact ⟨p, .inl rfl, .inr ⟨P0, hs3⟩⟩


theorem string_size_le (l : List Char) : (String.ofList l).toByteArray.size ≤ 4 * l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [String.ofList_nil]
  | append_singleton l c ih =>
    rw [String.ofList_append, ← String.singleton_eq_ofList, ← String.push_eq_append, String.size_toByteArray,
      String.utf8ByteSize_push, ← String.size_toByteArray]
    have := Char.utf8Size_le_four c
    simp only [List.length_append, List.length_singleton]
    omega

theorem u32_max_val : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]

theorem lit_size (s : String) : s.toByteArray.size ≤ 4 * s.length := by
  have := string_size_le s.toList
  rwa [String.ofList_toList, String.length_toList] at this

theorem lit_fits (s : String) (h : s.length ≤ 1000) : s.toByteArray.size ≤ U32.max := by
  have := lit_size s
  rw [u32_max_val]
  omega

/-- A recursor name's display text, `pre.rec` with the component possibly escaped, is none of the texts `K`
that are short, differ from the bare component and do not end with it after a dot. -/
theorem recDisplay_ne {ev : env.Environment} {pre : U32} {d : alloc.sync.Arc Str}
    (h : keyDisplay ev (.Str pre (toStr "rec")) = Result.ok (some d)) {K : String} (hKl : K.length ≤ 1000)
    (h1 : K ≠ "rec") (h2 : K ≠ "«rec»") (h3 : ¬ ('.' :: "rec".toList) <:+ K.toList)
    (h4 : ¬ ('.' :: "«rec»".toList) <:+ K.toList) : d ≠ toStr K := by
  intro hdK
  have hK := lit_fits K hKl
  obtain ⟨S, hS, hd⟩ := keyDisplay_lit (p := "rec") (by
    have := lit_size "rec"
    have : ("rec" : String).length = 3 := by decide
    rw [u32_max_val]
    omega) h
  have hS' : S = "rec" ∨ S = "«rec»" := by
    rcases hS with rfl | rfl
    · exact .inl rfl
    · exact .inr (by decide)
  rcases hd with hd | ⟨P, hd⟩
  · have := (strOfString_eq_toStr hd hK).mp hdK
    rcases hS' with rfl | rfl
    · exact h1 this.symm
    · exact h2 this.symm
  · have hP := (strOfString_eq_toStr hd hK).mp hdK
    have hsuf : ('.' :: S.toList) <:+ K.toList :=
      ⟨P.toList, by rw [← hP]; simp [String.toList_append, String.toList_push]⟩
    rcases hS' with rfl | rfl
    · exact h3 hsuf
    · exact h4 hsuf

/-- The reserved texts as strings. -/
def reservedStrings : List String := ["Nat", "Nat.zero", "Nat.succ", "Bool.true", "Bool.false"]

theorem reservedTexts_eq : reservedTexts = reservedStrings.map toStr := rfl

theorem rec_safe : ∀ K ∈ knownTexts ++ reservedStrings, K.length ≤ 1000 ∧ K ≠ "rec" ∧ K ≠ "«rec»" ∧
    ¬ ('.' :: "rec".toList) <:+ K.toList ∧ ¬ ('.' :: "«rec»".toList) <:+ K.toList := by
  decide

theorem recDisplay_safe {ev : env.Environment} {pre : U32} {d : alloc.sync.Arc Str}
    (h : keyDisplay ev (.Str pre (toStr "rec")) = Result.ok (some d)) {K : String} (hK : K ∈ knownTexts ++ reservedStrings) :
    d ≠ toStr K := by
  obtain ⟨a, b, c, e, f⟩ := rec_safe K hK
  exact recDisplay_ne h a b c e f

private theorem insertIfAbsentFlat {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K}
    {S : storage.StableHash K} {C : core.clone.Clone K} {P : storage.PageRecord (K × V)}
    {m m' : storage.Map K V} {key : K} {v : V} {inserted : Bool}
    (h : storage.Map.insert_if_absent H E S C P m key v = Result.ok (inserted, m')) :
    m'.flat = m.flat := by
  unfold storage.Map.insert_if_absent at h
  unwind h
  all_goals
    cases Result.ok_injective h
    first | rfl | exact map_insert_flat (by assumption)

private theorem nameMapMutCompact {ev : env.Environment} {m : storage.Map (alloc.sync.Arc Str) U32}
    {back : storage.Map (alloc.sync.Arc Str) U32 → env.Environment}
    (h : env.Environment.name_map_mut ev = Result.ok (m, back)) (m' : storage.Map (alloc.sync.Arc Str) U32) :
    (back m').compact_name_intern = ev.compact_name_intern := by
  unfold env.Environment.name_map_mut at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

private theorem recordNewNameTables {ev ev' : env.Environment} {n n' : U32}
    {key : env.NameKey} {display : alloc.sync.Arc Str} {track : Bool}
    (h : env.Environment.record_new_name ev n key display track = Result.ok (n', ev')) :
    ev'.name_intern = ev.name_intern ∧ ev'.name_map.flat = ev.name_map.flat ∧
      ev'.compact_name_intern = ev.compact_name_intern := by
  have insertFields {H : core.hash.Hash (alloc.sync.Arc Str)} {E : core.cmp.Eq (alloc.sync.Arc Str)}
      {S : storage.StableHash (alloc.sync.Arc Str)} {e : env.Environment} {m m' : storage.Map (alloc.sync.Arc Str) U32}
      {back : storage.Map (alloc.sync.Arc Str) U32 → env.Environment}
      (hm : env.Environment.name_map_mut e = Result.ok (m, back))
      (hs : storage.Map.insert H E S (core.clone.CloneArc Str)
        PairArcStrU32.Insts.Leap_kernelStoragePageRecord m display n = Result.ok m') :
      (back m').name_intern = e.name_intern ∧ (back m').name_map.flat = e.name_map.flat ∧
        (back m').compact_name_intern = e.compact_name_intern := by
    obtain ⟨hm', hb⟩ := name_map_mut_eq hm
    exact ⟨(hb _).2.2.2, by rw [(hb _).1, map_insert_flat hs, hm']; rfl, nameMapMutCompact hm _⟩
  unfold env.Environment.record_new_name at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    cases track
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs
      obtain ⟨tracked, -, hs⟩ := bind_eq_ok hs
      cases tracked
      · obtain ⟨_, -, hs⟩ := bind_eq_ok hs
        cases Sum.inr.inj (Result.ok_injective hs)
        cases Result.ok_injective h
        exact ⟨rfl, rfl, rfl⟩
      · cases Result.ok_injective hs
    · cases Result.ok_injective hs
  | inl _ =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨held, -, h⟩ := bind_eq_ok h
    cases held
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨o, back⟩, hArc, h⟩ := bind_eq_ok h
      cases o with
      | none =>
        obtain ⟨_, hb⟩ | ⟨hn, _⟩ := arcGetMutLaw _ _ _ hArc
        · obtain ⟨found, -, h⟩ := bind_eq_ok h
          cases found
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨⟨_, _⟩, hm, h⟩ := bind_eq_ok h
            obtain ⟨_, hs, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            have fields := insertFields hm hs
            refine ⟨fields.1, fields.2.1.trans ?_, fields.2.2⟩
            exact congrArg storage.Map.flat hb
          · cases Result.ok_injective h
            exact ⟨rfl, congrArg storage.Map.flat hb, rfl⟩
        · cases hn
      | some map =>
        obtain ⟨hn, _⟩ | ⟨he, hb⟩ := arcGetMutLaw _ _ _ hArc
        · cases hn
        · cases he
          obtain ⟨⟨inserted, m⟩, hs, h⟩ := bind_eq_ok h
          have hflat := insertIfAbsentFlat hs
          cases inserted
          · cases Result.ok_injective h
            exact ⟨rfl, by dsimp only; rw [hb, hflat], rfl⟩
          · obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            exact ⟨rfl, by dsimp only; rw [hb, hflat], rfl⟩
    · simp only [↓reduceIte] at h
      obtain ⟨found, -, h⟩ := bind_eq_ok h
      cases found
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨⟨_, _⟩, hm, h⟩ := bind_eq_ok h
        obtain ⟨_, hs, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have fields := insertFields hm hs
        exact fields
      · cases Result.ok_injective h
        exact ⟨rfl, rfl, rfl⟩

private theorem ordinaryNameTables {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    {buf buf' : String} {track : Bool} (nonroot : key ≠ .Root)
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) :
    (ev'.name_intern.flat = ev.name_intern.flat ∧ ev'.name_map.flat = ev.name_map.flat) ∧
      ev'.compact_name_intern = ev.compact_name_intern := by
  unfold env.Environment.intern_name_in at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨entry, back⟩, hentry, h⟩ := bind_eq_ok h
  cases entry with
  | Occupied _ =>
    cases Result.ok_injective h
    exact ⟨⟨map_entry_occupied_flat hentry, rfl⟩, rfl⟩
  | Vacant _ =>
    obtain ⟨⟨⟨partKey, entry⟩, withKey⟩, hkey, h⟩ := bind_eq_ok h
    cases map_entry_with_key (hC := nameKey_clone) (he := hentry) (hwk := hkey)
    cases key
    case Root => exact (nonroot rfl).elim
    all_goals
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      simp only [lift, bind_ok] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, hinsert, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, hrecord, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨hIntern, hMap, hCompact⟩ := recordNewNameTables hrecord
      exact ⟨⟨(congrArg storage.Map.flat hIntern).trans
        (map_entry_vacant_flat hentry hkey hinsert), hMap⟩, hCompact⟩

private theorem compactStrNameLoopTables (part : Str)
    (back : Option env.CompactNameIntern → Option env.CompactNameIntern) :
    ∀ decls names nameMap keys nameIntern cache declsLedger namesLedger label undo written
      pre buf track compact hash mask idx tail (out : U32 × env.Environment × String),
      env.Environment.str_name_in_loop part back decls names nameMap keys nameIntern cache
        declsLedger namesLedger label undo written pre buf track compact hash mask idx tail = Result.ok out →
      out.2.1.name_intern.flat = nameIntern.flat ∧ out.2.1.name_map.flat = nameMap.flat := by
  partial_induct env.Environment.str_name_in_loop
  intro loop ih decls names nameMap keys nameIntern cache declsLedger namesLedger label undo written
    pre buf track compact hash mask idx tail out h
  unwind h
  all_goals
    first
    | (cases Result.ok_injective h; exact ⟨rfl, rfl⟩)
    | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    | (cases Result.ok_injective h
       obtain ⟨hIntern, hMap, _⟩ := recordNewNameTables (by assumption)
       exact ⟨congrArg storage.Map.flat hIntern, hMap⟩)

private theorem strNameFlat {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    ev'.name_intern.flat = ev.name_intern.flat ∧ ev'.name_map.flat = ev.name_map.flat := by
  unfold env.Environment.str_name at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, run, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.str_name_in core.option.Option.as_mut at run
  cases hc : ev.compact_name_intern with
  | none =>
    simp only [hc, bind_ok] at run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    exact (ordinaryNameTables (by intro h; cases h) run).1
  | some compact =>
    simp only [hc, lift, bind_ok] at run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    exact compactStrNameLoopTables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run

/-- Interning a string name preserves both flat tables in either interning mode. -/
theorem str_name_flat {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    ev'.name_intern.flat = ev.name_intern.flat ∧ ev'.name_map.flat = ev.name_map.flat := by
  exact strNameFlat h

/-- Interning a string name in the legacy table keeps the compact table disabled. -/
theorem str_name_compact {ev ev' : env.Environment} {pre n : U32} {part : Str} (hc : ev.compact_name_intern = none)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) : ev'.compact_name_intern = none := by
  unfold env.Environment.str_name at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, run, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.str_name_in core.option.Option.as_mut at run
  simp only [hc, bind_ok] at run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  exact (ordinaryNameTables (by intro h; cases h) run).2

/-- The recursor-name loop keeps the name map's flat table. -/
theorem reserved_recursor_names_loop_fixed :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (recnames : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop iter inp recnames = Result.ok out →
      out.2.env.name_map.flat = inp.env.name_map.flat := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter inp names out h
  obtain ⟨⟨next, iter'⟩, -, h⟩ := bind_eq_ok h
  cases next with
  | none => cases Result.ok_injective h; rfl
  | some n =>
    obtain ⟨⟨_, ev⟩, hname, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    exact (ih _ _ _ _ h).trans (strNameFlat hname).2

/-- `Environment::num_name` without a compact interning table leaves none. Route: as `str_name_compact`, through
`num_name_in`'s `none` arm. -/
theorem num_name_compact {ev ev' : env.Environment} {pre n : U32} {num : num_bigint.biguint.BigUint}
    (hc : ev.compact_name_intern = none)
    (h : env.Environment.num_name ev pre num = Result.ok (n, ev')) : ev'.compact_name_intern = none := by
  unfold env.Environment.num_name at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, run, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.num_name_in core.option.Option.as_mut at run
  simp only [hc, bind_ok] at run
  exact (ordinaryNameTables (by intro h; cases h) run).2

/-- A name interned under a recursor key has a display text that is not reserved. -/
theorem rec_name_unreserved {ev : env.Environment} {pre n : U32} (hnt : NameTablesOK ev)
    (hk : arenaCell ev.name_keys n.val = some (.Str pre (toStr "rec"))) :
    n.val < arenaLen ev.names ∧ ∀ text, arenaCell ev.names n.val = some text → text ∉ reservedTexts := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hnt
  have hlt : n.val < arenaLen ev.names := by rw [h3]; exact h2.some_lt hk
  refine ⟨hlt, fun text hc hr => ?_⟩
  have hpos : 0 < n.val := by
    rcases Nat.eq_zero_or_pos n.val with h0 | h0
    · rw [h0, h4] at hk; cases hk
    · exact h0
  obtain ⟨d, hd, hcd⟩ := h9 n.val _ hpos hk
  rw [hc] at hcd
  cases hcd
  rw [reservedTexts_eq, List.mem_map] at hr
  obtain ⟨K, hK, hKe⟩ := hr
  exact recDisplay_safe hd (List.mem_append_right _ hK) hKe.symm


/-- The display `env::format_str_display` builds does not depend on the scratch buffer it is given. -/
private theorem format_str_display_buf {names : verified_arena.Arena (alloc.sync.Arc Str)} {pre : U32}
    {part : alloc.sync.Arc Str} {buf buf' : String} {d : alloc.sync.Arc Str}
    (h : env.format_str_display names pre part buf = Result.ok (d, buf')) :
    ∃ b, env.format_str_display names pre part "" = Result.ok (d, b) := by
  unfold env.format_str_display at h ⊢
  split at h
  · rename_i h0
    rw [ite_eq_left h0]
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    rw [hs, bind_ok]
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    rw [hb, bind_ok]
    split at h
    · rename_i hb1
      rw [ite_eq_left hb1]
      simp only [alloc.string.String.clear, bind_ok, hs] at h ⊢
      exact ⟨_, h⟩
    · rename_i hb1
      rw [ite_eq_right hb1]
      obtain ⟨a, ha, h⟩ := bind_eq_ok h
      rw [ha, bind_ok]
      cases Result.ok_injective h
      exact ⟨_, rfl⟩
  · rename_i h0
    rw [ite_eq_right h0]
    simp only [alloc.string.String.clear, bind_ok] at h ⊢
    exact ⟨_, h⟩

/-- `env::format_num_display` clears its scratch buffer first. -/
private theorem format_num_display_buf (names : verified_arena.Arena (alloc.sync.Arc Str)) (pre : U32)
    (i : num_bigint.biguint.BigUint) (buf : String) :
    env.format_num_display names pre i buf = env.format_num_display names pre i "" := by
  simp only [env.format_num_display, alloc.string.String.clear, bind_ok]

/-- `intern_name_in` on consistent name tables either reads an existing key, leaving the arenas, the name map
and the interning lookups, or interns a fresh key at the next name. -/
private theorem intern_name_in_peel {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    (hnt : NameTablesOK ev) {buf buf' : String} {track : Bool}
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) :
    (ev'.names = ev.names ∧ ev'.name_keys = ev.name_keys ∧ ev'.name_map = ev.name_map ∧
      (∀ k, internGet ev' k = internGet ev k) ∧ arenaCell ev.name_keys n.val = some key ∧
      ev'.name_intern.flat = ev.name_intern.flat) ∨
    ∃ display, n.val = arenaLen ev.names ∧ arenaLen ev.names < Usize.max ∧
      keyDisplay ev key = Result.ok (some display) ∧ internGet ev key = Result.ok none ∧
      verified_arena.Arena.push ev.name_keys key = Result.ok ev'.name_keys ∧
      verified_arena.Arena.push ev.names display = Result.ok ev'.names ∧
      (∀ k, internGet ev' k = if k = key then Result.ok (some n) else internGet ev k) ∧
      (∀ q, nameGet ev' q = nameGet ev q ∨ q = display ∧ nameGet ev' q = Result.ok (some n)) ∧
      (track = true → ∃ m, nameGet ev' display = Result.ok (some m)) ∧
      ev'.name_intern.flat = ev.name_intern.flat ∧ ev'.name_map.flat = ev.name_map.flat := by
  unfold env.Environment.intern_name_in at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨n0, hn0, h⟩ := bind_eq_ok h
  have hfresh : n0.val = arenaLen ev.names :=
    (name_index_val hr hn0).trans (arena_len_of_bounded hnt.1.bounded hi)
  obtain ⟨⟨e, back⟩, hent, h⟩ := bind_eq_ok h
  cases e with
  | Occupied found =>
    cases Result.ok_injective h
    refine .inl ⟨rfl, rfl, rfl, fun k => ?_, hnt.2.2.2.2.2.2.1 key _
      (map_get_entry_occupied_val (hCV := fun _ => rfl) (hE := lawfulEq_nameKey) (he := hent)),
      map_entry_occupied_flat hent⟩
    unfold internGet
    exact map_get_entry_occupied (H1 := env.NameKey.Insts.CoreHashHash)
      (S1 := env.NameKey.Insts.Leap_kernelStorageStableHash) (hE := lawfulEq_nameKey)
      (B := core.borrow.Borrow.Blanket env.NameKey) (f := id) (hB := fun _ => rfl) (hE1 := lawfulEq_nameKey)
      (he := hent) (e := _) (q := k)
  | Vacant entry =>
    obtain ⟨⟨⟨key1, entry1⟩, wkb⟩, hwk, h⟩ := bind_eq_ok h
    have hkk : key1 = key := map_entry_with_key (hC := nameKey_clone) (he := hent) (hwk := hwk)
    have hnone : internGet ev key = Result.ok none := map_get_entry_vacant_none (hE := lawfulEq_nameKey) (he := hent)
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨(s : Sum (String × env.NameKey × alloc.sync.Arc Str) (U32 × env.Environment × String)), hs, h⟩ :=
      bind_eq_ok h
    cases s with
    | inr p =>
      exfalso
      cases key1 with
      | Root =>
        obtain ⟨m, -, hm⟩ := hnt.2.2.2.2.2.2.2.1 0 _ hnt.2.2.2.1
        rw [hkk, hnone] at hm
        simp at hm
      | Str pre part =>
        obtain ⟨⟨_, _⟩, -, hs⟩ := bind_eq_ok hs
        simp only [Aeneas.Std.uncurry_apply_pair] at hs
        cases Result.ok_injective hs
      | Num pre i1 =>
        obtain ⟨⟨_, _⟩, -, hs⟩ := bind_eq_ok hs
        simp only [Aeneas.Std.uncurry_apply_pair] at hs
        cases Result.ok_injective hs
    | inl t =>
      obtain ⟨buf1, key2, display⟩ := t
      have hkd : keyDisplay ev key1 = Result.ok (some display) ∧ key2 = key1 := by
        cases key1 with
        | Root => cases Result.ok_injective hs
        | Str pre part =>
          obtain ⟨⟨d, b1⟩, hfmt, hs⟩ := bind_eq_ok hs
          simp only [Aeneas.Std.uncurry_apply_pair] at hs
          cases Result.ok_injective hs
          obtain ⟨b, hb⟩ := format_str_display_buf hfmt
          exact ⟨by simp [keyDisplay, hb], rfl⟩
        | Num pre i1 =>
          obtain ⟨⟨d, b1⟩, hfmt, hs⟩ := bind_eq_ok hs
          simp only [Aeneas.Std.uncurry_apply_pair] at hs
          cases Result.ok_injective hs
          rw [format_num_display_buf] at hfmt
          exact ⟨by simp [keyDisplay, hfmt], rfl⟩
      obtain ⟨hkd1, hkey⟩ := hkd
      rw [hkk] at hkd1
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      simp only [lift] at hi1
      cases Result.ok_injective hi1
      obtain ⟨⟨⟩, hguard, h⟩ := bind_eq_ok h
      have hb : arenaLen ev.names < Usize.max := hfresh ▸ name_index_room (Layered.Terms.massert_ok hguard)
      obtain ⟨entry2, hins, h⟩ := bind_eq_ok h
      obtain ⟨⟨found, self1⟩, hrec, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨-, hgi⟩ := map_get_entry_vacant (H1 := env.NameKey.Insts.CoreHashHash)
        (S1 := env.NameKey.Insts.Leap_kernelStorageStableHash) (hC := nameKey_clone) (hE := lawfulEq_nameKey)
        (B := core.borrow.Borrow.Blanket env.NameKey) (f := id) (hB := fun _ => rfl) (hE1 := lawfulEq_nameKey)
        (he := hent) (hwk := hwk) (hins := hins)
      obtain ⟨hIntern, hMap, -⟩ := recordNewNameTables hrec
      rw [hkey, hkk] at hrec
      obtain ⟨rfl, hkeys, hnames, hget, htrack⟩ := record_new_name_spec hrec
      refine .inr ⟨display, hfresh, hb, hkd1, hnone, hkeys, hnames, fun k => ?_, fun q => ?_, htrack,
        (congrArg storage.Map.flat hIntern).trans (map_entry_vacant_flat hent hwk hins), hMap⟩
      · unfold internGet
        rw [hIntern]
        exact hgi k
      · rcases hget q with e | ⟨eq, -, e⟩
        · exact .inl e
        · exact .inr ⟨eq, e⟩

/-- `Environment::intern_name_in` (`env.rs:450-493`) on consistent name tables keeps them consistent; a
text's lookup changes only for the key's display text. -/
private theorem intern_name_spec {ev ev' : env.Environment} {key : env.NameKey} {n : U32} (hnt : NameTablesOK ev)
    {buf buf' : String} {track : Bool}
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) :
    (NameTablesOK ev' ∧ (∀ q, nameGet ev' q = nameGet ev q ∨ ∃ d, keyDisplay ev key = Result.ok (some d) ∧ q = d ∧ nameGet ev' q = Result.ok (some n)) ∧
      arenaCell ev'.name_keys n.val = some key ∧ ArenaExtends ev.name_keys ev'.name_keys) ∧
      (arenaCell ev.name_keys n.val = some key ∨ ∃ d, keyDisplay ev key = Result.ok (some d)) := by
  rcases intern_name_in_peel hnt h with ⟨hN, hK, hM, hig, hcell, -⟩ |
    ⟨display, hfresh, hb, hkd, hnone, hkeys, hnames, hig, hng, -, -, -⟩
  · refine ⟨⟨hnt.congr_get hN hM hK hig, fun q => .inl (by unfold nameGet; rw [hM]), by rw [hK]; exact hcell,
      by rw [hK]; exact ArenaExtends.refl _⟩, .inl hcell⟩
  · exact ⟨intern_fresh_tables hnt hfresh hb hkd hnone hkeys hnames rfl rfl hig hng, .inr ⟨_, hkd⟩⟩

theorem intern_name_tables {ev ev' : env.Environment} {key : env.NameKey} {n : U32} (hnt : NameTablesOK ev)
    {buf buf' : String} {track : Bool}
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) :
    NameTablesOK ev' ∧ (∀ q, nameGet ev' q = nameGet ev q ∨ ∃ d, keyDisplay ev key = Result.ok (some d) ∧ q = d ∧ nameGet ev' q = Result.ok (some n)) ∧
      arenaCell ev'.name_keys n.val = some key ∧ ArenaExtends ev.name_keys ev'.name_keys :=
  (intern_name_spec hnt h).1

/-- Interning either reads an existing key or builds a display in the
predecessor arena. In the latter case the display reads its actual prefix. -/
theorem intern_name_old_or_display {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    (tables : NameTablesOK ev) {buf buf' : String} {track : Bool}
    (run : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) :
    arenaCell ev.name_keys n.val = some key ∨ ∃ display, keyDisplay ev key = Result.ok (some display) :=
  (intern_name_spec tables run).2


/-- After `Environment::intern_name_in` each key cell is an old cell or, on a fresh key, the interned key at the
old length, which is the returned name, beside its display cell; with every display tracked the name map answers
for that display. The interning and name maps keep their flat tables. -/
theorem intern_name_shape {ev ev' : env.Environment} {key : env.NameKey} {n : U32} (hnt : NameTablesOK ev)
    {buf buf' : String} {track : Bool}
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) :
    (∀ i k, arenaCell ev'.name_keys i = some k →
      arenaCell ev.name_keys i = some k ∨ (i = arenaLen ev.name_keys ∧ n.val = i ∧ k = key ∧
        ∃ d, arenaCell ev'.names i = some d ∧ (track = true → ∃ m, nameGet ev' d = Result.ok (some m)))) ∧
    ev'.name_intern.flat = ev.name_intern.flat ∧ ev'.name_map.flat = ev.name_map.flat := by
  rcases intern_name_in_peel hnt h with ⟨hN, hK, hM, -, -, hIF⟩ |
    ⟨display, hfresh, hb, -, -, hkeys, hnames, -, -, htrack, hIF, hMF⟩
  · exact ⟨fun i k hc => .inl (by rw [← hK]; exact hc), hIF, by rw [hM]⟩
  · have h3 := hnt.2.2.1
    obtain ⟨-, -, -, cN, -⟩ := arena_push_wf hnt.1 hb hnames
    obtain ⟨-, -, -, cK, oK⟩ := arena_push_wf hnt.2.1 (by rw [← h3]; exact hb) hkeys
    refine ⟨fun i k hc => ?_, hIF, hMF⟩
    by_cases hi : i = arenaLen ev.name_keys
    · subst hi
      rw [cK] at hc
      cases hc
      exact .inr ⟨rfl, by rw [hfresh, h3], rfl, display, by rw [← h3]; exact cN, htrack⟩
    · rw [oK i hi] at hc
      exact .inl hc

/-- The name `Environment::intern_name_in` returns is the key's interned name; the names grow and the rows
are kept. -/
theorem intern_name_facts {ev ev' : env.Environment} {key : env.NameKey} {n : U32} (hnt : NameTablesOK ev)
    {buf buf' : String} {track : Bool}
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) :
    internGet ev' key = Result.ok (some n) ∧ ArenaExtends ev.names ev'.names ∧ DeclsKept ev ev' := by
  obtain ⟨hnt', -, hcell, -⟩ := intern_name_tables hnt h
  obtain ⟨m, hmv, hm⟩ := hnt'.2.2.2.2.2.2.2.1 n.val key hcell
  have hmn : m = n := UScalar.eq_of_val_eq hmv
  rw [hmn] at hm
  exact ⟨hm, (intern_name_keep h hnt.1).2, intern_name_kept h⟩


/-- `str_name` without a compact interning table is `intern_name_in` at the structural key. -/
theorem str_name_intern {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (hc : ev.compact_name_intern = none) (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    ∃ buf buf', env.Environment.intern_name_in ev (.Str pre part) buf true = Result.ok (n, ev', buf') := by
  have hev : ({ ev with compact_name_intern := none } : env.Environment) = ev := by
    cases ev
    cases hc
    rfl
  unfold env.Environment.str_name at h
  obtain ⟨buf, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨i, ev1, buf'⟩, hin, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold env.Environment.str_name_in at hin
  rw [hc] at hin
  simp only [core.option.Option.as_mut, bind_ok, Aeneas.Std.uncurry_apply_pair] at hin
  obtain ⟨a, ha, hin⟩ := bind_eq_ok hin
  simp only [core.convert.IntoFrom.into, alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from] at ha
  cases Result.ok_injective ha
  rw [hev] at hin
  exact ⟨buf, buf', hin⟩

/-- `num_name` without a compact interning table is `intern_name_in` at the structural key. -/
theorem num_name_intern {ev ev' : env.Environment} {pre n : U32} {num : num_bigint.biguint.BigUint}
    (hc : ev.compact_name_intern = none) (h : env.Environment.num_name ev pre num = Result.ok (n, ev')) :
    ∃ buf buf', env.Environment.intern_name_in ev (.Num pre num) buf true = Result.ok (n, ev', buf') := by
  have hev : ({ ev with compact_name_intern := none } : env.Environment) = ev := by
    cases ev
    cases hc
    rfl
  unfold env.Environment.num_name at h
  obtain ⟨buf, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨i, ev1, buf'⟩, hin, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold env.Environment.num_name_in at hin
  rw [hc] at hin
  simp only [core.option.Option.as_mut, bind_ok, Aeneas.Std.uncurry_apply_pair] at hin
  rw [hev] at hin
  exact ⟨buf, buf', hin⟩

/-- `Environment::str_name` (`env.rs:441-448`) interns the structural key of a prefix and a component. Without a compact interning table: with one, `str_name` probes only that table and can append a key `name_intern` already holds. -/
theorem str_name_tables {ev ev' : env.Environment} {pre n : U32} {part : Str} (hnt : NameTablesOK ev)
    (hc : ev.compact_name_intern = none)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    NameTablesOK ev' ∧ (∀ q, nameGet ev' q = nameGet ev q ∨
      ∃ d, keyDisplay ev (.Str pre part) = Result.ok (some d) ∧ q = d ∧ nameGet ev' q = Result.ok (some n)) ∧
      arenaCell ev'.name_keys n.val = some (.Str pre part) ∧ ArenaExtends ev.name_keys ev'.name_keys := by
  obtain ⟨_, _, run⟩ := str_name_intern hc h
  exact intern_name_tables hnt run


theorem num_name_tables {ev ev' : env.Environment} {pre n : U32} {num : num_bigint.biguint.BigUint}
    (hnt : NameTablesOK ev) (hc : ev.compact_name_intern = none)
    (h : env.Environment.num_name ev pre num = Result.ok (n, ev')) :
    NameTablesOK ev' ∧ (∀ q, nameGet ev' q = nameGet ev q ∨
      ∃ d, keyDisplay ev (.Num pre num) = Result.ok (some d) ∧ q = d ∧ nameGet ev' q = Result.ok (some n)) ∧
      arenaCell ev'.name_keys n.val = some (.Num pre num) ∧ ArenaExtends ev.name_keys ev'.name_keys := by
  obtain ⟨_, _, run⟩ := num_name_intern hc h
  exact intern_name_tables hnt run

end Layered.Check
