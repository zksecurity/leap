module

public import LeapRefinement.Transfer.Twin.Storage
public import LeapRefinement.Transfer.Twin.Env
public import LeapRefinement.Models.Host

/-! Transfer for `Environment::record_new_name`, the base of the name-interning chain. Its source-level helpers
(`insert_if_absent_eq`, `eqSpec_arc_str`) relate the `HashMap` model's `entry` route to `contains_key` + `insert`. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors
open Leap.Host.Generated (PageRecordKind)
open KernelModel

namespace Leap.Host.Transfer

private theorem updateValue_self {K V : Type} (c : FiniteMap K V) (stored : K) (v0 : V)
    (hmem : (stored, v0) ∈ c.entries) : updateValue c stored v0 = c := by
  classical
  obtain ⟨es, hes⟩ := c
  simp only [updateValue, FiniteMap.mk.injEq]
  conv_rhs => rw [← List.map_id es]
  refine List.map_congr_left ?_
  intro q hq
  by_cases hqs : q.1 = stored
  · have := List.inj_on_of_nodup_map hes hq hmem hqs
    subst this; simp
  · simp [hqs]

private theorem put_length_of_absent {K V : Type} (c : FiniteMap K V) (k : K) (v : V)
    (h : c.entries.find? (fun p : K × V => @decide (p.1 = k) (Classical.propDecidable (p.1 = k))) = none) :
    (c.put k v).entries.length = c.entries.length + 1 := by
  classical
  simp only [FiniteMap.put, FiniteMap.erase, List.length_cons]
  congr 1
  rw [List.filter_eq_self.2]
  intro p hp
  have := List.find?_eq_none.1 h p hp
  simpa using this

private theorem insert_if_absent_eq {K V : Type} (hash : core.hash.Hash K) (eq : core.cmp.Eq K)
    (sh : storage.StableHash K) (cl : core.clone.Clone K) (rec : storage.PageRecord (K × V))
    (heq : EqSpec eq) (m : storage.Map K V) (k : K) (v : V) :
    storage.Map.insert_if_absent hash eq sh cl rec m k v =
      (do let b ← storage.Map.contains_key hash eq sh hash eq sh (core.borrow.Borrow.Blanket K) rec m k
          if b then ok (false, m)
          else do let m' ← storage.Map.insert hash eq sh cl rec m k v
                  ok (true, m')) := by
  classical
  unfold storage.Map.insert_if_absent
  cases hf : m.flat with
  | some fl => simp [core.option.Option.is_none]
  | none =>
    cases hu : m.undo with
    | some u => simp [core.option.Option.is_none]
    | none =>
      unfold storage.Map.contains_key storage.Map.get storage.Map.insert
      unfold std.collections.hash.map.HashMap.entry std.collections.hash.map.HashMap.insert
        std.collections.hash.map.HashMap.get
      have hs1 := search_identity eq heq m.local.contents k
      have hs2 : FiniteMap.search (core.borrow.Borrow.Blanket K) eq k m.local.contents.entries =
          ok (m.local.contents.entries.find? (fun p : K × V => decide (p.1 = k))) :=
        search_spec _ _ id ⟨fun value => Eq.refl (ok value), heq⟩ k _
      simp only [hf, hu, core.option.Option.is_none, core.option.Option.is_some, Option.isNone_none,
        ↓reduceIte, hs1, hs2, bind_ok]
      generalize hfd : List.find? (fun p : K × V => decide (p.1 = k)) m.local.contents.entries = found
      cases found with
      | none =>
        by_cases hsz : m.local.contents.entries.length + 1 ≤ Usize.max
        · have hput : (m.local.contents.put k v).entries.length ≤ Usize.max :=
            Nat.le_trans (FiniteMap.put_length_le _ _ _) hsz
          cases m
          simp_all [withContents, std.collections.hash.map.VacantEntry.insert]
        · have hput : ¬ (m.local.contents.put k v).entries.length ≤ Usize.max := by
            rw [put_length_of_absent _ _ _ hfd]; exact hsz
          simp [hsz, hput, withContents]
      | some p =>
        obtain ⟨stored, v0⟩ := p
        have hmem := List.mem_of_find?_eq_some hfd
        have hupd := updateValue_self m.local.contents stored v0 hmem
        cases m
        simp_all

private theorem eqSpec_arc_str : EqSpec (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq) := by
  intro a b
  simp only
  unfold alloc.sync.Arc.eq
  exact Leap.Refinement.Models.eqSpec_str a b


/-- A returning pure run of `Environment::record_new_name` on a cursor of legal replies gives the source equation. On a
shared name map (a `none` reply to the raw `Arc::get_mut`), the twin's `contains_key` + `insert` arm agrees with the
source's `insert_if_absent` (`insert_if_absent_eq`), and both bump the label once. -/
theorem env.Environment.record_new_name_src {self : env.Environment} {n : U32} {key : env.NameKey}
    {display : alloc.sync.Arc Str} {tad : Bool} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U32 × env.Environment}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.Environment.record_new_name self n key display tad).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.record_new_name self n key display tad).entry q = ok (r, rest)) :
    env.Environment.record_new_name self n key display tad = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.env.Environment.record_new_name.eq_body] at h
  unfold env.Environment.record_new_name
  dsimp only
  obtain ⟨a, c0, h⟩ := body_bind_lift_ok h
  rw [c0, bind_ok]
  obtain ⟨a1, c1, h⟩ := body_bind_lift_ok h
  rw [c1, bind_ok]
  cases a1 with
  | inr p => dsimp only at h ⊢; exact (body_lift_ok h).1
  | inl u =>
    dsimp only at h ⊢
    obtain ⟨a2, c2, h⟩ := body_bind_lift_ok h
    rw [c2, bind_ok]
    obtain ⟨a3, c3, h⟩ := body_bind_lift_ok h
    rw [c3, bind_ok]
    obtain ⟨a4, c4, h⟩ := body_bind_lift_ok h
    rw [c4, bind_ok]
    by_cases hb : a4 = true
    · replace h := (body_dite_pos hb).symm.trans h
      simp only [hb, ↓reduceIte]
      obtain ⟨a5, c5, h⟩ := body_bind_lift_ok h
      rw [c5, bind_ok]
      cases Result.ok_injective c5
      obtain ⟨a6, mid6, hck, h⟩ := body_bind_ok h
      have hck' : storage.Map.contains_key
          (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
          (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
          alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
          (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
          (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
          alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
          (core.borrow.Borrow.Blanket (alloc.sync.Arc Str))
          PairArcStrU32.Insts.Leap_kernelStoragePageRecord
          (alloc.sync.Arc.deref self.name_map) display = ok a6 :=
        Leap.Host.Accessors.mapContainsKey_Arc_Str_U32_Global_ArcStr_Blanket_PairArcStrU32 hfm hq hck
      obtain ⟨v0, hv0⟩ := body_prefix _ _ hck
      have hqv : AllReplies (LegalReply pureClosures own) mid6 := allReplies_suffix (hv0 ▸ hq)
      rw [hck', bind_ok]
      by_cases hb1 : a6 = true
      · replace h := (body_dite_pos hb1).symm.trans h
        simp only [hb1, ↓reduceIte]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hb1).symm.trans h
        simp only [hb1, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨a7, c7, h⟩ := body_bind_lift_ok h
        rw [c7, bind_ok]
        obtain ⟨a8, mid8, hins, h⟩ := body_bind_ok h
        -- `name_map_mut` borrows through `Arc::make_mut`, whose model hands back the map itself.
        have ha7 : a7.1 = alloc.sync.Arc.deref self.name_map := by
          unfold env.Environment.name_map_mut at c7
          obtain ⟨li, -, c7⟩ := Leap.Refinement.Fixpoint.bind_eq_ok c7
          obtain ⟨mm, hmm, c7⟩ := Leap.Refinement.Fixpoint.bind_eq_ok c7
          simp only [alloc.sync.Arc.make_mut] at hmm
          obtain rfl := (Result.ok_injective hmm).symm
          obtain rfl := Result.ok_injective c7
          rfl
        have hfm' : ∀ fm, a7.1.flat = some fm →
            FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
          rw [ha7]; exact hfm
        have hins' : storage.Map.insert (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
            (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
            alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
            PairArcStrU32.Insts.Leap_kernelStoragePageRecord
            a7.1 display n = ok a8 :=
          Leap.Host.Accessors.mapInsert_Arc_Str_U32_Global_ArcStr_CloneArc_PairArcStrU32 hfm' hqv hins
        -- the pattern-let over `a7`, stated as the bind it is (definitional by structure eta)
        change Std.bind (storage.Map.insert (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
            (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
            alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
            PairArcStrU32.Insts.Leap_kernelStoragePageRecord
            a7.1 display n) (fun m2 => ok (n, a7.2 m2)) = ok r
        rw [hins']
        rw [bind_ok]
        exact (body_lift_ok h).1
    · replace h := (body_dite_neg hb).symm.trans h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [alloc.sync.Arc.get_mut.eq_source]
      unfold alloc.sync.Arc.get_mut.source
      simp only [bind_ok]
      change Std.bind (storage.Map.insert_if_absent
          (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
          (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
          alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
          PairArcStrU32.Insts.Leap_kernelStoragePageRecord self.name_map display n) _ = ok r
      obtain ⟨a5, midr, hr, h⟩ := body_bind_ok h
      obtain ⟨v0, hv0⟩ := body_prefix _ _ hr
      have hqr : AllReplies (LegalReply pureClosures own) midr := allReplies_suffix (hv0 ▸ hq)
      obtain ⟨o, back⟩ := a5
      rcases Leap.Host.Accessors.arc_get_mut_reply .nameMap hq hr with ⟨ho, hbk, hget⟩ | ⟨ho, hbk⟩
      · -- twin reply `some a`: the twin runs `insert_if_absent` on `a` too, so match directly.
        rw [ho] at h
        obtain ⟨a6, mid6, hia, h⟩ := body_bind_ok h
        have hia' : storage.Map.insert_if_absent
            (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
            (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
            alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
            PairArcStrU32.Insts.Leap_kernelStoragePageRecord self.name_map display n = ok a6 :=
          storage.Map.insert_if_absent_src hfm hqr hia
        rw [hia']
        rw [bind_ok]
        obtain ⟨hv, -⟩ := body_lift_ok h
        have hbk' : ∀ y, back (some y) = y := hbk
        obtain ⟨b1, map1⟩ := a6
        cases b1 <;> simpa [hbk'] using hv
      · -- twin reply `none`: source still runs `insert_if_absent`; turn it into contains_key + insert.
        rw [ho] at h
        rw [insert_if_absent_eq _ _ _ _ _ eqSpec_arc_str]
        obtain ⟨d0, hd0, h⟩ := body_bind_lift_ok h
        have hbn : back none = self.name_map := hbk
        have hd0' : d0 = alloc.sync.Arc.deref self.name_map := by
          simp only [hbn, lift] at hd0; exact (Result.ok_injective hd0).symm
        subst hd0'
        obtain ⟨b, midb, hckb, h⟩ := body_bind_ok h
        have hck' : storage.Map.contains_key (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
            (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
            alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
            (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
            (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
            alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
            (core.borrow.Borrow.Blanket (alloc.sync.Arc Str))
            PairArcStrU32.Insts.Leap_kernelStoragePageRecord self.name_map display = ok b :=
          Leap.Host.Accessors.mapContainsKey_Arc_Str_U32_Global_ArcStr_Blanket_PairArcStrU32 hfm hqr hckb
        obtain ⟨vb, hvb⟩ := body_prefix _ _ hckb
        have hqb : AllReplies (LegalReply pureClosures own) midb := allReplies_suffix (hvb ▸ hqr)
        rw [hck']
        rw [bind_ok]
        by_cases hbt : b = true
        · replace h := (body_dite_pos hbt).symm.trans h
          obtain ⟨hv, -⟩ := body_lift_ok h
          obtain rfl := (Result.ok_injective hv)
          simp only [hbt, ↓reduceIte]
          rw [bind_ok]
          simp only [hbn]
          rfl
        · replace h := (body_dite_neg hbt).symm.trans h
          simp only [hbt, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨a7, c7, h⟩ := body_bind_lift_ok h
          obtain ⟨a8, mid8, hins, h⟩ := body_bind_ok h
          obtain ⟨hv, -⟩ := body_lift_ok h
          obtain rfl := (Result.ok_injective hv)
          have ha7 : a7.1 = alloc.sync.Arc.deref self.name_map := by
            unfold env.Environment.name_map_mut at c7
            obtain ⟨li, -, c7⟩ := Leap.Refinement.Fixpoint.bind_eq_ok c7
            obtain ⟨mm, hmm, c7⟩ := Leap.Refinement.Fixpoint.bind_eq_ok c7
            simp only [alloc.sync.Arc.make_mut] at hmm
            obtain rfl := (Result.ok_injective hmm).symm
            obtain rfl := Result.ok_injective c7
            exact hbn
          have hfm' : ∀ fm, a7.1.flat = some fm →
              FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
            rw [ha7]; exact hfm
          have hins' : storage.Map.insert (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
              (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
              alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
              PairArcStrU32.Insts.Leap_kernelStoragePageRecord a7.1 display n = ok a8 :=
            Leap.Host.Accessors.mapInsert_Arc_Str_U32_Global_ArcStr_CloneArc_PairArcStrU32 hfm' hqb hins
          simp only [ha7, alloc.sync.Arc.deref] at hins'
          rw [hins']
          rw [bind_ok]
          rw [bind_ok]
          unfold env.Environment.name_map_mut at c7
          obtain ⟨⟨i, i1⟩, hfl, c7⟩ := Leap.Refinement.Fixpoint.bind_eq_ok c7
          obtain ⟨mm, hmm, c7⟩ := Leap.Refinement.Fixpoint.bind_eq_ok c7
          simp only [alloc.sync.Arc.make_mut] at hmm
          obtain rfl := (Result.ok_injective hmm).symm
          obtain rfl := Result.ok_injective c7
          change Std.bind (env.fresh_label self.last_label) _ = Result.ok _
          rw [hfl]
          rw [bind_ok]
          rfl

private abbrev vacantEntryFlat {K V : Type} (entry : storage.VacantEntry K V) :=
  match entry with
  | .Local _ => none
  | .Overlay map _ => map.flat

/-- A vacant entry borrows the map's flat base, when there is one. -/
private theorem vacantEntry_flat {K V : Type} {hash : core.hash.Hash K} {eq : core.cmp.Eq K}
    {stable : storage.StableHash K} {cloneK : core.clone.Clone K} {cloneV : core.clone.Clone V}
    {record : storage.PageRecord (K × V)} {m : storage.Map K V} {key : K}
    {entry : storage.VacantEntry K V} {back : storage.Entry K V → storage.Map K V}
    (h : storage.Map.entry hash eq stable cloneK cloneV record m key = ok (.Vacant entry, back)) :
    vacantEntryFlat entry = m.flat := by
  have overlay (run : storage.Map.overlay_entry hash eq stable cloneK cloneV record m key =
      ok (.Vacant entry, back)) :
      vacantEntryFlat entry = m.flat := by
    unfold storage.Map.overlay_entry at run
    obtain ⟨found, _, run⟩ := bind_eq_ok run
    cases found with
    | none =>
      cases (Prod.mk.inj (Result.ok_injective run)).1
      rfl
    | some value =>
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      cases (Prod.mk.inj (Result.ok_injective run)).1
  unfold storage.Map.entry at h
  dsimp only at h
  by_cases flat : core.option.Option.is_none m.flat = true
  · rw [ite_eq_left flat] at h
    by_cases undo : core.option.Option.is_none m.undo = true
    · rw [ite_eq_left undo] at h
      unfold storage.Map.local_entry at h
      obtain ⟨⟨localEntry, _⟩, _, h⟩ := bind_eq_ok h
      cases localEntry with
      | Occupied _ =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).1
      | Vacant _ =>
        cases (Prod.mk.inj (Result.ok_injective h)).1
        symm
        simpa [core.option.Option.is_none] using flat
    · rw [ite_eq_right undo] at h
      exact overlay h
  · rw [ite_eq_right flat] at h
    exact overlay h

/-- Looking up the key of a vacant entry leaves the entry available for insertion. -/
private theorem vacantEntry_with_key_entry {K V : Type} {hash : core.hash.Hash K}
    {eq : core.cmp.Eq K} {stable : storage.StableHash K} {clone : core.clone.Clone K}
    {entry entry' : storage.VacantEntry K V} {key : K}
    {back : storage.VacantEntry K V → storage.VacantEntry K V}
    (h : storage.VacantEntry.with_key hash eq stable clone entry = ok ((key, entry'), back)) :
    entry' = entry := by
  unfold storage.VacantEntry.with_key at h
  cases entry with
  | Local _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).1).2.symm
  | Overlay _ _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).1).2.symm

/-- Replay the map lookup and the display and name insertion calls of `Environment::intern_name_in`. -/
theorem env.Environment.intern_name_in_src {self : env.Environment} {key : env.NameKey}
    {buf : String} {track : Bool} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : U32 × env.Environment × String}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.names.base)
    (hintern : ∀ fm, self.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, (alloc.sync.Arc.deref self.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.Environment.intern_name_in self key buf track).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.intern_name_in self key buf track).entry q = ok (r, rest)) :
    env.Environment.intern_name_in self key buf track = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.env.Environment.intern_name_in.eq_body] at h
  unfold Kernel.env.Environment.intern_name_in
  obtain ⟨len, lenEq, h⟩ := body_bind_lift_ok h
  obtain ⟨converted, convertedEq, h⟩ := body_bind_lift_ok h
  obtain ⟨n, indexEq, h⟩ := body_bind_lift_ok h
  obtain ⟨⟨entry, putEntry⟩, afterEntry, entryRun, h⟩ := body_bind_ok h
  have entryEq := storage.Map.entry_src hintern hq entryRun
  obtain ⟨_, consumed⟩ := body_prefix _ _ entryRun
  have legalEntry := allReplies_suffix (consumed ▸ hq)
  rw [lenEq, bind_ok, convertedEq, bind_ok, indexEq, bind_ok, entryEq, bind_ok]
  cases entry with
  | Occupied found => exact (body_lift_ok h).1
  | Vacant entry =>
    obtain ⟨⟨⟨lookupKey, keyed⟩, putKey⟩, keyEq, h⟩ := body_bind_lift_ok h
    have entryId := vacantEntry_with_key_entry keyEq
    have flatEq := vacantEntry_flat entryEq
    change Std.bind (storage.VacantEntry.with_key env.NameKey.Insts.CoreHashHash
      env.NameKey.Insts.CoreCmpEq env.NameKey.Insts.Leap_kernelStorageStableHash
      env.NameKey.Insts.CoreCloneClone entry) _ = Result.ok r
    rw [keyEq, bind_ok]
    obtain ⟨display, afterDisplay, displayRun, h⟩ := body_bind_ok h
    let formatName : Result ((String × env.NameKey × alloc.sync.Arc Str) ⊕ (U32 × env.Environment × String)) :=
      match (generalizing := false) lookupKey with
      | .Root =>
        let updated := putEntry (.Vacant (putKey keyed))
        ok (Sum.inr (0#u32, { self with name_intern := updated }, buf))
      | .Str parent part => do
        let (display, buffer) ← env.format_str_display self.names parent part buf
        ok (Sum.inl (buffer, lookupKey, display))
      | .Num parent part => do
        let (display, buffer) ← env.format_num_display self.names parent part buf
        ok (Sum.inl (buffer, lookupKey, display))
    have formatted : formatName = ok display := by
      unfold formatName
      cases lookupKey with
      | Root => exact (body_lift_ok displayRun).1
      | Str parent part =>
        obtain ⟨text, _, fmtRun, displayRun⟩ := body_bind_ok displayRun
        have fmtEq := env.format_str_display_src hnames legalEntry fmtRun
        change Std.bind (Kernel.env.format_str_display self.names parent part buf) _ = Result.ok display
        rw [fmtEq, bind_ok]
        exact (body_lift_ok displayRun).1
      | Num parent part =>
        obtain ⟨text, _, fmtRun, displayRun⟩ := body_bind_ok displayRun
        have fmtEq := env.format_num_display_src hnames legalEntry fmtRun
        change Std.bind (Kernel.env.format_num_display self.names parent part buf) _ = Result.ok display
        rw [fmtEq, bind_ok]
        exact (body_lift_ok displayRun).1
    obtain ⟨_, consumedDisplay⟩ := body_prefix _ _ displayRun
    have legalDisplay := allReplies_suffix (consumedDisplay ▸ legalEntry)
    change Std.bind formatName _ = Result.ok r
    rw [formatted, bind_ok]
    cases display with
    | inr out => exact (body_lift_ok h).1
    | inl out =>
      obtain ⟨buffer, name', text⟩ := out
      obtain ⟨i, castEq, h⟩ := body_bind_lift_ok h
      obtain ⟨_, assertEq, h⟩ := body_bind_lift_ok h
      obtain ⟨inserted, afterInsert, insertRun, h⟩ := body_bind_ok h
      have keyedOK : ∀ fm, vacantEntryFlat keyed = some fm →
          FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
        intro fm hf
        rw [entryId, flatEq] at hf
        exact hintern fm hf
      have insertEq := storage.VacantEntry.insert_src (self := keyed) (value := n)
        (by
          intro fm hf
          apply keyedOK fm
          cases keyed <;> exact hf)
        legalDisplay insertRun
      obtain ⟨_, consumedInsert⟩ := body_prefix _ _ insertRun
      have legalInsert := allReplies_suffix (consumedInsert ▸ legalDisplay)
      obtain ⟨result, _, recordRun, h⟩ := body_bind_ok h
      let updated := { self with name_intern := putEntry (.Vacant (putKey inserted)) }
      have recordEq : env.Environment.record_new_name updated n name' text track = ok result :=
        env.Environment.record_new_name_src hmap legalInsert recordRun
      change Std.bind (lift (UScalar.cast .Usize n)) _ = Result.ok r
      rw [castEq, bind_ok, assertEq, bind_ok, insertEq, bind_ok]
      change Std.bind (Kernel.env.Environment.record_new_name updated n name' text track) _ = Result.ok r
      rw [recordEq, bind_ok]
      exact (body_lift_ok h).1

private abbrev NameInternState :=
  alloc.sync.Arc (storage.Map U32 (alloc.sync.Arc env.Decl)) ×
  verified_arena.Arena (alloc.sync.Arc Str) × alloc.sync.Arc (storage.Map (alloc.sync.Arc Str) U32) ×
  verified_arena.Arena env.NameKey × storage.Map env.NameKey U32 × Option (alloc.sync.Arc env.CheckingCache) ×
  env.MapLedger × env.MapLedger × U64 × Usize × Option (alloc.vec.Vec U32) × U32 × String × Bool ×
  env.CompactNameIntern × U32 × Usize × Usize × Slice env.NameKey

private abbrev NameInternResult := U32 × env.Environment × String

/-- Replay the reads and insertion of the compact string-name probe. -/
theorem env.Environment.str_name_in_loop_src
    {part : Str} {putCompact : Option env.CompactNameIntern → Option env.CompactNameIntern}
    {decls : alloc.sync.Arc (storage.Map U32 (alloc.sync.Arc env.Decl))}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {nameMap : alloc.sync.Arc (storage.Map (alloc.sync.Arc Str) U32)}
    {keys : verified_arena.Arena env.NameKey} {nameIntern : storage.Map env.NameKey U32}
    {cache : Option (alloc.sync.Arc env.CheckingCache)} {declsLedger namesLedger : env.MapLedger}
    {label : U64} {undo : Usize} {written : Option (alloc.vec.Vec U32)} {pre : U32}
    {buf : String} {track : Bool} {compact : env.CompactNameIntern} {hash : U32}
    {mask slot : Usize} {tail : Slice env.NameKey}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × env.Environment × String}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord names.base) (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord keys.base)
    (hmap : ∀ fm, (alloc.sync.Arc.deref nameMap).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.Environment.str_name_in_loop part putCompact decls names nameMap
        keys nameIntern cache declsLedger namesLedger label undo written pre buf track compact hash mask slot tail).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.str_name_in_loop part putCompact decls names nameMap
        keys nameIntern cache declsLedger namesLedger label undo written pre buf track compact hash mask slot tail).entry
      q = ok (r, rest)) :
    env.Environment.str_name_in_loop part putCompact decls names nameMap keys nameIntern cache declsLedger
      namesLedger label undo written pre buf track compact hash mask slot tail = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.env.Environment.str_name_in_loop.eq_body] at h
  have replay : (∃ used, q = used ++ rest) ∧ (FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord names.base → FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord keys.base →
      (∀ fm, (alloc.sync.Arc.deref nameMap).flat = some fm →
        FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
      AllReplies (LegalReply pureClosures own) q →
      env.Environment.str_name_in_loop part putCompact decls names nameMap keys nameIntern cache declsLedger
        namesLedger label undo written pre buf track compact hash mask slot tail = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (p : Str × (Option env.CompactNameIntern → Option env.CompactNameIntern) × NameInternState)
        (start : Cursor pureSignature) (out : NameInternResult) (finish : Cursor pureSignature) =>
        (∃ used, start = used ++ finish) ∧
          (match p with
          | ⟨part, putCompact, decls, names, nameMap, keys, nameIntern, cache, declsLedger, namesLedger,
                label, undo, written, pre, buf, track, compact, hash, mask, slot, tail⟩ =>
            FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord names.base → FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord keys.base →
              (∀ fm, (alloc.sync.Arc.deref nameMap).flat = some fm →
                FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
              AllReplies (LegalReply pureClosures own) start →
              env.Environment.str_name_in_loop part putCompact decls names nameMap keys nameIntern cache
                declsLedger namesLedger label undo written pre buf track compact hash mask slot tail = ok out))
      _ ?_ () (part, putCompact, decls, names, nameMap, keys, nameIntern, cache, declsLedger, namesLedger,
        label, undo, written, pre, buf, track, compact, hash, mask, slot, tail) q r rest h
    intro _ ⟨sPart, put, ds, ns, nm, ks, ni, ca, dl, nl, tag, un, wr, pr, buffer, all, ci, code, filter, cursor, suffix⟩
      callCore ih start out finish run
    have consumed := fun j x q w mid hs => (ih j x q w mid hs).1
    refine ⟨member_prefix consumed _ _ run, ?_⟩
    change FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ns.base → FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ks.base →
      (∀ fm, (alloc.sync.Arc.deref nm).flat = some fm →
        FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
      AllReplies (LegalReply pureClosures own) start →
      Kernel.env.Environment.str_name_in_loop sPart put ds ns nm ks ni ca dl nl tag un wr pr
        buffer all ci code filter cursor suffix = ok out
    intro namesOK keysOK mapOK legal
    rw [Kernel.env.Environment.str_name_in_loop.eq_def]
    dsimp only at run
    obtain ⟨⟨storedHash, storedName⟩, slotEq, run⟩ := bind_lift_ok run
    rw [slotEq, bind_ok]
    let dispatch (s : NameInternResult ⊕ NameInternState) :=
      match (generalizing := false) s with
      | .inl result => Result.ok result
      | .inr args =>
        let (ds', ns', nm', ks', ni', ca', dl', nl', tag', un', wr', pr', buf', all', ci', code',
          filter', cursor', suffix') := args
        Kernel.env.Environment.str_name_in_loop sPart put ds' ns' nm' ks' ni' ca' dl' nl' tag' un' wr'
          pr' buf' all' ci' code' filter' cursor' suffix'
    change Std.bind _ dispatch = Result.ok out
    obtain ⟨step, mid, stepRun, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, stepPrefix⟩ := member_prefix consumed _ _ stepRun
    have legalMid := allReplies_suffix (stepPrefix ▸ legal)
    by_cases empty : storedName = 0#u32
    · rw [dite_eq_left empty] at stepRun
      rw [ite_eq_left empty]
      obtain ⟨len, lenEq, stepRun⟩ := bind_lift_ok stepRun
      obtain ⟨converted, convertedEq, stepRun⟩ := bind_lift_ok stepRun
      obtain ⟨index, indexEq, stepRun⟩ := bind_lift_ok stepRun
      obtain ⟨_, checkEq, stepRun⟩ := bind_lift_ok stepRun
      obtain ⟨len', len'Eq, stepRun⟩ := bind_lift_ok stepRun
      obtain ⟨lhs, lhsEq, stepRun⟩ := bind_lift_ok stepRun
      obtain ⟨rhs, rhsEq, stepRun⟩ := bind_lift_ok stepRun
      obtain ⟨compact', compactEq, stepRun⟩ := bind_lift_ok stepRun
      obtain ⟨part', partEq, stepRun⟩ := bind_lift_ok stepRun
      obtain ⟨formatted, afterFormat, formatRun, stepRun⟩ := bind_body_ok stepRun
      have formatEq := env.format_str_display_src namesOK legal formatRun
      obtain ⟨_, formatPrefix⟩ := body_prefix _ _ formatRun
      have legalFormat := allReplies_suffix (formatPrefix ▸ legal)
      obtain ⟨⟨id, env'⟩, _, recordRun, stepRun⟩ := bind_body_ok stepRun
      let updated : env.Environment :=
        { decls := ds, names := ns, name_map := nm, name_keys := ks, name_intern := ni,
          compact_name_intern := put (some compact'), checking_cache := ca, decls_ledger := dl,
          names_ledger := nl, last_label := tag, saved_decls_undo := un, written := wr }
      have recordEq : env.Environment.record_new_name updated index (.Str pr part') formatted.1 all =
          ok (id, env') :=
        env.Environment.record_new_name_src mapOK legalFormat recordRun
      have stepEq : Sum.inl (id, env', formatted.2) = step :=
        Result.ok_injective (MBody.evalWith_lift_ok stepRun).1
      rw [← stepEq] at run
      refine Eq.trans (congrArg (fun value => Std.bind value dispatch)
        (show _ = Result.ok (Sum.inl (id, env', formatted.2)) from ?_)) ?_
      · rw [lenEq, bind_ok, convertedEq, bind_ok, indexEq, bind_ok, checkEq, bind_ok]
        nth_rewrite 1 [len'Eq]
        rw [bind_ok, lhsEq, bind_ok]
        change Std.bind (lift (ci.slots.len.wrapping_mul 3#usize)) _ = Result.ok (Sum.inl (id, env', formatted.2))
        rw [rhsEq, bind_ok, compactEq, bind_ok, partEq, bind_ok, formatEq, bind_ok]
        obtain ⟨display, buffer'⟩ := formatted
        change Std.bind (Kernel.env.Environment.record_new_name updated index (.Str pr part') display all) _ =
          Result.ok (Sum.inl (id, env', buffer'))
        rw [recordEq, bind_ok]
        rfl
      · rw [bind_ok]
        exact (MBody.evalWith_lift_ok run).1
    · rw [dite_eq_right empty] at stepRun
      rw [ite_eq_right empty]
      obtain ⟨matched, afterMatch, matchRun, stepRun⟩ := MBody.evalWith_bind_ok stepRun
      let advance (value : Unit ⊕ NameInternResult) : Result (NameInternResult ⊕ NameInternState) :=
        match value with
        | .inl _ => do
          let i ← lift (cursor.wrapping_add 1#usize)
          let next ← lift (i &&& filter)
          ok (Sum.inr (ds, ns, nm, ks, ni, ca, dl, nl, tag, un, wr, pr, buffer, all, ci, code, filter, next, suffix))
        | .inr t => ok (Sum.inl t)
      change Std.bind (Std.bind _ advance) dispatch = Result.ok out
      refine Eq.trans (congrArg (fun value => Std.bind (Std.bind value advance) dispatch)
        (show _ = Result.ok matched from ?_)) ?_
      · by_cases hashEq : storedHash = code
        · rw [dite_eq_left hashEq] at matchRun
          rw [ite_eq_left hashEq]
          obtain ⟨id, idEq, matchRun⟩ := bind_lift_ok matchRun
          obtain ⟨idx, idxEq, matchRun⟩ := bind_lift_ok matchRun
          obtain ⟨key, afterKey, keyRun, matchRun⟩ := MBody.evalWith_bind_ok matchRun
          have keyEq : (if idx < suffix.len then suffix.index_usize idx else
              verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
                env.NameKey.Insts.Leap_kernelStoragePageRecord ks idx) = ok key := by
            by_cases tailIndex : idx < suffix.len
            · rw [dite_eq_left tailIndex] at keyRun
              rw [ite_eq_left tailIndex]
              exact (MBody.evalWith_lift_ok keyRun).1
            · rw [dite_eq_right tailIndex] at keyRun
              rw [ite_eq_right tailIndex]
              exact arena_index_transfer .NameKey keysOK legal (MBody.evalWith_ofBody_ok keyRun)
          nth_rewrite 1 [idEq]
          rw [bind_ok, idxEq, bind_ok]
          change Std.bind (if idx < suffix.len then suffix.index_usize idx else
            verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
              env.NameKey.Insts.Leap_kernelStoragePageRecord ks idx) _ = Result.ok matched
          rw [keyEq, bind_ok]
          exact (MBody.evalWith_lift_ok matchRun).1
        · rw [dite_eq_right hashEq] at matchRun
          rw [ite_eq_right hashEq]
          exact (MBody.evalWith_lift_ok matchRun).1
      · rw [bind_ok]
        have advanceEq : advance matched = Result.ok step := (MBody.evalWith_lift_ok stepRun).1
        rw [advanceEq, bind_ok]
        cases matched with
        | inl _ =>
          unfold advance at advanceEq
          obtain ⟨_, _, advanceEq⟩ := bind_eq_ok advanceEq
          obtain ⟨next, _, advanceEq⟩ := bind_eq_ok advanceEq
          have stepEq := Result.ok_injective advanceEq
          rw [← stepEq] at run ⊢
          exact (ih () (sPart, put, ds, ns, nm, ks, ni, ca, dl, nl, tag, un, wr, pr, buffer, all,
            ci, code, filter, next, suffix) mid out finish (MBody.evalWith_call_ok run)).2 namesOK keysOK mapOK legalMid
        | inr result =>
          have stepEq : Sum.inl result = step := Result.ok_injective advanceEq
          rw [← stepEq] at run ⊢
          exact (MBody.evalWith_lift_ok run).1
  exact replay.2 hnames hkeys hmap hq

private abbrev NumNameInternState :=
  alloc.sync.Arc (storage.Map U32 (alloc.sync.Arc env.Decl)) ×
  verified_arena.Arena (alloc.sync.Arc Str) × alloc.sync.Arc (storage.Map (alloc.sync.Arc Str) U32) ×
  verified_arena.Arena env.NameKey × storage.Map env.NameKey U32 × Option (alloc.sync.Arc env.CheckingCache) ×
  env.MapLedger × env.MapLedger × U64 × Usize × Option (alloc.vec.Vec U32) × U32 × num_bigint.biguint.BigUint × String × Bool ×
  env.CompactNameIntern × U32 × Usize × Usize × Slice env.NameKey

/-- Replay the reads and insertion of the compact numeric-name probe. -/
theorem env.Environment.num_name_in_loop_src
    {putCompact : Option env.CompactNameIntern → Option env.CompactNameIntern}
    {decls : alloc.sync.Arc (storage.Map U32 (alloc.sync.Arc env.Decl))}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {nameMap : alloc.sync.Arc (storage.Map (alloc.sync.Arc Str) U32)}
    {keys : verified_arena.Arena env.NameKey} {nameIntern : storage.Map env.NameKey U32}
    {cache : Option (alloc.sync.Arc env.CheckingCache)} {declsLedger namesLedger : env.MapLedger}
    {label : U64} {undo : Usize} {written : Option (alloc.vec.Vec U32)} {pre : U32}
    {num : num_bigint.biguint.BigUint} {buf : String} {track : Bool} {compact : env.CompactNameIntern} {hash : U32}
    {mask slot : Usize} {tail : Slice env.NameKey}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × env.Environment × String}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord names.base) (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord keys.base)
    (hmap : ∀ fm, (alloc.sync.Arc.deref nameMap).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.Environment.num_name_in_loop putCompact decls names nameMap
        keys nameIntern cache declsLedger namesLedger label undo written pre num buf track compact hash mask slot tail).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.num_name_in_loop putCompact decls names nameMap
        keys nameIntern cache declsLedger namesLedger label undo written pre num buf track compact hash mask slot tail).entry
      q = ok (r, rest)) :
    env.Environment.num_name_in_loop putCompact decls names nameMap keys nameIntern cache declsLedger
      namesLedger label undo written pre num buf track compact hash mask slot tail = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.env.Environment.num_name_in_loop.eq_body] at h
  have replay : (∃ used, q = used ++ rest) ∧ (FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord names.base → FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord keys.base →
      (∀ fm, (alloc.sync.Arc.deref nameMap).flat = some fm →
        FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
      AllReplies (LegalReply pureClosures own) q →
      env.Environment.num_name_in_loop putCompact decls names nameMap keys nameIntern cache declsLedger
        namesLedger label undo written pre num buf track compact hash mask slot tail = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (p : (Option env.CompactNameIntern → Option env.CompactNameIntern) × NumNameInternState)
        (start : Cursor pureSignature) (out : NameInternResult) (finish : Cursor pureSignature) =>
        (∃ used, start = used ++ finish) ∧
          (match p with
          | ⟨putCompact, decls, names, nameMap, keys, nameIntern, cache, declsLedger, namesLedger,
                label, undo, written, pre, num, buf, track, compact, hash, mask, slot, tail⟩ =>
            FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord names.base → FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord keys.base →
              (∀ fm, (alloc.sync.Arc.deref nameMap).flat = some fm →
                FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
              AllReplies (LegalReply pureClosures own) start →
              env.Environment.num_name_in_loop putCompact decls names nameMap keys nameIntern cache
                declsLedger namesLedger label undo written pre num buf track compact hash mask slot tail = ok out))
      _ ?_ () (putCompact, decls, names, nameMap, keys, nameIntern, cache, declsLedger, namesLedger,
        label, undo, written, pre, num, buf, track, compact, hash, mask, slot, tail) q r rest h
    intro _ ⟨put, ds, ns, nm, ks, ni, ca, dl, nl, tag, un, wr, pr, number, buffer, all, ci, code, filter, cursor, suffix⟩
      callCore ih start out finish run
    have consumed := fun j x q w mid hs => (ih j x q w mid hs).1
    refine ⟨member_prefix consumed _ _ run, ?_⟩
    change FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ns.base → FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ks.base →
      (∀ fm, (alloc.sync.Arc.deref nm).flat = some fm →
        FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
      AllReplies (LegalReply pureClosures own) start →
      Kernel.env.Environment.num_name_in_loop put ds ns nm ks ni ca dl nl tag un wr pr
        number buffer all ci code filter cursor suffix = ok out
    intro namesOK keysOK mapOK legal
    rw [Kernel.env.Environment.num_name_in_loop.eq_def]
    dsimp only at run
    obtain ⟨⟨storedHash, storedName⟩, slotEq, run⟩ := bind_lift_ok run
    rw [slotEq, bind_ok]
    let dispatch (s : NameInternResult ⊕ NumNameInternState) :=
      match (generalizing := false) s with
      | .inl result => Result.ok result
      | .inr args =>
        let (ds', ns', nm', ks', ni', ca', dl', nl', tag', un', wr', pr', number', buf', all', ci', code',
          filter', cursor', suffix') := args
        Kernel.env.Environment.num_name_in_loop put ds' ns' nm' ks' ni' ca' dl' nl' tag' un' wr'
          pr' number' buf' all' ci' code' filter' cursor' suffix'
    change Std.bind _ dispatch = Result.ok out
    obtain ⟨step, mid, stepRun, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, stepPrefix⟩ := member_prefix consumed _ _ stepRun
    have legalMid := allReplies_suffix (stepPrefix ▸ legal)
    by_cases empty : storedName = 0#u32
    · rw [dite_eq_left empty] at stepRun
      rw [ite_eq_left empty]
      obtain ⟨len, lenEq, stepRun⟩ := bind_lift_ok stepRun
      obtain ⟨converted, convertedEq, stepRun⟩ := bind_lift_ok stepRun
      obtain ⟨index, indexEq, stepRun⟩ := bind_lift_ok stepRun
      obtain ⟨_, checkEq, stepRun⟩ := bind_lift_ok stepRun
      obtain ⟨len', len'Eq, stepRun⟩ := bind_lift_ok stepRun
      obtain ⟨lhs, lhsEq, stepRun⟩ := bind_lift_ok stepRun
      obtain ⟨rhs, rhsEq, stepRun⟩ := bind_lift_ok stepRun
      obtain ⟨compact', compactEq, stepRun⟩ := bind_lift_ok stepRun
      obtain ⟨formatted, afterFormat, formatRun, stepRun⟩ := bind_body_ok stepRun
      have formatEq := env.format_num_display_src namesOK legal formatRun
      obtain ⟨_, formatPrefix⟩ := body_prefix _ _ formatRun
      have legalFormat := allReplies_suffix (formatPrefix ▸ legal)
      obtain ⟨⟨id, env'⟩, _, recordRun, stepRun⟩ := bind_body_ok stepRun
      let updated : env.Environment :=
        { decls := ds, names := ns, name_map := nm, name_keys := ks, name_intern := ni,
          compact_name_intern := put (some compact'), checking_cache := ca, decls_ledger := dl,
          names_ledger := nl, last_label := tag, saved_decls_undo := un, written := wr }
      have recordEq : env.Environment.record_new_name updated index (.Num pr number) formatted.1 all =
          ok (id, env') :=
        env.Environment.record_new_name_src mapOK legalFormat recordRun
      have stepEq : Sum.inl (id, env', formatted.2) = step :=
        Result.ok_injective (MBody.evalWith_lift_ok stepRun).1
      rw [← stepEq] at run
      refine Eq.trans (congrArg (fun value => Std.bind value dispatch)
        (show _ = Result.ok (Sum.inl (id, env', formatted.2)) from ?_)) ?_
      · rw [lenEq, bind_ok, convertedEq, bind_ok, indexEq, bind_ok, checkEq, bind_ok]
        nth_rewrite 1 [len'Eq]
        rw [bind_ok, lhsEq, bind_ok]
        change Std.bind (lift (ci.slots.len.wrapping_mul 3#usize)) _ = Result.ok (Sum.inl (id, env', formatted.2))
        rw [rhsEq, bind_ok, compactEq, bind_ok, formatEq, bind_ok]
        obtain ⟨display, buffer'⟩ := formatted
        change Std.bind (Kernel.env.Environment.record_new_name updated index (.Num pr number) display all) _ =
          Result.ok (Sum.inl (id, env', buffer'))
        rw [recordEq, bind_ok]
        rfl
      · rw [bind_ok]
        exact (MBody.evalWith_lift_ok run).1
    · rw [dite_eq_right empty] at stepRun
      rw [ite_eq_right empty]
      obtain ⟨matched, afterMatch, matchRun, stepRun⟩ := MBody.evalWith_bind_ok stepRun
      let advance (value : Unit ⊕ NameInternResult) : Result (NameInternResult ⊕ NumNameInternState) :=
        match value with
        | .inl _ => do
          let i ← lift (cursor.wrapping_add 1#usize)
          let next ← lift (i &&& filter)
          ok (Sum.inr (ds, ns, nm, ks, ni, ca, dl, nl, tag, un, wr, pr, number, buffer, all, ci, code, filter, next, suffix))
        | .inr t => ok (Sum.inl t)
      change Std.bind (Std.bind _ advance) dispatch = Result.ok out
      refine Eq.trans (congrArg (fun value => Std.bind (Std.bind value advance) dispatch)
        (show _ = Result.ok matched from ?_)) ?_
      · by_cases hashEq : storedHash = code
        · rw [dite_eq_left hashEq] at matchRun
          rw [ite_eq_left hashEq]
          obtain ⟨id, idEq, matchRun⟩ := bind_lift_ok matchRun
          obtain ⟨idx, idxEq, matchRun⟩ := bind_lift_ok matchRun
          obtain ⟨key, afterKey, keyRun, matchRun⟩ := MBody.evalWith_bind_ok matchRun
          have keyEq : (if idx < suffix.len then suffix.index_usize idx else
              verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
                env.NameKey.Insts.Leap_kernelStoragePageRecord ks idx) = ok key := by
            by_cases tailIndex : idx < suffix.len
            · rw [dite_eq_left tailIndex] at keyRun
              rw [ite_eq_left tailIndex]
              exact (MBody.evalWith_lift_ok keyRun).1
            · rw [dite_eq_right tailIndex] at keyRun
              rw [ite_eq_right tailIndex]
              exact arena_index_transfer .NameKey keysOK legal (MBody.evalWith_ofBody_ok keyRun)
          nth_rewrite 1 [idEq]
          rw [bind_ok, idxEq, bind_ok]
          change Std.bind (if idx < suffix.len then suffix.index_usize idx else
            verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
              env.NameKey.Insts.Leap_kernelStoragePageRecord ks idx) _ = Result.ok matched
          rw [keyEq, bind_ok]
          exact (MBody.evalWith_lift_ok matchRun).1
        · rw [dite_eq_right hashEq] at matchRun
          rw [ite_eq_right hashEq]
          exact (MBody.evalWith_lift_ok matchRun).1
      · rw [bind_ok]
        have advanceEq : advance matched = Result.ok step := (MBody.evalWith_lift_ok stepRun).1
        rw [advanceEq, bind_ok]
        cases matched with
        | inl _ =>
          unfold advance at advanceEq
          obtain ⟨_, _, advanceEq⟩ := bind_eq_ok advanceEq
          obtain ⟨next, _, advanceEq⟩ := bind_eq_ok advanceEq
          have stepEq := Result.ok_injective advanceEq
          rw [← stepEq] at run ⊢
          exact (ih () (put, ds, ns, nm, ks, ni, ca, dl, nl, tag, un, wr, pr, number, buffer, all,
            ci, code, filter, next, suffix) mid out finish (MBody.evalWith_call_ok run)).2 namesOK keysOK mapOK legalMid
        | inr result =>
          have stepEq : Sum.inl result = step := Result.ok_injective advanceEq
          rw [← stepEq] at run ⊢
          exact (MBody.evalWith_lift_ok run).1
  exact replay.2 hnames hkeys hmap hq

/-- Transfer a string name through the compact probe or the general name map. -/
theorem env.Environment.str_name_in_src {self : env.Environment} {pre : U32}
    {part : Str} {buf : String} {track : Bool} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U32 × env.Environment × String}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.names.base) (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.name_keys.base)
    (hintern : ∀ fm, self.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, (alloc.sync.Arc.deref self.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.Environment.str_name_in self pre part buf track).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.str_name_in self pre part buf track).entry q = ok (r, rest)) :
    env.Environment.str_name_in self pre part buf track = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.env.Environment.str_name_in.eq_body] at h
  unfold Kernel.env.Environment.str_name_in
  obtain ⟨⟨table, put⟩, tableEq, h⟩ := body_bind_lift_ok h
  rw [tableEq, bind_ok]
  cases table with
  | none =>
    obtain ⟨arc, arcEq, h⟩ := body_bind_lift_ok h
    change Std.bind (core.convert.IntoFrom.into alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str part)
      _ = Result.ok r
    rw [arcEq, bind_ok]
    exact env.Environment.intern_name_in_src (self := { self with compact_name_intern := put none })
      hnames hintern hmap hq h
  | some compact =>
    obtain ⟨hash, hashEq, h⟩ := body_bind_lift_ok h
    obtain ⟨mask, maskEq, h⟩ := body_bind_lift_ok h
    obtain ⟨word, wordEq, h⟩ := body_bind_lift_ok h
    obtain ⟨slot, slotEq, h⟩ := body_bind_lift_ok h
    obtain ⟨tail, tailEq, h⟩ := body_bind_lift_ok h
    change Std.bind (Kernel.env.CompactNameIntern.hash_str pre part) _ = Result.ok r
    rw [hashEq, bind_ok]
    change Std.bind (lift (compact.slots.len.wrapping_sub 1#usize)) _ = Result.ok r
    rw [maskEq, bind_ok, wordEq, bind_ok, slotEq, bind_ok, tailEq, bind_ok]
    exact env.Environment.str_name_in_loop_src hnames hkeys hmap hq h

/-- Transfer a numeric name through the compact probe or the general name map. -/
theorem env.Environment.num_name_in_src {self : env.Environment} {pre : U32}
    {num : num_bigint.biguint.BigUint} {buf : String} {track : Bool} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U32 × env.Environment × String}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.names.base) (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.name_keys.base)
    (hintern : ∀ fm, self.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, (alloc.sync.Arc.deref self.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.Environment.num_name_in self pre num buf track).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.num_name_in self pre num buf track).entry q = ok (r, rest)) :
    env.Environment.num_name_in self pre num buf track = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.env.Environment.num_name_in.eq_body] at h
  unfold Kernel.env.Environment.num_name_in
  obtain ⟨⟨table, put⟩, tableEq, h⟩ := body_bind_lift_ok h
  rw [tableEq, bind_ok]
  cases table with
  | none =>
    exact env.Environment.intern_name_in_src (self := { self with compact_name_intern := put none })
      hnames hintern hmap hq h
  | some compact =>
    obtain ⟨hash, hashEq, h⟩ := body_bind_lift_ok h
    obtain ⟨mask, maskEq, h⟩ := body_bind_lift_ok h
    obtain ⟨word, wordEq, h⟩ := body_bind_lift_ok h
    obtain ⟨slot, slotEq, h⟩ := body_bind_lift_ok h
    obtain ⟨tail, tailEq, h⟩ := body_bind_lift_ok h
    change Std.bind (Kernel.env.CompactNameIntern.hash_num pre num) _ = Result.ok r
    rw [hashEq, bind_ok]
    change Std.bind (lift (compact.slots.len.wrapping_sub 1#usize)) _ = Result.ok r
    rw [maskEq, bind_ok, wordEq, bind_ok, slotEq, bind_ok, tailEq, bind_ok]
    exact env.Environment.num_name_in_loop_src hnames hkeys hmap hq h

/-- A legal twin run of `Environment::str_name` supplies the source result of string interning. -/
theorem env.Environment.str_name_src {self : env.Environment} {pre : U32}
    {part : Str} {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × env.Environment}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.names.base) (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.name_keys.base)
    (hintern : ∀ fm, self.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, (alloc.sync.Arc.deref self.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.Environment.str_name self pre part).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.str_name self pre part).entry q = ok (r, rest)) :
    env.Environment.str_name self pre part = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.env.Environment.str_name.eq_body] at h
  unfold Kernel.env.Environment.str_name
  obtain ⟨buf, bufEq, h⟩ := body_bind_lift_ok h
  obtain ⟨out, _, internRun, h⟩ := body_bind_ok h
  have internEq := env.Environment.str_name_in_src hnames hkeys hintern hmap hq internRun
  rw [bufEq, bind_ok, internEq, bind_ok]
  exact (body_lift_ok h).1

/-- A legal twin run of `Environment::num_name` supplies the source result of numeric interning. -/
theorem env.Environment.num_name_src {self : env.Environment} {pre : U32}
    {num : num_bigint.biguint.BigUint} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U32 × env.Environment}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.names.base) (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.name_keys.base)
    (hintern : ∀ fm, self.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, (alloc.sync.Arc.deref self.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.Environment.num_name self pre num).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.num_name self pre num).entry q = ok (r, rest)) :
    env.Environment.num_name self pre num = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.env.Environment.num_name.eq_body] at h
  unfold Kernel.env.Environment.num_name
  obtain ⟨buf, bufEq, h⟩ := body_bind_lift_ok h
  obtain ⟨out, _, internRun, h⟩ := body_bind_ok h
  have internEq := env.Environment.num_name_in_src hnames hkeys hintern hmap hq internRun
  rw [bufEq, bind_ok, internEq, bind_ok]
  exact (body_lift_ok h).1

end Leap.Host.Transfer
