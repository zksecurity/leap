import Layered.Check.EnvInsert

/-! # Declaration map cardinality -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint

namespace Layered.Check

theorem finiteMap_erase_length_of_none {K V : Type} (m : KernelModel.FiniteMap K V)
    (k : K) (h : m.lookup k = none) :
    (m.erase k).entries.length = m.entries.length := by
  classical
  have hkeep : m.entries.filter (fun p => decide (p.1 ≠ k)) = m.entries := by
    apply List.filter_eq_self.mpr
    intro p hp
    simp only [decide_eq_true_eq, ne_eq]
    intro hpk
    unfold KernelModel.FiniteMap.lookup at h
    rw [Option.map_eq_none_iff] at h
    have := List.find?_eq_none.mp h p hp
    simp [hpk] at this
  exact congrArg List.length hkeep

theorem finiteMap_put_length_of_none {K V : Type} (m : KernelModel.FiniteMap K V)
    (k : K) (v : V) (h : m.lookup k = none) :
    (m.put k v).entries.length = m.entries.length + 1 := by
  have he := finiteMap_erase_length_of_none m k h
  simp only [KernelModel.FiniteMap.put, List.length_cons, he]

theorem finiteMap_erase_length_of_some {K V : Type} (m : KernelModel.FiniteMap K V)
    (k : K) (v : V) (h : m.lookup k = some v) :
    (m.erase k).entries.length + 1 = m.entries.length := by
  classical
  have hmem : ∃ e ∈ m.entries, e.1 = k := by
    unfold KernelModel.FiniteMap.lookup at h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨e, hf, _⟩ := h
    exact ⟨e, List.mem_of_find?_eq_some hf,
      of_decide_eq_true (List.find?_some (p := fun p : K × V => decide (p.1 = k)) hf)⟩
  have aux : ∀ (l : List (K × V)), (l.map Prod.fst).Nodup → (∃ e ∈ l, e.1 = k) →
      (l.filter (fun p => decide (p.1 ≠ k))).length + 1 = l.length := by
    intro l hnd hex
    induction l with
    | nil => rcases hex with ⟨_, hm, _⟩; cases hm
    | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      by_cases heq : hd.1 = k
      · simp only [List.filter_cons, heq, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.length_cons]
        have hkeep : tl.filter (fun p => decide (p.1 ≠ k)) = tl := by
          apply List.filter_eq_self.mpr
          intro p hp
          simp only [decide_eq_true_eq, ne_eq]
          intro hpk
          exact hnd.1 (by rw [heq, ← hpk]; exact List.mem_map_of_mem hp)
        rw [hkeep]
      · simp only [List.filter_cons, heq, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
          List.length_cons]
        rcases hex with ⟨e, he, hek⟩
        rcases List.mem_cons.mp he with rfl | htl
        · exact absurd hek heq
        · have hsub := ih hnd.2 ⟨e, htl, hek⟩
          change (tl.filter (fun p => decide (p.1 ≠ k))).length + 1 + 1 = tl.length + 1
          omega
  exact aux m.entries m.unique hmem

theorem finiteMap_put_length_of_some {K V : Type} (m : KernelModel.FiniteMap K V)
    (k : K) (v0 v : V) (h : m.lookup k = some v0) :
    (m.put k v).entries.length = m.entries.length := by
  have he := finiteMap_erase_length_of_some m k v0 h
  simp only [KernelModel.FiniteMap.put, List.length_cons]
  omega

private abbrev DeclMap := storage.Map U32 (alloc.sync.Arc env.Decl)

private noncomputable abbrev declMapLen (map : DeclMap) : Result Usize :=
  storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash map

private noncomputable abbrev declMapInsert :=
  storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    core.clone.CloneU32 PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord

private noncomputable abbrev declMapInsertIfAbsent :=
  storage.Map.insert_if_absent U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    core.clone.CloneU32 PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord

private noncomputable abbrev declMapContains :=
  storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket U32) PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord

private theorem decl_map_contents_absent {before : DeclMap} {key : U32}
    (absent : lookupDeclInMap before key = .ok none) :
    before.local.contents.lookup key = none := by
  unfold lookupDeclInMap storage.Map.get at absent
  have read :
      std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 before.local key =
      .ok (before.local.contents.lookup key) :=
    Leap.Refinement.Models.hashMap_get_spec _ _ _ Leap.Refinement.Models.eqSpec_u32 _ _
  rw [read, bind_ok] at absent
  cases eq : before.local.contents.lookup key with
  | none => rfl
  | some value =>
    rw [eq] at absent
    cases Result.ok_injective absent

private theorem decl_map_local_count {before after : DeclMap} {key : U32} {row : alloc.sync.Arc env.Decl}
    {size : Usize} (oldSize : declMapLen before = .ok size)
    (base : before.flat = none) (nextBase : after.flat = none)
    (absent : before.local.contents.lookup key = none)
    (next : after.local.contents = before.local.contents.put key row) :
    ∃ size', declMapLen after = .ok size' ∧ size'.val = size.val + 1 := by
  unfold declMapLen storage.Map.impl.len at oldSize ⊢
  simp only [base, nextBase, core.option.Option.is_none, Option.isNone, ↓reduceIte,
    std.collections.hash.map.HashMap.len] at oldSize ⊢
  refine ⟨_, rfl, ?_⟩
  rw [← Result.ok_injective oldSize]
  change after.local.contents.entries.length = before.local.contents.entries.length + 1
  rw [next, finiteMap_put_length_of_none before.local.contents key row absent]

private theorem decl_map_contents_present {before : DeclMap} {key : U32} {old : env.Decl}
    (present : lookupDeclInMap before key = .ok (some old)) (base : before.flat = none) :
    ∃ value, before.local.contents.lookup key = some value := by
  unfold lookupDeclInMap storage.Map.get at present
  have read :
      std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 before.local key =
      .ok (before.local.contents.lookup key) :=
    Leap.Refinement.Models.hashMap_get_spec _ _ _ Leap.Refinement.Models.eqSpec_u32 _ _
  rw [read, bind_ok] at present
  cases eq : before.local.contents.lookup key with
  | some value => exact ⟨value, rfl⟩
  | none =>
    rw [eq] at present
    simp only [base, core.option.Option.is_none, Option.isNone, ↓reduceIte] at present
    cases Result.ok_injective present

private theorem decl_map_local_same {before after : DeclMap} {key : U32} {row value : alloc.sync.Arc env.Decl}
    {size : Usize} (oldSize : declMapLen before = .ok size)
    (base : before.flat = none) (nextBase : after.flat = none)
    (present : before.local.contents.lookup key = some value)
    (next : after.local.contents = before.local.contents.put key row) :
    declMapLen after = .ok size := by
  unfold declMapLen storage.Map.impl.len at oldSize ⊢
  simp only [base, nextBase, core.option.Option.is_none, Option.isNone, ↓reduceIte,
    std.collections.hash.map.HashMap.len] at oldSize ⊢
  rw [← oldSize]
  congr 1
  apply UScalar.eq_of_val_eq
  change after.local.contents.entries.length = before.local.contents.entries.length
  rw [next, finiteMap_put_length_of_some before.local.contents key value row present]

/-- The post-insert shape of `storage.Map.insert`: flat base preserved, local map updated by `put`, and the
tracked length kept when the key was present or incremented by 1 when absent. -/
private theorem declMap_insert_shape {before after : DeclMap} {key : U32}
    {row : alloc.sync.Arc env.Decl} {present : Bool}
    (hcontains : declMapContains before key = .ok present)
    (call : declMapInsert before key row = .ok after) :
    after.flat = before.flat ∧ after.local.contents = before.local.contents.put key row ∧
      (∀ fa, before.flat = some fa →
        after.len = if present then before.len else before.len.wrapping_add 1#usize) := by
  unfold declMapInsert storage.Map.insert at call
  obtain ⟨route, routed, call⟩ := bind_eq_ok call
  cases route with
  | inr out =>
    simp only at call
    cases Result.ok_injective call
    split at routed
    · rename_i flatNone
      dsimp only at routed
      split at routed
      · obtain ⟨⟨_, updatedLocal⟩, wrote, routed⟩ := bind_eq_ok routed
        cases Result.ok_injective routed
        have plain : before.flat = none := by
          cases hf : before.flat <;> simp_all [core.option.Option.is_none]
        exact ⟨rfl, Layered.Check.hashmap_insert _ _ _ lawfulEq_u32 wrote,
          fun _ hf => by rw [plain] at hf; cases hf⟩
      · cases Result.ok_injective routed
    · cases Result.ok_injective routed
  | inl _ =>
    simp only at call
    obtain ⟨len, lenRun, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨undo, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨_, updatedLocal⟩, wrote, call⟩ := bind_eq_ok call
    have result : after.flat = before.flat ∧ after.len = len ∧ after.local = updatedLocal := by
      cases undo with
      | none => cases Result.ok_injective call; exact ⟨rfl, rfl, rfl⟩
      | some _ =>
        iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact ⟨rfl, rfl, rfl⟩
    refine ⟨result.1, ?_, fun fa mapped => ?_⟩
    · rw [result.2.2]
      exact Layered.Check.hashmap_insert _ _ _ lawfulEq_u32 wrote
    · rw [result.2.1]
      cases present
      · simpa [mapped, hcontains, declMapContains, core.option.Option.is_some, bind_ok] using lenRun.symm
      · simpa [mapped, hcontains, declMapContains, core.option.Option.is_some, bind_ok] using lenRun.symm

/-- Writing a present key keeps the declaration count. -/
private theorem declMap_insert_present_count {before after : DeclMap} {key : U32}
    {row : alloc.sync.Arc env.Decl} {old : env.Decl} {size : Usize}
    (present : lookupDeclInMap before key = .ok (some old))
    (oldSize : declMapLen before = .ok size) (call : declMapInsert before key row = .ok after) :
    declMapLen after = .ok size := by
  have found : declMapContains before key = .ok true := by
    unfold declMapContains storage.Map.contains_key
    change (do let item ← lookupDeclInMap before key; .ok (core.option.Option.is_some item)) = _
    rw [present]; simp only [bind_tc_ok]; rfl
  obtain ⟨hflat, hloc, hlen⟩ := declMap_insert_shape found call
  cases mapped : before.flat with
  | none =>
    obtain ⟨value, hit⟩ := decl_map_contents_present present mapped
    exact decl_map_local_same oldSize mapped (hflat.trans mapped) hit hloc
  | some fa =>
    have sizeAt : before.len = size := by
      simpa [declMapLen, storage.Map.impl.len, mapped, core.option.Option.is_none] using oldSize
    simp [declMapLen, storage.Map.impl.len, hflat, mapped, hlen fa mapped, core.option.Option.is_none, sizeAt]

private theorem declMap_insert_absent_count {before after : DeclMap} {key : U32}
    {row : alloc.sync.Arc env.Decl} {size : Usize}
    (absent : lookupDeclInMap before key = .ok none)
    (oldSize : declMapLen before = .ok size)
    (room : size.val < Usize.max) (call : declMapInsert before key row = .ok after) :
    ∃ size', declMapLen after = .ok size' ∧ size'.val = size.val + 1 := by
  have missing : declMapContains before key = .ok false := by
    unfold declMapContains storage.Map.contains_key
    change (do let item ← lookupDeclInMap before key; .ok (core.option.Option.is_some item)) = _
    rw [absent]; simp only [bind_tc_ok]; rfl
  obtain ⟨hflat, hloc, hlen⟩ := declMap_insert_shape missing call
  cases mapped : before.flat with
  | none =>
    exact decl_map_local_count oldSize mapped (hflat.trans mapped) (decl_map_contents_absent absent) hloc
  | some fa =>
    have old : before.len = size := by
      simpa [declMapLen, storage.Map.impl.len, mapped, core.option.Option.is_none] using oldSize
    refine ⟨after.len, ?_, ?_⟩
    · simp [declMapLen, storage.Map.impl.len, hflat, mapped, core.option.Option.is_none]
    · simp only [hlen fa mapped, Bool.false_eq_true, ↓reduceIte, old]
      rw [Leap.Refinement.Models.usize_wrapping_add_val]
      · rfl
      · change size.val + 1 ≤ Usize.max; omega

private theorem declMap_insertIfAbsent_count {before after : DeclMap} {key : U32}
    {row : alloc.sync.Arc env.Decl} {size : Usize}
    (absent : lookupDeclInMap before key = .ok none)
    (oldSize : declMapLen before = .ok size)
    (room : size.val < Usize.max) (call : declMapInsertIfAbsent before key row = .ok (true, after)) :
    ∃ size', declMapLen after = .ok size' ∧ size'.val = size.val + 1 := by
  classical
  unfold declMapInsertIfAbsent storage.Map.insert_if_absent at call
  obtain ⟨route, routed, call⟩ := bind_eq_ok call
  cases route with
  | inl _ =>
    simp only at call
    obtain ⟨taken, _, call⟩ := bind_eq_ok call
    cases taken with
    | true => cases (Prod.mk.inj (Result.ok_injective call)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at call
      obtain ⟨updated, wrote, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact declMap_insert_absent_count absent oldSize room wrote
  | inr out =>
    simp only at call
    cases Result.ok_injective call
    split at routed
    · rename_i flatNone
      dsimp only at routed
      split at routed
      · have plain : before.flat = none := by
          cases hf : before.flat <;> simp_all [core.option.Option.is_none]
        have localAbsent := decl_map_contents_absent absent
        have find := localAbsent
        simp only [FiniteMap.lookup, Option.map_eq_none_iff] at find
        have search := KernelModel.search_identity core.cmp.EqU32 Leap.Refinement.Models.eqSpec_u32
          before.local.contents key
        rw [find] at search
        have fit : before.local.contents.entries.length + 1 ≤ Usize.max := by
          have sizeAt := congrArg UScalar.val (Result.ok_injective (show
              std.collections.hash.map.HashMap.len before.local = .ok size by
                simpa [declMapLen, storage.Map.impl.len, plain, core.option.Option.is_none] using oldSize))
          change before.local.contents.entries.length = size.val at sizeAt
          omega
        simp only [std.collections.hash.map.HashMap.entry, search, bind_ok, fit,
          ↓reduceDIte, std.collections.hash.map.VacantEntry.insert] at routed
        cases Result.ok_injective routed
        exact decl_map_local_count oldSize plain plain localAbsent rfl
      · cases Result.ok_injective routed
    · cases Result.ok_injective routed

private theorem decls_mut_count {ev : env.Environment} {map out : DeclMap}
    {back : DeclMap → env.Environment} {d : env.Decl} {size : Usize}
    (before : declMapLen ev.decls = .ok size)
    (fresh : lookupDeclInMap ev.decls d.name = .ok none) (room : size.val < Usize.max)
    (opened : ev.decls_mut = .ok (map, back))
    (written : declMapInsert map d.name d = .ok out) :
    ∃ size', declMapLen (back out).decls = .ok size' ∧ size'.val = size.val + 1 := by
  obtain ⟨rfl, decls, _, _, _, _, _⟩ := decls_mut_back opened out
  rw [decls]
  exact declMap_insert_absent_count fresh before room written

private theorem env_put_count {ev ev' : env.Environment} {d : env.Decl} {size : Usize}
    (before : declMapLen ev.decls = .ok size)
    (fresh : lookupDeclInMap ev.decls d.name = .ok none) (room : size.val < Usize.max)
    (put : ev.put d = .ok ev') :
    ∃ size', declMapLen ev'.decls = .ok size' ∧ size'.val = size.val + 1 := by
  unfold env.Environment.put at put
  cases log : ev.written with
  | none =>
    simp only [log] at put
    obtain ⟨⟨m, back⟩, opened, put⟩ := bind_eq_ok put
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at put
    obtain ⟨next, written, put⟩ := bind_eq_ok put
    cases Result.ok_injective put
    exact decls_mut_count before fresh room opened written
  | some log =>
    simp only [log, lift, alloc.sync.Arc.deref, bind_ok] at put
    obtain ⟨log', _, put⟩ := bind_eq_ok put
    obtain ⟨⟨m, back⟩, opened, put⟩ := bind_eq_ok put
    obtain ⟨next, written, put⟩ := bind_eq_ok put
    cases Result.ok_injective put
    exact decls_mut_count (ev := { ev with written := some log' }) before fresh room opened written

private theorem decls_mut_same {ev : env.Environment} {map out : DeclMap}
    {back : DeclMap → env.Environment} {d : env.Decl} {old : env.Decl} {size : Usize}
    (before : declMapLen ev.decls = .ok size)
    (present : lookupDeclInMap ev.decls d.name = .ok (some old))
    (opened : ev.decls_mut = .ok (map, back))
    (written : declMapInsert map d.name d = .ok out) :
    declMapLen (back out).decls = .ok size := by
  obtain ⟨rfl, decls, _, _, _, _, _⟩ := decls_mut_back opened out
  rw [decls]
  exact declMap_insert_present_count present before written

/-- `Environment::put` at a present name keeps the declaration count. -/
theorem env_put_present_count {ev ev' : env.Environment} {d : env.Decl} {old : env.Decl} {size : Usize}
    (before : declMapLen ev.decls = .ok size)
    (present : lookupDeclInMap ev.decls d.name = .ok (some old))
    (put : ev.put d = .ok ev') :
    declMapLen ev'.decls = .ok size := by
  unfold env.Environment.put at put
  cases log : ev.written with
  | none =>
    simp only [log] at put
    obtain ⟨⟨m, back⟩, opened, put⟩ := bind_eq_ok put
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at put
    obtain ⟨next, written, put⟩ := bind_eq_ok put
    cases Result.ok_injective put
    exact decls_mut_same before present opened written
  | some log =>
    simp only [log, lift, alloc.sync.Arc.deref, bind_ok] at put
    obtain ⟨log', _, put⟩ := bind_eq_ok put
    obtain ⟨⟨m, back⟩, opened, put⟩ := bind_eq_ok put
    obtain ⟨next, written, put⟩ := bind_eq_ok put
    cases Result.ok_injective put
    exact decls_mut_same (ev := { ev with written := some log' }) before present opened written

theorem env_insert_count {ev ev' : env.Environment} {d : env.Decl}
    {size : Usize} (before : declMapLen ev.decls = .ok size)
    (fresh : lookupDeclInMap ev.decls d.name = .ok none) (room : size.val < Usize.max)
    (call : ev.insert d = .ok (.Ok (), ev')) :
    ∃ size', declMapLen ev'.decls = .ok size' ∧ size'.val = size.val + 1 := by
  unfold env.Environment.insert env.Environment.insert_arc at call
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok] at call
  by_cases anon : d.name = 0#u32
  · simp only [anon, ↓reduceIte] at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases (Prod.mk.inj (Result.ok_injective call)).1
  simp only [anon, ↓reduceIte] at call
  obtain ⟨held, _, call⟩ := bind_eq_ok call
  obtain ⟨step, choose, call⟩ := bind_eq_ok call
  have keep : match step with
      | .inl out => out = ev
      | .inr out => out.1 = .Ok () → ∃ size', declMapLen out.2.decls = .ok size' ∧ size'.val = size.val + 1 := by
    cases held with
    | true => simp only [↓reduceIte] at choose; cases Result.ok_injective choose; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at choose
      obtain ⟨path, selectPath, choose⟩ := bind_eq_ok choose
      have keepPath : match path with
          | .inl m => m = ev.decls
          | .inr out => out.1 = .Ok () → ∃ size', declMapLen out.2.decls = .ok size' ∧ size'.val = size.val + 1 := by
        by_cases noWrites : core.option.Option.is_none ev.written = true
        · rw [ite_eq_left noWrites] at selectPath
          obtain ⟨⟨opened, back⟩, borrow, selectPath⟩ := bind_eq_ok selectPath
          rcases arcGetMutLaw ev.decls opened back borrow with ⟨rfl, restore⟩ | ⟨rfl, restore⟩
          · cases Result.ok_injective selectPath
            exact restore
          · obtain ⟨⟨added, m⟩, insert, selectPath⟩ := bind_eq_ok selectPath
            cases added with
            | true =>
              obtain ⟨⟨_, _⟩, _, selectPath⟩ := bind_eq_ok selectPath
              cases Result.ok_injective selectPath
              intro _
              simp only [restore]
              exact declMap_insertIfAbsent_count fresh before room insert
            | false =>
              iterate 6 obtain ⟨_, _, selectPath⟩ := bind_eq_ok selectPath
              cases Result.ok_injective selectPath
              intro impossible
              cases impossible
        · rw [ite_eq_right noWrites] at selectPath
          cases Result.ok_injective selectPath
          rfl
      cases path with
      | inl m => cases Result.ok_injective choose; cases keepPath; rfl
      | inr out => cases Result.ok_injective choose; exact keepPath
  cases step with
  | inl out =>
    rw [show out = ev from keep] at call
    peel call as ⟨present, found⟩
    cases present with
    | true =>
      simp only [↓reduceIte] at call
      unwind call
      cases (Prod.mk.inj (Result.ok_injective call)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at call
      peel call as ⟨out, put⟩
      cases Result.ok_injective call
      exact env_put_count before fresh room put
  | inr out =>
    cases Result.ok_injective call
    exact keep rfl

/-- Each declaration admitted by the run adds one binding while the final count fits in a word. -/
def DeclCountGrowth (before after : env.Environment) (added : Nat) : Prop :=
  ∀ size, declMapLen before.decls = .ok size → size.val + added ≤ Usize.max →
    ∃ size', declMapLen after.decls = .ok size' ∧ size'.val = size.val + added

theorem DeclCountGrowth.empty (ev : env.Environment) : DeclCountGrowth ev ev 0 := by
  intro size read _
  exact ⟨size, read, (Nat.add_zero _).symm⟩

theorem DeclCountGrowth.trans {before middle after : env.Environment} {a b : Nat}
    (first : DeclCountGrowth before middle a) (rest : DeclCountGrowth middle after b) :
    DeclCountGrowth before after (a + b) := by
  intro size read bound
  obtain ⟨mid, midRead, midCount⟩ := first size read (by omega)
  obtain ⟨final, finalRead, finalCount⟩ := rest mid midRead (by omega)
  exact ⟨final, finalRead, by omega⟩

theorem DeclCountGrowth.insert {before after : env.Environment} {row : env.Decl}
    {prior : U32 → Option env.Decl} (table : EnvRows before prior)
    (fresh : prior row.name = none)
    (inserted : before.insert row = .ok (.Ok (), after)) :
    DeclCountGrowth before after 1 := by
  intro size read bound
  exact env_insert_count read ((table.map _).trans (congrArg Result.ok fresh)) (by omega) inserted

theorem DeclCountGrowth.of_decls {before after : env.Environment} (same : after.decls = before.decls) :
    DeclCountGrowth before after 0 := by
  intro size read _
  exact ⟨size, by rw [same]; exact read, (Nat.add_zero _).symm⟩

theorem DeclCountGrowth.of_decls_len {before after : env.Environment}
    (hflat : after.decls.flat = before.decls.flat)
    (hlen : after.decls.len = before.decls.len)
    (hlocal : after.decls.local.contents.entries.length = before.decls.local.contents.entries.length) :
    DeclCountGrowth before after 0 := by
  intro size read _
  refine ⟨size, ?_, (Nat.add_zero _).symm⟩
  unfold declMapLen storage.Map.impl.len at read ⊢
  rw [hflat]
  cases hf : before.decls.flat with
  | none =>
    simp only [hf, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at read ⊢
    rw [← read]
    unfold std.collections.hash.map.HashMap.len
    simp only [hlocal]
  | some _ =>
    simp only [hf, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at read ⊢
    rw [hlen]; exact read

theorem DeclCountGrowth.put_present {before after : env.Environment} {row old : env.Decl}
    (present : lookupDeclInMap before.decls row.name = .ok (some old)) (put : before.put row = .ok after) :
    DeclCountGrowth before after 0 := by
  intro size read _
  exact ⟨size, env_put_present_count read present put, (Nat.add_zero _).symm⟩

end Layered.Check
