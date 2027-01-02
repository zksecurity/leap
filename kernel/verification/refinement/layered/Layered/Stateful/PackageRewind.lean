import Layered.Stateful.PackedRewind
import Layered.Stateful.Inductive
import Layered.Stateful.InductiveZeroRank
import Layered.Stateful.DeclareRewindP
import Layered.Stateful.PackageRewindP
import LeapRefinement.Transfer.Twin.ParseViewsLoops

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Layered.Check Layered.Terms Layered.Session Layered.Sim

namespace Layered.Stateful

/-- The declarations and open leases are independent of the suffix of interned names. -/
structure PackageNameFrame (e out : env.Environment) : Prop where
  declLedger : out.decls_ledger = e.decls_ledger
  holders : out.names_ledger.holders = e.names_ledger.holders
  depth : out.saved_decls_undo = e.saved_decls_undo
  written : out.written = e.written
  names : out.names.leases = e.names.leases
  keys : out.name_keys.leases = e.name_keys.leases

private theorem PackageNameFrame.refl (e : env.Environment) : PackageNameFrame e e :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem PackageNameFrame.trans {a b c : env.Environment}
    (h : PackageNameFrame a b) (k : PackageNameFrame b c) : PackageNameFrame a c :=
  ⟨k.declLedger.trans h.declLedger, k.holders.trans h.holders, k.depth.trans h.depth,
    k.written.trans h.written, k.names.trans h.names, k.keys.trans h.keys⟩

/-- Removing the discarded suffix edits the two name maps while the arenas still
contain the keys used by the loop. The enclosing transaction keeps both journals. -/
theorem rewind_names_loop_journal {snaps : List env.Environment} :
    ∀ (it : core.ops.range.Range Usize) (e out : env.Environment),
      env.Environment.rewind_package_names_loop0 it e = .ok out →
      EnvJournaled e snaps → e.compact_name_intern = none →
      EnvJournaled out snaps ∧ out.names = e.names ∧ out.name_keys = e.name_keys ∧
        out.decls = e.decls ∧ out.compact_name_intern = none ∧
        out.name_map.flat = e.name_map.flat ∧ out.name_intern.flat = e.name_intern.flat ∧ PackageNameFrame e out := by
  partial_induct env.Environment.rewind_package_names_loop0
  intro loop ih it e out run journal compact
  obtain ⟨⟨o, it'⟩, _, run⟩ := bind_eq_ok run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact ⟨journal, rfl, rfl, rfl, compact, rfl, rfl, .refl e⟩
  | some i =>
    iterate 6 obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨next, update, run⟩ := bind_eq_ok run
    have step : EnvJournaled next snaps ∧ next.names = e.names ∧ next.name_keys = e.name_keys ∧
        next.decls = e.decls ∧ next.compact_name_intern = none ∧ next.name_map.flat = e.name_map.flat ∧
        next.name_intern = e.name_intern ∧ PackageNameFrame e next := by
      split at update
      · obtain ⟨⟨m, back⟩, borrow, update⟩ := bind_eq_ok update
        obtain ⟨⟨_, m'⟩, remove, update⟩ := bind_eq_ok update
        cases Result.ok_injective update
        unfold env.Environment.name_map_mut at borrow
        obtain ⟨⟨_, _⟩, _, borrow⟩ := bind_eq_ok borrow
        obtain ⟨⟨_, _⟩, arc, borrow⟩ := bind_eq_ok borrow
        unfold alloc.sync.Arc.make_mut at arc
        cases Result.ok_injective arc
        cases Result.ok_injective borrow
        obtain ⟨jd, fd, jm, fm, ji, fi, snapOrder⟩ := journal
        obtain ⟨jm', flat⟩ := journaled_remove _ _ _ _ lawfulKey_arcStr jm remove
        exact ⟨⟨jd, fd, jm', fun x hx => (fm x hx).trans flat.symm, ji, fi,
          pairwise_snoc_replace snapOrder rfl rfl⟩, rfl, rfl, rfl, compact, flat, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      · cases Result.ok_injective update
        exact ⟨journal, rfl, rfl, rfl, compact, rfl, rfl, .refl e⟩
    obtain ⟨⟨jd, fd, jm, fm, ji, fi, snapOrder⟩, names, keys, decls, noneEq, mapEq, internEq, frame⟩ := step
    simp only [noneEq, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, m⟩, remove, run⟩ := bind_eq_ok run
    obtain ⟨ji', flat⟩ := journaled_remove _ _ _ _ lawfulKey_nameKey ji remove
    have kept : EnvJournaled { next with name_intern := m, compact_name_intern := none } snaps :=
      ⟨jd, fd, jm, fm, ji', fun x hx => (fi x hx).trans flat.symm, pairwise_snoc_replace snapOrder rfl rfl⟩
    obtain ⟨done, ns, ks, ds, cmp, nm, ni, tail⟩ := ih _ _ _ run kept rfl
    exact ⟨done, ns.trans names, ks.trans keys, ds.trans decls, cmp, nm.trans mapEq,
      ni.trans (flat.trans (congrArg storage.Map.flat internEq)),
      frame.trans ⟨tail.declLedger, tail.holders, tail.depth, tail.written, tail.names, tail.keys⟩⟩

open Leap.Refinement.Terms

/-- After rewinding a package, both arenas contain exactly the entry prefix.
The ledger snapshots still refer to the same map bases. -/
theorem rewind_package_names_journal {snaps : List env.Environment} {entry e out : env.Environment}
    {count : Usize} (before : EnvJournaled entry snaps) (current : EnvJournaled e snaps)
    (compact : e.compact_name_intern = none) (grow : NamesPrefix entry e)
    (names : ArenaWF e.names) (keys : ArenaWF e.name_keys)
    (entryN : ArenaWF entry.names) (entryK : ArenaWF entry.name_keys)
    (flatN : e.names.base.flat = entry.names.base.flat)
    (flatK : e.name_keys.base.flat = entry.name_keys.base.flat)
    (parallel : (arenaVals e.name_keys).length = (arenaVals e.names).length)
    (len : count.val = (arenaVals entry.names).length)
    (keyLen : count.val = (arenaVals entry.name_keys).length)
    (run : env.Environment.rewind_package_names e count = .ok out) :
    EnvJournaled out snaps ∧ ArenaWF out.names ∧ ArenaWF out.name_keys ∧
      arenaVals out.names = arenaVals entry.names ∧ arenaVals out.name_keys = arenaVals entry.name_keys ∧
      out.decls = e.decls ∧ out.compact_name_intern = none ∧
      out.name_map.flat = e.name_map.flat ∧ out.name_intern.flat = e.name_intern.flat ∧
      PackageNameFrame e out ∧ DeclsKept e out ∧
      out.names.base.flat = entry.names.base.flat ∧ out.name_keys.base.flat = entry.name_keys.base.flat := by
  unfold env.Environment.rewind_package_names at run
  obtain ⟨i, hi, run⟩ := bind_eq_ok run
  split at run
  · rename_i eq
    subst i
    cases Result.ok_injective run
    have lengthEq : count.val = (arenaVals e.names).length := by
      rw [arena_len_of_bounded names.bounded hi, arenaVals_length names]
    refine ⟨current, names, keys, ?_, ?_, rfl, compact, rfl, rfl, .refl e, .refl e, flatN, flatK⟩
    · rw [List.prefix_iff_eq_take.mp grow.1, ← len, lengthEq, List.take_length]
    · rw [List.prefix_iff_eq_take.mp grow.2, ← keyLen, lengthEq, ← parallel, List.take_length]
  · obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨mid, step, run⟩ := bind_eq_ok run
    obtain ⟨⟨jd, fd, jm, fm, ji, fi, _⟩, ns, ks, ds, cmp, nm, ni, frame⟩ :=
      rewind_names_loop_journal _ _ _ step current compact
    simp only [cmp, bind_ok] at run
    obtain ⟨⟨_, a⟩, truncN, run⟩ := bind_eq_ok run
    obtain ⟨_, assertN, run⟩ := bind_eq_ok run
    rw [Layered.Terms.massert_ok assertN, ns] at truncN
    obtain ⟨⟨_, b⟩, truncK, run⟩ := bind_eq_ok run
    obtain ⟨_, assertK, run⟩ := bind_eq_ok run
    rw [Layered.Terms.massert_ok assertK, ks] at truncK
    cases Result.ok_injective run
    obtain ⟨wfN, valsN⟩ := arena_truncate_vals names truncN
    obtain ⟨wfK, valsK⟩ := arena_truncate_vals keys truncK
    rw [len, ← List.prefix_iff_eq_take.mp grow.1] at valsN
    rw [keyLen, ← List.prefix_iff_eq_take.mp grow.2] at valsK
    exact ⟨⟨jd, fd, jm, fm, ji, fi, pairwise_snoc_replace before.2.2.2.2.2.2 valsN valsK⟩,
      wfN, wfK, valsN, valsK, ds, rfl, nm, ni,
      ⟨frame.declLedger, frame.holders, frame.depth, frame.written,
        (arena_truncate_backing truncN).1, (arena_truncate_backing truncK).1⟩, ⟨ds, .inr rfl⟩,
      truncate_flat_at_checkpoint entryN names flatN
        (by rw [len, arenaVals_length entryN]; exact Nat.le_add_right _ _) truncN,
      truncate_flat_at_checkpoint entryK keys flatK
        (by rw [keyLen, arenaVals_length entryK]; exact Nat.le_add_right _ _) truncK⟩

private theorem removed_name_read {e : env.Environment} {m m' : storage.Map (alloc.sync.Arc Str) U32}
    {back : storage.Map (alloc.sync.Arc Str) U32 → env.Environment}
    {k : alloc.sync.Arc Str} {b : Bool}
    (hm : env.Environment.name_map_mut e = .ok (m, back))
    (hr : storage.Map.remove
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
      PairArcStrU32.Insts.Leap_kernelStoragePageRecord m k = .ok (b, m'))
    {q : Str} {o : Option U32} (read : nameGet e q = .ok o) :
    nameGet (back m') q = .ok none ∨ nameGet (back m') q = .ok o := by
  obtain ⟨eq, shape⟩ := name_map_mut_eq hm
  unfold nameGet
  rw [(shape _).1]
  by_cases same : q = k
  · exact .inl ((EnterViewProof.map_get_remove_arcStr_ok hr q none).2 (by rw [ite_eq_left same]))
  · exact .inr ((EnterViewProof.map_get_remove_arcStr_ok hr q o).2 (by rw [ite_eq_right same, eq]; exact read))

private theorem rewind_loop_read {q : Str} :
    ∀ it e out, env.Environment.rewind_package_names_loop0 it e = .ok out →
      ∀ {o : Option U32}, nameGet e q = .ok o → nameGet out q = .ok none ∨ nameGet out q = .ok o := by
  partial_induct env.Environment.rewind_package_names_loop0
  intro loop ih it e out h o read
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact .inr read)
    | exact ih _ _ _ h read
    | (rcases removed_name_read (by assumption) (by assumption) read with gone | kept
       · exact .inl ((ih _ _ _ h gone).elim id id)
       · exact ih _ _ _ h kept)

private theorem rewind_names_read {e out : env.Environment} {len : Usize}
    (h : env.Environment.rewind_package_names e len = .ok out)
    {q : Str} {o : Option U32} (read : nameGet e q = .ok o) :
    nameGet out q = .ok none ∨ nameGet out q = .ok o := by
  unfold env.Environment.rewind_package_names at h
  unwind h
  all_goals
    cases Result.ok_injective h
    first
    | exact .inr read
    | (have kept := rewind_loop_read _ e _ (by assumption) read; exact kept)

/-- Rewinding can discard a spelling but cannot change the key of a retained spelling. -/
theorem rewind_package_names_routes {s out : parse.Input} {len : Usize}
    (total : NameMapTotal s.env) (route : SpellingRouteTotal s)
    (views : out.views = s.views)
    (run : env.Environment.rewind_package_names s.env len = .ok out.env) :
    NameMapTotal out.env ∧ SpellingRouteTotal out := by
  constructor
  · intro text
    obtain ⟨o, read⟩ := total text
    rcases rewind_names_read run read with gone | kept
    · exact ⟨none, gone⟩
    · exact ⟨o, kept⟩
  · intro text fixed key lookup
    obtain ⟨o, read⟩ := total text
    rcases rewind_names_read run read with gone | kept
    · cases Result.ok_injective (gone.symm.trans lookup)
    rw [Result.ok_injective (kept.symm.trans lookup)] at read
    obtain ⟨routed, atRoute, atVisibility⟩ := route text fixed key read
    refine ⟨routed, ?_, fun same => views.symm ▸ atVisibility same⟩
    unfold parse.views.Input.visible_constant at atRoute ⊢
    rwa [views]

open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement

/-- Both attempts share the block's initial packed bases. The failed attempt
may have appended terms, but cannot move the checkpoint across a base. -/
private theorem package_terms_meta {s₀ entry mid : parse.Input}
    (a : BlockPackedFrame s₀ entry) (b : BlockPackedFrame s₀ mid)
    (hints : HintBasesUnpacked mid.t.scope.hints) : TermsMetaKept entry.t mid.t := by
  obtain ⟨p, e, a₁, w, n, s, f, l, m⟩ := a.termBases
  obtain ⟨p', e', a₁', w', n', s', f', l', m'⟩ := b.termBases
  obtain ⟨pl, el, al, wl, nl, sl, fl, _, _, _, _, _, _, _, hd, prev, hp, base, vl, _, ml, _, _⟩ := a.terms
  obtain ⟨pl', el', al', wl', nl', sl', fl', _, _, _, _, _, _, _, hd', prev', hp', base', vl', _, ml', _, _⟩ := b.terms
  exact ⟨p'.trans p.symm, e'.trans e.symm, a₁'.trans a₁.symm, w'.trans w.symm,
    n'.trans n.symm, s'.trans s.symm, f'.trans f.symm, l'.trans l.symm, m'.trans m.symm,
    hp'.trans hp.symm, base'.trans base.symm, pl'.trans pl.symm, el'.trans el.symm,
    al'.trans al.symm, wl'.trans wl.symm, nl'.trans nl.symm, sl'.trans sl.symm,
    fl'.trans fl.symm, hd'.trans hd.symm, prev'.trans prev.symm, vl'.trans vl.symm,
    ml'.trans ml.symm, fun _ => hints⟩

/-- Replaying the term rewind restores exactly the entry cells, including levels.
This frame is relative to the entry environment, before replacing the name maps. -/
theorem package_terms_rewind_frame {s₀ entry mid : parse.Input} {g : RepGhost}
    {rows : List Model.Row} {checks scratch : nbe.Store} {cp : term.TermsCheckpoint}
    {out : term.Terms} {owner : Option InputId} {q rest : Cursor pureSignature}
    (start : BlockStageCore s₀ g rows List.nil entry checks)
    (failed : BlockStageCore s₀ g rows List.nil mid scratch)
    (grow : ArenasExtend entry mid)
    (checkpoint : term.Terms.checkpoint entry.t = .ok cp)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.term.Terms.rewind mid.t cp).eval
      (Twin.Body.Kernel.term.Terms.rewind mid.t cp).entry q = .ok (out, rest)) :
    let restored := { entry with t := out }
    term.Terms.rewind mid.t cp = .ok out ∧ ArenasExtend s₀ restored ∧
      ArenasExtend entry restored ∧ ArenasExtend restored entry ∧
      RepStoreCore restored (rowsAfter g.rows List.nil) ∧ BlockPackedFrame s₀ restored := by
  have source := Leap.Host.Transfer.term.Terms.rewind_src failed.store.terms.store.terms.store
    failed.store.levelMap legal run
  have backing := package_terms_meta start.packed failed.packed failed.store.hintBasesUnpacked
  obtain ⟨_, _, _, _, base, forward, backward, core, packed⟩ :=
    zero_rank_rewind_restores_phys start.store start.arenas checkpoint failed.store.terms grow.1 backing source
  exact ⟨source, base, forward, backward, core, start.packed.trans packed⟩

open Leap.EndStatement

open Classical in
/-- The suffix loop removes exactly the structural keys whose slots lie in the range.
The key arena is read before truncation, so it remains the index for the entire loop. -/
theorem rewind_loop_intern {k : env.NameKey} :
    ∀ it e out, env.Environment.rewind_package_names_loop0 it e = .ok out →
      e.compact_name_intern = none →
      internGet out k = if ∃ i, it.start.val ≤ i ∧ i < it.«end».val ∧ arenaCell e.name_keys i = some k
        then .ok none else internGet e k := by
  classical
  partial_induct env.Environment.rewind_package_names_loop0
  intro loop ih it e out run compact
  obtain ⟨⟨o, it'⟩, step, run⟩ := bind_eq_ok run
  rcases range_next_cases step with ⟨stop, rfl, _⟩ | ⟨inside, rfl, bump, finish⟩
  · cases Result.ok_injective run
    rw [ite_eq_right (by rintro ⟨i, lo, hi, _⟩; omega)]
  · iterate 6 obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨next, update, run⟩ := bind_eq_ok run
    have same : next.name_keys = e.name_keys ∧ next.name_intern = e.name_intern ∧
        next.compact_name_intern = none := by
      split at update
      · obtain ⟨⟨_, _⟩, borrow, update⟩ := bind_eq_ok update
        obtain ⟨⟨_, _⟩, _, update⟩ := bind_eq_ok update
        cases Result.ok_injective update
        unfold env.Environment.name_map_mut at borrow
        obtain ⟨⟨_, _⟩, _, borrow⟩ := bind_eq_ok borrow
        obtain ⟨⟨_, _⟩, _, borrow⟩ := bind_eq_ok borrow
        cases Result.ok_injective borrow
        exact ⟨rfl, rfl, compact⟩
      · cases Result.ok_injective update
        exact ⟨rfl, rfl, compact⟩
    simp only [same.2.2, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at run
    obtain ⟨key, read, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, m⟩, remove, run⟩ := bind_eq_ok run
    rw [same.1] at read
    have cell := arenaCell_of_index (a := e.name_keys) read
    have rest := ih _ _ _ run rfl
    simp only [finish, bump, same.1, internGet] at rest
    rw [map_get_remove _ _ _ _ lawfulKey_nameKey remove, same.2.1] at rest
    unfold internGet
    rw [rest]
    split
    · rename_i hit
      obtain ⟨i, lo, hi, atKey⟩ := hit
      rw [ite_eq_left ⟨i, by omega, hi, atKey⟩]
    · rename_i miss
      by_cases eq : k = key
      · subst key
        rw [ite_eq_left rfl, ite_eq_left ⟨_, le_rfl, inside, cell⟩]
      · rw [ite_eq_right eq, ite_eq_right]
        rintro ⟨i, lo, hi, atKey⟩
        by_cases first : i = it.start.val
        · subst i
          exact eq (Option.some.inj (atKey.symm.trans cell))
        · exact miss ⟨i, by omega, hi, atKey⟩

/-- A structural key is still interned exactly when its original slot is retained. -/
theorem rewind_package_intern {e out : env.Environment} {len : Usize}
    (tables : NameTablesOK e) (compact : e.compact_name_intern = none)
    (run : env.Environment.rewind_package_names e len = .ok out)
    (k : env.NameKey) (n : U32) :
    internGet out k = .ok (some n) ↔ internGet e k = .ok (some n) ∧ n.val < len.val := by
  classical
  obtain ⟨names, keys, parallel, _, _, _, forward, backward, _⟩ := tables
  have bound (read : internGet e k = .ok (some n)) : n.val < arenaLen e.names := by
    rw [parallel]
    have found := forward k n read
    rw [arenaCell_eq_vals keys] at found
    rw [← arenaVals_length keys]
    exact (List.getElem?_eq_some_iff.mp found).1
  unfold env.Environment.rewind_package_names at run
  obtain ⟨i, hi, run⟩ := bind_eq_ok run
  split at run
  · rename_i eq
    subst i
    cases Result.ok_injective run
    rw [arena_len_of_bounded names.bounded hi]
    exact ⟨fun read => ⟨read, bound read⟩, And.left⟩
  · obtain ⟨stop, hstop, run⟩ := bind_eq_ok run
    obtain ⟨mid, step, run⟩ := bind_eq_ok run
    have lookup := rewind_loop_intern (k := k) _ _ _ step compact
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    change internGet mid k = .ok (some n) ↔ _
    rw [lookup]
    simp only [arena_len_of_bounded names.bounded hstop]
    split
    · rename_i hit
      obtain ⟨j, lo, _, cell⟩ := hit
      obtain ⟨old, slot, read⟩ := backward j k cell
      constructor
      · intro impossible; cases Result.ok_injective impossible
      · rintro ⟨found, lt⟩
        have eq := Option.some.inj (Result.ok_injective (read.symm.trans found))
        subst old
        omega
    · rename_i miss
      refine ⟨fun read => ⟨read, ?_⟩, And.left⟩
      exact Nat.lt_of_not_ge fun ge => miss ⟨n.val, ge, bound read, forward k n read⟩

private theorem same_slot_test {found : Option U32} {i : U32} {b : Bool}
    (test : core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (core.cmp.PartialEqShared core.cmp.PartialEqU32) found (some i) = .ok b) :
    b = true ↔ found = some i := by
  cases found <;> simp_all [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqU32.eq]
  simp [← test]

/-- Two keys may have the same display text. A suffix slot only removes the
display mapping when that mapping points to the slot being visited. -/
private theorem rewind_loop_display {text : Str} {n : U32} :
    ∀ it e out, env.Environment.rewind_package_names_loop0 it e = .ok out →
      e.compact_name_intern = none →
      (∀ j, j < it.«end».val → j < 2 ^ 32) →
      arenaCell e.names n.val = some text →
      (nameGet out text = .ok (some n) ↔ nameGet e text = .ok (some n) ∧
        ¬ (it.start.val ≤ n.val ∧ n.val < it.«end».val)) := by
  partial_induct env.Environment.rewind_package_names_loop0
  intro loop ih it e out run compact small cell
  obtain ⟨⟨o, it'⟩, step, run⟩ := bind_eq_ok run
  rcases range_next_cases step with ⟨stop, rfl, _⟩ | ⟨inside, rfl, bump, finish⟩
  · cases Result.ok_injective run
    exact ⟨fun h => ⟨h, by omega⟩, And.left⟩
  · obtain ⟨display, atDisplay, run⟩ := bind_eq_ok run
    simp only [lift, bind_ok, alloc.sync.Arc.clone] at run
    obtain ⟨found, get, run⟩ := bind_eq_ok run
    obtain ⟨b, test, run⟩ := bind_eq_ok run
    obtain ⟨next, update, run⟩ := bind_eq_ok run
    have lookup := (EnterViewProof.lookupStrU32_ok_iff_blanket _ _ _).2 get
    have cast : (UScalar.cast .U32 it.start).val = it.start.val := by
      simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
      exact Nat.mod_eq_of_lt (small _ inside)
    have matchEq := same_slot_test test
    have one : next.names = e.names ∧ next.compact_name_intern = none ∧
        (nameGet next text = .ok (some n) ↔ nameGet e text = .ok (some n) ∧ n.val ≠ it.start.val) := by
      split at update
      · rename_i yes
        obtain ⟨⟨_, back⟩, borrow, update⟩ := bind_eq_ok update
        obtain ⟨⟨_, m⟩, remove, update⟩ := bind_eq_ok update
        cases Result.ok_injective update
        obtain ⟨base, shape⟩ := name_map_mut_eq borrow
        refine ⟨(shape _).2.1, ?_, ?_⟩
        · unfold env.Environment.name_map_mut at borrow
          obtain ⟨⟨_, _⟩, _, borrow⟩ := bind_eq_ok borrow
          obtain ⟨⟨_, _⟩, _, borrow⟩ := bind_eq_ok borrow
          cases Result.ok_injective borrow
          exact compact
        · change lookupStrU32 (back m).name_map text = _ ↔ _
          rw [(shape _).1, EnterViewProof.map_get_remove_arcStr_ok remove, base]
          by_cases eq : text = display
          · subst text
            rw [ite_eq_left rfl]
            constructor
            · intro h; cases Result.ok_injective h
            · rintro ⟨read, ne⟩
              have same := Option.some.inj ((Result.ok_injective (read.symm.trans lookup)).trans (matchEq.mp yes))
              exact False.elim (ne (by rw [same, cast]))
          · rw [ite_eq_right eq]
            refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
            intro atSlot
            rw [atSlot] at cell
            exact eq (Option.some.inj (cell.symm.trans (arenaCell_of_index atDisplay)))
      · rename_i no
        cases Result.ok_injective update
        refine ⟨rfl, compact, fun h => ⟨h, ?_⟩, And.left⟩
        intro atSlot
        rw [atSlot] at cell
        have eq := Option.some.inj (cell.symm.trans (arenaCell_of_index atDisplay))
        subst text
        apply no
        apply matchEq.mpr
        exact (Result.ok_injective (lookup.symm.trans h)).trans
          (congrArg some (UScalar.eq_of_val_eq (by rw [atSlot, cast])))
    simp only [one.2.1, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
    have tail := ih _ _ _ run rfl (by rw [finish]; exact small) (by change arenaCell next.names _ = _; rwa [one.1])
    rw [tail, bump, finish]
    change (nameGet next text = _ ∧ _) ↔ _
    rw [one.2.2]
    exact ⟨fun ⟨⟨h, ne⟩, rest⟩ => ⟨h, by omega⟩, fun ⟨h, rest⟩ => ⟨⟨h, by omega⟩, by omega⟩⟩

theorem rewind_package_display {e out : env.Environment} {len : Usize}
    (tables : NameTablesOK e) (compact : e.compact_name_intern = none)
    (total : NameMapTotal e)
    (run : env.Environment.rewind_package_names e len = .ok out)
    (text : Str) (n : U32) :
    nameGet out text = .ok (some n) ↔ nameGet e text = .ok (some n) ∧ n.val < len.val := by
  by_cases found : nameGet e text = .ok (some n)
  · obtain ⟨names, keys, parallel, _, _, display, _, inverse, _⟩ := tables
    have cell := display text n found
    have bound : n.val < arenaLen e.names := by
      rw [arenaCell_eq_vals names] at cell
      rw [← arenaVals_length names]
      exact (List.getElem?_eq_some_iff.mp cell).1
    have small : ∀ i, i < arenaLen e.names → i < 2 ^ 32 := by
      intro i hi
      rw [parallel, ← arenaVals_length keys] at hi
      obtain ⟨slot, eq, _⟩ := inverse i (arenaVals e.name_keys)[i]
        (by rw [arenaCell_eq_vals keys]; exact List.getElem?_eq_getElem hi)
      rw [← eq]
      scalar_tac
    unfold env.Environment.rewind_package_names at run
    obtain ⟨i, hi, run⟩ := bind_eq_ok run
    split at run
    · rename_i eq
      subst i
      cases Result.ok_injective run
      rw [arena_len_of_bounded names.bounded hi]
      exact ⟨fun h => ⟨h, bound⟩, And.left⟩
    · obtain ⟨stop, hstop, run⟩ := bind_eq_ok run
      obtain ⟨mid, step, run⟩ := bind_eq_ok run
      have loop := rewind_loop_display _ _ _ step compact
        (by simp only [arena_len_of_bounded names.bounded hstop]; exact small) cell
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      change nameGet mid text = .ok (some n) ↔ _
      rw [loop]
      simp only [arena_len_of_bounded names.bounded hstop, bound, and_true, Nat.not_le]
  · obtain ⟨o, read⟩ := total text
    refine ⟨fun h => False.elim ?_, fun h => False.elim (found h.1)⟩
    rcases rewind_names_read run read with gone | kept
    · cases Result.ok_injective (gone.symm.trans h)
    · exact found (read.trans (kept.symm.trans h))

private theorem checkpoint_cell {α : Type} [ArenaRecord α] {a b : verified_arena.Arena α}
    (wf : ArenaWF a) (grow : ArenaExtends a b) {i : Nat} {x : α}
    (bound : i < arenaLen a) (read : arenaCell b i = some x) : arenaCell a i = some x := by
  rw [← arenaVals_length wf] at bound
  have original : arenaCell a i = some (arenaVals a)[i] := by
    rw [arenaCell_eq_vals wf]
    exact List.getElem?_eq_getElem bound
  exact original.trans ((grow _ _ original).symm.trans read)

/-- Name keys, structural lookup, display text and fixed spelling lookup agree
on the surviving prefix, including when a display has multiple structural keys. -/
theorem rewind_package_keys {entry e out : env.Environment} {len : Usize}
    (start : NameKeysOK entry) (current : NameKeysOK e)
    (compact : e.compact_name_intern = none) (total : NameMapTotal e)
    (namesGrow : ArenaExtends entry.names e.names) (keysGrow : ArenaExtends entry.name_keys e.name_keys)
    (count : len.val = arenaLen entry.names)
    (run : env.Environment.rewind_package_names e len = .ok out)
    (names : ArenaWF out.names) (keys : ArenaWF out.name_keys)
    (vals : arenaVals out.names = arenaVals entry.names)
    (keyVals : arenaVals out.name_keys = arenaVals entry.name_keys) : NameKeysOK out := by
  obtain ⟨ns, ks, parallel, rootK, rootN, _, _, _, display⟩ := start.tables
  obtain ⟨_, _, _, _, _, displayRead, keyRead, inverse, _⟩ := current.tables
  have cn : arenaCell out.names = arenaCell entry.names := by
    funext i
    rw [arenaCell_eq_vals names, arenaCell_eq_vals ns, vals]
  have ck : arenaCell out.name_keys = arenaCell entry.name_keys := by
    funext i
    rw [arenaCell_eq_vals keys, arenaCell_eq_vals ks, keyVals]
  have lt {i k} (atKey : arenaCell entry.name_keys i = some k) : i < len.val := by
    rw [count, parallel, ← arenaVals_length ks]
    rw [arenaCell_eq_vals ks] at atKey
    exact (List.getElem?_eq_some_iff.mp atKey).1
  constructor
  · refine ⟨names, keys, ?_, ck.symm ▸ rootK, cn.symm ▸ rootN, ?_, ?_, ?_, ?_⟩
    · rw [← arenaVals_length names, ← arenaVals_length keys, vals, keyVals,
        arenaVals_length ns, arenaVals_length ks, parallel]
    · intro q n read
      obtain ⟨found, bound⟩ := (rewind_package_display current.tables compact total run q n).mp read
      rw [cn]
      exact checkpoint_cell ns namesGrow (count ▸ bound) (displayRead q n found)
    · intro k n read
      obtain ⟨found, bound⟩ := (rewind_package_intern current.tables compact run k n).mp read
      rw [ck]
      exact checkpoint_cell ks keysGrow (by rwa [← parallel, ← count]) (keyRead k n found)
    · intro i k cell
      rw [ck] at cell
      obtain ⟨n, index, found⟩ := inverse i k (keysGrow _ _ cell)
      exact ⟨n, index, (rewind_package_intern current.tables compact run k n).mpr ⟨found, index.symm ▸ lt cell⟩⟩
    · intro i k positive cell
      rw [ck] at cell
      obtain ⟨d, fmt, read⟩ := display i k positive cell
      exact ⟨d, keyDisplay_extend (fun _ _ h => by rw [cn]; exact h) fmt, by rw [cn]; exact read⟩
  · rw [ck]; exact start.strParent
  · rw [ck]; exact start.numParent
  · rw [ck]; exact start.utf8
  · intro sp fixed n q denotes read
    rw [ck] at denotes
    rw [cn] at read
    apply (rewind_package_display current.tables compact total run q n).mpr
    refine ⟨current.spelling sp fixed n q ?_ (namesGrow _ _ read), ?_⟩
    · exact NameKeyDenotes.mono keysGrow denotes
    · rw [count, ← arenaVals_length ns]
      rw [arenaCell_eq_vals ns] at read
      exact (List.getElem?_eq_some_iff.mp read).1

/-- Both rewinds restore the entry bounds. Declarations and dependency state come
from the rolled-back input, while the term and level handles use the checkpoint. -/
theorem package_rewind_core {s₀ entry mid : parse.Input} {g : RepGhost}
    {rows : List Model.Row} {checks scratch : nbe.Store} {cp : term.TermsCheckpoint}
    {t : term.Terms} {e : env.Environment} {count : Usize}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (start : BlockStageCore s₀ g rows List.nil entry checks)
    (failed : BlockStageCore s₀ g rows List.nil mid scratch)
    (grow : ArenasExtend entry mid)
    (checkpoint : term.Terms.checkpoint entry.t = .ok cp)
    (size : verified_arena.Arena.len entry.env.names = .ok count)
    (rewind : env.Environment.rewind_package_names mid.env count = .ok e)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.term.Terms.rewind mid.t cp).eval
      (Twin.Body.Kernel.term.Terms.rewind mid.t cp).entry q = .ok (t, rest)) :
    let ready := { mid with t, env := e }
    term.Terms.rewind mid.t cp = .ok t ∧ RepStoreCore ready (rowsAfter g.rows List.nil) ∧
      EnvJournaled e (g.marks.reverse.map (·.e0)) ∧ NameMapTotal e ∧ SpellingRouteTotal ready ∧
      PackageNameFrame mid.env e ∧ DeclsKept mid.env e ∧
      arenaVals e.names = arenaVals entry.env.names ∧ arenaVals e.name_keys = arenaVals entry.env.name_keys ∧
      ArenasExtend entry ready ∧ ArenasExtend ready entry ∧ BlockPackedFrame s₀ ready := by
  obtain ⟨source, _, toTerms, fromTerms, core, packed⟩ :=
    package_terms_rewind_frame start failed grow checkpoint legal run
  have a := start.store.keys.tables
  have b := failed.store.keys.tables
  have len := arena_len_of_bounded a.1.bounded size
  obtain ⟨journal, ns, ks, names, keys, decls, compact, nm, ni, frame, kept, namesFlat, keysFlat⟩ :=
    rewind_package_names_journal start.marks.journaled failed.marks.journaled
      failed.store.compactNone grow.2.1 b.1 b.2.1 a.1 a.2.1
      (failed.packed.envBases.1.trans start.packed.envBases.1.symm)
      (failed.packed.envBases.2.1.trans start.packed.envBases.2.1.symm)
      (by rw [arenaVals_length b.2.1, arenaVals_length b.1, b.2.2.1])
      (by rw [arenaVals_length a.1, len]) (by rw [arenaVals_length a.2.1, len, a.2.2.1]) rewind
  have tables := rewind_package_keys start.store.keys failed.store.keys failed.store.compactNone
    failed.nameMapTotal grow.2.2.2.2.1 grow.2.2.2.2.2 len rewind ns ks names keys
  obtain ⟨total, routes⟩ := rewind_package_names_routes (out := { mid with t, env := e })
    failed.nameMapTotal failed.spellingRoute rfl rewind
  have termNames : TermNamesIn t e.names :=
    termNamesIn_mono_names (e₀ := entry.env) (e := e) a.1 ns core.termNames
      ⟨by rw [names], by rw [keys]⟩
  have envNames : EnvNamesIn (rowsAfter g.rows List.nil) (arenaLen e.names) := by
    rw [← arenaVals_length ns, names, arenaVals_length a.1]
    exact start.store.envNames
  have free : Unleased { mid with t, env := e } := by
    obtain ⟨dh, nh, nl, kl, _, _, _, _, _, _, _, _, _, _, _, depth⟩ : Unleased mid := failed.store.unleased
    obtain ⟨_, _, _, _, p, x, l, w, n, s, f, h, v, u, m, _⟩ : Unleased { entry with t } := core.unleased
    exact ⟨by change e.decls_ledger.holders.val = []; rwa [frame.declLedger],
      by change e.names_ledger.holders.val = []; rwa [frame.holders],
      frame.names.trans nl, frame.keys.trans kl, p, x, l, w, n, s, f, h, v, u, m, frame.depth.trans depth⟩
  have nsEq : arenaCell e.names = arenaCell entry.env.names := by
    funext i
    rw [arenaCell_eq_vals ns, arenaCell_eq_vals a.1, names]
  have ksEq : arenaCell e.name_keys = arenaCell entry.env.name_keys := by
    funext i
    rw [arenaCell_eq_vals ks, arenaCell_eq_vals a.2.1, keys]
  have sameNames : NamesPrefix entry.env e := ⟨by rw [names], by rw [keys]⟩
  have backNames : NamesPrefix e entry.env := ⟨by rw [names], by rw [keys]⟩
  have namesLen : arenaLen e.names = arenaLen entry.env.names := by
    rw [← arenaVals_length ns, names, arenaVals_length a.1]
  have declFlat := (congrArg storage.Map.flat decls).trans failed.packed.envBases.2.2.2.2
  have pack : BlockPackedFrame s₀ { mid with t, env := e } := by
    refine ⟨packed.terms, packed.termBases,
      ⟨namesFlat.trans start.packed.envBases.1, keysFlat.trans start.packed.envBases.2.1,
        nm.trans failed.packed.envBases.2.2.1, ni.trans failed.packed.envBases.2.2.2.1, declFlat⟩,
      packed.strsUtf8, fun valid i x read => packed.displayUtf8 valid i x (by rw [← nsEq]; exact read),
      ?_, packed.hintChains, ?_⟩
    · intro valid hi hit
      obtain ⟨nodes, bound, sections⟩ := packed.hintIndex valid hi hit
      exact ⟨nodes, by change hi.names.val ≤ arenaLen e.names; rwa [namesLen], sections⟩
    · intro img valid
      exact extendingBase_of_arena_growth (s := { entry with t }) core.terms.store.terms.store
        core.terms.store.terms.store (TermArenasExtend.refl _) (fun _ _ h => h)
        (fun i x hx => by change arenaCell e.names i = _; rwa [nsEq])
        (fun i x hx => by change arenaCell e.name_keys i = _; rwa [ksEq])
        le_rfl namesLen.ge (declFlat.trans start.packed.envBases.2.2.2.2.symm) (packed.extending img valid)
  refine ⟨source, ?_, journal, total, routes, frame, kept, names, keys,
    ⟨toTerms.1, sameNames, toTerms.2.2.1, toTerms.2.2.2.1,
      fun i x hx => by change arenaCell e.names i = _; rwa [nsEq],
      fun i x hx => by change arenaCell e.name_keys i = _; rwa [ksEq]⟩,
    ⟨fromTerms.1, backNames, fromTerms.2.2.1, fromTerms.2.2.2.1,
      fun i x hx => by rw [← nsEq]; exact hx, fun i x hx => by rw [← ksEq]; exact hx⟩, pack⟩
  exact ⟨failed.store.envRows.kept kept, tables, core.terms, termNames, envNames, core.envHandles,
    core.quotValid, free, compact, failed.store.depsTail, core.hintBasesUnpacked,
    fun fm flat => failed.store.declMap fm (by change mid.env.decls.flat = some fm; rwa [← decls]),
    fun fm flat => failed.store.nameMap fm (nm.symm.trans flat),
    fun fm flat => failed.store.nameIntern fm (ni.symm.trans flat), core.levelMap⟩

/-- A legal replay prefix recovers both checkpoint operations and the context
refresh. The restored store can be read with the original declaration table. -/
theorem package_rewind_ready {s₀ entry mid ready : parse.Input} {g : RepGhost}
    {rows : List Model.Row} {checks scratch : nbe.Store} {cp : term.TermsCheckpoint}
    {t : term.Terms} {e : env.Environment} {count : Usize}
    {owner : Option InputId} {q q₁ q₂ rest : Cursor pureSignature}
    (start : BlockStageCore s₀ g rows List.nil entry checks)
    (failed : BlockStageCore s₀ g rows List.nil mid scratch)
    (grow : ArenasExtend entry mid)
    (checkpoint : term.Terms.checkpoint entry.t = .ok cp)
    (size : verified_arena.Arena.len entry.env.names = .ok count)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (namesRun : let body := Twin.Body.Kernel.env.Environment.rewind_package_names mid.env count
      body.eval body.entry q = .ok (e, q₁))
    (termsRun : let body := Twin.Body.Kernel.term.Terms.rewind mid.t cp
      body.eval body.entry q₁ = .ok (t, q₂))
    (refreshRun : let body := Twin.Body.Kernel.parse.views.Input.refresh_context { mid with t, env := e } false
      body.eval body.entry q₂ = .ok (ready, rest)) :
    env.Environment.rewind_package_names mid.env count = .ok e ∧
      term.Terms.rewind mid.t cp = .ok t ∧
      parse.views.Input.refresh_context { mid with t, env := e } false = .ok ready ∧
      RepStoreCore ready (rowsAfter g.rows List.nil) ∧ CachedContextOK ready ∧
      EnvJournaled ready.env (g.marks.reverse.map (·.e0)) ∧ NameMapTotal ready.env ∧
      SpellingRouteTotal ready ∧ NeutralFailCore s₀ ready g rows ∧
      ArenasExtend entry ready ∧ ArenasExtend ready entry ∧ BlockPackedFrame s₀ ready ∧ ready.env.decls = mid.env.decls ∧
      AllReplies (LegalReply pureClosures owner) rest := by
  have rewind := rewind_package_names_source
    ⟨failed.store.keys.tables.1.base, failed.store.keys.tables.2.1.base,
      failed.store.nameMap, failed.store.nameIntern, failed.store.compactNone⟩ legal namesRun
  obtain ⟨_, pre⟩ := body_prefix _ _ namesRun
  have leg₁ := allReplies_suffix (pre ▸ legal)
  obtain ⟨terms, core, journal, total, routes, frame, kept, _, _, forward, backward, packed⟩ :=
    package_rewind_core start failed grow checkpoint size rewind leg₁ termsRun
  obtain ⟨_, pre₁⟩ := body_prefix _ _ termsRun
  have leg₂ := allReplies_suffix (pre₁ ▸ leg₁)
  have refresh := Leap.Host.Transfer.parse.views.Input.refresh_context_src
    (self := { mid with t, env := e })
    (by intro m hm; unfold env.Environment.impl.name_map at hm; cases Result.ok_injective hm; exact core.nameMap)
    (by intro m hm; unfold env.Environment.impl.decls at hm; cases Result.ok_injective hm; exact core.declMap)
    failed.views.closures leg₂ refreshRun
  have wf := ContextWellFormed.of_cached failed.context
  have cached := refresh_context_cached_of_wf (inp := { mid with t, env := e }) wf.1 wf.2.1 wf.2.2 refresh
  obtain ⟨_, pre₂⟩ := body_prefix _ _ refreshRun
  have shape := (refresh_context_progress refresh).1
  have up : ArenasExtend entry ready := by rw [shape]; exact forward
  have down : ArenasExtend ready entry := by rw [shape]; exact backward
  have phys : RepStoreCore ready (rowsAfter g.rows List.nil) := by
    rw [shape]
    exact ⟨core.envRows, core.keys, core.terms, core.termNames, core.envNames, core.envHandles,
      core.quotValid, core.unleased, core.compactNone, core.depsTail, core.hintBasesUnpacked,
      core.declMap, core.nameMap, core.nameIntern, core.levelMap⟩
  have cache : RepCachesFailed ready := by
    have base : ready.base_verdicts = entry.base_verdicts := by
      rw [shape]
      exact failed.kept.1.trans start.kept.1.symm
    refine ⟨?_, ?_, ?_⟩
    · rw [base]
      exact start.caches.baseHolder.grow up.2.2.1 up.2.2.2.1
        (IndexExtends.of_extends up.2.2.2.2.2) (IndexExtends.of_extends up.2.2.2.2.1)
        (rowsKept_of_rows start.store.envRows phys.envRows (fun _ _ found => found))
    · rw [shape]; exact failed.caches.constant.1
    · rw [shape]; exact frame.written.trans failed.caches.constant.2
  have neutral : NeutralFailCore s₀ ready g rows := by
    refine ⟨by rw [shape]; exact failed.unpoisoned, start.arenas.trans up,
      ⟨_, phys, ?_⟩, cache, ?_, by rw [shape]; exact failed.kept, by rw [shape]; exact failed.frame⟩
    · intro r hr
      obtain ⟨n, raw, found, den⟩ := start.forward r hr
      exact ⟨n, raw, found, den.mono up⟩
    · rw [shape]
      exact ⟨by change e.decls_ledger.holders.val = []; rw [frame.declLedger]; exact failed.marks.holders,
        frame.depth.trans failed.marks.savedUndo, journal, failed.marks.readers, failed.marks.transaction,
        failed.marks.depUndo, failed.marks.outermost⟩
  refine ⟨rewind, terms, refresh, phys, cached, ?_, ?_, ?_, neutral, up, down, ?_, by rw [shape]; exact kept.1, allReplies_suffix (pre₂ ▸ leg₂)⟩
  all_goals rw [shape]
  · exact journal
  · exact total
  · exact routes
  · exact ⟨packed.terms, packed.termBases, packed.envBases, packed.strsUtf8, packed.displayUtf8,
      packed.hintIndex, packed.hintChains, fun img valid =>
        extendingBase_of_arena_growth (s := { mid with t, env := e }) core.terms.store.terms.store
          core.terms.store.terms.store (TermArenasExtend.refl _) (fun _ _ h => h)
          (fun _ _ h => h) (fun _ _ h => h) le_rfl le_rfl rfl (packed.extending img valid)⟩

end Layered.Stateful
