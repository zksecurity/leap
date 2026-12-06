import Layered.Check.ExportAdmission
import Layered.Check.InstallUninterpreted
import Layered.Check.Transaction
import Layered.Check.ValidateAllDeps

/-!
# The Record Rewind of `commit_inner` (`parse.rs:681-693`)

`commit_inner` takes a checkpoint before a record, runs it, and rewinds the expressions to the checkpoint
(`Terms::rewind_nodes`), keeping every level. The rewound arena holds exactly the checkpoint's nodes, so
every term reading at the checkpoint holds again. The dependency tables are not rewound: they stay closed
when the record marked only nodes below the checkpoint, which a walk from a root that decodes at the
checkpoint does, since it visits only the root's descendants.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- `Terms::rewind_nodes` to the length of an earlier arena that the current one extends: the nodes are
the earlier arena's, the levels stay, and the store invariants hold. -/
theorem terms_rewind_nodes_ok (hArc : ArcGetMutLaw) {t0 t t' : term.Terms} {n : Usize}
    (hok0 : StoreOK t0.u.levels t0.scope) (hok : StoreOK t.u.levels t.scope)
    (hx : ArenaExtends t0.scope.nodes t.scope.nodes) (hn : n.val = arenaLen t0.scope.nodes)
    (h : term.Terms.rewind_nodes t n = Result.ok t') :
    StoreOK t'.u.levels t'.scope ∧ InstOK t' ∧ t'.u = t.u ∧
      ∀ k, arenaCell t'.scope.nodes k = arenaCell t0.scope.nodes k := by
  unfold term.Terms.rewind_nodes at h
  obtain ⟨hm', hhm', h⟩ := bind_eq_ok h
  obtain ⟨vp', -, h⟩ := bind_eq_ok h
  obtain ⟨vl', hvl', h⟩ := bind_eq_ok h
  obtain ⟨⟨bs, s'⟩, hsr, h⟩ := bind_eq_ok h
  obtain ⟨_, hmbs, h⟩ := bind_eq_ok h
  rw [Layered.Terms.massert_ok hmbs] at hsr
  cases Result.ok_injective h
  have hhmE : hm'.contents.entries = [] := by
    unfold std.collections.hash.map.HashMap.clear at hhm'
    cases Result.ok_injective hhm'
    rfl
  have hvlE : vl'.val = [] := by
    unfold alloc.vec.Vec.clear at hvl'
    cases Result.ok_injective hvl'
    rfl
  obtain ⟨hwn', hvn, hwm', hvm, hScE, hAcE, hBcE, hValE, hRet⟩ :=
    storage_rewind_vals hArc hok.terms.nodesWF hok.terms.metasWF hsr
  have hpre : arenaVals t0.scope.nodes <+: arenaVals t.scope.nodes := by
    refine ⟨(arenaVals t.scope.nodes).drop (arenaVals t0.scope.nodes).length, ?_⟩
    refine List.ext_getElem? fun k => ?_
    rcases Nat.lt_or_ge k (arenaVals t0.scope.nodes).length with hk | hk
    · rw [List.getElem?_append_left hk, ← arenaCell_eq_vals hok0.terms.nodesWF,
        ← arenaCell_eq_vals hok.terms.nodesWF]
      obtain ⟨x, hxk⟩ : ∃ x, arenaCell t0.scope.nodes k = some x := by
        rw [arenaCell_eq_vals hok0.terms.nodesWF]
        exact ⟨_, List.getElem?_eq_getElem hk⟩
      rw [hxk, hx _ _ hxk]
    · rw [List.getElem?_append_right hk, List.getElem?_drop]
      congr 1
      omega
  have hlen0 : n.val = (arenaVals t0.scope.nodes).length := by
    rw [hn, arenaVals_length hok0.terms.nodesWF]
  have hvN : arenaVals s'.nodes = arenaVals t0.scope.nodes := by
    rw [hvn, hlen0]
    exact (List.prefix_iff_eq_take.mp hpre).symm
  have hcn' : ∀ k, arenaCell s'.nodes k = arenaCell t0.scope.nodes k := fun k => by
    rw [arenaCell_eq_vals hwn', arenaCell_eq_vals hok0.terms.nodesWF, hvN]
  have hSameBelow : ∀ k, k < n.val → arenaCell t.scope.nodes k = arenaCell t0.scope.nodes k := by
    intro k hk
    rw [arenaCell_eq_vals hok.terms.nodesWF, arenaCell_eq_vals hok0.terms.nodesWF,
      List.prefix_iff_eq_take.mp hpre, List.getElem?_take_of_lt (by omega)]
  have hxs : ArenaExtends s'.nodes t.scope.nodes := fun k y hk => by
    rw [hcn'] at hk
    exact hx _ _ hk
  have hlenM : n.val ≤ (arenaVals t.scope.«meta»).length := by
    rw [arenaVals_length hok.terms.metasWF, hok.terms.len, hn]
    exact arenaLen_le_of_extends hok0.terms.nodesWF hok.terms.nodesWF hx
  have hcm' : ∀ k m, arenaCell s'.«meta» k = some m → k < n.val ∧ arenaCell t.scope.«meta» k = some m := by
    intro k m hk
    rw [arenaCell_eq_vals hwm', hvm] at hk
    have hkl : k < n.val := by
      have := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_take] at this
      omega
    rw [List.getElem?_take_of_lt hkl, ← arenaCell_eq_vals hok.terms.metasWF] at hk
    exact ⟨hkl, hk⟩
  have hln' : arenaLen s'.nodes = n.val := by
    rw [← arenaVals_length hwn', hvN, ← hlen0]
  have hlm' : arenaLen s'.«meta» = n.val := by
    rw [← arenaVals_length hwm', hvm, List.length_take]
    omega
  have hFreeNames' : FreeNamesOK s' := by
    obtain ⟨outC, houtEq, houtLu⟩ := Leap.Refinement.Models.cache_retain_below_order_indep t.scope.free_names n
    rw [hRet] at houtEq
    cases Result.ok_injective houtEq
    constructor
    · intro v idx ⟨k, hk, hl⟩
      rw [houtLu k] at hl
      cases h0 : t.scope.free_names.data.contents.lookup k with
      | none => simp only [h0] at hl; cases hl
      | some v0 =>
        simp only [h0] at hl
        split at hl
        · rename_i hlt
          cases Option.some.inj hl
          have hnd := hok.freeNames.sound v idx ⟨k, hk, h0⟩
          rw [hSameBelow idx.val hlt] at hnd
          rw [hcn']
          exact hnd
        · cases hl
    · intro e v hce
      rw [hcn'] at hce
      have hlt : e.val < n.val := by
        rw [hn]
        exact arenaCell_some_lt hok0.terms.nodesWF hce
      have hceVal : arenaCell t.scope.nodes e.val = some (.Free v) := by
        rw [hSameBelow e.val hlt]
        exact hce
      obtain ⟨k, hk, hl⟩ := hok.freeNames.complete e v hceVal
      refine ⟨k, hk, ?_⟩
      rw [houtLu k, hl]
      simp [hlt]
  have hterms : ArenasOK t.u.levels s'.nodes s'.«meta» :=
    { levelsWF := hok.terms.levelsWF
      nodesWF := hwn'
      metasWF := hwm'
      len := by rw [hlm', hln']
      decodes := fun e he => by
        rw [funext hcn']
        exact hok0.terms.decodes e (by rw [← hn, ← hln']; exact he)
      exact := fun e m raw hm hr => hok.terms.exact e m raw (hcm' _ _ hm).2 (hr.mono hxs)
      poly := fun e m raw hm hr hp => hok.terms.poly e m raw (hcm' _ _ hm).2 (hr.mono hxs) hp
      levelsIn := fun e nd hnd => hok.terms.levelsIn e nd (hxs _ _ hnd) }
  refine ⟨{ terms := hterms
            freeNames := hFreeNames'
            abstracts := fun _ _ _ _ hch => (cache_has_of_empty hAcE hch).elim
            substs := fun _ _ _ _ hch => (cache_has_of_empty hScE hch).elim
            blocks := fun _ _ _ hch => (cache_has_of_empty hBcE hch).elim
            values := fun _ hmem => by rw [hValE] at hmem; cases hmem },
    ⟨[], by simp [hvlE], fun e r hl => ?_⟩, rfl, hcn'⟩
  simp [KernelModel.FiniteMap.lookup, hhmE] at hl

/-- The dependency table stays closed when the expressions are cut back to a prefix below which it marks
everything, with the declared constants unchanged. -/
theorem DepClosed.rewind {a b : parse.Input} {N : Nat} (hdc : DepClosed a) (hmb : MarksBelow a N)
    (hbelow : ∀ i, i < N → arenaCell b.t.scope.nodes i = arenaCell a.t.scope.nodes i)
    (hsub : ArenaExtends b.t.scope.nodes a.t.scope.nodes)
    (hdecl : ∀ n, Declared b n ↔ Declared a n) (hrd : b.recording_deps = a.recording_deps)
    (hown : b.dep_graph.owner = a.dep_graph.owner) (hdeps : b.dependencies = a.dependencies) :
    DepClosed b := by
  unfold DepClosed at hdc ⊢
  unfold MarksBelow DepMarked at hmb
  rw [hrd, hown, hdeps]
  cases hr : a.recording_deps with
  | true =>
    simp only [hr, ↓reduceIte] at hdc hmb ⊢
    refine ⟨⟨fun u x hm hx => ?_, fun u hm => ?_⟩, hdc.2⟩
    · rw [hbelow _ (hmb u hm)] at hx
      obtain ⟨h1, h2⟩ := hdc.1.1 u x hm hx
      refine ⟨fun n hn => (hdecl n).mpr (h1 n hn), fun c hc => ?_⟩
      rcases h2 c hc with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr fun n hcr => h n (hcr.mono hsub))
    · rw [hbelow _ (hmb u hm)]
      exact hdc.1.2 u hm
  | false =>
    simp only [hr, Bool.false_eq_true, ↓reduceIte] at hdc hmb ⊢
    refine ⟨fun u x hm hx => ?_, fun u hm => ?_⟩
    · rw [hbelow _ (hmb u hm)] at hx
      exact (hdc.1 u x hm hx).imp id fun ⟨h1, h2⟩ => ⟨fun n hn => (hdecl n).mpr (h1 n hn), h2⟩
    · rw [hbelow _ (hmb u hm)]
      exact hdc.2 u hm

/-- `Vec::extend` from an iterator appends the iterator's remaining elements. -/
theorem extendLoop_spec {I T : Type} {it : core.iter.traits.iterator.Iterator I T} {rest : I → List T}
    (hit : NextPops it.next rest) :
    ∀ (self : I) (acc v : alloc.vec.Vec T), StdModel.extendLoop it self acc = Result.ok v →
      v.val = acc.val ++ rest self := by
  partial_induct StdModel.extendLoop
  intro loop ih self acc v h
  beta_reduce at h
  obtain ⟨⟨item, self1⟩, hn, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := hit _ _ _ hn
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases hr : rest self with
  | nil =>
    rw [hr] at ho
    subst ho
    cases Result.ok_injective h
    simp
  | cons y ys =>
    rw [hr] at ho hrest
    simp only [List.head?_cons] at ho
    subst ho
    simp only [List.tail_cons] at hrest
    dsimp only at h
    obtain ⟨acc1, hp, h⟩ := bind_eq_ok h
    rw [ih _ _ _ h, hrest, vec_push_val hp]
    simp

/-- The term handles of a row that `check_kept_handles` bounds by the rewind mark `N`: its type, a
definition's value and a recursor's rule right-hand sides. -/
def KeptExprs (d : env.Decl) (N : Nat) : Prop :=
  d.ty.val < N ∧ (∀ v hints, d.kind = .Definition v hints → v.val < N) ∧
    ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, r.rhs.val < N

private theorem kept_exprs_list {d : env.Decl} {ret exprs : alloc.vec.Vec U32} {kl : alloc.vec.Vec U32}
    (hret : ret.val = [d.ty])
    (h : (match d.kind with
      | env.Kind.Definition value _ => do
        let ret1 ← alloc.vec.Vec.push ret value
        Result.ok (ret1, alloc.vec.Vec.new U32)
      | env.Kind.Inductive _ _ _ _ _ _ _ result index => do
        let kept_levels1 ←
          alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend alloc.alloc.Global
            (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter U32 2#usize) (alloc.vec.Vec.new U32)
            (Array.make 2#usize (result :: index :: List.nil))
        Result.ok (ret, kept_levels1)
      | env.Kind.Recursor _ _ _ _ rules _ _ => do
        let s := alloc.vec.Vec.deref rules
        let i1 ← core.slice.Slice.iter s
        let m ← core.iter.traits.iterator.Iterator.map.default (core.iter.traits.iterator.IteratorSliceIter env.Rule)
          parse.Input.check_kept_handles.closure.Insts.CoreOpsFunctionFnMutTupleShared0RuleU32 i1 ()
        let ret1 ← alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend alloc.alloc.Global
          (core.iter.traits.collect.IntoIterator.Blanket
            (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
              (core.iter.traits.iterator.IteratorSliceIter env.Rule)
              parse.Input.check_kept_handles.closure.Insts.CoreOpsFunctionFnMutTupleShared0RuleU32)) ret m
        Result.ok (ret1, alloc.vec.Vec.new U32)
      | _ => Result.ok (ret, alloc.vec.Vec.new U32)) = Result.ok (exprs, kl)) :
    d.ty ∈ exprs.val ∧ (∀ v hints, d.kind = .Definition v hints → v ∈ exprs.val) ∧
      ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, r.rhs ∈ exprs.val := by
  cases hk : d.kind with
  | Definition value hints =>
    rw [hk] at h
    obtain ⟨ret1, hp, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rw [vec_push_val hp, hret]
    refine ⟨by simp, fun v hs he => ?_, fun _ _ _ _ _ _ _ he => (by cases he)⟩
    cases he
    simp
  | Recursor np ni nm nmin rules k ind =>
    rw [hk] at h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    unfold core.slice.Slice.iter at hi1
    cases Result.ok_injective hi1
    obtain ⟨m, hm, h⟩ := bind_eq_ok h
    simp only [core.iter.traits.iterator.Iterator.map.default] at hm
    cases Result.ok_injective hm
    obtain ⟨ret1, hx, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend at hx
    simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at hx
    have hv := extendLoop_spec (map_pops
      (f := parse.Input.check_kept_handles.closure.Insts.CoreOpsFunctionFnMutTupleShared0RuleU32)
      (g := fun _ (r : env.Rule) => r.rhs) slice_pops
      (fun _ _ _ _ hc => ⟨(Prod.mk.inj (Result.ok_injective hc)).1.symm, rfl⟩)) _ _ _ hx
    rw [hv, hret]
    refine ⟨by simp, fun _ _ he => (by cases he), fun np' ni' nm' nmin' rules' k' ind' he r hr => ?_⟩
    cases he
    simp only [sliceRest, alloc.vec.Vec.deref, Slice.from_val, List.drop_zero, List.mem_append, List.mem_map]
    exact .inr ⟨r, hr, rfl⟩
  | _ =>
    rw [hk] at h
    dsimp only at h
    first
      | (rw [← (Prod.mk.inj (Result.ok_injective h)).1, hret]
         exact ⟨by simp, fun _ _ he => (by cases he), fun _ _ _ _ _ _ _ he => (by cases he)⟩)
      | (obtain ⟨kl1, -, h⟩ := bind_eq_ok h
         rw [← (Prod.mk.inj (Result.ok_injective h)).1, hret]
         exact ⟨by simp, fun _ _ he => (by cases he), fun _ _ _ _ _ _ _ he => (by cases he)⟩)

/-- `check_kept_handles`' loop (`parse.rs:1124-1145`): every row it visits that the environment holds keeps
its term handles below the rewind mark. -/
theorem check_kept_handles_loop_ok {i : parse.Input} {nodes levels : Usize} :
    ∀ iter : core.slice.iter.Iter U32, parse.Input.check_kept_handles_loop iter i nodes levels = Result.ok () →
      ∀ n ∈ sliceRest iter, ∀ d, env.Environment.get i.env n = Result.ok (.Ok d) → KeptExprs d nodes.val := by
  partial_induct parse.Input.check_kept_handles_loop
  intro loop ih iter h n hn d hd
  beta_reduce at h
  obtain ⟨⟨o, iter1⟩, hnx, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnx
  cases hr : sliceRest iter with
  | nil => rw [hr] at hn; cases hn
  | cons y ys =>
    rw [hr] at ho hrest hn
    simp only [List.head?_cons] at ho
    subst ho
    simp only [List.tail_cons] at hrest
    dsimp only at h
    obtain ⟨r, hget, h⟩ := bind_eq_ok h
    have later : loop iter1 = Result.ok () → n ∈ ys → KeptExprs d nodes.val := fun hl hn' =>
      ih iter1 hl n (by rw [hrest]; exact hn') d hd
    cases r with
    | Err e =>
      rcases List.mem_cons.mp hn with rfl | hn'
      · rw [hd] at hget; cases Result.ok_injective hget
      · exact later h hn'
    | Ok d' =>
      dsimp only at h
      obtain ⟨y1, hy1, h⟩ := bind_eq_ok h
      simp only [lift] at hy1
      cases Result.ok_injective hy1
      obtain ⟨⟨exprs, kl⟩, hek, h⟩ := bind_eq_ok h
      have hmem := kept_exprs_list (d := d') ?hret hek
      case hret => rfl
      obtain ⟨o1, -, h⟩ := bind_eq_ok h
      obtain ⟨exprs1, hx1, h⟩ := bind_eq_ok h
      have hsub : ∀ x ∈ exprs.val, x ∈ exprs1.val := by
        intro x hx
        split at hx1
        · cases Result.ok_injective hx1; exact hx
        · split at hx1
          · rw [vec_push_val hx1]; exact List.mem_append_left _ hx
          · cases Result.ok_injective hx1; exact hx
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      unfold core.slice.Slice.iter at hi1
      cases Result.ok_injective hi1
      obtain ⟨⟨b, it'⟩, hall, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
        simp at h
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨i2, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨b1, it2⟩, -, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        cases b1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
          simp at h
        | true =>
          simp only [↓reduceIte] at h
          rcases List.mem_cons.mp hn with rfl | hn'
          · rw [hd] at hget
            cases Result.ok_injective hget
            have hlt := all_true (Q := fun x : U32 => x.val < nodes.val) slice_pops
              (fun x b p' hc => by
                simp only [parse.Input.check_kept_handles.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut,
                  lift, bind_ok] at hc
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
                refine ⟨rfl, fun hb => ?_⟩
                have := of_decide_eq_true hb
                simpa [UScalar.lt_equiv, U32.cast_Usize_val_eq] using this)
              _ _ _ hall rfl
            have hin : ∀ x ∈ exprs.val, x.val < nodes.val := fun x hx => hlt x (by
              simp only [sliceRest, alloc.vec.Vec.deref, Slice.from_val, List.drop_zero]
              exact hsub x hx)
            exact ⟨hin _ hmem.1, fun v hs he => hin _ (hmem.2.1 v hs he),
              fun np ni nm nmin rules k ind he r hr => hin _ (hmem.2.2 np ni nm nmin rules k ind he r hr)⟩
          · exact later h hn'

/-- `check_kept_handles` (`parse.rs:1124-1145`): every row a record wrote that the environment still holds
keeps its term handles below the rewind mark. -/
theorem check_kept_handles_ok {i : parse.Input} {written : Slice U32} {nodes : Usize}
    (h : parse.Input.check_kept_handles i written nodes = Result.ok ()) :
    ∀ n ∈ written.val, ∀ d, env.Environment.get i.env n = Result.ok (.Ok d) → KeptExprs d nodes.val := by
  unfold parse.Input.check_kept_handles at h
  obtain ⟨lv, -, h⟩ := bind_eq_ok h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  intro n hn d hd
  exact check_kept_handles_loop_ok _ h n (by simpa [sliceRest] using hn) d hd

/-- A closed dependency table marks only nodes of the arena. -/
theorem DepClosed.marksBelow {inp : parse.Input} (hwf : InMemoryArenaWF inp.t.scope.nodes) (hdc : DepClosed inp) :
    MarksBelow inp (arenaLen inp.t.scope.nodes) := by
  intro u hu
  unfold DepClosed at hdc
  unfold DepMarked at hu
  split at hdc
  · rename_i hr
    simp only [hr, ↓reduceIte] at hu
    obtain ⟨x, hx⟩ := hdc.1.2 u hu
    exact arenaCell_some_lt hwf hx
  · rename_i hr
    simp only [hr, Bool.false_eq_true, ↓reduceIte] at hu
    rcases hdc.2 u hu with hin | ⟨x, hx⟩
    · cases hin
    · exact arenaCell_some_lt hwf hx

/-- `Terms::checkpoint` reads the lengths of the node and level arenas. -/
theorem checkpoint_nodes {t : term.Terms} {nodes lv : Usize}
    (h : term.Terms.checkpoint t = Result.ok (nodes, lv)) : nodes.val = arenaLen t.scope.nodes := by
  unfold term.Terms.checkpoint at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  cases (Prod.mk.inj (Result.ok_injective h)).1
  exact arena_len_spec hi

/-- `Environment::take_writes` hands back the write log and closes it. -/
theorem take_writes_env {e e1 : env.Environment} {written : alloc.vec.Vec U32}
    (h : env.Environment.take_writes e = Result.ok (written, e1)) : e1 = { e with written := none } := by
  unfold env.Environment.take_writes at h
  obtain ⟨v, -, h⟩ := bind_eq_ok h
  exact (Prod.mk.inj (Result.ok_injective h)).2.symm

/-- The write log is invisible to dependency lookups. -/
theorem declared_written {inp : parse.Input} {w : Option (alloc.vec.Vec U32)} (n : U32) :
    Declared { inp with env := { inp.env with written := w } } n ↔ Declared inp n := Iff.rfl

/-- `Input::commit_inner` (`parse.rs:681-693`): a successful commit either commits a name, universe or
expression record, or takes a checkpoint, runs `record` with the environment's write log open, closes the
log, rewinds the expressions to the checkpoint and checks the written rows' handles. -/
theorem commit_inner_frame {self out : parse.Input} {record : ingest.Record}
    (h : parse.Input.commit_inner self record = Result.ok (.Ok (), out)) :
    parse.Input.commit_term self record = Result.ok (.Ok none, out) ∨
    ∃ v self1 nodes lv e self2 written e1 t,
      parse.Input.commit_term self record = Result.ok (.Ok (some v), self1) ∧
      term.Terms.checkpoint self1.t = Result.ok (nodes, lv) ∧
      env.Environment.log_writes self1.env = Result.ok e ∧
      parse.Input.record { self1 with env := e } v = Result.ok (.Ok (), self2) ∧
      env.Environment.take_writes self2.env = Result.ok (written, e1) ∧
      term.Terms.rewind_nodes self2.t nodes = Result.ok t ∧
      parse.Input.check_kept_handles { self2 with t := t, env := e1 } (alloc.vec.Vec.deref written) nodes =
        Result.ok () ∧
      out = { self2 with t := t, env := e1 } := by
  unfold parse.Input.commit_inner at h
  obtain ⟨⟨r, self1⟩, hct, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val =>
    cases val with
    | none =>
      cases (Prod.mk.inj (Result.ok_injective h)).2
      exact .inl hct
    | some v =>
      dsimp only at h
      obtain ⟨⟨nodes, lv⟩, hck, h⟩ := bind_eq_ok h
      obtain ⟨e, hlw, h⟩ := bind_eq_ok h
      obtain ⟨⟨r1, self2⟩, hrec, h⟩ := bind_eq_ok h
      obtain ⟨⟨written, e1⟩, htw, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok u =>
        cases u
        dsimp only at h
        obtain ⟨t, hrw, h⟩ := bind_eq_ok h
        obtain ⟨_, hkh, h⟩ := bind_eq_ok h
        exact .inr ⟨v, self1, nodes, lv, e, self2, written, e1, t, hct, hck, hlw, hrec, htw, hrw, hkh,
          (Prod.mk.inj (Result.ok_injective h)).2.symm⟩

/-- The rewind of `commit_inner`: when the record extended the checkpoint's expressions and marked only nodes
below the checkpoint, the rewound input has the checkpoint's expressions with the record's levels, keeps the
store invariants and a closed dependency table, and every row the record wrote that remains keeps its term
handles below the checkpoint. -/
theorem commit_rewind_ok (hArc : ArcGetMutLaw) {self1 self2 : parse.Input} {nodes : Usize}
    {written : alloc.vec.Vec U32} {e1 : env.Environment} {t : term.Terms}
    (hok1 : StoreOK self1.t.u.levels self1.t.scope) (hok2 : StoreOK self2.t.u.levels self2.t.scope)
    (hx : ArenaExtends self1.t.scope.nodes self2.t.scope.nodes) (hn : nodes.val = arenaLen self1.t.scope.nodes)
    (hdc : DepClosed self2) (hmb : MarksBelow self2 (arenaLen self1.t.scope.nodes))
    (htw : env.Environment.take_writes self2.env = Result.ok (written, e1))
    (hrw : term.Terms.rewind_nodes self2.t nodes = Result.ok t)
    (hkh : parse.Input.check_kept_handles { self2 with t := t, env := e1 } (alloc.vec.Vec.deref written) nodes =
      Result.ok ()) :
    StoreOK t.u.levels t.scope ∧ InstOK t ∧ t.u = self2.t.u ∧
      (∀ k, arenaCell t.scope.nodes k = arenaCell self1.t.scope.nodes k) ∧
      e1 = { self2.env with written := none } ∧
      DepClosed { self2 with t := t, env := e1 } ∧
      MarksBelow { self2 with t := t, env := e1 } (arenaLen self1.t.scope.nodes) ∧
      ∀ n ∈ written.val, ∀ d, env.Environment.get e1 n = Result.ok (.Ok d) → KeptExprs d (arenaLen self1.t.scope.nodes) := by
  obtain ⟨hokT, hinst, hu, hcells⟩ := terms_rewind_nodes_ok hArc hok1 hok2 hx hn hrw
  have he1 := take_writes_env htw
  refine ⟨hokT, hinst, hu, hcells, he1, ?_, fun u hu => hmb u hu, ?_⟩
  · subst he1
    refine DepClosed.rewind (a := self2) hdc hmb (fun i hi => ?_) (fun i y hy => ?_) (declared_written (inp := self2))
      rfl rfl rfl
    · rw [hcells]
      obtain ⟨y, hy⟩ : ∃ y, arenaCell self1.t.scope.nodes i = some y := by
        rw [arenaCell_eq_vals hok1.terms.nodesWF]
        exact ⟨_, List.getElem?_eq_getElem (by rw [arenaVals_length hok1.terms.nodesWF]; exact hi)⟩
      rw [hy, hx _ _ hy]
    · rw [hcells] at hy
      exact hx _ _ hy
  · intro n hn' d hd
    rw [← hn]
    exact check_kept_handles_ok hkh n (by simpa [alloc.vec.Vec.deref, Slice.from_val] using hn') d hd

/-- A mutual definition block keeps the dependency table in use closed: it leaves the tables and the
expressions alone, and every constant declared before is declared after. -/
theorem mutual_definition_block_depClosed {inp inp' : parse.Input}
    {defs : alloc.vec.Vec declaration.MutualDefinition} {sf : declaration.Safety} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (hok : StoreOK inp.t.u.levels inp.t.scope) (hE : EnvOK inp.t inp.env ctx rows)
    (hdc : DepClosed inp) (h : declaration.Input.mutual_definition_block inp defs sf = Result.ok (.Ok (), inp')) :
    DepClosed inp' := by
  have hfr := mutual_definition_block_frame hok hE h
  obtain ⟨-, -, decls, -, -, -, -, -, -, hE2, -, -⟩ := mutual_definition_block_ok hok hE h
  refine DepClosed.grow hdc hok (by rw [hfr]; exact ArenaExtends.refl _) (fun n hn => ?_) (by rw [hfr])
    (by rw [hfr]) (by rw [hfr])
  exact declared_of_rows hE2.table (by rw [hfr]) hn
    (foldl_update_isSome (fun q : env.Decl × U32 => q.1.name) (fun q => q.1) decls.val (declared_rows hE.table hn))

/-- `Input::submit` keeps the dependency table in use closed and keeps its marks below any bound: it leaves
the tables, the expressions and the views, may only empty the owner table, and keeps every declared
constant. -/
theorem submit_depClosed
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    {inp inp' : parse.Input} {store_budget : Usize}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : Leap.Refinement.Levels.LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hnt : FlushNameTablesOK inp.env) (hdc : DepClosed inp)
    (h : parse.Input.submit inp store_budget = Result.ok (.Ok (), inp')) :
    DepClosed inp' ∧ ∀ N, MarksBelow inp N → MarksBelow inp' N := by
  obtain ⟨-, -, hrd, hdeps, hown, -, -, -, hcells, -, -, -, -, -, -, -, -, hdecl⟩ :=
    submit_dep_frame hMapErrOk hArcGetMut hok hlw hinst hnt h
  have hfn : arenaCell inp'.t.scope.nodes = arenaCell inp.t.scope.nodes := funext hcells
  have hD : ∀ n, Declared inp n → Declared inp' n := fun n ⟨d, hd⟩ => ⟨d, hdecl n d hd⟩
  have hmarks : ∀ u, DepMarked inp' u → DepMarked inp u := by
    intro u hu
    unfold DepMarked at hu ⊢
    rw [hrd] at hu
    cases hr : inp.recording_deps with
    | true =>
      simp only [hr, ↓reduceIte] at hu ⊢
      rcases hown with hown | hown
      · rw [hown] at hu
        exact hu
      · obtain ⟨o, ho, -⟩ := hu
        rw [hown] at ho
        cases ho
    | false =>
      simp only [hr, Bool.false_eq_true, ↓reduceIte] at hu ⊢
      rw [hdeps] at hu
      exact hu
  refine ⟨?_, fun N hmb u hu => hmb u (hmarks u hu)⟩
  unfold DepClosed at hdc ⊢
  rw [hrd, hfn, hdeps]
  cases hr : inp.recording_deps with
  | true =>
    simp only [hr, ↓reduceIte] at hdc ⊢
    rcases hown with hown | hown
    · rw [hown]
      exact ⟨⟨fun u x hm hx => ⟨fun n hn => hD n ((hdc.1.1 u x hm hx).1 n hn), (hdc.1.1 u x hm hx).2⟩, hdc.1.2⟩,
        hdc.2⟩
    · refine ⟨⟨fun u x hm _ => ?_, fun u hm => ?_⟩, hdc.2⟩
      · obtain ⟨o, ho, -⟩ := hm
        rw [hown] at ho
        cases ho
      · obtain ⟨o, ho, -⟩ := hm
        rw [hown] at ho
        cases ho
  | false =>
    simp only [hr, Bool.false_eq_true, ↓reduceIte] at hdc ⊢
    exact ⟨fun u x hm hx => (hdc.1 u x hm hx).imp id fun ⟨h1, h2⟩ => ⟨fun n hn => hD n (h1 n hn), h2⟩, hdc.2⟩

#print axioms terms_rewind_nodes_ok
#print axioms submit_depClosed
#print axioms mutual_definition_block_depClosed
#print axioms commit_inner_frame
#print axioms commit_rewind_ok
#print axioms check_kept_handles_ok
#print axioms MarksBelow.of_dep
#print axioms DepClosed.rewind

end Layered.Check
