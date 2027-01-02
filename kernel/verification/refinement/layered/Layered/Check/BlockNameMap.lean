import Layered.Check.NameRemoval
import Layered.Check.CheckBlockBasics
import Layered.Check.GenerateNested
import Layered.Check.ValidateAll
import Model.ProofParts
import Lean

/-!
# Name Map Totality for Generated Inductive Blocks

Name interning extends successful name lookups, and declaration writes and the checker preserve
those lookups. The nested route uses these frames through auxiliary generation and recursor restoration.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open scoped Model.ProofParts

namespace Layered.Check

private noncomputable def NameMapReads (m : storage.Map (alloc.sync.Arc Str) U32) (text : Str) :
    Result (Option U32) :=
  storage.Map.get (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
    Str.Insts.Leap_kernelStorageStableHash (core.borrow.BorrowArc Str)
    PairArcStrU32.Insts.Leap_kernelStoragePageRecord m text

private def MapReadsTotal (m : storage.Map (alloc.sync.Arc Str) U32) : Prop :=
  ∀ text, ∃ o, NameMapReads m text = Result.ok o

private theorem name_map_reads_total_insert {m m' : storage.Map (alloc.sync.Arc Str) U32}
    {key : alloc.sync.Arc Str} {v : U32}
    (h : storage.Map.insert
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
      PairArcStrU32.Insts.Leap_kernelStoragePageRecord m key v = Result.ok m')
    (total : MapReadsTotal m) : MapReadsTotal m' := by
  intro text
  have read := map_get_insert _ _ _ Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
    Str.Insts.Leap_kernelStorageStableHash _ (core.clone.CloneArc Str) lawfulEq_arcStr
    (B := core.borrow.BorrowArc Str)
    (f := alloc.sync.Arc.deref) (fun _ => rfl) lawfulEq_str h text
  change NameMapReads m' text = _ at read
  by_cases same : text = alloc.sync.Arc.deref key
  · exact ⟨some v, by rw [read, ite_eq_left same]⟩
  · obtain ⟨o, ho⟩ := total text
    exact ⟨o, by rw [read, ite_eq_right same]; exact ho⟩

private theorem name_map_reads_total_insert_if_absent {m m' : storage.Map (alloc.sync.Arc Str) U32}
    {key : alloc.sync.Arc Str} {v : U32} {inserted : Bool}
    (h : storage.Map.insert_if_absent
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
      PairArcStrU32.Insts.Leap_kernelStoragePageRecord m key v = Result.ok (inserted, m'))
    (total : MapReadsTotal m) : MapReadsTotal m' := by
  have fields := map_get_insert_if_absent _ _ _ Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
    Str.Insts.Leap_kernelStorageStableHash _ (core.clone.CloneArc Str) lawfulEq_arcStr
    (B := core.borrow.BorrowArc Str) (f := alloc.sync.Arc.deref) (fun _ => rfl) lawfulEq_str h
  cases inserted with
  | false => rw [(fields.2 rfl).1]; exact total
  | true =>
    intro text
    have read := (fields.1 rfl).2 text
    change NameMapReads m' text = _ at read
    by_cases same : text = alloc.sync.Arc.deref key
    · exact ⟨some v, by rw [read, ite_eq_left same]⟩
    · obtain ⟨o, ho⟩ := total text
      exact ⟨o, by rw [read, ite_eq_right same]; exact ho⟩

private theorem removed_name_total {e : env.Environment} {m m' : storage.Map (alloc.sync.Arc Str) U32}
    {back : storage.Map (alloc.sync.Arc Str) U32 → env.Environment}
    {k : alloc.sync.Arc Str} {b : Bool}
    (hm : env.Environment.name_map_mut e = Result.ok (m, back))
    (hr : storage.Map.remove
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
      PairArcStrU32.Insts.Leap_kernelStoragePageRecord m k = Result.ok (b, m'))
    (total : NameMapTotal e) : NameMapTotal (back m') := by
  obtain ⟨hm', hb⟩ := name_map_mut_eq hm
  change MapReadsTotal (back m').name_map
  rw [(hb _).1]
  intro q
  obtain ⟨o, ho⟩ := total q
  by_cases same : q = k
  · exact ⟨none, (Stateful.EnterViewProof.map_get_remove_arcStr_ok hr q none).2 (by rw [ite_eq_left same])⟩
  · exact ⟨o, (Stateful.EnterViewProof.map_get_remove_arcStr_ok hr q o).2 (by rw [ite_eq_right same, hm']; exact ho)⟩

private theorem rewind_loop_total :
    ∀ iter e out, env.Environment.rewind_package_names_loop0 iter e = Result.ok out →
      NameMapTotal e → NameMapTotal out := by
  partial_induct env.Environment.rewind_package_names_loop0
  intro loop ih iter e out h total
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact total)
    | exact ih _ _ _ h total
    | exact ih _ _ _ h (removed_name_total (by assumption) (by assumption) total)

private theorem rewind_names_total {e out : env.Environment} {len : Usize}
    (h : env.Environment.rewind_package_names e len = Result.ok out)
    (total : NameMapTotal e) : NameMapTotal out := by
  unfold env.Environment.rewind_package_names at h
  unwind h
  all_goals
    cases Result.ok_injective h
    first
    | exact total
    | (have kept := rewind_loop_total _ e _ (by assumption) total; exact kept)

private theorem record_new_name_total {ev ev' : env.Environment} {n n' : U32}
    {key : env.NameKey} {display : alloc.sync.Arc Str} {track : Bool}
    (h : env.Environment.record_new_name ev n key display track = Result.ok (n', ev')) :
    NameMapTotal ev → NameMapTotal ev' := by
  intro total
  have insertFields {e : env.Environment} {m m' : storage.Map (alloc.sync.Arc Str) U32}
      {back : storage.Map (alloc.sync.Arc Str) U32 → env.Environment}
      (hm : env.Environment.name_map_mut e = Result.ok (m, back))
      (hs : storage.Map.insert
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
        PairArcStrU32.Insts.Leap_kernelStoragePageRecord m display n = Result.ok m')
      (prior : NameMapTotal e) : NameMapTotal (back m') := by
    obtain ⟨hm', hb⟩ := name_map_mut_eq hm
    change MapReadsTotal (back m').name_map
    rw [(hb _).1]
    exact name_map_reads_total_insert hs (by rw [hm']; exact prior)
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
        exact total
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
            apply insertFields hm hs
            change MapReadsTotal (back none)
            rw [hb]
            exact total
          · cases Result.ok_injective h
            change MapReadsTotal (back none)
            rw [hb]
            exact total
        · cases hn
      | some map =>
        obtain ⟨hn, _⟩ | ⟨he, hb⟩ := arcGetMutLaw _ _ _ hArc
        · cases hn
        · cases he
          obtain ⟨⟨inserted, m⟩, hs, h⟩ := bind_eq_ok h
          have htotal := name_map_reads_total_insert_if_absent hs total
          cases inserted
          · cases Result.ok_injective h
            change MapReadsTotal (back (some m))
            rw [hb]
            exact htotal
          · obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            change MapReadsTotal (back (some m))
            rw [hb]
            exact htotal
    · simp only [↓reduceIte] at h
      obtain ⟨found, -, h⟩ := bind_eq_ok h
      cases found
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨⟨_, _⟩, hm, h⟩ := bind_eq_ok h
        obtain ⟨_, hs, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact insertFields hm hs total
      · cases Result.ok_injective h
        exact total

private theorem intern_name_in_total {ev ev' : env.Environment} {key : env.NameKey}
    {buf buf' : String} {track : Bool} {n : U32}
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf'))
    (total : NameMapTotal ev) : NameMapTotal ev' := by
  unfold env.Environment.intern_name_in at h
  unwind h
  all_goals
    cases Result.ok_injective h
    first | exact total | exact record_new_name_total (by assumption) (by exact total)

private theorem str_name_in_loop_total (part : Str)
    (back : Option env.CompactNameIntern → Option env.CompactNameIntern) :
    ∀ decls names nameMap keys nameIntern cache declsLedger namesLedger label undo written
      pre buf track compact hash mask idx tail (out : U32 × env.Environment × String),
      env.Environment.str_name_in_loop part back decls names nameMap keys nameIntern cache
        declsLedger namesLedger label undo written pre buf track compact hash mask idx tail = Result.ok out →
      MapReadsTotal nameMap → NameMapTotal out.2.1 := by
  partial_induct env.Environment.str_name_in_loop
  intro loop ih decls names nameMap keys nameIntern cache declsLedger namesLedger label undo written
    pre buf track compact hash mask idx tail out h total
  unwind h
  all_goals
    first
    | (cases Result.ok_injective h; exact total)
    | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h total
    | (cases Result.ok_injective h; exact record_new_name_total (by assumption) (by exact total))

private theorem num_name_in_loop_total
    (back : Option env.CompactNameIntern → Option env.CompactNameIntern) :
    ∀ decls names nameMap keys nameIntern cache declsLedger namesLedger label undo written
      pre num buf track compact hash mask idx tail (out : U32 × env.Environment × String),
      env.Environment.num_name_in_loop back decls names nameMap keys nameIntern cache
        declsLedger namesLedger label undo written pre num buf track compact hash mask idx tail = Result.ok out →
      MapReadsTotal nameMap → NameMapTotal out.2.1 := by
  partial_induct env.Environment.num_name_in_loop
  intro loop ih decls names nameMap keys nameIntern cache declsLedger namesLedger label undo written
    pre num buf track compact hash mask idx tail out h total
  unwind h
  all_goals
    first
    | (cases Result.ok_injective h; exact total)
    | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h total
    | (cases Result.ok_injective h; exact record_new_name_total (by assumption) (by exact total))

private theorem str_name_total {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev'))
    (total : NameMapTotal ev) : NameMapTotal ev' := by
  unfold env.Environment.str_name at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, run, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.str_name_in at run
  unwind run
  · exact intern_name_in_total run total
  · exact str_name_in_loop_total _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run total

private theorem num_name_total {ev ev' : env.Environment} {pre n : U32} {num : num_bigint.biguint.BigUint}
    (h : env.Environment.num_name ev pre num = Result.ok (n, ev'))
    (total : NameMapTotal ev) : NameMapTotal ev' := by
  unfold env.Environment.num_name at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, run, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.num_name_in at run
  unwind run
  · exact intern_name_in_total run total
  · exact num_name_in_loop_total _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run total

private theorem name_loop_total (s : Str) (bytes : Slice U8) :
    ∀ (ev : env.Environment) (n : U32) (start i : Usize)
      (out : U32 × env.Environment),
      env.Environment.name_loop s ev bytes n start i = Result.ok out →
      NameMapTotal ev → NameMapTotal out.2 := by
  partial_induct env.Environment.name_loop
  intro loop ih ev n start i out h total
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact total)
    | exact ih _ _ _ _ _ h total
    | exact ih _ _ _ _ _ h (str_name_total (by assumption) total)

private theorem name_total {ev ev' : env.Environment} {s : Str} {n : U32}
    (h : env.Environment.name ev s = Result.ok (n, ev'))
    (total : NameMapTotal ev) : NameMapTotal ev' := by
  unfold env.Environment.name at h
  unwind h
  · exact name_loop_total _ _ _ _ _ _ _ h total
  · cases Result.ok_injective h
    exact total

private theorem fresh_universe_total {ev ev' : env.Environment} {ps : Slice U32} {n : U32}
    (h : inductive.fresh_universe ev ps = Result.ok (n, ev'))
    (total : NameMapTotal ev) : NameMapTotal ev' := by
  unfold inductive.fresh_universe at h
  unwind h
  exact name_total h total

private theorem replace_prefix_total (ev : env.Environment) (old new : U32) :
    ∀ (n : U32) (out : Option U32 × env.Environment),
      env.Environment.replace_prefix ev n old new = Result.ok out →
      NameMapTotal ev → NameMapTotal out.2 := by
  partial_induct env.Environment.replace_prefix
  intro loop ih n out h total
  unwind h
  all_goals
    cases Result.ok_injective h
    first
    | exact total
    | apply ih _ _ (by assumption) total
    | exact str_name_total (by assumption) (by exact ih _ _ (by assumption) total)
    | exact num_name_total (by assumption) (by exact ih _ _ (by assumption) total)

private theorem replace_prefix_total' {ev ev' : env.Environment} {n old new : U32} {o : Option U32}
    (h : env.Environment.replace_prefix ev n old new = Result.ok (o, ev'))
    (total : NameMapTotal ev) : NameMapTotal ev' :=
  replace_prefix_total _ _ _ _ _ h total

private theorem append_after_total {ev ev' : env.Environment} {n n' : U32} {suffix : Str}
    (h : env.Environment.append_after ev n suffix = Result.ok (n', ev'))
    (total : NameMapTotal ev) : NameMapTotal ev' := by
  unfold env.Environment.append_after at h
  unwind h
  all_goals
    cases Result.ok_injective h
    first
    | exact str_name_total (by assumption) total
    | exact replace_prefix_total' (by assumption) (by exact str_name_total (by assumption) total)

private theorem auxiliary_name_loop_total (j : U32) :
    ∀ (ns : inductive.Nested) (inp : parse.Input) (out : inductive.Nested × parse.Input × U32),
      inductive.Nested.auxiliary_name_loop ns inp j = Result.ok out →
      NameMapTotal inp.env → NameMapTotal out.2.1.env := by
  partial_induct inductive.Nested.auxiliary_name_loop
  intro loop ih ns inp out h total
  unwind h
  all_goals
    have next := append_after_total (by assumption)
      (by exact replace_prefix_total' (by assumption) (by exact name_total (by assumption) total))
    first
    | (cases Result.ok_injective h; exact next)
    | exact ih _ _ _ h next

private theorem auxiliary_name_total {ns ns' : inductive.Nested} {inp inp' : parse.Input} {j : U32} {r}
    (h : inductive.Nested.auxiliary_name ns inp j = Result.ok (r, ns', inp'))
    (total : NameMapTotal inp.env) : NameMapTotal inp'.env := by
  unfold inductive.Nested.auxiliary_name at h
  unwind h
  all_goals
    cases Result.ok_injective h
    first | exact total | exact auxiliary_name_loop_total _ _ _ _ (by assumption) total

private theorem reserved_recursor_names_total {inp out : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    (h : inductive.reserved_recursor_names inp names = Result.ok (recnames, out))
    (total : NameMapTotal inp.env) : NameMapTotal out.env := by
  have loopTotal : ∀ (it : core.slice.iter.Iter U32) (entry : parse.Input) (ns : alloc.vec.Vec U32)
      (returned : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop it entry ns = Result.ok returned →
      NameMapTotal entry.env → NameMapTotal returned.2.env := by
    partial_induct inductive.reserved_recursor_names_loop
    intro loop ih it entry ns returned run prior
    unwind run
    all_goals first
      | (cases Result.ok_injective run; exact prior)
      | exact ih _ _ _ _ run (str_name_total (by assumption) prior)
  unfold inductive.reserved_recursor_names at h
  unwind h
  exact loopTotal _ inp _ _ h total

private theorem nested_recursor_names_total {ns : inductive.Nested} {inds : Slice inductive.Ind}
    {inp out : parse.Input} {recnames : Slice U32} {r}
    (h : inductive.Nested.recursor_names ns inp inds recnames = Result.ok (r, out))
    (total : NameMapTotal inp.env) : NameMapTotal out.env := by
  have loopTotal : ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind))
      (entry : parse.Input) (v1 : alloc.vec.Vec U32) (v2 : alloc.vec.Vec (U32 × U32)) (returned),
      inductive.Nested.recursor_names_loop inds it ns entry v1 v2 = Result.ok returned →
      NameMapTotal entry.env → NameMapTotal returned.2.env := by
    partial_induct inductive.Nested.recursor_names_loop
    intro loop ih it entry v1 v2 returned run prior
    unwind run
    all_goals first
      | (cases Result.ok_injective run; exact prior)
      | (cases Result.ok_injective run
         exact str_name_total (by assumption) (by exact str_name_total (by assumption) prior))
      | exact ih _ _ _ _ _ run (str_name_total (by assumption) (by exact str_name_total (by assumption) prior))
  unfold inductive.Nested.recursor_names at h
  unwind h
  exact loopTotal _ inp _ _ _ h total

private theorem env_put_name_map {ev out : env.Environment} {d : alloc.sync.Arc env.Decl}
    (h : env.Environment.put ev d = Result.ok out) :
    out.name_map = ev.name_map := by
  unfold env.Environment.put at h
  split at h
  · obtain ⟨⟨_, _⟩, hdm, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨m, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact (decls_mut_back hdm m).2.2.2.2.1
  · simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, hdm, h⟩ := bind_eq_ok h
    obtain ⟨m, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact (decls_mut_back hdm m).2.2.2.2.1

private theorem env_insert_arc_name_map {ev : env.Environment} {d : alloc.sync.Arc env.Decl} {p}
    (h : env.Environment.insert_arc ev d = Result.ok p) :
    p.2.name_map = ev.name_map := by
  unfold env.Environment.insert_arc at h
  unwind h using [env_put_name_map]
  all_goals
    cases Result.ok_injective h
    first | rfl | assumption

private theorem insert_decl_name_map {inp out : parse.Input} {d : env.Decl} {r}
    (h : parse.Input.insert_decl inp d = Result.ok (r, out)) :
    out.env.name_map = inp.env.name_map := by
  unfold parse.Input.insert_decl parse.Input.insert_decl_arc at h
  have refresh {inside after : parse.Input} {force : Bool}
      (run : parse.views.Input.refresh_context inside force = Result.ok after) :
      after.env.name_map = inside.env.name_map := by
    obtain ⟨he, _⟩ := refresh_context_progress run
    rw [he]
  unwind h using [env_insert_arc_name_map, refresh]
  all_goals
    cases Result.ok_injective h
    first | assumption | solve_by_elim [Eq.trans]

private theorem replace_name_map {inp out : parse.Input} {d : env.Decl}
    (h : inductive.replace inp d = Result.ok out) :
    out.env.name_map = inp.env.name_map := by
  unfold inductive.replace at h
  unwind h using [env_put_name_map]
  cases Result.ok_injective h
  assumption

private theorem declare_name_map {inp out : parse.Input} {ds : Slice env.Decl} {r}
    (h : inductive.declare inp ds = Result.ok (r, out)) :
    out.env.name_map = inp.env.name_map := by
  have loopKeeps : ∀ (it : core.slice.iter.Iter env.Decl) (s : parse.Input) res,
      inductive.declare_loop it s = Result.ok res → res.2.env.name_map = s.env.name_map := by
    partial_induct inductive.declare_loop
    intro loop ih it s res run
    unwind run using [insert_decl_name_map]
    all_goals first
      | (cases Result.ok_injective run; first | rfl | assumption)
      | exact (ih _ _ _ run).trans (by assumption)
  unfold inductive.declare at h
  unwind h
  exact loopKeeps _ _ _ h

/-- Any `parse.Input` projection preserved by `parse.Input.insert_decl` is preserved by `inductive.declare_constructors`. -/
theorem declare_constructors_input_field {α : Type} (f : parse.Input → α)
    (hf : ∀ {inp out : parse.Input} {d : env.Decl} {r}, parse.Input.insert_decl inp d = Result.ok (r, out) → f out = f inp)
    {inp out : parse.Input} {ctors : Slice inductive.Ctor} {np : Usize} {r}
    (h : inductive.declare_constructors inp ctors np = Result.ok (r, out)) :
    f out = f inp := by
  have loopKeeps : ∀ (iter : core.slice.iter.Iter inductive.Ctor) (s : parse.Input) res,
      inductive.declare_constructors_loop iter s np = Result.ok res → f res.2 = f s := by
    partial_induct inductive.declare_constructors_loop
    intro loop ih iter s res run
    unwind run using [hf]
    all_goals first
      | (cases Result.ok_injective run; first | rfl | assumption)
      | exact (ih _ _ _ run).trans (by assumption)
  unfold inductive.declare_constructors at h
  unwind h
  exact loopKeeps _ _ _ h

private theorem declare_constructors_name_map {inp out : parse.Input} {ctors : Slice inductive.Ctor}
    {np : Usize} {r}
    (h : inductive.declare_constructors inp ctors np = Result.ok (r, out)) :
    out.env.name_map = inp.env.name_map :=
  declare_constructors_input_field (fun s => s.env.name_map) (fun h => insert_decl_name_map h) h

private theorem install_rules_name_map {inp out : parse.Input} {checks checks' : nbe.Store}
    {ds : Slice env.Decl}
    (h : inductive.install_rules inp checks ds = Result.ok (out, checks')) :
    out.env.name_map = inp.env.name_map := by
  have loopKeeps : ∀ (iter : core.slice.iter.Iter env.Decl) (s result : parse.Input),
      inductive.install_rules_loop iter s = Result.ok result → result.env.name_map = s.env.name_map := by
    partial_induct inductive.install_rules_loop
    intro loop ih iter s result run
    unwind run using [replace_name_map]
    all_goals first
      | (cases Result.ok_injective run; rfl)
      | exact (ih _ _ _ run).trans (by assumption)
  unfold inductive.install_rules at h
  unwind h
  cases Result.ok_injective h
  exact loopKeeps _ _ _ (by assumption)

private theorem metadata_name_map {inp out : parse.Input} {inds : Slice inductive.Ind}
    {rec refl : Bool} {nested : Usize} {res : U32} {ils : Slice U32}
    (h : inductive.install_inductive_metadata inp inds rec refl nested res ils = Result.ok out) :
    out.env.name_map = inp.env.name_map := by
  have loopKeeps : ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind)
      (core.slice.iter.Iter U32)) (s result : parse.Input),
      inductive.install_inductive_metadata_loop iter s rec refl nested res = Result.ok result →
      result.env.name_map = s.env.name_map := by
    partial_induct inductive.install_inductive_metadata_loop
    intro loop ih iter s result run
    unwind run using [replace_name_map]
    all_goals first
      | (cases Result.ok_injective run; rfl)
      | exact (ih _ _ _ run).trans (by assumption)
  unfold inductive.install_inductive_metadata at h
  unwind h
  exact loopKeeps _ _ _ h

private theorem check_computation_rules_name_map {cfg : limits.Config} {inp out : parse.Input} {checks checks' : nbe.Store}
    {ds : Slice env.Decl} {r}
    (h : inductive.check_computation_rules inp cfg checks ds = Result.ok (r, out, checks')) :
    out.env.name_map = inp.env.name_map := by
  rw [check_computation_rules_frame h]

private theorem nested_new_name_map {cfg : limits.Config} {inp out : parse.Input} {checks checks' : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {r}
    (h : inductive.Nested.new inp cfg checks inds ctors = Result.ok (r, out, checks')) :
    out.env.name_map = inp.env.name_map := by
  unfold inductive.Nested.new inductive.Nested.new_inner at h
  unwind h
  all_goals (cases Result.ok_injective h; rfl)

private theorem total_of_map_eq {a b : env.Environment} (hm : b.name_map = a.name_map)
    (h : NameMapTotal a) : NameMapTotal b := by
  unfold NameMapTotal nameGet at h ⊢
  rwa [hm]

private theorem declare_inductives_name_map {inp out : parse.Input} {inds : Slice inductive.Ind}
    {recursive : Bool} {result : U32} {ils : Slice U32} {r}
    (h : inductive.declare_inductives inp inds recursive result ils = Result.ok (r, out)) :
    out.env.name_map = inp.env.name_map := by
  have loopKeeps (names : alloc.vec.Vec U32) : ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind)
      (core.slice.iter.Iter U32)) (s : parse.Input) res,
      inductive.declare_inductives_loop inds iter s recursive result names = Result.ok res →
      res.2.env.name_map = s.env.name_map := by
    partial_induct inductive.declare_inductives_loop
    intro loop ih iter s out run
    unwind run using [insert_decl_name_map]
    all_goals first
      | (cases Result.ok_injective run; first | rfl | assumption)
      | exact (ih _ _ _ run).trans (by assumption)
  unfold inductive.declare_inductives at h
  unwind h
  exact loopKeeps _ _ _ _ h

/-- Any `parse.Input` projection preserved by `parse.Input.insert_decl` is preserved by `inductive.declare_checked_inductives`. -/
theorem declare_checked_inductives_input_field {α : Type} (f : parse.Input → α)
    (hf : ∀ {inp out : parse.Input} {d : env.Decl} {r}, parse.Input.insert_decl inp d = Result.ok (r, out) → f out = f inp)
    {inp out : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {names : Slice U32} {recursive : Bool} {result : U32} {ils : Slice U32} {r}
    (h : inductive.declare_checked_inductives inp inds ctors names recursive result ils = Result.ok (r, out)) :
    f out = f inp := by
  have loopKeeps : ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind)
      (core.slice.iter.Iter U32)) (s : parse.Input) res,
      inductive.declare_checked_inductives_loop inds ctors names iter s recursive result = Result.ok res →
      f (litOut res) = f s := by
    partial_induct inductive.declare_checked_inductives_loop
    intro loop ih iter s res run
    unwind run using [hf]
    all_goals first
      | (cases Result.ok_injective run; first | rfl | assumption)
      | exact (ih _ _ _ run).trans (by assumption)
  unfold inductive.declare_checked_inductives at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; rfl)
    | (cases Result.ok_injective h
       have frame := loopKeeps _ _ _ (by assumption)
       exact frame)

private theorem declare_checked_inductives_name_map {inp out : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {names : Slice U32} {recursive : Bool} {result : U32} {ils : Slice U32} {r}
    (h : inductive.declare_checked_inductives inp inds ctors names recursive result ils = Result.ok (r, out)) :
    out.env.name_map = inp.env.name_map :=
  declare_checked_inductives_input_field (fun s => s.env.name_map) (fun h => insert_decl_name_map h) h

start_proof generate_inner_total_parts {cfg : limits.Config} {inp out : parse.Input} {checks checksOut : nbe.Store}
    {inds ctors names r}
    (h : inductive.generate_inner inp cfg checks inds ctors names = Result.ok (r, out, checksOut))
    (total : NameMapTotal inp.env) : NameMapTotal out.env := by
  unfold inductive.generate_inner at h
  iterate 6 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨result, _, _⟩, -, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  cases result
  case Err => cases Result.ok_injective h; exact total
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r1, inp1⟩, call1, h⟩ := bind_eq_ok h
  have total1 := total_of_map_eq (declare_checked_inductives_name_map call1) total
  cases r1
  case Err => cases Result.ok_injective h; exact total1
  iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h

resume_proof generate_inner_total_parts := by
  obtain ⟨⟨checked, _⟩, -, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  cases checked
  case Err => cases Result.ok_injective h; exact total1
  iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨onlyProp, _⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  cases onlyProp
  case Err => cases Result.ok_injective h; exact total1
  obtain ⟨⟨r2, inp2⟩, call2, h⟩ := bind_eq_ok h
  have total2 := total_of_map_eq (declare_constructors_name_map call2) total1

  revert h total2

resume_proof generate_inner_total_parts := by
  cases r2
  case Err => cases Result.ok_injective h; exact total2
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨inp3, _, _⟩, branch, h⟩ := bind_eq_ok h
  have total3 : NameMapTotal inp3.env := by
    split at branch
    · cases Result.ok_injective branch; exact total2
    · obtain ⟨⟨_, _⟩, fresh, branch⟩ := bind_eq_ok branch
      obtain ⟨_, -, branch⟩ := bind_eq_ok branch
      obtain ⟨⟨_, _⟩, -, branch⟩ := bind_eq_ok branch
      cases Result.ok_injective branch
      exact fresh_universe_total fresh total2
  iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h

  revert h total3

resume_proof generate_inner_total_parts := by
  obtain ⟨⟨generated, _⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  cases generated
  case Err => cases Result.ok_injective h; exact total3
  iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨dependencies, -, h⟩ := bind_eq_ok h
  cases dependencies
  case Err => cases Result.ok_injective h; exact total3
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r4, inp4⟩, call4, h⟩ := bind_eq_ok h
  have total4 := total_of_map_eq (declare_name_map call4) total3

  revert h total4

finish_proof generate_inner_total_parts := by
  cases r4
  case Err => cases Result.ok_injective h; exact total4
  obtain ⟨⟨r5, inp5, _⟩, call5, h⟩ := bind_eq_ok h
  have total5 := total_of_map_eq (check_computation_rules_name_map call5) total4
  cases r5
  case Err => cases Result.ok_injective h; exact total5
  obtain ⟨⟨_, _⟩, install, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact total_of_map_eq (install_rules_name_map install) total5

private theorem generate_inner_total {cfg : limits.Config} {inp out : parse.Input} {checks checksOut : nbe.Store}
    {inds ctors names r}
    (h : inductive.generate_inner inp cfg checks inds ctors names = Result.ok (r, out, checksOut))
    (total : NameMapTotal inp.env) : NameMapTotal out.env :=
  generate_inner_total_parts h total

private theorem generate_total {cfg : limits.Config} {inp out : parse.Input} {checks checksOut : nbe.Store}
    {inds ctors names r}
    (h : inductive.generate inp cfg checks inds ctors names = Result.ok (r, out, checksOut))
    (total : NameMapTotal inp.env) : NameMapTotal out.env := by
  unfold inductive.generate at h
  obtain ⟨⟨_, _, _⟩, inner, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact generate_inner_total inner total

private theorem nested_instantiate_params_name_map {ns : inductive.Nested} {inp out : parse.Input}
    {e : U32} {params : Slice U32} {r}
    (h : inductive.Nested.instantiate_params ns inp e params = Result.ok (r, out)) :
    out.env.name_map = inp.env.name_map := by
  have loopKeeps : ∀ (iter : core.slice.iter.Iter U32) (s : parse.Input) (e0 : U32) res,
      inductive.Nested.instantiate_params_loop iter s e0 = Result.ok res → res.2.env.name_map = s.env.name_map := by
    partial_induct inductive.Nested.instantiate_params_loop
    intro loop ih iter s e0 res run
    unwind run
    all_goals first
      | (cases Result.ok_injective run; rfl)
      | (have next := ih _ _ _ _ run; exact next)
  unfold inductive.Nested.instantiate_params at h
  unwind h
  exact loopKeeps _ _ _ _ h

private theorem nested_bind_name_map {ns : inductive.Nested} {inp out : parse.Input}
    {e r : U32} {lam : Bool}
    (h : inductive.Nested.bind ns inp e lam = Result.ok (r, out)) :
    out.env.name_map = inp.env.name_map := by
  unfold inductive.Nested.bind at h
  unwind h
  cases Result.ok_injective h
  rfl

private structure NameMapKeeps (a b : env.Environment) : Prop where
  total : NameMapTotal a → NameMapTotal b

open Lean Elab Tactic Meta in
local elab "name_map_frames" : tactic => withMainContext do
  for decl in ← getLCtx do
    if decl.type.getAppFn.isConstOf ``NameMapKeeps then
      let proof ← mkAppM ``NameMapKeeps.total #[decl.toExpr]
      let proofType ← inferType proof
      liftMetaTactic1 fun goal => do
        let this ← mkFreshUserName `nameMapTotal
        let (_, next) ← (← goal.assert this proofType proof).intro1P
        pure next

open Lean Elab Tactic Meta in
local elab "induction_frames" fn:ident ih:ident : tactic => withMainContext do
  let fnDecl ← getLocalDeclFromUserName fn.getId
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.getAppFn == fnDecl.toExpr && rhs.isAppOf ``Aeneas.Std.Result.ok then
      let args := Array.replicate (lhs.getAppNumArgs + 1) (← `(term| _))
      let call ← Term.exprToSyntax decl.toExpr
      evalTactic (← `(tactic| have := $ih $args* $call))

open Lean Elab Tactic Meta in
local elab "subst_pairs" : tactic => liftMetaTactic1 fun goal => do
  let rec go : Nat → MVarId → MetaM MVarId
    | 0, goal => pure goal
    | fuel + 1, goal => goal.withContext do
      for decl in ← getLCtx do
        let some (_, lhs, rhs) := decl.type.eq? | continue
        if lhs.isFVar && rhs.isAppOf ``Prod.mk then
          if let some (_, next) ← substCore? goal decl.fvarId then
            return ← go fuel next
      pure goal
  go (← goal.withContext (return (← getLCtx).numIndices)) goal

open Lean Elab Tactic Meta in
local elab "failed_step" : tactic => withMainContext do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.getAppFn.isConstOf ``Result.fail && rhs.isAppOf ``Result.ok then
      let failure ← Term.exprToSyntax decl.toExpr
      evalTactic (← `(tactic| exact False.elim (vis_not_ok $failure)))
      return
  throwError "expected a failed call with a successful result"

open Lean Elab Tactic Meta in
local elab "chain_name_map_eq" : tactic => liftMetaTactic1 fun goal => goal.withContext do
  let some (mapType, out, start) := (← whnfR (← goal.getType)).eq? |
    throwError "expected equality of name maps"
  let mut frames : Array (Expr × Expr × Expr) := #[]
  for decl in ← getLCtx do
    let some (ty, lhs, rhs) := (← whnfR decl.type).eq? | continue
    if ← withReducible (isDefEq ty mapType) then
      frames := frames.push (lhs, rhs, decl.toExpr)
  let rec prove (frames : Array (Expr × Expr × Expr)) (fuel : Nat) (out : Expr) :
      MetaM (Option Expr) := do
    if ← withReducible (isDefEq out start) then
      return some (← mkEqRefl out)
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      for (lhs, rhs, frame) in frames do
        if ← withReducible (isDefEq out lhs) then
          if let some tail ← prove frames fuel rhs then
            return some (← mkEqTrans frame tail)
      return none
  let some h ← prove frames frames.size out | throwError "could not chain name-map equalities"
  goal.assign h
  pure none

private theorem NameMapKeeps.of_eq {a b : env.Environment} (hm : b.name_map = a.name_map) :
    NameMapKeeps a b := ⟨total_of_map_eq hm⟩

private theorem replace_prefix_name_map_keeps {ev ev' : env.Environment} {n old new : U32} {o : Option U32}
    (h : env.Environment.replace_prefix ev n old new = Result.ok (o, ev')) : NameMapKeeps ev ev' :=
  ⟨replace_prefix_total' h⟩

private theorem aux_name_map_keeps {ns ns' : inductive.Nested} {inp inp' : parse.Input} {j : U32} {r}
    (h : inductive.Nested.auxiliary_name ns inp j = Result.ok (r, ns', inp')) :
    NameMapKeeps inp.env inp'.env := ⟨auxiliary_name_total h⟩

private theorem instantiate_params_name_map_keeps {ns : inductive.Nested} {inp out : parse.Input}
    {e : U32} {params : Slice U32} {r}
    (h : inductive.Nested.instantiate_params ns inp e params = Result.ok (r, out)) :
    NameMapKeeps inp.env out.env := .of_eq (nested_instantiate_params_name_map h)

private theorem nested_bind_name_map_keeps {ns : inductive.Nested} {inp out : parse.Input}
    {e r : U32} {lam : Bool}
    (h : inductive.Nested.bind ns inp e lam = Result.ok (r, out)) :
    NameMapKeeps inp.env out.env := .of_eq (nested_bind_name_map h)

private theorem add_auxiliary_ctor_name_map_keeps {self : inductive.Nested} {inp : parse.Input}
    {j aux : U32} {idx : Usize} {cn : U32} {us params : Slice U32} {out}
    (h : inductive.Nested.add_auxiliary_ctor self inp j aux idx cn us params = Result.ok out) :
    NameMapKeeps inp.env out.2.2.env := by
  constructor
  intro total
  unfold inductive.Nested.add_auxiliary_ctor at h
  unwind h using [replace_prefix_name_map_keeps, instantiate_params_name_map_keeps, nested_bind_name_map_keeps]
  all_goals
    cases Result.ok_injective h
    clear_steps
    name_map_frames
    solve_by_elim (intro := false) (maxDepth := 5)

private abbrev auxOutput
    (out : Sum (inductive.Nested × parse.Input × alloc.vec.Vec U32)
      (core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)) : parse.Input :=
  match out with
  | .inl p => p.2.1
  | .inr p => p.2.2

private theorem add_auxiliary_loop_name_map (us params : Slice U32) (j aux : U32) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32))
      (ns : inductive.Nested) (inp : parse.Input) (auxctors : alloc.vec.Vec U32) out,
      inductive.Nested.add_auxiliary_loop us params iter ns inp j aux auxctors = Result.ok out →
      NameMapTotal inp.env → NameMapTotal (auxOutput out).env := by
  partial_induct inductive.Nested.add_auxiliary_loop
  intro loop ih iter ns inp auxctors out h total
  unwind h using [add_auxiliary_ctor_name_map_keeps]
  all_goals first
    | (cases Result.ok_injective h; clear_steps; name_map_frames; solve_by_elim (intro := false))
    | (have next := ih _ _ _ _ _ h; clear_steps; name_map_frames; apply next; solve_by_elim (intro := false))

private theorem add_auxiliary_loop_name_map_keeps {us params : Slice U32} {j aux : U32}
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)}
    {ns : inductive.Nested} {inp : parse.Input} {auxctors : alloc.vec.Vec U32} {out}
    (h : inductive.Nested.add_auxiliary_loop us params iter ns inp j aux auxctors = Result.ok out) :
    NameMapKeeps inp.env (auxOutput out).env :=
  ⟨add_auxiliary_loop_name_map _ _ _ _ _ _ _ _ _ h⟩

private theorem add_auxiliary_name_map_keeps {ns : inductive.Nested} {inp : parse.Input}
    {j : U32} {us params : Slice U32} {out}
    (h : inductive.Nested.add_auxiliary ns inp j us params = Result.ok out) :
    NameMapKeeps inp.env out.2.2.env := by
  constructor
  intro total
  unfold inductive.Nested.add_auxiliary at h
  unwind h using [aux_name_map_keeps, instantiate_params_name_map_keeps, nested_bind_name_map_keeps,
    add_auxiliary_loop_name_map_keeps]
  all_goals
    cases Result.ok_injective h
    clear_steps
    subst_pairs
    name_map_frames
    solve_by_elim (intro := false) (maxDepth := 7)
private theorem replace_uncached_loop_total (e f n : U32) (empty : Bool) (np : Usize) (f1 n1 : U32)
    (empty1 : Bool) (np1 : Usize) (args : small_args.Arguments) (d : alloc.sync.Arc env.Decl)
    (all : alloc.vec.Vec U32) (i : U32) (v : alloc.vec.Vec U32) (i1 : U32) (i2 i3 : Usize) (v1 : alloc.vec.Vec U32)
    (b b1 : Bool) (i4 : Usize) (i5 i6 : U32) (b2 b3 : Bool) (o : Option (alloc.sync.Arc env.Identity))
    (us : smallvec.SmallVec (Array U32 4#usize) U32) (nested : U32) :
    ∀ (self : inductive.Nested) (input : parse.Input) (result : Option U32) («at» : Usize)
      (out : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input),
      inductive.Nested.replace_uncached_loop self input e f n empty np f1 n1 empty1 np1 args d all i v i1 i2 i3 v1
        b b1 i4 i5 i6 b2 b3 o us nested result «at» = Result.ok out →
      NameMapTotal input.env → NameMapTotal out.2.2.env := by
  partial_induct inductive.Nested.replace_uncached_loop
  intro loop ih self input result atIndex out run total
  unwind run using [add_auxiliary_name_map_keeps]
  all_goals first
    | (cases Result.ok_injective run; clear_steps; name_map_frames; solve_by_elim (intro := false))
    | (have next := ih _ _ _ _ _ run; clear_steps; name_map_frames; apply next; solve_by_elim (intro := false))

private theorem replace_uncached_loop_total' {self : inductive.Nested} {input : parse.Input}
    {e f n : U32} {empty : Bool} {np : Usize} {f1 n1 : U32} {empty1 : Bool} {np1 : Usize}
    {args : small_args.Arguments} {d : alloc.sync.Arc env.Decl} {all : alloc.vec.Vec U32} {i : U32}
    {v : alloc.vec.Vec U32} {i1 : U32} {i2 i3 : Usize} {v1 : alloc.vec.Vec U32} {b b1 : Bool} {i4 : Usize}
    {i5 i6 : U32} {b2 b3 : Bool} {o : Option (alloc.sync.Arc env.Identity)}
    {us : smallvec.SmallVec (Array U32 4#usize) U32} {nested : U32} {result : Option U32} {«at» : Usize}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input}
    (h : inductive.Nested.replace_uncached_loop self input e f n empty np f1 n1 empty1 np1 args d all i v i1 i2 i3 v1
        b b1 i4 i5 i6 b2 b3 o us nested result «at» = Result.ok out) :
    NameMapKeeps input.env out.2.2.env :=
  ⟨replace_uncached_loop_total _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h⟩


private abbrev NestedReplaceResult :=
  core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input

private def NestedReplaceTotal
    (f : inductive.Nested → parse.Input → U32 → Result NestedReplaceResult) : Prop :=
  ∀ ns inp e out, f ns inp e = Result.ok out → NameMapTotal inp.env → NameMapTotal out.2.2.env

private theorem nested_replace_name_map_keeps {ns : inductive.Nested} {inp : parse.Input}
    {e : U32} {out} (h : inductive.Nested.replace ns inp e = Result.ok out) :
    NameMapKeeps inp.env out.2.2.env := by
  have preserve : NestedReplaceTotal inductive.Nested.replace := by
    refine inductive.Nested.replace.fixpoint_induct NestedReplaceTotal NestedReplaceTotal
      (by unfold NestedReplaceTotal; admissible_call_eq_ok)
      (by unfold NestedReplaceTotal; admissible_call_eq_ok) ?_ ?_
    · intro uncached ihUncached ns inp e out run total
      obtain ⟨o, -, run⟩ := bind_eq_ok run
      cases o with
      | some _ => cases Result.ok_injective run; exact total
      | none =>
        obtain ⟨⟨r, s1, inp1⟩, h1, run⟩ := bind_eq_ok run
        have t1 := ihUncached _ _ _ _ h1 total
        cases r with
        | Err _ => cases Result.ok_injective run; exact t1
        | Ok _ =>
          obtain ⟨⟨_, _⟩, -, run⟩ := bind_eq_ok run
          cases Result.ok_injective run; exact t1
    · intro replace ihReplace ns inp e out run total
      obtain ⟨o, -, run⟩ := bind_eq_ok run
      cases o with
      | none =>
        obtain ⟨_, -, run⟩ := bind_eq_ok run
        obtain ⟨nv, -, run⟩ := bind_eq_ok run
        cases nv with
        | App a b | Lam a b | Pi a b =>
          obtain ⟨⟨r, s1, inp1⟩, h1, run⟩ := bind_eq_ok run
          have t1 := ihReplace _ _ _ _ h1 total
          cases r with
          | Err _ => cases Result.ok_injective run; exact t1
          | Ok _ =>
            obtain ⟨⟨r1, s2, inp2⟩, h2, run⟩ := bind_eq_ok run
            have t2 := ihReplace _ _ _ _ h2 t1
            cases r1 with
            | Err _ => cases Result.ok_injective run; exact t2
            | Ok _ =>
              obtain ⟨⟨_, _⟩, -, run⟩ := bind_eq_ok run
              cases Result.ok_injective run; exact t2
        | Let a b c =>
          obtain ⟨⟨r, s1, inp1⟩, h1, run⟩ := bind_eq_ok run
          have t1 := ihReplace _ _ _ _ h1 total
          cases r with
          | Err _ => cases Result.ok_injective run; exact t1
          | Ok _ =>
            obtain ⟨⟨r1, s2, inp2⟩, h2, run⟩ := bind_eq_ok run
            have t2 := ihReplace _ _ _ _ h2 t1
            cases r1 with
            | Err _ => cases Result.ok_injective run; exact t2
            | Ok _ =>
              obtain ⟨⟨r2, s3, inp3⟩, h3, run⟩ := bind_eq_ok run
              have t3 := ihReplace _ _ _ _ h3 t2
              cases r2 with
              | Err _ => cases Result.ok_injective run; exact t3
              | Ok _ =>
                obtain ⟨⟨_, _⟩, -, run⟩ := bind_eq_ok run
                cases Result.ok_injective run; exact t3
        | Proj _ _ a =>
          obtain ⟨⟨r, s1, inp1⟩, h1, run⟩ := bind_eq_ok run
          have t1 := ihReplace _ _ _ _ h1 total
          cases r with
          | Err _ => cases Result.ok_injective run; exact t1
          | Ok _ =>
            obtain ⟨⟨_, _⟩, -, run⟩ := bind_eq_ok run
            cases Result.ok_injective run; exact t1
        | _ =>
          obtain ⟨_, -, run⟩ := bind_eq_ok run
          obtain ⟨_, -, run⟩ := bind_eq_ok run
          obtain ⟨⟨_, _⟩, -, run⟩ := bind_eq_ok run
          cases Result.ok_injective run; exact total
      | some t =>
        obtain ⟨f, n, empty, d, np, args⟩ := t
        simp only [Aeneas.Std.uncurry_apply_pair] at run
        obtain ⟨_, -, run⟩ := bind_eq_ok run
        obtain ⟨d2, -, run⟩ := bind_eq_ok run
        rcases d2 with ⟨_, _, _, kind, _, _, _⟩
        cases kind with
        | Inductive _ _ _ _ _ _ _ _ _ =>
          obtain ⟨_, -, run⟩ := bind_eq_ok run
          obtain ⟨_, -, run⟩ := bind_eq_ok run
          obtain ⟨_, -, run⟩ := bind_eq_ok run
          obtain ⟨⟨b2, _⟩, -, run⟩ := bind_eq_ok run
          cases b2 with
          | true =>
            obtain ⟨_, -, run⟩ := bind_eq_ok run
            obtain ⟨_, -, run⟩ := bind_eq_ok run
            obtain ⟨_, -, run⟩ := bind_eq_ok run
            obtain ⟨_, -, run⟩ := bind_eq_ok run
            obtain ⟨_, -, run⟩ := bind_eq_ok run
            obtain ⟨_, -, run⟩ := bind_eq_ok run
            obtain ⟨_, -, run⟩ := bind_eq_ok run
            obtain ⟨_, -, run⟩ := bind_eq_ok run
            cases Result.ok_injective run; exact total
          | false =>
            obtain ⟨_, -, run⟩ := bind_eq_ok run
            obtain ⟨_, -, run⟩ := bind_eq_ok run
            obtain ⟨_, -, run⟩ := bind_eq_ok run
            obtain ⟨⟨_, _⟩, -, run⟩ := bind_eq_ok run
            obtain ⟨_, -, run⟩ := bind_eq_ok run
            obtain ⟨⟨o1, _⟩, -, run⟩ := bind_eq_ok run
            cases o1 with
            | none =>
              obtain ⟨_, -, run⟩ := bind_eq_ok run
              exact (replace_uncached_loop_total' run).total total
            | some _ =>
              obtain ⟨⟨_, _⟩, -, run⟩ := bind_eq_ok run
              obtain ⟨⟨_, _⟩, -, run⟩ := bind_eq_ok run
              obtain ⟨_, -, run⟩ := bind_eq_ok run
              obtain ⟨_, -, run⟩ := bind_eq_ok run
              obtain ⟨⟨_, _⟩, -, run⟩ := bind_eq_ok run
              cases Result.ok_injective run; exact total
        | _ => exact False.elim (vis_not_ok run)
  exact ⟨preserve _ _ _ _ h⟩

private theorem nested_replace_ctors_total {ns ns' : inductive.Nested} {inp out : parse.Input} {r}
    (h : inductive.Nested.replace_ctors ns inp = Result.ok (r, ns', out))
    (total : NameMapTotal inp.env) : NameMapTotal out.env := by
  have loopTotal : ∀ (ns : inductive.Nested) (inp : parse.Input) (idx : Usize) out,
      inductive.Nested.replace_ctors_loop ns inp idx = Result.ok out →
      NameMapTotal inp.env → NameMapTotal out.2.2.env := by
    partial_induct inductive.Nested.replace_ctors_loop
    intro loop ih ns inp idx out h total
    dsimp only at h
    split at h
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact total
      · obtain ⟨⟨r1, inp1⟩, hinst, h⟩ := bind_eq_ok h
        have t1 := (instantiate_params_name_map_keeps hinst).total total
        cases r1 with
        | Err _ => cases Result.ok_injective h; exact t1
        | Ok _ =>
          obtain ⟨⟨r2, s1, inp2⟩, hrep, h⟩ := bind_eq_ok h
          have t2 := (nested_replace_name_map_keeps hrep).total t1
          cases r2 with
          | Err _ => cases Result.ok_injective h; exact t2
          | Ok _ =>
            obtain ⟨⟨_, inp3⟩, hbind, h⟩ := bind_eq_ok h
            have t3 := (nested_bind_name_map_keeps hbind).total t2
            obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
            obtain ⟨_, -, h⟩ := bind_eq_ok h
            exact ih _ _ _ _ h t3
    · cases Result.ok_injective h; exact total
  exact loopTotal _ _ _ _ h total
private theorem check_dependency_env {inp out : parse.Input} {root : U32} {r}
    (h : parse.Input.check_dependencies inp root = Result.ok (r, out)) : out.env = inp.env :=
  (check_dependencies_frame h).1

private theorem validate_rules_env {n0 : U32} {iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global}
    {n1 : U32} {decl : alloc.sync.Arc env.Decl} {i i1 i2 i3 : Usize} {rules : alloc.vec.Vec env.Rule} {b : Bool}
    {i4 i5 : U32} {v : alloc.vec.Vec U32} {i6 : U32} {b1 b2 : Bool} {o : Option (alloc.sync.Arc env.Identity)} :
    ∀ (iter : core.slice.iter.Iter env.Rule) (inp : parse.Input) out,
      inductive.validate_all_loop0_loop0 iter inp n0 iter1 n1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o = Result.ok out →
      (litOut out).env = inp.env := by
  partial_induct inductive.validate_all_loop0_loop0
  intro loop ih iter inp out h
  unwind h using [check_dependency_env]
  all_goals first
    | (cases Result.ok_injective h; first | rfl | assumption)
    | (have same := ih _ _ _ h; exact same.trans ‹_›)

private theorem validate_rules_env' {n0 : U32}
    {iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global}
    {n1 : U32} {decl : alloc.sync.Arc env.Decl} {i i1 i2 i3 : Usize} {rules : alloc.vec.Vec env.Rule} {b : Bool}
    {i4 i5 : U32} {v : alloc.vec.Vec U32} {i6 : U32} {b1 b2 : Bool} {o : Option (alloc.sync.Arc env.Identity)}
    {iter : core.slice.iter.Iter env.Rule} {inp : parse.Input} {out}
    (h : inductive.validate_all_loop0_loop0 iter inp n0 iter1 n1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o = Result.ok out) :
    (litOut out).env = inp.env :=
  validate_rules_env _ _ _ h

private theorem validate_loop_env :
    ∀ iter inp out, inductive.validate_all_loop0 iter inp = Result.ok out → out.2.env = inp.env := by
  partial_induct inductive.validate_all_loop0
  intro loop ih iter inp out h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; rfl
  | some _ =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨r, -, h⟩ := bind_eq_ok h
    cases r with
    | Err _ =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; rfl
    | Ok _ =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨r1, input1⟩, hdep, h⟩ := bind_eq_ok h
      have h1 := check_dependency_env hdep
      cases r1 with
      | Err _ => cases Result.ok_injective h; exact h1
      | Ok _ =>
        obtain ⟨d1, -, h⟩ := bind_eq_ok h
        obtain ⟨s, hs, h⟩ := bind_eq_ok h
        have hsEnv : match s with
            | .inl p => p.1.env = input1.env
            | .inr p => p.2.env = input1.env := by
          rcases d1 with ⟨_, _, _, kind, _, _, _⟩
          cases kind with
          | Recursor _ _ _ _ _ _ _ =>
            obtain ⟨_, -, hs⟩ := bind_eq_ok hs
            obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
            have hr := validate_rules_env' hs1
            cases s1 <;> (cases Result.ok_injective hs; exact hr)
          | _ => cases Result.ok_injective hs; rfl
        cases s with
        | inr p => cases Result.ok_injective h; exact hsEnv.trans h1
        | inl p =>
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨⟨r2, _⟩, -, h⟩ := bind_eq_ok h
          cases r2 with
          | Ok _ => exact (ih _ _ _ h).trans (hsEnv.trans h1)
          | Err _ => cases Result.ok_injective h; exact hsEnv.trans h1

private theorem validate_env {a b : parse.Input}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.validate_all a used = Result.ok (r, b)) : b.env = a.env := by
  unfold inductive.validate_all
    std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter at h
  simp only [bind_ok] at h
  exact validate_loop_env _ _ _ h


private theorem nested_new_template_name_map {cfg : limits.Config} {inp out : parse.Input} {checks checks' : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {skip : alloc.vec.Vec U32} {r}
    (h : inductive.Nested.new_template inp cfg checks inds ctors skip = Result.ok (r, out, checks')) :
    out.env.name_map = inp.env.name_map := by
  unfold inductive.Nested.new_template inductive.Nested.new_inner at h
  unwind h
  all_goals (cases Result.ok_injective h; rfl)

private theorem template_name_map_keeps {cfg : limits.Config} {inp out : parse.Input} {checks checks' : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {skip : alloc.vec.Vec U32} {r}
    (h : inductive.Nested.new_template inp cfg checks inds ctors skip = Result.ok (r, out, checks')) :
    NameMapKeeps inp.env out.env := .of_eq (nested_new_template_name_map h)

private theorem replace_ctors_name_map_keeps {ns ns' : inductive.Nested} {inp out : parse.Input} {r}
    (h : inductive.Nested.replace_ctors ns inp = Result.ok (r, ns', out)) :
    NameMapKeeps inp.env out.env := ⟨nested_replace_ctors_total h⟩

private abbrev Family :=
  alloc.vec.Vec (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor)

private abbrev TargetMap :=
  std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private abbrev FamilyResult := core.result.Result Family (error_ast.Error error.Diagnostic)

private abbrev familyOut (p : Sum (Family × parse.Input × TargetMap)
    (FamilyResult × parse.Input × TargetMap)) : parse.Input :=
  match p with
  | .inl p => p.2.1
  | .inr p => p.2.1

private theorem zero_rank_collect_name_map (kAll gAux us args : Slice U32) (div : Bool) (np : Usize)
    (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) (checks : nbe.Store)
    (ns' : inductive.Nested) :
    ∀ iter ns inp target found out,
      inductive.Nested.zero_rank_nested_family_loop0_loop0 kAll gAux us args iter ns inp div np target
        inds ctors checks ns' found = Result.ok out → (familyOut out).env.name_map = inp.env.name_map := by
  partial_induct inductive.Nested.zero_rank_nested_family_loop0_loop0
  intro loop ih iter ns inp target found out run
  unwind run using [nested_bind_name_map, nested_instantiate_params_name_map]
  all_goals first
    | (cases Result.ok_injective run; clear_steps; first | rfl | solve_by_elim [Eq.trans])
    | (have next := ih _ _ _ _ _ _ run; clear_steps; solve_by_elim [Eq.trans])

private theorem zero_rank_collect_name_map_keeps {kAll gAux us args : Slice U32} {div : Bool} {np : Usize}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {checks : nbe.Store}
    {ns' : inductive.Nested} {iter ns inp target found out}
    (h : inductive.Nested.zero_rank_nested_family_loop0_loop0 kAll gAux us args iter ns inp div np target
      inds ctors checks ns' found = Result.ok out) :
    NameMapKeeps inp.env (familyOut out).env :=
  .of_eq (zero_rank_collect_name_map _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h)

private abbrev familyIndexOut (p : Sum (parse.Input × alloc.vec.Vec inductive.Ind × alloc.vec.Vec inductive.Ctor)
    (FamilyResult × parse.Input)) : parse.Input :=
  match p with
  | .inl p => p.1
  | .inr p => p.2

private theorem zero_rank_index_name_map (kAll : Slice U32)
    (ns : inductive.Nested) (div : Bool) (np : Usize) (target : TargetMap) (j : U32) (remaining : core.slice.iter.Iter U32)
    (j1 i1 : U32) (v : alloc.vec.Vec U32) (i2 : U32) (params indices : Usize)
    (ctors : alloc.vec.Vec U32) (b b1 : Bool) (i3 : Usize) (v1 : alloc.vec.Vec U32) (i4 i5 : U32)
    (b2 b3 : Bool) (ident : Option (alloc.sync.Arc env.Identity)) (params1 indices1 : Usize)
    (cs : alloc.vec.Vec U32) :
    ∀ (other : core.ops.range.Range Usize) (inp : parse.Input) (families : alloc.vec.Vec inductive.Ind) (ctors' : alloc.vec.Vec inductive.Ctor) out,
      inductive.Nested.zero_rank_nested_family_loop0_loop1 kAll other ns inp div np target families ctors' j
        remaining j1 i1 v i2 params indices ctors b b1 i3 v1 i4 i5 b2 b3 ident params1 indices1 cs = Result.ok out →
      (familyIndexOut out).env.name_map = inp.env.name_map := by
  partial_induct inductive.Nested.zero_rank_nested_family_loop0_loop1
  intro loop ih other inp families ctors' out h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; rfl)
    | (have next := ih _ _ _ _ _ h; exact next)

private theorem zero_rank_index_name_map_keeps {kAll other ns inp div np target families ctors' j remaining j1 i1
    v i2 params indices ctors b b1 i3 v1 i4 i5 b2 b3 ident params1 indices1 cs out}
    (h : inductive.Nested.zero_rank_nested_family_loop0_loop1 kAll other ns inp div np target families ctors' j
        remaining j1 i1 v i2 params indices ctors b b1 i3 v1 i4 i5 b2 b3 ident params1 indices1 cs = Result.ok out) :
    NameMapKeeps inp.env (familyIndexOut out).env := by
  apply NameMapKeeps.of_eq
  exact zero_rank_index_name_map _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

private theorem zero_rank_family_total {ns : inductive.Nested} {inp out : parse.Input} {div divOut : Bool} {np : Usize}
    {kAll gAux us args : Slice U32} {target target' : TargetMap} {r}
    (h : inductive.Nested.zero_rank_nested_family ns inp div np kAll gAux us args target = Result.ok (r, out, divOut, target')) :
    NameMapKeeps inp.env out.env := by
  have preserve (target : TargetMap) : ∀ iter inp (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) out,
      inductive.Nested.zero_rank_nested_family_loop0 kAll gAux us args iter ns inp div np target inds ctors = Result.ok out →
      NameMapTotal inp.env → NameMapTotal out.2.1.env := by
    partial_induct inductive.Nested.zero_rank_nested_family_loop0
    intro loop ih iter inp inds ctors out run total
    unwind run using [template_name_map_keeps, replace_ctors_name_map_keeps, zero_rank_collect_name_map_keeps,
      zero_rank_index_name_map_keeps]
    all_goals first
      | (cases Result.ok_injective run
         clear_steps
         subst_pairs
         name_map_frames
         solve_by_elim (intro := false) (maxDepth := 8))
      | (have next := ih _ _ _ _ _ run
         clear_steps
         subst_pairs
         apply next
         name_map_frames
         solve_by_elim (intro := false) (maxDepth := 8))
  unfold inductive.Nested.zero_rank_nested_family at h
  unwind h
  exact ⟨preserve _ _ _ _ _ _ h⟩

private theorem zero_rank_inner_name_map_keeps {ns : inductive.Nested} {inp out : parse.Input} {div divOut : Bool} {r}
    (h : inductive.Nested.check_zero_rank_inner ns inp div = Result.ok (r, out, divOut)) :
    NameMapKeeps inp.env out.env := by
  have preserve (ngroups : Usize) (groupOf : std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global) :
    ∀ iter inp flag edges out,
      inductive.Nested.check_zero_rank_inner_loop1 iter ns inp flag ngroups groupOf edges = Result.ok out →
      NameMapTotal inp.env → NameMapTotal out.2.1.env := by
    partial_induct inductive.Nested.check_zero_rank_inner_loop1
    intro loop ih iter inp flag edges out h total
    unwind h using [zero_rank_family_total]
    all_goals first
      | (cases Result.ok_injective h; clear_steps; name_map_frames; solve_by_elim (intro := false))
      | (have next := ih _ _ _ _ _ h; clear_steps; apply next; name_map_frames; solve_by_elim (intro := false))
  unfold inductive.Nested.check_zero_rank_inner at h
  unwind h
  exact ⟨preserve _ _ _ _ _ _ _ h⟩

private theorem zero_rank_total {ns : inductive.Nested} {inp out : parse.Input} {div divOut : Bool} {result : U32} {r}
    (h : inductive.Nested.check_zero_rank ns inp result div = Result.ok (r, out, divOut))
    (total : NameMapTotal inp.env) : NameMapTotal out.env := by
  have findContainer : ∀ (ns : inductive.Nested) inp (g : Usize) out,
      inductive.Nested.check_zero_rank_loop ns inp result div g = Result.ok out → out.2.1.env = inp.env := by
    partial_induct inductive.Nested.check_zero_rank_loop
    intro loop ih ns inp g out h
    unwind h
    all_goals first | (cases Result.ok_injective h; rfl) | exact ih _ _ _ _ h
  unfold inductive.Nested.check_zero_rank at h
  have findContainer' {ns : inductive.Nested} {inp : parse.Input} {g : Usize} {out}
      (h : inductive.Nested.check_zero_rank_loop ns inp result div g = Result.ok out) :
      NameMapKeeps inp.env out.2.1.env := .of_eq (congrArg env.Environment.name_map (findContainer _ _ _ _ h))
  unwind h using [findContainer', zero_rank_inner_name_map_keeps]
  all_goals
    cases Result.ok_injective h
    clear_steps
    name_map_frames
    solve_by_elim (intro := false)

private abbrev RestoreResult (α : Type) :=
  core.result.Result α (error_ast.Error error.Diagnostic) × parse.Input

private abbrev RestoreLoopResult := RestoreResult U32

-- The mutual restoration induction splits the full extracted node traversal.
start_proof restore_name_map_parts {ns : inductive.Nested} {inp out : parse.Input}
    {e : U32} {recmap : Slice (U32 × U32)} {r}
    (h : inductive.Nested.restore ns inp e recmap = Result.ok (r, out)) :
    out.env.name_map = inp.env.name_map := by
  let AllLoop (f : core.slice.iter.Iter U32 → inductive.Nested → parse.Input → alloc.vec.Vec U32 →
      Result (RestoreResult (alloc.vec.Vec U32))) : Prop :=
    ∀ iter ns inp acc out, f iter ns inp acc = Result.ok out → out.2.env.name_map = inp.env.name_map
  let One (f : inductive.Nested → parse.Input → U32 → Result RestoreLoopResult) : Prop :=
    ∀ ns inp e out, f ns inp e = Result.ok out → out.2.env.name_map = inp.env.name_map
  let All (f : inductive.Nested → parse.Input → Slice U32 → Result (RestoreResult (alloc.vec.Vec U32))) : Prop :=
    ∀ ns inp values out, f ns inp values = Result.ok out → out.2.env.name_map = inp.env.name_map
  let Loop (f : inductive.Nested → parse.Input → U32 → U32 → small_args.Arguments →
      U32 → Bool → U32 → Bool → U32 → U32 → U32 → U32 → Slice U32 → Slice U32 →
      core.slice.iter.Iter U32 → Result RestoreLoopResult) : Prop :=
    ∀ ns inp e f0 args n1 empty n2 empty1 aux nf template template1 s1 s2 iter out,
      f ns inp e f0 args n1 empty n2 empty1 aux nf template template1 s1 s2 iter = Result.ok out →
      out.2.env.name_map = inp.env.name_map
  suffices preserve : One (fun ns inp e => inductive.Nested.restore ns inp e recmap) by
    exact preserve _ _ _ _ h
  refine inductive.Nested.restore.fixpoint_induct recmap AllLoop One All Loop
    (by unfold AllLoop; admissible_call_eq_ok) (by unfold One; admissible_call_eq_ok)
    (by unfold All; admissible_call_eq_ok) (by unfold Loop; admissible_call_eq_ok) ?_ ?_ ?_ ?_
  · intro allLoop one ihAllLoop ihOne iter ns inp acc out run
    obtain ⟨⟨o, iter1⟩, -, run⟩ := bind_eq_ok run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some a =>
      obtain ⟨⟨r1, inp1⟩, h1, run⟩ := bind_eq_ok run
      have e1 := ihOne _ _ _ _ h1
      cases r1 with
      | Err _ => cases Result.ok_injective run; exact e1
      | Ok _ =>
        obtain ⟨_, -, run⟩ := bind_eq_ok run
        exact (ihAllLoop _ _ _ _ _ run).trans e1
  rotate_left 1
  · intro allLoop ihAllLoop ns inp values out run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    exact ihAllLoop _ _ _ _ _ run
  · intro one all loop ihOne ihAll ihLoop ns inp e f0 args n1 empty n2 empty1 aux nf template template1 s1 s2 iter out run
    obtain ⟨⟨o, iter1⟩, -, run⟩ := bind_eq_ok run
    obtain ⟨s3, hs3, run⟩ := bind_eq_ok run
    have hs3_nm : match s3 with
        | .inl p => p.2.env.name_map = inp.env.name_map
        | .inr p => p.2.1.env.name_map = inp.env.name_map := by
      cases o with
      | none =>
        obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        obtain ⟨⟨r1, inp1⟩, hall, hs3⟩ := bind_eq_ok hs3
        have h1 := ihAll _ _ _ _ hall
        obtain ⟨⟨r2, inp2⟩, h2, hs3⟩ := bind_eq_ok hs3
        cases Result.ok_injective hs3
        cases r1 with
        | Err _ => cases Result.ok_injective h2; exact h1
        | Ok _ =>
          obtain ⟨⟨_, _⟩, -, h2⟩ := bind_eq_ok h2
          cases Result.ok_injective h2; exact h1
      | some a =>
        obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        obtain ⟨nv, -, hs3⟩ := bind_eq_ok hs3
        obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
        have hs4_nm : match s4 with
            | .inl p => p.2.env.name_map = inp.env.name_map
            | .inr p => p.2.1.env.name_map = inp.env.name_map := by
          cases nv with
          | Lam _ _ =>
            obtain ⟨⟨r1, inp1⟩, h1, hs4⟩ := bind_eq_ok hs4
            have e1 := ihOne _ _ _ _ h1
            cases r1 with
            | Err _ => cases Result.ok_injective hs4; exact e1
            | Ok _ =>
              obtain ⟨⟨_, _⟩, -, hs4⟩ := bind_eq_ok hs4
              cases Result.ok_injective hs4; exact e1
          | _ =>
            obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
            cases Result.ok_injective hs4; rfl
        cases s4 <;> (cases Result.ok_injective hs3; exact hs4_nm)
    cases s3 with
    | inl p => cases Result.ok_injective run; exact hs3_nm
    | inr t =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := t
      simp only [Aeneas.Std.uncurry_apply_pair] at run
      exact (ihLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run).trans hs3_nm
  intro one all loop ihOne ihAll ihLoop ns inp e out run
  clear * - ihOne ihAll ihLoop run

resume_proof restore_name_map_parts := by
  obtain ⟨⟨f, args⟩, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨nv, -, run⟩ := bind_eq_ok run
  obtain ⟨s1, hs1, run⟩ := bind_eq_ok run
  suffices hs1_nm : match s1 with
      | .inl _ => True
      | .inr p => p.2.env.name_map = inp.env.name_map by
    cases s1 with
    | inr p => cases Result.ok_injective run; exact hs1_nm
    | inl p =>
      obtain ⟨n, t⟩ := p
      simp only [Aeneas.Std.uncurry_apply_pair] at run
      obtain ⟨_, -, run⟩ := bind_eq_ok run
      obtain ⟨nv1, -, run⟩ := bind_eq_ok run
      cases nv1 with
      | App a b | Lam a b | Pi a b =>
        obtain ⟨⟨r1, inp1⟩, h1, run⟩ := bind_eq_ok run
        have e1 := ihOne _ _ _ _ h1
        cases r1 with
        | Err _ => cases Result.ok_injective run; exact e1
        | Ok _ =>
          obtain ⟨⟨r2, inp2⟩, h2, run⟩ := bind_eq_ok run
          have e2 := (ihOne _ _ _ _ h2).trans e1
          cases r2 with
          | Err _ => cases Result.ok_injective run; exact e2
          | Ok _ =>
            obtain ⟨⟨_, _⟩, -, run⟩ := bind_eq_ok run
            cases Result.ok_injective run; exact e2
      | Let a b c =>
        obtain ⟨⟨r1, inp1⟩, h1, run⟩ := bind_eq_ok run
        have e1 := ihOne _ _ _ _ h1
        cases r1 with
        | Err _ => cases Result.ok_injective run; exact e1
        | Ok _ =>
          obtain ⟨⟨r2, inp2⟩, h2, run⟩ := bind_eq_ok run
          have e2 := (ihOne _ _ _ _ h2).trans e1
          cases r2 with
          | Err _ => cases Result.ok_injective run; exact e2
          | Ok _ =>
            obtain ⟨⟨r3, inp3⟩, h3, run⟩ := bind_eq_ok run
            have e3 := (ihOne _ _ _ _ h3).trans e2
            cases r3 with
            | Err _ => cases Result.ok_injective run; exact e3
            | Ok _ =>
              obtain ⟨⟨_, _⟩, -, run⟩ := bind_eq_ok run
              cases Result.ok_injective run; exact e3
      | Proj _ _ a =>
        obtain ⟨⟨r1, inp1⟩, h1, run⟩ := bind_eq_ok run
        have e1 := ihOne _ _ _ _ h1
        cases r1 with
        | Err _ => cases Result.ok_injective run; exact e1
        | Ok _ =>
          obtain ⟨⟨_, _⟩, -, run⟩ := bind_eq_ok run
          cases Result.ok_injective run; exact e1
      | _ =>
        obtain ⟨_, -, run⟩ := bind_eq_ok run
        obtain ⟨_, -, run⟩ := bind_eq_ok run
        obtain ⟨⟨_, _⟩, -, run⟩ := bind_eq_ok run
        cases Result.ok_injective run; rfl
  clear * - ihAll ihLoop hs1 nv

resume_proof restore_name_map_parts := by
  cases nv
  all_goals try (cases Result.ok_injective hs1; trivial)
  obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
  obtain ⟨⟨o, _⟩, -, hs1⟩ := bind_eq_ok hs1
  cases o
  swap
  · obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨⟨_, _⟩, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨⟨r1, inp1⟩, hall, hs1⟩ := bind_eq_ok hs1
    have h1 := ihAll _ _ _ _ hall
    cases r1 with
    | Err _ => cases Result.ok_injective hs1; exact h1
    | Ok _ =>
      obtain ⟨⟨_, _⟩, -, hs1⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1; exact h1
  obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
  obtain ⟨⟨o1, _⟩, -, hs1⟩ := bind_eq_ok hs1
  obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
  have hs3_nm : match s3 with
      | .inl _ => True
      | .inr p => p.2.env.name_map = inp.env.name_map := by
    cases o1 with
    | some _ => cases Result.ok_injective hs3; trivial
    | none =>
      obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
      obtain ⟨⟨o2, _⟩, -, hs3⟩ := bind_eq_ok hs3
      cases o2 with
      | none => cases Result.ok_injective hs3; trivial
      | some _ =>
        obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        obtain ⟨⟨o3, _⟩, -, hs3⟩ := bind_eq_ok hs3
        obtain ⟨r1, -, hs3⟩ := bind_eq_ok hs3
        cases r1 with
        | Err _ =>
          obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
          cases Result.ok_injective hs3; rfl
        | Ok _ =>
          obtain ⟨⟨_, _⟩, -, hs3⟩ := bind_eq_ok hs3
          obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
          obtain ⟨nv1, -, hs3⟩ := bind_eq_ok hs3
          cases nv1 with
          | Const _ _ =>
            obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
            obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
            obtain ⟨⟨_, _⟩, -, hs3⟩ := bind_eq_ok hs3
            obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
            obtain ⟨⟨_, _⟩, -, hs3⟩ := bind_eq_ok hs3
            cases Result.ok_injective hs3; trivial
          | _ => exact False.elim (vis_not_ok hs3)
  clear * - ihLoop hs3_nm hs1 s3

finish_proof restore_name_map_parts := by
  cases s3 with
  | inr p => cases Result.ok_injective hs1; exact hs3_nm
  | inl p =>
    obtain ⟨t1, aux, nf⟩ := p
    simp only [Aeneas.Std.uncurry_apply_pair] at hs1
    split at hs1
    · obtain ⟨s4, -, hs1⟩ := bind_eq_ok hs1
      split at hs1
      · obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨b, _⟩, -, hs1⟩ := bind_eq_ok hs1
        cases b <;>
          (obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
           obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
           obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
           obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
           obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
           cases Result.ok_injective hs1; rfl)
      · obtain ⟨⟨_, inp1⟩, hbind, hs1⟩ := bind_eq_ok hs1
        have hb := nested_bind_name_map hbind
        obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨_, inp2⟩, hloop, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        exact (ihLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hloop).trans hb
    · cases Result.ok_injective hs1; trivial

private theorem restore_name_map {ns : inductive.Nested} {inp out : parse.Input}
    {e : U32} {recmap : Slice (U32 × U32)} {r}
    (h : inductive.Nested.restore ns inp e recmap = Result.ok (r, out)) :
    out.env.name_map = inp.env.name_map :=
  restore_name_map_parts h

private theorem restore_binders_name_map {ns : inductive.Nested} {inp out : parse.Input}
    {e : U32} {recmap : Slice (U32 × U32)} {r}
    (h : inductive.Nested.restore_binders ns inp e recmap = Result.ok (r, out)) :
    out.env.name_map = inp.env.name_map := by
  have loopKeeps (lam : Bool) : ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (e : U32) out,
      inductive.Nested.restore_binders_loop recmap iter ns inp e lam = Result.ok out →
      out.2.env.name_map = inp.env.name_map := by
    partial_induct inductive.Nested.restore_binders_loop
    intro loop ih iter inp e out run
    obtain ⟨⟨o, iter1⟩, -, run⟩ := bind_eq_ok run
    cases o with
    | none =>
      obtain ⟨⟨r1, inp1⟩, h1, run⟩ := bind_eq_ok run
      have e1 := restore_name_map h1
      cases r1 with
      | Err _ => cases Result.ok_injective run; exact e1
      | Ok _ =>
        obtain ⟨⟨_, inp2⟩, h2, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        exact (nested_bind_name_map h2).trans e1
    | some p =>
      obtain ⟨_, -, run⟩ := bind_eq_ok run
      obtain ⟨nv, -, run⟩ := bind_eq_ok run
      obtain ⟨s1, hs1, run⟩ := bind_eq_ok run
      cases s1 with
      | inl p1 =>
        obtain ⟨iter2, body⟩ := p1
        obtain ⟨⟨e1, t1⟩, -, run⟩ := bind_eq_ok run
        exact ih iter2 { inp with t := t1 } e1 out run
      | inr q =>
        cases Result.ok_injective run
        cases nv with
        | Lam _ _ | Pi _ _ => cases Result.ok_injective hs1
        | _ =>
          obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1; rfl
  unfold inductive.Nested.restore_binders at h
  unwind h
  all_goals exact loopKeeps _ _ _ _ _ h

private abbrev restoredRecursorOut (out : Sum (inductive.Nested × parse.Input × alloc.vec.Vec env.Rule)
    (RestoreResult env.Decl)) : parse.Input :=
  match out with
  | .inl p => p.2.1
  | .inr p => p.2

private theorem restore_recursor_loop_name_map {recmap : Slice (U32 × U32)}
    {iter : alloc.vec.into_iter.IntoIter env.Rule} {ns : inductive.Nested} {inp : parse.Input}
    {rules : alloc.vec.Vec env.Rule} {out}
    (h : inductive.Nested.restore_recursor_loop recmap iter ns inp rules = Result.ok out) :
    (restoredRecursorOut out).env.name_map = inp.env.name_map := by
  have loopKeeps : ∀ (iter : alloc.vec.into_iter.IntoIter env.Rule) (inp : parse.Input) (rules : alloc.vec.Vec env.Rule) out,
      inductive.Nested.restore_recursor_loop recmap iter ns inp rules = Result.ok out →
      (restoredRecursorOut out).env.name_map = inp.env.name_map := by
    partial_induct inductive.Nested.restore_recursor_loop
    intro loop ih iter inp rules out run
    unwind run using [restore_binders_name_map]
    all_goals first
      | (cases Result.ok_injective run; clear_steps; first | rfl | solve_by_elim [Eq.trans])
      | (have next := ih _ _ _ _ run; clear_steps; solve_by_elim [Eq.trans])
  exact loopKeeps _ _ _ _ h

private theorem restore_recursor_name_map {ns : inductive.Nested} {inp out : parse.Input}
    {d : env.Decl} {recmap : Slice (U32 × U32)} {r}
    (h : inductive.Nested.restore_recursor ns inp d recmap = Result.ok (r, out)) :
    out.env.name_map = inp.env.name_map := by
  unfold inductive.Nested.restore_recursor at h
  unwind h using [restore_binders_name_map, restore_recursor_loop_name_map]
  all_goals
    first
    | exact False.elim (vis_not_ok h)
    | (cases Result.ok_injective h
       clear_steps
       subst_pairs
       chain_name_map_eq)

private theorem restore_recursors_name_map {ns : inductive.Nested} {inp out : parse.Input}
    {generated : alloc.vec.Vec env.Decl} {recmap : Slice (U32 × U32)} {r}
    (h : inductive.Nested.restore_recursors ns inp generated recmap = Result.ok (r, out)) :
    out.env.name_map = inp.env.name_map := by
  have loopKeeps : ∀ (iter : alloc.vec.into_iter.IntoIter env.Decl) (inp : parse.Input) (decls : alloc.vec.Vec env.Decl) out,
      inductive.Nested.restore_recursors_loop recmap iter ns inp decls = Result.ok out →
      out.2.env.name_map = inp.env.name_map := by
    partial_induct inductive.Nested.restore_recursors_loop
    intro loop ih iter inp decls out run
    unwind run using [restore_recursor_name_map]
    all_goals first
      | (cases Result.ok_injective run; clear_steps; first | rfl | solve_by_elim [Eq.trans])
      | (have next := ih _ _ _ _ run; clear_steps; solve_by_elim [Eq.trans])
  unfold inductive.Nested.restore_recursors at h
  unwind h
  exact loopKeeps _ _ _ _ h

private theorem generate_auxiliary_total {cfg : limits.Config} {inp out : parse.Input} {checks checksOut : nbe.Store}
    {nst : inductive.Nested} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {auxrecnames : Slice U32} {recmap : Slice (U32 × U32)} {r}
    (h : inductive.generate_auxiliary inp cfg checks nst inds ctors auxrecnames recmap =
      Result.ok (r, out, checksOut))
    (total : NameMapTotal inp.env) : NameMapTotal out.env := by
  unfold inductive.generate_auxiliary at h
  obtain ⟨⟨_, mid, _⟩, gen, h⟩ := bind_eq_ok h
  have t1 := generate_total gen total
  obtain ⟨mapped, -, h⟩ := bind_eq_ok h
  cases mapped
  case Err => cases Result.ok_injective h; exact t1
  obtain ⟨⟨levels, checked⟩, check, h⟩ := bind_eq_ok h
  have t2 : NameMapTotal checked.env := by rw [(check_container_levels_ok check).1]; exact t1
  cases levels
  case Err => cases Result.ok_injective h; exact t2
  iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, restore, h⟩ := bind_eq_ok h
  obtain ⟨result, -, h⟩ := bind_eq_ok h
  cases result <;> cases Result.ok_injective h <;> exact total_of_map_eq (restore_recursors_name_map restore) t2

private theorem discard_decls_name_map {ev out : env.Environment} {saved : env.SavedDecls}
    (h : env.Environment.discard_decls ev saved = Result.ok out) : out.name_map = ev.name_map := by
  unfold env.Environment.discard_decls at h
  unwind h
  all_goals (cases Result.ok_injective h; rfl)

private theorem save_decls_name_map {ev out : env.Environment} {saved : env.SavedDecls}
    (h : env.Environment.save_decls ev = Result.ok (saved, out)) : out.name_map = ev.name_map := by
  unfold env.Environment.save_decls at h
  unwind h
  all_goals (cases Result.ok_injective h; rfl)

private theorem restore_decls_name_map {ev out : env.Environment} {saved : env.SavedDecls}
    (h : env.Environment.restore_decls ev saved = Result.ok out) : out.name_map = ev.name_map := by
  unfold env.Environment.restore_decls at h
  unwind h
  all_goals (cases Result.ok_injective h; rfl)

private theorem saved_auxiliary_total {inp out : parse.Input} {f f' : inductive.generate_nested.closure_1}
    {x}
    (h : parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclT0generate_nestedclosure_1
      (core.result.Result.is_ok.Insts.CoreOpsFunctionFnOnceTupleShared0ResultBool
        (Bool × Bool × U32 × alloc.vec.Vec U32 × alloc.vec.Vec env.Decl)
        (error_ast.Error error.Diagnostic)) inp () f = Result.ok (x, out, f'))
    (total : NameMapTotal inp.env) : NameMapTotal out.env := by
  obtain ⟨config, checks, ns, inds, ctors, names, recmap⟩ := f
  erw [parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclT0generate_nestedclosure_1.eq_def] at h
  obtain ⟨⟨saved, begun⟩, hsave, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, inner, auxState⟩, hclosure, h⟩ := bind_eq_ok h
  erw [inductive.generate_nested.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut7InputResultTupleBoolBoolU32VecU32VecDeclErrorDiagnostic.call_once.eq_def] at hclosure
  dsimp only at hclosure
  obtain ⟨⟨rAux, generated, checksDone⟩, hgen, hclosure⟩ := bind_eq_ok hclosure
  cases Result.ok_injective hclosure
  have savedTotal : NameMapTotal begun := total_of_map_eq (save_decls_name_map hsave) total
  have generationTotal := generate_auxiliary_total hgen savedTotal
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, hrestore, h⟩ := bind_eq_ok h
    obtain ⟨_, hrefresh, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rw [(refresh_context_progress hrefresh).1]
    exact total_of_map_eq (restore_decls_name_map hrestore) generationTotal
  · obtain ⟨_, discard, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact total_of_map_eq (discard_decls_name_map discard) generationTotal

private theorem original_ctors_name_map {ns : inductive.Nested} {inp out : parse.Input}
    {checks checks' : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {res : U32} {r}
    (h : inductive.Nested.check_original_ctors ns inp checks inds ctors res = Result.ok (r, out, checks')) :
    out.env.name_map = inp.env.name_map := by
  unfold inductive.Nested.check_original_ctors at h
  unwind h
  all_goals (cases Result.ok_injective h; rfl)

private theorem check_restored_name_map {cfg : limits.Config} {inp out : parse.Input} {checks checks' : nbe.Store}
    {d : env.Decl} {r} (h : inductive.check_restored inp cfg checks d = Result.ok (r, out, checks')) :
    out.env.name_map = inp.env.name_map := by
  unfold inductive.check_restored at h
  unwind h
  cases Result.ok_injective h
  rfl

private theorem check_all_restored_name_map {cfg : limits.Config} {inp out : parse.Input} {checks checks' : nbe.Store}
    {ds : Slice env.Decl} {r} (h : inductive.check_all_restored inp cfg checks ds = Result.ok (r, out, checks')) :
    out.env.name_map = inp.env.name_map := by
  have loopKeeps : ∀ (iter : core.slice.iter.Iter env.Decl) (inp : parse.Input) (checks : nbe.Store) out,
      inductive.check_all_restored_loop iter inp cfg checks = Result.ok out →
      out.2.1.env.name_map = inp.env.name_map := by
    partial_induct inductive.check_all_restored_loop
    intro loop ih iter inp checks out run
    unwind run using [check_restored_name_map]
    all_goals first
      | (cases Result.ok_injective run; first | rfl | assumption)
      | exact (ih _ _ _ _ run).trans (by assumption)
  unfold inductive.check_all_restored at h
  unwind h
  exact loopKeeps _ _ _ _ h

private theorem check_occurrences_name_map {ns : inductive.Nested} {inp out : parse.Input}
    {checks checks' : nbe.Store} {r}
    (h : inductive.Nested.check_occurrences ns inp checks = Result.ok (r, out, checks')) :
    out.env.name_map = inp.env.name_map := by
  have loopKeeps : ∀ ns inp checks ctx ck iter c s s1 s2 e c1 s3 s4 s5 e1 c2 out,
      inductive.Nested.check_occurrences_loop ns inp checks ctx ck iter c s s1 s2 e c1 s3 s4 s5 e1 c2 =
        Result.ok out → out.1.env.name_map = inp.env.name_map := by
    partial_induct inductive.Nested.check_occurrences_loop
    intro loop ih ns inp checks ctx ck iter c s s1 s2 e c1 s3 s4 s5 e1 c2 out run
    unwind run
    all_goals first
      | (cases Result.ok_injective run; rfl)
      | (have next := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run; exact next)
  unfold inductive.Nested.check_occurrences at h
  unwind h
  cases Result.ok_injective h
  exact loopKeeps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)

start_proof generate_nested_total_parts {cfg : limits.Config} {inp out : parse.Input} {checks checksOut : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {r}
    (h : inductive.generate_nested inp cfg checks inds ctors recnames .Generated =
      Result.ok (r, out, checksOut))
    (total : NameMapTotal inp.env) : NameMapTotal out.env := by
  unfold inductive.generate_nested at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  split at h
  case isFalse =>
    obtain ⟨⟨result, _, _⟩, gen, h⟩ := bind_eq_ok h
    cases result <;> cases Result.ok_injective h <;> exact generate_total gen total
  obtain ⟨⟨r1, _, _⟩, new, h⟩ := bind_eq_ok h
  have t1 := total_of_map_eq (nested_new_name_map new) total
  cases r1
  case Err => cases Result.ok_injective h; exact t1
  obtain ⟨⟨r2, _, _⟩, replace, h⟩ := bind_eq_ok h
  have t2 := nested_replace_ctors_total replace t1

  revert h t2

resume_proof generate_nested_total_parts := by
  cases r2
  case Err => cases Result.ok_injective h; exact t2
  obtain ⟨order, -, h⟩ := bind_eq_ok h
  cases order
  case Err => cases Result.ok_injective h; exact t2
  simp only [bind_ok] at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact t2
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r3, _⟩, call3, h⟩ := bind_eq_ok h
  have t3 := nested_recursor_names_total call3 t2
  cases r3
  case Err => cases Result.ok_injective h; exact t3
  obtain ⟨⟨r4, _, _⟩, call4, h⟩ := bind_eq_ok h
  have t4 := saved_auxiliary_total call4 t3
  cases r4
  case Err => cases Result.ok_injective h; exact t4
  obtain ⟨⟨r5, _, _⟩, call5, h⟩ := bind_eq_ok h
  have t5 := zero_rank_total call5 t4

  revert h t5

resume_proof generate_nested_total_parts := by
  cases r5
  case Err => cases Result.ok_injective h; exact t5
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, call6, h⟩ := bind_eq_ok h
  have t6 := total_of_map_eq (declare_inductives_name_map call6) t5
  obtain ⟨r6, -, h⟩ := bind_eq_ok h
  cases r6
  case Err => cases Result.ok_injective h; exact t6
  obtain ⟨⟨_, _, _⟩, call7, h⟩ := bind_eq_ok h
  have t7 := total_of_map_eq (original_ctors_name_map call7) t6
  obtain ⟨r7, -, h⟩ := bind_eq_ok h
  cases r7
  case Err => cases Result.ok_injective h; exact t7
  obtain ⟨⟨_, _, _⟩, call8, h⟩ := bind_eq_ok h
  have t8 := total_of_map_eq (check_occurrences_name_map call8) t7
  obtain ⟨r8, -, h⟩ := bind_eq_ok h
  cases r8
  case Err => cases Result.ok_injective h; exact t8
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, call9, h⟩ := bind_eq_ok h
  have t9 := total_of_map_eq (declare_constructors_name_map call9) t8
  obtain ⟨r9, -, h⟩ := bind_eq_ok h

  revert h t9

finish_proof generate_nested_total_parts := by
  cases r9
  case Err => cases Result.ok_injective h; exact t9
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨deps, -, h⟩ := bind_eq_ok h
  cases deps
  case Err => cases Result.ok_injective h; exact t9
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, call10, h⟩ := bind_eq_ok h
  have t10 := total_of_map_eq (declare_name_map call10) t9
  obtain ⟨r10, -, h⟩ := bind_eq_ok h
  cases r10
  case Err => cases Result.ok_injective h; exact t10
  obtain ⟨⟨_, _, _⟩, call11, h⟩ := bind_eq_ok h
  have t11 := total_of_map_eq (check_all_restored_name_map call11) t10
  obtain ⟨r11, -, h⟩ := bind_eq_ok h
  cases r11
  case Err => cases Result.ok_injective h; exact t11
  obtain ⟨⟨_, _, _⟩, call12, h⟩ := bind_eq_ok h
  have t12 := total_of_map_eq (check_computation_rules_name_map call12) t11
  obtain ⟨r12, -, h⟩ := bind_eq_ok h
  cases r12
  case Err => cases Result.ok_injective h; exact t12
  obtain ⟨⟨_, _⟩, install, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact total_of_map_eq (install_rules_name_map install) t12

private theorem generate_nested_total {cfg : limits.Config} {inp out : parse.Input} {checks checksOut : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {r}
    (h : inductive.generate_nested inp cfg checks inds ctors recnames .Generated =
      Result.ok (r, out, checksOut))
    (total : NameMapTotal inp.env) : NameMapTotal out.env :=
  generate_nested_total_parts h total

private theorem check_literals_name_map_keeps {inp out : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {records : inductive.BlockRecords} {r}
    (h : inductive.check_block_literals inp inds ctors records = Result.ok (r, out)) :
    NameMapKeeps inp.env out.env :=
  .of_eq (congrArg env.Environment.name_map (check_block_literals_input h).1)

private theorem reserved_name_map_keeps {inp out : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    (h : inductive.reserved_recursor_names inp names = Result.ok (recnames, out)) :
    NameMapKeeps inp.env out.env := ⟨reserved_recursor_names_total h⟩

private theorem metadata_name_map_keeps {inp out : parse.Input} {inds : Slice inductive.Ind}
    {rec refl : Bool} {nested : Usize} {res : U32} {ils : Slice U32}
    (h : inductive.install_inductive_metadata inp inds rec refl nested res ils = Result.ok out) :
    NameMapKeeps inp.env out.env := .of_eq (metadata_name_map h)

private theorem validate_name_map_keeps {inp out : parse.Input}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global} {r}
    (h : inductive.validate_all inp used = Result.ok (r, out)) : NameMapKeeps inp.env out.env :=
  .of_eq (congrArg env.Environment.name_map (validate_env h))

private theorem generated_name_map_keeps {cfg : limits.Config} {inp out : parse.Input}
    {checks checksOut : nbe.Store} {inds ctors names r}
    (h : inductive.generate_nested inp cfg checks inds ctors names .Generated =
      Result.ok (r, out, checksOut)) : NameMapKeeps inp.env out.env :=
  ⟨generate_nested_total h⟩

private theorem block_closure_keeps {cfg : limits.Config} {inp out : parse.Input}
    {checks : nbe.Store} {inds ctors names r c1 c2}
    (h : inductive.check_block_with_store.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6InputResultOptionTupleVecDeclBoolBoolUsizeU32VecU32ErrorDiagnostic.call_once
      (cfg, checks, inds, ctors, names, .Generated) inp = Result.ok (r, c1, c2, out)) :
    NameMapKeeps inp.env out.env := by
  unfold inductive.check_block_with_store.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6InputResultOptionTupleVecDeclBoolBoolUsizeU32VecU32ErrorDiagnostic.call_once at h
  obtain ⟨⟨_, _, _⟩, gen, h⟩ := bind_eq_ok h
  unwind h
  all_goals (cases Result.ok_injective h; exact generated_name_map_keeps gen)

private theorem saved_block_keeps {cfg : limits.Config} {inp out : parse.Input}
    {checks : nbe.Store} {inds ctors names r c1 c2}
    (h : parse.Input.with_saved_decls0OptionTupleVecDeclBoolBoolUsizeU32VecU32T0check_block_with_storeclosure_1
      inductive.check_block_with_store.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ResultOptionTupleVecDeclBoolBoolUsizeU32VecU32ErrorDiagnosticBool
      inp () (cfg, checks, inds, ctors, names, .Generated) = Result.ok (r, out, c1, c2)) :
    NameMapKeeps inp.env out.env := by
  refine ⟨fun total => ?_⟩
  erw [parse.Input.with_saved_decls0OptionTupleVecDeclBoolBoolUsizeU32VecU32T0check_block_with_storeclosure_1.eq_def] at h
  obtain ⟨⟨_, begun⟩, save, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _, _⟩, closure, h⟩ := bind_eq_ok h
  have t1 : NameMapTotal begun := total_of_map_eq (save_decls_name_map save) total
  have t2 := (block_closure_keeps closure).total t1
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, restore, h⟩ := bind_eq_ok h
    obtain ⟨_, refresh, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rw [(refresh_context_progress refresh).1]
    exact total_of_map_eq (restore_decls_name_map restore) t2
  · obtain ⟨_, discard, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact total_of_map_eq (discard_decls_name_map discard) t2

private theorem rewind_keeps {e out : env.Environment} {len : Usize}
    (h : env.Environment.rewind_package_names e len = Result.ok out) : NameMapKeeps e out :=
  ⟨rewind_names_total h⟩

private theorem refresh_keeps {inp out : parse.Input} {force : Bool}
    (h : parse.views.Input.refresh_context inp force = Result.ok out) : NameMapKeeps inp.env out.env :=
  by rw [(refresh_context_progress h).1]; exact .of_eq rfl

private theorem take_store_keeps {inp out : parse.Input} {store : nbe.Store}
    (h : parse.Input.take_package_store inp = Result.ok (store, out)) : NameMapKeeps inp.env out.env := by
  unfold parse.Input.take_package_store at h
  unwind h
  cases Result.ok_injective h
  exact .of_eq rfl

open Lean Elab Tactic Meta in
local elab "split_block_closure" : tactic => liftMetaTactic1 fun goal => goal.withContext do
  for decl in ← getLCtx do
    if decl.type.isConstOf ``inductive.check_block_with_store.closure_1 then
      let #[branch] ← goal.cases decl.fvarId | throwError "expected a single closure constructor"
      return some branch.mvarId
  throwError "no block closure"

theorem check_block_store_generated_total {cfg : limits.Config} {inp out : parse.Input} {checks checksOut : nbe.Store}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    (h : inductive.check_block_with_store inp cfg checks inds ctors header .Generated =
      Result.ok (.Ok (), out, checksOut))
    (total : NameMapTotal inp.env) : NameMapTotal out.env := by
  unfold inductive.check_block_with_store at h
  unwind h using [check_literals_name_map_keeps, reserved_name_map_keeps, metadata_name_map_keeps,
    validate_name_map_keeps, saved_block_keeps, rewind_keeps, refresh_keeps, take_store_keeps, generated_name_map_keeps]
  all_goals
    try
      split_block_closure
      split_block_closure
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      unwind h using [metadata_name_map_keeps, validate_name_map_keeps, rewind_keeps,
        refresh_keeps, take_store_keeps, generated_name_map_keeps]
  all_goals
    first
    | (have neq := (Prod.mk.inj (Result.ok_injective h)).1; contradiction)
    | (cases Result.ok_injective h
       clear_steps
       repeat' first | exact total | refine NameMapKeeps.total (by assumption) ?_)

end Layered.Check
