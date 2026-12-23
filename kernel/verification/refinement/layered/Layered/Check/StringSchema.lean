import Layered.Check.EnvOK
import Layered.Check.Iter
import Layered.Check.NativeFrame

/-!
# String and ByteArray Expansion Schemas

`string_schema::byte_array` (`nbe/string_schema.rs:73-75`) accepts only when the twelve
declarations used to expand a `ByteArray` literal are safe rows of their canonical types and
`ByteArray` is a non-recursive 1-field η-structure. `string_schema::supported`
(`nbe/string_schema.rs:38-40`) additionally checks `string_shape` (`String`, its 2-field
constructor, `Char`, `Char.ofNat`, and `String.ofList`). Over an environment with `EnvRows`,
accepted checks yield `WorldMatches.byteArraySchemaSupported` and
`WorldMatches.stringSchemaSupported`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {t : term.Terms}

/-! ### Reading nodes and levels -/

/-- A `Const` view names the packed node it decoded. -/
theorem const_view_node {s : scope_backend.Storage} {e nm : U32} {empty : Bool}
    (hp : ArenaWF s.packed)
    (h : scope_backend.Storage.view_node s e = .ok (.Const nm empty)) :
    ∃ p, arenaCell s.packed e.val = some p ∧ p.kind = .Const ∧ p.a = nm ∧
      (empty = true → p.b = 0#u32) := by
  unfold scope_backend.Storage.view_node scope_backend.Storage.view_packed
    scope_backend.PackedNode.decode_view at h
  simp only [lift, bind_ok] at h
  obtain ⟨p, read, h⟩ := bind_eq_ok h
  cases kind : p.kind <;> simp only [kind] at h
  case Const =>
    obtain ⟨rfl, he⟩ := scope_backend.NodeView.Const.inj (Result.ok_injective h)
    exact ⟨p, by simpa only [cast_usize_val] using hp.arenaCell_of_packed_uncached read,
      kind, rfl, fun yes => of_decide_eq_true (he.trans yes)⟩
  all_goals
    unwind h
    cases Result.ok_injective h

/-- A `Const` view with no universe arguments names a constant cell with none. -/
theorem const_view_empty {s : scope_backend.Storage} {e nm : U32}
    (hp : ArenaWF s.packed)
    (h : scope_backend.Storage.view_node s e = .ok (.Const nm true)) :
    termCell s e.val = some (.Const nm none) := by
  obtain ⟨p, read, kind, hn, empty⟩ := const_view_node hp h
  simp only [termCell_eq, read, Option.bind_some, packedTerm, kind, hn, constLevels, empty rfl,
    ↓reduceIte, universeArgsOfList]
  rfl

/-- A constant-argument read names the term cell's constant and its arguments. -/
theorem const_view_args {s : scope_backend.Storage} {e nm : U32} {empty : Bool}
    {us : smallvec.SmallVec (Array U32 4#usize) U32}
    (wf : TermStoreWF s) (h : scope_backend.Storage.view_node s e = .ok (.Const nm empty))
    (read : scope_backend.Storage.const_universe_args s e = .ok us) :
    ∃ args, termCell s e.val = some (.Const nm args) ∧ UniverseArgs.toList args = us.data.val := by
  obtain ⟨p, hp, kind, hn, _⟩ := const_view_node wf.packed h
  unfold scope_backend.Storage.const_universe_args at read
  simp only [lift, bind_ok] at read
  obtain ⟨q, hq, read⟩ := bind_eq_ok read
  have cell : arenaCell s.packed e.val = some q := by
    simpa only [cast_usize_val] using wf.packed.arenaCell_of_packed_uncached hq
  rw [hp] at cell
  cases cell
  have decode := const_universe_args_of_ok wf.level_args wf.levelArgsBound read
  have bounded := us.data.property
  by_cases nil : us.data.val = []
  · refine ⟨none, ?_, ?_⟩
    · simp [termCell_eq, hp, packedTerm, kind, hn, decode, universeArgsOfList, nil]
    · simp [UniverseArgs.toList, nil]
  · obtain ⟨args, hargs⟩ : ∃ args, universeArgsOfList us.data.val = some args := by
      exact ⟨some ⟨Slice.from us.data.val bounded⟩, by
        simp only [universeArgsOfList, nil, ↓reduceIte, dite_eq_left bounded]⟩
    refine ⟨args, ?_, universeArgsOfList_toList hargs⟩
    simp only [termCell_eq, hp, Option.bind_some, packedTerm, kind, hn, decode]
    simp only [Option.bind_eq_bind, Option.bind_some, hargs]

private theorem syn_level {l : U32} {u : level_ast.Univ}
    (h : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record t.u.levels (UScalar.cast .Usize l) = Result.ok u) :
    arenaCell t.u.levels l.val = some u := by
  have := index_cell_iff.mp h
  rwa [cast_usize_val] at this

theorem syn_pi {T1 T2 : Type} {I1 : core.ops.function.FnOnce T1 U32 Bool}
    {I2 : core.ops.function.FnOnce T2 U32 Bool}
    (hwf : TermStoreWF t.scope)
    {e : U32} {a : T1} {b : T2} (h : nbe.string_schema.Syntax.pi I1 I2 t e a b = Result.ok true) :
    ∃ x y, termCell t.scope e.val = some (.Pi x y) ∧ I1.call_once a x = Result.ok true ∧
      I2.call_once b y = Result.ok true := by
  unfold nbe.string_schema.Syntax.pi at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
  cases nv with
  | Pi x y =>
    have hc : termCell t.scope e.val = some (.Pi x y) := by simpa using view_node_spec hwf.packed hwf.extra hnv
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    cases b1
    · simp at h
    · obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
      cases b2
      · simp at h
      · exact ⟨x, y, hc, hb1, hb2⟩
  | _ => cases Result.ok_injective h

theorem syn_app {T1 T2 : Type} {I1 : core.ops.function.FnOnce T1 U32 Bool}
    {I2 : core.ops.function.FnOnce T2 U32 Bool}
    (hwf : TermStoreWF t.scope)
    {e : U32} {a : T1} {b : T2} (h : nbe.string_schema.Syntax.app I1 I2 t e a b = Result.ok true) :
    ∃ x y, termCell t.scope e.val = some (.App x y) ∧ I1.call_once a x = Result.ok true ∧
      I2.call_once b y = Result.ok true := by
  unfold nbe.string_schema.Syntax.app at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
  cases nv with
  | App x y =>
    have hc : termCell t.scope e.val = some (.App x y) := by simpa using view_node_spec hwf.packed hwf.extra hnv
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    cases b1
    · simp at h
    · obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
      cases b2
      · simp at h
      · exact ⟨x, y, hc, hb1, hb2⟩
  | _ => cases Result.ok_injective h

theorem syn_bound (hp : ArenaWF t.scope.packed) {e i : U32}
    (h : nbe.string_schema.Syntax.bound t e i = Result.ok true) :
    termCell t.scope e.val = some (.Bound i) := by
  unfold nbe.string_schema.Syntax.bound at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
  cases nv with
  | Bound j =>
    have hc : termCell t.scope e.val = some (.Bound j) := by simpa using view_node_scalar_cell hp hnv
    dsimp only at h
    by_cases hij : i = j
    · rw [hc, hij]
    · simp only [hij, ↓reduceIte] at h; cases Result.ok_injective h
  | _ => cases Result.ok_injective h

theorem syn_constant {T1 : Type} {I : core.ops.function.FnOnce T1 (Slice U32) Bool}
    (hwf : TermStoreWF t.scope) {e c : U32} {f : T1}
    (h : nbe.string_schema.Syntax.constant I t e c f = Result.ok true) :
    ∃ ls sl, termCell t.scope e.val = some (.Const c ls) ∧ sl.val = UniverseArgs.toList ls ∧
      I.call_once f sl = Result.ok true := by
  unfold nbe.string_schema.Syntax.constant at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
  cases nv with
  | Const nmv bb =>
    dsimp only at h
    cases bb with
    | true =>
      simp only [↓reduceIte] at h
      by_cases hmv : nmv = c
      · rw [hmv] at hnv
        simp only [hmv, ↓reduceIte] at h
        obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
        refine ⟨none, sl, const_view_empty hwf.packed hnv, ?_, h⟩
        cases Result.ok_injective hsl
        rfl
      · simp only [hmv, ↓reduceIte] at h; cases Result.ok_injective h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hmv : nmv = c
      · rw [hmv] at hnv
        simp only [hmv, ↓reduceIte] at h
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
        have hread : scope_backend.Storage.const_universe_args t.scope e = Result.ok sv := by
          unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs1
          cases Result.ok_injective hs1
          exact hsv
        obtain ⟨ls, hls, hargs⟩ := const_view_args hwf hnv hread
        obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
        refine ⟨ls, sl, hls, ?_, h⟩
        unfold smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref at hsl
        cases Result.ok_injective hsl
        exact hargs.symm
      · simp only [hmv, ↓reduceIte] at h; cases Result.ok_injective h
  | _ => cases Result.ok_injective h

theorem syn_sort {T1 : Type} {I : core.ops.function.FnOnce T1 U32 Bool}
    (hp : ArenaWF t.scope.packed) {e : U32} {f : T1}
    (h : nbe.string_schema.Syntax.sort I t e f = Result.ok true) :
    ∃ l, termCell t.scope e.val = some (.«Sort» l) ∧ I.call_once f l = Result.ok true := by
  unfold nbe.string_schema.Syntax.sort at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
  cases nv with
  | «Sort» l =>
    have hc : termCell t.scope e.val = some (.«Sort» l) := by simpa using view_node_scalar_cell hp hnv
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b
    · simp at h
    · exact ⟨l, hc, hb⟩
  | _ => cases Result.ok_injective h

theorem syn_succ {T1 : Type} {I : core.ops.function.FnOnce T1 U32 Bool}
    {l : U32} {f : T1}
    (h : nbe.string_schema.Syntax.succ I t l f = Result.ok true) :
    ∃ a, arenaCell t.u.levels l.val = some (.Succ a) ∧ I.call_once f a = Result.ok true := by
  unfold nbe.string_schema.Syntax.succ at h
  simp only [lift, bind_ok] at h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  have hc := syn_level hu
  cases u with
  | Succ a =>
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b
    · simp at h
    · exact ⟨a, hc, hb⟩
  | _ => cases Result.ok_injective h

theorem syn_zero {l : U32}
    (h : nbe.string_schema.Syntax.zero t l = Result.ok true) :
    arenaCell t.u.levels l.val = some .Zero := by
  unfold nbe.string_schema.Syntax.zero at h
  simp only [lift, bind_ok] at h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  have hc := syn_level hu
  cases u with
  | Zero => exact hc
  | _ => cases Result.ok_injective h

/-! ### Raw term shape predicates and `Syntax` helpers -/

/-- `e` is `Sort (succ (param u))`. -/
def DomRaw (t : term.Terms) (e u : U32) : Prop :=
  ∃ l a, termCell t.scope e.val = some (.«Sort» l) ∧ arenaCell t.u.levels l.val = some (.Succ a) ∧
    arenaCell t.u.levels a.val = some (.Param u)

/-- `e` is `c.{param u} (bound i)`. -/
def ListTyRaw (t : term.Terms) (c e u i : U32) : Prop :=
  ∃ f a ls l0, termCell t.scope e.val = some (.App f a) ∧
    termCell t.scope f.val = some (.Const c ls) ∧ UniverseArgs.toList ls = [l0] ∧
    arenaCell t.u.levels l0.val = some (.Param u) ∧ termCell t.scope a.val = some (.Bound i)

/-- `e` is `c` at no universe arguments. -/
def ConstMonoRaw (t : term.Terms) (c e : U32) : Prop :=
  ∃ ls, termCell t.scope e.val = some (.Const c ls) ∧ UniverseArgs.toList ls = []

/-- `e` is `n.{0} arg`. -/
def AppliedRaw (t : term.Terms) (n arg e : U32) : Prop :=
  ∃ f a ls l0, termCell t.scope e.val = some (.App f a) ∧
    termCell t.scope f.val = some (.Const n ls) ∧ UniverseArgs.toList ls = [l0] ∧
    arenaCell t.u.levels l0.val = some .Zero ∧ ConstMonoRaw t arg a

private theorem slice_one {sl : Slice U32} {l : List U32} (hsl : sl.val = l) {x : U32}
    (h1 : Slice.len sl = 1#usize) (hx : Slice.index_usize sl 0#usize = Result.ok x) : l = [x] := by
  have hlen : sl.val.length = 1 := by
    have := congrArg UScalar.val h1; simpa [Slice.len] using this
  rcases hv : sl.val with _ | ⟨y, _ | ⟨z, zs⟩⟩
  · simp [hv] at hlen
  · rw [← hsl, hv]
    unfold Slice.index_usize at hx
    simp [hv] at hx
    exact congrArg (· :: []) hx
  · simp [hv] at hlen

theorem c_empty {sl : Slice U32} {l : List U32} (hsl : sl.val = l)
    (h : core.slice.Slice.is_empty sl = Result.ok true) : l = [] := by
  unfold core.slice.Slice.is_empty at h
  have := Result.ok_injective h
  rw [← hsl]
  simpa [Slice.len] using this

theorem is_some_and_true {T F : Type} {I : core.ops.function.FnOnce F T Bool} {o : Option T} {c : F}
    (h : core.option.Option.is_some_and I o c = Result.ok true) :
    ∃ x, o = some x ∧ I.call_once c x = Result.ok true := by
  unfold core.option.Option.is_some_and at h
  cases o with
  | none => cases Result.ok_injective h
  | some x => exact ⟨x, rfl, h⟩

theorem syn_head (hn : TermStoreWF t.scope) {e n : U32}
    (h : nbe.string_schema.Syntax.head t e n = Result.ok true) :
    ConstMonoRaw t n e := by
  unfold nbe.string_schema.Syntax.head at h
  obtain ⟨ls, sl, hc, hsl, h⟩ := syn_constant hn h
  simp only [nbe.string_schema.Syntax.head.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once] at h
  exact ⟨ls, hc, c_empty hsl h⟩

theorem syn_applied (hn : TermStoreWF t.scope) {e n arg : U32}
    (h : nbe.string_schema.Syntax.applied t e n arg = Result.ok true) :
    AppliedRaw t n arg e := by
  unfold nbe.string_schema.Syntax.applied at h
  obtain ⟨f, a, he, hf, ha⟩ := syn_app hn h
  simp only [nbe.string_schema.Syntax.applied.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hf
  simp only [nbe.string_schema.Syntax.applied.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at ha
  obtain ⟨ls, sl, hfc, hsl, hf⟩ := syn_constant hn hf
  simp only [nbe.string_schema.Syntax.applied.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU32Bool.call_once] at hf
  split at hf
  · rename_i h1
    obtain ⟨x, hx, hf⟩ := bind_eq_ok hf
    exact ⟨f, a, ls, x, he, hfc, slice_one hsl h1 hx, syn_zero hf, syn_head hn ha⟩
  · cases Result.ok_injective hf

theorem syn_type_one (hn : TermStoreWF t.scope) {d : env.Decl}
    (h : nbe.string_schema.Syntax.type_one t d = Result.ok true) :
    d.params.val = [] ∧ ∃ l a, termCell t.scope d.ty.val = some (.«Sort» l) ∧
      arenaCell t.u.levels l.val = some (.Succ a) ∧ arenaCell t.u.levels a.val = some .Zero := by
  unfold nbe.string_schema.Syntax.type_one at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b
  · simp at h
  · simp only [↓reduceIte] at h
    obtain ⟨l, hle, h⟩ := syn_sort hn.packed h
    simp only [nbe.string_schema.Syntax.type_one.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at h
    obtain ⟨a, hla, h⟩ := syn_succ h
    simp only [nbe.string_schema.Syntax.type_one.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at h
    unfold alloc.vec.Vec.is_empty at hb
    exact ⟨by simpa using Result.ok_injective hb, l, a, hle, hla, syn_zero h⟩

/-! ### `safe` and `structure` -/

private theorem safe_ok {env1 : env.Environment} {rows : U32 → Option env.Decl}
    (h : EnvRows env1 rows) {k : Option U32} {d : env.Decl}
    (hs : nbe.string_schema.safe env1 k = Result.ok (some d)) :
    ∃ n, k = some n ∧ rows n = some d ∧ d.unsafe_ = false ∧ d.«partial» = false := by
  unfold nbe.string_schema.safe at hs
  cases k with
  | none =>
    obtain ⟨_, _, hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
  | some n =>
    obtain ⟨m, hm, hs⟩ := bind_eq_ok hs
    unfold env.Environment.impl.decls at hm
    simp only [alloc.sync.Arc.deref] at hm
    cases Result.ok_injective hm
    obtain ⟨o, ho, hs⟩ := bind_eq_ok hs
    have hmap := h.map n
    unfold lookupDeclInMap at hmap
    have hoEq : o = rows n := Result.ok_injective (ho.symm.trans hmap)
    subst hoEq
    cases hrow : rows n with
    | none => rw [hrow] at hs; cases Result.ok_injective hs
    | some val1 =>
      rw [hrow] at hs
      simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.as_ref, bind_ok] at hs
      cases hu : val1.unsafe_ with
      | true =>
        simp only [hu, ↓reduceIte, core.bool.Bool.then_some, Bool.false_eq_true] at hs
        cases Result.ok_injective hs
      | false =>
        simp only [hu, Bool.false_eq_true, ↓reduceIte, core.bool.Bool.then_some] at hs
        cases hp : val1.«partial» with
        | true =>
          simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
          cases Result.ok_injective hs
        | false =>
          simp only [hp, Bool.not_false, ↓reduceIte] at hs
          cases Option.some.inj (Result.ok_injective hs)
          exact ⟨n, rfl, hrow, hu, hp⟩

private theorem structure_ok {env1 : env.Environment} {rows : U32 → Option env.Decl}
    (h : EnvRows env1 rows) {d dCtor : env.Decl} {fields : Usize}
    (hs : nbe.string_schema.structure env1 d fields = Result.ok (some dCtor)) :
    ∃ ctorName ctors all res idx isImp isK hasLarge,
      d.kind = .Inductive 0#usize 0#usize ctors false 0#usize all res idx isImp isK true true hasLarge ∧
      ctors.val = [ctorName] ∧
      rows ctorName = some dCtor ∧ dCtor.unsafe_ = false ∧ dCtor.«partial» = false ∧
      dCtor.params.val = [] ∧ dCtor.kind = .Constructor d.name 0#usize fields := by
  unfold nbe.string_schema.structure at hs
  cases hk : d.kind with
  | Inductive i i1 ctors b i2 all res idx isImp isK b1 b2 hasLarge =>
    rw [hk] at hs
    dsimp only at hs
    cases hi : i.val with
    | succ _ => rw [hi] at hs; cases Result.ok_injective hs
    | zero =>
      rw [hi] at hs
      have hi0 : i = 0#usize := UScalar.eq_of_val_eq hi
      cases hi1 : i1.val with
      | succ _ => rw [hi1] at hs; cases Result.ok_injective hs
      | zero =>
        rw [hi1] at hs
        have hi10 : i1 = 0#usize := UScalar.eq_of_val_eq hi1
        cases b with
        | true => simp only [↓reduceIte] at hs; cases Result.ok_injective hs
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs
          cases hi2 : i2.val with
          | succ _ => rw [hi2] at hs; cases Result.ok_injective hs
          | zero =>
            rw [hi2] at hs
            have hi20 : i2 = 0#usize := UScalar.eq_of_val_eq hi2
            cases b1 with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at hs; cases Result.ok_injective hs
            | true =>
              simp only [↓reduceIte] at hs
              cases b2 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte] at hs; cases Result.ok_injective hs
              | true =>
                simp only [↓reduceIte] at hs
                by_cases hlen : (alloc.vec.Vec.len ctors != 1#usize) = true
                · rw [ite_eq_left hlen] at hs; cases Result.ok_injective hs
                · rw [ite_eq_right hlen] at hs
                  have hlen1 : ctors.val.length = 1 := by
                    simpa [bne_iff_ne, alloc.vec.Vec.len] using hlen
                  obtain ⟨cName, hcIdx, hs⟩ := bind_eq_ok hs
                  have hctorsEq : ctors.val = [cName] := by
                    rcases hcv : ctors.val with _ | ⟨x, _ | ⟨y, ys⟩⟩
                    · simp [hcv] at hlen1
                    · rw [alloc.vec.Vec.index_slice_index] at hcIdx
                      unfold alloc.vec.Vec.index_usize at hcIdx
                      split at hcIdx
                      · simp at hcIdx
                      · rename_i hget
                        cases Result.ok_injective hcIdx
                        have hg : ctors.val[0]? = some cName := by
                          simpa [alloc.vec.Vec.getElem?_Nat_eq] using hget
                        rw [hcv] at hg
                        cases Option.some.inj hg
                        rfl
                    · simp [hcv] at hlen1
                  obtain ⟨o, ho, hs⟩ := bind_eq_ok hs
                  cases o with
                  | none => cases Result.ok_injective hs
                  | some val =>
                    dsimp only at hs
                    obtain ⟨n0, hn0, hrVal, huVal, hpVal⟩ := safe_ok h ho
                    cases Option.some.inj hn0
                    cases hvk : val.kind with
                    | Constructor induct i5 count =>
                      rw [hvk] at hs
                      dsimp only at hs
                      cases hi5 : i5.val with
                      | succ _ => rw [hi5] at hs; cases Result.ok_injective hs
                      | zero =>
                        rw [hi5] at hs
                        have hi50 : i5 = 0#usize := UScalar.eq_of_val_eq hi5
                        obtain ⟨b3, hb3, hs⟩ := bind_eq_ok hs
                        cases b3 with
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte, core.bool.Bool.then_some] at hs
                          cases Result.ok_injective hs
                        | true =>
                          simp only [↓reduceIte] at hs
                          by_cases hind : induct = d.name
                          · simp only [hind, ↓reduceIte, core.bool.Bool.then_some] at hs
                            by_cases hcnt : count = fields
                            · simp only [hcnt, decide_true, ↓reduceIte] at hs
                              cases Option.some.inj (Result.ok_injective hs)
                              unfold alloc.vec.Vec.is_empty at hb3
                              exact ⟨cName, ctors, all, res, idx, isImp, isK, hasLarge,
                                by rw [hi0, hi10, hi20], hctorsEq, hrVal, huVal, hpVal,
                                by simpa using Result.ok_injective hb3,
                                by rw [hvk, hind, hi50, hcnt]⟩
                            · simp only [hcnt, decide_false, Bool.false_eq_true, ↓reduceIte] at hs
                              cases Result.ok_injective hs
                          · simp only [hind, ↓reduceIte, core.bool.Bool.then_some, Bool.false_eq_true] at hs
                            cases Result.ok_injective hs
                    | _ => rw [hvk] at hs; cases Result.ok_injective hs
  | _ => rw [hk] at hs; cases Result.ok_injective hs

/-! ### `byte_shape` closures -/

open nbe.string_schema.byte_shape in
private theorem bs_bool_all {xs : List Bool} {r : core.array.iter.IntoIter Bool 12#usize}
    (h : core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.all
      closure_16.Insts.CoreOpsFunctionFnMutTupleBoolBool ⟨xs⟩ () = Result.ok (true, r)) :
    ∀ b ∈ xs, b = true := by
  intro b hb
  obtain ⟨c1, c2, hc⟩ := all_mem xs () r h b hb
  change Result.ok (b, c1) = Result.ok (true, c2) at hc
  exact (Prod.mk.inj (Result.ok_injective hc)).1

open nbe.string_schema.byte_shape in
private theorem bs_mono {d : env.Decl}
    (h : closure.Insts.CoreOpsFunctionFnTupleShared0DeclBool.call () d = Result.ok true) :
    d.params.val = [] := by
  unfold closure.Insts.CoreOpsFunctionFnTupleShared0DeclBool.call alloc.vec.Vec.is_empty at h
  simpa using Result.ok_injective h

open nbe.string_schema.byte_shape in
private theorem bs_typeOne (hn : TermStoreWF t.scope) {d : env.Decl}
    (h : closure_1.Insts.CoreOpsFunctionFnTupleShared3DeclBool.call ((), t) d = Result.ok true) :
    d.params.val = [] ∧ ∃ l a, termCell t.scope d.ty.val = some (.«Sort» l) ∧
      arenaCell t.u.levels l.val = some (.Succ a) ∧ arenaCell t.u.levels a.val = some .Zero := by
  delta closure_1.Insts.CoreOpsFunctionFnTupleShared3DeclBool.call at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b
  · simp at h
  · simp only [↓reduceIte] at h
    obtain ⟨l, hle, h⟩ := syn_sort hn.packed h
    simp only [closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at h
    obtain ⟨a, hla, h⟩ := syn_succ h
    simp only [closure_1.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at h
    exact ⟨bs_mono hb, l, a, hle, hla, syn_zero h⟩

open nbe.string_schema.byte_shape in
private theorem bs_poly {d : env.Decl} {u : U32}
    (h : closure_3.Insts.CoreOpsFunctionFnTupleShared0DeclOptionU32.call () d = Result.ok (some u)) :
    d.params.val = [u] := by
  delta closure_3.Insts.CoreOpsFunctionFnTupleShared0DeclOptionU32.call at h
  have hd : (alloc.vec.Vec.deref d.params).val = d.params.val := by
    simp [alloc.vec.Vec.deref, Slice.from_val]
  simp only [core.slice.Slice.first, core.option.OptionShared0T.copied, bind_ok, hd] at h
  rcases hv : d.params.val with _ | ⟨x, xs⟩
  · rw [hv] at h; simp [core.option.Option.filter] at h
  · rw [hv] at h
    simp only [List.head?_cons, core.option.Option.filter,
      closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U32Bool.call_once, bind_ok] at h
    have hk := Result.ok_injective h
    by_cases hlen : alloc.vec.Vec.len d.params = 1#usize
    · simp only [hlen, decide_true, ↓reduceIte, Option.some.injEq] at hk
      subst hk
      have : (x :: xs).length = 1 := by
        rw [← hv]; have := congrArg UScalar.val hlen; simpa [alloc.vec.Vec.len] using this
      cases xs with
      | nil => rfl
      | cons _ _ => simp at this
    · simp [hlen] at hk

open nbe.string_schema.byte_shape in
private theorem bs_dom (hn : TermStoreWF t.scope) {e u : U32}
    (h : closure_4.Insts.CoreOpsFunctionFnPairU32U32Bool.call (t, t) (e, u) = Result.ok true) :
    DomRaw t e u := by
  delta closure_4.Insts.CoreOpsFunctionFnPairU32U32Bool.call at h
  obtain ⟨l, hle, h⟩ := syn_sort hn.packed h
  simp only [closure_4.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at h
  obtain ⟨a, hla, h⟩ := syn_succ h
  simp only [closure_4.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once, lift,
    bind_ok] at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  have hc := syn_level hv
  cases v with
  | Param p =>
    dsimp only at h
    by_cases hp : p = u
    · subst hp; exact ⟨l, a, hle, hla, hc⟩
    · simp only [hp, ↓reduceIte] at h; cases Result.ok_injective h
  | _ => cases Result.ok_injective h

open nbe.string_schema.byte_shape in
private theorem bs_listTy (hn : TermStoreWF t.scope) {d : env.Decl} {e u i : U32}
    (h : closure_2.Insts.CoreOpsFunctionFnTupleU32U32U32Bool.call (t, d, t) (e, u, i) = Result.ok true) :
    ListTyRaw t d.name e u i := by
  delta closure_2.Insts.CoreOpsFunctionFnTupleU32U32U32Bool.call at h
  obtain ⟨f, a, he, hf, ha⟩ := syn_app hn h
  simp only [closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hf
  simp only [closure_2.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at ha
  obtain ⟨ls, sl, hfc, hsl, hf⟩ := syn_constant hn hf
  simp only [closure_2.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once] at hf
  split at hf
  · rename_i h1
    obtain ⟨x, hx, hf⟩ := bind_eq_ok hf
    simp only [lift, bind_ok] at hf
    obtain ⟨v, hv, hf⟩ := bind_eq_ok hf
    have hc := syn_level hv
    cases v with
    | Param p =>
      dsimp only at hf
      by_cases hp : p = u
      · subst hp
        exact ⟨f, a, ls, x, he, hfc, slice_one hsl h1 hx, hc, syn_bound hn.packed ha⟩
      · simp only [hp, ↓reduceIte] at hf; cases Result.ok_injective hf
    | _ => cases Result.ok_injective hf
  · cases Result.ok_injective hf

open nbe.string_schema.byte_shape in
private theorem bs_arraySig (hn : TermStoreWF t.scope) {d : env.Decl} {u : U32}
    (h : closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, d, (t, t)) u = Result.ok true) :
    ∃ a b, termCell t.scope d.ty.val = some (.Pi a b) ∧ DomRaw t a u ∧ DomRaw t b u := by
  delta closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once at h
  obtain ⟨a, b, hd, ha, hb⟩ := syn_pi hn h
  simp only [closure_11.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at ha
  simp only [closure_11.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hb
  exact ⟨a, b, hd, bs_dom hn ha, bs_dom hn hb⟩

open nbe.string_schema.byte_shape in
private theorem bs_arrayMkSig (hn : TermStoreWF t.scope) {d dList dArr : env.Decl} {u : U32}
    (h : closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      (t, d, (t, t), (t, dList, t), dArr, t) u = Result.ok true) :
    ∃ a1 b1 a2 b2, termCell t.scope d.ty.val = some (.Pi a1 b1) ∧ DomRaw t a1 u ∧
      termCell t.scope b1.val = some (.Pi a2 b2) ∧
      ListTyRaw t dList.name a2 u 0#u32 ∧ ListTyRaw t dArr.name b2 u 1#u32 := by
  delta closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once at h
  obtain ⟨a1, b1, hd, ha1, hb1⟩ := syn_pi hn h
  simp only [closure_12.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at ha1
  simp only [closure_12.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hb1
  obtain ⟨a2, b2, hb1c, ha2, hb2⟩ := syn_pi hn hb1
  simp only [closure_12.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at ha2
  simp only [closure_12.closure_1.closure_1'.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hb2
  obtain ⟨f, a, hb2c, hf, ha⟩ := syn_app hn hb2
  simp only [closure_12.closure_1.closure_1'.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hf
  simp only [closure_12.closure_1.closure_1'.closure_1''.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at ha
  obtain ⟨ls, sl, hfc, hsl, hf⟩ := syn_constant hn hf
  simp only [closure_12.closure_1.closure_1'.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once] at hf
  split at hf
  · rename_i h1
    obtain ⟨x, hx, hf⟩ := bind_eq_ok hf
    simp only [lift, bind_ok] at hf
    obtain ⟨v, hv, hf⟩ := bind_eq_ok hf
    have hc := syn_level hv
    cases v with
    | Param p =>
      dsimp only at hf
      by_cases hp : p = u
      · subst hp
        exact ⟨a1, b1, a2, b2, hd, bs_dom hn ha1, hb1c, bs_listTy hn ha2,
          ⟨f, a, ls, x, hb2c, hfc, slice_one hsl h1 hx, hc, syn_bound hn.packed ha⟩⟩
      · simp only [hp, ↓reduceIte] at hf; cases Result.ok_injective hf
    | _ => cases Result.ok_injective hf
  · cases Result.ok_injective hf

open nbe.string_schema.byte_shape in
private theorem bs_listSig (hn : TermStoreWF t.scope) {d : env.Decl} {u : U32}
    (h : closure_13.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, d, (t, t)) u = Result.ok true) :
    ∃ a b, termCell t.scope d.ty.val = some (.Pi a b) ∧ DomRaw t a u ∧ DomRaw t b u := by
  delta closure_13.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once at h
  obtain ⟨a, b, hd, ha, hb⟩ := syn_pi hn h
  simp only [closure_13.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at ha
  simp only [closure_13.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hb
  exact ⟨a, b, hd, bs_dom hn ha, bs_dom hn hb⟩

open nbe.string_schema.byte_shape in
private theorem bs_nilSig (hn : TermStoreWF t.scope) {d dList : env.Decl} {u : U32}
    (h : closure_14.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, d, (t, t), (t, dList, t)) u = Result.ok true) :
    ∃ a b, termCell t.scope d.ty.val = some (.Pi a b) ∧ DomRaw t a u ∧ ListTyRaw t dList.name b u 0#u32 := by
  delta closure_14.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once at h
  obtain ⟨a, b, hd, ha, hb⟩ := syn_pi hn h
  simp only [closure_14.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at ha
  simp only [closure_14.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hb
  exact ⟨a, b, hd, bs_dom hn ha, bs_listTy hn hb⟩

open nbe.string_schema.byte_shape in
private theorem bs_consSig (hn : TermStoreWF t.scope) {d dList : env.Decl} {u : U32}
    (h : closure_15.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, d, (t, t), (t, dList, t)) u = Result.ok true) :
    ∃ a1 b1 a2 b2 a3 b3, termCell t.scope d.ty.val = some (.Pi a1 b1) ∧ DomRaw t a1 u ∧
      termCell t.scope b1.val = some (.Pi a2 b2) ∧ termCell t.scope a2.val = some (.Bound 0#u32) ∧
      termCell t.scope b2.val = some (.Pi a3 b3) ∧ ListTyRaw t dList.name a3 u 1#u32 ∧
      ListTyRaw t dList.name b3 u 2#u32 := by
  delta closure_15.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once at h
  obtain ⟨a1, b1, hd, ha1, hb1⟩ := syn_pi hn h
  simp only [closure_15.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at ha1
  simp only [closure_15.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hb1
  obtain ⟨a2, b2, hb1c, ha2, hb2⟩ := syn_pi hn hb1
  simp only [closure_15.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at ha2
  simp only [closure_15.closure_1.closure_1'.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hb2
  obtain ⟨a3, b3, hb2c, ha3, hb3⟩ := syn_pi hn hb2
  simp only [closure_15.closure_1.closure_1'.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at ha3
  simp only [closure_15.closure_1.closure_1'.closure_1''.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hb3
  exact ⟨a1, b1, a2, b2, a3, b3, hd, bs_dom hn ha1, hb1c, syn_bound hn.packed ha2, hb2c,
    bs_listTy hn ha3, bs_listTy hn hb3⟩

/-! ### Lifting raw shapes into `World` -/

variable {en : nbe.Engine} {rows : U32 → Option env.Decl}
variable {W₀ : World}
  (hWN : ∀ (e : U32) x, termCell en.t.scope e.val = some x → W₀.node e = some x)
  (hWL : ∀ (l : U32) u, LvlEval (arenaCell en.t.u.levels) l u → W₀.level l = some u)

include hWN hWL in
private theorem w_typeOne {d : env.Decl}
    (h : d.params.val = [] ∧ ∃ l a, termCell en.t.scope d.ty.val = some (.«Sort» l) ∧
      arenaCell en.t.u.levels l.val = some (.Succ a) ∧ arenaCell en.t.u.levels a.val = some .Zero) :
    W₀.SchemaTypeOne (declInfo d) := by
  obtain ⟨hp, l, a, hty, hla, ha⟩ := h
  exact ⟨hp, l, hWN _ _ hty, hWL _ _ (.succ hla (.zero ha))⟩

include hWN in
private theorem w_head {c e : U32} (h : ConstMonoRaw en.t c e) : W₀.SchemaHead e c := by
  obtain ⟨ls, he, hls⟩ := h
  refine ⟨ls, hWN _ _ he, ?_⟩
  unfold World.args; rw [hls]; rfl

include hWN hWL in
private theorem w_applied {n arg e : U32} (h : AppliedRaw en.t n arg e) : W₀.SchemaApplied e n arg := by
  obtain ⟨f, a, ls, l0, he, hf, hls, hl0, ha⟩ := h
  refine ⟨f, a, ls, hWN _ _ he, hWN _ _ hf, ?_, w_head hWN ha⟩
  unfold World.args; rw [hls]; simp [hWL _ _ (.zero hl0)]

include hWN hWL in
private theorem w_dom {e u : U32} (h : DomRaw en.t e u) : W₀.SchemaDomain e u := by
  obtain ⟨l, a, he, hla, hap⟩ := h
  exact ⟨l, hWN _ _ he, hWL _ _ (.succ hla (.param hap))⟩

include hWN hWL in
private theorem w_listTy {c e u i : U32} (h : ListTyRaw en.t c e u i) :
    W₀.SchemaListType c e u i.val := by
  obtain ⟨f, a, ls, l0, he, hf, hls, hl0, ha⟩ := h
  refine ⟨f, a, ls, Lvl.param u, i, hWN _ _ he, hWN _ _ hf, ?_, rfl, hWN _ _ ha, rfl⟩
  unfold World.args; rw [hls]; simp [hWL _ _ (.param hl0)]

/-! ### `byteArraySchemaSupported_of_check` and `stringSchemaSupported_of_check` -/

include hWN hWL in
private theorem byte_shape_ok (h : EnvRows en.env rows) (hn : TermStoreWF en.t.scope)
    (hD : ∀ n d, rows n = some d → W₀.decl n = some (declInfo d)) (hK : W₀.known = en.known)
    (hs : nbe.string_schema.byte_shape en.t en.env en.known = Result.ok (some ())) :
    W₀.ByteArrayTypeSchema := by
  unfold nbe.string_schema.byte_shape at hs
  obtain ⟨o0, ho0, hs⟩ := bind_eq_ok hs; cases o0 with | none => cases Result.ok_injective hs | some dNat =>
  obtain ⟨o1, ho1, hs⟩ := bind_eq_ok hs; cases o1 with | none => cases Result.ok_injective hs | some dZero =>
  obtain ⟨o2, ho2, hs⟩ := bind_eq_ok hs; cases o2 with | none => cases Result.ok_injective hs | some dSucc =>
  obtain ⟨o3, ho3, hs⟩ := bind_eq_ok hs; cases o3 with | none => cases Result.ok_injective hs | some dList =>
  obtain ⟨o4, ho4, hs⟩ := bind_eq_ok hs; cases o4 with | none => cases Result.ok_injective hs | some dNil =>
  obtain ⟨o5, ho5, hs⟩ := bind_eq_ok hs; cases o5 with | none => cases Result.ok_injective hs | some dCons =>
  obtain ⟨o6, ho6, hs⟩ := bind_eq_ok hs; cases o6 with | none => cases Result.ok_injective hs | some dByte =>
  obtain ⟨o7, ho7, hs⟩ := bind_eq_ok hs; cases o7 with | none => cases Result.ok_injective hs | some dU8OfNat =>
  obtain ⟨o8, ho8, hs⟩ := bind_eq_ok hs; cases o8 with | none => cases Result.ok_injective hs | some dArray =>
  obtain ⟨o9, ho9, hs⟩ := bind_eq_ok hs; cases o9 with | none => cases Result.ok_injective hs | some dArrayMk =>
  obtain ⟨o10, ho10, hs⟩ := bind_eq_ok hs; cases o10 with | none => cases Result.ok_injective hs | some dBytes =>
  obtain ⟨o11, ho11, hs⟩ := bind_eq_ok hs; cases o11 with | none => cases Result.ok_injective hs | some dBaMk =>
  obtain ⟨nNat, kNat, rNat, huNat, hpNat⟩ := safe_ok h ho0
  obtain ⟨nZero, kZero, rZero, huZero, hpZero⟩ := safe_ok h ho1
  obtain ⟨nSucc, kSucc, rSucc, huSucc, hpSucc⟩ := safe_ok h ho2
  obtain ⟨nList, kList, rList, huList, hpList⟩ := safe_ok h ho3
  obtain ⟨nNil, kNil, rNil, huNil, hpNil⟩ := safe_ok h ho4
  obtain ⟨nCons, kCons, rCons, huCons, hpCons⟩ := safe_ok h ho5
  obtain ⟨nByte, kByte, rByte, huByte, hpByte⟩ := safe_ok h ho6
  obtain ⟨nU8OfNat, kU8OfNat, rU8OfNat, huU8OfNat, hpU8OfNat⟩ := safe_ok h ho7
  obtain ⟨nArray, kArray, rArray, huArray, hpArray⟩ := safe_ok h ho8
  obtain ⟨nArrayMk, kArrayMk, rArrayMk, huArrayMk, hpArrayMk⟩ := safe_ok h ho9
  obtain ⟨nBytes, kBytes, rBytes, huBytes, hpBytes⟩ := safe_ok h ho10
  obtain ⟨nBaMk, ctorsBa, allBa, resBa, idxBa, isImpBa, isKBa, hasLargeBa,
    hkBytes, hctorsBa, rBaMk, huBaMk, hpBaMk, hparamsBaMk, hkBaMk⟩ := structure_ok h ho11
  obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
  obtain ⟨b1, hb1, hs⟩ := bind_eq_ok hs
  obtain ⟨b2, hb2, hs⟩ := bind_eq_ok hs
  obtain ⟨b3, hb3, hs⟩ := bind_eq_ok hs
  obtain ⟨b4, hb4, hs⟩ := bind_eq_ok hs
  obtain ⟨b5, hb5, hs⟩ := bind_eq_ok hs
  obtain ⟨b6, hb6, hs⟩ := bind_eq_ok hs
  obtain ⟨b7, hb7, hs⟩ := bind_eq_ok hs
  obtain ⟨b8, hb8, hs⟩ := bind_eq_ok hs
  obtain ⟨b9, hb9, hs⟩ := bind_eq_ok hs
  cases b9 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    iterate 10 obtain ⟨_, _, hs⟩ := bind_eq_ok hs
    simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter, bind_ok] at hs
    obtain ⟨⟨b15, r15⟩, hall, hs⟩ := bind_eq_ok hs
    cases b15 with
    | false => simp only [core.bool.Bool.then_some] at hs; cases Result.ok_injective hs
    | true => cases bs_bool_all (by simpa [Array.make] using hall) false (by simp)
  | true =>
    simp only [↓reduceIte] at hs
    obtain ⟨b10, hb10, hs⟩ := bind_eq_ok hs
    obtain ⟨o12, ho12, hs⟩ := bind_eq_ok hs
    obtain ⟨b11, hb11, hs⟩ := bind_eq_ok hs
    obtain ⟨o13, ho13, hs⟩ := bind_eq_ok hs
    obtain ⟨b12, hb12, hs⟩ := bind_eq_ok hs
    obtain ⟨o14, ho14, hs⟩ := bind_eq_ok hs
    obtain ⟨b13, hb13, hs⟩ := bind_eq_ok hs
    obtain ⟨o15, ho15, hs⟩ := bind_eq_ok hs
    obtain ⟨b14, hb14, hs⟩ := bind_eq_ok hs
    obtain ⟨o16, ho16, hs⟩ := bind_eq_ok hs
    obtain ⟨b15, hb15, hs⟩ := bind_eq_ok hs
    simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter, bind_ok] at hs
    obtain ⟨⟨b16, r16⟩, hall, hs⟩ := bind_eq_ok hs
    cases b16 with
    | false => simp only [core.bool.Bool.then_some] at hs; cases Result.ok_injective hs
    | true =>
      have hall' := bs_bool_all (by simpa [Array.make] using hall)
      have e := hall' b (by simp); subst e
      have e := hall' b2 (by simp); subst e
      have e := hall' b4 (by simp); subst e
      have e := hall' b5 (by simp); subst e
      have e := hall' b7 (by simp); subst e
      have e := hall' b8 (by simp); subst e
      have e := hall' b10 (by simp); subst e
      have e := hall' b11 (by simp); subst e
      have e := hall' b12 (by simp); subst e
      have e := hall' b13 (by simp); subst e
      have e := hall' b14 (by simp); subst e
      have e := hall' b15 (by simp); subst e
      have kBaMk : en.known.byte_array_mk = some nBaMk := by
        unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq at hb9
        cases hkb : en.known.byte_array_mk with
        | none => rw [hkb] at hb9; cases Result.ok_injective hb9
        | some nm =>
          rw [hkb] at hb9
          simp only [Result.ok.injEq, decide_eq_true_eq] at hb9
          rw [h.names _ _ rBaMk] at hb9
          rw [← hb9]
      cases b1; · simp at hb2
      simp only [↓reduceIte] at hb2
      cases b3; · simp at hb4
      simp only [↓reduceIte] at hb4
      cases b6; · simp at hb7
      simp only [↓reduceIte] at hb7
      obtain ⟨aSucc, bSucc, hpiSucc, haSucc, hbSucc⟩ := syn_pi hn hb4
      simp only [nbe.string_schema.byte_shape.closure_5.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at haSucc
      simp only [nbe.string_schema.byte_shape.closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hbSucc
      obtain ⟨aU8, bU8, hpiU8, haU8, hbU8⟩ := syn_pi hn hb7
      simp only [nbe.string_schema.byte_shape.closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at haU8
      simp only [nbe.string_schema.byte_shape.closure_8.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hbU8
      obtain ⟨aBa, bBa, hpiBa, haBa, hbBa⟩ := syn_pi hn hb10
      simp only [nbe.string_schema.byte_shape.closure_9.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at haBa
      simp only [nbe.string_schema.byte_shape.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hbBa
      change nbe.string_schema.Syntax.head en.t aSucc dNat.name = Result.ok true at haSucc
      change nbe.string_schema.Syntax.head en.t bSucc dNat.name = Result.ok true at hbSucc
      change nbe.string_schema.Syntax.head en.t aU8 dNat.name = Result.ok true at haU8
      change nbe.string_schema.Syntax.head en.t bU8 dByte.name = Result.ok true at hbU8
      change nbe.string_schema.Syntax.applied en.t aBa dArray.name dByte.name = Result.ok true at haBa
      change nbe.string_schema.Syntax.head en.t bBa dBytes.name = Result.ok true at hbBa
      obtain ⟨uArr, rfl, huArr⟩ := is_some_and_true hb11
      obtain ⟨uArrMk, rfl, huArrMk⟩ := is_some_and_true hb12
      obtain ⟨uList, rfl, hSigList⟩ := is_some_and_true hb13
      obtain ⟨uNil, rfl, hSigNil⟩ := is_some_and_true hb14
      obtain ⟨uCons, rfl, hSigCons⟩ := is_some_and_true hb15
      obtain ⟨aArr, bArr, hpiArr, haArr, hbArr⟩ := bs_arraySig hn huArr
      obtain ⟨a1AM, b1AM, a2AM, b2AM, hpi1AM, ha1AM, hpi2AM, ha2AM, hb2AM⟩ := bs_arrayMkSig hn huArrMk
      obtain ⟨aL, bL, hpiL, haL, hbL⟩ := bs_listSig hn hSigList
      obtain ⟨aN, bN, hpiN, haN, hbN⟩ := bs_nilSig hn hSigNil
      obtain ⟨a1C, b1C, a2C, b2C, a3C, b3C, hpi1C, ha1C, hpi2C, ha2C, hpi3C, ha3C, hb3C⟩ :=
        bs_consSig hn hSigCons
      have nmNat := h.names _ _ rNat
      have nmByte := h.names _ _ rByte
      have nmBytes := h.names _ _ rBytes
      have nmArray := h.names _ _ rArray
      have nmList := h.names _ _ rList
      rw [nmNat] at hb2 haSucc hbSucc haU8
      rw [nmByte] at hbU8 haBa
      rw [nmBytes] at hkBaMk hbBa
      rw [nmArray] at haBa hb2AM
      rw [nmList] at ha2AM hbN ha3C hb3C
      exact ⟨nNat, nZero, nSucc, nList, nNil, nCons, nByte, nU8OfNat, nArray, nArrayMk, nBytes, nBaMk,
        declInfo dNat, declInfo dZero, declInfo dSucc, declInfo dList, declInfo dNil, declInfo dCons,
        declInfo dByte, declInfo dU8OfNat, declInfo dArray, declInfo dArrayMk, declInfo dBytes, declInfo dBaMk,
        hK ▸ kNat, hD _ _ rNat, ⟨huNat, hpNat⟩,
        hK ▸ kZero, hD _ _ rZero, ⟨huZero, hpZero⟩,
        hK ▸ kSucc, hD _ _ rSucc, ⟨huSucc, hpSucc⟩,
        hK ▸ kList, hD _ _ rList, ⟨huList, hpList⟩,
        hK ▸ kNil, hD _ _ rNil, ⟨huNil, hpNil⟩,
        hK ▸ kCons, hD _ _ rCons, ⟨huCons, hpCons⟩,
        hK ▸ kByte, hD _ _ rByte, ⟨huByte, hpByte⟩,
        hK ▸ kU8OfNat, hD _ _ rU8OfNat, ⟨huU8OfNat, hpU8OfNat⟩,
        hK ▸ kArray, hD _ _ rArray, ⟨huArray, hpArray⟩,
        hK ▸ kArrayMk, hD _ _ rArrayMk, ⟨huArrayMk, hpArrayMk⟩,
        hK ▸ kBytes, hD _ _ rBytes, ⟨huBytes, hpBytes⟩,
        hK ▸ kBaMk,
        ⟨⟨ctorsBa, allBa, resBa, idxBa, isImpBa, isKBa, hasLargeBa, hkBytes, hctorsBa⟩,
          hD _ _ rBaMk, ⟨huBaMk, hpBaMk⟩, hparamsBaMk, 1#usize, hkBaMk, rfl⟩,
        w_typeOne hWN hWL (bs_typeOne hn hb),
        ⟨bs_mono hb1, w_head hWN (syn_head hn hb2)⟩,
        ⟨bs_mono hb3, aSucc, bSucc, hWN _ _ hpiSucc, w_head hWN (syn_head hn haSucc), w_head hWN (syn_head hn hbSucc)⟩,
        w_typeOne hWN hWL (bs_typeOne hn hb5),
        ⟨bs_mono hb6, aU8, bU8, hWN _ _ hpiU8, w_head hWN (syn_head hn haU8), w_head hWN (syn_head hn hbU8)⟩,
        w_typeOne hWN hWL (bs_typeOne hn hb8),
        ⟨aBa, bBa, hWN _ _ hpiBa, w_applied hWN hWL (syn_applied hn haBa), w_head hWN (syn_head hn hbBa)⟩,
        ⟨uArr, bs_poly ho12, aArr, bArr, hWN _ _ hpiArr, w_dom hWN hWL haArr, w_dom hWN hWL hbArr⟩,
        ⟨uArrMk, bs_poly ho13, a1AM, b1AM, a2AM, b2AM, hWN _ _ hpi1AM, w_dom hWN hWL ha1AM,
          hWN _ _ hpi2AM, w_listTy hWN hWL ha2AM, w_listTy hWN hWL hb2AM⟩,
        ⟨uList, bs_poly ho14, aL, bL, hWN _ _ hpiL, w_dom hWN hWL haL, w_dom hWN hWL hbL⟩,
        ⟨uNil, bs_poly ho15, aN, bN, hWN _ _ hpiN, w_dom hWN hWL haN, w_listTy hWN hWL hbN⟩,
        ⟨uCons, bs_poly ho16, a1C, b1C, a2C, b2C, a3C, b3C, hWN _ _ hpi1C, w_dom hWN hWL ha1C,
          hWN _ _ hpi2C, hWN _ _ ha2C, hWN _ _ hpi3C, w_listTy hWN hWL ha3C, w_listTy hWN hWL hb3C⟩⟩

include hWN hWL in
/-- An accepted `canonical_byte_array_package` check speaks for every world holding `en`'s term
cells, level values, declaration rows, and known constants. -/
theorem byteArraySchemaSupported_of_check (h : EnvRows en.env rows)
    (hn : TermStoreWF en.t.scope)
    (hD : ∀ n d, rows n = some d → W₀.decl n = some (declInfo d)) (hK : W₀.known = en.known) :
    nbe.canonical_byte_array_package en.t en.env en.known = Result.ok true →
    W₀.ByteArrayTypeSchema := by
  intro hs
  unfold nbe.canonical_byte_array_package nbe.string_schema.byte_array at hs
  obtain ⟨o, ho, hs⟩ := bind_eq_ok hs
  cases o with
  | none => cases Result.ok_injective hs
  | some u => cases u; exact byte_shape_ok hWN hWL h hn hD hK ho

include hWN hWL in
/-- An accepted `string_schema.supported` check speaks for every world holding `en`'s term cells,
level values, declaration rows, and known constants. -/
theorem stringSchemaSupported_of_check (h : EnvRows en.env rows)
    (hn : TermStoreWF en.t.scope)
    (hD : ∀ n d, rows n = some d → W₀.decl n = some (declInfo d)) (hK : W₀.known = en.known) :
    nbe.string_schema.supported en.t en.env en.known = Result.ok true →
    W₀.ByteArrayTypeSchema ∧ (∀ e s, W₀.node e = some (.Str s) → W₀.StringTypeSchema e) := by
  intro hs
  unfold nbe.string_schema.supported at hs
  obtain ⟨oStr, hoStr, hs⟩ := bind_eq_ok hs
  cases oStr with
  | none => simp only [core.option.Option.is_some] at hs; cases Result.ok_injective hs
  | some u =>
    cases u
    simp only [core.option.Option.is_some] at hs
    have hBA : W₀.ByteArrayTypeSchema :=
      byteArraySchemaSupported_of_check hWN hWL h hn hD hK hs
    refine ⟨hBA, fun e s he => ⟨⟨s, he⟩, hBA, ?_⟩⟩
    unfold nbe.string_schema.string_shape at hoStr
    obtain ⟨o0, ho0, hoStr⟩ := bind_eq_ok hoStr; cases o0 with | none => cases Result.ok_injective hoStr | some dStr =>
    obtain ⟨o1, ho1, hoStr⟩ := bind_eq_ok hoStr; cases o1 with | none => cases Result.ok_injective hoStr | some dCtor =>
    obtain ⟨o2, ho2, hoStr⟩ := bind_eq_ok hoStr; cases o2 with | none => cases Result.ok_injective hoStr | some dChar =>
    obtain ⟨o3, ho3, hoStr⟩ := bind_eq_ok hoStr; cases o3 with | none => cases Result.ok_injective hoStr | some dOfNat =>
    obtain ⟨o4, ho4, hoStr⟩ := bind_eq_ok hoStr; cases o4 with | none => cases Result.ok_injective hoStr | some dOfList =>
    cases kList : en.known.list with | none => rw [kList] at hoStr; cases Result.ok_injective hoStr | some nList =>
    cases kNat : en.known.nat with | none => rw [kList, kNat] at hoStr; cases Result.ok_injective hoStr | some nNat =>
    cases kBytes : en.known.byte_array with | none => rw [kList, kNat, kBytes] at hoStr; cases Result.ok_injective hoStr | some nBytes =>
    rw [kList, kNat, kBytes] at hoStr
    obtain ⟨nStr, kStr, rStr, huStr, hpStr⟩ := safe_ok h ho0
    obtain ⟨nCtor, ctorsStr, allStr, resStr, idxStr, isImpStr, isKStr, hasLargeStr,
      hkStr, hctorsStr, rCtor, huCtor, hpCtor, hparamsCtor, hkCtor⟩ := structure_ok h ho1
    obtain ⟨nChar, kChar, rChar, huChar, hpChar⟩ := safe_ok h ho2
    obtain ⟨nOfNat, kOfNat, rOfNat, huOfNat, hpOfNat⟩ := safe_ok h ho3
    obtain ⟨nOfList, kOfList, rOfList, huOfList, hpOfList⟩ := safe_ok h ho4
    obtain ⟨s0, hs0, hoStr⟩ := bind_eq_ok hoStr
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs0; cases Result.ok_injective hs0
    obtain ⟨nv0, hnv0, hoStr⟩ := bind_eq_ok hoStr
    cases nv0 with
    | Pi first rest =>
      have hPi1 : termCell en.t.scope dCtor.ty.val = some (.Pi first rest) := by
        simpa using view_node_spec hn.packed hn.extra hnv0
      obtain ⟨s1, hs1, hoStr⟩ := bind_eq_ok hoStr
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs1; cases Result.ok_injective hs1
      obtain ⟨nv1, hnv1, hoStr⟩ := bind_eq_ok hoStr
      cases nv1 with
      | Pi second result =>
        have hPi2 : termCell en.t.scope rest.val = some (.Pi second result) := by
          simpa using view_node_spec hn.packed hn.extra hnv1
        obtain ⟨b, hb, hoStr⟩ := bind_eq_ok hoStr
        cases b with | false => simp only [Bool.false_eq_true, ↓reduceIte, core.bool.Bool.then_some] at hoStr; cases Result.ok_injective hoStr | true =>
        simp only [↓reduceIte] at hoStr
        obtain ⟨b1, hb1, hoStr⟩ := bind_eq_ok hoStr
        cases b1 with | false => simp only [Bool.false_eq_true, ↓reduceIte, core.bool.Bool.then_some] at hoStr; cases Result.ok_injective hoStr | true =>
        simp only [↓reduceIte] at hoStr
        obtain ⟨b2, hb2, hoStr⟩ := bind_eq_ok hoStr
        cases b2 with | false => simp only [Bool.false_eq_true, ↓reduceIte, core.bool.Bool.then_some] at hoStr; cases Result.ok_injective hoStr | true =>
        simp only [↓reduceIte] at hoStr
        obtain ⟨b3, hb3, hoStr⟩ := bind_eq_ok hoStr
        cases b3 with | false => simp only [Bool.false_eq_true, ↓reduceIte, core.bool.Bool.then_some] at hoStr; cases Result.ok_injective hoStr | true =>
        simp only [↓reduceIte] at hoStr
        obtain ⟨b4, hb4, hoStr⟩ := bind_eq_ok hoStr
        cases b4 with | false => simp only [Bool.false_eq_true, ↓reduceIte, core.bool.Bool.then_some] at hoStr; cases Result.ok_injective hoStr | true =>
        simp only [↓reduceIte] at hoStr
        obtain ⟨b5, hb5, hoStr⟩ := bind_eq_ok hoStr
        cases b5 with | false => simp only [Bool.false_eq_true, ↓reduceIte, core.bool.Bool.then_some] at hoStr; cases Result.ok_injective hoStr | true =>
        simp only [↓reduceIte] at hoStr
        obtain ⟨b6, hb6, hoStr⟩ := bind_eq_ok hoStr
        cases b6 with | false => simp only [Bool.false_eq_true, ↓reduceIte, core.bool.Bool.then_some] at hoStr; cases Result.ok_injective hoStr | true =>
        simp only [↓reduceIte] at hoStr
        obtain ⟨b7, hb7, hoStr⟩ := bind_eq_ok hoStr
        cases b7 with | false => simp only [Bool.false_eq_true, ↓reduceIte, core.bool.Bool.then_some] at hoStr; cases Result.ok_injective hoStr | true =>
        obtain ⟨aON, bON, hpiON, haON, hbON⟩ := syn_pi hn hb5
        simp only [nbe.string_schema.string_shape.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at haON
        simp only [nbe.string_schema.string_shape.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hbON
        obtain ⟨aOL, bOL, hpiOL, haOL, hbOL⟩ := syn_pi hn hb7
        simp only [nbe.string_schema.string_shape.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at haOL
        simp only [nbe.string_schema.string_shape.closure_3.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once] at hbOL
        change nbe.string_schema.Syntax.head en.t aON nNat = Result.ok true at haON
        change nbe.string_schema.Syntax.head en.t bON dChar.name = Result.ok true at hbON
        change nbe.string_schema.Syntax.applied en.t aOL nList dChar.name = Result.ok true at haOL
        change nbe.string_schema.Syntax.head en.t bOL dStr.name = Result.ok true at hbOL
        have nmStr := h.names _ _ rStr
        have nmChar := h.names _ _ rChar
        rw [nmStr] at hkCtor hb3 hbOL
        rw [nmChar] at hbON haOL
        unfold alloc.vec.Vec.is_empty at hb4 hb6
        exact ⟨nStr, nCtor, nOfList, nChar, nOfNat, nList, nNat, nBytes,
          declInfo dStr, declInfo dCtor, declInfo dOfList, declInfo dChar, declInfo dOfNat,
          hK ▸ kStr, hD _ _ rStr, ⟨huStr, hpStr⟩,
          ⟨⟨ctorsStr, allStr, resStr, idxStr, isImpStr, isKStr, hasLargeStr, hkStr, hctorsStr⟩,
            hD _ _ rCtor, ⟨huCtor, hpCtor⟩, hparamsCtor, 2#usize, hkCtor, rfl⟩,
          hK ▸ kOfList, hD _ _ rOfList, ⟨huOfList, hpOfList⟩,
          hK ▸ kChar, hD _ _ rChar, ⟨huChar, hpChar⟩,
          hK ▸ kOfNat, hD _ _ rOfNat, ⟨huOfNat, hpOfNat⟩,
          hK ▸ kList, hK ▸ kNat, hK ▸ kBytes,
          w_typeOne hWN hWL (syn_type_one hn hb), w_typeOne hWN hWL (syn_type_one hn hb1),
          ⟨first, rest, second, result, hWN _ _ hPi1, hWN _ _ hPi2,
            w_head hWN (syn_head hn hb2), w_head hWN (syn_head hn hb3)⟩,
          ⟨by simpa [declInfo] using Result.ok_injective hb4, aON, bON, hWN _ _ hpiON,
            w_head hWN (syn_head hn haON), w_head hWN (syn_head hn hbON)⟩,
          ⟨by simpa [declInfo] using Result.ok_injective hb6, aOL, bOL, hWN _ _ hpiOL,
            w_applied hWN hWL (syn_applied hn haOL), w_head hWN (syn_head hn hbOL)⟩⟩
      | _ => cases Result.ok_injective hoStr
    | _ => cases Result.ok_injective hoStr

/-- `WorldMatches.byteArraySchemaSupported`: an accepted byte-array package check on engine `en`
speaks for every extension of `en`'s world. -/
theorem engineWorld_byteArraySchemaSupported (h : EnvRows en.env rows)
    (hn : TermStoreWF en.t.scope) :
    nbe.canonical_byte_array_package en.t en.env en.known = Result.ok true →
    ∀ W₀, WorldExtends (engineWorld en) W₀ → W₀.ByteArrayTypeSchema := fun hs W₀ hX =>
  byteArraySchemaSupported_of_check (fun _ _ hx => hX.node _ _ hx)
    (fun _ _ hu => hX.level _ _ (engineWorld_level.mpr hu)) h hn
    (fun n d hr => hX.decl _ _ (by rw [engineWorld_decl_rows h, hr]; rfl)) hX.known hs

/-- `WorldMatches.stringSchemaSupported`: an accepted schema check on engine `en` speaks for every
extension of `en`'s world. -/
theorem engineWorld_stringSchemaSupported (h : EnvRows en.env rows)
    (hn : TermStoreWF en.t.scope) :
    nbe.string_schema.supported en.t en.env en.known = Result.ok true → ∀ W₀, WorldExtends (engineWorld en) W₀ →
    W₀.ByteArrayTypeSchema ∧ (∀ e s, W₀.node e = some (.Str s) → W₀.StringTypeSchema e) := fun hs W₀ hX =>
  stringSchemaSupported_of_check (fun _ _ hx => hX.node _ _ hx)
    (fun _ _ hu => hX.level _ _ (engineWorld_level.mpr hu)) h hn
    (fun n d hr => hX.decl _ _ (by rw [engineWorld_decl_rows h, hr]; rfl)) hX.known hs

end Layered.Check
