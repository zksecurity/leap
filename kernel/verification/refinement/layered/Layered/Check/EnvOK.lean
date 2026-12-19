import Layered.Check.EngineWorld
import Layered.Check.Quotient
import LeapRefinement.EndStatement.Calls

/-!
# Environment Invariant

`EnvRows ev rows` says that `rows` is the environment's declaration map and that the checking
tables, when present, agree with it. `EnvOK t ev ctx rows` adds what installation guarantees of
every row: its type, definition value and recursor right-hand sides are closed terms of the term
store, an inductive's result level is in the level arena, constructor field counts fit `U32`, a
row a reserved name resolves to is safe, and every row is named in the name arena.
`KnownOK ev ctx known` says that each known constant is what its name resolves to.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A row that a reserved name resolves to is safe. -/
theorem EnvOK.reservedResolved {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (h : EnvOK t ev ctx rows) {text : Str} {n : U32} {d : env.Decl}
    (ht : text ∈ reservedTexts) (hr : synthetic.resolve ev ctx text = Result.ok (some n)) (hd : rows n = some d) :
    d.unsafe_ = false ∧ d.«partial» = false :=
  h.reservedSafe n d text hd (h.reservedNamed text n ht hr) ht

/-- Every position below the length of an in-memory arena holds a cell. -/
theorem arenaCell_of_lt {α : Type} [Leap.EndStatement.ArenaRecord α] {a : verified_arena.Arena α} (hwf : ArenaWF a) {i : Nat}
    (h : i < arenaLen a) : ∃ x, arenaCell a i = some x :=
  hwf.cells i h

/-! ### Reading rows -/

variable {ev : env.Environment} {rows : U32 → Option env.Decl}

private theorem slice_get_val {α : Type} {s : Slice α} {i : Usize} {o : Option α}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = Result.ok o) :
    o = s.val[i.val]? := by
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice at h
  dsimp only at h
  unfold core.slice.index.Usize.get at h
  exact (Result.ok_injective h).symm

theorem env_get_opt_rows (h : EnvRows ev rows) (n : U32) :
    env.Environment.get_opt ev n = Result.ok (rows n) := by
  have hm := h.map n
  unfold lookupDeclInMap at hm
  unfold env.Environment.get_opt env.Environment.impl.checking_cache
  have lookup :
      (do
        let m ← lift (alloc.sync.Arc.deref ev.decls)
        let o ← storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
          PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m n
        core.option.Option.map
          (alloc.sync.AsRefArcT.as_ref.Insts.CoreOpsFunctionFnOnceTupleShared0ArcShared0T env.Decl
            alloc.alloc.Global) o ()) = ok (rows n) := by
    simp only [lift, bind_ok, alloc.sync.Arc.deref, hm]
    cases rows n <;>
      simp [core.option.Option.map, alloc.sync.AsRefArcT.as_ref.Insts.CoreOpsFunctionFnOnceTupleShared0ArcShared0T.call_once]
  cases hc : ev.checking_cache with
  | none =>
    simpa only [core.option.Option.as_deref, core.option.Option.and_then, bind_ok] using lookup
  | some c =>
    simp only [core.option.Option.as_deref, bind_ok, core.option.Option.and_then,
      env.Environment.get_opt.closure.Insts.CoreOpsFunctionFnOnceTupleShared0CheckingCacheOptionShared1SliceOptionArcDecl.call_once]
    cases hd : (alloc.sync.Arc.deref c).dense_decls with
    | none => simpa only [hd, core.option.Option.as_deref, bind_ok] using lookup
    | some ds =>
      have hrow := h.dense c ds hc hd n
      simp only [bind_ok, lift]
      have hg : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option (alloc.sync.Arc env.Decl)))
          (alloc.vec.Vec.deref ds) (UScalar.cast .Usize n) = ok (ds.val[n.val]?) := by
        unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
        simp [alloc.vec.Vec.deref, Slice.from_val]
      rw [hg, bind_ok, ← hrow]
      rcases ds.val[n.val]? with _ | x
      · rfl
      · cases x <;> simp [env.Environment.get_opt.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0OptionArcDeclOptionShared1Decl.call_once, core.option.Option.as_deref, alloc.sync.Arc.deref]

/-- `Environment::get` reads the rows. -/
theorem env_get_rows (h : EnvRows ev rows) (n : U32) (d : env.Decl) :
    env.Environment.get ev n = Result.ok (.Ok d) ↔ rows n = some d := by
  unfold env.Environment.get
  rw [env_get_opt_rows h, bind_ok]
  cases hr : rows n with
  | none =>
    simp only [core.option.Option.ok_or_else, reduceCtorEq, iff_false]
    intro bad
    obtain ⟨_, _, bad⟩ := bind_eq_ok bad
    cases Result.ok_injective bad
  | some raw => simp [core.option.Option.ok_or_else]

/-! ### The engine world's declarations -/

variable {en : nbe.Engine}

theorem view_decl_rows (h : EnvRows en.env rows) (n : U32) (d : env.Decl) :
    nbe.View.decl (engineView en) n = Result.ok (some d) ↔ rows n = some d := by
  simp only [nbe.View.decl, engineView, env_get_opt_rows h, Result.ok.injEq]

theorem engineWorld_decl_rows (h : EnvRows en.env rows) (n : U32) :
    (engineWorld en).decl n = (rows n).map declInfo := by
  classical
  simp only [engineWorld]
  split
  · rename_i hex
    rw [(view_decl_rows h n _).mp hex.choose_spec]
    rfl
  · rename_i hex
    cases hit : rows n with
    | none => rfl
    | some d => exact (hex ⟨d, (view_decl_rows h n d).mpr hit⟩).elim

/-- A declaration of the engine world is a row. -/
theorem engineWorld_decl_some (h : EnvRows en.env rows) {n : U32} {di : DeclInfo}
    (hd : (engineWorld en).decl n = some di) : ∃ d, rows n = some d ∧ di = declInfo d := by
  rw [engineWorld_decl_rows h] at hd
  rcases hr : rows n with _ | d
  · rw [hr] at hd; cases hd
  · rw [hr] at hd; cases hd; exact ⟨d, rfl, rfl⟩

private theorem u32_max_eq : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]

theorem type_fits : "type".toByteArray.size ≤ U32.max := by
  rw [String.size_toByteArray, u32_max_eq,
    show "type" = (((("".push 't').push 'y').push 'p').push 'e') from rfl]
  simp only [String.utf8ByteSize_push, String.utf8ByteSize_empty]
  have := Char.utf8Size_le_four 't'; have := Char.utf8Size_le_four 'y'
  have := Char.utf8Size_le_four 'p'; have := Char.utf8Size_le_four 'e'
  omega

/-- A `String` converts to `Str` its bytes, so conversion is injective on texts that fit. -/
theorem strOfString_eq_toStr {a b : String} {x : Str} (hx : StdModel.strOfString a = Result.ok x)
    (hb : b.toByteArray.size ≤ U32.max) : x = toStr b ↔ a = b := by
  unfold StdModel.strOfString at hx
  dsimp only at hx
  split at hx
  · cases Result.ok_injective hx
    rw [toStr_eq b hb]
    constructor
    · intro h
      have hv := congrArg (fun s : Str => s.val.map UScalar.val) h
      have e1 : ∀ (f : UInt8 → U8), (∀ y, (f y).val = y.toNat) → ∀ l : List UInt8,
          (l.map f).map UScalar.val = l.map UInt8.toNat := by
        intro f hf l; rw [List.map_map]; exact List.map_congr_left (fun y _ => hf y)
      simp only [toStrOfLe, Slice.from_val] at hv
      rw [e1 _ (fun _ => rfl), e1 _ (fun _ => rfl)] at hv
      have hl : a.toByteArray.toList = b.toByteArray.toList := by
        have hinj : Function.Injective UInt8.toNat := fun b1 b2 h => by
          rw [← @UInt8.ofNat_toNat b1, ← @UInt8.ofNat_toNat b2, h]
        exact (List.map_injective_iff.mpr hinj) hv
      have hda := byteArray_toList_eq_data_toList a.toByteArray
      have hdb := byteArray_toList_eq_data_toList b.toByteArray
      exact String.toByteArray_inj.mp (ByteArray.ext (Array.ext' (hda.symm.trans (hl.trans hdb))))
    · rintro rfl
      exact Slice.ext _ _ (by
        simp only [Slice.from_val, toStrOfLe]
        exact List.map_congr_left (fun _ _ => UScalar.eq_of_val_eq rfl))
  · simp at hx

/-- Literal conversion is injective on texts that fit. -/
theorem toStr_eq_iff {a b : String} (ha : a.toByteArray.size ≤ U32.max) (hb : b.toByteArray.size ≤ U32.max) :
    toStr a = toStr b ↔ a = b := by
  obtain ⟨x, hx⟩ : ∃ x, StdModel.strOfString a = Result.ok x := by
    unfold StdModel.strOfString
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · rename_i hh
      have hp := Slice.property (toStr a)
      rw [toStr_eq a ha] at hp
      simp only [toStrOfLe, Slice.from_val, List.length_map] at hp hh
      exact absurd hp hh
  rw [← (strOfString_eq_toStr hx ha).mpr rfl]
  exact strOfString_eq_toStr hx hb

/-- A string converted from bytes converts back to the same bytes. -/
theorem strOfString_stringOfStr {x : Str} {text : String} (h : StdModel.stringOfStr x = Result.ok text) :
    StdModel.strOfString text = Result.ok x := by
  unfold StdModel.stringOfStr at h
  split at h
  · rename_i text' htx
    cases Result.ok_injective h
    unfold String.fromUTF8? at htx
    split at htx
    · cases htx
      unfold StdModel.strOfString
      have hbytes : (String.fromUTF8 ⟨(x.val.map fun b => UInt8.ofNat b.val).toArray⟩ ‹_›).toByteArray.toList.map
          (fun b => U8.ofNatCore b.toNat (by have := b.toNat_lt; simp only [UScalarTy.U8_numBits_eq]; omega)) =
          x.val := by
        rw [String.fromUTF8_eq_ofByteArray]
        rw [byteArray_toList_eq_data_toList]
        simp only [List.map_map]
        conv_rhs => rw [← List.map_id x.val]
        apply List.map_congr_left
        intro b _
        apply UScalar.eq_of_val_eq
        simp only [Function.comp_apply, id_eq]
        simp [U8.ofNatCore]
      dsimp only
      split
      · congr 1
        exact Slice.ext _ _ (by simp only [Slice.from_val]; exact hbytes)
      · rename_i hh
        exact absurd (by rw [hbytes]; exact x.property) hh
    · cases htx
  · simp at h

private theorem quot_lift_fits : "lift".toByteArray.size ≤ U32.max := by
  rw [String.size_toByteArray, show "lift" = (((("".push 'l').push 'i').push 'f').push 't') from rfl]
  simp only [String.utf8ByteSize_push, String.utf8ByteSize_empty, U32.max, U32.numBits, UScalarTy.numBits]
  have := Char.utf8Size_le_four 'l'
  have := Char.utf8Size_le_four 'i'
  have := Char.utf8Size_le_four 'f'
  have := Char.utf8Size_le_four 't'
  omega

private theorem quot_ind_fits : "ind".toByteArray.size ≤ U32.max := by
  rw [String.size_toByteArray, show "ind" = ((("".push 'i').push 'n').push 'd') from rfl]
  simp only [String.utf8ByteSize_push, String.utf8ByteSize_empty, U32.max, U32.numBits, UScalarTy.numBits]
  have := Char.utf8Size_le_four 'i'
  have := Char.utf8Size_le_four 'n'
  have := Char.utf8Size_le_four 'd'
  omega

private theorem quot_ctor_fits : "ctor".toByteArray.size ≤ U32.max := by
  rw [String.size_toByteArray, show "ctor" = (((("".push 'c').push 't').push 'o').push 'r') from rfl]
  simp only [String.utf8ByteSize_push, String.utf8ByteSize_empty, U32.max, U32.numBits, UScalarTy.numBits]
  have := Char.utf8Size_le_four 'c'
  have := Char.utf8Size_le_four 't'
  have := Char.utf8Size_le_four 'o'
  have := Char.utf8Size_le_four 'r'
  omega

/-- A view reads the row class when its metadata comes from the environment, or when it reads
the declaration map directly. -/
theorem view_class_with_rows {ev : env.Environment} {rows : U32 → Option env.Decl} {vw : nbe.View}
    (table : EnvRows ev rows) (n : U32)
    (quotients : ∀ d q, rows n = some d → d.kind = .Quot q → ∃ x, StdModel.strOfString q = .ok x)
    (envEq : vw.env = ev)
    (metadata : vw.decl_meta.val = [] ∨ ∃ c v, ev.checking_cache = some c ∧
      c.decl_meta = some v ∧ vw.decl_meta.val = v.val) :
    nbe.View.class vw n = .ok (classOf ((rows n).map declInfo)) := by
  have lookup := table.map n
  unfold lookupDeclInMap at lookup
  unfold nbe.View.class
  simp only [core.slice.Slice.is_empty, Slice.length, List.length_eq_zero_iff, bind_ok, decide_eq_true_eq]
  by_cases empty : vw.decl_meta.val = []
  · simp only [empty, ↓reduceIte, env.Environment.impl.decls, envEq, bind_ok, alloc.sync.Arc.deref, lookup]
    cases row : rows n with
    | none => simp [core.option.Option.map, classOf]
    | some d =>
      simp only [core.option.Option.map,
        nbe.View.class.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2ArcDeclShared3Kind.call_once,
        alloc.sync.Arc.deref, lift, bind_ok, bind_tc_ok]
      cases tag : d.kind with
      | Quot q =>
        obtain ⟨text, rendered⟩ := quotients d q row tag
        have strEq : ∀ a b : Str, Str.Insts.CoreCmpPartialEqStr.eq a b = .ok (decide (a = b)) := by
          intro a b
          unfold Str.Insts.CoreCmpPartialEqStr.eq
          rfl
        simp only [alloc.string.String.as_str, rendered, bind_ok, strEq, decide_eq_true_eq,
          Option.map_some, classOf, declInfo, tag,
          strOfString_eq_toStr (b := "lift") rendered quot_lift_fits,
          strOfString_eq_toStr (b := "ind") rendered quot_ind_fits,
          strOfString_eq_toStr (b := "ctor") rendered quot_ctor_fits]
        by_cases onLift : q = "lift" <;> by_cases onInd : q = "ind" <;>
          by_cases onCtor : q = "ctor" <;> simp [onLift, onInd, onCtor]
      | _ => simp [classOf, declInfo, tag]
  · have ⟨cache, ms, cached, data, exactSlice⟩ := metadata.resolve_left empty
    have notEmpty : ms.val ≠ [] := by simpa only [exactSlice] using empty
    simp only [notEmpty, ↓reduceIte, lift, bind_ok,
      core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, exactSlice, U32.cast_Usize_val_eq]
    cases read : ms.val[n.val]? with
    | none =>
      rw [table.metaAbsent cache ms cached data n read]
      simp [core.option.Option.map_or, classOf]
      rfl
    | some m =>
      have classEq := table.metaClass cache ms cached data n m read
      simp only [core.option.Option.map_or,
        nbe.View.class.closure.Insts.CoreOpsFunctionFnOnceTupleShared2DeclMetaU8.call_once, bind_ok]
      rw [← classEq]
      unfold codeClass
      generalize m.class = tag
      split <;> split <;> first | rfl | contradiction

/-- A view with empty metadata reads the class directly from the declaration map. -/
theorem view_class_rows_env (h : EnvRows ev rows) {vw : nbe.View} {n : U32} {c : nbe.Class}
    (hvw : vw.env = ev) (empty : vw.decl_meta.val = [])
    (hc : nbe.View.class vw n = .ok c) :
    c = classOf ((rows n).map declInfo) := by
  have quotients : ∀ d q, rows n = some d → d.kind = .Quot q → ∃ x, StdModel.strOfString q = .ok x := by
    intro d q row tag
    have lookup := h.map n
    unfold lookupDeclInMap at lookup
    unfold nbe.View.class at hc
    simp only [core.slice.Slice.is_empty, Slice.length, empty, List.length_nil, decide_true, ↓reduceIte,
      env.Environment.impl.decls, hvw, bind_ok, alloc.sync.Arc.deref, lookup, row, core.option.Option.map,
      nbe.View.class.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2ArcDeclShared3Kind.call_once,
      lift, bind_tc_ok, tag, alloc.string.String.as_str] at hc
    obtain ⟨text, rendered, _⟩ := bind_eq_ok hc
    exact ⟨text, rendered⟩
  exact Result.ok_injective (hc.symm.trans (view_class_with_rows h n quotients hvw (.inl empty)))

/-- The engine's declaration metadata gives the same class and nonrecursive-structure answers as
reading the environment's declaration map directly. -/
structure DeclMetaAgrees (dm : Slice env.DeclMeta) (ev : env.Environment) : Prop where
  classEq : DeclMetaClassAgrees dm ev
  nonrecEq : ∀ vw₁ vw₂ n, vw₁.env = ev → vw₁.decl_meta = dm →
    vw₂.env = ev → vw₂.decl_meta.val = [] →
    nbe.View.nonrec_structure vw₁ n = nbe.View.nonrec_structure vw₂ n

/-- An engine's view reads the class of the row. -/
theorem view_class_rows (h : EnvRows en.env rows)
    (agreement : DeclMetaAgrees en.decl_meta en.env) {vw : nbe.View} {n : U32} {c : nbe.Class}
    (hvw : nbe.Engine.view en = .ok vw) (hc : nbe.View.class vw n = .ok c) :
    c = classOf ((rows n).map declInfo) := by
  rw [view_eq hvw] at hc
  let direct := { engineView en with decl_meta := alloc.vec.Vec.deref (alloc.vec.Vec.new _) }
  rw [agreement.classEq (engineView en) direct n rfl rfl rfl rfl] at hc
  exact view_class_rows_env h rfl rfl hc




private theorem containsDeclExact {ev : env.Environment} (h : EnvRows ev rows) (n : U32) :
    env.Environment.contains_decl ev n = Result.ok (rows n).isSome := by
  have lookup := h.map n
  unfold lookupDeclInMap at lookup
  unfold env.Environment.contains_decl env.Environment.impl.checking_cache
  cases hCache : ev.checking_cache with
  | none =>
    simp [core.option.Option.as_deref, core.option.Option.and_then, bind_ok, lift,
      alloc.sync.Arc.deref, storage.Map.contains_key, lookup, core.option.Option.is_some]
  | some cache =>
    cases hMeta : cache.decl_meta with
    | none =>
      simp [core.option.Option.as_deref, core.option.Option.and_then, bind_ok, lift,
        env.Environment.contains_decl.closure.Insts.CoreOpsFunctionFnOnceTupleShared0CheckingCacheOptionShared1SliceDeclMeta.call_once,
        alloc.sync.Arc.deref, hMeta, storage.Map.contains_key, lookup, core.option.Option.is_some]
    | some metadata =>
      simp only [core.option.Option.as_deref, core.option.Option.and_then, bind_ok, lift,
        env.Environment.contains_decl.closure.Insts.CoreOpsFunctionFnOnceTupleShared0CheckingCacheOptionShared1SliceDeclMeta.call_once,
        alloc.sync.Arc.deref, hMeta]
      have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice env.DeclMeta)
          (alloc.vec.Vec.deref metadata) (UScalar.cast .Usize n) = Result.ok metadata.val[n.val]? := by
        unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
        simp [alloc.vec.Vec.deref, Slice.from_val]
      rw [read, bind_ok]
      cases cell : metadata.val[n.val]? with
      | none =>
        rw [h.metaAbsent cache metadata hCache hMeta n cell]
        rfl
      | some m =>
        have flag := h.metaPresent cache metadata hCache hMeta n m cell
        simp only [core.option.Option.is_some_and, lift, bind_ok,
          env.Environment.contains_decl.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0DeclMetaBool.call_once]
        exact congrArg Result.ok (Bool.eq_iff_iff.mpr flag)

/-- `Environment::contains_decl` answers whether the name has a row. -/
theorem contains_decl_rows {ev : env.Environment} (h : EnvRows ev rows) {n : U32} {b : Bool}
    (hc : env.Environment.contains_decl ev n = Result.ok b) : b = true ↔ (rows n).isSome := by
  rw [containsDeclExact h n] at hc
  cases Result.ok_injective hc
  rfl

/-- `Environment::contains_decl` answers on every name. -/
theorem contains_decl_total {ev : env.Environment} (h : EnvRows ev rows) (n : U32) :
    ∃ b, env.Environment.contains_decl ev n = Result.ok b := by
  exact ⟨_, containsDeclExact h n⟩

private theorem contains_decl_agrees_rows {ev : env.Environment} {rows : U32 → Option env.Decl}
    (table : EnvRows ev rows) (n : U32) :
    env.Environment.contains_decl ev n = Result.ok (rows n).isSome := by
  have lookup : (do
      let m ← lift (alloc.sync.Arc.deref ev.decls)
      storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash
        core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        (core.borrow.Borrow.Blanket U32) PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m n) =
      Result.ok (rows n).isSome := by
    have read := table.map n
    unfold lookupDeclInMap at read
    unfold storage.Map.contains_key
    simp only [lift, bind_ok, alloc.sync.Arc.deref, read]
    cases rows n <;> rfl
  unfold env.Environment.contains_decl env.Environment.impl.checking_cache
  cases hc : ev.checking_cache with
  | none =>
    simpa only [core.option.Option.as_deref, core.option.Option.and_then, bind_ok] using lookup
  | some c =>
    simp only [core.option.Option.as_deref, bind_ok, core.option.Option.and_then,
      env.Environment.contains_decl.closure.Insts.CoreOpsFunctionFnOnceTupleShared0CheckingCacheOptionShared1SliceDeclMeta.call_once]
    cases hm : (alloc.sync.Arc.deref c).decl_meta with
    | none => simpa only [hm, core.option.Option.as_deref, bind_ok] using lookup
    | some slots =>
      simp only [alloc.sync.Arc.deref, alloc.vec.Vec.deref, lift, bind_ok,
        Leap.Refinement.Models.slice_get_usize_spec, Slice.from_val, cast_usize_val]
      change core.option.Option.is_some_and _ slots.val[n.val]? () = Result.ok (rows n).isSome
      cases hit : slots.val[n.val]? with
      | none =>
        rw [table.metaAbsent c slots hc hm n hit]
        rfl
      | some item =>
        simp only [core.option.Option.is_some_and,
          env.Environment.contains_decl.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0DeclMetaBool.call_once,
          lift, bind_ok]
        cases b : (item.flags &&& 1#u8 != 0#u8) <;> cases existsRow : (rows n).isSome <;> try rfl
        all_goals have good := table.metaPresent c slots hc hm n item hit
                  simp [b, existsRow] at good

theorem class_emptyMeta_agrees {ev ev' : env.Environment} {rows rows' : U32 → Option env.Decl}
    {vw vw' : nbe.View} {n : U32}
    (table : EnvRows ev rows) (table' : EnvRows ev' rows') (atEv : vw.env = ev) (atEv' : vw'.env = ev')
    (empty : vw.decl_meta.val = List.nil) (empty' : vw'.decl_meta.val = List.nil) (same : rows n = rows' n) :
    nbe.View.class vw n = nbe.View.class vw' n := by
  have h := table.map n
  have h' := table'.map n
  unfold lookupDeclInMap at h h'
  unfold nbe.View.class core.slice.Slice.is_empty
  simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok, Slice.length, empty, empty', List.length_nil, decide_true,
    atEv, atEv', h, h', same, ↓reduceIte]

/-- The interned constant heads of a store stay valid when the environment gains rows: their names
keep their rows and so their classes. -/
theorem HeadsTableOK.env_grow {s : nbe.Store} {ev ev' : env.Environment} {t t' : term.Terms}
    {ctx ctx' : synthetic.Context} {rows' : U32 → Option env.Decl}
    (h : HeadsTableOK ⟨s, ev⟩) (hE : EnvOK t ev ctx rows) (hE' : EnvOK t' ev' ctx' rows')
    (hsub : ∀ n d, rows n = some d → rows' n = some d) : HeadsTableOK ⟨s, ev'⟩ := by
  intro k v n ls hp hk
  obtain ⟨c, hv, hc, hd⟩ := h k v n ls hp hk
  have hasRow : (rows n).isSome = true := Result.ok_injective ((contains_decl_agrees_rows hE.table n).symm.trans hd)
  obtain ⟨d, hdn⟩ := Option.isSome_iff_exists.mp hasRow
  have hd' := hsub n d hdn
  refine ⟨c, hv, ?_, ?_⟩
  · intro vw hvw empty
    have same := class_emptyMeta_agrees (vw := { vw with env := ev }) (vw' := vw)
      hE.table hE'.table rfl hvw empty empty (hdn.trans hd'.symm)
    exact same.symm.trans (hc _ rfl empty)
  · rw [contains_decl_agrees_rows hE'.table, hd']
    rfl

open scoped Classical in
/-- A view reads the nonrecursive-structure flag of the row when its metadata comes from the
environment, or when it reads the declaration map directly. -/
theorem view_nonrec_with_rows {vw : nbe.View} (table : EnvRows ev rows)
    (envEq : vw.env = ev)
    (metadata : vw.decl_meta.val = [] ∨ ∃ c v, ev.checking_cache = some c ∧
      c.decl_meta = some v ∧ vw.decl_meta.val = v.val)
    (n : U32) :
    nbe.View.nonrec_structure vw n = .ok (decide (NonrecRow (rows n))) := by
  have lookup := table.map n
  unfold lookupDeclInMap at lookup
  unfold nbe.View.nonrec_structure
  simp only [core.slice.Slice.is_empty, Slice.length, List.length_eq_zero_iff, bind_ok, decide_eq_true_eq]
  by_cases empty : vw.decl_meta.val = []
  · simp only [empty, ↓reduceIte, env.Environment.impl.decls, envEq, bind_ok, alloc.sync.Arc.deref, lookup]
    cases row : rows n with
    | none =>
      simp only [core.option.Option.map, bind_ok, NonrecRow, Result.ok.injEq]
      exact (decide_eq_false_iff_not.mpr id).symm
    | some d =>
      simp only [core.option.Option.map,
        nbe.View.nonrec_structure.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2ArcDeclShared3Kind.call_once,
        alloc.sync.Arc.deref, lift, bind_ok, bind_tc_ok]
      cases tag : d.kind with
      | Inductive np ni ctors rec refl nst all res idx =>
        have length : (alloc.vec.Vec.len ctors).val = ctors.val.length := by simp [alloc.vec.Vec.len]
        have zero : ni.val = 0 ↔ ni = 0#usize :=
          ⟨fun h => UScalar.eq_of_val_eq h, fun h => h ▸ rfl⟩
        have one : alloc.vec.Vec.len ctors = 1#usize ↔ ctors.val.length = 1 := by
          rw [← length]
          exact ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
        by_cases noIndices : ni.val = 0
        · simp only [noIndices]
          cases rec
          · simp [NonrecRow, tag, zero.mp noIndices, one]
            by_cases single : ctors.val.length = 1
            · rw [ite_eq_left single, decide_eq_true single]
            · rw [ite_eq_right single, decide_eq_false_iff_not.mpr single]
          · simp [NonrecRow, tag]
        · cases indices : ni.val with
          | zero => exact (noIndices indices).elim
          | succ m =>
            have notZero : ni ≠ 0#usize := fun h => noIndices (zero.mpr h)
            simp [indices, NonrecRow, tag, notZero]
      | _ => simp [NonrecRow, tag]
  · have ⟨cache, ms, cached, data, exactSlice⟩ := metadata.resolve_left empty
    have nonempty : ms.val ≠ [] := by simpa only [exactSlice] using empty
    simp only [nonempty, ↓reduceIte, lift, bind_ok,
      core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, exactSlice, U32.cast_Usize_val_eq]
    cases read : ms.val[n.val]? with
    | none =>
      rw [table.metaAbsent cache ms cached data n read]
      simp only [core.option.Option.is_some_and, NonrecRow, Result.ok.injEq]
      exact (decide_eq_false_iff_not.mpr id).symm
    | some m =>
      simp only [core.option.Option.is_some_and,
        nbe.View.nonrec_structure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2DeclMetaBool.call_once,
        lift, bind_ok]
      exact congrArg Result.ok (Bool.eq_iff_iff.mpr (by simp [table.metaNonrec cache ms cached data n m read]))

/-- An engine's view can identify a nonrecursive structure only when its row has that shape. -/
theorem view_nonrec_rows (h : EnvRows en.env rows)
    (agreement : DeclMetaAgrees en.decl_meta en.env) {vw : nbe.View} {n : U32}
    (hvw : nbe.Engine.view en = .ok vw) (hc : nbe.View.nonrec_structure vw n = .ok true) :
    NonrecRow (rows n) := by
  classical
  rw [view_eq hvw] at hc
  let direct := { engineView en with decl_meta := alloc.vec.Vec.deref (alloc.vec.Vec.new _) }
  rw [agreement.nonrecEq (engineView en) direct n rfl rfl rfl rfl,
    view_nonrec_with_rows h rfl (.inl rfl)] at hc
  exact of_decide_eq_true (Result.ok_injective hc)

/-! ### `WorldMatches` fields of the environment -/

theorem engineWorld_cls (h : EnvRows en.env rows) (agreement : DeclMetaAgrees en.decl_meta en.env) :
    ∀ (vw : nbe.View) (n : U32) (c : nbe.Class),
      nbe.Engine.view en = Result.ok vw → nbe.View.class vw n = Result.ok c → c = (engineWorld en).cls n := by
  intro vw n c hvw hc
  rw [World.cls, engineWorld_decl_rows h]
  exact view_class_rows h agreement hvw hc

theorem engineWorld_nonrecStructure (h : EnvRows en.env rows)
    (agreement : DeclMetaAgrees en.decl_meta en.env) :
    ∀ (vw : nbe.View) (n : U32), nbe.Engine.view en = Result.ok vw →
      nbe.View.nonrec_structure vw n = Result.ok true → NonrecStructure (engineWorld en) n := by
  intro vw n hvw hc
  have hn := view_nonrec_rows h agreement hvw hc
  rcases hr : rows n with _ | d
  · rw [hr] at hn; exact hn.elim
  · rw [hr] at hn
    obtain ⟨np, ctors, refl, nst, all, res, idx, hk, hl⟩ := hn
    exact ⟨declInfo d, np, ctors, refl, nst, all, res, idx,
      by rw [engineWorld_decl_rows h, hr]; rfl, hk, hl⟩

variable {ctx : synthetic.Context}

theorem engineWorld_indResLevel (h : EnvOK en.t en.env ctx rows) (hw : LevelArenaWF en.t.u.levels) :
    ∀ (n : U32) (d : DeclInfo) (np ni : Usize) (ctors : alloc.vec.Vec U32)
      (rec refl : Bool) (nst : Usize) (all : alloc.vec.Vec U32) (resLvl : U32) (idx : U32),
      (engineWorld en).decl n = some d → d.kind = .Inductive np ni ctors rec refl nst all resLvl idx →
      resLvl.val < arenaLen en.t.u.levels ∧ ((engineWorld en).level resLvl).isSome := by
  intro n d np ni ctors rec refl nst all resLvl idx hd hk
  obtain ⟨d', hr, rfl⟩ := engineWorld_decl_some h.table hd
  have hlt := h.resLevel n d' np ni ctors rec refl nst all resLvl idx hr hk
  obtain ⟨u, hu⟩ := lvlEval_exists hw _ resLvl rfl hlt
  exact ⟨hlt, by rw [engineWorld_level.mpr hu]; rfl⟩

theorem not_hasFree_of_closed {e : U32} (hc : TermClosed en.t e) : ¬ HasFree (engineWorld en) e := by
  obtain ⟨raw, hr, h0⟩ := hc
  intro hf
  have := hasFree_raw (W := engineWorld en) (nodes := termCell en.t.scope) (fun _ _ h => h) hf hr
  omega

theorem engineWorld_declNoFree (h : EnvOK en.t en.env ctx rows) :
    ∀ (n : U32) (d : DeclInfo), (engineWorld en).decl n = some d →
      ¬ HasFree (engineWorld en) d.ty ∧
      (∀ val hints, d.kind = .Definition val hints → ¬ HasFree (engineWorld en) val) ∧
      (∀ np ni nm nmin rules k ind r, d.kind = .Recursor np ni nm nmin rules k ind →
        r ∈ rules.val → ¬ HasFree (engineWorld en) r.rhs) := by
  intro n d hd
  obtain ⟨d', hr, rfl⟩ := engineWorld_decl_some h.table hd
  exact ⟨not_hasFree_of_closed (h.tyClosed n d' hr),
    fun val hints hk => not_hasFree_of_closed (h.valueClosed n d' val hints hr hk).toTermClosed,
    fun np ni nm nmin rules k ind r hk hm =>
      not_hasFree_of_closed (h.rhsClosed n d' np ni nm nmin rules k ind r hr hk hm)⟩

theorem engineWorld_ctorFieldsFitU32 (h : EnvOK en.t en.env ctx rows) :
    ∀ (c : U32) (cd : DeclInfo) (parent : U32) (cparams fields : Usize),
      (engineWorld en).decl c = some cd → cd.kind = .Constructor parent cparams fields →
      fields.val ≤ 2 ^ 32 := by
  intro c cd parent cparams fields hd hk
  obtain ⟨d', hr, rfl⟩ := engineWorld_decl_some h.table hd
  exact h.ctorFields c d' parent cparams fields hr hk

/-- `Engine::known` of a slot holding what its name resolves to returns that slot's declared
constant. -/
theorem engine_known_rows (h : EnvRows en.env rows) {k : Option U32} {what : Str} {n : U32}
    {en' : nbe.Engine}
    (hres : synthetic.resolve en.env en.context what = Result.ok k)
    (hkn : nbe.Engine.impl.known en k what = Result.ok (.Ok n, en')) :
    k = some n ∧ ∃ d, rows n = some d := by
  cases k with
  | none =>
    unfold nbe.Engine.impl.known at hkn
    simp only [synthetic.require, hres, bind_ok, core.option.Option.ok_or_else] at hkn
    unwind hkn
    cases (Prod.mk.inj (Result.ok_injective hkn)).1
  | some m =>
    unfold nbe.Engine.impl.known nbe.Engine.decl at hkn
    simp only [env_get_opt_rows h m, bind_ok] at hkn
    cases row : rows m with
    | none =>
      rw [row] at hkn
      unwind hkn
      cases (Prod.mk.inj (Result.ok_injective hkn)).1
    | some d =>
      simp only [row, bind_ok] at hkn
      cases Result.ok_injective hkn
      exact ⟨rfl, d, row⟩

theorem engineWorld_knownReserved (h : EnvOK en.t en.env en.context rows)
    (hK : KnownOK en.env en.context en.known) :
    ∀ (k : Option U32) (what : Str) (n : U32) (en' : nbe.Engine),
      (k = en.known.nat ∧ what = toStr "Nat" ∨
       k = en.known.nat_zero ∧ what = toStr "Nat.zero" ∨
       k = en.known.nat_succ ∧ what = toStr "Nat.succ" ∨
       k = en.known.bool_true ∧ what = toStr "Bool.true" ∨
       k = en.known.bool_false ∧ what = toStr "Bool.false") →
      nbe.Engine.impl.known en k what = Result.ok (.Ok n, en') →
      (engineWorld en).ReservedSafe k n := by
  intro k what n en' hpair hkn
  have hmem : (k, what) ∈ knownSlots en.known ∧ what ∈ reservedTexts := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [knownSlots, reservedTexts]
  have hres := hK k what hmem.1
  obtain ⟨rfl, d, hr⟩ := engine_known_rows h.table hres hkn
  exact ⟨rfl, declInfo d, by rw [engineWorld_decl_rows h.table, hr]; rfl,
    h.reservedResolved hmem.2 hres hr⟩

theorem engineWorld_knownDecl (h : EnvRows en.env rows) (hK : KnownOK en.env en.context en.known) :
    ∀ (k : Option U32) (what : Str) (n : U32) (en' : nbe.Engine),
      (k = en.known.string ∧ what = toStr "String" ∨
       k = en.known.string_of_list ∧ what = toStr "String.ofList" ∨
       k = en.known.char_ ∧ what = toStr "Char" ∨
       k = en.known.char_of_nat ∧ what = toStr "Char.ofNat" ∨
       k = en.known.list ∧ what = toStr "List" ∨
       k = en.known.list_nil ∧ what = toStr "List.nil" ∨
       k = en.known.list_cons ∧ what = toStr "List.cons") →
      nbe.Engine.impl.known en k what = Result.ok (.Ok n, en') →
      (engineWorld en).Known k n := by
  intro k what n en' hpair hkn
  have hmem : (k, what) ∈ knownSlots en.known := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> simp [knownSlots]
  obtain ⟨rfl, d, hr⟩ := engine_known_rows h (hK k what hmem) hkn
  exact ⟨rfl, by rw [engineWorld_decl_rows h, hr]; rfl⟩

end Layered.Check
