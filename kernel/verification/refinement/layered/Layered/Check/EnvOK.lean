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

/-- The class `View::class` reads off a `DeclMeta` class code (`nbe.rs:1000-1010`). -/
def codeClass (c : U8) : nbe.Class :=
  match c with
  | 1#uscalar => .Definition
  | 2#uscalar => .Recursor
  | 3#uscalar => .Constructor
  | 4#uscalar => .Inductive
  | 5#uscalar => .QuotLift
  | 6#uscalar => .QuotInd
  | 7#uscalar => .QuotMk
  | _ => .Opaque

/-- A non-recursive inductive of one constructor and no indices (`nbe.rs:1363-1368`). -/
def NonrecRow : Option env.Decl → Prop
  | some d => ∃ np ctors refl nst all res idx,
      d.kind = .Inductive np 0#usize ctors false refl nst all res idx ∧ ctors.val.length = 1
  | none => False

/-- `rows` is the declaration map of `env`, and the checking tables agree with it. -/
structure EnvRows (ev : env.Environment) (rows : U32 → Option env.Decl) : Prop where
  map : ∀ n, lookupDeclInMap ev.decls n = ok (rows n)
  names : ∀ n d, rows n = some d → d.name = n
  dense : ∀ c ds, ev.checking_cache = some c → c.dense_decls = some ds →
    ∀ n : U32, (ds.val[n.val]?).join = rows n
  metaAbsent : ∀ c ms, ev.checking_cache = some c → c.decl_meta = some ms →
    ∀ n : U32, ms.val[n.val]? = none → rows n = none
  metaClass : ∀ c ms, ev.checking_cache = some c → c.decl_meta = some ms →
    ∀ (n : U32) m, ms.val[n.val]? = some m → codeClass m.«class» = classOf ((rows n).map declInfo)
  metaNonrec : ∀ c ms, ev.checking_cache = some c → c.decl_meta = some ms →
    ∀ (n : U32) m, ms.val[n.val]? = some m → (((m.flags &&& 2#u8) != 0#u8) = true ↔ NonrecRow (rows n))
  metaPresent : ∀ c ms, ev.checking_cache = some c → c.decl_meta = some ms →
    ∀ (n : U32) m, ms.val[n.val]? = some m → (((m.flags &&& 1#u8) != 0#u8) = true ↔ (rows n).isSome)

/-- Term `e` of the store is closed: it reads a raw term with no free variable. -/
def TermClosed (t : term.Terms) (e : U32) : Prop :=
  ∃ raw, RawTermDenotes (arenaCell t.scope.nodes) e raw ∧ raw.freeBound = 0

/-- The reserved names whose rows `builtins::validate` requires to be safe and which native
results and numerals name (`builtins.rs:68-77`). -/
def reservedTexts : List Str :=
  [toStr "Nat", toStr "Nat.zero", toStr "Nat.succ", toStr "Bool.true", toStr "Bool.false"]

/-- The environment invariant. -/
structure EnvOK (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context)
    (rows : U32 → Option env.Decl) : Prop where
  table : EnvRows ev rows
  tyClosed : ∀ n d, rows n = some d → TermClosed t d.ty
  valueClosed : ∀ n d val hints, rows n = some d → d.kind = .Definition val hints → TermClosed t val
  rhsClosed : ∀ n d np ni nm nmin rules k ind r, rows n = some d →
    d.kind = .Recursor np ni nm nmin rules k ind → r ∈ rules.val → TermClosed t r.rhs
  resLevel : ∀ n d np ni ctors rec refl nst all res idx, rows n = some d →
    d.kind = .Inductive np ni ctors rec refl nst all res idx → res.val < arenaLen t.u.levels
  ctorFields : ∀ n d parent cparams fields, rows n = some d →
    d.kind = .Constructor parent cparams fields → fields.val ≤ 2 ^ 32
  reservedSafe : ∀ n d text, rows n = some d → arenaCell ev.names n.val = some text → text ∈ reservedTexts →
    d.unsafe_ = false ∧ d.«partial» = false
  reservedNamed : ∀ text n, text ∈ reservedTexts → synthetic.resolve ev ctx text = ok (some n) →
    arenaCell ev.names n.val = some text
  rowsNamed : ∀ n d, rows n = some d → n.val < arenaLen ev.names
  namesWF : InMemoryArenaWF ev.names
  quotKind : ∀ n d q, rows n = some d → d.kind = .Quot q → ∃ x, StdModel.strOfString q = ok x

/-- A row that a reserved name resolves to is safe. -/
theorem EnvOK.reservedResolved {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (h : EnvOK t ev ctx rows) {text : Str} {n : U32} {d : env.Decl}
    (ht : text ∈ reservedTexts) (hr : synthetic.resolve ev ctx text = ok (some n)) (hd : rows n = some d) :
    d.unsafe_ = false ∧ d.«partial» = false :=
  h.reservedSafe n d text hd (h.reservedNamed text n ht hr) ht

/-- Every position below the length of an in-memory arena holds a cell. -/
theorem arenaCell_of_lt {α : Type} {a : verified_arena.Arena α} (hwf : InMemoryArenaWF a) {i : Nat}
    (h : i < arenaLen a) : ∃ x, arenaCell a i = some x := by
  rw [arenaCell_eq_append hwf]
  exact ⟨_, List.getElem?_eq_getElem (by simp only [List.length_append, ← hwf.baseLen]; exact h)⟩

/-- Each known constant's slot with the name it resolves (`nbe::Known::resolved`). -/
def knownSlots (k : nbe.Known) : List (Option U32 × Str) :=
  [(k.nat, toStr "Nat"), (k.nat_zero, toStr "Nat.zero"), (k.nat_succ, toStr "Nat.succ"),
   (k.string, toStr "String"), (k.string_of_list, toStr "String.ofList"), (k.char_, toStr "Char"),
   (k.char_of_nat, toStr "Char.ofNat"), (k.list, toStr "List"), (k.list_nil, toStr "List.nil"),
   (k.list_cons, toStr "List.cons"), (k.bool_true, toStr "Bool.true"),
   (k.bool_false, toStr "Bool.false")]

/-- Every known constant is what its name resolves to. -/
def KnownOK (ev : env.Environment) (ctx : synthetic.Context) (known : nbe.Known) : Prop :=
  ∀ slot text, (slot, text) ∈ knownSlots known → synthetic.resolve ev ctx text = ok slot

/-! ### Reading rows -/

variable {ev : env.Environment} {rows : U32 → Option env.Decl}

private theorem slice_get_val {α : Type} {s : Slice α} {i : Usize} {o : Option α}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = ok o) :
    o = s.val[i.val]? := by
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice at h
  dsimp only at h
  unfold core.slice.index.Usize.get at h
  exact (Result.ok_injective h).symm

private theorem err_ne_ok {α : Type} {x : Result α} {d : env.Decl}
    (h : (do let e ← x; ok (core.result.Result.Err (T := env.Decl) e)) = ok (.Ok d)) : False := by
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h

/-- `Environment::get` reads the rows. -/
theorem env_get_rows (h : EnvRows ev rows) (n : U32) (d : env.Decl) :
    env.Environment.get ev n = ok (.Ok d) ↔ rows n = some d := by
  have hm := h.map n
  unfold lookupDeclInMap at hm
  unfold env.Environment.get env.Environment.impl.checking_cache
  have key :
      ((do
        let o3 ← core.option.Option.map
          (alloc.sync.AsRefArcT.as_ref.Insts.CoreOpsFunctionFnOnceTupleShared0ArcShared0T env.Decl
            alloc.alloc.Global) (rows n) ()
        core.option.Option.ok_or_else
          env.Environment.get.closure_3.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic o3 (ev, n)) =
        ok (.Ok d)) ↔ rows n = some d := by
    rcases rows n with _ | d0
    · simp only [core.option.Option.map, core.option.Option.ok_or_else, bind_ok, reduceCtorEq, iff_false]
      exact err_ne_ok
    · simp [core.option.Option.map, core.option.Option.ok_or_else,
        alloc.sync.AsRefArcT.as_ref.Insts.CoreOpsFunctionFnOnceTupleShared0ArcShared0T.call_once, eq_comm]
  cases hc : ev.checking_cache with
  | none =>
    simp only [core.option.Option.as_deref, core.option.Option.and_then, bind_ok, lift,
      alloc.sync.Arc.deref, hm]
    exact key
  | some c =>
    simp only [core.option.Option.as_deref, bind_ok, core.option.Option.and_then,
      env.Environment.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared0CheckingCacheOptionShared1SliceOptionArcDecl.call_once]
    cases hd : (alloc.sync.Arc.deref c).dense_decls with
    | none =>
      simp only [bind_ok, lift, alloc.sync.Arc.deref, hm]
      exact key
    | some ds =>
      have hrow := h.dense c ds hc hd n
      simp only [bind_ok, lift]
      have hg : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option (alloc.sync.Arc env.Decl)))
          (alloc.vec.Vec.deref ds) (UScalar.cast UScalarTy.Usize n) = ok (ds.val[n.val]?) := by
        unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
        simp [alloc.vec.Vec.deref, Slice.from_val]
      rw [hg, bind_ok]
      rcases hx : ds.val[n.val]? with _ | x
      · rw [hx] at hrow
        simp only [Option.join_none] at hrow
        rw [← hrow]
        simp only [core.option.Option.ok_or_else, bind_ok, reduceCtorEq, iff_false]
        exact err_ne_ok
      · rw [hx] at hrow
        simp only [Option.join_some] at hrow
        rw [← hrow]
        simp only [bind_ok,
          env.Environment.get.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0OptionArcDeclOptionShared1Decl.call_once,
          core.option.Option.as_deref]
        rcases x with _ | x
        · simp only [bind_ok, core.option.Option.ok_or_else, reduceCtorEq, iff_false]
          exact err_ne_ok
        · simp [core.option.Option.ok_or_else, alloc.sync.Arc.deref, eq_comm]

/-! ### The engine world's declarations -/

variable {en : nbe.Engine}

theorem view_decl_rows (h : EnvRows en.env rows) (n : U32) (d : env.Decl) :
    nbe.View.decl (engineView en) n = ok (.Ok d) ↔ rows n = some d := by
  rw [← env_get_rows h n d]
  unfold nbe.View.decl
  constructor
  · intro hv
    obtain ⟨r, hr, hv⟩ := bind_eq_ok hv
    cases r with
    | Ok val => cases Result.ok_injective hv; exact hr
    | Err e =>
      obtain ⟨_, _, hv⟩ := bind_eq_ok hv
      cases Result.ok_injective hv
  · intro hg
    simp only [engineView, hg, bind_ok]

theorem engineWorld_decl_rows (h : EnvRows en.env rows) (n : U32) :
    (engineWorld en).decl n = (rows n).map declInfo := by
  classical
  simp only [engineWorld]
  split
  · rename_i hex
    have hr := (view_decl_rows h n _).mp hex.choose_spec
    rw [hr]; rfl
  · rename_i hex
    rcases hr : rows n with _ | d
    · rfl
    · exact absurd ⟨d, (view_decl_rows h n d).mpr hr⟩ hex

/-- A declaration of the engine world is a row. -/
theorem engineWorld_decl_some (h : EnvRows en.env rows) {n : U32} {di : DeclInfo}
    (hd : (engineWorld en).decl n = some di) : ∃ d, rows n = some d ∧ di = declInfo d := by
  rw [engineWorld_decl_rows h] at hd
  rcases hr : rows n with _ | d
  · rw [hr] at hd; cases hd
  · rw [hr] at hd; cases hd; exact ⟨d, rfl, rfl⟩

private theorem u32_max_eq : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]

private theorem lift_fits : "lift".toByteArray.size ≤ U32.max := by
  rw [String.size_toByteArray, u32_max_eq,
    show "lift" = (((("".push 'l').push 'i').push 'f').push 't') from rfl]
  simp only [String.utf8ByteSize_push, String.utf8ByteSize_empty]
  have := Char.utf8Size_le_four 'l'; have := Char.utf8Size_le_four 'i'
  have := Char.utf8Size_le_four 'f'; have := Char.utf8Size_le_four 't'
  omega

private theorem ind_fits : "ind".toByteArray.size ≤ U32.max := by
  rw [String.size_toByteArray, u32_max_eq, show "ind" = ((("".push 'i').push 'n').push 'd') from rfl]
  simp only [String.utf8ByteSize_push, String.utf8ByteSize_empty]
  have := Char.utf8Size_le_four 'i'; have := Char.utf8Size_le_four 'n'
  have := Char.utf8Size_le_four 'd'
  omega

theorem ctor_fits : "ctor".toByteArray.size ≤ U32.max := by
  rw [String.size_toByteArray, u32_max_eq,
    show "ctor" = (((("".push 'c').push 't').push 'o').push 'r') from rfl]
  simp only [String.utf8ByteSize_push, String.utf8ByteSize_empty]
  have := Char.utf8Size_le_four 'c'; have := Char.utf8Size_le_four 't'
  have := Char.utf8Size_le_four 'o'; have := Char.utf8Size_le_four 'r'
  omega

theorem type_fits : "type".toByteArray.size ≤ U32.max := by
  rw [String.size_toByteArray, u32_max_eq,
    show "type" = (((("".push 't').push 'y').push 'p').push 'e') from rfl]
  simp only [String.utf8ByteSize_push, String.utf8ByteSize_empty]
  have := Char.utf8Size_le_four 't'; have := Char.utf8Size_le_four 'y'
  have := Char.utf8Size_le_four 'p'; have := Char.utf8Size_le_four 'e'
  omega

/-- A `String` converts to `Str` its bytes, so conversion is injective on texts that fit. -/
theorem strOfString_eq_toStr {a b : String} {x : Str} (hx : StdModel.strOfString a = ok x)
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
  obtain ⟨x, hx⟩ : ∃ x, StdModel.strOfString a = ok x := by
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
theorem strOfString_stringOfStr {x : Str} {text : String} (h : StdModel.stringOfStr x = ok text) :
    StdModel.strOfString text = ok x := by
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

private theorem str_eq_val {a b : Str} :
    Str.Insts.CoreCmpPartialEqStr.eq a b = ok (decide (a = b)) := by
  unfold Str.Insts.CoreCmpPartialEqStr.eq; rfl

private theorem kind_class (k : env.Kind) (c : nbe.Class)
    (h : (match k with
      | env.Kind.Definition _ _ => ok nbe.Class.Definition
      | env.Kind.Inductive _ _ _ _ _ _ _ _ _ => ok nbe.Class.Inductive
      | env.Kind.Constructor _ _ _ => ok nbe.Class.Constructor
      | env.Kind.Recursor _ _ _ _ _ _ _ => ok nbe.Class.Recursor
      | env.Kind.Quot kind => do
        let s ← alloc.string.String.as_str kind
        let b ← Str.Insts.CoreCmpPartialEqStr.eq s (toStr "lift")
        if b then ok nbe.Class.QuotLift
        else
          let b1 ← Str.Insts.CoreCmpPartialEqStr.eq s (toStr "ind")
          if b1 then ok nbe.Class.QuotInd
          else
            let b2 ← Str.Insts.CoreCmpPartialEqStr.eq s (toStr "ctor")
            if b2 then ok nbe.Class.QuotMk else ok nbe.Class.Opaque
      | _ => ok nbe.Class.Opaque : Result nbe.Class) = ok c) (d : env.Decl) (hk : d.kind = k) :
    c = classOf (some (declInfo d)) := by
  simp only [classOf, declInfo, hk]
  cases k with
  | Quot q =>
    simp only [alloc.string.String.as_str] at h
    obtain ⟨x, hx, h⟩ := bind_eq_ok h
    simp only [str_eq_val, bind_ok] at h
    have e1 := strOfString_eq_toStr hx (b := "lift") lift_fits
    have e2 := strOfString_eq_toStr hx (b := "ind") ind_fits
    have e3 := strOfString_eq_toStr hx (b := "ctor") ctor_fits
    by_cases h1 : q = "lift"
    · simp only [e1.mpr h1, decide_true, ↓reduceIte] at h; cases Result.ok_injective h; simp [h1]
    · have n1 : ¬ x = toStr "lift" := fun h' => h1 (e1.mp h')
      simp only [n1, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : q = "ind"
      · simp only [e2.mpr h2, decide_true, ↓reduceIte] at h; cases Result.ok_injective h; simp [h2]
      · have n2 : ¬ x = toStr "ind" := fun h' => h2 (e2.mp h')
        simp only [n2, decide_false, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h3 : q = "ctor"
        · simp only [e3.mpr h3, decide_true, ↓reduceIte] at h; cases Result.ok_injective h; simp [h3]
        · have n3 : ¬ x = toStr "ctor" := fun h' => h3 (e3.mp h')
          simp only [n3, decide_false, Bool.false_eq_true, ↓reduceIte] at h
          cases Result.ok_injective h; simp [h1, h2, h3]
  | _ => cases Result.ok_injective h; rfl

/-- `View::class` on a view of an environment reads the class of the row. -/
theorem view_class_rows_env (h : EnvRows ev rows) {vw : nbe.View} {n : U32} {c : nbe.Class}
    (hvw : vw.env = ev) (hc : nbe.View.class vw n = ok c) :
    c = classOf ((rows n).map declInfo) := by
  unfold nbe.View.class env.Environment.impl.checking_cache at hc
  rw [hvw] at hc
  have hm := h.map n
  unfold lookupDeclInMap at hm
  have mapBranch : ∀ c', (do
      let m ← env.Environment.impl.decls ev
      let o2 ← storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash
        core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        (core.borrow.Borrow.Blanket U32) m n
      let o3 ← core.option.Option.map
        nbe.View.class.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2ArcDeclShared3Kind o2 ()
      match o3 with
      | none => ok nbe.Class.Opaque
      | some k =>
        match k with
        | env.Kind.Definition _ _ => ok nbe.Class.Definition
        | env.Kind.Inductive _ _ _ _ _ _ _ _ _ => ok nbe.Class.Inductive
        | env.Kind.Constructor _ _ _ => ok nbe.Class.Constructor
        | env.Kind.Recursor _ _ _ _ _ _ _ => ok nbe.Class.Recursor
        | env.Kind.Quot kind => do
          let s ← alloc.string.String.as_str kind
          let b ← Str.Insts.CoreCmpPartialEqStr.eq s (toStr "lift")
          if b then ok nbe.Class.QuotLift
          else
            let b1 ← Str.Insts.CoreCmpPartialEqStr.eq s (toStr "ind")
            if b1 then ok nbe.Class.QuotInd
            else
              let b2 ← Str.Insts.CoreCmpPartialEqStr.eq s (toStr "ctor")
              if b2 then ok nbe.Class.QuotMk else ok nbe.Class.Opaque
        | _ => ok nbe.Class.Opaque : Result nbe.Class) = ok c' → c' = classOf ((rows n).map declInfo) := by
    intro c' hc'
    simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok, hm] at hc'
    rcases hr : rows n with _ | d
    · rw [hr] at hc'
      simp only [core.option.Option.map, bind_ok] at hc'
      cases Result.ok_injective hc'; rfl
    · rw [hr] at hc'
      simp only [core.option.Option.map, lift, alloc.sync.Arc.deref, bind_ok,
        nbe.View.class.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2ArcDeclShared3Kind.call_once] at hc'
      simp only [bind_tc_ok, bind_ok] at hc'
      exact kind_class d.kind c' hc' d rfl
  cases hcc : ev.checking_cache with
  | none =>
    simp only [hcc, core.option.Option.as_deref, core.option.Option.and_then, bind_ok] at hc
    exact mapBranch c hc
  | some cc =>
    simp only [hcc, core.option.Option.as_deref, bind_ok,
      core.option.Option.and_then,
      nbe.View.class.closure.Insts.CoreOpsFunctionFnOnceTupleShared2CheckingCacheOptionShared3SliceDeclMeta.call_once] at hc
    cases hms : (alloc.sync.Arc.deref cc).decl_meta with
    | none =>
      simp only [hms, bind_ok] at hc
      exact mapBranch c hc
    | some ms =>
      simp only [hms, bind_ok, lift] at hc
      have hg : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice env.DeclMeta)
          (alloc.vec.Vec.deref ms) (UScalar.cast UScalarTy.Usize n) = ok (ms.val[n.val]?) := by
        unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
        simp [alloc.vec.Vec.deref, Slice.from_val]
      rw [hg, bind_ok] at hc
      rcases hx : ms.val[n.val]? with _ | m
      · rw [hx] at hc
        simp only [core.option.Option.map_or, bind_ok] at hc
        cases Result.ok_injective hc
        rw [h.metaAbsent cc ms hcc hms n hx]; rfl
      · rw [hx] at hc
        simp only [core.option.Option.map_or, bind_ok,
          nbe.View.class.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2DeclMetaU8.call_once] at hc
        rw [← h.metaClass cc ms hcc hms n m hx]
        revert hc
        generalize m.«class» = x
        intro hc
        split at hc <;> cases Result.ok_injective hc
        all_goals first
          | rfl
          | (unfold codeClass; split <;> first | rfl | (exfalso; simp_all))

/-- `View::class` reads the class of the row. -/
theorem view_class_rows (h : EnvRows en.env rows) {vw : nbe.View} {n : U32} {c : nbe.Class}
    (hvw : nbe.Engine.view en = ok vw) (hc : nbe.View.class vw n = ok c) :
    c = classOf ((rows n).map declInfo) :=
  view_class_rows_env h (by rw [view_eq hvw]; rfl) hc

private theorem kind_class_total (k : env.Kind)
    (hq : ∀ q, k = .Quot q → ∃ x, StdModel.strOfString q = ok x) :
    ∃ c, (match k with
      | env.Kind.Definition _ _ => ok nbe.Class.Definition
      | env.Kind.Inductive _ _ _ _ _ _ _ _ _ => ok nbe.Class.Inductive
      | env.Kind.Constructor _ _ _ => ok nbe.Class.Constructor
      | env.Kind.Recursor _ _ _ _ _ _ _ => ok nbe.Class.Recursor
      | env.Kind.Quot kind => do
        let s ← alloc.string.String.as_str kind
        let b ← Str.Insts.CoreCmpPartialEqStr.eq s (toStr "lift")
        if b then ok nbe.Class.QuotLift
        else
          let b1 ← Str.Insts.CoreCmpPartialEqStr.eq s (toStr "ind")
          if b1 then ok nbe.Class.QuotInd
          else
            let b2 ← Str.Insts.CoreCmpPartialEqStr.eq s (toStr "ctor")
            if b2 then ok nbe.Class.QuotMk else ok nbe.Class.Opaque
      | _ => ok nbe.Class.Opaque : Result nbe.Class) = ok c := by
  cases k with
  | Quot q =>
    obtain ⟨x, hx⟩ := hq q rfl
    simp only [alloc.string.String.as_str, hx, bind_ok, str_eq_val]
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · split <;> exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

/-- `View::class` answers on every name of an environment with the invariant. -/
theorem view_class_total {t : term.Terms} {ctx : synthetic.Context} (h : EnvOK t ev ctx rows) {vw : nbe.View}
    (hvw : vw.env = ev) (n : U32) : ∃ c, nbe.View.class vw n = ok c := by
  have hm := h.table.map n
  unfold lookupDeclInMap at hm
  have mapBranch : ∃ c, (do
      let m ← env.Environment.impl.decls ev
      let o2 ← storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash
        core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        (core.borrow.Borrow.Blanket U32) m n
      let o3 ← core.option.Option.map
        nbe.View.class.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2ArcDeclShared3Kind o2 ()
      match o3 with
      | none => ok nbe.Class.Opaque
      | some k =>
        match k with
        | env.Kind.Definition _ _ => ok nbe.Class.Definition
        | env.Kind.Inductive _ _ _ _ _ _ _ _ _ => ok nbe.Class.Inductive
        | env.Kind.Constructor _ _ _ => ok nbe.Class.Constructor
        | env.Kind.Recursor _ _ _ _ _ _ _ => ok nbe.Class.Recursor
        | env.Kind.Quot kind => do
          let s ← alloc.string.String.as_str kind
          let b ← Str.Insts.CoreCmpPartialEqStr.eq s (toStr "lift")
          if b then ok nbe.Class.QuotLift
          else
            let b1 ← Str.Insts.CoreCmpPartialEqStr.eq s (toStr "ind")
            if b1 then ok nbe.Class.QuotInd
            else
              let b2 ← Str.Insts.CoreCmpPartialEqStr.eq s (toStr "ctor")
              if b2 then ok nbe.Class.QuotMk else ok nbe.Class.Opaque
        | _ => ok nbe.Class.Opaque : Result nbe.Class) = ok c := by
    simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok, hm]
    rcases hr : rows n with _ | d
    · simp only [core.option.Option.map, bind_ok]
      exact ⟨_, rfl⟩
    · simp only [core.option.Option.map, lift, alloc.sync.Arc.deref, bind_ok,
        nbe.View.class.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2ArcDeclShared3Kind.call_once]
      simp only [bind_tc_ok, bind_ok]
      exact kind_class_total d.kind (fun q hq => h.quotKind n d q hr hq)
  unfold nbe.View.class env.Environment.impl.checking_cache
  rw [hvw]
  cases hcc : ev.checking_cache with
  | none =>
    simp only [core.option.Option.as_deref, core.option.Option.and_then, bind_ok]
    exact mapBranch
  | some cc =>
    simp only [core.option.Option.as_deref, bind_ok, core.option.Option.and_then,
      nbe.View.class.closure.Insts.CoreOpsFunctionFnOnceTupleShared2CheckingCacheOptionShared3SliceDeclMeta.call_once]
    cases hms : (alloc.sync.Arc.deref cc).decl_meta with
    | none =>
      simp only [bind_ok]
      exact mapBranch
    | some ms =>
      simp only [bind_ok, lift]
      have hg : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice env.DeclMeta)
          (alloc.vec.Vec.deref ms) (UScalar.cast UScalarTy.Usize n) = ok (ms.val[n.val]?) := by
        unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
        simp [alloc.vec.Vec.deref, Slice.from_val]
      rw [hg, bind_ok]
      rcases ms.val[n.val]? with _ | m
      · simp only [core.option.Option.map_or, bind_ok]
        exact ⟨_, rfl⟩
      · simp only [core.option.Option.map_or, bind_ok,
          nbe.View.class.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2DeclMetaU8.call_once]
        split <;> exact ⟨_, rfl⟩

/-- `Environment::contains_decl` answers whether the name has a row. -/
theorem contains_decl_rows {ev : env.Environment} (h : EnvRows ev rows) {n : U32} {b : Bool}
    (hc : env.Environment.contains_decl ev n = ok b) : b = true ↔ (rows n).isSome := by
  have mapBranch : ∀ b', storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
      (alloc.sync.Arc.deref ev.decls) n = ok b' → (b' = true ↔ (rows n).isSome) := by
    intro b' hb
    have hm := h.map n
    unfold lookupDeclInMap at hm
    unfold storage.Map.contains_key at hb
    simp only [alloc.sync.Arc.deref] at hb
    obtain ⟨o, ho, hb⟩ := bind_eq_ok hb
    rw [hm] at ho
    cases Result.ok_injective ho
    cases hrn : rows n with
    | none => rw [hrn] at hb; cases Result.ok_injective hb; simp
    | some _ => rw [hrn] at hb; cases Result.ok_injective hb; simp
  unfold env.Environment.contains_decl env.Environment.impl.checking_cache at hc
  cases hcc : ev.checking_cache with
  | none =>
    simp only [hcc, core.option.Option.as_deref, core.option.Option.and_then, lift, bind_ok] at hc
    exact mapBranch b hc
  | some cc =>
    simp only [hcc, core.option.Option.and_then, bind_ok,
      env.Environment.contains_decl.closure.Insts.CoreOpsFunctionFnOnceTupleShared0CheckingCacheOptionShared1SliceDeclMeta.call_once,
      core.option.Option.as_deref] at hc
    cases hms : (alloc.sync.Arc.deref cc).decl_meta with
    | none =>
      simp only [hms, lift, bind_ok] at hc
      exact mapBranch b hc
    | some ms =>
      simp only [hms, bind_ok, lift] at hc
      have hg : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice env.DeclMeta)
          (alloc.vec.Vec.deref ms) (UScalar.cast UScalarTy.Usize n) = ok (ms.val[n.val]?) := by
        unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
        simp [alloc.vec.Vec.deref, Slice.from_val]
      rw [hg, bind_ok] at hc
      rcases hx : ms.val[n.val]? with _ | m
      · rw [hx] at hc
        simp only [core.option.Option.is_some_and] at hc
        cases Result.ok_injective hc
        simp [h.metaAbsent cc ms hcc hms n hx]
      · rw [hx] at hc
        simp only [core.option.Option.is_some_and,
          env.Environment.contains_decl.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0DeclMetaBool.call_once,
          lift, bind_ok] at hc
        cases Result.ok_injective hc
        exact h.metaPresent cc ms hcc hms n m hx

/-- `Environment::contains_decl` answers on every name. -/
theorem contains_decl_total {ev : env.Environment} (h : EnvRows ev rows) (n : U32) :
    ∃ b, env.Environment.contains_decl ev n = ok b := by
  have mapBranch : ∃ b', storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
      (alloc.sync.Arc.deref ev.decls) n = ok b' := by
    have hm := h.map n
    unfold lookupDeclInMap at hm
    unfold storage.Map.contains_key
    simp only [alloc.sync.Arc.deref]
    rw [hm, bind_ok]
    rcases rows n with _ | d <;> exact ⟨_, rfl⟩
  unfold env.Environment.contains_decl env.Environment.impl.checking_cache
  cases ev.checking_cache with
  | none =>
    simp only [core.option.Option.as_deref, core.option.Option.and_then, lift, bind_ok]
    exact mapBranch
  | some cc =>
    simp only [core.option.Option.and_then, bind_ok,
      env.Environment.contains_decl.closure.Insts.CoreOpsFunctionFnOnceTupleShared0CheckingCacheOptionShared1SliceDeclMeta.call_once,
      core.option.Option.as_deref]
    cases (alloc.sync.Arc.deref cc).decl_meta with
    | none =>
      simp only [lift, bind_ok]
      exact mapBranch
    | some ms =>
      simp only [bind_ok, lift]
      have hg : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice env.DeclMeta)
          (alloc.vec.Vec.deref ms) (UScalar.cast UScalarTy.Usize n) = ok (ms.val[n.val]?) := by
        unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
        simp [alloc.vec.Vec.deref, Slice.from_val]
      rw [hg, bind_ok]
      rcases ms.val[n.val]? with _ | m
      · simp only [core.option.Option.is_some_and]
        exact ⟨_, rfl⟩
      · simp only [core.option.Option.is_some_and,
          env.Environment.contains_decl.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0DeclMetaBool.call_once,
          lift, bind_ok]
        exact ⟨_, rfl⟩

/-- The interned constant heads of a store stay valid when the environment gains rows: their names
keep their rows and so their classes. -/
theorem HeadsTableOK.env_grow {s : nbe.Store} {ev ev' : env.Environment} {t t' : term.Terms}
    {ctx ctx' : synthetic.Context} {rows' : U32 → Option env.Decl}
    (h : HeadsTableOK ⟨s, ev⟩) (hE : EnvOK t ev ctx rows) (hE' : EnvOK t' ev' ctx' rows')
    (hsub : ∀ n d, rows n = some d → rows' n = some d) : HeadsTableOK ⟨s, ev'⟩ := by
  intro k v n ls hp hk
  obtain ⟨c, hv, hc, hd⟩ := h k v n ls hp hk
  have hsome : (rows n).isSome := (contains_decl_rows hE.table hd).mp rfl
  obtain ⟨d, hdn⟩ := Option.isSome_iff_exists.mp hsome
  have hd' := hsub n d hdn
  refine ⟨c, hv, fun vw hvw => ?_, ?_⟩
  · obtain ⟨c', hc'⟩ := view_class_total hE' hvw n
    have e1 := view_class_rows_env hE'.table hvw hc'
    have e0 := view_class_rows_env hE.table (vw := { vw with env := ev }) rfl (hc _ rfl)
    rw [hc', e1, hd', ← hdn, ← e0]
  · obtain ⟨b, hb⟩ := contains_decl_total hE'.table n
    have hbt := (contains_decl_rows hE'.table hb).mpr (by rw [hd']; rfl)
    rw [hb, hbt]

/-- `View::nonrec_structure` answers for the row. -/
theorem view_nonrec_rows (h : EnvRows en.env rows) {vw : nbe.View} {n : U32}
    (hvw : nbe.Engine.view en = ok vw) (hc : nbe.View.nonrec_structure vw n = ok true) :
    NonrecRow (rows n) := by
  rw [view_eq hvw] at hc
  unfold nbe.View.nonrec_structure env.Environment.impl.checking_cache at hc
  have hm := h.map n
  unfold lookupDeclInMap at hm
  have mapBranch : ∀ b, (do
      let m ← env.Environment.impl.decls en.env
      let o2 ← storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash
        core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        (core.borrow.Borrow.Blanket U32) m n
      let o3 ← core.option.Option.map
        nbe.View.nonrec_structure.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2ArcDeclShared3Kind o2 ()
      match o3 with
      | none => ok false
      | some k =>
        match k with
        | env.Kind.Inductive _ i ctors b _ _ _ _ _ =>
          match i.val with
          | 0 =>
            if b then ok false
            else
              let i1 := alloc.vec.Vec.len ctors
              if i1 = 1#usize then ok true else ok false
          | _ => ok false
        | _ => ok false : Result Bool) = ok b → b = true → NonrecRow (rows n) := by
    intro b hb hbt
    subst hbt
    simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok, hm] at hb
    rcases hr : rows n with _ | d
    · rw [hr] at hb
      simp only [core.option.Option.map, bind_ok] at hb
      cases Result.ok_injective hb
    · rw [hr] at hb
      simp only [core.option.Option.map, lift, alloc.sync.Arc.deref, bind_ok, bind_tc_ok,
        nbe.View.nonrec_structure.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2ArcDeclShared3Kind.call_once] at hb
      simp only [NonrecRow]
      generalize hk : d.kind = k at hb
      cases k with
      | Inductive np ni ctors rec refl nst all res idx =>
        dsimp only at hb
        by_cases hni : ni.val = 0
        · have hni' : ni = 0#usize := UScalar.eq_of_val_eq (by simp [hni])
          rw [hni] at hb
          cases rec
          · simp only [Bool.false_eq_true, ↓reduceIte] at hb
            split at hb
            · rename_i hlen
              have hl : ctors.val.length = 1 := by
                have := congrArg UScalar.val hlen
                simpa [alloc.vec.Vec.len] using this
              exact ⟨np, ctors, refl, nst, all, res, idx, by rw [hni'], hl⟩
            · cases Result.ok_injective hb
          · simp only [↓reduceIte] at hb; cases Result.ok_injective hb
        · split at hb
          · contradiction
          · cases Result.ok_injective hb
      | _ => cases Result.ok_injective hb
  simp only [engineView] at hc
  cases hcc : en.env.checking_cache with
  | none =>
    simp only [hcc, core.option.Option.as_deref, core.option.Option.and_then, bind_ok] at hc
    exact mapBranch true hc rfl
  | some cc =>
    simp only [hcc, core.option.Option.as_deref, bind_ok, core.option.Option.and_then,
      nbe.View.nonrec_structure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2CheckingCacheOptionShared3SliceDeclMeta.call_once] at hc
    cases hms : (alloc.sync.Arc.deref cc).decl_meta with
    | none =>
      simp only [hms, bind_ok] at hc
      exact mapBranch true hc rfl
    | some ms =>
      simp only [hms, bind_ok, lift] at hc
      have hg : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice env.DeclMeta)
          (alloc.vec.Vec.deref ms) (UScalar.cast UScalarTy.Usize n) = ok (ms.val[n.val]?) := by
        unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
        simp [alloc.vec.Vec.deref, Slice.from_val]
      rw [hg, bind_ok] at hc
      rcases hx : ms.val[n.val]? with _ | m
      · rw [hx] at hc
        simp only [core.option.Option.is_some_and] at hc
        cases Result.ok_injective hc
      · rw [hx] at hc
        simp only [core.option.Option.is_some_and, lift, bind_ok,
          nbe.View.nonrec_structure.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2DeclMetaBool.call_once] at hc
        exact (h.metaNonrec cc ms hcc hms n m hx).mp (Result.ok_injective hc)

/-! ### `WorldMatches` fields of the environment -/

theorem engineWorld_cls (h : EnvRows en.env rows) :
    ∀ (vw : nbe.View) (n : U32) (c : nbe.Class),
      nbe.Engine.view en = ok vw → nbe.View.class vw n = ok c → c = (engineWorld en).cls n := by
  intro vw n c hvw hc
  rw [World.cls, engineWorld_decl_rows h]
  exact view_class_rows h hvw hc

theorem engineWorld_nonrecStructure (h : EnvRows en.env rows) :
    ∀ (vw : nbe.View) (n : U32), nbe.Engine.view en = ok vw →
      nbe.View.nonrec_structure vw n = ok true → NonrecStructure (engineWorld en) n := by
  intro vw n hvw hc
  have hn := view_nonrec_rows h hvw hc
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
  have := hasFree_raw (W := engineWorld en) (nodes := arenaCell en.t.scope.nodes) (fun _ _ h => h) hf hr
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
    fun val hints hk => not_hasFree_of_closed (h.valueClosed n d' val hints hr hk),
    fun np ni nm nmin rules k ind r hk hm =>
      not_hasFree_of_closed (h.rhsClosed n d' np ni nm nmin rules k ind r hr hk hm)⟩

theorem engineWorld_ctorFieldsFitU32 (h : EnvOK en.t en.env ctx rows) :
    ∀ (c : U32) (cd : DeclInfo) (parent : U32) (cparams fields : Usize),
      (engineWorld en).decl c = some cd → cd.kind = .Constructor parent cparams fields →
      fields.val ≤ 2 ^ 32 := by
  intro c cd parent cparams fields hd hk
  obtain ⟨d', hr, rfl⟩ := engineWorld_decl_some h.table hd
  exact h.ctorFields c d' parent cparams fields hr hk

/-- `View::known` of a slot holding what its name resolves to returns that slot's declared
constant. -/
theorem view_known_rows (h : EnvRows en.env rows) {k : Option U32} {what : Str} {n : U32}
    (hres : synthetic.resolve en.env en.context what = ok k)
    (hkn : nbe.View.impl.known (engineView en) k what = ok (.Ok n)) :
    k = some n ∧ ∃ d, rows n = some d := by
  unfold nbe.View.impl.known at hkn
  cases k with
  | none =>
    simp only [engineView, synthetic.require, hres, bind_ok, core.option.Option.ok_or_else] at hkn
    obtain ⟨s1, hs1, hkn⟩ := bind_eq_ok hkn
    obtain ⟨r, hr, hs1⟩ := bind_eq_ok hs1
    obtain ⟨e, _, hr⟩ := bind_eq_ok hr
    cases Result.ok_injective hr
    obtain ⟨e1, _, hs1⟩ := bind_eq_ok hs1
    cases Result.ok_injective hs1
    cases Result.ok_injective hkn
  | some n1 =>
    simp only [bind_ok] at hkn
    obtain ⟨r, hr, hkn⟩ := bind_eq_ok hkn
    cases r with
    | Ok d =>
      cases Result.ok_injective hkn
      exact ⟨rfl, d, (view_decl_rows h _ d).mp hr⟩
    | Err e => cases Result.ok_injective hkn

theorem engineWorld_knownReserved (h : EnvOK en.t en.env en.context rows)
    (hK : KnownOK en.env en.context en.known) :
    ∀ (vw : nbe.View) (k : Option U32) (what : Str) (n : U32),
      nbe.Engine.view en = ok vw →
      (k = en.known.nat ∧ what = toStr "Nat" ∨
       k = en.known.nat_zero ∧ what = toStr "Nat.zero" ∨
       k = en.known.nat_succ ∧ what = toStr "Nat.succ" ∨
       k = en.known.bool_true ∧ what = toStr "Bool.true" ∨
       k = en.known.bool_false ∧ what = toStr "Bool.false") →
      nbe.View.impl.known vw k what = ok (.Ok n) →
      (engineWorld en).ReservedSafe k n := by
  intro vw k what n hvw hpair hkn
  rw [view_eq hvw] at hkn
  have hmem : (k, what) ∈ knownSlots en.known ∧ what ∈ reservedTexts := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [knownSlots, reservedTexts]
  have hres := hK k what hmem.1
  obtain ⟨rfl, d, hr⟩ := view_known_rows h.table hres hkn
  exact ⟨rfl, declInfo d, by rw [engineWorld_decl_rows h.table, hr]; rfl,
    h.reservedResolved hmem.2 hres hr⟩

theorem engineWorld_knownDecl (h : EnvRows en.env rows) (hK : KnownOK en.env en.context en.known) :
    ∀ (vw : nbe.View) (k : Option U32) (what : Str) (n : U32),
      nbe.Engine.view en = ok vw →
      (k = en.known.string ∧ what = toStr "String" ∨
       k = en.known.string_of_list ∧ what = toStr "String.ofList" ∨
       k = en.known.char_ ∧ what = toStr "Char" ∨
       k = en.known.char_of_nat ∧ what = toStr "Char.ofNat" ∨
       k = en.known.list ∧ what = toStr "List" ∨
       k = en.known.list_nil ∧ what = toStr "List.nil" ∨
       k = en.known.list_cons ∧ what = toStr "List.cons") →
      nbe.View.impl.known vw k what = ok (.Ok n) →
      (engineWorld en).Known k n := by
  intro vw k what n hvw hpair hkn
  rw [view_eq hvw] at hkn
  have hmem : (k, what) ∈ knownSlots en.known := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> simp [knownSlots]
  obtain ⟨rfl, d, hr⟩ := view_known_rows h (hK k what hmem) hkn
  exact ⟨rfl, by rw [engineWorld_decl_rows h, hr]; rfl⟩

end Layered.Check
