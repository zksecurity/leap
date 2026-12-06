import Layered.Check.WorldMatches
import Layered.Check.CheckEq
import Layered.Check.EnvNames

/-!
# Declaring a Quotient Primitive

The steps of `quotient::declare` (`quotient.rs:16-96`) around the two signature checks: the
closedness check of the declared type and `builtins::validate` on a quotient name.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `Input::check_closed` (`parse.rs`): an accepted root is a closed term of the store. -/
theorem check_closed_ok {inp : parse.Input} {n root : U32}
    (hok : StoreOK inp.t.u.levels inp.t.scope)
    (h : parse.Input.check_closed inp n root = ok (.Ok ())) : TermClosed inp.t root := by
  unfold parse.Input.check_closed at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  simp only [lift, bind_ok] at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  have hcell := arena_index_cell hok.terms.metasWF hm
  rw [cast_usize_val] at hcell
  by_cases h0 : m.free = 0#u32
  · have hlt : root.val < arenaLen inp.t.scope.nodes := by
      rw [← hok.terms.len]
      exact arenaCell_some_lt hok.terms.metasWF hcell
    obtain ⟨raw, hraw⟩ := hok.terms.decodes root hlt
    have hfree := hok.terms.free root m raw hcell hraw
    rw [h0] at hfree
    exact ⟨raw, hraw, by simpa using hfree.symm⟩
  · simp only [h0, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h

/-- The quotient names have no reserved shape. -/
theorem reserved_shape_quot {x : Str}
    (hx : x = toStr "Quot" ∨ x = toStr "Quot.mk" ∨ x = toStr "Quot.lift" ∨ x = toStr "Quot.ind") :
    builtins.reserved_shape x = ok none := by
  unfold builtins.reserved_shape
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok]
  rcases hx with rfl | rfl | rfl | rfl <;>
    simp (disch := (rw [U32.max_eq]; decide)) [toStr_eq_iff]

/-- `builtins::validate` (`builtins.rs:68-77`) accepts a quotient declaration with a quotient name
only when it is safe, and leaves the terms unchanged. -/
theorem validate_quotient_safe {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {d : env.Decl} {nm : alloc.sync.Arc Str} {k : String}
    (hname : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev.names
      (UScalar.cast .Usize d.name) = ok nm)
    (hq : builtins.quotient_name nm = ok true) (hs : builtins.reserved_shape nm = ok none)
    (hk : d.kind = .Quot k)
    (h : builtins.validate t ev ctx d = ok (.Ok (), t')) :
    d.unsafe_ = false ∧ d.«partial» = false ∧ t' = t := by
  unfold builtins.validate at h
  simp only [env.Environment.impl.names, lift, bind_ok, hname, alloc.sync.Arc.as_ref, hq, hs,
    ↓reduceIte] at h
  cases hu : d.unsafe_
  · cases hp : d.«partial»
    · simp only [hu, hp, hk, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
      exact ⟨rfl, rfl, (Prod.mk.inj (Result.ok_injective h)).2.symm⟩
    · simp only [hu, hp, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1
  · simp only [hu, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1

/-- An occupied cell of an in-memory arena is what indexing it returns. -/
theorem arena_index_of_cell {α : Type} {a : verified_arena.Arena α} {i : Usize} {x : α}
    (hw : InMemoryArenaWF a) (h : arenaCell a i.val = some x) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i = ok x := by
  unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
  simp only [alloc.sync.Arc.deref, lift, bind_ok]
  have ht : verified_arena.Arena.try_get a i = ok (arenaCell a i.val) := by
    rw [arena_try_get_eq_append i hw, arenaCell_eq_append hw]
  unfold verified_arena.Arena.try_get at ht
  simp only [alloc.sync.Arc.deref, lift, bind_ok] at ht
  rw [ht, h]
  simp [core.option.Option.expect]

/-- The view of an engine whose node overlay agrees with its arena reads every occupied cell. -/
theorem view_node_cell {en : nbe.Engine} (hwf : InMemoryArenaWF en.t.scope.nodes) (hnb : NodeOverlayOK en)
    {e : U32} {n : expr_ast.Node} (hc : arenaCell en.t.scope.nodes e.val = some n) :
    nbe.View.node (engineView en) e = ok n := by
  unfold nbe.View.node
  simp only [lift, bind_ok]
  have hg : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice expr_ast.Node)
      (engineView en).nodes (UScalar.cast .Usize e) = ok ((engineView en).nodes.val[e.val]?) := by
    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
    simp
  rw [hg, bind_ok]
  rcases ho : (engineView en).nodes.val[e.val]? with _ | x
  · simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok, engineView]
    exact arena_index_of_cell hwf (by rw [cast_usize_val]; exact hc)
  · have := hnb _ _ ho
    rw [hc] at this
    cases this
    rfl

private theorem cell_of_world {W : World} {nodes : Nat → Option expr_ast.Node}
    (hW : ∀ (e : U32) n, nodes e.val = some n → W.node e = some n) {e : U32} {raw : RawTerm}
    {x : expr_ast.Node} (hr : RawTermDenotes nodes e raw) (hc : W.node e = some x) :
    nodes e.val = some x := by
  have : ∃ n, nodes e.val = some n := by cases hr <;> exact ⟨_, by assumption⟩
  obtain ⟨n, hn⟩ := this
  rw [hW e n hn] at hc
  cases hc
  exact hn

/-- A world agreeing with a node table on its occupied cells sees a free variable in a term only
where the term's raw reading has one. -/
theorem hasFree_raw_of_agree {W : World} {nodes : Nat → Option expr_ast.Node}
    (hW : ∀ (e : U32) n, nodes e.val = some n → W.node e = some n) :
    ∀ {e : U32}, HasFree W e → ∀ {raw : RawTerm}, RawTermDenotes nodes e raw → 0 < raw.freeBound := by
  intro e h
  induction h with
  | free hc =>
    intro raw hr; replace hc := cell_of_world hW hr hc
    have := raw_inv hc hr; simp only [RawOfNode] at this; subst this
    simp [RawTerm.freeBound]
  | appL hc _ ih =>
    intro raw hr; replace hc := cell_of_world hW hr hc
    obtain ⟨rf, ra, rfl, hf, _⟩ := raw_inv hc hr
    have := ih hf; simp only [RawTerm.freeBound]; omega
  | appR hc _ ih =>
    intro raw hr; replace hc := cell_of_world hW hr hc
    obtain ⟨rf, ra, rfl, _, ha⟩ := raw_inv hc hr
    have := ih ha; simp only [RawTerm.freeBound]; omega
  | lamD hc _ ih =>
    intro raw hr; replace hc := cell_of_world hW hr hc
    obtain ⟨rt, rb, rfl, ht, _⟩ := raw_inv hc hr
    have := ih ht; simp only [RawTerm.freeBound]; omega
  | lamB hc _ ih =>
    intro raw hr; replace hc := cell_of_world hW hr hc
    obtain ⟨rt, rb, rfl, _, hb⟩ := raw_inv hc hr
    have := ih hb; simp only [RawTerm.freeBound]; omega
  | piD hc _ ih =>
    intro raw hr; replace hc := cell_of_world hW hr hc
    obtain ⟨rt, rb, rfl, ht, _⟩ := raw_inv hc hr
    have := ih ht; simp only [RawTerm.freeBound]; omega
  | piB hc _ ih =>
    intro raw hr; replace hc := cell_of_world hW hr hc
    obtain ⟨rt, rb, rfl, _, hb⟩ := raw_inv hc hr
    have := ih hb; simp only [RawTerm.freeBound]; omega
  | letT hc _ ih =>
    intro raw hr; replace hc := cell_of_world hW hr hc
    obtain ⟨rt, rv, rb, rfl, ht, _, _⟩ := raw_inv hc hr
    have := ih ht; simp only [RawTerm.freeBound]; omega
  | letV hc _ ih =>
    intro raw hr; replace hc := cell_of_world hW hr hc
    obtain ⟨rt, rv, rb, rfl, _, hv, _⟩ := raw_inv hc hr
    have := ih hv; simp only [RawTerm.freeBound]; omega
  | letB hc _ ih =>
    intro raw hr; replace hc := cell_of_world hW hr hc
    obtain ⟨rt, rv, rb, rfl, _, _, hb⟩ := raw_inv hc hr
    have := ih hb; simp only [RawTerm.freeBound]; omega
  | proj hc _ ih =>
    intro raw hr; replace hc := cell_of_world hW hr hc
    obtain ⟨rs, rfl, hs⟩ := raw_inv hc hr
    exact ih (raw := rs) hs

/-- A world matching an engine sees no free variable in a closed term of its store. -/
theorem not_hasFree_of_matches {W : World} {en : nbe.Engine} (hw : WorldMatches W en)
    (hwf : InMemoryArenaWF en.t.scope.nodes) (hnb : NodeOverlayOK en) {e : U32}
    (hc : TermClosed en.t e) : ¬ HasFree W e := by
  obtain ⟨raw, hr, h0⟩ := hc
  intro hf
  have := hasFree_raw_of_agree (nodes := arenaCell en.t.scope.nodes)
    (fun e' n hn => hw.node (engineView en) e' n rfl (view_node_cell hwf hnb hn)) hf hr
  omega

/-! ### Engines a checker starts -/

/-- `Engine::new` (`nbe.rs:1406-1468`) without overlays keeps the term store, environment and
context it is given, starts with no locals, and reads its known constants from the environment. -/
theorem engine_new_fields {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ partial_ : Bool} {en : nbe.Engine}
    (h : nbe.Engine.new t none none ev ctx s params unsafe_ partial_ = ok en) :
    en.t = t ∧ en.env = ev ∧ en.context = ctx ∧ nbe.Known.new ev ctx = ok en.known ∧
      en.nodes.val = [] ∧ en.«meta».val = [] ∧ en.locals.val = [] ∧ en.d = 0#u32 := by
  unfold nbe.Engine.new at h
  rcases hls : s.last_scope with ⟨v, b, b1, scope⟩
  rw [hls] at h
  dsimp only at h
  obtain ⟨s1, hs1, hA⟩ := bind_eq_ok h
  obtain ⟨p, hs2, hB⟩ := bind_eq_ok hA
  rcases p with ⟨nodes1, meta1, env2, context1, s2, scope1⟩
  have hfix : nodes1 = none ∧ meta1 = none ∧ env2 = ev ∧ context1 = ctx := by
    cases s1 with
    | inl _ =>
      iterate 8 obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
      have e := Result.ok_injective hs2
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e
      exact ⟨rfl, rfl, rfl, rfl⟩
    | inr t1 =>
      cases Result.ok_injective hs2
      split at hs1
      · obtain ⟨y, hy, hs1⟩ := bind_eq_ok hs1
        rcases y with _ | y
        · cases Result.ok_injective hs1
        · cases Result.ok_injective hs1
          split at hy
          · obtain ⟨z, hz, hy⟩ := bind_eq_ok hy
            rcases z with _ | z
            · cases Result.ok_injective hy
            · cases Result.ok_injective hy
              split at hz
              · obtain ⟨b2, _, hz⟩ := bind_eq_ok hz
                split at hz
                · have e := Result.ok_injective hz
                  simp only [Sum.inr.injEq, Prod.mk.injEq] at e
                  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e
                  exact ⟨rfl, rfl, rfl, rfl⟩
                · cases Result.ok_injective hz
              · cases Result.ok_injective hz
          · cases Result.ok_injective hy
      · cases Result.ok_injective hs1
  obtain ⟨hn1, hm1, he2, hc1⟩ := hfix
  subst hn1 hm1 he2 hc1
  obtain ⟨kn, hkn, hrest⟩ := bind_eq_ok hB
  simp only [lift, bind_ok, core.option.Option.map_or] at hrest
  iterate 3 obtain ⟨_, _, hrest⟩ := bind_eq_ok hrest
  cases Result.ok_injective hrest
  exact ⟨rfl, rfl, rfl, hkn, by simp [Std.Array.empty], by simp [Std.Array.empty], rfl, rfl⟩

private theorem bsa_ok {T : Type} (cmp : T → T → Result Ordering) (hc : ∀ a b, ∃ o, cmp a b = ok o)
    (xs : List T) (target : T) :
    ∀ fuel lo hi, lo ≤ hi → ∃ r, StdModel.binarySearchAux cmp xs target fuel lo hi = ok r ∧
      (∀ i, r = .Ok i → i ≤ hi) ∧ (∀ i, r = .Err i → i ≤ hi) := by
  intro fuel
  induction fuel with
  | zero => intro lo hi hle; exact ⟨.Err lo, rfl, (fun _ h => by cases h), (fun _ h => by cases h; exact hle)⟩
  | succ fuel ih =>
    intro lo hi hle
    unfold StdModel.binarySearchAux
    by_cases hge : lo ≥ hi
    · simp only [hge, ↓reduceIte]
      exact ⟨.Err lo, rfl, (fun _ h => by cases h), (fun _ h => by cases h; exact hle)⟩
    · simp only [hge, ↓reduceIte]
      have hmid : lo + (hi - lo) / 2 < hi := by omega
      cases xs[lo + (hi - lo) / 2]? with
      | none => exact ⟨.Err lo, rfl, (fun _ h => by cases h), (fun _ h => by cases h; exact hle)⟩
      | some v =>
        obtain ⟨o, ho⟩ := hc v target
        simp only [ho, bind_ok]
        cases o with
        | eq => exact ⟨.Ok _, rfl, (fun _ h => by cases h; omega), (fun _ h => by cases h)⟩
        | lt =>
          obtain ⟨r, hr, h1, h2⟩ := ih (lo + (hi - lo) / 2 + 1) hi (by omega)
          exact ⟨r, hr, h1, h2⟩
        | gt =>
          obtain ⟨r, hr, h1, h2⟩ := ih lo (lo + (hi - lo) / 2) (by omega)
          exact ⟨r, hr, fun i h => by have := h1 i h; omega, fun i h => by have := h2 i h; omega⟩

/-- `synthetic::position` (`synthetic.rs`) always answers. -/
theorem position_ok (text : Str) : ∃ r, synthetic.position text = ok r := by
  unfold synthetic.position
  simp only [lift, bind_ok, core.slice.Slice.binary_search]
  obtain ⟨r, hr, h1, h2⟩ := bsa_ok (Shared0A.Insts.CoreCmpOrd.cmp Str.Insts.CoreCmpOrd) (fun a b => ⟨_, rfl⟩)
    (Array.to_slice synthetic.SPELLINGS).val text ((Array.to_slice synthetic.SPELLINGS).val.length + 1) 0
    (Array.to_slice synthetic.SPELLINGS).val.length (Nat.zero_le _)
  have hlen : (Array.to_slice synthetic.SPELLINGS).val.length = 120 := by
    simp [Array.val_to_slice, synthetic.SPELLINGS, Array.make]
  simp only [hr, bind_ok]
  have hb : ∀ i, i ≤ 120 → i < 2 ^ UScalarTy.Usize.numBits := fun i hi => by
    have : 128 ≤ 2 ^ UScalarTy.Usize.numBits := by
      simp only [UScalarTy.Usize_numBits_eq]
      have := System.Platform.numBits_eq
      rcases this with h | h <;> rw [h] <;> norm_num
    omega
  cases r with
  | Ok i =>
    have := hb i (by have := h1 i rfl; omega)
    simp only [this, ↓reduceDIte, bind_ok]
    exact ⟨_, rfl⟩
  | Err i =>
    have := hb i (by have := h2 i rfl; omega)
    simp only [this, ↓reduceDIte, bind_ok]
    exact ⟨_, rfl⟩

/-- A live context's known constants are what their names resolve to. -/
private theorem resolve_live (ev : env.Environment) (text : Str) :
    synthetic.resolve ev synthetic.Context.LIVE text =
      synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev text := by
  obtain ⟨r, hr⟩ := position_ok text
  unfold synthetic.resolve
  rw [hr, bind_ok]
  simp only [synthetic.Context.LIVE, ↓reduceIte]
  rfl

theorem knownOK_live {ev : env.Environment} {known : nbe.Known}
    (h : nbe.Known.new ev synthetic.Context.LIVE = ok known) : KnownOK ev synthetic.Context.LIVE known := by
  unfold nbe.Known.new synthetic.known at h
  simp only [synthetic.Context.LIVE, ↓reduceIte] at h
  unfold nbe.Known.resolved at h
  obtain ⟨o0, h0, h⟩ := bind_eq_ok h
  obtain ⟨o1, h1, h⟩ := bind_eq_ok h
  obtain ⟨o2, h2, h⟩ := bind_eq_ok h
  obtain ⟨o3, h3, h⟩ := bind_eq_ok h
  obtain ⟨o4, h4, h⟩ := bind_eq_ok h
  obtain ⟨o5, h5, h⟩ := bind_eq_ok h
  obtain ⟨o6, h6, h⟩ := bind_eq_ok h
  obtain ⟨o7, h7, h⟩ := bind_eq_ok h
  obtain ⟨o8, h8, h⟩ := bind_eq_ok h
  obtain ⟨o9, h9, h⟩ := bind_eq_ok h
  obtain ⟨o10, h10, h⟩ := bind_eq_ok h
  obtain ⟨o11, h11, h⟩ := bind_eq_ok h
  obtain ⟨o12, _, h⟩ := bind_eq_ok h
  obtain ⟨o13, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  intro slot text hmem
  simp only [knownSlots, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rw [resolve_live] <;> assumption

end Layered.Check
