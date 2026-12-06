import Layered.Check.Instantiate

/-!
# The World of an Engine

`engineWorld en` reads every component of the physical world off the engine: nodes and source
levels from its term arena, levels by evaluation, declarations and names from its environment, and
the native gate from the embedded reference packages: a name is authorized when it matches one of
them, as every name `native::authorized` accepts does. The fields of `WorldMatches` that depend only
on the engine and its term store hold for it outright.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The view an engine exposes (`nbe.rs:1140`). -/
def engineView (en : nbe.Engine) : nbe.View :=
  ⟨en.t, en.s, en.nodes, en.«meta», en.env, en.context, en.known⟩

theorem view_eq {en : nbe.Engine} {vw : nbe.View} (h : nbe.Engine.view en = ok vw) :
    vw = engineView en := by
  unfold nbe.Engine.view at h
  exact (Result.ok_injective h).symm

/-- The physical record of a declaration. -/
def declInfo (d : env.Decl) : DeclInfo := ⟨d.params.val, d.ty, d.kind, d.unsafe_, d.«partial»⟩

/-- `n` names a declaration matching one of the reference packages `native::authorized` tries (`native.rs:353-358`). -/
def NativeMatch (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context) (n : U32) : Prop :=
  ∃ (i : Usize) (r : native.Reference), i.val < 3 ∧ native.reference i = ok r ∧
    native.matches r t ev ctx n = ok true

theorem NativeMatch.of_authorized {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {n : U32}
    (h : native.authorized t ev ctx n = ok true) : NativeMatch t ev ctx n := by
  unfold native.authorized at h
  obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  rcases b1 with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    obtain ⟨b0, hb0, h⟩ := bind_eq_ok h
    rcases b0 with _ | _
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      exact ⟨2#usize, r2, by decide, hr2, h⟩
    · exact ⟨0#usize, r0, by decide, hr0, hb0⟩
  · exact ⟨1#usize, r1, by decide, hr1, hb1⟩

/-- The world read off an engine. -/
noncomputable def engineWorld (en : nbe.Engine) : World := by
  classical exact
  { node := fun e => arenaCell en.t.scope.nodes e.val
    srcLevel := fun l => arenaCell en.t.u.levels l.val
    level := fun l => if h : ∃ u, LvlEval (arenaCell en.t.u.levels) l u then some h.choose else none
    decl := fun n => if h : ∃ d, nbe.View.decl (engineView en) n = ok (.Ok d) then some (declInfo h.choose)
      else none
    known := en.known
    natOp := fun n => if h : ∃ op s, nbe.View.name (engineView en) n = ok s ∧ nbe.nat_op s = ok (some op)
      then some h.choose else none
    authorized := fun n => (∃ op s, nbe.View.name (engineView en) n = ok s ∧ nbe.nat_op s = ok (some op)) ∧
      NativeMatch en.t en.env en.context n }

variable {en : nbe.Engine}

theorem engineWorld_level {l : U32} {u : Lvl} :
    (engineWorld en).level l = some u ↔ LvlEval (arenaCell en.t.u.levels) l u := by
  classical
  simp only [engineWorld]
  split
  · rename_i h
    constructor
    · intro he; cases he; exact h.choose_spec
    · intro hu; rw [LvlEval.functional h.choose_spec hu]
  · rename_i h
    exact ⟨fun he => (by cases he), fun hu => absurd ⟨u, hu⟩ h⟩

theorem engineWorld_srcLevels (hw : InMemoryArenaWF en.t.u.levels) :
    SourceLevelsMatch (engineWorld en) en.t :=
  ⟨hw, fun _ _ => engineWorld_level.mpr, fun _ _ _ => engineWorld_level.mp⟩

/-- The engine's node overlay agrees with its term arena. -/
def NodeOverlayOK (en : nbe.Engine) : Prop :=
  ∀ k x, en.nodes.val[k]? = some x → arenaCell en.t.scope.nodes k = some x

private theorem slice_get_eq' {α : Type} {s : Slice α} {i : Usize} {o : Option α}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = ok o) :
    o = s.val[i.val]? := by
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice at h
  dsimp only at h
  unfold core.slice.index.Usize.get at h
  exact (Result.ok_injective h).symm

theorem engineWorld_node (hwf : InMemoryArenaWF en.t.scope.nodes) (hnb : NodeOverlayOK en) :
    ∀ (vw : nbe.View) (e : U32) (n : expr_ast.Node),
      nbe.Engine.view en = ok vw → nbe.View.node vw e = ok n → (engineWorld en).node e = some n := by
  intro vw e n hvw h
  rw [view_eq hvw] at h
  unfold nbe.View.node at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have ho' := slice_get_eq' ho
  rw [cast_usize_val] at ho'
  cases o with
  | none =>
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
    cases Result.ok_injective hs
    have := arena_index_cell hwf h
    rwa [cast_usize_val] at this
  | some x =>
    cases Result.ok_injective h
    exact hnb _ _ ho'.symm

theorem engineWorld_decl :
    ∀ (vw : nbe.View) (n : U32) (d : env.Decl),
      nbe.Engine.view en = ok vw → nbe.View.decl vw n = ok (.Ok d) →
      ∃ di, (engineWorld en).decl n = some di ∧ di.params = d.params.val ∧ di.ty = d.ty ∧
        di.kind = d.kind ∧ di.unsafe_ = d.unsafe_ ∧ di.partial_ = d.«partial» := by
  classical
  intro vw n d hvw hd
  rw [view_eq hvw] at hd
  have hex : ∃ d, nbe.View.decl (engineView en) n = ok (.Ok d) := ⟨d, hd⟩
  have hch : hex.choose = d := by
    have h2 := hex.choose_spec.symm.trans hd
    have := Result.ok_injective h2
    cases this
    rfl
  refine ⟨declInfo d, ?_, rfl, rfl, rfl, rfl, rfl⟩
  simp only [engineWorld, hex, ↓reduceDIte, hch]

theorem engineWorld_levelZero (hw : LevelArenaWF en.t.u.levels) :
    (engineWorld en).level 0#u32 = some Lvl.zero :=
  engineWorld_level.mpr (.zero hw.zeroAt0)

theorem engineWorld_levelDefined (hok : StoreOK en.t.u.levels en.t.scope)
    (hw : LevelArenaWF en.t.u.levels) :
    ∀ (e l : U32), (engineWorld en).node e = some (.«Sort» l) → ((engineWorld en).level l).isSome := by
  intro e l hn
  have hin := hok.terms.levelsIn e.val _ hn
  obtain ⟨u, hu⟩ := lvlEval_exists hw _ l rfl hin
  rw [engineWorld_level.mpr hu]; rfl

theorem engineWorld_argsDefined (hok : StoreOK en.t.u.levels en.t.scope)
    (hw : LevelArenaWF en.t.u.levels) :
    ∀ (e n : U32) (us : expr_ast.universe_args.UniverseArgs),
      (engineWorld en).node e = some (.Const n us) → ((engineWorld en).args us).isSome := by
  intro e n us hn
  have hin := hok.terms.levelsIn e.val _ hn
  unfold World.args
  have key : ∀ (xs : List U32), (∀ l ∈ xs, l.val < arenaLen en.t.u.levels) →
      (xs.mapM (engineWorld en).level).isSome := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hx
      obtain ⟨u, hu⟩ := lvlEval_exists hw _ x rfl (hx x (.head _))
      obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp (ih (fun l hl => hx l (.tail _ hl)))
      simp [List.mapM_cons, engineWorld_level.mpr hu, hls]
  exact key _ hin

theorem engineWorld_natOp :
    ∀ (vw : nbe.View) (n : U32) (s : Str) (op : nbe.NatOp),
      nbe.Engine.view en = ok vw → nbe.View.name vw n = ok s → nbe.nat_op s = ok (some op) →
      (engineWorld en).natOp n = some op := by
  classical
  intro vw n s op hvw hs hop
  rw [view_eq hvw] at hs
  have hex : ∃ op s, nbe.View.name (engineView en) n = ok s ∧ nbe.nat_op s = ok (some op) :=
    ⟨op, s, hs, hop⟩
  simp only [engineWorld, hex, ↓reduceDIte]
  obtain ⟨s', hs', hop'⟩ := hex.choose_spec
  have hsEq := Result.ok_injective (hs'.symm.trans hs)
  subst hsEq
  have := Result.ok_injective (hop'.symm.trans hop)
  simpa using this

end Layered.Check
