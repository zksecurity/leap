import Layered.Check.CtorFieldsWF
import Layered.Check.SuppliedRecs
import Layered.Check.NameScoping

/-!
# The Phase-2 World with the Block Masked

Phase 2 of `generate_inner` checks the constructors in a checker whose world declares the block's formers
on top of the rows phase 1 read. Masking the names outside the footprint of the settled names, which
include the block's names, leaves the same declarations as masking the phase-1 world, so the agreement of
the masked phase-1 world with the predecessor logical world carries to phase 2.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Leap.EndStatement (fixedSpellings arenaCell termCell)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

@[simp] theorem maskWorld_natOp (W : World) (S : U32 → Bool) : (maskWorld W S).natOp = W.natOp := rfl
@[simp] theorem maskWorld_authorized (W : World) (S : U32 → Bool) :
    (maskWorld W S).authorized = W.authorized := rfl
@[simp] theorem maskWorld_known (W : World) (S : U32 → Bool) : (maskWorld W S).known = W.known := rfl
theorem maskWorld_decl_clean_eq (W : World) {S : U32 → Bool} {n : U32} (h : S n = false) :
    (maskWorld W S).decl n = W.decl n := by simp [maskWorld, h]
theorem maskWorld_decl_masked_eq (W : World) {S : U32 → Bool} {n : U32} (h : S n = true) :
    (maskWorld W S).decl n = none := by simp [maskWorld, h]

/-- A native result reads only the declarations and known names of its world. -/
theorem nativeResult_congr {W₀ W₁ : World}
    (hDeclEq : ∀ k, W₁.decl k = W₀.decl k) (hKnEq : W₁.known = W₀.known)
    {op : native.Op} {x y : Nat} {r : CVal} (h : NativeResult W₁ op x y r) :
    NativeResult W₀ op x y r := by
  have hCls : ∀ k, W₁.cls k = W₀.cls k := fun k => by unfold World.cls; rw [hDeclEq k]
  cases op <;> simp only [NativeResult, World.ReservedSafe, World.Named, World.ClassFits,
    hDeclEq, hKnEq, hCls] at h ⊢ <;> exact h

theorem genKnownMatch_of_known {W W' : World} {g : GenContextC} (h : W'.known = W.known)
    (hk : GenKnownMatch W g) : GenKnownMatch W' g :=
  ⟨by rw [h]; exact hk.nat, by rw [h]; exact hk.nat_zero, by rw [h]; exact hk.nat_succ,
    by rw [h]; exact hk.string, by rw [h]; exact hk.string_of_list, by rw [h]; exact hk.char_,
    by rw [h]; exact hk.char_of_nat, by rw [h]; exact hk.list, by rw [h]; exact hk.list_nil,
    by rw [h]; exact hk.list_cons, by rw [h]; exact hk.array, by rw [h]; exact hk.array_mk,
    by rw [h]; exact hk.byte_array, by rw [h]; exact hk.byte_array_mk, by rw [h]; exact hk.uint8,
    by rw [h]; exact hk.uint8_of_nat, by rw [h]; exact hk.bool_true, by rw [h]; exact hk.bool_false,
    by rw [h]; exact hk.eager_reduce, by rw [h]; exact hk.and_⟩

/-- An edge of an engine's row in a later engine whose arena extends it and which keeps the row is an edge
in the earlier engine. -/
theorem cRowEdge_back_engine {e₀ e₁ : nbe.Engine} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hE₀ : EnvOK e₀.t e₀.env ctx rows) (hxN : TermArenasExtend e₀.t.scope e₁.t.scope)
    {n m : U32} (hdecl : (engineWorld e₁).decl n = (engineWorld e₀).decl n)
    (he : CRowEdge (engineWorld e₁) n m) : CRowEdge (engineWorld e₀) n m := by
  have hxNode.cells : ∀ e nd, (engineWorld e₀).node e = some nd → (engineWorld e₁).node e = some nd :=
    fun e nd h => hxN.cells e.val nd h
  have hRowOf : ∀ d, (engineWorld e₀).decl n = some d → ∃ dRaw, rows n = some dRaw ∧ d = declInfo dRaw :=
    fun d hd => engineWorld_decl_some hE₀.table hd
  cases he with
  | ty hd htm =>
    have hd₀ := hdecl.symm.trans hd
    obtain ⟨dRaw, hr, rfl⟩ := hRowOf _ hd₀
    obtain ⟨raw, hraw, _⟩ := hE₀.tyClosed n dRaw hr
    exact .ty hd₀ (cTermNames_back hxNode.cells (fun _ => rfl) htm hraw)
  | defVal hd hs hk htm =>
    have hd₀ := hdecl.symm.trans hd
    obtain ⟨dRaw, hr, rfl⟩ := hRowOf _ hd₀
    obtain ⟨raw, hraw, _⟩ := hE₀.valueClosed n dRaw _ _ hr hk
    exact .defVal hd₀ hs hk (cTermNames_back hxNode.cells (fun _ => rfl) htm hraw)
  | recRuleCtor hd hk hmem => exact .recRuleCtor (hdecl.symm.trans hd) hk hmem
  | recRuleRhs hd hk hmem htm =>
    have hd₀ := hdecl.symm.trans hd
    obtain ⟨dRaw, hr, rfl⟩ := hRowOf _ hd₀
    obtain ⟨raw, hraw, _⟩ := hE₀.rhsClosed n dRaw _ _ _ _ _ _ _ _ hr hk hmem
    exact .recRuleRhs hd₀ hk hmem (cTermNames_back hxNode.cells (fun _ => rfl) htm hraw)
  | ctorInduct hd hk => exact .ctorInduct (hdecl.symm.trans hd) hk
  | recInduct hd hk => exact .recInduct (hdecl.symm.trans hd) hk
  | indCtor hd hk hmem => exact .indCtor (hdecl.symm.trans hd) hk hmem
  | indAll hd hk hmem => exact .indAll (hdecl.symm.trans hd) hk hmem

theorem engineWorld_natOp_of_names {e₀ e₁ : nbe.Engine} (h : e₁.env.names = e₀.env.names) :
    (engineWorld e₁).natOp = (engineWorld e₀).natOp := by
  have hfun : nbe.View.name (engineView e₁) = nbe.View.name (engineView e₀) := funext fun n => by
    simp only [nbe.View.name, engineView, env.Environment.impl.names, h]
  funext n
  simp only [engineWorld]
  rw [hfun]

theorem engineWorld_known_eq {e₀ e₁ : nbe.Engine} (h : e₁.known = e₀.known) :
    (engineWorld e₁).known = (engineWorld e₀).known := by
  simp only [engineWorld]
  exact h

/-- Masking the block's names out of two engines whose rows agree off the block gives the same
declarations. -/
theorem maskWorld_decl_eq_of_rows {e₀ e₁ : nbe.Engine} {rows rows₁ : U32 → Option env.Decl}
    {ctx₀ ctx₁ : synthetic.Context} {names : List U32} {S : U32 → Bool}
    (hE₀ : EnvOK e₀.t e₀.env ctx₀ rows) (hE₁ : EnvOK e₁.t e₁.env ctx₁ rows₁)
    (hrows : ∀ n, n ∉ names → rows₁ n = rows n) (hFresh : ∀ m ∈ names, S m = true) (n : U32) :
    (S n = false → (engineWorld e₁).decl n = (engineWorld e₀).decl n) ∧
      (maskWorld (engineWorld e₁) S).decl n = (maskWorld (engineWorld e₀) S).decl n := by
  have hClean : S n = false → (engineWorld e₁).decl n = (engineWorld e₀).decl n := fun hn => by
    have hnn : n ∉ names := fun hm => by rw [hFresh n hm] at hn; cases hn
    rw [engineWorld_decl_rows hE₁.table, engineWorld_decl_rows hE₀.table, hrows n hnn]
  refine ⟨hClean, ?_⟩
  cases hs : S n
  · rw [(maskWorld_decl_clean_eq (engineWorld e₁) hs), maskWorld_decl_clean_eq (engineWorld e₀) hs]
    exact hClean hs
  · rw [maskWorld_decl_masked_eq (engineWorld e₁) hs, maskWorld_decl_masked_eq (engineWorld e₀) hs]

/-- The phase-2 world masked outside the footprint `S c = false`: when the rows of the phase-2 engine `e₁`
differ from those of the phase-1 engine `e₀` only at the masked block `names`, the masked phase-2 world is
closed, keeps its known names clean, and agrees with the logical world the masked phase-1 world agrees
with, read at the phase-2 arenas; a native operation the phase-2 world authorizes on a settled name is one
the phase-1 world authorizes (`hAuthBack`). String projections also cover literals first present in the phase-2 arenas. -/
theorem ctorWorld_masked {scope : CheckScope} {e₀ e₁ : nbe.Engine} {rows rows₁ : U32 → Option env.Decl}
    {names : List U32} {g : GenContextC} {S : U32 → Bool} {L : LogicalWorld} {ctx₀ ctx₁ : synthetic.Context}
    (hE₀ : EnvOK e₀.t e₀.env ctx₀ rows)
    (hE₁ : EnvOK e₁.t e₁.env ctx₁ rows₁)
    (hrows : ∀ n, n ∉ names → rows₁ n = rows n)
    (hkn : e₁.known = e₀.known) (hnames : e₁.env.names = e₀.env.names)
    (hxN : TermArenasExtend e₀.t.scope e₁.t.scope)
    (hxL : ArenaExtends e₀.t.u.levels e₁.t.u.levels)
    (hFresh : ∀ m ∈ names, S m = true)
    (hClosed : ∀ n d m, (scopedEngineWorld scope e₀).decl n = some d → S n = false →
      CRowEdge (scopedEngineWorld scope e₀) n m → S m = false)
    (hKn : KnownClean (scopedEngineWorld scope e₀) S) (hStr : StringKnownClean (scopedEngineWorld scope e₀) S)
    (hkm : GenKnownMatch (scopedEngineWorld scope e₀) g)
    (hL : WorldAgreesC (maskWorld (scopedEngineWorld scope e₀) S) g (fun c => S c = false) L)
    (hLnd : L.nodes = termCell e₀.t.scope) (hLsrc : L.srcLevels = arenaCell e₀.t.u.levels)
    (hAuthBack : ∀ m occ, L.B.resolve m = some occ → (scopedEngineWorld scope e₁).authorized m →
      (scopedEngineWorld scope e₀).authorized m)
    (hCtorStr : StrProjSound (scopedEngineWorld scope e₁) L) :
    WorldSubClosed (maskWorld (scopedEngineWorld scope e₁) S) (scopedEngineWorld scope e₁) S ∧ KnownClean (scopedEngineWorld scope e₁) S ∧
      StringKnownClean (scopedEngineWorld scope e₁) S ∧ GenKnownMatch (scopedEngineWorld scope e₁) g ∧
      WorldAgreesC (maskWorld (scopedEngineWorld scope e₁) S) g (fun c => S c = false)
        (LogicalWorld.mk L.ζ L.E L.hE L.pre L.B (termCell e₁.t.scope) (arenaCell e₁.t.u.levels)
          L.ps L.hnodup L.unsafe_ L.partial_) := by
  have hDeclClean : ∀ n, S n = false → (scopedEngineWorld scope e₁).decl n = (scopedEngineWorld scope e₀).decl n :=
    fun n => (maskWorld_decl_eq_of_rows hE₀ hE₁ hrows hFresh n).1
  have hDeclEq : ∀ n, (maskWorld (scopedEngineWorld scope e₁) S).decl n = (maskWorld (scopedEngineWorld scope e₀) S).decl n :=
    fun n => (maskWorld_decl_eq_of_rows hE₀ hE₁ hrows hFresh n).2
  have hK : (scopedEngineWorld scope e₁).known = (scopedEngineWorld scope e₀).known := engineWorld_known_eq hkn
  have hKn₁ : KnownClean (scopedEngineWorld scope e₁) S := by unfold KnownClean; rw [hK]; exact hKn
  have hStr₁ : StringKnownClean (scopedEngineWorld scope e₁) S := StringKnownClean.of_known_eq hK hStr
  have hkm₁ : GenKnownMatch (scopedEngineWorld scope e₁) g := genKnownMatch_of_known hK hkm
  have hSub : WorldSubClosed (scopedEngineWorld scope e₁) (scopedEngineWorld scope e₁) (fun _ => false) := by
    have raw := worldSubClosed_engine hE₁
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => Iff.rfl, fun _ _ => rfl,
      (fun _ h => by cases h), fun _ _ _ _ _ => rfl, raw.decl_ty_clean, raw.decl_def_clean, raw.decl_rec_clean⟩
  have hFr := NamesFresh.of_closed hSub
    (fun n d m hd hsn he => hClosed n d m (by rw [← hDeclClean n hsn]; exact hd) hsn
      (CRowEdge.transfer (W := engineWorld e₀) (fun _ h => h) (fun _ _ h => h)
        (cRowEdge_back_engine hE₀ hxN (hDeclClean n hsn)
          (he.transfer (W := scopedEngineWorld scope e₁) (fun _ h => h) (fun _ _ h => h))))) hKn₁ hStr₁
  have hNatOp : (scopedEngineWorld scope e₁).natOp = (scopedEngineWorld scope e₀).natOp := engineWorld_natOp_of_names hnames
  have hByteOp : (maskWorld (scopedEngineWorld scope e₁) S).byteOp = (maskWorld (scopedEngineWorld scope e₀) S).byteOp := by
    change byteOpAt e₁.env = byteOpAt e₀.env
    unfold byteOpAt
    rw [hnames]
  have hByte : ByteOpSound (maskWorld (scopedEngineWorld scope e₁) S) L := by
    constructor
    · intro n bs occ rc cls op auth res co
      refine hL.byteOpSound.1 n bs occ rc ?_ (hByteOp ▸ op) (hAuthBack n occ res auth) res co
      simpa only [World.ClassIs, World.cls, hDeclEq] using cls
    · intro n bs i occ rc cls op auth res co
      refine hL.byteOpSound.2 n bs i occ rc ?_ (hByteOp ▸ op) (hAuthBack n occ res auth) res co
      simpa only [World.ClassIs, World.cls, hDeclEq] using cls
  have hProj : StrProjSound (maskWorld (scopedEngineWorld scope e₁) S) L := by
    intro e s n ol occ ι η ss c hi dec levels params lt cell known schema slot auth
    exact hCtorStr e s n ol occ η ss c hi dec levels params lt cell known
      (World.StringTypeSchema.mono_world (maskWorld_extends (scopedEngineWorld scope e₁) S) schema) slot auth
  refine ⟨hFr.1, hKn₁, hStr₁, hkm₁, worldAgreesC_retarget hL (termCell e₁.t.scope)
    (arenaCell e₁.t.u.levels) L.ps L.hnodup L.unsafe_ L.partial_
    (fun e nd h => hxN.cells e nd (by rw [← hLnd]; exact h)) (fun l v h => hxL l v (by rw [← hLsrc]; exact h))
    (fun n d _ hd _ => by rw [← hDeclEq n]; exact hd)
    (fun n occ hres => by
      obtain ⟨d, hd, hs⟩ := hL.resolveSafe n occ hres
      exact ⟨d, by rw [hDeclEq n]; exact hd, hs⟩)
    (fun n d _ hd hs => hL.resolvesSafeFoot n d (.ofKey (maskWorld_decl_some hd).1)
      (by rw [← hDeclEq n]; exact hd) hs)
    (by
      intro sp hsp
      have hfun : (maskWorld (scopedEngineWorld scope e₁) S).decl = (maskWorld (scopedEngineWorld scope e₀) S).decl := funext hDeclEq
      rw [hfun]
      exact hL.spellingsAgree sp hsp)
    (GenKnownMatch.maskWorld S hkm₁) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    (fun l v h => rawUnivEval_of_lvlEval (engineWorld_level.mp h))
    ⟨fun n d hg hd _ => ⟨hg, by rw [← hDeclEq n]; exact hd⟩, fun n d hg hd _ => ⟨hg, by rw [← hDeclEq n]; exact hd⟩,
      fun n d hg hd _ => ⟨hg, by rw [← hDeclEq n]; exact hd⟩, fun n d hg hd _ => ⟨hg, by rw [← hDeclEq n]; exact hd⟩⟩
    (fun cname op x y r occ _ _ hnop hauth hnr hres _ =>
      ⟨by rw [maskWorld_natOp, hNatOp] at hnop; rw [maskWorld_natOp]; exact hnop,
       by rw [maskWorld_authorized]; exact hAuthBack cname occ hres (by rw [maskWorld_authorized] at hauth; exact hauth),
       nativeResult_congr hDeclEq (by rw [maskWorld_known, maskWorld_known]; exact hK) hnr⟩) hByte hProj⟩


end Layered.Check
