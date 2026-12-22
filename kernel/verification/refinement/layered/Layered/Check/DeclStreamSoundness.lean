import Layered.Check.InductiveBridge
import Layered.Nbe.Sound.NatOpEquations
import Layered.Check.KernelConsistent

/-! # The initial logical world and declaration-stream soundness -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable denoteCoord ExprDenotes fixedSpellings
   litC litN)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-! ### 1. Initial Empty World & Seed `PUnit` Model -/

/-- The all-`none` `nbe.Known` table for an empty environment with no declared builtins. -/
def emptyKnown : nbe.Known :=
  { nat := none, nat_zero := none, nat_succ := none, string := none, string_of_list := none,
    char_ := none, char_of_nat := none, list := none, list_nil := none, list_cons := none,
    array := none, array_mk := none, byte_array := none, byte_array_mk := none,
    uint8 := none, uint8_of_nat := none,
    bool_true := none, bool_false := none, eager_reduce := none, and := none }

/-- The empty generation-context resolver (no fixed-spelling constants resolved yet). -/
def emptyGen : GenContextC where
  resolve _ := none
  domainOnly _ _ := rfl
  injective _ _ _ h := by cases h

/-- The empty binding table over the initial `PUnit` seed environment. -/
def emptyBinding : BindingTable Metalean.Checker.Value.punitEnv Env.Prefix.refl where
  resolve _ := none
  coord _ := none
  indDecor _ := none
  coordInj _ _ _ h := by cases h
  seedPriv _ _ h := by cases h
  support _ := none

/-- Initial logical world over `Metalean.Checker.Value.punitEnv` with empty declaration/node
tables, empty binding table, and an arbitrary initial source-level arena `srcLevels`. -/
def initLogicalWorld (srcLevels : Nat → Option level_ast.Univ) : LogicalWorld where
  ζ := Metalean.Checker.Value.punitSigs
  E := Metalean.Checker.Value.punitEnv
  hE := Metalean.Checker.Value.punitEnv_wf
  pre := Env.Prefix.refl
  B := emptyBinding
  nodes _ := none
  srcLevels := srcLevels
  ps := []
  hnodup := .nil
  unsafe_ := false
  partial_ := false


/-- The initial source-level arena created by `parse.Input.new` (`Universes::default()` seeds
index `0` with `Univ::Zero`). -/
abbrev inputNewSrcLevels : Nat → Option level_ast.Univ :=
  fun k => if k = 0 then some .Zero else none

/-- Reusable abbreviation for the `Prop`-projection motive obligation carried by `WorldAgreesC`. -/
def PropProjMotiveOK (L : LogicalWorld) : Prop :=
  ∀ {ι : IndSig} (η : Head L.ζ (.inductive ι)) (dec : IndBlockDecor L.E η),
    L.B.indDecor η = some dec → Leap.SessionTheory.PropProjMotiveOKForDecor L.E L.pre η dec

/-- `PUnit` has universe level `Level.param 0 ≠ .zero`, so `PropProjMotiveOK (initLogicalWorld srcLevels)`
holds vacuously for every initial source-level arena `srcLevels`. -/
theorem propProjMotiveOK_init (srcLevels : Nat → Option level_ast.Univ) :
    PropProjMotiveOK (initLogicalWorld srcLevels) := by
  intro ι η dec _ sSort c hi ℓ ls g hlv0 _
  cases η with
  | here =>
    exfalso
    have h1 : (Level.param (⟨0, by decide⟩ : Param 1)).eval (fun _ => 1) =
        (Level.zero : Level 1).eval (fun _ => 1) := by
      have hblk : (Metalean.Checker.Value.punitEnv.get Head.here).block.level =
          Level.param ⟨0, by decide⟩ := rfl
      change (Metalean.Checker.Value.punitEnv.get Head.here).block.level = Level.zero at hlv0
      rw [← hblk, hlv0]
    simp at h1
  | there η' => cases η'


/-- **Generalized base case of declaration-stream soundness:** any initial physical world with no
declarations, no term nodes, empty known builtins, and source levels matching `srcLevels`
satisfies `WorldAgreesC` with `initLogicalWorld srcLevels` for every footprint predicate `K`. -/
theorem initWorld_worldAgreesC {W : World} {K : U32 → Prop}
    (srcLevels : Nat → Option level_ast.Univ)
    (hDecl : ∀ n, W.decl n = none)
    (hNode : ∀ e, W.node e = none)
    (hSrc : ∀ l u, W.srcLevel l = some u → srcLevels l.val = some u)
    (hLvl : ∀ l u, W.level l = some u → RawUnivEval srcLevels l u)
    (hKnown : W.known = emptyKnown) :
    WorldAgreesC W emptyGen K (initLogicalWorld srcLevels) where
  declSound := fun _ _ _ _ hres => by cases hres
  resolveSafe := fun _ _ hres => by cases hres
  resolvesSafeFoot := fun n _ _ hd _ => by rw [hDecl n] at hd; cases hd
  spellingsAgree := fun _ _ => rfl
  knownMatch := by
    constructor <;>
      simp [hKnown, emptyKnown, emptyGen]
  nodesAgree := fun e _ h => by rw [hNode e] at h; cases h
  nodesAgreeInv := fun _ _ h => by cases h
  ctorCoordKind := fun _ _ _ _ _ _ _ _ hres _ => by cases hres
  srcLevelsAgree := hSrc
  levelsAgree := hLvl
  reservedBuiltins :=
    ⟨(fun _ _ h _ _ => by cases h),
     (fun _ _ h _ _ => by cases h),
     (fun _ _ h _ _ => by cases h),
     (fun _ _ h _ _ => by cases h)⟩
  nativeSound := fun _ _ _ _ _ _ _ _ _ _ _ hres => by cases hres
  byteOpSound := by
    constructor
    · intro _ _ _ _ _ _ _ res; cases res
    · intro _ _ _ _ _ _ _ _ res; cases res
  strProjSound := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ res; cases res
  propProjMotiveOK := propProjMotiveOK_init srcLevels


/-- Standard set-theoretic model of the initial `PUnit` seed environment. -/
noncomputable def punitModel : Env.Model.{0} Metalean.Checker.Value.punitEnv :=
  Env.Model.nil.addInductive .nil
    (Metalean.Checker.Value.PUnit.wf Env.nil)
    Metalean.Checker.Value.punit_setSmall


/-! ### 3. Single-Step `WorldAgreesC` + `EnvWF` Preservation -/

/-- A checked kernel state pairing a physical world, generation context, footprint predicate, and
agreeing `LogicalWorld`. -/
structure CheckedWorld where
  W : World
  g : GenContextC
  K : U32 → Prop
  L : LogicalWorld

/-- Helper: lift `ExprDenotes` + `ExprProjTeleOK` + closed typing across a single `Env.Prefix` step. -/
private theorem lift_closed_expr_step {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : Metalean.Checker.Value.punitEnv.as ⟶ E₀.as}
    {pre₁ : Metalean.Checker.Value.punitEnv.as ⟶ E₁.as}
    {B₀ : BindingTable E₀ pre₀} {B₁ : BindingTable E₁ pre₁}
    {nodes₀ nodes₁ : Nat → Option expr_ast.Node}
    {srcLevels₀ srcLevels₁ : Nat → Option level_ast.Univ}
    {ps : List U32} {hnd : ps.Nodup} {e : U32} {e₀ T₀ : Expr ζ₀ ps.length 0}
    (stepPre : E₀.as ⟶ E₁.as)
    (hext : BindingTableExtends B₀ B₁ stepPre)
    (hndMono : ∀ k nd, nodes₀ k = some nd → nodes₁ k = some nd)
    (hlevMono : ∀ l u, srcLevels₀ l = some u → srcLevels₁ l = some u)
    (hD : ExprDenotes E₀ .all B₀ nodes₀ srcLevels₀ ps hnd .nil (fun _ => none) e e₀)
    (hP : ExprProjTeleOK E₀ B₀ nodes₀ e e₀)
    (hTy : E₀[.nil] ⊢ e₀ : T₀) :
    ExprDenotes E₁ .all B₁ nodes₁ srcLevels₁ ps hnd .nil (fun _ => none) e (e₀.map stepPre.sigs) ∧
    ExprProjTeleOK E₁ B₁ nodes₁ e (e₀.map stepPre.sigs) ∧
    (E₁[.nil] ⊢ e₀.map stepPre.sigs : T₀.map stepPre.sigs) :=
  ⟨exprDenotes_map_env hext hndMono hlevMono hD,
   exprProjTeleOK_map_env hext hndMono hP,
   hTy.map stepPre⟩

/-- **Single-step `Axiom` admission:**
given a checked safe declaration certificate in `L₀`, admits
`E₁ = L₀.E.snoc (.axiom ty₀)` and preserves `EnvWF` and `WorldAgreesC` across the step. -/
theorem const_decl_step_axiom_sound {W₀ W₁ : World} {g₀ g₁ : GenContextC} {K₀ K₁ : U32 → Prop}
    {L₀ : LogicalWorld} {nNew : U32} {dNew : DeclInfo} {hndNew : dNew.params.Nodup} {occNew : Occurrence}
    {ty₀ : Expr L₀.ζ dNew.params.length 0} {u : Level dNew.params.length}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (hKind : dNew.kind = .Axiom)
    (htyD : ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels dNew.params hndNew .nil (fun _ => none) dNew.ty ty₀)
    (htyP : ExprProjTeleOK L₀.E L₀.B L₀.nodes dNew.ty ty₀)
    (htyTy : L₀.E[.nil] ⊢ ty₀ : .sort u)
    (nodes₁ : Nat → Option expr_ast.Node) (srcLevels₁ : Nat → Option level_ast.Univ)
    (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
    (B₁ : BindingTable (L₀.E.snoc (.axiom ty₀)) L₀.pre.step)
    (hext : BindingTableExtends L₀.B B₁ (.step .refl))
    (hndMono : ∀ e nd, L₀.nodes e = some nd → nodes₁ e = some nd)
    (hlevMono : ∀ l v, L₀.srcLevels l = some v → srcLevels₁ l = some v)
    (hdecInj : ∀ {ι : IndSig} (η : Head L₀.ζ (.inductive ι))
      (dec₁ : IndBlockDecor (L₀.E.snoc (.axiom ty₀)) (η.map (.step .refl))),
      B₁.indDecor (η.map (.step .refl)) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
    (hcoNew : B₁.coord occNew = some (.const .axiom dNew.params.length .here))
    (hDeclNew : ∀ n d occ, W₁.decl n = some d → B₁.resolve n = some occ →
      (W₀.decl n = some d ∧ L₀.B.resolve n = some occ) ∨ (n = nNew ∧ d = dNew ∧ occ = occNew))
    (hResolveSafe : ∀ n occ, B₁.resolve n = some occ → ∃ d, W₁.decl n = some d ∧ d.Safe)
    (hResolvesFoot : ∀ n d, CFootprint W₁ g₁ K₁ n → W₁.decl n = some d → d.Safe →
      ∃ occ, B₁.resolve n = some occ)
    (hSpellings : ∀ sp ∈ fixedSpellings,
      match g₁.resolve sp with
      | none => B₁.support sp = none
      | some n =>
        match W₁.decl n with
        | some d =>
          if d.unsafe_ = false ∧ d.partial_ = false then
            ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
          else B₁.support sp = none
        | none => B₁.support sp = none)
    (hKnown : GenKnownMatch W₁ g₁)
    (hNodesAgree : ∀ e nd, W₁.node e = some nd → nodes₁ e.val = some nd)
    (hNodesAgreeInv : ∀ e nd, nodes₁ e.val = some nd → W₁.node e = some nd)
    (hSrcLevels : ∀ l v, W₁.srcLevel l = some v → srcLevels₁ l.val = some v)
    (hLevels : ∀ l v, W₁.level l = some v → RawUnivEval srcLevels₁ l v)
    (hReservedStep :
      (∀ n d, g₁.resolve `Nat = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Nat.zero = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat.zero = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Nat.succ = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat.succ = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Bool = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Bool = some n ∧ W₀.decl n = some d))
    (hNatStep : ∀ cname op x y r occ rc,
      W₁.ClassIs cname .Definition → W₁.natOp cname = some op → W₁.authorized cname →
      NativeResult W₁ op x y r → B₁.resolve cname = some occ → B₁.coord occ = some rc →
      ∃ rc₀, W₀.ClassIs cname .Definition ∧ W₀.natOp cname = some op ∧ W₀.authorized cname ∧
        NativeResult W₀ op x y r ∧ L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧
        rc = rc₀.map (.step .refl))
    (hByte : ByteOpSound W₁ (LogicalWorld.mk _ (L₀.E.snoc (.axiom ty₀))
      (.snoc L₀.hE (.axiom ⟨u, htyTy⟩))
      L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁))
    (hStr : StrProjSound W₁ (LogicalWorld.mk _ (L₀.E.snoc (.axiom ty₀))
      (.snoc L₀.hE (.axiom ⟨u, htyTy⟩))
      L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁))
    (hPropProj : PropProjMotiveOK (LogicalWorld.mk _ (L₀.E.snoc (.axiom ty₀))
      (.snoc L₀.hE (.axiom ⟨u, htyTy⟩))
      L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁)) :
    let hE₁ : EnvWF (L₀.E.snoc (.axiom ty₀)) := .snoc L₀.hE (.axiom ⟨u, htyTy⟩)
    let L₁ : LogicalWorld := LogicalWorld.mk _ (L₀.E.snoc (.axiom ty₀))
      hE₁ L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁
    WorldAgreesC W₁ g₁ K₁ L₁ := by
  have hE₁ : EnvWF (L₀.E.snoc (.axiom ty₀)) := .snoc L₀.hE (.axiom ⟨u, htyTy⟩)
  let L₁ : LogicalWorld := LogicalWorld.mk _ (L₀.E.snoc (.axiom ty₀))
    hE₁ L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁
  have hNew : RowReadsAsC L₁ dNew occNew := by
    have ⟨htyD₁, htyP₁, htyTy₁⟩ :=
      lift_closed_expr_step (E₁ := L₀.E.snoc (.axiom ty₀)) (B₁ := B₁) (.step .refl) hext
        hndMono hlevMono htyD htyP htyTy
    exact rowReadsAsC_new_axiom (hnd := hndNew) hKind hcoNew htyD₁ htyP₁ htyTy₁
  have hCtorKind := ctorCoordKind_lift_step (W₁ := W₁) (L₁ := L₁) hL₀ (.step .refl) hext
    (fun n d occ ι η sSort c hd hres hco => by
      rcases hDeclNew n d occ hd hres with ⟨hd0, hres0⟩ | ⟨rfl, rfl, rfl⟩
      · obtain ⟨rc₀, _, _, _, hco0, _⟩ := hL₀.declSound n d occ hd0 hres0
        exact .inl ⟨hd0, hres0, rc₀, hco0⟩
      · rw [hcoNew] at hco; cases hco)
  refine worldAgrees_extend_step hL₀ (.step .refl) hext hndMono hlevMono hdecInj
    (fun n d occ hd hres => by
      rcases hDeclNew n d occ hd hres with hOld | ⟨rfl, rfl, rfl⟩
      · exact .inl hOld
      · exact .inr hNew)
    hResolveSafe hResolvesFoot hSpellings hKnown hNodesAgree hNodesAgreeInv
    hCtorKind hSrcLevels hLevels ?_ ?_ hByte hStr hPropProj
  · exact reservedBuiltins_lift_step (L₁ := L₁) hL₀ (.step .refl) hext
      (fun n d hg hd hs => let h := hReservedStep.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.2.2 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
  · exact nativeSound_lift_step (L₁ := L₁) hL₀ (.step .refl) hext
      (fun cname op x y r occ rc h1 h2 h3 h4 h5 h6 =>
        .inl (hNatStep cname op x y r occ rc h1 h2 h3 h4 h5 h6))

/-- **Single-step `Opaque` (including `Theorem`) admission:**
admits `E₁ = L₀.E.snoc (.opaque ty₀)` from a checked type and value derivation and preserves
`EnvWF` and `WorldAgreesC` across the step. -/
theorem const_decl_step_opaque_sound {W₀ W₁ : World} {g₀ g₁ : GenContextC} {K₀ K₁ : U32 → Prop}
    {L₀ : LogicalWorld} {nNew : U32} {dNew : DeclInfo} {hndNew : dNew.params.Nodup} {occNew : Occurrence}
    {ty₀ v₀ : Expr L₀.ζ dNew.params.length 0} {u : Level dNew.params.length}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (hKind : dNew.kind = .Opaque)
    (htyD : ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels dNew.params hndNew .nil (fun _ => none) dNew.ty ty₀)
    (htyP : ExprProjTeleOK L₀.E L₀.B L₀.nodes dNew.ty ty₀)
    (htyTy : L₀.E[.nil] ⊢ ty₀ : .sort u)
    (hvTy : L₀.E[.nil] ⊢ v₀ : ty₀)
    (nodes₁ : Nat → Option expr_ast.Node) (srcLevels₁ : Nat → Option level_ast.Univ)
    (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
    (B₁ : BindingTable (L₀.E.snoc (.opaque ty₀)) L₀.pre.step)
    (hext : BindingTableExtends L₀.B B₁ (.step .refl))
    (hndMono : ∀ e nd, L₀.nodes e = some nd → nodes₁ e = some nd)
    (hlevMono : ∀ l v, L₀.srcLevels l = some v → srcLevels₁ l = some v)
    (hdecInj : ∀ {ι : IndSig} (η : Head L₀.ζ (.inductive ι))
      (dec₁ : IndBlockDecor (L₀.E.snoc (.opaque ty₀)) (η.map (.step .refl))),
      B₁.indDecor (η.map (.step .refl)) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
    (hcoNew : B₁.coord occNew = some (.const .opaque dNew.params.length .here))
    (hDeclNew : ∀ n d occ, W₁.decl n = some d → B₁.resolve n = some occ →
      (W₀.decl n = some d ∧ L₀.B.resolve n = some occ) ∨ (n = nNew ∧ d = dNew ∧ occ = occNew))
    (hResolveSafe : ∀ n occ, B₁.resolve n = some occ → ∃ d, W₁.decl n = some d ∧ d.Safe)
    (hResolvesFoot : ∀ n d, CFootprint W₁ g₁ K₁ n → W₁.decl n = some d → d.Safe →
      ∃ occ, B₁.resolve n = some occ)
    (hSpellings : ∀ sp ∈ fixedSpellings,
      match g₁.resolve sp with
      | none => B₁.support sp = none
      | some n =>
        match W₁.decl n with
        | some d =>
          if d.unsafe_ = false ∧ d.partial_ = false then
            ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
          else B₁.support sp = none
        | none => B₁.support sp = none)
    (hKnown : GenKnownMatch W₁ g₁)
    (hNodesAgree : ∀ e nd, W₁.node e = some nd → nodes₁ e.val = some nd)
    (hNodesAgreeInv : ∀ e nd, nodes₁ e.val = some nd → W₁.node e = some nd)
    (hSrcLevels : ∀ l v, W₁.srcLevel l = some v → srcLevels₁ l.val = some v)
    (hLevels : ∀ l v, W₁.level l = some v → RawUnivEval srcLevels₁ l v)
    (hReservedStep :
      (∀ n d, g₁.resolve `Nat = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Nat.zero = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat.zero = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Nat.succ = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat.succ = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Bool = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Bool = some n ∧ W₀.decl n = some d))
    (hNatStep : ∀ cname op x y r occ rc,
      W₁.ClassIs cname .Definition → W₁.natOp cname = some op → W₁.authorized cname →
      NativeResult W₁ op x y r → B₁.resolve cname = some occ → B₁.coord occ = some rc →
      ∃ rc₀, W₀.ClassIs cname .Definition ∧ W₀.natOp cname = some op ∧ W₀.authorized cname ∧
        NativeResult W₀ op x y r ∧ L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧
        rc = rc₀.map (.step .refl))
    (hByte : ByteOpSound W₁ (LogicalWorld.mk _ (L₀.E.snoc (.opaque ty₀))
      (.snoc L₀.hE (.opaque hvTy ⟨u, htyTy⟩))
      L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁))
    (hStr : StrProjSound W₁ (LogicalWorld.mk _ (L₀.E.snoc (.opaque ty₀))
      (.snoc L₀.hE (.opaque hvTy ⟨u, htyTy⟩))
      L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁))
    (hPropProj : PropProjMotiveOK (LogicalWorld.mk _ (L₀.E.snoc (.opaque ty₀))
      (.snoc L₀.hE (.opaque hvTy ⟨u, htyTy⟩))
      L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁)) :
    let hE₁ : EnvWF (L₀.E.snoc (.opaque ty₀)) := .snoc L₀.hE (.opaque hvTy ⟨u, htyTy⟩)
    let L₁ : LogicalWorld := LogicalWorld.mk _ (L₀.E.snoc (.opaque ty₀))
      hE₁ L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁
    WorldAgreesC W₁ g₁ K₁ L₁ := by
  have hE₁ : EnvWF (L₀.E.snoc (.opaque ty₀)) := .snoc L₀.hE (.opaque hvTy ⟨u, htyTy⟩)
  let L₁ : LogicalWorld := LogicalWorld.mk _ (L₀.E.snoc (.opaque ty₀))
    hE₁ L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁
  have hNew : RowReadsAsC L₁ dNew occNew := by
    have ⟨htyD₁, htyP₁, htyTy₁⟩ :=
      lift_closed_expr_step (E₁ := L₀.E.snoc (.opaque ty₀)) (B₁ := B₁) (.step .refl) hext
        hndMono hlevMono htyD htyP htyTy
    exact rowReadsAsC_new_opaque (hnd := hndNew) hKind hcoNew htyD₁ htyP₁ htyTy₁
  have hCtorKind := ctorCoordKind_lift_step (W₁ := W₁) (L₁ := L₁) hL₀ (.step .refl) hext
    (fun n d occ ι η sSort c hd hres hco => by
      rcases hDeclNew n d occ hd hres with ⟨hd0, hres0⟩ | ⟨rfl, rfl, rfl⟩
      · obtain ⟨rc₀, _, _, _, hco0, _⟩ := hL₀.declSound n d occ hd0 hres0
        exact .inl ⟨hd0, hres0, rc₀, hco0⟩
      · rw [hcoNew] at hco; cases hco)
  refine worldAgrees_extend_step hL₀ (.step .refl) hext hndMono hlevMono hdecInj
    (fun n d occ hd hres => by
      rcases hDeclNew n d occ hd hres with hOld | ⟨rfl, rfl, rfl⟩
      · exact .inl hOld
      · exact .inr hNew)
    hResolveSafe hResolvesFoot hSpellings hKnown hNodesAgree hNodesAgreeInv
    hCtorKind hSrcLevels hLevels ?_ ?_ hByte hStr hPropProj
  · exact reservedBuiltins_lift_step (L₁ := L₁) hL₀ (.step .refl) hext
      (fun n d hg hd hs => let h := hReservedStep.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.2.2 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
  · exact nativeSound_lift_step (L₁ := L₁) hL₀ (.step .refl) hext
      (fun cname op x y r occ rc h1 h2 h3 h4 h5 h6 =>
        .inl (hNatStep cname op x y r occ rc h1 h2 h3 h4 h5 h6))

/-- **Single-step safe `Definition` admission (including authorized `Nat.*` native ops):**
admits `E₁ = L₀.E.snoc (.def ty₀ v₀)` from a checked type and body derivation, discharging
δ-unfolding via `rowReadsAsC_new_def` and allowing newly authorized `Nat.*` ops to be discharged
via `Layered.Nbe.Sound.nativeSound_of_all_natOpEq`. -/
theorem const_decl_step_def_sound {W₀ W₁ : World} {g₀ g₁ : GenContextC} {K₀ K₁ : U32 → Prop}
    {L₀ : LogicalWorld} {nNew : U32} {dNew : DeclInfo} {hndNew : dNew.params.Nodup} {occNew : Occurrence}
    {val : U32} {hints}
    {ty₀ v₀ : Expr L₀.ζ dNew.params.length 0} {u : Level dNew.params.length}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (hKind : dNew.kind = .Definition val hints)
    (htyD : ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels dNew.params hndNew .nil (fun _ => none) dNew.ty ty₀)
    (htyP : ExprProjTeleOK L₀.E L₀.B L₀.nodes dNew.ty ty₀)
    (htyTy : L₀.E[.nil] ⊢ ty₀ : .sort u)
    (hvD : ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels dNew.params hndNew .nil (fun _ => none) val v₀)
    (hvP : ExprProjTeleOK L₀.E L₀.B L₀.nodes val v₀)
    (hvTy : L₀.E[.nil] ⊢ v₀ : ty₀)
    (nodes₁ : Nat → Option expr_ast.Node) (srcLevels₁ : Nat → Option level_ast.Univ)
    (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
    (B₁ : BindingTable (L₀.E.snoc (.def ty₀ v₀)) L₀.pre.step)
    (hext : BindingTableExtends L₀.B B₁ (.step .refl))
    (hndMono : ∀ e nd, L₀.nodes e = some nd → nodes₁ e = some nd)
    (hlevMono : ∀ l v, L₀.srcLevels l = some v → srcLevels₁ l = some v)
    (hdecInj : ∀ {ι : IndSig} (η : Head L₀.ζ (.inductive ι))
      (dec₁ : IndBlockDecor (L₀.E.snoc (.def ty₀ v₀)) (η.map (.step .refl))),
      B₁.indDecor (η.map (.step .refl)) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
    (hcoNew : B₁.coord occNew = some (.const .def dNew.params.length .here))
    (hDeclNew : ∀ n d occ, W₁.decl n = some d → B₁.resolve n = some occ →
      (W₀.decl n = some d ∧ L₀.B.resolve n = some occ) ∨ (n = nNew ∧ d = dNew ∧ occ = occNew))
    (hResolveSafe : ∀ n occ, B₁.resolve n = some occ → ∃ d, W₁.decl n = some d ∧ d.Safe)
    (hResolvesFoot : ∀ n d, CFootprint W₁ g₁ K₁ n → W₁.decl n = some d → d.Safe →
      ∃ occ, B₁.resolve n = some occ)
    (hSpellings : ∀ sp ∈ fixedSpellings,
      match g₁.resolve sp with
      | none => B₁.support sp = none
      | some n =>
        match W₁.decl n with
        | some d =>
          if d.unsafe_ = false ∧ d.partial_ = false then
            ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
          else B₁.support sp = none
        | none => B₁.support sp = none)
    (hKnown : GenKnownMatch W₁ g₁)
    (hNodesAgree : ∀ e nd, W₁.node e = some nd → nodes₁ e.val = some nd)
    (hNodesAgreeInv : ∀ e nd, nodes₁ e.val = some nd → W₁.node e = some nd)
    (hSrcLevels : ∀ l v, W₁.srcLevel l = some v → srcLevels₁ l.val = some v)
    (hLevels : ∀ l v, W₁.level l = some v → RawUnivEval srcLevels₁ l v)
    (hReservedStep :
      (∀ n d, g₁.resolve `Nat = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Nat.zero = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat.zero = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Nat.succ = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat.succ = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Bool = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Bool = some n ∧ W₀.decl n = some d))
    (hNatStep : ∀ cname op x y r occ rc,
      W₁.ClassIs cname .Definition → W₁.natOp cname = some op → W₁.authorized cname →
      NativeResult W₁ op x y r → B₁.resolve cname = some occ → B₁.coord occ = some rc →
      (∃ rc₀, W₀.ClassIs cname .Definition ∧ W₀.natOp cname = some op ∧ W₀.authorized cname ∧
        NativeResult W₀ op x y r ∧ L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧
        rc = rc₀.map (.step .refl)) ∨
      (∃ (h' a' b' T r' : Expr (L₀.ζ.snoc (.const .def dNew.params.length)) 0 0),
        denoteCoord (L₀.E.snoc (.def ty₀ v₀)) B₁ rc List.nil = some h' ∧
        litN (L₀.E.snoc (.def ty₀ v₀)) B₁ x = some a' ∧
        litN (L₀.E.snoc (.def ty₀ v₀)) B₁ y = some b' ∧
        (∀ z, r = .nat z → litN (L₀.E.snoc (.def ty₀ v₀)) B₁ z = some r') ∧
        (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
          ∃ bocc brc, B₁.resolve bname = some bocc ∧ B₁.coord bocc = some brc ∧
            denoteCoord (L₀.E.snoc (.def ty₀ v₀)) B₁ brc List.nil = some r') ∧
        ((L₀.E.snoc (.def ty₀ v₀))[.nil] ⊢ .app (.app h' a') b' ≡ r' : T)))
    (hByte : ByteOpSound W₁ (LogicalWorld.mk _ (L₀.E.snoc (.def ty₀ v₀))
      (.snoc L₀.hE (.def ⟨u, htyTy⟩ hvTy))
      L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁))
    (hStr : StrProjSound W₁ (LogicalWorld.mk _ (L₀.E.snoc (.def ty₀ v₀))
      (.snoc L₀.hE (.def ⟨u, htyTy⟩ hvTy))
      L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁))
    (hPropProj : PropProjMotiveOK (LogicalWorld.mk _ (L₀.E.snoc (.def ty₀ v₀))
      (.snoc L₀.hE (.def ⟨u, htyTy⟩ hvTy))
      L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁)) :
    let hE₁ : EnvWF (L₀.E.snoc (.def ty₀ v₀)) := .snoc L₀.hE (.def ⟨u, htyTy⟩ hvTy)
    let L₁ : LogicalWorld := LogicalWorld.mk _ (L₀.E.snoc (.def ty₀ v₀))
      hE₁ L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁
    WorldAgreesC W₁ g₁ K₁ L₁ := by
  have hE₁ : EnvWF (L₀.E.snoc (.def ty₀ v₀)) := .snoc L₀.hE (.def ⟨u, htyTy⟩ hvTy)
  let L₁ : LogicalWorld := LogicalWorld.mk _ (L₀.E.snoc (.def ty₀ v₀))
    hE₁ L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁
  have hNew : RowReadsAsC L₁ dNew occNew := by
    have ⟨htyD₁, htyP₁, htyTy₁⟩ :=
      lift_closed_expr_step (E₁ := L₀.E.snoc (.def ty₀ v₀)) (B₁ := B₁) (.step .refl) hext
        hndMono hlevMono htyD htyP htyTy
    have ⟨hvD₁, hvP₁, hvTy₁⟩ :=
      lift_closed_expr_step (E₁ := L₀.E.snoc (.def ty₀ v₀)) (B₁ := B₁) (.step .refl) hext
        hndMono hlevMono hvD hvP hvTy
    exact rowReadsAsC_new_def (hnd := hndNew) hKind hcoNew htyD₁ htyP₁ htyTy₁ hvD₁ hvP₁ hvTy₁
  have hCtorKind := ctorCoordKind_lift_step (W₁ := W₁) (L₁ := L₁) hL₀ (.step .refl) hext
    (fun n d occ ι η sSort c hd hres hco => by
      rcases hDeclNew n d occ hd hres with ⟨hd0, hres0⟩ | ⟨rfl, rfl, rfl⟩
      · obtain ⟨rc₀, _, _, _, hco0, _⟩ := hL₀.declSound n d occ hd0 hres0
        exact .inl ⟨hd0, hres0, rc₀, hco0⟩
      · rw [hcoNew] at hco; cases hco)
  refine worldAgrees_extend_step hL₀ (.step .refl) hext hndMono hlevMono hdecInj
    (fun n d occ hd hres => by
      rcases hDeclNew n d occ hd hres with hOld | ⟨rfl, rfl, rfl⟩
      · exact .inl hOld
      · exact .inr hNew)
    hResolveSafe hResolvesFoot hSpellings hKnown hNodesAgree hNodesAgreeInv
    hCtorKind hSrcLevels hLevels ?_ ?_ hByte hStr hPropProj
  · exact reservedBuiltins_lift_step (L₁ := L₁) hL₀ (.step .refl) hext
      (fun n d hg hd hs => let h := hReservedStep.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.2.2 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
  · exact nativeSound_lift_step (L₁ := L₁) hL₀ (.step .refl) hext hNatStep

/-- **Single-step `Quot` (`kind = "type"`) admission:**
admits `E₁ = L₀.E.snoc (.quot (qr := .raised) ηeq)` from a verified `Eq` head (`EntryWF.quot`) and a checked
`Quot` type, discharging `RowReadsAsC` via `rowReadsAsC_new_quot`
and preserving `EnvWF` and `WorldAgreesC`. -/
theorem quot_decl_step_type_sound {W₀ W₁ : World} {g₀ g₁ : GenContextC} {K₀ K₁ : U32 → Prop}
    {L₀ : LogicalWorld} {nNew : U32} {dNew : DeclInfo} {hndNew : dNew.params.Nodup} {occNew : Occurrence}
    {ηeq : Head L₀.ζ (.inductive Eq.sig)}
    {ty₀ : Expr L₀.ζ dNew.params.length 0} {u : Level dNew.params.length}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (hEq : (L₀.E.get ηeq).block = Eq.block)
    (hKind : dNew.kind = .Quot "type")
    (htyD : ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels dNew.params hndNew .nil (fun _ => none) dNew.ty ty₀)
    (htyP : ExprProjTeleOK L₀.E L₀.B L₀.nodes dNew.ty ty₀)
    (htyTy : L₀.E[.nil] ⊢ ty₀ : .sort u)
    (nodes₁ : Nat → Option expr_ast.Node) (srcLevels₁ : Nat → Option level_ast.Univ)
    (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
    (B₁ : BindingTable (L₀.E.snoc (.quot (qr := .raised) ηeq)) L₀.pre.step)
    (hext : BindingTableExtends L₀.B B₁ (.step .refl))
    (hndMono : ∀ e nd, L₀.nodes e = some nd → nodes₁ e = some nd)
    (hlevMono : ∀ l v, L₀.srcLevels l = some v → srcLevels₁ l = some v)
    (hdecInj : ∀ {ι : IndSig} (η : Head L₀.ζ (.inductive ι))
      (dec₁ : IndBlockDecor (L₀.E.snoc (.quot (qr := .raised) ηeq)) (η.map (.step .refl))),
      B₁.indDecor (η.map (.step .refl)) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
    (hcoNew : B₁.coord occNew = some (.quotTy .here))
    (hDeclNew : ∀ n d occ, W₁.decl n = some d → B₁.resolve n = some occ →
      (W₀.decl n = some d ∧ L₀.B.resolve n = some occ) ∨ (n = nNew ∧ d = dNew ∧ occ = occNew))
    (hResolveSafe : ∀ n occ, B₁.resolve n = some occ → ∃ d, W₁.decl n = some d ∧ d.Safe)
    (hResolvesFoot : ∀ n d, CFootprint W₁ g₁ K₁ n → W₁.decl n = some d → d.Safe →
      ∃ occ, B₁.resolve n = some occ)
    (hSpellings : ∀ sp ∈ fixedSpellings,
      match g₁.resolve sp with
      | none => B₁.support sp = none
      | some n =>
        match W₁.decl n with
        | some d =>
          if d.unsafe_ = false ∧ d.partial_ = false then
            ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
          else B₁.support sp = none
        | none => B₁.support sp = none)
    (hKnown : GenKnownMatch W₁ g₁)
    (hNodesAgree : ∀ e nd, W₁.node e = some nd → nodes₁ e.val = some nd)
    (hNodesAgreeInv : ∀ e nd, nodes₁ e.val = some nd → W₁.node e = some nd)
    (hSrcLevels : ∀ l v, W₁.srcLevel l = some v → srcLevels₁ l.val = some v)
    (hLevels : ∀ l v, W₁.level l = some v → RawUnivEval srcLevels₁ l v)
    (hReservedStep :
      (∀ n d, g₁.resolve `Nat = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Nat.zero = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat.zero = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Nat.succ = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat.succ = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Bool = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Bool = some n ∧ W₀.decl n = some d))
    (hNatStep : ∀ cname op x y r occ rc,
      W₁.ClassIs cname .Definition → W₁.natOp cname = some op → W₁.authorized cname →
      NativeResult W₁ op x y r → B₁.resolve cname = some occ → B₁.coord occ = some rc →
      ∃ rc₀, W₀.ClassIs cname .Definition ∧ W₀.natOp cname = some op ∧ W₀.authorized cname ∧
        NativeResult W₀ op x y r ∧ L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧
        rc = rc₀.map (.step .refl))
    (hByte : ByteOpSound W₁ (LogicalWorld.mk _ (L₀.E.snoc (.quot (qr := .raised) ηeq))
      (.snoc L₀.hE (.quot hEq)) L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁))
    (hStr : StrProjSound W₁ (LogicalWorld.mk _ (L₀.E.snoc (.quot (qr := .raised) ηeq))
      (.snoc L₀.hE (.quot hEq)) L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁))
    (hHeadTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = dNew.params.length),
      ∃ H : HeadSpec (L₀.ζ.snoc (.quot .raised)) ℓ,
        quotHeadSpec (L₀.E.snoc (.quot (qr := .raised) ηeq)) .here .type ls = some H ∧
        ((L₀.E.snoc (.quot (qr := .raised) ηeq))[.nil] ⊢ H.type ≡
          (ty₀.map (.step .refl)){fun i : Param dNew.params.length => ls[i.val]'(by have := i.isLt; omega)} typ))
    (hPropProj : PropProjMotiveOK (LogicalWorld.mk _ (L₀.E.snoc (.quot (qr := .raised) ηeq))
      (.snoc L₀.hE (.quot hEq)) L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁)) :
    let hE₁ : EnvWF (L₀.E.snoc (.quot (qr := .raised) ηeq)) := .snoc L₀.hE (.quot hEq)
    let L₁ : LogicalWorld := LogicalWorld.mk _ (L₀.E.snoc (.quot (qr := .raised) ηeq))
      hE₁ L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁
    WorldAgreesC W₁ g₁ K₁ L₁ := by
  have hE₁ : EnvWF (L₀.E.snoc (.quot (qr := .raised) ηeq)) := .snoc L₀.hE (.quot hEq)
  let L₁ : LogicalWorld := LogicalWorld.mk _ (L₀.E.snoc (.quot (qr := .raised) ηeq))
    hE₁ L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁
  have hNew : RowReadsAsC L₁ dNew occNew := by
    have ⟨htyD₁, htyP₁, htyTy₁⟩ :=
      lift_closed_expr_step (E₁ := L₀.E.snoc (.quot (qr := .raised) ηeq)) (B₁ := B₁) (.step .refl) hext
        hndMono hlevMono htyD htyP htyTy
    refine rowReadsAsC_new_quot (L₁ := L₁) (hnd := hndNew) (η := .here)
      (rc := .quotTy .here) (ty₀ := ty₀.map (.step .refl)) (u := u)
      hKind hcoNew ⟨fun _ => rfl, fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      ⟨.type, .inl ⟨rfl, rfl⟩⟩ htyD₁ htyP₁ htyTy₁ ?_
    intro ℓ ls hlen qk hqk
    rcases hqk with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hHeadTy ls hlen
    · cases h
    · cases h
    · cases h
  have hCtorKind := ctorCoordKind_lift_step (W₁ := W₁) (L₁ := L₁) hL₀ (.step .refl) hext
    (fun n d occ ι η sSort c hd hres hco => by
      rcases hDeclNew n d occ hd hres with ⟨hd0, hres0⟩ | ⟨rfl, rfl, rfl⟩
      · obtain ⟨rc₀, _, _, _, hco0, _⟩ := hL₀.declSound n d occ hd0 hres0
        exact .inl ⟨hd0, hres0, rc₀, hco0⟩
      · rw [hcoNew] at hco; cases hco)
  refine worldAgrees_extend_step hL₀ (.step .refl) hext hndMono hlevMono hdecInj
    (fun n d occ hd hres => by
      rcases hDeclNew n d occ hd hres with hOld | ⟨rfl, rfl, rfl⟩
      · exact .inl hOld
      · exact .inr hNew)
    hResolveSafe hResolvesFoot hSpellings hKnown hNodesAgree hNodesAgreeInv
    hCtorKind hSrcLevels hLevels ?_ ?_ hByte hStr hPropProj
  · exact reservedBuiltins_lift_step (L₁ := L₁) hL₀ (.step .refl) hext
      (fun n d hg hd hs => let h := hReservedStep.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.2.2 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
  · exact nativeSound_lift_step (L₁ := L₁) hL₀ (.step .refl) hext
      (fun cname op x y r occ rc h1 h2 h3 h4 h5 h6 =>
        .inl (hNatStep cname op x y r occ rc h1 h2 h3 h4 h5 h6))

/-- **Single-step `Quot.mk` / `Quot.lift` / `Quot.ind` admission:**
attaches a new quotient member binding coordinate to an already-admitted `η : Head L₀.ζ (.quot .raised)`
(keeping `L₁.E = L₀.E`, `stepPre = Env.Prefix.refl`) and preserves `WorldAgreesC`. -/
theorem quot_decl_step_member_sound {W₀ W₁ : World} {g₀ g₁ : GenContextC} {K₀ K₁ : U32 → Prop}
    {L₀ : LogicalWorld} {nNew : U32} {dNew : DeclInfo} {hndNew : dNew.params.Nodup} {occNew : Occurrence}
    {q : String} {η : Head L₀.ζ (.quot .raised)} {rcNew : RoleCoord (ζ := L₀.ζ)}
    {ty₀ : Expr L₀.ζ dNew.params.length 0} {u : Level dNew.params.length}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (hKind : dNew.kind = .Quot q)
    (hqRole : (q = "type" → rcNew = .quotTy η) ∧ (q = "ctor" → rcNew = .quotMk η) ∧
      (q = "lift" → rcNew = .quotLift η) ∧ (q = "ind" → rcNew = .quotInd η))
    (hrcKind : ∃ qk : KQuotKind,
      (rcNew = .quotTy η ∧ qk = .type) ∨ (rcNew = .quotMk η ∧ qk = .mk) ∨
      (rcNew = .quotLift η ∧ qk = .lift) ∨ (rcNew = .quotInd η ∧ qk = .ind))
    (htyD : ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels dNew.params hndNew .nil (fun _ => none) dNew.ty ty₀)
    (htyP : ExprProjTeleOK L₀.E L₀.B L₀.nodes dNew.ty ty₀)
    (htyTy : L₀.E[.nil] ⊢ ty₀ : .sort u)
    (nodes₁ : Nat → Option expr_ast.Node) (srcLevels₁ : Nat → Option level_ast.Univ)
    (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
    (B₁ : BindingTable L₀.E L₀.pre)
    (hext : BindingTableExtends L₀.B B₁ .refl)
    (hndMono : ∀ e nd, L₀.nodes e = some nd → nodes₁ e = some nd)
    (hlevMono : ∀ l v, L₀.srcLevels l = some v → srcLevels₁ l = some v)
    (hdecInj : ∀ {ι : IndSig} (ηi : Head L₀.ζ (.inductive ι))
      (dec₁ : IndBlockDecor L₀.E (ηi.map .refl)),
      B₁.indDecor (ηi.map .refl) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E ηi, L₀.B.indDecor ηi = some dec₀ ∧ dec₁ = dec₀.map .refl)
    (hcoNew : B₁.coord occNew = some rcNew)
    (hDeclNew : ∀ n d occ, W₁.decl n = some d → B₁.resolve n = some occ →
      (W₀.decl n = some d ∧ L₀.B.resolve n = some occ) ∨ (n = nNew ∧ d = dNew ∧ occ = occNew))
    (hResolveSafe : ∀ n occ, B₁.resolve n = some occ → ∃ d, W₁.decl n = some d ∧ d.Safe)
    (hResolvesFoot : ∀ n d, CFootprint W₁ g₁ K₁ n → W₁.decl n = some d → d.Safe →
      ∃ occ, B₁.resolve n = some occ)
    (hSpellings : ∀ sp ∈ fixedSpellings,
      match g₁.resolve sp with
      | none => B₁.support sp = none
      | some n =>
        match W₁.decl n with
        | some d =>
          if d.unsafe_ = false ∧ d.partial_ = false then
            ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
          else B₁.support sp = none
        | none => B₁.support sp = none)
    (hKnown : GenKnownMatch W₁ g₁)
    (hNodesAgree : ∀ e nd, W₁.node e = some nd → nodes₁ e.val = some nd)
    (hNodesAgreeInv : ∀ e nd, nodes₁ e.val = some nd → W₁.node e = some nd)
    (hSrcLevels : ∀ l v, W₁.srcLevel l = some v → srcLevels₁ l.val = some v)
    (hLevels : ∀ l v, W₁.level l = some v → RawUnivEval srcLevels₁ l v)
    (hReservedStep :
      (∀ n d, g₁.resolve `Nat = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Nat.zero = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat.zero = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Nat.succ = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat.succ = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Bool = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Bool = some n ∧ W₀.decl n = some d))
    (hNatStep : ∀ cname op x y r occ rc,
      W₁.ClassIs cname .Definition → W₁.natOp cname = some op → W₁.authorized cname →
      NativeResult W₁ op x y r → B₁.resolve cname = some occ → B₁.coord occ = some rc →
      ∃ rc₀, W₀.ClassIs cname .Definition ∧ W₀.natOp cname = some op ∧ W₀.authorized cname ∧
        NativeResult W₀ op x y r ∧ L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧
        rc = rc₀.map .refl)
    (hByte : ByteOpSound W₁ (LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁))
    (hStr : StrProjSound W₁ (LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁))
    (hHeadTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = dNew.params.length) (qk : KQuotKind),
      ((rcNew = .quotTy η ∧ qk = .type) ∨ (rcNew = .quotMk η ∧ qk = .mk) ∨
       (rcNew = .quotLift η ∧ qk = .lift) ∨ (rcNew = .quotInd η ∧ qk = .ind)) →
      ∃ H : HeadSpec L₀.ζ ℓ,
        quotHeadSpec L₀.E η qk ls = some H ∧
        (L₀.E[.nil] ⊢ H.type ≡
          ty₀{fun i : Param dNew.params.length => ls[i.val]'(by have := i.isLt; omega)} typ)) :
    let L₁ : LogicalWorld := LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre B₁ nodes₁ srcLevels₁
      ps₁ hnodup₁ u₁ p₁
    WorldAgreesC W₁ g₁ K₁ L₁ := by
  let L₁ : LogicalWorld := LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre B₁ nodes₁ srcLevels₁
    ps₁ hnodup₁ u₁ p₁
  have hNew : RowReadsAsC L₁ dNew occNew := by
    have ⟨htyD₁, htyP₁, _⟩ :=
      lift_closed_expr_step (E₁ := L₀.E) (B₁ := B₁) .refl hext hndMono hlevMono htyD htyP htyTy
    have hmap : ty₀.map (Env.Prefix.refl (E := L₀.E)).sigs = ty₀ :=
      (Expr.functor dNew.params.length 0).map_id_apply L₀.ζ ty₀
    rw [hmap] at htyD₁ htyP₁
    exact rowReadsAsC_new_quot (L₁ := L₁) (hnd := hndNew) hKind hcoNew hqRole hrcKind
      htyD₁ htyP₁ htyTy hHeadTy
  have hCtorKind := ctorCoordKind_lift_step (W₁ := W₁) (L₁ := L₁) hL₀ .refl hext
    (fun n d occ ι ηi sSort c hd hres hco => by
      rcases hDeclNew n d occ hd hres with ⟨hd0, hres0⟩ | ⟨rfl, rfl, rfl⟩
      · obtain ⟨rc₀, _, _, _, hco0, _⟩ := hL₀.declSound n d occ hd0 hres0
        exact .inl ⟨hd0, hres0, rc₀, hco0⟩
      · rw [hcoNew] at hco
        rcases hrcKind with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> cases hco)
  refine worldAgrees_extend_step hL₀ .refl hext hndMono hlevMono hdecInj
    (fun n d occ hd hres => by
      rcases hDeclNew n d occ hd hres with hOld | ⟨rfl, rfl, rfl⟩
      · exact .inl hOld
      · exact .inr hNew)
    hResolveSafe hResolvesFoot hSpellings hKnown hNodesAgree hNodesAgreeInv
    hCtorKind hSrcLevels hLevels ?_ ?_ hByte hStr (fun ηi dec₁ hd => by
      obtain ⟨dec₀, hd₀, rfl⟩ := hdecInj ηi dec₁ hd
      rw [Leap.SessionTheory.indBlockDecor_map_refl]
      exact hL₀.propProjMotiveOK ηi dec₀ hd₀)
  · exact reservedBuiltins_lift_step (L₁ := L₁) hL₀ .refl hext
      (fun n d hg hd hs => let h := hReservedStep.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.2.2 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
  · exact nativeSound_lift_step (L₁ := L₁) hL₀ .refl hext
      (fun cname op x y r occ rc h1 h2 h3 h4 h5 h6 =>
        .inl (hNatStep cname op x y r occ rc h1 h2 h3 h4 h5 h6))

/-- **Single-step inductive block admission combinator:**
wraps `worldAgrees_extend_step`, `ctorCoordKind_lift_step`, and `nativeSound_lift_step` to admit
`E₁ = L₀.E.snoc (.inductive I)` from any `InductiveBlockWF L₀.E I` and preserve `EnvWF` and
`WorldAgreesC`. Callers supply `RowReadsAsC` and constructor-kind facts only for the newly
resolved rows (e.g. via `rowReadsAsC_new_{inductive,constructor,recursor}`), while all
pre-existing declarations, constructor kinds, and native-op equations lift automatically from
`hL₀`. -/
theorem inductive_block_step_sound {W₀ W₁ : World} {g₀ g₁ : GenContextC} {K₀ K₁ : U32 → Prop}
    {L₀ : LogicalWorld} {ι : IndSig} {I : Inductive L₀.ζ ι}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (hBlock : InductiveBlockWF L₀.E I)
    (nodes₁ : Nat → Option expr_ast.Node) (srcLevels₁ : Nat → Option level_ast.Univ)
    (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
    (B₁ : BindingTable (L₀.E.snoc (.inductive I)) L₀.pre.step)
    (hext : BindingTableExtends L₀.B B₁ (.step .refl))
    (hndMono : ∀ e nd, L₀.nodes e = some nd → nodes₁ e = some nd)
    (hlevMono : ∀ l v, L₀.srcLevels l = some v → srcLevels₁ l = some v)
    (hdecInj : ∀ {ι' : IndSig} (η : Head L₀.ζ (.inductive ι'))
      (dec₁ : IndBlockDecor (L₀.E.snoc (.inductive I)) (η.map (.step .refl))),
      B₁.indDecor (η.map (.step .refl)) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
    (hDeclNew : ∀ n d occ, W₁.decl n = some d → B₁.resolve n = some occ →
      (W₀.decl n = some d ∧ L₀.B.resolve n = some occ) ∨
      RowReadsAsC (LogicalWorld.mk _ (L₀.E.snoc (.inductive I)) (.snoc L₀.hE (.inductive hBlock))
        L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁) d occ)
    (hResolveSafe : ∀ n occ, B₁.resolve n = some occ → ∃ d, W₁.decl n = some d ∧ d.Safe)
    (hResolvesFoot : ∀ n d, CFootprint W₁ g₁ K₁ n → W₁.decl n = some d → d.Safe →
      ∃ occ, B₁.resolve n = some occ)
    (hSpellings : ∀ sp ∈ fixedSpellings,
      match g₁.resolve sp with
      | none => B₁.support sp = none
      | some n =>
        match W₁.decl n with
        | some d =>
          if d.unsafe_ = false ∧ d.partial_ = false then
            ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
          else B₁.support sp = none
        | none => B₁.support sp = none)
    (hKnown : GenKnownMatch W₁ g₁)
    (hNodesAgree : ∀ e nd, W₁.node e = some nd → nodes₁ e.val = some nd)
    (hNodesAgreeInv : ∀ e nd, nodes₁ e.val = some nd → W₁.node e = some nd)
    (hCtorNew : ∀ n d occ {ι'} (η : Head (L₀.ζ.snoc (.inductive ι)) (.inductive ι'))
      (sSort : Fin ι'.nsorts) (c : Fin (ι'.nctors sSort)),
      W₁.decl n = some d → B₁.resolve n = some occ → B₁.coord occ = some (.ctor η sSort c) →
      ¬ (W₀.decl n = some d ∧ L₀.B.resolve n = some occ) →
      ∃ ind np nf, d.kind = .Constructor ind np nf)
    (hSrcLevels : ∀ l v, W₁.srcLevel l = some v → srcLevels₁ l.val = some v)
    (hLevels : ∀ l v, W₁.level l = some v → RawUnivEval srcLevels₁ l v)
    (hReserved :
      (∀ n d, g₁.resolve `Nat = some n → W₁.decl n = some d → d.Safe →
        ∃ natT : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
          litC (L₀.E.snoc (.inductive I)) B₁ `Nat List.nil = some natT ∧
          (∀ k : Nat, ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
            litN (L₀.E.snoc (.inductive I)) B₁ k = some t ∧
            ((L₀.E.snoc (.inductive I))[.nil] ⊢ t : natT))) ∧
      (∀ n d, g₁.resolve `Nat.zero = some n → W₁.decl n = some d → d.Safe →
        ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
          litC (L₀.E.snoc (.inductive I)) B₁ `Nat.zero List.nil = some t) ∧
      (∀ n d, g₁.resolve `Nat.succ = some n → W₁.decl n = some d → d.Safe →
        ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
          litC (L₀.E.snoc (.inductive I)) B₁ `Nat.succ List.nil = some t) ∧
      (∀ n d, g₁.resolve `Bool = some n → W₁.decl n = some d → d.Safe →
        ∃ boolT bt bf : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
          litC (L₀.E.snoc (.inductive I)) B₁ `Bool List.nil = some boolT ∧
          litC (L₀.E.snoc (.inductive I)) B₁ `Bool.true List.nil = some bt ∧
          litC (L₀.E.snoc (.inductive I)) B₁ `Bool.false List.nil = some bf ∧
          ((L₀.E.snoc (.inductive I))[.nil] ⊢ bt : boolT) ∧
          ((L₀.E.snoc (.inductive I))[.nil] ⊢ bf : boolT)))
    (hNatStep : ∀ cname op x y r occ rc,
      W₁.ClassIs cname .Definition → W₁.natOp cname = some op → W₁.authorized cname →
      NativeResult W₁ op x y r → B₁.resolve cname = some occ → B₁.coord occ = some rc →
      ∃ rc₀, W₀.ClassIs cname .Definition ∧ W₀.natOp cname = some op ∧ W₀.authorized cname ∧
        NativeResult W₀ op x y r ∧ L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧
        rc = rc₀.map (.step .refl))
    (hByte : ByteOpSound W₁ (LogicalWorld.mk _ (L₀.E.snoc (.inductive I))
      (.snoc L₀.hE (.inductive hBlock)) L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁))
    (hStr : StrProjSound W₁ (LogicalWorld.mk _ (L₀.E.snoc (.inductive I))
      (.snoc L₀.hE (.inductive hBlock)) L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁))
    (hPropProj : PropProjMotiveOK (LogicalWorld.mk _ (L₀.E.snoc (.inductive I))
      (.snoc L₀.hE (.inductive hBlock)) L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁)) :
    let hE₁ : EnvWF (L₀.E.snoc (.inductive I)) := .snoc L₀.hE (.inductive hBlock)
    let L₁ : LogicalWorld := LogicalWorld.mk _ (L₀.E.snoc (.inductive I))
      hE₁ L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁
    WorldAgreesC W₁ g₁ K₁ L₁ := by
  have hE₁ : EnvWF (L₀.E.snoc (.inductive I)) := .snoc L₀.hE (.inductive hBlock)
  let L₁ : LogicalWorld := LogicalWorld.mk _ (L₀.E.snoc (.inductive I))
    hE₁ L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁
  have hCtorKind := ctorCoordKind_lift_step (W₁ := W₁) (L₁ := L₁) hL₀ (.step .refl) hext
    (fun n d occ ι' η sSort c hd hres hco => by
      by_cases hold : W₀.decl n = some d ∧ L₀.B.resolve n = some occ
      · obtain ⟨rc₀, _, _, _, hco0, _⟩ := hL₀.declSound n d occ hold.1 hold.2
        exact .inl ⟨hold.1, hold.2, rc₀, hco0⟩
      · exact .inr (hCtorNew n d occ η sSort c hd hres hco hold))
  exact worldAgrees_extend_step hL₀ (.step .refl) hext hndMono hlevMono hdecInj hDeclNew
    hResolveSafe hResolvesFoot hSpellings hKnown hNodesAgree hNodesAgreeInv
    hCtorKind hSrcLevels hLevels hReserved
    (nativeSound_lift_step (L₁ := L₁) hL₀ (.step .refl) hext
      (fun cname op x y r occ rc h1 h2 h3 h4 h5 h6 =>
        .inl (hNatStep cname op x y r occ rc h1 h2 h3 h4 h5 h6)))
    hByte hStr hPropProj

/-! ### 4. Multi-Step Declaration-Stream Combinators & End-Statement Consistency -/

/-- A single verified declaration-stream transition preserving `WorldAgreesC` and coherently
extending the `Metalean` environment prefix `S₀.L.pre ≫ stepPre = S₁.L.pre`. -/
structure DeclStreamStep (S₀ S₁ : CheckedWorld) where
  stepPre : S₀.L.E.as ⟶ S₁.L.E.as
  preEq : S₀.L.pre ≫ stepPre = S₁.L.pre
  preserves : WorldAgreesC S₀.W S₀.g S₀.K S₀.L → WorldAgreesC S₁.W S₁.g S₁.K S₁.L

/-- Multi-step verified declaration stream accumulating the realized `Metalean` prefix
`S₀.L.E.as ⟶ S₁.L.E.as`. -/
inductive DeclStream : CheckedWorld → CheckedWorld → Type 1 where
  | nil (S : CheckedWorld) : DeclStream S S
  | snoc {S₀ S₁ S₂ : CheckedWorld}
      (prev : DeclStream S₀ S₁) (step : DeclStreamStep S₁ S₂) : DeclStream S₀ S₂

/-- Extract the accumulated `Metalean` environment prefix `S₀.L.E.as ⟶ S₁.L.E.as` from a
verified declaration stream. -/
def DeclStream.prefix {S₀ S₁ : CheckedWorld} : DeclStream S₀ S₁ → (S₀.L.E.as ⟶ S₁.L.E.as)
  | .nil _ => .refl
  | .snoc prev step => prev.prefix ≫ step.stepPre







end Layered.Check
