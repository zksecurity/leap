import Layered.Nbe.Physical.FailureTac
import Layered.Nbe.Physical.CoreBodiesP3

/-!
# Physical-Half Contracts for Dependent Unit-Like Types and Partial Recursor Eta-Iota

Defines the component contracts and CCPO admissibility theorems for the 12 evaluator
functions added for dependent unit-like types (`is_unit_like` and its helpers) and
partial recursor eta-iota (`conv_partial_recursor`, `conv_partial_recursor_step`, and
their closures).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

theorem LocalTable.Grows.trans {T T' T'' : LocalTable}
    (h1 : LocalTable.Grows T T') (h2 : LocalTable.Grows T' T'') : LocalTable.Grows T T'' :=
  fun k b c hc => h2 k b c (h1 k b c hc)

/-! ### 1. Dependent Unit-Like Type Contracts -/

/-- Uniform postcondition for `is_unit_like`, `is_unit_like.closure`, and `is_unit_like_core`:
returns `UnitLike` evidence on `Ok true` and `FailureIn` on `Err`. -/
def UnitLikeResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine) (ty : nbe.V)
    (a : CVal) (r : core.result.Result Bool nbe.Fail) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err f => FailureIn W G' Δ en' f
    | .Ok b => b = true → Evidence W G'.locals (G.handles.val ty) (.unitLike a)

/-- Uniform postcondition for `unit_like_fields` and `unit_like_fields.closure`:
returns `UnitFields` evidence on `Ok true` and `FailureIn` on `Err`. -/
def UnitFieldsResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine) (ty : nbe.V)
    (a : CVal) (r : core.result.Result Bool nbe.Fail) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err f => FailureIn W G' Δ en' f
    | .Ok b => b = true → Evidence W G'.locals (G.handles.val ty) (.unitFields a)

def IsUnitLikeSpec (W : World)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result Bool nbe.Fail) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {ty : nbe.V} {a : CVal}
    {r : core.result.Result Bool nbe.Fail},
    Inv W G Δ en → ReadsVal (EngineRd en) ty a → a.Below en.d.val → (G.handles.val ty).Allows Δ →
    fn en ty = ok (r, en') →
    UnitLikeResult W G Δ en en' ty a r

def IsUnitLikeClosureSpec (W : World)
    (fn : nbe.V → nbe.Engine → Result ((core.result.Result Bool nbe.Fail) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {ty : nbe.V} {a : CVal}
    {r : core.result.Result Bool nbe.Fail},
    Inv W G Δ en → ReadsVal (EngineRd en) ty a → a.Below en.d.val → (G.handles.val ty).Allows Δ →
    fn ty en = ok (r, en') →
    UnitLikeResult W G Δ en en' ty a r

def IsUnitLikeCoreClosureSpec (W : World)
    (fn : nbe.V → (nbe.Engine × nbe.V) → Result ((core.result.Result Bool nbe.Fail) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {c x : nbe.V} {P vx : CVal}
    {r : core.result.Result Bool nbe.Fail},
    Inv W G Δ en → ReadsVal (EngineRd en) c P → IsPi P → ReadsVal (EngineRd en) x vx →
    P.Below en.d.val → vx.Below en.d.val →
    (G.handles.val c).Allows Δ → (G.handles.val x).Allows Δ →
    fn c (en, x) = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok b =>
        b = true →
          ∃ B, Evidence W G'.locals ((G.handles.val c).join (G.handles.val x)) (.inst P vx B) ∧
            Evidence W G'.locals ((G.handles.val c).join (G.handles.val x)) (.unitLike B)

def IsUnitLikeCoreLoopSpec (W : World)
    (fn : smallvec.IntoIter (Array nbe.V 16#usize) nbe.V → nbe.Engine → nbe.V → U32 → nbe.List →
      nbe.Class → U32 → U32 → nbe.List → U32 → Usize → alloc.vec.Vec U32 → U32 →
      alloc.vec.Vec U32 → U32 → Usize → Usize → Bool → Usize → alloc.vec.Vec U32 → U32 → U32 →
      Bool → Bool → Bool → Bool → Bool → Bool → Bool → Option (alloc.sync.Arc env.Identity) →
      U32 → nbe.V → env.Environment → synthetic.Context → Slice scope_backend.PackedNode →
      Slice (Array U32 2#usize) → Slice env.DeclMeta → env.Environment → synthetic.Context →
      Slice scope_backend.PackedNode → Slice (Array U32 2#usize) → Slice env.DeclMeta →
      env.Environment → synthetic.Context →
      Result (_root_.Sum ((core.result.Result Bool nbe.Fail) × nbe.Engine)
        ((core.result.Result Bool nbe.Fail) × nbe.Engine))) : Prop :=
  ∀ {G Δ} {iter : smallvec.IntoIter (Array nbe.V 16#usize) nbe.V} {en : nbe.Engine}
    {ty : nbe.V} {induct : U32} {ls : nbe.List} {c : nbe.Class} {sp : U32}
    {induct1 : U32} {ls1 : nbe.List} {sp1 : U32} {params : Usize} {ctors : alloc.vec.Vec U32}
    {i : U32} {v : alloc.vec.Vec U32} {i1 : U32} {params1 i2 : Usize} {b : Bool} {i3 : Usize}
    {v1 : alloc.vec.Vec U32} {i4 i5 : U32} {b1 b2 b3 b4 b5 b6 b7 : Bool}
    {opt : Option (alloc.sync.Arc env.Identity)} {ctor : U32} {cty : nbe.V}
    {e : env.Environment} {c1 : synthetic.Context}
    {s : Slice scope_backend.PackedNode} {s1 : Slice (Array U32 2#usize)} {s2 : Slice env.DeclMeta}
    {e1 : env.Environment} {c2 : synthetic.Context}
    {s3 : Slice scope_backend.PackedNode} {s4 : Slice (Array U32 2#usize)} {s5 : Slice env.DeclMeta}
    {e2 : env.Environment} {c3 : synthetic.Context}
    {ctyV : CVal} {args : List CVal} {o : LocalOrigin}
    {out : _root_.Sum ((core.result.Result Bool nbe.Fail) × nbe.Engine)
      ((core.result.Result Bool nbe.Fail) × nbe.Engine)},
    Inv W G Δ en →
    ReadsVal (EngineRd en) cty ctyV → ctyV.Below en.d.val →
    List.Forall₂ (ReadsVal (EngineRd en)) iter.remaining args →
    (∀ a ∈ args, a.Below en.d.val) →
    o.Allows Δ →
    UsableBy o (G.handles.val cty) →
    (∀ u ∈ iter.remaining, UsableBy o (G.handles.val u)) →
    fn iter en ty induct ls c sp induct1 ls1 sp1 params ctors i v i1 params1 i2 b i3 v1 i4 i5
      b1 b2 b3 b4 b5 b6 b7 opt ctor cty e c1 s s1 s2 e1 c2 s3 s4 s5 e2 c3 = ok out →
    (∀ r en', out = .inl (r, en') →
      ∃ G', EnginePost W G Δ en en' G' ∧
        match r with
        | .Err f => FailureIn W G' Δ en' f
        | .Ok bRes =>
          bRes = true →
            ∃ T0, Evidence W G'.locals o (.instMany ctyV args T0) ∧
              Evidence W G'.locals o (.unitFields T0)) ∧
    (∀ r en', out = .inr (r, en') →
      ∃ G', EnginePost W G Δ en en' G' ∧
        match r with
        | .Err f => FailureIn W G' Δ en' f
        | .Ok bRes => bRes = false)

def UnitLikeFieldsSpec (W : World)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result Bool nbe.Fail) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {ty : nbe.V} {a : CVal}
    {r : core.result.Result Bool nbe.Fail},
    Inv W G Δ en → ReadsVal (EngineRd en) ty a → a.Below en.d.val → (G.handles.val ty).Allows Δ →
    fn en ty = ok (r, en') →
    UnitFieldsResult W G Δ en en' ty a r

def UnitLikeFieldsClosureSpec (W : World)
    (fn : nbe.V → nbe.Engine → Result ((core.result.Result Bool nbe.Fail) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {ty : nbe.V} {a : CVal}
    {r : core.result.Result Bool nbe.Fail},
    Inv W G Δ en → ReadsVal (EngineRd en) ty a → a.Below en.d.val → (G.handles.val ty).Allows Δ →
    fn ty en = ok (r, en') →
    UnitFieldsResult W G Δ en en' ty a r

def UnitLikeFieldsInnerClosureSpec (W : World)
    (fn : nbe.V → (nbe.Engine × nbe.V) → Result ((core.result.Result Bool nbe.Fail) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {c x : nbe.V} {P vx : CVal}
    {r : core.result.Result Bool nbe.Fail},
    Inv W G Δ en → ReadsVal (EngineRd en) c P → IsPi P → ReadsVal (EngineRd en) x vx →
    P.Below en.d.val → vx.Below en.d.val →
    (G.handles.val c).Allows Δ → (G.handles.val x).Allows Δ →
    fn c (en, x) = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok b =>
        b = true →
          ∃ B, Evidence W G'.locals ((G.handles.val c).join (G.handles.val x)) (.inst P vx B) ∧
            Evidence W G'.locals ((G.handles.val c).join (G.handles.val x)) (.unitFields B)

/-! ### 2. Partial Recursor Eta-Iota Contracts -/

/-- Uniform postcondition for `conv_partial_recursor_step` and its outer closure:
returns `Derives W Δ' (.partialRec aO aOTy aS aSTy rem)` on `Ok true`. -/
def PartialRecResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine) (o : LocalOrigin)
    (aO aOTy aS aSTy : CVal) (rem : Nat) (r : core.result.Result Bool nbe.Fail) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err f => FailureIn W G' Δ en' f
    | .Ok b => b = true → Evidence W G'.locals o (.partialRec aO aOTy aS aSTy rem)

def ConvPartialRecStepSpec (W : World)
    (fn : nbe.Engine → nbe.V → nbe.V → nbe.V → nbe.V → Usize → U32 → nbe.List →
      Result ((core.result.Result Bool nbe.Fail) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {other o_ty s s_ty : nbe.V} {remaining : Usize}
    {n : U32} {ls : nbe.List} {aO aOTy aS aSTy : CVal} {o : LocalOrigin}
    {r : core.result.Result Bool nbe.Fail},
    Inv W G Δ en →
    ReadsVal (EngineRd en) other aO → ReadsVal (EngineRd en) o_ty aOTy →
    ReadsVal (EngineRd en) s aS → ReadsVal (EngineRd en) s_ty aSTy →
    aO.Below en.d.val → aOTy.Below en.d.val → aS.Below en.d.val → aSTy.Below en.d.val →
    o.Allows Δ →
    UsableBy o (G.handles.val other) → UsableBy o (G.handles.val o_ty) →
    UsableBy o (G.handles.val s) → UsableBy o (G.handles.val s_ty) →
    fn en other o_ty s s_ty remaining n ls = ok (r, en') →
    PartialRecResult W G Δ en en' o aO aOTy aS aSTy remaining.val r

def ConvPartialRecStepClosureSpec (W : World)
    (fn : nbe.Engine.conv_partial_recursor_step.closure → nbe.Engine →
      Result ((core.result.Result Bool nbe.Fail) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {remaining : Usize} {s : nbe.V} {n : U32} {ls : nbe.List}
    {other s_ty o_ty : nbe.V} {aO aOTy aS aSTy : CVal} {o : LocalOrigin}
    {r : core.result.Result Bool nbe.Fail},
    Inv W G Δ en →
    ReadsVal (EngineRd en) other aO → ReadsVal (EngineRd en) o_ty aOTy →
    ReadsVal (EngineRd en) s aS → ReadsVal (EngineRd en) s_ty aSTy →
    aO.Below en.d.val → aOTy.Below en.d.val → aS.Below en.d.val → aSTy.Below en.d.val →
    o.Allows Δ →
    UsableBy o (G.handles.val other) → UsableBy o (G.handles.val o_ty) →
    UsableBy o (G.handles.val s) → UsableBy o (G.handles.val s_ty) →
    fn (remaining, s, n, ls, other, s_ty, o_ty) en = ok (r, en') →
    PartialRecResult W G Δ en en' o aO aOTy aS aSTy remaining.val r

def ConvPartialRecStepInnerClosureSpec (W : World)
    (fn : nbe.Engine.conv_partial_recursor_step.closure.closure' → (nbe.Engine × nbe.V) →
      Result ((core.result.Result Bool nbe.Fail) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {s other Ps Po x : nbe.V} {remaining : Usize}
    {n : U32} {ls : nbe.List} {aS aO aPs aPo vx : CVal} {o : LocalOrigin}
    {r : core.result.Result Bool nbe.Fail},
    Inv W G Δ en →
    1 ≤ remaining.val →
    ReadsVal (EngineRd en) s aS → ReadsVal (EngineRd en) other aO →
    ReadsVal (EngineRd en) Ps aPs → ReadsVal (EngineRd en) Po aPo →
    ReadsVal (EngineRd en) x vx →
    IsPi aPs → IsPi aPo →
    aS.Below en.d.val → aO.Below en.d.val → aPs.Below en.d.val →
    aPo.Below en.d.val → vx.Below en.d.val →
    o.Allows Δ →
    UsableBy o (G.handles.val s) → UsableBy o (G.handles.val other) →
    UsableBy o (G.handles.val Ps) → UsableBy o (G.handles.val Po) →
    UsableBy o (G.handles.val x) →
    fn (s, other, Ps, Po, remaining, n, ls) (en, x) = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok b =>
        b = true →
          ∃ s' o' sTy0 sTy' oTy0 oTy',
            Evidence W G'.locals o (.apply aS vx s') ∧
            Evidence W G'.locals o (.apply aO vx o') ∧
            Evidence W G'.locals o (.inst aPs vx sTy0) ∧
            Evidence W G'.locals o (.whnf sTy0 sTy') ∧
            Evidence W G'.locals o (.inst aPo vx oTy0) ∧
            Evidence W G'.locals o (.whnf oTy0 oTy') ∧
            Evidence W G'.locals o (.partialRec o' oTy' s' sTy' (remaining.val - 1))

/-! ### 3. CCPO Admissibility -/

local macro "mk_ccpo" : tactic =>
  `(tactic| repeat (first | refine @Lean.Order.instCCPOPi _ _ (fun _ => ?_) | exact inferInstance))

theorem IsUnitLikeSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (IsUnitLikeSpec W) := by
  unfold IsUnitLikeSpec; admissible_call_eq_ok

theorem IsUnitLikeClosureSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (IsUnitLikeClosureSpec W) := by
  unfold IsUnitLikeClosureSpec; admissible_call_eq_ok

theorem IsUnitLikeCoreClosureSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (IsUnitLikeCoreClosureSpec W) := by
  unfold IsUnitLikeCoreClosureSpec; admissible_call_eq_ok

theorem IsUnitLikeCoreLoopSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (IsUnitLikeCoreLoopSpec W) := by
  unfold IsUnitLikeCoreLoopSpec; admissible_call_eq_ok

theorem UnitLikeFieldsSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (UnitLikeFieldsSpec W) := by
  unfold UnitLikeFieldsSpec; admissible_call_eq_ok

theorem UnitLikeFieldsClosureSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (UnitLikeFieldsClosureSpec W) := by
  unfold UnitLikeFieldsClosureSpec; admissible_call_eq_ok

theorem UnitLikeFieldsInnerClosureSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (UnitLikeFieldsInnerClosureSpec W) := by
  unfold UnitLikeFieldsInnerClosureSpec; admissible_call_eq_ok

theorem ConvPartialRecStepSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (ConvPartialRecStepSpec W) := by
  unfold ConvPartialRecStepSpec; admissible_call_eq_ok

theorem ConvPartialRecStepClosureSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (ConvPartialRecStepClosureSpec W) := by
  unfold ConvPartialRecStepClosureSpec; admissible_call_eq_ok

theorem ConvPartialRecStepInnerClosureSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (ConvPartialRecStepInnerClosureSpec W) := by
  unfold ConvPartialRecStepInnerClosureSpec; admissible_call_eq_ok

end Layered.Nbe.Physical
