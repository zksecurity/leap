import Layered.Check.StrengthenCore
import Layered.Nbe.Motives

/-! # The declaration certificate of a successful worker check -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Layered.Nbe

namespace Layered.Check

/-- The type of `d` infers to a sort in a safe, local-free context with `d`'s universe parameters,
the sort is `Prop` for a theorem, and the value (if any) checks against the type. -/
def DeclDerivesCert (W : World) (d : env.Decl) (value : Option U32) (thm : Bool) : Prop :=
  ∃ (Δ : Ctx) (τ : CVal) (u : Lvl),
    NoLocals Δ ∧
    Δ.unsafe_ = false ∧
    Δ.params = d.params.val ∧
    Derives W Δ (.infer .full CEnv.empty d.ty τ) ∧
    Derives W Δ (.whnf τ (.sort u)) ∧
    (thm = true → u = Lvl.zero) ∧
    (∀ v, value = some v → Derives W Δ (.checkValue true CEnv.empty v d.ty))


/-- Strengthen a `DeclDerivesCert` from a post-install/post-batch world `W` down to a
pre-declaration world `W₀` satisfying `WorldSubClosed W₀ W S_new` and `KnownClean W₀ S_new`,
whenever `d.ty` (and `value` if present) only references declarations outside `S_new`. -/
theorem declDerivesCert_strengthen {W₀ W : World} {S_new : U32 → Bool}
    {d : env.Decl} {value : Option U32} {thm : Bool}
    (hSub : WorldSubClosed W₀ W S_new)
    (hKnown : KnownClean W₀ S_new)
    (hCert : DeclDerivesCert W d value thm)
    (hTyClean : CleanTerm W₀ S_new (fun _ => False) d.ty)
    (hValClean : ∀ v, value = some v → CleanTerm W₀ S_new (fun _ => False) v) :
    DeclDerivesCert W₀ d value thm := by
  obtain ⟨Δ, τ, u, hnl, huns, hps, hInf, hWhnf, hthm, hChk⟩ := hCert
  have hLocSub : LocalsSubClosed W₀ S_new (fun _ => False) Δ Δ :=
    { depth_eq := rfl
      params_eq := rfl
      scope_eq := rfl
      unsafe_eq := rfl
      partial_eq := rfl
      context_eq := rfl
      index_closed := fun lid l h _ => (by rw [hnl lid] at h; cases h)
      clean_ty := fun lid l h _ => (by rw [hnl lid] at h; cases h)
      clean_val := fun lid l _ h _ _ => (by rw [hnl lid] at h; cases h) }
  have hEmptyClean : ∀ e, CleanEnvFor W₀ S_new (fun _ => False) e CEnv.empty := fun _ => trivial
  obtain ⟨cτ, hInf₀⟩ :=
    derives_strengthen_stage1 hSub hKnown hInf hLocSub ⟨hEmptyClean d.ty, hTyClean⟩
  obtain ⟨_, hWhnf₀⟩ :=
    derives_strengthen_stage1 hSub hKnown hWhnf hLocSub cτ
  refine ⟨Δ, maskVal W₀ S_new (fun _ => False) τ, u, hnl, huns, hps, ?_, ?_, hthm, ?_⟩
  · simpa [maskForm, maskEnv, maskCells, CEnv.empty] using hInf₀
  · simpa [maskForm, maskVal] using hWhnf₀
  · intro v hv
    obtain ⟨_, hChk₀⟩ :=
      derives_strengthen_stage1 hSub hKnown (hChk v hv) hLocSub
        ⟨hEmptyClean v, hEmptyClean d.ty, hValClean v hv, hTyClean⟩
    simpa [maskForm, maskEnv, maskCells, CEnv.empty] using hChk₀

end Layered.Check
