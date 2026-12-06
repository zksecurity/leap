import Layered.Check.TermStep

/-!
# Replayed Judgments

A judgment replays under a local table when it derives in every current frame of the context; the
weak head normal form certificate of the checker is a bundle of replayed judgments.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### Certificates of the checker's weak head normal forms -/

/-- A judgment that holds in every current frame of `Δ`'s context under the local table `T`, with
`Δ`'s parameters, scope and safety. -/
def Replays (W : World) (T : LocalTable) (Δ : Ctx) (f : Form) : Prop :=
  ∀ Δ', OFrame T Δ (.dependent Δ.context) Δ' → Derives W Δ' f

/-- Conversion in every current frame of `Δ`'s context under `T`. -/
def ConvReplays (W : World) (T : LocalTable) (Δ : Ctx) (a b : CVal) : Prop :=
  ∀ Δ', OFrame T Δ (.dependent Δ.context) Δ' → Derives W Δ' (.conv a b) ∨ Derives W Δ' (.conv b a)

theorem LocalOrigin.refines_dep {o : LocalOrigin} {Δ : Ctx} (h : o.Allows Δ) :
    o.Refines (.dependent Δ.context) := by
  intro Δ' h'
  cases o with
  | independent => trivial
  | dependent c => exact Eq.trans h' h

theorem OFrame.weaken {T : LocalTable} {Δ Δ' : Ctx} {o o' : LocalOrigin} (h : OFrame T Δ o Δ')
    (href : o'.Refines o) : OFrame T Δ o' Δ' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, href _ h.2.2.2.2.2⟩

theorem Replays.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {f : Form} (h : Replays W T Δ f)
    (hX : WorldExtends W W') (hg : LocalTable.Grows T T') : Replays W' T' Δ f := fun Δ' hf => by
  obtain ⟨hs, he⟩ := OFrame.shrink hg hf
  exact ((h _ hs).mono_locals he).mono_world hX

theorem ConvReplays.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {a b : CVal}
    (h : ConvReplays W T Δ a b) (hX : WorldExtends W W') (hg : LocalTable.Grows T T') :
    ConvReplays W' T' Δ a b := fun Δ' hf => by
  obtain ⟨hs, he⟩ := OFrame.shrink hg hf
  exact (h _ hs).imp (fun d => (d.mono_locals he).mono_world hX) (fun d => (d.mono_locals he).mono_world hX)

theorem Replays.of_frames {W : World} {T : LocalTable} {Δ : Ctx} {o : LocalOrigin} {f : Form}
    (h : ∀ Δ', OFrame T Δ o Δ' → Derives W Δ' f) (ho : o.Allows Δ) : Replays W T Δ f :=
  fun Δ' hf => h Δ' (OFrame.weaken hf (LocalOrigin.refines_dep ho))

theorem Evidence.replays {W : World} {T : LocalTable} {o : LocalOrigin} {Δ : Ctx} {f : Form}
    (h : Evidence W T o f) (ho : o.Allows Δ) : Replays W T Δ f :=
  Evidence.oreplay h (LocalOrigin.refines_dep ho) (fun _ _ _ h => h)

theorem ConversionEvidence.replays {W : World} {T : LocalTable} {o : LocalOrigin} {Δ : Ctx} {a b : CVal}
    (h : ConversionEvidence W T o a b) (ho : o.Allows Δ) : ConvReplays W T Δ a b :=
  fun Δ' hf => h Δ' hf.1 (LocalOrigin.refines_dep ho Δ' hf.2.2.2.2.2)

/-- What `Checker::certify` establishes for a term and its reduct: both are types, they evaluate to
values that convert. -/
def WhnfCert (W : World) (T : LocalTable) (Δ : Ctx) (e w : U32) : Prop :=
  ∃ τe ue τw uw a b, Replays W T Δ (.infer .full CEnv.empty e τe) ∧ Replays W T Δ (.whnf τe (.sort ue)) ∧
    Replays W T Δ (.infer .full CEnv.empty w τw) ∧ Replays W T Δ (.whnf τw (.sort uw)) ∧
    Replays W T Δ (.eval CEnv.empty e a) ∧ Replays W T Δ (.eval CEnv.empty w b) ∧ ConvReplays W T Δ a b

end Layered.Check
