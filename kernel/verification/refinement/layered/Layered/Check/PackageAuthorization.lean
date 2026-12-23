import Layered.Check.EngineWorld
import Layered.Check.PackageVerdicts

/-!
# Authorization during inductive checking

A package can select a positive verdict from its store or the imported base. Both
sources have receipts in the environment at package entry. Temporary declarations
can change the current context without becoming evidence for an entry receipt.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The key identifies a resolution table. Presence of a declaration at entry
comes from the verifier's row reads in the receipt. -/
def EntryAuthorized (entry : env.Environment) (k : nbe.Known) (n : U32) : Prop :=
  ∃ t c, KnownResolutions entry c k ∧ NativeMatch t entry c n

def packageWorld (entry : env.Environment) (W : World) : World :=
  { W with authorized := fun n => W.authorized n ∧ EntryAuthorized entry W.known n }

theorem packageWorld_extends (entry : env.Environment) (W : World) :
    WorldExtends (packageWorld entry W) W :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, rfl,
    fun _ _ h => h, fun _ _ h => h, fun _ h => h.1⟩

theorem packageWorld_mono (entry : env.Environment) {W W' : World} (h : WorldExtends W W') :
    WorldExtends (packageWorld entry W) (packageWorld entry W') :=
  ⟨h.node, h.srcLevel, h.level, h.decl, h.known, h.natOp, h.byteOp,
    fun n a => ⟨h.authorized n a.1, h.known.symm ▸ a.2⟩⟩

/-- A retained map may have a stale key. Its receipts are required only
when a context resolving that key is supplied. -/
def EntryHolder (entry : env.Environment) (key : nbe.Known) (vs : NativeVerdicts) : Prop :=
  ∀ c, KnownResolutions entry c key → ∀ n, (n, true) ∈ vs.contents.entries →
    EntryAuthorized entry key n

variable {entry : env.Environment}

theorem EntryHolder.of_holder {t k vs} (h : HolderOK t entry k vs) :
    EntryHolder entry k vs :=
  fun c res n mem => ⟨t, c, res, h c res.headsAt n mem⟩

theorem EntryHolder.of_provenance {s out : nbe.Store} {base : nbe.Known × NativeVerdicts}
    (old : EntryHolder entry s.verdict_known s.native)
    (imported : EntryHolder entry base.1 base.2) (src : VerdictsFrom out s base) :
    EntryHolder entry out.verdict_known out.native := by
  intro c res n mem
  rcases src n mem with ⟨h, key⟩ | ⟨h, key⟩
  · rw [key] at res ⊢
    exact old c res n h
  · rw [key] at res ⊢
    exact imported c res n h

theorem EntryHolder.nativeOK_static {t ev ctx kn} {s : nbe.Store} {reader : env.Environment}
    (h : EntryHolder entry s.verdict_known s.native)
    (key : s.verdict_known = kn) (res : KnownResolutions entry ctx kn)
    (current : VerdictsOK t ev ctx s.native) :
    NativeOK (packageWorld entry (staticWorld t ev ctx kn)) ⟨s, reader⟩ := by
  subst kn
  intro n yes mem hy
  subst yes
  have auth : (packageWorld entry (staticWorld t ev ctx s.verdict_known)).authorized n :=
    ⟨current n mem, h ctx res n mem⟩
  exact ⟨fun _ _ => auth, fun _ _ => auth, fun _ => auth⟩

end Layered.Check
