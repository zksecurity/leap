import Layered.Check.VerifyRecs
import Layered.Check.EnvOps
import Layered.Check.HasOcc
import Layered.Check.MapJournal
import Layered.Check.NameScoping

/-!
# Supplied-Recursor Occurrence Helper

Occurrence lifting for term mentions (`Occ`) over `ConstIn`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

/-- A term mentioning a constant among `names` has an occurrence of them. -/
theorem occ_of_constIn {names : List U32} {natOcc strOcc bytesOcc : Prop} {c : U32} (hc : c ∈ names) :
    ∀ {raw : RawTerm}, ConstIn c raw → Occ names natOcc strOcc bytesOcc raw := by
  intro raw h
  induction raw with
  | const n us =>
    obtain rfl : n = c := h
    exact .const hc
  | proj n i s ih =>
    rcases h with rfl | h
    · exact .projOwner hc
    · exact .projS (ih h)
  | app f a ihf iha =>
    rcases h with h | h
    · exact .appF (ihf h)
    · exact .appA (iha h)
  | lam f a ihf iha =>
    rcases h with h | h
    · exact .lamT (ihf h)
    · exact .lamB (iha h)
  | pi f a ihf iha =>
    rcases h with h | h
    · exact .piT (ihf h)
    · exact .piB (iha h)
  | letE t v b iht ihv ihb =>
    rcases h with h | h | h
    · exact .letT (iht h)
    · exact .letV (ihv h)
    · exact .letB (ihb h)
  | bound => exact (h : False).elim
  | free => exact (h : False).elim
  | sort => exact (h : False).elim
  | natLit => exact (h : False).elim
  | strLit => exact (h : False).elim
  | byteArrayLit => exact (h : False).elim

end Layered.Check
