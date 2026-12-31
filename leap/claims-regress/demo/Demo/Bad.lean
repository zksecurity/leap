import VLean
def double (n : Nat) : Nat := n + n

namespace A
succinct theorem double_even (n : Nat) : double n % 2 = 0 from "nothere.vclaim"
end A
namespace B
succinct theorem double_even (n : Nat) : double n % 2 = 0 from "double_even.vclaim"
end B
namespace C
succinct theorem other (n : Nat) : double n = 2 * n from "double_even.vclaim"
end C

namespace E
succinct theorem double_even (n : Nat) : double n % 2 = 0 from "pointer.vclaim"
succinct theorem double_even₂ (n : Nat) : double n % 2 = 0 from "cut.vclaim"
succinct theorem double_even₃ (n : Nat) : double n % 2 = 0 from "changed.vclaim"
succinct theorem double_even₄ (n : Nat) : double n % 2 = 0 from "text.vclaim"
succinct theorem double_even₅ (n : Nat) : double n % 2 = 0 from "version.vclaim"
succinct theorem double_even₆ (n : Nat) : double n % 2 = 0 from "publication.vlean"
succinct theorem double_even₇ (n : Nat) : double n % 2 = 0 from "folder.vclaim"
succinct theorem double_even₈ (n : Nat) : double n % 2 = 0 from "format.vclaim"
end E
theorem step (n : Nat) : double n % 2 = 0 ∧ True := by
  constructor
  · vlean_verify "double_even.vclaim"
  · trivial
theorem step₂ (n : Nat) : double n % 2 = 0 := by
  have h : double n % 2 = 0 := by vlean_verify "double_even.vclaim"
  exact h
example (n : Nat) : double n % 2 = 0 := by vlean_verify "double_even.vclaim"
def d (n : Nat) : double n % 2 = 0 := by vlean_verify "double_even.vclaim"
/-! What the verifier says. -/
set_option trace.vlean true in
succinct theorem traced (n : Nat) : double n % 2 = 0 from "changed.vclaim"
/-! A claim with several theorems, and none of them this one. -/
succinct theorem elsewhere : 1 = 2 from "several.vclaim"
axiom assumed : Nat
succinct theorem beyond : assumed = assumed from "several.vclaim"
succinct theorem mislabeled (n : Nat) : double n % 2 = 0 from "publication.vclaim"
succinct theorem unlabeled (n : Nat) : double n % 2 = 0 from "double_even"
/-! An absolute path would be the same file for every checkout, for `openClaim` too. -/
succinct theorem located (n : Nat) : double n % 2 = 0 from "/claims/double_even.vclaim"
run_meta
  let result ← VLean.openClaim "/claims/double_even.vclaim" none
  Lean.logInfo <| match result with | .error .absolute => "absolute" | _ => "not refused"
