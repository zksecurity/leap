module
public import VLean
meta import VLean
/-! The messages that no claim here produces. -/
open Lean VLean
run_meta
  let sig : Signature := { name := `Sample.main, levelParams := #[`u, `v], type := .const ``True [] }
  let say (p : Problem) := logInfo (p.message sig "main.vclaim")
  say (.axioms #["sorryAx"])
  say (.axioms #["060a036f61da9c9d1e07c555315561cf5d99b2a846b8d9f2670066a346c33bbc"])
  say .otherStatement
  say .conditional
  say (.absent #["A", "B", "C", "D", "E", "F", "G"])
  say (.unhashable (.unsafeConstant ``Nat.add))
  say (.unhashable .tooLarge)
  say (.unhashable (.otherDefinition ``Nat.gcd))
  say (.otherKind "publication")
  say .otherName
  say (.noVerifier "/opt/leap/bin/leap-claim-verifier")
  say (.failed "leap-claim-verifier: no answer after 30 s")
  say (.otherSystem "leap cannot check claims on macOS yet")
/-! How names are written for vlean. -/
#guard spelling? `A.b' == some "A.b'"
#guard spelling? (.str (.num (.str (.str .anonymous "a.b") "1") 2) "") == some "«a.b».«1».2.«»"
#guard spelling? (.str .anonymous "a»") == none
