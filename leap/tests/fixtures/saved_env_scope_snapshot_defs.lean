import Lean

namespace SavedEnvScopeDefs

initialize savedEnvBeforeRef : IO.Ref (Option Lean.Environment) ← IO.mkRef none
initialize savedEnvDuringRef : IO.Ref (Option Lean.Environment) ← IO.mkRef none
initialize savedEnvModifiedRef : IO.Ref (Option Lean.Environment) ← IO.mkRef none
initialize unrelatedExt : Lean.EnvExtension Nat ← Lean.registerEnvExtension (pure 0)

end SavedEnvScopeDefs
