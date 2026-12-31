module
public import Sample.Mod
meta import Lean.Elab.Command
/-! What the environment of a file that imports `Sample.Mod` holds for its definitions. -/
open Lean Elab Command
run_cmd
  for n in [``Sample.Mod.closed, ``Sample.Mod.opened, ``Sample.Mod.closedWithProof, ``Sample.Mod.openedWithProof, ``Sample.Mod.usesHidden, ``Sample.Mod.recursive] do
    let env ← getEnv
    let kind (env : Environment) := match env.find? n with
      | some (.axiomInfo _) => "axiom" | some (.defnInfo _) => "definition" | some (.thmInfo _) => "theorem"
      | some (.opaqueInfo _) => "opaque" | some _ => "other" | none => "absent"
    logInfo m!"{n}: {kind env}, private scope {kind (env.setExporting false)}, kernel {match env.toKernelEnv.find? n with | some (.axiomInfo _) => "axiom" | some (.defnInfo _) => "definition" | some _ => "other" | none => "absent"}"
  let env ← getEnv
  logInfo m!"hidden helper present: {env.toKernelEnv.constants.fold (fun b n _ => b || n.toString.endsWith "hiddenDef") false}"
