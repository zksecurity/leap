import Layered.Stateful.EngineNamesSlice0
import Layered.Stateful.EngineNamesSlice1
import Layered.Stateful.EngineNamesSlice2
import Layered.Stateful.EngineNamesSlice3
import Layered.Stateful.EngineNamesSlice4
import Layered.Stateful.EngineNamesSlice5
import Layered.Stateful.EngineNamesSlice6
import Layered.Stateful.EngineNamesSlice7
import Layered.Stateful.EngineNamesSlice8
import Layered.Stateful.EngineNamesSlice9
import Layered.Stateful.EngineNamesSlice10
import Layered.Stateful.EngineNamesSlice11
import Layered.Stateful.EngineNamesSlice12
import Layered.Stateful.EngineNamesSlice13
import Layered.Stateful.EngineNamesSlice14
import Layered.Stateful.EngineNamesSlice15

/-! Name-handle preservation for the evaluator's mutual fixpoint and its callers. -/

set_option autoImplicit false

open Lean Elab Meta Command Tactic
open Aeneas Aeneas.Std Result Kernel
open Layered.Stateful

elab "assemble_names_frames " frames:ident : tactic => do
  Layered.Check.EvaluatorFrame.assemble (← Layered.Check.EvaluatorFrame.evaluatorComponents) `names_step frames

namespace Layered.Stateful

-- Assemble the step proofs for the full evaluator block.
private theorem evaluator_keeps_names : CoreNamesFrames Proof.Core.functions := by
  apply Proof.Core.induct CoreNamesFrames CoreNamesFrames.admissible
  intro fs frames
  unfold CoreNamesFrames
  assemble_names_frames frames

elab "names_from_core " getter:ident : tactic => withMainContext do
  let component ← realizeGlobalConstNoOverloadWithInfo getter
  let components ← Layered.Check.EvaluatorFrame.evaluatorComponents
  let some index := components.idxOf? component | throwError "expected evaluator component"
  let proof := Layered.Check.EvaluatorFrame.frameProjection index components.size (mkConst ``evaluator_keeps_names)
  closeMainGoal `names_from_core proof

/-- Expose a component's frame under the evaluator function's extracted name. -/
elab "derive_core_names_frame " fn:ident : command => do
  let source := fn.getId
  let getter := mkIdent (`Proof.Core ++ source.replacePrefix `Kernel.nbe.Engine .anonymous)
  let equation := mkIdent (getter.getId ++ `eq_functions)
  let frame := mkIdent (source ++ `NamesFrame)
  let theoremName := mkIdent (source ++ `names_kept)
  liftTermElabM do
    let predicate ← coreNamesFrameType getter.getId (mkConst source)
    addDecl (.defnDecl {
      «name» := frame.getId
      levelParams := []
      type := mkSort .zero
      value := predicate
      hints := .regular 0
      safety := .safe })
  elabCommand (← `(command|
    theorem $theoremName:ident : $frame := by
      unfold $frame
      rw [← $equation]
      names_from_core $getter))

end Layered.Stateful

derive_core_names_frame Kernel.nbe.Engine.eval
derive_core_names_frame Kernel.nbe.Engine.infer
derive_core_names_frame Kernel.nbe.Engine.whnf
derive_core_names_frame Kernel.nbe.Engine.conv_types
derive_core_names_frame Kernel.nbe.Engine.apply
derive_core_names_frame Kernel.nbe.Engine.instantiate
derive_core_names_frame Kernel.nbe.Engine.sort_level
derive_core_names_frame Kernel.nbe.Engine.source_sort_level
