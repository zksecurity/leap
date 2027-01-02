import CompPoly.Data.Bytes.Bias
import Lean.Elab.Command
import Lean.Meta.Tactic.FunIndInfo

/-! The helpers' principles that the files of the producer and the consumer have records of. -/

/--
info: CompPoly.Bivariate.Bytes: 21 records, of helpers:
Local.byDef._unary.induct
Local.byDef._unary.induct_unfolding
Local.byDefThenTheorem._unary.induct
Local.byInstance._unary.induct
Local.bySyncTheorem._unary.induct
Local.byTheoremThenAgain._unary.induct
Local.byTheoremThenDef._unary.induct
Local.evenD._mutual.induct
---
info: CompPoly.Data.Bytes.Bias: 21 records, of helpers:
byDef._unary.induct
byDef._unary.induct_unfolding
byDefThenTheorem._unary.induct
byInstance._unary.induct
bySyncTheorem._unary.induct
byTheoremThenAgain._unary.induct
byTheoremThenDef._unary.induct
evenD._mutual.induct
-/
#guard_msgs in
open Lean Meta in
run_meta do
  let env ← getEnv
  for m in [`CompPoly.Bivariate.Bytes, `CompPoly.Data.Bytes.Bias] do
    let some i := env.getModuleIdx? m | throwError "no module"
    let entries := (funIndInfoExt.getModuleEntries env i).map (·.1)
    let helpers := entries.filter fun n => n.getPrefix.getString! == "_unary" || n.getPrefix.getString! == "_mutual"
    let lines := (helpers.qsort Name.lt).map fun n => s!"\n{n}"
    logInfo m!"{m}: {entries.size} records, of helpers:{String.join lines.toList}"
