import Lean.Meta.Match.MatchEqsExt
import Observed.Choose

/-! The order in which an imported matcher's overlaps were noted, which the root of their search tree shows. -/

open Lean Meta

#eval show MetaM Unit from do
  let eqns ← Match.getEquationsFor ``Observed.choose.match_1
  let some js := eqns.splitterMatchInfo.overlaps.map[2]? | throwError "no overlaps"
  match js.inner.inner.inner with
  | .inner _ root .. => logInfo m!"root {root} of {js.toList}"
  | .leaf => throwError "no overlaps"
