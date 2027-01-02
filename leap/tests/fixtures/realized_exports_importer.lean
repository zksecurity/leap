module

import CompPoly.Bivariate.Bytes

/-- error: Unknown constant `proved.code` -/
#guard_msgs in #check proved.code
/-- info: kept.code : Nat -/
#guard_msgs in #check kept.code
/-- info: failed.code : Nat -/
#guard_msgs in #check failed.code
#guard_msgs (drop info) in #check inductKept.induct
/-- error: Unknown constant `inductProved.induct` -/
#guard_msgs in #check inductProved.induct

public def useKept : Nat := kept.code
