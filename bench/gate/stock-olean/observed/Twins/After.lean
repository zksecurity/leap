module

public import Observed.Extension
import Observed.Compiled
public meta import Twins.Twin

/-! Of two modules with a name in their compiled code, the one imported first counts. A dot in a name's part is no separator. -/

open Observed

run_cmd expect_module `Observed.wide._boxed (some `Observed.Compiled) (some `Observed.Compiled)
run_cmd expect_module (.mkSimple "P.f") (some `Twins.Twin) (some `Twins.Twin)
run_cmd expect_module (.str (.mkSimple "P.f") "_boxed") (some `Twins.Twin) (some `Twins.Twin)
run_cmd expect_module (.mkStr2 "P" "f") none none
run_cmd expect_module (.mkStr3 "P" "f" "_boxed") none none
