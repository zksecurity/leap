module

public import Observed.Extension
import Observed.Compiled
public import Observed.Boxed

/-! Which module a name is of, where a name of compiled code is a theorem's too: Lean looks among the names of compiled code first for one
that looks like them, in the exported view as well. A name that is only a constant's depends on the view. -/

open Observed

run_cmd expect_module ``Observed.wide._boxed (some `Observed.Compiled) (some `Observed.Compiled)
run_cmd expect_module ``Observed.wide (some `Observed.Compiled) none
run_cmd expect_module (Lean.mkPrivateNameCore `Observed.Compiled `Observed.helper) none none
run_cmd expect_tree `Observed.Compiled `Observed.wide._boxed true
run_cmd expect_tree `Observed.Compiled `Observed.wide false
run_cmd expect_tree `Observed.Boxed `Observed.wide._boxed false
