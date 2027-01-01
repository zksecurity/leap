import CompPoly.Bivariate.Bytes

@[deprecated "old" (since := "2026-01-01")]
def oldFn : Nat := 1

/--
warning: `oldFn` has been deprecated: old
-/
#guard_msgs in
@[deprecated "old2" (since := "2026-01-01"), test_dep_attr oldFn]
def depDecl : Nat := 1

@[deprecated "old3" (since := "2026-01-01")]
def depDecl2 : Nat := 1

/--
warning: `oldFn` has been deprecated: old
-/
#guard_msgs in
attribute [test_dep_attr oldFn] depDecl2
