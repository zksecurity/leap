import Lake
open Lake DSL

package root where
  testDriver := "smoke"
  testDriverArgs := #["a"]
  lintDriver := "dep/lint"
  lintDriverArgs := #["a"]

require dep from ".." / "dep"

lean_lib Root

@[default_target]
lean_exe smoke where
  root := `Main
