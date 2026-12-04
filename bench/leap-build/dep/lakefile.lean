import Lake
open Lake DSL

package dep

lean_lib Dep

script lint (args) do
  IO.println s!"lint {args}"
  return 0
