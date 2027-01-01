import Lean

open Lean Elab Term in
syntax (name := testDepAttr) "test_dep_attr " term : attr

initialize Lean.registerBuiltinAttribute {
  name := `testDepAttr
  descr := "Elaborate a term argument to test deprecation warnings during attribute application"
  add := fun _ stx _ => do
    discard <| (Lean.Elab.Term.elabTerm stx[1] none).run'.run'
}
