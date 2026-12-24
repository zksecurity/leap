import Lean
open Lean Elab

/-! Lean 4.38 `AttributeImpl.forwardedAttrs` / `Attribute.marksDeprecated`: an attribute forwarding
`@[deprecated]` suppresses deprecation warnings in the declaration's header and body. -/

@[deprecated "use newFn" (since := "2026-01-01")]
def oldFnFwd438 : Nat := 1

syntax (name := depAlias438) "dep_alias_438" : attr

initialize registerBuiltinAttribute {
  name := `depAlias438
  descr := "forwards @[deprecated]"
  add := fun decl _ kind => do
    let stx ← `(attr| deprecated "via dep_alias_438" (since := "2026-01-01"))
    Attribute.add decl `deprecated stx kind
  forwardedAttrs := fun _ =>
    Id.run do
      let k := Syntax.node .none ``Lean.Parser.Term.attrKind #[mkNullNode]
      let a := Syntax.node .none ``Lean.deprecated #[mkAtom "deprecated", mkNullNode, mkNullNode, mkNullNode]
      #[Syntax.node .none ``Lean.Parser.Term.attrInstance #[k, a]]
}
