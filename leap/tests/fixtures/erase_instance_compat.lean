import Lean

open Lean Meta

class Tag (α : Type) where
  tag : Nat

structure Box (α : Type) where
  val : α

instance boxTag [Tag α] : Tag (Box α) where
  tag := Tag.tag (α := α) + 1

instance natTag : Tag Nat where
  tag := 10

def hasTagMeta (t : Expr) : MetaM Bool := do
  return (← trySynthInstance (mkApp (mkConst ``Tag) t)).toOption.isSome

-- Native and MetaM both see `boxTag` initially.
#guard Tag.tag (α := Box Nat) == 11
#eval show MetaM Unit from do
  guard (← hasTagMeta (mkApp (mkConst ``Box) (mkConst ``Nat)))

section Erased
attribute [-instance] boxTag

-- Native synthesis no longer finds `boxTag`.
#check_failure (inferInstance : Tag (Box Nat))

-- MetaM synthesis (e.g. deriving handlers / tactics) also no longer finds `boxTag`.
#eval show MetaM Unit from do
  guard (!(← hasTagMeta (mkApp (mkConst ``Box) (mkConst ``Nat))))

-- Erasing a non-instance or already-erased instance fails as in stock.
/-- error: `boxTag` does not have [instance] attribute -/
#guard_msgs in
attribute [-instance] boxTag

-- Re-adding as a local instance inside the same section restores it for both native and MetaM.
attribute [local instance] boxTag
#guard Tag.tag (α := Box Nat) == 11
#eval show MetaM Unit from do
  guard (← hasTagMeta (mkApp (mkConst ``Box) (mkConst ``Nat)))

attribute [-instance] boxTag
#eval show MetaM Unit from do
  guard (!(← hasTagMeta (mkApp (mkConst ``Box) (mkConst ``Nat))))
end Erased

-- Leaving the section restores `boxTag` for both native and MetaM.
#guard Tag.tag (α := Box Nat) == 11
#eval show MetaM Unit from do
  guard (← hasTagMeta (mkApp (mkConst ``Box) (mkConst ``Nat)))

-- Imported core instance erased inside a section and restored on exit.
def hasToStringNatMeta : MetaM Bool := do
  return (← trySynthInstance (mkApp (mkConst ``ToString [Level.zero]) (mkConst ``Nat))).toOption.isSome

#guard toString (42 : Nat) == "42"
#eval show MetaM Unit from do
  guard (← hasToStringNatMeta)

section EraseImported
attribute [-instance] instToStringNat
#check_failure (inferInstance : ToString Nat)
#eval show MetaM Unit from do
  guard (!(← hasToStringNatMeta))
end EraseImported

#guard toString (42 : Nat) == "42"
#eval show MetaM Unit from do
  guard (← hasToStringNatMeta)

-- Command-scoped `attribute [-instance] ... in` before a single declaration, with no section.
attribute [-instance] boxTag in
#check_failure (inferInstance : Tag (Box Nat))

attribute [-instance] boxTag in
#eval show MetaM Unit from do
  guard (!(← hasTagMeta (mkApp (mkConst ``Box) (mkConst ``Nat))))

#guard Tag.tag (α := Box Nat) == 11
#eval show MetaM Unit from do
  guard (← hasTagMeta (mkApp (mkConst ``Box) (mkConst ``Nat)))

structure Box2 (α : Type) where
  val : α
instance box2High : Tag (Box2 Nat) where tag := 1
instance (priority := low) box2Low : Tag (Box2 Nat) where tag := 2

#guard Tag.tag (α := Box2 Nat) == 1
attribute [-instance] box2High in
def box2TagWithoutHigh : Nat := Tag.tag (α := Box2 Nat)
#guard box2TagWithoutHigh == 2
#guard Tag.tag (α := Box2 Nat) == 1
#eval show MetaM Unit from do
  let some e := (← trySynthInstance (mkApp (mkConst ``Tag) (mkApp (mkConst ``Box2) (mkConst ``Nat)))).toOption
    | throwError "expected instance"
  guard (e.isConstOf ``box2High)
attribute [-instance] box2High in
#eval show MetaM Unit from do
  let some e := (← trySynthInstance (mkApp (mkConst ``Tag) (mkApp (mkConst ``Box2) (mkConst ``Nat)))).toOption
    | throwError "expected instance"
  guard (e.isConstOf ``box2Low)

-- Erase inside `namespace ... end` and erase of a `scoped instance` after `open`.
namespace ScopedWrap
structure Wrap (α : Type) where
  val : α
scoped instance wrapTag [Tag α] : Tag (Wrap α) where
  tag := Tag.tag (α := α) + 100
end ScopedWrap

namespace EraseInNs
attribute [-instance] boxTag
#check_failure (inferInstance : Tag (Box Nat))
#eval show MetaM Unit from do
  guard (!(← hasTagMeta (mkApp (mkConst ``Box) (mkConst ``Nat))))

open scoped ScopedWrap
#guard Tag.tag (α := ScopedWrap.Wrap Nat) == 110
#eval show MetaM Unit from do
  guard (← hasTagMeta (mkApp (mkConst ``ScopedWrap.Wrap) (mkConst ``Nat)))

attribute [-instance] ScopedWrap.wrapTag
#check_failure (inferInstance : Tag (ScopedWrap.Wrap Nat))
#eval show MetaM Unit from do
  guard (!(← hasTagMeta (mkApp (mkConst ``ScopedWrap.Wrap) (mkConst ``Nat))))
end EraseInNs

#guard Tag.tag (α := Box Nat) == 11
#eval show MetaM Unit from do
  guard (← hasTagMeta (mkApp (mkConst ``Box) (mkConst ``Nat)))

section RestoreScoped
open scoped ScopedWrap
#guard Tag.tag (α := ScopedWrap.Wrap Nat) == 110
#eval show MetaM Unit from do
  guard (← hasTagMeta (mkApp (mkConst ``ScopedWrap.Wrap) (mkConst ``Nat)))
end RestoreScoped

def notAnInst : Nat := 0

/-- error: `notAnInst` does not have [instance] attribute -/
#guard_msgs in
attribute [-instance] notAnInst
