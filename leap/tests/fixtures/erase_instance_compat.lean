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

def notAnInst : Nat := 0

/-- error: `notAnInst` does not have [instance] attribute -/
#guard_msgs in
attribute [-instance] notAnInst
