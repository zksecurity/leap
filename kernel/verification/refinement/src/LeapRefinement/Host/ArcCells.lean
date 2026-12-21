module

public import LeapRefinement.Host.Heap
public import LeapRefinement.Host.PageRecordKind

/-! Allocation identities and outstanding handles for the Arc payloads in an opening. -/

@[expose] public section

open Aeneas.Std Kernel
namespace Leap.Host

/-- One kind per payload type: allocation identity is the cell's `ResourceId`, so fields of one type share a kind. -/
inductive OpeningArc where
  | levelInterner | levelBase | nameBase | nameKeyBase | declMap | nameMap
  | packedBase | pairBase | levelArgsBase | wideMasksBase | natsBase | strsBase | byteArraysBase | hintMap
  | pageCache (k : Generated.PageRecordKind)
  | flatLevel | flatDecl | flatName | flatU32 | flatNameKey | flatNativeModule | flatArtifact | flatCopies

abbrev OpeningArc.Value : OpeningArc → Type
  | .levelInterner => storage.Map level_ast.Univ U32
  | .levelBase => storage.Base level_ast.Univ
  | .nameBase => storage.Base (alloc.sync.Arc Str)
  | .nameKeyBase => storage.Base env.NameKey
  | .declMap => storage.Map U32 (alloc.sync.Arc env.Decl)
  | .nameMap => storage.Map (alloc.sync.Arc Str) U32
  | .packedBase => storage.Base scope_backend.PackedNode
  | .pairBase => storage.Base (Array U32 2#usize)
  | .levelArgsBase => storage.Base U32
  | .wideMasksBase => storage.Base U64
  | .natsBase => storage.Base (alloc.sync.Arc num_bigint.biguint.BigUint)
  | .strsBase => storage.Base (alloc.sync.Arc String)
  | .byteArraysBase => storage.Base (alloc.sync.Arc (alloc.vec.Vec U8))
  | .hintMap => storage.Map U32 U32
  | .pageCache k => storage.page_cache.Cache k.Elem
  | .flatLevel => storage.FlatMap level_ast.Univ U32
  | .flatDecl => storage.FlatMap U32 (alloc.sync.Arc env.Decl)
  | .flatName => storage.FlatMap (alloc.sync.Arc Str) U32
  | .flatU32 => storage.FlatMap U32 U32
  | .flatNameKey => storage.FlatMap env.NameKey U32
  | .flatNativeModule => storage.FlatMap U32 (alloc.sync.Arc Str)
  | .flatArtifact => storage.FlatMap U32 (alloc.sync.Arc parse.artifact.Installed)
  | .flatCopies => storage.FlatMap U32 (alloc.vec.Vec U32)

inductive ArcRole where
  | strong | weak
  deriving DecidableEq

/-- Handle serials are fresh within their allocation. Moving a handle keeps both identifiers. -/
structure ArcHandle (p : Nat) (k : OpeningArc) (role : ArcRole) where
  allocation : ResourceId p .allocation
  serial : Nat
  deriving DecidableEq

structure ArcBorrow (p : Nat) where
  lane : ResourceId p .lane
  ticket : ResourceId p .invocation
  position : Nat
  deriving DecidableEq

structure ArcCell (p : Nat) (α : Type) where
  value : Option α
  strong : List Nat
  weak : List Nat
  nextHandle : Nat
  /-- Global log position of the outstanding successful get_mut. -/
  borrowedAt : Option (ArcBorrow p)

namespace ArcCell

variable {p : Nat} {α : Type}

def fresh (value : α) : ArcCell p α := ⟨some value, [0], [], 1, none⟩

def issue (c : ArcCell p α) (owner : Nat) (role : ArcRole) : Option (Nat × ArcCell p α) := do
  guard (c.borrowedAt.isNone ∧ owner ∈ c.strong)
  let new := c.nextHandle
  let next := { c with nextHandle := new + 1 }
  match role with
  | .strong => return (new, { next with strong := new :: c.strong })
  | .weak => return (new, { next with weak := new :: c.weak })

/-- When the final strong handle is dropped the payload dies. Weak handles may
keep the allocation alive until their own drops. -/
def release (c : ArcCell p α) (role : ArcRole) (id : Nat) : Option (Option (ArcCell p α)) := do
  guard c.borrowedAt.isNone
  let next ← match role with
    | .strong => do
      guard (id ∈ c.strong)
      let owners := c.strong.erase id
      pure { c with strong := owners, value := if owners.isEmpty then none else c.value }
    | .weak => do
      guard (id ∈ c.weak)
      pure { c with weak := c.weak.erase id }
  return if next.strong.isEmpty && next.weak.isEmpty then none else some next

/-- A missing outer reply disables an invalid handle or a conflicting loan. A
returned none is Rust's shared-allocation result. -/
def getMut (c : ArcCell p α) (id : Nat) (borrow : ArcBorrow p) : Option (Option α × ArcCell p α) := do
  guard (c.borrowedAt.isNone ∧ id ∈ c.strong)
  let value ← c.value
  if c.strong = [id] ∧ c.weak = [] then
    return (some value, { c with borrowedAt := some borrow })
  return (none, c)

def writeBack (c : ArcCell p α) (id : Nat) (borrow : ArcBorrow p) (value : α) : Option (ArcCell p α) := do
  guard (c.strong = [id] ∧ c.weak = [] ∧ c.borrowedAt = some borrow)
  return { c with value := some value, borrowedAt := none }

theorem fresh_getMut (v : α) (borrow : ArcBorrow p) :
    (fresh (p := p) v).getMut 0 borrow = some (some v, { fresh (p := p) v with borrowedAt := some borrow }) := by
  simp [getMut, fresh, guard]

theorem fresh_writeBack (v w : α) (borrow : ArcBorrow p) :
    ({ fresh (p := p) v with borrowedAt := some borrow } : ArcCell p α).writeBack 0 borrow w = some (fresh w) := by
  simp [writeBack, fresh, guard]

end ArcCell
end Leap.Host
