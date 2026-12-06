module

public import Kernel
public import Metalean.Level.Quot.Order

/-!
# Shared Arena, Name, and Universe Decoding Relations

Single authoritative home for the reviewed low-level decoding definitions shared by both
`LeapRefinement.EndStatement.*` and the proof libraries (`LeapRefinement.Terms.*`,
`LeapRefinement.Levels.*`):
- `arenaLen`, `arenaCell`
- `strToUTF8?`, `NameKeyDenotes`
- `UniverseArgs.toList`
- `RawUnivDenotes`, `UnivDenotes`

Every definition here is moved verbatim from the reviewed `EndStatement/Calls.lean` and
`EndStatement/Syntax.lean` files.
-/

@[expose] public section

open Aeneas Aeneas.Std Metalean

namespace Leap.EndStatement

/-- Total number of entries in a `verified_arena.Arena` (frozen base plus private tail). -/
def arenaLen {α : Type} (a : Kernel.verified_arena.Arena α) : Nat :=
  a.base.len.val + a.tail.val.length

/-- Physical cell reading of a `verified_arena.Arena` at index `i`, routed directly through the
extracted `Kernel.verified_arena.Arena.try_get` function (covering both in-memory bases and
packed bases without bypassing the extracted lookup). -/
noncomputable def arenaCell {α : Type} (a : Kernel.verified_arena.Arena α) (i : Nat) : Option α :=
  if hi : i ≤ Usize.max then
    let idx := Usize.ofNatCore i (by
      have hlt : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
        simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
        have : 0 < 2 ^ System.Platform.numBits := by positivity
        omega
      omega)
    letI := Classical.propDecidable
    if h : ∃ o : Option α, Kernel.verified_arena.Arena.try_get a idx = Result.ok o then
      Classical.choose h
    else
      none
  else
    none

/-- Exact lossless UTF-8 decoding of an Aeneas `Str` (`Slice U8`): returns `none` on invalid
UTF-8 byte sequences rather than lossily substituting U+FFFD. -/
def strToUTF8? (s : Str) : Option String :=
  String.fromUTF8? (ByteArray.mk (s.val.toArray.map fun b => b.val.toUInt8))

/-- Structural decoding of a Rust `NameKey` arena slot into `Lean.Name` (§2.1):
requires valid UTF-8 (`strToUTF8? s = some str`) and exact nonnegative `BigUint` value. -/
inductive NameKeyDenotes (keys : Nat → Option Kernel.env.NameKey) : U32 → Lean.Name → Prop where
  | root {n} :
      keys n.val = some .Root → NameKeyDenotes keys n .anonymous
  | str {n p s str m} :
      keys n.val = some (.Str p s) → strToUTF8? s = some str → NameKeyDenotes keys p m →
      NameKeyDenotes keys n (.str m str)
  | num {n p k m} :
      keys n.val = some (.Num p k) → NameKeyDenotes keys p m →
      NameKeyDenotes keys n (.num m k.val)

/-- Ordered list of universe-argument handles stored in `expr_ast.Node.Const`. -/
def UniverseArgs.toList (us : Kernel.expr_ast.universe_args.UniverseArgs) : List U32 :=
  match us with
  | none => []
  | some v => v.val

/-- Raw ordered universe-tree reading under a duplicate-free parameter vector `ps` (`ps.Nodup`).
Preserves exact tree syntax for source comparison and nested specialization keys. -/
inductive RawUnivDenotes (levels : Nat → Option Kernel.level_ast.Univ) (ps : List U32)
    (hnodup : ps.Nodup) : U32 → RawLevel ps.length → Prop where
  | zero {l} :
      levels l.val = some .Zero → RawUnivDenotes levels ps hnodup l .zero
  | param {l p} {i : Fin ps.length} :
      levels l.val = some (.Param p) → ps[i] = p →
      RawUnivDenotes levels ps hnodup l (.param i)
  | succ {l a u} :
      levels l.val = some (.Succ a) → RawUnivDenotes levels ps hnodup a u →
      RawUnivDenotes levels ps hnodup l (.succ u)
  | max {l a b u v} :
      levels l.val = some (.Max a b) →
      RawUnivDenotes levels ps hnodup a u → RawUnivDenotes levels ps hnodup b v →
      RawUnivDenotes levels ps hnodup l (.max u v)
  | imax {l a b u v} :
      levels l.val = some (.IMax a b) →
      RawUnivDenotes levels ps hnodup a u → RawUnivDenotes levels ps hnodup b v →
      RawUnivDenotes levels ps hnodup l (.imax u v)

/-- Calculus universe reading: projects the raw tree into `Metalean.Level ps.length`
(extensional equality at every natural valuation). -/
def UnivDenotes (levels : Nat → Option Kernel.level_ast.Univ) (ps : List U32) (hnodup : ps.Nodup)
    (l : U32) (u : Level ps.length) : Prop :=
  ∃ r, RawUnivDenotes levels ps hnodup l r ∧ u = ⟦r⟧

end Leap.EndStatement
