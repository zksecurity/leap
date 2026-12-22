import Kernel
import LeapRefinement.Decode
import LeapRefinement.EndStatement.Syntax
import SessionTheory.Reading

/-!
# Views of physical cells and tables

The session theory works over a slot type `H` with `index : H → Nat`; the kernel's instance takes `H := U32` and `index := U32.val`. Key, level and node cells project to their views constructor by constructor: big naturals and indices to their values, a constant's universe arguments flattened with `UniverseArgs.toList`, and a string key component to its decoded text, a key with an invalid component projecting to no key. A placement and an occurrence carry the same three fields, so a checker table and a theory table at `U32` convert into each other.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.SessionTheory
open Metalean Metalean.Checker.Value

namespace Layered.Session

/-- The numeric index of a slot. -/
def index (h : U32) : Nat := h.val

def keyV : env.NameKey → Option (KeyView U32)
  | .Root => some .root
  | .Str p s => (strToUTF8? s).map (KeyView.str p)
  | .Num p n => some (.num p n.val)

def levelV : level_ast.Univ → LevelView U32
  | .Zero => .zero
  | .Param n => .param n
  | .Succ u => .succ u
  | .Max a b => .max a b
  | .IMax a b => .imax a b

def nodeV : expr_ast.Node → NodeView U32
  | .Bound i => .bound i.val
  | .Free f => .free f
  | .«Sort» l => .sort l
  | .Const n us => .const n (UniverseArgs.toList us)
  | .App a b => .app a b
  | .Lam a b => .lam a b
  | .Pi a b => .pi a b
  | .Let a b c => .letE a b c
  | .Proj n i a => .proj n i.val a
  | .Nat k => .natLit k.val
  | .Str s => .strLit s
  | .ByteArray bs => .byteArrayLit (bs.val.map fun b => UInt8.ofNat b.val)

/-- The view of a node cell function. -/
def nodesV (nodes : Nat → Option expr_ast.Node) : Nat → Option (NodeView U32) := fun i => (nodes i).map nodeV

/-- The view of a level cell function. -/
def levelsV (levels : Nat → Option level_ast.Univ) : Nat → Option (LevelView U32) := fun i => (levels i).map levelV

/-- A placement as an occurrence: the same three fields. -/
def occOf (o : Placement) : Occurrence := ⟨o.epoch, o.eventIdx, o.rowInBlock⟩

/-- An occurrence as a placement. -/
def placeOf (o : Occurrence) : Placement := ⟨o.epoch, o.eventIdx, o.rowInBlock⟩

@[simp] theorem placeOf_occOf (o : Placement) : placeOf (occOf o) = o := rfl

@[simp] theorem occOf_placeOf (o : Occurrence) : occOf (placeOf o) = o := rfl

/-- A theory table at `U32` as the checker's binding table. -/
def tableC {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    (B : Leap.SessionTheory.BindingTable U32 E pre) : Leap.EndStatement.BindingTable E pre where
  resolve n := (B.resolve n).map occOf
  coord o := B.coord (placeOf o)
  indDecor := B.indDecor
  coordInj o₁ o₂ rc h₁ h₂ := by
    have := B.coordInj _ _ rc h₁ h₂
    simpa using congrArg occOf this
  seedPriv o rc h := B.seedPriv _ rc h
  support sp := (B.support sp).map occOf

/-- The checker's binding table as a theory table at `U32`. -/
def tableT {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    (B : Leap.EndStatement.BindingTable E pre) : Leap.SessionTheory.BindingTable U32 E pre where
  resolve n := (B.resolve n).map placeOf
  coord o := B.coord (occOf o)
  indDecor := B.indDecor
  coordInj o₁ o₂ rc h₁ h₂ := by
    have := B.coordInj _ _ rc h₁ h₂
    simpa using congrArg placeOf this
  seedPriv o rc h := B.seedPriv _ rc h
  support sp := (B.support sp).map placeOf

end Layered.Session
