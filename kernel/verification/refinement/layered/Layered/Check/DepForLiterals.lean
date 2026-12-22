import Layered.Check.RawReaders

/-!
# Literal Support Predicates and Quiet Leaves (`parse.rs`)

Defines `LitSpelled` (the support names a literal node needs spelled) and `QuietLeaf` (a childless non-literal node),
with `QuietLeaf.no_literal`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The literal support names a node needs spelled. -/
def LitSpelled (ev : env.Environment) : expr_ast.Node → Prop
  | .Nat _ => ∀ nm ∈ natLitNames, Spelled ev nm
  | .Str _ => ∀ nm ∈ strLitNames, Spelled ev nm
  | .ByteArray _ => ∀ nm ∈ byteArrayLitNames, Spelled ev nm
  | _ => True

/-- A node with no children that is not a literal. -/
def QuietLeaf (nodes : Nat → Option expr_ast.Node) (e : U32) : Prop :=
  ∃ x, nodes e.val = some x ∧ nodeChildren x = ([]) ∧ (∀ k, x ≠ .Nat k) ∧ (∀ s, x ≠ .Str s) ∧
    (∀ bs, x ≠ .ByteArray bs) ∧ nodeConsts x = ([])

/-- A quiet leaf has no literal below it. -/
theorem QuietLeaf.no_literal {nodes : Nat → Option expr_ast.Node} {r : U32} (hq : QuietLeaf nodes r) (nm : Lean.Name) :
    ¬ LiteralAt nodes r nm := by
  rintro ⟨e, below, needs⟩
  obtain ⟨y, hy, hch, hn, hs, hb, -⟩ := hq
  have he : e = r := by
    clear needs
    induction below with
    | root => rfl
    | child _ cell mem ih =>
      subst ih
      rw [cell] at hy; cases hy; rw [hch] at mem; cases mem
  subst he
  rcases needs with ⟨⟨k, cell⟩, -⟩ | ⟨⟨s, cell⟩, -⟩ | ⟨⟨bs, cell⟩, -⟩
  · rw [cell] at hy; cases hy; exact hn k rfl
  · rw [cell] at hy; cases hy; exact hs s rfl
  · rw [cell] at hy; cases hy; exact hb bs rfl

end Layered.Check
