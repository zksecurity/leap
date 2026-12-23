import Layered.Nbe.Motives

/-!
# Node predicates over viewed cells

The theory's Π peeling and avoidance predicates over the view of a node cell function are the physical ones over the cells themselves.
-/

set_option autoImplicit false

open Aeneas Kernel Leap.SessionTheory

namespace Layered.Session

theorem nodesV_of {nodes : Nat → Option expr_ast.Node} {i : Nat} {X : expr_ast.Node} (h : nodes i = some X) :
    nodesV nodes i = some (nodeV X) := by
  simp [nodesV, h]

theorem nodesV_inv {nodes : Nat → Option expr_ast.Node} {i : Nat} {X : NodeView Std.U32} (h : nodesV nodes i = some X) :
    ∃ Y, nodes i = some Y ∧ nodeV Y = X :=
  Option.map_eq_some_iff.mp h

theorem levelsV_of {levels : Nat → Option level_ast.Univ} {i : Nat} {X : level_ast.Univ} (h : levels i = some X) :
    levelsV levels i = some (levelV X) := by
  simp [levelsV, h]

theorem levelsV_inv {levels : Nat → Option level_ast.Univ} {i : Nat} {X : LevelView Std.U32}
    (h : levelsV levels i = some X) : ∃ Y, levels i = some Y ∧ levelV Y = X :=
  Option.map_eq_some_iff.mp h

variable {nodes : Nat → Option expr_ast.Node}

theorem piBodyAt_nodesV_iff {e : Std.U32} {k : Nat} {b : Std.U32} :
    Leap.SessionTheory.PiBodyAt index (nodesV nodes) e k b ↔ Layered.Nbe.PiBodyAt nodes e k b := by
  constructor
  · intro h
    induction h with
    | zero hX =>
      obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
      cases Y <;> simp [nodeV] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact .zero hY
    | succ hX _ ih =>
      obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
      cases Y <;> simp [nodeV] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact .succ hY ih
  · intro h
    induction h with
    | zero hX => exact .zero (nodesV_of hX)
    | succ hX _ ih => exact .succ (nodesV_of hX) ih

theorem nodesAvoids_nodesV_iff {e : Std.U32} {i : Nat} :
    Leap.SessionTheory.NodesAvoids index (nodesV nodes) e i ↔ Layered.Nbe.NodesAvoids nodes e i := by
  constructor
  · intro h
    induction h with
    | bound hX hne =>
      obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
      cases Y <;> simp [nodeV] at hv
      subst hv
      exact .bound hY hne
    | free hX =>
      obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
      cases Y <;> simp [nodeV] at hv
      exact .free hY
    | sort hX =>
      obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
      cases Y <;> simp [nodeV] at hv
      exact .sort hY
    | const hX =>
      obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
      cases Y <;> simp [nodeV] at hv
      exact .const hY
    | nat hX =>
      obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
      cases Y <;> simp [nodeV] at hv
      exact .nat hY
    | str hX =>
      obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
      cases Y <;> simp [nodeV] at hv
      exact .str hY
    | bytes hX =>
      obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
      cases Y <;> simp [nodeV] at hv
      exact .byteArray hY
    | app hX _ _ ihf iha =>
      obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
      cases Y <;> simp [nodeV] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact .app hY ihf iha
    | lam hX _ _ ihd ihb =>
      obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
      cases Y <;> simp [nodeV] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact .lam hY ihd ihb
    | pi hX _ _ ihd ihb =>
      obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
      cases Y <;> simp [nodeV] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact .pi hY ihd ihb
    | letE hX _ _ _ iht ihv ihb =>
      obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
      cases Y <;> simp [nodeV] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      exact .letE hY iht ihv ihb
    | proj hX _ ih =>
      obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
      cases Y <;> simp [nodeV] at hv
      obtain ⟨rfl, -, rfl⟩ := hv
      exact .proj hY ih
  · intro h
    induction h with
    | bound hX hne => exact .bound (nodesV_of hX) hne
    | free hX => exact .free (nodesV_of hX)
    | sort hX => exact .sort (nodesV_of hX)
    | const hX => exact .const (nodesV_of hX)
    | nat hX => exact .nat (nodesV_of hX)
    | str hX => exact .str (nodesV_of hX)
    | byteArray hX => exact .bytes (nodesV_of hX)
    | app hX _ _ ihf iha => exact .app (nodesV_of hX) ihf iha
    | lam hX _ _ ihd ihb => exact .lam (nodesV_of hX) ihd ihb
    | pi hX _ _ ihd ihb => exact .pi (nodesV_of hX) ihd ihb
    | letE hX _ _ _ iht ihv ihb => exact .letE (nodesV_of hX) iht ihv ihb
    | proj hX _ ih => exact .proj (nodesV_of hX) ih

/-- Raw use of a constructor field over viewed cells is a physical Π body at that field that does not avoid it. -/
theorem rawUses_nodesV_iff {t : Std.U32} {np f : Nat} :
    RawUses index (nodesV nodes) t np f ↔ ∃ b, Layered.Nbe.PiBodyAt nodes t (np + f) b ∧ ¬ Layered.Nbe.NodesAvoids nodes b 0 := by
  simp only [RawUses, piBodyAt_nodesV_iff, nodesAvoids_nodesV_iff]

/-- A projection companion read through a checker table is the pure companion over its views. -/
theorem projTele_tableT {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : Leap.EndStatement.BindingTable E pre} {ℓ n : Nat} {e : Std.U32} {t : Metalean.Expr ζ ℓ n}
    (h : Layered.Nbe.ExprProjTeleOK E B nodes e t) :
    ProjTeleOK index E (tableT B) (nodesV nodes) e t := by
  induction h with
  | bound hX => exact .bound (nodesV_of hX)
  | free hX => exact .free (nodesV_of hX)
  | sort hX => exact .sort (nodesV_of hX)
  | const hX => exact .const (nodesV_of hX)
  | natLit hX => exact .natLit (nodesV_of hX)
  | strLit hX => exact .strLit (nodesV_of hX)
  | byteArrayLit hX => exact .byteArrayLit (nodesV_of hX)
  | app hX _ _ ihf iha => exact .app (nodesV_of hX) ihf iha
  | lam hX _ _ iht ihb => exact .lam (nodesV_of hX) iht ihb
  | pi hX _ _ iht ihb => exact .pi (nodesV_of hX) iht ihb
  | letE hX _ _ _ iht ihv ihb => exact .letE (nodesV_of hX) iht ihv ihb
  | @proj ι η ℓ n e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx dec hX hr hc hd hu hlt hf _ hpp ih =>
    exact .proj (occ := placeOf occ) (nodesV_of hX) (by simp [tableT, hr]) hc hd hu hlt hf ih hpp

theorem nodesV_mono {nodes₀ nodes₁ : Nat → Option expr_ast.Node}
    (h : ∀ e nd, nodes₀ e = some nd → nodes₁ e = some nd) :
    ∀ e nd, nodesV nodes₀ e = some nd → nodesV nodes₁ e = some nd := by
  intro e nd he
  obtain ⟨Y, hY, rfl⟩ := nodesV_inv he
  exact nodesV_of (h _ _ hY)

end Layered.Session
