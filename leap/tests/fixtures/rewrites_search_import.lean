/-! Imported module for `rewrites_search_queries`: covers `Eq`, `Iff`, equational lemmas (`eq_1`),
reducible `Eq` aliases, non-class projections, and `Rewrites.addImport` name/attribute filters. -/

namespace RewritesSearchImport

structure Box where
  fst : Nat
  snd : Nat

def wrap (n : Nat) : Nat := n + 1

@[reducible] def MyEq (a b : Nat) : Prop := a = b

theorem imported_eq (a b : Nat) : wrap a + b = b + wrap a := Nat.add_comm _ _

theorem imported_iff (a b : Nat) : (wrap a = wrap b) ↔ (a = b) := by
  simp [wrap]

@[reducible] def MyImpEq (a b : Nat) : Prop := True → a = b

theorem imported_alias (a : Nat) : MyEq (wrap a) (a + 1) := rfl

theorem imported_imp_alias (a : Nat) : MyImpEq (wrap a) (a + 1) := fun _ => rfl

theorem imported_not (a : Nat) : ¬ (wrap a = 0) := Nat.succ_ne_zero a
theorem imported_ne (a : Nat) : wrap a ≠ 0 := Nat.succ_ne_zero a

theorem imported_lam_eq : (fun x : Nat => wrap x) = (fun x : Nat => x + 1) := rfl

theorem imported_proj_root (b : Box) : b.fst = b.fst + 0 := (Nat.add_zero _).symm

theorem imported_inj (a : Nat) : wrap a = wrap a := rfl
theorem imported_inj' (a : Nat) : wrap a = wrap a := rfl
theorem injEq (a : Nat) : wrap a = wrap a := rfl
theorem sizeOf_spec (a : Nat) : wrap a = wrap a := rfl

@[deprecated "old" (since := "2025-01-01")]
theorem imported_dep (a : Nat) : wrap a = a + 1 := rfl

end RewritesSearchImport
