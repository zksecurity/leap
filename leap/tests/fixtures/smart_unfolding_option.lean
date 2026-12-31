import Lean
/-! `smartUnfolding` applies to what a declaration elaborates: from a command, in a term, in a tactic, and for one declaration. -/
def f (o : Nat) (xs : List Nat) : Nat := match xs with | [] => 0 | _ :: r => f o r
inductive T | leaf | node (l r : T)
def T.size (k : Nat) : T → Nat | leaf => 0 | node l r => l.size k + r.size k

example (n m : Nat) : f n = f m := by first | rfl | (set_option smartUnfolding false in rfl)
/-- error: Type mismatch
  rfl
has type
  f n = f n
but is expected to have type
  f n = f m -/
#guard_msgs in
example (n m : Nat) : f n = f m := set_option smartUnfolding false in rfl
set_option smartUnfolding false in
example (n m : Nat) : f n = f m := rfl
/-- error: Application type mismatch: The argument
  rfl
has type
  f n = f n
but is expected to have type
  f n = f m
in the application
  And.intro rfl -/
#guard_msgs in
example (n m : Nat) : f n = f m ∧ f n = f m := ⟨set_option smartUnfolding false in rfl, rfl⟩
/-- error: Tactic `rfl` failed: The left-hand side
  f n
is not definitionally equal to the right-hand side
  f m

case right
n m : Nat
⊢ f n = f m -/
#guard_msgs in
example (n m : Nat) : f n = f m ∧ f n = f m := by constructor; (set_option smartUnfolding false in rfl); rfl
/-- error: Tactic `rfl` failed: The left-hand side
  f n
is not definitionally equal to the right-hand side
  f m

n m : Nat
⊢ f n = f m -/
#guard_msgs in
set_option smartUnfolding false in
theorem inner (n m : Nat) : f n = f m := by set_option smartUnfolding true in rfl
/-- info: false true false -/
#guard_msgs in
open Lean Meta in
run_meta
  withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `m (mkConst ``Nat) fun m => do
    let c := isDefEq (mkApp (mkConst ``f) n) (mkApp (mkConst ``f) m)
    logInfo m!"{← c} {← withOptions (smartUnfolding.set · false) c} {← c}"

section
set_option smartUnfolding false
example (n m : Nat) : f n = f m := by rfl
example (n m : Nat) : f n = f m := rfl
example (n m : Nat) : f n = f m := by with_unfolding_all rfl
example (n m : Nat) : f n = f m := by apply rfl
example (n m : Nat) (xs) : f n xs = f m xs := by apply Eq.refl
example (n m : Nat) (xs) (h : f n xs = 1) : f m xs = 1 := by with_unfolding_all assumption
/-- error: Type mismatch: After simplification, term
  h
 has type
  @Eq Nat (f n xs) 1
but is expected to have type
  @Eq Nat (f m xs) 1 -/
#guard_msgs in
example (n m : Nat) (xs) (h : f n xs = 1) : f m xs = 1 := by simpa using h
example (n m : Nat) (xs) (h : f n xs = 1) : f m xs = 1 := h
theorem size_rfl (x y) : T.size 0 (.node x y) = T.size 0 x + T.size 0 y := rfl
theorem size_simp (x y) : T.size 0 (.node x y) = T.size 0 x + T.size 0 y := by simp [T.size]
theorem size_rw (x y) : T.size 0 (.node x y) = T.size 0 x + T.size 0 y := by rw [T.size]
example (x y) : T.size 0 (.node x y) = T.size 0 x + T.size 0 y := by dsimp [T.size]
/-- error: `simp` made no progress -/
#guard_msgs in
example (g : (T → Nat) → Nat) (h : T.size 0 = T.size 1) : g (T.size 0) = g (T.size 1) := by simp [T.size]
def g (k : Nat) : T → Nat | .leaf => 0 | .node l r => g k l + g k r
example (x y) : g 0 (.node x y) = g 1 (.node x y) := by
  show g _ _ = _
  exact rfl
/-- info: fun x =>
  (T.rec ⟨0, PUnit.unit⟩
      (fun l r l_ih r_ih =>
        ⟨(Nat.rec ⟨fun x => x, PUnit.unit⟩ (fun n n_ih => ⟨fun x => (n_ih.1 x).succ, n_ih⟩) r_ih.1).1 l_ih.1, l_ih,
          r_ih⟩)
      x).1 -/
#guard_msgs in
#reduce fun x => g 0 (.node x .leaf)
class C (n : Nat) where x : Nat
instance : C (T.size 0 .leaf) := ⟨1⟩
/-- error: failed to synthesize
  C 0

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs in
#synth C 0
/-- error: failed to synthesize instance of type class
  C (T.size 5 T.leaf)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example : C (T.size 5 .leaf) := inferInstance
end
/-- warning: Variable name `n` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _n

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `m` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _m

Note: This linter can be disabled with `set_option linter.unusedVariables false` -/
#guard_msgs in
example (n m : Nat) : True := by fail_if_success have : f n = f m := rfl
                                 trivial
/-- error: unsolved goals
x y : T
⊢ g 0 x + g 0 y = g 1 x + g 1 y -/
#guard_msgs in
example (x y) : g 0 (.node x y) = g 1 (.node x y) := by simp [g]
/-- error: failed to synthesize
  C 0

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs in
#synth C 0
