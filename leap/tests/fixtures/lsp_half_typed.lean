import Lean
open Lean Elab Tactic Term Meta
theorem a1 (n m : Nat) (h : n = m) : n = m ∨ m < 3 := by
  match n, m, h with
  | 0, _, h => exact Or.inl h
  | k + 1, _, rfl => left; rfl
theorem a2 (p q : Prop) (h : p ∧ q ∨ q) : q := by
  obtain ⟨hp, hq⟩ | hq := h
  · first | exact hq | skip
  · calc q := hq
theorem a3 (n : Nat) : n + 0 = n := by
  induction n using Nat.rec generalizing with
  | zero => rfl
  | succ k ih => simp only [Nat.add_zero] at * <;> try rfl
theorem a4 (f : Nat → Nat) (h : ∀ x, f x = x) : f (f 2) = 2 := by
  rw [h (f 2), h] ; show 2 = 2
  have : 1 = 1 := by exact rfl
  suffices s : 2 = 2 from s
  cases h : f 2 with | zero => rfl | succ k => rfl
  if c : 1 = 2 then contradiction else rfl
example (a b : Nat) (h : a ≤ b) : a ≤ b + 1 := by omega
example : ∃ x : Nat, x = 1 := by refine ⟨?_, ?h⟩; case h => exact rfl
axiom ax (n : Nat) : n = n
def d1 (xs : List Nat) : IO Nat := do
  let mut s := 0
  for x in xs, i in [0:3] do
    if let some y := xs.head? then s := s + y else continue
    match x with
    | 0 => s := 1
    | n + 1 => s := n
  let (a, b) ← pure (1, 2)
  let some c := xs[0]? | return 0
  unless a = b do IO.println s!"x{a}"
  try IO.println "a" catch e => throw e finally pure ()
  while s < 3 do s := s + 1
  repeat break
  return if h : a = b then c else s
def d2 : Nat → Nat
  | 0 => 1
  | n + 1 => let k := d2 n; have z := k; z + 1
termination_by n => n
decreasing_by all_goals simp_wf; omega
structure S (α : Type) extends Inhabited α where
  x : Nat := 1
  y : α
  deriving Repr
inductive T (α : Type) : Type | leaf : T α | node (l r : T α) : T α deriving BEq
class C (α : Type) where op : α → α
instance i1 : C Nat where op x := x
instance : C Bool := { op := fun b => !b }
mutual
def ev : Nat → Bool | 0 => true | n + 1 => od n
def od : Nat → Bool | 0 => false | n + 1 => ev n
end
syntax "foo " term,+ : term
macro_rules | `(foo $x, $xs,*) => `($x) | `(foo $x) => `(id $x)
elab "bar" t:term : tactic => do let e ← elabTerm t none; logInfo m!"{e}"
notation:65 a " +++ " b:66 => HAdd.hAdd a b
@[simp, inline] private theorem a5 (x : Nat) : x = x := rfl
open Nat in theorem a6 : succ 1 = 2 := rfl
set_option maxRecDepth 300 in example := (fun (x, y) => x + y : Nat × Nat → Nat) (1, 2)
example := let f := fun | 0, x => x | n + 1, _ => n; (f 1 2 : Nat)
example (x : Option Nat) : Nat := match h : x with | some y => y | none => nomatch (by exact trivial : True)
example := if let some x := some 1 then x else 2
example := show Nat from (· + 1) 2
example : 1 = 1 := by conv => lhs; rw [← Nat.add_zero 1]
example : 1 = 1 := by decide
#eval show MetaM Unit from do let x ← mkFreshExprMVar none; logInfo x
#check (⟨1, 2⟩ : Nat × Nat).1
def s1 [Monad m] (sa : as) : S as → m bs × bs
  | seq a b => let (c, d) := a.step sa; (c, d)
  | fan => sorry
macro "twice " t:tactic : tactic => `(tactic| ($t; $t))
macro_rules | `(tactic| twice $t:tactic) => `(tactic| skip)
elab_rules : term | `(foo $x, $y) => do elabTerm x none
syntax (name := baz) "baz " ident (" with " term)? : command
@[command_elab baz] def elabBaz : Command.CommandElab := fun | `(baz $x with $t) => logInfo m!"{x}" | _ => pure ()
declare_syntax_cat arith
syntax num : arith
syntax "`[arith|" arith "]" : term
infixl:70 " ⋆ " => HMul.hMul
theorem a7 (a b c : Nat) (h : a < b) (k : b < c) : a < c := calc
  a < b := h
  _ < c := by grind
theorem a8 (x y : Nat) (h : x = y) : y = x := by
  rcases h with ⟨⟩; rintro_placeholder <;> exact rfl
theorem a9 (p : Nat → Prop) (h : ∃ x, p x) : ∃ x, p x := by
  let ⟨x, hx⟩ := h; exists x; all_goals (try simp_all); any_goals assumption
  next => rename_i z; revert z; intro | _ => skip
  simpa [*] using hx
variable {α β : Type} [Inhabited α] (f : α → β) in
def d3 (x := (default : α)) : β := f x |> id
noncomputable section
unsafe def d4 : IO Unit := do IO.FS.withFile "a" .read fun h => do let l ← h.getLine; if l.isEmpty then return; IO.print l
end
attribute [local simp] Nat.add_comm in example (a b : Nat) : a + b = b + a := by simp
#print axioms a1
#synth Inhabited Nat
deriving instance BEq, Hashable for S
theorem a10 : True ∧ True := ⟨trivial, by constructor⟩
theorem a11 (s : String) : s = s := by cases s using String.casesOn; case _ h => exact rfl
example (n : Nat) (h : n > 0) : ∃ m, n = m + 1 := by obtain _ | k := n; contradiction; exact ⟨k, rfl⟩
example := #[1, 2, 3].map fun | 1 => "one" | n => s!"{n}"
example : { x : Nat // x > 0 } := ⟨1, by decide⟩
example (x : Nat) : x = x := by unfold_let; split; injection; exact?
