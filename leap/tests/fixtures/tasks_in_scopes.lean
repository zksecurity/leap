import Aeneas

theorem one : True := by unlogged 30; trivial
theorem two : True := by unlogged 100; logged 40; trivial
theorem three : True := by logged 10; trivial
example : True := by unlogged 20; logged 5; trivial
def four : Nat := by unlogged 90; exact 4
theorem five : four = 4 := by logged 70; unlogged 10; rfl
theorem six : four + 1 = 5 := by unlogged 50; unlogged 55; simp [four]

example (x y : Nat) (_u : x = y) : True := by later 80; trivial
example (z : Nat) : z = z := by later 40; later 5; rfl
def now (x : Nat) : Nat := by later 0; exact x
def afterwards (x : Nat) : Nat := by later 40; exact x
instance (x : Nat) : Inhabited (Fin (x + 1)) := by later 40; exact ⟨0⟩
mutual
theorem t1 (x : Nat) : x = x := by later 40; rfl
theorem t2 (y : Nat) : y = y := by later 20; rfl
end
def inWhere (x : Nat) : Nat := go x
where go (z : Nat) : Nat := by later 30; exact z
structure S where
  a : Nat
  b : Fin (a + 1) := by later 30; exact 0
set_option Elab.async false in
theorem inOrder (_x : Nat) : True := by later 40; trivial
variable (n : Nat)
def f : n = n → Nat := fun _ => by later 20; exact n
example : n + 1 = 1 + n := by later 20; omega

run_cmd do
  IO.sleep 300
  Lean.logInfo ("\n".intercalate ((← results.get).qsort (· < ·)).toList)
