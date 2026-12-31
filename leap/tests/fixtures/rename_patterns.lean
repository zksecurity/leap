/-! `rename` with patterns whose instances can only be found once a hypothesis gives their types. -/

theorem ofLt (a b : Nat) (h : a < b) : a < b := by
  rename (_ < _) => h'
  exact h'

theorem lastOfTwo (a b : Nat) (_h : a < b) (_g : a = b) : a < b ∧ a = b := by
  rename _ = _ => g'
  rename _ < _ => h'
  exact ⟨h', g'⟩

theorem ofVariable {α : Type} [LT α] (a b : α) (_h : a < b) : a < b := by
  rename (_ < _) => h'
  exact h'

theorem withNumeral (a b : Nat) (_h : a < b) (_u : a < a + 1) : a < a + 1 := by
  rename (_ < _ + 1) => u'
  exact u'

theorem ofPredicate (a b : Nat) (_h : a < b) (P : a < b → Prop) (_p : P _h) : P _h := by
  rename P _ => p'
  rename _ < _ => _k
  exact p'

theorem noneFound (a b : Nat) (h : a < b) : a < b := by
  fail_if_success rename (_ ∣ _) => h'
  first | rename (_ ≤ (_ : Int)) => h' | skip
  exact h

#print axioms ofLt
#print axioms withNumeral

def loopNat : Nat → Nat
  | 0 => 0
  | n + 1 => loopNat n + 1

/-! `decide +kernel` fails with the kernel's error, which can be caught, where the elaborator can't say more at `maxRecDepth`. -/

set_option maxRecDepth 40 in
theorem caught (h : loopNat 100 = 101) : loopNat 100 = 101 := by
  fail_if_success decide +kernel
  first | decide +kernel | exact h
