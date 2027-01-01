module

public import CompPoly.Bivariate.Bytes

@[expose] public section

/-! Each kind of declaration that asks for an imported function's induction principle. A principle asked for by a
theorem's proof alone has its record in this module, but not the principle of the unary helper it comes from. -/

theorem theorem_asks : True := by
  have := @byTheorem.induct
  have := @byTheorem.induct_unfolding
  trivial

def defAsks : Nat := by
  have := @byDef.induct
  have := @byDef.induct_unfolding
  exact 1

theorem theorem_asks_first : True := by
  have := @byTheoremThenDef.induct
  trivial
def defAsksSecond : Nat := by
  have := @byTheoremThenDef.induct
  exact 1

def defAsksFirst : Nat := by
  have := @byDefThenTheorem.induct
  exact 1
theorem theorem_asks_second : True := by
  have := @byDefThenTheorem.induct
  trivial

example : True := by
  have := @byExample.induct
  trivial

instance instanceAsks : Inhabited (Fin 1) := ⟨by
  have := @byInstance.induct
  exact 0⟩

theorem fun_induction_asks (n acc : Nat) : byFunInduction n acc = n + acc := by
  fun_induction byFunInduction n acc <;> omega

set_option Elab.async false in
theorem sync_theorem_asks : True := by
  have := @bySyncTheorem.induct
  trivial

theorem mutual_theorem_asks : True := by
  have := @evenT.induct
  have := @oneT.induct
  trivial
def mutualDefAsks : Nat := by
  have := @evenD.mutual_induct
  have := @oneD.induct_unfolding
  exact 1

theorem theorem_asks_before_again : True := by
  have := @byTheoremThenAgain.induct
  trivial
def defAsksAgain : Nat := by
  first
  | have := @byTheoremThenAgain.induct
    fail
  | have := @byTheoremThenAgain.induct
    exact 1

theorem theorem_asks_before_failure : True := by
  have := @byTheoremThenFailure.induct
  trivial
def defAsksInVain : Nat := by
  first
  | have := @byTheoremThenFailure.induct
    fail
  | exact 1
