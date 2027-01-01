module

@[expose] public section

/-! Functions by well-founded recursion whose induction principles another module asks for. -/

def byTheorem (n acc : Nat) : Nat := if n = 0 then acc else byTheorem (n - 1) (acc + 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

def byDef (n acc : Nat) : Nat := if n = 0 then acc else byDef (n - 1) (acc + 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

def byTheoremThenDef (n acc : Nat) : Nat := if n = 0 then acc else byTheoremThenDef (n - 1) (acc + 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

def byDefThenTheorem (n acc : Nat) : Nat := if n = 0 then acc else byDefThenTheorem (n - 1) (acc + 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

def byExample (n acc : Nat) : Nat := if n = 0 then acc else byExample (n - 1) (acc + 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

def byInstance (n acc : Nat) : Nat := if n = 0 then acc else byInstance (n - 1) (acc + 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

def byFunInduction (n acc : Nat) : Nat := if n = 0 then acc else byFunInduction (n - 1) (acc + 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

def bySyncTheorem (n acc : Nat) : Nat := if n = 0 then acc else bySyncTheorem (n - 1) (acc + 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

def byTheoremThenAgain (n acc : Nat) : Nat := if n = 0 then acc else byTheoremThenAgain (n - 1) (acc + 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

def byTheoremThenFailure (n acc : Nat) : Nat := if n = 0 then acc else byTheoremThenFailure (n - 1) (acc + 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

mutual
def evenT (n k : Nat) : Bool := if n = 0 then true else oddT (n - 1) k
termination_by n
decreasing_by all_goals (simp_wf; omega)
def oddT (n k : Nat) : Bool := if n = 0 then false else evenT (n - 1) k
termination_by n
decreasing_by all_goals (simp_wf; omega)
end

def oneT (n : Nat) : Nat := if n = 0 then 0 else oneT (n - 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

mutual
def evenD (n k : Nat) : Bool := if n = 0 then true else oddD (n - 1) k
termination_by n
decreasing_by all_goals (simp_wf; omega)
def oddD (n k : Nat) : Bool := if n = 0 then false else evenD (n - 1) k
termination_by n
decreasing_by all_goals (simp_wf; omega)
end

def oneD (n : Nat) : Nat := if n = 0 then 0 else oneD (n - 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

namespace Local

def byTheorem (n acc : Nat) : Nat := if n = 0 then acc else byTheorem (n - 1) (acc + 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

def byDef (n acc : Nat) : Nat := if n = 0 then acc else byDef (n - 1) (acc + 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

def byTheoremThenDef (n acc : Nat) : Nat := if n = 0 then acc else byTheoremThenDef (n - 1) (acc + 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

def byDefThenTheorem (n acc : Nat) : Nat := if n = 0 then acc else byDefThenTheorem (n - 1) (acc + 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

def byExample (n acc : Nat) : Nat := if n = 0 then acc else byExample (n - 1) (acc + 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

def byInstance (n acc : Nat) : Nat := if n = 0 then acc else byInstance (n - 1) (acc + 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

def byFunInduction (n acc : Nat) : Nat := if n = 0 then acc else byFunInduction (n - 1) (acc + 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

def bySyncTheorem (n acc : Nat) : Nat := if n = 0 then acc else bySyncTheorem (n - 1) (acc + 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

def byTheoremThenAgain (n acc : Nat) : Nat := if n = 0 then acc else byTheoremThenAgain (n - 1) (acc + 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

def byTheoremThenFailure (n acc : Nat) : Nat := if n = 0 then acc else byTheoremThenFailure (n - 1) (acc + 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

mutual
def evenT (n k : Nat) : Bool := if n = 0 then true else oddT (n - 1) k
termination_by n
decreasing_by all_goals (simp_wf; omega)
def oddT (n k : Nat) : Bool := if n = 0 then false else evenT (n - 1) k
termination_by n
decreasing_by all_goals (simp_wf; omega)
end

def oneT (n : Nat) : Nat := if n = 0 then 0 else oneT (n - 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

mutual
def evenD (n k : Nat) : Bool := if n = 0 then true else oddD (n - 1) k
termination_by n
decreasing_by all_goals (simp_wf; omega)
def oddD (n k : Nat) : Bool := if n = 0 then false else evenD (n - 1) k
termination_by n
decreasing_by all_goals (simp_wf; omega)
end

def oneD (n : Nat) : Nat := if n = 0 then 0 else oneD (n - 1)
termination_by n
decreasing_by all_goals (simp_wf; omega)

end Local

theorem Local.theorem_asks : True := by
  have := @Local.byTheorem.induct
  have := @Local.byTheorem.induct_unfolding
  trivial

def Local.defAsks : Nat := by
  have := @Local.byDef.induct
  have := @Local.byDef.induct_unfolding
  exact 1

theorem Local.theorem_asks_first : True := by
  have := @Local.byTheoremThenDef.induct
  trivial
def Local.defAsksSecond : Nat := by
  have := @Local.byTheoremThenDef.induct
  exact 1

def Local.defAsksFirst : Nat := by
  have := @Local.byDefThenTheorem.induct
  exact 1
theorem Local.theorem_asks_second : True := by
  have := @Local.byDefThenTheorem.induct
  trivial

example : True := by
  have := @Local.byExample.induct
  trivial

instance Local.instanceAsks : Inhabited (Fin 1) := ⟨by
  have := @Local.byInstance.induct
  exact 0⟩

theorem Local.fun_induction_asks (n acc : Nat) : Local.byFunInduction n acc = n + acc := by
  fun_induction Local.byFunInduction n acc <;> omega

set_option Elab.async false in
theorem Local.sync_theorem_asks : True := by
  have := @Local.bySyncTheorem.induct
  trivial

theorem Local.mutual_theorem_asks : True := by
  have := @Local.evenT.induct
  have := @Local.oneT.induct
  trivial
def Local.mutualDefAsks : Nat := by
  have := @Local.evenD.mutual_induct
  have := @Local.oneD.induct_unfolding
  exact 1

theorem Local.theorem_asks_before_again : True := by
  have := @Local.byTheoremThenAgain.induct
  trivial
def Local.defAsksAgain : Nat := by
  first
  | have := @Local.byTheoremThenAgain.induct
    fail
  | have := @Local.byTheoremThenAgain.induct
    exact 1

theorem Local.theorem_asks_before_failure : True := by
  have := @Local.byTheoremThenFailure.induct
  trivial
def Local.defAsksInVain : Nat := by
  first
  | have := @Local.byTheoremThenFailure.induct
    fail
  | exact 1
