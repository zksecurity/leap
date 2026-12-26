import Lean.Data.SMap
import Dep.Proof

def Dep.answer : Nat := 41

@[export dep_lookup]
def Dep.lookup (m : Lean.SMap Nat Nat) (k : Nat) : Nat :=
  (m.find? k).getD 0
