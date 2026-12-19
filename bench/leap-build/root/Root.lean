import Dep

def Root.value : Nat := Dep.answer + 1

#guard Dep.lookup (Lean.SMap.empty.insert 1 Dep.answer) 1 == 41
