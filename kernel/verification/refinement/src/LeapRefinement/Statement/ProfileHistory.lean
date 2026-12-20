module

/-! Profile assignments in return order. A dropped or consumed handle keeps its historical
assignment. The two maps are local to a process and use separate identifier spaces. -/

@[expose] public section

namespace Leap.Statement

/-- The profile effect of a returned call. Both mapped loaders create an input on success.
Only a successful freeze records a frozen handle. -/
inductive ProfileEvent (P : Type) where
  | create (iid : Nat) (profile : P)
  | freeze (iid fid : Nat)
  | thaw (fid iid : Nat)
  | unchanged

structure ProfileHistory (P : Type) where
  input : Nat → Option P
  frozen : Nat → Option P

def ProfileHistory.empty {P : Type} : ProfileHistory P :=
  ⟨fun _ => none, fun _ => none⟩

def ProfileHistory.step {P : Type} (h : ProfileHistory P) : ProfileEvent P → ProfileHistory P
  | .create i p => { h with input := fun j => if j = i then some p else h.input j }
  | .freeze i f => { h with frozen := fun g => if g = f then h.input i else h.frozen g }
  | .thaw f i => { h with input := fun j => if j = i then h.frozen f else h.input j }
  | .unchanged => h

/-- Interpret the returned events of one process, in order, including only the given prefix. -/
def ProfileHistory.atPrefix {P Event : Type} (effect : Event → ProfileEvent P)
    (tr : List Event) (n : Nat) : ProfileHistory P :=
  (tr.take n).foldl (fun h ev => h.step (effect ev)) .empty

end Leap.Statement
