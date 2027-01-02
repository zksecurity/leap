module
public import CompPoly.Bivariate.Bytes
public section

/-! The constants of an environment that an earlier command went back from are replayed as the ones of the current environment are: checked and added again, with their code, their exported form and in the order they were added in. -/

#keep
theorem kept (n : Nat) : n + 0 = n := rfl
def matching : Nat → Nat | 0 => 1 | n + 1 => n
@[expose] def shown : Nat := matching 4
private theorem hiddenStep : shown = 3 := rfl
theorem usesHidden : shown = 3 := hiddenStep
axiom assumed : shown = 4
theorem usesAssumed : shown = 4 := assumed
end_keep

def between := 1

/-- info: 6 constants -/
#guard_msgs in
#replay
/-- info: 'usesHidden' does not depend on any axioms -/
#guard_msgs in
#print axioms usesHidden
/-- info: 'usesAssumed' depends on axioms: [assumed] -/
#guard_msgs in
#print axioms usesAssumed
/-- info: 7 -/
#guard_msgs in
#eval matching 8
theorem later : matching 4 + 0 = 3 := (kept _).trans usesHidden

#keep_async
theorem keptAsync (n : Nat) : n + 0 = n := rfl
def matchingAsync : Nat → Nat | 0 => 1 | n + 1 => n
end_keep

def between2 := 1

/-- info: 2 constants -/
#guard_msgs in
#replay
/-- info: 7 -/
#guard_msgs in
#eval matchingAsync 8

/-! A name another branch declared since is the one of the environment kept. -/
#keep
def twice : Nat := 5
end_keep
run_cmd
  let env ← Lean.getEnv
  Lean.Elab.Command.elabCommand (← `(def twice : String := "other"))
  Lean.setEnv env
/-- info: 1 constants -/
#guard_msgs in
#replay
/-- info: 5 -/
#guard_msgs in
#eval twice

/-! Constants that are there already are skipped on request. -/
#keep
@[expose] def present : Nat := 1
theorem ofPresent : present = 1 := rfl
end_keep
@[expose] def present : Nat := 1
/-- info: 2 constants -/
#guard_msgs in
#replay skip
/-- info: 'ofPresent' does not depend on any axioms -/
#guard_msgs in
#print axioms ofPresent

/-! An extension's `replay?` gets the states that the two environments had. -/
#item "a" 0
#keep
def withItem : Nat := 1
#no_item
end_keep
#item "b" 2
/-- info: 1 constants -/
#guard_msgs in
#replay
/-- info: Item.replayed (Item.pair "a" 0) (Item.empty) (Item.pair "b" 2) -/
#guard_msgs in
#show_item
#keep
def withPair : Nat := 1
#item "c" 3
end_keep
#item "d" 4
/-- info: 1 constants -/
#guard_msgs in
#replay
/-- info: Item.replayed (Item.replayed (Item.pair "a" 0) (Item.empty) (Item.pair "b" 2)) (Item.pair "c" 3) (Item.pair "d" 4) -/
#guard_msgs in
#show_item

/-! Also when all constants are skipped. -/
#item "e" 5
#keep
def skipped : Nat := 1
#no_item
end_keep
@[expose] def skipped : Nat := 1
#item "f" 6
/-- info: 1 constants -/
#guard_msgs in
#replay skip
/-- info: Item.replayed (Item.pair "e" 5) (Item.empty) (Item.pair "f" 6) -/
#guard_msgs in
#show_item

/-! Unsafe constants are replayed unchecked, an opaque one too. -/
#keep
unsafe opaque token : Nat := 7
unsafe def fromToken : Nat := token
def afterToken : Nat := 8
end_keep
def between3 := 1
/-- info: 3 constants -/
#guard_msgs in
#replay
/-- info: 8 -/
#guard_msgs in
#eval afterToken
