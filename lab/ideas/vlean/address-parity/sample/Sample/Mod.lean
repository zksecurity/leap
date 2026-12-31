module
/-! A `module` file: a body is exported only when it is marked `@[expose]`. -/
namespace Sample.Mod

public def closed (n : Nat) : Nat := n * n + 1
@[expose] public def opened (n : Nat) : Nat := n * n + 2
public def closedWithProof (a : Array Nat) (h : 1 < a.size) : Nat := a[0]'(by omega) + a[1]
@[expose] public def openedWithProof (a : Array Nat) (h : 1 < a.size) : Nat := a[0]'(by omega) + a[1]
def hiddenDef (n : Nat) : Nat := n + 40
public def usesHidden (n : Nat) : Nat := hiddenDef n
public def recursive : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * recursive n
public structure Conf where
  a : Nat
  b : Nat := a + 1
public instance : Inhabited Conf := ⟨{ a := 3 }⟩
public theorem closed_pos (n : Nat) : 0 < closed n := by unfold closed; omega
public theorem opened_eq (n : Nat) : opened n = n * n + 2 := rfl
public theorem usesHidden_eq (n : Nat) : usesHidden n = n + 40 := by unfold usesHidden hiddenDef; rfl
end Sample.Mod
