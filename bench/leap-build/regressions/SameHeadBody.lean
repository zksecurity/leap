set_option maxHeartbeats 20000

namespace SameHeadBody

opaque fork : Nat → Nat → Nat
opaque left : Nat → Nat
opaque right : Nat → Nat

structure Body where
  Frame : Type
  entry : Frame
  next : Nat → Frame → Nat

def delay (x : Nat) := Nat.rec (motive := fun _ => Nat) x (fun _ y => y) 1150
def slow (x : Nat) := delay (delay x)
def leaf (f : Nat → Nat) : Body := ⟨Nat, 0, fun x _ => f x⟩
def split (b : Body) : Body :=
  ⟨b.Frame, b.entry, fun x s => fork (b.next (left x) s) (b.next (right x) s)⟩
def tree (b : Body) :=
  split (split (split (split (split (split (split (split (split (split (split (split (split b))))))))))))
def Body.eval (b : Body) (s : b.Frame) (x : Nat) := b.next x s
def RecoversOn (core : Nat → Nat) : Prop := ∀ q, core q = 0
abbrev Recovers (core : Nat → Nat) := RecoversOn core

theorem checkBody :
    Recovers ((tree (leaf slow)).eval (tree (leaf slow)).entry) =
    Recovers ((tree (leaf (fun x => x))).eval (tree (leaf (fun x => x))).entry) :=
  Eq.refl (Recovers ((tree (leaf slow)).eval (tree (leaf slow)).entry))

end SameHeadBody
