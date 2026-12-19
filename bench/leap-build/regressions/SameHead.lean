set_option maxHeartbeats 20000

opaque fork : Nat → Nat → Nat
opaque l : Nat → Nat
opaque r : Nat → Nat
def delay (x : Nat) := Nat.rec (motive := fun _ => Nat) x (fun _ y => y) 1150
def slow (x : Nat) := delay (delay x)
def split (f : Nat → Nat) (x : Nat) := fork (f (l x)) (f (r x))
def tree (f : Nat → Nat) := split (split (split (split (split (split (split (split (split (split (split (split (split f))))))))))))
theorem checkTree : tree slow 0 = tree (fun x => x) 0 := Eq.refl (tree slow 0)
