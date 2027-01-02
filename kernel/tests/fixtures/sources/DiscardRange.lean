def countDown : Nat → Nat
  | 0 => 0
  | n + 1 => countDown n

def slowA := countDown 4096
def fastB : Nat := 1

def risk (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) n (fun _ _ => n) (Nat.pow 0 4294967296)

abbrev discardOuter (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun _ _ => n) 0

theorem checkDiscard : discardOuter (risk slowA) = discardOuter (risk fastB) := rfl

inductive Box where
  | mk (h : Fin (discardOuter (risk slowA))) (p : @Eq (Fin (discardOuter (risk fastB))) h h) : Box

abbrev discardTwo (a b : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun _ _ => Nat.add a b) 0
theorem queued : discardTwo (risk slowA) (Nat.pow 0 4294967296) = discardTwo (risk fastB) 1 := rfl
theorem firstWarm : discardTwo (discardOuter slowA) 1 = discardTwo (discardOuter fastB) 1 := rfl
theorem queuedEq : discardTwo (discardOuter slowA) (Nat.pow 0 4294967296) = discardTwo (discardOuter fastB) 1 := rfl
theorem seedWarm : discardOuter slowA = discardOuter fastB := rfl
theorem warmOnly : risk (discardOuter slowA) = risk (discardOuter fastB) := rfl
theorem combo : (discardTwo (discardOuter slowA) (Nat.pow 0 4294967296) = discardTwo (discardOuter fastB) 1) ∧ (risk (discardOuter slowA) = risk (discardOuter fastB)) := And.intro rfl rfl
theorem combo2 : (discardTwo (risk slowA) (Nat.pow 0 4294967296) = discardTwo (risk fastB) 1) ∧ (risk (discardOuter slowA) = risk (discardOuter fastB)) := And.intro rfl rfl
theorem seedAnd : True ∧ (discardOuter slowA = discardOuter fastB) := And.intro True.intro rfl

theorem checkBeats : discardTwo (countDown 4096) (countDown 8192) = discardTwo 1 2 := rfl

def shortA : Nat := 0

theorem shortDiscard : discardOuter (risk shortA) = discardOuter (risk fastB) := rfl

inductive ShortBox where
  | mk (h : Fin (discardOuter (risk shortA))) (p : @Eq (Fin (discardOuter (risk fastB))) h h) : ShortBox

noncomputable def shiftRisk (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) n (fun _ _ => n) (Nat.shiftLeft 1 4294967296)

theorem shortShift : discardOuter (shiftRisk shortA) = discardOuter (shiftRisk fastB) := rfl

def work := countDown 1024
def useWork (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) n (fun _ _ => n) work
set_option maxRecDepth 8192 in
theorem fresh : (useWork (discardOuter slowA) = useWork (discardOuter fastB)) ∧ (risk (useWork 1) = risk 1) := And.intro rfl rfl
set_option maxRecDepth 8192 in
inductive NestedFresh where
  | mk (h : Fin (useWork (discardOuter slowA))) (p : @Eq (Fin (useWork (discardOuter fastB))) h h)
       (g : Fin (risk (useWork 1))) (q : @Eq (Fin (risk 1)) g g) (children : List NestedFresh) : NestedFresh

set_option maxRecDepth 8192 in
inductive FreshBox where
  | mk (h : Fin (useWork (discardOuter slowA))) (p : @Eq (Fin (useWork (discardOuter fastB))) h h)
       (g : Fin (risk (useWork 1))) (q : @Eq (Fin (risk 1)) g g) : FreshBox

-- Resolve native power before the comparison which can skip unfolding work.
def leftTerm := (Nat.pow 0 1, useWork (discardOuter slowA), risk (useWork 1))
def rightTerm := (0, useWork (discardOuter fastB), risk 1)
