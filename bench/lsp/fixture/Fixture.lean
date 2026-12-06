import Fixture.Dep

def fixtureBase : Nat := 1

def fixtureNext (n : Nat) : Nat := n + fixtureBase

theorem fixtureNext_pos (n : Nat) : 0 < fixtureNext n := by
  simp [fixtureNext, fixtureBase]

example (unused : Nat) : fixtureNext 0 = 1 := rfl

theorem fixtureDep_eq : fixtureDep = 1 := rfl
