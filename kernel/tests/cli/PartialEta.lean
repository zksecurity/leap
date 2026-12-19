/- `T.mk (x True.intro).val =?= x` at `x : True → T` (Lean 4.37's `tests/elab/12520_1.lean`): the constructor misses
its proof field, so only Lean 4.37's structure eta for an under-applied constructor decides the conversion. -/
structure T where
  val : Nat
  proof : True

theorem etaConv (x : True → T) : T.mk (x True.intro).val = x := rfl
