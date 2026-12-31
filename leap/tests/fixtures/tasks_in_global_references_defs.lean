module
public meta import Lean
public section
open Lean

/-- Tasks that commands leave for later ones. -/
meta initialize jobs : IO.Ref (Array (Task (Except Exception String))) ← IO.mkRef #[]
