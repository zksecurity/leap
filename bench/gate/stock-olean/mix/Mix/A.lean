/-! The import leap builds; the gate converts the other modules over it (the mixing rule). -/

@[noinline] def scale (k n : Nat) : Nat := k * n + 1

def ackA : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ackA m 1
  | m + 1, n + 1 => ackA m (ackA (m + 1) n)

/-- Polymorphic and recursive: compiled as `lenA._redArg`. -/
def lenA {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => lenA xs + 1

/-- Specialises `List.mapM.loop` at `some` in this module's compiled code (`List.mapM.loop._at_.wrapAll.spec_0`),
which an importer that specialises it the same way calls (the specialisation cache, `specCacheExt`). -/
def wrapAll (xs : List Nat) : Option (List Nat) := xs.mapM some

/-- A scalar parameter: its closure form is `bump._boxed`. -/
def bump (x : UInt8) : UInt8 := x + 1

@[specialize] def applyTwice {α : Type} (f : α → α) (x : α) : α := f (f x)

/-- Its proof is abstracted as `safe._proof_1`. -/
def safe : Fin 3 := ⟨2, by decide⟩
