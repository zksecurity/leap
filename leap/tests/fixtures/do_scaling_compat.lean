-- Native `expandDoFor` (`core_macros.rs`), batched `do_let_arrow` binds (`do_elab`), and
-- unresolvable delayed-pending caching (`inst.rs`) match stock Lean on all forms and edge cases.

def getNat : StateM Nat Nat := get

def addNat (x : Nat) : StateM Nat Nat := pure (x + 1)

-- 1. `expandDoFor`: target form, proof binder, hole, pattern, multi-collection, and errors.

def forTarget (xs : List Nat) : StateM Nat Nat := do
  let mut acc := 0
  for x in xs do
    acc := acc + x
  pure acc

def forProof (xs : List Nat) : StateM Nat Nat := do
  let mut acc := 0
  for h : x in xs do
    have _ : x ∈ xs := h
    acc := acc + x
  pure acc

def forHole (xs : List Nat) : StateM Nat Nat := do
  let mut count := 0
  for _ in xs do
    count := count + 1
  pure count

def forPattern (xs : List (Nat × Nat)) : StateM Nat Nat := do
  let mut acc := 0
  for (a, b) in xs do
    acc := acc + a + b
  pure acc

def forMulti (xs ys : List Nat) : StateM Nat Nat := do
  let mut acc := 0
  for x in xs, y in ys do
    acc := acc + x * y
  pure acc

def forMultiPattern (xs : List (Nat × Nat)) (ys : List Nat) : StateM Nat Nat := do
  let mut acc := 0
  for (a, b) in xs, y in ys do
    acc := acc + a + b + y
  pure acc

def forNestedControl (xs : List Nat) : StateM Nat Nat := do
  let mut acc := 0
  for x in xs do
    if x = 0 then continue
    if x = 1 then break
    if acc > 10 then return acc
    for y in xs do
      if y = 2 then continue
      acc := acc + x + y
  pure acc

/-- error: The proof annotation here has not been implemented yet. -/
#guard_msgs in
def forMultiProofErr (xs ys : List Nat) : StateM Nat Nat := do
  let mut acc := 0
  for x in xs, _h : y in ys do
    acc := acc + x + y
  pure acc

/-- error: The `invariant` clause takes a `for` loop over a single collection. -/
#guard_msgs in
def forMultiInvariantErr (xs ys : List Nat) : StateM Nat Nat := do
  let mut acc := 0
  for x in xs, y in ys invariant _ _ _ => True do
    acc := acc + x + y
  pure acc

-- 2. Batched `do_let_arrow` binds: lifted actions, sequential binds, mut binds, pure contractions,
--    dependent bind arguments, postponed binds, and macro-expanded binds.

def flatLiftedActions : StateM Nat Nat := do
  let r := (← getNat) + (← getNat) + (← getNat) + (← getNat) + (← getNat)
  pure r

def seqDependentBinds : StateM Nat Nat := do
  let a ← getNat
  let b : Nat ← addNat a
  let mut c ← addNat (a + b)
  c := c + a + b
  let d ← addNat c
  pure d

def bindEndsWithPureContract : StateM Nat Nat := do
  let a ← getNat
  let b ← addNat a
  pure b

def bindMiddlePureUnit : StateM Nat Nat := do
  let a ← getNat
  let _u ← (pure () : StateM Nat Unit)
  let b ← addNat a
  pure (a + b)

def bindWithPostponed : StateM Nat (Nat × Nat) := do
  let a ← getNat
  let p ← pure ⟨a, a + 1⟩
  let _q : Nat × Nat := p
  let b ← addNat p.1
  pure (b, p.2)

syntax "my_bind " ident " := " term : doElem
macro_rules
  | `(doElem| my_bind $x:ident := $e:term) => `(doElem| let $x:ident ← addNat $e)

def bindWithMacroInBatch : StateM Nat Nat := do
  let a ← getNat
  my_bind b := a
  let c ← addNat b
  pure (a + b + c)
