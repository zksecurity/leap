-- Native `expandDoFor` (`core_macros.rs`) matches stock Lean on target form, proof binder,
-- hole, pattern, multi-collection, nested control flow, and error cases.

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
