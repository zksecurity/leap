/- Lean 4.38 distinguishes nested families by binder name and binder info.
   The second auxiliary recursor is observable even when the binder is unused. -/
inductive W₂ where
  | a : List ((_x : Nat) → W₂) → W₂
  | c : List ({_y : Nat} → W₂) → W₂

inductive Names where
  | a : List ((_x : Nat) → Names) → Names
  | c : List ((_y : Nat) → Names) → Names

inductive Flags where
  | a : List ((_x : Nat) → Flags) → Flags
  | c : List ({_x : Nat} → Flags) → Flags

inductive Same where
  | a : List ((_x : Nat) → Same) → Same
  | c : List ((_x : Nat) → Same) → Same

example (x : W₂) : True :=
  @W₂.rec (fun _ => True) (fun _ => True) (fun _ => True)
    (fun _ ih => ih) (fun _ ih => ih)
    True.intro (fun _ _ _ ih => ih)
    True.intro (fun _ _ _ ih => ih) x
