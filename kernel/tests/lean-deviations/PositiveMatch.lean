def pick (n : Nat) (p : Prop) : Prop := match n with | 0 => p | _ + 1 => True → p
inductive D : Prop where
  | base : D
  | step : pick 1 D → D
