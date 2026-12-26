module

public import Aeneas
meta import Aeneas

public section

inductive MyTrue : Prop where
  | trivial
deriving MyTag

#guard MyTag.val MyTrue == 42
