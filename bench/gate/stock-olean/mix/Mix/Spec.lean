import Mix.A

/-! Refused: specialising `List.mapM.loop` as `Mix.A` did, its compiled code calls `Mix.A`'s specialisation
(`List.mapM.loop._at_.wrapAll.spec_0`), which leap's compiler made, and may have named apart. -/

def mapSome (xs : List Nat) : Option (List Nat) := xs.mapM some
