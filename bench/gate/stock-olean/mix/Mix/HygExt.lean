import Mix.A

/-! Refused: its compiled code calls `Mix.A`'s `hygAdd._@.Mix.A.…._hyg.N`, an auxiliary definition that is stock's but
`@[extern]`, whose compiled code its value does not give. -/

def useHygExt (n : Nat) : Nat := hygSucc n
