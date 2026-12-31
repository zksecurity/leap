/-! Numbers of 2^64 and more, added to a term (#1636): unification and `cases` see the whole number, as with a small one. -/

opaque f : Nat → Nat

theorem smaller (h : f 1 + 18446744073709551616 ≤ f 2) : 5 ≤ f 2 := by omega
theorem fits (h : f 1 + 18446744073709551615 ≤ f 2) : 5 ≤ f 2 := by omega
theorem difference (x : Nat) : x + 112132122035555534515971084 = x + 112132122035555534515971080 + 4 := rfl
theorem value : ∃ x, x + 112132122035555534515971080 = 112132122035555534515971084 := ⟨_, rfl⟩
theorem succ (x : Nat) : Nat.succ (x + 18446744073709551615) = x + 18446744073709551616 := rfl

theorem solved (P : Nat → Prop) (x : Nat) (p : P 3) (h : x + 18446744073709551616 = 18446744073709551619) : P x := by
  cases h
  exact p

theorem matched : (x : Nat) → x + 18446744073709551616 = 18446744073709551619 → x = 3
  | _, rfl => rfl

theorem none_found (h : f 1 + 18446744073709551616 ≤ f 2) : True := by
  fail_if_success
    have : 5 ≤ f 2 := by assumption
  trivial

theorem unequal (x : Nat) : True := by
  fail_if_success
    have : x + 18446744073709551616 = x + 18446744073709551617 := rfl
  trivial
