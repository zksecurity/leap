/-! Literals of 2^64 and more in patterns, `cases` and `injection`, and offsets whose sum passes 2^64 (#1636). -/

def nat : Nat → Nat
  | 18446744073709551616 => 1
  | _ => 0

def natSucc : Nat → Nat
  | 0 => 1
  | 18446744073709551616 => 2
  | n + 1 => n

def natTwo : Nat → Nat → Nat
  | 18446744073709551616, 0 => 1
  | n, 1 => n
  | _, _ => 7

def int : Int → Nat
  | 18446744073709551616 => 1
  | -18446744073709551617 => 2
  | _ => 0

def fin : Fin 18446744073709551618 → Nat
  | 18446744073709551616 => 1
  | 3 => 2
  | _ => 0

def bits : BitVec 70 → Nat
  | 18446744073709551616#70 => 1
  | 3#70 => 2
  | _ => 0

def bitsFin : BitVec 70 → Nat
  | 18446744073709551616#70 => 1
  | .ofFin x => x.val

def char : Char → Bool
  | Char.ofNat 18446744073709551616 => true
  | _ => false

def equal : (n : Nat) → n = 18446744073709551616 → Nat
  | _, rfl => 3

theorem nat_big : nat 18446744073709551616 = 1 := rfl
theorem nat_other (n : Nat) (h : n ≠ 18446744073709551616) : nat n = 0 := by simp [nat, h]
theorem natSucc_big : natSucc 18446744073709551616 = 2 := by simp [natSucc]
theorem natTwo_one (n : Nat) : natTwo n 1 = n := by simp [natTwo]
theorem int_big : int 18446744073709551616 = 1 := by simp [int]
theorem int_neg : int (-18446744073709551617) = 2 := by simp [int]
theorem fin_big : fin 18446744073709551616 = 1 := by simp [fin]
theorem bits_big : bits 18446744073709551616#70 = 1 := by simp [bits]
theorem bitsFin_big : bitsFin 18446744073709551616#70 = 1 := by simp [bitsFin]
theorem bitsFin_zero : bitsFin 0 = 0 := by simp [bitsFin]
theorem char_zero : char (Char.ofNat 0) = true := by simp [char]
theorem nat_split (n : Nat) : nat n = 0 ∨ nat n = 1 := by unfold nat; split <;> simp

theorem zero (h : 18446744073709551616 = 0) : False := by cases h
theorem next (h : 18446744073709551616 = 18446744073709551617) : False := by cases h
theorem contradicts (h : (18446744073709551616 : Nat) = 0) : False := by contradiction

/-- The sum of the offsets is 2^64 + 4, not 4. -/
theorem sum (x : Nat) : (match x + 18446744073709551615 + 5 with | 4 => 1 | _ => 0) = 0 := by split <;> simp_all

theorem rewritten (g : Nat → Nat) (w : ∀ n, g (n + 18446744073709551616) = 0) : g 18446744073709551618 = 0 := by rw [w]
theorem succ_key (g : Nat → Nat) (w : g (Nat.succ 18446744073709551615) = 0) : g 18446744073709551616 = 0 := by simp [w]

abbrev custom (n : Nat) : OfNat Nat n := ⟨n⟩
theorem custom_key (g : Nat → Nat) (w : g (Nat.succ (@OfNat.ofNat Nat 18446744073709551615 (custom 18446744073709551615))) = 0) :
    g 18446744073709551616 = 0 := by simp [w]

section
local instance (priority := high) : HAdd Nat Nat Nat := ⟨fun a _ => a⟩
/-- Not the addition of `Nat`, so no offset. -/
theorem other_add (x : Nat) (_h : x + 18446744073709551616 = 0) : True := by
  fail_if_success injection _h
  trivial
theorem other_add_small (x : Nat) (_h : x + 5 = 0) : True := by
  fail_if_success injection _h
  trivial
end
