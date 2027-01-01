/-! Overlapping patterns on families whose later parameters depend on earlier ones: the hypothesis that an earlier alternative doesn't match is
about the parameters of the later one. -/
inductive G (T : Type) (c : Nat) {n : Nat} (κ : Fin n → Bool) where | g (t : T)
def OK (l : List Nat) {T : Type} {c n : Nat} {κ : Fin n → Bool} (_φ : G T c κ) : Prop := match l with | [] => True | _ :: _ => False
def all (n : Nat) : Fin n → Bool := fun _ => true
inductive Q (T : Type) : (c n : Nat) → (Fin n → Bool) → (l : List Nat := []) → Type where
  | Rel : {c : Nat} → (n : Nat) → Q T c n (all n)
  | Hole : {c : Nat} → (n : Nat) → (κ : Fin n → Bool := all n) → Q T c n κ [n]
  | Sel : {c n : Nat} → {κ : Fin n → Bool} → {l : List Nat} → (φ : G T c κ) → Q T c n κ l → (hφ : OK l φ) → Q T c n κ l
  | Dedup : {c n : Nat} → Q T c n (all n) → Q T c n (all n)
def Q.chainFree : {c n : Nat} → {κ : Fin n → Bool} → {l : List Nat} → Q T c n κ l → Prop
  | _, _, _, _, .Rel _ => True
  | _, _, _, _, .Hole _ _ => True
  | _, _, _, _, .Sel _ (.Sel _ _ _) _ => False
  | _, _, _, _, .Sel _ q _ => q.chainFree
  | _, _, _, _, .Dedup q => q.chainFree
theorem Q.sel_rel (φ : G T c (all n)) (h : OK [] φ) : (Q.Sel φ (.Rel n) h).chainFree := by simp [Q.chainFree]
theorem Q.sel_dedup (φ : G T c (all n)) (h : OK [] φ) (q : Q T c n (all n)) (hq : q.chainFree) : (Q.Sel φ (.Dedup q) h).chainFree := by simp_all [Q.chainFree]
/-- info: @Q.chainFree.eq_4 : ∀ {T : Type} (x x_1 : Nat) (x_2 : Fin x_1 → Bool) (x_3 : List Nat) (φ : G T x x_2)
  (q : Q T x x_1 x_2 x_3) (hφ : OK x_3 φ),
  (∀ (φ : G T x x_2) (a : Q T x x_1 x_2 x_3) (hφ : OK x_3 φ), q = Q.Sel φ a hφ → False) →
    (Q.Sel φ q hφ).chainFree = q.chainFree -/
#guard_msgs in
#check @Q.chainFree.eq_4
/-- info: @Q.chainFree.match_1.eq_4 : ∀ {T : Type}
  (motive : (x x_1 : Nat) → (x_2 : Fin x_1 → Bool) → (x_3 : List Nat) → Q T x x_1 x_2 x_3 → Sort u_1) (c n : Nat)
  (x : Fin n → Bool) (x_1 : List Nat) (φ : G T c x) (q : Q T c n x x_1) (hφ : OK x_1 φ)
  (h_1 : (c n : Nat) → motive c n (all n) [] (Q.Rel n))
  (h_2 : (c head : Nat) → (x : Fin head → Bool) → motive c head x [head] (Q.Hole head x))
  (h_3 :
    (c n : Nat) →
      (x : Fin n → Bool) →
        (x_2 : List Nat) →
          (φ φ_1 : G T c x) →
            (a : Q T c n x x_2) →
              (hφ : OK x_2 φ_1) → (hφ_1 : OK x_2 φ) → motive c n x x_2 (Q.Sel φ (Q.Sel φ_1 a hφ) hφ_1))
  (h_4 :
    (c n : Nat) →
      (x : Fin n → Bool) →
        (x_2 : List Nat) → (φ : G T c x) → (q : Q T c n x x_2) → (hφ : OK x_2 φ) → motive c n x x_2 (Q.Sel φ q hφ))
  (h_5 : (c n : Nat) → (q : Q T c n (all n)) → motive c n (all n) [] q.Dedup),
  (∀ (φ : G T c x) (a : Q T c n x x_1) (hφ : OK x_1 φ), q = Q.Sel φ a hφ → False) →
    (match c, n, x, x_1, Q.Sel φ q hφ with
      | c, n, .(all n), .([]), Q.Rel .(n) => h_1 c n
      | c, head, x, .([head]), Q.Hole .(head) .(x) => h_2 c head x
      | c, n, x, x_3, Q.Sel φ (Q.Sel φ_1 a hφ) hφ_1 => h_3 c n x x_3 φ φ_1 a hφ hφ_1
      | c, n, x, x_3, Q.Sel φ q hφ => h_4 c n x x_3 φ q hφ
      | c, n, .(all n), .([]), q.Dedup => h_5 c n q) =
      h_4 c n x x_1 φ q hφ -/
#guard_msgs in
#check @Q.chainFree.match_1.eq_4
inductive P : (n : Nat) → (Fin n → Bool) → Type where
  | r (n) : P n (all n)
  | s {n : Nat} {κ : Fin n → Bool} (φ : G Nat 0 κ) : P n κ → P n κ
def P.cf : {n : Nat} → {κ : Fin n → Bool} → P n κ → Prop
  | _, _, .r _ => True
  | _, _, .s _ (.s _ _) => False
  | _, _, .s _ q => q.cf
/-- info: P.cf.eq_3 : ∀ (x : Nat) (x_1 : Fin x → Bool) (φ : G Nat 0 x_1) (q : P x x_1),
  (∀ (φ : G Nat 0 x_1) (a : P x x_1), q = P.s φ a → False) → (P.s φ q).cf = q.cf -/
#guard_msgs in
#check @P.cf.eq_3
theorem P.x (φ : G Nat 0 (all n)) : (P.s φ (.r n)).cf := by simp [P.cf]
theorem P.y (φ ψ : G Nat 0 (all n)) (q : P n (all n)) : ¬ (P.s φ (.s ψ q)).cf := by simp [P.cf]
/-- Three dependent parameters, two of them replaced. -/
inductive R : (n : Nat) → (κ : Fin n → Bool) → (v : (i : Fin n) → κ i = true → Nat) → Type where
  | a {n : Nat} {κ : Fin n → Bool} {v : (i : Fin n) → κ i = true → Nat} (i : Fin n) (h : κ i = true) : R n κ v
  | b {n : Nat} {κ : Fin n → Bool} {v : (i : Fin n) → κ i = true → Nat} (p q : R n κ v) : R n κ v
def R.f : {n : Nat} → {κ : Fin n → Bool} → {v : (i : Fin n) → κ i = true → Nat} → R n κ v → R n κ v → Nat
  | _, _, _, .b (.a _ _) _, .b _ (.b _ _) => 0
  | _, _, _, .b _ _, .b _ _ => 1
  | _, _, _, .a _ _, .b _ _ => 3
  | _, _, _, _, _ => 2
/-- info: R.f.eq_2 : ∀ (x : Nat) (x_1 : Fin x → Bool) (x_2 : (i : Fin x) → x_1 i = true → Nat) (p q p_1 q_1 : R x x_1 x_2),
  (∀ (i : Fin x) (h : x_1 i = true) (p_2 q : R x x_1 x_2), p = R.a i h → q_1 = p_2.b q → False) →
    (p.b q).f (p_1.b q_1) = 1 -/
#guard_msgs in
#check @R.f.eq_2
/-- info: R.f.eq_4 : ∀ (x : Nat) (x_1 : Fin x → Bool) (x_2 : (i : Fin x) → x_1 i = true → Nat) (x_3 x_4 : R x x_1 x_2),
  (∀ (i : Fin x) (h : x_1 i = true) (q p p_1 q_1 : R x x_1 x_2), x_3 = (R.a i h).b q → x_4 = p.b (p_1.b q_1) → False) →
    (∀ (p q p_1 q_1 : R x x_1 x_2), x_3 = p.b q → x_4 = p_1.b q_1 → False) →
      (∀ (i : Fin x) (h : x_1 i = true) (p q : R x x_1 x_2), x_3 = R.a i h → x_4 = p.b q → False) → x_3.f x_4 = 2 -/
#guard_msgs in
#check @R.f.eq_4

/-! An earlier alternative that a proof among the arguments excludes: the hypothesis about it is redundant. -/
def pick : (n m : Nat) → n ≠ m → Nat
 | 0, _, _ => 0
 | _, 0, _ => 1
 | _, _, _ => 2
theorem pick_second : ∀ (x : Nat) (h : x ≠ 0), pick x 0 h = 1 := @pick.eq_2
/-- info: pick.match_1.eq_1 : ∀ (motive : (x x_1 : Nat) → x ≠ x_1 → Sort u_1) (x : Nat) (x_1 : 0 ≠ x)
  (h_1 : (x : Nat) → (x_2 : 0 ≠ x) → motive 0 x x_2) (h_2 : (x : Nat) → (x_2 : x ≠ 0) → motive x 0 x_2)
  (h_3 : (x x_2 : Nat) → (x_3 : x ≠ x_2) → motive x x_2 x_3),
  (match 0, x, x_1 with
    | 0, x, x_2 => h_1 x x_2
    | x, 0, x_2 => h_2 x x_2
    | x, x_2, x_3 => h_3 x x_2 x_3) =
    h_1 x x_1 -/
#guard_msgs in
#check @pick.match_1.eq_1
/-- info: pick.match_1.eq_2 : ∀ (motive : (x x_1 : Nat) → x ≠ x_1 → Sort u_1) (x : Nat) (x_1 : x ≠ 0)
  (h_1 : (x : Nat) → (x_2 : 0 ≠ x) → motive 0 x x_2) (h_2 : (x : Nat) → (x_2 : x ≠ 0) → motive x 0 x_2)
  (h_3 : (x x_2 : Nat) → (x_3 : x ≠ x_2) → motive x x_2 x_3),
  (match x, 0, x_1 with
    | 0, x, x_2 => h_1 x x_2
    | x, 0, x_2 => h_2 x x_2
    | x, x_2, x_3 => h_3 x x_2 x_3) =
    h_2 x x_1 -/
#guard_msgs in
#check @pick.match_1.eq_2
/-- info: pick.match_1.eq_3 : ∀ (motive : (x x_1 : Nat) → x ≠ x_1 → Sort u_1) (x x_1 : Nat) (x_2 : x ≠ x_1)
  (h_1 : (x : Nat) → (x_3 : 0 ≠ x) → motive 0 x x_3) (h_2 : (x : Nat) → (x_3 : x ≠ 0) → motive x 0 x_3)
  (h_3 : (x x_3 : Nat) → (x_4 : x ≠ x_3) → motive x x_3 x_4),
  (∀ (x_3 : 0 ≠ x_1), x = 0 → x_2 ≍ x_3 → False) →
    (∀ (x_4 : x ≠ 0), x_1 = 0 → x_2 ≍ x_4 → False) →
      (match x, x_1, x_2 with
        | 0, x, x_5 => h_1 x x_5
        | x, 0, x_5 => h_2 x x_5
        | x, x_5, x_6 => h_3 x x_5 x_6) =
        h_3 x x_1 x_2 -/
#guard_msgs in
#check @pick.match_1.eq_3
/-- info: pick.match_1.splitter : (motive : (x x_1 : Nat) → x ≠ x_1 → Sort u_1) →
  (x x_1 : Nat) →
    (x_2 : x ≠ x_1) →
      ((x : Nat) → (x_3 : 0 ≠ x) → motive 0 x x_3) →
        ((x : Nat) → (x_3 : x ≠ 0) → motive x 0 x_3) →
          ((x x_3 : Nat) →
              (x_4 : x ≠ x_3) →
                (∀ (x_5 : 0 ≠ x_3), x = 0 → x_4 ≍ x_5 → False) →
                  (∀ (x_6 : x ≠ 0), x_3 = 0 → x_4 ≍ x_6 → False) → motive x x_3 x_4) →
            motive x x_1 x_2 -/
#guard_msgs in
#check @pick.match_1.splitter
/-- info: pick.eq_1 : ∀ (x : Nat) (x_1 : 0 ≠ x), pick 0 x x_1 = 0 -/
#guard_msgs in
#check @pick.eq_1
/-- info: pick.eq_2 : ∀ (x : Nat) (x_4 : x ≠ 0), pick x 0 x_4 = 1 -/
#guard_msgs in
#check @pick.eq_2
/-- info: pick.eq_3 : ∀ (x x_1 : Nat) (x_2 : x ≠ x_1),
  (∀ (x_3 : 0 ≠ x_1), x = 0 → x_2 ≍ x_3 → False) → (∀ (x_3 : x ≠ 0), x_1 = 0 → x_2 ≍ x_3 → False) → pick x x_1 x_2 = 2 -/
#guard_msgs in
#check @pick.eq_3
def pickLt : (n m : Nat) → n < m → Nat
 | 0, _, _ => 0
 | 1, _, _ => 1
 | _, 0, _ => 2
 | _, 1, _ => 3
 | _, _, _ => 4
/-- info: pickLt.match_1.eq_3 : ∀ (motive : (x x_1 : Nat) → x < x_1 → Sort u_1) (x : Nat) (x_1 : x < 0)
  (h_1 : (x : Nat) → (x_2 : 0 < x) → motive 0 x x_2) (h_2 : (x : Nat) → (x_2 : 1 < x) → motive 1 x x_2)
  (h_3 : (x : Nat) → (x_2 : x < 0) → motive x 0 x_2) (h_4 : (x : Nat) → (x_2 : x < 1) → motive x 1 x_2)
  (h_5 : (x x_2 : Nat) → (x_3 : x < x_2) → motive x x_2 x_3),
  (match x, 0, x_1 with
    | 0, x, x_2 => h_1 x x_2
    | 1, x, x_2 => h_2 x x_2
    | x, 0, x_2 => h_3 x x_2
    | x, 1, x_2 => h_4 x x_2
    | x, x_2, x_3 => h_5 x x_2 x_3) =
    h_3 x x_1 -/
#guard_msgs in
#check @pickLt.match_1.eq_3
/-- info: pickLt.match_1.eq_4 : ∀ (motive : (x x_1 : Nat) → x < x_1 → Sort u_1) (x : Nat) (x_1 : x < 1)
  (h_1 : (x : Nat) → (x_2 : 0 < x) → motive 0 x x_2) (h_2 : (x : Nat) → (x_2 : 1 < x) → motive 1 x x_2)
  (h_3 : (x : Nat) → (x_2 : x < 0) → motive x 0 x_2) (h_4 : (x : Nat) → (x_2 : x < 1) → motive x 1 x_2)
  (h_5 : (x x_2 : Nat) → (x_3 : x < x_2) → motive x x_2 x_3),
  (∀ (x_2 : 0 < 1), x = 0 → x_1 ≍ x_2 → False) →
    (match x, 1, x_1 with
      | 0, x, x_3 => h_1 x x_3
      | 1, x, x_3 => h_2 x x_3
      | x, 0, x_3 => h_3 x x_3
      | x, 1, x_3 => h_4 x x_3
      | x, x_3, x_4 => h_5 x x_3 x_4) =
      h_4 x x_1 -/
#guard_msgs in
#check @pickLt.match_1.eq_4
/-- info: pickLt.eq_4 : ∀ (x : Nat) (x_4 : x < 1), (∀ (x_1 : 0 < 1), x = 0 → x_4 ≍ x_1 → False) → pickLt x 1 x_4 = 3 -/
#guard_msgs in
#check @pickLt.eq_4
/-- info: pickLt.eq_5 : ∀ (x x_1 : Nat) (x_2 : x < x_1),
  (∀ (x_3 : 0 < x_1), x = 0 → x_2 ≍ x_3 → False) →
    (∀ (x_3 : 1 < x_1), x = 1 → x_2 ≍ x_3 → False) →
      (∀ (x_3 : x < 0), x_1 = 0 → x_2 ≍ x_3 → False) →
        (∀ (x_3 : x < 1), x_1 = 1 → x_2 ≍ x_3 → False) → pickLt x x_1 x_2 = 4 -/
#guard_msgs in
#check @pickLt.eq_5
def ends : (n : Nat) → (a b : Fin n) → a ≠ b → Nat
 | _, ⟨0, _⟩, _, _ => 0
 | _, _, ⟨0, _⟩, _ => 1
 | _, ⟨i + 1, _⟩, ⟨j + 1, _⟩, _ => i + j
/-- info: ends.match_1.eq_2 : ∀ (motive : (x : Nat) → (x_1 x_2 : Fin x) → x_1 ≠ x_2 → Sort u_1) (n : Nat) (x : Fin n)
  (isLt : 0 < n) (x_1 : x ≠ ⟨0, isLt⟩)
  (h_1 : (n : Nat) → (isLt : 0 < n) → (x : Fin n) → (x_2 : ⟨0, isLt⟩ ≠ x) → motive n ⟨0, isLt⟩ x x_2)
  (h_2 : (n : Nat) → (x : Fin n) → (isLt : 0 < n) → (x_2 : x ≠ ⟨0, isLt⟩) → motive n x ⟨0, isLt⟩ x_2)
  (h_3 :
    (n i : Nat) →
      (isLt : i + 1 < n) →
        (j : Nat) →
          (isLt_1 : j + 1 < n) → (x : ⟨i + 1, isLt⟩ ≠ ⟨j + 1, isLt_1⟩) → motive n ⟨i.succ, isLt⟩ ⟨j.succ, isLt_1⟩ x),
  (match n, x, ⟨0, isLt⟩, x_1 with
    | n, ⟨0, isLt⟩, x, x_2 => h_1 n isLt x x_2
    | n, x, ⟨0, isLt⟩, x_2 => h_2 n x isLt x_2
    | n, ⟨i.succ, isLt⟩, ⟨j.succ, isLt_1⟩, x => h_3 n i isLt j isLt_1 x) =
    h_2 n x isLt x_1 -/
#guard_msgs in
#check @ends.match_1.eq_2
/-- info: ends.match_1.eq_3 : ∀ (motive : (x : Nat) → (x_1 x_2 : Fin x) → x_1 ≠ x_2 → Sort u_1) (n i : Nat) (isLt : i + 1 < n)
  (j : Nat) (isLt_1 : j + 1 < n) (x : ⟨i + 1, isLt⟩ ≠ ⟨j + 1, isLt_1⟩)
  (h_1 : (n : Nat) → (isLt : 0 < n) → (x : Fin n) → (x_1 : ⟨0, isLt⟩ ≠ x) → motive n ⟨0, isLt⟩ x x_1)
  (h_2 : (n : Nat) → (x : Fin n) → (isLt : 0 < n) → (x_1 : x ≠ ⟨0, isLt⟩) → motive n x ⟨0, isLt⟩ x_1)
  (h_3 :
    (n i : Nat) →
      (isLt : i + 1 < n) →
        (j : Nat) →
          (isLt_2 : j + 1 < n) → (x : ⟨i + 1, isLt⟩ ≠ ⟨j + 1, isLt_2⟩) → motive n ⟨i.succ, isLt⟩ ⟨j.succ, isLt_2⟩ x),
  (match n, ⟨i.succ, isLt⟩, ⟨j.succ, isLt_1⟩, x with
    | n, ⟨0, isLt⟩, x, x_1 => h_1 n isLt x x_1
    | n, x, ⟨0, isLt⟩, x_1 => h_2 n x isLt x_1
    | n, ⟨i.succ, isLt⟩, ⟨j.succ, isLt_2⟩, x => h_3 n i isLt j isLt_2 x) =
    h_3 n i isLt j isLt_1 x -/
#guard_msgs in
#check @ends.match_1.eq_3
/-- info: ends.eq_2 : ∀ (x : Nat) (x_1 : Fin x) (isLt : 0 < x) (x_5 : x_1 ≠ ⟨0, isLt⟩), ends x x_1 ⟨0, isLt⟩ x_5 = 1 -/
#guard_msgs in
#check @ends.eq_2
def lists : (xs ys : List Nat) → xs ≠ ys → Nat
 | [], _, _ => 0
 | _, [], _ => 1
 | [_], [_], _ => 2
 | x :: _, y :: _, _ => x + y
/-- info: lists.match_1.eq_2 : ∀ (motive : (x x_1 : List Nat) → x ≠ x_1 → Sort u_1) (x : List Nat) (x_1 : x ≠ [])
  (h_1 : (x : List Nat) → (x_2 : [] ≠ x) → motive [] x x_2) (h_2 : (x : List Nat) → (x_2 : x ≠ []) → motive x [] x_2)
  (h_3 : (head head_1 : Nat) → (x : [head] ≠ [head_1]) → motive [head] [head_1] x)
  (h_4 :
    (x : Nat) →
      (tail : List Nat) →
        (y : Nat) → (tail_1 : List Nat) → (x_2 : x :: tail ≠ y :: tail_1) → motive (x :: tail) (y :: tail_1) x_2),
  (match x, [], x_1 with
    | [], x, x_2 => h_1 x x_2
    | x, [], x_2 => h_2 x x_2
    | [head], [head_1], x => h_3 head head_1 x
    | x :: tail, y :: tail_1, x_2 => h_4 x tail y tail_1 x_2) =
    h_2 x x_1 -/
#guard_msgs in
#check @lists.match_1.eq_2
/-- info: lists.match_1.eq_3 : ∀ (motive : (x x_1 : List Nat) → x ≠ x_1 → Sort u_1) (head head_1 : Nat) (x : [head] ≠ [head_1])
  (h_1 : (x : List Nat) → (x_1 : [] ≠ x) → motive [] x x_1) (h_2 : (x : List Nat) → (x_1 : x ≠ []) → motive x [] x_1)
  (h_3 : (head head_2 : Nat) → (x : [head] ≠ [head_2]) → motive [head] [head_2] x)
  (h_4 :
    (x : Nat) →
      (tail : List Nat) →
        (y : Nat) → (tail_1 : List Nat) → (x_1 : x :: tail ≠ y :: tail_1) → motive (x :: tail) (y :: tail_1) x_1),
  (match [head], [head_1], x with
    | [], x, x_1 => h_1 x x_1
    | x, [], x_1 => h_2 x x_1
    | [head], [head_2], x => h_3 head head_2 x
    | x :: tail, y :: tail_1, x_1 => h_4 x tail y tail_1 x_1) =
    h_3 head head_1 x -/
#guard_msgs in
#check @lists.match_1.eq_3
/-- info: lists.match_1.eq_4 : ∀ (motive : (x x_1 : List Nat) → x ≠ x_1 → Sort u_1) (x : Nat) (tail : List Nat) (y : Nat)
  (tail_1 : List Nat) (x_1 : x :: tail ≠ y :: tail_1) (h_1 : (x : List Nat) → (x_2 : [] ≠ x) → motive [] x x_2)
  (h_2 : (x : List Nat) → (x_2 : x ≠ []) → motive x [] x_2)
  (h_3 : (head head_1 : Nat) → (x : [head] ≠ [head_1]) → motive [head] [head_1] x)
  (h_4 :
    (x : Nat) →
      (tail : List Nat) →
        (y : Nat) → (tail_2 : List Nat) → (x_2 : x :: tail ≠ y :: tail_2) → motive (x :: tail) (y :: tail_2) x_2),
  (∀ (x_2 : [x] ≠ [y]), tail = [] → tail_1 = [] → x_1 ≍ x_2 → False) →
    (match x :: tail, y :: tail_1, x_1 with
      | [], x, x_3 => h_1 x x_3
      | x, [], x_3 => h_2 x x_3
      | [head], [head_1], x => h_3 head head_1 x
      | x :: tail, y :: tail_2, x_3 => h_4 x tail y tail_2 x_3) =
      h_4 x tail y tail_1 x_1 -/
#guard_msgs in
#check @lists.match_1.eq_4
/-- info: lists.eq_2 : ∀ (x : List Nat) (x_4 : x ≠ []), lists x [] x_4 = 1 -/
#guard_msgs in
#check @lists.eq_2
/-- info: lists.eq_4 : ∀ (x_3 : Nat) (tail : List Nat) (y : Nat) (tail_1 : List Nat) (x_4 : x_3 :: tail ≠ y :: tail_1),
  (∀ (x : [x_3] ≠ [y]), tail = [] → tail_1 = [] → x_4 ≍ x → False) → lists (x_3 :: tail) (y :: tail_1) x_4 = x_3 + y -/
#guard_msgs in
#check @lists.eq_4
