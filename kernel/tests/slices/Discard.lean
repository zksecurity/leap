import Init.Data.Rat

structure Pricing where
  bound : Rat
  unused : Rat
  scale : Rat

def first : Pricing := ⟨37/101, 81912347/31237591, 1234567890123/987654321⟩
def second : Pricing := ⟨37/101, 7239/2011, 1234567890123/987654321⟩

def Payable (p : Pricing) (fee : Nat → Rat) : Prop :=
  ∀ x, fee x < p.bound → ∀ y, x < y → fee y ≤ p.scale * fee x ^ 3

def changed : Pricing := ⟨37/101, 7239/2011, 1⟩

theorem convert (f : Nat → Rat) (h : Payable first f) : Payable second f := h

def selectScale (p : Pricing) := p.scale
abbrev shortScale (p : Pricing) := p.scale
def byMatch (p : Pricing) := match p with | ⟨_, _, b⟩ => b
def byBranch (b : Bool) (x y : Rat) := if b then x else y
def dueField (p : Pricing) (fee : Nat → Rat) : Prop :=
  ∀ x, fee x < (37/101 : Rat) → ∀ y, x < y → fee y ≤ (p.scale) * fee x ^ 3
theorem testField (f : Nat → Rat) (h : dueField first f) : dueField second f := h

def dueRegular (p : Pricing) (fee : Nat → Rat) : Prop :=
  ∀ x, fee x < (37/101 : Rat) → ∀ y, x < y → fee y ≤ (selectScale p) * fee x ^ 3
theorem testRegular (f : Nat → Rat) (h : dueRegular first f) : dueRegular second f := h

def dueAbbrev (p : Pricing) (fee : Nat → Rat) : Prop :=
  ∀ x, fee x < (37/101 : Rat) → ∀ y, x < y → fee y ≤ (shortScale p) * fee x ^ 3
theorem testAbbrev (f : Nat → Rat) (h : dueAbbrev first f) : dueAbbrev second f := h

def dueMatch (p : Pricing) (fee : Nat → Rat) : Prop :=
  ∀ x, fee x < (37/101 : Rat) → ∀ y, x < y → fee y ≤ (byMatch p) * fee x ^ 3
theorem testMatch (f : Nat → Rat) (h : dueMatch first f) : dueMatch second f := h

def dueBranch (p : Pricing) (fee : Nat → Rat) : Prop :=
  ∀ x, fee x < (37/101 : Rat) → ∀ y, x < y → fee y ≤ (byBranch true (1234567890123/987654321) p.unused) * fee x ^ 3
theorem testBranch (f : Nat → Rat) (h : dueBranch first f) : dueBranch second f := h

def dueLiteral (_p : Pricing) (fee : Nat → Rat) : Prop :=
  ∀ x, fee x < (37/101 : Rat) → ∀ y, x < y → fee y ≤ ((1234567890123/987654321 : Rat)) * fee x ^ 3
theorem testLiteral (f : Nat → Rat) (h : dueLiteral first f) : dueLiteral second f := h

set_option maxRecDepth 10000

def count : Nat → Nat
  | 0 => 0
  | n+1 => count n

structure Data where
  kept : Rat
  extra : Nat

def a : Data := ⟨1234567890123/987654321, count 4096⟩
def b : Data := ⟨1234567890123/987654321, 1⟩
def choose (d : Data) := d.kept
def obligation (d : Data) (f : Nat → Rat) : Prop :=
  ∀ x y, x < y → f y ≤ choose d * f x ^ 3
theorem stress (f : Nat → Rat) (h : obligation a f) : obligation b f := h
theorem reverseStress (f : Nat → Rat) (h : obligation b f) : obligation a f := h

def otherZero : Nat := 0
abbrev costly (n : Nat) := count (4096 + n)
theorem converse : costly otherZero = costly 0 := rfl
abbrev onlyType (α : Type) (x : α) := x
theorem typeArgument : onlyType (id Nat) Nat.zero = onlyType Nat 0 := rfl
abbrev onlyProof (h : True) : True := h
theorem proofArgument (h : True) : onlyProof h = onlyProof True.intro := rfl

def consumeRegular (r : Rat) : Prop := ∀ n : Rat, n ≤ (r * n ^ 3)
theorem regularBoth (h : consumeRegular (choose a)) : consumeRegular (choose b) := h
theorem regularBack (h : consumeRegular (choose b)) : consumeRegular (choose a) := h

inductive ProbeBox where
  | mk (fee : Nat → Rat) (h : Payable first fee) (p : @Eq (Payable second fee) h h) : ProbeBox
