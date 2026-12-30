module
@[expose] public section
set_option linter.all false

/-! `exposed_def_failed_proof` for recursive definitions, whose bodies the recursion compilers keep: each is refused, and
the next command runs. -/

variable (unused : Nat)

def structuralRec (i : Nat) : { n : Nat // n = 0 } :=
  match i with
  | 0 => ⟨0, by fail⟩
  | k+1 => structuralRec k
termination_by structural i
#check Nat.succ

mutual
  def leftRec : Nat → { n : Nat // n = 0 }
    | 0 => ⟨0, by fail⟩
    | k+1 => rightRec k
  def rightRec : Nat → { n : Nat // n = 0 }
    | 0 => ⟨0, rfl⟩
    | k+1 => leftRec k
end
#check Nat.succ

def wellFounded (n : Nat) : { n : Nat // n = 0 } := if h : 0 < n then wellFounded (n / 2) else ⟨0, by fail⟩
termination_by n
decreasing_by omega
#check Nat.succ

partial def loops (n : Nat) : { n : Nat // n = 0 } := if n = 0 then ⟨0, by fail⟩ else loops (n / 2)
#check Nat.succ

unsafe def unsafeLoops (n : Nat) : { n : Nat // n = 0 } := if n = 0 then ⟨0, by fail⟩ else unsafeLoops (n / 2)
#check Nat.succ

def fixpoint (n : Nat) : Option { n : Nat // n = 0 } := if n = 0 then some ⟨0, by fail⟩ else fixpoint (n / 2)
partial_fixpoint
#check Nat.succ

def withLetRec (n : Nat) : { n : Nat // n = 0 } :=
  let rec go : Nat → { n : Nat // n = 0 }
    | 0 => ⟨0, by fail⟩
    | n + 1 => go n
  go n
#check Nat.succ

def T (_ : 0 = 0) := Nat
def openType (i : Nat) : T (by fail) :=
  show Nat from
    match i with
    | 0 => 0
    | k+1 => openType k
termination_by structural i
#check Nat.succ

def openTypeOnly : T (by fail) := show Nat from 0
#check Nat.succ
