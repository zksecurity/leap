/-! Ways to declare the name `X`: after each `--- kind`, a module that declares it, and after `--- use`, one that imports that module.
`checkpoints/name_clashes.rs` puts them where the names can meet. A kind marked `once` can't be declared again and used in one module, as
its syntax or its value exists only in modules that import it. One marked `apart` clashes with other kinds today (#642). -/

--- kind def
def X : Nat := 1
--- use
#print X
#eval X
example : X = 1 := rfl
theorem ofX : X + 0 = 1 := by simp [X]

--- kind def_string
def X : String := "x"
--- use
#print X
#eval X
example : X = "x" := rfl

--- kind def_universe
def X.{u, v} (α : Type u) (β : Type v) (_ : β) (a : α) : α := a
--- use
#check @X
#eval X Nat Nat 1 2
example : X Nat Nat 1 2 = 2 := rfl

--- kind abbrev
abbrev X := Nat
--- use
#print X
example : X := (3 : Nat)
def two : X := 2 + 2
#eval two

--- kind reducible_prop
@[reducible] def X : Prop := 1 = 1
--- use
#print X
theorem ofX : X := rfl

--- kind theorem
theorem X : 1 + 1 = 2 := rfl
--- use
#print X
#print axioms X
example : 1 + 1 = 2 := X
example : 1 + 1 = 2 := by simp only [X]

--- kind simp_theorem
@[simp] theorem X (n : Nat) : min n n + 0 = n := by simp
--- use
#print X
example (n : Nat) : min n n + 0 = n := by simp only [X]

--- kind axiom
axiom X : 1 = 2
--- use
#print axioms X
theorem ofX : 1 = 2 := X
#print axioms ofX

--- kind opaque
opaque X : Nat
--- use
#print X
#eval X

--- kind instance
instance X : Inhabited (Fin 3) := ⟨2⟩
--- use
#print X
#eval (default : Fin 3)

--- kind instance_other
instance X : Add String := ⟨fun a b => b ++ a⟩
--- use
#eval "a" + "b"
example : ("a" + "b" : String) = "ba" := by decide

--- kind default_instance
class Conv (α : Type) where conv : α → Nat
@[default_instance] instance X : Conv Nat := ⟨(· + 10)⟩
--- use
#eval Conv.conv 1

--- kind structure
structure X where
  a : Nat
  b : Nat := a + 1
deriving Repr, DecidableEq
--- use
#print X
#eval ({ a := 1 } : X)
example : ({ a := 1 } : X).b = 2 := rfl
example (x y : X) (h : x.a = y.a) (k : x.b = y.b) : x = y := by cases x; cases y; simp_all
#check @X.rec

--- kind structure_other
structure X (α : Type) where
  b : α
  a : List α
deriving Repr
--- use
#eval ({ a := [1], b := 2 } : X Nat)
example (x : X Nat) : x = ⟨x.b, x.a⟩ := rfl
#check @X.mk.injEq

--- kind class
class X (α : Type) where
  one : α
instance : X Nat := ⟨1⟩
--- use
#eval (X.one : Nat)
example [X String] : String := X.one

--- kind class_extends
class Base (α : Type) where
  zero : α
class X (α : Type) extends Base α where
  succ : α → α
instance : X Nat where
  zero := 5
  succ := Nat.succ
--- use
#eval X.succ (Base.zero : Nat)
#print X

--- kind inductive_enum
inductive X | a | b
deriving Repr, DecidableEq, Inhabited
--- use
#print X
#eval (default : X)
example : X.a ≠ X.b := by decide
def swap : X → X | .a => .b | .b => .a
#eval swap .a
#check @X.rec

--- kind inductive_rec
inductive X | leaf (n : Nat) | node (l r : X)
deriving Repr, BEq
--- use
def sum : X → Nat | .leaf n => n | .node l r => sum l + sum r
#eval sum (.node (.leaf 1) (.leaf 2))
theorem sum_leaf (n : Nat) : sum (.leaf n) = n := by simp [sum]
#check @X.rec

--- kind inductive_nested
inductive X | mk (children : List X)
--- use
partial def size : X → Nat | .mk cs => 1 + (cs.map size).sum
#eval size (.mk [.mk [], .mk []])
#check @X.rec_1

--- kind inductive_family
inductive X : Nat → Type | nil : X 0 | cons (a : Nat) (x : X n) : X (n + 1)
--- use
def head : X (n + 1) → Nat | .cons a _ => a
#eval head (.cons 7 .nil)
#check @X.casesOn

--- kind inductive_prop
inductive X : Nat → Prop | zero : X 0 | step (h : X n) : X (n + 2)
--- use
theorem four : X 4 := .step (.step .zero)
theorem not_one : ¬ X 1 := by intro h; cases h
#check @X.rec

--- kind mutual_inductive
mutual
inductive X | nil | cons (y : Y) (x : X)
inductive Y | mk (x : X)
end
--- use
mutual
def lenX : X → Nat | .nil => 0 | .cons y x => lenY y + lenX x
def lenY : Y → Nat | .mk x => 1 + lenX x
end
#eval lenX (.cons (.mk .nil) .nil)

--- kind structural_rec
def X : Nat → Nat | 0 => 1 | n + 1 => 2 * X n
--- use
#eval X 4
example : X 3 = 8 := rfl
theorem X_succ (n : Nat) : X (n + 1) = 2 * X n := by rw [X]
theorem X_pos (n : Nat) : 0 < X n := by fun_induction X n <;> omega
#check @X.eq_2

--- kind structural_rec_other
def X : List Nat → Nat | [] => 0 | a :: as => a + X as
--- use
#eval X [1, 2, 3]
theorem X_cons (a : Nat) (as : List Nat) : X (a :: as) = a + X as := by simp [X]
theorem X_nonneg (l : List Nat) : 0 ≤ X l := by induction l using X.induct <;> simp
#check @X.eq_1

--- kind wf_rec
def X (n : Nat) : Nat := if h : n = 0 then 0 else 1 + X (n / 2)
termination_by n
decreasing_by omega
--- use
#eval X 9
theorem X_zero : X 0 = 0 := by unfold X; simp
theorem X_le (n : Nat) : 0 ≤ X n := by fun_induction X n <;> omega
#check @X.eq_def

--- kind partial
partial def X (n : Nat) : Nat := if n < 5 then n else X (n - 5)
--- use
#eval X 13
#print X

--- kind partial_fixpoint
def X (n : Nat) : Option Nat := if n = 0 then some 0 else X (n - 1)
partial_fixpoint
--- use
#eval X 3
theorem X_eq (n : Nat) : X n = if n = 0 then some 0 else X (n - 1) := by rw [← X.eq_1]

--- kind mutual_def
mutual
def X : Nat → Bool | 0 => true | n + 1 => Y n
def Y : Nat → Bool | 0 => false | n + 1 => X n
end
--- use
#eval X 4
example : X 2 = true := by simp [X, Y]

--- kind unsafe
unsafe def X : Nat := unsafeCast (4 : Nat)
--- use
#print X
unsafe def twice : Nat := X + X

--- kind noncomputable
noncomputable def X : Nat := Classical.choice ⟨1⟩
--- use
#print axioms X
noncomputable def more : Nat := X + 1

--- kind matcher
def X (a : Option Nat) (b : Nat) : Nat := match a, b with | some x, 0 => x | none, y => y | some _, y + 1 => y
--- use
#eval X (some 3) 0
theorem X_none (y : Nat) : X none y = y := by simp [X]
theorem X_split (a : Option Nat) (b : Nat) : 0 ≤ X a b := by unfold X; split <;> omega
#check @X.match_1

--- kind matcher_other
def X (a : List Nat) : Bool := match a with | [] => true | [_] => false | _ :: b :: _ => b == 1
--- use
#eval X [2, 1]
theorem X_nil : X [] = true := rfl
theorem X_split (a : List Nat) : X a = X a := by unfold X; split <;> simp
#check @X.match_1

--- kind let_rec
def X (n : Nat) : Nat := go n 0 where
  go : Nat → Nat → Nat | 0, acc => acc | n + 1, acc => go n (acc + 2)
--- use
#eval X 5
#check @X.go
theorem go_zero (a : Nat) : X.go 0 a = a := by simp [X.go]

--- kind let_rec_other
def X (s : String) : String := go s.length where
  go (n : Nat) : String := match n with | 0 => "" | n + 1 => "y" ++ go n
--- use
#eval X "abc"
#check @X.go
theorem go_zero : X.go 0 = "" := by simp [X.go]

--- kind private_def once
private def X : Nat := 5
def useOfPrivate : Nat := X + 1
--- use
#eval useOfPrivate
def X : Nat := 6
#eval X

--- kind private_rec once
private def X : Nat → Nat | 0 => 3 | n + 1 => X n
theorem ofPrivate : X 2 = 3 := by simp [X]
def viaPrivate (n : Nat) : Nat := X n
--- use
#eval viaPrivate 2
theorem again : 3 = 3 := ofPrivate ▸ rfl

--- kind irreducible
@[irreducible] def X : Nat := 9
--- use
example : X = 9 := by unfold X; rfl
#eval X

--- kind inline
@[inline] def X (n : Nat) : Nat := n + 100
--- use
#eval X 1
def viaInline (n : Nat) : Nat := X (X n)
#eval viaInline 1

--- kind implemented_by
def impl (n : Nat) : Nat := n + 7
@[implemented_by impl] def X (n : Nat) : Nat := n + 7 + 0
--- use
#eval X 1
example : X 1 = 8 := rfl

--- kind extern
@[extern "lean_nat_add"] def X (a b : Nat) : Nat := a + b
--- use
#print X
example : X 1 2 = 3 := rfl

--- kind coercion
structure Meters where val : Nat
instance X : Coe Meters Nat := ⟨Meters.val⟩
--- use
def plus (m : Meters) : Nat := m + 1
#eval plus ⟨4⟩

--- kind namespace_alias
namespace Inner
def X : Nat := 11
end Inner
export Inner (X)
--- use
#eval X
#print X

--- kind generated_rec apart
def X.rec : Nat := 0
--- use
#eval X.rec

--- kind generated_casesOn
def X.casesOn : Nat := 1
def X.mk : Nat := 2
def X.noConfusion : Nat := 3
--- use
#eval X.casesOn + X.mk + X.noConfusion

--- kind generated_eq
theorem X.eq_1 : 1 = 1 := rfl
theorem X.eq_def : 2 = 2 := rfl
def X.match_1 : Nat := 4
def X.induct : Nat := 5
--- use
#print X.eq_1
#eval X.match_1 + X.induct

--- kind generated_fields
def X.a : String := "field"
def X.b : String := "other"
def X.go : String := "go"
--- use
#eval X.a ++ X.b ++ X.go

--- kind notation once
notation (name := X) "❰" a "❱" => Nat.succ a
--- use
#eval ❰3❱
#check ❰3❱

--- kind notation_other once
notation (name := X) "❰" a "❱" => List.length a
--- use
#eval ❰[1, 2]❱
#check ❰[1, 2]❱

--- kind syntax once
syntax (name := X) "clash!" : term
macro_rules | `(clash!) => `("syntax")
--- use
#eval clash!

--- kind macro once
macro (name := X) "clash!" n:num : term => `($n + 1)
--- use
#eval clash! 4

--- kind syntax_cat once
declare_syntax_cat X
syntax "one" : X
syntax "[X|" X "]" : term
macro_rules | `([X| one]) => `(1)
--- use
#eval [X| one]

--- kind syntax_cat_other once
declare_syntax_cat X
syntax "two" : X
syntax "[X|" X "]" : term
macro_rules | `([X| two]) => `(2)
--- use
#eval [X| two]

--- kind tactic_macro once
macro (name := X) "clash_tac" : tactic => `(tactic| exact rfl)
--- use
example : 1 = 1 := by clash_tac

--- kind tactic_macro_other once
macro (name := X) "clash_tac" : tactic => `(tactic| omega)
--- use
example (n : Nat) (h : 2 < n) : 1 < n := by clash_tac

--- kind grind_theorem
def f (n : Nat) : Nat := n
@[grind =] theorem X (n : Nat) : f n = n := rfl
--- use
example (n : Nat) : f (f n) = n := by grind

--- kind ext_theorem
structure Pair where (l r : Nat)
@[ext] theorem X {p q : Pair} (h : p.l = q.l) (k : p.r = q.r) : p = q := by cases p; cases q; simp_all
--- use
example (p q : Pair) (h : p.l = q.l) (k : p.r = q.r) : p = q := by ext <;> assumption

--- kind elab once
import Lean
open Lean Elab Term
elab (name := X) "clash_elab" : term => return mkNatLit 21
--- use
#eval clash_elab

--- kind elab_command once
import Lean
open Lean Elab Command
elab (name := X) "#clash" : command => logInfo "a command"
--- use
#clash

--- kind elab_tactic once
import Lean
open Lean Elab Tactic
elab (name := X) "clash_elab_tac" : tactic => do (← getMainGoal).refl
--- use
example : 2 = 2 := by clash_elab_tac

--- kind meta_def once
import Lean
open Lean Meta
def X : MetaM Expr := mkAppM ``Nat.succ #[mkNatLit 1]
--- use
open Lean Meta in
#eval do logInfo m!"{← X}"

--- kind simproc once
import Lean
open Lean Meta
def g (n : Nat) : Nat := n + 1
simproc X (g _) := fun e => do
  let some n ← Nat.fromExpr? e.appArg! | return .continue
  return .done { expr := toExpr (n + 1), proof? := none }
--- use
example : g 3 = 4 := by simp

--- kind simp_attr once
import Lean
register_simp_attr X
--- use
@[X] theorem addZero (n : Nat) : n + 0 = n := rfl
example (n : Nat) : n + 0 = n := by simp only [X]

--- kind option once
import Lean
register_option X : Nat := { defValue := 3, descr := "an option" }
--- use
set_option X 4
open Lean in
#eval show CoreM Nat from return X.get (← getOptions)

--- kind option_other once
import Lean
register_option X : Bool := { defValue := true, descr := "another option" }
--- use
set_option X false
open Lean in
#eval show CoreM Bool from return X.get (← getOptions)

--- kind initialize once
initialize X : IO.Ref Nat ← IO.mkRef 33
--- use
#eval X.get
#eval do X.modify (· + 1); X.get

--- kind initialize_other once
initialize X : IO.Ref String ← IO.mkRef "ref"
--- use
#eval X.get

--- kind env_extension once
import Lean
open Lean
initialize X : SimplePersistentEnvExtension Name (List Name) ←
  registerSimplePersistentEnvExtension { addEntryFn := fun l n => n :: l, addImportedFn := fun es => es.toList.flatMap (·.toList) }
--- use
open Lean Elab Command in
run_cmd modifyEnv (X.addEntry · `here)
open Lean Elab Command in
run_cmd logInfo m!"{X.getState (← getEnv)}"

--- kind attribute once
import Lean
open Lean
initialize X : TagAttribute ← registerTagAttribute `clash_tag "a tag"
--- use
@[clash_tag] def tagged : Nat := 1
open Lean Elab Command in
run_cmd logInfo m!"{X.hasTag (← getEnv) `tagged}"

--- kind deriving_handler once
import Lean
open Lean Elab Command
class Tagged (α : Type) where tag : Nat
def X (names : Array Name) : CommandElabM Bool := do
  for n in names do elabCommand (← `(instance : Tagged $(mkIdent n) := ⟨77⟩))
  return true
initialize registerDerivingHandler ``Tagged X
--- use
inductive E | e deriving Tagged
#eval Tagged.tag E

--- kind run_time_eval once
import Lean
open Lean Elab Command
def X : Nat := 55
elab "#evalX" : command => do
  let n ← liftTermElabM <| unsafe Meta.evalExpr Nat (mkConst ``Nat) (mkConst `X)
  logInfo m!"{n}"
--- use
#evalX

--- kind generated_code
@[noinline] def X {α : Type} (f : α → α) (a : α) (n : Nat) : List α := (List.range n).map fun i => if i = 0 then a else f a
--- use
#eval X (· + 1) 3 2
def useCode : List Nat := X Nat.succ 1 3
#eval useCode

--- kind names_of_generated_code
def X._redArg : Nat := 1
def X._lam_0 : Nat := 2
def X._redArg._lam_0 : Nat := 3
def X._closed_0 : Nat := 4
def X._boxed : Nat := 5
--- use
#eval X._redArg + X._lam_0 + X._redArg._lam_0 + X._closed_0 + X._boxed
