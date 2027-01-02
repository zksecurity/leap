import Lean
/-! The kinds that `grind` gives a function's arguments in a pattern (`getPatternArgKinds`), a letter for each: `r`elevant, `i`nstance, `p`roof, `t`ype former, `o`utParam. They follow the environment, the configuration and the universe levels they are asked in. -/
open Lean Meta Grind NormalizePattern

structure Carrier (α : Type) where
  val : α

def Step := Nat → Nat

def pick (α : Type) (_ : Carrier α) (a : α) : α := a
def next : Step := Nat.succ
def sorted (α : Sort u) (a : α) : α := a

def letters (ks : Array PatternArgKind) : String :=
  String.ofList (ks.map fun | .relevant => 'r' | .instImplicit => 'i' | .proof => 'p' | .typeFormer => 't' | .outParam => 'o').toList

def kinds (f : Expr) (n : Nat) : MetaM String := return s!"{f.constName!}:{letters (← getPatternArgKinds f n)}"

/--
info: pick:trr pick:tr
a class: pick:tir pick:ti
after: pick:trr pick:tr
-/
#guard_msgs in
run_meta do
  let plain ← getEnv
  let ask : MetaM String := return s!"{← kinds (mkConst ``pick) 3} {← kinds (mkConst ``pick) 2}"
  let before ← ask
  setEnv (← ofExcept (addClass plain ``Carrier))
  let class' ← ask
  setEnv plain
  logInfo s!"{before}\na class: {class'}\nafter: {← ask}"

/--
info: next: next:r
reducible: next:r next:r
after: next: next:r
-/
#guard_msgs in
run_meta do
  let plain ← getEnv
  let ask : MetaM String := return s!"{← withReducible (kinds (mkConst ``next) 1)} {← kinds (mkConst ``next) 1}"
  let before ← ask
  setReducibilityStatus ``Step .reducible
  let reducible ← ask
  setEnv plain
  logInfo s!"{before}\nreducible: {reducible}\nafter: {← ask}"

/--
info: sorted:rp sorted:tr sorted:tr sorted:tr sorted:rp
-/
#guard_msgs in
run_meta do
  let u ← mkFreshLevelMVar
  let ask (u : Level) : MetaM String := kinds (mkConst ``sorted [u]) 2
  let open' ← ask u
  discard <| isLevelDefEq u .zero
  logInfo s!"{← ask .zero} {← ask .one} {← ask (.param `w)} {open'} {← ask u}"

-- `outParam` is a definition like another one: an argument's type is seen through it while it can be unfolded.
def outClass (_ : outParam (Inhabited Nat)) : Nat := 0
def outProp (p : outParam Prop) (_ : p) : Nat := 0

/--
info: outClass:i outProp:rp Membership.mem:ttirr
outClass:o outProp:or Membership.mem:otirr
outClass:o outProp:rp Membership.mem:ttirr
outClass:o outProp:or Membership.mem:otirr
outClass:i outProp:rp Membership.mem:ttirr
-/
#guard_msgs in
run_meta do
  let plain ← getEnv
  let ask : MetaM String :=
    return s!"{← kinds (mkConst ``outClass) 1} {← kinds (mkConst ``outProp) 2} {← kinds (.const ``Membership.mem [.one, .one]) 5}"
  let mut lines := #[← ask]
  for status in [ReducibilityStatus.irreducible, .semireducible] do
    setReducibilityStatus ``outParam status
    lines := lines.push (← ask)
    setEnv plain
  lines := lines.push (← withCanUnfoldPred (fun cfg info => if info.name == ``outParam then pure false else canUnfoldDefault cfg info) ask)
  lines := lines.push (← ask)
  logInfo ("\n".intercalate lines.toList)

-- Arguments whose types depend on earlier ones, projections, classes as explicit arguments, propositions.
structure Carried where
  Elem : Type
  Rel : Elem → Elem → Prop
  Over : Type → Type
  Holds : Prop

inductive Pairs (α : Sort u) (β : Sort v) : Sort (max 1 u v) where
  | mk : α → β → Pairs α β

def elements (C : Carried) (x y : C.Elem) (_ : C.Rel x y) (_ : C.Over Nat) (_ : C.Holds) : C.Elem := if true then x else y
def explicitly (α : Type) (_ : Inhabited α) (_ : α → Inhabited α) (p : Prop) (_ : p) (q : α → Prop) (_ : ∀ a, q a) (a : α) : α := a
def paired (α : Sort u) (β : α → Sort v) (_ : Pairs α Nat) (_ : ∀ a, β a) (n : Nat) (_ : Fin n) (_ : n < 3) : Nat := n

/--
info: elements:rrrprp elements:rrrprp elements:rrrprp
explicitly:tiirptpr explicitly:tiirptpr explicitly:tiirptpr
paired:rtrprrp paired:ttrrrrp paired:ttrrrrp
Membership.mem:ttirr Membership.mem:ttirr Membership.mem:ttirr
GetElem?.getElem?:ttttirr GetElem?.getElem?:ttttirr GetElem?.getElem?:ttttirr
-/
#guard_msgs in
run_meta do
  let mut lines := #[]
  for (f, n) in [(``elements, 6), (``explicitly, 8), (``paired, 7), (``Membership.mem, 5), (``GetElem?.getElem?, 7)] do
    let info ← getConstInfo f
    let asked ← [Level.zero, .one, .param `w].mapM fun u => kinds (.const f (info.levelParams.map fun _ => u)) n
    lines := lines.push (" ".intercalate asked)
  logInfo ("\n".intercalate lines.toList)

-- Arguments whose types are definitions: seen through for a type or a proof unless irreducible, for a class while reducible.
def Family := Nat → Type
abbrev Nonempt (α : Type) := Inhabited α
def Nonempt' (α : Type) := Inhabited α
@[irreducible] def Sealed := Type
@[irreducible] def SealedClass (α : Type) := Inhabited α
def Statement := Prop
def Small (n : Nat) : Prop := n < 3
def ByCases : Nat → Type
  | 0 => Nat
  | _ + 1 => Nat → Nat
def Table (α : Type) (β : α → Type) := List ((a : α) × β a)

def decided (α : Type) (_ : DecidableEq α) (_ : (β : Type) → DecidableEq β) (_ : DecidableRel (α := α) (· = ·)) : Nat := 0
set_option checkBinderAnnotations false in
def classes (α : Type) (_ : Nonempt α) (_ : Nonempt' α) (_ : SealedClass α) [Nonempt' α] : Nat := 0
def sorts (F _G : Family) (S : Sealed) (_ : S = S) (_ : Statement) (_ : F 0) : Nat := 0
def values (_ : Small 1) (_ : ByCases 0) (_ : ∀ n, ByCases n) (_ : Table Nat Fin) (_ : Nat := 3) (_ : 1 = 1 := by rfl) (_ : Nat → Small 2) : Nat := 0

/--
info: decided:tiii classes:tirri sorts:trrprr values:prrrrpp
-/
#guard_msgs in
run_meta do
  logInfo s!"{← kinds (mkConst ``decided) 4} {← kinds (mkConst ``classes) 5} {← kinds (mkConst ``sorts) 6} {← kinds (mkConst ``values) 7}"

-- A sixteenth of the constants of `Init`, `Std` and `Lean` that have a name of their own, each with all its arguments.

/--
info: 36633 11716174010094159361
-/
#guard_msgs in
run_meta do
  let sample := (← getEnv).constants.fold (init := #[]) fun (ns : Array (Name × ConstantInfo)) n info =>
    if hash n % 16 == 0 && !n.isInternalDetail then ns.push (n, info) else ns
  let mut count : Nat := 0
  let mut sum : UInt64 := 0
  for (n, info) in sample do
    let ks ← getPatternArgKinds (.const n (info.levelParams.map .param)) info.type.getForallBinderNames.length
    count := count + ks.size
    sum := sum + mixHash (hash n) (hash (letters ks))
  logInfo s!"{count} {sum}"
