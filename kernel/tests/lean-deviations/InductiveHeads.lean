import Lean

open Lean

-- Keep the former as a constant at admission. Its unfolded binder is observable
-- in the exported recursor even when the two binder types are convertible.
def Hidden : Type 1 := (let A : Type := Nat; A) → Type
def thePair : Type × Type := (Nat, Nat)
def PairFormer : Type 1 :=
  Prod.rec (motive := fun _ => Type 1) (fun A _ => A → Type) thePair

run_meta do
  for (name, former) in [(`HiddenIndex, ``Hidden), (`PairIndex, ``PairFormer)] do
    addDecl <| .inductDecl [] 0 [{name, type := mkConst former, ctors := []}] false

-- The constructor parameter type reduces to Type, but mentions the type
-- being declared in the value of an unused let.
run_meta do
  let sort := mkSort 1
  let head := mkConst `HidP
  let param := Expr.letE `w sort (mkConst ``Nat)
    (.letE `p sort (mkApp head (mkBVar 0)) sort false) false
  let ctor := mkForall `α .default param (mkApp head (mkBVar 0))
  addDecl <| .inductDecl [] 1 [{name := `HidP, type := mkForall `α .default sort sort, ctors := [{name := `HidP.mk, type := ctor}]}] false

structure Witness : Prop where
  proof : True

noncomputable def pickEta (h : Witness) : Nat :=
  Witness.rec (motive := fun _ => Nat) (fun _ => 0) h

theorem queuedEta (h : Witness) : pickEta h = 0 := rfl
def Rel (n : Nat) (_ : n = 0) : Type := Nat
inductive HasEta : Type where
  | mk (h : Witness) (x : Rel (pickEta h) rfl)

def branch (v : Bool) (p : Prop) : Prop := match v with | true => p | false => True → p
inductive RecBool : Prop where
  | base
  | step : branch true RecBool → RecBool

def dropIt (b : Bool) (x : Type) : Type := Bool.rec (motive := fun _ => Type) x Nat b
inductive Erase : Type where
  | mk : dropIt true Erase → Erase

def castTy (h : True = True) (p : Prop) : Prop := Eq.rec (motive := fun _ _ => Prop) p h
inductive RecK : Prop where
  | base
  | step (h : True = True) : castTy h RecK → RecK

def via (v : Nat × Nat) (p : Prop) : Prop :=
  Prod.rec (motive := fun _ => Prop) (fun _ _ => p) v
inductive RecDataEta : Prop where
  | mk (v : Nat × Nat) : via v RecDataEta → RecDataEta

def reveal (_ : Quot (@Eq Prop)) (p : Prop) : Prop :=
  Quot.lift (fun q : Prop => q) (fun _ _ h => h) (Quot.mk (@Eq Prop) p)
inductive QuotientStep : Prop where
  | base
  | step (x : Quot (@Eq Prop)) : reveal x QuotientStep → QuotientStep

-- A retained binder domain may contain a beta redex. The recursor type and
-- the recursive minor's rule must retain it in the same places as stock.
def Fam (F : Type → Type) : Type 1 := F Nat → Type

run_meta do
  let idT := mkLambda `X .default (mkSort 1) (mkBVar 0)
  addDecl <| .inductDecl [] 0 [{name := `BetaIndex, type := mkApp (mkConst ``Fam) idT, ctors := []}] false

def pickTy (F : Type → Type) (b : Bool) (x : Type) : Type :=
  Bool.rec (motive := fun _ => Type) x (F Nat → x) b
inductive IotaKeep : Type where
  | base
  | step : pickTy (fun X => X) true IotaKeep → IotaKeep

-- Former tails also reduce on quotient constructors and variable majors.
def byQ : Type 1 := (_x : Quot (@Eq Nat)) →
  Quot.lift (fun _ : Nat => Nat → Type) (fun _ _ _ => rfl) (Quot.mk (@Eq Nat) Nat.zero)
def byEta : Type 1 := (p : Nat × Nat) →
  Prod.rec (motive := fun _ => Type 1) (fun _ _ => Nat → Type) p
def byK : Type 1 := (h : True = True) →
  Eq.rec (motive := fun _ _ => Type 1) (Nat → Type) h

run_meta do
  for (name, former) in [(`QFormer, ``byQ), (`EtaFormer, ``byEta), (`KFormer, ``byK)] do
    addDecl <| .inductDecl [] 0 [{name, type := mkConst former, ctors := []}] false
