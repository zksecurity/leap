/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Literal
public import Metalean.Checker.Fast.Level
public import Metalean.Syntax.Env
public import Metalean.Syntax.Structure
import Metalean.Meta.Judgement
import Metalean.Meta.DeriveFunctor
import Std.Tactic.BVDecide
meta import Std.Tactic.BVDecide.Reflect
meta import Lean.Meta.Constructions.CasesOnSameCtor

@[expose] public section

namespace Metalean.Checker.Fast

/--
Similar to `Lean.Expr.Data`

- [0..31], `hash`: hash truncated to 32 bits
- [32..39], `approxDepth`: term depth, saturating at 255
- [40], `hasFVar`: contains some subterm is a free variable
- [41..42], unused: `hasExprMVar` and `hasLevelMVar` in Lean, always 0 here because no mvars
- [43], `hasLevelParam`: some universe level mentions a parameter
- [44..63], `looseBVarRange`: one more than largest loose de Bruijn index, saturating at
  `maxRange`

`15 <<< 40` in `mkApp` is the mask for the flag 40..43
A `looseBVarRange` of `maxRange` stands for any range of `maxRange` or more, so `binderRange` does not decrement it.
-/
abbrev Data := UInt64

namespace Data

def maxRange : Nat := 2 ^ 20 - 1

def mk (h : UInt64) (looseBVarRange : Nat) (approxDepth : UInt32) (hasFVar hasLevelParam : Bool) :
    Data :=
  h.toUInt32.toUInt64 ||| ((if approxDepth ≤ 255 then approxDepth else 255).toUInt64 <<< 32) |||
    (hasFVar.toUInt64 <<< 40) ||| (hasLevelParam.toUInt64 <<< 43) |||
    ((min looseBVarRange maxRange).toUInt64 <<< 44)

def hash (d : Data) : UInt64 := d.toUInt32.toUInt64

def approxDepth (d : Data) : UInt32 := ((d >>> 32) &&& 255).toUInt32

def looseBVarRange (d : Data) : UInt32 := (d >>> 44).toUInt32

def hasFVar (d : Data) : Bool := ((d >>> 40) &&& 1) == 1

def hasLevelParam (d : Data) : Bool := ((d >>> 43) &&& 1) == 1

def mkApp (fData aData : Data) : Data :=
  let depth :=
    if fData.approxDepth ≤ aData.approxDepth then aData.approxDepth else fData.approxDepth
  let depth := if depth < 255 then depth + 1 else 255
  let range :=
    if fData.looseBVarRange ≤ aData.looseBVarRange then aData.looseBVarRange
    else fData.looseBVarRange
  ((fData ||| aData) &&& ((15 : UInt64) <<< 40)) |||
    (mixHash fData aData).toUInt32.toUInt64 ||| (depth.toUInt64 <<< 32) |||
    (range.toUInt64 <<< 44)

def binderRange (tData bData : Data) : Nat :=
  if bData.looseBVarRange.toNat = maxRange then maxRange
  else max tData.looseBVarRange.toNat (bData.looseBVarRange.toNat - 1)

def mkBinder (tData bData : Data) : Data :=
  let d :=
    (if tData.approxDepth ≤ bData.approxDepth then bData.approxDepth else tData.approxDepth) + 1
  mk (mixHash d.toUInt64 (mixHash tData.hash bData.hash)) (binderRange tData bData) d
    (tData.hasFVar || bData.hasFVar) (tData.hasLevelParam || bData.hasLevelParam)

def mkLet (tData vData bData : Data) : Data :=
  let d := (mkApp tData vData).approxDepth
  let d := (if d ≤ bData.approxDepth then bData.approxDepth else d) + 1
  mk (mixHash d.toUInt64 (mixHash tData.hash (mixHash vData.hash bData.hash)))
    (binderRange (mkApp tData vData) bData) d
    (tData.hasFVar || vData.hasFVar || bData.hasFVar)
    (tData.hasLevelParam || vData.hasLevelParam || bData.hasLevelParam)

def mkArr (h : UInt64) (hasLevelParam : Bool) (ds : Array Data) : Data :=
  ds.foldl mkApp (mk h 0 0 false hasLevelParam)

def levelsHash (init : UInt64) (ls : Array FLevel) : UInt64 :=
  ls.foldl (fun h l => mixHash h (Hashable.hash l)) init

theorem toNat_looseBVarRange_mk (h : UInt64) (r : Nat) (dep : UInt32) (fv lp : Bool) :
    (mk h r dep fv lp).looseBVarRange.toNat = min r maxRange := by
  have hlt : min r maxRange < 1048576 := by
    unfold maxRange
    omega
  have hr : (min r maxRange).toUInt64.toNat = min r maxRange := by
    exact UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  unfold mk looseBVarRange
  generalize (min r maxRange).toUInt64 = ru at hr ⊢
  have hru : ru < 1048576 := by
    rw [UInt64.lt_iff_toNat_lt, hr]
    exact hlt
  have hshift : (h.toUInt32.toUInt64 ||| (if dep ≤ 255 then dep else 255).toUInt64 <<< 32 |||
      fv.toUInt64 <<< 40 ||| lp.toUInt64 <<< 43 ||| ru <<< 44) >>> 44 = ru := by
    bv_decide
  rw [hshift, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (by omega), hr]

theorem hasFVar_mk (h : UInt64) (r : Nat) (dep : UInt32) (fv lp : Bool) :
    (mk h r dep fv lp).hasFVar = fv := by
  unfold mk hasFVar
  bv_decide

theorem hasLevelParam_mk (h : UInt64) (r : Nat) (dep : UInt32) (fv lp : Bool) :
    (mk h r dep fv lp).hasLevelParam = lp := by
  unfold mk hasLevelParam
  bv_decide

theorem looseBVarRange_le_mkApp_left (f a : Data) :
    f.looseBVarRange ≤ (mkApp f a).looseBVarRange := by
  unfold mkApp looseBVarRange approxDepth
  bv_decide

theorem looseBVarRange_le_mkApp_right (f a : Data) :
    a.looseBVarRange ≤ (mkApp f a).looseBVarRange := by
  unfold mkApp looseBVarRange approxDepth
  bv_decide

theorem hasFVar_mkApp (f a : Data) : (mkApp f a).hasFVar = (f.hasFVar || a.hasFVar) := by
  unfold mkApp hasFVar looseBVarRange approxDepth
  bv_decide

theorem hasLevelParam_mkApp (f a : Data) :
    (mkApp f a).hasLevelParam = (f.hasLevelParam || a.hasLevelParam) := by
  unfold mkApp hasLevelParam looseBVarRange approxDepth
  bv_decide

theorem toNat_looseBVarRange_mkBinder (t b : Data) :
    (mkBinder t b).looseBVarRange.toNat = min (binderRange t b) maxRange :=
  toNat_looseBVarRange_mk ..

theorem hasFVar_mkBinder (t b : Data) : (mkBinder t b).hasFVar = (t.hasFVar || b.hasFVar) :=
  hasFVar_mk ..

theorem hasLevelParam_mkBinder (t b : Data) :
    (mkBinder t b).hasLevelParam = (t.hasLevelParam || b.hasLevelParam) :=
  hasLevelParam_mk ..

theorem toNat_looseBVarRange_mkLet (t v b : Data) :
    (mkLet t v b).looseBVarRange.toNat = min (binderRange (mkApp t v) b) maxRange :=
  toNat_looseBVarRange_mk ..

theorem hasFVar_mkLet (t v b : Data) :
    (mkLet t v b).hasFVar = (t.hasFVar || v.hasFVar || b.hasFVar) :=
  hasFVar_mk ..

theorem hasLevelParam_mkLet (t v b : Data) :
    (mkLet t v b).hasLevelParam = (t.hasLevelParam || v.hasLevelParam || b.hasLevelParam) :=
  hasLevelParam_mk ..

theorem looseBVarRange_le_mkArr (h : UInt64) (lp : Bool) (ds : Array Data) {d : Data}
    (hd : d ∈ ds) :
    d.looseBVarRange ≤ (mkArr h lp ds).looseBVarRange := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hd
  refine Array.foldl_induction
    (motive := fun j (acc : Data) => ∀ i (hi : i < ds.size), i < j →
      ds[i].looseBVarRange ≤ acc.looseBVarRange)
    (fun _ _ h => absurd h (Nat.not_lt_zero _))
    (fun j acc ih i hi hij => ?_)
    i hi hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
  · exact UInt32.le_trans (ih i hi hlt) (looseBVarRange_le_mkApp_left _ _)
  · exact looseBVarRange_le_mkApp_right _ _

theorem hasFVar_mkArr_eq_false (h : UInt64) (lp : Bool) (ds : Array Data) :
    (mkArr h lp ds).hasFVar = false ↔ ∀ d ∈ ds, d.hasFVar = false := by
  rcases ds with ⟨ds⟩
  have hfold (init : Data) :
      (ds.foldl mkApp init).hasFVar = false ↔
        init.hasFVar = false ∧ ∀ d ∈ ds, d.hasFVar = false := by
    induction ds generalizing init with
    | nil => simp
    | cons d ds ih => simp [List.foldl, ih, hasFVar_mkApp, and_assoc]
  simpa [mkArr, ← Array.foldl_toList, hasFVar_mk] using hfold (mk h 0 0 false lp)

theorem hasLevelParam_mkArr_eq_false (h : UInt64) (lp : Bool) (ds : Array Data) :
    (mkArr h lp ds).hasLevelParam = false ↔ lp = false ∧ ∀ d ∈ ds, d.hasLevelParam = false := by
  rcases ds with ⟨ds⟩
  have hfold (init : Data) :
      (ds.foldl mkApp init).hasLevelParam = false ↔
        init.hasLevelParam = false ∧ ∀ d ∈ ds, d.hasLevelParam = false := by
    induction ds generalizing init with
    | nil => simp
    | cons d ds ih => simp [List.foldl, ih, hasLevelParam_mkApp, and_assoc]
  simpa [mkArr, ← Array.foldl_toList, hasLevelParam_mk] using hfold (mk h 0 0 false lp)

theorem closed_of_mem {h : UInt64} {lp : Bool} {ds : Array Data} {d : Data} {k : Nat}
    (hle : (mkArr h lp ds).looseBVarRange.toNat ≤ k)
    (hlt : (mkArr h lp ds).looseBVarRange.toNat < maxRange) (hd : d ∈ ds) :
    d.looseBVarRange.toNat ≤ k ∧ d.looseBVarRange.toNat < maxRange :=
  have := UInt32.le_iff_toNat_le.mp (looseBVarRange_le_mkArr h lp ds hd)
  ⟨by omega, by omega⟩

theorem closed_of_mkApp_left {f a : Data} {k : Nat} (hle : (mkApp f a).looseBVarRange.toNat ≤ k)
    (hlt : (mkApp f a).looseBVarRange.toNat < maxRange) :
    f.looseBVarRange.toNat ≤ k ∧ f.looseBVarRange.toNat < maxRange :=
  have := UInt32.le_iff_toNat_le.mp (looseBVarRange_le_mkApp_left f a)
  ⟨by omega, by omega⟩

theorem closed_of_mkApp_right {f a : Data} {k : Nat} (hle : (mkApp f a).looseBVarRange.toNat ≤ k)
    (hlt : (mkApp f a).looseBVarRange.toNat < maxRange) :
    a.looseBVarRange.toNat ≤ k ∧ a.looseBVarRange.toNat < maxRange :=
  have := UInt32.le_iff_toNat_le.mp (looseBVarRange_le_mkApp_right f a)
  ⟨by omega, by omega⟩

theorem closed_of_binderRange {t b : Data} {k : Nat} (hle : min (binderRange t b) maxRange ≤ k)
    (hlt : min (binderRange t b) maxRange < maxRange) :
    (t.looseBVarRange.toNat ≤ k ∧ t.looseBVarRange.toNat < maxRange) ∧
      b.looseBVarRange.toNat ≤ k + 1 ∧ b.looseBVarRange.toNat < maxRange := by
  unfold binderRange at hle hlt
  by_cases hb : b.looseBVarRange.toNat = maxRange
  · simp only [hb, ↓reduceIte] at hlt
    omega
  · simp only [hb, ↓reduceIte] at hle hlt
    omega

theorem closed_of_mkBinder {t b : Data} {k : Nat} (hle : (mkBinder t b).looseBVarRange.toNat ≤ k)
    (hlt : (mkBinder t b).looseBVarRange.toNat < maxRange) :
    (t.looseBVarRange.toNat ≤ k ∧ t.looseBVarRange.toNat < maxRange) ∧
      b.looseBVarRange.toNat ≤ k + 1 ∧ b.looseBVarRange.toNat < maxRange := by
  rw [toNat_looseBVarRange_mkBinder] at hle hlt
  exact closed_of_binderRange hle hlt

theorem closed_of_mkLet {t v b : Data} {k : Nat} (hle : (mkLet t v b).looseBVarRange.toNat ≤ k)
    (hlt : (mkLet t v b).looseBVarRange.toNat < maxRange) :
    (t.looseBVarRange.toNat ≤ k ∧ t.looseBVarRange.toNat < maxRange) ∧
      (v.looseBVarRange.toNat ≤ k ∧ v.looseBVarRange.toNat < maxRange) ∧
      b.looseBVarRange.toNat ≤ k + 1 ∧ b.looseBVarRange.toNat < maxRange := by
  rw [toNat_looseBVarRange_mkLet] at hle hlt
  have ⟨htv, hb⟩ := closed_of_binderRange hle hlt
  exact ⟨closed_of_mkApp_left htv.1 htv.2, closed_of_mkApp_right htv.1 htv.2, hb⟩

def maxArr (xs : Array Nat) : Nat :=
  xs.foldl max 0

theorem le_maxArr {xs : Array Nat} {x : Nat} (hx : x ∈ xs) : x ≤ maxArr xs := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
  refine Array.foldl_induction
    (motive := fun j (acc : Nat) => ∀ i (hi : i < xs.size), i < j → xs[i] ≤ acc)
    (fun _ _ h => absurd h (Nat.not_lt_zero _))
    (fun j acc ih i hi hij => ?_)
    i hi hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
  · exact Nat.le_trans (ih i hi hlt) (Nat.le_max_left _ _)
  · exact Nat.le_max_right _ _

theorem maxArr_le {xs : Array Nat} {b : Nat} (h : ∀ x ∈ xs, x ≤ b) : maxArr xs ≤ b :=
  Array.foldl_induction (motive := fun _ (acc : Nat) => acc ≤ b) (Nat.zero_le _)
    (fun _ _ ih => Nat.max_le.mpr ⟨ih, h _ (Array.getElem_mem _)⟩)

@[simp] theorem maxArr_eq_zero {xs : Array Nat} :
    maxArr xs = 0 ↔ ∀ x ∈ xs, x = 0 := by
  constructor
  · intro h x hx
    have := le_maxArr hx
    omega
  · intro h
    exact Nat.eq_zero_of_le_zero (maxArr_le fun x hx => (h x hx).le)

def mkBVar (i : Nat) : Data :=
  mk (mixHash 7 (Hashable.hash i)) (i + 1) 0 false false

def mkFVar (i : Nat) : Data :=
  mk (mixHash 13 (Hashable.hash i)) 0 0 true false

def mkSort (l : FLevel) : Data :=
  mk (mixHash 11 (Hashable.hash l)) 0 0 false l.hasParam

def mkConst (pos : Nat) (ls : Array FLevel) : Data :=
  mk (mixHash 5 (levelsHash (Hashable.hash pos) ls)) 0 0 false (ls.any FLevel.hasParam)

def mkIndHead (pos s : Nat) (ls : Array FLevel) : Data :=
  mk (mixHash 19 (levelsHash (mixHash (Hashable.hash pos) (Hashable.hash s)) ls)) 0 0 false
    (ls.any FLevel.hasParam)

def mkCtorHead (pos s c : Nat) (ls : Array FLevel) : Data :=
  mk (mixHash 23 (levelsHash (mixHash (Hashable.hash pos) (mixHash (Hashable.hash s) (Hashable.hash c))) ls))
    0 0 false (ls.any FLevel.hasParam)

def mkRecrHead (pos s : Nat) (ls : Array FLevel) (l : FLevel) : Data :=
  mk (mixHash 29 (levelsHash (mixHash (Hashable.hash pos) (mixHash (Hashable.hash s) (Hashable.hash l))) ls))
    0 0 false (ls.any FLevel.hasParam || l.hasParam)

def mkQuotData (pos : Nat) (l : FLevel) (α r : Data) : Data :=
  mkApp (mkApp (mk (mixHash 31 (mixHash (Hashable.hash pos) (Hashable.hash l))) 0 0 false l.hasParam) α) r

def mkQuotMkData (pos : Nat) (l : FLevel) (α r a : Data) : Data :=
  mkApp (mkApp (mkApp (mk (mixHash 37 (mixHash (Hashable.hash pos) (Hashable.hash l))) 0 0 false l.hasParam) α) r) a

def mkQuotLiftData (pos : Nat) (l₁ l₂ : FLevel) (α r β f h a : Data) : Data :=
  mkApp (mkApp (mkApp (mkApp (mkApp (mkApp
    (mk (mixHash 41 (mixHash (Hashable.hash pos) (mixHash (Hashable.hash l₁) (Hashable.hash l₂)))) 0 0 false
      (l₁.hasParam || l₂.hasParam)) α) r) β) f) h) a

def mkQuotIndData (pos : Nat) (l : FLevel) (α r β f a : Data) : Data :=
  mkApp (mkApp (mkApp (mkApp (mkApp
    (mk (mixHash 43 (mixHash (Hashable.hash pos) (Hashable.hash l))) 0 0 false l.hasParam) α) r) β) f) a

def mkProjData (pos s idx : Nat) (e : Data) : Data :=
  mkApp (mk (mixHash 47 (mixHash (Hashable.hash pos) (mixHash (Hashable.hash s) (Hashable.hash idx)))) 0 0 false false) e

def mkNatLit (num : Nat) : Data :=
  mk (mixHash 3 (Hashable.hash num)) 0 0 false false

def mkStrLit (str : String) : Data :=
  mk (mixHash 3 (Hashable.hash str)) 0 0 false false

end Data

structure FExprMeta where
  data : Data
  fvarRange : Nat

namespace FExprMeta

def mkBVar (i : Nat) : FExprMeta := ⟨Data.mkBVar i, 0⟩
def mkFVar (i : Nat) : FExprMeta := ⟨Data.mkFVar i, i + 1⟩
def mkSort (l : FLevel) : FExprMeta := ⟨Data.mkSort l, 0⟩
def mkConst (pos : Nat) (ls : Array FLevel) : FExprMeta := ⟨Data.mkConst pos ls, 0⟩
def mkIndHead (pos s : Nat) (ls : Array FLevel) : FExprMeta := ⟨Data.mkIndHead pos s ls, 0⟩
def mkCtorHead (pos s c : Nat) (ls : Array FLevel) : FExprMeta := ⟨Data.mkCtorHead pos s c ls, 0⟩
def mkRecrHead (pos s : Nat) (ls : Array FLevel) (l : FLevel) : FExprMeta := ⟨Data.mkRecrHead pos s ls l, 0⟩
def mkNatLit (num : Nat) : FExprMeta := ⟨Data.mkNatLit num, 0⟩
def mkStrLit (str : String) : FExprMeta := ⟨Data.mkStrLit str, 0⟩

def mkApp (f a : FExprMeta) : FExprMeta :=
  ⟨Data.mkApp f.data a.data, max f.fvarRange a.fvarRange⟩

def mkBinder (t b : FExprMeta) : FExprMeta :=
  ⟨Data.mkBinder t.data b.data, max t.fvarRange b.fvarRange⟩

def mkLet (t v b : FExprMeta) : FExprMeta :=
  ⟨Data.mkLet t.data v.data b.data, max t.fvarRange (max v.fvarRange b.fvarRange)⟩

def mkQuot (pos : Nat) (l : FLevel) (α r : FExprMeta) : FExprMeta :=
  ⟨Data.mkQuotData pos l α.data r.data, max (max 0 α.fvarRange) r.fvarRange⟩

def mkQuotMk (pos : Nat) (l : FLevel) (α r a : FExprMeta) : FExprMeta :=
  ⟨Data.mkQuotMkData pos l α.data r.data a.data,
    max (max (max 0 α.fvarRange) r.fvarRange) a.fvarRange⟩

def mkQuotLift (pos : Nat) (l₁ l₂ : FLevel) (α r β f h a : FExprMeta) : FExprMeta :=
  ⟨Data.mkQuotLiftData pos l₁ l₂ α.data r.data β.data f.data h.data a.data,
    max (max (max (max (max (max 0 α.fvarRange) r.fvarRange) β.fvarRange) f.fvarRange) h.fvarRange)
      a.fvarRange⟩

def mkQuotInd (pos : Nat) (l : FLevel) (α r β f a : FExprMeta) : FExprMeta :=
  ⟨Data.mkQuotIndData pos l α.data r.data β.data f.data a.data,
    max (max (max (max (max 0 α.fvarRange) r.fvarRange) β.fvarRange) f.fvarRange) a.fvarRange⟩

def mkProj (pos s idx : Nat) (e : FExprMeta) : FExprMeta :=
  ⟨Data.mkProjData pos s idx e.data, max 0 e.fvarRange⟩

theorem mkApp_data (f a : FExprMeta) : (mkApp f a).data = Data.mkApp f.data a.data := rfl

theorem mkApp_fvarRange (f a : FExprMeta) :
    (mkApp f a).fvarRange = max f.fvarRange a.fvarRange := rfl

theorem foldl_mkApp_data {α : Type _} (init : FExprMeta) (xs : Array α) (f : α → FExprMeta) :
    (xs.foldl (fun acc x => mkApp acc (f x)) init).data =
      xs.foldl (fun d x => Data.mkApp d (f x).data) init.data := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  generalize xs.toList = l
  induction l generalizing init with
  | nil => rfl
  | cons x l ih => exact ih (mkApp init (f x))

theorem foldl_mkApp_fvarRange {α : Type _} (init : FExprMeta) (xs : Array α) (f : α → FExprMeta) :
    (xs.foldl (fun acc x => mkApp acc (f x)) init).fvarRange =
      xs.foldl (fun m x => max m (f x).fvarRange) init.fvarRange := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  generalize xs.toList = l
  induction l generalizing init with
  | nil => rfl
  | cons x l ih => exact ih (mkApp init (f x))

end FExprMeta

/-- The positions a string literal expands through -/
structure StrPos where
  nat : Nat
  list : Nat
  char : Nat
  ofNat : Nat
  ofList : Nat
deriving DecidableEq, Hashable, Repr, Inhabited

section

private theorem fexpr_lt_add_right {a b c : Nat} (h : a < b) : a < b + c :=
  Nat.lt_of_lt_of_le h (Nat.le_add_right b c)

private theorem fexpr_lt_add_self {a b : Nat} (h : 0 < a) : b < a + b :=
  Nat.lt_add_of_pos_left h

private theorem fexpr_lt_of_lt_add {a b c : Nat} (h : a < b) : a < c + b :=
  Nat.lt_of_lt_of_le h (Nat.le_add_left b c)

local macro_rules
  | `(tactic| decreasing_trivial) =>
    `(tactic| (
      try (apply Nat.lt_trans (Array.sizeOf_lt_of_mem (by assumption)))
      repeat first
        | exact fexpr_lt_add_self (by repeat (first | exact Nat.zero_lt_one | apply Nat.add_pos_left))
        | exact fexpr_lt_of_lt_add (Nat.lt_succ_self _)
        | apply fexpr_lt_add_right))

inductive FExpr where
  | bvar (i : Nat)
  | fvar (i : Nat)
  | sort (l : FLevel)
  | const (pos : Nat) (ls : Array (FLevel))
  | ind (pos s : Nat) (ls : Array (FLevel)) (ps is : Array (FExpr))
  | ctor (pos s c : Nat) (ls : Array (FLevel)) (ps fds recFds : Array (FExpr))
  | recr (pos s : Nat) (ls : Array (FLevel)) (l : FLevel) (ps ms mins is : Array (FExpr))
    (maj : FExpr)
  | quot (pos : Nat) (l : FLevel) (α r : FExpr)
  | quotMk (pos : Nat) (l : FLevel) (α r a : FExpr)
  | quotLift (pos : Nat) (l₁ l₂ : FLevel) (α r β f h a : FExpr)
  | quotInd (pos : Nat) (l : FLevel) (α r β f a : FExpr)
  | proj (pos s idx : Nat) (e : FExpr)
  | app (f a : FExpr)
  | lam (t b : FExpr)
  | forallE (t b : FExpr)
  | letE (t v b : FExpr)
  | natLit (nat num : Nat)
  | strLit (pos : StrPos) (str : String)
with
  @[computed_field] cached : FExpr → FExprMeta
    | .bvar i => FExprMeta.mkBVar i
    | .fvar i => FExprMeta.mkFVar i
    | .sort l => FExprMeta.mkSort l
    | .const pos ls => FExprMeta.mkConst pos ls
    | .ind pos s ls ps is =>
      Array.foldl (fun acc x => FExprMeta.mkApp acc (cached x))
        (Array.foldl (fun acc x => FExprMeta.mkApp acc (cached x))
          (FExprMeta.mkIndHead pos s ls) ps 0 ps.size) is 0 is.size
    | .ctor pos s c ls ps fds recFds =>
      Array.foldl (fun acc x => FExprMeta.mkApp acc (cached x))
        (Array.foldl (fun acc x => FExprMeta.mkApp acc (cached x))
          (Array.foldl (fun acc x => FExprMeta.mkApp acc (cached x))
            (FExprMeta.mkCtorHead pos s c ls) ps 0 ps.size) fds 0 fds.size) recFds 0 recFds.size
    | .recr pos s ls l ps ms mins is maj =>
      FExprMeta.mkApp
        (Array.foldl (fun acc x => FExprMeta.mkApp acc (cached x))
          (Array.foldl (fun acc x => FExprMeta.mkApp acc (cached x))
            (Array.foldl (fun acc x => FExprMeta.mkApp acc (cached x))
              (Array.foldl (fun acc x => FExprMeta.mkApp acc (cached x))
                (FExprMeta.mkRecrHead pos s ls l) ps 0 ps.size) ms 0 ms.size) mins 0 mins.size)
          is 0 is.size)
        (cached maj)
    | .quot pos l α r => FExprMeta.mkQuot pos l (cached α) (cached r)
    | .quotMk pos l α r a => FExprMeta.mkQuotMk pos l (cached α) (cached r) (cached a)
    | .quotLift pos l₁ l₂ α r β f h a =>
      FExprMeta.mkQuotLift pos l₁ l₂ (cached α) (cached r) (cached β) (cached f) (cached h) (cached a)
    | .quotInd pos l α r β f a =>
      FExprMeta.mkQuotInd pos l (cached α) (cached r) (cached β) (cached f) (cached a)
    | .proj pos s idx e => FExprMeta.mkProj pos s idx (cached e)
    | .app f a => FExprMeta.mkApp (cached f) (cached a)
    | .lam t b => FExprMeta.mkBinder (cached t) (cached b)
    | .forallE t b => FExprMeta.mkBinder (cached t) (cached b)
    | .letE t v b => FExprMeta.mkLet (cached t) (cached v) (cached b)
    | .natLit _ num => FExprMeta.mkNatLit num
    | .strLit _ str => FExprMeta.mkStrLit str

end

instance : Inhabited FExpr := ⟨.bvar 0⟩

namespace FExpr

@[inline] def data (e : FExpr) : Data := e.cached.data

@[inline] def fvarRange (e : FExpr) : Nat := e.cached.fvarRange

@[match_pattern] def appList (f : FExpr) (args : List FExpr) : FExpr :=
  args.foldl .app f

@[simp] theorem appList_nil (f : FExpr) : f.appList [] = f := rfl

@[simp] theorem appList_cons (f a : FExpr) (args : List FExpr) :
    f.appList (a :: args) = (f.app a).appList args := rfl

@[simp] theorem data_bvar (i : Nat) :
    (bvar i).data = .mk (mixHash 7 (hash i)) (i + 1) 0 false false := by
  simp [data, cached, FExprMeta.mkBVar, Data.mkBVar]

@[simp] theorem data_fvar (i : Nat) :
    (fvar i).data = .mk (mixHash 13 (hash i)) 0 0 true false := by
  simp [data, cached, FExprMeta.mkFVar, Data.mkFVar]

@[simp] theorem data_sort (l : FLevel) :
    (sort l).data = .mk (mixHash 11 (hash l)) 0 0 false l.hasParam := by
  simp [data, cached, FExprMeta.mkSort, Data.mkSort]

@[simp] theorem data_const (pos : Nat) (ls : Array (FLevel)) :
    (const pos ls).data =
      .mk (mixHash 5 (Data.levelsHash (hash pos) ls)) 0 0 false (ls.any FLevel.hasParam) := by
  simp [data, cached, FExprMeta.mkConst, Data.mkConst]

@[simp] theorem data_ind (pos s : Nat) (ls : Array (FLevel)) (ps is : Array (FExpr)) :
    (ind pos s ls ps is).data =
      Data.mkArr (mixHash 19 (Data.levelsHash (mixHash (hash pos) (hash s)) ls))
        (ls.any FLevel.hasParam) (ps.map data ++ is.map data) := by
  simp only [data, cached, FExprMeta.foldl_mkApp_data, FExprMeta.mkIndHead, Data.mkIndHead]
  simp only [Data.mkArr, Array.foldl_append, Array.foldl_map]
  rfl

@[simp] theorem data_ctor (pos s c : Nat) (ls : Array (FLevel))
    (ps fds recFds : Array (FExpr)) :
    (ctor pos s c ls ps fds recFds).data =
      Data.mkArr (mixHash 23 (Data.levelsHash (mixHash (hash pos) (mixHash (hash s) (hash c))) ls))
        (ls.any FLevel.hasParam)
        (ps.map data ++ fds.map data ++ recFds.map data) := by
  simp only [data, cached, FExprMeta.foldl_mkApp_data, FExprMeta.mkCtorHead, Data.mkCtorHead]
  simp only [Data.mkArr, Array.foldl_append, Array.foldl_map]
  rfl

@[simp] theorem data_recr (pos s : Nat) (ls : Array (FLevel)) (l : FLevel)
    (ps ms mins is : Array (FExpr)) (maj : FExpr) :
    (recr pos s ls l ps ms mins is maj).data =
      Data.mkArr (mixHash 29 (Data.levelsHash (mixHash (hash pos) (mixHash (hash s) (hash l))) ls))
        (ls.any FLevel.hasParam || l.hasParam)
        (ps.map data ++ ms.map data ++ mins.map data ++ is.map data ++
          #[maj.data]) := by
  simp only [data, cached, FExprMeta.mkApp_data, FExprMeta.foldl_mkApp_data, FExprMeta.mkRecrHead,
    Data.mkRecrHead]
  simp [Data.mkArr, Array.foldl_map, -Array.size_map]
  rfl

@[simp] theorem data_quot (pos : Nat) (l : FLevel) (α r : FExpr) :
    (quot pos l α r).data =
      Data.mkArr (mixHash 31 (mixHash (hash pos) (hash l))) l.hasParam #[α.data, r.data] := by
  simp [data, cached, FExprMeta.mkQuot, Data.mkQuotData]
  rfl

@[simp] theorem data_quotMk (pos : Nat) (l : FLevel) (α r a : FExpr) :
    (quotMk pos l α r a).data =
      Data.mkArr (mixHash 37 (mixHash (hash pos) (hash l))) l.hasParam
        #[α.data, r.data, a.data] := by
  simp [data, cached, FExprMeta.mkQuotMk, Data.mkQuotMkData]
  rfl

@[simp] theorem data_quotLift (pos : Nat) (l₁ l₂ : FLevel) (α r β f h a : FExpr) :
    (quotLift pos l₁ l₂ α r β f h a).data =
      Data.mkArr (mixHash 41 (mixHash (hash pos) (mixHash (hash l₁) (hash l₂))))
        (l₁.hasParam || l₂.hasParam) #[α.data, r.data, β.data, f.data, h.data, a.data] := by
  simp [data, cached, FExprMeta.mkQuotLift, Data.mkQuotLiftData]
  rfl

@[simp] theorem data_quotInd (pos : Nat) (l : FLevel) (α r β f a : FExpr) :
    (quotInd pos l α r β f a).data =
      Data.mkArr (mixHash 43 (mixHash (hash pos) (hash l))) l.hasParam
        #[α.data, r.data, β.data, f.data, a.data] := by
  simp [data, cached, FExprMeta.mkQuotInd, Data.mkQuotIndData]
  rfl

@[simp] theorem data_proj (pos s idx : Nat) (e : FExpr) :
    (proj pos s idx e).data =
      Data.mkArr (mixHash 47 (mixHash (hash pos) (mixHash (hash s) (hash idx)))) false #[e.data] := by
  simp [data, cached, FExprMeta.mkProj, Data.mkProjData]
  rfl

@[simp] theorem data_app (f a : FExpr) : (app f a).data = Data.mkApp f.data a.data := by
  simp [data, cached, FExprMeta.mkApp]

@[simp] theorem data_lam (t b : FExpr) : (lam t b).data = Data.mkBinder t.data b.data := by
  simp [data, cached, FExprMeta.mkBinder]

@[simp] theorem data_forallE (t b : FExpr) :
    (forallE t b).data = Data.mkBinder t.data b.data := by
  simp [data, cached, FExprMeta.mkBinder]

@[simp] theorem data_letE (t v b : FExpr) :
    (letE t v b).data = Data.mkLet t.data v.data b.data := by
  simp [data, cached, FExprMeta.mkLet]

@[simp] theorem data_natLit (nat num : Nat) :
    (natLit nat num).data = .mk (mixHash 3 (hash num)) 0 0 false false := by
  simp [data, cached, FExprMeta.mkNatLit, Data.mkNatLit]

@[simp] theorem fvarRange_bvar (i : Nat) : (bvar i).fvarRange = 0 := by
  simp [fvarRange, cached, FExprMeta.mkBVar]

@[simp] theorem fvarRange_sort (l : FLevel) : (sort l).fvarRange = 0 := by
  simp [fvarRange, cached, FExprMeta.mkSort]

@[simp] theorem fvarRange_const (pos : Nat) (ls : Array FLevel) : (const pos ls).fvarRange = 0 := by
  simp [fvarRange, cached, FExprMeta.mkConst]

@[simp] theorem fvarRange_natLit (nat num : Nat) : (natLit nat num).fvarRange = 0 := by
  simp [fvarRange, cached, FExprMeta.mkNatLit]

@[simp] theorem fvarRange_strLit (pos : StrPos) (str : String) :
    (strLit pos str).fvarRange = 0 := by
  simp [fvarRange, cached, FExprMeta.mkStrLit]

@[simp] theorem fvarRange_fvar (i : Nat) : (fvar i).fvarRange = i + 1 := by
  simp [fvarRange, cached, FExprMeta.mkFVar]

@[simp] theorem fvarRange_ind (pos s : Nat) (ls : Array FLevel) (ps is : Array FExpr) :
    (ind pos s ls ps is).fvarRange = Data.maxArr (ps.map fvarRange ++ is.map fvarRange) := by
  simp only [fvarRange, cached, FExprMeta.foldl_mkApp_fvarRange, FExprMeta.mkIndHead]
  simp only [Data.maxArr, Array.foldl_append, Array.foldl_map]
  rfl

@[simp] theorem fvarRange_ctor (pos s c : Nat) (ls : Array FLevel) (ps fds recFds : Array FExpr) :
    (ctor pos s c ls ps fds recFds).fvarRange =
      Data.maxArr (ps.map fvarRange ++ fds.map fvarRange ++ recFds.map fvarRange) := by
  simp only [fvarRange, cached, FExprMeta.foldl_mkApp_fvarRange, FExprMeta.mkCtorHead]
  simp only [Data.maxArr, Array.foldl_append, Array.foldl_map]
  rfl

@[simp] theorem fvarRange_recr (pos s : Nat) (ls : Array FLevel) (l : FLevel)
    (ps ms mins is : Array FExpr) (maj : FExpr) :
    (recr pos s ls l ps ms mins is maj).fvarRange =
      Data.maxArr (ps.map fvarRange ++ ms.map fvarRange ++ mins.map fvarRange ++
        is.map fvarRange ++ #[maj.fvarRange]) := by
  simp only [fvarRange, cached, FExprMeta.mkApp_fvarRange, FExprMeta.foldl_mkApp_fvarRange,
    FExprMeta.mkRecrHead]
  simp [Data.maxArr, Array.foldl_map, -Array.size_map]
  rfl

@[simp] theorem fvarRange_quot (pos : Nat) (l : FLevel) (α r : FExpr) :
    (quot pos l α r).fvarRange = Data.maxArr #[α.fvarRange, r.fvarRange] := by
  simp only [fvarRange, cached, FExprMeta.mkQuot]
  rfl

@[simp] theorem fvarRange_quotMk (pos : Nat) (l : FLevel) (α r a : FExpr) :
    (quotMk pos l α r a).fvarRange = Data.maxArr #[α.fvarRange, r.fvarRange, a.fvarRange] := by
  simp only [fvarRange, cached, FExprMeta.mkQuotMk]
  rfl

@[simp] theorem fvarRange_quotLift (pos : Nat) (l₁ l₂ : FLevel) (α r β f h a : FExpr) :
    (quotLift pos l₁ l₂ α r β f h a).fvarRange =
      Data.maxArr #[α.fvarRange, r.fvarRange, β.fvarRange, f.fvarRange, h.fvarRange,
        a.fvarRange] := by
  simp only [fvarRange, cached, FExprMeta.mkQuotLift]
  rfl

@[simp] theorem fvarRange_quotInd (pos : Nat) (l : FLevel) (α r β f a : FExpr) :
    (quotInd pos l α r β f a).fvarRange =
      Data.maxArr #[α.fvarRange, r.fvarRange, β.fvarRange, f.fvarRange, a.fvarRange] := by
  simp only [fvarRange, cached, FExprMeta.mkQuotInd]
  rfl

@[simp] theorem fvarRange_proj (pos s idx : Nat) (e : FExpr) :
    (proj pos s idx e).fvarRange = Data.maxArr #[e.fvarRange] := by
  simp only [fvarRange, cached, FExprMeta.mkProj]
  rfl

@[simp] theorem fvarRange_app (f a : FExpr) :
    (app f a).fvarRange = max f.fvarRange a.fvarRange := by
  simp [fvarRange, cached, FExprMeta.mkApp]

@[simp] theorem fvarRange_lam (t b : FExpr) :
    (lam t b).fvarRange = max t.fvarRange b.fvarRange := by
  simp [fvarRange, cached, FExprMeta.mkBinder]

@[simp] theorem fvarRange_forallE (t b : FExpr) :
    (forallE t b).fvarRange = max t.fvarRange b.fvarRange := by
  simp [fvarRange, cached, FExprMeta.mkBinder]

@[simp] theorem fvarRange_letE (t v b : FExpr) :
    (letE t v b).fvarRange = max t.fvarRange (max v.fvarRange b.fvarRange) := by
  simp [fvarRange, cached, FExprMeta.mkLet]

theorem fvarRange_mem_map {xs : Array FExpr} {i : Nat} (h : i < xs.size) :
    xs[i].fvarRange ∈ xs.map fvarRange :=
  Array.mem_map.mpr ⟨_, Array.getElem_mem h, rfl⟩

theorem data_mem_map {xs : Array FExpr} {i : Nat} (h : i < xs.size) :
    xs[i].data ∈ xs.map data :=
  Array.mem_map.mpr ⟨_, Array.getElem_mem h, rfl⟩

theorem hasFVar_eq_false_iff (fe : FExpr) :
    fe.data.hasFVar = false ↔ fe.fvarRange = 0 := by
  induction fe using FExpr.rec
      (motive_2 := fun es => ∀ e ∈ es, e.data.hasFVar = false ↔ e.fvarRange = 0)
      (motive_3 := fun es => ∀ e ∈ es, e.data.hasFVar = false ↔ e.fvarRange = 0) <;>
    simp_all [Data.hasFVar_mk, Data.hasFVar_mkApp, Data.hasFVar_mkBinder,
      Data.hasFVar_mkLet, Data.hasFVar_mkArr_eq_false, or_imp, forall_and, and_assoc]
  case strLit => simp [data, cached, FExprMeta.mkStrLit, Data.mkStrLit, Data.hasFVar_mk]
  case cons head tail ih₁ ih₂ e he =>
    rcases he with rfl | he
    · exact ih₁
    · exact ih₂ e he

def listDecEqOf {α : Type _} : (xs ys : List α) → (∀ x ∈ xs, ∀ y, Decidable (x = y)) →
    Decidable (xs = ys)
  | [], [], _ => isTrue rfl
  | [], _ :: _, _ => isFalse nofun
  | _ :: _, [], _ => isFalse nofun
  | x :: xs, y :: ys, f =>
    match f x (List.mem_cons_self ..) y, listDecEqOf xs ys fun x hx y => f x (List.mem_cons_of_mem _ hx) y with
    | isTrue h₁, isTrue h₂ => isTrue (h₁ ▸ h₂ ▸ rfl)
    | isFalse h₁, _ => isFalse fun h => h₁ (List.cons.inj h).1
    | _, isFalse h₂ => isFalse fun h => h₂ (List.cons.inj h).2

def arrDecEqOf {α : Type _} (xs ys : Array α) (f : ∀ x ∈ xs, ∀ y, Decidable (x = y)) :
    Decidable (xs = ys) :=
  match listDecEqOf xs.toList ys.toList fun x hx y => f x (Array.mem_def.mpr hx) y with
  | isTrue h => isTrue (Array.toList_inj.mp h)
  | isFalse h => isFalse fun h' => h (h' ▸ rfl)

run_meta Lean.mkCasesOnSameCtor `Metalean.Checker.Fast.FExpr.match_on_same_ctor ``FExpr

def decOfEq {P Q : Prop} (h : P = Q) [Decidable Q] : Decidable P :=
  decidable_of_decidable_of_eq h.symm

abbrev EqM := StateM (Option (Std.HashSet (USize × USize)))

unsafe def eqSeen (a b : FExpr) : EqM Bool := do
  if isExclusiveUnsafe a || isExclusiveUnsafe b then return false
  let key := (ptrAddrUnsafe a, ptrAddrUnsafe b)
  if (← get).any (·.contains key) then return true
  modify fun s => some ((s.getD ∅).insert key)
  return false

mutual

unsafe def eqCached (root : Bool) (a b : FExpr) : EqM Bool := do
  if ptrAddrUnsafe a == ptrAddrUnsafe b then return true
  if a.data.hash != b.data.hash then return false
  if a.ctorIdx != b.ctorIdx then return false
  match a, b with
  | .bvar i₁, .bvar i₂ | .fvar i₁, .fvar i₂ => return i₁ == i₂
  | .natLit p₁ n₁, .natLit p₂ n₂ => return n₁ == n₂ && p₁ == p₂
  | .strLit p₁ s₁, .strLit p₂ s₂ => return s₁ == s₂ && p₁ == p₂
  | .sort l₁, .sort l₂ => return l₁ == l₂
  | _, _ => pure ()
  if !root && (← eqSeen a b) then return true
  eqCore a b

unsafe def eqArrayFrom (xs ys : Array FExpr) : Nat → EqM Bool
  | 0 => pure true
  | i + 1 => do
    unless ← eqCached false xs[i]! ys[i]! do return false
    eqArrayFrom xs ys i

unsafe def eqArray (xs ys : Array FExpr) : EqM Bool := do
  if ptrAddrUnsafe xs == ptrAddrUnsafe ys then return true
  unless xs.size == ys.size do return false
  eqArrayFrom xs ys xs.size

unsafe def eqCore : FExpr → FExpr → EqM Bool
  | .const p₁ ls₁, .const p₂ ls₂ => pure (p₁ == p₂ && ls₁ == ls₂)
  | .ind p₁ s₁ ls₁ ps₁ is₁, .ind p₂ s₂ ls₂ ps₂ is₂ => do
    pure ((← eqArray is₁ is₂) && (← eqArray ps₁ ps₂) && p₁ == p₂ && s₁ == s₂ && ls₁ == ls₂)
  | .ctor p₁ s₁ c₁ ls₁ ps₁ fds₁ rs₁, .ctor p₂ s₂ c₂ ls₂ ps₂ fds₂ rs₂ => do
    pure ((← eqArray rs₁ rs₂) && (← eqArray fds₁ fds₂) && (← eqArray ps₁ ps₂) &&
      p₁ == p₂ && s₁ == s₂ && c₁ == c₂ && ls₁ == ls₂)
  | .recr p₁ s₁ ls₁ l₁ ps₁ ms₁ mins₁ is₁ maj₁, .recr p₂ s₂ ls₂ l₂ ps₂ ms₂ mins₂ is₂ maj₂ => do
    pure ((← eqCached false maj₁ maj₂) && (← eqArray is₁ is₂) && (← eqArray mins₁ mins₂) &&
      (← eqArray ms₁ ms₂) && (← eqArray ps₁ ps₂) &&
      p₁ == p₂ && s₁ == s₂ && ls₁ == ls₂ && l₁ == l₂)
  | .quot p₁ l₁ α₁ r₁, .quot p₂ l₂ α₂ r₂ => do
    pure ((← eqCached false r₁ r₂) && (← eqCached false α₁ α₂) && p₁ == p₂ && l₁ == l₂)
  | .quotMk p₁ l₁ α₁ r₁ a₁, .quotMk p₂ l₂ α₂ r₂ a₂ => do
    pure ((← eqCached false a₁ a₂) && (← eqCached false r₁ r₂) && (← eqCached false α₁ α₂) &&
      p₁ == p₂ && l₁ == l₂)
  | .quotLift p₁ u₁ v₁ α₁ r₁ β₁ f₁ h₁ a₁, .quotLift p₂ u₂ v₂ α₂ r₂ β₂ f₂ h₂ a₂ => do
    pure ((← eqCached false a₁ a₂) && (← eqCached false h₁ h₂) && (← eqCached false f₁ f₂) &&
      (← eqCached false β₁ β₂) && (← eqCached false r₁ r₂) && (← eqCached false α₁ α₂) &&
      p₁ == p₂ && u₁ == u₂ && v₁ == v₂)
  | .quotInd p₁ l₁ α₁ r₁ β₁ f₁ a₁, .quotInd p₂ l₂ α₂ r₂ β₂ f₂ a₂ => do
    pure ((← eqCached false a₁ a₂) && (← eqCached false f₁ f₂) && (← eqCached false β₁ β₂) &&
      (← eqCached false r₁ r₂) && (← eqCached false α₁ α₂) && p₁ == p₂ && l₁ == l₂)
  | .proj p₁ s₁ i₁ e₁, .proj p₂ s₂ i₂ e₂ => do
    pure ((← eqCached false e₁ e₂) && p₁ == p₂ && s₁ == s₂ && i₁ == i₂)
  | .app f₁ a₁, .app f₂ a₂ => do
    unless ← eqCached false a₁ a₂ do return false
    eqSpine f₁ f₂
  | .lam t₁ b₁, .lam t₂ b₂ | .forallE t₁ b₁, .forallE t₂ b₂ => do
    pure ((← eqCached false t₁ t₂) && (← eqCached false b₁ b₂))
  | .letE t₁ v₁ b₁, .letE t₂ v₂ b₂ => do
    pure ((← eqCached false t₁ t₂) && (← eqCached false v₁ v₂) && (← eqCached false b₁ b₂))
  | _, _ => pure false

unsafe def eqSpine : FExpr → FExpr → EqM Bool
  | .app f₁ a₁, .app f₂ a₂ => do
    unless ← eqCached false a₁ a₂ do return false
    eqSpine f₁ f₂
  | .app _ _, _ => pure false
  | f₁, f₂ => eqCached false f₁ f₂

end

unsafe def decEqShared (a b : FExpr) : Decidable (a = b) :=
  if ptrEq a b then isTrue lcProof
  else if a.data.hash != b.data.hash then isFalse lcProof
  else
    let same : Bool := Id.run ((eqCached true a b).run' none)
    if same then isTrue lcProof else isFalse lcProof

@[inline]
unsafe def withPtrEqImpl (a b : FExpr) (k : Unit → Bool) (h : a = b → k () = true) : Bool :=
  withPtrEqUnsafe a b k h

@[implemented_by withPtrEqImpl]
def withPtrEq (a b : FExpr) (k : Unit → Bool) (_h : a = b → k () = true) : Bool :=
  k ()

section

theorem sizeOf_pos_fexpr (a : FExpr) : 0 < sizeOf a := by
  cases a <;> exact by repeat (first | exact Nat.zero_lt_one | apply Nat.add_pos_left)

private theorem le_of_lt_le_succ {x y n : Nat} (h1 : x < y) (h2 : y ≤ n + 1) : x ≤ n :=
  Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h1 h2)

local syntax "sub_le" : tactic
local macro_rules
  | `(tactic| sub_le) =>
    `(tactic| (
      refine le_of_lt_le_succ ?_ (by assumption)
      try (apply Nat.lt_trans (Array.sizeOf_lt_of_mem (by assumption)))
      try simp only [FExpr.ind.sizeOf_spec, FExpr.ctor.sizeOf_spec, FExpr.recr.sizeOf_spec]
      repeat first
        | exact fexpr_lt_add_self (by repeat (first | exact Nat.zero_lt_one | apply Nat.add_pos_left))
        | exact fexpr_lt_of_lt_add (Nat.lt_succ_self _)
        | apply fexpr_lt_add_right))

def decEqFuel : (n : Nat) → (a b : FExpr) → sizeOf a ≤ n → Decidable (a = b)
  | 0, a, _, h => absurd (Nat.lt_of_lt_of_le (sizeOf_pos_fexpr a) h) (Nat.lt_irrefl 0)
  | n + 1, a, b, h =>
    if hh : a.data.hash ≠ b.data.hash then isFalse fun e => hh (e ▸ rfl)
    else if hc : a.ctorIdx = b.ctorIdx then
      match_on_same_ctor (motive := fun a b _ => sizeOf a ≤ n + 1 → Decidable (a = b)) a b hc
      (fun _ _ _ => decOfEq (bvar.injEq ..))
      (fun _ _ _ => decOfEq (fvar.injEq ..))
      (fun _ _ _ => decOfEq (sort.injEq ..))
      (fun _ _ _ _ _ => decOfEq (const.injEq ..))
      (fun _ _ _ ps₁ is₁ _ _ _ ps₂ is₂ _ =>
        have hps := arrDecEqOf ps₁ ps₂ fun x _ y => decEqFuel n x y (by sub_le)
        have his := arrDecEqOf is₁ is₂ fun x _ y => decEqFuel n x y (by sub_le)
        decOfEq (ind.injEq ..))
      (fun _ _ _ _ ps₁ fds₁ recFds₁ _ _ _ _ ps₂ fds₂ recFds₂ _ =>
        have hps := arrDecEqOf ps₁ ps₂ fun x _ y => decEqFuel n x y (by sub_le)
        have hfds := arrDecEqOf fds₁ fds₂ fun x _ y => decEqFuel n x y (by sub_le)
        have hrecFds := arrDecEqOf recFds₁ recFds₂ fun x _ y => decEqFuel n x y (by sub_le)
        decOfEq (ctor.injEq ..))
      (fun _ _ _ _ ps₁ ms₁ mins₁ is₁ maj₁ _ _ _ _ ps₂ ms₂ mins₂ is₂ maj₂ _ =>
        have hps := arrDecEqOf ps₁ ps₂ fun x _ y => decEqFuel n x y (by sub_le)
        have hms := arrDecEqOf ms₁ ms₂ fun x _ y => decEqFuel n x y (by sub_le)
        have hmins := arrDecEqOf mins₁ mins₂ fun x _ y => decEqFuel n x y (by sub_le)
        have his := arrDecEqOf is₁ is₂ fun x _ y => decEqFuel n x y (by sub_le)
        have hmaj := decEqFuel n maj₁ maj₂ (by sub_le)
        decOfEq (recr.injEq ..))
      (fun _ _ α₁ r₁ _ _ α₂ r₂ _ =>
        have hα := decEqFuel n α₁ α₂ (by sub_le)
        have hr := decEqFuel n r₁ r₂ (by sub_le)
        decOfEq (quot.injEq ..))
      (fun _ _ α₁ r₁ a₁ _ _ α₂ r₂ a₂ _ =>
        have hα := decEqFuel n α₁ α₂ (by sub_le)
        have hr := decEqFuel n r₁ r₂ (by sub_le)
        have ha := decEqFuel n a₁ a₂ (by sub_le)
        decOfEq (quotMk.injEq ..))
      (fun _ _ _ α₁ r₁ β₁ f₁ h₁ a₁ _ _ _ α₂ r₂ β₂ f₂ h₂ a₂ _ =>
        have hα := decEqFuel n α₁ α₂ (by sub_le)
        have hr := decEqFuel n r₁ r₂ (by sub_le)
        have hβ := decEqFuel n β₁ β₂ (by sub_le)
        have hf := decEqFuel n f₁ f₂ (by sub_le)
        have hh := decEqFuel n h₁ h₂ (by sub_le)
        have ha := decEqFuel n a₁ a₂ (by sub_le)
        decOfEq (quotLift.injEq ..))
      (fun _ _ α₁ r₁ β₁ f₁ a₁ _ _ α₂ r₂ β₂ f₂ a₂ _ =>
        have hα := decEqFuel n α₁ α₂ (by sub_le)
        have hr := decEqFuel n r₁ r₂ (by sub_le)
        have hβ := decEqFuel n β₁ β₂ (by sub_le)
        have hf := decEqFuel n f₁ f₂ (by sub_le)
        have ha := decEqFuel n a₁ a₂ (by sub_le)
        decOfEq (quotInd.injEq ..))
      (fun _ _ _ e₁ _ _ _ e₂ _ =>
        have he := decEqFuel n e₁ e₂ (by sub_le)
        decOfEq (proj.injEq ..))
      (fun f₁ a₁ f₂ a₂ _ =>
        have hf := decEqFuel n f₁ f₂ (by sub_le)
        have ha := decEqFuel n a₁ a₂ (by sub_le)
        decOfEq (app.injEq ..))
      (fun t₁ b₁ t₂ b₂ _ =>
        have ht := decEqFuel n t₁ t₂ (by sub_le)
        have hb := decEqFuel n b₁ b₂ (by sub_le)
        decOfEq (lam.injEq ..))
      (fun t₁ b₁ t₂ b₂ _ =>
        have ht := decEqFuel n t₁ t₂ (by sub_le)
        have hb := decEqFuel n b₁ b₂ (by sub_le)
        decOfEq (forallE.injEq ..))
      (fun t₁ v₁ b₁ t₂ v₂ b₂ _ =>
        have ht := decEqFuel n t₁ t₂ (by sub_le)
        have hv := decEqFuel n v₁ v₂ (by sub_le)
        have hb := decEqFuel n b₁ b₂ (by sub_le)
        decOfEq (letE.injEq ..))
      (fun _ _ _ _ _ => decOfEq (natLit.injEq ..))
      (fun _ _ _ _ _ => decOfEq (strLit.injEq ..))
      h
    else isFalse fun e => hc (congrArg FExpr.ctorIdx e)

@[implemented_by decEqShared]
def decEq (a b : FExpr) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun () =>
  decEqFuel (sizeOf a) a b Nat.le.refl

end

def ptrEq (fe₁ fe₂ : FExpr) : Bool :=
  unsafe _root_.ptrEq fe₁ fe₂

instance : DecidableEq FExpr := decEq

instance : Hashable FExpr := ⟨fun e => e.data.hash⟩

end FExpr

namespace FExpr

def nat (n : Nat) : FExpr :=
  .ind n 0 #[] #[] #[]

def zero (n : Nat) : FExpr :=
  .ctor n 0 0 #[] #[] #[] #[]

def succ (n : Nat) (fe : FExpr) : FExpr :=
  .ctor n 0 1 #[] #[] #[] #[fe]

def bool (b : Nat) : FExpr :=
  .ind b 0 #[] #[] #[]

def boolLit (b : Nat) : Bool → FExpr
  | false => .ctor b 0 0 #[] #[] #[] #[]
  | true => .ctor b 0 1 #[] #[] #[] #[]

def char (c : Nat) : FExpr :=
  .ind c 0 #[] #[] #[]

def op₁ (pos : Nat) (fe : FExpr) : FExpr :=
  .app (.const pos #[]) fe

def op₂ (pos : Nat) (fe₁ fe₂ : FExpr) : FExpr :=
  .appList (.const pos #[]) [fe₁, fe₂]

def natArrow (n : Nat) : FExpr :=
  .forallE (nat n) (nat n)

def natArrow₂ (n : Nat) : FExpr :=
  .forallE (nat n) (natArrow n)

def charList (P : StrPos) : List Char → FExpr
  | [] => .ctor P.list 0 0 #[.zero] #[FExpr.char P.char] #[] #[]
  | c :: cs =>
    .ctor P.list 0 1 #[.zero] #[FExpr.char P.char] #[op₁ P.ofNat (.natLit P.nat c.toNat)]
      #[charList P cs]

def strLitExpand (P : StrPos) (str : String) : FExpr :=
  op₁ P.ofList (charList P str.toList)

judgement Denotes {ℓ : Nat} (E : Σ ζ, Env ζ) :
    (k : Nat) → (fe : FExpr) → {n : Nat} → (e : Expr E.1 ℓ n) → Prop where

  j < k
  ──────────────────── bvar {n k i j : Nat} (hi : i + j + 1 = n)
  Denotes E k (.bvar j) (.var ⟨i, by omega⟩ : Expr E.1 ℓ n)

  ──────────────────── fvar {n k i : Nat} (hi : i + k < n)
  Denotes E k (.fvar i) (.var ⟨i, by omega⟩ : Expr E.1 ℓ n)

  FLevel.Denotes l l'
  ──────────────────── sort {n k : Nat} {l : FLevel} {l' : RawLevel ℓ}
  Denotes E k (.sort l) (.sort ⟦l'⟧ : Expr E.1 ℓ n)

  E.1.lookup pos = some ⟨.const kind nlevels, η⟩
  ∀ i, FLevel.Denotes (ls[i.val]'(hls.symm ▸ i.isLt)) (ls' i)
  ──────────────────── const {n k pos : Nat} {kind : ConstKind} {nlevels : Nat}
    {η : Head E.1 (.const kind nlevels)} {ls : Array FLevel} {ls' : Fin nlevels → RawLevel ℓ}
    (hls : ls.size = nlevels)
  Denotes E k (.const pos ls) (.const η (⟦ls' ·⟧) : Expr E.1 ℓ n)

  E.1.lookup pos = some ⟨.inductive ι, η⟩
  s'.val = s
  ∀ i, FLevel.Denotes (ls[i.val]'(hls.symm ▸ i.isLt)) (ls' i)
  ∀ p, Denotes E k (ps[p.val]'(hps.symm ▸ p.isLt)) (ps' p)
  ∀ i, Denotes E k (is[i.val]'(his.symm ▸ i.isLt)) (is' i)
  ──────────────────── ind {n k pos s : Nat} {ι : IndSig} {η : Head E.1 (.inductive ι)}
    {s' : Fin ι.nsorts} {ls : Array FLevel} {ls' : Fin ι.nlevels → RawLevel ℓ}
    {ps is : Array FExpr} {ps' : Fin ι.nparams → Expr E.1 ℓ n}
    {is' : Fin (ι.nindices s') → Expr E.1 ℓ n} (hls : ls.size = ι.nlevels)
    (hps : ps.size = ι.nparams) (his : is.size = ι.nindices s')
  Denotes E k (.ind pos s ls ps is) (.ind η s' (⟦ls' ·⟧) ps' is')

  E.1.lookup pos = some ⟨.inductive ι, η⟩
  s'.val = s
  c'.val = c
  ∀ i, FLevel.Denotes (ls[i.val]'(hls.symm ▸ i.isLt)) (ls' i)
  ∀ p, Denotes E k (ps[p.val]'(hps.symm ▸ p.isLt)) (ps' p)
  ∀ i, Denotes E k (fds[i.val]'(hfds.symm ▸ i.isLt)) (fds' i)
  ∀ i, Denotes E k (recFds[i.val]'(hrecFds.symm ▸ i.isLt)) (recFds' i)
  ──────────────────── ctor {n k pos s c : Nat} {ι : IndSig} {η : Head E.1 (.inductive ι)}
    {s' : Fin ι.nsorts} {c' : Fin (ι.nctors s')} {ls : Array FLevel}
    {ls' : Fin ι.nlevels → RawLevel ℓ} {ps fds recFds : Array FExpr}
    {ps' : Fin ι.nparams → Expr E.1 ℓ n} {fds' : Fin (ι.ctors s' c').nfields → Expr E.1 ℓ n}
    {recFds' : Fin (ι.ctors s' c').nrecFields → Expr E.1 ℓ n} (hls : ls.size = ι.nlevels)
    (hps : ps.size = ι.nparams) (hfds : fds.size = (ι.ctors s' c').nfields)
    (hrecFds : recFds.size = (ι.ctors s' c').nrecFields)
  Denotes E k (.ctor pos s c ls ps fds recFds)
    (.ctor η s' c' (⟦ls' ·⟧) ps' fds' recFds')

  E.1.lookup pos = some ⟨.inductive ι, η⟩
  ι.nnested = 0
  s'.val = s
  ∀ i, FLevel.Denotes (ls[i.val]'(hls.symm ▸ i.isLt)) (ls' i)
  FLevel.Denotes l l'
  ∀ p, Denotes E k (ps[p.val]'(hps.symm ▸ p.isLt)) (ps' p)
  ∀ t : Fin ι.nsorts, Denotes E k (ms[t.val]'(hms.symm ▸ t.isLt)) (ms' (.inl t))
  ∀ (t : Fin ι.nsorts) (c : Fin (ι.nctors t)), Denotes E k
    (mins[(Fin.encodeSigma ι.nctors ⟨t, c⟩).val]'
      (hmins.symm ▸ (Fin.encodeSigma ι.nctors ⟨t, c⟩).isLt))
    (mins' (.inl t) c)
  ∀ i, Denotes E k (is[i.val]'(his.symm ▸ i.isLt)) (is' i)
  Denotes E k maj maj'
  ──────────────────── recr {n k pos s : Nat} {ι : IndSig} {η : Head E.1 (.inductive ι)}
    {s' : Fin ι.nsorts} {ls : Array FLevel} {ls' : Fin ι.nlevels → RawLevel ℓ} {l : FLevel}
    {l' : RawLevel ℓ} {ps ms mins is : Array FExpr} {maj : FExpr}
    {ps' : Fin ι.nparams → Expr E.1 ℓ n} {ms' : ι.SortIdx → Expr E.1 ℓ n}
    {mins' : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr E.1 ℓ n}
    {is' : Fin (ι.nindices s') → Expr E.1 ℓ n} {maj' : Expr E.1 ℓ n} (hls : ls.size = ι.nlevels)
    (hps : ps.size = ι.nparams) (hms : ms.size = ι.nsorts) (hmins : mins.size = Fin.sum ι.nctors)
    (his : is.size = ι.nindices s')
  Denotes E k (.recr pos s ls l ps ms mins is maj)
    (.recr η (.inl s') (⟦ls' ·⟧) ⟦l'⟧ ps' ms' mins' is' maj')

  E.1.lookup pos = some ⟨.quot qr, η⟩
  FLevel.Denotes l l'
  Denotes E k α α'
  Denotes E k r r'
  ──────────────────── quot {n k pos : Nat} {qr : QuotRule} {η : Head E.1 (.quot qr)} {l : FLevel} {l' : RawLevel ℓ}
    {α r : FExpr} {α' r' : Expr E.1 ℓ n}
  Denotes E k (.quot pos l α r) (.quot η ⟦l'⟧ α' r')

  E.1.lookup pos = some ⟨.quot qr, η⟩
  FLevel.Denotes l l'
  Denotes E k α α'
  Denotes E k r r'
  Denotes E k a a'
  ──────────────────── quotMk {n k pos : Nat} {qr : QuotRule} {η : Head E.1 (.quot qr)} {l : FLevel} {l' : RawLevel ℓ}
    {α r a : FExpr} {α' r' a' : Expr E.1 ℓ n}
  Denotes E k (.quotMk pos l α r a) (.quotMk η ⟦l'⟧ α' r' a')

  E.1.lookup pos = some ⟨.quot qr, η⟩
  FLevel.Denotes l₁ l₁'
  FLevel.Denotes l₂ l₂'
  Denotes E k α α'
  Denotes E k r r'
  Denotes E k β β'
  Denotes E k f f'
  Denotes E k h h'
  Denotes E k a a'
  ──────────────────── quotLift {n k pos : Nat} {qr : QuotRule} {η : Head E.1 (.quot qr)} {l₁ l₂ : FLevel}
    {l₁' l₂' : RawLevel ℓ} {α r β f h a : FExpr} {α' r' β' f' h' a' : Expr E.1 ℓ n}
  Denotes E k (.quotLift pos l₁ l₂ α r β f h a) (.quotLift η ⟦l₁'⟧ ⟦l₂'⟧ α' r' β' f' h' a')

  E.1.lookup pos = some ⟨.quot qr, η⟩
  FLevel.Denotes l l'
  Denotes E k α α'
  Denotes E k r r'
  Denotes E k β β'
  Denotes E k f f'
  Denotes E k a a'
  ──────────────────── quotInd {n k pos : Nat} {qr : QuotRule} {η : Head E.1 (.quot qr)} {l : FLevel} {l' : RawLevel ℓ}
    {α r β f a : FExpr} {α' r' β' f' a' : Expr E.1 ℓ n}
  Denotes E k (.quotInd pos l α r β f a) (.quotInd η ⟦l'⟧ α' r' β' f' a')

  E.1.lookup pos = some ⟨.inductive ι, η⟩
  s'.val = s
  f'.val = idx
  Denotes E k e e'
  ──────────────────── proj {n k pos s idx : Nat} {ι : IndSig} {η : Head E.1 (.inductive ι)}
    {s' : Fin ι.nsorts} {c' : Fin (ι.nctors s')} {f' : Fin (ι.ctors s' c').nfields}
    {ls' : Fin ι.nlevels → RawLevel ℓ} {ps' : Fin ι.nparams → Expr E.1 ℓ n} {e : FExpr}
    {e' : Expr E.1 ℓ n}
    (hstruct : (E.2.get η).block.IsStructure s' c')
  Denotes E k (.proj pos s idx e) (hstruct.projTerm η (⟦ls' ·⟧) ps' f' e')

  Denotes E k f f'
  Denotes E k a a'
  ──────────────────── app {n k : Nat} {f a : FExpr} {f' a' : Expr E.1 ℓ n}
  Denotes E k (.app f a) (.app f' a')

  Denotes E k t t'
  Denotes E (k + 1) b b'
  ──────────────────── lam {n k : Nat} {t b : FExpr} {t' : Expr E.1 ℓ n} {b' : Expr E.1 ℓ (n + 1)}
  Denotes E k (.lam t b) (.lam t' b')

  Denotes E k t t'
  Denotes E (k + 1) b b'
  ──────────────────── forallE {n k : Nat} {t b : FExpr} {t' : Expr E.1 ℓ n}
    {b' : Expr E.1 ℓ (n + 1)}
  Denotes E k (.forallE t b) (.forallE t' b')

  Denotes E k t t'
  Denotes E k v v'
  Denotes E (k + 1) b b'
  ──────────────────── letE {n k : Nat} {t v b : FExpr} {t' v' : Expr E.1 ℓ n}
    {b' : Expr E.1 ℓ (n + 1)}
  Denotes E k (.letE t v b) (.letE t' v' b')

  E.1.lookup p = some ⟨.inductive Nat.sig, ηNat⟩
  ──────────────────── natLit {n k num p : Nat} {ηNat : Head E.1 (.inductive Nat.sig)}
  Denotes E k (.natLit p num) (Expr.natLit ηNat num : Expr E.1 ℓ n)

  E.1.lookup P.nat = some ⟨.inductive Nat.sig, ηNat⟩
  E.1.lookup P.list = some ⟨.inductive List.sig, ηList⟩
  E.1.lookup P.char = some ⟨.inductive Char.sig, ηChar⟩
  E.1.lookup P.ofNat = some ⟨.const .def 0, ηOfNat⟩
  E.1.lookup P.ofList = some ⟨.const .def 0, ηOfList⟩
  ──────────────────── strLit {n k : Nat} {str : String} {P : StrPos}
    {ηNat : Head E.1 (.inductive Nat.sig)}
    {ηList : Head E.1 (.inductive List.sig)}
    {ηChar : Head E.1 (.inductive Char.sig)} {ηOfNat ηOfList : Head E.1 (.const .def 0)}
  Denotes E k (.strLit P str)
    (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str : Expr E.1 ℓ n)

@[transport] theorem Denotes.map {ℓ : Nat} {source target : Σ ζ, Env ζ}
    (f : source ⟶ target) {k : Nat} {fe : FExpr} {n : Nat} {e : Expr source.1 ℓ n}
    (h : Denotes source k fe e) : Denotes target k fe (e.map f.sigs) := by
  induction h with
  | bvar hi hlt => exact .bvar hi hlt
  | fvar hi => exact .fvar hi
  | sort hl => exact .sort hl
  | const hls hlu hls' => exact .const hls (Env.lookup_map f hlu) hls'
  | ind hls hps his hlu hs hls' _ _ ihp ihi =>
    exact .ind hls hps his (Env.lookup_map f hlu) hs hls' ihp ihi
  | ctor hls hps hfds hrecFds hlu hs hc hls' _ _ _ ihp ihf ihr =>
    exact .ctor hls hps hfds hrecFds (Env.lookup_map f hlu) hs hc hls' ihp ihf ihr
  | recr hls hps hms hmins his hlu hnn hs hls' hl _ _ _ _ _ ihp ihm ihmin ihi ihmaj =>
    exact .recr hls hps hms hmins his (Env.lookup_map f hlu) hnn hs hls' hl ihp ihm ihmin ihi ihmaj
  | quot hlu hl _ _ ihα ihr => exact .quot (Env.lookup_map f hlu) hl ihα ihr
  | quotMk hlu hl _ _ _ ihα ihr iha => exact .quotMk (Env.lookup_map f hlu) hl ihα ihr iha
  | quotLift hlu hl₁ hl₂ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact .quotLift (Env.lookup_map f hlu) hl₁ hl₂ ihα ihr ihβ ihf ihh iha
  | quotInd hlu hl _ _ _ _ _ ihα ihr ihβ ihf iha =>
    exact .quotInd (Env.lookup_map f hlu) hl ihα ihr ihβ ihf iha
  | proj hstruct hlu hs hf _ ihe =>
    rw [Env.IsStructure.projTerm_map f hstruct]
    exact .proj (Env.IsStructure.map f hstruct) (Env.lookup_map f hlu) hs hf ihe
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ iht ihb => exact .lam iht ihb
  | forallE _ _ iht ihb => exact .forallE iht ihb
  | letE _ _ _ iht ihv ihb => exact .letE iht ihv ihb
  | natLit hlu =>
    rw [Expr.natLit_map]
    exact .natLit (Env.lookup_map f hlu)
  | strLit hnat hlist hchar hofNat hofList =>
    simp only [Expr.strLit, Expr.map.app, Expr.map.const, Expr.charList_map]
    exact .strLit (Env.lookup_map f hnat) (Env.lookup_map f hlist) (Env.lookup_map f hchar)
      (Env.lookup_map f hofNat) (Env.lookup_map f hofList)

variable {ζ : Sigs} {E : Env ζ} {ℓ n k num : Nat}
  {ηNat : Head ζ (.inductive Nat.sig)}
  {ηBool : Head ζ (.inductive Bool.sig)}
  {ηList : Head ζ (.inductive List.sig)}
  {ηChar : Head ζ (.inductive Char.sig)}
  {ηOfNat ηOfList : Head ζ (.const .def 0)}
  {pos : Nat} {kind : ConstKind} {ηOp : Head ζ (.const kind 0)}

theorem Denotes.nat {p : Nat} (hη : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩) :
    Denotes E.as k (FExpr.nat p) (Expr.nat ηNat : Expr ζ ℓ n) := by
  rw [Expr.nat, Fin.emptyFun ![] (⟦![] ·⟧)]
  exact Denotes.ind rfl rfl rfl hη rfl nofun nofun nofun

theorem Denotes.boolType {p : Nat} (hη : ζ.lookup p = some ⟨.inductive Bool.sig, ηBool⟩) :
    Denotes E.as k (FExpr.bool p) (Expr.bool ηBool : Expr ζ ℓ n) := by
  rw [Expr.bool, Fin.emptyFun ![] (⟦![] ·⟧)]
  exact Denotes.ind rfl rfl rfl hη rfl nofun nofun nofun

theorem Denotes.zero {p : Nat} (hη : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩) :
    Denotes E.as k (FExpr.zero p) (Expr.zero ηNat : Expr ζ ℓ n) := by
  rw [Expr.zero, Fin.emptyFun ![] (⟦![] ·⟧)]
  exact Denotes.ctor rfl rfl rfl rfl hη rfl rfl nofun nofun nofun nofun

theorem Denotes.succ {p : Nat} (hη : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩)
    {fe : FExpr} {e : Expr ζ ℓ n} :
    Denotes E.as k fe e →
    Denotes E.as k (FExpr.succ p fe) (Expr.succ ηNat e) := by
  intro h
  rw [Expr.succ, Fin.emptyFun ![] (⟦![] ·⟧)]
  exact Denotes.ctor rfl rfl rfl rfl hη rfl rfl nofun nofun nofun fun ⟨0, _⟩ => h

theorem Denotes.succLit {p : Nat} (hη : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩) :
    Denotes E.as k (FExpr.succ p (.natLit p num)) (Expr.natLit ηNat (num + 1) : Expr ζ ℓ n) :=
  Denotes.succ hη (.natLit hη)

theorem Denotes.boolLit {p : Nat} (hη : ζ.lookup p = some ⟨.inductive Bool.sig, ηBool⟩) :
    (b : Bool) →
    Denotes E.as k (FExpr.boolLit p b) (Expr.boolLit ηBool b : Expr ζ ℓ n)
  | false => by
    rw [Expr.boolLit, Expr.boolFalse, Fin.emptyFun ![] (⟦![] ·⟧)]
    exact Denotes.ctor rfl rfl rfl rfl hη rfl rfl nofun nofun nofun nofun
  | true => by
    rw [Expr.boolLit, Expr.boolTrue, Fin.emptyFun ![] (⟦![] ·⟧)]
    exact Denotes.ctor rfl rfl rfl rfl hη rfl rfl nofun nofun nofun nofun

theorem Denotes.const₀ (hη : ζ.lookup pos = some ⟨.const kind 0, ηOp⟩) :
    Denotes E.as k (.const pos #[]) (.const ηOp ![] : Expr ζ ℓ n) := by
  rw [Fin.emptyFun ![] (⟦![] ·⟧)]
  exact Denotes.const rfl hη nofun

theorem Denotes.op₁ (hη : ζ.lookup pos = some ⟨.const kind 0, ηOp⟩)
    {fe : FExpr} {e : Expr ζ ℓ n} :
    Denotes E.as k fe e →
    Denotes E.as k (FExpr.op₁ pos fe) (Expr.op₁ ηOp e) :=
  fun h => .app (Denotes.const₀ hη) h

theorem Denotes.op₂ (hη : ζ.lookup pos = some ⟨.const kind 0, ηOp⟩)
    {fe₁ fe₂ : FExpr} {e₁ e₂ : Expr ζ ℓ n} :
    Denotes E.as k fe₁ e₁ →
    Denotes E.as k fe₂ e₂ →
    Denotes E.as k (FExpr.op₂ pos fe₁ fe₂) (Expr.op₂ ηOp e₁ e₂) :=
  fun h₁ h₂ => .app (.app (Denotes.const₀ hη) h₁) h₂

theorem Denotes.charType {p : Nat} (hη : ζ.lookup p = some ⟨.inductive Char.sig, ηChar⟩) :
    Denotes E.as k (FExpr.char p) (.ind ηChar 0 ![] ![] ![] : Expr ζ ℓ n) := by
  rw [Fin.emptyFun ![] (⟦![] ·⟧)]
  exact Denotes.ind rfl rfl rfl hη rfl nofun nofun nofun

theorem Denotes.charList {P : StrPos}
    (hNat : ζ.lookup P.nat = some ⟨.inductive Nat.sig, ηNat⟩)
    (hList : ζ.lookup P.list = some ⟨.inductive List.sig, ηList⟩)
    (hChar : ζ.lookup P.char = some ⟨.inductive Char.sig, ηChar⟩)
    (hOfNat : ζ.lookup P.ofNat = some ⟨.const .def 0, ηOfNat⟩) :
    (cs : List Char) →
    Denotes E.as k (FExpr.charList P cs)
      (Expr.charList ηNat ηList ηChar ηOfNat cs : Expr ζ ℓ n)
  | [] => by
    rw [Expr.charList_nil]
    exact Denotes.ctor rfl rfl rfl rfl hList rfl rfl
      (fun ⟨0, _⟩ => .zero)
      (fun ⟨0, _⟩ => Denotes.charType hChar)
      nofun nofun
  | c :: cs => by
    rw [Expr.charList_cons]
    exact Denotes.ctor rfl rfl rfl rfl hList rfl rfl
      (fun ⟨0, _⟩ => .zero)
      (fun ⟨0, _⟩ => Denotes.charType hChar)
      (fun ⟨0, _⟩ => Denotes.op₁ hOfNat (.natLit hNat))
      (fun ⟨0, _⟩ => Denotes.charList hNat hList hChar hOfNat cs)

theorem Denotes.strLitExpand {P : StrPos}
    (hNat : ζ.lookup P.nat = some ⟨.inductive Nat.sig, ηNat⟩)
    (hList : ζ.lookup P.list = some ⟨.inductive List.sig, ηList⟩)
    (hChar : ζ.lookup P.char = some ⟨.inductive Char.sig, ηChar⟩)
    (hOfNat : ζ.lookup P.ofNat = some ⟨.const .def 0, ηOfNat⟩)
    (hOfList : ζ.lookup P.ofList = some ⟨.const .def 0, ηOfList⟩) (str : String) :
    Denotes E.as k (FExpr.strLitExpand P str)
      (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str : Expr ζ ℓ n) :=
  Denotes.op₁ hOfList (Denotes.charList hNat hList hChar hOfNat str.toList)

theorem Denotes.ofStrLit {P : StrPos} {str : String} {e : Expr ζ ℓ n} :
    Denotes E.as k (.strLit P str) e →
    Denotes E.as k (FExpr.strLitExpand P str) e
  | .strLit hηNat hηList hηChar hηOfNat hηOfList => .strLitExpand hηNat hηList hηChar hηOfNat hηOfList str

theorem Denotes.natArrow {p : Nat} (hη : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩) :
    Denotes E.as k (FExpr.natArrow p) (Expr.natToNat ηNat : Expr ζ ℓ n) :=
  .forallE (Denotes.nat hη) (Denotes.nat hη)

theorem Denotes.natArrow₂ {p : Nat}
    (hη : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩) :
    Denotes E.as k (FExpr.natArrow₂ p) (Expr.natToNatToNat ηNat : Expr ζ ℓ n) :=
  .forallE (Denotes.nat hη) (Denotes.natArrow hη)

end FExpr

end Metalean.Checker.Fast
