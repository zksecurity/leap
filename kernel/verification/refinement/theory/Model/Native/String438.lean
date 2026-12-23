module

public import Model.Native.ByteArray
public import Metalean.Typing.Inversion
public import Metalean.Metatheory.Injectivity

/-!
# UTF-8 encoding of string literals

`Utf8Sem` supplies typed heads for characters, bytes and lists. The closed
schemas and arithmetic equations reduce the encoding of a list of characters
to the corresponding list of UTF-8 bytes in `Utf8Sem.flatMap_litL_defeq`.
-/

@[expose] public section

namespace Model.Native

open Metalean Metalean.Checker.Value Leap.EndStatement

private theorem str_app_arrow {ζ : Sigs} {E : Env ζ} {A C f a : Expr ζ 0 0} {lA lC : Level 0}
    (hA : E[(.nil : Ctx ζ 0 0 0)] ⊢ A : .sort lA)
    (hC : E[(.nil : Ctx ζ 0 0 0)] ⊢ C : .sort lC)
    (hf : E[(.nil : Ctx ζ 0 0 0)] ⊢ f : arrow A C)
    (ha : E[(.nil : Ctx ζ 0 0 0)] ⊢ a : A) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ .app f a : C := by
  have hCw : E[(.nil : Ctx ζ 0 0 0).snoc A] ⊢ C.wk : .sort lC := hC.wk A
  have happ := Defeq.appDF hA hCw hf ha (hCw.inst_congr ha)
  simpa [Expr.inst_wk] using happ

private theorem str_lam_app_beta {ζ : Sigs} {E : Env ζ} {A C a : Expr ζ 0 0} {body : Expr ζ 0 1}
    {lA lC : Level 0}
    (hE : EnvWF E)
    (hA : E[(.nil : Ctx ζ 0 0 0)] ⊢ A : .sort lA)
    (hC : E[(.nil : Ctx ζ 0 0 0)] ⊢ C : .sort lC)
    (hlam : E[(.nil : Ctx ζ 0 0 0)] ⊢ .lam A body : arrow A C)
    (ha : E[(.nil : Ctx ζ 0 0 0)] ⊢ a : A) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ .app (.lam A body) a ≡ body.inst a : C := by
  obtain ⟨t', hbody, hty⟩ := Defeq.lam_inv hlam .nil
  have ⟨_, hcod⟩ := TypeEq.forallE_inj hE .nil hty
  have hbody' : E[(.nil : Ctx ζ 0 0 0).snoc A] ⊢ body : C.wk := hcod.symm.conv hbody
  have hCw : E[(.nil : Ctx ζ 0 0 0).snoc A] ⊢ C.wk : .sort lC := hC.wk A
  have hinstC : E[(.nil : Ctx ζ 0 0 0)] ⊢ C.wk.inst a : .sort lC := by
    simpa [Expr.inst_wk] using hC
  have hinstB : E[(.nil : Ctx ζ 0 0 0)] ⊢ body.inst a : C.wk.inst a := hbody'.inst_congr ha
  simpa [Expr.inst_wk] using Defeq.beta hA hCw hbody' ha hinstC hinstB

/-! ### Head-and-typing UTF-8 encoding package (`Utf8Sem`) -/

/-- Environment-indexed typed ingredients for RFC 3629 UTF-8 encoding of `List.{0} Char`
into `List.{0} UInt8`, without installed `String` or `ByteArray` structure fields. -/
structure Utf8Sem {ζ : Sigs} (E : Env ζ) where
  B : Utf8BytesSem E
  Bl : Bools E
  L : LogicHeads E
  charTy : Expr ζ 0 0
  charOfNat : Expr ζ 0 0
  charOfNatAux : Expr ζ 0 0
  listChar : Expr ζ 0 0
  nilChar : Expr ζ 0 0
  consChar : Expr ζ 0 0
  utf8EncodeChar : Expr ζ 0 0
  flatMapCharU8 : Expr ζ 0 0
  appendU8 : Expr ζ 0 0
  iteU8L : Expr ζ 0 0
  diteChar : Expr ζ 0 0
  orHead : Expr ζ 0 0
  orInl : Expr ζ 0 0
  orInr : Expr ζ 0 0
  andHead : Expr ζ 0 0
  andIntro : Expr ζ 0 0
  decOr : Expr ζ 0 0
  decAnd : Expr ζ 0 0
  natLe : Expr ζ 0 0
  natDecLe : Expr ζ 0 0
  bleOp : Expr ζ 0 0
  addOp : Expr ζ 0 0
  divOp : Expr ζ 0 0
  modOp : Expr ζ 0 0
  elseFn : Expr ζ 0 1
  charTyTyped : E[(.nil : Ctx ζ 0 0 0)] ⊢ charTy : .sort (.succ .zero)
  charOfNatTyped : E[(.nil : Ctx ζ 0 0 0)] ⊢ charOfNat : arrow B.P.nat charTy
  listCharTyped : E[(.nil : Ctx ζ 0 0 0)] ⊢ listChar : .sort (.succ .zero)
  nilCharTyped : E[(.nil : Ctx ζ 0 0 0)] ⊢ nilChar : listChar
  consCharTyped : E[(.nil : Ctx ζ 0 0 0)] ⊢ consChar : arrow charTy (arrow listChar listChar)

namespace Utf8Sem

variable {ζ : Sigs} {E : Env ζ} (S : Utf8Sem E)

/-- Depth-polymorphic abbreviations for schema builders. -/
abbrev Ch {n : Nat} : Expr ζ 0 n := w S.charTy
abbrev ChL {n : Nat} : Expr ζ 0 n := w S.listChar

def leApp {n : Nat} (a b : Expr ζ 0 n) : Expr ζ 0 n := ap₂ (w S.natLe) a b
def decLeApp {n : Nat} (a b : Expr ζ 0 n) : Expr ζ 0 n := ap₂ (w S.natDecLe) a b
def orApp {n : Nat} (p q : Expr ζ 0 n) : Expr ζ 0 n := ap₂ (w S.orHead) p q
def andApp {n : Nat} (p q : Expr ζ 0 n) : Expr ζ 0 n := ap₂ (w S.andHead) p q
def orInlApp {n : Nat} (p q r : Expr ζ 0 n) : Expr ζ 0 n := .app (ap₂ (w S.orInl) p q) r
def orInrApp {n : Nat} (p q r : Expr ζ 0 n) : Expr ζ 0 n := .app (ap₂ (w S.orInr) p q) r
def andIntroApp {n : Nat} (p q r₁ r₂ : Expr ζ 0 n) : Expr ζ 0 n :=
  .app (.app (ap₂ (w S.andIntro) p q) r₁) r₂
def decOrApp {n : Nat} (p q d₁ d₂ : Expr ζ 0 n) : Expr ζ 0 n :=
  .app (.app (ap₂ (w S.decOr) p q) d₁) d₂
def decAndApp {n : Nat} (p q d₁ d₂ : Expr ζ 0 n) : Expr ζ 0 n :=
  .app (.app (ap₂ (w S.decAnd) p q) d₁) d₂
def iteApp {n : Nat} (p d t e : Expr ζ 0 n) : Expr ζ 0 n :=
  .app (.app (ap₂ (w S.iteU8L) p d) t) e
def diteApp {n : Nat} (p d t e : Expr ζ 0 n) : Expr ζ 0 n :=
  .app (.app (ap₂ (w S.diteChar) p d) t) e
def validProp {n : Nat} (x : Expr ζ 0 n) : Expr ζ 0 n :=
  S.orApp (S.leApp (S.B.P.S x) (S.B.P.L 0xd800))
    (S.andApp (S.leApp (S.B.P.L 0xe000) x) (S.leApp (S.B.P.S x) (S.B.P.L 0x110000)))

def validDec {n : Nat} (x : Expr ζ 0 n) : Expr ζ 0 n :=
  S.decOrApp
    (S.leApp (S.B.P.S x) (S.B.P.L 0xd800))
    (S.andApp (S.leApp (S.B.P.L 0xe000) x) (S.leApp (S.B.P.S x) (S.B.P.L 0x110000)))
    (S.decLeApp (S.B.P.S x) (S.B.P.L 0xd800))
    (S.decAndApp
      (S.leApp (S.B.P.L 0xe000) x) (S.leApp (S.B.P.S x) (S.B.P.L 0x110000))
      (S.decLeApp (S.B.P.L 0xe000) x) (S.decLeApp (S.B.P.S x) (S.B.P.L 0x110000)))

/-- Helper building a `List.{0} UInt8` of `UInt8.ofNat` expressions at depth `n`. -/
def u8ListExpr {n : Nat} : List (Expr ζ 0 n) → Expr ζ 0 n
  | [] => w S.B.nilU8
  | a :: as => ap₂ (w S.B.consU8) (.app (w S.B.u8OfNat) a) (u8ListExpr as)

/-- The 3-nested-`ite` RHS of `String.utf8EncodeChar (Char.ofNatAux n h)`. -/
def utf8IteRhs {n : Nat} (x : Expr ζ 0 n) : Expr ζ 0 n :=
  let div (k : Nat) := ap₂ (w S.divOp) x (S.B.P.L k)
  let mod (e : Expr ζ 0 n) (k : Nat) := ap₂ (w S.modOp) e (S.B.P.L k)
  let add (e : Expr ζ 0 n) (k : Nat) := ap₂ (w S.addOp) e (S.B.P.L k)
  let b1 := S.u8ListExpr [x]
  let b2 := S.u8ListExpr [add (mod (div 64) 32) 192, add (mod x 64) 128]
  let b3 := S.u8ListExpr
    [add (mod (div 4096) 16) 224, add (mod (div 64) 64) 128, add (mod x 64) 128]
  let b4 := S.u8ListExpr
    [add (mod (div 262144) 8) 240, add (mod (div 4096) 64) 128,
     add (mod (div 64) 64) 128, add (mod x 64) 128]
  S.iteApp (S.leApp x (S.B.P.L 0x7f)) (S.decLeApp x (S.B.P.L 0x7f)) b1
    (S.iteApp (S.leApp x (S.B.P.L 0x7ff)) (S.decLeApp x (S.B.P.L 0x7ff)) b2
      (S.iteApp (S.leApp x (S.B.P.L 0xffff)) (S.decLeApp x (S.B.P.L 0xffff)) b3 b4))

@[simp] theorem leApp_subst {k m : Nat} (a b : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (S.leApp a b).subst σ = S.leApp (a.subst σ) (b.subst σ) := by simp [leApp]
@[simp] theorem decLeApp_subst {k m : Nat} (a b : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (S.decLeApp a b).subst σ = S.decLeApp (a.subst σ) (b.subst σ) := by simp [decLeApp]
@[simp] theorem orApp_subst {k m : Nat} (p q : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (S.orApp p q).subst σ = S.orApp (p.subst σ) (q.subst σ) := by simp [orApp]
@[simp] theorem andApp_subst {k m : Nat} (p q : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (S.andApp p q).subst σ = S.andApp (p.subst σ) (q.subst σ) := by simp [andApp]
@[simp] theorem orInlApp_subst {k m : Nat} (p q r : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (S.orInlApp p q r).subst σ = S.orInlApp (p.subst σ) (q.subst σ) (r.subst σ) := by simp [orInlApp]
@[simp] theorem orInrApp_subst {k m : Nat} (p q r : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (S.orInrApp p q r).subst σ = S.orInrApp (p.subst σ) (q.subst σ) (r.subst σ) := by simp [orInrApp]
@[simp] theorem andIntroApp_subst {k m : Nat} (p q r₁ r₂ : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (S.andIntroApp p q r₁ r₂).subst σ =
      S.andIntroApp (p.subst σ) (q.subst σ) (r₁.subst σ) (r₂.subst σ) := by simp [andIntroApp]
@[simp] theorem decOrApp_subst {k m : Nat} (p q d₁ d₂ : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (S.decOrApp p q d₁ d₂).subst σ =
      S.decOrApp (p.subst σ) (q.subst σ) (d₁.subst σ) (d₂.subst σ) := by simp [decOrApp]
@[simp] theorem decAndApp_subst {k m : Nat} (p q d₁ d₂ : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (S.decAndApp p q d₁ d₂).subst σ =
      S.decAndApp (p.subst σ) (q.subst σ) (d₁.subst σ) (d₂.subst σ) := by simp [decAndApp]
@[simp] theorem iteApp_subst {k m : Nat} (p d t e : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (S.iteApp p d t e).subst σ =
      S.iteApp (p.subst σ) (d.subst σ) (t.subst σ) (e.subst σ) := by simp [iteApp]
@[simp] theorem diteApp_subst {k m : Nat} (p d t e : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (S.diteApp p d t e).subst σ =
      S.diteApp (p.subst σ) (d.subst σ) (t.subst σ) (e.subst σ) := by simp [diteApp]
@[simp] theorem validProp_subst {k m : Nat} (x : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (S.validProp x).subst σ = S.validProp (x.subst σ) := by simp [validProp]
@[simp] theorem validDec_subst {k m : Nat} (x : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (S.validDec x).subst σ = S.validDec (x.subst σ) := by simp [validDec]
@[simp] theorem u8ListExpr_subst {k m : Nat} (xs : List (Expr ζ 0 k)) (σ : Subst ζ 0 k m) :
    (S.u8ListExpr xs).subst σ = S.u8ListExpr (xs.map (·.subst σ)) := by
  induction xs with
  | nil => simp [u8ListExpr]
  | cons a tl ih => simp [u8ListExpr, ih]
@[simp] theorem utf8IteRhs_subst {k m : Nat} (x : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (S.utf8IteRhs x).subst σ = S.utf8IteRhs (x.subst σ) := by
  simp [utf8IteRhs]

/-- Named `List.{0} Char` expansion of a scalar list. -/
def litL : List Char → Expr ζ 0 0
  | [] => S.nilChar
  | c :: cs => ap₂ S.consChar (.app S.charOfNat (S.B.P.lit c.toNat)) (litL cs)

/-! ### Explicit individual typing and conversion schemas (`Utf8SchS`) -/

/-- Explicit closed typing and conversion schemas for RFC 3629 UTF-8 encoding of `List.{0} Char`,
parameterized by `Sch : SchemaPred ζ`. Zero subterm inversion is assumed. -/
structure Utf8SchS (Sch : SchemaPred ζ) : Prop where
  -- `Bool.Reflects`, `Decidable.intro`, and `Nat.decLe`
  reflectsCongr : Sch (tele2 prop S.Bl.B) prop
    (S.L.reflApp (v 1) (v 0)) (S.L.reflApp (v 1) (v 0))
  reflectsLit : ∀ val : Bool,
    Sch (tele1 prop) prop (S.L.reflApp (S.Bl.BL val) (v 0)) (if val then v 0 else S.L.not (v 0))
  introCongr : Sch (tele3 prop S.Bl.B (S.L.reflApp (v 1) (v 0))) (S.L.dec (v 0))
    (S.L.introApp (v 0) (v 1) (v 2)) (S.L.introApp (v 0) (v 1) (v 2))
  decLe : DecSchS Sch S.B.P S.L (fun a b => S.leApp a b) S.natDecLe S.bleOp
  -- `List.flatMap` and `List.append`
  flatMapNil : Sch tele0 S.B.U8L
    (.app (w S.flatMapCharU8) (w S.nilChar)) (w S.B.nilU8)
  flatMapCons : Sch (tele2 S.Ch S.ChL) S.B.U8L
    (.app (w S.flatMapCharU8) (ap₂ (w S.consChar) (v 0) (v 1)))
    (ap₂ (w S.appendU8) (.app (w S.utf8EncodeChar) (v 0)) (.app (w S.flatMapCharU8) (v 1)))
  appendTy : Sch (tele2 S.B.U8L S.B.U8L) S.B.U8L
    (ap₂ (w S.appendU8) (v 0) (v 1)) (ap₂ (w S.appendU8) (v 0) (v 1))
  appendNil : Sch (tele1 S.B.U8L) S.B.U8L
    (ap₂ (w S.appendU8) (w S.B.nilU8) (v 0)) (v 0)
  appendCons : Sch (tele3 S.B.U8 S.B.U8L S.B.U8L) S.B.U8L
    (ap₂ (w S.appendU8) (ap₂ (w S.B.consU8) (v 0) (v 1)) (v 2))
    (ap₂ (w S.B.consU8) (v 0) (ap₂ (w S.appendU8) (v 1) (v 2)))
  -- `Nat.{add,div,mod}` congruence and `String.utf8EncodeChar` typing/reduction on `Char.ofNatAux`
  addCongr : Sch (tele2 S.B.P.N S.B.P.N) S.B.P.N
    (ap₂ (w S.addOp) (v 0) (v 1)) (ap₂ (w S.addOp) (v 0) (v 1))
  divCongr : Sch (tele2 S.B.P.N S.B.P.N) S.B.P.N
    (ap₂ (w S.divOp) (v 0) (v 1)) (ap₂ (w S.divOp) (v 0) (v 1))
  modCongr : Sch (tele2 S.B.P.N S.B.P.N) S.B.P.N
    (ap₂ (w S.modOp) (v 0) (v 1)) (ap₂ (w S.modOp) (v 0) (v 1))
  utf8CharTy : Sch (tele1 S.Ch) S.B.U8L
    (.app (w S.utf8EncodeChar) (v 0)) (.app (w S.utf8EncodeChar) (v 0))
  utf8Char : Sch (tele2 S.B.P.N (S.validProp (v 0))) S.B.U8L
    (.app (w S.utf8EncodeChar) (ap₂ (w S.charOfNatAux) (v 0) (v 1)))
    (S.utf8IteRhs (v 0))
  -- `ite` at `List.{0} UInt8`
  iteCongr : Sch (tele4 prop (S.L.dec (v 0)) S.B.U8L S.B.U8L) S.B.U8L
    (S.iteApp (v 0) (v 1) (v 2) (v 3)) (S.iteApp (v 0) (v 1) (v 2) (v 3))
  iteLit : ∀ val : Bool,
    Sch (tele4 prop (S.L.reflApp (S.Bl.BL val) (v 0)) S.B.U8L S.B.U8L) S.B.U8L
      (S.iteApp (v 0) (S.L.introApp (v 0) (S.Bl.BL val) (v 1)) (v 2) (v 3))
      (if val then v 2 else v 3)
  -- `dite` at `Char`
  diteCongr : Sch (tele4 prop (S.L.dec (v 0)) (arrow (v 0) S.Ch) (arrow (S.L.not (v 0)) S.Ch)) S.Ch
    (S.diteApp (v 0) (v 1) (v 2) (v 3)) (S.diteApp (v 0) (v 1) (v 2) (v 3))
  diteTrue : Sch (tele4 prop (S.L.reflApp (S.Bl.BL true) (v 0)) (arrow (v 0) S.Ch) (arrow (S.L.not (v 0)) S.Ch)) S.Ch
    (S.diteApp (v 0) (S.L.introApp (v 0) (S.Bl.BL true) (v 1)) (v 2) (v 3))
    (.app (v 2) (v 1))
  -- `Or`, `And`, `instDecidableOr`, `instDecidableAnd`
  orTy : Sch (tele2 prop prop) prop (S.orApp (v 0) (v 1)) (S.orApp (v 0) (v 1))
  andTy : Sch (tele2 prop prop) prop (S.andApp (v 0) (v 1)) (S.andApp (v 0) (v 1))
  decOrTy : Sch (tele4 prop prop (S.L.dec (v 0)) (S.L.dec (v 1))) (S.L.dec (S.orApp (v 0) (v 1)))
    (S.decOrApp (v 0) (v 1) (v 2) (v 3)) (S.decOrApp (v 0) (v 1) (v 2) (v 3))
  decAndTy : Sch (tele4 prop prop (S.L.dec (v 0)) (S.L.dec (v 1))) (S.L.dec (S.andApp (v 0) (v 1)))
    (S.decAndApp (v 0) (v 1) (v 2) (v 3)) (S.decAndApp (v 0) (v 1) (v 2) (v 3))
  orInlTy : Sch (tele3 prop prop (S.L.reflApp (S.Bl.BL true) (v 0)))
    (S.L.reflApp (S.Bl.BL true) (S.orApp (v 0) (v 1)))
    (S.orInlApp (v 0) (v 1) (v 2)) (S.orInlApp (v 0) (v 1) (v 2))
  orInrTy : Sch (tele3 prop prop (S.L.reflApp (S.Bl.BL true) (v 1)))
    (S.L.reflApp (S.Bl.BL true) (S.orApp (v 0) (v 1)))
    (S.orInrApp (v 0) (v 1) (v 2)) (S.orInrApp (v 0) (v 1) (v 2))
  andIntroTy : Sch (tele4 prop prop (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.reflApp (S.Bl.BL true) (v 1)))
    (S.L.reflApp (S.Bl.BL true) (S.andApp (v 0) (v 1)))
    (S.andIntroApp (v 0) (v 1) (v 2) (v 3)) (S.andIntroApp (v 0) (v 1) (v 2) (v 3))
  decOrTrueL : Sch (tele4 prop prop (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.dec (v 1)))
    (S.L.dec (S.orApp (v 0) (v 1)))
    (S.decOrApp (v 0) (v 1) (S.L.introApp (v 0) (S.Bl.BL true) (v 2)) (v 3))
    (S.L.introApp (S.orApp (v 0) (v 1)) (S.Bl.BL true) (S.orInlApp (v 0) (v 1) (v 2)))
  decOrFalseTrue : Sch (tele4 prop prop (S.L.reflApp (S.Bl.BL false) (v 0)) (S.L.reflApp (S.Bl.BL true) (v 1)))
    (S.L.dec (S.orApp (v 0) (v 1)))
    (S.decOrApp (v 0) (v 1) (S.L.introApp (v 0) (S.Bl.BL false) (v 2)) (S.L.introApp (v 1) (S.Bl.BL true) (v 3)))
    (S.L.introApp (S.orApp (v 0) (v 1)) (S.Bl.BL true) (S.orInrApp (v 0) (v 1) (v 3)))
  decAndTrue : Sch (tele4 prop prop (S.L.reflApp (S.Bl.BL true) (v 0)) (S.L.reflApp (S.Bl.BL true) (v 1)))
    (S.L.dec (S.andApp (v 0) (v 1)))
    (S.decAndApp (v 0) (v 1) (S.L.introApp (v 0) (S.Bl.BL true) (v 2)) (S.L.introApp (v 1) (S.Bl.BL true) (v 3)))
    (S.L.introApp (S.andApp (v 0) (v 1)) (S.Bl.BL true) (S.andIntroApp (v 0) (v 1) (v 2) (v 3)))
  -- Opened `elseFn` typing, `Char.ofNat` reduction, and true-branch lambda typing
  elseFnTy : Sch (tele1 S.B.P.N) (arrow (S.L.not (S.validProp (v 0))) S.Ch) S.elseFn S.elseFn
  charOfNatEq : Sch (tele1 S.B.P.N) S.Ch
    (.app (w S.charOfNat) (v 0))
    (S.diteApp (S.validProp (v 0)) (S.validDec (v 0))
      (.lam (S.validProp (v 0)) (ap₂ (w S.charOfNatAux) (v 0) (v 1)))
      S.elseFn)
  -- Explicit typing of the `fun h => Char.ofNatAux n h` true branch of `Char.ofNat`
  charOfNatThenTy : Sch (tele1 S.B.P.N) (arrow (S.validProp (v 0)) S.Ch)
    (.lam (S.validProp (v 0)) (ap₂ (w S.charOfNatAux) (v 0) (v 1)))
    (.lam (S.validProp (v 0)) (ap₂ (w S.charOfNatAux) (v 0) (v 1)))

abbrev Utf8Sch := S.Utf8SchS (Inst E)
abbrev Utf8SchC := S.Utf8SchS (ClosedCheck E)

section
variable {S}

theorem Utf8SchS.map {S₁ S₂ : SchemaPred ζ}
    (fn : ∀ {k Γ T l r}, S₁ (k := k) Γ T l r → S₂ Γ T l r)
    (h : S.Utf8SchS S₁) : S.Utf8SchS S₂ where
  reflectsCongr := fn h.reflectsCongr
  reflectsLit val := fn (h.reflectsLit val)
  introCongr := fn h.introCongr
  decLe := h.decLe.map fn
  flatMapNil := fn h.flatMapNil
  flatMapCons := fn h.flatMapCons
  appendTy := fn h.appendTy
  appendNil := fn h.appendNil
  appendCons := fn h.appendCons
  addCongr := fn h.addCongr
  divCongr := fn h.divCongr
  modCongr := fn h.modCongr
  utf8CharTy := fn h.utf8CharTy
  utf8Char := fn h.utf8Char
  iteCongr := fn h.iteCongr
  iteLit val := fn (h.iteLit val)
  diteCongr := fn h.diteCongr
  diteTrue := fn h.diteTrue
  orTy := fn h.orTy
  andTy := fn h.andTy
  decOrTy := fn h.decOrTy
  decAndTy := fn h.decAndTy
  orInlTy := fn h.orInlTy
  orInrTy := fn h.orInrTy
  andIntroTy := fn h.andIntroTy
  decOrTrueL := fn h.decOrTrueL
  decOrFalseTrue := fn h.decOrFalseTrue
  decAndTrue := fn h.decAndTrue
  elseFnTy := fn h.elseFnTy
  charOfNatEq := fn h.charOfNatEq
  charOfNatThenTy := fn h.charOfNatThenTy

theorem Utf8SchC.toInst (hE : EnvWF E) (h : S.Utf8SchC) : S.Utf8Sch :=
  h.map (inst_of_closed hE)

end

/-! ### Helper: `Nat.decLe` and `ite` reduction on closed numerals -/

theorem litL_wkClosed_subst {ℓ n m : Nat} (cs : List Char) (σ : Subst ζ ℓ n m) :
    ((S.litL cs).instL Fin.elim0).wkClosed.subst σ =
      ((S.litL cs).instL Fin.elim0).wkClosed :=
  Expr.wkClosed_subst _ σ

theorem litL_instL_id (cs : List Char) :
    (S.litL cs).instL (Fin.elim0 : Param 0 → Level 0) = S.litL cs := by
  have hid : (Fin.elim0 : Param 0 → Level 0) = Level.param := funext fun i => i.elim0
  rw [hid]
  exact Expr.instL_param (S.litL cs)

theorem charOfNat_typed (k : Nat) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ .app S.charOfNat (S.B.P.lit k) : S.charTy :=
  str_app_arrow S.B.natTy S.charTyTyped S.charOfNatTyped (S.B.P.litTy k)

theorem litL_typed (cs : List Char) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ S.litL cs : S.listChar := by
  induction cs with
  | nil => exact S.nilCharTyped
  | cons c tl ih =>
    have hArr : E[(.nil : Ctx ζ 0 0 0)] ⊢ arrow S.listChar S.listChar :
        .sort (.imax (.succ .zero) (.succ .zero)) :=
      Defeq.forallEDF S.listCharTyped (S.listCharTyped.wk S.listChar) (S.listCharTyped.wk S.listChar)
    have h1 := str_app_arrow S.charTyTyped hArr S.consCharTyped (S.charOfNat_typed c.toNat)
    exact str_app_arrow S.listCharTyped S.listCharTyped h1 ih

/-- `Nat.decLe a b` reduces to `Decidable.intro (Nat.le a b) (Bool.lit (decide (a ≤ b))) r`
with typed witness `r : Bool.Reflects (Bool.lit (decide (a ≤ b))) (Nat.le a b)`. -/
theorem decLe_intro_eq (h : S.Utf8Sch)
    (hBle : BoolEq S.B.P S.Bl S.bleOp (fun a b => decide (a ≤ b)))
    (a b : Nat) :
    ∃ r : Expr ζ 0 0,
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ r :
        S.L.reflApp (S.Bl.lit (decide (a ≤ b))) (S.leApp (S.B.P.lit a) (S.B.P.lit b))) ∧
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ S.decLeApp (S.B.P.lit a) (S.B.P.lit b) ≡
        S.L.introApp (S.leApp (S.B.P.lit a) (S.B.P.lit b)) (S.Bl.lit (decide (a ≤ b))) r :
        S.L.dec (S.leApp (S.B.P.lit a) (S.B.P.lit b))) := by
  let p := S.leApp (S.B.P.lit a) (S.B.P.lit b)
  let d := S.decLeApp (S.B.P.lit a) (S.B.P.lit b)
  let β := ap₂ S.bleOp (S.B.P.lit a) (S.B.P.lit b)
  let r := S.L.reflDecApp p d
  have hp : E[(.nil : Ctx ζ 0 0 0)] ⊢ p : prop := by
    simpa [p] using inst2 h.decLe.propType (S.B.P.litTy a) (S.B.P.litTy b)
  have hd : E[(.nil : Ctx ζ 0 0 0)] ⊢ d ≡ S.L.introApp p β r : S.L.dec p := by
    simpa [p, d, decLeApp, β, r] using inst2 h.decLe.unfold (S.B.P.litTy a) (S.B.P.litTy b)
  have hr : E[(.nil : Ctx ζ 0 0 0)] ⊢ r : S.L.reflApp β p := by
    simpa [p, d, decLeApp, β, r] using inst2 h.decLe.reflects (S.B.P.litTy a) (S.B.P.litTy b)
  have hβ : E[(.nil : Ctx ζ 0 0 0)] ⊢ β ≡ S.Bl.lit (decide (a ≤ b)) : S.Bl.bool := hBle a b
  have hty : E[(.nil : Ctx ζ 0 0 0)] ⊢ S.L.reflApp β p ≡
      S.L.reflApp (S.Bl.lit (decide (a ≤ b))) p : prop := by
    simpa using inst2 h.reflectsCongr hp hβ
  have hr' : E[(.nil : Ctx ζ 0 0 0)] ⊢ r : S.L.reflApp (S.Bl.lit (decide (a ≤ b))) p :=
    Defeq.defeqDF hty hr
  have hswap : E[(.nil : Ctx ζ 0 0 0)] ⊢ S.L.introApp p β r ≡
      S.L.introApp p (S.Bl.lit (decide (a ≤ b))) r : S.L.dec p := by
    simpa using inst3 h.introCongr hp hβ hr
  exact ⟨r, hr', hd.trans hswap⟩

/-- `ite` at `List.{0} UInt8` reduces on `Nat.decLe (lit a) (lit b)`. -/
theorem iteU8L_decLe_reduces (h : S.Utf8Sch)
    (hBle : BoolEq S.B.P S.Bl S.bleOp (fun a b => decide (a ≤ b)))
    (a b : Nat) {t e : Expr ζ 0 0}
    (ht : E[(.nil : Ctx ζ 0 0 0)] ⊢ t : S.B.listU8)
    (he : E[(.nil : Ctx ζ 0 0 0)] ⊢ e : S.B.listU8) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢
      S.iteApp (S.leApp (S.B.P.lit a) (S.B.P.lit b)) (S.decLeApp (S.B.P.lit a) (S.B.P.lit b)) t e ≡
      (if decide (a ≤ b) then t else e) : S.B.listU8 := by
  let p := S.leApp (S.B.P.lit a) (S.B.P.lit b)
  have hp : E[(.nil : Ctx ζ 0 0 0)] ⊢ p : prop := by
    simpa [p] using inst2 h.decLe.propType (S.B.P.litTy a) (S.B.P.litTy b)
  obtain ⟨r, hr, hd⟩ := S.decLe_intro_eq h hBle a b
  have c1 : E[(.nil : Ctx ζ 0 0 0)] ⊢
      S.iteApp p (S.decLeApp (S.B.P.lit a) (S.B.P.lit b)) t e ≡
      S.iteApp p (S.L.introApp p (S.Bl.lit (decide (a ≤ b))) r) t e : S.B.listU8 := by
    simpa [p] using inst4 h.iteCongr hp hd ht he
  have c2 : E[(.nil : Ctx ζ 0 0 0)] ⊢
      S.iteApp p (S.L.introApp p (S.Bl.lit (decide (a ≤ b))) r) t e ≡
      (if decide (a ≤ b) then t else e) : S.B.listU8 := by
    have hlit := inst4 (h.iteLit (decide (a ≤ b))) hp hr ht he
    cases hdec : decide (a ≤ b) <;> simpa [hdec] using hlit
  exact c1.trans c2

/-! ### Scalar validity and `Char.ofNat` reduction -/

theorem char_ofNat_valid_defeq (hE : EnvWF E) (h : S.Utf8Sch)
    (hBle : BoolEq S.B.P S.Bl S.bleOp (fun a b => decide (a ≤ b)))
    (c : Char) :
    ∃ h_c : Expr ζ 0 0,
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ h_c : S.validProp (S.B.P.lit c.toNat)) ∧
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ .app S.charOfNat (S.B.P.lit c.toNat) ≡
        ap₂ S.charOfNatAux (S.B.P.lit c.toNat) h_c : S.charTy) := by
  let n := S.B.P.lit c.toNat
  have hn : E[(.nil : Ctx ζ 0 0 0)] ⊢ n : S.B.P.nat := S.B.P.litTy c.toNat
  let p1 := S.leApp (S.B.P.lit (c.toNat + 1)) (S.B.P.lit 0xd800)
  let q1 := S.leApp (S.B.P.lit 0xe000) n
  let q2 := S.leApp (S.B.P.lit (c.toNat + 1)) (S.B.P.lit 0x110000)
  let q := S.andApp q1 q2
  let vp := S.validProp n
  have hp1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ p1 : prop := by
    simpa [p1] using inst2 h.decLe.propType (S.B.P.litTy (c.toNat + 1)) (S.B.P.litTy 0xd800)
  have hq1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ q1 : prop := by
    simpa [q1, n] using inst2 h.decLe.propType (S.B.P.litTy 0xe000) hn
  have hq2 : E[(.nil : Ctx ζ 0 0 0)] ⊢ q2 : prop := by
    simpa [q2] using inst2 h.decLe.propType (S.B.P.litTy (c.toNat + 1)) (S.B.P.litTy 0x110000)
  have hq : E[(.nil : Ctx ζ 0 0 0)] ⊢ q : prop := by
    simpa [q] using inst2 h.andTy hq1 hq2
  have hvp_eq : vp = S.orApp p1 q := rfl
  have hvdec_eq : S.validDec n =
      S.decOrApp p1 q (S.decLeApp (S.B.P.lit (c.toNat + 1)) (S.B.P.lit 0xd800))
        (S.decAndApp q1 q2 (S.decLeApp (S.B.P.lit 0xe000) n)
          (S.decLeApp (S.B.P.lit (c.toNat + 1)) (S.B.P.lit 0x110000))) := rfl
  have hvp : E[(.nil : Ctx ζ 0 0 0)] ⊢ vp : prop := by
    rw [hvp_eq]
    simpa using inst2 h.orTy hp1 hq
  let tFn := (.lam vp (ap₂ (w S.charOfNatAux) n.wk (v 0)) : Expr ζ 0 0)
  let eFn := S.elseFn.subst (σ1 n)
  have hσ1_0 : (σ1 n).lift 0 = n.wk := rfl
  have hσ1_1 : (σ1 n).lift 1 = v 0 := rfl
  have htFn : E[(.nil : Ctx ζ 0 0 0)] ⊢ tFn : arrow vp S.charTy := by
    have h1 := inst1 h.charOfNatThenTy hn
    simpa [tFn, vp, Expr.subst_lam, hσ1_0, hσ1_1] using h1
  have heFn : E[(.nil : Ctx ζ 0 0 0)] ⊢ eFn : arrow (S.L.not vp) S.charTy := by
    simpa [eFn, vp] using inst1 h.elseFnTy hn
  have hS12 : E[(.nil : Ctx ζ 0 0 0)] ⊢
      .app S.charOfNat n ≡ S.diteApp vp (S.validDec n) tFn eFn : S.charTy := by
    simpa [vp, tFn, eFn, Expr.subst_lam, hσ1_0, hσ1_1] using inst1 h.charOfNatEq hn
  have hbeta_gen : ∀ r : Expr ζ 0 0,
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ r : vp) →
      E[(.nil : Ctx ζ 0 0 0)] ⊢ .app tFn r ≡ ap₂ S.charOfNatAux n r : S.charTy := by
    intro r hr
    have hb := str_lam_app_beta hE hvp S.charTyTyped htFn hr
    have hinst : (ap₂ (w S.charOfNatAux) n.wk (v 0)).inst r = ap₂ S.charOfNatAux n r := by
      simp only [Expr.inst, ap₂, Expr.subst_app, Expr.wkClosed_subst, Expr.subst_var]
      congr 1; congr 1
      simpa [Expr.inst] using Expr.inst_wk n r
    simpa [tFn, hinst] using hb
  obtain ⟨r1, hr1, hd1⟩ := S.decLe_intro_eq h hBle (c.toNat + 1) 0xd800
  obtain ⟨r2, hr2, hd2⟩ := S.decLe_intro_eq h hBle 0xe000 c.toNat
  obtain ⟨r3, hr3, hd3⟩ := S.decLe_intro_eq h hBle (c.toNat + 1) 0x110000
  have hValid : c.toNat < 0xd800 ∨ (0xe000 ≤ c.toNat ∧ c.toNat < 0x110000) := c.valid
  rcases hValid with hlt | ⟨hge, hhi⟩
  · -- Case 1: c.toNat < 0xd800
    have hdec1 : decide (c.toNat + 1 ≤ 0xd800) = true := decide_eq_true (by omega)
    rw [hdec1] at hr1 hd1
    have hdq : E[(.nil : Ctx ζ 0 0 0)] ⊢
        S.decAndApp q1 q2 (S.decLeApp (S.B.P.lit 0xe000) n) (S.decLeApp (S.B.P.lit (c.toNat + 1)) (S.B.P.lit 0x110000)) :
        S.L.dec q := by
      simpa [q, q1, q2, n] using inst4 h.decAndTy hq1 hq2 hd2.left hd3.left
    have hdor1 : E[(.nil : Ctx ζ 0 0 0)] ⊢
        S.validDec n ≡ S.decOrApp p1 q (S.L.introApp p1 (S.Bl.lit true) r1)
          (S.decAndApp q1 q2 (S.decLeApp (S.B.P.lit 0xe000) n) (S.decLeApp (S.B.P.lit (c.toNat + 1)) (S.B.P.lit 0x110000))) :
        S.L.dec vp := by
      rw [hvdec_eq, hvp_eq]
      simpa using inst4 h.decOrTy hp1 hq hd1 hdq
    have hdor2 : E[(.nil : Ctx ζ 0 0 0)] ⊢
        S.decOrApp p1 q (S.L.introApp p1 (S.Bl.lit true) r1)
          (S.decAndApp q1 q2 (S.decLeApp (S.B.P.lit 0xe000) n) (S.decLeApp (S.B.P.lit (c.toNat + 1)) (S.B.P.lit 0x110000))) ≡
        S.L.introApp vp (S.Bl.lit true) (S.orInlApp p1 q r1) :
        S.L.dec vp := by
      rw [hvp_eq]
      simpa using inst4 h.decOrTrueL hp1 hq hr1 hdq
    have hhcRefl : E[(.nil : Ctx ζ 0 0 0)] ⊢
        S.orInlApp p1 q r1 : S.L.reflApp (S.Bl.lit true) vp := by
      rw [hvp_eq]
      simpa using inst3 h.orInlTy hp1 hq hr1
    have hreflEq : E[(.nil : Ctx ζ 0 0 0)] ⊢ S.L.reflApp (S.Bl.lit true) vp ≡ vp : prop := by
      simpa using inst1 (h.reflectsLit true) hvp
    have hhc : E[(.nil : Ctx ζ 0 0 0)] ⊢ S.orInlApp p1 q r1 : vp :=
      Defeq.defeqDF hreflEq hhcRefl
    have hdite1 : E[(.nil : Ctx ζ 0 0 0)] ⊢
        S.diteApp vp (S.validDec n) tFn eFn ≡
        S.diteApp vp (S.L.introApp vp (S.Bl.lit true) (S.orInlApp p1 q r1)) tFn eFn : S.charTy := by
      simpa using inst4 h.diteCongr hvp (hdor1.trans hdor2) htFn heFn
    have hdite2 : E[(.nil : Ctx ζ 0 0 0)] ⊢
        S.diteApp vp (S.L.introApp vp (S.Bl.lit true) (S.orInlApp p1 q r1)) tFn eFn ≡
        .app tFn (S.orInlApp p1 q r1) : S.charTy := by
      simpa using inst4 h.diteTrue hvp hhcRefl htFn heFn
    have hbeta := hbeta_gen (S.orInlApp p1 q r1) hhc
    exact ⟨S.orInlApp p1 q r1, hhc, hS12.trans (hdite1.trans (hdite2.trans hbeta))⟩
  · -- Case 2: 0xe000 ≤ c.toNat < 0x110000
    have hdec1 : decide (c.toNat + 1 ≤ 0xd800) = false := decide_eq_false (by omega)
    have hdec2 : decide (0xe000 ≤ c.toNat) = true := decide_eq_true (by omega)
    have hdec3 : decide (c.toNat + 1 ≤ 0x110000) = true := decide_eq_true (by omega)
    rw [hdec1] at hr1 hd1
    rw [hdec2] at hr2 hd2
    rw [hdec3] at hr3 hd3
    have hdand1 : E[(.nil : Ctx ζ 0 0 0)] ⊢
        S.decAndApp q1 q2 (S.decLeApp (S.B.P.lit 0xe000) n) (S.decLeApp (S.B.P.lit (c.toNat + 1)) (S.B.P.lit 0x110000)) ≡
        S.decAndApp q1 q2 (S.L.introApp q1 (S.Bl.lit true) r2) (S.L.introApp q2 (S.Bl.lit true) r3) :
        S.L.dec q := by
      simpa [q, q1, q2, n] using inst4 h.decAndTy hq1 hq2 hd2 hd3
    have hdand2 : E[(.nil : Ctx ζ 0 0 0)] ⊢
        S.decAndApp q1 q2 (S.L.introApp q1 (S.Bl.lit true) r2) (S.L.introApp q2 (S.Bl.lit true) r3) ≡
        S.L.introApp q (S.Bl.lit true) (S.andIntroApp q1 q2 r2 r3) :
        S.L.dec q := by
      simpa [q] using inst4 h.decAndTrue hq1 hq2 hr2 hr3
    have handRefl : E[(.nil : Ctx ζ 0 0 0)] ⊢
        S.andIntroApp q1 q2 r2 r3 : S.L.reflApp (S.Bl.lit true) q := by
      simpa [q] using inst4 h.andIntroTy hq1 hq2 hr2 hr3
    have hdor1 : E[(.nil : Ctx ζ 0 0 0)] ⊢
        S.validDec n ≡ S.decOrApp p1 q (S.L.introApp p1 (S.Bl.lit false) r1)
          (S.L.introApp q (S.Bl.lit true) (S.andIntroApp q1 q2 r2 r3)) :
        S.L.dec vp := by
      rw [hvdec_eq, hvp_eq]
      simpa using inst4 h.decOrTy hp1 hq hd1 (hdand1.trans hdand2)
    have hdor2 : E[(.nil : Ctx ζ 0 0 0)] ⊢
        S.decOrApp p1 q (S.L.introApp p1 (S.Bl.lit false) r1)
          (S.L.introApp q (S.Bl.lit true) (S.andIntroApp q1 q2 r2 r3)) ≡
        S.L.introApp vp (S.Bl.lit true) (S.orInrApp p1 q (S.andIntroApp q1 q2 r2 r3)) :
        S.L.dec vp := by
      rw [hvp_eq]
      simpa using inst4 h.decOrFalseTrue hp1 hq hr1 handRefl
    have hhcRefl : E[(.nil : Ctx ζ 0 0 0)] ⊢
        S.orInrApp p1 q (S.andIntroApp q1 q2 r2 r3) : S.L.reflApp (S.Bl.lit true) vp := by
      rw [hvp_eq]
      simpa using inst3 h.orInrTy hp1 hq handRefl
    have hreflEq : E[(.nil : Ctx ζ 0 0 0)] ⊢ S.L.reflApp (S.Bl.lit true) vp ≡ vp : prop := by
      simpa using inst1 (h.reflectsLit true) hvp
    have hhc : E[(.nil : Ctx ζ 0 0 0)] ⊢ S.orInrApp p1 q (S.andIntroApp q1 q2 r2 r3) : vp :=
      Defeq.defeqDF hreflEq hhcRefl
    have hdite1 : E[(.nil : Ctx ζ 0 0 0)] ⊢
        S.diteApp vp (S.validDec n) tFn eFn ≡
        S.diteApp vp (S.L.introApp vp (S.Bl.lit true) (S.orInrApp p1 q (S.andIntroApp q1 q2 r2 r3))) tFn eFn :
        S.charTy := by
      simpa using inst4 h.diteCongr hvp (hdor1.trans hdor2) htFn heFn
    have hdite2 : E[(.nil : Ctx ζ 0 0 0)] ⊢
        S.diteApp vp (S.L.introApp vp (S.Bl.lit true) (S.orInrApp p1 q (S.andIntroApp q1 q2 r2 r3))) tFn eFn ≡
        .app tFn (S.orInrApp p1 q (S.andIntroApp q1 q2 r2 r3)) : S.charTy := by
      simpa using inst4 h.diteTrue hvp hhcRefl htFn heFn
    have hbeta := hbeta_gen (S.orInrApp p1 q (S.andIntroApp q1 q2 r2 r3)) hhc
    exact ⟨S.orInrApp p1 q (S.andIntroApp q1 q2 r2 r3), hhc,
      hS12.trans (hdite1.trans (hdite2.trans hbeta))⟩

/-! ### Single-scalar UTF-8 encoding across all 4 RFC 3629 intervals -/

private theorem arith_mod_add_eq (h : S.Utf8Sch)
    (hAdd : NatEq S.B.P S.addOp Nat.add)
    (hMod : NatEq S.B.P S.modOp Nat.mod)
    (v m a : Nat) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢
      ap₂ S.addOp (ap₂ S.modOp (S.B.P.lit v) (S.B.P.lit m)) (S.B.P.lit a) ≡
      S.B.P.lit ((v % m) + a) : S.B.P.nat := by
  have hm : E[(.nil : Ctx ζ 0 0 0)] ⊢
      ap₂ S.modOp (S.B.P.lit v) (S.B.P.lit m) ≡ S.B.P.lit (v % m) : S.B.P.nat := hMod v m
  have ha1 : E[(.nil : Ctx ζ 0 0 0)] ⊢
      ap₂ S.addOp (ap₂ S.modOp (S.B.P.lit v) (S.B.P.lit m)) (S.B.P.lit a) ≡
      ap₂ S.addOp (S.B.P.lit (v % m)) (S.B.P.lit a) : S.B.P.nat := by
    simpa using inst2 h.addCongr hm (S.B.P.litTy a)
  exact ha1.trans (hAdd (v % m) a)

private theorem arith_div_mod_add_eq (h : S.Utf8Sch)
    (hAdd : NatEq S.B.P S.addOp Nat.add)
    (hDiv : NatEq S.B.P S.divOp Nat.div)
    (hMod : NatEq S.B.P S.modOp Nat.mod)
    (v d m a : Nat) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢
      ap₂ S.addOp (ap₂ S.modOp (ap₂ S.divOp (S.B.P.lit v) (S.B.P.lit d)) (S.B.P.lit m)) (S.B.P.lit a) ≡
      S.B.P.lit (((v / d) % m) + a) : S.B.P.nat := by
  have hd : E[(.nil : Ctx ζ 0 0 0)] ⊢
      ap₂ S.divOp (S.B.P.lit v) (S.B.P.lit d) ≡ S.B.P.lit (v / d) : S.B.P.nat := hDiv v d
  have hm1 : E[(.nil : Ctx ζ 0 0 0)] ⊢
      ap₂ S.modOp (ap₂ S.divOp (S.B.P.lit v) (S.B.P.lit d)) (S.B.P.lit m) ≡
      ap₂ S.modOp (S.B.P.lit (v / d)) (S.B.P.lit m) : S.B.P.nat := by
    simpa using inst2 h.modCongr hd (S.B.P.litTy m)
  have hm2 : E[(.nil : Ctx ζ 0 0 0)] ⊢
      ap₂ S.modOp (S.B.P.lit (v / d)) (S.B.P.lit m) ≡ S.B.P.lit ((v / d) % m) : S.B.P.nat :=
    hMod (v / d) m
  have hm := hm1.trans hm2
  have ha1 : E[(.nil : Ctx ζ 0 0 0)] ⊢
      ap₂ S.addOp (ap₂ S.modOp (ap₂ S.divOp (S.B.P.lit v) (S.B.P.lit d)) (S.B.P.lit m)) (S.B.P.lit a) ≡
      ap₂ S.addOp (S.B.P.lit ((v / d) % m)) (S.B.P.lit a) : S.B.P.nat := by
    simpa using inst2 h.addCongr hm (S.B.P.litTy a)
  exact ha1.trans (hAdd ((v / d) % m) a)

private theorem u8ListExpr_typed {xs : List (Expr ζ 0 0)}
    (hxs : ∀ a ∈ xs, E[(.nil : Ctx ζ 0 0 0)] ⊢ a : S.B.P.nat) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ S.u8ListExpr xs : S.B.listU8 := by
  induction xs with
  | nil => exact S.B.nilU8Ty
  | cons a tl ih =>
    have ha : E[(.nil : Ctx ζ 0 0 0)] ⊢ .app S.B.u8OfNat a : S.B.u8 :=
      str_app_arrow S.B.natTy S.B.u8Ty S.B.u8OfNatTy (hxs a (by simp))
    have htl := ih (fun x hx => hxs x (by simp [hx]))
    exact S.B.consU8_typed ha htl

private theorem utf8_branch_eq_aux (xs : List (Expr ζ 0 0)) (bs : List UInt8)
    (hlen : xs.length = bs.length)
    (heq : ∀ (i : Fin xs.length),
      E[(.nil : Ctx ζ 0 0 0)] ⊢ xs[i] ≡ S.B.P.lit (bs[i.cast hlen]).toNat : S.B.P.nat) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ S.u8ListExpr xs ≡ S.B.litU8List bs : S.B.listU8 := by
  induction xs generalizing bs with
  | nil =>
    cases bs with
    | nil => exact S.B.nilU8Ty
    | cons _ _ => simp at hlen
  | cons a tl ih =>
    cases bs with
    | nil => simp at hlen
    | cons b btl =>
      have h0 := heq ⟨0, by simp⟩
      have hhd := S.B.u8OfNat_congr h0
      have htl := ih btl (by simpa using hlen) (fun i => heq ⟨i.val + 1, by simp⟩)
      exact S.B.consU8_congr hhd htl

private theorem uint8_ofNat_toNat_of_lt {k : Nat} (hk : k < 256) :
    (UInt8.ofNat k).toNat = k := by
  simp [UInt8.toNat, UInt8.ofNat, Nat.mod_eq_of_lt hk]

theorem utf8IteRhs_defeq (h : S.Utf8Sch)
    (hBle : BoolEq S.B.P S.Bl S.bleOp (fun a b => decide (a ≤ b)))
    (hAdd : NatEq S.B.P S.addOp Nat.add)
    (hDiv : NatEq S.B.P S.divOp Nat.div)
    (hMod : NatEq S.B.P S.modOp Nat.mod)
    (c : Char) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢
      S.utf8IteRhs (S.B.P.lit c.toNat) ≡ S.B.litU8List (utf8Bytes c) : S.B.listU8 := by
  let v := c.toNat
  let n := S.B.P.lit v
  have hn : E[(.nil : Ctx ζ 0 0 0)] ⊢ n : S.B.P.nat := S.B.P.litTy v
  let b1 := S.u8ListExpr [n]
  let b2 := S.u8ListExpr
    [ap₂ S.addOp (ap₂ S.modOp (ap₂ S.divOp n (S.B.P.lit 64)) (S.B.P.lit 32)) (S.B.P.lit 192),
     ap₂ S.addOp (ap₂ S.modOp n (S.B.P.lit 64)) (S.B.P.lit 128)]
  let b3 := S.u8ListExpr
    [ap₂ S.addOp (ap₂ S.modOp (ap₂ S.divOp n (S.B.P.lit 4096)) (S.B.P.lit 16)) (S.B.P.lit 224),
     ap₂ S.addOp (ap₂ S.modOp (ap₂ S.divOp n (S.B.P.lit 64)) (S.B.P.lit 64)) (S.B.P.lit 128),
     ap₂ S.addOp (ap₂ S.modOp n (S.B.P.lit 64)) (S.B.P.lit 128)]
  let b4 := S.u8ListExpr
    [ap₂ S.addOp (ap₂ S.modOp (ap₂ S.divOp n (S.B.P.lit 262144)) (S.B.P.lit 8)) (S.B.P.lit 240),
     ap₂ S.addOp (ap₂ S.modOp (ap₂ S.divOp n (S.B.P.lit 4096)) (S.B.P.lit 64)) (S.B.P.lit 128),
     ap₂ S.addOp (ap₂ S.modOp (ap₂ S.divOp n (S.B.P.lit 64)) (S.B.P.lit 64)) (S.B.P.lit 128),
     ap₂ S.addOp (ap₂ S.modOp n (S.B.P.lit 64)) (S.B.P.lit 128)]
  have hb1 : E[(.nil : Ctx ζ 0 0 0)] ⊢ b1 : S.B.listU8 :=
    S.u8ListExpr_typed (fun a ha => by simp at ha; subst ha; exact hn)
  have hb2 : E[(.nil : Ctx ζ 0 0 0)] ⊢ b2 : S.B.listU8 :=
    S.u8ListExpr_typed (fun a ha => by
      simp at ha
      rcases ha with rfl | rfl
      · exact (S.arith_div_mod_add_eq h hAdd hDiv hMod v 64 32 192).left
      · exact (S.arith_mod_add_eq h hAdd hMod v 64 128).left)
  have hb3 : E[(.nil : Ctx ζ 0 0 0)] ⊢ b3 : S.B.listU8 :=
    S.u8ListExpr_typed (fun a ha => by
      simp at ha
      rcases ha with rfl | rfl | rfl
      · exact (S.arith_div_mod_add_eq h hAdd hDiv hMod v 4096 16 224).left
      · exact (S.arith_div_mod_add_eq h hAdd hDiv hMod v 64 64 128).left
      · exact (S.arith_mod_add_eq h hAdd hMod v 64 128).left)
  have hb4 : E[(.nil : Ctx ζ 0 0 0)] ⊢ b4 : S.B.listU8 :=
    S.u8ListExpr_typed (fun a ha => by
      simp at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact (S.arith_div_mod_add_eq h hAdd hDiv hMod v 262144 8 240).left
      · exact (S.arith_div_mod_add_eq h hAdd hDiv hMod v 4096 64 128).left
      · exact (S.arith_div_mod_add_eq h hAdd hDiv hMod v 64 64 128).left
      · exact (S.arith_mod_add_eq h hAdd hMod v 64 128).left)
  let ite3 := S.iteApp (S.leApp n (S.B.P.lit 0xffff)) (S.decLeApp n (S.B.P.lit 0xffff)) b3 b4
  have hite3_red := S.iteU8L_decLe_reduces h hBle v 0xffff hb3 hb4
  let ite2 := S.iteApp (S.leApp n (S.B.P.lit 0x7ff)) (S.decLeApp n (S.B.P.lit 0x7ff)) b2 ite3
  have hite2_red := S.iteU8L_decLe_reduces h hBle v 0x7ff hb2 hite3_red.left
  have hite1_red := S.iteU8L_decLe_reduces h hBle v 0x7f hb1 hite2_red.left
  have hfold : S.utf8IteRhs n =
      S.iteApp (S.leApp n (S.B.P.lit 0x7f)) (S.decLeApp n (S.B.P.lit 0x7f)) b1 ite2 := rfl
  rw [hfold]
  by_cases h1 : v ≤ 0x7f
  · have hd1 : decide (v ≤ 0x7f) = true := decide_eq_true h1
    rw [hd1] at hite1_red
    have hval : E[(.nil : Ctx ζ 0 0 0)] ⊢ b1 ≡ S.B.litU8List [UInt8.ofNat v] : S.B.listU8 := by
      refine S.utf8_branch_eq_aux _ _ rfl fun i => ?_
      match i with
      | ⟨0, _⟩ =>
        dsimp
        rw [uint8_ofNat_toNat_of_lt (by omega)]
        exact hn
    simpa [utf8Bytes, v, h1] using hite1_red.trans hval
  · have hd1 : decide (v ≤ 0x7f) = false := decide_eq_false h1
    rw [hd1] at hite1_red
    by_cases h2 : v ≤ 0x7ff
    · have hd2 : decide (v ≤ 0x7ff) = true := decide_eq_true h2
      rw [hd2] at hite2_red
      have hval : E[(.nil : Ctx ζ 0 0 0)] ⊢ b2 ≡ S.B.litU8List
          [UInt8.ofNat (((v / 64) % 32) + 192), UInt8.ofNat ((v % 64) + 128)] : S.B.listU8 := by
        refine S.utf8_branch_eq_aux _ _ rfl fun i => ?_
        match i with
        | ⟨0, _⟩ =>
          dsimp
          rw [uint8_ofNat_toNat_of_lt (by omega)]
          exact S.arith_div_mod_add_eq h hAdd hDiv hMod v 64 32 192
        | ⟨1, _⟩ =>
          dsimp
          rw [uint8_ofNat_toNat_of_lt (by omega)]
          exact S.arith_mod_add_eq h hAdd hMod v 64 128
      simpa [utf8Bytes, v, h1, h2] using hite1_red.trans (hite2_red.trans hval)
    · have hd2 : decide (v ≤ 0x7ff) = false := decide_eq_false h2
      rw [hd2] at hite2_red
      by_cases h3 : v ≤ 0xffff
      · have hd3 : decide (v ≤ 0xffff) = true := decide_eq_true h3
        rw [hd3] at hite3_red
        have hval : E[(.nil : Ctx ζ 0 0 0)] ⊢ b3 ≡ S.B.litU8List
            [UInt8.ofNat (((v / 4096) % 16) + 224),
             UInt8.ofNat (((v / 64) % 64) + 128),
             UInt8.ofNat ((v % 64) + 128)] : S.B.listU8 := by
          refine S.utf8_branch_eq_aux _ _ rfl fun i => ?_
          match i with
          | ⟨0, _⟩ =>
            dsimp
            rw [uint8_ofNat_toNat_of_lt (by omega)]
            exact S.arith_div_mod_add_eq h hAdd hDiv hMod v 4096 16 224
          | ⟨1, _⟩ =>
            dsimp
            rw [uint8_ofNat_toNat_of_lt (by omega)]
            exact S.arith_div_mod_add_eq h hAdd hDiv hMod v 64 64 128
          | ⟨2, _⟩ =>
            dsimp
            rw [uint8_ofNat_toNat_of_lt (by omega)]
            exact S.arith_mod_add_eq h hAdd hMod v 64 128
        simpa [utf8Bytes, v, h1, h2, h3] using
          hite1_red.trans (hite2_red.trans (hite3_red.trans hval))
      · have hd3 : decide (v ≤ 0xffff) = false := decide_eq_false h3
        rw [hd3] at hite3_red
        have hval : E[(.nil : Ctx ζ 0 0 0)] ⊢ b4 ≡ S.B.litU8List
            [UInt8.ofNat (((v / 262144) % 8) + 240),
             UInt8.ofNat (((v / 4096) % 64) + 128),
             UInt8.ofNat (((v / 64) % 64) + 128),
             UInt8.ofNat ((v % 64) + 128)] : S.B.listU8 := by
          refine S.utf8_branch_eq_aux _ _ rfl fun i => ?_
          match i with
          | ⟨0, _⟩ =>
            dsimp
            rw [uint8_ofNat_toNat_of_lt (by omega)]
            exact S.arith_div_mod_add_eq h hAdd hDiv hMod v 262144 8 240
          | ⟨1, _⟩ =>
            dsimp
            rw [uint8_ofNat_toNat_of_lt (by omega)]
            exact S.arith_div_mod_add_eq h hAdd hDiv hMod v 4096 64 128
          | ⟨2, _⟩ =>
            dsimp
            rw [uint8_ofNat_toNat_of_lt (by omega)]
            exact S.arith_div_mod_add_eq h hAdd hDiv hMod v 64 64 128
          | ⟨3, _⟩ =>
            dsimp
            rw [uint8_ofNat_toNat_of_lt (by omega)]
            exact S.arith_mod_add_eq h hAdd hMod v 64 128
        simpa [utf8Bytes, v, h1, h2, h3] using
          hite1_red.trans (hite2_red.trans (hite3_red.trans hval))

/-- Single-scalar reduction: `String.utf8EncodeChar (Char.ofNat (litN c.toNat)) ≡ litU8List (utf8Bytes c)`. -/
theorem utf8EncodeChar_defeq (hE : EnvWF E) (h : S.Utf8Sch)
    (hBle : BoolEq S.B.P S.Bl S.bleOp (fun a b => decide (a ≤ b)))
    (hAdd : NatEq S.B.P S.addOp Nat.add)
    (hDiv : NatEq S.B.P S.divOp Nat.div)
    (hMod : NatEq S.B.P S.modOp Nat.mod)
    (c : Char) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢
      .app S.utf8EncodeChar (.app S.charOfNat (S.B.P.lit c.toNat)) ≡
      S.B.litU8List (utf8Bytes c) : S.B.listU8 := by
  obtain ⟨h_c, hh_c, hChar⟩ := S.char_ofNat_valid_defeq hE h hBle c
  have h1 : E[(.nil : Ctx ζ 0 0 0)] ⊢
      .app S.utf8EncodeChar (.app S.charOfNat (S.B.P.lit c.toNat)) ≡
      .app S.utf8EncodeChar (ap₂ S.charOfNatAux (S.B.P.lit c.toNat) h_c) : S.B.listU8 := by
    simpa using inst1 h.utf8CharTy hChar
  have h2 : E[(.nil : Ctx ζ 0 0 0)] ⊢
      .app S.utf8EncodeChar (ap₂ S.charOfNatAux (S.B.P.lit c.toNat) h_c) ≡
      S.utf8IteRhs (S.B.P.lit c.toNat) : S.B.listU8 := by
    simpa using inst2 h.utf8Char (S.B.P.litTy c.toNat) hh_c
  exact h1.trans (h2.trans (S.utf8IteRhs_defeq h hBle hAdd hDiv hMod c))

/-! ### List append and flatMap inductions -/

theorem append_litU8List_defeq (h : S.Utf8Sch) :
    ∀ xs ys : List UInt8,
      E[(.nil : Ctx ζ 0 0 0)] ⊢
        ap₂ S.appendU8 (S.B.litU8List xs) (S.B.litU8List ys) ≡
        S.B.litU8List (xs ++ ys) : S.B.listU8
  | [], ys => by
    simpa [Utf8BytesSem.litU8List] using inst1 h.appendNil (S.B.litU8List_typed ys)
  | x :: tl, ys => by
    have hstep : E[(.nil : Ctx ζ 0 0 0)] ⊢
        ap₂ S.appendU8 (S.B.litU8List (x :: tl)) (S.B.litU8List ys) ≡
        ap₂ S.B.consU8 (.app S.B.u8OfNat (S.B.P.lit x.toNat))
          (ap₂ S.appendU8 (S.B.litU8List tl) (S.B.litU8List ys)) : S.B.listU8 := by
      simpa [Utf8BytesSem.litU8List] using
        inst3 h.appendCons (S.B.u8OfNat_typed x.toNat) (S.B.litU8List_typed tl) (S.B.litU8List_typed ys)
    have ih := append_litU8List_defeq h tl ys
    exact hstep.trans (S.B.consU8_congr (S.B.u8OfNat_typed x.toNat) ih)

theorem flatMap_litL_defeq (hE : EnvWF E) (h : S.Utf8Sch)
    (hBle : BoolEq S.B.P S.Bl S.bleOp (fun a b => decide (a ≤ b)))
    (hAdd : NatEq S.B.P S.addOp Nat.add)
    (hDiv : NatEq S.B.P S.divOp Nat.div)
    (hMod : NatEq S.B.P S.modOp Nat.mod) :
    ∀ cs : List Char,
      E[(.nil : Ctx ζ 0 0 0)] ⊢
        .app S.flatMapCharU8 (S.litL cs) ≡
        S.B.litU8List (cs.flatMap utf8Bytes) : S.B.listU8
  | [] => by
    simpa [litL, Utf8BytesSem.litU8List] using inst0 h.flatMapNil
  | c :: tl => by
    have hstep : E[(.nil : Ctx ζ 0 0 0)] ⊢
        .app S.flatMapCharU8 (S.litL (c :: tl)) ≡
        ap₂ S.appendU8 (.app S.utf8EncodeChar (.app S.charOfNat (S.B.P.lit c.toNat)))
          (.app S.flatMapCharU8 (S.litL tl)) : S.B.listU8 := by
      simpa [litL] using inst2 h.flatMapCons (S.charOfNat_typed c.toNat) (S.litL_typed tl)
    have hhd := S.utf8EncodeChar_defeq hE h hBle hAdd hDiv hMod c
    have htl := flatMap_litL_defeq hE h hBle hAdd hDiv hMod tl
    have hcongr : E[(.nil : Ctx ζ 0 0 0)] ⊢
        ap₂ S.appendU8 (.app S.utf8EncodeChar (.app S.charOfNat (S.B.P.lit c.toNat)))
          (.app S.flatMapCharU8 (S.litL tl)) ≡
        ap₂ S.appendU8 (S.B.litU8List (utf8Bytes c))
          (S.B.litU8List (tl.flatMap utf8Bytes)) : S.B.listU8 := by
      simpa using inst2 h.appendTy hhd htl
    have happ := S.append_litU8List_defeq h (utf8Bytes c) (tl.flatMap utf8Bytes)
    exact hstep.trans (hcongr.trans happ)

end Utf8Sem

end Model.Native
