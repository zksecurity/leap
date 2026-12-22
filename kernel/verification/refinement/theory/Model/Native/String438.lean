module

public import Model.Native.ByteArray
public import Metalean.Typing.Inversion
public import Metalean.Metatheory.Injectivity

/-!
# Valid-Unicode `String` literals and UTF-8 projection soundness (Lean 4.38)

Formalizes the semantic core for Lean 4.38 valid-Unicode `String` literals:
- `Utf8Sem` and `Utf8Sem.Utf8SchS` / `Utf8Sch` / `Utf8SchC`: environment-indexed typed ingredients
  and explicit individual typing/conversion schemas for RFC 3629 UTF-8 encoding of `List.{0} Char`
  into `List.{0} UInt8` (`char_ofNat_valid_defeq`, `utf8IteRhs_defeq`, `utf8EncodeChar_defeq`,
  `append_litU8List_defeq`, `flatMap_litL_defeq`), requiring only expression heads and their
  typings without installed `String` or `ByteArray` structure fields.
- `String438PkgSem`: environment-indexed typed ingredients for Lean 4.38 `String` carrying
  `ByteArrayPkgSem`, exact `Sort 1` sorts, installed 2-field `String` / `String.ofByteArray`
  coordinates (field 0 `ByteArray : Sort 1`, dependent field 1 `pField : Sort 0`), and stored
  `Inductive.IsStructure`. Name readings and role/decor bridges are established separately at the
  refinement layer.
- `String438SchS` / `String438Sch` / `String438SchC`: extends the `Utf8SchS` schemas with
  `strProj0` for `String.0 (String.ofList l)`.
- `litL_wkClosed_subst`, `litS_wkClosed_subst`, `litS_typed`, `string438_proj0_genericProjOK`,
  `string438_proj1_genericProjOK`, `string438_proj0_telescopeProjOK`,
  `string438_proj1_telescopeProjOK`, `string438_proj0_defeq`, `string438_proj1_proofIrrel`,
  `strMkApp_congr`, `string438_eta_defeq`, and `string438_eta_ctor_defeq`:
  `String.0 (litS s) ≡ litB s.toUTF8.data.toList : ByteArray`, stuck `String.1` proof irrelevance
  at `pField[litB s.toUTF8.data.toList / #0]`, and structure eta.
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

/-! ### Installed 4.38 `String` package (`String438PkgSem`) -/

/-- Semantic 4.38 `String` package over a well-formed environment `E`. -/
structure String438PkgSem {ζ : Sigs} (E : Env ζ) where
  B : ByteArrayPkgSem E
  Bl : Bools E
  L : LogicHeads E
  charTy : Expr ζ 0 0
  charOfNat : Expr ζ 0 0
  charOfNatAux : Expr ζ 0 0
  listChar : Expr ζ 0 0
  nilChar : Expr ζ 0 0
  consChar : Expr ζ 0 0
  stringOfList : Expr ζ 0 0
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
  ι_str : IndSig
  η_str : Head ζ (.inductive ι_str)
  s_str : Fin ι_str.nsorts
  c_str : Fin (ι_str.nctors s_str)
  hlevels : ι_str.nlevels = 0
  hparams : ι_str.nparams = 0
  hnfields : (ι_str.ctors s_str c_str).nfields = 2
  hstruct : (E.get η_str).block.IsStructure s_str c_str
  hlevel_str : (E.get η_str).block.level = .succ .zero
  hfield0_level :
    (((E.get η_str).block.ctors s_str c_str).ordinary ⟨0, by omega⟩).level = .succ .zero
  hfield0_type :
    Expr.subst (fun (i : Var (ι_str.nparams + 0)) => Fin.elim0 (i.cast (by omega : ι_str.nparams + 0 = 0)))
      ((((E.get η_str).block.ctors s_str c_str).ordinary ⟨0, by omega⟩).type.instL
        (fun (i : Fin ι_str.nlevels) => Fin.elim0 (i.cast hlevels))) = B.baTy
  hfield1_level :
    (((E.get η_str).block.ctors s_str c_str).ordinary ⟨1, by omega⟩).level = .zero
  pField : Expr ζ 0 1
  hfield1_type :
    Expr.subst (fun (i : Var (ι_str.nparams + 1)) => .var (i.cast (by omega : ι_str.nparams + 1 = 1)))
      ((((E.get η_str).block.ctors s_str c_str).ordinary ⟨1, by omega⟩).type.instL
        (fun (i : Fin ι_str.nlevels) => Fin.elim0 (i.cast hlevels))) = pField
  hpFieldTyped : E[tele1 B.baTy] ⊢ pField : .sort .zero
  stringOfListTyped :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ stringOfList :
      arrow listChar (.ind η_str s_str (fun i => Fin.elim0 (i.cast hlevels))
        (fun i => Fin.elim0 (i.cast hparams)) hstruct.no_indices.elim)

namespace String438PkgSem

variable {ζ : Sigs} {E : Env ζ} (S : String438PkgSem E)

/-- Forget installed `String` and `ByteArray` structure fields, retaining only the UTF-8 encoding heads and typings. -/
def toUtf8 : Utf8Sem E where
  B := S.B.toUtf8Bytes
  Bl := S.Bl
  L := S.L
  charTy := S.charTy
  charOfNat := S.charOfNat
  charOfNatAux := S.charOfNatAux
  listChar := S.listChar
  nilChar := S.nilChar
  consChar := S.consChar
  utf8EncodeChar := S.utf8EncodeChar
  flatMapCharU8 := S.flatMapCharU8
  appendU8 := S.appendU8
  iteU8L := S.iteU8L
  diteChar := S.diteChar
  orHead := S.orHead
  orInl := S.orInl
  orInr := S.orInr
  andHead := S.andHead
  andIntro := S.andIntro
  decOr := S.decOr
  decAnd := S.decAnd
  natLe := S.natLe
  natDecLe := S.natDecLe
  bleOp := S.bleOp
  addOp := S.addOp
  divOp := S.divOp
  modOp := S.modOp
  elseFn := S.elseFn
  charTyTyped := S.charTyTyped
  charOfNatTyped := S.charOfNatTyped
  listCharTyped := S.listCharTyped
  nilCharTyped := S.nilCharTyped
  consCharTyped := S.consCharTyped

/-- Empty level substitution `Fin ι_str.nlevels → Level ℓ`. -/
def ls0 {ℓ : Nat} : Fin S.ι_str.nlevels → Level ℓ :=
  fun i => Fin.elim0 (i.cast S.hlevels)

/-- Empty parameter substitution `Fin ι_str.nparams → Expr ζ ℓ n`. -/
def ps0 {ℓ n : Nat} : Fin S.ι_str.nparams → Expr ζ ℓ n :=
  fun i => Fin.elim0 (i.cast S.hparams)

/-- Field indices `0` (`toByteArray`) and `1` (`isValidUTF8`) of `String.ofByteArray`. -/
def f0 : Fin (S.ι_str.ctors S.s_str S.c_str).nfields := ⟨0, by rw [S.hnfields]; omega⟩
def f1 : Fin (S.ι_str.ctors S.s_str S.c_str).nfields := ⟨1, by rw [S.hnfields]; omega⟩

/-- Closed `String` inductive type at `ℓ = 0, n = 0`. -/
def strTy : Expr ζ 0 0 :=
  .ind S.η_str S.s_str S.ls0 S.ps0 S.hstruct.no_indices.elim

/-- Saturated `String.ofByteArray b h` constructor application. -/
def strMkApp (b h : Expr ζ 0 0) : Expr ζ 0 0 :=
  .ctor S.η_str S.s_str S.c_str S.ls0 S.ps0
    (fun f => if f.val = 0 then b else h) S.hstruct.recursive

/-- Canonical projection 0 on a `String` term `maj` at depth `n`. -/
def proj0N {n : Nat} (maj : Expr ζ 0 n) : Expr ζ 0 n :=
  canonicalProjTerm E S.η_str S.B.ηU S.s_str S.c_str S.hstruct.no_indices S.ls0 (.succ .zero)
    S.ps0 (.inl S.f0) maj

/-- Closed canonical projection 0 on a `String` term `maj`. -/
abbrev proj0 (maj : Expr ζ 0 0) : Expr ζ 0 0 := S.proj0N maj

/-- Closed canonical projection 1 on a `String` term `maj`. -/
def proj1 (maj : Expr ζ 0 0) : Expr ζ 0 0 :=
  canonicalProjTerm E S.η_str S.B.ηU S.s_str S.c_str S.hstruct.no_indices S.ls0 .zero
    S.ps0 (.inl S.f1) maj

@[simp] theorem proj0N_subst {k m : Nat} (maj : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (S.proj0N maj).subst σ = S.proj0N (maj.subst σ) := by
  simp only [proj0N, canonicalProjTerm_subst]
  congr 1; funext p; exact Fin.elim0 (p.cast S.hparams)

/-- Depth-polymorphic abbreviations for schema builders. -/
abbrev Ch {n : Nat} : Expr ζ 0 n := w S.charTy
abbrev ChL {n : Nat} : Expr ζ 0 n := w S.listChar
abbrev Str {n : Nat} : Expr ζ 0 n := w S.strTy

abbrev leApp {n : Nat} (a b : Expr ζ 0 n) : Expr ζ 0 n := S.toUtf8.leApp a b
abbrev decLeApp {n : Nat} (a b : Expr ζ 0 n) : Expr ζ 0 n := S.toUtf8.decLeApp a b
abbrev orApp {n : Nat} (p q : Expr ζ 0 n) : Expr ζ 0 n := S.toUtf8.orApp p q
abbrev andApp {n : Nat} (p q : Expr ζ 0 n) : Expr ζ 0 n := S.toUtf8.andApp p q
abbrev orInlApp {n : Nat} (p q r : Expr ζ 0 n) : Expr ζ 0 n := S.toUtf8.orInlApp p q r
abbrev orInrApp {n : Nat} (p q r : Expr ζ 0 n) : Expr ζ 0 n := S.toUtf8.orInrApp p q r
abbrev andIntroApp {n : Nat} (p q r₁ r₂ : Expr ζ 0 n) : Expr ζ 0 n := S.toUtf8.andIntroApp p q r₁ r₂
abbrev decOrApp {n : Nat} (p q d₁ d₂ : Expr ζ 0 n) : Expr ζ 0 n := S.toUtf8.decOrApp p q d₁ d₂
abbrev decAndApp {n : Nat} (p q d₁ d₂ : Expr ζ 0 n) : Expr ζ 0 n := S.toUtf8.decAndApp p q d₁ d₂
abbrev iteApp {n : Nat} (p d t e : Expr ζ 0 n) : Expr ζ 0 n := S.toUtf8.iteApp p d t e
abbrev diteApp {n : Nat} (p d t e : Expr ζ 0 n) : Expr ζ 0 n := S.toUtf8.diteApp p d t e
abbrev validProp {n : Nat} (x : Expr ζ 0 n) : Expr ζ 0 n := S.toUtf8.validProp x
abbrev validDec {n : Nat} (x : Expr ζ 0 n) : Expr ζ 0 n := S.toUtf8.validDec x
abbrev u8ListExpr {n : Nat} (xs : List (Expr ζ 0 n)) : Expr ζ 0 n := S.toUtf8.u8ListExpr xs
abbrev utf8IteRhs {n : Nat} (x : Expr ζ 0 n) : Expr ζ 0 n := S.toUtf8.utf8IteRhs x

/-- Named `List.{0} Char` expansion of a scalar list. -/
def litL : List Char → Expr ζ 0 0
  | [] => S.nilChar
  | c :: cs => ap₂ S.consChar (.app S.charOfNat (S.B.P.lit c.toNat)) (litL cs)

theorem litL_eq_toUtf8 (cs : List Char) :
    S.litL cs = S.toUtf8.litL cs := by
  induction cs with
  | nil => rfl
  | cons c tl ih => simp [litL, Utf8Sem.litL, toUtf8, ByteArrayPkgSem.toUtf8Bytes, ih]

/-- Uniform Metalean string literal expansion `String.ofList (litL s.toList)`. -/
def litS (s : String) : Expr ζ 0 0 :=
  .app S.stringOfList (S.litL s.toList)

/-! ### Explicit individual typing and conversion schemas (`String438SchS`) -/

/-- Explicit closed typing and conversion schemas for Lean 4.38 valid-Unicode `String` literals,
extending `Utf8Sem.Utf8SchS` with `strProj0` for `String.0 (String.ofList l)`. -/
structure String438SchS (Sch : SchemaPred ζ) : Prop extends S.toUtf8.Utf8SchS Sch where
  -- `String.0 (String.ofList l)`
  strProj0 : Sch (tele1 S.ChL) S.B.BA
    (S.proj0N (.app (w S.stringOfList) (v 0)))
    (S.B.baOfList (.app (w S.flatMapCharU8) (v 0)))

abbrev String438Sch := S.String438SchS (Inst E)
abbrev String438SchC := S.String438SchS (ClosedCheck E)

theorem String438SchS.map {S₁ S₂ : SchemaPred ζ}
    (fn : ∀ {k Γ T l r}, S₁ (k := k) Γ T l r → S₂ Γ T l r)
    (h : S.String438SchS S₁) : S.String438SchS S₂ where
  toUtf8SchS := h.toUtf8SchS.map fn
  strProj0 := fn h.strProj0

theorem String438SchC.toInst (hE : EnvWF E) (h : S.String438SchC) : S.String438Sch :=
  String438SchS.map S (inst_of_closed hE) h

/-! ### UTF-8 encoding lemmas delegated to `Utf8Sem` and `String` literal typing -/

theorem litL_wkClosed_subst {ℓ n m : Nat} (cs : List Char) (σ : Subst ζ ℓ n m) :
    ((S.litL cs).instL Fin.elim0).wkClosed.subst σ =
      ((S.litL cs).instL Fin.elim0).wkClosed := by
  rw [S.litL_eq_toUtf8]
  exact S.toUtf8.litL_wkClosed_subst cs σ

theorem litS_wkClosed_subst {ℓ n m : Nat} (s : String) (σ : Subst ζ ℓ n m) :
    ((S.litS s).instL Fin.elim0).wkClosed.subst σ =
      ((S.litS s).instL Fin.elim0).wkClosed :=
  Expr.wkClosed_subst _ σ

theorem litL_instL_id (cs : List Char) :
    (S.litL cs).instL (Fin.elim0 : Param 0 → Level 0) = S.litL cs := by
  rw [S.litL_eq_toUtf8]
  exact S.toUtf8.litL_instL_id cs

theorem litS_instL_id (s : String) :
    (S.litS s).instL (Fin.elim0 : Param 0 → Level 0) = S.litS s := by
  have hid : (Fin.elim0 : Param 0 → Level 0) = Level.param := funext fun i => i.elim0
  rw [hid]
  exact Expr.instL_param (S.litS s)

theorem charOfNat_typed (k : Nat) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ .app S.charOfNat (S.B.P.lit k) : S.charTy :=
  S.toUtf8.charOfNat_typed k

theorem litL_typed (cs : List Char) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ S.litL cs : S.listChar := by
  rw [S.litL_eq_toUtf8]
  exact S.toUtf8.litL_typed cs

theorem strTy_typed :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ S.strTy : .sort (.succ .zero) := by
  have hps : ∀ p, E[(.nil : Ctx ζ 0 0 0)] ⊢ S.ps0 p ≡ S.ps0 p :
      (E.get S.η_str).block.paramType S.ls0 S.ps0 p := fun p => Fin.elim0 (p.cast S.hparams)
  have h := Defeq.indDF (η := S.η_str) (s := S.s_str) (ls := S.ls0)
    (is₁ := S.hstruct.no_indices.elim) (is₂ := S.hstruct.no_indices.elim) hps
    (fun i => S.hstruct.no_indices.elim i)
  have hlv : (E.get S.η_str).block.level{S.ls0 (ℓ := 0)} = .succ .zero := by
    rw [S.hlevel_str]; rfl
  simpa [strTy, hlv] using h

theorem litS_typed (s : String) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ S.litS s : S.strTy :=
  str_app_arrow S.listCharTyped S.strTy_typed S.stringOfListTyped (S.litL_typed s.toList)

theorem litS_typed_ctx {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) (s : String) :
    E[Γ] ⊢ ((S.litS s).instL Fin.elim0).wkClosed : (S.strTy.instL Fin.elim0).wkClosed :=
  ((S.litS_typed s).instLevel Fin.elim0).wkClosed (Γ := Γ)

/-- `Nat.decLe a b` reduces to `Decidable.intro (Nat.le a b) (Bool.lit (decide (a ≤ b))) r`
with typed witness `r : Bool.Reflects (Bool.lit (decide (a ≤ b))) (Nat.le a b)`. -/
theorem decLe_intro_eq (h : S.String438Sch)
    (hBle : BoolEq S.B.P S.Bl S.bleOp (fun a b => decide (a ≤ b)))
    (a b : Nat) :
    ∃ r : Expr ζ 0 0,
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ r :
        S.L.reflApp (S.Bl.lit (decide (a ≤ b))) (S.leApp (S.B.P.lit a) (S.B.P.lit b))) ∧
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ S.decLeApp (S.B.P.lit a) (S.B.P.lit b) ≡
        S.L.introApp (S.leApp (S.B.P.lit a) (S.B.P.lit b)) (S.Bl.lit (decide (a ≤ b))) r :
        S.L.dec (S.leApp (S.B.P.lit a) (S.B.P.lit b))) :=
  S.toUtf8.decLe_intro_eq h.toUtf8SchS hBle a b

/-- `ite` at `List.{0} UInt8` reduces on `Nat.decLe (lit a) (lit b)`. -/
theorem iteU8L_decLe_reduces (h : S.String438Sch)
    (hBle : BoolEq S.B.P S.Bl S.bleOp (fun a b => decide (a ≤ b)))
    (a b : Nat) {t e : Expr ζ 0 0}
    (ht : E[(.nil : Ctx ζ 0 0 0)] ⊢ t : S.B.listU8)
    (he : E[(.nil : Ctx ζ 0 0 0)] ⊢ e : S.B.listU8) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢
      S.iteApp (S.leApp (S.B.P.lit a) (S.B.P.lit b)) (S.decLeApp (S.B.P.lit a) (S.B.P.lit b)) t e ≡
      (if decide (a ≤ b) then t else e) : S.B.listU8 :=
  S.toUtf8.iteU8L_decLe_reduces h.toUtf8SchS hBle a b ht he

theorem char_ofNat_valid_defeq (hE : EnvWF E) (h : S.String438Sch)
    (hBle : BoolEq S.B.P S.Bl S.bleOp (fun a b => decide (a ≤ b)))
    (c : Char) :
    ∃ h_c : Expr ζ 0 0,
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ h_c : S.validProp (S.B.P.lit c.toNat)) ∧
      (E[(.nil : Ctx ζ 0 0 0)] ⊢ .app S.charOfNat (S.B.P.lit c.toNat) ≡
        ap₂ S.charOfNatAux (S.B.P.lit c.toNat) h_c : S.charTy) :=
  S.toUtf8.char_ofNat_valid_defeq hE h.toUtf8SchS hBle c

theorem utf8IteRhs_defeq (h : S.String438Sch)
    (hBle : BoolEq S.B.P S.Bl S.bleOp (fun a b => decide (a ≤ b)))
    (hAdd : NatEq S.B.P S.addOp Nat.add)
    (hDiv : NatEq S.B.P S.divOp Nat.div)
    (hMod : NatEq S.B.P S.modOp Nat.mod)
    (c : Char) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢
      S.utf8IteRhs (S.B.P.lit c.toNat) ≡ S.B.litU8List (utf8Bytes c) : S.B.listU8 := by
  rw [S.B.litU8List_eq_toUtf8Bytes]
  exact S.toUtf8.utf8IteRhs_defeq h.toUtf8SchS hBle hAdd hDiv hMod c

/-- Single-scalar reduction: `String.utf8EncodeChar (Char.ofNat (litN c.toNat)) ≡ litU8List (utf8Bytes c)`. -/
theorem utf8EncodeChar_defeq (hE : EnvWF E) (h : S.String438Sch)
    (hBle : BoolEq S.B.P S.Bl S.bleOp (fun a b => decide (a ≤ b)))
    (hAdd : NatEq S.B.P S.addOp Nat.add)
    (hDiv : NatEq S.B.P S.divOp Nat.div)
    (hMod : NatEq S.B.P S.modOp Nat.mod)
    (c : Char) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢
      .app S.utf8EncodeChar (.app S.charOfNat (S.B.P.lit c.toNat)) ≡
      S.B.litU8List (utf8Bytes c) : S.B.listU8 := by
  rw [S.B.litU8List_eq_toUtf8Bytes]
  exact S.toUtf8.utf8EncodeChar_defeq hE h.toUtf8SchS hBle hAdd hDiv hMod c

theorem append_litU8List_defeq (h : S.String438Sch) (xs ys : List UInt8) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢
      ap₂ S.appendU8 (S.B.litU8List xs) (S.B.litU8List ys) ≡
      S.B.litU8List (xs ++ ys) : S.B.listU8 := by
  rw [S.B.litU8List_eq_toUtf8Bytes, S.B.litU8List_eq_toUtf8Bytes, S.B.litU8List_eq_toUtf8Bytes]
  exact S.toUtf8.append_litU8List_defeq h.toUtf8SchS xs ys

theorem flatMap_litL_defeq (hE : EnvWF E) (h : S.String438Sch)
    (hBle : BoolEq S.B.P S.Bl S.bleOp (fun a b => decide (a ≤ b)))
    (hAdd : NatEq S.B.P S.addOp Nat.add)
    (hDiv : NatEq S.B.P S.divOp Nat.div)
    (hMod : NatEq S.B.P S.modOp Nat.mod)
    (cs : List Char) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢
      .app S.flatMapCharU8 (S.litL cs) ≡
      S.B.litU8List (cs.flatMap utf8Bytes) : S.B.listU8 := by
  rw [S.litL_eq_toUtf8, S.B.litU8List_eq_toUtf8Bytes]
  exact S.toUtf8.flatMap_litL_defeq hE h.toUtf8SchS hBle hAdd hDiv hMod cs

/-! ### `GenericProjOK`/`TelescopeProjOK`, `String.0`, `String.1`, and eta -/

/-- `GenericProjOK` for `String.0` at sort level `1` (`Type 0`). -/
theorem string438_proj0_genericProjOK (hE : EnvWF E) {ℓ : Nat} :
    GenericProjOK E S.η_str S.B.ηU S.s_str S.c_str S.hstruct.no_indices (S.ls0 (ℓ := ℓ))
      (.succ .zero) (.inl S.f0) := by
  have h1 := GenericProjOK.of_allRecAllowed (hi := S.hstruct.no_indices) hE S.B.punitBlock
    S.hstruct.ctor_unique (ls := S.ls0 (ℓ := ℓ)) S.f0
    (fun j _ => S.hstruct.recAllowed_field S.ls0 j)
  have hlv : (((E.get S.η_str).block.ctors S.s_str S.c_str).ordinary S.f0).level{S.ls0 (ℓ := ℓ)} =
      .succ .zero := by
    dsimp only [f0]; rw [S.hfield0_level]; rfl
  rwa [hlv] at h1

/-- `GenericProjOK` for `String.1` (dependent field `pField[proj0 x / #0]`) at sort level `0` (`Prop`). -/
theorem string438_proj1_genericProjOK (hE : EnvWF E) {ℓ : Nat} :
    GenericProjOK E S.η_str S.B.ηU S.s_str S.c_str S.hstruct.no_indices (S.ls0 (ℓ := ℓ))
      .zero (.inl S.f1) := by
  have h1 := GenericProjOK.of_allRecAllowed (hi := S.hstruct.no_indices) hE S.B.punitBlock
    S.hstruct.ctor_unique (ls := S.ls0 (ℓ := ℓ)) S.f1
    (fun j _ => S.hstruct.recAllowed_field S.ls0 j)
  have hlv : (((E.get S.η_str).block.ctors S.s_str S.c_str).ordinary S.f1).level{S.ls0 (ℓ := ℓ)} =
      .zero := by
    dsimp only [f1]; rw [S.hfield1_level]; rfl
  rwa [hlv] at h1

/-- `TelescopeProjOK` for `String.0` at sort level `1` (`Type 0`). -/
theorem string438_proj0_telescopeProjOK (hE : EnvWF E) {ℓ : Nat}
    (perm : Perm (S.ι_str.allCtorArity (.inl S.s_str) S.c_str))
    (srcFields : Ctx ζ S.ι_str.nlevels S.ι_str.nparams
      (S.ι_str.nparams + S.ι_str.allCtorArity (.inl S.s_str) S.c_str))
    (hidx0 : splitFields (perm.toMeta ⟨0, by
      simp only [IndSig.allCtorArity, S.hnfields]; omega⟩) = .inl S.f0) :
    TelescopeProjOK E S.η_str S.B.ηU S.s_str S.c_str S.hstruct.no_indices (S.ls0 (ℓ := ℓ))
      (.succ .zero) perm srcFields ⟨0, by
        simp only [IndSig.allCtorArity, S.hnfields]; omega⟩ := by
  refine ⟨?_, fun f hfi => by simp at hfi⟩
  rw [hidx0]
  exact S.string438_proj0_genericProjOK hE

/-- `TelescopeProjOK` for `String.1` at sort level `0` (`Prop`), given field order `0 → f0`, `1 → f1`. -/
theorem string438_proj1_telescopeProjOK (hE : EnvWF E) {ℓ : Nat}
    (perm : Perm (S.ι_str.allCtorArity (.inl S.s_str) S.c_str))
    (srcFields : Ctx ζ S.ι_str.nlevels S.ι_str.nparams
      (S.ι_str.nparams + S.ι_str.allCtorArity (.inl S.s_str) S.c_str))
    (hidx0 : splitFields (perm.toMeta ⟨0, by
      simp only [IndSig.allCtorArity, S.hnfields]; omega⟩) = .inl S.f0)
    (hidx1 : splitFields (perm.toMeta ⟨1, by
      simp only [IndSig.allCtorArity, S.hnfields]; omega⟩) = .inl S.f1) :
    TelescopeProjOK E S.η_str S.B.ηU S.s_str S.c_str S.hstruct.no_indices (S.ls0 (ℓ := ℓ))
      .zero perm srcFields ⟨1, by
        simp only [IndSig.allCtorArity, S.hnfields]; omega⟩ := by
  refine ⟨?_, fun f hfi hft _ => ?_⟩
  · rw [hidx1]
    exact S.string438_proj1_genericProjOK hE
  · have hf0 : f = 0 := by simp at hfi; omega
    subst hf0
    refine ⟨.succ .zero, ?_⟩
    rw [hidx0]
    exact S.string438_proj0_genericProjOK hE (ℓ := ℓ)

/-- Field-0 projection on `litS s`: `String.0 (litS s) ≡ litB s.toUTF8.data.toList : ByteArray`. -/
theorem string438_proj0_defeq (hE : EnvWF E) (h : S.String438Sch)
    (hBle : BoolEq S.B.P S.Bl S.bleOp (fun a b => decide (a ≤ b)))
    (hAdd : NatEq S.B.P S.addOp Nat.add)
    (hDiv : NatEq S.B.P S.divOp Nat.div)
    (hMod : NatEq S.B.P S.modOp Nat.mod)
    (s : String) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ S.proj0 (S.litS s) ≡ S.B.litB s.toUTF8.data.toList : S.B.baTy := by
  have h1 : E[(.nil : Ctx ζ 0 0 0)] ⊢
      S.proj0 (S.litS s) ≡ S.B.baMkApp (.app S.B.arrMkU8 (.app S.flatMapCharU8 (S.litL s.toList))) :
      S.B.baTy := by
    simpa [litS, proj0, ByteArrayPkgSem.baOfList] using inst1 h.strProj0 (S.litL_typed s.toList)
  have hfm := S.flatMap_litL_defeq hE h hBle hAdd hDiv hMod s.toList
  have h2 := S.B.baMkApp_congr hE (S.B.arrMkU8_congr hfm)
  rw [flatMap_utf8Bytes_eq_toUTF8] at h2
  exact h1.trans h2

private theorem string_motive0_inst (maj : Expr ζ 0 0) :
    (canonicalProjMotive E S.η_str S.B.ηU S.s_str S.c_str S.hstruct.no_indices S.ls0 S.ps0
      (.inl S.f0)).inst maj = S.B.baTy := by
  dsimp only [canonicalProjMotive]
  rw [canonicalOrdProjMotive]
  simp only [Expr.inst, Expr.subst_subst]
  rw [← S.hfield0_type]
  congr 1
  funext i; exact Fin.elim0 (i.cast (by simp [f0, S.hparams]))

private theorem string_motive1_inst (maj : Expr ζ 0 0) :
    (canonicalProjMotive E S.η_str S.B.ηU S.s_str S.c_str S.hstruct.no_indices S.ls0 S.ps0
      (.inl S.f1)).inst maj = S.pField.inst (S.proj0 maj) := by
  have hsub : ∀ e : Expr ζ 0 0,
      (((E.get S.η_str).block.ctors S.s_str S.c_str).ordinary S.f1).type{S.ls0}.subst
        (fun _ => e) = S.pField.inst e := by
    intro e
    have h2 := congrArg (·.subst (σ1 e)) S.hfield1_type
    rw [Expr.subst_subst] at h2
    have hcomp : Subst.comp
        (fun (i : Var (S.ι_str.nparams + 1)) => .var (i.cast (by rw [S.hparams] : S.ι_str.nparams + 1 = 1)))
        (σ1 e) = fun _ => e := by
      funext i
      simp only [Subst.comp, Expr.subst_var, σ1]
      have hi : i.cast (by rw [S.hparams] : S.ι_str.nparams + 1 = 1) = Fin.last 0 :=
        Subsingleton.elim _ _
      rw [hi]; rfl
    have hinst : S.pField.subst (σ1 e) = S.pField.inst e := rfl
    dsimp only [f1, ls0]
    rw [hcomp, hinst] at h2
    exact h2
  dsimp only [canonicalProjMotive]
  rw [canonicalOrdProjMotive]
  conv_lhs => simp only [Expr.inst, Expr.subst_subst]
  by_cases hm : (((E.get S.η_str).block.ctors S.s_str S.c_str).ordinary S.f1).type.mentions
      ⟨S.ι_str.nparams + 0, by dsimp [f1]; omega⟩ = true
  · have hsub2 : Subst.comp
      (Fin.append (fun p => (S.ps0 (ℓ := 0) (n := 0) p).wk) (fun j : Fin S.f1.val =>
        if (((E.get S.η_str).block.ctors S.s_str S.c_str).ordinary S.f1).type.mentions
            ⟨S.ι_str.nparams + j.val, by dsimp [f1]; omega⟩ = true then
          derivedProjTerm E S.η_str S.B.ηU S.s_str S.c_str S.hstruct.no_indices S.ls0
            (((E.get S.η_str).block.ctors S.s_str S.c_str).ordinary ⟨j.val, by dsimp [f1]; have := S.hnfields; omega⟩).level{S.ls0}
            (fun p => (S.ps0 p).wk)
            (canonicalOrdProjMotive E S.η_str S.B.ηU S.s_str S.c_str S.hstruct.no_indices S.ls0
              (fun p => (S.ps0 p).wk) ⟨j.val, by dsimp [f1]; have := S.hnfields; omega⟩)
            (.inl ⟨j.val, by dsimp [f1]; have := S.hnfields; omega⟩) (.var (Fin.last 0))
        else .var (Fin.last 0)))
      (Subst.extend Subst.id maj) = fun _ => S.proj0 maj := by
      funext v
      have hv : v = Fin.natAdd S.ι_str.nparams ⟨0, by dsimp [f1]; omega⟩ := by
        apply Fin.ext; have := v.isLt; dsimp [f1] at this ⊢; have := S.hparams; omega
      subst hv
      simp only [Subst.comp, Fin.append_right, hm, ↓reduceIte, derivedProjTerm_subst,
        canonicalOrdProjMotive_subst, Expr.subst_var, Subst.extend_last]
      have hlv : (((E.get S.η_str).block.ctors S.s_str S.c_str).ordinary ⟨0, by rw [S.hnfields]; omega⟩).level{S.ls0 (ℓ := 0)} =
          .succ .zero := by rw [S.hfield0_level]; rfl
      have hps : (fun p => ((S.ps0 (ℓ := 0) (n := 0) p).wk).subst (Subst.extend Subst.id maj)) =
          S.ps0 (ℓ := 0) (n := 0) := by
        funext p; exact Fin.elim0 (p.cast S.hparams)
      simp only [proj0, proj0N, canonicalProjTerm, canonicalProjMotive, hps, hlv]
      rfl
    rw [hsub2]
    exact hsub (S.proj0 maj)
  · rw [← hsub (S.proj0 maj)]
    apply Expr.subst_eq_of_agrees_on_mentions
    intro i hi
    rw [Expr.mentions_instL] at hi
    have hi0 : i = ⟨S.ι_str.nparams + 0, by dsimp [f1]; omega⟩ := by
      apply Fin.ext; have := i.isLt; dsimp [f1] at this ⊢; have := S.hparams; omega
    subst hi0; exact absurd hi hm

/-- Field-1 proof irrelevance: `String.1 (litS s)` has type `pField[litB s.toUTF8.data.toList / #0]` and converts
with any proof `hProof` of that proposition by proof irrelevance. -/
theorem string438_proj1_proofIrrel (hE : EnvWF E) (h : S.String438Sch)
    (hBle : BoolEq S.B.P S.Bl S.bleOp (fun a b => decide (a ≤ b)))
    (hAdd : NatEq S.B.P S.addOp Nat.add)
    (hDiv : NatEq S.B.P S.divOp Nat.div)
    (hMod : NatEq S.B.P S.modOp Nat.mod)
    (s : String) {hProof : Expr ζ 0 0}
    (hhProof : E[(.nil : Ctx ζ 0 0 0)] ⊢ hProof : S.pField.inst (S.B.litB s.toUTF8.data.toList)) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ S.proj1 (S.litS s) ≡ hProof :
      S.pField.inst (S.B.litB s.toUTF8.data.toList) := by
  have hgp1 := S.string438_proj1_genericProjOK hE (ℓ := 0)
  have hps : ∀ p, E[(.nil : Ctx ζ 0 0 0)] ⊢ S.ps0 p :
      (E.get S.η_str).block.paramType S.ls0 S.ps0 p := fun p => Fin.elim0 (p.cast S.hparams)
  have hp1_ty := hgp1.hasType hE hps (S.litS_typed s)
  rw [S.string_motive1_inst] at hp1_ty
  have hp0_eq := S.string438_proj0_defeq hE h hBle hAdd hDiv hMod s
  have hprop_eq : E[(.nil : Ctx ζ 0 0 0)] ⊢
      S.pField.inst (S.proj0 (S.litS s)) ≡ S.pField.inst (S.B.litB s.toUTF8.data.toList) : .sort .zero :=
    S.hpFieldTyped.inst_congr hp0_eq
  have hp1_conv : E[(.nil : Ctx ζ 0 0 0)] ⊢
      S.proj1 (S.litS s) : S.pField.inst (S.B.litB s.toUTF8.data.toList) :=
    Defeq.defeqDF hprop_eq hp1_ty
  exact Defeq.proofIrrel hprop_eq.symm.left hp1_conv hhProof

/-- Constructor congruence for `String.ofByteArray b h` at `String`. -/
theorem strMkApp_congr {b₁ b₂ h₁ h₂ : Expr ζ 0 0}
    (hb : E[(.nil : Ctx ζ 0 0 0)] ⊢ b₁ ≡ b₂ : S.B.baTy)
    (hh : E[(.nil : Ctx ζ 0 0 0)] ⊢ h₁ ≡ h₂ : S.pField.inst b₁) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ S.strMkApp b₁ h₁ ≡ S.strMkApp b₂ h₂ : S.strTy := by
  have hps : ∀ p, E[(.nil : Ctx ζ 0 0 0)] ⊢ S.ps0 p :
      (E.get S.η_str).block.paramType S.ls0 S.ps0 p := fun p => Fin.elim0 (p.cast S.hparams)
  let fds₁ : Fin (S.ι_str.ctors S.s_str S.c_str).nfields → Expr ζ 0 0 :=
    fun f => if f.val = 0 then b₁ else h₁
  let fds₂ : Fin (S.ι_str.ctors S.s_str S.c_str).nfields → Expr ζ 0 0 :=
    fun f => if f.val = 0 then b₂ else h₂
  have hsub0 : ∀ fds : Fin (S.ι_str.ctors S.s_str S.c_str).nfields → Expr ζ 0 0,
      (((E.get S.η_str).block.ctors S.s_str S.c_str).ordinary S.f0).type{S.ls0}.subst
        (Fin.append S.ps0 fun previous : Fin S.f0.val => fds (previous.castLE S.f0.isLt.le)) =
      S.B.baTy := by
    intro fds
    have hsub : (Fin.append (S.ps0 (ℓ := 0) (n := 0)) fun previous : Fin S.f0.val =>
        fds (previous.castLE S.f0.isLt.le)) =
        fun (i : Var (S.ι_str.nparams + 0)) => Fin.elim0 (i.cast (by rw [S.hparams])) := by
      funext i; exact Fin.elim0 (i.cast (by simp [f0, S.hparams]))
    dsimp only [f0, ls0] at hsub ⊢
    rw [hsub]
    exact S.hfield0_type
  have hsub1 : ∀ fds : Fin (S.ι_str.ctors S.s_str S.c_str).nfields → Expr ζ 0 0,
      (((E.get S.η_str).block.ctors S.s_str S.c_str).ordinary S.f1).type{S.ls0}.subst
        (Fin.append S.ps0 fun previous : Fin S.f1.val => fds (previous.castLE S.f1.isLt.le)) =
      S.pField.inst (fds S.f0) := by
    intro fds
    have h2 := congrArg (·.subst (σ1 (fds S.f0))) S.hfield1_type
    rw [Expr.subst_subst] at h2
    have hcomp : Subst.comp
        (fun (i : Var (S.ι_str.nparams + 1)) => .var (i.cast (by rw [S.hparams] : S.ι_str.nparams + 1 = 1)))
        (σ1 (fds S.f0)) =
        Fin.append S.ps0 (fun previous : Fin S.f1.val => fds (previous.castLE S.f1.isLt.le)) := by
      funext i
      have hi : i = Fin.natAdd S.ι_str.nparams ⟨0, Nat.zero_lt_one⟩ := by
        apply Fin.ext; have := i.isLt; have := S.hparams; simp; omega
      subst hi
      simp only [Subst.comp, Expr.subst_var, σ1]
      have hcast : (Fin.natAdd S.ι_str.nparams ⟨0, Nat.zero_lt_one⟩).cast
          (by rw [S.hparams] : S.ι_str.nparams + 1 = 1) = Fin.last 0 := Subsingleton.elim _ _
      rw [hcast]
      change fds S.f0 = Fin.append S.ps0 (fun previous : Fin 1 => fds (previous.castLE S.f1.isLt.le))
        (Fin.natAdd S.ι_str.nparams ⟨0, Nat.zero_lt_one⟩)
      rw [Fin.append_right]
      rfl
    have hinst : S.pField.subst (σ1 (fds S.f0)) = S.pField.inst (fds S.f0) := rfl
    dsimp only [f1, ls0]
    rw [hcomp, hinst] at h2
    exact h2
  have hfs : ∀ f, E[(.nil : Ctx ζ 0 0 0)] ⊢ fds₁ f ≡ fds₂ f :
      (((E.get S.η_str).block.ctors S.s_str S.c_str).ordinary f).type{S.ls0}.subst
        (Fin.append S.ps0 fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)) := by
    intro f
    have hcases : f = S.f0 ∨ f = S.f1 := by
      by_cases h0 : f.val = 0
      · exact .inl (Fin.ext h0)
      · exact .inr (Fin.ext (by have := f.isLt; have := S.hnfields; dsimp [f1]; omega))
    rcases hcases with rfl | rfl
    · rw [hsub0]; exact hb
    · rw [hsub1]; exact hh
  have hft : ∀ f, E[(.nil : Ctx ζ 0 0 0)] ⊢
      ((E.get S.η_str).block.ctors S.s_str S.c_str).ordinaryFieldExpr S.ls0 S.ps0 fds₁ f ≡
      ((E.get S.η_str).block.ctors S.s_str S.c_str).ordinaryFieldExpr S.ls0 S.ps0 fds₂ f :
      .sort ((((E.get S.η_str).block.ctors S.s_str S.c_str).ordinary f).level{S.ls0}) := by
    intro f
    have hcases : f = S.f0 ∨ f = S.f1 := by
      by_cases h0 : f.val = 0
      · exact .inl (Fin.ext h0)
      · exact .inr (Fin.ext (by have := f.isLt; have := S.hnfields; dsimp [f1]; omega))
    rcases hcases with rfl | rfl
    · have hlv : (((E.get S.η_str).block.ctors S.s_str S.c_str).ordinary S.f0).level{S.ls0 (ℓ := 0)} =
          .succ .zero := by dsimp only [f0]; rw [S.hfield0_level]; rfl
      rw [hlv]; simp only [Ctor.ordinaryFieldExpr]; rw [hsub0, hsub0]
      have hpsB : ∀ p, E[(.nil : Ctx ζ 0 0 0)] ⊢ S.B.ps0 p ≡ S.B.ps0 p :
          (E.get S.B.η_ba).block.paramType S.B.ls0 S.B.ps0 p := fun p => Fin.elim0 (p.cast S.B.hparams)
      have h := Defeq.indDF (η := S.B.η_ba) (s := S.B.s_ba) (ls := S.B.ls0)
        (is₁ := S.B.hstruct.no_indices.elim) (is₂ := S.B.hstruct.no_indices.elim) hpsB
        (fun i => S.B.hstruct.no_indices.elim i)
      have hl : (E.get S.B.η_ba).block.level{S.B.ls0 (ℓ := 0)} = .succ .zero := by
        rw [S.B.hlevel_ba]; rfl
      simpa [ByteArrayPkgSem.baTy, hl] using h
    · have hlv : (((E.get S.η_str).block.ctors S.s_str S.c_str).ordinary S.f1).level{S.ls0 (ℓ := 0)} =
          .zero := by dsimp only [f1]; rw [S.hfield1_level]; rfl
      rw [hlv]; simp only [Ctor.ordinaryFieldExpr]; rw [hsub1, hsub1]
      exact S.hpFieldTyped.inst_congr hb
  have hti : ∀ fds : Fin (S.ι_str.ctors S.s_str S.c_str).nfields → Expr ζ 0 0,
      ((E.get S.η_str).block.ctors S.s_str S.c_str).targetIndex S.ls0 S.ps0 fds =
        S.hstruct.no_indices.elim := fun _ => funext fun i => S.hstruct.no_indices.elim i
  have ht : E[(.nil : Ctx ζ 0 0 0)] ⊢
      .ind S.η_str S.s_str S.ls0 S.ps0 (((E.get S.η_str).block.ctors S.s_str S.c_str).targetIndex S.ls0 S.ps0 fds₁) ≡
      .ind S.η_str S.s_str S.ls0 S.ps0 (((E.get S.η_str).block.ctors S.s_str S.c_str).targetIndex S.ls0 S.ps0 fds₂) :
      .sort (E.get S.η_str).block.level{S.ls0} := by
    rw [hti, hti]
    exact Defeq.indDF hps (fun i => S.hstruct.no_indices.elim i)
  have hcongr := Defeq.ctorDF
    (recFds₁ := S.hstruct.recursive) (recFds₂ := S.hstruct.recursive)
    (recFieldLevels := (S.hstruct.no_recursive S.s_str S.c_str).elim)
    hps hfs (S.hstruct.no_recursive S.s_str S.c_str).elim hft
    (S.hstruct.no_recursive S.s_str S.c_str).elim ht
  simpa [strMkApp, strTy, hti, fds₁, fds₂] using hcongr

/-- Structure eta: `litS s ≡ String.ofByteArray (litB s.toUTF8.data.toList) (String.1 (litS s)) : String`. -/
theorem string438_eta_defeq (hE : EnvWF E) (h : S.String438Sch)
    (hBle : BoolEq S.B.P S.Bl S.bleOp (fun a b => decide (a ≤ b)))
    (hAdd : NatEq S.B.P S.addOp Nat.add)
    (hDiv : NatEq S.B.P S.divOp Nat.div)
    (hMod : NatEq S.B.P S.modOp Nat.mod)
    (s : String) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ S.litS s ≡
      S.strMkApp (S.B.litB s.toUTF8.data.toList) (S.proj1 (S.litS s)) : S.strTy := by
  have hB := hE.inductiveWF S.η_str
  have hps : ∀ p, E[(.nil : Ctx ζ 0 0 0)] ⊢ S.ps0 p :
      (E.get S.η_str).block.paramType S.ls0 S.ps0 p := fun p => Fin.elim0 (p.cast S.hparams)
  have hmaj := S.litS_typed s
  have hreb : E[(.nil : Ctx ζ 0 0 0)] ⊢ S.hstruct.rebuildTerm S.η_str S.ls0 S.ps0 (S.litS s) : S.strTy :=
    S.hstruct.rebuildTerm_hasType hB S.hstruct.no_indices.elim .nil hps hmaj
  have heta : E[(.nil : Ctx ζ 0 0 0)] ⊢
      S.litS s ≡ S.hstruct.rebuildTerm S.η_str S.ls0 S.ps0 (S.litS s) : S.strTy :=
    (Defeq.etaStruct S.hstruct hps hmaj hreb).symm
  have hgp0 := S.string438_proj0_genericProjOK hE (ℓ := 0)
  have hgp1 := S.string438_proj1_genericProjOK hE (ℓ := 0)
  have hbr0 := hgp0.defeq_structProj S.hstruct S.f0 hE .nil hps hmaj
  rw [S.string_motive0_inst] at hbr0
  have hbr1 := hgp1.defeq_structProj S.hstruct S.f1 hE .nil hps hmaj
  rw [S.string_motive1_inst] at hbr1
  have hp0_eq := S.string438_proj0_defeq hE h hBle hAdd hDiv hMod s
  have hf0_eq : E[(.nil : Ctx ζ 0 0 0)] ⊢
      S.hstruct.projTerm S.η_str S.ls0 S.ps0 S.f0 (S.litS s) ≡ S.B.litB s.toUTF8.data.toList : S.B.baTy :=
    hbr0.symm.trans hp0_eq
  have hprop_br0 : E[(.nil : Ctx ζ 0 0 0)] ⊢
      S.pField.inst (S.proj0 (S.litS s)) ≡
      S.pField.inst (S.hstruct.projTerm S.η_str S.ls0 S.ps0 S.f0 (S.litS s)) : .sort .zero :=
    S.hpFieldTyped.inst_congr hbr0
  have hf1_eq : E[(.nil : Ctx ζ 0 0 0)] ⊢
      S.hstruct.projTerm S.η_str S.ls0 S.ps0 S.f1 (S.litS s) ≡ S.proj1 (S.litS s) :
      S.pField.inst (S.hstruct.projTerm S.η_str S.ls0 S.ps0 S.f0 (S.litS s)) :=
    Defeq.defeqDF hprop_br0 hbr1.symm
  have hreb_eq : S.hstruct.rebuildTerm S.η_str S.ls0 S.ps0 (S.litS s) =
      S.strMkApp (S.hstruct.projTerm S.η_str S.ls0 S.ps0 S.f0 (S.litS s))
        (S.hstruct.projTerm S.η_str S.ls0 S.ps0 S.f1 (S.litS s)) := by
    simp only [Inductive.IsStructure.rebuildTerm, strMkApp]
    congr 1
    funext f
    by_cases h0 : f.val = 0
    · have hf : f = S.f0 := Fin.ext h0
      subst hf; simp [f0]
    · have hf : f = S.f1 := Fin.ext (by have := f.isLt; have := S.hnfields; dsimp [f1]; omega)
      subst hf; simp [f1]
  rw [hreb_eq] at heta
  exact heta.trans (S.strMkApp_congr hf0_eq hf1_eq)

/-- Constructor-comparison eta: `litS s` converts with `String.ofByteArray b hProof` for any
`b ≡ litB s.toUTF8.data.toList : ByteArray` and any well-typed proof `hProof : pField.inst b`. -/
theorem string438_eta_ctor_defeq (hE : EnvWF E) (h : S.String438Sch)
    (hBle : BoolEq S.B.P S.Bl S.bleOp (fun a b => decide (a ≤ b)))
    (hAdd : NatEq S.B.P S.addOp Nat.add)
    (hDiv : NatEq S.B.P S.divOp Nat.div)
    (hMod : NatEq S.B.P S.modOp Nat.mod)
    (s : String) {b hProof : Expr ζ 0 0}
    (hb : E[(.nil : Ctx ζ 0 0 0)] ⊢ S.B.litB s.toUTF8.data.toList ≡ b : S.B.baTy)
    (hhProof : E[(.nil : Ctx ζ 0 0 0)] ⊢ hProof : S.pField.inst b) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ S.litS s ≡ S.strMkApp b hProof : S.strTy := by
  have heta := S.string438_eta_defeq hE h hBle hAdd hDiv hMod s
  have hprop_eq : E[(.nil : Ctx ζ 0 0 0)] ⊢
      S.pField.inst b ≡ S.pField.inst (S.B.litB s.toUTF8.data.toList) : .sort .zero :=
    S.hpFieldTyped.inst_congr hb.symm
  have hhProof' : E[(.nil : Ctx ζ 0 0 0)] ⊢
      hProof : S.pField.inst (S.B.litB s.toUTF8.data.toList) :=
    Defeq.defeqDF hprop_eq hhProof
  have hpi := S.string438_proj1_proofIrrel hE h hBle hAdd hDiv hMod s hhProof'
  exact heta.trans (S.strMkApp_congr hb hpi)

end String438PkgSem

end Model.Native
