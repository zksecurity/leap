module

public import Model.Native.Decide
public import SessionTheory.Heads
public import Metalean.Typing.Structure

/-!
# ByteArray literals, UTF-8 encoding, and native `ByteArray.size` / `ByteArray.getAsNat!` (Lean 4.38)

Formalizes the semantic core for Lean 4.38 `ByteArray` literals and native operations:
- Pure RFC 3629 byte encoder `utf8Bytes : Char → List UInt8` and its exact bridge to `String.toUTF8`
  via `String.utf8Encode_toList` (preserving byte length and embedded NULs).
- `Utf8BytesSem`: E-indexed typed ingredients for `UInt8` and `List.{0} UInt8` (Peano `Nat` heads
  plus closed `UInt8`/`List.{0} UInt8` heads and typings, without installed `ByteArray` fields).
- `ByteArrayPkgSem`: E-indexed typed ingredients for `ByteArray` carrying Peano `Nat` heads,
  closed `UInt8`/`List.{0} UInt8`/`Array.{0} UInt8` heads and typings, `PUnit.block`, installed
  inductive/constructor coordinates at `Sort 1`, and stored `Inductive.IsStructure`.
- `litU8List` and `litB`, their structural stability, typing, `GenericProjOK`, `TelescopeProjOK`,
  field-0 projection iota, and structure eta.
- Verified closed schemas and soundness theorems for `ByteArray.size` and `ByteArray.getAsNat!`
  for arbitrary `i : Nat`, including out-of-range indices and `i ≥ 2^64`.
-/

@[expose] public section

namespace Model.Native

open Metalean Metalean.Checker.Value Leap.EndStatement

/-! ### Pure RFC 3629 UTF-8 byte encoder and bridge to `String.toUTF8` -/

/-- RFC 3629 UTF-8 encoding of a Unicode scalar value `c : Char` into 1–4 bytes. -/
def utf8Bytes (c : Char) : List UInt8 :=
  let v := c.toNat
  if v ≤ 0x7f then
    [UInt8.ofNat v]
  else if v ≤ 0x7ff then
    [UInt8.ofNat (((v / 64) % 32) + 192),
     UInt8.ofNat ((v % 64) + 128)]
  else if v ≤ 0xffff then
    [UInt8.ofNat (((v / 4096) % 16) + 224),
     UInt8.ofNat (((v / 64) % 64) + 128),
     UInt8.ofNat ((v % 64) + 128)]
  else
    [UInt8.ofNat (((v / 262144) % 8) + 240),
     UInt8.ofNat (((v / 4096) % 64) + 128),
     UInt8.ofNat (((v / 64) % 64) + 128),
     UInt8.ofNat ((v % 64) + 128)]

theorem utf8Bytes_eq_utf8EncodeChar (c : Char) :
    utf8Bytes c = String.utf8EncodeChar c := rfl

theorem utf8Bytes_nul : utf8Bytes '\x00' = [0] := by
  decide

theorem utf8Bytes_len_pos (c : Char) : 1 ≤ (utf8Bytes c).length ∧ (utf8Bytes c).length ≤ 4 := by
  dsimp only [utf8Bytes]
  split <;> [skip; split <;> [skip; split]] <;> simp

theorem flatMap_utf8Bytes_eq_toUTF8 (s : String) :
    s.toList.flatMap utf8Bytes = s.toUTF8.data.toList := by
  have h1 : s.toList.flatMap utf8Bytes = s.toList.flatMap String.utf8EncodeChar := rfl
  rw [h1]
  have h2 : s.toList.utf8Encode = s.toByteArray := String.utf8Encode_toList
  have h3 := congrArg (fun ba => ba.data.toList) h2
  simpa [List.utf8Encode, List.toList_data_toByteArray, String.toUTF8] using h3

theorem flatMap_utf8Bytes_length (s : String) :
    (s.toList.flatMap utf8Bytes).length = s.utf8ByteSize := by
  rw [flatMap_utf8Bytes_eq_toUTF8]
  change s.toByteArray.data.toList.length = s.utf8ByteSize
  rw [Array.length_toList]
  exact String.size_toByteArray

/-! ### Helper: non-dependent application typing -/

private theorem app_arrow {ζ : Sigs} {E : Env ζ} {A C f a : Expr ζ 0 0} {lA lC : Level 0}
    (hA : E[(.nil : Ctx ζ 0 0 0)] ⊢ A : .sort lA)
    (hC : E[(.nil : Ctx ζ 0 0 0)] ⊢ C : .sort lC)
    (hf : E[(.nil : Ctx ζ 0 0 0)] ⊢ f : arrow A C)
    (ha : E[(.nil : Ctx ζ 0 0 0)] ⊢ a : A) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ .app f a : C := by
  have hCw : E[(.nil : Ctx ζ 0 0 0).snoc A] ⊢ C.wk : .sort lC := hC.wk A
  have happ := Defeq.appDF hA hCw hf ha (hCw.inst_congr ha)
  simpa [Expr.inst_wk] using happ

private theorem app_arrow_congr {ζ : Sigs} {E : Env ζ} {A C f₁ f₂ a₁ a₂ : Expr ζ 0 0} {lA lC : Level 0}
    (hA : E[(.nil : Ctx ζ 0 0 0)] ⊢ A : .sort lA)
    (hC : E[(.nil : Ctx ζ 0 0 0)] ⊢ C : .sort lC)
    (hf : E[(.nil : Ctx ζ 0 0 0)] ⊢ f₁ ≡ f₂ : arrow A C)
    (ha : E[(.nil : Ctx ζ 0 0 0)] ⊢ a₁ ≡ a₂ : A) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ .app f₁ a₁ ≡ .app f₂ a₂ : C := by
  have hCw : E[(.nil : Ctx ζ 0 0 0).snoc A] ⊢ C.wk : .sort lC := hC.wk A
  have happ := Defeq.appDF hA hCw hf ha (hCw.inst_congr ha)
  simpa [Expr.inst_wk] using happ

/-! ### Typed `UInt8` / `List.{0} UInt8` ingredients (`Utf8BytesSem`) -/

/-- Environment-indexed typed ingredients for `UInt8` and `List.{0} UInt8` in a well-formed
environment `E`, without installed `ByteArray` inductive structure fields. -/
structure Utf8BytesSem {ζ : Sigs} (E : Env ζ) where
  P : Peano E
  u8 : Expr ζ 0 0
  u8OfNat : Expr ζ 0 0
  listU8 : Expr ζ 0 0
  nilU8 : Expr ζ 0 0
  consU8 : Expr ζ 0 0
  natTy : E[(.nil : Ctx ζ 0 0 0)] ⊢ P.nat : .sort (.succ .zero)
  u8Ty : E[(.nil : Ctx ζ 0 0 0)] ⊢ u8 : .sort (.succ .zero)
  u8OfNatTy : E[(.nil : Ctx ζ 0 0 0)] ⊢ u8OfNat : arrow P.nat u8
  listU8Ty : E[(.nil : Ctx ζ 0 0 0)] ⊢ listU8 : .sort (.succ .zero)
  nilU8Ty : E[(.nil : Ctx ζ 0 0 0)] ⊢ nilU8 : listU8
  consU8Ty : E[(.nil : Ctx ζ 0 0 0)] ⊢ consU8 : arrow u8 (arrow listU8 listU8)

namespace Utf8BytesSem

variable {ζ : Sigs} {E : Env ζ} (B : Utf8BytesSem E)

/-- Depth-polymorphic `UInt8` type. -/
abbrev U8 {n : Nat} : Expr ζ 0 n := w B.u8

/-- Depth-polymorphic `List.{0} UInt8` type. -/
abbrev U8L {n : Nat} : Expr ζ 0 n := w B.listU8

/-- Named `List.{0} UInt8` expansion of a byte list `bs : List UInt8`. -/
def litU8List : List UInt8 → Expr ζ 0 0
  | [] => B.nilU8
  | b :: bs => ap₂ B.consU8 (.app B.u8OfNat (B.P.lit b.toNat)) (litU8List bs)

theorem litU8List_wkClosed_subst {ℓ n m : Nat} (bs : List UInt8) (σ : Subst ζ ℓ n m) :
    ((B.litU8List bs).instL Fin.elim0).wkClosed.subst σ =
      ((B.litU8List bs).instL Fin.elim0).wkClosed :=
  Expr.wkClosed_subst _ σ

theorem litU8List_instL_id (bs : List UInt8) :
    (B.litU8List bs).instL (Fin.elim0 : Param 0 → Level 0) = B.litU8List bs := by
  have hid : (Fin.elim0 : Param 0 → Level 0) = Level.param := funext fun i => i.elim0
  rw [hid]
  exact Expr.instL_param (B.litU8List bs)

theorem u8OfNat_typed (k : Nat) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ .app B.u8OfNat (B.P.lit k) : B.u8 :=
  app_arrow B.natTy B.u8Ty B.u8OfNatTy (B.P.litTy k)

theorem u8OfNat_congr {a b : Expr ζ 0 0}
    (hab : E[(.nil : Ctx ζ 0 0 0)] ⊢ a ≡ b : B.P.nat) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ .app B.u8OfNat a ≡ .app B.u8OfNat b : B.u8 :=
  app_arrow_congr B.natTy B.u8Ty B.u8OfNatTy hab

theorem consU8_typed {b l : Expr ζ 0 0}
    (hb : E[(.nil : Ctx ζ 0 0 0)] ⊢ b : B.u8)
    (hl : E[(.nil : Ctx ζ 0 0 0)] ⊢ l : B.listU8) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ B.consU8 b l : B.listU8 := by
  have hArr : E[(.nil : Ctx ζ 0 0 0)] ⊢ arrow B.listU8 B.listU8 :
      .sort (.imax (.succ .zero) (.succ .zero)) :=
    Defeq.forallEDF B.listU8Ty (B.listU8Ty.wk B.listU8) (B.listU8Ty.wk B.listU8)
  have h1 := app_arrow B.u8Ty hArr B.consU8Ty hb
  exact app_arrow B.listU8Ty B.listU8Ty h1 hl

theorem consU8_congr {b₁ b₂ l₁ l₂ : Expr ζ 0 0}
    (hb : E[(.nil : Ctx ζ 0 0 0)] ⊢ b₁ ≡ b₂ : B.u8)
    (hl : E[(.nil : Ctx ζ 0 0 0)] ⊢ l₁ ≡ l₂ : B.listU8) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ B.consU8 b₁ l₁ ≡ ap₂ B.consU8 b₂ l₂ : B.listU8 := by
  have hArr : E[(.nil : Ctx ζ 0 0 0)] ⊢ arrow B.listU8 B.listU8 :
      .sort (.imax (.succ .zero) (.succ .zero)) :=
    Defeq.forallEDF B.listU8Ty (B.listU8Ty.wk B.listU8) (B.listU8Ty.wk B.listU8)
  have h1 := app_arrow_congr B.u8Ty hArr B.consU8Ty hb
  exact app_arrow_congr B.listU8Ty B.listU8Ty h1 hl

theorem litU8List_typed (bs : List UInt8) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ B.litU8List bs : B.listU8 := by
  induction bs with
  | nil => exact B.nilU8Ty
  | cons b tl ih => exact B.consU8_typed (B.u8OfNat_typed b.toNat) ih

end Utf8BytesSem

/-! ### Typed `ByteArray` ingredients (`ByteArrayPkgSem`) -/

/-- Environment-indexed typed ingredients for `ByteArray` in a well-formed environment `E`.
Carries Peano `Nat` heads, closed `UInt8`/`List.{0} UInt8`/`Array.{0} UInt8` heads and typings,
`PUnit.block`, installed `ByteArray` / `ByteArray.mk` inductive coordinates at `Sort 1`, field 0
at `Array.{0} UInt8 : Sort 1`, and the stored `Inductive.IsStructure` witness.
Name readings and installed role/decor bridges are established separately at the refinement layer. -/
structure ByteArrayPkgSem {ζ : Sigs} (E : Env ζ) where
  P : Peano E
  u8 : Expr ζ 0 0
  u8OfNat : Expr ζ 0 0
  listU8 : Expr ζ 0 0
  nilU8 : Expr ζ 0 0
  consU8 : Expr ζ 0 0
  arrU8 : Expr ζ 0 0
  arrMkU8 : Expr ζ 0 0
  natTy : E[(.nil : Ctx ζ 0 0 0)] ⊢ P.nat : .sort (.succ .zero)
  succTy : E[(.nil : Ctx ζ 0 0 0)] ⊢ P.succ : arrow P.nat P.nat
  u8Ty : E[(.nil : Ctx ζ 0 0 0)] ⊢ u8 : .sort (.succ .zero)
  u8OfNatTy : E[(.nil : Ctx ζ 0 0 0)] ⊢ u8OfNat : arrow P.nat u8
  listU8Ty : E[(.nil : Ctx ζ 0 0 0)] ⊢ listU8 : .sort (.succ .zero)
  nilU8Ty : E[(.nil : Ctx ζ 0 0 0)] ⊢ nilU8 : listU8
  consU8Ty : E[(.nil : Ctx ζ 0 0 0)] ⊢ consU8 : arrow u8 (arrow listU8 listU8)
  arrU8Ty : E[(.nil : Ctx ζ 0 0 0)] ⊢ arrU8 : .sort (.succ .zero)
  arrMkU8Ty : E[(.nil : Ctx ζ 0 0 0)] ⊢ arrMkU8 : arrow listU8 arrU8
  ηU : Head ζ (.inductive PUnit.sig)
  punitBlock : (E.get ηU).block = PUnit.block
  ι_ba : IndSig
  η_ba : Head ζ (.inductive ι_ba)
  s_ba : Fin ι_ba.nsorts
  c_ba : Fin (ι_ba.nctors s_ba)
  hlevels : ι_ba.nlevels = 0
  hparams : ι_ba.nparams = 0
  hnfields : (ι_ba.ctors s_ba c_ba).nfields = 1
  hstruct : (E.get η_ba).block.IsStructure s_ba c_ba
  hlevel_ba : (E.get η_ba).block.level = .succ .zero
  hfield0_level :
    (((E.get η_ba).block.ctors s_ba c_ba).ordinary ⟨0, by omega⟩).level = .succ .zero
  hfield0_type :
    Expr.subst (fun (i : Var (ι_ba.nparams + 0)) => Fin.elim0 (i.cast (by omega : ι_ba.nparams + 0 = 0)))
      ((((E.get η_ba).block.ctors s_ba c_ba).ordinary ⟨0, by omega⟩).type.instL
        (fun (i : Fin ι_ba.nlevels) => Fin.elim0 (i.cast hlevels))) = arrU8

namespace ByteArrayPkgSem

variable {ζ : Sigs} {E : Env ζ} (B : ByteArrayPkgSem E)

/-- Forget installed `ByteArray` structure fields, retaining only `UInt8` / `List.{0} UInt8` heads and typings. -/
def toUtf8Bytes : Utf8BytesSem E where
  P := B.P
  u8 := B.u8
  u8OfNat := B.u8OfNat
  listU8 := B.listU8
  nilU8 := B.nilU8
  consU8 := B.consU8
  natTy := B.natTy
  u8Ty := B.u8Ty
  u8OfNatTy := B.u8OfNatTy
  listU8Ty := B.listU8Ty
  nilU8Ty := B.nilU8Ty
  consU8Ty := B.consU8Ty

/-- Empty level substitution `Fin ι_ba.nlevels → Level ℓ`. -/
def ls0 {ℓ : Nat} : Fin B.ι_ba.nlevels → Level ℓ :=
  fun i => Fin.elim0 (i.cast B.hlevels)

/-- Empty parameter substitution `Fin ι_ba.nparams → Expr ζ ℓ n`. -/
def ps0 {ℓ n : Nat} : Fin B.ι_ba.nparams → Expr ζ ℓ n :=
  fun i => Fin.elim0 (i.cast B.hparams)

/-- Field index `0` of `ByteArray.mk`. -/
def f0 : Fin (B.ι_ba.ctors B.s_ba B.c_ba).nfields :=
  ⟨0, by rw [B.hnfields]; exact Nat.zero_lt_one⟩

/-- The closed `ByteArray` inductive type at `ℓ = 0, n = 0`. -/
def baTy : Expr ζ 0 0 :=
  .ind B.η_ba B.s_ba B.ls0 B.ps0 B.hstruct.no_indices.elim

/-- Saturated `ByteArray.mk a` constructor application. -/
def baMkApp (a : Expr ζ 0 0) : Expr ζ 0 0 :=
  .ctor B.η_ba B.s_ba B.c_ba B.ls0 B.ps0 (fun _ => a) B.hstruct.recursive

/-- Depth-polymorphic `ByteArray.mk a`. -/
def baMkAppN {n : Nat} (a : Expr ζ 0 n) : Expr ζ 0 n :=
  .ctor B.η_ba B.s_ba B.c_ba B.ls0 B.ps0 (fun _ => a) B.hstruct.recursive

/-- Depth-polymorphic `ByteArray` type. -/
abbrev BA {n : Nat} : Expr ζ 0 n := w B.baTy

/-- Depth-polymorphic `UInt8` type. -/
abbrev U8 {n : Nat} : Expr ζ 0 n := w B.u8

/-- Depth-polymorphic `List.{0} UInt8` type. -/
abbrev U8L {n : Nat} : Expr ζ 0 n := w B.listU8

/-- Depth-polymorphic `Array.{0} UInt8` type. -/
abbrev ArrU8 {n : Nat} : Expr ζ 0 n := w B.arrU8

/-- Depth-polymorphic `ByteArray.mk (Array.mk.{0} UInt8 l)`. -/
def baOfList {n : Nat} (l : Expr ζ 0 n) : Expr ζ 0 n :=
  B.baMkAppN (.app (w B.arrMkU8) l)

@[simp] theorem baMkAppN_subst {k m : Nat} (a : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (B.baMkAppN a).subst σ = B.baMkAppN (a.subst σ) := by
  simp only [baMkAppN, Expr.subst_ctor]
  congr 1
  · funext p; exact Fin.elim0 (p.cast B.hparams)
  · funext r; exact (B.hstruct.no_recursive B.s_ba B.c_ba).elim r

@[simp] theorem baMkAppN_zero (a : Expr ζ 0 0) : B.baMkAppN a = B.baMkApp a := rfl

@[simp] theorem baOfList_subst {k m : Nat} (l : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (B.baOfList l).subst σ = B.baOfList (l.subst σ) := by
  simp [baOfList]

/-- Named `List.{0} UInt8` expansion of a byte list `bs : List UInt8`. -/
def litU8List : List UInt8 → Expr ζ 0 0
  | [] => B.nilU8
  | b :: bs => ap₂ B.consU8 (.app B.u8OfNat (B.P.lit b.toNat)) (litU8List bs)

theorem litU8List_eq_toUtf8Bytes (bs : List UInt8) :
    B.litU8List bs = B.toUtf8Bytes.litU8List bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih => simp [litU8List, Utf8BytesSem.litU8List, toUtf8Bytes, ih]

/-- Named `ByteArray` literal expansion `ByteArray.mk (Array.mk.{0} UInt8 (litU8List bs))`. -/
def litB (bs : List UInt8) : Expr ζ 0 0 :=
  B.baMkApp (.app B.arrMkU8 (B.litU8List bs))

/-! ### Structural stability of `litU8List` and `litB` -/

theorem litU8List_wkClosed_subst {ℓ n m : Nat} (bs : List UInt8) (σ : Subst ζ ℓ n m) :
    ((B.litU8List bs).instL Fin.elim0).wkClosed.subst σ =
      ((B.litU8List bs).instL Fin.elim0).wkClosed := by
  rw [B.litU8List_eq_toUtf8Bytes]
  exact B.toUtf8Bytes.litU8List_wkClosed_subst bs σ

theorem litB_wkClosed_subst {ℓ n m : Nat} (bs : List UInt8) (σ : Subst ζ ℓ n m) :
    ((B.litB bs).instL Fin.elim0).wkClosed.subst σ =
      ((B.litB bs).instL Fin.elim0).wkClosed :=
  Expr.wkClosed_subst _ σ

theorem litU8List_instL_id (bs : List UInt8) :
    (B.litU8List bs).instL (Fin.elim0 : Param 0 → Level 0) = B.litU8List bs := by
  rw [B.litU8List_eq_toUtf8Bytes]
  exact B.toUtf8Bytes.litU8List_instL_id bs

theorem litB_instL_id (bs : List UInt8) :
    (B.litB bs).instL (Fin.elim0 : Param 0 → Level 0) = B.litB bs := by
  have hid : (Fin.elim0 : Param 0 → Level 0) = Level.param := funext fun i => i.elim0
  rw [hid]
  exact Expr.instL_param (B.litB bs)

theorem u8OfNat_typed (k : Nat) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ .app B.u8OfNat (B.P.lit k) : B.u8 :=
  B.toUtf8Bytes.u8OfNat_typed k

theorem u8OfNat_congr {a b : Expr ζ 0 0}
    (hab : E[(.nil : Ctx ζ 0 0 0)] ⊢ a ≡ b : B.P.nat) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ .app B.u8OfNat a ≡ .app B.u8OfNat b : B.u8 :=
  B.toUtf8Bytes.u8OfNat_congr hab

theorem consU8_typed {b l : Expr ζ 0 0}
    (hb : E[(.nil : Ctx ζ 0 0 0)] ⊢ b : B.u8)
    (hl : E[(.nil : Ctx ζ 0 0 0)] ⊢ l : B.listU8) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ B.consU8 b l : B.listU8 :=
  B.toUtf8Bytes.consU8_typed hb hl

theorem consU8_congr {b₁ b₂ l₁ l₂ : Expr ζ 0 0}
    (hb : E[(.nil : Ctx ζ 0 0 0)] ⊢ b₁ ≡ b₂ : B.u8)
    (hl : E[(.nil : Ctx ζ 0 0 0)] ⊢ l₁ ≡ l₂ : B.listU8) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ B.consU8 b₁ l₁ ≡ ap₂ B.consU8 b₂ l₂ : B.listU8 :=
  B.toUtf8Bytes.consU8_congr hb hl

theorem arrMkU8_typed {l : Expr ζ 0 0}
    (hl : E[(.nil : Ctx ζ 0 0 0)] ⊢ l : B.listU8) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ .app B.arrMkU8 l : B.arrU8 :=
  app_arrow B.listU8Ty B.arrU8Ty B.arrMkU8Ty hl

theorem arrMkU8_congr {l₁ l₂ : Expr ζ 0 0}
    (hl : E[(.nil : Ctx ζ 0 0 0)] ⊢ l₁ ≡ l₂ : B.listU8) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ .app B.arrMkU8 l₁ ≡ .app B.arrMkU8 l₂ : B.arrU8 :=
  app_arrow_congr B.listU8Ty B.arrU8Ty B.arrMkU8Ty hl

theorem succ_congr {a b : Expr ζ 0 0}
    (hab : E[(.nil : Ctx ζ 0 0 0)] ⊢ a ≡ b : B.P.nat) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ .app B.P.succ a ≡ .app B.P.succ b : B.P.nat :=
  app_arrow_congr B.natTy B.natTy B.succTy hab

/-! ### `ByteArray` literal typing, `GenericProjOK`, `TelescopeProjOK`, projection 0, and eta -/

theorem litU8List_typed (bs : List UInt8) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ B.litU8List bs : B.listU8 := by
  rw [B.litU8List_eq_toUtf8Bytes]
  exact B.toUtf8Bytes.litU8List_typed bs

private theorem ba_field0_subst_eq {n : Nat} {a : Expr ζ 0 n}
    (f : Fin (B.ι_ba.ctors B.s_ba B.c_ba).nfields) :
    (((E.get B.η_ba).block.ctors B.s_ba B.c_ba).ordinary f).type{B.ls0}.subst
      (Fin.append B.ps0 fun _ : Fin f.val => a) = B.ArrU8 := by
  have hf : f = B.f0 := Fin.ext (by have := f.isLt; have := B.hnfields; simp [f0]; omega)
  subst hf
  change _ = B.arrU8.wkClosed
  rw [← Expr.subst_closed B.arrU8 (Fin.elim0 : Subst ζ 0 0 n), ← B.hfield0_type, Expr.subst_subst]
  congr 1
  funext i
  exact Fin.elim0 (i.cast (by simp [f0, B.hparams]))

theorem baMkAppN_congr {n : Nat} {Γ : Ctx ζ 0 0 n} (hE : EnvWF E) {a₁ a₂ : Expr ζ 0 n}
    (ha : E[Γ] ⊢ a₁ ≡ a₂ : B.ArrU8) :
    E[Γ] ⊢ B.baMkAppN a₁ ≡ B.baMkAppN a₂ : B.BA := by
  have hB := hE.inductiveWF B.η_ba
  have hps : ∀ p, E[Γ] ⊢ B.ps0 p ≡ B.ps0 p :
      (E.get B.η_ba).block.paramType B.ls0 B.ps0 p := fun p => Fin.elim0 (p.cast B.hparams)
  have hf : ∀ f, E[Γ] ⊢ a₁ ≡ a₂ :
      (((E.get B.η_ba).block.ctors B.s_ba B.c_ba).ordinary f).type{B.ls0}.subst
        (Fin.append B.ps0 fun _ : Fin f.val => a₁) := by
    intro f; rw [B.ba_field0_subst_eq]; exact ha
  have hft : ∀ f, E[Γ] ⊢
      ((E.get B.η_ba).block.ctors B.s_ba B.c_ba).ordinaryFieldExpr B.ls0 B.ps0 (fun _ => a₁) f ≡
      ((E.get B.η_ba).block.ctors B.s_ba B.c_ba).ordinaryFieldExpr B.ls0 B.ps0 (fun _ => a₂) f :
      .sort ((((E.get B.η_ba).block.ctors B.s_ba B.c_ba).ordinary f).level{B.ls0}) := by
    intro f
    exact hB.ordinaryFieldExpr_congr B.s_ba B.c_ba f hps (fun g _ => hf g)
  have hti : ∀ fds : Fin (B.ι_ba.ctors B.s_ba B.c_ba).nfields → Expr ζ 0 n,
      ((E.get B.η_ba).block.ctors B.s_ba B.c_ba).targetIndex B.ls0 B.ps0 fds =
        B.hstruct.no_indices.elim := fun _ => funext fun i => B.hstruct.no_indices.elim i
  have ht : E[Γ] ⊢
      .ind B.η_ba B.s_ba B.ls0 B.ps0 (((E.get B.η_ba).block.ctors B.s_ba B.c_ba).targetIndex B.ls0 B.ps0 (fun _ => a₁)) ≡
      .ind B.η_ba B.s_ba B.ls0 B.ps0 (((E.get B.η_ba).block.ctors B.s_ba B.c_ba).targetIndex B.ls0 B.ps0 (fun _ => a₂)) :
      .sort (E.get B.η_ba).block.level{B.ls0} := by
    rw [hti, hti]
    exact Defeq.indDF hps (fun i => B.hstruct.no_indices.elim i)
  have hc := Defeq.ctorDF
    (recFds₁ := B.hstruct.recursive) (recFds₂ := B.hstruct.recursive)
    (recFieldLevels := (B.hstruct.no_recursive B.s_ba B.c_ba).elim)
    hps hf (B.hstruct.no_recursive B.s_ba B.c_ba).elim hft
    (B.hstruct.no_recursive B.s_ba B.c_ba).elim ht
  have htEq : B.BA (n := n) = .ind B.η_ba B.s_ba B.ls0 B.ps0 B.hstruct.no_indices.elim := by
    change B.baTy.wkClosed = _
    rw [← Expr.subst_closed B.baTy (Fin.elim0 : Subst ζ 0 0 n)]
    simp only [baTy, Expr.subst_ind]
    congr 1
    · funext p; exact Fin.elim0 (p.cast B.hparams)
    · funext i; exact B.hstruct.no_indices.elim i
  rw [htEq]
  simpa only [baMkAppN, hti] using hc

theorem baMkApp_congr (hE : EnvWF E) {a₁ a₂ : Expr ζ 0 0}
    (ha : E[(.nil : Ctx ζ 0 0 0)] ⊢ a₁ ≡ a₂ : B.arrU8) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ B.baMkApp a₁ ≡ B.baMkApp a₂ : B.baTy :=
  B.baMkAppN_congr hE ha

theorem baMkApp_typed (hE : EnvWF E) {a : Expr ζ 0 0}
    (ha : E[(.nil : Ctx ζ 0 0 0)] ⊢ a : B.arrU8) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ B.baMkApp a : B.baTy :=
  B.baMkApp_congr hE ha

theorem litB_typed (hE : EnvWF E) (bs : List UInt8) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ B.litB bs : B.baTy :=
  B.baMkApp_typed hE (B.arrMkU8_typed (B.litU8List_typed bs))

theorem litB_typed_ctx (hE : EnvWF E) {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) (bs : List UInt8) :
    E[Γ] ⊢ ((B.litB bs).instL Fin.elim0).wkClosed : (B.baTy.instL Fin.elim0).wkClosed :=
  ((B.litB_typed hE bs).instLevel Fin.elim0).wkClosed (Γ := Γ)

/-- `GenericProjOK` for `ByteArray.0` at sort level `1` (`Type 0`). -/
theorem byteArray_genericProjOK (hE : EnvWF E) {ℓ : Nat} :
    GenericProjOK E B.η_ba B.ηU B.s_ba B.c_ba B.hstruct.no_indices (B.ls0 (ℓ := ℓ))
      (.succ .zero) (.inl B.f0) := by
  have h1 := GenericProjOK.of_allRecAllowed (hi := B.hstruct.no_indices) hE B.punitBlock
    B.hstruct.ctor_unique (ls := B.ls0 (ℓ := ℓ)) B.f0
    (fun j _ => B.hstruct.recAllowed_field B.ls0 j)
  have hlv : (((E.get B.η_ba).block.ctors B.s_ba B.c_ba).ordinary B.f0).level{B.ls0 (ℓ := ℓ)} =
      .succ .zero := by
    dsimp only [f0]; rw [B.hfield0_level]; rfl
  rwa [hlv] at h1

/-- `TelescopeProjOK` for `ByteArray.0` at sort level `1` (`Type 0`). -/
theorem byteArray_telescopeProjOK (hE : EnvWF E) {ℓ : Nat}
    (perm : Perm (B.ι_ba.allCtorArity (.inl B.s_ba) B.c_ba))
    (srcFields : Ctx ζ B.ι_ba.nlevels B.ι_ba.nparams
      (B.ι_ba.nparams + B.ι_ba.allCtorArity (.inl B.s_ba) B.c_ba))
    (hidx0 : splitFields (perm.toMeta ⟨0, by
      simp only [IndSig.allCtorArity, B.hnfields]; omega⟩) = .inl B.f0) :
    TelescopeProjOK E B.η_ba B.ηU B.s_ba B.c_ba B.hstruct.no_indices (B.ls0 (ℓ := ℓ))
      (.succ .zero) perm srcFields ⟨0, by
        simp only [IndSig.allCtorArity, B.hnfields]; omega⟩ := by
  refine ⟨?_, fun f hfi => by simp at hfi⟩
  rw [hidx0]
  exact B.byteArray_genericProjOK hE

/-- Canonical projection 0 on a `ByteArray` term `maj`. -/
def proj0 (maj : Expr ζ 0 0) : Expr ζ 0 0 :=
  canonicalProjTerm E B.η_ba B.ηU B.s_ba B.c_ba B.hstruct.no_indices B.ls0 (.succ .zero)
    B.ps0 (.inl B.f0) maj

theorem byteArray_motive0_inst (maj : Expr ζ 0 0) :
    (canonicalProjMotive E B.η_ba B.ηU B.s_ba B.c_ba B.hstruct.no_indices B.ls0 B.ps0
      (.inl B.f0)).inst maj = B.arrU8 := by
  dsimp only [canonicalProjMotive]
  rw [canonicalOrdProjMotive]
  simp only [Expr.inst, Expr.subst_subst]
  rw [← B.hfield0_type]
  congr 1
  funext i; exact Fin.elim0 (i.cast (by simp [f0, B.hparams]))

/-- Field-0 iota reduction: `ByteArray.0 (litB bs) ≡ Array.mk.{0} UInt8 (litU8List bs) : Array.{0} UInt8`. -/
theorem byteArray_proj0_defeq (hE : EnvWF E) (bs : List UInt8) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ B.proj0 (B.litB bs) ≡ .app B.arrMkU8 (B.litU8List bs) : B.arrU8 := by
  have hgp := B.byteArray_genericProjOK hE (ℓ := 0)
  have hps : ∀ p, E[(.nil : Ctx ζ 0 0 0)] ⊢ B.ps0 p :
      (E.get B.η_ba).block.paramType B.ls0 B.ps0 p := fun p => Fin.elim0 (p.cast B.hparams)
  have hiota := hgp.iota hE .nil hps (B.litB_typed hE bs)
  rw [B.byteArray_motive0_inst] at hiota
  exact hiota

/-- Structure eta on `litB bs`: `litB bs ≡ ByteArray.mk (ByteArray.0 (litB bs)) : ByteArray`. -/
theorem byteArray_eta_defeq (hE : EnvWF E) (bs : List UInt8) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ B.litB bs ≡ B.baMkApp (B.proj0 (B.litB bs)) : B.baTy :=
  B.baMkApp_congr hE (B.byteArray_proj0_defeq hE bs).symm

/-- Structure eta via `Defeq.etaStruct` on any well-typed `maj : ByteArray`. -/
theorem byteArray_etaStruct (hE : EnvWF E) {maj : Expr ζ 0 0}
    (hmaj : E[(.nil : Ctx ζ 0 0 0)] ⊢ maj : B.baTy) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ maj ≡ B.baMkApp (B.proj0 maj) : B.baTy := by
  have hB := hE.inductiveWF B.η_ba
  have hps : ∀ p, E[(.nil : Ctx ζ 0 0 0)] ⊢ B.ps0 p :
      (E.get B.η_ba).block.paramType B.ls0 B.ps0 p := fun p => Fin.elim0 (p.cast B.hparams)
  have hreb : E[(.nil : Ctx ζ 0 0 0)] ⊢ B.hstruct.rebuildTerm B.η_ba B.ls0 B.ps0 maj : B.baTy :=
    B.hstruct.rebuildTerm_hasType hB B.hstruct.no_indices.elim .nil hps hmaj
  have heta : E[(.nil : Ctx ζ 0 0 0)] ⊢ maj ≡ B.hstruct.rebuildTerm B.η_ba B.ls0 B.ps0 maj : B.baTy :=
    (Defeq.etaStruct B.hstruct hps hmaj hreb).symm
  have hgp := B.byteArray_genericProjOK hE (ℓ := 0)
  have hbridge := hgp.defeq_structProj B.hstruct B.f0 hE .nil hps hmaj
  rw [B.byteArray_motive0_inst] at hbridge
  have hcongr := B.baMkApp_congr hE hbridge.symm
  have hreb_eq : B.hstruct.rebuildTerm B.η_ba B.ls0 B.ps0 maj =
      B.baMkApp (B.hstruct.projTerm B.η_ba B.ls0 B.ps0 B.f0 maj) := by
    simp only [Inductive.IsStructure.rebuildTerm, baMkApp]
    congr 1
    funext f
    have hf : f = B.f0 := Fin.ext (by have := f.isLt; have := B.hnfields; simp [f0]; omega)
    subst hf; rfl
  rw [hreb_eq] at heta
  exact heta.trans hcongr

/-! ### Verified native `ByteArray.size` (exact arity 1) -/

/-- Closed nil/cons schemas for `ByteArray.size`, parameterized by `S`. -/
structure ByteArraySizeSchS (S : SchemaPred ζ) (f : Expr ζ 0 0) : Prop where
  nil : S tele0 B.P.N (.app (w f) (B.baOfList (w B.nilU8))) B.P.Z
  cons : S (tele2 B.U8 B.U8L) B.P.N
    (.app (w f) (B.baOfList (ap₂ (w B.consU8) (v 0) (v 1))))
    (B.P.S (.app (w f) (B.baOfList (v 1))))

abbrev ByteArraySizeSch (f : Expr ζ 0 0) := B.ByteArraySizeSchS (Inst E) f
abbrev ByteArraySizeSchC (f : Expr ζ 0 0) := B.ByteArraySizeSchS (ClosedCheck E) f

theorem ByteArraySizeSchS.map {S₁ S₂ : SchemaPred ζ}
    (fn : ∀ {k Γ T l r}, S₁ (k := k) Γ T l r → S₂ Γ T l r)
    {f : Expr ζ 0 0} (h : B.ByteArraySizeSchS S₁ f) : B.ByteArraySizeSchS S₂ f where
  nil := fn h.nil
  cons := fn h.cons

theorem ByteArraySizeSchC.toInst (hE : EnvWF E) {f : Expr ζ 0 0}
    (h : B.ByteArraySizeSchC f) : B.ByteArraySizeSch f :=
  ByteArraySizeSchS.map B (inst_of_closed hE) h

/-- Soundness of native `ByteArray.size`: `f (litB bs) ≡ litN bs.length : Nat` for every byte list `bs`. -/
theorem byteArray_size_eq {f : Expr ζ 0 0} (h : B.ByteArraySizeSch f) :
    ∀ bs : List UInt8, E[(.nil : Ctx ζ 0 0 0)] ⊢ .app f (B.litB bs) ≡ B.P.lit bs.length : B.P.nat
  | [] => by
    simpa [litB, litU8List, baOfList, Peano.lit, numeral] using inst0 h.nil
  | b :: tl => by
    have hstep : E[(.nil : Ctx ζ 0 0 0)] ⊢
        .app f (B.litB (b :: tl)) ≡ .app B.P.succ (.app f (B.litB tl)) : B.P.nat := by
      simpa [litB, litU8List, baOfList] using
        inst2 h.cons (B.u8OfNat_typed b.toNat) (B.litU8List_typed tl)
    have ih := byteArray_size_eq h tl
    exact hstep.trans (B.succ_congr ih)

/-! ### Verified native `ByteArray.getAsNat!` (exact arity 2) -/

/-- Closed nil/consSucc/consZero schemas for `ByteArray.getAsNat!`, parameterized by `S`. -/
structure ByteArrayGetSchS (S : SchemaPred ζ) (g modOp : Expr ζ 0 0) : Prop where
  nil : S (tele1 B.P.N) B.P.N
    (ap₂ (w g) (B.baOfList (w B.nilU8)) (v 0))
    B.P.Z
  consSucc : S (tele3 B.U8 B.U8L B.P.N) B.P.N
    (ap₂ (w g) (B.baOfList (ap₂ (w B.consU8) (v 0) (v 1))) (B.P.S (v 2)))
    (ap₂ (w g) (B.baOfList (v 1)) (v 2))
  consZero : S (tele2 B.P.N B.U8L) B.P.N
    (ap₂ (w g) (B.baOfList (ap₂ (w B.consU8) (.app (w B.u8OfNat) (v 0)) (v 1))) B.P.Z)
    (ap₂ (w modOp) (v 0) (B.P.L 256))

abbrev ByteArrayGetSch (g modOp : Expr ζ 0 0) := B.ByteArrayGetSchS (Inst E) g modOp
abbrev ByteArrayGetSchC (g modOp : Expr ζ 0 0) := B.ByteArrayGetSchS (ClosedCheck E) g modOp

theorem ByteArrayGetSchS.map {S₁ S₂ : SchemaPred ζ}
    (fn : ∀ {k Γ T l r}, S₁ (k := k) Γ T l r → S₂ Γ T l r)
    {g modOp : Expr ζ 0 0} (h : B.ByteArrayGetSchS S₁ g modOp) :
    B.ByteArrayGetSchS S₂ g modOp where
  nil := fn h.nil
  consSucc := fn h.consSucc
  consZero := fn h.consZero

theorem ByteArrayGetSchC.toInst (hE : EnvWF E) {g modOp : Expr ζ 0 0}
    (h : B.ByteArrayGetSchC g modOp) : B.ByteArrayGetSch g modOp :=
  ByteArrayGetSchS.map B (inst_of_closed hE) h

/-- Soundness of native `ByteArray.getAsNat!`:
`g (litB bs) (litN i) ≡ litN (if i < bs.length then bs[i].toNat else 0) : Nat`
for every byte list `bs` and every natural index `i : Nat` (including out-of-range and `i ≥ 2^64`). -/
theorem byteArray_getAsNat_eq {g modOp : Expr ζ 0 0}
    (h : B.ByteArrayGetSch g modOp)
    (hMod : NatEq B.P modOp Nat.mod) :
    ∀ (bs : List UInt8) (i : Nat),
      E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ g (B.litB bs) (B.P.lit i) ≡
        B.P.lit (if hi : i < bs.length then bs[i].toNat else 0) : B.P.nat
  | [], i => by
    simpa [litB, litU8List, baOfList, Peano.lit, numeral] using inst1 h.nil (B.P.litTy i)
  | b :: tl, 0 => by
    have hstep : E[(.nil : Ctx ζ 0 0 0)] ⊢
        ap₂ g (B.litB (b :: tl)) (B.P.lit 0) ≡
        ap₂ modOp (B.P.lit b.toNat) (B.P.lit 256) : B.P.nat := by
      have h0 := inst2 h.consZero (B.P.litTy b.toNat) (B.litU8List_typed tl)
      have hz : B.P.lit 0 = B.P.zero := rfl
      rw [hz]
      simpa [litB, litU8List, baOfList, Peano.L, Peano.Z] using h0
    have hmod : E[(.nil : Ctx ζ 0 0 0)] ⊢
        ap₂ modOp (B.P.lit b.toNat) (B.P.lit 256) ≡ B.P.lit (b.toNat % 256) : B.P.nat :=
      hMod b.toNat 256
    have hlt : b.toNat % 256 = b.toNat := Nat.mod_eq_of_lt b.toBitVec.isLt
    rw [hlt] at hmod
    simpa using hstep.trans hmod
  | b :: tl, k + 1 => by
    have hstep : E[(.nil : Ctx ζ 0 0 0)] ⊢
        ap₂ g (B.litB (b :: tl)) (B.P.lit (k + 1)) ≡
        ap₂ g (B.litB tl) (B.P.lit k) : B.P.nat := by
      simpa [litB, litU8List, baOfList, Peano.lit, numeral] using
        inst3 h.consSucc (B.u8OfNat_typed b.toNat) (B.litU8List_typed tl) (B.P.litTy k)
    have ih := byteArray_getAsNat_eq h hMod tl k
    simpa using hstep.trans ih

end ByteArrayPkgSem

end Model.Native
