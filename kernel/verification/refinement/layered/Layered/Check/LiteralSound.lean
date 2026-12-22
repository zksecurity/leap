import LeapRefinement.EndStatement.Syntax
import Model.Native.LiteralReads
import Metalean.Metatheory.SubjectReduction

/-!
# Literal computations in a binding table

The string projection schema uses a saturated constructor. The public reading applies
curried heads from the binding table. The byte operations use those heads directly
and instantiate the closed verifier checks on the elements of each byte list.
-/

namespace Layered.Check

open Metalean Metalean.Checker.Value CategoryTheory Model.Native
open Leap.EndStatement (BindingTable RoleCoord IndBlockDecor denoteCoord litC litN litU8List litB
  litL litS splitFields)

variable {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {t : BindingTable E pre}

/-- Named constructors and the typing facts needed to instantiate the size and indexing
equations. Neither operation inspects the installed representation of the array field. -/
structure ByteTerms (E : Env ζ) where
  P : Peano E
  u8 : Expr ζ 0 0
  u8OfNat : Expr ζ 0 0
  listU8 : Expr ζ 0 0
  nilU8 : Expr ζ 0 0
  consU8 : Expr ζ 0 0
  arrMkU8 : Expr ζ 0 0
  mkHead : Expr ζ 0 0
  u8OfNat_typed : ∀ k, E[(.nil : Ctx ζ 0 0 0)] ⊢ .app u8OfNat (P.lit k) : u8
  nilU8Ty : E[(.nil : Ctx ζ 0 0 0)] ⊢ nilU8 : listU8
  consU8_typed : ∀ {b l : Expr ζ 0 0}, (E[.nil] ⊢ b : u8) → (E[.nil] ⊢ l : listU8) →
    E[.nil] ⊢ ap₂ consU8 b l : listU8
  succ_congr : ∀ {a b : Expr ζ 0 0}, (E[.nil] ⊢ a ≡ b : P.nat) →
    E[.nil] ⊢ .app P.succ a ≡ .app P.succ b : P.nat

namespace ByteTerms

def ofPackage (B : ByteArrayPkgSem E) : ByteTerms E :=
  ⟨B.P, B.u8, B.u8OfNat, B.listU8, B.nilU8, B.consU8, B.arrMkU8, B.mkHead,
    B.u8OfNat_typed, B.nilU8Ty, B.consU8_typed, B.succ_congr⟩

variable (B : ByteTerms E)

abbrev U8 {n : Nat} : Expr ζ 0 n := w B.u8
abbrev U8L {n : Nat} : Expr ζ 0 n := w B.listU8

def litU8List : List UInt8 → Expr ζ 0 0
  | [] => B.nilU8
  | b :: bs => ap₂ B.consU8 (.app B.u8OfNat (B.P.lit b.toNat)) (litU8List bs)

def namedBytes (bs : List UInt8) : Expr ζ 0 0 :=
  .app B.mkHead (.app B.arrMkU8 (B.litU8List bs))

theorem litU8List_typed (bs : List UInt8) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ B.litU8List bs : B.listU8 := by
  induction bs with
  | nil => exact B.nilU8Ty
  | cons b tl ih => exact B.consU8_typed (B.u8OfNat_typed b.toNat) ih

theorem namedBytes_ofPackage (pkg : ByteArrayPkgSem E) (bs : List UInt8) :
    (ofPackage pkg).namedBytes bs = pkg.namedBytes bs := by
  have eq : (ofPackage pkg).litU8List bs = pkg.litU8List bs := by
    induction bs with
    | nil => rfl
    | cons b tl ih =>
      rw [litU8List, ByteArrayPkgSem.litU8List, ih]
      rfl
  rw [namedBytes, eq]
  rfl

end ByteTerms

/-- The named heads used in an arbitrary byte sequence. -/
structure ByteHeads (t : BindingTable E pre) (B : ByteTerms E) : Prop where
  nat : ∀ i, litN E t i = some (B.P.lit i)
  u8 : litC E t `UInt8 List.nil = some B.u8
  ofNat : litC E t `UInt8.ofNat List.nil = some B.u8OfNat
  nil : ∃ f, litC E t `List.nil ([.zero]) = some f ∧ Expr.app f B.u8 = B.nilU8
  cons : ∃ f, litC E t `List.cons ([.zero]) = some f ∧ Expr.app f B.u8 = B.consU8
  byteMk : litC E t `ByteArray.mk List.nil = some B.mkHead
  array : ∃ f, litC E t `Array.mk ([.zero]) = some f ∧ Expr.app f B.u8 = B.arrMkU8

namespace ByteHeads

/-- The verifier applies the two named constructor heads to a list. -/
def pack (B : ByteTerms E) {n : Nat} (xs : Expr ζ 0 n) : Expr ζ 0 n :=
  .app (w B.mkHead) (.app (w B.arrMkU8) xs)

structure SizeChecks (B : ByteTerms E) (f : Expr ζ 0 0) : Prop where
  nil : ClosedCheck E tele0 B.P.N (.app (w f) (pack B (w B.nilU8))) B.P.Z
  cons : ClosedCheck E (tele2 B.U8 B.U8L) B.P.N
    (.app (w f) (pack B (ap₂ (w B.consU8) (v 0) (v 1))))
    (B.P.S (.app (w f) (pack B (v 1))))

structure GetChecks (B : ByteTerms E) (g modOp : Expr ζ 0 0) : Prop where
  nil : ClosedCheck E (tele1 B.P.N) B.P.N
    (ap₂ (w g) (pack B (w B.nilU8)) (v 0))
    B.P.Z
  consSucc : ClosedCheck E (tele3 B.U8 B.U8L B.P.N) B.P.N
    (ap₂ (w g) (pack B (ap₂ (w B.consU8) (v 0) (v 1))) (B.P.S (v 2)))
    (ap₂ (w g) (pack B (v 1)) (v 2))
  consZero : ClosedCheck E (tele2 B.P.N B.U8L) B.P.N
    (ap₂ (w g) (pack B (ap₂ (w B.consU8) (.app (w B.u8OfNat) (v 0)) (v 1))) B.P.Z)
    (ap₂ (w modOp) (v 0) (B.P.L 256))

theorem SizeChecks.sound {B : ByteTerms E} (hE : EnvWF E)
    {f : Expr ζ 0 0} (h : SizeChecks B f) :
    ∀ bs : List UInt8, E[(.nil : Ctx ζ 0 0 0)] ⊢ .app f (B.namedBytes bs) ≡ B.P.lit bs.length : B.P.nat
  | [] => by
    simpa [ByteTerms.namedBytes, ByteTerms.litU8List, pack, Peano.lit, numeral] using
      inst0 (inst_of_closed hE h.nil)
  | b :: tl => by
    have hstep : E[(.nil : Ctx ζ 0 0 0)] ⊢
        .app f (B.namedBytes (b :: tl)) ≡ .app B.P.succ (.app f (B.namedBytes tl)) : B.P.nat := by
      simpa [ByteTerms.namedBytes, ByteTerms.litU8List, pack] using
        inst2 (inst_of_closed hE h.cons) (B.u8OfNat_typed b.toNat) (B.litU8List_typed tl)
    have ih := h.sound hE tl
    exact hstep.trans (B.succ_congr ih)

theorem GetChecks.sound {B : ByteTerms E} (hE : EnvWF E)
    {g modOp : Expr ζ 0 0}
    (h : GetChecks B g modOp)
    (hMod : NatEq B.P modOp Nat.mod) :
    ∀ (bs : List UInt8) (i : Nat),
      E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ g (B.namedBytes bs) (B.P.lit i) ≡
        B.P.lit (if hi : i < bs.length then bs[i].toNat else 0) : B.P.nat
  | [], i => by
    simpa [ByteTerms.namedBytes, ByteTerms.litU8List, pack, Peano.lit, numeral] using
      inst1 (inst_of_closed hE h.nil) (B.P.litTy i)
  | b :: tl, 0 => by
    have hstep : E[(.nil : Ctx ζ 0 0 0)] ⊢
        ap₂ g (B.namedBytes (b :: tl)) (B.P.lit 0) ≡
        ap₂ modOp (B.P.lit b.toNat) (B.P.lit 256) : B.P.nat := by
      have h0 := inst2 (inst_of_closed hE h.consZero) (B.P.litTy b.toNat) (B.litU8List_typed tl)
      have hz : B.P.lit 0 = B.P.zero := rfl
      rw [hz]
      simpa [ByteTerms.namedBytes, ByteTerms.litU8List, pack, Peano.L, Peano.Z] using h0
    have hmod : E[(.nil : Ctx ζ 0 0 0)] ⊢
        ap₂ modOp (B.P.lit b.toNat) (B.P.lit 256) ≡ B.P.lit (b.toNat % 256) : B.P.nat :=
      hMod b.toNat 256
    have hlt : b.toNat % 256 = b.toNat := Nat.mod_eq_of_lt b.toBitVec.isLt
    rw [hlt] at hmod
    simpa using hstep.trans hmod
  | b :: tl, k + 1 => by
    have hstep : E[(.nil : Ctx ζ 0 0 0)] ⊢
        ap₂ g (B.namedBytes (b :: tl)) (B.P.lit (k + 1)) ≡
        ap₂ g (B.namedBytes tl) (B.P.lit k) : B.P.nat := by
      simpa [ByteTerms.namedBytes, ByteTerms.litU8List, pack, Peano.lit, numeral] using
        inst3 (inst_of_closed hE h.consSucc) (B.u8OfNat_typed b.toNat) (B.litU8List_typed tl) (B.P.litTy k)
    have ih := h.sound hE hMod tl k
    simpa using hstep.trans ih

variable {B : ByteTerms E} (heads : ByteHeads t B)
include heads

theorem readList (bs : List UInt8) : litU8List E t bs = some (B.litU8List bs) := by
  induction bs with
  | nil =>
    obtain ⟨_, hn, he⟩ := heads.nil
    simp [litU8List, hn, heads.u8, he, ByteTerms.litU8List]
  | cons b tl ih =>
    obtain ⟨_, hc, he⟩ := heads.cons
    simp [litU8List, hc, heads.u8, heads.ofNat, heads.nat, ih, he, ByteTerms.litU8List, ap₂]

theorem readBytes (bs : List UInt8) : litB E t bs = some (B.namedBytes bs) := by
  obtain ⟨_, ha, he⟩ := heads.array
  simp [litB, heads.byteMk, ha, heads.u8, heads.readList, he, ByteTerms.namedBytes]

theorem size (hE : EnvWF E) {rc : RoleCoord (ζ := ζ)} {f : Expr ζ 0 0}
    (read : denoteCoord E t rc List.nil = some f)
    (checks : SizeChecks B f) (bs : List UInt8) :
    ∃ h b r T : Expr ζ 0 0, denoteCoord E t rc List.nil = some h ∧ litB E t bs = some b ∧
      litN E t bs.length = some r ∧ (E[.nil] ⊢ .app h b ≡ r : T) :=
  ⟨_, _, _, _, read, heads.readBytes bs, heads.nat _, checks.sound hE bs⟩

theorem get (hE : EnvWF E) {rc : RoleCoord (ζ := ζ)} {g modOp : Expr ζ 0 0}
    (read : denoteCoord E t rc List.nil = some g)
    (checks : GetChecks B g modOp) (modEq : NatEq B.P modOp Nat.mod)
    (bs : List UInt8) (i : Nat) :
    ∃ h b k r T : Expr ζ 0 0, denoteCoord E t rc List.nil = some h ∧ litB E t bs = some b ∧
      litN E t i = some k ∧ litN E t (if hi : i < bs.length then bs[i].toNat else 0) = some r ∧
      (E[.nil] ⊢ .app (.app h b) k ≡ r : T) :=
  ⟨_, _, _, _, _, read, heads.readBytes bs, heads.nat i, heads.nat _,
    checks.sound hE modEq bs i⟩

end ByteHeads

/-- String expansion reads the same natural numerals as the UTF-8 bytes. -/
structure StringHeads (t : BindingTable E pre) (S : String438PkgSem E) : Prop where
  bytes : ByteHeads t (ByteTerms.ofPackage S.B)
  char : litC E t `Char List.nil = some S.charTy
  ofNat : litC E t `Char.ofNat List.nil = some S.charOfNat
  nil : ∃ f, litC E t `List.nil ([.zero]) = some f ∧ Expr.app f S.charTy = S.nilChar
  cons : ∃ f, litC E t `List.cons ([.zero]) = some f ∧ Expr.app f S.charTy = S.consChar
  ofList : litC E t `String.ofList List.nil = some S.stringOfList

namespace StringHeads

/-- The checker's named byte constructor on the right of the string projection
reduces to the saturated constructor in the model's projection schema. -/
theorem projectionInst {S : String438PkgSem E} (hE : EnvWF E)
    (check : ClosedCheck E (tele1 S.ChL) S.B.BA
      (S.proj0N (.app (w S.stringOfList) (v 0)))
      (ByteHeads.pack (ByteTerms.ofPackage S.B) (.app (w S.flatMapCharU8) (v 0)))) :
    Inst E (tele1 S.ChL) S.B.BA (S.proj0N (.app (w S.stringOfList) (v 0)))
      (S.B.baOfList (.app (w S.flatMapCharU8) (v 0))) := by
  intro σ τ hστ
  have he := inst_of_closed hE check σ τ hστ
  simp only [ByteHeads.pack, ByteTerms.ofPackage, Expr.subst_app, w_subst, w_zero] at he
  rw [ByteArrayPkgSem.baOfList_subst]
  simp only [Expr.subst_app, w_subst, w_zero]
  let a := Expr.app S.B.arrMkU8 (.app S.flatMapCharU8 ((v 0).subst τ))
  let body : Expr ζ 0 1 := S.B.baMkAppN (v 0)
  have beta := WHRed.beta_defeq hE .nil (t := S.B.arrU8) (e' := body) (e := a) he.right
  have eq : body.inst a = S.B.baMkApp a := by
    simp only [body, Expr.inst, ByteArrayPkgSem.baMkAppN_subst, ByteArrayPkgSem.baMkAppN_zero,
      v, Expr.subst_var]
    exact congrArg S.B.baMkApp (Subst.extend_last Subst.id a)
  rw [eq] at beta
  exact he.trans beta

variable {S : String438PkgSem E} (heads : StringHeads t S)
include heads

theorem readChars (cs : List Char) : litL E t cs = some (S.litL cs) := by
  induction cs with
  | nil =>
    obtain ⟨_, hn, he⟩ := heads.nil
    simp [litL, hn, heads.char, he, String438PkgSem.litL]
  | cons c tl ih =>
    obtain ⟨_, hc, he⟩ := heads.cons
    simp [litL, hc, heads.char, heads.ofNat, heads.bytes.nat, ByteTerms.ofPackage, ih, he, String438PkgSem.litL, ap₂]

theorem readString (s : String) : litS E t s = some (S.litS s) := by
  simp [litS, heads.ofList, heads.readChars, String438PkgSem.litS]

theorem proj0 (hE : EnvWF E) (schema : S.String438Sch)
    (ble : BoolEq S.B.P S.Bl S.bleOp (fun a b => decide (a ≤ b)))
    (add : NatEq S.B.P S.addOp Nat.add) (div : NatEq S.B.P S.divOp Nat.div)
    (modEq : NatEq S.B.P S.modOp Nat.mod)
    (unitHead : S.B.ηU = Head.here.map pre.sigs)
    (dec : IndBlockDecor E S.η_str)
    (hlt : 0 < S.ι_str.allCtorArity (.inl S.s_str) S.c_str)
    (field : splitFields ((dec.ctorPerm (.inl S.s_str) S.c_str).toMeta ⟨0, hlt⟩) = .inl S.f0)
    (s : String) :
    let idx := splitFields ((dec.ctorPerm (.inl S.s_str) S.c_str).toMeta ⟨0, hlt⟩)
    ∃ (s0 b0 T : Expr ζ 0 0) (v0 : Level 0),
      litS E t s = some s0 ∧ litB E t s.toUTF8.data.toList = some b0 ∧
      GenericProjOK E S.η_str (Head.here.map pre.sigs) S.s_str S.c_str S.hstruct.no_indices
        S.ls0 v0 idx ∧
      (E[.nil] ⊢ canonicalProjTerm E S.η_str (Head.here.map pre.sigs) S.s_str S.c_str
        S.hstruct.no_indices S.ls0 v0 S.ps0 idx s0 ≡ b0 : T) := by
  refine ⟨_, _, S.B.baTy, .succ .zero, heads.readString s, heads.bytes.readBytes _, ?_⟩
  rw [← unitHead, field, ByteTerms.namedBytes_ofPackage]
  exact ⟨S.string438_proj0_genericProjOK hE, String438PkgSem.readString_proj0 hE schema ble add div modEq s⟩

end StringHeads
end Layered.Check
