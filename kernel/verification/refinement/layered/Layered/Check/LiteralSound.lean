import LeapRefinement.EndStatement.Syntax
import Model.Native.LiteralReads
import Metalean.Metatheory.SubjectReduction

/-!
# Byte-array computations in a binding table

The byte operations apply the named constructor heads and instantiate the
closed verifier checks on the elements of each byte list.
-/

namespace Layered.Check

open Metalean Metalean.Checker.Value CategoryTheory Model.Native
open Leap.EndStatement (BindingTable RoleCoord denoteCoord litC litN litU8List litB)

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

end Layered.Check
