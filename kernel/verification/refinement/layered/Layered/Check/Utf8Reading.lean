import Layered.Check.ByteRows
import Model.Native.String438

/-! Interpretation of the verifier's list projection and UTF-8 schemas. -/

set_option autoImplicit false

open Metalean Metalean.Checker.Value CategoryTheory Model.Native
open Leap.EndStatement (BindingTable litC litL litS litB)

namespace Layered.Check

variable {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {t : BindingTable E pre}
  {B : ByteTerms E} {bytes : Expr ζ 0 0}

def ByteTerms.Packing.utf8 (h : B.Packing bytes) : Utf8BytesSem E :=
  ⟨B.P, B.u8, B.u8OfNat, B.listU8, B.nilU8, B.consU8, h.1, h.2.1, h.2.2.1,
    h.2.2.2.1, B.nilU8Ty, h.2.2.2.2.1⟩

theorem ByteTerms.Packing.readList (h : B.Packing bytes) (bs : List UInt8) :
    h.utf8.litU8List bs = B.litU8List bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih => rw [Utf8BytesSem.litU8List, ByteTerms.litU8List, ih]; rfl

variable {S : Utf8Sem E} {ol : Expr ζ 0 0}

private theorem nullaryTerm {ζ : Sigs} (h : HeadSpec ζ 0) (empty : h.arity = 0) :
    h.term = h.body.subst (fun i => Fin.elim0 (i.cast empty)) := by
  obtain ⟨arity, tele, body, _⟩ := h
  change arity = 0 at empty
  subst arity
  cases tele
  have idEq : (fun i : Fin 0 => Fin.elim0 i : Subst ζ 0 0 0) = Subst.id :=
    funext fun i => i.elim0
  change body = body.subst (fun i : Fin 0 => Fin.elim0 i)
  rw [idEq, Expr.subst_id]

/-- At the nullary inductive coordinate the declared string result is the
major type required to read an open projection. -/
theorem ofListMajor {ι : IndSig} {η : Head ζ (.inductive ι)} {so : Fin ι.nsorts}
    (hi : IsEmpty (Fin (ι.nindices so))) (params : ι.nparams = 0) (levels : ι.nlevels = 0)
    {str chars : Expr ζ 0 0} (read : Leap.EndStatement.denoteCoord E t (.ind η so) List.nil = some str)
    (listTy : E[.nil] ⊢ chars : .sort Level.zero.succ)
    (ofListTy : E[.nil] ⊢ ol : arrow chars str) :
    E[tele1 chars] ⊢ .app (w ol) (v 0) : .ind η so
      (fun i => Fin.elim0 (i.cast levels)) (fun i => Fin.elim0 (i.cast params)) hi.elim := by
  simp only [Leap.EndStatement.denoteCoord, Option.map_eq_some_iff] at read
  obtain ⟨ls, _, rfl⟩ := read
  have noIdx : ι.nindices so = 0 := by
    by_contra h
    exact hi.elim ⟨0, by omega⟩
  let H := indHeadSpec E η so ls
  have empty : H.arity = 0 := by change ι.nparams + ι.nindices so = 0; omega
  have ht : E[tele1 chars] ⊢ (tele1 chars).get (Fin.last 0) : .sort Level.zero.succ := by
    rw [Metalean.Ctx.get_last]
    exact listTy.wk chars
  have hv := Defeq.var ht
  rw [Metalean.Ctx.get_last] at hv
  have hf : E[tele1 chars] ⊢ ol.wk : arrow chars.wk H.term.wk := by
    change E[_] ⊢ ol.wk : .forallE (chars.wkFrom 0) ((H.term.wkFrom 0).wk)
    rw [← Expr.wk_wkFrom (Nat.le_refl 0), ← Expr.wkFrom_forallE (Nat.le_refl 0)]
    exact ofListTy.wk chars
  have ha := Layered.Nbe.Sound.Defeq.app_typed hf hv
  rw [Expr.inst_wk] at ha
  have eq : H.term.wk = Expr.ind η so (fun i => Fin.elim0 (i.cast levels))
      (fun i => Fin.elim0 (i.cast params)) hi.elim := by
    rw [nullaryTerm H empty]
    simp only [H, indHeadSpec, Expr.subst_ind, Expr.wk, Expr.wkFrom_ind]
    congr 1
    · funext i; exact Fin.elim0 (i.cast levels)
    · funext i; exact Fin.elim0 (i.cast params)
    · funext i; exact hi.elim i
  rw [eq] at ha
  exact ha

theorem readUtf8String (heads : ByteHeads t B) (packing : B.Packing bytes)
    (same : S.B = packing.utf8)
    (char : litC E t `Char List.nil = some S.charTy)
    (ofNat : litC E t `Char.ofNat List.nil = some S.charOfNat)
    (nil : ∃ f, litC E t `List.nil ([.zero]) = some f ∧ Expr.app f S.charTy = S.nilChar)
    (cons : ∃ f, litC E t `List.cons ([.zero]) = some f ∧ Expr.app f S.charTy = S.consChar)
    (ofList : litC E t `String.ofList List.nil = some ol)
    (s : String) : litS E t s = some (.app ol (S.litL s.toList)) := by
  have chars : ∀ cs : List Char, litL E t cs = some (S.litL cs) := by
    intro cs
    induction cs with
    | nil =>
      obtain ⟨_, hn, he⟩ := nil
      simp [litL, hn, char, he, Utf8Sem.litL]
    | cons c tl ih =>
      obtain ⟨_, hc, he⟩ := cons
      simp [litL, hc, char, ofNat, heads.nat, ih, he, Utf8Sem.litL, same, ByteTerms.Packing.utf8, ap₂]
  simp [litS, ofList, chars]

/-- The projection check is at the installed field's level and uses the named
constructor heads from the binding table on its right. -/
theorem utf8Projection {ι : IndSig} {η : Head ζ (.inductive ι)} {so : Fin ι.nsorts}
    {c : Fin (ι.nctors so)} {hi : IsEmpty (Fin (ι.nindices so))}
    {ls : Fin ι.nlevels → Level 0} {u : Level 0}
    {field : Fin (ι.ctors so c).nfields ⊕ Fin (ι.ctors so c).nrecFields}
    (params : ι.nparams = 0)
    (hE : EnvWF E) (heads : ByteHeads t B) (packing : B.Packing bytes)
    (same : S.B = packing.utf8) (checks : S.Utf8SchC)
    (ble : BoolEq S.B.P S.Bl S.bleOp (fun a b => decide (a ≤ b)))
    (add : NatEq S.B.P S.addOp Nat.add) (div : NatEq S.B.P S.divOp Nat.div)
    (modEq : NatEq S.B.P S.modOp Nat.mod)
    (projection : ClosedCheck E (tele1 S.listChar) (w bytes)
      (canonicalProjTerm E η (Head.here.map pre.sigs) so c hi ls u
        (fun i => Fin.elim0 (i.cast params)) field (.app (w ol) (v 0)))
      (ByteHeads.pack B (.app (w S.flatMapCharU8) (v 0))))
    (s : String) :
    ∃ b, litB E t s.toUTF8.data.toList = some b ∧
      (E[.nil] ⊢ canonicalProjTerm E η (Head.here.map pre.sigs) so c hi ls u
        (fun i => Fin.elim0 (i.cast params)) field (.app ol (S.litL s.toList)) ≡ b : bytes) := by
  have flat := S.flatMap_litL_defeq hE (checks.toInst hE) ble add div modEq s.toList
  rw [flatMap_utf8Bytes_eq_toUTF8, same, packing.readList] at flat
  refine ⟨_, heads.readBytes _, Defeq.trans ?_ (packing.congr flat)⟩
  have h := inst1 (inst_of_closed hE projection) (S.litL_typed s.toList)
  have hp : (fun i : Fin ι.nparams =>
      (Fin.elim0 (i.cast params) : Expr ζ 0 1).subst (σ1 (S.litL s.toList))) =
      (fun i => (Fin.elim0 (i.cast params) : Expr ζ 0 0)) := by
    funext i
    exact Fin.elim0 (i.cast params)
  simpa only [canonicalProjTerm_subst, hp, ByteHeads.pack, Expr.subst_app, w_subst, w_zero,
    v0_σ1] using h

end Layered.Check
