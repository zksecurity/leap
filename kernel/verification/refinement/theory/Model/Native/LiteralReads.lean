module

public import Model.Reads
public import Model.Native.String438
public import SessionTheory.CtxEquiv

/-!
# Named readings of byte arrays and strings

The named reading of a byte array applies the curried constructor to an array.
The native schemas use the saturated constructor. One beta step connects them.
-/

@[expose] public section

namespace Model.Native

open Metalean Metalean.Checker.Value CategoryTheory

variable {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre}

namespace ByteArrayPkgSem

variable (B : ByteArrayPkgSem E)

/-- The single field of the byte-array constructor is the array of bytes. -/
def mkHead : Expr ζ 0 0 := .lam B.arrU8 (B.baMkAppN (v 0))

/-- The order and content of the list are shared by both readings. -/
def namedBytes (bs : List UInt8) : Expr ζ 0 0 :=
  .app B.mkHead (.app B.arrMkU8 (B.litU8List bs))

variable {B} (hz : ρ.head `Nat.zero List.nil = some B.P.zero)
  (hs : ρ.head `Nat.succ List.nil = some B.P.succ)

include hz hs in
theorem readNat (k : Nat) : ρ.litN k = some (B.P.lit k) := by
  induction k with
  | zero => exact hz
  | succ k ih => simp [Roles.litN, hs, ih, Peano.lit, numeral]

variable (hu : ρ.head `UInt8 List.nil = some B.u8)
  (hof : ρ.head `UInt8.ofNat List.nil = some B.u8OfNat)
  (hn : ∃ h, ρ.head `List.nil ([Level.zero]) = some h ∧ Expr.app h B.u8 = B.nilU8)
  (hc : ∃ h, ρ.head `List.cons ([Level.zero]) = some h ∧ Expr.app h B.u8 = B.consU8)

include hz hs hu hof hn hc in
theorem readList (bs : List UInt8) : ρ.litU8List bs = some (B.litU8List bs) := by
  induction bs with
  | nil =>
    obtain ⟨_, hn, he⟩ := hn
    simp [Roles.litU8List, hn, hu, he, litU8List]
  | cons b tl ih =>
    obtain ⟨_, hc, he⟩ := hc
    simp [Roles.litU8List, hc, hu, hof, readNat hz hs, ih, he, litU8List, ap₂]

include hz hs hu hof hn hc in
theorem readBytes (hm : ρ.head `ByteArray.mk List.nil = some B.mkHead)
    (ha : ∃ h, ρ.head `Array.mk ([Level.zero]) = some h ∧ Expr.app h B.u8 = B.arrMkU8)
    (bs : List UInt8) : ρ.litB bs = some (B.namedBytes bs) := by
  obtain ⟨_, ha, he⟩ := ha
  simp [Roles.litB, hm, ha, hu, readList hz hs hu hof hn hc, he, namedBytes]

variable (B)

theorem baTy_typed : E[(.nil : Ctx ζ 0 0 0)] ⊢ B.baTy : .sort (.succ .zero) := by
  have hps : ∀ p, E[(.nil : Ctx ζ 0 0 0)] ⊢ B.ps0 p ≡ B.ps0 p :
      (E.get B.η_ba).block.paramType B.ls0 B.ps0 p := fun p => Fin.elim0 (p.cast B.hparams)
  have h := Defeq.indDF (η := B.η_ba) (s := B.s_ba) (ls := B.ls0)
    (is₁ := B.hstruct.no_indices.elim) (is₂ := B.hstruct.no_indices.elim) hps
    (fun i => B.hstruct.no_indices.elim i)
  have hlv : (E.get B.η_ba).block.level{B.ls0 (ℓ := 0)} = .succ .zero := by
    rw [B.hlevel_ba]; rfl
  simpa [baTy, hlv] using h

private theorem mkBody_typed (hE : EnvWF E) :
    E[tele1 B.arrU8] ⊢ B.baMkAppN (v 0) : B.baTy.wk := by
  have ht : E[tele1 B.arrU8] ⊢ (tele1 B.arrU8).get (Fin.last 0) : .sort (.succ .zero) := by
    rw [Ctx.get_last]
    exact B.arrU8Ty.wk B.arrU8
  have hv := Defeq.var ht
  rw [Ctx.get_last] at hv
  exact B.baMkAppN_congr hE hv

theorem mkHead_typed (hE : EnvWF E) :
    E[tele0] ⊢ B.mkHead : arrow B.arrU8 B.baTy :=
  Defeq.lamDF B.arrU8Ty (B.baTy_typed.wk B.arrU8) (B.baTy_typed.wk B.arrU8)
    (B.mkBody_typed hE) (B.mkBody_typed hE)

theorem namedBytes_defeq (hE : EnvWF E) (bs : List UInt8) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ B.namedBytes bs ≡ B.litB bs : B.baTy := by
  let a := Expr.app B.arrMkU8 (B.litU8List bs)
  let body : Expr ζ 0 1 := B.baMkAppN (v 0)
  have ha := B.arrMkU8_typed (B.litU8List_typed bs)
  have hb : E[tele1 B.arrU8] ⊢ body : B.baTy.wk := B.mkBody_typed hE
  have hc : E[(.nil : Ctx ζ 0 0 0)] ⊢ B.baTy.wk.inst a : .sort (.succ .zero) := by
    simpa [Expr.inst_wk] using B.baTy_typed
  have heq : body.inst a = B.litB bs := by
    simp only [body, Expr.inst, baMkAppN_subst, baMkAppN_zero, litB, v, Expr.subst_var]
    exact congrArg B.baMkApp (Subst.extend_last Subst.id a)
  have h := Defeq.beta B.arrU8Ty (B.baTy_typed.wk B.arrU8) hb ha hc (hb.inst_congr ha)
  rw [Expr.inst_wk] at h
  change E[(.nil : Ctx ζ 0 0 0)] ⊢ .app (.lam B.arrU8 body) a ≡ body.inst a : B.baTy at h
  rw [heq] at h
  exact h

theorem namedBytes_size (hE : EnvWF E)
    {f : Expr ζ 0 0} (hf : E[(.nil : Ctx ζ 0 0 0)] ⊢ f : arrow B.baTy B.P.nat)
    (h : B.ByteArraySizeSch f) (bs : List UInt8) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ .app f (B.namedBytes bs) ≡ B.P.lit bs.length : B.P.nat := by
  have heq := Leap.SessionTheory.app_typed_congr hf (B.namedBytes_defeq hE bs)
  rw [Expr.inst_wk] at heq
  exact heq.trans (B.byteArray_size_eq h bs)

theorem namedBytes_get (hE : EnvWF E)
    {g modOp : Expr ζ 0 0} (hg : E[(.nil : Ctx ζ 0 0 0)] ⊢ g : arrow B.baTy (arrow B.P.nat B.P.nat))
    (h : B.ByteArrayGetSch g modOp) (hMod : NatEq B.P modOp Nat.mod) (bs : List UInt8) (i : Nat) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ g (B.namedBytes bs) (B.P.lit i) ≡
      B.P.lit (if hi : i < bs.length then bs[i].toNat else 0) : B.P.nat := by
  have heq := Leap.SessionTheory.app_typed_congr hg (B.namedBytes_defeq hE bs)
  rw [Expr.inst_wk] at heq
  have heq' := Leap.SessionTheory.app_typed_congr heq (B.P.litTy i)
  rw [Expr.inst_wk] at heq'
  exact heq'.trans (B.byteArray_getAsNat_eq h hMod bs i)

end ByteArrayPkgSem

namespace String438PkgSem

variable {S : String438PkgSem E} (hz : ρ.head `Nat.zero List.nil = some S.B.P.zero)
  (hs : ρ.head `Nat.succ List.nil = some S.B.P.succ)
  (hch : ρ.head `Char List.nil = some S.charTy)
  (hof : ρ.head `Char.ofNat List.nil = some S.charOfNat)
  (hn : ∃ h, ρ.head `List.nil ([Level.zero]) = some h ∧ Expr.app h S.charTy = S.nilChar)
  (hc : ∃ h, ρ.head `List.cons ([Level.zero]) = some h ∧ Expr.app h S.charTy = S.consChar)

include hz hs hch hof hn hc in
theorem readChars (cs : List Char) : ρ.litL cs = some (S.litL cs) := by
  induction cs with
  | nil =>
    obtain ⟨_, hn, he⟩ := hn
    simp [Roles.litL, hn, hch, he, litL]
  | cons c tl ih =>
    obtain ⟨_, hc, he⟩ := hc
    simp [Roles.litL, hc, hch, hof, ByteArrayPkgSem.readNat hz hs, ih, he, litL, ap₂]

include hz hs hch hof hn hc in
theorem readString (hl : ρ.head `String.ofList List.nil = some S.stringOfList)
    (s : String) : ρ.litS s = some (S.litS s) := by
  simp [Roles.litS, hl, readChars hz hs hch hof hn hc, litS]

theorem readString_proj0 (hE : EnvWF E)
    (h : S.String438Sch) (hBle : BoolEq S.B.P S.Bl S.bleOp (fun a b => decide (a ≤ b)))
    (hAdd : NatEq S.B.P S.addOp Nat.add) (hDiv : NatEq S.B.P S.divOp Nat.div)
    (hMod : NatEq S.B.P S.modOp Nat.mod)
    (s : String) :
    E[tele0] ⊢ S.proj0 (S.litS s) ≡ S.B.namedBytes s.toUTF8.data.toList : S.B.baTy := by
  exact (S.string438_proj0_defeq hE h hBle hAdd hDiv hMod s).trans
    (S.B.namedBytes_defeq hE _).symm

end String438PkgSem
end Model.Native
