/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Slow.Infer
public import Metalean.Syntax.Inductive.Pre
import Metalean.Typing.Env
import Metalean.Typing.Map

@[expose] public section

namespace Metalean.Checker.Slow

open Frontend (Failure)

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}

def checkTele (hE : EnvWF E) {P : Level ℓ → Prop} [DecidablePred P]
    (hΓ : E[Γ] ⊢ ok) {m : Nat} :
    (Δ : Ctx ζ ℓ n m) → Except Failure (PLift (TeleWF E P Γ Δ))
  | .nil => pure ⟨.nil⟩
  | .snoc Δ t => do
    let ⟨hΔ⟩ ← checkTele hE hΓ Δ
    let ⟨l, ht⟩ ← checkIsType hE (hΔ.appendCtxWF hΓ) t
    let ⟨hP⟩ ← guardProofOr (P l) (.reject .fieldLevel)
    pure ⟨.snoc hΔ ⟨l, hP, ht⟩⟩

def checkCtx (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {m : Nat} (Δ : Ctx ζ ℓ n m) :
    Except Failure (PLift (E[Γ ++ Δ] ⊢ ok)) := do
  let ⟨h⟩ ← checkTele (P := fun _ => True) hE hΓ Δ
  pure ⟨h.appendCtxWF hΓ⟩

def checkIdx (hE : EnvWF E) (I : Inductive ζ ι) {m : Nat}
    {Δ : Ctx ζ ι.nlevels 0 m} (hΔ : E[Δ] ⊢ ok) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ι.nlevels)
    (ps : Fin ι.nparams → Expr ζ ι.nlevels m)
    (is : Fin (ι.nindices s) → Expr ζ ι.nlevels m) :
    Except Failure (PLift (I.IdxWF E Δ s ls ps is)) := do
  let ⟨h⟩ ← Fin.sequenceM fun index => do
    let ⟨l, ht⟩ ← checkIsType hE hΔ (I.indexType ls s ps is index)
    checkAgainst hE hΔ (is index) (I.indexType ls s ps is index) ⟨l, ht⟩
  pure ⟨h⟩

def unstepExpr {ζ : Sigs} {sig₀ : Sig} {ℓ n : Nat} :
    (e : Expr (ζ.snoc sig₀) ℓ n) → Option { e' : Expr ζ ℓ n // e'.map (.step .refl) = e }
  | .var v => some ⟨.var v, rfl⟩
  | .sort l => some ⟨.sort l, rfl⟩
  | .const (.there η) ls => some ⟨.const η ls, rfl⟩
  | .ind (.there η) s ls ps is => do
    let ps' ← Fin.mapM fun p => unstepExpr (ps p)
    let is' ← Fin.mapM fun i => unstepExpr (is i)
    some ⟨.ind η s ls (fun p => (ps' p).1) (fun i => (is' i).1), by
      rw [Expr.map.ind, funext fun p => (ps' p).2, funext fun i => (is' i).2]; rfl⟩
  | .ctor (.there η) s c ls ps fds recFds => do
    let ps' ← Fin.mapM fun p => unstepExpr (ps p)
    let fds' ← Fin.mapM fun f => unstepExpr (fds f)
    let recFds' ← Fin.mapM fun f => unstepExpr (recFds f)
    some ⟨.ctor η s c ls (fun p => (ps' p).1) (fun f => (fds' f).1) (fun f => (recFds' f).1), by
      rw [Expr.map.ctor, funext fun p => (ps' p).2, funext fun f => (fds' f).2,
        funext fun f => (recFds' f).2]; rfl⟩
  | .recr (.there η) s ls l ps ms mins is maj => do
    let ps' ← Fin.mapM fun p => unstepExpr (ps p)
    let msL ← Fin.mapM fun t => unstepExpr (ms (.inl t))
    let msR ← Fin.mapM fun a => unstepExpr (ms (.inr a))
    let minsL ← Fin.mapM fun t => Fin.mapM fun c => unstepExpr (mins (.inl t) c)
    let minsR ← Fin.mapM fun a => Fin.mapM fun c => unstepExpr (mins (.inr a) c)
    let is' ← Fin.mapM fun i => unstepExpr (is i)
    let maj' ← unstepExpr maj
    some ⟨.recr η s ls l (fun p => (ps' p).1)
      (fun | .inl t => (msL t).1 | .inr a => (msR a).1)
      (fun | .inl t => fun c => (minsL t c).1 | .inr a => fun c => (minsR a c).1)
      (fun i => (is' i).1) maj'.1, by
      rw [Expr.map.recr, maj'.2]
      congr 1
      · exact funext fun p => (ps' p).2
      · exact funext fun | .inl t => (msL t).2 | .inr a => (msR a).2
      · exact funext fun | .inl t => funext fun c => (minsL t c).2 | .inr a => funext fun c => (minsR a c).2
      · exact funext fun i => (is' i).2⟩
  | .quot (.there η) l α r => do
    let α' ← unstepExpr α
    let r' ← unstepExpr r
    some ⟨.quot η l α'.1 r'.1, by rw [Expr.map.quot, α'.2, r'.2]; rfl⟩
  | .quotMk (.there η) l α r e => do
    let α' ← unstepExpr α
    let r' ← unstepExpr r
    let e' ← unstepExpr e
    some ⟨.quotMk η l α'.1 r'.1 e'.1, by rw [Expr.map.quotMk, α'.2, r'.2, e'.2]; rfl⟩
  | .quotLift (.there η) l₁ l₂ α r β f h e => do
    let α' ← unstepExpr α
    let r' ← unstepExpr r
    let β' ← unstepExpr β
    let f' ← unstepExpr f
    let h' ← unstepExpr h
    let e' ← unstepExpr e
    some ⟨.quotLift η l₁ l₂ α'.1 r'.1 β'.1 f'.1 h'.1 e'.1, by
      rw [Expr.map.quotLift, α'.2, r'.2, β'.2, f'.2, h'.2, e'.2]; rfl⟩
  | .quotInd (.there η) l α r β f e => do
    let α' ← unstepExpr α
    let r' ← unstepExpr r
    let β' ← unstepExpr β
    let f' ← unstepExpr f
    let e' ← unstepExpr e
    some ⟨.quotInd η l α'.1 r'.1 β'.1 f'.1 e'.1, by
      rw [Expr.map.quotInd, α'.2, r'.2, β'.2, f'.2, e'.2]; rfl⟩
  | .app f a => do
    let f' ← unstepExpr f
    let a' ← unstepExpr a
    some ⟨.app f'.1 a'.1, by rw [Expr.map.app, f'.2, a'.2]⟩
  | .lam t b => do
    let t' ← unstepExpr t
    let b' ← unstepExpr b
    some ⟨.lam t'.1 b'.1, by rw [Expr.map.lam, t'.2, b'.2]⟩
  | .forallE t b => do
    let t' ← unstepExpr t
    let b' ← unstepExpr b
    some ⟨.forallE t'.1 b'.1, by rw [Expr.map.forallE, t'.2, b'.2]⟩
  | .letE t v b => do
    let t' ← unstepExpr t
    let v' ← unstepExpr v
    let b' ← unstepExpr b
    some ⟨.letE t'.1 v'.1 b'.1, by rw [Expr.map.letE, t'.2, v'.2, b'.2]⟩
  | _ => none

def checkRecFieldAux (hE : EnvWF E) (I : Inductive ζ ι) (h0 : ι.nnested = 0)
    {nfields arity : Nat} {target : ι.SortIdx}
    {Γo : Ctx ζ ι.nlevels 0 (ι.nparams + nfields)} (hΓo : E[Γo] ⊢ ok)
    (fd : RecField ζ ι nfields arity target) :
    Except Failure (PLift (RecFieldWF E I Γo fd)) :=
  match target, fd with
  | .inr a, _ => Fin.elim0 (a.cast h0)
  | .inl s₁, fd => do
    let ⟨htele⟩ ← checkTele (P := fun _ => True) hE hΓo fd.tele
    let ⟨hΓt⟩ ← checkCtx hE hΓo fd.tele
    let some unstepped := Fin.mapM fun i => unstepExpr (fd.indices i)
      | throw (.decline .nested)
    let ⟨hidx⟩ ← checkIdx hE I hΓt s₁ Level.param
      (fun param => .var ⟨param.val, param.isLt.trans_le
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))⟩)
      (fun i => (unstepped i).1)
    have hidxNoRec : ∀ i : Fin (ι.allNindices (.inl s₁)),
        DefeqNoRec E I ((Γo ++ fd.tele).map (.step .refl))
          (fd.indices i) (fd.indices i)
          ((E.snoc (.inductive I)).allIndexType .here Level.param (.inl s₁)
            (fun p => .var ⟨p.val, by omega⟩) fd.indices i) := fun i => by
      have hmap := DefeqR.map (E₁ := E) (E₂ := E.snoc (.inductive I)) (.step .refl)
        (K₁ := .all) (K₂ := .noRec)
        (fun η _ _ => by change HeadRuleSet.noRec.allow (.there η) _; trivial)
        (hidx i)
      change DefeqNoRec E I ((Γo ++ fd.tele).map (.step .refl))
        ((unstepped i).1.map (.step .refl)) ((unstepped i).1.map (.step .refl))
        ((I.indexType Level.param s₁ (fun param => .var ⟨param.val, by omega⟩)
          (fun j => (unstepped j).1) i).map (.step .refl)) at hmap
      have hty : (I.indexType Level.param s₁
            (fun param => .var ⟨param.val, by omega⟩) (fun j => (unstepped j).1) i).map (.step .refl) =
          (E.snoc (.inductive I)).allIndexType .here Level.param (.inl s₁)
            (fun p => .var ⟨p.val, by omega⟩) fd.indices i := by
        rw [Env.allIndexType_inl]
        change (I.indexType _ _ _ _ _).map (.step .refl) = (I.map (.step .refl)).indexType _ _ _ _ _
        rw [Inductive.indexType_map]
        simp [funext fun j => (unstepped j).2]
      rw [(unstepped i).2, hty] at hmap
      exact hmap
    pure ⟨htele, hidxNoRec⟩

def checkRecField (hE : EnvWF E) (I : Inductive ζ ι) (h0 : ι.nnested = 0) {s : Fin ι.nsorts}
    {csig : CtorSig ι.nsorts ι.nnested} (ctor : Ctor ζ ι s csig)
    (hΓo : E[I.params ++ ctor.ordinaryTele] ⊢ ok) (f : Fin csig.nrecFields) :
    Except Failure (PLift (RecFieldWF E I (I.params ++ ctor.ordinaryTele) (ctor.recursive f))) :=
  checkRecFieldAux hE I h0 hΓo (ctor.recursive f)

def checkCtorDecl (hE : EnvWF E) (I : Inductive ζ ι) (h0 : ι.nnested = 0)
    (hΓp : E[I.params] ⊢ ok) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hord : ∀ f, FieldWF E (I.params ++ (I.ctors s c).ordinaryTeleAux f.val (by omega))
      ((I.ctors s c).ordinary f)) :
    Except Failure (PLift (CtorWF E I (I.ctors s c))) := do
  let ⟨hΓo⟩ ← checkCtx hE hΓp (I.ctors s c).ordinaryTele
  let ⟨hrec⟩ ← Fin.sequenceM fun f => checkRecField hE I h0 (I.ctors s c) hΓo f
  let ⟨hidx⟩ ← checkIdx hE I hΓo s Level.param
    (fun param => .var ⟨param.val, param.isLt.trans_le (Nat.le_add_right _ _)⟩)
    (I.ctors s c).targetIndices
  pure ⟨hord, hrec, hidx⟩

def checkPreInductive (hE : EnvWF E) (pre : PreInductive ζ ι) :
    Except Failure ((levels : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) →
        Fin (ι.ctors s c).nfields → Level ι.nlevels) ×'
      PLift (EntryWF E (.inductive (pre.withLevels levels)))) := do
  let ⟨h0⟩ ← guardProofOr (ι.nnested = 0) (.decline .nested)
  let ⟨hparams⟩ ← checkTele (P := fun _ => True) hE (Γ := .nil) Tele.Forall.nil pre.params
  have hΓp : E[pre.params] ⊢ ok := by
    simpa using hparams.appendCtxWF .nil
  let ordinary ← Fin.mapM fun s => Fin.mapM fun c => Fin.mapM fun f => do
    let ⟨hΓf⟩ ← checkCtx hE hΓp ((pre.ctors s c).ordinaryTeleAux f.val (Nat.le_of_lt f.isLt))
    let ⟨l, ht⟩ ← checkIsType hE hΓf ((pre.ctors s c).ordinary f)
    pure (⟨l, ht⟩ : {l : Level ι.nlevels //
      E[pre.params ++ (pre.ctors s c).ordinaryTeleAux f.val (Nat.le_of_lt f.isLt)] ⊢
        (pre.ctors s c).ordinary f : .sort l})
  let I := pre.withLevels fun s c f => (ordinary s c f).1
  let ⟨hindices⟩ ← Fin.sequenceM fun s =>
    checkTele (P := fun _ => True) hE hΓp (I.indices s)
  let ⟨hctors⟩ ← Fin.sequenceM fun s => Fin.sequenceM fun c =>
    checkCtorDecl hE I h0 hΓp s c fun f =>
      ⟨by simpa [I] using (ordinary s c f).2⟩
  pure ⟨_, ⟨.inductive ⟨hparams, hindices, hctors, fun a => Fin.elim0 (a.cast h0)⟩⟩⟩

end Metalean.Checker.Slow
