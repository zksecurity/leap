/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Sum
public import Metalean.Typing.Env.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Metalean

open CategoryTheory

instance (ι : IndSig) : Fintype ι.SortIdx :=
  inferInstanceAs (Fintype (Fin ι.nsorts ⊕ Fin ι.nnested))

variable {ζ ζ₁ ζ₂ : Sigs} {ℓ ℓ₁ n : Nat} {sig : Sig}

def Head.rank {ζ : Sigs} : Head ζ sig → Nat
  | @Head.here ζ _ => 2 * ζ.length + 2
  | .there η => η.rank

theorem Head.rank_le_length (η : Head ζ sig) : η.rank ≤ 2 * ζ.length := by
  induction η with
  | here => simp!; omega
  | there η ih => exact ih.trans (by simp!; omega)

theorem Head.rank_pos (η : Head ζ sig) : 0 < η.rank := by
  induction η with
  | here => exact Nat.succ_pos _
  | there _ ih => exact ih

@[simp] theorem Head.rank_map (pre : ζ₁ ⟶ ζ₂) (η : Head ζ₁ sig) :
    (η.map pre).rank = η.rank := by
  induction pre with
  | refl => rfl
  | step _ ih => exact ih

def Expr.headRank {n : Nat} : Expr ζ ℓ n → Nat
  | .var _ => 0
  | .sort _ => 0
  | .const η _ => η.rank
  | .ind η _ _ ps is =>
    max (η.rank - 1) (max (Finset.univ.sup fun i => (ps i).headRank)
      (Finset.univ.sup fun i => (is i).headRank))
  | .ctor η _ _ _ ps fds recFds =>
    max (η.rank - 1) (max (Finset.univ.sup fun i => (ps i).headRank)
      (max (Finset.univ.sup fun i => (fds i).headRank)
        (Finset.univ.sup fun i => (recFds i).headRank)))
  | .recr η _ _ _ ps ms mins is maj =>
    max η.rank (max (Finset.univ.sup fun i => (ps i).headRank)
      (max (Finset.univ.sup fun i => (ms i).headRank)
        (max (Finset.univ.sup fun s => Finset.univ.sup fun c => (mins s c).headRank)
          (max (Finset.univ.sup fun i => (is i).headRank) maj.headRank))))
  | .quot η _ α r => max η.rank (max α.headRank r.headRank)
  | .quotMk η _ α r a => max η.rank (max α.headRank (max r.headRank a.headRank))
  | .quotLift η _ _ α r β f h a =>
    max η.rank (max α.headRank (max r.headRank (max β.headRank
      (max f.headRank (max h.headRank a.headRank)))))
  | .quotInd η _ α r β f a =>
    max η.rank (max α.headRank (max r.headRank (max β.headRank (max f.headRank a.headRank))))
  | .app f e => max f.headRank e.headRank
  | .lam t e' => max t.headRank e'.headRank
  | .forallE t t' => max t.headRank t'.headRank
  | .letE t e e' => max t.headRank (max e.headRank e'.headRank)

namespace Expr

@[simp] theorem headRank_var (v : Var n) : (Expr.var v : Expr ζ ℓ n).headRank = 0 := rfl
@[simp] theorem headRank_sort (u : Level ℓ) : (Expr.sort u : Expr ζ ℓ n).headRank = 0 := rfl
@[simp] theorem headRank_const {kind : ConstKind} {nlevels : Nat}
    (η : Head ζ (.const kind nlevels)) (ls : Fin nlevels → Level ℓ) :
    (Expr.const η ls : Expr ζ ℓ n).headRank = η.rank := rfl
@[simp] theorem headRank_ind {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) :
    (Expr.ind η s ls ps is).headRank =
      max (η.rank - 1) (max (Finset.univ.sup fun i => (ps i).headRank)
        (Finset.univ.sup fun i => (is i).headRank)) := rfl
@[simp] theorem headRank_ctor {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n) (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n) :
    (Expr.ctor η s c ls ps fds recFds).headRank =
      max (η.rank - 1) (max (Finset.univ.sup fun i => (ps i).headRank)
        (max (Finset.univ.sup fun i => (fds i).headRank)
          (Finset.univ.sup fun i => (recFds i).headRank))) := rfl
@[simp] theorem headRank_recr {ι : IndSig} (η : Head ζ (.inductive ι)) (s : ι.SortIdx)
    (ls : Fin ι.nlevels → Level ℓ) (u : Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ms : ι.SortIdx → Expr ζ ℓ n) (mins : (s : ι.SortIdx) → Fin (ι.allNctors s) → Expr ζ ℓ n)
    (is : Fin (ι.allNindices s) → Expr ζ ℓ n) (maj : Expr ζ ℓ n) :
    (Expr.recr η s ls u ps ms mins is maj).headRank =
      max η.rank (max (Finset.univ.sup fun i => (ps i).headRank)
        (max (Finset.univ.sup fun i => (ms i).headRank)
          (max (Finset.univ.sup fun s => Finset.univ.sup fun c => (mins s c).headRank)
            (max (Finset.univ.sup fun i => (is i).headRank) maj.headRank)))) := rfl
@[simp] theorem headRank_quot {qr : QuotRule} (η : Head ζ (.quot qr)) (l : Level ℓ) (α r : Expr ζ ℓ n) :
    (Expr.quot η l α r).headRank = max η.rank (max α.headRank r.headRank) := rfl
@[simp] theorem headRank_quotMk {qr : QuotRule} (η : Head ζ (.quot qr)) (l : Level ℓ) (α r a : Expr ζ ℓ n) :
    (Expr.quotMk η l α r a).headRank = max η.rank (max α.headRank (max r.headRank a.headRank)) := rfl
@[simp] theorem headRank_quotLift {qr : QuotRule} (η : Head ζ (.quot qr)) (l₁ l₂ : Level ℓ) (α r β f h a : Expr ζ ℓ n) :
    (Expr.quotLift η l₁ l₂ α r β f h a).headRank =
      max η.rank (max α.headRank (max r.headRank (max β.headRank
        (max f.headRank (max h.headRank a.headRank))))) := rfl
@[simp] theorem headRank_quotInd {qr : QuotRule} (η : Head ζ (.quot qr)) (l : Level ℓ) (α r β f a : Expr ζ ℓ n) :
    (Expr.quotInd η l α r β f a).headRank =
      max η.rank (max α.headRank (max r.headRank (max β.headRank (max f.headRank a.headRank)))) := rfl
@[simp] theorem headRank_app (f e : Expr ζ ℓ n) :
    (Expr.app f e).headRank = max f.headRank e.headRank := rfl
@[simp] theorem headRank_lam (t : Expr ζ ℓ n) (e' : Expr ζ ℓ (n + 1)) :
    (Expr.lam t e').headRank = max t.headRank e'.headRank := rfl
@[simp] theorem headRank_forallE (t : Expr ζ ℓ n) (t' : Expr ζ ℓ (n + 1)) :
    (Expr.forallE t t').headRank = max t.headRank t'.headRank := rfl
@[simp] theorem headRank_letE (t e : Expr ζ ℓ n) (e' : Expr ζ ℓ (n + 1)) :
    (Expr.letE t e e').headRank = max t.headRank (max e.headRank e'.headRank) := rfl

theorem headRank_le_length (e : Expr ζ ℓ n) : e.headRank ≤ 2 * ζ.length := by
  induction e with
  | var | sort => exact Nat.zero_le _
  | const η _ => exact η.rank_le_length
  | ind η _ _ _ _ ihp ihi =>
    exact max_le ((Nat.sub_le _ _).trans η.rank_le_length)
      (max_le (Finset.sup_le fun i _ => ihp i) (Finset.sup_le fun i _ => ihi i))
  | ctor η _ _ _ _ _ _ ihp ihf ihr =>
    exact max_le ((Nat.sub_le _ _).trans η.rank_le_length)
      (max_le (Finset.sup_le fun i _ => ihp i)
        (max_le (Finset.sup_le fun i _ => ihf i) (Finset.sup_le fun i _ => ihr i)))
  | recr η _ _ _ _ _ _ _ _ ihp ihm ihc ihi ihj =>
    exact max_le η.rank_le_length
      (max_le (Finset.sup_le fun i _ => ihp i)
        (max_le (Finset.sup_le fun i _ => ihm i)
          (max_le (Finset.sup_le fun s _ => Finset.sup_le fun c _ => ihc s c)
            (max_le (Finset.sup_le fun i _ => ihi i) ihj))))
  | quot η _ _ _ ihα ihr => exact max_le η.rank_le_length (max_le ihα ihr)
  | quotMk η _ _ _ _ ihα ihr iha => exact max_le η.rank_le_length (max_le ihα (max_le ihr iha))
  | quotLift η _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact max_le η.rank_le_length (max_le ihα (max_le ihr (max_le ihβ (max_le ihf (max_le ihh iha)))))
  | quotInd η _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    exact max_le η.rank_le_length (max_le ihα (max_le ihr (max_le ihβ (max_le ihf iha))))
  | app _ _ ih₁ ih₂ | lam _ _ ih₁ ih₂ | forallE _ _ ih₁ ih₂ => exact max_le ih₁ ih₂
  | letE _ _ _ ih₁ ih₂ ih₃ => exact max_le ih₁ (max_le ih₂ ih₃)

@[simp] theorem headRank_map (pre : ζ₁ ⟶ ζ₂) (e : Expr ζ₁ ℓ n) :
    (e.map pre).headRank = e.headRank := by
  induction e with
  | var | sort => rfl
  | const η _ => exact Head.rank_map pre η
  | ind η _ _ _ _ ihp ihi =>
    simp only [map.ind, headRank_ind, Head.rank_map, ihp, ihi]
  | ctor η _ _ _ _ _ _ ihp ihf ihr =>
    simp only [map.ctor, headRank_ctor, Head.rank_map, ihp, ihf, ihr]
  | recr η _ _ _ _ _ _ _ _ ihp ihm ihc ihi ihj =>
    simp only [map.recr, headRank_recr, Head.rank_map, ihp, ihm, ihc, ihi, ihj]
  | quot η _ _ _ ihα ihr => simp only [map.quot, headRank_quot, Head.rank_map, ihα, ihr]
  | quotMk η _ _ _ _ ihα ihr iha => simp only [map.quotMk, headRank_quotMk, Head.rank_map, ihα, ihr, iha]
  | quotLift η _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    simp only [map.quotLift, headRank_quotLift, Head.rank_map, ihα, ihr, ihβ, ihf, ihh, iha]
  | quotInd η _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    simp only [map.quotInd, headRank_quotInd, Head.rank_map, ihα, ihr, ihβ, ihf, iha]
  | app _ _ ih₁ ih₂ => simp only [map.app, headRank_app, ih₁, ih₂]
  | lam _ _ ih₁ ih₂ => simp only [map.lam, headRank_lam, ih₁, ih₂]
  | forallE _ _ ih₁ ih₂ => simp only [map.forallE, headRank_forallE, ih₁, ih₂]
  | letE _ _ _ ih₁ ih₂ ih₃ => simp only [map.letE, headRank_letE, ih₁, ih₂, ih₃]

@[simp] theorem headRank_instL (ls : Param ℓ → Level ℓ₁) (e : Expr ζ ℓ n) :
    e{ls}.headRank = e.headRank := by
  induction e with
  | var | sort | const => rfl
  | ind _ _ _ _ _ ihp ihi =>
    simp only [inst_ind, headRank_ind]
    congr 1; congr 1
    · exact Finset.sup_congr rfl fun i _ => ihp i
    · exact Finset.sup_congr rfl fun i _ => ihi i
  | ctor _ _ _ _ _ _ _ ihp ihf ihr =>
    simp only [inst_ctor, headRank_ctor]
    congr 1; congr 1
    · exact Finset.sup_congr rfl fun i _ => ihp i
    · congr 1
      · exact Finset.sup_congr rfl fun i _ => ihf i
      · exact Finset.sup_congr rfl fun i _ => ihr i
  | recr _ _ _ _ _ _ _ _ _ ihp ihm ihc ihi ihj =>
    simp only [inst_recr, headRank_recr, ihj]
    congr 1; congr 1
    · exact Finset.sup_congr rfl fun i _ => ihp i
    · congr 1
      · exact Finset.sup_congr rfl fun i _ => ihm i
      · congr 1
        · exact Finset.sup_congr rfl fun s _ => Finset.sup_congr rfl fun c _ => ihc s c
        · congr 1
          exact Finset.sup_congr rfl fun i _ => ihi i
  | quot _ _ _ _ ihα ihr => simp only [inst_quot, headRank_quot, ihα, ihr]
  | quotMk _ _ _ _ _ ihα ihr iha => simp only [inst_quotMk, headRank_quotMk, ihα, ihr, iha]
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    simp only [inst_quotLift, headRank_quotLift, ihα, ihr, ihβ, ihf, ihh, iha]
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    simp only [inst_quotInd, headRank_quotInd, ihα, ihr, ihβ, ihf, iha]
  | app _ _ ih₁ ih₂ => simp only [instL_app, headRank_app, ih₁, ih₂]
  | lam _ _ ih₁ ih₂ => simp only [inst_lam, headRank_lam, ih₁, ih₂]
  | forallE _ _ ih₁ ih₂ => simp only [inst_forallE, headRank_forallE, ih₁, ih₂]
  | letE _ _ _ ih₁ ih₂ ih₃ => simp only [inst_letE, headRank_letE, ih₁, ih₂, ih₃]

@[simp] theorem headRank_rename {m : Nat} (ρ : Ren m n) (e : Expr ζ ℓ m) :
    (e.rename ρ).headRank = e.headRank := by
  induction e generalizing n with
  | var | sort | const => rfl
  | ind _ _ _ _ _ ihp ihi => simp only [rename.ind, headRank_ind, ihp, ihi]
  | ctor _ _ _ _ _ _ _ ihp ihf ihr => simp only [rename.ctor, headRank_ctor, ihp, ihf, ihr]
  | recr _ _ _ _ _ _ _ _ _ ihp ihm ihc ihi ihj =>
    simp only [rename.recr, headRank_recr, ihp, ihm, ihc, ihi, ihj]
  | quot _ _ _ _ ihα ihr => simp only [rename.quot, headRank_quot, ihα, ihr]
  | quotMk _ _ _ _ _ ihα ihr iha => simp only [rename.quotMk, headRank_quotMk, ihα, ihr, iha]
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    simp only [rename.quotLift, headRank_quotLift, ihα, ihr, ihβ, ihf, ihh, iha]
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    simp only [rename.quotInd, headRank_quotInd, ihα, ihr, ihβ, ihf, iha]
  | app _ _ ih₁ ih₂ => simp only [rename.app, headRank_app, ih₁, ih₂]
  | lam _ _ ih₁ ih₂ => simp only [rename.lam, headRank_lam, ih₁, ih₂]
  | forallE _ _ ih₁ ih₂ => simp only [rename.forallE, headRank_forallE, ih₁, ih₂]
  | letE _ _ _ ih₁ ih₂ ih₃ => simp only [rename.letE, headRank_letE, ih₁, ih₂, ih₃]

@[simp] theorem headRank_wkN (e : Expr ζ ℓ n) (k : Nat) :
    (e.wkN k).headRank = e.headRank :=
  (congrArg headRank (wkN_eq_rename e k)).trans (headRank_rename _ e)

@[simp] theorem headRank_wkClosed (e : Expr ζ ℓ 0) : e.wkClosed (n := n).headRank = e.headRank := by
  induction n with
  | zero => rfl
  | succ n ih => exact (headRank_rename _ _).trans ih

@[simp] theorem headRank_applyBound (e : Expr ζ ℓ n) (k : Nat) :
    (e.applyBound k).headRank = e.headRank := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [applyBound, wk, wkFrom] using ih

theorem headRank_mapHead_le (r : HeadRen ζ₁ ζ₂) (B : Nat)
    (hr : ∀ {sig} (x : Head ζ₁ sig), (r.apply x).rank ≤ B) (e : Expr ζ₁ ℓ n) :
    (e.mapHead r).headRank ≤ B := by
  induction e with
  | var | sort => exact Nat.zero_le _
  | const η _ => exact hr η
  | ind η _ _ _ _ ihp ihi =>
    exact max_le ((Nat.sub_le _ _).trans (hr η))
      (max_le (Finset.sup_le fun i _ => ihp i) (Finset.sup_le fun i _ => ihi i))
  | ctor η _ _ _ _ _ _ ihp ihf ihr =>
    exact max_le ((Nat.sub_le _ _).trans (hr η))
      (max_le (Finset.sup_le fun i _ => ihp i)
        (max_le (Finset.sup_le fun i _ => ihf i) (Finset.sup_le fun i _ => ihr i)))
  | recr η _ _ _ _ _ _ _ _ ihp ihm ihc ihi ihj =>
    exact max_le (hr η)
      (max_le (Finset.sup_le fun i _ => ihp i)
        (max_le (Finset.sup_le fun i _ => ihm i)
          (max_le (Finset.sup_le fun s _ => Finset.sup_le fun c _ => ihc s c)
            (max_le (Finset.sup_le fun i _ => ihi i) ihj))))
  | quot η _ _ _ ihα ihr => exact max_le (hr η) (max_le ihα ihr)
  | quotMk η _ _ _ _ ihα ihr iha => exact max_le (hr η) (max_le ihα (max_le ihr iha))
  | quotLift η _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact max_le (hr η) (max_le ihα (max_le ihr (max_le ihβ (max_le ihf (max_le ihh iha)))))
  | quotInd η _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    exact max_le (hr η) (max_le ihα (max_le ihr (max_le ihβ (max_le ihf iha))))
  | app _ _ ih₁ ih₂ | lam _ _ ih₁ ih₂ | forallE _ _ ih₁ ih₂ => exact max_le ih₁ ih₂
  | letE _ _ _ ih₁ ih₂ ih₃ => exact max_le ih₁ (max_le ih₂ ih₃)

theorem headRank_instSelf_liftSelf_le {ζ₀ : Sigs} {ι : IndSig}
    (pre : ζ₀ ⟶ ζ) (η : Head ζ (.inductive ι))
    (hη : 2 * ζ₀.length ≤ η.rank - 1)
    (e : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (hno : e.NoSelfCtorRecr) :
    ((e.mapHead (pre.toHeadRen.liftSelf (.inductive ι))).instSelf η).headRank ≤ η.rank - 1 := by
  induction e with
  | var _ | sort _ => exact Nat.zero_le _
  | const x _ =>
    cases x with
    | there x' =>
      simpa [Expr.headRank, Expr.instSelf, Expr.mapHead, HeadRen.liftSelf, HeadRen.install,
        Sigs.Prefix.toHeadRen] using x'.rank_le_length.trans hη
  | ind x s ls ps is ihp ihi =>
    rcases hno with ⟨hp, hi⟩
    refine max_le ?_ (max_le (Finset.sup_le fun p _ => ihp p (hp p))
      (Finset.sup_le fun i _ => ihi i (hi i)))
    cases x with
    | here =>
      simp [HeadRen.liftSelf, HeadRen.install]
    | there x' =>
      simpa [Expr.headRank, Expr.instSelf, Expr.mapHead, HeadRen.liftSelf, HeadRen.install,
        Sigs.Prefix.toHeadRen] using (Nat.sub_le _ _).trans (x'.rank_le_length.trans hη)
  | ctor x s c ls ps fds recFds ihp ihf ihr =>
    cases x with
    | here => exact False.elim hno
    | there x' =>
      rcases hno with ⟨hp, hf, hr⟩
      refine max_le ?_ (max_le (Finset.sup_le fun p _ => ihp p (hp p))
        (max_le (Finset.sup_le fun f _ => ihf f (hf f))
          (Finset.sup_le fun f _ => ihr f (hr f))))
      simpa [Expr.headRank, Expr.instSelf, Expr.mapHead, HeadRen.liftSelf, HeadRen.install,
        Sigs.Prefix.toHeadRen] using (Nat.sub_le _ _).trans (x'.rank_le_length.trans hη)
  | recr x s ls l ps ms mins is maj ihp ihm ihc ihi ihj =>
    cases x with
    | here => exact False.elim hno
    | there x' =>
      rcases hno with ⟨hp, hm, hc, hi, hj⟩
      refine max_le ?_ (max_le (Finset.sup_le fun p _ => ihp p (hp p))
        (max_le (Finset.sup_le fun t _ => ihm t (hm t))
          (max_le (Finset.sup_le fun t _ => Finset.sup_le fun c _ => ihc t c (hc t c))
            (max_le (Finset.sup_le fun i _ => ihi i (hi i)) (ihj hj)))))
      simpa [Expr.headRank, Expr.instSelf, Expr.mapHead, HeadRen.liftSelf, HeadRen.install,
        Sigs.Prefix.toHeadRen] using x'.rank_le_length.trans hη
  | quot x u α r ihα ihr =>
    cases x with
    | there x' =>
      rcases hno with ⟨hα, hr⟩
      exact max_le (by simpa [Expr.headRank, Expr.instSelf, Expr.mapHead, HeadRen.liftSelf,
        HeadRen.install, Sigs.Prefix.toHeadRen] using x'.rank_le_length.trans hη)
        (max_le (ihα hα) (ihr hr))
  | quotMk x u α r a ihα ihr iha =>
    cases x with
    | there x' =>
      rcases hno with ⟨hα, hr, ha⟩
      exact max_le (by simpa [Expr.headRank, Expr.instSelf, Expr.mapHead, HeadRen.liftSelf,
        HeadRen.install, Sigs.Prefix.toHeadRen] using x'.rank_le_length.trans hη)
        (max_le (ihα hα) (max_le (ihr hr) (iha ha)))
  | quotLift x u v α r β f h a ihα ihr ihβ ihf ihh iha =>
    cases x with
    | there x' =>
      rcases hno with ⟨hα, hr, hβ, hf, hh, ha⟩
      exact max_le (by simpa [Expr.headRank, Expr.instSelf, Expr.mapHead, HeadRen.liftSelf,
        HeadRen.install, Sigs.Prefix.toHeadRen] using x'.rank_le_length.trans hη)
        (max_le (ihα hα) (max_le (ihr hr) (max_le (ihβ hβ) (max_le (ihf hf)
          (max_le (ihh hh) (iha ha))))))
  | quotInd x u α r β f a ihα ihr ihβ ihf iha =>
    cases x with
    | there x' =>
      rcases hno with ⟨hα, hr, hβ, hf, ha⟩
      exact max_le (by simpa [Expr.headRank, Expr.instSelf, Expr.mapHead, HeadRen.liftSelf,
        HeadRen.install, Sigs.Prefix.toHeadRen] using x'.rank_le_length.trans hη)
        (max_le (ihα hα) (max_le (ihr hr) (max_le (ihβ hβ) (max_le (ihf hf) (iha ha)))))
  | app f e ihf ihe =>
    exact max_le (ihf hno.1) (ihe hno.2)
  | lam t e' iht ihe' | forallE t e' iht ihe' =>
    exact max_le (iht hno.1) (ihe' hno.2)
  | letE t e e' iht ihe ihe' =>
    exact max_le (iht hno.1) (max_le (ihe hno.2.1) (ihe' hno.2.2))

theorem headRank_subst_le {m : Nat} (e : Expr ζ ℓ n) (σ : Subst ζ ℓ n m)
    (k : Nat) (he : e.headRank ≤ k) (hσ : ∀ v, (σ v).headRank ≤ k) :
    (e.subst σ).headRank ≤ k := by
  induction e generalizing m with
  | var v => exact hσ v
  | lam t e' iht ihe' | forallE t e' iht ihe' =>
    have hlift : ∀ v, (σ.lift v).headRank ≤ k := by
      intro v
      cases v using Fin.lastCases <;> simp [wk, wkFrom, hσ]
    exact max_le (iht σ (le_trans (le_max_left _ _) he) hσ)
      (ihe' σ.lift (le_trans (le_max_right _ _) he) hlift)
  | letE t e e' iht ihe ihe' =>
    have hlift : ∀ v, (σ.lift v).headRank ≤ k := by
      intro v
      cases v using Fin.lastCases <;> simp [wk, wkFrom, hσ]
    exact max_le (iht σ (le_trans (le_max_left _ _) he) hσ)
      (max_le (ihe σ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) he)) hσ)
        (ihe' σ.lift (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) he)) hlift))
  | sort _ => exact Nat.zero_le _
  | const _ _ => exact he
  | ind _ _ _ _ _ ihp ihi =>
    exact max_le (le_trans (le_max_left _ _) he)
      (max_le (Finset.sup_le fun i _ => ihp i σ
          ((Finset.le_sup (Finset.mem_univ i)).trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) he))) hσ)
        (Finset.sup_le fun i _ => ihi i σ
          ((Finset.le_sup (Finset.mem_univ i)).trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) he))) hσ))
  | ctor _ _ _ _ _ _ _ ihp ihf ihr =>
    exact max_le (le_trans (le_max_left _ _) he)
      (max_le (Finset.sup_le fun i _ => ihp i σ
          ((Finset.le_sup (Finset.mem_univ i)).trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) he))) hσ)
        (max_le (Finset.sup_le fun i _ => ihf i σ
            ((Finset.le_sup (Finset.mem_univ i)).trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) he)))) hσ)
          (Finset.sup_le fun i _ => ihr i σ
            ((Finset.le_sup (Finset.mem_univ i)).trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) he)))) hσ)))
  | recr _ _ _ _ _ _ mins _ _ ihp ihm ihc ihi ihj =>
    have h1 := le_trans (le_max_right _ _) he
    have h2 := le_trans (le_max_right _ _) h1
    have h3 := le_trans (le_max_right _ _) h2
    have h4 := le_trans (le_max_right _ _) h3
    exact max_le (le_trans (le_max_left _ _) he)
      (max_le (Finset.sup_le fun i _ => ihp i σ ((Finset.le_sup (Finset.mem_univ i)).trans (le_trans (le_max_left _ _) h1)) hσ)
        (max_le (Finset.sup_le fun i _ => ihm i σ ((Finset.le_sup (Finset.mem_univ i)).trans (le_trans (le_max_left _ _) h2)) hσ)
          (max_le (Finset.sup_le fun s _ => Finset.sup_le fun c _ => ihc s c σ
              ((Finset.le_sup (Finset.mem_univ c)).trans ((Finset.le_sup (f := fun s => Finset.univ.sup fun c => (mins s c).headRank) (Finset.mem_univ s)).trans (le_trans (le_max_left _ _) h3))) hσ)
            (max_le (Finset.sup_le fun i _ => ihi i σ ((Finset.le_sup (Finset.mem_univ i)).trans (le_trans (le_max_left _ _) h4)) hσ)
              (ihj σ (le_trans (le_max_right _ _) h4) hσ)))))
  | quot _ _ _ _ ihα ihr =>
    exact max_le (le_trans (le_max_left _ _) he)
      (max_le (ihα σ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) he)) hσ)
        (ihr σ (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) he)) hσ))
  | quotMk _ _ _ _ _ ihα ihr iha =>
    have h1 := le_trans (le_max_right _ _) he
    have h2 := le_trans (le_max_right _ _) h1
    exact max_le (le_trans (le_max_left _ _) he)
      (max_le (ihα σ (le_trans (le_max_left _ _) h1) hσ)
        (max_le (ihr σ (le_trans (le_max_left _ _) h2) hσ) (iha σ (le_trans (le_max_right _ _) h2) hσ)))
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    have h1 := le_trans (le_max_right _ _) he
    have h2 := le_trans (le_max_right _ _) h1
    have h3 := le_trans (le_max_right _ _) h2
    have h4 := le_trans (le_max_right _ _) h3
    have h5 := le_trans (le_max_right _ _) h4
    exact max_le (le_trans (le_max_left _ _) he)
      (max_le (ihα σ (le_trans (le_max_left _ _) h1) hσ)
        (max_le (ihr σ (le_trans (le_max_left _ _) h2) hσ)
          (max_le (ihβ σ (le_trans (le_max_left _ _) h3) hσ)
            (max_le (ihf σ (le_trans (le_max_left _ _) h4) hσ)
              (max_le (ihh σ (le_trans (le_max_left _ _) h5) hσ) (iha σ (le_trans (le_max_right _ _) h5) hσ))))))
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    have h1 := le_trans (le_max_right _ _) he
    have h2 := le_trans (le_max_right _ _) h1
    have h3 := le_trans (le_max_right _ _) h2
    have h4 := le_trans (le_max_right _ _) h3
    exact max_le (le_trans (le_max_left _ _) he)
      (max_le (ihα σ (le_trans (le_max_left _ _) h1) hσ)
        (max_le (ihr σ (le_trans (le_max_left _ _) h2) hσ)
          (max_le (ihβ σ (le_trans (le_max_left _ _) h3) hσ)
            (max_le (ihf σ (le_trans (le_max_left _ _) h4) hσ) (iha σ (le_trans (le_max_right _ _) h4) hσ)))))
  | app _ _ ih₁ ih₂ =>
    exact max_le (ih₁ σ (le_trans (le_max_left _ _) he) hσ) (ih₂ σ (le_trans (le_max_right _ _) he) hσ)

def sizeWith {n : Nat} (w : Var n → Nat) : Expr ζ ℓ n → Nat
  | .var v => w v
  | .sort _ => 1
  | .const _ _ => 1
  | .ind _ _ _ ps is =>
    (Finset.univ.sum fun i => (ps i).sizeWith w) + (Finset.univ.sum fun i => (is i).sizeWith w) + 1
  | .ctor _ _ _ _ ps fds recFds =>
    (Finset.univ.sum fun i => (ps i).sizeWith w) + (Finset.univ.sum fun i => (fds i).sizeWith w) +
      (Finset.univ.sum fun i => (recFds i).sizeWith w) + 1
  | .recr _ _ _ _ ps ms mins is maj =>
    (Finset.univ.sum fun i => (ps i).sizeWith w) + (Finset.univ.sum fun i => (ms i).sizeWith w) +
      (Finset.univ.sum fun s => Finset.univ.sum fun c => (mins s c).sizeWith w) +
      (Finset.univ.sum fun i => (is i).sizeWith w) + maj.sizeWith w + 1
  | .quot _ _ α r => α.sizeWith w + r.sizeWith w + 1
  | .quotMk _ _ α r a => α.sizeWith w + r.sizeWith w + a.sizeWith w + 1
  | .quotLift _ _ _ α r β f h a =>
    α.sizeWith w + r.sizeWith w + β.sizeWith w + f.sizeWith w + h.sizeWith w + a.sizeWith w + 1
  | .quotInd _ _ α r β f a => α.sizeWith w + r.sizeWith w + β.sizeWith w + f.sizeWith w + a.sizeWith w + 1
  | .app f e => f.sizeWith w + e.sizeWith w + 1
  | .lam t e' => t.sizeWith w + e'.sizeWith (Fin.snoc w 1) + 1
  | .forallE t t' => t.sizeWith w + t'.sizeWith (Fin.snoc w 1) + 1
  | .letE t e e' => t.sizeWith w + e.sizeWith w + e'.sizeWith (Fin.snoc w (e.sizeWith w)) + 1

@[simp] theorem sizeWith_var (w : Var n → Nat) (v : Var n) :
    (Expr.var v : Expr ζ ℓ n).sizeWith w = w v := rfl
@[simp] theorem sizeWith_sort (w : Var n → Nat) (u : Level ℓ) :
    (Expr.sort u : Expr ζ ℓ n).sizeWith w = 1 := rfl
@[simp] theorem sizeWith_const {kind : ConstKind} {nlevels : Nat} (w : Var n → Nat)
    (η : Head ζ (.const kind nlevels)) (ls : Fin nlevels → Level ℓ) :
    (Expr.const η ls : Expr ζ ℓ n).sizeWith w = 1 := rfl
@[simp] theorem sizeWith_ind {ι : IndSig} (w : Var n → Nat) (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) :
    (Expr.ind η s ls ps is).sizeWith w =
      (Finset.univ.sum fun i => (ps i).sizeWith w) + (Finset.univ.sum fun i => (is i).sizeWith w) + 1 := rfl
@[simp] theorem sizeWith_ctor {ι : IndSig} (w : Var n → Nat) (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n) :
    (Expr.ctor η s c ls ps fds recFds).sizeWith w =
      (Finset.univ.sum fun i => (ps i).sizeWith w) + (Finset.univ.sum fun i => (fds i).sizeWith w) +
        (Finset.univ.sum fun i => (recFds i).sizeWith w) + 1 := rfl
@[simp] theorem sizeWith_recr {ι : IndSig} (w : Var n → Nat) (η : Head ζ (.inductive ι))
    (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ) (u : Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ms : ι.SortIdx → Expr ζ ℓ n) (mins : (s : ι.SortIdx) → Fin (ι.allNctors s) → Expr ζ ℓ n)
    (is : Fin (ι.allNindices s) → Expr ζ ℓ n) (maj : Expr ζ ℓ n) :
    (Expr.recr η s ls u ps ms mins is maj).sizeWith w =
      (Finset.univ.sum fun i => (ps i).sizeWith w) + (Finset.univ.sum fun i => (ms i).sizeWith w) +
        (Finset.univ.sum fun s => Finset.univ.sum fun c => (mins s c).sizeWith w) +
        (Finset.univ.sum fun i => (is i).sizeWith w) + maj.sizeWith w + 1 := rfl
@[simp] theorem sizeWith_quot (w : Var n → Nat) {qr : QuotRule} (η : Head ζ (.quot qr)) (l : Level ℓ) (α r : Expr ζ ℓ n) :
    (Expr.quot η l α r).sizeWith w = α.sizeWith w + r.sizeWith w + 1 := rfl
@[simp] theorem sizeWith_quotMk (w : Var n → Nat) {qr : QuotRule} (η : Head ζ (.quot qr)) (l : Level ℓ) (α r a : Expr ζ ℓ n) :
    (Expr.quotMk η l α r a).sizeWith w = α.sizeWith w + r.sizeWith w + a.sizeWith w + 1 := rfl
@[simp] theorem sizeWith_quotLift (w : Var n → Nat) {qr : QuotRule} (η : Head ζ (.quot qr)) (l₁ l₂ : Level ℓ)
    (α r β f h a : Expr ζ ℓ n) :
    (Expr.quotLift η l₁ l₂ α r β f h a).sizeWith w =
      α.sizeWith w + r.sizeWith w + β.sizeWith w + f.sizeWith w + h.sizeWith w + a.sizeWith w + 1 := rfl
@[simp] theorem sizeWith_quotInd (w : Var n → Nat) {qr : QuotRule} (η : Head ζ (.quot qr)) (l : Level ℓ)
    (α r β f a : Expr ζ ℓ n) :
    (Expr.quotInd η l α r β f a).sizeWith w =
      α.sizeWith w + r.sizeWith w + β.sizeWith w + f.sizeWith w + a.sizeWith w + 1 := rfl
@[simp] theorem sizeWith_app (w : Var n → Nat) (f e : Expr ζ ℓ n) :
    (Expr.app f e).sizeWith w = f.sizeWith w + e.sizeWith w + 1 := rfl
@[simp] theorem sizeWith_lam (w : Var n → Nat) (t : Expr ζ ℓ n) (e' : Expr ζ ℓ (n + 1)) :
    (Expr.lam t e').sizeWith w = t.sizeWith w + e'.sizeWith (Fin.snoc w 1) + 1 := rfl
@[simp] theorem sizeWith_forallE (w : Var n → Nat) (t : Expr ζ ℓ n) (t' : Expr ζ ℓ (n + 1)) :
    (Expr.forallE t t').sizeWith w = t.sizeWith w + t'.sizeWith (Fin.snoc w 1) + 1 := rfl
@[simp] theorem sizeWith_letE (w : Var n → Nat) (t e : Expr ζ ℓ n) (e' : Expr ζ ℓ (n + 1)) :
    (Expr.letE t e e').sizeWith w = t.sizeWith w + e.sizeWith w + e'.sizeWith (Fin.snoc w (e.sizeWith w)) + 1 := rfl

def size (e : Expr ζ ℓ n) : Nat := e.sizeWith fun _ => 1

@[simp] theorem sizeWith_rename {m : Nat} (e : Expr ζ ℓ n) (ρ : Ren n m)
    (w : Var m → Nat) :
    (e.rename ρ).sizeWith w = e.sizeWith (w ∘ ρ) := by
  induction e generalizing m with
  | lam t e' iht ihe' =>
    simp only [rename.lam, sizeWith_lam, iht, ihe']
    congr 1
    congr 1
    apply congrArg fun w => e'.sizeWith w
    funext v
    cases v using Fin.lastCases <;> simp
  | forallE t e' iht ihe' =>
    simp only [rename.forallE, sizeWith_forallE, iht, ihe']
    congr 1
    congr 1
    apply congrArg fun w => e'.sizeWith w
    funext v
    cases v using Fin.lastCases <;> simp
  | letE t e e' iht ihe ihe' =>
    simp only [rename.letE, sizeWith_letE, iht, ihe, ihe']
    congr 1
    congr 1
    apply congrArg fun w => e'.sizeWith w
    funext v
    cases v using Fin.lastCases <;> simp
  | _ => simp [*]

@[simp] theorem sizeWith_subst {m : Nat} (e : Expr ζ ℓ n) (σ : Subst ζ ℓ n m)
    (w : Var m → Nat) :
    (e.subst σ).sizeWith w = e.sizeWith fun v => (σ v).sizeWith w := by
  induction e generalizing m with
  | lam t e' iht ihe' =>
    simp only [subst_lam, sizeWith_lam, iht, ihe']
    congr 1
    congr 1
    apply congrArg fun w => e'.sizeWith w
    funext v
    cases v using Fin.lastCases <;> simp [wk, wkFrom, Function.comp_def]
  | forallE t e' iht ihe' =>
    simp only [subst_forallE, sizeWith_forallE, iht, ihe']
    congr 1
    congr 1
    apply congrArg fun w => e'.sizeWith w
    funext v
    cases v using Fin.lastCases <;> simp [wk, wkFrom, Function.comp_def]
  | letE t e e' iht ihe ihe' =>
    simp only [subst_letE, sizeWith_letE, iht, ihe, ihe']
    congr 1
    congr 1
    apply congrArg fun w => e'.sizeWith w
    funext v
    cases v using Fin.lastCases <;> simp [wk, wkFrom, Function.comp_def]
  | _ => simp [*]

def measure (e : Expr ζ ℓ n) : Nat × Nat := (e.headRank, e.size)

theorem measure_lt {m : Nat} {e₁ : Expr ζ ℓ m} {e₂ : Expr ζ ℓ n}
    (hrank : e₁.headRank ≤ e₂.headRank) (hsize : e₁.size < e₂.size) :
    Prod.Lex (· < ·) (· < ·) e₁.measure e₂.measure :=
  show Prod.Lex _ _ (_, _) (_, _) from
    hrank.lt_or_eq.elim (.left _ _) fun h => h ▸ .right _ hsize

theorem measure_inst (t e : Expr ζ ℓ n) (e' : Expr ζ ℓ (n + 1)) :
    Prod.Lex (· < ·) (· < ·) (e'.inst e).measure (Expr.letE t e e').measure := by
  refine measure_lt (headRank_subst_le _ _ _ (by simp!) fun v => ?_) ?_
  · cases v using Fin.lastCases <;> simp! [Subst.id]
  · simp only [size, inst, sizeWith_subst]
    have hw : (fun v => (Subst.id.extend e v).sizeWith fun _ => 1) =
        Fin.snoc (fun _ => 1) (e.sizeWith fun _ => 1) := by
      funext v
      cases v using Fin.lastCases <;> simp! [Subst.id]
    rw [hw]
    exact Nat.lt_succ_of_le (Nat.le_add_left _ _)

theorem measure_lt_of_mem {m k : Nat} {e : Expr ζ ℓ n} (g : Fin k → Expr ζ ℓ m) (i : Fin k)
    (hrank : Finset.univ.sup (fun j => (g j).headRank) ≤ e.headRank)
    (hsize : Finset.univ.sum (fun j => (g j).size) < e.size) :
    Prod.Lex (· < ·) (· < ·) (g i).measure e.measure :=
  measure_lt ((Finset.le_sup (Finset.mem_univ i)).trans hrank)
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans_lt hsize)

theorem measure_lt_of_mem_fintype {α : Type} [Fintype α] {m : Nat} {e : Expr ζ ℓ n}
    (g : α → Expr ζ ℓ m) (i : α)
    (hrank : Finset.univ.sup (fun j => (g j).headRank) ≤ e.headRank)
    (hsize : Finset.univ.sum (fun j => (g j).size) < e.size) :
    Prod.Lex (· < ·) (· < ·) (g i).measure e.measure :=
  measure_lt ((Finset.le_sup (Finset.mem_univ i)).trans hrank)
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans_lt hsize)

theorem measure_ctorField {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n)
    (i : Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)) :
    Prod.Lex (· < ·) (· < ·) (Fin.append fds recFds i).measure
      (ctor η s c ls ps fds recFds).measure := by
  cases i using Fin.addCases with
  | left f =>
    rw [Fin.append_left]
    exact measure_lt_of_mem fds f (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
      (by simp only [size, sizeWith_ctor]; omega)
  | right f =>
    rw [Fin.append_right]
    exact measure_lt_of_mem recFds f (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
      (by simp only [size, sizeWith_ctor]; omega)

section

variable {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
  (sAll : ι.SortIdx)
  (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
  (ms : ι.SortIdx → Expr ζ ℓ n)
  (mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n)
  (is : Fin (ι.nindices s) → Expr ζ ℓ n)
  (isAll : Fin (ι.allNindices sAll) → Expr ζ ℓ n) (maj : Expr ζ ℓ n)

theorem measure_ind_param (i : Fin ι.nparams) :
    Prod.Lex (· < ·) (· < ·) (ps i).measure (ind η s ls ps is).measure :=
  measure_lt_of_mem ps i (le_max_of_le_right (le_max_left _ _)) (by simp only [size, sizeWith_ind]; omega)

theorem measure_recr_param (i : Fin ι.nparams) :
    Prod.Lex (· < ·) (· < ·) (ps i).measure (recr η sAll ls l ps ms mins isAll maj).measure :=
  measure_lt_of_mem ps i (le_max_of_le_right (le_max_left _ _)) (by simp only [size, sizeWith_recr]; omega)

theorem measure_recr_motive (i : ι.SortIdx) :
    Prod.Lex (· < ·) (· < ·) (ms i).measure (recr η sAll ls l ps ms mins isAll maj).measure :=
  measure_lt_of_mem_fintype ms i (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (by simp only [size, sizeWith_recr]; omega)

theorem measure_recr_case (s₁ : ι.SortIdx) (c : Fin (ι.allNctors s₁)) :
    Prod.Lex (· < ·) (· < ·) (mins s₁ c).measure
      (recr η sAll ls l ps ms mins isAll maj).measure :=
  measure_lt_of_mem (mins s₁) c
    ((Finset.le_sup (f := fun s₂ => Finset.univ.sup fun c => (mins s₂ c).headRank)
      (Finset.mem_univ s₁)).trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_left _ _)))))
    ((Finset.single_le_sum (f := fun s₂ => Finset.univ.sum fun c => (mins s₂ c).size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ s₁)).trans_lt (by simp only [size, sizeWith_recr]; omega))

theorem measure_recr_index (i : Fin (ι.allNindices sAll)) :
    Prod.Lex (· < ·) (· < ·) (isAll i).measure (recr η sAll ls l ps ms mins isAll maj).measure :=
  measure_lt_of_mem isAll i (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
    (le_max_of_le_right (le_max_left _ _))))) (by simp only [size, sizeWith_recr]; omega)

theorem measure_recr_major :
    Prod.Lex (· < ·) (· < ·) maj.measure (recr η sAll ls l ps ms mins isAll maj).measure := by
  refine measure_lt (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
    (le_max_right _ _))))) ?_
  simp only [size, sizeWith_recr]
  omega

end

end Expr

def Ctx.headRank {a b : Nat} : Ctx ζ ℓ a b → Nat
  | .nil => 0
  | .snoc Γ t => max Γ.headRank t.headRank

namespace Ctx

variable {a b : Nat}

theorem headRank_le_length (Γ : Ctx ζ ℓ a b) : Γ.headRank ≤ 2 * ζ.length := by
  induction Γ with
  | nil => exact Nat.zero_le _
  | snoc Γ t ih => exact max_le ih t.headRank_le_length

@[simp] theorem headRank_castEnd {b₁ b₂ : Nat} (h : b₁ = b₂) (Γ : Ctx ζ ℓ a b₁) :
    Ctx.headRank (Γ.castEnd h) = Γ.headRank := by
  subst h; rfl

@[simp] theorem headRank_map (pre : ζ₁ ⟶ ζ₂) (Γ : Ctx ζ₁ ℓ a b) :
    (Γ.map pre).headRank = Γ.headRank := by
  induction Γ with
  | nil => rfl
  | snoc Γ t ih => exact congrArg₂ max ih (Expr.headRank_map pre t)

@[simp] theorem headRank_instL (ls : Param ℓ → Level ℓ₁) (Γ : Ctx ζ ℓ a b) :
    Γ{ls}.headRank = Γ.headRank := by
  induction Γ with
  | nil => rfl
  | snoc Γ t ih => exact congrArg₂ max ih (Expr.headRank_instL ls t)

@[simp] theorem headRank_pi (Δ : Ctx ζ ℓ a b) (e : Expr ζ ℓ b) :
    (Δ.pi e).headRank = max Δ.headRank e.headRank := by
  induction Δ with
  | nil => simp!
  | snoc Δ t ih =>
    change (Ctx.pi (.forallE t e) Δ).headRank = _
    rw [ih]
    simp!

@[simp] theorem headRank_lam (Δ : Ctx ζ ℓ a b) (e : Expr ζ ℓ b) :
    (Δ.lam e).headRank = max Δ.headRank e.headRank := by
  induction Δ with
  | nil => simp!
  | snoc Δ t ih =>
    change (Ctx.lam (.lam t e) Δ).headRank = _
    rw [ih]
    simp!

theorem headRank_instSelf_liftSelf_le {ζ₀ : Sigs} {ι : IndSig}
    (pre : ζ₀ ⟶ ζ) (η : Head ζ (.inductive ι))
    (hη : 2 * ζ₀.length ≤ η.rank - 1)
    (Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ a b)
    (hno : Δ.Forall fun _ t => t.NoSelfCtorRecr) :
    ((Δ.mapHead (pre.toHeadRen.liftSelf (.inductive ι))).instSelf η).headRank ≤ η.rank - 1 := by
  induction Δ with
  | nil => exact Nat.zero_le _
  | snoc Δ t ih =>
    cases hno with
    | snoc hΔ ht =>
      exact max_le (ih hΔ) (Expr.headRank_instSelf_liftSelf_le pre η hη t ht)

end Ctx

variable {ι : IndSig} {s : Fin ι.nsorts} {nfields : Nat}
  {csig : CtorSig ι.nsorts ι.nnested}

def Field.headRank (fd : Field ζ ι nfields) : Nat :=
  fd.type.headRank

/-- Primary head rank of a recursive field measures only its predecessor-scoped `tele`
(excluding `indices`, which live in `ζ.snoc (.inductive ι)` and are bounded separately by
`Env.get_block_recField_indices_headRank_le`). -/
def RecField.headRank {arity : Nat} {target : ι.SortIdx}
    (fd : RecField ζ ι nfields arity target) : Nat :=
  fd.tele.headRank

theorem RecField.tele_headRank_le {arity : Nat} {target : ι.SortIdx}
    (fd : RecField ζ ι nfields arity target) :
    fd.tele.headRank ≤ fd.headRank :=
  le_rfl

def Ctor.headRank (ctor : Ctor ζ ι s csig) : Nat :=
  max (Finset.univ.sup fun f => (ctor.ordinary f).headRank)
    (max (Finset.univ.sup fun f => (ctor.recursive f).headRank)
      (Finset.univ.sup fun i => (ctor.targetIndices i).headRank))

def Inductive.headRank (I : Inductive ζ ι) : Nat :=
  max I.params.headRank
    (max (Finset.univ.sup fun s => (I.indices s).headRank)
      (Finset.univ.sup fun s => Finset.univ.sup fun c => (I.ctors s c).headRank))

theorem Inductive.headRank_ctors_le (I : Inductive ζ ι) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) :
    (I.ctors s c).headRank ≤ I.headRank :=
  have hinner (g : Fin (ι.nctors s) → Nat) : g c ≤ Finset.univ.sup g :=
    Finset.le_sup (Finset.mem_univ c)
  have houter (g : Fin ι.nsorts → Nat) : g s ≤ Finset.univ.sup g :=
    Finset.le_sup (Finset.mem_univ s)
  le_trans (hinner fun c => (I.ctors s c).headRank)
    (le_trans (houter fun s => Finset.univ.sup fun c => (I.ctors s c).headRank)
      (le_trans (le_max_right _ _) (le_max_right _ _)))

theorem Field.headRank_le_length (fd : Field ζ ι nfields) :
    fd.headRank ≤ 2 * ζ.length :=
  fd.type.headRank_le_length

theorem RecField.headRank_le_length {arity : Nat} {target : ι.SortIdx}
    (fd : RecField ζ ι nfields arity target) :
    fd.headRank ≤ 2 * ζ.length :=
  fd.tele.headRank_le_length

theorem Ctor.headRank_le_length (ctor : Ctor ζ ι s csig) : ctor.headRank ≤ 2 * ζ.length :=
  max_le (Finset.sup_le fun f _ => (ctor.ordinary f).headRank_le_length)
    (max_le (Finset.sup_le fun f _ => (ctor.recursive f).headRank_le_length)
      (Finset.sup_le fun i _ => (ctor.targetIndices i).headRank_le_length))

theorem Ctor.headRank_ordinaryTeleAux_le (ctor : Ctor ζ ι s csig) (count : Nat)
    (hcount : count ≤ csig.nfields) :
    Ctx.headRank (ctor.ordinaryTeleAux count hcount) ≤ ctor.headRank := by
  induction count with
  | zero => exact Nat.zero_le _
  | succ count ih =>
    exact max_le (ih (by omega))
      ((Finset.le_sup (f := fun f => (ctor.ordinary f).headRank)
        (Finset.mem_univ ⟨count, by omega⟩)).trans (le_max_left _ _))

theorem Inductive.headRank_le_length (I : Inductive ζ ι) : I.headRank ≤ 2 * ζ.length :=
  max_le I.params.headRank_le_length
    (max_le (Finset.sup_le fun s _ => (I.indices s).headRank_le_length)
      (Finset.sup_le fun s _ => Finset.sup_le fun c _ => (I.ctors s c).headRank_le_length))

@[simp] theorem Field.headRank_map (pre : ζ₁ ⟶ ζ₂)
    (fd : Field ζ₁ ι nfields) : (fd.map pre).headRank = fd.headRank :=
  Expr.headRank_map pre fd.type

@[simp] theorem RecField.headRank_map {arity : Nat} {target : ι.SortIdx}
    (pre : ζ₁ ⟶ ζ₂) (fd : RecField ζ₁ ι nfields arity target) :
    (fd.map pre).headRank = fd.headRank :=
  Ctx.headRank_map pre fd.tele

@[simp] theorem Ctor.headRank_map (pre : ζ₁ ⟶ ζ₂) (ctor : Ctor ζ₁ ι s csig) :
    (ctor.map pre).headRank = ctor.headRank :=
  congrArg₂ max (Finset.sup_congr rfl fun f _ => Field.headRank_map pre (ctor.ordinary f))
    (congrArg₂ max (Finset.sup_congr rfl fun f _ => RecField.headRank_map pre (ctor.recursive f))
      (Finset.sup_congr rfl fun i _ => Expr.headRank_map pre (ctor.targetIndices i)))

@[simp] theorem Inductive.headRank_map (pre : ζ₁ ⟶ ζ₂) (I : Inductive ζ₁ ι) :
    (I.map pre).headRank = I.headRank :=
  congrArg₂ max (Ctx.headRank_map pre I.params)
    (congrArg₂ max (Finset.sup_congr rfl fun s _ => Ctx.headRank_map pre (I.indices s))
      (Finset.sup_congr rfl fun s _ =>
        Finset.sup_congr rfl fun c _ => Ctor.headRank_map pre (I.ctors s c)))

theorem Env.get_block_headRank_lt (E : Env ζ) (η : Head ζ (.inductive ι)) :
    (E.get η).block.headRank < η.rank - 1 := by
  induction E with
  | nil => cases η
  | @snoc ζ _ E entry ih =>
    cases η with
    | here =>
      cases entry with
      | «inductive» I =>
        change (I.map _).headRank < 2 * ζ.length + 1
        rw [Inductive.headRank_map]
        exact Nat.lt_succ_of_le I.headRank_le_length
    | there η =>
      simpa! [Env.get] using ih η

theorem Env.get_block_recField_indices_headRank_le (E : Env ζ) (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields)
    (i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget f))) :
    ((((E.get η).block.ctors s c).recursive f).indices i |>.instSelf η).headRank ≤ η.rank - 1 := by
  induction E with
  | nil => cases η
  | @snoc ζ _ E entry ih =>
    cases η with
    | here =>
      cases entry with
      | «inductive» I =>
        change (((((I.ctors s c).recursive f).indices i).mapHead
          ((Sigs.Prefix.step .refl).toHeadRen.liftSelf (.inductive ι))).instSelf .here).headRank ≤ _
        exact Expr.headRank_instSelf_liftSelf_le (.step .refl) .here (by simp [Head.rank])
          _ (((I.ctors s c).recursive f).indices_noSelf i)
    | there η =>
      specialize ih η
      rw [Env.get]
      generalize E.get η = ent at ih ⊢
      cases ent with
      | «inductive» I =>
        change (((((I.ctors s c).recursive f).indices i).mapHead
          ((Sigs.Prefix.step .refl).toHeadRen.liftSelf (.inductive ι))).instSelf
          (η.map (.step .refl))).headRank ≤ _
        rw [← Expr.map_instSelf, Expr.headRank_map]
        exact ih

theorem Env.get_block_auxHead_rank_lt (E : Env ζ) (η : Head ζ (.inductive ι))
    (a : Fin ι.nnested) :
    ((E.get η).block.auxSorts a).head.rank < η.rank - 1 := by
  induction E with
  | nil => cases η
  | @snoc ζ _ E entry ih =>
    cases η with
    | here =>
      cases entry with
      | «inductive» I =>
        change ((I.auxSorts a).head.map (.step .refl)).rank < 2 * ζ.length + 1
        rw [Head.rank_map]
        exact Nat.lt_succ_of_le (I.auxSorts a).head.rank_le_length
    | there η =>
      specialize ih η
      rw [Env.get]
      generalize E.get η = ent at ih ⊢
      cases ent with
      | «inductive» I =>
        change (((I.auxSorts a).head).map (.step .refl)).rank < _
        rw [Head.rank_map]
        exact ih

theorem Env.get_block_auxParams_headRank_le (E : Env ζ) (η : Head ζ (.inductive ι))
    (a : Fin ι.nnested) (q : Fin ((E.get η).block.auxSorts a).containerSig.nparams) :
    ((((E.get η).block.auxSorts a).params q).instSelf η).headRank ≤ η.rank - 1 := by
  induction E with
  | nil => cases η
  | @snoc ζ _ E entry ih =>
    cases η with
    | here =>
      cases entry with
      | «inductive» I =>
        change ((((I.auxSorts a).params q).mapHead
          ((Sigs.Prefix.step .refl).toHeadRen.liftSelf (.inductive ι))).instSelf .here).headRank ≤ _
        exact Expr.headRank_instSelf_liftSelf_le (.step .refl) .here (by simp [Head.rank])
          _ ((I.auxSorts a).params_noSelf q)
    | there η =>
      specialize ih η
      revert q
      rw [Env.get]
      generalize E.get η = ent at ih ⊢
      cases ent with
      | «inductive» I =>
        intro q
        change ((((I.auxSorts a).params q).mapHead
          ((Sigs.Prefix.step .refl).toHeadRen.liftSelf (.inductive ι))).instSelf
          (η.map (.step .refl))).headRank ≤ _
        rw [← Expr.map_instSelf, Expr.headRank_map]
        exact ih q

theorem Env.get_block_auxIhTele_headRank_le (E : Env ζ) (η : Head ζ (.inductive ι))
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) (f : Fin (ι.auxCtors a c).nIhs) :
    (((((E.get η).block.auxSorts a).ctors c).ihTele f).instSelf η).headRank ≤ η.rank - 1 := by
  induction E with
  | nil => cases η
  | @snoc ζ _ E entry ih =>
    cases η with
    | here =>
      cases entry with
      | «inductive» I =>
        change (((((I.auxSorts a).ctors c).ihTele f).mapHead
          ((Sigs.Prefix.step .refl).toHeadRen.liftSelf (.inductive ι))).instSelf .here).headRank ≤ _
        exact Ctx.headRank_instSelf_liftSelf_le (.step .refl) .here (by simp [Head.rank])
          _ (((I.auxSorts a).ctors c).ihTele_noSelf f)
    | there η =>
      specialize ih η
      rw [Env.get]
      generalize E.get η = ent at ih ⊢
      cases ent with
      | «inductive» I =>
        change (((((I.auxSorts a).ctors c).ihTele f).mapHead
          ((Sigs.Prefix.step .refl).toHeadRen.liftSelf (.inductive ι))).instSelf
          (η.map (.step .refl))).headRank ≤ _
        rw [← Ctx.map_instSelf, Ctx.headRank_map]
        exact ih

theorem Env.get_block_auxIhIndices_headRank_le (E : Env ζ) (η : Head ζ (.inductive ι))
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) (f : Fin (ι.auxCtors a c).nIhs)
    (i : Fin (ι.allNindices ((ι.auxCtors a c).ihTarget f))) :
    (((((E.get η).block.auxSorts a).ctors c).ihIndices f i).instSelf η).headRank ≤ η.rank - 1 := by
  induction E with
  | nil => cases η
  | @snoc ζ _ E entry ih =>
    cases η with
    | here =>
      cases entry with
      | «inductive» I =>
        change (((((I.auxSorts a).ctors c).ihIndices f i).mapHead
          ((Sigs.Prefix.step .refl).toHeadRen.liftSelf (.inductive ι))).instSelf .here).headRank ≤ _
        exact Expr.headRank_instSelf_liftSelf_le (.step .refl) .here (by simp [Head.rank])
          _ (((I.auxSorts a).ctors c).ihIndices_noSelf f i)
    | there η =>
      specialize ih η
      rw [Env.get]
      generalize E.get η = ent at ih ⊢
      cases ent with
      | «inductive» I =>
        change (((((I.auxSorts a).ctors c).ihIndices f i).mapHead
          ((Sigs.Prefix.step .refl).toHeadRen.liftSelf (.inductive ι))).instSelf
          (η.map (.step .refl))).headRank ≤ _
        rw [← Expr.map_instSelf, Expr.headRank_map]
        exact ih

theorem Env.get_defValue_headRank_lt {nlevels : Nat} (E : Env ζ)
    (η : Head ζ (.const .def nlevels)) : (E.get η).defValue.headRank < η.rank := by
  induction E with
  | nil => cases η
  | @snoc ζ _ E entry ih =>
    cases η with
    | here =>
      cases entry with
      | «def» t e =>
        change (e.map _).headRank < 2 * ζ.length + 2
        rw [Expr.headRank_map]
        exact lt_of_le_of_lt e.headRank_le_length (by omega)
    | there η =>
      simpa! [Env.get, dsimp% (Entry.defValueNatTrans _).naturality_apply] using ih η

theorem Expr.measure_const_def {nlevels : Nat} {E : Env ζ} (η : Head ζ (.const .def nlevels))
    (ls : Fin nlevels → Level ℓ) :
    Prod.Lex (· < ·) (· < ·) ((E.get η).defValue{ls}.wkClosed (n := n)).measure
      (Expr.const η ls : Expr ζ ℓ n).measure :=
  .left _ _ (by simpa! using E.get_defValue_headRank_lt η)

section RecursorRank

variable {m r : Nat}

theorem Expr.headRank_apps_le {e : Expr ζ ℓ n} {k : Nat} {args : Fin k → Expr ζ ℓ n}
    (he : e.headRank ≤ r) (hargs : ∀ i, (args i).headRank ≤ r) : (e.apps args).headRank ≤ r := by
  induction k with
  | zero => simpa using he
  | succ k ih =>
    rw [Expr.apps_last]
    exact max_le (ih fun i => hargs i.castSucc) (hargs (Fin.last k))

theorem Expr.headRank_ind_le {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} (hη : η.rank - 1 ≤ r)
    (hps : ∀ i, (ps i).headRank ≤ r) (his : ∀ i, (is i).headRank ≤ r) :
    (Expr.ind η s ls ps is).headRank ≤ r :=
  max_le hη (max_le (Finset.sup_le fun i _ => hps i) (Finset.sup_le fun i _ => his i))

theorem Expr.headRank_ctor_le {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n} {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    (hη : η.rank - 1 ≤ r) (hps : ∀ i, (ps i).headRank ≤ r) (hfds : ∀ i, (fds i).headRank ≤ r)
    (hrecFds : ∀ i, (recFds i).headRank ≤ r) :
    (Expr.ctor η s c ls ps fds recFds).headRank ≤ r :=
  max_le hη (max_le (Finset.sup_le fun i _ => hps i)
    (max_le (Finset.sup_le fun i _ => hfds i) (Finset.sup_le fun i _ => hrecFds i)))

theorem Expr.headRank_motiveResult_le {k : Nat} {e maj : Expr ζ ℓ n} {is : Fin k → Expr ζ ℓ n}
    (he : e.headRank ≤ r) (his : ∀ i, (is i).headRank ≤ r) (hmaj : maj.headRank ≤ r) :
    (Inductive.motiveResult e is maj).headRank ≤ r :=
  max_le (Expr.headRank_apps_le he his) hmaj

theorem Expr.headRank_var_le (v : Var n) : (Expr.var v : Expr ζ ℓ n).headRank ≤ r :=
  Nat.zero_le _

theorem Head.lt_rank_of_le {sig : Sig} {η : Head ζ sig} (h : r ≤ η.rank - 1) : r < η.rank :=
  lt_of_le_of_lt h (Nat.sub_lt η.rank_pos Nat.one_pos)

theorem Fin.headRank_append_le {a b : Nat} {σ₁ : Fin a → Expr ζ ℓ n} {σ₂ : Fin b → Expr ζ ℓ n}
    (h₁ : ∀ i, (σ₁ i).headRank ≤ r) (h₂ : ∀ j, (σ₂ j).headRank ≤ r) (v : Fin (a + b)) :
    (Fin.append σ₁ σ₂ v).headRank ≤ r := by
  cases v using Fin.addCases with
  | left i => simpa using h₁ i
  | right j => simpa using h₂ j

theorem Subst.headRank_liftN_le {σ : Subst ζ ℓ n m} (hσ : ∀ v, (σ v).headRank ≤ r) (k : Nat)
    (v : Fin (n + k)) : (σ.liftN k v).headRank ≤ r := by
  induction k with
  | zero => exact hσ v
  | succ k ih =>
    cases v using Fin.lastCases with
    | last => simp!
    | cast v => simpa! [Expr.wk, Expr.wkFrom] using ih v

theorem Ctx.headRank_append_le {a b c : Nat} {Γ : Ctx ζ ℓ a b} {Δ : Ctx ζ ℓ b c}
    (hΓ : Γ.headRank ≤ r) (hΔ : Δ.headRank ≤ r) : Ctx.headRank (Γ ++ Δ) ≤ r := by
  induction Δ with
  | nil => exact hΓ
  | snoc Δ t ih => exact max_le (ih (le_trans (le_max_left _ _) hΔ)) (le_trans (le_max_right _ _) hΔ)

theorem Ctx.headRank_ofTypes_le {k : Nat} {types : Fin k → Expr ζ ℓ n}
    (h : ∀ i, (types i).headRank ≤ r) : (Ctx.ofTypes types).headRank ≤ r := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact max_le (ih fun i => h i.castSucc) (by simpa using h (Fin.last k))

theorem Ctx.headRank_substN_le (σ : Subst ζ ℓ n m) {k : Nat} {Θ : Ctx ζ ℓ n (n + k)}
    (hΘ : Θ.headRank ≤ r) (hσ : ∀ v, (σ v).headRank ≤ r) : (Ctx.substN σ k Θ).headRank ≤ r := by
  induction Θ using Tele.addInduction with
  | nil => exact Nat.zero_le _
  | snoc k Θ t ih =>
    exact max_le (ih (le_trans (le_max_left _ _) hΘ))
      (Expr.headRank_subst_le t _ r (le_trans (le_max_right _ _) hΘ) (Subst.headRank_liftN_le hσ k))

theorem Inductive.headRank_params_le (I : Inductive ζ ι) : I.params.headRank ≤ I.headRank :=
  le_max_left _ _

theorem Inductive.headRank_indices_le (I : Inductive ζ ι) (s : Fin ι.nsorts) :
    (I.indices s).headRank ≤ I.headRank :=
  (Finset.le_sup (f := fun s => (I.indices s).headRank) (Finset.mem_univ s)).trans
    ((le_max_left _ _).trans (le_max_right _ _))

theorem Ctor.headRank_recursive_le (ctor : Ctor ζ ι s csig) (f : Fin csig.nrecFields) :
    (ctor.recursive f).headRank ≤ ctor.headRank :=
  (Finset.le_sup (f := fun f => (ctor.recursive f).headRank) (Finset.mem_univ f)).trans
    ((le_max_left _ _).trans (le_max_right _ _))

theorem Ctor.headRank_targetIndices_le (ctor : Ctor ζ ι s csig) (i : Fin (ι.nindices s)) :
    (ctor.targetIndices i).headRank ≤ ctor.headRank :=
  (Finset.le_sup (f := fun i => (ctor.targetIndices i).headRank) (Finset.mem_univ i)).trans
    ((le_max_right _ _).trans (le_max_right _ _))

theorem Inductive.headRank_recursive_le (I : Inductive ζ ι) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields) :
    ((I.ctors s c).recursive f).headRank ≤ I.headRank :=
  ((I.ctors s c).headRank_recursive_le f).trans (I.headRank_ctors_le s c)

/-! ### Independent-Ceiling Rank Bounds (Lemma 3.5(3)) -/

section Ceiling

variable {E : Env ζ} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : ι.SortIdx → Expr ζ ℓ n}

theorem Env.headRank_auxParams_le (hη : η.rank - 1 ≤ r) (hps : ∀ p, (ps p).headRank ≤ r)
    (a : Fin ι.nnested) (q : Fin ((E.get η).block.auxSorts a).containerSig.nparams) :
    ((E.get η).block.auxParams η a ls ps q).headRank ≤ r :=
  Expr.headRank_subst_le _ ps r
    (by simpa using (E.get_block_auxParams_headRank_le η a q).trans hη) hps

theorem Env.headRank_sortType_le (hη : η.rank - 1 ≤ r) (hps : ∀ p, (ps p).headRank ≤ r)
    (s : ι.SortIdx) {is : Fin (ι.allNindices s) → Expr ζ ℓ n}
    (his : ∀ i, (is i).headRank ≤ r) :
    ((E.get η).block.sortType η s ls ps is).headRank ≤ r := by
  cases s with
  | inl s₀ => exact Expr.headRank_ind_le hη hps his
  | inr a =>
    exact Expr.headRank_ind_le
      ((Nat.sub_le _ _).trans ((E.get_block_auxHead_rank_lt η a).le.trans hη))
      (E.headRank_auxParams_le hη hps a)
      fun i => his (i.cast ((E.get η).block.auxSorts a).nindices_eq)

theorem Env.headRank_auxCtorTerm_le (hη : η.rank - 1 ≤ r) (hps : ∀ p, (ps p).headRank ≤ r)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    {fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ ℓ n}
    {recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ ℓ n}
    (hfds : ∀ f, (fds f).headRank ≤ r) (hrecFds : ∀ f, (recFds f).headRank ≤ r) :
    ((E.get η).block.auxCtorTerm η ls ps a c fds recFds).headRank ≤ r :=
  Expr.headRank_ctor_le
    ((Nat.sub_le _ _).trans ((E.get_block_auxHead_rank_lt η a).le.trans hη))
    (E.headRank_auxParams_le hη hps a)
    (fun _ => hfds _) (fun _ => hrecFds _)

theorem Env.headRank_allIndexTele_le (hη : η.rank - 1 ≤ r) (hps : ∀ p, (ps p).headRank ≤ r)
    (s : ι.SortIdx) :
    (E.allIndexTele η ls s ps).headRank ≤ r := by
  cases s with
  | inl s₀ =>
    exact Ctx.headRank_substN_le ps
      (by simpa using (((E.get η).block.headRank_indices_le s₀).trans
        ((E.get_block_headRank_lt η).le.trans hη))) hps
  | inr a =>
    rw [Env.allIndexTele, Ctx.headRank_castEnd]
    exact Ctx.headRank_substN_le _
      (by simpa using (((E.get ((E.get η).block.auxSorts a).head).block.headRank_indices_le _).trans
        ((E.get_block_headRank_lt _).le.trans
          ((Nat.sub_le _ _).trans ((E.get_block_auxHead_rank_lt η a).le.trans hη)))))
      (E.headRank_auxParams_le hη hps a)

theorem Env.headRank_allMotiveTele_le (hη : η.rank - 1 ≤ r) (hps : ∀ p, (ps p).headRank ≤ r)
    (s : ι.SortIdx) :
    (E.allMotiveTele η ls ps s).headRank ≤ r :=
  max_le (E.headRank_allIndexTele_le hη hps s)
    (E.headRank_sortType_le hη (fun p => by simpa using hps p) s fun _ => Expr.headRank_var_le _)

theorem Env.headRank_allMotiveType_le (hη : η.rank - 1 ≤ r) (hps : ∀ p, (ps p).headRank ≤ r)
    (s : ι.SortIdx) :
    (E.allMotiveType η ls ps l s).headRank ≤ r := by
  rw [Env.allMotiveType, Ctx.headRank_pi]
  exact max_le (E.headRank_allMotiveTele_le hη hps s) (Nat.zero_le _)

theorem Env.headRank_recField_instantiatedTelescope_le (hη : η.rank - 1 ≤ r)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields)
    {σ : Subst ζ ℓ (ι.nparams + (ι.ctors s c).nfields) n}
    (hσ : ∀ v, (σ v).headRank ≤ r) :
    ((((E.get η).block.ctors s c).recursive f).instantiatedTelescope ls σ).headRank ≤ r :=
  Ctx.headRank_substN_le σ
    (by simpa [RecField.headRank] using (((E.get η).block.headRank_recursive_le s c f).trans
      ((E.get_block_headRank_lt η).le.trans hη))) hσ

theorem Env.headRank_recField_instantiatedIndices_le (hη : η.rank - 1 ≤ r)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields)
    {σ : Subst ζ ℓ (ι.nparams + (ι.ctors s c).nfields) n}
    (hσ : ∀ v, (σ v).headRank ≤ r)
    (i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget f))) :
    ((((E.get η).block.ctors s c).recursive f).instantiatedIndices η ls σ i).headRank ≤ r :=
  Expr.headRank_subst_le _ _ r
    (by simpa using (E.get_block_recField_indices_headRank_le η s c f i).trans hη)
    (Subst.headRank_liftN_le hσ _)

theorem Env.headRank_recField_instantiatedType_le (hη : η.rank - 1 ≤ r)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields)
    (hps : ∀ p, (ps p).headRank ≤ r)
    {σ : Subst ζ ℓ (ι.nparams + (ι.ctors s c).nfields) n}
    (hσ : ∀ v, (σ v).headRank ≤ r) :
    ((((E.get η).block.ctors s c).recursive f).instantiatedType (E.get η).block η ls ps σ).headRank ≤ r := by
  rw [RecField.instantiatedType, Ctx.headRank_pi]
  exact max_le (E.headRank_recField_instantiatedTelescope_le hη s c f hσ)
    (E.headRank_sortType_le hη (fun p => by simpa using hps p) _
      (E.headRank_recField_instantiatedIndices_le hη s c f hσ))

theorem Env.headRank_recField_ihType_le (hη : η.rank - 1 ≤ r)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields)
    (hms : ∀ t, (ms t).headRank ≤ r)
    {σ : Subst ζ ℓ (ι.nparams + (ι.ctors s c).nfields) n}
    (hσ : ∀ v, (σ v).headRank ≤ r) {e : Expr ζ ℓ n} (he : e.headRank ≤ r) :
    ((((E.get η).block.ctors s c).recursive f).ihType η ls ms σ e).headRank ≤ r := by
  rw [RecField.ihType, Ctx.headRank_pi]
  exact max_le (E.headRank_recField_instantiatedTelescope_le hη s c f hσ)
    (Expr.headRank_motiveResult_le (by simpa using hms _)
      (E.headRank_recField_instantiatedIndices_le hη s c f hσ) (by simpa using he))

theorem Env.headRank_auxCtor_instantiatedIhTele_le (hη : η.rank - 1 ≤ r)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) (f : Fin (ι.auxCtors a c).nIhs)
    {σ : Subst ζ ℓ (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) n}
    (hσ : ∀ v, (σ v).headRank ≤ r) :
    ((((E.get η).block.auxSorts a).ctors c).instantiatedIhTele η ls σ f).headRank ≤ r :=
  Ctx.headRank_substN_le σ
    (by simpa using (E.get_block_auxIhTele_headRank_le η a c f).trans hη) hσ

theorem Env.headRank_auxCtor_instantiatedIhIndices_le (hη : η.rank - 1 ≤ r)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) (f : Fin (ι.auxCtors a c).nIhs)
    {σ : Subst ζ ℓ (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) n}
    (hσ : ∀ v, (σ v).headRank ≤ r)
    (i : Fin (ι.allNindices ((ι.auxCtors a c).ihTarget f))) :
    ((((E.get η).block.auxSorts a).ctors c).instantiatedIhIndices η ls σ f i).headRank ≤ r :=
  Expr.headRank_subst_le _ _ r
    (by simpa using (E.get_block_auxIhIndices_headRank_le η a c f i).trans hη)
    (Subst.headRank_liftN_le hσ _)

theorem Env.headRank_auxCtor_ihTypeWith_le (hη : η.rank - 1 ≤ r)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) (f : Fin (ι.auxCtors a c).nIhs)
    (hps : ∀ p, (ps p).headRank ≤ r) (hms : ∀ t, (ms t).headRank ≤ r)
    {fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ ℓ n}
    {recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ ℓ n}
    (hfds : ∀ g, (fds g).headRank ≤ r) (hrecFds : ∀ g, (recFds g).headRank ≤ r) :
    ((((E.get η).block.auxSorts a).ctors c).ihTypeWith η ls ps ms fds recFds f).headRank ≤ r := by
  rw [AuxCtor.ihTypeWith, Ctx.headRank_pi]
  have hσ := Fin.headRank_append_le (Fin.headRank_append_le hps hfds) hrecFds
  exact max_le (E.headRank_auxCtor_instantiatedIhTele_le hη a c f hσ)
    (Expr.headRank_motiveResult_le (by simpa using hms _)
      (E.headRank_auxCtor_instantiatedIhIndices_le hη a c f hσ)
      (by simpa using Fin.headRank_append_le hfds hrecFds _))

theorem Env.headRank_primaryFieldTele_le (hη : η.rank - 1 ≤ r)
    (hps : ∀ p, (ps p).headRank ≤ r) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (((E.get η).block.ctors s c).fieldTele (E.get η).block η ls ps).headRank ≤ r := by
  refine Ctx.headRank_append_le (Ctx.headRank_substN_le ps ?_ hps) ?_
  · simpa using (((E.get η).block.ctors s c).headRank_ordinaryTeleAux_le _ _).trans
      (((E.get η).block.headRank_ctors_le s c).trans ((E.get_block_headRank_lt η).le.trans hη))
  · exact Ctx.headRank_ofTypes_le fun f =>
      E.headRank_recField_instantiatedType_le hη s c f
        (fun p => by simpa using hps p)
        (Fin.headRank_append_le (fun p => by simpa using hps p)
          fun _ => by simp! [Expr.boundVars])

theorem Env.headRank_allFieldTele_le (hη : η.rank - 1 ≤ r) (hps : ∀ p, (ps p).headRank ≤ r)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    (E.allFieldTele η ls ps s c).headRank ≤ r := by
  cases s with
  | inl s₀ => exact E.headRank_primaryFieldTele_le hη hps s₀ c
  | inr a =>
    rw [Env.allFieldTele, Ctx.headRank_castEnd]
    exact E.headRank_primaryFieldTele_le
      ((Nat.sub_le _ _).trans ((E.get_block_auxHead_rank_lt η a).le.trans hη))
      (E.headRank_auxParams_le hη hps a) _ _

theorem Env.headRank_allTargetIndex_le (hη : η.rank - 1 ≤ r) (hps : ∀ p, (ps p).headRank ≤ r)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    {fds : Fin (ι.allCtorNfields s c) → Expr ζ ℓ n}
    (hfds : ∀ f, (fds f).headRank ≤ r) (i : Fin (ι.allNindices s)) :
    (E.allTargetIndex η ls ps s c fds i).headRank ≤ r := by
  cases s with
  | inl s₀ =>
    refine Expr.headRank_subst_le _ _ r ?_ (Fin.headRank_append_le hps hfds)
    simpa using (((E.get η).block.ctors s₀ c).headRank_targetIndices_le i).trans
      (((E.get η).block.headRank_ctors_le s₀ c).trans ((E.get_block_headRank_lt η).le.trans hη))
  | inr a =>
    refine Expr.headRank_subst_le _ _ r ?_
      (Fin.headRank_append_le (E.headRank_auxParams_le hη hps a) fun f => hfds _)
    simpa using (((E.get ((E.get η).block.auxSorts a).head).block.ctors _ _).headRank_targetIndices_le _).trans
      ((((E.get ((E.get η).block.auxSorts a).head).block.headRank_ctors_le _ _)).trans
        ((E.get_block_headRank_lt _).le.trans
          ((Nat.sub_le _ _).trans ((E.get_block_auxHead_rank_lt η a).le.trans hη))))

theorem Env.headRank_allIhTele_le (hη : η.rank - 1 ≤ r) (hps : ∀ p, (ps p).headRank ≤ r)
    (hms : ∀ t, (ms t).headRank ≤ r) (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    (E.allIhTele η ls ps ms s c).headRank ≤ r := by
  cases s with
  | inl s₀ =>
    refine Ctx.headRank_ofTypes_le fun f => ?_
    rw [Ctor.ihType]
    exact E.headRank_recField_ihType_le hη s₀ c f (fun t => by simpa using hms t)
      (Fin.headRank_append_le (fun p => by simpa [CtorSig.fieldParams] using hps p)
        fun _ => by simp! [CtorSig.fieldOrdinary])
      (Expr.headRank_var_le _)
  | inr a =>
    exact Ctx.headRank_ofTypes_le fun f =>
      E.headRank_auxCtor_ihTypeWith_le hη a c f
        (fun p => by simpa [AuxCtorSig.fieldParams] using hps p)
        (fun t => by simpa using hms t)
        (fun _ => by simp! [AuxCtorSig.fieldOrdinary])
        (fun _ => by simp! [AuxCtorSig.fieldRecursive])

theorem Env.headRank_allCaseTele_le (hη : η.rank - 1 ≤ r) (hps : ∀ p, (ps p).headRank ≤ r)
    (hms : ∀ t, (ms t).headRank ≤ r) (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    (E.allCaseTele η ls ps ms s c).headRank ≤ r :=
  Ctx.headRank_append_le (E.headRank_allFieldTele_le hη hps s c)
    (E.headRank_allIhTele_le hη hps hms s c)

theorem Env.headRank_allCaseType_le (hη : η.rank - 1 ≤ r) (hps : ∀ p, (ps p).headRank ≤ r)
    (hms : ∀ t, (ms t).headRank ≤ r) (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    (E.allCaseType η ls ps ms s c).headRank ≤ r := by
  cases s with
  | inl s₀ =>
    exact Expr.headRank_motiveResult_le (by simpa using hms (.inl s₀))
      (fun i => E.headRank_allTargetIndex_le hη
        (fun p => by simpa [CtorSig.caseParams, CtorSig.fieldParams] using hps p) (.inl s₀) c
        (fun _ => by simp! [CtorSig.caseOrdinary, CtorSig.fieldOrdinary]) i)
      (Expr.headRank_ctor_le hη
        (fun p => by simpa [CtorSig.caseParams, CtorSig.fieldParams] using hps p)
        (fun _ => by simp! [CtorSig.caseOrdinary, CtorSig.fieldOrdinary])
        (fun _ => by simp! [CtorSig.caseRecursive, CtorSig.fieldRecursive]))
  | inr a =>
    exact Expr.headRank_motiveResult_le (by simpa using hms (.inr a))
      (fun i => E.headRank_allTargetIndex_le hη
        (fun p => by simpa [AuxCtorSig.caseParams, AuxCtorSig.fieldParams] using hps p) (.inr a) c
        (fun _ => by simp! [AuxCtorSig.caseOrdinary, AuxCtorSig.fieldOrdinary]) i)
      (E.headRank_auxCtorTerm_le hη
        (fun p => by simpa [AuxCtorSig.caseParams, AuxCtorSig.fieldParams] using hps p) a c
        (fun _ => by simp! [AuxCtorSig.caseOrdinary, AuxCtorSig.fieldOrdinary])
        (fun _ => by simp! [AuxCtorSig.caseRecursive, AuxCtorSig.fieldRecursive]))

theorem Env.headRank_allCaseFnType_le (hη : η.rank - 1 ≤ r) (hps : ∀ p, (ps p).headRank ≤ r)
    (hms : ∀ t, (ms t).headRank ≤ r) (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    (E.allCaseFnType η ls ps ms s c).headRank ≤ r := by
  rw [Env.allCaseFnType, Ctx.headRank_pi]
  exact max_le (E.headRank_allCaseTele_le hη hps hms s c)
    (E.headRank_allCaseType_le hη hps hms s c)

theorem Env.headRank_allRecrTele_le (hη : η.rank - 1 ≤ r) (s : ι.SortIdx) :
    (E.allRecrTele η s ls l).headRank ≤ r := by
  refine max_le (Ctx.headRank_append_le (Ctx.headRank_append_le (Ctx.headRank_append_le
    (Ctx.headRank_append_le (Ctx.headRank_append_le
      (by simpa using ((E.get η).block.headRank_params_le.trans
        ((E.get_block_headRank_lt η).le.trans hη))) ?_) ?_) ?_) ?_) ?_) ?_
  · exact Ctx.headRank_ofTypes_le fun s₀ =>
      E.headRank_allMotiveType_le hη (fun _ => Expr.headRank_var_le _) (.inl s₀)
  · exact Ctx.headRank_ofTypes_le fun a =>
      E.headRank_allMotiveType_le hη (fun _ => Expr.headRank_var_le _) (.inr a)
  · refine Ctx.headRank_ofTypes_le fun tag => ?_
    cases Fin.decodeSigma ι.nctors tag with
    | mk s₀ c =>
      exact E.headRank_allCaseFnType_le hη (fun _ => Expr.headRank_var_le _)
        (fun t => by cases t <;> exact Expr.headRank_var_le _) (.inl s₀) c
  · refine Ctx.headRank_ofTypes_le fun tag => ?_
    cases Fin.decodeSigma ι.auxNctors tag with
    | mk a c =>
      exact E.headRank_allCaseFnType_le hη (fun _ => Expr.headRank_var_le _)
        (fun t => by cases t <;> exact Expr.headRank_var_le _) (.inr a) c
  · exact E.headRank_allIndexTele_le hη (fun _ => Expr.headRank_var_le _) s
  · exact E.headRank_sortType_le hη (fun _ => by simp!) s fun _ => Expr.headRank_var_le _

end Ceiling

end RecursorRank

end Metalean
