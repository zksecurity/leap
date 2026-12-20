/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.Val
import Metalean.Syntax.Quot
import Metalean.Syntax.Substitution
import Metalean.Syntax.Structure.Projection
import Metalean.Syntax.Inductive.Iota

@[expose] public section

namespace Metalean.Checker.Value

open Metalean.Checker.Fast (FLevel)

/-! ### Level validity checks -/

/-- Check that every level in `ls` is well-scoped at universe depth `ℓ`. -/
def checkLevelsValid (ℓ : Nat) (ls : Array FLevel) : Bool :=
  ls.all fun l => (l.toRaw ℓ).isSome

theorem checkLevelsValid_sound {ℓ m : Nat} {ls : Array FLevel}
    (hsz : ls.size = m) (hv : checkLevelsValid ℓ ls = true) :
    ∃ rls : Fin m → RawLevel ℓ,
      ∀ j : Fin m, FLevel.Denotes (ls[j.val]'(hsz.symm ▸ j.isLt)) (rls j) := by
  unfold checkLevelsValid at hv
  simp only [Array.all_eq_true, Option.isSome_iff_exists] at hv
  choose rls hrls using fun j : Fin m => hv j.val (hsz.symm ▸ j.isLt)
  exact ⟨rls, fun j => FLevel.toRaw_eq_some_iff.mp (hrls j)⟩

/-- Check a single `FLevel` is well-scoped at universe depth `ℓ`. -/
def checkLevelValid (ℓ : Nat) (l : FLevel) : Bool :=
  (l.toRaw ℓ).isSome

theorem checkLevelValid_sound {ℓ : Nat} {l : FLevel}
    (hv : checkLevelValid ℓ l = true) :
    ∃ rl : RawLevel ℓ, FLevel.Denotes l rl := by
  unfold checkLevelValid at hv
  obtain ⟨rl, hrl⟩ := Option.isSome_iff_exists.mp hv
  exact ⟨rl, FLevel.toRaw_eq_some_iff.mp hrl⟩

/-! ### De Bruijn lifting and level/parameter substitution on `KExpr` -/

/-- Lift free de Bruijn indices `≥ c` by `+ d`. -/
def KExpr.lift (c d : Nat) : KExpr → KExpr
  | .bvar idx => .bvar (if idx < c then idx else idx + d)
  | .sort l => .sort l
  | .const pos ls => .const pos ls
  | .head h => .head h
  | .ind pos s ls ps is =>
      .ind pos s ls
        (ps.attach.map fun ⟨e, _⟩ => e.lift c d)
        (is.attach.map fun ⟨e, _⟩ => e.lift c d)
  | .ctor pos s ci ls ps fds recFds =>
      .ctor pos s ci ls
        (ps.attach.map fun ⟨e, _⟩ => e.lift c d)
        (fds.attach.map fun ⟨e, _⟩ => e.lift c d)
        (recFds.attach.map fun ⟨e, _⟩ => e.lift c d)
  | .recr pos s ls l ps ms mins is maj =>
      .recr pos s ls l
        (ps.attach.map fun ⟨e, _⟩ => e.lift c d)
        (ms.attach.map fun ⟨e, _⟩ => e.lift c d)
        (mins.attach.map fun ⟨e, _⟩ => e.lift c d)
        (is.attach.map fun ⟨e, _⟩ => e.lift c d)
        (maj.lift c d)
  | .quot pos l α r => .quot pos l (α.lift c d) (r.lift c d)
  | .quotMk pos l α r a => .quotMk pos l (α.lift c d) (r.lift c d) (a.lift c d)
  | .quotLift pos l₁ l₂ α r β f h a =>
      .quotLift pos l₁ l₂ (α.lift c d) (r.lift c d) (β.lift c d) (f.lift c d) (h.lift c d) (a.lift c d)
  | .quotInd pos l α r β f a =>
      .quotInd pos l (α.lift c d) (r.lift c d) (β.lift c d) (f.lift c d) (a.lift c d)
  | .natLit np n => .natLit np n
  | .strLit sp s => .strLit sp s
  | .proj pu p s fi e => .proj pu p s fi (e.lift c d)
  | .app f a => .app (f.lift c d) (a.lift c d)
  | .lam t b => .lam (t.lift c d) (b.lift (c + 1) d)
  | .forallE t b => .forallE (t.lift c d) (b.lift (c + 1) d)
  | .letE t v b => .letE (t.lift c d) (v.lift c d) (b.lift (c + 1) d)
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := Array.sizeOf_lt_of_mem ‹_›; omega)

private theorem ren_liftN_wkN (k d c : Nat) (v : Var (k + c)) :
    Ren.liftN (Ren.wkN d) c v =
      if v.val < k then ⟨v.val, by omega⟩ else ⟨v.val + d, by omega⟩ := by
  induction c with
  | zero =>
    have hlt : v.val < k := v.isLt
    simp only [Ren.liftN, hlt, ↓reduceIte]
    rfl
  | succ c ih =>
    cases v using Fin.lastCases with
    | last =>
      have hnot : ¬ (k + c < k) := by omega
      simp [Ren.liftN, Ren.lift, hnot, Fin.last]
      omega
    | cast v =>
      change Ren.lift (Ren.liftN (Ren.wkN d) c) v.castSucc = _
      simp only [Ren.lift_castSucc, ih v]
      split <;> simp [*]

private theorem lift_denotes_ind {ζ : Sigs} {E : Env ζ} {ℓ k c d : Nat}
    {pos s : Nat} {ls : Array FLevel} {ps is : Array KExpr} {e' : Expr ζ ℓ (k + c)}
    (recCall : ∀ {c' : Nat} {e₁ : KExpr} {e₁' : Expr ζ ℓ (k + c')},
      sizeOf e₁ < sizeOf (KExpr.ind pos s ls ps is) → KExpr.Denotes E ℓ (k + c') e₁ e₁' →
      KExpr.Denotes E ℓ (k + d + c') (e₁.lift c' d) (e₁'.rename (Ren.liftN (Ren.wkN d) c')))
    (h : KExpr.Denotes E ℓ (k + c) (.ind pos s ls ps is) e') :
    KExpr.Denotes E ℓ (k + d + c) ((KExpr.ind pos s ls ps is).lift c d) (e'.rename (Ren.liftN (Ren.wkN d) c)) := by
  cases h with
  | ind hs hlu hls hdls hps hdps his hdis =>
    rw [KExpr.lift]; dsimp only [Expr.rename]
    exact .ind hs hlu hls hdls (by simpa using hps)
      (fun p => by
        simp only [Array.getElem_map, Array.getElem_attach]
        have hlt : sizeOf (ps[p.val]'(hps.symm ▸ p.isLt)) < sizeOf ps :=
          Array.sizeOf_lt_of_mem (Array.getElem_mem _)
        exact recCall (by simp only [KExpr.ind.sizeOf_spec]; omega) (hdps p))
      (by simpa using his)
      (fun i => by
        simp only [Array.getElem_map, Array.getElem_attach]
        have hlt : sizeOf (is[i.val]'(his.symm ▸ i.isLt)) < sizeOf is :=
          Array.sizeOf_lt_of_mem (Array.getElem_mem _)
        exact recCall (by simp only [KExpr.ind.sizeOf_spec]; omega) (hdis i))

private theorem lift_denotes_ctor {ζ : Sigs} {E : Env ζ} {ℓ k c d : Nat}
    {pos s ci : Nat} {ls : Array FLevel} {ps fds recFds : Array KExpr} {e' : Expr ζ ℓ (k + c)}
    (recCall : ∀ {c' : Nat} {e₁ : KExpr} {e₁' : Expr ζ ℓ (k + c')},
      sizeOf e₁ < sizeOf (KExpr.ctor pos s ci ls ps fds recFds) → KExpr.Denotes E ℓ (k + c') e₁ e₁' →
      KExpr.Denotes E ℓ (k + d + c') (e₁.lift c' d) (e₁'.rename (Ren.liftN (Ren.wkN d) c')))
    (h : KExpr.Denotes E ℓ (k + c) (.ctor pos s ci ls ps fds recFds) e') :
    KExpr.Denotes E ℓ (k + d + c) ((KExpr.ctor pos s ci ls ps fds recFds).lift c d) (e'.rename (Ren.liftN (Ren.wkN d) c)) := by
  cases h with
  | ctor hs hc hlu hls hdls hps hdps hfds hdfds hrec hdrec =>
    rw [KExpr.lift]; dsimp only [Expr.rename]
    exact .ctor hs hc hlu hls hdls (by simpa using hps)
      (fun p => by
        simp only [Array.getElem_map, Array.getElem_attach]
        have hlt : sizeOf (ps[p.val]'(hps.symm ▸ p.isLt)) < sizeOf ps :=
          Array.sizeOf_lt_of_mem (Array.getElem_mem _)
        exact recCall (by simp only [KExpr.ctor.sizeOf_spec]; omega) (hdps p))
      (by simpa using hfds)
      (fun f => by
        simp only [Array.getElem_map, Array.getElem_attach]
        have hlt : sizeOf (fds[f.val]'(hfds.symm ▸ f.isLt)) < sizeOf fds :=
          Array.sizeOf_lt_of_mem (Array.getElem_mem _)
        exact recCall (by simp only [KExpr.ctor.sizeOf_spec]; omega) (hdfds f))
      (by simpa using hrec)
      (fun f => by
        simp only [Array.getElem_map, Array.getElem_attach]
        have hlt : sizeOf (recFds[f.val]'(hrec.symm ▸ f.isLt)) < sizeOf recFds :=
          Array.sizeOf_lt_of_mem (Array.getElem_mem _)
        exact recCall (by simp only [KExpr.ctor.sizeOf_spec]; omega) (hdrec f))

private theorem lift_denotes_recr {ζ : Sigs} {E : Env ζ} {ℓ k c d : Nat}
    {pos : Nat} {s : Nat ⊕ Nat} {ls : Array FLevel} {l : FLevel}
    {ps ms mins is : Array KExpr} {maj : KExpr} {e' : Expr ζ ℓ (k + c)}
    (recCall : ∀ {c' : Nat} {e₁ : KExpr} {e₁' : Expr ζ ℓ (k + c')},
      sizeOf e₁ < sizeOf (KExpr.recr pos s ls l ps ms mins is maj) → KExpr.Denotes E ℓ (k + c') e₁ e₁' →
      KExpr.Denotes E ℓ (k + d + c') (e₁.lift c' d) (e₁'.rename (Ren.liftN (Ren.wkN d) c')))
    (h : KExpr.Denotes E ℓ (k + c) (.recr pos s ls l ps ms mins is maj) e') :
    KExpr.Denotes E ℓ (k + d + c) ((KExpr.recr pos s ls l ps ms mins is maj).lift c d) (e'.rename (Ren.liftN (Ren.wkN d) c)) := by
  match h with
  | .recr (ι := ι) hlu hs hls hdls hdl hps hdps hms hdms hmins hdmins his hdis hdmaj =>
    rw [KExpr.lift]; dsimp only [Expr.rename]
    exact .recr hlu hs hls hdls hdl (by simpa using hps)
      (fun p => by
        simp only [Array.getElem_map, Array.getElem_attach]
        have hlt : sizeOf (ps[p.val]'(hps.symm ▸ p.isLt)) < sizeOf ps :=
          Array.sizeOf_lt_of_mem (Array.getElem_mem _)
        exact recCall (by simp only [KExpr.recr.sizeOf_spec]; omega) (hdps p))
      (by simpa using hms)
      (fun t => by
        simp only [Array.getElem_map, Array.getElem_attach]
        have hlt : sizeOf (ms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)) < sizeOf ms :=
          Array.sizeOf_lt_of_mem (Array.getElem_mem _)
        exact recCall (by simp only [KExpr.recr.sizeOf_spec]; omega) (hdms t))
      (by simpa using hmins)
      (fun t c' => by
        simp only [Array.getElem_map, Array.getElem_attach]
        have hlt : sizeOf (mins[ι.minorIdx t c']'(hmins.symm ▸ ι.minorIdx_lt t c')) < sizeOf mins :=
          Array.sizeOf_lt_of_mem (Array.getElem_mem _)
        exact recCall (by simp only [KExpr.recr.sizeOf_spec]; omega) (hdmins t c'))
      (by simpa using his)
      (fun i => by
        simp only [Array.getElem_map, Array.getElem_attach]
        have hlt : sizeOf (is[i.val]'(his.symm ▸ i.isLt)) < sizeOf is :=
          Array.sizeOf_lt_of_mem (Array.getElem_mem _)
        exact recCall (by simp only [KExpr.recr.sizeOf_spec]; omega) (hdis i))
      (recCall (by simp only [KExpr.recr.sizeOf_spec]; omega) hdmaj)

private theorem lift_denotes_aux {ζ : Sigs} {E : Env ζ} {ℓ k d : Nat} :
    ∀ n : Nat, ∀ {c : Nat} {e : KExpr} {e' : Expr ζ ℓ (k + c)}, sizeOf e = n →
      KExpr.Denotes E ℓ (k + c) e e' →
      KExpr.Denotes E ℓ (k + d + c) (e.lift c d) (e'.rename (Ren.liftN (Ren.wkN d) c)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c e e' hsz h
    have recCall : ∀ {c' : Nat} {e₁ : KExpr} {e₁' : Expr ζ ℓ (k + c')},
        sizeOf e₁ < sizeOf e → KExpr.Denotes E ℓ (k + c') e₁ e₁' →
        KExpr.Denotes E ℓ (k + d + c') (e₁.lift c' d) (e₁'.rename (Ren.liftN (Ren.wkN d) c')) :=
      fun {c' e₁ e₁'} hlt h₁ => ih (sizeOf e₁) (hsz ▸ hlt) rfl h₁
    match e, h with
    | .bvar idx, .bvar hlt =>
      rw [KExpr.lift]; dsimp only [Expr.rename]; rw [ren_liftN_wkN]
      by_cases hc : idx < c
      · have hnot : ¬ (k + c - 1 - idx < k) := by omega
        rw [ite_eq_left hc, ite_eq_right hnot]
        have hfin : (⟨k + c - 1 - idx + d, by omega⟩ : Var (k + d + c)) =
            ⟨k + d + c - 1 - idx, by omega⟩ := Fin.ext (by simp; omega)
        rw [hfin]
        exact .bvar (by omega)
      · have hlt' : k + c - 1 - idx < k := by omega
        rw [ite_eq_right hc, ite_eq_left hlt']
        have hfin : (⟨k + c - 1 - idx, by omega⟩ : Var (k + d + c)) =
            ⟨k + d + c - 1 - (idx + d), by omega⟩ := Fin.ext (by simp; omega)
        rw [hfin]
        exact .bvar (by omega)
    | .sort _, .sort hl => rw [KExpr.lift]; exact .sort hl
    | .const _ _, .const hlu hszc hls => rw [KExpr.lift]; exact .const hlu hszc hls
    | .head _, .head hd =>
      rw [KExpr.lift]
      rw [Expr.wkClosed_rename]
      exact .head hd
    | .ind .., h => exact lift_denotes_ind recCall h
    | .ctor .., h => exact lift_denotes_ctor recCall h
    | .recr .., h => exact lift_denotes_recr recCall h
    | .quot _ _ _ _, .quot hlu hl hα hr =>
      rw [KExpr.lift]
      exact .quot hlu hl
        (recCall (by simp only [KExpr.quot.sizeOf_spec]; omega) hα)
        (recCall (by simp only [KExpr.quot.sizeOf_spec]; omega) hr)
    | .quotMk _ _ _ _ _, .quotMk hlu hl hα hr ha =>
      rw [KExpr.lift]
      exact .quotMk hlu hl
        (recCall (by simp only [KExpr.quotMk.sizeOf_spec]; omega) hα)
        (recCall (by simp only [KExpr.quotMk.sizeOf_spec]; omega) hr)
        (recCall (by simp only [KExpr.quotMk.sizeOf_spec]; omega) ha)
    | .quotLift _ _ _ _ _ _ _ _ _, .quotLift hlu hl₁ hl₂ hα hr hβ hf hh ha =>
      rw [KExpr.lift]
      exact .quotLift hlu hl₁ hl₂
        (recCall (by simp only [KExpr.quotLift.sizeOf_spec]; omega) hα)
        (recCall (by simp only [KExpr.quotLift.sizeOf_spec]; omega) hr)
        (recCall (by simp only [KExpr.quotLift.sizeOf_spec]; omega) hβ)
        (recCall (by simp only [KExpr.quotLift.sizeOf_spec]; omega) hf)
        (recCall (by simp only [KExpr.quotLift.sizeOf_spec]; omega) hh)
        (recCall (by simp only [KExpr.quotLift.sizeOf_spec]; omega) ha)
    | .quotInd _ _ _ _ _ _ _, .quotInd hlu hl hα hr hβ hf ha =>
      rw [KExpr.lift]
      exact .quotInd hlu hl
        (recCall (by simp only [KExpr.quotInd.sizeOf_spec]; omega) hα)
        (recCall (by simp only [KExpr.quotInd.sizeOf_spec]; omega) hr)
        (recCall (by simp only [KExpr.quotInd.sizeOf_spec]; omega) hβ)
        (recCall (by simp only [KExpr.quotInd.sizeOf_spec]; omega) hf)
        (recCall (by simp only [KExpr.quotInd.sizeOf_spec]; omega) ha)
    | .natLit _ _, .natLit hlu =>
      rw [KExpr.lift]; rw [Expr.natLit_rename]; exact KExpr.Denotes.natLit hlu
    | .strLit _ _, .strLit hN hL hC hON hOL =>
      rw [KExpr.lift]; dsimp only [Expr.strLit, Expr.stringOfList, Expr.rename]
      rw [Expr.charList_rename]
      exact KExpr.Denotes.strLit hN hL hC hON hOL
    | .proj _ _ _ _ _, .proj hs hi hluU hlu hfi hOK he =>
      rw [KExpr.lift]
      rw [canonicalProjTerm_rename]
      exact .proj hs hi hluU hlu hfi hOK
        (recCall (by simp only [KExpr.proj.sizeOf_spec]; omega) he)
    | .app _ _, .app hf ha =>
      rw [KExpr.lift]
      exact .app
        (recCall (by simp only [KExpr.app.sizeOf_spec]; omega) hf)
        (recCall (by simp only [KExpr.app.sizeOf_spec]; omega) ha)
    | .lam _ _, .lam ht hb =>
      rw [KExpr.lift]
      exact .lam
        (recCall (by simp only [KExpr.lam.sizeOf_spec]; omega) ht)
        (recCall (c' := c + 1) (by simp only [KExpr.lam.sizeOf_spec]; omega) hb)
    | .forallE _ _, .forallE ht hb =>
      rw [KExpr.lift]
      exact .forallE
        (recCall (by simp only [KExpr.forallE.sizeOf_spec]; omega) ht)
        (recCall (c' := c + 1) (by simp only [KExpr.forallE.sizeOf_spec]; omega) hb)
    | .letE _ _ _, .letE ht hv hb =>
      rw [KExpr.lift]
      exact .letE
        (recCall (by simp only [KExpr.letE.sizeOf_spec]; omega) ht)
        (recCall (by simp only [KExpr.letE.sizeOf_spec]; omega) hv)
        (recCall (c' := c + 1) (by simp only [KExpr.letE.sizeOf_spec]; omega) hb)

theorem KExpr.lift_denotes {ζ : Sigs} {E : Env ζ} {ℓ k c d : Nat}
    {e : KExpr} {e' : Expr ζ ℓ (k + c)}
    (h : KExpr.Denotes E ℓ (k + c) e e') :
    KExpr.Denotes E ℓ (k + d + c) (e.lift c d) (e'.rename (Ren.liftN (Ren.wkN d) c)) :=
  lift_denotes_aux (sizeOf e) rfl h

theorem KExpr.lift0_denotes {ζ : Sigs} {E : Env ζ} {ℓ k d : Nat}
    {e : KExpr} {e' : Expr ζ ℓ k}
    (h : KExpr.Denotes E ℓ k e e') :
    KExpr.Denotes E ℓ (k + d) (e.lift 0 d) (e'.wkN d) := by
  rw [Expr.wkN_eq_rename]
  exact KExpr.lift_denotes (c := 0) h

/-- Simultaneously instantiate universe levels `fls` and substitute base variables `sub`
(outermost first, i.e., `sub[0]` = level 0) under `c` bound variables. -/
def KExpr.instSubst (fls : Array FLevel) (sub : Array KExpr) (c : Nat) : KExpr → KExpr
  | .bvar idx =>
      if idx < c then .bvar idx
      else if h : idx - c < sub.size then
        (sub[sub.size - 1 - (idx - c)]'(by omega)).lift 0 c
      else .bvar idx
  | .sort l => .sort (l.inst fls)
  | .const pos ls => .const pos (ls.map (·.inst fls))
  | .head h => .head (h.instLevels fls)
  | .ind pos s ls ps is =>
      .ind pos s (ls.map (·.inst fls))
        (ps.attach.map fun ⟨e, _⟩ => e.instSubst fls sub c)
        (is.attach.map fun ⟨e, _⟩ => e.instSubst fls sub c)
  | .ctor pos s ci ls ps fds recFds =>
      .ctor pos s ci (ls.map (·.inst fls))
        (ps.attach.map fun ⟨e, _⟩ => e.instSubst fls sub c)
        (fds.attach.map fun ⟨e, _⟩ => e.instSubst fls sub c)
        (recFds.attach.map fun ⟨e, _⟩ => e.instSubst fls sub c)
  | .recr pos s ls l ps ms mins is maj =>
      .recr pos s (ls.map (·.inst fls)) (l.inst fls)
        (ps.attach.map fun ⟨e, _⟩ => e.instSubst fls sub c)
        (ms.attach.map fun ⟨e, _⟩ => e.instSubst fls sub c)
        (mins.attach.map fun ⟨e, _⟩ => e.instSubst fls sub c)
        (is.attach.map fun ⟨e, _⟩ => e.instSubst fls sub c)
        (maj.instSubst fls sub c)
  | .quot pos l α r => .quot pos (l.inst fls) (α.instSubst fls sub c) (r.instSubst fls sub c)
  | .quotMk pos l α r a =>
      .quotMk pos (l.inst fls) (α.instSubst fls sub c) (r.instSubst fls sub c) (a.instSubst fls sub c)
  | .quotLift pos l₁ l₂ α r β f h a =>
      .quotLift pos (l₁.inst fls) (l₂.inst fls)
        (α.instSubst fls sub c) (r.instSubst fls sub c) (β.instSubst fls sub c)
        (f.instSubst fls sub c) (h.instSubst fls sub c) (a.instSubst fls sub c)
  | .quotInd pos l α r β f a =>
      .quotInd pos (l.inst fls)
        (α.instSubst fls sub c) (r.instSubst fls sub c) (β.instSubst fls sub c)
        (f.instSubst fls sub c) (a.instSubst fls sub c)
  | .natLit np n => .natLit np n
  | .strLit sp s => .strLit sp s
  | .proj pu p s fi e => .proj pu p s fi (e.instSubst fls sub c)
  | .app f a => .app (f.instSubst fls sub c) (a.instSubst fls sub c)
  | .lam t b => .lam (t.instSubst fls sub c) (b.instSubst fls sub (c + 1))
  | .forallE t b => .forallE (t.instSubst fls sub c) (b.instSubst fls sub (c + 1))
  | .letE t v b => .letE (t.instSubst fls sub c) (v.instSubst fls sub c) (b.instSubst fls sub (c + 1))
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := Array.sizeOf_lt_of_mem ‹_›; omega)

private theorem subst_liftN_apply {ζ : Sigs} {ℓ m n : Nat} (σ : Subst ζ ℓ m n) (c : Nat)
    (v : Var (m + c)) :
    σ.liftN c v =
      if h : v.val < m then (σ ⟨v.val, h⟩).wkN c else .var ⟨n + (v.val - m), by omega⟩ := by
  induction c with
  | zero =>
    have hlt : v.val < m := v.isLt
    simp only [Subst.liftN, hlt, ↓reduceDIte, Expr.wkN]
    rfl
  | succ c ih =>
    cases v using Fin.lastCases with
    | last =>
      change (σ.liftN c).lift (Fin.last (m + c)) = _
      rw [Subst.lift_last, dite_eq_right (fun h => absurd h (by simp))]
      congr 1; apply Fin.ext; simp
    | cast v =>
      change (σ.liftN c).lift v.castSucc = _
      simp only [Subst.lift_castSucc, ih v, Fin.val_castSucc]
      split
      · rfl
      · have hlt : n + (v.val - m) < n + c := by omega
        dsimp only [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom]
        rw [dite_eq_left hlt]; rfl

private theorem level_inst_mk {ℓ₁ ℓ₂ : Nat} (rls : Fin ℓ₁ → RawLevel ℓ₂) (rl : RawLevel ℓ₁) :
    Level.inst (fun j => (⟦rls j⟧ : Level ℓ₂)) ⟦rl⟧ = ⟦rl{rls}⟧ :=
  (Level.mk_inst rls rl).symm

private theorem mk_inst_fn {ℓ₁ ℓ₂ k : Nat} {rls : Fin ℓ₁ → RawLevel ℓ₂}
    (ls : Fin k → RawLevel ℓ₁) :
    (fun j => Level.inst (fun i => (⟦rls i⟧ : Level ℓ₂)) (⟦ls j⟧ : Level ℓ₁)) =
      (fun j => (⟦(ls j){rls}⟧ : Level ℓ₂)) := by
  funext j
  exact level_inst_mk rls (ls j)

private theorem strLit_instL_subst {ζ : Sigs} {ℓ₁ ℓ₂ m n c : Nat}
    {rls : Fin ℓ₁ → RawLevel ℓ₂} {σ : Subst ζ ℓ₂ m n}
    (ηNat : Head ζ (.inductive Nat.sig)) (ηList : Head ζ (.inductive List.sig))
    (ηChar : Head ζ (.inductive Char.sig)) (ηOfNat : Head ζ (.const .def 0))
    (ηOfList : Head ζ (.const .def 0)) (str : String) :
    Expr.subst (σ.liftN c) (Expr.instL (fun j => (⟦rls j⟧ : Level ℓ₂))
      (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str : Expr ζ ℓ₁ (m + c))) =
      Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str := by
  dsimp only [Expr.strLit, Expr.stringOfList]
  have h1 : Expr.instL (fun j => (⟦rls j⟧ : Level ℓ₂))
      (((Expr.const ηOfList ![]).app (Expr.charList ηNat ηList ηChar ηOfNat str.toList)) : Expr ζ ℓ₁ (m + c)) =
      (Expr.const ηOfList ![]).app (Expr.charList ηNat ηList ηChar ηOfNat str.toList) := by
    change (((Expr.const ηOfList ![]).app (Expr.charList ηNat ηList ηChar ηOfNat str.toList)) : Expr ζ ℓ₁ (m + c)){fun j => (⟦rls j⟧ : Level ℓ₂)} = _
    rw [Expr.instL_app, Expr.charList_instL]
    congr 1
    dsimp only [InstLevel.inst, Expr.instL]
    congr 1; funext j; exact j.elim0
  rw [h1]
  dsimp only [Expr.subst]
  rw [Expr.charList_subst]

private theorem instSubst_denotes_bvar {ζ : Sigs} {E : Env ζ} {ℓ₁ ℓ₂ m n c idx : Nat}
    {fls : Array FLevel} {rls : Fin ℓ₁ → RawLevel ℓ₂}
    {sub : Array KExpr} {σ : Subst ζ ℓ₂ m n}
    (hsub : sub.size = m)
    (hdsub : ∀ i : Fin m, KExpr.Denotes E ℓ₂ n (sub[i.val]'(hsub.symm ▸ i.isLt)) (σ i))
    (hlt : idx < m + c) :
    KExpr.Denotes E ℓ₂ (n + c) ((KExpr.bvar idx).instSubst fls sub c)
      (Expr.subst (σ.liftN c) ((Expr.var ⟨m + c - 1 - idx, by omega⟩ : Expr ζ ℓ₁ (m + c)).instL fun j => (⟦rls j⟧ : Level ℓ₂))) := by
  rw [KExpr.instSubst]
  dsimp only [Expr.instL, Expr.subst]
  rw [subst_liftN_apply]
  by_cases hc : idx < c
  · have hnot : ¬ (m + c - 1 - idx < m) := by omega
    rw [ite_eq_left hc, dite_eq_right hnot]
    have hfin : (⟨n + (m + c - 1 - idx - m), by omega⟩ : Var (n + c)) =
        ⟨n + c - 1 - idx, by omega⟩ := Fin.ext (by simp; omega)
    rw [hfin]
    exact .bvar (by omega)
  · have hltm : m + c - 1 - idx < m := by omega
    have hsublt : idx - c < sub.size := by omega
    rw [ite_eq_right hc, dite_eq_left hsublt, dite_eq_left hltm]
    have hsubget : sub[sub.size - 1 - (idx - c)]'(by omega) =
        sub[(⟨m + c - 1 - idx, hltm⟩ : Fin m).val]'(hsub.symm ▸ hltm) := by
      congr 1; simp; omega
    rw [hsubget]
    exact KExpr.lift0_denotes (hdsub ⟨m + c - 1 - idx, hltm⟩)

private theorem instSubst_denotes_ind {ζ : Sigs} {E : Env ζ} {ℓ₁ ℓ₂ m n c : Nat}
    {fls : Array FLevel} {rls : Fin ℓ₁ → RawLevel ℓ₂}
    {sub : Array KExpr} {σ : Subst ζ ℓ₂ m n}
    (hfls : fls.size = ℓ₁)
    (hdfls : ∀ j : Fin ℓ₁, FLevel.Denotes (fls[j.val]'(hfls.symm ▸ j.isLt)) (rls j))
    {pos s : Nat} {ls : Array FLevel} {ps is : Array KExpr} {e' : Expr ζ ℓ₁ (m + c)}
    (recCall : ∀ {c' : Nat} {d : KExpr} {d' : Expr ζ ℓ₁ (m + c')},
      sizeOf d < sizeOf (KExpr.ind pos s ls ps is) → KExpr.Denotes E ℓ₁ (m + c') d d' →
      KExpr.Denotes E ℓ₂ (n + c') (d.instSubst fls sub c')
        (Expr.subst (σ.liftN c') (d'.instL fun j => (⟦rls j⟧ : Level ℓ₂))))
    (h : KExpr.Denotes E ℓ₁ (m + c) (.ind pos s ls ps is) e') :
    KExpr.Denotes E ℓ₂ (n + c) ((KExpr.ind pos s ls ps is).instSubst fls sub c)
      (Expr.subst (σ.liftN c) (e'.instL fun j => (⟦rls j⟧ : Level ℓ₂))) := by
  cases h with
  | ind hs hlu hls hdls hps hdps his hdis =>
    rw [KExpr.instSubst]; dsimp only [Expr.instL, Expr.subst]; rw [mk_inst_fn]
    exact .ind hs hlu (by simpa using hls)
      (fun j => by simp only [Array.getElem_map]; exact (hdls j).inst hfls hdfls)
      (by simpa using hps)
      (fun p => by
        simp only [Array.getElem_map, Array.getElem_attach]
        have hlt : sizeOf (ps[p.val]'(hps.symm ▸ p.isLt)) < sizeOf ps :=
          Array.sizeOf_lt_of_mem (Array.getElem_mem _)
        exact recCall (by simp only [KExpr.ind.sizeOf_spec]; omega) (hdps p))
      (by simpa using his)
      (fun i => by
        simp only [Array.getElem_map, Array.getElem_attach]
        have hlt : sizeOf (is[i.val]'(his.symm ▸ i.isLt)) < sizeOf is :=
          Array.sizeOf_lt_of_mem (Array.getElem_mem _)
        exact recCall (by simp only [KExpr.ind.sizeOf_spec]; omega) (hdis i))

private theorem instSubst_denotes_ctor {ζ : Sigs} {E : Env ζ} {ℓ₁ ℓ₂ m n c : Nat}
    {fls : Array FLevel} {rls : Fin ℓ₁ → RawLevel ℓ₂}
    {sub : Array KExpr} {σ : Subst ζ ℓ₂ m n}
    (hfls : fls.size = ℓ₁)
    (hdfls : ∀ j : Fin ℓ₁, FLevel.Denotes (fls[j.val]'(hfls.symm ▸ j.isLt)) (rls j))
    {pos s ci : Nat} {ls : Array FLevel} {ps fds recFds : Array KExpr} {e' : Expr ζ ℓ₁ (m + c)}
    (recCall : ∀ {c' : Nat} {d : KExpr} {d' : Expr ζ ℓ₁ (m + c')},
      sizeOf d < sizeOf (KExpr.ctor pos s ci ls ps fds recFds) → KExpr.Denotes E ℓ₁ (m + c') d d' →
      KExpr.Denotes E ℓ₂ (n + c') (d.instSubst fls sub c')
        (Expr.subst (σ.liftN c') (d'.instL fun j => (⟦rls j⟧ : Level ℓ₂))))
    (h : KExpr.Denotes E ℓ₁ (m + c) (.ctor pos s ci ls ps fds recFds) e') :
    KExpr.Denotes E ℓ₂ (n + c) ((KExpr.ctor pos s ci ls ps fds recFds).instSubst fls sub c)
      (Expr.subst (σ.liftN c) (e'.instL fun j => (⟦rls j⟧ : Level ℓ₂))) := by
  cases h with
  | ctor hs hc hlu hls hdls hps hdps hfds hdfds hrec hdrec =>
    rw [KExpr.instSubst]; dsimp only [Expr.instL, Expr.subst]; rw [mk_inst_fn]
    exact .ctor hs hc hlu (by simpa using hls)
      (fun j => by simp only [Array.getElem_map]; exact (hdls j).inst hfls hdfls)
      (by simpa using hps)
      (fun p => by
        simp only [Array.getElem_map, Array.getElem_attach]
        have hlt : sizeOf (ps[p.val]'(hps.symm ▸ p.isLt)) < sizeOf ps :=
          Array.sizeOf_lt_of_mem (Array.getElem_mem _)
        exact recCall (by simp only [KExpr.ctor.sizeOf_spec]; omega) (hdps p))
      (by simpa using hfds)
      (fun f => by
        simp only [Array.getElem_map, Array.getElem_attach]
        have hlt : sizeOf (fds[f.val]'(hfds.symm ▸ f.isLt)) < sizeOf fds :=
          Array.sizeOf_lt_of_mem (Array.getElem_mem _)
        exact recCall (by simp only [KExpr.ctor.sizeOf_spec]; omega) (hdfds f))
      (by simpa using hrec)
      (fun f => by
        simp only [Array.getElem_map, Array.getElem_attach]
        have hlt : sizeOf (recFds[f.val]'(hrec.symm ▸ f.isLt)) < sizeOf recFds :=
          Array.sizeOf_lt_of_mem (Array.getElem_mem _)
        exact recCall (by simp only [KExpr.ctor.sizeOf_spec]; omega) (hdrec f))

private theorem instSubst_denotes_recr {ζ : Sigs} {E : Env ζ} {ℓ₁ ℓ₂ m n c : Nat}
    {fls : Array FLevel} {rls : Fin ℓ₁ → RawLevel ℓ₂}
    {sub : Array KExpr} {σ : Subst ζ ℓ₂ m n}
    (hfls : fls.size = ℓ₁)
    (hdfls : ∀ j : Fin ℓ₁, FLevel.Denotes (fls[j.val]'(hfls.symm ▸ j.isLt)) (rls j))
    {pos : Nat} {s : Nat ⊕ Nat} {ls : Array FLevel} {l : FLevel}
    {ps ms mins is : Array KExpr} {maj : KExpr} {e' : Expr ζ ℓ₁ (m + c)}
    (recCall : ∀ {c' : Nat} {d : KExpr} {d' : Expr ζ ℓ₁ (m + c')},
      sizeOf d < sizeOf (KExpr.recr pos s ls l ps ms mins is maj) → KExpr.Denotes E ℓ₁ (m + c') d d' →
      KExpr.Denotes E ℓ₂ (n + c') (d.instSubst fls sub c')
        (Expr.subst (σ.liftN c') (d'.instL fun j => (⟦rls j⟧ : Level ℓ₂))))
    (h : KExpr.Denotes E ℓ₁ (m + c) (.recr pos s ls l ps ms mins is maj) e') :
    KExpr.Denotes E ℓ₂ (n + c) ((KExpr.recr pos s ls l ps ms mins is maj).instSubst fls sub c)
      (Expr.subst (σ.liftN c) (e'.instL fun j => (⟦rls j⟧ : Level ℓ₂))) := by
  match h with
  | .recr (ι := ι) hlu hs hls hdls hdl hps hdps hms hdms hmins hdmins his hdis hdmaj =>
    rw [KExpr.instSubst]; dsimp only [Expr.instL, Expr.subst]; rw [mk_inst_fn, level_inst_mk]
    exact .recr hlu hs (by rw [Array.size_map]; exact hls)
      (fun j => by simp only [Array.getElem_map]; exact (hdls j).inst hfls hdfls)
      (hdl.inst hfls hdfls)
      (by rw [Array.size_map, Array.size_attach]; exact hps)
      (fun p => by
        simp only [Array.getElem_map, Array.getElem_attach]
        have hlt : sizeOf (ps[p.val]'(hps.symm ▸ p.isLt)) < sizeOf ps :=
          Array.sizeOf_lt_of_mem (Array.getElem_mem _)
        exact recCall (by simp only [KExpr.recr.sizeOf_spec]; omega) (hdps p))
      (by rw [Array.size_map, Array.size_attach]; exact hms)
      (fun t => by
        simp only [Array.getElem_map, Array.getElem_attach]
        have hlt : sizeOf (ms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)) < sizeOf ms :=
          Array.sizeOf_lt_of_mem (Array.getElem_mem _)
        exact recCall (by simp only [KExpr.recr.sizeOf_spec]; omega) (hdms t))
      (by rw [Array.size_map, Array.size_attach]; exact hmins)
      (fun t c' => by
        simp only [Array.getElem_map, Array.getElem_attach]
        have hlt : sizeOf (mins[ι.minorIdx t c']'(hmins.symm ▸ ι.minorIdx_lt t c')) < sizeOf mins :=
          Array.sizeOf_lt_of_mem (Array.getElem_mem _)
        exact recCall (by simp only [KExpr.recr.sizeOf_spec]; omega) (hdmins t c'))
      (by rw [Array.size_map, Array.size_attach]; exact his)
      (fun i => by
        simp only [Array.getElem_map, Array.getElem_attach]
        have hlt : sizeOf (is[i.val]'(his.symm ▸ i.isLt)) < sizeOf is :=
          Array.sizeOf_lt_of_mem (Array.getElem_mem _)
        exact recCall (by simp only [KExpr.recr.sizeOf_spec]; omega) (hdis i))
      (recCall (by simp only [KExpr.recr.sizeOf_spec]; omega) hdmaj)

private theorem instSubst_denotes_aux {ζ : Sigs} {E : Env ζ} {ℓ₁ ℓ₂ m n : Nat}
    {fls : Array FLevel} {rls : Fin ℓ₁ → RawLevel ℓ₂}
    {sub : Array KExpr} {σ : Subst ζ ℓ₂ m n}
    (hfls : fls.size = ℓ₁)
    (hdfls : ∀ j : Fin ℓ₁, FLevel.Denotes (fls[j.val]'(hfls.symm ▸ j.isLt)) (rls j))
    (hsub : sub.size = m)
    (hdsub : ∀ i : Fin m, KExpr.Denotes E ℓ₂ n (sub[i.val]'(hsub.symm ▸ i.isLt)) (σ i)) :
    ∀ k : Nat, ∀ {c : Nat} {e : KExpr} {e' : Expr ζ ℓ₁ (m + c)}, sizeOf e = k →
      KExpr.Denotes E ℓ₁ (m + c) e e' →
      KExpr.Denotes E ℓ₂ (n + c) (e.instSubst fls sub c)
        (Expr.subst (σ.liftN c) (e'.instL fun j => (⟦rls j⟧ : Level ℓ₂))) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro c e e' hsz he
    have recCall : ∀ {c' : Nat} {d : KExpr} {d' : Expr ζ ℓ₁ (m + c')},
        sizeOf d < sizeOf e → KExpr.Denotes E ℓ₁ (m + c') d d' →
        KExpr.Denotes E ℓ₂ (n + c') (d.instSubst fls sub c')
          (Expr.subst (σ.liftN c') (d'.instL fun j => (⟦rls j⟧ : Level ℓ₂))) :=
      fun {c' d d'} hlt hd => ih (sizeOf d) (hsz ▸ hlt) rfl hd
    match e, he with
    | .bvar idx, .bvar hlt => exact instSubst_denotes_bvar hsub hdsub hlt
    | .sort fl, .sort hl =>
      rw [KExpr.instSubst]; dsimp only [Expr.instL, Expr.subst]; rw [level_inst_mk]
      exact .sort (hl.inst hfls hdfls)
    | .const pos ls, .const hlu hszc hls =>
      rw [KExpr.instSubst]; dsimp only [Expr.instL, Expr.subst]; rw [mk_inst_fn]
      exact .const hlu (by simpa using hszc) (fun j => by
        simp only [Array.getElem_map]
        exact (hls j).inst hfls hdfls)
    | .head _, .head hd =>
      rw [KExpr.instSubst]
      change KExpr.Denotes E ℓ₂ (n + c) _ (Expr.subst _ ((_ : Expr ζ ℓ₁ _){fun j => (⟦rls j⟧ : Level ℓ₂)}))
      rw [Expr.wkClosed_instL, Expr.wkClosed_subst, ← HeadSpec.term_instL]
      exact .head (hd.instL hfls hdfls)
    | .ind .., he => exact instSubst_denotes_ind hfls hdfls recCall he
    | .ctor .., he => exact instSubst_denotes_ctor hfls hdfls recCall he
    | .recr .., he => exact instSubst_denotes_recr hfls hdfls recCall he
    | .quot _ _ _ _, .quot hlu hl hα hr =>
      rw [KExpr.instSubst]; dsimp only [Expr.instL, Expr.subst]; rw [level_inst_mk]
      exact .quot hlu (hl.inst hfls hdfls)
        (recCall (by simp only [KExpr.quot.sizeOf_spec]; omega) hα)
        (recCall (by simp only [KExpr.quot.sizeOf_spec]; omega) hr)
    | .quotMk _ _ _ _ _, .quotMk hlu hl hα hr ha =>
      rw [KExpr.instSubst]; dsimp only [Expr.instL, Expr.subst]; rw [level_inst_mk]
      exact .quotMk hlu (hl.inst hfls hdfls)
        (recCall (by simp only [KExpr.quotMk.sizeOf_spec]; omega) hα)
        (recCall (by simp only [KExpr.quotMk.sizeOf_spec]; omega) hr)
        (recCall (by simp only [KExpr.quotMk.sizeOf_spec]; omega) ha)
    | .quotLift _ _ _ _ _ _ _ _ _, .quotLift hlu hl₁ hl₂ hα hr hβ hf hh ha =>
      rw [KExpr.instSubst]; dsimp only [Expr.instL, Expr.subst]; rw [level_inst_mk, level_inst_mk]
      exact .quotLift hlu (hl₁.inst hfls hdfls) (hl₂.inst hfls hdfls)
        (recCall (by simp only [KExpr.quotLift.sizeOf_spec]; omega) hα)
        (recCall (by simp only [KExpr.quotLift.sizeOf_spec]; omega) hr)
        (recCall (by simp only [KExpr.quotLift.sizeOf_spec]; omega) hβ)
        (recCall (by simp only [KExpr.quotLift.sizeOf_spec]; omega) hf)
        (recCall (by simp only [KExpr.quotLift.sizeOf_spec]; omega) hh)
        (recCall (by simp only [KExpr.quotLift.sizeOf_spec]; omega) ha)
    | .quotInd _ _ _ _ _ _ _, .quotInd hlu hl hα hr hβ hf ha =>
      rw [KExpr.instSubst]; dsimp only [Expr.instL, Expr.subst]; rw [level_inst_mk]
      exact .quotInd hlu (hl.inst hfls hdfls)
        (recCall (by simp only [KExpr.quotInd.sizeOf_spec]; omega) hα)
        (recCall (by simp only [KExpr.quotInd.sizeOf_spec]; omega) hr)
        (recCall (by simp only [KExpr.quotInd.sizeOf_spec]; omega) hβ)
        (recCall (by simp only [KExpr.quotInd.sizeOf_spec]; omega) hf)
        (recCall (by simp only [KExpr.quotInd.sizeOf_spec]; omega) ha)
    | .natLit _ num, @KExpr.Denotes.natLit _ _ _ _ _ _ ηNat hlu =>
      rw [KExpr.instSubst]
      rw [show Expr.instL (fun j => (⟦rls j⟧ : Level ℓ₂)) (Expr.natLit ηNat num) = Expr.natLit ηNat num from
        Expr.natLit_instL _ ηNat num, Expr.natLit_subst]
      exact KExpr.Denotes.natLit hlu
    | .strLit _ str, @KExpr.Denotes.strLit _ _ _ _ _ _ ηNat ηList ηChar ηOfNat ηOfList hN hL hC hON hOL =>
      rw [KExpr.instSubst]
      rw [strLit_instL_subst ηNat ηList ηChar ηOfNat ηOfList str]
      exact KExpr.Denotes.strLit hN hL hC hON hOL
    | .proj _ _ _ _ _, @KExpr.Denotes.proj _ _ _ _ _ _ _ _ η ηU hs _ hi _ _ _ _ _ _ _ hluU hlu hfi hOK hd =>
      rw [KExpr.instSubst]
      rw [show Expr.instL (fun j => (⟦rls j⟧ : Level ℓ₂)) (canonicalProjTerm E η ηU ⟨_, hs⟩ _ hi _ _ _ _ _) =
          canonicalProjTerm E η ηU ⟨_, hs⟩ _ hi _ _ _ _ _ from canonicalProjTerm_instL ..,
        canonicalProjTerm_subst]
      exact .proj hs hi hluU hlu hfi (hOK.instL _)
        (recCall (by simp only [KExpr.proj.sizeOf_spec]; omega) hd)
    | .app _ _, .app hf ha =>
      rw [KExpr.instSubst]; dsimp only [Expr.instL, Expr.subst]
      exact .app
        (recCall (by simp only [KExpr.app.sizeOf_spec]; omega) hf)
        (recCall (by simp only [KExpr.app.sizeOf_spec]; omega) ha)
    | .lam _ _, .lam ht hb =>
      rw [KExpr.instSubst]; dsimp only [Expr.instL, Expr.subst]
      exact .lam
        (recCall (by simp only [KExpr.lam.sizeOf_spec]; omega) ht)
        (recCall (c' := c + 1) (by simp only [KExpr.lam.sizeOf_spec]; omega) hb)
    | .forallE _ _, .forallE ht hb =>
      rw [KExpr.instSubst]; dsimp only [Expr.instL, Expr.subst]
      exact .forallE
        (recCall (by simp only [KExpr.forallE.sizeOf_spec]; omega) ht)
        (recCall (c' := c + 1) (by simp only [KExpr.forallE.sizeOf_spec]; omega) hb)
    | .letE _ _ _, .letE ht hv hb =>
      rw [KExpr.instSubst]; dsimp only [Expr.instL, Expr.subst]
      exact .letE
        (recCall (by simp only [KExpr.letE.sizeOf_spec]; omega) ht)
        (recCall (by simp only [KExpr.letE.sizeOf_spec]; omega) hv)
        (recCall (c' := c + 1) (by simp only [KExpr.letE.sizeOf_spec]; omega) hb)

theorem KExpr.instSubst_denotes {ζ : Sigs} {E : Env ζ} {ℓ₁ ℓ₂ m n c : Nat}
    {fls : Array FLevel} {rls : Fin ℓ₁ → RawLevel ℓ₂}
    {sub : Array KExpr} {σ : Subst ζ ℓ₂ m n}
    {e : KExpr} {e' : Expr ζ ℓ₁ (m + c)}
    (hfls : fls.size = ℓ₁)
    (hdfls : ∀ j : Fin ℓ₁, FLevel.Denotes (fls[j.val]'(hfls.symm ▸ j.isLt)) (rls j))
    (hsub : sub.size = m)
    (hdsub : ∀ i : Fin m, KExpr.Denotes E ℓ₂ n (sub[i.val]'(hsub.symm ▸ i.isLt)) (σ i))
    (he : KExpr.Denotes E ℓ₁ (m + c) e e') :
    KExpr.Denotes E ℓ₂ (n + c) (e.instSubst fls sub c)
      (Expr.subst (σ.liftN c) (e'.instL fun j => (⟦rls j⟧ : Level ℓ₂))) :=
  instSubst_denotes_aux hfls hdfls hsub hdsub (sizeOf e) rfl he

/-! ### Pure `KExpr` combinators (`kApps`, `kApplyBound`, `kBlockVars`, `kPiTele`, `kLamTele`) -/

/-- Apply `f` to an array of arguments left-to-right. -/
def kApps (f : KExpr) (args : Array KExpr) : KExpr :=
  Fin.foldl args.size (fun acc i => .app acc args[i]) f

/-- Apply `f` to `k` innermost bound variables: `((f (bvar (k-1))) ... (bvar 0))`. -/
def kApplyBound (f : KExpr) (k : Nat) : KExpr :=
  Fin.foldl k (fun acc i => .app acc (.bvar (k - 1 - i.val))) f

/-- `bvar` referencing a block of `count` variables located at de Bruijn offset `base`
(index `0` is outermost at `base + count - 1`, index `count - 1` is innermost at `base`). -/
def kBlockVars (base count : Nat) : Array KExpr :=
  Array.ofFn fun i : Fin count => .bvar (base + (count - 1 - i.val))

/-- Wrap `body` in a `forallE` telescope `ts[0], ..., ts[m-1]`. -/
def kPiTele (ts : Array KExpr) (body : KExpr) : KExpr :=
  Fin.foldr ts.size (fun i acc => .forallE ts[i] acc) body

/-- Wrap `body` in a `lam` telescope `ts[0], ..., ts[m-1]`. -/
def kLamTele (ts : Array KExpr) (body : KExpr) : KExpr :=
  Fin.foldr ts.size (fun i acc => .lam ts[i] acc) body

theorem kApps_denotes {ζ : Sigs} {E : Env ζ} {ℓ k m : Nat}
    {kf : KExpr} {kargs : Array KExpr} {f : Expr ζ ℓ k} {args : Fin m → Expr ζ ℓ k}
    (hf : KExpr.Denotes E ℓ k kf f)
    (hsz : kargs.size = m)
    (hargs : ∀ i : Fin m, KExpr.Denotes E ℓ k (kargs[i.val]'(hsz.symm ▸ i.isLt)) (args i)) :
    KExpr.Denotes E ℓ k (kApps kf kargs) (f.apps args) := by
  unfold kApps
  have hgo : ∀ (j : Nat) (hj : j ≤ m),
      KExpr.Denotes E ℓ k
        (Fin.foldl j (fun acc i => .app acc (kargs[i.val]'(by omega))) kf)
        (f.apps (k := j) (fun i => args (i.castLE hj))) := by
    intro j hj
    induction j with
    | zero =>
      simp only [Fin.foldl_zero, Expr.apps_zero]
      exact hf
    | succ j ih =>
      rw [Fin.foldl_succ_last, Expr.apps_last]
      exact .app (ih (by omega)) (hargs ⟨j, hj⟩)
  have h := hgo m (Nat.le_refl m)
  subst hsz
  exact h

theorem kApplyBound_denotes {ζ : Sigs} {E : Env ζ} {ℓ k a : Nat}
    {kf : KExpr} {f : Expr ζ ℓ k}
    (hf : KExpr.Denotes E ℓ (k + a) kf (f.wkN a)) :
    KExpr.Denotes E ℓ (k + a) (kApplyBound kf a) (f.applyBound a) := by
  rw [Expr.applyBound_eq_apps]
  unfold kApplyBound
  have hgo : ∀ (j : Nat) (hj : j ≤ a),
      KExpr.Denotes E ℓ (k + a)
        (Fin.foldl j (fun acc i => .app acc (.bvar (a - 1 - i.val))) kf)
        ((f.wkN a).apps (k := j) (fun i => .var (Fin.natAdd k (i.castLE hj)))) := by
    intro j hj
    induction j with
    | zero =>
      simp only [Fin.foldl_zero, Expr.apps_zero]
      exact hf
    | succ j ih =>
      rw [Fin.foldl_succ_last, Expr.apps_last]
      refine .app (ih (by omega)) ?_
      have hfin : (Fin.natAdd k (Fin.castLE hj (Fin.last j)) : Var (k + a)) =
          ⟨k + a - 1 - (a - 1 - j), by omega⟩ := Fin.ext (by simp; omega)
      rw [hfin]
      exact .bvar (by omega)
  exact hgo a (Nat.le_refl a)

theorem kBlockVars_denotes {ζ : Sigs} {E : Env ζ} {ℓ k base count : Nat}
    (hbound : base + count ≤ k) (i : Fin count) :
    KExpr.Denotes E ℓ k ((kBlockVars base count)[i.val]'(by simp [kBlockVars]))
      (.var ⟨k - base - count + i.val, by omega⟩) := by
  simp only [kBlockVars, Array.getElem_ofFn]
  have hfin : (⟨k - base - count + i.val, by omega⟩ : Var k) =
      ⟨k - 1 - (base + (count - 1 - i.val)), by omega⟩ := Fin.ext (by simp; omega)
  rw [hfin]
  exact .bvar (by omega)

theorem kPiTele_denotes {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {kt : Array KExpr} {Δ : Ctx ζ ℓ a b} {kbody : KExpr} {body : Expr ζ ℓ b}
    (hΔ : KTele.Denotes E ℓ a b kt Δ)
    (hbody : KExpr.Denotes E ℓ b kbody body) :
    KExpr.Denotes E ℓ a (kPiTele kt kbody) (Δ.pi body) := by
  unfold kPiTele
  have hgo : ∀ (m : Nat) (Δ' : Ctx ζ ℓ a (a + m)) (kbody' : KExpr) (body' : Expr ζ ℓ (a + m)),
      (hm : m ≤ kt.size) →
      (∀ (j : Nat) (hj : j < m),
        KExpr.Denotes E ℓ (a + j) (kt[j]'(by omega))
          (Δ'.entry (Nat.le_add_right a j) (by omega))) →
      KExpr.Denotes E ℓ (a + m) kbody' body' →
      KExpr.Denotes E ℓ a
        (Fin.foldr m (fun i acc => .forallE (kt[i.val]'(by omega)) acc) kbody')
        (Δ'.pi body') := by
    intro m Δ'
    induction Δ' using Tele.addInduction with
    | nil =>
      intro kbody' body' _ _ hb
      simpa [Fin.foldr_zero, Ctx.pi] using hb
    | snoc m Δ' t ih =>
      intro kbody' body' hm hent hb
      rw [Fin.foldr_succ_last]
      have hlast : KExpr.Denotes E ℓ (a + m) (kt[m]'(by omega)) t := by
        simpa [Ctx.entry] using hent m (Nat.lt_succ_self m)
      exact ih (.forallE (kt[m]'(by omega)) kbody') (.forallE t body') (by omega)
        (fun j hj => by
          have h := hent j (Nat.lt_succ_of_lt hj)
          have hne : j ≠ m := by omega
          simpa [Ctx.entry, hne] using h)
        (.forallE hlast hb)
  have hle : a ≤ b := Δ.le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hsz : kt.size = m := by have := hΔ.size; omega
  have h := hgo m Δ kbody body (by omega)
    (fun j hj => by simpa [Nat.add_sub_cancel_left] using hΔ.entries j (by omega))
    hbody
  subst hsz
  exact h

theorem kLamTele_denotes {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {kt : Array KExpr} {Δ : Ctx ζ ℓ a b} {kbody : KExpr} {body : Expr ζ ℓ b}
    (hΔ : KTele.Denotes E ℓ a b kt Δ)
    (hbody : KExpr.Denotes E ℓ b kbody body) :
    KExpr.Denotes E ℓ a (kLamTele kt kbody) (Ctx.lam body Δ) := by
  unfold kLamTele
  have hgo : ∀ (m : Nat) (Δ' : Ctx ζ ℓ a (a + m)) (kbody' : KExpr) (body' : Expr ζ ℓ (a + m)),
      (hm : m ≤ kt.size) →
      (∀ (j : Nat) (hj : j < m),
        KExpr.Denotes E ℓ (a + j) (kt[j]'(by omega))
          (Δ'.entry (Nat.le_add_right a j) (by omega))) →
      KExpr.Denotes E ℓ (a + m) kbody' body' →
      KExpr.Denotes E ℓ a
        (Fin.foldr m (fun i acc => .lam (kt[i.val]'(by omega)) acc) kbody')
        (Ctx.lam body' Δ') := by
    intro m Δ'
    induction Δ' using Tele.addInduction with
    | nil =>
      intro kbody' body' _ _ hb
      simpa [Fin.foldr_zero, Ctx.lam] using hb
    | snoc m Δ' t ih =>
      intro kbody' body' hm hent hb
      rw [Fin.foldr_succ_last]
      have hlast : KExpr.Denotes E ℓ (a + m) (kt[m]'(by omega)) t := by
        simpa [Ctx.entry] using hent m (Nat.lt_succ_self m)
      exact ih (.lam (kt[m]'(by omega)) kbody') (.lam t body') (by omega)
        (fun j hj => by
          have h := hent j (Nat.lt_succ_of_lt hj)
          have hne : j ≠ m := by omega
          simpa [Ctx.entry, hne] using h)
        (.lam hlast hb)
  have hle : a ≤ b := Δ.le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hsz : kt.size = m := by have := hΔ.size; omega
  have h := hgo m Δ kbody body (by omega)
    (fun j hj => by simpa [Nat.add_sub_cancel_left] using hΔ.entries j (by omega))
    hbody
  subst hsz
  exact h

/-! ### Pure `KExpr` builders for inductive/quotient types and iota induction hypotheses -/

/-- Pure `KExpr` for a primary or auxiliary `iotaIH` closure.
Evaluated in `VEnv.mk (ls.push l) (fieldsRev ++ psRev ++ [r] ++ minsRev ++ msRev)`:
- `bvar 0 .. arity - 1`: inner binders of `tele`
- `bvar arity .. arity + nfieldVars - 1`: field vars (`fds` for primary; `recFds ++ fds` for aux)
- `bvar (arity + nfieldVars) .. + nparams`: `ps`
- `bvar (arity + nfieldVars + nparams)`: recursive field value `r`
- `bvar (arity + nfieldVars + nparams + 1) .. + nmins`: `mins`
- `bvar (arity + nfieldVars + nparams + 1 + nmins) .. + nms`: `ms`
Level params `0 .. nlevels - 1` = `ls`, level param `nlevels` = `l`. -/
def mkRecIHExpr (pos nlevels nparams nms nmins nfieldVars : Nat)
    (target : Sum Nat Nat) (tele indices : Array KExpr) : KExpr :=
  let arity := tele.size
  let psBase := arity + nfieldVars
  let rIdx := psBase + nparams
  let minsBase := rIdx + 1
  let msBase := minsBase + nmins
  let psVars := kBlockVars psBase nparams
  let msVars := kBlockVars msBase nms
  let minsVars := kBlockVars minsBase nmins
  let body := KExpr.recr pos target (FLevel.params nlevels) (.param nlevels)
    psVars msVars minsVars indices (kApplyBound (.bvar rIdx) arity)
  kLamTele tele body

/-- Pure `KExpr` for `Inductive.sortType` with params `ps` and indices `is`. -/
def kSortTypeExpr (pos : Nat) (kI : KInductive) (target : Sum Nat Nat)
    (fls : Array FLevel) (ps is : Array KExpr) : KExpr :=
  match target with
  | .inl s₀ => .ind pos s₀ fls ps is
  | .inr a =>
      if h : a < kI.auxSorts.size then
        let kaux := kI.auxSorts[a]
        .ind kaux.containerPos kaux.sort (kaux.levels.map (·.inst fls))
          (kaux.params.map (·.instSubst fls ps 0)) is
      else .sort .zero

/-- Pure `KExpr` for `RecField.instantiatedType` evaluated in `VEnv.mk ls (fdsRev ++ psRev)`
(scope `k = nparams + nfields`, level scope `nlevels`). -/
def kRecFieldTypeExpr (pos : Nat) (kI : KInductive) (nfields : Nat) (krf : KRecField) : KExpr :=
  let arity := krf.tele.size
  let nparams := kI.params.size
  let psVars := kBlockVars (arity + nfields) nparams
  let ret :=
    match krf.target with
    | .inl s₀ => .ind pos s₀ (FLevel.params kI.nlevels) psVars krf.indices
    | .inr a =>
        if h : a < kI.auxSorts.size then
          let kaux := kI.auxSorts[a]
          .ind kaux.containerPos kaux.sort kaux.levels
            (kaux.params.map (·.lift 0 (arity + nfields))) krf.indices
        else .sort .zero
  kPiTele krf.tele ret

/-- Pure `KExpr` for `Inductive.motiveType` (and `Env.allMotiveType` for both primary and aux sorts).
Evaluated in `VEnv.mk (ls.push l) psRev` (scope `nparams`, level scope `nlevels + 1`). -/
def kMotiveTypeExpr (pos s nlevels nparams : Nat) (idxTele : Array KExpr) : KExpr :=
  let nidx := idxTele.size
  let majTy := KExpr.ind pos s (FLevel.params nlevels)
    (kBlockVars nidx nparams) (kBlockVars 0 nidx)
  kPiTele idxTele (.forallE majTy (.sort (.param nlevels)))

/-- Lift a telescope of `KExpr`s by `d` free variables (entry `j` uses cutoff `j`). -/
def kTeleLift (ts : Array KExpr) (d : Nat) : Array KExpr :=
  Array.ofFn fun j : Fin ts.size => ts[j].lift j.val d

/-- Pure `KExpr` for `Env.allCaseFnType` on a primary constructor `(s₀, c)`.
Evaluated in `VEnv.mk ls (psRev ++ msRev)` (scope `nmotives + nparams`, level scope `nlevels`). -/
def kPrimaryCaseFnTypeExpr (pos s₀ c : Nat) (kI : KInductive) : KExpr :=
  if h : s₀ < kI.ctors.size then
    if hc : c < kI.ctors[s₀].size then
      let kc := kI.ctors[s₀][c]
      let nparams := kI.params.size
      let nfields := kc.ordinary.size
      let nrec := kc.recursive.size
      let nmotives := kI.motiveCount
      let ordTys := kc.ordinary.map (·.type)
      let recTys := Array.ofFn fun r : Fin nrec =>
        (kRecFieldTypeExpr pos kI nfields kc.recursive[r]).lift 0 r.val
      let ihTys := Array.ofFn fun r : Fin nrec =>
        let krf := kc.recursive[r]
        let arity := krf.tele.size
        let shift := nrec + r.val
        let mIdx := arity + r.val + nrec + nfields + nparams + (nmotives - 1 - kI.motiveIdx krf.target)
        let rIdx := arity + r.val + (nrec - 1 - r.val)
        let tele := kTeleLift krf.tele shift
        let idxs := krf.indices.map (·.lift arity shift)
        kPiTele tele (.app (kApps (.bvar mIdx) idxs) (kApplyBound (.bvar rIdx) arity))
      let retMotive := nrec + nrec + nfields + nparams + (nmotives - 1 - s₀)
      let retIdxs := kc.targetIndices.map (·.lift 0 (nrec + nrec))
      let retCtor := KExpr.ctor pos s₀ c (FLevel.params kI.nlevels)
        (kBlockVars (nrec + nrec + nfields) nparams)
        (kBlockVars (nrec + nrec) nfields)
        (kBlockVars nrec nrec)
      let ret := KExpr.app (kApps (.bvar retMotive) retIdxs) retCtor
      kPiTele ordTys (kPiTele recTys (kPiTele ihTys ret))
    else .sort .zero
  else .sort .zero

/-- Pure `KExpr` for `Env.allCaseFnType` on an auxiliary constructor `(a, c)`.
Evaluated in `VEnv.mk ls (psRev ++ msRev)` (scope `nmotives + nparams`, level scope `nlevels`). -/
def kAuxCaseFnTypeExpr (kE : KEnv) (_pos a c : Nat) (kI : KInductive) : KExpr :=
  if ha : a < kI.auxSorts.size then
    let kaux := kI.auxSorts[a]
    match kE[kaux.containerPos]? with
    | some (.inductive kIa) =>
      if hcs : kaux.sort < kIa.ctors.size then
        if hc : c < kIa.ctors[kaux.sort].size ∧ c < kaux.ctors.size then
          let kcA := kIa.ctors[kaux.sort][c]
          let kac := kaux.ctors[c]
          let nparams := kI.params.size
          let nfields := kcA.ordinary.size
          let nrec := kcA.recursive.size
          let nIhs := kac.ihFieldPos.size
          let nmotives := kI.motiveCount
          let ordTys := Array.ofFn fun f : Fin nfields =>
            kcA.ordinary[f].type.instSubst kaux.levels kaux.params f.val
          let recTys := Array.ofFn fun r : Fin nrec =>
            ((kRecFieldTypeExpr kaux.containerPos kIa nfields kcA.recursive[r]).instSubst
              kaux.levels kaux.params nfields).lift 0 r.val
          let ihTys := Array.ofFn fun r : Fin nIhs =>
            let arity := (kac.ihTele[r]?.map Array.size).getD 0
            let target := kac.ihTarget[r]?.getD (.inl 0)
            let fieldPos := kac.ihFieldPos[r]
            let tele := kTeleLift (kac.ihTele[r]?.getD #[]) r.val
            let idxs := (kac.ihIndices[r]?.getD #[]).map (·.lift arity r.val)
            let mIdx := arity + r.val + nrec + nfields + nparams + (nmotives - 1 - kI.motiveIdx target)
            let fIdx := arity + r.val + (nfields + nrec - 1 - fieldPos)
            kPiTele tele (.app (kApps (.bvar mIdx) idxs) (kApplyBound (.bvar fIdx) arity))
          let retMotive := nIhs + nrec + nfields + nparams + (nmotives - 1 - kI.motiveIdx (.inr a))
          let retIdxs := kcA.targetIndices.map fun ti =>
            (ti.instSubst kaux.levels kaux.params nfields).lift 0 (nrec + nIhs)
          let retCtor := KExpr.ctor kaux.containerPos kaux.sort c kaux.levels
            (kaux.params.map (·.lift 0 (nfields + nrec + nIhs)))
            (kBlockVars (nrec + nIhs) nfields)
            (kBlockVars nIhs nrec)
          let ret := KExpr.app (kApps (.bvar retMotive) retIdxs) retCtor
          kPiTele ordTys (kPiTele recTys (kPiTele ihTys ret))
        else .sort .zero
      else .sort .zero
    | _ => .sort .zero
  else .sort .zero

/-- Pure `KExpr` for `IsStructure.projTerm` used during readback (`quote`). -/
def kQuoteStructProj (pos : Nat) (kI : KInductive) (fls : Array FLevel) (qps : Array KExpr)
    (f : Nat) (qmaj : KExpr) : KExpr :=
  if h1 : 0 < kI.ctors.size then
    if h2 : 0 < kI.ctors[0].size then
      let kc := kI.ctors[0][0]
      let u := (kc.ordinary[f]?.map KField.level |>.getD FLevel.zero).inst fls
      let qpsWk := qps.map (·.lift 0 1)
      let prevProjs := Array.ofFn fun i : Fin f =>
        kQuoteStructProj pos kI fls qpsWk i.val (.bvar 0)
      let motiveBody :=
        (kc.ordinary[f]?.map KField.type |>.getD (KExpr.sort .zero)).instSubst fls (qpsWk ++ prevProjs) 0
      let motive := KExpr.lam (.ind pos 0 fls qps #[]) motiveBody
      let ordTele := Array.ofFn fun j : Fin kc.ordinary.size =>
        kc.ordinary[j].type.instSubst fls qps j.val
      let caseFn := kLamTele ordTele (.bvar (kc.ordinary.size - 1 - f))
      .recr pos (.inl 0) fls u qps #[motive] #[caseFn] #[] qmaj
    else qmaj
  else qmaj
termination_by f

/-- Pure `KExpr` for `Quot.relType α` evaluated in `VEnv.mk #[l] [α]`: `α → α → Prop`. -/
def kQuotRelTypeExpr : KExpr :=
  .forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))

/-- Pure `KExpr` for `Quot.motiveType η l α r` evaluated in `VEnv.mk #[l] [r, α]`:
`Quot α r → Prop`. -/
def kQuotMotiveTypeExpr (qPos : Nat) : KExpr :=
  .forallE (.quot qPos (.param 0) (.bvar 1) (.bvar 0)) (.sort .zero)

/-- Pure `KExpr` for `Quot.minorType η l α r β` evaluated in `VEnv.mk #[l] [β, r, α]`:
`∀ a : α, β (Quot.mk α r a)`. -/
def kQuotMinorTypeExpr (qPos : Nat) : KExpr :=
  .forallE (.bvar 2)
    (.app (.bvar 1) (.quotMk qPos (.param 0) (.bvar 3) (.bvar 2) (.bvar 0)))

/-- Pure `KExpr` for `Quot.compatType eqHead l₂ α r β f` evaluated in `VEnv.mk #[l₁, l₂] [f, β, r, α]`:
`∀ a b : α, r a b → Eq.{l₂} β (f a) (f b)`. -/
def kQuotCompatTypeExpr (eqPos : Nat) : KExpr :=
  .forallE (.bvar 3)
    (.forallE (.bvar 4)
      (.forallE (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
        (.ind eqPos 0 #[.param 1]
          #[.bvar 4, .app (.bvar 3) (.bvar 2)]
          #[.app (.bvar 3) (.bvar 1)])))

/-- Pure `KExpr` for `∀ x : α, β` (non-dependent function type) evaluated in `VEnv.mk #[] [β, α]`. -/
def kArrowExpr : KExpr :=
  .forallE (.bvar 1) (.bvar 1)

/-! ### Denotation lemmas for quotient/arrow/rec/proj `KExpr` builders -/

theorem kArrowExpr_denotes {ζ : Sigs} {E : Env ζ} :
    KExpr.Denotes E 0 2 kArrowExpr (.forallE (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)) :=
  .forallE (.bvar (by omega)) (.bvar (by omega))

theorem kQuotRelTypeExpr_denotes {ζ : Sigs} {E : Env ζ} :
    KExpr.Denotes E 1 1 kQuotRelTypeExpr (Quot.relType (.var ⟨0, by omega⟩)) :=
  .forallE (.bvar (by omega)) (.forallE (.bvar (by omega)) (.sort .zero))

theorem kQuotMotiveTypeExpr_denotes {ζ : Sigs} {E : Env ζ} {qPos : Nat} {qr : QuotRule} {η : Head ζ (.quot qr)}
    (hlu : ζ.lookup qPos = some ⟨.quot qr, η⟩) :
    KExpr.Denotes E 1 2 (kQuotMotiveTypeExpr qPos)
      (Quot.motiveType η (.param ⟨0, by omega⟩) (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)) :=
  .forallE (.quot hlu (.param (by omega)) (.bvar (by omega)) (.bvar (by omega))) (.sort .zero)

theorem kQuotMinorTypeExpr_denotes {ζ : Sigs} {E : Env ζ} {qPos : Nat} {qr : QuotRule} {η : Head ζ (.quot qr)}
    (hlu : ζ.lookup qPos = some ⟨.quot qr, η⟩) :
    KExpr.Denotes E 1 3 (kQuotMinorTypeExpr qPos)
      (Quot.minorType η (.param ⟨0, by omega⟩)
        (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)) :=
  .forallE (.bvar (by omega))
    (.app (.bvar (by omega))
      (.quotMk hlu (.param (by omega))
        (.bvar (by omega)) (.bvar (by omega)) (.bvar (by omega))))

theorem kQuotCompatTypeExpr_denotes {ζ : Sigs} {E : Env ζ} {eqPos : Nat}
    {ηeq : Head ζ (.inductive Eq.sig)}
    (hlu : ζ.lookup eqPos = some ⟨.inductive Eq.sig, ηeq⟩) :
    KExpr.Denotes E 2 4 (kQuotCompatTypeExpr eqPos)
      (Quot.compatType ηeq (.param ⟨1, by omega⟩)
        (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩) (.var ⟨3, by omega⟩)) := by
  unfold kQuotCompatTypeExpr Quot.compatType Quot.eqApp
  apply KExpr.Denotes.forallE (.bvar (by decide))
  apply KExpr.Denotes.forallE (.bvar (by decide))
  apply KExpr.Denotes.forallE (.app (.app (.bvar (by decide)) (.bvar (by decide))) (.bvar (by decide)))
  have hlv : (![Level.param ⟨1, by omega⟩] : Fin Eq.sig.nlevels → Level 2) =
      fun _ => (⟦RawLevel.param ⟨1, by omega⟩⟧ : Level 2) := by
    funext ⟨j, hj⟩; match j, hj with | 0, _ => rfl
  rw [hlv]
  apply KExpr.Denotes.ind (by decide) hlu rfl _ rfl _ rfl _
  · intro j; match j with | ⟨0, _⟩ => exact .param (by decide)
  · intro p; match p with
    | ⟨0, _⟩ => exact .bvar (by decide)
    | ⟨1, _⟩ => exact .app (.bvar (by decide)) (.bvar (by decide))
  · intro i; match i with | ⟨0, _⟩ => exact .app (.bvar (by decide)) (.bvar (by decide))

theorem kQuoteStructProj_denotes {ζ : Sigs} {E : Env ζ} {ℓ k pos : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive} {I : Inductive ζ ι}
    {hs0 : 0 < ι.nsorts} {hc0 : 0 < ι.nctors ⟨0, hs0⟩}
    (hns1 : ι.nsorts = 1)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI I)
    (hst : I.IsStructure ⟨0, hs0⟩ ⟨0, hc0⟩)
    {fls : Array FLevel} {rls : Fin ι.nlevels → RawLevel ℓ}
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    {qps : Array KExpr} {ps' : Fin ι.nparams → Expr ζ ℓ k}
    (hps : qps.size = ι.nparams)
    (hdps : ∀ p : Fin ι.nparams, KExpr.Denotes E ℓ k (qps[p.val]'(hps.symm ▸ p.isLt)) (ps' p))
    (f : Fin (ι.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).nfields)
    {qmaj : KExpr} {maj' : Expr ζ ℓ k}
    (hdmaj : KExpr.Denotes E ℓ k qmaj maj') :
    KExpr.Denotes E ℓ k (kQuoteStructProj pos kI fls qps f.val qmaj)
      (hst.projTerm η (fun j => ⟦rls j⟧) ps' f maj') := by
  suffices hgo : ∀ (fv : Nat) (hf : fv < (ι.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).nfields)
      {k : Nat} {qps : Array KExpr} {ps' : Fin ι.nparams → Expr ζ ℓ k}
      (hps : qps.size = ι.nparams)
      (hdps : ∀ p : Fin ι.nparams, KExpr.Denotes E ℓ k (qps[p.val]'(hps.symm ▸ p.isLt)) (ps' p))
      {qmaj : KExpr} {maj' : Expr ζ ℓ k}
      (hdmaj : KExpr.Denotes E ℓ k qmaj maj'),
      KExpr.Denotes E ℓ k (kQuoteStructProj pos kI fls qps fv qmaj)
        (hst.projTerm η (fun j => ⟦rls j⟧) ps' ⟨fv, hf⟩ maj') by
    exact hgo f.val f.isLt hps hdps hdmaj
  intro fv
  induction fv using Nat.strongRecOn with
  | ind fv ih =>
    intro hf k qps ps' hps hdps qmaj maj' hdmaj
    let f : Fin (ι.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).nfields := ⟨fv, hf⟩
    unfold kQuoteStructProj
    have h1 : 0 < kI.ctors.size := by rw [hden.ctorsSize]; exact hs0
    have h2 : 0 < kI.ctors[0].size := by
      have := hden.ctorsRow ⟨0, hs0⟩
      exact this.symm ▸ hc0
    simp only [h1, h2, ↓reduceDIte]
    rw [hst.projTerm_eq_recr]
    have hcden := hden.ctors ⟨0, hs0⟩ ⟨0, hc0⟩
    have hf_lt : f.val < kI.ctors[0][0].ordinary.size := by rw [hcden.ordinarySize]; exact f.isLt
    obtain ⟨rlu, hrlu, hequ⟩ := (hcden.ordinary f).level
    have hlu_inst : FLevel.Denotes
        ((kI.ctors[0][0].ordinary[f.val]?.map KField.level |>.getD FLevel.zero).inst fls)
        rlu{rls} := by
      simp only [Array.getElem?_eq_getElem hf_lt, Option.map_some, Option.getD_some]
      exact hrlu.inst hls hdls
    have hequ' : ((I.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).ordinary f).level{fun j => (⟦rls j⟧ : Level ℓ)} = ⟦rlu{rls}⟧ := by
      rw [← hequ, Level.mk_inst rls rlu]
    rw [hequ']
    have hnc1 : ι.nctors ⟨0, hs0⟩ = 1 := by
      have hle : ∀ c : Fin (ι.nctors ⟨0, hs0⟩), c.val = 0 := fun c => congrArg Fin.val (hst.ctor_unique c)
      by_contra hne
      have hge : 1 < ι.nctors ⟨0, hs0⟩ := by omega
      exact absurd (hle ⟨1, hge⟩) (by simp)
    have hmotive : KExpr.Denotes E ℓ k
        (KExpr.lam (.ind pos 0 fls qps #[])
          ((kI.ctors[0][0].ordinary[f.val]?.map KField.type |>.getD (KExpr.sort .zero)).instSubst fls
            (qps.map (·.lift 0 1) ++
              Array.ofFn fun i : Fin f.val =>
                kQuoteStructProj pos kI fls (qps.map (·.lift 0 1)) i.val (.bvar 0)) 0))
        (hst.projectionMotives η (fun j => ⟦rls j⟧) ps' f maj' (.inl ⟨0, hs0⟩)) := by
      rw [hst.projectionMotives_self, hst.projType_eq_projTypeWith]
      refine .lam (.ind hs0 hlu hls hdls hps hdps (by simp [Fin.eq_zero_of_isEmpty hst.no_indices])
        (fun i => hst.no_indices.elim i)) ?_
      simp only [Array.getElem?_eq_getElem hf_lt, Option.map_some, Option.getD_some]
      have hsub_sz : (qps.map (·.lift 0 1) ++
          Array.ofFn fun i : Fin f.val =>
            kQuoteStructProj pos kI fls (qps.map (·.lift 0 1)) i.val (.bvar 0)).size =
          ι.nparams + f.val := by
        simp [hps]
      have hsub_den : ∀ i : Fin (ι.nparams + f.val),
          KExpr.Denotes E ℓ (k + 1)
            ((qps.map (·.lift 0 1) ++
              Array.ofFn fun i : Fin f.val =>
                kQuoteStructProj pos kI fls (qps.map (·.lift 0 1)) i.val (.bvar 0))[i.val]'(
              hsub_sz.symm ▸ i.isLt))
            (Fin.append (fun p => (ps' p).wk)
              (fun prior : Fin f.val =>
                hst.projTerm η (fun j => ⟦rls j⟧) (fun p => (ps' p).wk)
                  (prior.castLE f.isLt.le) (.var (Fin.last k))) i) := by
        intro i
        cases i using Fin.addCases with
        | left p =>
          have hltp : p.val < (qps.map (·.lift 0 1)).size := by simp [hps]
          simp only [Fin.append_left, Fin.val_castAdd, Array.getElem_append_left hltp,
            Array.getElem_map]
          simpa [Expr.wkN] using KExpr.lift0_denotes (d := 1) (hdps p)
        | right j =>
          have hgep : (qps.map (·.lift 0 1)).size ≤ ι.nparams + j.val := by simp [hps]
          simp only [Fin.append_right, Fin.val_natAdd, Array.getElem_append_right hgep,
            Array.size_map, hps, Nat.add_sub_cancel_left, Array.getElem_ofFn]
          have hlast : (Expr.var (Fin.last k) : Expr ζ ℓ (k + 1)) =
              .var ⟨k + 1 - 1 - 0, by omega⟩ := by simp [Fin.last]
          exact ih j.val j.isLt (Nat.lt_trans j.isLt hf) (by simp [hps])
            (fun p => by
              simp only [Array.getElem_map]
              simpa [Expr.wkN] using KExpr.lift0_denotes (d := 1) (hdps p))
            (by rw [hlast]; exact .bvar (by omega))
      have hres := KExpr.instSubst_denotes hls hdls hsub_sz hsub_den (c := 0) (hcden.ordinary f).type
      exact hres
    have hcase : KExpr.Denotes E ℓ k
        (kLamTele (Array.ofFn fun j : Fin kI.ctors[0][0].ordinary.size =>
          kI.ctors[0][0].ordinary[j].type.instSubst fls qps j.val)
          (.bvar (kI.ctors[0][0].ordinary.size - 1 - f.val)))
        (hst.projectionCases η (fun j => ⟦rls j⟧) ps' f maj'
          (hst.projectionMotives η (fun j => ⟦rls j⟧) ps' f maj') (.inl ⟨0, hs0⟩) ⟨0, hc0⟩) := by
      rw [hst.projectionCases_self]
      have htele : KTele.Denotes E ℓ k (k + (ι.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).nfields)
          (Array.ofFn fun j : Fin kI.ctors[0][0].ordinary.size =>
            kI.ctors[0][0].ordinary[j].type.instSubst fls qps j.val)
          ((I.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).ordinaryFieldTele η (fun j => ⟦rls j⟧) ps') := by
        refine ⟨by simp [hcden.ordinarySize], fun j hj => ?_⟩
        have hj' : j < (ι.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).nfields := by omega
        simp only [Array.getElem_ofFn]
        rw [Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux_entry (f := ⟨j, hj'⟩)]
        exact KExpr.instSubst_denotes hls hdls hps hdps (c := j)
          (hcden.ordinary ⟨j, hj'⟩).type
      refine kLamTele_denotes htele ?_
      have hfin : (⟨k + (ι.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).nfields - 1 -
          (kI.ctors[0][0].ordinary.size - 1 - f.val), by rw [hcden.ordinarySize]; omega⟩ :
          Var (k + (ι.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).nfields)) =
          ⟨k + f.val, by omega⟩ := Fin.ext (by simp; rw [hcden.ordinarySize]; omega)
      have hbv : (Expr.boundVars k (ι.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).nfields 0 f :
          Expr ζ ℓ (k + (ι.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).nfields)) =
          .var ⟨k + (ι.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).nfields - 1 -
            (kI.ctors[0][0].ordinary.size - 1 - f.val), by rw [hcden.ordinarySize]; omega⟩ := by
        rw [hfin]; rfl
      rw [hbv]
      exact .bvar (by rw [hcden.ordinarySize]; omega)
    refine .recr hlu rfl hls hdls hlu_inst hps hdps
      (by simp [IndSig.motiveCount, hns1, hst.no_nested])
      (fun t => by
        cases t with
        | inr a => exact Fin.elim0 (a.cast hst.no_nested)
        | inl t =>
          have ht : t = ⟨0, hs0⟩ := Fin.ext (by have := t.isLt; omega)
          subst ht
          simpa [IndSig.motiveIdx] using hmotive)
      (by
        have hmo : ι.primaryMinorOffset 1 = 1 := by
          simp [IndSig.primaryMinorOffset, hnc1, hns1]
        have hmc : ι.minorCount = 1 := by
          unfold IndSig.minorCount
          rw [hst.no_nested, IndSig.auxMinorOffset, hns1, hmo]
        simp [hmc])
      (fun t c' => by
        cases t with
        | inr a => exact Fin.elim0 (a.cast hst.no_nested)
        | inl t =>
          have ht : t = ⟨0, hs0⟩ := Fin.ext (by have := t.isLt; omega)
          subst ht
          have hc' := hst.ctor_unique c'
          subst hc'
          simpa [IndSig.minorIdx, IndSig.primaryMinorOffset] using hcase)
      (by simp [IndSig.allNindices, Fin.eq_zero_of_isEmpty hst.no_indices])
      (fun i => hst.no_indices.elim i)
      hdmaj

/-! ### `KExpr.mentions_denotes` and `kProjMotiveBody` -/

private theorem array_attach_all_get_h {α : Type _} (xs : Array α) (p : α → Bool)
    (h : xs.attach.all (fun ⟨x, _⟩ => p x) = true) (i : Nat) (hi : i < xs.size) :
    p (xs[i]'hi) = true := by
  have hall := Array.all_eq_true.mp h i (by simp [hi])
  simpa using hall

private theorem array_attach_any_eq_iff {α : Type _} (xs : Array α) (p : α → Bool) :
    (xs.attach.any fun ⟨x, _⟩ => p x) = true ↔ ∃ (i : Nat) (hi : i < xs.size), p xs[i] = true := by
  rw [← Array.any_toList, List.any_eq_true]
  constructor
  · rintro ⟨⟨x, hx⟩, _, hpx⟩
    have hmem : x ∈ xs.toList := Array.mem_toList_iff.mpr hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    exact ⟨i, hi, hpx⟩
  · rintro ⟨i, hi, hpi⟩
    refine ⟨⟨xs[i], Array.getElem_mem hi⟩, ?_, hpi⟩
    have hmem : (⟨xs[i], Array.getElem_mem hi⟩ : { x // x ∈ xs }) ∈ xs.attach := by
      have : (⟨xs[i], Array.getElem_mem hi⟩ : { x // x ∈ xs }) = xs.attach[i]'(by simp [hi]) := by
        simp
      rw [this]; exact Array.getElem_mem _
    exact Array.mem_toList_iff.mpr hmem

private theorem array_attach_any_eq_fin_any {α : Type _} {m : Nat} (xs : Array α)
    (hsz : xs.size = m) (p : α → Bool) (q : Fin m → Bool)
    (hpq : ∀ i : Fin m, p (xs[i.val]'(hsz.symm ▸ i.isLt)) = q i) :
    (xs.attach.any fun ⟨x, _⟩ => p x) = (List.finRange m).any q := by
  apply Bool.eq_iff_iff.mpr
  rw [array_attach_any_eq_iff, List.any_eq_true]
  constructor
  · rintro ⟨i, hi, hpi⟩
    exact ⟨⟨i, hsz ▸ hi⟩, List.mem_finRange _, (hpq ⟨i, hsz ▸ hi⟩).symm.trans hpi⟩
  · rintro ⟨i, _, hqi⟩
    exact ⟨i.val, hsz.symm ▸ i.isLt, (hpq i).trans hqi⟩

private theorem exists_primaryMinorOffset_eq (ι : IndSig) :
    ∀ (k : Nat) (_hk : k ≤ ι.nsorts) {i : Nat}, i < ι.primaryMinorOffset k →
      ∃ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)), ι.primaryMinorOffset s.val + c.val = i
  | 0, _, _, hi => by simp [IndSig.primaryMinorOffset] at hi
  | k + 1, hk, i, hi => by
    have hlt : k < ι.nsorts := by omega
    simp only [IndSig.primaryMinorOffset, hlt, ↓reduceDIte] at hi
    by_cases h1 : i < ι.primaryMinorOffset k
    · exact exists_primaryMinorOffset_eq ι k (by omega) h1
    · exact ⟨⟨k, hlt⟩, ⟨i - ι.primaryMinorOffset k, by omega⟩, by simp; omega⟩

private theorem exists_auxMinorOffset_eq (ι : IndSig) :
    ∀ (k : Nat) (_hk : k ≤ ι.nnested) {i : Nat}, i < ι.auxMinorOffset k →
      ∃ (t : ι.SortIdx) (c : Fin (ι.allNctors t)), ι.minorIdx t c = i
  | 0, _, i, hi => by
    simp only [IndSig.auxMinorOffset] at hi
    obtain ⟨s, c, heq⟩ := exists_primaryMinorOffset_eq ι ι.nsorts (Nat.le_refl _) hi
    exact ⟨.inl s, c, heq⟩
  | k + 1, hk, i, hi => by
    have hlt : k < ι.nnested := by omega
    simp only [IndSig.auxMinorOffset, hlt, ↓reduceDIte] at hi
    by_cases h1 : i < ι.auxMinorOffset k
    · exact exists_auxMinorOffset_eq ι k (by omega) h1
    · refine ⟨.inr ⟨k, hlt⟩, ⟨i - ι.auxMinorOffset k, ?_⟩, by simp [IndSig.minorIdx]; omega⟩
      change i - ι.auxMinorOffset k < ι.auxNctors ⟨k, hlt⟩
      omega

private theorem natLit_mentions_false {ζ : Sigs} {ℓ k : Nat}
    (ηNat : Head ζ (.inductive Nat.sig)) (v : Var k) :
    ∀ n : Nat, (Expr.natLit ηNat n : Expr ζ ℓ k).mentions v = false
  | 0 => by simp [Expr.natLit, Expr.mentions]
  | n + 1 => by
    simp only [Expr.natLit, Expr.succ, Expr.mentions, Bool.or_eq_false_iff,
      List.any_eq_false, List.mem_finRange, true_implies]
    refine ⟨⟨fun p => Fin.elim0 p, fun f => Fin.elim0 f⟩, fun r => ?_⟩
    rcases r with ⟨rv, hrv⟩
    have hrv0 : rv = 0 := by change rv < 1 at hrv; omega
    subst hrv0
    simpa using natLit_mentions_false ηNat v n

private theorem charList_mentions_false {ζ : Sigs} {ℓ k : Nat}
    (ηNat : Head ζ (.inductive Nat.sig)) (ηList : Head ζ (.inductive List.sig))
    (ηChar : Head ζ (.inductive Char.sig)) (ηOfNat : Head ζ (.const .def 0))
    (v : Var k) : ∀ cs : List Char, (Expr.charList ηNat ηList ηChar ηOfNat cs : Expr ζ ℓ k).mentions v = false
  | [] => by simp [Expr.charList_nil, Expr.mentions]
  | c :: cs => by
    rw [Expr.charList_cons]
    simp only [Expr.mentions, Bool.or_eq_false_iff, List.any_eq_false, List.mem_finRange, true_implies]
    refine ⟨⟨fun p => ?_, fun f => ?_⟩, fun r => ?_⟩
    · rcases p with ⟨pv, hpv⟩
      have hp0 : pv = 0 := by change pv < 1 at hpv; omega
      subst hp0; simp [Expr.mentions]
    · rcases f with ⟨fv, hfv⟩
      have hf0 : fv = 0 := by change fv < 1 at hfv; omega
      subst hf0; simp [Expr.mentions, natLit_mentions_false]
    · rcases r with ⟨rv, hrv⟩
      have hr0 : rv = 0 := by change rv < 1 at hrv; omega
      subst hr0; simpa using charList_mentions_false ηNat ηList ηChar ηOfNat v cs

private theorem any_finRange_eq_false {m : Nat} {f : Fin m → Bool}
    (h : ∀ i : Fin m, f i = false) : (List.finRange m).any f = false :=
  List.any_eq_false.mpr fun i _ => by rw [h i]; decide

private theorem ren_lift_ne {a b : Nat} {ρ : Ren a b} {w : Var b}
    (hne : ∀ u : Var a, ρ u ≠ w) : ∀ u : Var (a + 1), ρ.lift u ≠ w.castSucc := by
  intro u
  cases u using Fin.lastCases with
  | last => simp [Ren.lift_last, Fin.ext_iff]; omega
  | cast u => simp [Ren.lift_castSucc, Fin.ext_iff]; exact fun h => hne u (Fin.ext h)

private theorem rename_mentions_false {ζ : Sigs} {ℓ a b : Nat} (ρ : Ren a b) (e : Expr ζ ℓ a)
    (w : Var b) (hne : ∀ u : Var a, ρ u ≠ w) : (e.rename ρ).mentions w = false := by
  induction e generalizing b with
  | var u =>
    dsimp only [Expr.rename, Expr.mentions]
    exact beq_eq_false_iff_ne.mpr (hne u)
  | sort _ | const _ _ => rfl
  | ind _ _ _ _ _ ihp ihi =>
    dsimp only [Expr.rename, Expr.mentions]
    rw [any_finRange_eq_false (fun p => ihp p ρ w hne),
      any_finRange_eq_false (fun i => ihi i ρ w hne)]; rfl
  | ctor _ _ _ _ _ _ _ ihp ihf ihr =>
    dsimp only [Expr.rename, Expr.mentions]
    rw [any_finRange_eq_false (fun p => ihp p ρ w hne),
      any_finRange_eq_false (fun f => ihf f ρ w hne),
      any_finRange_eq_false (fun r => ihr r ρ w hne)]; rfl
  | recr _ _ _ _ _ _ _ _ _ ihp ihm ihmin ihi ihmaj =>
    dsimp only [Expr.rename, Expr.mentions]
    rw [any_finRange_eq_false (fun p => ihp p ρ w hne),
      any_finRange_eq_false (fun s => ihm (.inl s) ρ w hne),
      any_finRange_eq_false (fun a => ihm (.inr a) ρ w hne),
      any_finRange_eq_false (fun s => any_finRange_eq_false (fun c => ihmin (.inl s) c ρ w hne)),
      any_finRange_eq_false (fun a => any_finRange_eq_false (fun c => ihmin (.inr a) c ρ w hne)),
      any_finRange_eq_false (fun i => ihi i ρ w hne),
      ihmaj ρ w hne]; rfl
  | quot _ _ _ _ ihα ihr =>
    dsimp only [Expr.rename, Expr.mentions]
    rw [ihα ρ w hne, ihr ρ w hne]; rfl
  | quotMk _ _ _ _ _ ihα ihr iha =>
    dsimp only [Expr.rename, Expr.mentions]
    rw [ihα ρ w hne, ihr ρ w hne, iha ρ w hne]; rfl
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    dsimp only [Expr.rename, Expr.mentions]
    rw [ihα ρ w hne, ihr ρ w hne, ihβ ρ w hne, ihf ρ w hne, ihh ρ w hne, iha ρ w hne]; rfl
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    dsimp only [Expr.rename, Expr.mentions]
    rw [ihα ρ w hne, ihr ρ w hne, ihβ ρ w hne, ihf ρ w hne, iha ρ w hne]; rfl
  | app _ _ ihf iha =>
    dsimp only [Expr.rename, Expr.mentions]
    rw [ihf ρ w hne, iha ρ w hne]; rfl
  | lam _ _ iht ihb =>
    dsimp only [Expr.rename, Expr.mentions]
    rw [iht ρ w hne, ihb ρ.lift w.castSucc (ren_lift_ne hne)]; rfl
  | forallE _ _ iht ihb =>
    dsimp only [Expr.rename, Expr.mentions]
    rw [iht ρ w hne, ihb ρ.lift w.castSucc (ren_lift_ne hne)]; rfl
  | letE _ _ _ iht ihv ihb =>
    dsimp only [Expr.rename, Expr.mentions]
    rw [iht ρ w hne, ihv ρ w hne, ihb ρ.lift w.castSucc (ren_lift_ne hne)]; rfl

private theorem wkClosed_mentions_false {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ 0) (v : Var n) :
    (e.wkClosed (n := n)).mentions v = false := by
  rw [Expr.wkClosed_eq_rename]
  exact rename_mentions_false Fin.elim0 e v fun u => u.elim0

/-- For any projection-free `KExpr`, `KExpr.mentions` agrees exactly with `Expr.mentions`. -/
theorem KExpr.mentions_denotes {ζ : Sigs} {E : Env ζ} {ℓ k : Nat} {e : KExpr} {e' : Expr ζ ℓ k}
    (hnp : e.noProj = true) (h : KExpr.Denotes E ℓ k e e')
    {idx : Nat} (hidx : idx < k) :
    e.mentions idx = e'.mentions ⟨k - 1 - idx, by omega⟩ := by
  induction h generalizing idx with
  | @bvar k i hi =>
    apply Bool.eq_iff_iff.mpr
    simp only [KExpr.mentions, Expr.mentions, beq_iff_eq, Fin.ext_iff]
    omega
  | sort _ => simp [KExpr.mentions, Expr.mentions]
  | const _ _ _ => simp [KExpr.mentions, Expr.mentions]
  | head _ => simp [KExpr.mentions, wkClosed_mentions_false]
  | ind _ _ _ _ hps _ his _ ihps ihis =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    simp only [KExpr.mentions, Expr.mentions]
    congr 1
    · exact array_attach_any_eq_fin_any _ hps _ _ fun p =>
        ihps p (array_attach_all_get_h _ _ hnp.1 _ _) hidx
    · exact array_attach_any_eq_fin_any _ his _ _ fun i =>
        ihis i (array_attach_all_get_h _ _ hnp.2 _ _) hidx
  | ctor _ _ _ _ _ hps _ hfds _ hrec _ ihps ihfds ihrec =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    simp only [KExpr.mentions, Expr.mentions]
    congr 1
    · congr 1
      · exact array_attach_any_eq_fin_any _ hps _ _ fun p =>
          ihps p (array_attach_all_get_h _ _ hnp.1.1 _ _) hidx
      · exact array_attach_any_eq_fin_any _ hfds _ _ fun f =>
          ihfds f (array_attach_all_get_h _ _ hnp.1.2 _ _) hidx
    · exact array_attach_any_eq_fin_any _ hrec _ _ fun r =>
        ihrec r (array_attach_all_get_h _ _ hnp.2 _ _) hidx
  | @recr k' _ _ ι _ _ _ _ _ fms fmins _ _ _ _ _ ms' mins' _ _ _ _ _ _ _ hps _ hms _ hmins _ his _ _
      ihps ihms ihmins ihis ihmaj =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    simp only [KExpr.mentions, Expr.mentions]
    have hp := array_attach_any_eq_fin_any _ hps _ _ fun p =>
      ihps p (array_attach_all_get_h _ _ hnp.1.1.1.1 _ _) hidx
    have hi := array_attach_any_eq_fin_any _ his _ _ fun i =>
      ihis i (array_attach_all_get_h _ _ hnp.1.2 _ _) hidx
    have hmaj := ihmaj hnp.2 hidx
    have hm : (fms.attach.any fun ⟨e, _⟩ => e.mentions idx) =
        ((List.finRange ι.nsorts).any (fun s => (ms' (.inl s)).mentions ⟨k' - 1 - idx, by omega⟩) ||
          (List.finRange ι.nnested).any (fun a => (ms' (.inr a)).mentions ⟨k' - 1 - idx, by omega⟩)) := by
      apply Bool.eq_iff_iff.mpr
      rw [array_attach_any_eq_iff]
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and]
      constructor
      · rintro ⟨i, hilt, hmi⟩
        have hlt : i < ι.nsorts + ι.nnested := by simpa [IndSig.motiveCount, hms] using hilt
        by_cases hs : i < ι.nsorts
        · left
          refine ⟨⟨i, hs⟩, ?_⟩
          have heq := ihms (.inl ⟨i, hs⟩) (array_attach_all_get_h _ _ hnp.1.1.1.2 _ _) hidx
          simpa [IndSig.motiveIdx] using heq.symm.trans hmi
        · right
          refine ⟨⟨i - ι.nsorts, by omega⟩, ?_⟩
          have heq := ihms (.inr ⟨i - ι.nsorts, by omega⟩) (array_attach_all_get_h _ _ hnp.1.1.1.2 _ _) hidx
          have hidxEq : ι.motiveIdx (.inr ⟨i - ι.nsorts, by omega⟩) = i := by
            simp [IndSig.motiveIdx]; omega
          simp only [hidxEq] at heq
          exact heq.symm.trans hmi
      · rintro (⟨s, hms'⟩ | ⟨a, hma'⟩)
        · refine ⟨ι.motiveIdx (.inl s), hms.symm ▸ ι.motiveIdx_lt (.inl s), ?_⟩
          exact (ihms (.inl s) (array_attach_all_get_h _ _ hnp.1.1.1.2 _ _) hidx).trans hms'
        · refine ⟨ι.motiveIdx (.inr a), hms.symm ▸ ι.motiveIdx_lt (.inr a), ?_⟩
          exact (ihms (.inr a) (array_attach_all_get_h _ _ hnp.1.1.1.2 _ _) hidx).trans hma'
    have hmin : (fmins.attach.any fun ⟨e, _⟩ => e.mentions idx) =
        ((List.finRange ι.nsorts).any (fun s => (List.finRange _).any fun c => (mins' (.inl s) c).mentions ⟨k' - 1 - idx, by omega⟩) ||
          (List.finRange ι.nnested).any (fun a => (List.finRange _).any fun c => (mins' (.inr a) c).mentions ⟨k' - 1 - idx, by omega⟩)) := by
      apply Bool.eq_iff_iff.mpr
      rw [array_attach_any_eq_iff]
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and]
      constructor
      · rintro ⟨i, hilt, hmi⟩
        have hlt : i < ι.minorCount := hmins ▸ hilt
        obtain ⟨t, c, hteq⟩ := exists_auxMinorOffset_eq ι ι.nnested (Nat.le_refl _) hlt
        cases t with
        | inl s =>
          left
          refine ⟨s, c, ?_⟩
          have heq := ihmins (.inl s) c (array_attach_all_get_h _ _ hnp.1.1.2 _ _) hidx
          simp only [hteq] at heq
          exact heq.symm.trans hmi
        | inr a =>
          right
          refine ⟨a, c, ?_⟩
          have heq := ihmins (.inr a) c (array_attach_all_get_h _ _ hnp.1.1.2 _ _) hidx
          simp only [hteq] at heq
          exact heq.symm.trans hmi
      · rintro (⟨s, c, hms'⟩ | ⟨a, c, hma'⟩)
        · refine ⟨ι.minorIdx (.inl s) c, hmins.symm ▸ ι.minorIdx_lt (.inl s) c, ?_⟩
          exact (ihmins (.inl s) c (array_attach_all_get_h _ _ hnp.1.1.2 _ _) hidx).trans hms'
        · refine ⟨ι.minorIdx (.inr a) c, hmins.symm ▸ ι.minorIdx_lt (.inr a) c, ?_⟩
          exact (ihmins (.inr a) c (array_attach_all_get_h _ _ hnp.1.1.2 _ _) hidx).trans hma'
    rw [hp, hi, hmaj, hm, hmin]
    simp only [Bool.or_assoc]
  | quot _ _ _ _ ihα ihr =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    simp only [KExpr.mentions, Expr.mentions, ihα hnp.1 hidx, ihr hnp.2 hidx]
  | quotMk _ _ _ _ _ ihα ihr iha =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    simp only [KExpr.mentions, Expr.mentions, ihα hnp.1.1 hidx, ihr hnp.1.2 hidx, iha hnp.2 hidx]
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    simp only [KExpr.mentions, Expr.mentions, ihα hnp.1.1.1.1.1 hidx, ihr hnp.1.1.1.1.2 hidx,
      ihβ hnp.1.1.1.2 hidx, ihf hnp.1.1.2 hidx, ihh hnp.1.2 hidx, iha hnp.2 hidx]
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    simp only [KExpr.mentions, Expr.mentions, ihα hnp.1.1.1.1 hidx, ihr hnp.1.1.1.2 hidx,
      ihβ hnp.1.1.2 hidx, ihf hnp.1.2 hidx, iha hnp.2 hidx]
  | natLit _ =>
    simp [KExpr.mentions, natLit_mentions_false]
  | strLit _ _ _ _ _ =>
    simp [KExpr.mentions, Expr.mentions, charList_mentions_false]
  | proj => simp [KExpr.noProj] at hnp
  | app _ _ ihf iha =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    simp only [KExpr.mentions, Expr.mentions, ihf hnp.1 hidx, iha hnp.2 hidx]
  | @lam k _ _ _ _ _ _ iht ihb =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    simp only [KExpr.mentions, Expr.mentions, iht hnp.1 hidx]
    have hb := ihb hnp.2 (show idx + 1 < k + 1 by omega)
    have hfin : (⟨k + 1 - 1 - (idx + 1), by omega⟩ : Var (k + 1)) =
        (⟨k - 1 - idx, by omega⟩ : Var k).castSucc := Fin.ext (by simp; omega)
    rw [hfin] at hb
    rw [hb]
  | @forallE k _ _ _ _ _ _ iht ihb =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    simp only [KExpr.mentions, Expr.mentions, iht hnp.1 hidx]
    have hb := ihb hnp.2 (show idx + 1 < k + 1 by omega)
    have hfin : (⟨k + 1 - 1 - (idx + 1), by omega⟩ : Var (k + 1)) =
        (⟨k - 1 - idx, by omega⟩ : Var k).castSucc := Fin.ext (by simp; omega)
    rw [hfin] at hb
    rw [hb]
  | @letE k _ _ _ _ _ _ _ _ _ iht ihv ihb =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    simp only [KExpr.mentions, Expr.mentions, iht hnp.1.1 hidx, ihv hnp.1.2 hidx]
    have hb := ihb hnp.2 (show idx + 1 < k + 1 by omega)
    have hfin : (⟨k + 1 - 1 - (idx + 1), by omega⟩ : Var (k + 1)) =
        (⟨k - 1 - idx, by omega⟩ : Var k).castSucc := Fin.ext (by simp; omega)
    rw [hfin] at hb
    rw [hb]

/-- Pure `KExpr` for `canonicalProjMotive E η ηU s c hi ls Subst.id fieldIdx` at universe depth `ℓ`
and binder depth `kI.params.size + 1` (`bvar 0` = receiver, `bvar (np - p)` = param `p`).
Returns `none` if the field's base type contains `.proj` (never true for admitted inductives). -/
def kProjMotiveBody (punitPos pos s : Nat) (kI : KInductive) (kc : KCtor)
    (fls : Array FLevel) (fieldIdx : Sum Nat Nat) : Option KExpr :=
  let np := kI.params.size
  let psSub := Array.ofFn fun p : Fin np => KExpr.bvar (np - p.val)
  let baseTy? : Option (KExpr × Nat) :=
    match fieldIdx with
    | .inl f => kc.ordinary[f]?.map fun fd => (fd.type, f)
    | .inr r => kc.recursive[r]?.map fun krf =>
        (kRecFieldTypeExpr pos kI kc.ordinary.size krf, kc.ordinary.size)
  baseTy?.bind fun (baseTy, nf) =>
    if !baseTy.noProj then none
    else
      let fdsSub := Array.ofFn fun j : Fin nf =>
        if baseTy.mentions (nf - 1 - j.val) then
          KExpr.proj punitPos pos s (.inl j.val) (.bvar 0)
        else .bvar 0
      some (baseTy.instSubst fls (psSub ++ fdsSub) 0)

/-! ### Unified named-head runtime helpers (`asHeadApp`, `splitHeadArgs`, `headArity`,
`checkHeadValid`, `headTypeKExpr`) -/

/-- Decompose either a bare `.head h` or any saturated inductive/quotient `KExpr` into
its unified `KHead` and left-to-right argument array. -/
def KExpr.asHeadApp : KExpr → Option (KHead × Array KExpr)
  | .head h => some (h, #[])
  | .ind pos s ls ps is => some (.ind pos s ls, ps ++ is)
  | .ctor pos s c ls ps fds recFds => some (.ctor pos s c ls, ps ++ fds ++ recFds)
  | .recr pos s ls l ps ms mins is maj =>
    some (.recr pos s ls l, ps ++ ms ++ mins ++ is ++ #[maj])
  | .quot pos l α r => some (.quot pos .type #[l], #[α, r])
  | .quotMk pos l α r a => some (.quot pos .mk #[l], #[α, r, a])
  | .quotLift pos l₁ l₂ α r β f h a => some (.quot pos .lift #[l₁, l₂], #[α, r, β, f, h, a])
  | .quotInd pos l α r β f a => some (.quot pos .ind #[l], #[α, r, β, f, a])
  | _ => none

/-- Split the first `arity` applied arguments off a snoc-order neutral spine `sp`, returning
`(args_in_application_order, remaining_snoc_spine)`. Returns `none` when under-applied. -/
def splitHeadArgs (sp : List Val) (arity : Nat) : Option (Array Val × List Val) :=
  let len := sp.length
  if len < arity then none
  else some (Array.mk (sp.drop (len - arity)).reverse, sp.take (len - arity))

/-- Full saturation arity of a `KHead` in `kE`. -/
def headArity (kE : KEnv) : KHead → Option Nat
  | .ind pos s _ =>
    match kE[pos]? with
    | some (.inductive kI) => (kI.indices[s]?).map fun idxTele => kI.params.size + idxTele.size
    | _ => none
  | .ctor pos s c _ =>
    match kE[pos]? with
    | some (.inductive kI) =>
      (kI.ctors[s]?.bind (·[c]?)).map fun kc =>
        kI.params.size + kc.ordinary.size + kc.recursive.size
    | _ => none
  | .recr pos sNat _ _ =>
    match kE[pos]? with
    | some (.inductive kI) =>
      let nidx? := match sNat with
        | .inl s₀ => (kI.indices[s₀]?).map Array.size
        | .inr a => (kI.auxSorts[a]?).map KAuxSort.nindices
      nidx?.map fun nidx => kI.params.size + kI.motiveCount + kI.minorCount + nidx + 1
    | _ => none
  | .quot pos kind _ =>
    match kE[pos]? with
    | some (.quot _ _) =>
      some (match kind with | .type => 2 | .mk => 3 | .lift => 6 | .ind => 5)
    | _ => none

/-- Check that a saturated inductive/quotient `KExpr` has the exact per-segment array sizes
required by `KExpr.Denotes` (always `true` for `.head` and quotient constructors). -/
def KExpr.headArgSizesOk (kE : KEnv) : KExpr → Bool
  | .head _ => true
  | .ind pos s _ ps is =>
    match kE[pos]? with
    | some (.inductive kI) =>
      match kI.indices[s]? with
      | some idxTele => ps.size == kI.params.size && is.size == idxTele.size
      | none => false
    | _ => false
  | .ctor pos s c _ ps fds recFds =>
    match kE[pos]? with
    | some (.inductive kI) =>
      match kI.ctors[s]?.bind (·[c]?) with
      | some kc =>
        ps.size == kI.params.size && fds.size == kc.ordinary.size && recFds.size == kc.recursive.size
      | none => false
    | _ => false
  | .recr pos sNat _ _ ps ms mins is _ =>
    match kE[pos]? with
    | some (.inductive kI) =>
      let nidx? := match sNat with
        | .inl s₀ => (kI.indices[s₀]?).map Array.size
        | .inr a => (kI.auxSorts[a]?).map KAuxSort.nindices
      match nidx? with
      | some nidx =>
        ps.size == kI.params.size && ms.size == kI.motiveCount &&
          mins.size == kI.minorCount && is.size == nidx
      | none => false
    | _ => false
  | .quot .. | .quotMk .. | .quotLift .. | .quotInd .. => true
  | _ => false

/-- Check that a `KHead` is well-formed (valid entry, sort/ctor index, universe levels,
and `recAllowed` for recursors) at universe scope `ℓ` under caller level environment `ρls`. -/
def checkHeadValid (kE : KEnv) (ℓ : Nat) (ρls : Array FLevel) : KHead → Bool
  | .ind pos s fls =>
    match kE[pos]? with
    | some (.inductive kI) =>
      s < kI.indices.size && fls.size == kI.nlevels && checkLevelsValid ρls.size fls
    | _ => false
  | .ctor pos s c fls =>
    match kE[pos]? with
    | some (.inductive kI) =>
      (kI.ctors[s]?.bind (·[c]?)).isSome && fls.size == kI.nlevels && checkLevelsValid ρls.size fls
    | _ => false
  | .recr pos sNat fls fl =>
    match kE[pos]? with
    | some (.inductive kI) =>
      fls.size == kI.nlevels && checkLevelsValid ρls.size fls && checkLevelValid ρls.size fl &&
        kI.recAllowed ℓ (fls.map (·.inst ρls)) (fl.inst ρls) &&
        match sNat with
        | .inl s₀ => s₀ < kI.indices.size
        | .inr a => a < kI.auxSorts.size
    | _ => false
  | .quot pos kind fls =>
    match kE[pos]? with
    | some (.quot _ _) =>
      checkLevelsValid ρls.size fls && fls.size == (match kind with | .lift => 2 | _ => 1)
    | _ => false

/-- Build the flattened array of primary case types for `headTypeKExpr` on `.recr`. -/
def kRecrPrimaryCaseTys (pos : Nat) (kI : KInductive) : Array KExpr :=
  let nparams := kI.params.size
  let nmotives := kI.motiveCount
  (List.range kI.nsorts).foldl (fun acc s₀ =>
    match kI.ctors[s₀]? with
    | some cs =>
      (List.range cs.size).foldl (fun acc c =>
        let caseIdx := acc.size
        let sub := kBlockVars caseIdx nmotives ++ kBlockVars (caseIdx + nmotives) nparams
        acc.push ((kPrimaryCaseFnTypeExpr pos s₀ c kI).instSubst (FLevel.params kI.nlevels) sub 0))
        acc
    | none => acc) #[]

/-- Build the flattened array of auxiliary case types for `headTypeKExpr` on `.recr`. -/
def kRecrAuxCaseTys (kE : KEnv) (pos : Nat) (kI : KInductive) : Array KExpr :=
  let nparams := kI.params.size
  let nmotives := kI.motiveCount
  let baseOffset := kI.primaryMinorOffset kI.nsorts
  (List.range kI.nnested).foldl (fun acc a =>
    match kI.auxSorts[a]? with
    | some kaux =>
      (List.range kaux.ctors.size).foldl (fun acc c =>
        let caseIdx := baseOffset + acc.size
        let sub := kBlockVars caseIdx nmotives ++ kBlockVars (caseIdx + nmotives) nparams
        acc.push ((kAuxCaseFnTypeExpr kE pos a c kI).instSubst (FLevel.params kI.nlevels) sub 0))
        acc
    | none => acc) #[]

/-- Build the closed Pi type `(lsEnv, tyKExpr)` of any `KHead`, denoting `H.type` at `VEnv.mk lsEnv []`. -/
def headTypeKExpr (kE : KEnv) : KHead → Option (Array FLevel × KExpr)
  | .ind pos s fls =>
    match kE[pos]? with
    | some (.inductive kI) =>
      match kI.indices[s]? with
      | some idxTele => some (fls, kPiTele kI.params (kPiTele idxTele (.sort kI.level)))
      | none => none
    | _ => none
  | .ctor pos s c fls =>
    match kE[pos]? with
    | some (.inductive kI) =>
      match kI.ctors[s]?.bind (·[c]?) with
      | some kc =>
        let nparams := kI.params.size
        let nfields := kc.ordinary.size
        let nrec := kc.recursive.size
        let ordTys := kc.ordinary.map (·.type)
        let recTys := Array.ofFn fun r : Fin nrec =>
          (kRecFieldTypeExpr pos kI nfields kc.recursive[r]).lift 0 r.val
        let ret := KExpr.ind pos s (FLevel.params kI.nlevels)
          (kBlockVars (nfields + nrec) nparams)
          (kc.targetIndices.map (·.lift 0 nrec))
        some (fls, kPiTele kI.params (kPiTele ordTys (kPiTele recTys ret)))
      | none => none
    | _ => none
  | .recr pos sNat fls fl =>
    match kE[pos]? with
    | some (.inductive kI) => do
      let nparams := kI.params.size
      let nsorts := kI.nsorts
      let nmotives := kI.motiveCount
      let nmins := kI.minorCount
      let primMotiveTys := Array.ofFn fun s₀ : Fin nsorts =>
        let idxTele := kI.indices[s₀.val]?.getD #[]
        (kMotiveTypeExpr pos s₀.val kI.nlevels nparams idxTele).lift 0 s₀.val
      let auxMotiveTys ← (Array.ofFn fun a : Fin kI.nnested => a).mapM fun a =>
        let kaux : KAuxSort := kI.auxSorts[a]
        match kE[kaux.containerPos]? with
        | some (KEntry.inductive kIa) =>
          (kIa.indices[kaux.sort]?).map fun idxTele =>
            ((kMotiveTypeExpr kaux.containerPos kaux.sort kIa.nlevels kIa.params.size idxTele).instSubst
              (kaux.levels.push (.param kI.nlevels)) kaux.params 0).lift 0 (nsorts + a.val)
        | _ => none
      let primCaseTys := kRecrPrimaryCaseTys pos kI
      let auxCaseTys := kRecrAuxCaseTys kE pos kI
      let idxTys ← match sNat with
        | .inl s₀ =>
          (kI.indices[s₀]?).map fun idxTele => kTeleLift idxTele (nmotives + nmins)
        | .inr a =>
          match kI.auxSorts[a]? with
          | some kaux =>
            match kE[kaux.containerPos]? with
            | some (KEntry.inductive kIa) =>
              (kIa.indices[kaux.sort]?).map fun idxTele =>
                let shiftedPs := kaux.params.map (·.lift 0 (nmotives + nmins))
                Array.ofFn fun j : Fin idxTele.size =>
                  idxTele[j].instSubst kaux.levels shiftedPs j.val
            | _ => none
          | none => none
      let nidx := idxTys.size
      let majTy := kSortTypeExpr pos kI sNat (FLevel.params kI.nlevels)
        (kBlockVars (nmotives + nmins + nidx) nparams) (kBlockVars 0 nidx)
      let retTy := KExpr.app
        (kApps (.bvar (1 + nidx + nmins + (nmotives - 1 - kI.motiveIdx sNat))) (kBlockVars 1 nidx))
        (.bvar 0)
      some (fls.push fl,
        kPiTele kI.params
          (kPiTele primMotiveTys
            (kPiTele auxMotiveTys
              (kPiTele primCaseTys
                (kPiTele auxCaseTys
                  (kPiTele idxTys (.forallE majTy retTy)))))))
    | _ => none
  | .quot pos kind fls =>
    match kE[pos]? with
    | some (.quot eqPos qr) =>
      match kind with
      | .type =>
        some (fls, .forallE (.sort (.param 0)) (.forallE kQuotRelTypeExpr (.sort (FLevel.quotLevel (.param 0) qr))))
      | .mk =>
        some (fls, .forallE (.sort (.param 0)) (.forallE kQuotRelTypeExpr
          (.forallE (.bvar 1) (.quot pos (.param 0) (.bvar 2) (.bvar 1)))))
      | .lift =>
        some (fls, .forallE (.sort (.param 0)) (.forallE kQuotRelTypeExpr
          (.forallE (.sort (.param 1))
            (.forallE (.forallE (.bvar 2) (.bvar 1))
              (.forallE (kQuotCompatTypeExpr eqPos)
                (.forallE (.quot pos (.param 0) (.bvar 4) (.bvar 3)) (.bvar 3)))))))
      | .ind =>
        some (fls, .forallE (.sort (.param 0)) (.forallE kQuotRelTypeExpr
          (.forallE (kQuotMotiveTypeExpr pos)
            (.forallE (kQuotMinorTypeExpr pos)
              (.forallE (.quot pos (.param 0) (.bvar 3) (.bvar 2)) (.app (.bvar 2) (.bvar 0)))))))
    | _ => none

/-- Build the closed λ-expanded head term `(lsEnv, tmKExpr)` denoting `H.term` for inductive
`KHead`s (`.ind`, `.ctor`, `.recr`), enabling `NoRec` to β/ι-reduce unsaturated `.head` nodes. -/
def headTermKExpr (kE : KEnv) : KHead → Option (Array FLevel × KExpr)
  | .ind pos s fls =>
    match kE[pos]? with
    | some (.inductive kI) =>
      match kI.indices[s]? with
      | some idxTele =>
        let body := KExpr.ind pos s (FLevel.params kI.nlevels)
          (kBlockVars idxTele.size kI.params.size) (kBlockVars 0 idxTele.size)
        some (fls, kLamTele kI.params (kLamTele idxTele body))
      | none => none
    | _ => none
  | .ctor pos s c fls =>
    match kE[pos]? with
    | some (.inductive kI) =>
      match kI.ctors[s]?.bind (·[c]?) with
      | some kc =>
        let nparams := kI.params.size
        let nfields := kc.ordinary.size
        let nrec := kc.recursive.size
        let ordTys := kc.ordinary.map (·.type)
        let recTys := Array.ofFn fun r : Fin nrec =>
          (kRecFieldTypeExpr pos kI nfields kc.recursive[r]).lift 0 r.val
        let body := KExpr.ctor pos s c (FLevel.params kI.nlevels)
          (kBlockVars (nfields + nrec) nparams)
          (kBlockVars nrec nfields)
          (kBlockVars 0 nrec)
        some (fls, kLamTele kI.params (kLamTele ordTys (kLamTele recTys body)))
      | none => none
    | _ => none
  | .recr pos sNat fls fl =>
    match kE[pos]? with
    | some (.inductive kI) => do
      let nparams := kI.params.size
      let nsorts := kI.nsorts
      let nmotives := kI.motiveCount
      let nmins := kI.minorCount
      let primMotiveTys := Array.ofFn fun s₀ : Fin nsorts =>
        let idxTele := kI.indices[s₀.val]?.getD #[]
        (kMotiveTypeExpr pos s₀.val kI.nlevels nparams idxTele).lift 0 s₀.val
      let auxMotiveTys ← (Array.ofFn fun a : Fin kI.nnested => a).mapM fun a =>
        let kaux : KAuxSort := kI.auxSorts[a]
        match kE[kaux.containerPos]? with
        | some (KEntry.inductive kIa) =>
          (kIa.indices[kaux.sort]?).map fun idxTele =>
            ((kMotiveTypeExpr kaux.containerPos kaux.sort kIa.nlevels kIa.params.size idxTele).instSubst
              (kaux.levels.push (.param kI.nlevels)) kaux.params 0).lift 0 (nsorts + a.val)
        | _ => none
      let primCaseTys := kRecrPrimaryCaseTys pos kI
      let auxCaseTys := kRecrAuxCaseTys kE pos kI
      let idxTys ← match sNat with
        | .inl s₀ =>
          (kI.indices[s₀]?).map fun idxTele => kTeleLift idxTele (nmotives + nmins)
        | .inr a =>
          match kI.auxSorts[a]? with
          | some kaux =>
            match kE[kaux.containerPos]? with
            | some (KEntry.inductive kIa) =>
              (kIa.indices[kaux.sort]?).map fun idxTele =>
                let shiftedPs := kaux.params.map (·.lift 0 (nmotives + nmins))
                Array.ofFn fun j : Fin idxTele.size =>
                  idxTele[j].instSubst kaux.levels shiftedPs j.val
            | _ => none
          | none => none
      let nidx := idxTys.size
      let majTy := kSortTypeExpr pos kI sNat (FLevel.params kI.nlevels)
        (kBlockVars (nmotives + nmins + nidx) nparams) (kBlockVars 0 nidx)
      let body := KExpr.recr pos sNat (FLevel.params kI.nlevels) (.param kI.nlevels)
        (kBlockVars (1 + nidx + nmins + nmotives) nparams)
        (kBlockVars (1 + nidx + nmins) nmotives)
        (kBlockVars (1 + nidx) nmins)
        (kBlockVars 1 nidx)
        (.bvar 0)
      some (fls.push fl,
        kLamTele kI.params
          (kLamTele primMotiveTys
            (kLamTele auxMotiveTys
              (kLamTele primCaseTys
                (kLamTele auxCaseTys
                  (kLamTele idxTys (.lam majTy body)))))))
    | _ => none
  | .quot .. => none

end Metalean.Checker.Value
