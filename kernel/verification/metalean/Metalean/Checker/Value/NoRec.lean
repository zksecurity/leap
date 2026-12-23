/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.CaseFnDenotes
public import Metalean.Typing.Inversion
import Metalean.Typing.Map
import Metalean.Typing.TypeEq
import Metalean.Typing.Substitution
import Metalean.Typing.InstLevel
import Metalean.Typing.Env

@[expose] public section

namespace Metalean.Checker.Value

open CategoryTheory
open Metalean.Checker.Fast (FLevel)

/-! ### Part 1: Signature lookup, prefix weakening of denotations, and `DefeqNoRec` header invariance -/

theorem sigs_lookup_snoc_self (ζ : Sigs) (sig : Sig) :
    (ζ.snoc sig).lookup ζ.length = some ⟨sig, .here⟩ := by
  simp [Sigs.lookup]

theorem sigs_lookup_snoc_of_lt (ζ : Sigs) (sig : Sig) {p : Nat} (h : p < ζ.length) :
    (ζ.snoc sig).lookup p = (ζ.lookup p).map fun ⟨s, η⟩ => ⟨s, .there η⟩ := by
  have hne : p ≠ ζ.length := Nat.ne_of_lt h
  simp [Sigs.lookup, hne]

theorem KExpr.Denotes.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ℓ k : Nat} {e : KExpr} {e' : Expr ζ₁ ℓ k}
    (h : KExpr.Denotes E₁ ℓ k e e') :
    KExpr.Denotes E₂ ℓ k e (e'.map pre.sigs) := by
  induction h with
  | bvar hlt => exact .bvar hlt
  | sort hl => exact .sort hl
  | const hlu hsz hls =>
    exact .const (Env.lookup_map pre hlu) hsz hls
  | head hd =>
    simpa only [Expr.wkClosed_map, HeadSpec.term_map] using KExpr.Denotes.head (hd.map pre)
  | ind hs hlu hls hdls hps _ his _ ihps ihis =>
    exact .ind hs (Env.lookup_map pre hlu) hls hdls hps ihps his ihis
  | ctor hs hc hlu hls hdls hps _ hfds _ hrec _ ihps ihfds ihrec =>
    exact .ctor hs hc (Env.lookup_map pre hlu) hls hdls hps ihps hfds ihfds hrec ihrec
  | recr hlu hs hls hdls hdl hps _ hms _ hmins _ his _ _ ihps ihms ihmins ihis ihmaj =>
    exact .recr (Env.lookup_map pre hlu) hs hls hdls hdl hps ihps hms ihms hmins ihmins his ihis ihmaj
  | quot hlu hl _ _ ihα ihr =>
    exact .quot (Env.lookup_map pre hlu) hl ihα ihr
  | quotMk hlu hl _ _ _ ihα ihr iha =>
    exact .quotMk (Env.lookup_map pre hlu) hl ihα ihr iha
  | quotLift hlu hl₁ hl₂ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact .quotLift (Env.lookup_map pre hlu) hl₁ hl₂ ihα ihr ihβ ihf ihh iha
  | quotInd hlu hl _ _ _ _ _ ihα ihr ihβ ihf iha =>
    exact .quotInd (Env.lookup_map pre hlu) hl ihα ihr ihβ ihf iha
  | natLit hlu =>
    simpa only [Expr.natLit_map] using KExpr.Denotes.natLit (Env.lookup_map pre hlu)
  | strLit hN hL hC hON hOL =>
    dsimp only [Expr.strLit, Expr.stringOfList, Expr.map]
    rw [Expr.charList_map]
    exact KExpr.Denotes.strLit (Env.lookup_map pre hN) (Env.lookup_map pre hL) (Env.lookup_map pre hC)
      (Env.lookup_map pre hON) (Env.lookup_map pre hOL)
  | proj hs hi hluU hlu hfi hOK _ ihe =>
    rw [canonicalProjTerm_map pre]
    exact .proj hs hi (Env.lookup_map pre hluU) (Env.lookup_map pre hlu) hfi (hOK.map pre) ihe
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ iht ihb => exact .lam iht ihb
  | forallE _ _ iht ihb => exact .forallE iht ihb
  | letE _ _ _ iht ihv ihb => exact .letE iht ihv ihb

theorem ctx_entry_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) {ℓ a b p : Nat}
    (Δ : Ctx ζ₁ ℓ a b) (hb : a ≤ p) (hp : p < b) :
    (Δ.map pre).entry hb hp = (Δ.entry hb hp).map pre := by
  induction Δ with
  | nil => omega
  | @snoc c Δ t ih =>
    by_cases hpc : p = c
    · subst hpc
      simp [Ctx.map, Ctx.entry_snoc_self]
    · have hlt : p < c := by omega
      change ((Ctx.map pre Δ).snoc (t.map pre)).entry hb hp = _
      rw [Ctx.entry_snoc_of_lt (Ctx.map pre Δ) _ _ _ hlt, Ctx.entry_snoc_of_lt Δ _ _ _ hlt]
      exact ih hlt

theorem KTele.Denotes.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ℓ a b : Nat} {kt : Array KExpr} {Δ : Ctx ζ₁ ℓ a b}
    (h : KTele.Denotes E₁ ℓ a b kt Δ) :
    KTele.Denotes E₂ ℓ a b kt (Δ.map pre.sigs) where
  size := h.size
  entries j hj := by
    rw [ctx_entry_map pre.sigs Δ]
    exact (h.entries j hj).map pre

theorem KField.Denotes.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} {nfields : Nat} {kf : KField} {fd : Field ζ₁ ι nfields}
    (h : KField.Denotes E₁ kf fd) :
    KField.Denotes E₂ kf (fd.map pre.sigs) where
  type := h.type.map pre
  level := h.level

theorem KRecField.Denotes.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
    {nfields arity : Nat} {target : ι.SortIdx}
    {krf : KRecField} {rf : RecField ζ₁ ι nfields arity target}
    (h : KRecField.Denotes E₁ η krf rf) :
    KRecField.Denotes E₂ (η.map pre.sigs) krf (rf.map pre.sigs) where
  targetEq := h.targetEq
  tele := h.tele.map pre
  indicesSize := h.indicesSize
  indices i := by
    change KExpr.Denotes E₂ _ _ _ (((rf.indices i).mapHead (pre.sigs.toHeadRen.liftSelf (.inductive ι))).instSelf (η.map pre.sigs))
    rw [← Expr.map_instSelf pre.sigs η (rf.indices i)]
    exact (h.indices i).map pre

theorem KCtor.Denotes.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
    {s : Fin ι.nsorts} {csig : CtorSig ι.nsorts ι.nnested}
    {kc : KCtor} {ctor : Ctor ζ₁ ι s csig}
    (h : KCtor.Denotes E₁ η kc ctor) :
    KCtor.Denotes E₂ (η.map pre.sigs) kc (ctor.map pre.sigs) where
  ordinarySize := h.ordinarySize
  ordinary f := (h.ordinary f).map pre
  recursiveSize := h.recursiveSize
  recursive f := (h.recursive f).map pre
  targetSize := h.targetSize
  targetIndices i := (h.targetIndices i).map pre

theorem ctx_instSelf_map {ζ₁ ζ₂ : Sigs} {sig₀ : Sig} (pre : ζ₁ ⟶ ζ₂) (η₁ : Head ζ₁ sig₀)
    {ℓ a b : Nat} (Δ : Ctx (ζ₁.snoc sig₀) ℓ a b) :
    (Δ.instSelf η₁).map pre = (Δ.mapHead (pre.toHeadRen.liftSelf sig₀)).instSelf (η₁.map pre) := by
  induction Δ with
  | nil => rfl
  | snoc Δ t ih =>
    change (Ctx.map pre (Ctx.instSelf η₁ Δ)).snoc ((t.instSelf η₁).map pre) =
      (Ctx.instSelf (η₁.map pre) (Ctx.mapHead (pre.toHeadRen.liftSelf sig₀) Δ)).snoc
        ((t.mapHead (pre.toHeadRen.liftSelf sig₀)).instSelf (η₁.map pre))
    rw [ih, Expr.map_instSelf]

theorem KAuxCtor.Denotes.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
    {a : Fin ι.nnested} {asig : AuxCtorSig ι.nsorts ι.nnested}
    {kac : KAuxCtor} {ac : AuxCtor ζ₁ ι a asig}
    (h : KAuxCtor.Denotes E₁ η kac ac) :
    KAuxCtor.Denotes E₂ (η.map pre.sigs) kac (ac.map pre.sigs) where
  ctorNfieldsEq := h.ctorNfieldsEq
  ctorNrecFieldsEq := h.ctorNrecFieldsEq
  ihFieldPosSize := h.ihFieldPosSize
  ihFieldPos := h.ihFieldPos
  ihTargetSize := h.ihTargetSize
  ihTarget := h.ihTarget
  ihTeleSize := h.ihTeleSize
  ihTele f := by
    change KTele.Denotes E₂ _ _ _ _ (((ac.ihTele f).mapHead (pre.sigs.toHeadRen.liftSelf (.inductive ι))).instSelf (η.map pre.sigs))
    rw [← ctx_instSelf_map pre.sigs η (ac.ihTele f)]
    exact (h.ihTele f).map pre
  ihIndicesSize := h.ihIndicesSize
  ihIndicesRow := h.ihIndicesRow
  ihIndices f i := by
    change KExpr.Denotes E₂ _ _ _ (((ac.ihIndices f i).mapHead (pre.sigs.toHeadRen.liftSelf (.inductive ι))).instSelf (η.map pre.sigs))
    rw [← Expr.map_instSelf pre.sigs η (ac.ihIndices f i)]
    exact (h.ihIndices f i).map pre

theorem KAuxSort.Denotes.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
    {a : Fin ι.nnested} {kaux : KAuxSort} {aux : AuxSort ζ₁ ι a}
    (h : KAuxSort.Denotes E₁ η kaux aux) :
    KAuxSort.Denotes E₂ (η.map pre.sigs) kaux (aux.map pre.sigs) where
  containerLookup := Env.lookup_map pre h.containerLookup
  sortEq := h.sortEq
  nindicesEq := h.nindicesEq
  levelsSize := h.levelsSize
  levels := h.levels
  paramsSize := h.paramsSize
  params q := by
    change KExpr.Denotes E₂ _ _ _ (((aux.params q).mapHead (pre.sigs.toHeadRen.liftSelf (.inductive ι))).instSelf (η.map pre.sigs))
    rw [← Expr.map_instSelf pre.sigs η (aux.params q)]
    exact (h.params q).map pre
  ctorsSize := h.ctorsSize
  ctors c := (h.ctors c).map pre

theorem KInductive.Denotes.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
    {kI : KInductive} {I : Inductive ζ₁ ι}
    (h : KInductive.Denotes E₁ η kI I) :
    KInductive.Denotes E₂ (η.map pre.sigs) kI (I.map pre.sigs) where
  nlevelsEq := h.nlevelsEq
  params := h.params.map pre
  indicesSize := h.indicesSize
  indices s := (h.indices s).map pre
  level := h.level
  ctorsSize := h.ctorsSize
  ctorsRow := h.ctorsRow
  ctors s c := (h.ctors s c).map pre
  auxSize := h.auxSize
  auxSorts a := (h.auxSorts a).map pre

theorem KEntry.Denotes.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {pos : Nat} {ke : KEntry}
    (h : KEntry.Denotes E₁ pos ke) :
    KEntry.Denotes E₂ pos ke := by
  cases h with
  | @«axiom» _ _ η hlu ht =>
    have hget := Env.get_map pre η
    have hct : (E₂.get (η.map pre.sigs)).constType = (E₁.get η).constType.map pre.sigs := by
      rw [hget]; cases E₁.get η; rfl
    exact .axiom (Env.lookup_map pre hlu) (hct ▸ ht.map pre)
  | @«theorem» _ _ η hlu ht hprop =>
    have hget := Env.get_map pre η
    have hct : (E₂.get (η.map pre.sigs)).constType = (E₁.get η).constType.map pre.sigs := by
      rw [hget]; cases E₁.get η; rfl
    have hprop' : E₂[.nil] ⊢ (E₂.get (η.map pre.sigs)).constType : .sort .zero := by
      rw [hct]; exact Defeq.map pre hprop
    exact .theorem (Env.lookup_map pre hlu) (hct ▸ ht.map pre) hprop'
  | @«opaque» _ _ η hlu ht =>
    have hget := Env.get_map pre η
    have hct : (E₂.get (η.map pre.sigs)).constType = (E₁.get η).constType.map pre.sigs := by
      rw [hget]; cases E₁.get η; rfl
    exact .opaque (Env.lookup_map pre hlu) (hct ▸ ht.map pre)
  | @«def» _ _ _ _ η hlu ht hv =>
    have hget := Env.get_map pre η
    have hct : (E₂.get (η.map pre.sigs)).constType = (E₁.get η).constType.map pre.sigs := by
      rw [hget]; cases E₁.get η; rfl
    have hdv : (E₂.get (η.map pre.sigs)).defValue = (E₁.get η).defValue.map pre.sigs := by
      rw [hget]; cases E₁.get η; rfl
    exact .def (Env.lookup_map pre hlu) (hct ▸ ht.map pre) (hdv ▸ hv.map pre)
  | @«inductive» ι _ η hlu hden =>
    have hget := Env.get_map pre η
    have hb : (E₂.get (η.map pre.sigs)).block = (E₁.get η).block.map pre.sigs := by
      rw [hget]; cases E₁.get η; rfl
    exact .inductive (Env.lookup_map pre hlu) (hb ▸ hden.map pre)
  | @quot eqPos _ η hlu heq =>
    have hget := Env.get_map pre η
    have heq' : (E₂.get (η.map pre.sigs)).eqHead = (E₁.get η).eqHead.map pre.sigs := by
      rw [hget]; cases E₁.get η; rfl
    exact .quot (Env.lookup_map pre hlu) (heq' ▸ Env.lookup_map pre heq)

theorem KEnv.Denotes.snoc {ζ : Sigs} {E : Env ζ} {sig : Sig} {entry : Entry ζ sig}
    {kE : KEnv} {ke : KEntry}
    (hkE : KEnv.Denotes kE E)
    (hnew : KEntry.Denotes (E.snoc entry) kE.size ke) :
    KEnv.Denotes (kE.push ke) (E.snoc entry) where
  size := by simp [hkE.size, Sigs.length]
  entries pos hpos := by
    simp only [Array.size_push] at hpos
    by_cases hlt : pos < kE.size
    · rw [Array.getElem_push_lt hlt]
      exact (hkE.entries pos hlt).map (.step .refl)
    · have heq : pos = kE.size := by omega
      subst heq
      rw [Array.getElem_push_eq]
      exact hnew

/-! ### `KExpr.noSelfCtorRecr` and `DefeqNoRec.of_header_eq` -/

mutual
/-- Pure check that `e` contains neither `.ctor selfPos` nor `.recr selfPos`. -/
def KExpr.noSelfCtorRecr (selfPos : Nat) : KExpr → Bool
  | .bvar _ => true
  | .sort _ => true
  | .const _ _ => true
  | .head kh => kh.pos != selfPos
  | .ind _ _ _ ps is => KExpr.noSelfCtorRecrArr selfPos ps && KExpr.noSelfCtorRecrArr selfPos is
  | .ctor pos _ _ _ ps fds recFds =>
    pos != selfPos &&
      KExpr.noSelfCtorRecrArr selfPos ps &&
      KExpr.noSelfCtorRecrArr selfPos fds &&
      KExpr.noSelfCtorRecrArr selfPos recFds
  | .recr pos _ _ _ ps ms mins is maj =>
    pos != selfPos &&
      KExpr.noSelfCtorRecrArr selfPos ps &&
      KExpr.noSelfCtorRecrArr selfPos ms &&
      KExpr.noSelfCtorRecrArr selfPos mins &&
      KExpr.noSelfCtorRecrArr selfPos is &&
      KExpr.noSelfCtorRecr selfPos maj
  | .quot _ _ α r => KExpr.noSelfCtorRecr selfPos α && KExpr.noSelfCtorRecr selfPos r
  | .quotMk _ _ α r a =>
    KExpr.noSelfCtorRecr selfPos α && KExpr.noSelfCtorRecr selfPos r && KExpr.noSelfCtorRecr selfPos a
  | .quotLift _ _ _ α r β f h a =>
    KExpr.noSelfCtorRecr selfPos α && KExpr.noSelfCtorRecr selfPos r &&
    KExpr.noSelfCtorRecr selfPos β && KExpr.noSelfCtorRecr selfPos f &&
    KExpr.noSelfCtorRecr selfPos h && KExpr.noSelfCtorRecr selfPos a
  | .quotInd _ _ α r β f a =>
    KExpr.noSelfCtorRecr selfPos α && KExpr.noSelfCtorRecr selfPos r &&
    KExpr.noSelfCtorRecr selfPos β && KExpr.noSelfCtorRecr selfPos f &&
    KExpr.noSelfCtorRecr selfPos a
  | .natLit np _ => np != selfPos
  | .strLit sp _ =>
    sp.natPos != selfPos && sp.listPos != selfPos && sp.charPos != selfPos &&
      sp.charOfNatPos != selfPos && sp.stringOfListPos != selfPos
  | .proj .. => false
  | .app f a => KExpr.noSelfCtorRecr selfPos f && KExpr.noSelfCtorRecr selfPos a
  | .lam t b => KExpr.noSelfCtorRecr selfPos t && KExpr.noSelfCtorRecr selfPos b
  | .forallE t b => KExpr.noSelfCtorRecr selfPos t && KExpr.noSelfCtorRecr selfPos b
  | .letE t v b =>
    KExpr.noSelfCtorRecr selfPos t && KExpr.noSelfCtorRecr selfPos v && KExpr.noSelfCtorRecr selfPos b

def KExpr.noSelfCtorRecrList (selfPos : Nat) : List KExpr → Bool
  | [] => true
  | x :: xs => KExpr.noSelfCtorRecr selfPos x && KExpr.noSelfCtorRecrList selfPos xs

def KExpr.noSelfCtorRecrArr (selfPos : Nat) (xs : Array KExpr) : Bool :=
  KExpr.noSelfCtorRecrList selfPos xs.toList
end

private theorem noSelfCtorRecrArr_get {selfPos : Nat} {xs : Array KExpr}
    (h : KExpr.noSelfCtorRecrArr selfPos xs = true) (i : Nat) (hi : i < xs.size) :
    KExpr.noSelfCtorRecr selfPos xs[i] = true := by
  unfold KExpr.noSelfCtorRecrArr at h
  have hmem : xs[i] ∈ xs.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hi)
  generalize xs.toList = l at h hmem
  induction l with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [KExpr.noSelfCtorRecrList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact h.1
    · exact ih h.2 hmem'

private theorem lookup_ne_here {ζ : Sigs} {ι : IndSig} {pos : Nat} {ι' : IndSig}
    {η : Head (ζ.snoc (.inductive ι)) (.inductive ι')}
    (hlu : (ζ.snoc (.inductive ι)).lookup pos = some ⟨.inductive ι', η⟩)
    (hne : pos ≠ ζ.length) :
    ∀ (heq : ι' = ι), η ≠ heq ▸ (Head.here : Head (ζ.snoc (.inductive ι)) (.inductive ι)) := by
  intro heq; subst heq
  simp only [Sigs.lookup, hne, ↓reduceIte] at hlu
  cases h0 : ζ.lookup pos with
  | none => simp [h0] at hlu
  | some p =>
    rcases p with ⟨s₀, η₀⟩
    simp only [h0, Option.map_some, Option.some.injEq, Sigma.mk.injEq] at hlu
    obtain ⟨rfl, hη⟩ := hlu
    have hη' : η = .there η₀ := eq_of_heq hη.symm
    rw [hη']
    intro hc; cases hc

theorem KExpr.noSelfCtorRecr_sound {ζ : Sigs} {ι : IndSig} {E : Env (ζ.snoc (.inductive ι))}
    {ℓ k : Nat} {e : KExpr} {e' : Expr (ζ.snoc (.inductive ι)) ℓ k}
    (hd : KExpr.Denotes E ℓ k e e')
    (hns : KExpr.noSelfCtorRecr ζ.length e = true) :
    e'.NoSelfCtorRecr := by
  induction hd with
  | bvar => trivial
  | sort => trivial
  | const => trivial
  | @head k' kh H hd =>
    simp only [KExpr.noSelfCtorRecr, bne_iff_ne] at hns
    cases E with | snoc E₀ entry =>
    let hpre : E₀.as ⟶ (E₀.snoc entry).as := Env.Prefix.step .refl
    have hpull : ∀ {sig' : Sig} {pos : Nat} {η' : Head ζ sig'},
        (ζ.snoc (.inductive ι)).lookup pos = some ⟨sig', .there η'⟩ →
        ζ.lookup pos = some ⟨sig', η'⟩ := by
      intro sig' pos η' hlu
      simp only [Sigs.lookup] at hlu
      split at hlu
      · cases hlu
      · cases hlu' : ζ.lookup pos with
        | none => rw [hlu'] at hlu; cases hlu
        | some p =>
          rw [hlu'] at hlu
          simp only [Option.map, Option.some.injEq, Sigma.mk.injEq] at hlu
          obtain ⟨rfl, heq⟩ := hlu
          cases eq_of_heq heq; rfl
    have finish : ∀ (H₀ : HeadSpec ζ ℓ), KHead.Denotes E₀ ℓ kh H₀ →
        (H.term.wkClosed (n := k')).NoSelfCtorRecr := fun H₀ hd₀ => by
      have hd₁ := hd₀.map hpre
      have hH := hd.unique hd₁
      rw [hH, HeadSpec.term_map, ← Expr.wkClosed_map]
      simpa [hpre, Env.Prefix.sigs] using (Expr.NoSelfCtorRecr.of_step (e := H₀.term.wkClosed))
    cases hd with
    | @ind pos s ι' η fls rls hs hlu hls hdls =>
      cases η with
      | here => exact absurd rfl (lookup_ne_here hlu hns rfl)
      | there η' => exact finish _ (.ind hs (hpull hlu) hls hdls)
    | @ctor pos s c ι' η fls rls hs hc hlu hls hdls =>
      cases η with
      | here => exact absurd rfl (lookup_ne_here hlu hns rfl)
      | there η' => exact finish _ (.ctor hs hc (hpull hlu) hls hdls)
    | @recr pos sNat ι' η s fls fl rls rl hlu hs hls hdls hdl =>
      cases η with
      | here => exact absurd rfl (lookup_ne_here hlu hns rfl)
      | there η' => exact finish _ (.recr (hpull hlu) hs hls hdls hdl)
    | @quot pos _ η kind fls rls H' hlu hls hdls hq =>
      cases η with
      | there η' =>
        cases hq₀ : quotHeadSpec E₀ η' kind (rls.map Quotient.mk') with
        | some H₀ => exact finish H₀ (.quot (hpull hlu) hls hdls hq₀)
        | none =>
          cases kind <;> cases rls with
          | nil => simp [quotHeadSpec] at hq
          | cons u r1 =>
            cases r1 with
            | nil => simp [quotHeadSpec] at hq hq₀
            | cons v r2 =>
              cases r2 <;> simp [quotHeadSpec] at hq hq₀
  | ind _ _ _ _ _ _ _ _ ihps ihis =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact ⟨fun p => ihps p (noSelfCtorRecrArr_get hns.1 _ _),
           fun i => ihis i (noSelfCtorRecrArr_get hns.2 _ _)⟩
  | @ctor _ pos _ _ ι' η _ _ _ _ _ _ _ _ _ _ hlu _ _ _ _ _ _ _ _ ihps ihfds ihrec =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true, bne_iff_ne] at hns
    obtain ⟨⟨⟨hne, hps⟩, hfds⟩, hrec⟩ := hns
    cases η with
    | here =>
      exact absurd rfl (lookup_ne_here hlu hne rfl)
    | there η' =>
      exact ⟨fun p => ihps p (noSelfCtorRecrArr_get hps _ _),
             fun f => ihfds f (noSelfCtorRecrArr_get hfds _ _),
             fun f => ihrec f (noSelfCtorRecrArr_get hrec _ _)⟩
  | @recr _ pos _ ι' η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlu _ _ _ _ _ _ _ _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true, bne_iff_ne] at hns
    obtain ⟨⟨⟨⟨⟨hne, hps⟩, hms⟩, hmins⟩, his⟩, hmaj⟩ := hns
    cases η with
    | here =>
      exact absurd rfl (lookup_ne_here hlu hne rfl)
    | there η' =>
      exact ⟨fun p => ihps p (noSelfCtorRecrArr_get hps _ _),
             fun t => ihms t (noSelfCtorRecrArr_get hms _ _),
             fun t c => ihmins t c (noSelfCtorRecrArr_get hmins _ _),
             fun i => ihis i (noSelfCtorRecrArr_get his _ _),
             ihmaj hmaj⟩
  | quot _ _ _ _ ihα ihr =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact ⟨ihα hns.1, ihr hns.2⟩
  | quotMk _ _ _ _ _ ihα ihr iha =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact ⟨ihα hns.1.1, ihr hns.1.2, iha hns.2⟩
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact ⟨ihα hns.1.1.1.1.1, ihr hns.1.1.1.1.2, ihβ hns.1.1.1.2, ihf hns.1.1.2, ihh hns.1.2, iha hns.2⟩
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact ⟨ihα hns.1.1.1.1, ihr hns.1.1.1.2, ihβ hns.1.1.2, ihf hns.1.2, iha hns.2⟩
  | @natLit k' np num ηNat hlu =>
    simp only [KExpr.noSelfCtorRecr, bne_iff_ne] at hns
    cases ηNat with
    | here => exact absurd rfl (lookup_ne_here hlu hns rfl)
    | there η' =>
      have : ∀ m : Nat, (Expr.natLit (.there η') m : Expr (ζ.snoc (.inductive ι)) ℓ k').NoSelfCtorRecr := fun m => by
        induction m with
        | zero =>
          simp only [Expr.natLit, Expr.NoSelfCtorRecr]
          exact ⟨fun p => p.elim0, fun f => f.elim0, fun r => r.elim0⟩
        | succ m ih =>
          simp only [Expr.natLit, Expr.NoSelfCtorRecr]
          refine ⟨fun p => p.elim0, fun f => f.elim0, fun r => ?_⟩
          cases r using Fin.cases with
          | zero => exact ih
          | succ i => exact i.elim0
      exact this num
  | @strLit k' sp str ηNat ηList ηChar ηOfNat ηOfList hN hL hC _ _ =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true, bne_iff_ne] at hns
    cases ηNat with
    | here => exact absurd rfl (lookup_ne_here hN hns.1.1.1.1 rfl)
    | there ηNat' =>
      cases ηList with
      | here => exact absurd rfl (lookup_ne_here hL hns.1.1.1.2 rfl)
      | there ηList' =>
        have hnat : ∀ m : Nat, (Expr.natLit (.there ηNat') m : Expr (ζ.snoc (.inductive ι)) ℓ k').NoSelfCtorRecr := fun m => by
          induction m with
          | zero =>
            simp only [Expr.natLit, Expr.NoSelfCtorRecr]
            exact ⟨fun p => p.elim0, fun f => f.elim0, fun r => r.elim0⟩
          | succ m ih =>
            simp only [Expr.natLit, Expr.NoSelfCtorRecr]
            refine ⟨fun p => p.elim0, fun f => f.elim0, fun r => ?_⟩
            cases r using Fin.cases with
            | zero => exact ih
            | succ i => exact i.elim0
        have hcl : ∀ cs : List Char,
            (Expr.charList (.there ηNat') (.there ηList') ηChar ηOfNat cs : Expr (ζ.snoc (.inductive ι)) ℓ k').NoSelfCtorRecr := fun cs => by
          induction cs with
          | nil =>
            simp only [Expr.charList, Expr.NoSelfCtorRecr]
            refine ⟨fun p => ?_, fun f => f.elim0, fun r => r.elim0⟩
            cases p using Fin.cases with
            | zero =>
              simp only [Matrix.cons_val_zero, Expr.char, Expr.NoSelfCtorRecr]
              exact ⟨fun q => q.elim0, fun i => i.elim0⟩
            | succ i => exact i.elim0
          | cons c cs ih =>
            simp only [Expr.charList, Expr.NoSelfCtorRecr]
            refine ⟨fun p => ?_, fun f => ?_, fun r => ?_⟩
            · cases p using Fin.cases with
              | zero =>
                simp only [Matrix.cons_val_zero, Expr.char, Expr.NoSelfCtorRecr]
                exact ⟨fun q => q.elim0, fun i => i.elim0⟩
              | succ i => exact i.elim0
            · cases f using Fin.cases with
              | zero =>
                simp only [Matrix.cons_val_zero, Expr.charOfNat, Expr.NoSelfCtorRecr]
                exact ⟨trivial, hnat c.toNat⟩
              | succ i => exact i.elim0
            · cases r using Fin.cases with
              | zero => exact ih
              | succ i => exact i.elim0
        simp only [Expr.NoSelfCtorRecr]
        exact ⟨trivial, hcl str.toList⟩
  | proj => simp [KExpr.noSelfCtorRecr] at hns
  | app _ _ ihf iha =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact ⟨ihf hns.1, iha hns.2⟩
  | lam _ _ iht ihb =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact ⟨iht hns.1, ihb hns.2⟩
  | forallE _ _ iht ihb =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact ⟨iht hns.1, ihb hns.2⟩
  | letE _ _ _ iht ihv ihb =>
    simp only [KExpr.noSelfCtorRecr, Bool.and_eq_true] at hns
    exact ⟨iht hns.1.1, ihv hns.1.2, ihb hns.2⟩

theorem KExpr.noSelfCtorRecr_implies_noProj {selfPos : Nat} :
    ∀ {e : KExpr}, KExpr.noSelfCtorRecr selfPos e = true → e.noProj = true
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .head _, _ | .natLit _ _, _ | .strLit _ _, _ => by simp [KExpr.noProj]
  | .proj .., h => by simp [KExpr.noSelfCtorRecr] at h
  | .ind _ _ _ ps is, h => by
    simp only [KExpr.noSelfCtorRecr, KExpr.noProj, Bool.and_eq_true, Array.all_eq_true] at h ⊢
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simp only [Array.getElem_attach]
      have hi' : i < ps.size := by simpa using hi
      have hsub := noSelfCtorRecrArr_get h.1 i hi'
      have _ : sizeOf (ps[i]'hi') < sizeOf ps := Array.sizeOf_lt_of_mem (Array.getElem_mem hi')
      exact KExpr.noSelfCtorRecr_implies_noProj hsub
    · simp only [Array.getElem_attach]
      have hi' : i < is.size := by simpa using hi
      have hsub := noSelfCtorRecrArr_get h.2 i hi'
      have _ : sizeOf (is[i]'hi') < sizeOf is := Array.sizeOf_lt_of_mem (Array.getElem_mem hi')
      exact KExpr.noSelfCtorRecr_implies_noProj hsub
  | .ctor _ _ _ _ ps fds rs, h => by
    simp only [KExpr.noSelfCtorRecr, KExpr.noProj, Bool.and_eq_true, Array.all_eq_true] at h ⊢
    refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩
    · simp only [Array.getElem_attach]
      have hi' : i < ps.size := by simpa using hi
      have hsub := noSelfCtorRecrArr_get h.1.1.2 i hi'
      have _ : sizeOf (ps[i]'hi') < sizeOf ps := Array.sizeOf_lt_of_mem (Array.getElem_mem hi')
      exact KExpr.noSelfCtorRecr_implies_noProj hsub
    · simp only [Array.getElem_attach]
      have hi' : i < fds.size := by simpa using hi
      have hsub := noSelfCtorRecrArr_get h.1.2 i hi'
      have _ : sizeOf (fds[i]'hi') < sizeOf fds := Array.sizeOf_lt_of_mem (Array.getElem_mem hi')
      exact KExpr.noSelfCtorRecr_implies_noProj hsub
    · simp only [Array.getElem_attach]
      have hi' : i < rs.size := by simpa using hi
      have hsub := noSelfCtorRecrArr_get h.2 i hi'
      have _ : sizeOf (rs[i]'hi') < sizeOf rs := Array.sizeOf_lt_of_mem (Array.getElem_mem hi')
      exact KExpr.noSelfCtorRecr_implies_noProj hsub
  | .recr _ _ _ _ ps ms mins is maj, h => by
    simp only [KExpr.noSelfCtorRecr, KExpr.noProj, Bool.and_eq_true, Array.all_eq_true] at h ⊢
    refine ⟨⟨⟨⟨fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩, fun i hi => ?_⟩, ?_⟩
    · simp only [Array.getElem_attach]
      have hi' : i < ps.size := by simpa using hi
      have hsub := noSelfCtorRecrArr_get h.1.1.1.1.2 i hi'
      have _ : sizeOf (ps[i]'hi') < sizeOf ps := Array.sizeOf_lt_of_mem (Array.getElem_mem hi')
      exact KExpr.noSelfCtorRecr_implies_noProj hsub
    · simp only [Array.getElem_attach]
      have hi' : i < ms.size := by simpa using hi
      have hsub := noSelfCtorRecrArr_get h.1.1.1.2 i hi'
      have _ : sizeOf (ms[i]'hi') < sizeOf ms := Array.sizeOf_lt_of_mem (Array.getElem_mem hi')
      exact KExpr.noSelfCtorRecr_implies_noProj hsub
    · simp only [Array.getElem_attach]
      have hi' : i < mins.size := by simpa using hi
      have hsub := noSelfCtorRecrArr_get h.1.1.2 i hi'
      have _ : sizeOf (mins[i]'hi') < sizeOf mins := Array.sizeOf_lt_of_mem (Array.getElem_mem hi')
      exact KExpr.noSelfCtorRecr_implies_noProj hsub
    · simp only [Array.getElem_attach]
      have hi' : i < is.size := by simpa using hi
      have hsub := noSelfCtorRecrArr_get h.1.2 i hi'
      have _ : sizeOf (is[i]'hi') < sizeOf is := Array.sizeOf_lt_of_mem (Array.getElem_mem hi')
      exact KExpr.noSelfCtorRecr_implies_noProj hsub
    · exact KExpr.noSelfCtorRecr_implies_noProj h.2
  | .quot _ _ α r, h => by
    simp only [KExpr.noSelfCtorRecr, KExpr.noProj, Bool.and_eq_true] at h ⊢
    exact ⟨KExpr.noSelfCtorRecr_implies_noProj h.1, KExpr.noSelfCtorRecr_implies_noProj h.2⟩
  | .quotMk _ _ α r a, h => by
    simp only [KExpr.noSelfCtorRecr, KExpr.noProj, Bool.and_eq_true] at h ⊢
    exact ⟨⟨KExpr.noSelfCtorRecr_implies_noProj h.1.1, KExpr.noSelfCtorRecr_implies_noProj h.1.2⟩,
      KExpr.noSelfCtorRecr_implies_noProj h.2⟩
  | .quotLift _ _ _ α r β f hc a, h => by
    simp only [KExpr.noSelfCtorRecr, KExpr.noProj, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨⟨KExpr.noSelfCtorRecr_implies_noProj h.1.1.1.1.1, KExpr.noSelfCtorRecr_implies_noProj h.1.1.1.1.2⟩,
      KExpr.noSelfCtorRecr_implies_noProj h.1.1.1.2⟩, KExpr.noSelfCtorRecr_implies_noProj h.1.1.2⟩,
      KExpr.noSelfCtorRecr_implies_noProj h.1.2⟩, KExpr.noSelfCtorRecr_implies_noProj h.2⟩
  | .quotInd _ _ α r β f a, h => by
    simp only [KExpr.noSelfCtorRecr, KExpr.noProj, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨KExpr.noSelfCtorRecr_implies_noProj h.1.1.1.1, KExpr.noSelfCtorRecr_implies_noProj h.1.1.1.2⟩,
      KExpr.noSelfCtorRecr_implies_noProj h.1.1.2⟩, KExpr.noSelfCtorRecr_implies_noProj h.1.2⟩,
      KExpr.noSelfCtorRecr_implies_noProj h.2⟩
  | .app f a, h => by
    simp only [KExpr.noSelfCtorRecr, KExpr.noProj, Bool.and_eq_true] at h ⊢
    exact ⟨KExpr.noSelfCtorRecr_implies_noProj h.1, KExpr.noSelfCtorRecr_implies_noProj h.2⟩
  | .lam t b, h => by
    simp only [KExpr.noSelfCtorRecr, KExpr.noProj, Bool.and_eq_true] at h ⊢
    exact ⟨KExpr.noSelfCtorRecr_implies_noProj h.1, KExpr.noSelfCtorRecr_implies_noProj h.2⟩
  | .forallE t b, h => by
    simp only [KExpr.noSelfCtorRecr, KExpr.noProj, Bool.and_eq_true] at h ⊢
    exact ⟨KExpr.noSelfCtorRecr_implies_noProj h.1, KExpr.noSelfCtorRecr_implies_noProj h.2⟩
  | .letE t v b, h => by
    simp only [KExpr.noSelfCtorRecr, KExpr.noProj, Bool.and_eq_true] at h ⊢
    exact ⟨⟨KExpr.noSelfCtorRecr_implies_noProj h.1.1, KExpr.noSelfCtorRecr_implies_noProj h.1.2⟩,
      KExpr.noSelfCtorRecr_implies_noProj h.2⟩
termination_by e => sizeOf e
decreasing_by all_goals simp_wf; omega

private theorem snoc_get_there_map {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig}
    (I : Inductive ζ₀ ι) {sig : Sig} (η' : Head ζ₀ sig) :
    (E₀.snoc (.inductive I)).get (.there η') = (E₀.get η').map (.step .refl) :=
  Env.get_map (E₁ := E₀) (E₂ := E₀.snoc (.inductive I)) (.step .refl) η'

private theorem snoc_get_there_eq {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    {I₁ I₂ : Inductive ζ₀ ι} {sig : Sig} (η' : Head ζ₀ sig) :
    (E₀.snoc (.inductive I₁)).get (.there η') = (E₀.snoc (.inductive I₂)).get (.there η') :=
  (snoc_get_there_map E₀ I₁ η').trans (snoc_get_there_map E₀ I₂ η').symm

private theorem snoc_block_there_map {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι ι' : IndSig}
    (I : Inductive ζ₀ ι) (η' : Head ζ₀ (.inductive ι')) :
    ((E₀.snoc (.inductive I)).get (.there η')).block = (E₀.get η').block.map (.step .refl) := by
  rw [snoc_get_there_map, Entry.block_map]

private theorem snoc_there_ind_eq {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι ι' : IndSig}
    {I₁ I₂ : Inductive ζ₀ ι} (η' : Head ζ₀ (.inductive ι')) (a : Fin ι'.nnested)
    {α : Type _}
    (F : ∀ (B : Inductive (ζ₀.snoc (.inductive ι)) ι'),
      Entry (ζ₀.snoc (.inductive ι)) (.inductive (B.auxSorts a).containerSig) → α) :
    F ((E₀.snoc (.inductive I₁)).get (.there η')).block
      ((E₀.snoc (.inductive I₁)).get (((E₀.snoc (.inductive I₁)).get (.there η')).block.auxSorts a).head) =
    F ((E₀.snoc (.inductive I₂)).get (.there η')).block
      ((E₀.snoc (.inductive I₂)).get (((E₀.snoc (.inductive I₂)).get (.there η')).block.auxSorts a).head) := by
  suffices ∀ (B₁ B₂ : Inductive (ζ₀.snoc (.inductive ι)) ι'),
      B₁ = (E₀.get η').block.map (.step .refl) → B₂ = (E₀.get η').block.map (.step .refl) →
      F B₁ ((E₀.snoc (.inductive I₁)).get (B₁.auxSorts a).head) =
      F B₂ ((E₀.snoc (.inductive I₂)).get (B₂.auxSorts a).head) from
    this _ _ (snoc_block_there_map E₀ I₁ η') (snoc_block_there_map E₀ I₂ η')
  intro B₁ B₂ h1 h2; subst h1; subst h2
  exact congrArg (F _) (snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) ((E₀.get η').block.auxSorts a).head)

private theorem snoc_allIndexType_there {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι ι' : IndSig}
    {I₁ I₂ : Inductive ζ₀ ι} (η' : Head ζ₀ (.inductive ι')) {ℓ n : Nat}
    (ls : Fin ι'.nlevels → Level ℓ) (s : ι'.SortIdx)
    (ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (is : Fin (ι'.allNindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (i : Fin (ι'.allNindices s)) :
    (E₀.snoc (.inductive I₁)).allIndexType (.there η') ls s ps is i =
    (E₀.snoc (.inductive I₂)).allIndexType (.there η') ls s ps is i := by
  cases s with
  | inl _ => simp only [Env.allIndexType, snoc_get_there_map]
  | inr a =>
    exact snoc_there_ind_eq (I₁ := I₁) (I₂ := I₂) η' a fun B eA =>
      eA.block.indexType (B.auxLevels a ls) (B.auxSorts a).sort (B.auxParams (.there η') a ls ps)
        (fun j => is (j.cast (B.auxSorts a).nindices_eq)) (i.cast (B.auxSorts a).nindices_eq.symm)

private theorem snoc_allMotiveType_there {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι ι' : IndSig}
    {I₁ I₂ : Inductive ζ₀ ι} (η' : Head ζ₀ (.inductive ι')) {ℓ n : Nat}
    (ls : Fin ι'.nlevels → Level ℓ) (ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (l : Level ℓ) (t : ι'.SortIdx) :
    (E₀.snoc (.inductive I₁)).allMotiveType (.there η') ls ps l t =
    (E₀.snoc (.inductive I₂)).allMotiveType (.there η') ls ps l t := by
  cases t with
  | inl _ => simp only [Env.allMotiveType, Env.allMotiveTele, Env.allIndexTele, snoc_get_there_map]
  | inr a =>
    exact snoc_there_ind_eq (I₁ := I₁) (I₂ := I₂) η' a fun B eA =>
      Ctx.pi (.sort l)
        ((eA.block.indexTele (B.auxLevels a ls) (B.auxSorts a).sort (B.auxParams (.there η') a ls ps)).castEnd
            (by rw [(B.auxSorts a).nindices_eq])
          |>.snoc (B.sortType (.there η') (.inr a) ls (fun i => (ps i).wkN (ι'.allNindices (.inr a)))
            fun index => .var ⟨n + index.val, by omega⟩))

private theorem snoc_allCaseFnType_there {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι ι' : IndSig}
    {I₁ I₂ : Inductive ζ₀ ι} (η' : Head ζ₀ (.inductive ι')) {ℓ n : Nat}
    (ls : Fin ι'.nlevels → Level ℓ) (ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (ms : ι'.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (t : ι'.SortIdx) (c : Fin (ι'.allNctors t)) :
    (E₀.snoc (.inductive I₁)).allCaseFnType (.there η') ls ps ms t c =
    (E₀.snoc (.inductive I₂)).allCaseFnType (.there η') ls ps ms t c := by
  cases t with
  | inl _ =>
    simp only [Env.allCaseFnType, Env.allCaseType, Env.allCaseTele, Env.allFieldTele, Env.allIhTele,
      snoc_get_there_map]
  | inr a =>
    exact snoc_there_ind_eq (I₁ := I₁) (I₂ := I₂) η' a fun B eA =>
      let aux := B.auxSorts a
      let c' := c.cast aux.nctors_eq.symm
      let asig := ι'.auxCtors a c
      let fieldTele :=
        ((eA.block.ctors aux.sort c').fieldTele eA.block aux.head (B.auxLevels a ls)
          (B.auxParams (.there η') a ls ps)).castEnd
            (by
              have h := aux.ctorArity_eq c
              dsimp only at h
              dsimp only [IndSig.allCtorNfields, IndSig.allCtorNrecFields]
              rw [h.1, h.2])
      let ihTele := (aux.ctors c).ihTypesTele (.there η') ls ps ms
      let res :=
        Inductive.motiveResult
          ((((ms (.inr a)).wkN asig.ctorNfields).wkN asig.ctorNrecFields).wkN asig.nIhs)
          (fun index =>
            (eA.block.ctors aux.sort c').targetIndex (B.auxLevels a ls)
              (B.auxParams (.there η') a ls (asig.caseParams ps))
              (fun f => asig.caseOrdinary (f.cast (aux.ctorArity_eq c).1))
              (index.cast aux.nindices_eq.symm))
          (B.auxCtorTerm (.there η') ls (asig.caseParams ps) a c asig.caseOrdinary asig.caseRecursive)
      Ctx.pi res (fieldTele ++ ihTele)

private theorem snoc_auxIotaLhs_there {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι ι' : IndSig}
    {I₁ I₂ : Inductive ζ₀ ι} (η' : Head ζ₀ (.inductive ι')) {ℓ n : Nat}
    (ls : Fin ι'.nlevels → Level ℓ) (l : Level ℓ)
    (ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (ms : ι'.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (mins : (t : ι'.SortIdx) → Fin (ι'.allNctors t) → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (a : Fin ι'.nnested) (c : Fin (ι'.auxNctors a))
    (fds : Fin (ι'.auxCtors a c).ctorNfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (recFds : Fin (ι'.auxCtors a c).ctorNrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    (E₀.snoc (.inductive I₁)).auxIotaLhs (.there η') ls l ps ms mins a c fds recFds =
    (E₀.snoc (.inductive I₂)).auxIotaLhs (.there η') ls l ps ms mins a c fds recFds :=
  snoc_there_ind_eq (I₁ := I₁) (I₂ := I₂) η' a fun B eA =>
    Expr.recr (.there η') (.inr a) ls l ps ms mins
      (fun index =>
        (eA.block.ctors (B.auxSorts a).sort (c.cast (B.auxSorts a).nctors_eq.symm)).targetIndex
          (B.auxLevels a ls) (B.auxParams (.there η') a ls ps)
          (fun f => fds (f.cast ((B.auxSorts a).ctorArity_eq c).1))
          (index.cast (B.auxSorts a).nindices_eq.symm))
      (B.auxCtorTerm (.there η') ls ps a c fds recFds)

private theorem snoc_auxIotaType_there {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι ι' : IndSig}
    {I₁ I₂ : Inductive ζ₀ ι} (η' : Head ζ₀ (.inductive ι')) {ℓ n : Nat}
    (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (ms : ι'.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (a : Fin ι'.nnested) (c : Fin (ι'.auxNctors a))
    (fds : Fin (ι'.auxCtors a c).ctorNfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (recFds : Fin (ι'.auxCtors a c).ctorNrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    (E₀.snoc (.inductive I₁)).auxIotaType (.there η') ls ps ms a c fds recFds =
    (E₀.snoc (.inductive I₂)).auxIotaType (.there η') ls ps ms a c fds recFds :=
  snoc_there_ind_eq (I₁ := I₁) (I₂ := I₂) η' a fun B eA =>
    Inductive.motiveResult (ms (.inr a))
      (fun index =>
        (eA.block.ctors (B.auxSorts a).sort (c.cast (B.auxSorts a).nctors_eq.symm)).targetIndex
          (B.auxLevels a ls) (B.auxParams (.there η') a ls ps)
          (fun f => fds (f.cast ((B.auxSorts a).ctorArity_eq c).1))
          (index.cast (B.auxSorts a).nindices_eq.symm))
      (B.auxCtorTerm (.there η') ls ps a c fds recFds)

private theorem snoc_auxOrdFieldType_there {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι ι' : IndSig}
    {I₁ I₂ : Inductive ζ₀ ι} (η' : Head ζ₀ (.inductive ι')) {ℓ n : Nat}
    (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (a : Fin ι'.nnested) (c : Fin (ι'.auxNctors a))
    (fds : Fin (ι'.auxCtors a c).ctorNfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (f : Fin (ι'.auxCtors a c).ctorNfields) :
    (let I := ((E₀.snoc (.inductive I₁)).get (.there η')).block
     let aux := I.auxSorts a
     let I_a := ((E₀.snoc (.inductive I₁)).get aux.head).block
     let c' := c.cast aux.nctors_eq.symm
     ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I.auxLevels a ls}.subst
       (Fin.append (I.auxParams (.there η') a ls ps) fun previous : Fin f.val =>
         fds (previous.castLE f.isLt.le))) =
    (let I := ((E₀.snoc (.inductive I₂)).get (.there η')).block
     let aux := I.auxSorts a
     let I_a := ((E₀.snoc (.inductive I₂)).get aux.head).block
     let c' := c.cast aux.nctors_eq.symm
     ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I.auxLevels a ls}.subst
       (Fin.append (I.auxParams (.there η') a ls ps) fun previous : Fin f.val =>
         fds (previous.castLE f.isLt.le))) :=
  snoc_there_ind_eq (I₁ := I₁) (I₂ := I₂) η' a fun B eA =>
    let aux := B.auxSorts a
    let c' := c.cast aux.nctors_eq.symm
    ((eA.block.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{B.auxLevels a ls}.subst
      (Fin.append (B.auxParams (.there η') a ls ps) fun previous : Fin f.val =>
        fds (previous.castLE f.isLt.le))

private theorem snoc_auxRecFieldType_there {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι ι' : IndSig}
    {I₁ I₂ : Inductive ζ₀ ι} (η' : Head ζ₀ (.inductive ι')) {ℓ n : Nat}
    (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (a : Fin ι'.nnested) (c : Fin (ι'.auxNctors a))
    (fds : Fin (ι'.auxCtors a c).ctorNfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (f : Fin (ι'.auxCtors a c).ctorNrecFields) :
    (let I := ((E₀.snoc (.inductive I₁)).get (.there η')).block
     let aux := I.auxSorts a
     let I_a := ((E₀.snoc (.inductive I₁)).get aux.head).block
     let c' := c.cast aux.nctors_eq.symm
     ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
       I_a aux.head (I.auxLevels a ls) (I.auxParams (.there η') a ls ps)
       (Fin.append (I.auxParams (.there η') a ls ps) fun g => fds (g.cast (aux.ctorArity_eq c).1))) =
    (let I := ((E₀.snoc (.inductive I₂)).get (.there η')).block
     let aux := I.auxSorts a
     let I_a := ((E₀.snoc (.inductive I₂)).get aux.head).block
     let c' := c.cast aux.nctors_eq.symm
     ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
       I_a aux.head (I.auxLevels a ls) (I.auxParams (.there η') a ls ps)
       (Fin.append (I.auxParams (.there η') a ls ps) fun g => fds (g.cast (aux.ctorArity_eq c).1))) :=
  snoc_there_ind_eq (I₁ := I₁) (I₂ := I₂) η' a fun B eA =>
    let aux := B.auxSorts a
    let c' := c.cast aux.nctors_eq.symm
    ((eA.block.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
      eA.block aux.head (B.auxLevels a ls) (B.auxParams (.there η') a ls ps)
      (Fin.append (B.auxParams (.there η') a ls ps) fun g => fds (g.cast (aux.ctorArity_eq c).1))

/-- `DefeqNoRec E₀ I` depends only on `I.params`, `I.indices`, and `I.level` (never on
`I.ctors` or `I.auxSorts`), because `HeadRuleSet.noRec` allows only `indDF` at `Head.here`. -/
theorem DefeqNoRec.of_header_eq {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    {I₁ I₂ : Inductive ζ₀ ι}
    (hp : I₁.params = I₂.params) (hi : I₁.indices = I₂.indices) (hl : I₁.level = I₂.level)
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {e₁ e₂ t : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (h : DefeqNoRec E₀ I₁ Γ e₁ e₂ t) :
    DefeqNoRec E₀ I₂ Γ e₁ e₂ t := by
  induction h with
  | var _ ih => exact .var ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | sortDF => exact .sortDF
  | @constDF _ _ _ _ η _ _ _ hK iht =>
    cases η with
    | there η' =>
      simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using
        DefeqR.constDF (E := E₀.snoc (.inductive I₂))
          (by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using iht) hK
  | @indDF _ _ ι' η s ls ps₁ ps₂ is₁ is₂ _ _ hK ihps ihis =>
    cases η with
    | there η' =>
      simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using
        DefeqR.indDF (E := E₀.snoc (.inductive I₂))
          (fun p => by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using ihps p)
          (fun i => by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using ihis i) hK
    | here =>
      have hpt : ∀ p, ((E₀.snoc (.inductive I₁)).get .here).block.paramType ls ps₁ p =
          ((E₀.snoc (.inductive I₂)).get .here).block.paramType ls ps₁ p := fun p => by
        change (I₁.map (.step .refl)).paramType ls ps₁ p = (I₂.map (.step .refl)).paramType ls ps₁ p
        unfold Inductive.paramType
        simp [Inductive.map, hp]
      have hit : ∀ i, ((E₀.snoc (.inductive I₁)).get .here).block.indexType ls s ps₁ is₁ i =
          ((E₀.snoc (.inductive I₂)).get .here).block.indexType ls s ps₁ is₁ i := fun i => by
        change (I₁.map (.step .refl)).indexType ls s ps₁ is₁ i = (I₂.map (.step .refl)).indexType ls s ps₁ is₁ i
        unfold Inductive.indexType
        simp [Inductive.map, hi]
      have hlv : ((E₀.snoc (.inductive I₁)).get .here).block.level =
          ((E₀.snoc (.inductive I₂)).get .here).block.level := by
        change (I₁.map (.step .refl)).level = (I₂.map (.step .refl)).level
        simp [Inductive.map, hl]
      rw [hlv]
      exact .indDF (fun p => hpt p ▸ ihps p) (fun i => hit i ▸ ihis i) hK
  | @ctorDF _ _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK ihps ihf ihr ihft ihrt iht =>
    cases η with
    | here => cases hK
    | there η' =>
      simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using
        DefeqR.ctorDF (E := E₀.snoc (.inductive I₂))
          (fun p => by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using ihps p)
          (fun f => by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using ihf f)
          (fun f => by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using ihr f)
          (fun f => by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using ihft f)
          (fun f => by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using ihrt f)
          (by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using iht) hK
  | @recrDF _ _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK ihps ihms ihmins ihis ihmaj ihres =>
    cases η with
    | here => cases hK
    | there η' =>
      exact DefeqR.recrDF (E := E₀.snoc (.inductive I₂))
        (by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using ‹_›)
        (fun p => by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using ihps p)
        (fun t => snoc_allMotiveType_there (I₁ := I₁) (I₂ := I₂) η' _ _ _ t ▸ ihms t)
        (fun t c => snoc_allCaseFnType_there (I₁ := I₁) (I₂ := I₂) η' _ _ _ t c ▸ ihmins t c)
        (fun i => snoc_allIndexType_there (I₁ := I₁) (I₂ := I₂) η' _ _ _ _ i ▸ ihis i)
        (by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using ihmaj)
        ihres hK
  | appDF _ _ _ _ _ iht iht' ihf iha ihres => exact .appDF iht iht' ihf iha ihres
  | lamDF _ _ _ _ _ iht iht' iht₂' ihe₁ ihe₂ => exact .lamDF iht iht' iht₂' ihe₁ ihe₂
  | forallEDF _ _ _ iht ih₁ ih₂ => exact .forallEDF iht ih₁ ih₂
  | defeqDF _ _ iht ihe => exact .defeqDF iht ihe
  | beta _ _ _ _ _ _ iht iht' ihe' ihe ihte ihee => exact .beta iht iht' ihe' ihe ihte ihee
  | zeta _ _ _ _ iht ihv ihr ihe => exact .zeta iht ihv ihr ihe
  | eta _ _ _ _ _ iht iht' ihtw ihew ihe => exact .eta iht iht' ihtw ihew ihe
  | @etaStruct _ _ _ η _ _ _ _ _ _ hs _ _ _ hK ihps ihmaj ihreb =>
    cases η with
    | here => cases hK
    | there η' =>
      have hs' := snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η' ▸ hs
      have hres := DefeqR.etaStruct (E := E₀.snoc (.inductive I₂)) hs'
        (fun p => by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using ihps p)
        ihmaj
        (by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using ihreb) hK
      simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using hres
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | @iota _ _ _ η _ _ _ _ _ _ _ _ _ hal _ _ _ _ _ _ _ _ hK ihps ihms ihmins ihf ihr iht ihl ihra =>
    cases η with
    | here => cases hK
    | there η' =>
      have hres := DefeqR.iota (E := E₀.snoc (.inductive I₂))
        (by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using hal)
        (fun p => by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using ihps p)
        (fun t => snoc_allMotiveType_there (I₁ := I₁) (I₂ := I₂) η' _ _ _ t ▸ ihms t)
        (fun t c => snoc_allCaseFnType_there (I₁ := I₁) (I₂ := I₂) η' _ _ _ t c ▸ ihmins t c)
        (fun f => by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using ihf f)
        (fun f => by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using ihr f)
        (by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using iht)
        (by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using ihl)
        (by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using ihra) hK
      simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using hres
  | @auxIota _ _ _ η a _ _ _ _ _ _ _ _ hal _ _ _ _ _ _ _ _ hK ihps ihms ihmins ihf ihr iht ihl ihra =>
    cases η with
    | here => cases hK
    | there η' =>
      have hres := DefeqR.auxIota (E := E₀.snoc (.inductive I₂))
        (by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using hal)
        (fun p => by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using ihps p)
        (fun t => snoc_allMotiveType_there (I₁ := I₁) (I₂ := I₂) η' _ _ _ t ▸ ihms t)
        (fun t c => snoc_allCaseFnType_there (I₁ := I₁) (I₂ := I₂) η' _ _ _ t c ▸ ihmins t c)
        (fun f => snoc_auxOrdFieldType_there (I₁ := I₁) (I₂ := I₂) η' _ _ a _ _ f ▸ ihf f)
        (fun f => snoc_auxRecFieldType_there (I₁ := I₁) (I₂ := I₂) η' _ _ a _ _ f ▸ ihr f)
        (snoc_auxIotaType_there (I₁ := I₁) (I₂ := I₂) η' _ _ _ a _ _ _ ▸ iht)
        (snoc_auxIotaLhs_there (I₁ := I₁) (I₂ := I₂) η' _ _ _ _ _ a _ _ _ ▸
          snoc_auxIotaType_there (I₁ := I₁) (I₂ := I₂) η' _ _ _ a _ _ _ ▸ ihl)
        (by simpa only [snoc_auxIotaType_there (I₁ := I₁) (I₂ := I₂) η' _ _ _ a _ _ _,
          snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using ihra) hK
      simpa only [snoc_auxIotaLhs_there (I₁ := I₁) (I₂ := I₂) η' _ _ _ _ _ a _ _ _,
        snoc_auxIotaType_there (I₁ := I₁) (I₂ := I₂) η' _ _ _ a _ _ _,
        snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using hres
  | @delta _ _ _ η _ _ _ _ hK iht ihv =>
    cases η with
    | there η' =>
      simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using
        DefeqR.delta (E := E₀.snoc (.inductive I₂))
          (by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using iht)
          (by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using ihv) hK
  | @quotDF _ _ _ η _ _ _ _ _ _ _ hK ihα ihr =>
    cases η with | there η' => exact .quotDF ihα ihr hK
  | @quotMkDF _ _ _ η _ _ _ _ _ _ _ _ _ _ hK ihα ihr iha =>
    cases η with | there η' => exact .quotMkDF ihα ihr iha hK
  | @quotLiftDF _ _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK ihα ihr ihβ ihf ihh iha =>
    cases η with
    | there η' =>
      exact DefeqR.quotLiftDF (E := E₀.snoc (.inductive I₂)) ihα ihr ihβ ihf
        (by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using ihh) iha hK
  | @quotIndDF _ _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK ihα ihr ihβ ihf iha ihres =>
    cases η with | there η' => exact .quotIndDF ihα ihr ihβ ihf iha ihres hK
  | @quotIota _ _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK ihα ihr ihβ ihf ihh iha ihl ihra =>
    cases η with
    | there η' =>
      exact DefeqR.quotIota (E := E₀.snoc (.inductive I₂)) ihα ihr ihβ ihf
        (by simpa only [snoc_get_there_eq (I₁ := I₁) (I₂ := I₂) η'] using ihh) iha ihl ihra hK

theorem TypeEqNoRec.of_header_eq {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    {I₁ I₂ : Inductive ζ₀ ι}
    (hp : I₁.params = I₂.params) (hi : I₁.indices = I₂.indices) (hl : I₁.level = I₂.level)
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {t₁ t₂ : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (h : TypeEqNoRec E₀ I₁ Γ t₁ t₂) :
    TypeEqNoRec E₀ I₂ Γ t₁ t₂ := by
  induction h with
  | single d =>
    obtain ⟨u, hd⟩ := d
    exact .single ⟨u, DefeqNoRec.of_header_eq hp hi hl hd⟩
  | tail _ d ih =>
    obtain ⟨u, hd⟩ := d
    exact .tail ih ⟨u, DefeqNoRec.of_header_eq hp hi hl hd⟩

theorem TeleWFNoRec.of_header_eq {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    {I₁ I₂ : Inductive ζ₀ ι}
    (hp : I₁.params = I₂.params) (hi : I₁.indices = I₂.indices) (hl : I₁.level = I₂.level)
    {ℓ n m : Nat} {P : Level ℓ → Prop}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m}
    (h : TeleWFNoRec E₀ I₁ P Γ Δ) :
    TeleWFNoRec E₀ I₂ P Γ Δ := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih =>
    obtain ⟨u, hPu, hty⟩ := ht
    exact .snoc ih ⟨u, hPu, DefeqNoRec.of_header_eq hp hi hl hty⟩

/-! ### Part 2: Instantiation and single-variable substitution wrappers over `KExpr.instSubst` -/

theorem KExpr.instLevels0_denotes {ζ : Sigs} {E : Env ζ} {ℓ₁ ℓ₂ : Nat}
    {fls : Array FLevel} {rls : Fin ℓ₁ → RawLevel ℓ₂}
    {e : KExpr} {e' : Expr ζ ℓ₁ 0}
    (hfls : fls.size = ℓ₁)
    (hdfls : ∀ j : Fin ℓ₁, FLevel.Denotes (fls[j.val]'(hfls.symm ▸ j.isLt)) (rls j))
    (he : KExpr.Denotes E ℓ₁ 0 e e') :
    KExpr.Denotes E ℓ₂ 0 (e.instSubst fls #[] 0) (e'{fun j => (⟦rls j⟧ : Level ℓ₂)}) := by
  have h := KExpr.instSubst_denotes (m := 0) (n := 0) (c := 0) (sub := #[]) (σ := Subst.id)
    hfls hdfls rfl (fun i => i.elim0) he
  change KExpr.Denotes E ℓ₂ 0 (e.instSubst fls #[] 0) (Expr.instL (fun j => (⟦rls j⟧ : Level ℓ₂)) e')
  simpa [Subst.liftN, Expr.subst_id] using h

theorem KExpr.instSubst0_denotes {ζ : Sigs} {E : Env ζ} {ℓ₁ ℓ₂ m n : Nat}
    {fls : Array FLevel} {rls : Fin ℓ₁ → RawLevel ℓ₂}
    {sub : Array KExpr} {σ : Subst ζ ℓ₂ m n}
    {e : KExpr} {e' : Expr ζ ℓ₁ m}
    (hfls : fls.size = ℓ₁)
    (hdfls : ∀ j : Fin ℓ₁, FLevel.Denotes (fls[j.val]'(hfls.symm ▸ j.isLt)) (rls j))
    (hsub : sub.size = m)
    (hdsub : ∀ i : Fin m, KExpr.Denotes E ℓ₂ n (sub[i.val]'(hsub.symm ▸ i.isLt)) (σ i))
    (he : KExpr.Denotes E ℓ₁ m e e') :
    KExpr.Denotes E ℓ₂ n (e.instSubst fls sub 0)
      ((e'{fun j => (⟦rls j⟧ : Level ℓ₂)}).subst σ) :=
  KExpr.instSubst_denotes (c := 0) hfls hdfls hsub hdsub he

/-- Substitute `arg` for de Bruijn index 0 in `e` at scope `(ℓ, n + 1)`, returning scope `(ℓ, n)`. -/
def KExpr.subst1At (ℓ n : Nat) (arg e : KExpr) : KExpr :=
  e.instSubst (FLevel.params ℓ) ((Array.ofFn fun i : Fin n => KExpr.bvar (n - 1 - i.val)).push arg) 0

theorem KExpr.subst1At_denotes {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {arg e : KExpr} {arg' : Expr ζ ℓ n} {e' : Expr ζ ℓ (n + 1)}
    (harg : KExpr.Denotes E ℓ n arg arg')
    (he : KExpr.Denotes E ℓ (n + 1) e e') :
    KExpr.Denotes E ℓ n (KExpr.subst1At ℓ n arg e) (e'.inst arg') := by
  unfold KExpr.subst1At Expr.inst
  have hsubSz : ((Array.ofFn fun i : Fin n => KExpr.bvar (n - 1 - i.val)).push arg).size = n + 1 := by
    simp
  have hsubDen : ∀ i : Fin (n + 1),
      KExpr.Denotes E ℓ n
        (((Array.ofFn fun j : Fin n => KExpr.bvar (n - 1 - j.val)).push arg)[i.val]'(hsubSz.symm ▸ i.isLt))
        ((Subst.id.extend arg') i) := by
    intro i
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.val_last, Subst.extend_last]
      have hget : ((Array.ofFn fun j : Fin n => KExpr.bvar (n - 1 - j.val)).push arg)[n]'(by simp) = arg := by
        have hsz : (Array.ofFn fun j : Fin n => KExpr.bvar (n - 1 - j.val)).size = n := by simp
        simpa [hsz] using Array.getElem_push_eq (xs := Array.ofFn fun j : Fin n => KExpr.bvar (n - 1 - j.val)) (x := arg)
      rw [hget]
      exact harg
    | cast w =>
      simp only [Fin.val_castSucc, Subst.extend_castSucc, Subst.id]
      have hget : ((Array.ofFn fun j : Fin n => KExpr.bvar (n - 1 - j.val)).push arg)[w.val]'(by simp; omega) =
          .bvar (n - 1 - w.val) := by
        rw [Array.getElem_push_lt (by simp), Array.getElem_ofFn]
      rw [hget]
      have hw : (⟨n - 1 - (n - 1 - w.val), by omega⟩ : Var n) = w := Fin.ext (by simp; omega)
      have hb : KExpr.Denotes E ℓ n (.bvar (n - 1 - w.val)) (.var ⟨n - 1 - (n - 1 - w.val), by omega⟩) :=
        .bvar (by omega)
      rwa [hw] at hb
  have h := KExpr.instSubst0_denotes (rls := RawLevel.param)
    (by simp : (FLevel.params ℓ).size = ℓ)
    (fun j => by simpa using FLevel.denotes_params j)
    hsubSz hsubDen he
  have hinstL : (e'{fun j => (⟦RawLevel.param j⟧ : Level ℓ)}) = e' := by
    have hfun : (fun j : Fin ℓ => (⟦RawLevel.param j⟧ : Level ℓ)) = Level.param := by
      funext j; rfl
    rw [hfun, Expr.instL_param]
  rw [hinstL] at h
  exact h

/-! ### Part 3: Family-only (`DefeqNoRec`) checker for nested inductive certificates -/

/-- Header-only denotation of a candidate inductive block `kI` (only `nlevels`, `params`, `indices`, `level`). -/
structure KIndHeader.Denotes {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig}
    (kI : KInductive) (I : Inductive ζ₀ ι) : Prop where
  nlevelsEq : kI.nlevels = ι.nlevels
  params : KTele.Denotes E₀ ι.nlevels 0 ι.nparams kI.params I.params
  indicesSize : kI.indices.size = ι.nsorts
  indices : ∀ s : Fin ι.nsorts,
    KTele.Denotes E₀ ι.nlevels ι.nparams (ι.nparams + ι.nindices s)
      (kI.indices[s.val]'(indicesSize.symm ▸ s.isLt)) (I.indices s)
  level : ∃ rl : RawLevel ι.nlevels, FLevel.Denotes kI.level rl ∧ ⟦rl⟧ = I.level

/-- Look up an inductive block's header (`nlevels, params, indices, level`) at `pos` in `kE₀` or at `selfPos := kE₀.size`. -/
def getNoRecIndHeader (kE₀ : KEnv) (kI : KInductive) (pos : Nat) :
    Option (Nat × Array KExpr × Array (Array KExpr) × FLevel) :=
  if pos == kE₀.size then
    some (kI.nlevels, kI.params, kI.indices, kI.level)
  else
    match kE₀[pos]? with
    | some (.inductive kIa) => some (kIa.nlevels, kIa.params, kIa.indices, kIa.level)
    | _ => none

/-- Look up the type of a variable `bvar idx` in context `ctx`, already lifted to scope `ctx.size`. -/
def ctxLookupType (ctx : Array KExpr) (idx : Nat) : Option KExpr :=
  if h : idx < ctx.size then
    some ((ctx[ctx.size - 1 - idx]'(by omega)).lift 0 (idx + 1))
  else none

private theorem ctx_get_eq_rename {ζ : Sigs} {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) (v : Var n) :
    Γ.get v = (Γ.entry (Nat.zero_le v.val) v.isLt).rename (fun w => ⟨w.val, by omega⟩) := by
  induction Γ with
  | nil => exact v.elim0
  | @snoc c Γ t ih =>
    cases v using Fin.lastCases with
    | last =>
      simp only [Ctx.get_last, Fin.val_last, Ctx.entry_snoc_self, Expr.wk, Expr.wkFrom]
      congr 1; funext w; simp [Ren.wkFrom, Fin.ext_iff, w.isLt]
    | cast w =>
      have hne : w.val ≠ c := Nat.ne_of_lt w.isLt
      simp only [Ctx.get, Fin.val_castSucc, hne, ↓reduceDIte, Fin.castLT_castSucc,
        Ctx.entry_snoc_of_lt _ _ _ _ w.isLt, ih w, Expr.wk, Expr.wkFrom, Expr.rename_rename]
      congr 1; funext u; simp [Ren.comp, Ren.wkFrom, Nat.lt_trans u.isLt w.isLt]

theorem ctxLookupType_denotes {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {ctx : Array KExpr} {Γ : Ctx ζ ℓ 0 n}
    (hctx : KTele.Denotes E ℓ 0 n ctx Γ) {idx : Nat} {ty : KExpr}
    (hlu : ctxLookupType ctx idx = some ty) :
    ∃ hlt : idx < n, KExpr.Denotes E ℓ n ty (Γ.get ⟨n - 1 - idx, by omega⟩) := by
  unfold ctxLookupType at hlu
  split at hlu
  · rename_i hlt
    have hlt' : idx < n := by have := hctx.size; omega
    simp only [Option.some.injEq] at hlu
    subst hlu
    refine ⟨hlt', ?_⟩
    have hcast : ∀ {m : Nat} (hm : m = n - 1 - idx) (h1 : 0 ≤ m) (h2 : m < n),
        KExpr.Denotes E ℓ m (ctx[n - 1 - idx]'(by have := hctx.size; omega)) (Γ.entry h1 h2) →
        KExpr.Denotes E ℓ (n - 1 - idx) (ctx[n - 1 - idx]'(by have := hctx.size; omega))
          (Γ.entry (Nat.zero_le (n - 1 - idx)) (by omega)) := by
      intro m hm _ _ h; subst hm; exact h
    have hent0 := hcast (Nat.zero_add _) _ _ (hctx.entries (n - 1 - idx) (by omega))
    have hget : ctx[ctx.size - 1 - idx]'(by omega) = ctx[n - 1 - idx]'(by have := hctx.size; omega) := by
      congr 1; have := hctx.size; omega
    rw [hget, ctx_get_eq_rename]
    have h1 := KExpr.lift0_denotes (d := idx + 1) hent0
    rw [Expr.wkN_eq_rename] at h1
    have hgen : ∀ {k : Nat} (hk : n - 1 - idx + (idx + 1) = k),
        KExpr.Denotes E ℓ k ((ctx[n - 1 - idx]'(by have := hctx.size; omega)).lift 0 (idx + 1))
          ((Γ.entry (Nat.zero_le (n - 1 - idx)) (by omega)).rename (fun w => ⟨w.val, by omega⟩)) := by
      intro k hk; subst hk; exact h1
    exact hgen (by omega)
  · cases hlu

/-- Instantiate a telescope `tele` of length `m` at level args `ls` and prefix args `prefixArgs`
(with `args[0..i-1]` already checked). -/
def instTeleEntry (ls : Array FLevel) (prefixArgs : Array KExpr) (args : Array KExpr)
    (tele : Array KExpr) (i : Nat) (hi : i < tele.size) : KExpr :=
  tele[i].instSubst ls (prefixArgs ++ args.extract 0 i) 0

/-- Build the `KExpr` for `Inductive.motiveType` (primary or auxiliary sort `t`) of an earlier block
`kIa` at `pos` instantiated at `(fls, fl, ps)`. -/
def noRecMotiveType (kE₀ : KEnv) (pos : Nat) (kIa : KInductive) (fls : Array FLevel) (fl : FLevel)
    (ps : Array KExpr) (t : Sum Nat Nat) : Option KExpr :=
  match t with
  | .inl s₀ => do
    let idxTele ← kIa.indices[s₀]?
    pure ((kMotiveTypeExpr pos s₀ kIa.nlevels kIa.params.size idxTele).instSubst (fls.push fl) ps 0)
  | .inr a => do
    let kaux ← kIa.auxSorts[a]?
    match kE₀[kaux.containerPos]? with
    | some (.inductive kIc) => do
      let idxTele ← kIc.indices[kaux.sort]?
      let auxLs := kaux.levels.map (·.inst fls)
      let auxPs := kaux.params.map (·.instSubst fls ps 0)
      pure ((kMotiveTypeExpr kaux.containerPos kaux.sort kIc.nlevels kIc.params.size idxTele).instSubst
        (auxLs.push fl) auxPs 0)
    | _ => none

/-- Build the `KExpr` for `Env.allCaseFnType` of an earlier block `kIa` at `pos`. -/
def noRecCaseFnType (kE₀ : KEnv) (pos : Nat) (kIa : KInductive) (fls : Array FLevel)
    (ps ms : Array KExpr) (t : Sum Nat Nat) (c : Nat) : KExpr :=
  match t with
  | .inl s₀ => (kPrimaryCaseFnTypeExpr pos s₀ c kIa).instSubst fls (ms ++ ps) 0
  | .inr a => (kAuxCaseFnTypeExpr kE₀ pos a c kIa).instSubst fls (ms ++ ps) 0

/-- Build the primary iota RHS `KExpr` for an earlier block `kIa` at `pos`. -/
def noRecPrimaryIotaRhs (pos : Nat) (kIa : KInductive) (kc : KCtor) (fls : Array FLevel) (fl : FLevel)
    (ps ms mins fds recFds : Array KExpr) (vmin : KExpr) : KExpr :=
  let ihs := Array.ofFn fun r : Fin kc.recursive.size =>
    let krf := kc.recursive[r]
    (mkRecIHExpr pos kIa.nlevels kIa.params.size ms.size mins.size fds.size
      krf.target krf.tele krf.indices).instSubst (fls.push fl)
      (ms ++ mins ++ #[recFds[r.val]?.getD default] ++ ps ++ fds) 0
  kApps (kApps (kApps vmin fds) recFds) ihs

/-- Build the auxiliary iota RHS `KExpr` for an earlier block `kIa` at `pos`. -/
def noRecAuxIotaRhs (pos : Nat) (kIa : KInductive) (kac : KAuxCtor) (fls : Array FLevel) (fl : FLevel)
    (ps ms mins fds recFds : Array KExpr) (vmin : KExpr) : KExpr :=
  let ihs := Array.ofFn fun r : Fin kac.ihFieldPos.size =>
    let fp := kac.ihFieldPos[r]
    let target := kac.ihTarget[r.val]?.getD (.inl 0)
    let tele := kac.ihTele[r.val]?.getD #[]
    let idxs := kac.ihIndices[r.val]?.getD #[]
    let rVal := if fp < fds.size then fds[fp]?.getD default else recFds[fp - fds.size]?.getD default
    (mkRecIHExpr pos kIa.nlevels kIa.params.size ms.size mins.size (fds.size + recFds.size)
      target tele idxs).instSubst (fls.push fl)
      (ms ++ mins ++ #[rVal] ++ ps ++ fds ++ recFds) 0
  kApps (kApps (kApps vmin fds) recFds) ihs

mutual
/-- Infer a type AND weak-head-reduce `e` in the family-only fragment `DefeqNoRec`:
returns `(w, ty)` with `E'[Γ] ⊢[.noRec] e ≡ w : ty` and `E'[Γ] ⊢[.noRec] ty : .sort u`. -/
def noRecInferWhnf (kE₀ : KEnv) (kI : KInductive) (ℓ : Nat) :
    Nat → Bool → Array KExpr → KExpr → Option (KExpr × KExpr)
  | 0, _, _, _ => none
  | fuel + 1, reduce, ctx, e => do
    guard e.noProj
    let (w, ty) ← (match e with
    | .bvar idx => do
      let ty ← ctxLookupType ctx idx
      pure (.bvar idx, ty)
    | .sort fl => do
      guard (checkLevelValid ℓ fl)
      pure (.sort fl, .sort (.succ fl))
    | .const pos fls =>
      match kE₀[pos]? with
      | some (.axiom nlevels ty) => do
        guard (fls.size == nlevels && checkLevelsValid ℓ fls)
        pure (.const pos fls, (ty.instSubst fls #[] 0).lift 0 ctx.size)
      | some (.theorem nlevels ty) => do
        guard (fls.size == nlevels && checkLevelsValid ℓ fls)
        pure (.const pos fls, (ty.instSubst fls #[] 0).lift 0 ctx.size)
      | some (.opaque nlevels ty) => do
        guard (fls.size == nlevels && checkLevelsValid ℓ fls)
        pure (.const pos fls, (ty.instSubst fls #[] 0).lift 0 ctx.size)
      | some (.def nlevels ty val _) => do
        guard (fls.size == nlevels && checkLevelsValid ℓ fls)
        let ty' := (ty.instSubst fls #[] 0).lift 0 ctx.size
        -- Unfold definition via `DefeqR.delta` only when `reduce = true`.
        -- If `val'` contains `.proj` (e.g. a structure field projector like `Ord.compare`),
        -- keep `.const pos fls` so the `noProj` invariant holds without aborting inference.
        if !reduce then
          pure (.const pos fls, ty')
        else
          let val' := (val.instSubst fls #[] 0).lift 0 ctx.size
          match noRecWhnfAt kE₀ kI ℓ fuel ctx val' ty' with
          | some w => pure (w, ty')
          | none => pure (if val'.noProj then val' else .const pos fls, ty')
      | _ => none
    | .head kh => do
      guard (kh.pos < kE₀.size)
      let (lsEnv, tyKExpr) ← headTypeKExpr kE₀ kh
      guard (checkHeadValid kE₀ ℓ (FLevel.params ℓ) kh)
      let w := match headTermKExpr kE₀ kh with
        | some (lsTerm, tmKExpr) => (tmKExpr.instSubst lsTerm #[] 0).lift 0 ctx.size
        | none => .head kh
      pure (w, (tyKExpr.instSubst lsEnv #[] 0).lift 0 ctx.size)
    | .ind pos s fls ps is =>
      match getNoRecIndHeader kE₀ kI pos with
      | some (nlevels, params, indices, level) => do
        guard (fls.size == nlevels && checkLevelsValid ℓ fls)
        let idxTele ← indices[s]?
        guard (noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls #[] params ps)
        guard (noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls ps idxTele is)
        pure (.ind pos s fls ps is, .sort (level.inst fls))
      | none => none
    | .ctor pos s c fls ps fds recFds =>
      -- Strictly earlier constructors only (`pos < kE₀.size`)!
      match kE₀[pos]? with
      | some (.inductive kIa) => do
        guard (fls.size == kIa.nlevels && checkLevelsValid ℓ fls)
        let cs ← kIa.ctors[s]?
        let kc ← cs[c]?
        guard (noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls #[] kIa.params ps)
        guard (fds.size == kc.ordinary.size)
        guard (recFds.size == kc.recursive.size)
        let okOrd := (List.range kc.ordinary.size).all fun f =>
          let kf := kc.ordinary[f]?.getD default
          let fTy := kf.type.instSubst fls (ps ++ fds.extract 0 f) 0
          let arg := fds[f]?.getD default
          noRecCheck kE₀ kI ℓ fuel ctx arg fTy &&
          (noRecWhnfType kE₀ kI ℓ fuel ctx fTy).isSome
        guard okOrd
        let okRec := (List.range kc.recursive.size).all fun f =>
          let krf := kc.recursive[f]?.getD default
          let rfExpr := kRecFieldTypeExpr pos kIa kc.ordinary.size krf
          let fTy := rfExpr.instSubst fls (ps ++ fds) 0
          let arg := recFds[f]?.getD default
          noRecCheck kE₀ kI ℓ fuel ctx arg fTy &&
          (noRecWhnfType kE₀ kI ℓ fuel ctx fTy).isSome
        guard okRec
        let idxTele ← kIa.indices[s]?
        let tgtIs := kc.targetIndices.map fun ti => ti.instSubst fls (ps ++ fds) 0
        guard (noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls ps idxTele tgtIs)
        let retTy := KExpr.ind pos s fls ps tgtIs
        pure (.ctor pos s c fls ps fds recFds, retTy)
      | _ => none
    | .recr pos sNat fls fl ps ms mins is maj =>
      -- Strictly earlier recursors only (`pos < kE₀.size`)!
      match kE₀[pos]? with
      | some (.inductive kIa) => do
        guard (fls.size == kIa.nlevels && checkLevelsValid ℓ fls &&
          checkLevelValid ℓ fl && kIa.recAllowed ℓ fls fl)
        guard (noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls #[] kIa.params ps)
        guard (ms.size == kIa.motiveCount)
        guard (mins.size == kIa.minorCount)
        -- Check all motives (primary + auxiliary)
        let okMotivesP := (List.range kIa.nsorts).all fun t =>
          match noRecMotiveType kE₀ pos kIa fls fl ps (.inl t) with
          | some mTy => noRecCheck kE₀ kI ℓ fuel ctx (ms[t]?.getD default) mTy
          | none => false
        guard okMotivesP
        let okMotivesA := (List.range kIa.nnested).all fun a =>
          match noRecMotiveType kE₀ pos kIa fls fl ps (.inr a) with
          | some mTy => noRecCheck kE₀ kI ℓ fuel ctx (ms[kIa.nsorts + a]?.getD default) mTy
          | none => false
        guard okMotivesA
        -- Check all minors (primary + auxiliary)
        let okMinorsP := (List.range kIa.nsorts).all fun t =>
          match kIa.ctors[t]? with
          | some cs => (List.range cs.size).all fun c =>
              let cTy := noRecCaseFnType kE₀ pos kIa fls ps ms (.inl t) c
              noRecCheck kE₀ kI ℓ fuel ctx (mins[kIa.minorIdx (.inl t) c]?.getD default) cTy
          | none => false
        guard okMinorsP
        let okMinorsA := (List.range kIa.nnested).all fun a =>
          match kIa.auxSorts[a]? with
          | some kaux => (List.range kaux.ctors.size).all fun c =>
              let cTy := noRecCaseFnType kE₀ pos kIa fls ps ms (.inr a) c
              noRecCheck kE₀ kI ℓ fuel ctx (mins[kIa.minorIdx (.inr a) c]?.getD default) cTy
          | none => false
        guard okMinorsA
        -- Check indices and major for selected sort `sNat`
        let (okIdx, majTy, validSort) : Bool × KExpr × Bool :=
          match sNat with
          | .inl s₀ =>
            match kIa.indices[s₀]? with
            | some idxTele =>
              (noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls ps idxTele is,
               KExpr.ind pos s₀ fls ps is, true)
            | none => (false, .sort .zero, false)
          | .inr a =>
            match kIa.auxSorts[a]? with
            | some kaux =>
              match kE₀[kaux.containerPos]? with
              | some (.inductive kIc) =>
                match kIc.indices[kaux.sort]? with
                | some idxTele =>
                  let auxLs := kaux.levels.map (·.inst fls)
                  let auxPs := kaux.params.map (·.instSubst fls ps 0)
                  (noRecCheckTeleArgs kE₀ kI ℓ fuel ctx auxLs auxPs idxTele is,
                   KExpr.ind kaux.containerPos kaux.sort auxLs auxPs is, true)
                | none => (false, .sort .zero, false)
              | _ => (false, .sort .zero, false)
            | none => (false, .sort .zero, false)
        guard (validSort && okIdx)
        let (wmaj, tmaj) ← noRecInferWhnf kE₀ kI ℓ fuel true ctx maj
        guard (noRecConvType kE₀ kI ℓ fuel ctx tmaj majTy)
        let mHead ← ms[kIa.motiveIdx sNat]?
        let resTy := KExpr.app (kApps mHead is) maj
        guard (noRecCheck kE₀ kI ℓ fuel ctx resTy (.sort fl))
        -- Attempt iota reduction if `wmaj` is a matching constructor
        let fallback := pure (.recr pos sNat fls fl ps ms mins is maj, resTy)
        match sNat, wmaj with
        | .inl s₀, .ctor cpos cs c cfls cps fds recFds =>
          if cpos == pos && cs == s₀ && kLevelsEq ℓ cfls fls && cps == ps then
            match kIa.ctors[s₀]?.bind (·[c]?), mins[kIa.minorIdx (.inl s₀) c]?, kIa.indices[s₀]? with
            | some kc, some vmin, some idxTele =>
              if fds.size == kc.ordinary.size && recFds.size == kc.recursive.size then
                let okOrd := (List.range kc.ordinary.size).all fun f =>
                  let kf := kc.ordinary[f]?.getD default
                  noRecCheck kE₀ kI ℓ fuel ctx (fds[f]?.getD default)
                    (kf.type.instSubst fls (ps ++ fds.extract 0 f) 0)
                let okRec := (List.range kc.recursive.size).all fun f =>
                  let krf := kc.recursive[f]?.getD default
                  noRecCheck kE₀ kI ℓ fuel ctx (recFds[f]?.getD default)
                    ((kRecFieldTypeExpr pos kIa kc.ordinary.size krf).instSubst fls (ps ++ fds) 0)
                let tgtIs := kc.targetIndices.map (·.instSubst fls (ps ++ fds) 0)
                let iotaTy := KExpr.app (kApps mHead tgtIs) (.ctor pos s₀ c fls ps fds recFds)
                let rhs := noRecPrimaryIotaRhs pos kIa kc fls fl ps ms mins fds recFds vmin
                if okOrd && okRec &&
                    noRecConvTeleArgs kE₀ kI ℓ fuel ctx fls ps idxTele is tgtIs &&
                    noRecCheck kE₀ kI ℓ fuel ctx iotaTy (.sort fl) &&
                    noRecCheck kE₀ kI ℓ fuel ctx rhs iotaTy &&
                    noRecConvAt kE₀ kI ℓ fuel ctx resTy iotaTy (.sort fl) then
                  match noRecWhnfAt kE₀ kI ℓ fuel ctx rhs resTy with
                  | some w => pure (w, resTy)
                  | none => pure (rhs, resTy)
                else fallback
              else fallback
            | _, _, _ => fallback
          else fallback
        | .inr a, .ctor cpos cs c cfls cps fds recFds =>
          match kIa.auxSorts[a]? with
          | some kaux =>
            let auxLs := kaux.levels.map (·.inst fls)
            let auxPs := kaux.params.map (·.instSubst fls ps 0)
            if cpos == kaux.containerPos && cs == kaux.sort && kLevelsEq ℓ cfls auxLs && cps == auxPs then
              match kE₀[kaux.containerPos]? with
              | some (.inductive kIc) =>
                match kIc.ctors[kaux.sort]?.bind (·[c]?), kaux.ctors[c]?,
                      mins[kIa.minorIdx (.inr a) c]?, kIc.indices[kaux.sort]? with
                | some kcA, some kac, some vmin, some idxTele =>
                  if fds.size == kcA.ordinary.size && recFds.size == kcA.recursive.size then
                    let okOrd := (List.range kcA.ordinary.size).all fun f =>
                      let kf := kcA.ordinary[f]?.getD default
                      noRecCheck kE₀ kI ℓ fuel ctx (fds[f]?.getD default)
                        (kf.type.instSubst auxLs (auxPs ++ fds.extract 0 f) 0)
                    let okRec := (List.range kcA.recursive.size).all fun f =>
                      let krf := kcA.recursive[f]?.getD default
                      noRecCheck kE₀ kI ℓ fuel ctx (recFds[f]?.getD default)
                        ((kRecFieldTypeExpr kaux.containerPos kIc kcA.ordinary.size krf).instSubst
                          auxLs (auxPs ++ fds) 0)
                    let tgtIs := kcA.targetIndices.map (·.instSubst auxLs (auxPs ++ fds) 0)
                    let iotaTy := KExpr.app (kApps mHead tgtIs)
                      (.ctor kaux.containerPos kaux.sort c auxLs auxPs fds recFds)
                    let rhs := noRecAuxIotaRhs pos kIa kac fls fl ps ms mins fds recFds vmin
                    if okOrd && okRec &&
                        noRecConvTeleArgs kE₀ kI ℓ fuel ctx auxLs auxPs idxTele is tgtIs &&
                        noRecCheck kE₀ kI ℓ fuel ctx iotaTy (.sort fl) &&
                        noRecCheck kE₀ kI ℓ fuel ctx rhs iotaTy &&
                        noRecConvAt kE₀ kI ℓ fuel ctx resTy iotaTy (.sort fl) then
                      match noRecWhnfAt kE₀ kI ℓ fuel ctx rhs resTy with
                      | some w => pure (w, resTy)
                      | none => pure (rhs, resTy)
                    else fallback
                  else fallback
                | _, _, _, _ => fallback
              | _ => fallback
            else fallback
          | none => fallback
        | _, _ => fallback
      | _ => none
    | .quot pos fl α r =>
      match kE₀[pos]? with
      | some (.quot _ qr) => do
        guard (checkLevelValid ℓ fl)
        guard (noRecCheck kE₀ kI ℓ fuel ctx α (.sort fl))
        guard (noRecCheck kE₀ kI ℓ fuel ctx r (kQuotRelTypeExpr.instSubst #[fl] #[α] 0))
        pure (.quot pos fl α r, .sort (fl.quotLevel qr))
      | _ => none
    | .quotMk pos fl α r a =>
      match kE₀[pos]? with
      | some (.quot _ _) => do
        guard (checkLevelValid ℓ fl)
        guard (noRecCheck kE₀ kI ℓ fuel ctx α (.sort fl))
        guard (noRecCheck kE₀ kI ℓ fuel ctx r (kQuotRelTypeExpr.instSubst #[fl] #[α] 0))
        guard (noRecCheck kE₀ kI ℓ fuel ctx a α)
        pure (.quotMk pos fl α r a, .quot pos fl α r)
      | _ => none
    | .quotLift pos fl₁ fl₂ α r β f h a =>
      match kE₀[pos]? with
      | some (.quot eqPos _) => do
        guard (checkLevelValid ℓ fl₁ && checkLevelValid ℓ fl₂)
        guard (noRecCheck kE₀ kI ℓ fuel ctx α (.sort fl₁))
        guard (noRecCheck kE₀ kI ℓ fuel ctx r (kQuotRelTypeExpr.instSubst #[fl₁] #[α] 0))
        guard (noRecCheck kE₀ kI ℓ fuel ctx β (.sort fl₂))
        guard (noRecCheck kE₀ kI ℓ fuel ctx f (kArrowExpr.instSubst #[] #[α, β] 0))
        guard (noRecCheck kE₀ kI ℓ fuel ctx h
          ((kQuotCompatTypeExpr eqPos).instSubst #[fl₁, fl₂] #[α, r, β, f] 0))
        let (wa, ta) ← noRecInferWhnf kE₀ kI ℓ fuel true ctx a
        guard (noRecConvType kE₀ kI ℓ fuel ctx ta (.quot pos fl₁ α r))
        match wa with
        | .quotMk pos' fl' α' r' a₀ =>
          if pos' == pos && kLevelEq ℓ fl' fl₁ && α' == α && r' == r &&
              noRecCheck kE₀ kI ℓ fuel ctx a₀ α &&
              noRecCheck kE₀ kI ℓ fuel ctx (.app f a₀) β then
            match noRecWhnfAt kE₀ kI ℓ fuel ctx (.app f a₀) β with
            | some w => pure (w, β)
            | none => pure (.app f a₀, β)
          else pure (.quotLift pos fl₁ fl₂ α r β f h a, β)
        | _ => pure (.quotLift pos fl₁ fl₂ α r β f h a, β)
      | _ => none
    | .quotInd pos fl α r β f a =>
      match kE₀[pos]? with
      | some (.quot _ _) => do
        guard (checkLevelValid ℓ fl)
        guard (noRecCheck kE₀ kI ℓ fuel ctx α (.sort fl))
        guard (noRecCheck kE₀ kI ℓ fuel ctx r (kQuotRelTypeExpr.instSubst #[fl] #[α] 0))
        guard (noRecCheck kE₀ kI ℓ fuel ctx β ((kQuotMotiveTypeExpr pos).instSubst #[fl] #[α, r] 0))
        guard (noRecCheck kE₀ kI ℓ fuel ctx f ((kQuotMinorTypeExpr pos).instSubst #[fl] #[α, r, β] 0))
        guard (noRecCheck kE₀ kI ℓ fuel ctx a (.quot pos fl α r))
        let resTy := KExpr.app β a
        guard (noRecCheck kE₀ kI ℓ fuel ctx resTy (.sort .zero))
        pure (.quotInd pos fl α r β f a, resTy)
      | _ => none
    | .natLit _ _ | .strLit _ _ | .proj .. => none
    | .forallE t b => do
      let (_, u) ← noRecWhnfType kE₀ kI ℓ fuel ctx t
      let (_, v) ← noRecWhnfType kE₀ kI ℓ fuel (ctx.push t) b
      pure (.forallE t b, .sort (.imax u v))
    | .lam t b => do
      let _ ← noRecWhnfType kE₀ kI ℓ fuel ctx t
      let (_, tb) ← noRecInferWhnf kE₀ kI ℓ fuel false (ctx.push t) b
      pure (.lam t b, .forallE t tb)
    | .letE t v b => do
      let _ ← noRecWhnfType kE₀ kI ℓ fuel ctx t
      guard (noRecCheck kE₀ kI ℓ fuel ctx v t)
      let _ ← noRecInferWhnf kE₀ kI ℓ fuel false (ctx.push t) b
      noRecInferWhnf kE₀ kI ℓ fuel reduce ctx (KExpr.subst1At ℓ ctx.size v b)
    | .app f a => do
      let (wf, tf) ← noRecInferWhnf kE₀ kI ℓ fuel reduce ctx f
      let (wtf, _) ← noRecWhnfType kE₀ kI ℓ fuel ctx tf
      match wtf with
      | .forallE d cod => do
        let _ ← noRecWhnfType kE₀ kI ℓ fuel ctx d
        let _ ← noRecWhnfType kE₀ kI ℓ fuel (ctx.push d) cod
        guard (noRecCheck kE₀ kI ℓ fuel ctx a d)
        let resTy := KExpr.subst1At ℓ ctx.size a cod
        let _ ← noRecWhnfType kE₀ kI ℓ fuel ctx resTy
        match wf with
        | .lam td body =>
          if noRecConvType kE₀ kI ℓ fuel ctx td d then
            match noRecInferWhnf kE₀ kI ℓ fuel false (ctx.push td) body with
            | some (_, tb) =>
              if noRecConvType kE₀ kI ℓ fuel (ctx.push d) tb cod then
                let reduced := KExpr.subst1At ℓ ctx.size a body
                match noRecWhnfAt kE₀ kI ℓ fuel ctx reduced resTy with
                | some w => pure (w, resTy)
                | none => pure (reduced, resTy)
              else pure (.app wf a, resTy)
            | none => pure (.app wf a, resTy)
          else pure (.app wf a, resTy)
        | _ => pure (.app wf a, resTy)
      | _ => none : Option (KExpr × KExpr))
    guard (w.noProj && ty.noProj)
    pure (w, ty)

/-- Reduce `e` at a known type `ty` (producing `E'[Γ] ⊢[.noRec] e ≡ w : ty`). -/
def noRecWhnfAt (kE₀ : KEnv) (kI : KInductive) (ℓ : Nat) :
    Nat → Array KExpr → KExpr → KExpr → Option KExpr
  | 0, _, _, _ => none
  | fuel + 1, ctx, e, ty => do
    guard (e.noProj && ty.noProj)
    let (w, ty') ← noRecInferWhnf kE₀ kI ℓ fuel true ctx e
    guard (noRecConvType kE₀ kI ℓ fuel ctx ty' ty)
    pure w

/-- Weak-head reduce a type `t`, returning `(w, u)` with `E'[Γ] ⊢[.noRec] t ≡ w : .sort u`. -/
def noRecWhnfType (kE₀ : KEnv) (kI : KInductive) (ℓ : Nat) :
    Nat → Array KExpr → KExpr → Option (KExpr × FLevel)
  | 0, _, _ => none
  | fuel + 1, ctx, t => do
    guard t.noProj
    let (w, ty) ← noRecInferWhnf kE₀ kI ℓ fuel true ctx t
    match ty with
    | .sort u => pure (w, u)
    | _ => do
      let (wty, _) ← noRecWhnfType kE₀ kI ℓ fuel ctx ty
      match wty with
      | .sort u => pure (w, u)
      | _ => none

/-- Check `e : expectedTy` in `DefeqNoRec`. -/
def noRecCheck (kE₀ : KEnv) (kI : KInductive) (ℓ : Nat) :
    Nat → Array KExpr → KExpr → KExpr → Bool
  | 0, _, _, _ => false
  | fuel + 1, ctx, e, expectedTy =>
    e.noProj && expectedTy.noProj &&
      match noRecInferWhnf kE₀ kI ℓ fuel false ctx e with
      | some (_, ty) => noRecConvType kE₀ kI ℓ fuel ctx ty expectedTy
      | none => false

/-- Check `E'[Γ] ⊢[.noRec] e₁ ≡ e₂ : ty` (definitional equality of two terms at a known type `ty`). -/
def noRecConvAt (kE₀ : KEnv) (kI : KInductive) (ℓ : Nat) :
    Nat → Array KExpr → KExpr → KExpr → KExpr → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, ctx, e₁, e₂, ty =>
    e₁.noProj && e₂.noProj && ty.noProj &&
      match noRecWhnfAt kE₀ kI ℓ fuel ctx e₁ ty, noRecWhnfAt kE₀ kI ℓ fuel ctx e₂ ty with
    | some w₁, some w₂ =>
      if w₁ == w₂ then true
      else if noRecCheck kE₀ kI ℓ fuel ctx ty (.sort .zero) then true
      else
        match w₁, w₂ with
        | .sort l₁, .sort l₂ => kLevelEq ℓ l₁ l₂
        | .ind p₁ s₁ ls₁ ps₁ is₁, .ind p₂ s₂ ls₂ ps₂ is₂ =>
          if p₁ == p₂ && s₁ == s₂ && kLevelsEq ℓ ls₁ ls₂ then
            match getNoRecIndHeader kE₀ kI p₁ with
            | some (nlevels, params, indices, level) =>
              if ls₁.size == nlevels && checkLevelsValid ℓ ls₁ then
                match indices[s₁]? with
                | some idxTele =>
                  noRecConvTeleArgs kE₀ kI ℓ fuel ctx ls₁ #[] params ps₁ ps₂ &&
                  noRecConvTeleArgs kE₀ kI ℓ fuel ctx ls₁ ps₁ idxTele is₁ is₂ &&
                  noRecConvType kE₀ kI ℓ fuel ctx (.sort (level.inst ls₁)) ty
                | none => false
              else false
            | none => false
          else false
        | .ctor p₁ s₁ c₁ ls₁ ps₁ fds₁ rec₁, .ctor p₂ s₂ c₂ ls₂ ps₂ fds₂ rec₂ =>
          if p₁ == p₂ && s₁ == s₂ && c₁ == c₂ && kLevelsEq ℓ ls₁ ls₂ then
            match kE₀[p₁]? with
            | some (.inductive kIa) =>
              if ls₁.size == kIa.nlevels && checkLevelsValid ℓ ls₁ then
                match kIa.ctors[s₁]?.bind (·[c₁]?), kIa.indices[s₁]? with
                | some kc, some idxTele =>
                  fds₁.size == kc.ordinary.size && fds₂.size == kc.ordinary.size &&
                  rec₁.size == kc.recursive.size && rec₂.size == kc.recursive.size &&
                  noRecConvTeleArgs kE₀ kI ℓ fuel ctx ls₁ #[] kIa.params ps₁ ps₂ &&
                  ((List.range kc.ordinary.size).all fun f =>
                    let kf := kc.ordinary[f]?.getD default
                    let fTy₁ := kf.type.instSubst ls₁ (ps₁ ++ fds₁.extract 0 f) 0
                    let fTy₂ := kf.type.instSubst ls₁ (ps₂ ++ fds₂.extract 0 f) 0
                    noRecConvAt kE₀ kI ℓ fuel ctx (fds₁[f]?.getD default) (fds₂[f]?.getD default) fTy₁ &&
                    match noRecWhnfType kE₀ kI ℓ fuel ctx fTy₁ with
                    | some (_, flf) => noRecConvAt kE₀ kI ℓ fuel ctx fTy₁ fTy₂ (.sort flf)
                    | none => false) &&
                  ((List.range kc.recursive.size).all fun f =>
                    let krf := kc.recursive[f]?.getD default
                    let rfE := kRecFieldTypeExpr p₁ kIa kc.ordinary.size krf
                    let fTy₁ := rfE.instSubst ls₁ (ps₁ ++ fds₁) 0
                    let fTy₂ := rfE.instSubst ls₁ (ps₂ ++ fds₂) 0
                    noRecConvAt kE₀ kI ℓ fuel ctx (rec₁[f]?.getD default) (rec₂[f]?.getD default) fTy₁ &&
                    match noRecWhnfType kE₀ kI ℓ fuel ctx fTy₁ with
                    | some (_, flf) => noRecConvAt kE₀ kI ℓ fuel ctx fTy₁ fTy₂ (.sort flf)
                    | none => false) &&
                  (let tgtIs₁ := kc.targetIndices.map (·.instSubst ls₁ (ps₁ ++ fds₁) 0)
                   let tgtIs₂ := kc.targetIndices.map (·.instSubst ls₁ (ps₂ ++ fds₂) 0)
                   noRecConvTeleArgs kE₀ kI ℓ fuel ctx ls₁ ps₁ idxTele tgtIs₁ tgtIs₂ &&
                   noRecConvType kE₀ kI ℓ fuel ctx (.ind p₁ s₁ ls₁ ps₁ tgtIs₁) ty)
                | _, _ => false
              else false
            | _ => false
          else false
        | .app f₁ a₁, .app f₂ a₂ =>
          match noRecInferWhnf kE₀ kI ℓ fuel false ctx f₁ with
          | some (_, tf₁) =>
            match noRecWhnfType kE₀ kI ℓ fuel ctx tf₁ with
            | some (.forallE d cod, _) =>
              (noRecWhnfType kE₀ kI ℓ fuel ctx d).isSome &&
              (noRecWhnfType kE₀ kI ℓ fuel (ctx.push d) cod).isSome &&
              noRecConvAt kE₀ kI ℓ fuel ctx f₁ f₂ (.forallE d cod) &&
              noRecConvAt kE₀ kI ℓ fuel ctx a₁ a₂ d &&
              noRecConvType kE₀ kI ℓ fuel ctx (KExpr.subst1At ℓ ctx.size a₁ cod) ty
            | _ => false
          | none => false
        | _, _ => false
    | _, _ => false

/-- Check `TypeEqNoRec E₀ I Γ t₁ t₂` (both sides well-formed types). -/
def noRecConvType (kE₀ : KEnv) (kI : KInductive) (ℓ : Nat) :
    Nat → Array KExpr → KExpr → KExpr → Bool
  | 0, _, _, _ => false
  | fuel + 1, ctx, t₁, t₂ =>
    t₁.noProj && t₂.noProj &&
      match noRecWhnfType kE₀ kI ℓ fuel ctx t₁, noRecWhnfType kE₀ kI ℓ fuel ctx t₂ with
    | some (w₁, _), some (w₂, _) =>
      if w₁ == w₂ then true
      else
        match w₁, w₂ with
        | .sort l₁, .sort l₂ => kLevelEq ℓ l₁ l₂
        | .forallE d₁ b₁, .forallE d₂ b₂ =>
          noRecConvType kE₀ kI ℓ fuel ctx d₁ d₂ &&
          noRecConvType kE₀ kI ℓ fuel (ctx.push d₁) b₁ b₂
        | .ind p₁ s₁ ls₁ ps₁ is₁, .ind p₂ s₂ ls₂ ps₂ is₂ =>
          if p₁ == p₂ && s₁ == s₂ && kLevelsEq ℓ ls₁ ls₂ &&
              ps₁.size == ps₂.size && is₁.size == is₂.size then
            if (List.range ps₁.size).all (fun i => (ps₁[i]?.getD default) == (ps₂[i]?.getD default)) &&
               (List.range is₁.size).all (fun i => (is₁[i]?.getD default) == (is₂[i]?.getD default)) then
              true
            else
              match getNoRecIndHeader kE₀ kI p₁ with
              | some (nlevels, params, indices, _) =>
                if ls₁.size == nlevels && checkLevelsValid ℓ ls₁ then
                  match indices[s₁]? with
                  | some idxTele =>
                    noRecConvTeleArgs kE₀ kI ℓ fuel ctx ls₁ #[] params ps₁ ps₂ &&
                    noRecConvTeleArgs kE₀ kI ℓ fuel ctx ls₁ ps₁ idxTele is₁ is₂
                  | none => false
                else false
              | none => false
          else false
        | .quot p₁ l₁ α₁ r₁, .quot p₂ l₂ α₂ r₂ =>
          if p₁ == p₂ && kLevelEq ℓ l₁ l₂ then
            match kE₀[p₁]? with
            | some (.quot _ _) =>
              checkLevelValid ℓ l₁ &&
              noRecConvAt kE₀ kI ℓ fuel ctx α₁ α₂ (.sort l₁) &&
              noRecConvAt kE₀ kI ℓ fuel ctx r₁ r₂ (kQuotRelTypeExpr.instSubst #[l₁] #[α₁] 0)
            | _ => false
          else false
        | _, _ => false
    | _, _ => false

/-- Check a telescope of argument expressions `args` against `tele` at levels `fls` and prefix `prefixArgs`. -/
def noRecCheckTeleArgs (kE₀ : KEnv) (kI : KInductive) (ℓ : Nat) :
    Nat → Array KExpr → Array FLevel → Array KExpr → Array KExpr → Array KExpr → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, ctx, fls, prefixArgs, tele, args =>
    args.size == tele.size &&
      (List.range tele.size).all fun i =>
        if h : i < tele.size then
          let expTy := instTeleEntry fls prefixArgs args tele i h
          noRecCheck kE₀ kI ℓ fuel ctx (args[i]?.getD default) expTy
        else false

/-- Check two telescopes of argument expressions `args₁`, `args₂` are pairwise convertible against `tele`. -/
def noRecConvTeleArgs (kE₀ : KEnv) (kI : KInductive) (ℓ : Nat) :
    Nat → Array KExpr → Array FLevel → Array KExpr → Array KExpr → Array KExpr → Array KExpr → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, ctx, fls, prefixArgs, tele, args₁, args₂ =>
    args₁.size == tele.size && args₂.size == tele.size &&
      (List.range tele.size).all fun i =>
        if h : i < tele.size then
          let expTy := instTeleEntry fls prefixArgs args₁ tele i h
          noRecConvAt kE₀ kI ℓ fuel ctx (args₁[i]?.getD default) (args₂[i]?.getD default) expTy
        else false
end

/-- Check a telescope `tele` of types is well-formed in `DefeqNoRec` over base context `ctx`. -/
def noRecCheckTele (kE₀ : KEnv) (kI : KInductive) (ℓ fuel : Nat)
    (ctx : Array KExpr) (tele : Array KExpr) : Bool :=
  (List.range tele.size).all fun i =>
    (noRecWhnfType kE₀ kI ℓ fuel (ctx ++ tele.extract 0 i) (tele[i]?.getD default)).isSome

end Metalean.Checker.Value
