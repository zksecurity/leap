/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.Check
public import Metalean.Checker.Value.NoRecSound
public import Metalean.Typing.NestedSupported
import Metalean.Checker.Value.BuilderDenotes
import Metalean.Typing.TypeEq
import Metalean.Typing.Env
import Metalean.Typing.Inductive
import Metalean.Typing.InstLevel
import Metalean.Typing.Substitution
import Metalean.Typing.Map

@[expose] public section

namespace Metalean.Checker.Value

open CategoryTheory
open Metalean.Checker.Fast (FLevel)

/-! ### Part 1: Level well-formedness, uniqueness, and predecessor-only denotations -/

theorem kLevelWf_denotes {ℓ : Nat} {fl : FLevel} (h : kLevelWf ℓ fl = true) :
    ∃ rl : RawLevel ℓ, FLevel.Denotes fl rl := by
  induction fl with
  | zero => exact ⟨.zero, .zero⟩
  | succ l ih =>
    obtain ⟨rl, hr⟩ := ih h
    exact ⟨.succ rl, .succ hr⟩
  | max l₁ l₂ ih₁ ih₂ =>
    simp only [kLevelWf, Bool.and_eq_true] at h
    obtain ⟨r₁, hr₁⟩ := ih₁ h.1
    obtain ⟨r₂, hr₂⟩ := ih₂ h.2
    exact ⟨.max r₁ r₂, .max hr₁ hr₂⟩
  | imax l₁ l₂ ih₁ ih₂ =>
    simp only [kLevelWf, Bool.and_eq_true] at h
    obtain ⟨r₁, hr₁⟩ := ih₁ h.1
    obtain ⟨r₂, hr₂⟩ := ih₂ h.2
    exact ⟨.imax r₁ r₂, .imax hr₁ hr₂⟩
  | param i =>
    simp only [kLevelWf, decide_eq_true_eq] at h
    exact ⟨.param ⟨i, h⟩, .param h⟩

theorem FLevel.denotes_unique {ℓ : Nat} {fl : FLevel} {r₁ r₂ : RawLevel ℓ}
    (h₁ : FLevel.Denotes fl r₁) (h₂ : FLevel.Denotes fl r₂) : r₁ = r₂ := by
  induction h₁ generalizing r₂ with
  | zero => cases h₂; rfl
  | succ _ ih => cases h₂ with | succ h₂' => exact congrArg RawLevel.succ (ih h₂')
  | max _ _ ih₁ ih₂ => cases h₂ with | max h₂a h₂b => rw [ih₁ h₂a, ih₂ h₂b]
  | imax _ _ ih₁ ih₂ => cases h₂ with | imax h₂a h₂b => rw [ih₁ h₂a, ih₂ h₂b]
  | param _ => cases h₂; rfl

private theorem sigs_lookup_snoc_unstep {ζ₀ : Sigs} {ι : IndSig} {pos : Nat} {sig : Sig}
    {η : Head (ζ₀.snoc (.inductive ι)) sig}
    (hlu : (ζ₀.snoc (.inductive ι)).lookup pos = some ⟨sig, η⟩)
    (hne : pos ≠ ζ₀.length) :
    ∃ η₀ : Head ζ₀ sig, ζ₀.lookup pos = some ⟨sig, η₀⟩ ∧ η = .there η₀ := by
  simp only [Sigs.lookup, hne, ↓reduceIte] at hlu
  cases h0 : ζ₀.lookup pos with
  | none => simp [h0] at hlu
  | some p =>
    rcases p with ⟨s₀, η₀⟩
    simp only [h0, Option.map_some, Option.some.injEq, Sigma.mk.injEq] at hlu
    obtain ⟨rfl, hη⟩ := hlu
    exact ⟨η₀, rfl, eq_of_heq hη.symm⟩

private theorem sigs_lookup_snoc_ne_ind {ζ₀ : Sigs} {ι : IndSig} {pos : Nat} {sig : Sig}
    {η : Head (ζ₀.snoc (.inductive ι)) sig}
    (hlu : (ζ₀.snoc (.inductive ι)).lookup pos = some ⟨sig, η⟩)
    (hsig : sig ≠ .inductive ι) :
    pos ≠ ζ₀.length := by
  intro heq
  subst heq
  simp only [Sigs.lookup, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hlu
  exact hsig hlu.1.symm

private theorem kExprArrAll_get {pAtom : Nat → KExpr → Bool} {depth : Nat} {xs : Array KExpr}
    (h : kExprArrAll pAtom depth xs = true) (i : Nat) (hi : i < xs.size) :
    kExprAll pAtom depth xs[i] = true := by
  unfold kExprArrAll at h
  have hmem : xs[i] ∈ xs.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hi)
  generalize xs.toList = l at h hmem
  induction l with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [kExprListAll, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact h.1
    · exact ih h.2 hmem'

private theorem khead_denotes_unstep {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ : Nat} {kh : KHead} {H : HeadSpec (ζ₀.snoc (.inductive ι)) ℓ}
    (hd : KHead.Denotes (E₀.snoc (.inductive I)) ℓ kh H)
    (hne : kh.pos ≠ ζ₀.length) :
    ∃ H₀ : HeadSpec ζ₀ ℓ, KHead.Denotes E₀ ℓ kh H₀ ∧ H = H₀.map (.step .refl) := by
  cases hd with
  | @ind pos s ι' η fls rls hs hlu hls hdls =>
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    have hd₀ : KHead.Denotes E₀ ℓ (.ind pos s fls) (indHeadSpec E₀ η₀ ⟨s, hs⟩ fun j => ⟦rls j⟧) :=
      .ind hs hlu₀ hls hdls
    have h1 := hd₀.map (E₂ := E₀.snoc (.inductive I)) (.step .refl)
    exact ⟨_, hd₀, (KHead.Denotes.ind hs hlu hls hdls).unique h1⟩
  | @ctor pos s c ι' η fls rls hs hc hlu hls hdls =>
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    have hd₀ : KHead.Denotes E₀ ℓ (.ctor pos s c fls)
        (canonCtorHeadSpec E₀ η₀ ⟨s, hs⟩ ⟨c, hc⟩ fun j => ⟦rls j⟧) :=
      .ctor hs hc hlu₀ hls hdls
    have h1 := hd₀.map (E₂ := E₀.snoc (.inductive I)) (.step .refl)
    exact ⟨_, hd₀, (KHead.Denotes.ctor hs hc hlu hls hdls).unique h1⟩
  | @recr pos sNat ι' η s fls fl rls rl hlu hs hls hdls hdl =>
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    have hd₀ : KHead.Denotes E₀ ℓ (.recr pos sNat fls fl)
        (recrHeadSpec E₀ η₀ s (fun j => ⟦rls j⟧) ⟦rl⟧) :=
      .recr hlu₀ hs hls hdls hdl
    have h1 := hd₀.map (E₂ := E₀.snoc (.inductive I)) (.step .refl)
    exact ⟨_, hd₀, (KHead.Denotes.recr hlu hs hls hdls hdl).unique h1⟩
  | @quot pos η kind fls rls H' hlu hls hdls hH =>
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    cases hq₀ : quotHeadSpec E₀ η₀ kind (rls.map Quotient.mk') with
    | none =>
      cases kind <;> cases rls with
      | nil => simp [quotHeadSpec] at hH
      | cons _ r1 => cases r1 with
        | nil => simp [quotHeadSpec] at hq₀ hH
        | cons _ r2 => cases r2 <;> simp [quotHeadSpec] at hq₀ hH
    | some H₀ =>
      have hd₀ : KHead.Denotes E₀ ℓ (.quot pos kind fls) H₀ := .quot hlu₀ hls hdls hq₀
      have h1 := hd₀.map (E₂ := E₀.snoc (.inductive I)) (.step .refl)
      exact ⟨H₀, hd₀, (KHead.Denotes.quot hlu hls hdls hH).unique h1⟩

/-- Every `KExpr` accepted by `kExprNoOcc ζ₀.length` denoting in `E₀.snoc (.inductive I)`
comes by prefix weakening from a `KExpr.Denotes` in `E₀`. -/
theorem kExprNoOcc_denotes_map {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {e : KExpr} {e' : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hd : KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e e')
    (hno : kExprNoOcc ζ₀.length e = true) :
    ∃ e₀ : Expr ζ₀ ℓ n, KExpr.Denotes E₀ ℓ n e e₀ ∧ e' = e₀.map (.step .refl) := by
  unfold kExprNoOcc at hno
  generalize hdepth : (0 : Nat) = d at hno
  clear hdepth
  induction hd generalizing d with
  | bvar hlt => exact ⟨.var _, .bvar hlt, rfl⟩
  | sort hl => exact ⟨.sort _, .sort hl, rfl⟩
  | const hlu hsz hls =>
    have hne := sigs_lookup_snoc_ne_ind hlu (by intro h; cases h)
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    exact ⟨.const η₀ _, .const hlu₀ hsz hls, rfl⟩
  | @head _ kh H hdH =>
    simp only [kExprAll, kExprNoOccAtom, bne_iff_ne] at hno
    obtain ⟨H₀, hd₀, hHeq⟩ := khead_denotes_unstep hdH hno
    subst hHeq
    exact ⟨H₀.term.wkClosed, .head hd₀, by simp [HeadSpec.term_map]⟩
  | ind hs hlu hls hdls hps _ his _ ihps ihis =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true, bne_iff_ne] at hno
    obtain ⟨⟨hne, hnoPs⟩, hnoIs⟩ := hno
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    have hps₀ := fun p => ihps p d (kExprArrAll_get hnoPs p.val (hps.symm ▸ p.isLt))
    have his₀ := fun i => ihis i d (kExprArrAll_get hnoIs i.val (his.symm ▸ i.isLt))
    refine ⟨.ind η₀ ⟨_, hs⟩ _ (fun p => (hps₀ p).choose) (fun i => (his₀ i).choose),
      .ind hs hlu₀ hls hdls hps (fun p => (hps₀ p).choose_spec.1) his (fun i => (his₀ i).choose_spec.1), ?_⟩
    dsimp only [Expr.map]
    congr 1
    · funext p; exact (hps₀ p).choose_spec.2
    · funext i; exact (his₀ i).choose_spec.2
  | ctor hs hc hlu hls hdls hps _ hfds _ hrec _ ihps ihfds ihrec =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true, bne_iff_ne] at hno
    obtain ⟨⟨⟨hne, hnoPs⟩, hnoFds⟩, hnoRec⟩ := hno
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    have hps₀ := fun p => ihps p d (kExprArrAll_get hnoPs p.val (hps.symm ▸ p.isLt))
    have hfds₀ := fun f => ihfds f d (kExprArrAll_get hnoFds f.val (hfds.symm ▸ f.isLt))
    have hrec₀ := fun r => ihrec r d (kExprArrAll_get hnoRec r.val (hrec.symm ▸ r.isLt))
    refine ⟨.ctor η₀ ⟨_, hs⟩ ⟨_, hc⟩ _ (fun p => (hps₀ p).choose) (fun f => (hfds₀ f).choose) (fun r => (hrec₀ r).choose),
      .ctor hs hc hlu₀ hls hdls hps (fun p => (hps₀ p).choose_spec.1) hfds (fun f => (hfds₀ f).choose_spec.1)
        hrec (fun r => (hrec₀ r).choose_spec.1), ?_⟩
    dsimp only [Expr.map]
    congr 1
    · funext p; exact (hps₀ p).choose_spec.2
    · funext f; exact (hfds₀ f).choose_spec.2
    · funext r; exact (hrec₀ r).choose_spec.2
  | @recr _ pos sNat ι' η s fls fl fps fms fmins fis fmaj rls rl ps' ms' mins' is' maj'
      hlu hs hls hdls hdl hps _ hms _ hmins _ his _ _ ihps ihms ihmins ihis ihmaj =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true, bne_iff_ne] at hno
    obtain ⟨⟨⟨⟨⟨hne, hnoPs⟩, hnoMs⟩, hnoMins⟩, hnoIs⟩, hnoMaj⟩ := hno
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    have hps₀ := fun p => ihps p d (kExprArrAll_get hnoPs p.val (hps.symm ▸ p.isLt))
    have hms₀ := fun t => ihms t d (kExprArrAll_get hnoMs (ι'.motiveIdx t) (hms.symm ▸ ι'.motiveIdx_lt t))
    have hmins₀ := fun t c => ihmins t c d (kExprArrAll_get hnoMins (ι'.minorIdx t c) (hmins.symm ▸ ι'.minorIdx_lt t c))
    have his₀ := fun i => ihis i d (kExprArrAll_get hnoIs i.val (his.symm ▸ i.isLt))
    obtain ⟨maj₀, hmaj₀, hmajEq⟩ := ihmaj d hnoMaj
    refine ⟨.recr η₀ _ _ _ (fun p => (hps₀ p).choose) (fun t => (hms₀ t).choose)
        (fun t c => (hmins₀ t c).choose) (fun i => (his₀ i).choose) maj₀,
      .recr hlu₀ hs hls hdls hdl hps (fun p => (hps₀ p).choose_spec.1) hms (fun t => (hms₀ t).choose_spec.1)
        hmins (fun t c => (hmins₀ t c).choose_spec.1) his (fun i => (his₀ i).choose_spec.1) hmaj₀, ?_⟩
    dsimp only [Expr.map]
    rw [hmajEq]
    congr 1
    · funext p; exact (hps₀ p).choose_spec.2
    · funext t; exact (hms₀ t).choose_spec.2
    · funext t c; exact (hmins₀ t c).choose_spec.2
    · funext i; exact (his₀ i).choose_spec.2
  | quot hlu hl _ _ ihα ihr =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true] at hno
    have hne := sigs_lookup_snoc_ne_ind hlu (by intro h; cases h)
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    obtain ⟨α₀, hα₀, rfl⟩ := ihα d hno.1.2
    obtain ⟨r₀, hr₀, rfl⟩ := ihr d hno.2
    exact ⟨.quot η₀ _ α₀ r₀, .quot hlu₀ hl hα₀ hr₀, rfl⟩
  | quotMk hlu hl _ _ _ ihα ihr iha =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true] at hno
    have hne := sigs_lookup_snoc_ne_ind hlu (by intro h; cases h)
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    obtain ⟨α₀, hα₀, rfl⟩ := ihα d hno.1.1.2
    obtain ⟨r₀, hr₀, rfl⟩ := ihr d hno.1.2
    obtain ⟨a₀, ha₀, rfl⟩ := iha d hno.2
    exact ⟨.quotMk η₀ _ α₀ r₀ a₀, .quotMk hlu₀ hl hα₀ hr₀ ha₀, rfl⟩
  | quotLift hlu hl₁ hl₂ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true] at hno
    have hne := sigs_lookup_snoc_ne_ind hlu (by intro h; cases h)
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    obtain ⟨α₀, hα₀, rfl⟩ := ihα d hno.1.1.1.1.1.2
    obtain ⟨r₀, hr₀, rfl⟩ := ihr d hno.1.1.1.1.2
    obtain ⟨β₀, hβ₀, rfl⟩ := ihβ d hno.1.1.1.2
    obtain ⟨f₀, hf₀, rfl⟩ := ihf d hno.1.1.2
    obtain ⟨h₀, hh₀, rfl⟩ := ihh d hno.1.2
    obtain ⟨a₀, ha₀, rfl⟩ := iha d hno.2
    exact ⟨.quotLift η₀ _ _ α₀ r₀ β₀ f₀ h₀ a₀, .quotLift hlu₀ hl₁ hl₂ hα₀ hr₀ hβ₀ hf₀ hh₀ ha₀, rfl⟩
  | quotInd hlu hl _ _ _ _ _ ihα ihr ihβ ihf iha =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true] at hno
    have hne := sigs_lookup_snoc_ne_ind hlu (by intro h; cases h)
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    obtain ⟨α₀, hα₀, rfl⟩ := ihα d hno.1.1.1.1.2
    obtain ⟨r₀, hr₀, rfl⟩ := ihr d hno.1.1.1.2
    obtain ⟨β₀, hβ₀, rfl⟩ := ihβ d hno.1.1.2
    obtain ⟨f₀, hf₀, rfl⟩ := ihf d hno.1.2
    obtain ⟨a₀, ha₀, rfl⟩ := iha d hno.2
    exact ⟨.quotInd η₀ _ α₀ r₀ β₀ f₀ a₀, .quotInd hlu₀ hl hα₀ hr₀ hβ₀ hf₀ ha₀, rfl⟩
  | natLit hlu =>
    simp only [kExprAll, kExprNoOccAtom, bne_iff_ne] at hno
    obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hno
    exact ⟨Expr.natLit η₀ _, .natLit hlu₀, by simp [Head.map]⟩
  | strLit hN hL hC hON hOL =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true, bne_iff_ne] at hno
    obtain ⟨⟨⟨⟨hnN, hnL⟩, hnC⟩, hnON⟩, hnOL⟩ := hno
    obtain ⟨ηN, hN₀, rfl⟩ := sigs_lookup_snoc_unstep hN hnN
    obtain ⟨ηL, hL₀, rfl⟩ := sigs_lookup_snoc_unstep hL hnL
    obtain ⟨ηC, hC₀, rfl⟩ := sigs_lookup_snoc_unstep hC hnC
    obtain ⟨ηON, hON₀, rfl⟩ := sigs_lookup_snoc_unstep hON hnON
    obtain ⟨ηOL, hOL₀, rfl⟩ := sigs_lookup_snoc_unstep hOL hnOL
    refine ⟨Expr.strLit ηN ηL ηC ηON ηOL _, .strLit hN₀ hL₀ hC₀ hON₀ hOL₀, ?_⟩
    unfold Expr.strLit Expr.stringOfList
    change Expr.app (Expr.const (.there ηOL) ![]) (Expr.charList (.there ηN) (.there ηL) (.there ηC) (.there ηON) _) =
      Expr.app (Expr.const (.there ηOL) ![]) ((Expr.charList ηN ηL ηC ηON _).map (.step .refl))
    rw [Expr.charList_map]
    rfl
  | proj _ _ _ _ _ _ _ _ => simp [kExprAll, kExprNoOccAtom] at hno
  | app _ _ ihf iha =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true] at hno
    obtain ⟨f₀, hf₀, rfl⟩ := ihf d hno.1.2
    obtain ⟨a₀, ha₀, rfl⟩ := iha d hno.2
    exact ⟨.app f₀ a₀, .app hf₀ ha₀, rfl⟩
  | lam _ _ iht ihb =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true] at hno
    obtain ⟨t₀, ht₀, rfl⟩ := iht d hno.1.2
    obtain ⟨b₀, hb₀, rfl⟩ := ihb (d + 1) hno.2
    exact ⟨.lam t₀ b₀, .lam ht₀ hb₀, rfl⟩
  | forallE _ _ iht ihb =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true] at hno
    obtain ⟨t₀, ht₀, rfl⟩ := iht d hno.1.2
    obtain ⟨b₀, hb₀, rfl⟩ := ihb (d + 1) hno.2
    exact ⟨.forallE t₀ b₀, .forallE ht₀ hb₀, rfl⟩
  | letE _ _ _ iht ihv ihb =>
    simp only [kExprAll, kExprNoOccAtom, Bool.and_eq_true] at hno
    obtain ⟨t₀, ht₀, rfl⟩ := iht d hno.1.1.2
    obtain ⟨v₀, hv₀, rfl⟩ := ihv d hno.1.2
    obtain ⟨b₀, hb₀, rfl⟩ := ihb (d + 1) hno.2
    exact ⟨.letE t₀ v₀ b₀, .letE ht₀ hv₀ hb₀, rfl⟩

/-! ### Part 2: Variable avoidance (`kExprAvoidsFields_denotes`) -/

def liftVarMaskN {m : Nat} : (d : Nat) → (Var m → Bool) → Var (m + d) → Bool
  | 0, p => p
  | d + 1, p => liftVarMask (liftVarMaskN d p)

private theorem liftVarMaskN_lt {m d : Nat} (p : Var m → Bool) (v : Var (m + d)) (hv : v.val < m) :
    liftVarMaskN d p v = p ⟨v.val, hv⟩ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases v using Fin.lastCases with
    | last => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_right m d))
    | cast w =>
      dsimp only [liftVarMaskN, liftVarMask]
      rw [Fin.lastCases_castSucc]
      exact ih w hv

private theorem liftVarMaskN_ge {m d : Nat} (p : Var m → Bool) (v : Var (m + d)) (hv : m ≤ v.val) :
    liftVarMaskN d p v = false := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases v using Fin.lastCases with
    | last => simp [liftVarMaskN, liftVarMask]
    | cast w =>
      dsimp only [liftVarMaskN, liftVarMask]
      rw [Fin.lastCases_castSucc]
      exact ih w hv

private theorem expr_avoidsVar_rename {ζ : Sigs} {ℓ : Nat} :
    ∀ {k n : Nat} (r : Var k → Var n) (p : Var n → Bool) (e : Expr ζ ℓ k),
      (∀ v, p (r v) = false) → (e.rename r).avoidsVar p = true := by
  intro k n r p e
  induction e generalizing n with
  | var v => intro hr; dsimp only [Expr.rename, Expr.avoidsVar]; rw [hr v]; rfl
  | sort _ => intro _; rfl
  | const _ _ => intro _; rfl
  | ind _ _ _ ps is ihps ihis =>
    intro hr
    dsimp only [Expr.rename, Expr.avoidsVar]
    simp only [Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun i _ => ihps i r p hr, fun i _ => ihis i r p hr⟩
  | ctor _ _ _ _ ps fds rs ihps ihfds ihrs =>
    intro hr
    dsimp only [Expr.rename, Expr.avoidsVar]
    simp only [Bool.and_eq_true, List.all_eq_true]
    exact ⟨⟨fun i _ => ihps i r p hr, fun i _ => ihfds i r p hr⟩, fun i _ => ihrs i r p hr⟩
  | recr _ _ _ _ ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    intro hr
    dsimp only [Expr.rename, Expr.avoidsVar]
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨fun i _ => ihps i r p hr, fun s _ => ihms (.inl s) r p hr⟩,
      fun a _ => ihms (.inr a) r p hr⟩,
      fun s _ c _ => ihmins (.inl s) c r p hr⟩,
      fun a _ c _ => ihmins (.inr a) c r p hr⟩,
      fun i _ => ihis i r p hr⟩, ihmaj r p hr⟩
  | quot _ _ _ _ ihα ihr =>
    intro hr; dsimp only [Expr.rename, Expr.avoidsVar]
    rw [ihα r p hr, ihr r p hr]; rfl
  | quotMk _ _ _ _ _ ihα ihr iha =>
    intro hr; dsimp only [Expr.rename, Expr.avoidsVar]
    rw [ihα r p hr, ihr r p hr, iha r p hr]; rfl
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    intro hr; dsimp only [Expr.rename, Expr.avoidsVar]
    rw [ihα r p hr, ihr r p hr, ihβ r p hr, ihf r p hr, ihh r p hr, iha r p hr]; rfl
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    intro hr; dsimp only [Expr.rename, Expr.avoidsVar]
    rw [ihα r p hr, ihr r p hr, ihβ r p hr, ihf r p hr, iha r p hr]; rfl
  | app _ _ ihf iha =>
    intro hr; dsimp only [Expr.rename, Expr.avoidsVar]
    rw [ihf r p hr, iha r p hr]; rfl
  | lam _ _ iht ihb =>
    intro hr; dsimp only [Expr.rename, Expr.avoidsVar]
    rw [iht r p hr, ihb (Ren.lift r) (liftVarMask p) fun v => by
      cases v using Fin.lastCases with
      | last => simp [Ren.lift, liftVarMask]
      | cast w => simpa [Ren.lift, liftVarMask] using hr w]; rfl
  | forallE _ _ iht ihb =>
    intro hr; dsimp only [Expr.rename, Expr.avoidsVar]
    rw [iht r p hr, ihb (Ren.lift r) (liftVarMask p) fun v => by
      cases v using Fin.lastCases with
      | last => simp [Ren.lift, liftVarMask]
      | cast w => simpa [Ren.lift, liftVarMask] using hr w]; rfl
  | letE _ _ _ iht ihv ihb =>
    intro hr; dsimp only [Expr.rename, Expr.avoidsVar]
    rw [iht r p hr, ihv r p hr, ihb (Ren.lift r) (liftVarMask p) fun v => by
      cases v using Fin.lastCases with
      | last => simp [Ren.lift, liftVarMask]
      | cast w => simpa [Ren.lift, liftVarMask] using hr w]; rfl

private theorem expr_avoidsVar_wkClosed {ζ : Sigs} {ℓ : Nat} :
    ∀ {n : Nat} (p : Var n → Bool) (e : Expr ζ ℓ 0), (e.wkClosed : Expr ζ ℓ n).avoidsVar p = true := by
  intro n p e
  have hwkEq : ∀ (m : Nat) (e : Expr ζ ℓ 0), (e.wkClosed : Expr ζ ℓ m) = e.rename Fin.elim0 := by
    intro m e
    induction m with
    | zero =>
      change e = e.rename Fin.elim0
      have hid : (Fin.elim0 : Var 0 → Var 0) = Ren.id := funext fun v => v.elim0
      rw [hid, Expr.rename_id]
    | succ m ih =>
      change e.wkClosed.wk = e.rename Fin.elim0
      rw [ih, Expr.wk, Expr.wkFrom, Expr.rename_rename]
      congr 1; funext v; exact v.elim0
  rw [hwkEq]
  exact expr_avoidsVar_rename Fin.elim0 p e (fun v => v.elim0)

private theorem kExprNoProj_arr_get {xs : Array KExpr}
    (h : (xs.attach.all fun ⟨e, _⟩ => e.noProj) = true) (i : Nat) (hi : i < xs.size) :
    xs[i].noProj = true := by
  have hi' : i < xs.attach.size := by simpa using hi
  simpa using Array.all_eq_true.mp h i hi'

private theorem kExprNoProj_arr_of_forall {xs : Array KExpr}
    (h : ∀ (i : Nat) (hi : i < xs.size), xs[i].noProj = true) :
    (xs.attach.all fun ⟨e, _⟩ => e.noProj) = true := by
  refine Array.all_eq_true.mpr fun i hi => ?_
  have hi' : i < xs.size := by simpa using hi
  simpa using h i hi'

private theorem kExprAvoidsBVars_denotes_aux {ζ : Sigs} {E : Env ζ} {ℓ m : Nat}
    {forbidden : Nat → Bool} {p : Var m → Bool}
    (hforb : ∀ v : Var m, p v = true → forbidden (m - 1 - v.val) = true)
    {n : Nat} {e : KExpr} {e' : Expr ζ ℓ n}
    (hd : KExpr.Denotes E ℓ n e e') :
    ∀ {d : Nat} (hn : n = m + d),
      e.noProj = true →
      kExprAll (fun depth ke => match ke with
        | .bvar idx => if idx < depth then true else !forbidden (idx - depth)
        | _ => true) d e = true →
      (hn ▸ e').avoidsVar (liftVarMaskN d p) = true := by
  induction hd with
  | @bvar k idx hlt =>
    intro d hn _ hav
    subst hn
    simp only [kExprAll] at hav
    simp only [Expr.avoidsVar, Bool.not_eq_true']
    by_cases hltD : idx < d
    · exact liftVarMaskN_ge p ⟨m + d - 1 - idx, by omega⟩ (by dsimp; omega)
    · rw [liftVarMaskN_lt p ⟨m + d - 1 - idx, by omega⟩ (by dsimp; omega)]
      simp only [hltD, ↓reduceIte, Bool.not_eq_true'] at hav
      cases hp : p ⟨m + d - 1 - idx, by omega⟩ with
      | false => rfl
      | true =>
        have hf := hforb ⟨m + d - 1 - idx, by omega⟩ hp
        have hidx : m - 1 - (m + d - 1 - idx) = idx - d := by omega
        rw [hidx] at hf
        rw [hf] at hav
        cases hav
  | sort _ => intro d hn _ _; subst hn; rfl
  | const _ _ _ => intro d hn _ _; subst hn; rfl
  | head _ => intro d hn _ _; subst hn; exact expr_avoidsVar_wkClosed _ _
  | ind _ _ _ _ hps _ his _ ihps ihis =>
    intro d hn hnp hav; subst hn
    simp only [kExprAll, Bool.and_eq_true] at hav
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    simp only [Expr.avoidsVar, Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun i _ => ihps i rfl (kExprNoProj_arr_get hnp.1 i.val (hps.symm ▸ i.isLt)) (kExprArrAll_get hav.1.2 i.val (hps.symm ▸ i.isLt)),
      fun i _ => ihis i rfl (kExprNoProj_arr_get hnp.2 i.val (his.symm ▸ i.isLt)) (kExprArrAll_get hav.2 i.val (his.symm ▸ i.isLt))⟩
  | ctor _ _ _ _ _ hps _ hfds _ hrec _ ihps ihfds ihrec =>
    intro d hn hnp hav; subst hn
    simp only [kExprAll, Bool.and_eq_true] at hav
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    simp only [Expr.avoidsVar, Bool.and_eq_true, List.all_eq_true]
    exact ⟨⟨fun i _ => ihps i rfl (kExprNoProj_arr_get hnp.1.1 i.val (hps.symm ▸ i.isLt)) (kExprArrAll_get hav.1.1.2 i.val (hps.symm ▸ i.isLt)),
      fun i _ => ihfds i rfl (kExprNoProj_arr_get hnp.1.2 i.val (hfds.symm ▸ i.isLt)) (kExprArrAll_get hav.1.2 i.val (hfds.symm ▸ i.isLt))⟩,
      fun i _ => ihrec i rfl (kExprNoProj_arr_get hnp.2 i.val (hrec.symm ▸ i.isLt)) (kExprArrAll_get hav.2 i.val (hrec.symm ▸ i.isLt))⟩
  | @recr _ _ _ ι' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hps _ hms _ hmins _ his _ _ ihps ihms ihmins ihis ihmaj =>
    intro d hn hnp hav; subst hn
    simp only [kExprAll, Bool.and_eq_true] at hav
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    simp only [Expr.avoidsVar, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨
      fun i _ => ihps i rfl (kExprNoProj_arr_get hnp.1.1.1.1 i.val (hps.symm ▸ i.isLt)) (kExprArrAll_get hav.1.1.1.1.2 i.val (hps.symm ▸ i.isLt)),
      fun s _ => ihms (.inl s) rfl (kExprNoProj_arr_get hnp.1.1.1.2 (ι'.motiveIdx (.inl s)) (hms.symm ▸ ι'.motiveIdx_lt (.inl s))) (kExprArrAll_get hav.1.1.1.2 (ι'.motiveIdx (.inl s)) (hms.symm ▸ ι'.motiveIdx_lt (.inl s)))⟩,
      fun a _ => ihms (.inr a) rfl (kExprNoProj_arr_get hnp.1.1.1.2 (ι'.motiveIdx (.inr a)) (hms.symm ▸ ι'.motiveIdx_lt (.inr a))) (kExprArrAll_get hav.1.1.1.2 (ι'.motiveIdx (.inr a)) (hms.symm ▸ ι'.motiveIdx_lt (.inr a)))⟩,
      fun s _ c _ => ihmins (.inl s) c rfl (kExprNoProj_arr_get hnp.1.1.2 (ι'.minorIdx (.inl s) c) (hmins.symm ▸ ι'.minorIdx_lt (.inl s) c)) (kExprArrAll_get hav.1.1.2 (ι'.minorIdx (.inl s) c) (hmins.symm ▸ ι'.minorIdx_lt (.inl s) c))⟩,
      fun a _ c _ => ihmins (.inr a) c rfl (kExprNoProj_arr_get hnp.1.1.2 (ι'.minorIdx (.inr a) c) (hmins.symm ▸ ι'.minorIdx_lt (.inr a) c)) (kExprArrAll_get hav.1.1.2 (ι'.minorIdx (.inr a) c) (hmins.symm ▸ ι'.minorIdx_lt (.inr a) c))⟩,
      fun i _ => ihis i rfl (kExprNoProj_arr_get hnp.1.2 i.val (his.symm ▸ i.isLt)) (kExprArrAll_get hav.1.2 i.val (his.symm ▸ i.isLt))⟩,
      ihmaj rfl hnp.2 hav.2⟩
  | quot _ _ _ _ ihα ihr =>
    intro d hn hnp hav; subst hn
    simp only [kExprAll, KExpr.noProj, Bool.and_eq_true] at hav hnp
    simp [Expr.avoidsVar, ihα rfl hnp.1 hav.1.2, ihr rfl hnp.2 hav.2]
  | quotMk _ _ _ _ _ ihα ihr iha =>
    intro d hn hnp hav; subst hn
    simp only [kExprAll, KExpr.noProj, Bool.and_eq_true] at hav hnp
    simp [Expr.avoidsVar, ihα rfl hnp.1.1 hav.1.1.2, ihr rfl hnp.1.2 hav.1.2, iha rfl hnp.2 hav.2]
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    intro d hn hnp hav; subst hn
    simp only [kExprAll, KExpr.noProj, Bool.and_eq_true] at hav hnp
    simp [Expr.avoidsVar, ihα rfl hnp.1.1.1.1.1 hav.1.1.1.1.1.2, ihr rfl hnp.1.1.1.1.2 hav.1.1.1.1.2,
      ihβ rfl hnp.1.1.1.2 hav.1.1.1.2, ihf rfl hnp.1.1.2 hav.1.1.2, ihh rfl hnp.1.2 hav.1.2, iha rfl hnp.2 hav.2]
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    intro d hn hnp hav; subst hn
    simp only [kExprAll, KExpr.noProj, Bool.and_eq_true] at hav hnp
    simp [Expr.avoidsVar, ihα rfl hnp.1.1.1.1 hav.1.1.1.1.2, ihr rfl hnp.1.1.1.2 hav.1.1.1.2,
      ihβ rfl hnp.1.1.2 hav.1.1.2, ihf rfl hnp.1.2 hav.1.2, iha rfl hnp.2 hav.2]
  | @natLit _ _ num η _ =>
    intro d hn _ _; subst hn
    have hnat : ∀ n' : Nat, (Expr.natLit η n' : Expr ζ ℓ (m + d)).avoidsVar (liftVarMaskN d p) = true := by
      intro n'; induction n' with | zero => rfl | succ k ih => simpa [Expr.natLit, Expr.avoidsVar] using ih
    exact hnat num
  | @strLit _ _ str ηN ηL ηC ηON ηOL _ _ _ _ _ =>
    intro d hn _ _; subst hn
    have hnat : ∀ num : Nat, (Expr.natLit ηN num : Expr ζ ℓ (m + d)).avoidsVar (liftVarMaskN d p) = true := by
      intro num; induction num with | zero => rfl | succ k ih => simpa [Expr.natLit, Expr.avoidsVar] using ih
    have hcl : ∀ cs : List Char,
        (Expr.charList ηN ηL ηC ηON cs : Expr ζ ℓ (m + d)).avoidsVar (liftVarMaskN d p) = true := by
      intro cs
      induction cs with
      | nil => rfl
      | cons ch tl ih =>
        simp [Expr.charList, Expr.listCons, Expr.char, Expr.charOfNat, Expr.avoidsVar, hnat, ih]
    simp [Expr.avoidsVar, hcl]
  | proj _ _ _ _ _ _ _ _ => intro _ _ hnp _; simp [KExpr.noProj] at hnp
  | app _ _ ihf iha =>
    intro d hn hnp hav; subst hn
    simp only [kExprAll, KExpr.noProj, Bool.and_eq_true] at hav hnp
    simp [Expr.avoidsVar, ihf rfl hnp.1 hav.1.2, iha rfl hnp.2 hav.2]
  | lam _ _ iht ihb =>
    intro d hn hnp hav; subst hn
    simp only [kExprAll, KExpr.noProj, Bool.and_eq_true] at hav hnp
    simp only [Expr.avoidsVar, Bool.and_eq_true]
    exact ⟨iht rfl hnp.1 hav.1.2, ihb (d := d + 1) rfl hnp.2 hav.2⟩
  | forallE _ _ iht ihb =>
    intro d hn hnp hav; subst hn
    simp only [kExprAll, KExpr.noProj, Bool.and_eq_true] at hav hnp
    simp only [Expr.avoidsVar, Bool.and_eq_true]
    exact ⟨iht rfl hnp.1 hav.1.2, ihb (d := d + 1) rfl hnp.2 hav.2⟩
  | letE _ _ _ iht ihv ihb =>
    intro d hn hnp hav; subst hn
    simp only [kExprAll, KExpr.noProj, Bool.and_eq_true] at hav hnp
    simp only [Expr.avoidsVar, Bool.and_eq_true]
    exact ⟨⟨iht rfl hnp.1.1 hav.1.1.2, ihv rfl hnp.1.2 hav.1.2⟩, ihb (d := d + 1) rfl hnp.2 hav.2⟩

theorem kExprAvoidsBVars_denotes {ζ : Sigs} {E : Env ζ} {ℓ m d : Nat}
    {forbidden : Nat → Bool} {p : Var m → Bool} {e : KExpr} {e' : Expr ζ ℓ (m + d)}
    (hd : KExpr.Denotes E ℓ (m + d) e e')
    (hnp : e.noProj = true)
    (hav : kExprAvoidsBVars forbidden d e = true)
    (hforb : ∀ v : Var m, p v = true → forbidden (m - 1 - v.val) = true) :
    e'.avoidsVar (liftVarMaskN d p) = true :=
  kExprAvoidsBVars_denotes_aux hforb hd rfl hnp hav

private theorem kExprNoOcc_noProj_aux (pos : Nat) (e : KExpr) (d : Nat)
    (h : kExprAll (kExprNoOccAtom pos) d e = true) : e.noProj = true := by
  match e with
  | .bvar _ | .sort _ | .const _ _ | .head _ | .natLit _ _ | .strLit _ _ => simp [KExpr.noProj]
  | .proj _ _ _ _ _ => simp [kExprAll, kExprNoOccAtom] at h
  | .ind _ _ _ ps is =>
    simp only [kExprAll, Bool.and_eq_true] at h
    simp only [KExpr.noProj, Bool.and_eq_true]
    exact ⟨kExprNoProj_arr_of_forall fun i hi => kExprNoOcc_noProj_aux pos ps[i] d (kExprArrAll_get h.1.2 i hi),
      kExprNoProj_arr_of_forall fun i hi => kExprNoOcc_noProj_aux pos is[i] d (kExprArrAll_get h.2 i hi)⟩
  | .ctor _ _ _ _ ps fds rs =>
    simp only [kExprAll, Bool.and_eq_true] at h
    simp only [KExpr.noProj, Bool.and_eq_true]
    exact ⟨⟨kExprNoProj_arr_of_forall fun i hi => kExprNoOcc_noProj_aux pos ps[i] d (kExprArrAll_get h.1.1.2 i hi),
        kExprNoProj_arr_of_forall fun i hi => kExprNoOcc_noProj_aux pos fds[i] d (kExprArrAll_get h.1.2 i hi)⟩,
      kExprNoProj_arr_of_forall fun i hi => kExprNoOcc_noProj_aux pos rs[i] d (kExprArrAll_get h.2 i hi)⟩
  | .recr _ _ _ _ ps ms mins is maj =>
    simp only [kExprAll, Bool.and_eq_true] at h
    simp only [KExpr.noProj, Bool.and_eq_true]
    exact ⟨⟨⟨⟨kExprNoProj_arr_of_forall fun i hi => kExprNoOcc_noProj_aux pos ps[i] d (kExprArrAll_get h.1.1.1.1.2 i hi),
            kExprNoProj_arr_of_forall fun i hi => kExprNoOcc_noProj_aux pos ms[i] d (kExprArrAll_get h.1.1.1.2 i hi)⟩,
          kExprNoProj_arr_of_forall fun i hi => kExprNoOcc_noProj_aux pos mins[i] d (kExprArrAll_get h.1.1.2 i hi)⟩,
        kExprNoProj_arr_of_forall fun i hi => kExprNoOcc_noProj_aux pos is[i] d (kExprArrAll_get h.1.2 i hi)⟩,
      kExprNoOcc_noProj_aux pos maj d h.2⟩
  | .quot _ _ α r =>
    simp only [kExprAll, Bool.and_eq_true] at h
    simp only [KExpr.noProj, Bool.and_eq_true]
    exact ⟨kExprNoOcc_noProj_aux pos α d h.1.2, kExprNoOcc_noProj_aux pos r d h.2⟩
  | .quotMk _ _ α r a =>
    simp only [kExprAll, Bool.and_eq_true] at h
    simp only [KExpr.noProj, Bool.and_eq_true]
    exact ⟨⟨kExprNoOcc_noProj_aux pos α d h.1.1.2, kExprNoOcc_noProj_aux pos r d h.1.2⟩,
      kExprNoOcc_noProj_aux pos a d h.2⟩
  | .quotLift _ _ _ α r β f h' a =>
    simp only [kExprAll, Bool.and_eq_true] at h
    simp only [KExpr.noProj, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨kExprNoOcc_noProj_aux pos α d h.1.1.1.1.1.2, kExprNoOcc_noProj_aux pos r d h.1.1.1.1.2⟩,
      kExprNoOcc_noProj_aux pos β d h.1.1.1.2⟩, kExprNoOcc_noProj_aux pos f d h.1.1.2⟩,
      kExprNoOcc_noProj_aux pos h' d h.1.2⟩, kExprNoOcc_noProj_aux pos a d h.2⟩
  | .quotInd _ _ α r β f a =>
    simp only [kExprAll, Bool.and_eq_true] at h
    simp only [KExpr.noProj, Bool.and_eq_true]
    exact ⟨⟨⟨⟨kExprNoOcc_noProj_aux pos α d h.1.1.1.1.2, kExprNoOcc_noProj_aux pos r d h.1.1.1.2⟩,
      kExprNoOcc_noProj_aux pos β d h.1.1.2⟩, kExprNoOcc_noProj_aux pos f d h.1.2⟩,
      kExprNoOcc_noProj_aux pos a d h.2⟩
  | .app f a =>
    simp only [kExprAll, Bool.and_eq_true] at h
    simp only [KExpr.noProj, Bool.and_eq_true]
    exact ⟨kExprNoOcc_noProj_aux pos f d h.1.2, kExprNoOcc_noProj_aux pos a d h.2⟩
  | .lam t b =>
    simp only [kExprAll, Bool.and_eq_true] at h
    simp only [KExpr.noProj, Bool.and_eq_true]
    exact ⟨kExprNoOcc_noProj_aux pos t d h.1.2, kExprNoOcc_noProj_aux pos b (d + 1) h.2⟩
  | .forallE t b =>
    simp only [kExprAll, Bool.and_eq_true] at h
    simp only [KExpr.noProj, Bool.and_eq_true]
    exact ⟨kExprNoOcc_noProj_aux pos t d h.1.2, kExprNoOcc_noProj_aux pos b (d + 1) h.2⟩
  | .letE t v b =>
    simp only [kExprAll, Bool.and_eq_true] at h
    simp only [KExpr.noProj, Bool.and_eq_true]
    exact ⟨⟨kExprNoOcc_noProj_aux pos t d h.1.1.2, kExprNoOcc_noProj_aux pos v d h.1.2⟩,
      kExprNoOcc_noProj_aux pos b (d + 1) h.2⟩
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi); omega)

theorem kExprNoOcc_noProj {pos : Nat} {e : KExpr} (h : kExprNoOcc pos e = true) : e.noProj = true :=
  kExprNoOcc_noProj_aux pos e 0 h

theorem kExprAvoidsFields_denotes {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    {nOrd k extra : Nat} (hk : k ≤ nOrd)
    {isChild : Fin nOrd → Bool} {childFields : List Nat}
    (hcf : ∀ f : Fin nOrd, isChild f = true → f.val < k → f.val ∈ childFields)
    {e : KExpr} {e₀ : Expr ζ₀ ι.nlevels (ι.nparams + k + extra)}
    (hd : KExpr.Denotes E₀ ι.nlevels (ι.nparams + k + extra) e e₀)
    (hnp : e.noProj = true)
    (hav : kExprAvoidsFields childFields k extra e = true) :
    e₀.avoidsVar (childAvoidMask (ι := ι) isChild k extra hk) = true := by
  have hmask : liftVarMaskN extra (childAvoidMask (ι := ι) isChild k 0 hk) =
      childAvoidMask (ι := ι) isChild k extra hk := by
    funext v
    by_cases hlt : v.val < ι.nparams + k
    · rw [liftVarMaskN_lt _ v hlt]
      simp [childAvoidMask, hlt]
    · rw [liftVarMaskN_ge _ v (by omega)]
      simp [childAvoidMask, hlt]
  rw [← hmask]
  refine kExprAvoidsBVars_denotes hd hnp hav fun v hv => ?_
  simp only [childAvoidMask] at hv
  by_cases h1 : ι.nparams ≤ v.val
  · simp only [h1, ↓reduceDIte] at hv
    by_cases h2 : v.val < ι.nparams + k
    · simp only [h2, ↓reduceDIte] at hv
      have hltOrd : v.val - ι.nparams < nOrd := Nat.lt_of_lt_of_le (by omega) hk
      have hmem := hcf ⟨v.val - ι.nparams, hltOrd⟩ hv (by dsimp; omega)
      simp only [List.any_eq_true, beq_iff_eq]
      refine ⟨v.val - ι.nparams, hmem, ?_⟩
      change ι.nparams + k - 1 - v.val = k - 1 - (v.val - ι.nparams)
      omega
    · simp only [h2, ↓reduceDIte] at hv; cases hv
  · simp only [h1, ↓reduceDIte] at hv; cases hv

/-! ### Part 3: Self-uniformity (`kExprSelfUniform_denotes`) -/

private theorem expr_selfUniform_map_step {ζ₀ : Sigs} {ι : IndSig} {n : Nat} {hn : ι.nparams ≤ n}
    (e₀ : Expr ζ₀ ι.nlevels n) : (e₀.map (.step .refl)).SelfUniform hn := by
  induction e₀ with
  | var _ | sort _ | const _ _ => trivial
  | ind _ _ _ _ _ ihps ihis => exact ⟨fun p => ihps p (hn := hn), fun i => ihis i (hn := hn)⟩
  | ctor _ _ _ _ _ _ _ ihps ihfds ihrec =>
    exact ⟨trivial, fun p => ihps p (hn := hn), fun f => ihfds f (hn := hn), fun r => ihrec r (hn := hn)⟩
  | recr _ _ _ _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj =>
    exact ⟨trivial, fun p => ihps p (hn := hn), fun t => ihms t (hn := hn),
      fun t c => ihmins t c (hn := hn), fun i => ihis i (hn := hn), ihmaj (hn := hn)⟩
  | quot _ _ _ _ ihα ihr => exact ⟨ihα (hn := hn), ihr (hn := hn)⟩
  | quotMk _ _ _ _ _ ihα ihr iha => exact ⟨ihα (hn := hn), ihr (hn := hn), iha (hn := hn)⟩
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact ⟨ihα (hn := hn), ihr (hn := hn), ihβ (hn := hn), ihf (hn := hn), ihh (hn := hn), iha (hn := hn)⟩
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    exact ⟨ihα (hn := hn), ihr (hn := hn), ihβ (hn := hn), ihf (hn := hn), iha (hn := hn)⟩
  | app _ _ ihf iha => exact ⟨ihf (hn := hn), iha (hn := hn)⟩
  | lam _ _ iht ihb => exact ⟨iht (hn := hn), ihb (hn := by omega)⟩
  | forallE _ _ iht ihb => exact ⟨iht (hn := hn), ihb (hn := by omega)⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht (hn := hn), ihv (hn := hn), ihb (hn := by omega)⟩

private theorem kExprArrSelfUniform_get {selfPos nlevels nparams depth : Nat} {xs : Array KExpr}
    (h : kExprArrSelfUniform selfPos nlevels nparams depth xs = true) (i : Nat) (hi : i < xs.size) :
    kExprSelfUniform selfPos nlevels nparams depth xs[i] = true := by
  unfold kExprArrSelfUniform at h
  have hmem : xs[i] ∈ xs.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hi)
  generalize xs.toList = l at h hmem
  induction l with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [kExprListSelfUniform, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact h.1
    · exact ih h.2 hmem'

theorem kExprSelfUniform_denotes {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {n : Nat} (hn : ι.nparams ≤ n) {e : KExpr} {e' : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n}
    (hd : KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels n e e')
    (hsu : kExprSelfUniform ζ₀.length ι.nlevels ι.nparams n e = true) :
    e'.SelfUniform hn := by
  induction hd with
  | bvar _ => trivial
  | sort _ => trivial
  | const _ _ _ => trivial
  | @head _ kh H hdH =>
    simp only [kExprSelfUniform, bne_iff_ne] at hsu
    obtain ⟨H₀, _, hHeq⟩ := khead_denotes_unstep hdH hsu
    subst hHeq
    rw [HeadSpec.term_map, ← Expr.wkClosed_map]
    exact expr_selfUniform_map_step H₀.term.wkClosed
  | @ind k pos s ι' η fls ps is rls ps' hs is' hlu hls hdls hps hdp his hdi ihps ihis =>
    unfold kExprSelfUniform at hsu
    by_cases hpEq : pos = ζ₀.length
    · subst hpEq
      simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hsu
      obtain ⟨⟨hflsEq, hpsEq⟩, hsuIs⟩ := hsu
      simp only [Sigs.lookup, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hlu
      obtain ⟨hιEq, hηEq⟩ := hlu
      cases hιEq
      have hη : η = .here := eq_of_heq hηEq.symm
      subst hη
      refine ⟨⟨?_, ?_⟩, fun i => ihis i hn (kExprArrSelfUniform_get hsuIs i.val (his.symm ▸ i.isLt))⟩
      · funext j
        have hd1 := hdls j
        have hdj : FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (.param j) := by
          have : fls[j.val]'(hls.symm ▸ j.isLt) = .param j.val := by
            simp [hflsEq, FLevel.params]
          rw [this]; exact .param j.isLt
        rw [FLevel.denotes_unique hd1 hdj]; rfl
      · intro p
        have hdp' := hdp p
        have hpv : ps[p.val]'(hps.symm ▸ p.isLt) = .bvar (k - 1 - p.val) := by
          simp [hpsEq]
        rw [hpv] at hdp'
        generalize heq : ps' p = ep at hdp' ⊢
        cases hdp' with
        | bvar hlt =>
          congr 1; ext; dsimp; have := p.isLt; have := hn; omega
    · simp only [beq_iff_eq, hpEq, ↓reduceIte, Bool.and_eq_true] at hsu
      obtain ⟨η₀, _, rfl⟩ := sigs_lookup_snoc_unstep hlu hpEq
      exact ⟨fun p => ihps p hn (kExprArrSelfUniform_get hsu.1 p.val (hps.symm ▸ p.isLt)),
        fun i => ihis i hn (kExprArrSelfUniform_get hsu.2 i.val (his.symm ▸ i.isLt))⟩
  | ctor _ _ hlu _ _ hps _ hfds _ hrec _ ihps ihfds ihrec =>
    simp only [kExprSelfUniform, Bool.and_eq_true, bne_iff_ne] at hsu
    obtain ⟨⟨⟨hne, hsuPs⟩, hsuFds⟩, hsuRec⟩ := hsu
    obtain ⟨η₀, _, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    exact ⟨trivial,
      fun p => ihps p hn (kExprArrSelfUniform_get hsuPs p.val (hps.symm ▸ p.isLt)),
      fun f => ihfds f hn (kExprArrSelfUniform_get hsuFds f.val (hfds.symm ▸ f.isLt)),
      fun r => ihrec r hn (kExprArrSelfUniform_get hsuRec r.val (hrec.symm ▸ r.isLt))⟩
  | @recr _ _ _ ι' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlu _ _ _ _ hps _ hms _ hmins _ his _ _ ihps ihms ihmins ihis ihmaj =>
    simp only [kExprSelfUniform, Bool.and_eq_true, bne_iff_ne] at hsu
    obtain ⟨⟨⟨⟨⟨hne, hsuPs⟩, hsuMs⟩, hsuMins⟩, hsuIs⟩, hsuMaj⟩ := hsu
    obtain ⟨η₀, _, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
    exact ⟨trivial,
      fun p => ihps p hn (kExprArrSelfUniform_get hsuPs p.val (hps.symm ▸ p.isLt)),
      fun t => ihms t hn (kExprArrSelfUniform_get hsuMs (ι'.motiveIdx t) (hms.symm ▸ ι'.motiveIdx_lt t)),
      fun t c => ihmins t c hn (kExprArrSelfUniform_get hsuMins (ι'.minorIdx t c) (hmins.symm ▸ ι'.minorIdx_lt t c)),
      fun i => ihis i hn (kExprArrSelfUniform_get hsuIs i.val (his.symm ▸ i.isLt)),
      ihmaj hn hsuMaj⟩
  | quot _ _ _ _ ihα ihr =>
    simp only [kExprSelfUniform, Bool.and_eq_true] at hsu
    exact ⟨ihα hn hsu.1, ihr hn hsu.2⟩
  | quotMk _ _ _ _ _ ihα ihr iha =>
    simp only [kExprSelfUniform, Bool.and_eq_true] at hsu
    exact ⟨ihα hn hsu.1.1, ihr hn hsu.1.2, iha hn hsu.2⟩
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    simp only [kExprSelfUniform, Bool.and_eq_true] at hsu
    exact ⟨ihα hn hsu.1.1.1.1.1, ihr hn hsu.1.1.1.1.2, ihβ hn hsu.1.1.1.2,
      ihf hn hsu.1.1.2, ihh hn hsu.1.2, iha hn hsu.2⟩
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    simp only [kExprSelfUniform, Bool.and_eq_true] at hsu
    exact ⟨ihα hn hsu.1.1.1.1, ihr hn hsu.1.1.1.2, ihβ hn hsu.1.1.2, ihf hn hsu.1.2, iha hn hsu.2⟩
  | @natLit k _ num _ hlu =>
    simp only [kExprSelfUniform, bne_iff_ne] at hsu
    obtain ⟨η₀, _, rfl⟩ := sigs_lookup_snoc_unstep hlu hsu
    have hmap : (Expr.natLit (.there η₀) num : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels k) =
        (Expr.natLit η₀ num : Expr ζ₀ ι.nlevels k).map (.step .refl) := by
      simp [Head.map]
    rw [hmap]
    exact expr_selfUniform_map_step _
  | @strLit k _ str _ _ _ _ _ hN hL hC hON hOL =>
    simp only [kExprSelfUniform, Bool.and_eq_true, bne_iff_ne] at hsu
    obtain ⟨⟨⟨⟨hnN, hnL⟩, hnC⟩, hnON⟩, hnOL⟩ := hsu
    obtain ⟨ηN, _, rfl⟩ := sigs_lookup_snoc_unstep hN hnN
    obtain ⟨ηL, _, rfl⟩ := sigs_lookup_snoc_unstep hL hnL
    obtain ⟨ηC, _, rfl⟩ := sigs_lookup_snoc_unstep hC hnC
    obtain ⟨ηON, _, rfl⟩ := sigs_lookup_snoc_unstep hON hnON
    obtain ⟨ηOL, _, rfl⟩ := sigs_lookup_snoc_unstep hOL hnOL
    have hmap : (Expr.strLit (.there ηN) (.there ηL) (.there ηC) (.there ηON) (.there ηOL) str :
          Expr (ζ₀.snoc (.inductive ι)) ι.nlevels k) =
        (Expr.strLit ηN ηL ηC ηON ηOL str : Expr ζ₀ ι.nlevels k).map (.step .refl) := by
      unfold Expr.strLit Expr.stringOfList
      change Expr.app (Expr.const (.there ηOL) ![]) (Expr.charList (.there ηN) (.there ηL) (.there ηC) (.there ηON) str.toList) =
        Expr.app (Expr.const (.there ηOL) ![]) ((Expr.charList ηN ηL ηC ηON str.toList).map (.step .refl))
      rw [Expr.charList_map]
      rfl
    rw [hmap]
    exact expr_selfUniform_map_step _
  | proj _ _ _ _ _ _ _ _ => simp [kExprSelfUniform] at hsu
  | app _ _ ihf iha =>
    simp only [kExprSelfUniform, Bool.and_eq_true] at hsu
    exact ⟨ihf hn hsu.1, iha hn hsu.2⟩
  | lam _ _ iht ihb =>
    simp only [kExprSelfUniform, Bool.and_eq_true] at hsu
    exact ⟨iht hn hsu.1, ihb (by omega) hsu.2⟩
  | forallE _ _ iht ihb =>
    simp only [kExprSelfUniform, Bool.and_eq_true] at hsu
    exact ⟨iht hn hsu.1, ihb (by omega) hsu.2⟩
  | letE _ _ _ iht ihv ihb =>
    simp only [kExprSelfUniform, Bool.and_eq_true] at hsu
    exact ⟨iht hn hsu.1.1, ihv hn hsu.1.2, ihb (by omega) hsu.2⟩

/-! ### Part 4: Lowering (`kExprLower_denotes`) -/

private theorem kExprArrLower_get {shift depth : Nat} {xs ys : Array KExpr}
    (h : kExprArrLower shift depth xs = some ys) :
    ∃ hsz : ys.size = xs.size, ∀ (i : Nat) (hi : i < xs.size),
      kExprLower shift depth xs[i] = some (ys[i]'(hsz.symm ▸ hi)) := by
  unfold kExprArrLower at h
  cases hl : kExprListLower shift depth xs.toList with
  | none => rw [hl] at h; cases h
  | some ysl =>
    rw [hl, Option.map_some, Option.some.injEq] at h
    subst h
    have haux : ∀ (l₁ l₂ : List KExpr), kExprListLower shift depth l₁ = some l₂ →
        ∃ hlen : l₂.length = l₁.length, ∀ (i : Nat) (hi : i < l₁.length),
          kExprLower shift depth l₁[i] = some (l₂[i]'(hlen.symm ▸ hi)) := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ hl
        simp only [kExprListLower, Option.some.injEq] at hl
        subst hl
        exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
      | cons x xs' ih =>
        intro l₂ hl
        simp only [kExprListLower, Bind.bind, Option.bind_eq_some_iff] at hl
        obtain ⟨x', hx', l', hl', hEq⟩ := hl
        cases hEq
        obtain ⟨hlen, hget⟩ := ih l' hl'
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => simpa using hx'
        | succ j => exact hget j (by simpa using hi)
    obtain ⟨hlen, hget⟩ := haux xs.toList ysl hl
    refine ⟨by simpa using hlen, fun i hi => ?_⟩
    exact hget i (by simpa using hi)

private theorem kExprLower_lift_eq {shift depth : Nat} (e : KExpr) {eBase : KExpr}
    (h : kExprLower shift depth e = some eBase) :
    eBase.lift depth shift = e := by
  have harr : ∀ {xs ys : Array KExpr},
      (∀ (i : Nat) (hi : i < xs.size), ∀ {y}, kExprLower shift depth xs[i] = some y → y.lift depth shift = xs[i]) →
      kExprArrLower shift depth xs = some ys →
      (ys.attach.map fun ⟨x, _⟩ => x.lift depth shift) = xs := by
    intro xs ys hih hxs
    obtain ⟨hsz, hget⟩ := kExprArrLower_get hxs
    apply Array.ext
    · simp [hsz]
    · intro i hi1 hi2
      simp only [Array.getElem_map, Array.getElem_attach]
      exact hih i hi2 (hget i hi2)
  match e with
  | .bvar idx =>
    simp only [kExprLower] at h
    split at h
    · rename_i hlt; cases h; simp [KExpr.lift, hlt]
    · split at h
      · cases h
      · rename_i hge hge2; cases h
        have hge' : ¬ (idx - shift < depth) := by omega
        simp only [KExpr.lift, hge', ↓reduceIte]; congr 1; omega
  | .sort _ | .const _ _ | .head _ | .natLit _ _ | .strLit _ _ => cases h; simp [KExpr.lift]
  | .proj _ _ _ _ _ => simp [kExprLower] at h
  | .ind _ _ _ ps is =>
    simp only [kExprLower, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨ps', hps', is', his', hEq⟩ := h; cases hEq
    simp only [KExpr.lift]
    congr 1
    · exact harr (fun i hi _ h' => kExprLower_lift_eq ps[i] h') hps'
    · exact harr (fun i hi _ h' => kExprLower_lift_eq is[i] h') his'
  | .ctor _ _ _ _ ps fds rs =>
    simp only [kExprLower, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨ps', hps', fds', hfds', rs', hrs', hEq⟩ := h; cases hEq
    simp only [KExpr.lift]
    congr 1
    · exact harr (fun i hi _ h' => kExprLower_lift_eq ps[i] h') hps'
    · exact harr (fun i hi _ h' => kExprLower_lift_eq fds[i] h') hfds'
    · exact harr (fun i hi _ h' => kExprLower_lift_eq rs[i] h') hrs'
  | .recr _ _ _ _ ps ms mins is maj =>
    simp only [kExprLower, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨ps', hps', ms', hms', mins', hmins', is', his', maj', hmaj', hEq⟩ := h; cases hEq
    simp only [KExpr.lift]
    congr 1
    · exact harr (fun i hi _ h' => kExprLower_lift_eq ps[i] h') hps'
    · exact harr (fun i hi _ h' => kExprLower_lift_eq ms[i] h') hms'
    · exact harr (fun i hi _ h' => kExprLower_lift_eq mins[i] h') hmins'
    · exact harr (fun i hi _ h' => kExprLower_lift_eq is[i] h') his'
    · exact kExprLower_lift_eq maj hmaj'
  | .quot _ _ α r =>
    simp only [kExprLower, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨α', hα', r', hr', hEq⟩ := h; cases hEq
    simp only [KExpr.lift]; rw [kExprLower_lift_eq α hα', kExprLower_lift_eq r hr']
  | .quotMk _ _ α r a =>
    simp only [kExprLower, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨α', hα', r', hr', a', ha', hEq⟩ := h; cases hEq
    simp only [KExpr.lift]; rw [kExprLower_lift_eq α hα', kExprLower_lift_eq r hr', kExprLower_lift_eq a ha']
  | .quotLift _ _ _ α r β f h' a =>
    simp only [kExprLower, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨α', hα', r', hr', β', hβ', f', hf', h'', hh'', a', ha', hEq⟩ := h; cases hEq
    simp only [KExpr.lift]
    rw [kExprLower_lift_eq α hα', kExprLower_lift_eq r hr', kExprLower_lift_eq β hβ',
      kExprLower_lift_eq f hf', kExprLower_lift_eq h' hh'', kExprLower_lift_eq a ha']
  | .quotInd _ _ α r β f a =>
    simp only [kExprLower, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨α', hα', r', hr', β', hβ', f', hf', a', ha', hEq⟩ := h; cases hEq
    simp only [KExpr.lift]
    rw [kExprLower_lift_eq α hα', kExprLower_lift_eq r hr', kExprLower_lift_eq β hβ',
      kExprLower_lift_eq f hf', kExprLower_lift_eq a ha']
  | .app f a =>
    simp only [kExprLower, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨f', hf', a', ha', hEq⟩ := h; cases hEq
    simp only [KExpr.lift]; rw [kExprLower_lift_eq f hf', kExprLower_lift_eq a ha']
  | .lam t b =>
    simp only [kExprLower, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨t', ht', b', hb', hEq⟩ := h; cases hEq
    simp only [KExpr.lift]; rw [kExprLower_lift_eq t ht', kExprLower_lift_eq b hb']
  | .forallE t b =>
    simp only [kExprLower, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨t', ht', b', hb', hEq⟩ := h; cases hEq
    simp only [KExpr.lift]; rw [kExprLower_lift_eq t ht', kExprLower_lift_eq b hb']
  | .letE t v b =>
    simp only [kExprLower, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨t', ht', v', hv', b', hb', hEq⟩ := h; cases hEq
    simp only [KExpr.lift]; rw [kExprLower_lift_eq t ht', kExprLower_lift_eq v hv', kExprLower_lift_eq b hb']
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi); omega)

/-- If `e` denotes `e'` (with no `.proj`), `eBase` denotes `e₀`, and `kExprLower shift 0 e = some eBase`,
then `e' = e₀.wkN shift`. -/
theorem kExprLower0_denotes_eq {ζ : Sigs} {E : Env ζ} {ℓ n shift : Nat}
    {e eBase : KExpr} {e' : Expr ζ ℓ (n + shift)} {e₀ : Expr ζ ℓ n}
    (hd : KExpr.Denotes E ℓ (n + shift) e e')
    (hnp : e.noProj = true)
    (hd₀ : KExpr.Denotes E ℓ n eBase e₀)
    (hlow : kExprLower shift 0 e = some eBase) :
    e' = e₀.wkN shift := by
  have hlift : eBase.lift 0 shift = e := kExprLower_lift_eq e hlow
  have hdLift : KExpr.Denotes E ℓ (n + shift) e (e₀.wkN shift) :=
    hlift ▸ KExpr.lift0_denotes (d := shift) hd₀
  exact KExpr.Denotes.unique_of_noProj hnp hd hdLift

/-! ### Part 5: `PosState.Denotes`, substitution helpers, and context builders -/

structure PosState.Denotes {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (st : PosState) (st' : NestedState E₀ I) : Prop where
  lookup : ζ₀.lookup st.cPos = some ⟨.inductive st'.sig, st'.head⟩
  sortEq : st.sort = st'.sort.val
  levelsSize : st.levels.size = st'.sig.nlevels
  levels : ∀ j : Fin st'.sig.nlevels, ∃ rl : RawLevel ι.nlevels,
    FLevel.Denotes (st.levels[j.val]'(levelsSize.symm ▸ j.isLt)) rl ∧ ⟦rl⟧ = st'.levels j
  paramsSize : st.params.size = st'.sig.nparams
  params : ∀ q : Fin st'.sig.nparams,
    KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels ι.nparams
      (st.params[q.val]'(paramsSize.symm ▸ q.isLt)) (st'.params q)

private theorem subst_liftN_left {ζ : Sigs} {ℓ m n : Nat} (σ : Subst ζ ℓ m n) (k : Nat) (p : Fin m) :
    Subst.liftN σ k (p.castAdd k) = (σ p).wkN k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (σ.liftN k).lift (p.castAdd k).castSucc = ((σ p).wkN k).wk
    rw [Subst.lift_castSucc, ih]

private theorem subst_liftN_right {ζ : Sigs} {ℓ m n : Nat} (σ : Subst ζ ℓ m n) (k : Nat) (q : Fin k) :
    Subst.liftN σ k (Fin.natAdd m q) = .var (Fin.natAdd n q) := by
  induction k with
  | zero => exact q.elim0
  | succ k ih =>
    cases q using Fin.lastCases with
    | last =>
      have h1 : Fin.natAdd m (Fin.last k) = Fin.last (m + k) := by ext; simp
      have h2 : Fin.natAdd n (Fin.last k) = Fin.last (n + k) := by ext; simp
      rw [h1, h2, Subst.liftN_last]
    | cast w =>
      have h1 : Fin.natAdd m w.castSucc = (Fin.natAdd m w).castSucc := by ext; simp
      have h2 : Fin.natAdd n w.castSucc = (Fin.natAdd n w).castSucc := by ext; simp
      rw [h1, h2, Subst.liftN, Subst.lift_castSucc, ih w]
      simp [Expr.wk, Expr.wkFrom, Ren.wkFrom]

private theorem expr_wkN_var {ζ : Sigs} {ℓ n : Nat} (v : Var n) (k : Nat) :
    (Expr.var v : Expr ζ ℓ n).wkN k = .var (v.castAdd k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((Expr.var v : Expr ζ ℓ n).wkN k).wk = .var (v.castAdd (k + 1))
    rw [ih]
    have hlt : (v.castAdd k).val < n + k := (v.castAdd k).isLt
    change Expr.var (Ren.wkFrom (n + k) (v.castAdd k)) = Expr.var (v.castAdd (k + 1))
    simp only [Ren.wkFrom, hlt, ↓reduceDIte]
    rfl

private theorem expr_wk_cast {ζ : Sigs} {ℓ a b : Nat} (h : a = b) (e : Expr ζ ℓ a) :
    (cast (congrArg (Expr ζ ℓ) h) e).wk = cast (congrArg (Expr ζ ℓ) (congrArg (· + 1) h)) e.wk := by
  subst h; rfl

private theorem expr_wkN_wkN {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ n) (k₁ k₂ : Nat) :
    (e.wkN k₁).wkN k₂ = cast (congrArg (Expr ζ ℓ) (Nat.add_assoc n k₁ k₂).symm) (e.wkN (k₁ + k₂)) := by
  induction k₂ with
  | zero => rfl
  | succ k₂ ih =>
    change ((e.wkN k₁).wkN k₂).wk = cast (congrArg (Expr ζ ℓ) (Nat.add_assoc n k₁ (k₂ + 1)).symm) ((e.wkN (k₁ + k₂)).wk)
    rw [ih]
    exact expr_wk_cast (Nat.add_assoc n k₁ k₂).symm (e.wkN (k₁ + k₂))

private theorem kexpr_denotes_cast {ζ : Sigs} {E : Env ζ} {ℓ k₁ k₂ : Nat} (hk : k₁ = k₂)
    {ke : KExpr} {e : Expr ζ ℓ k₁} (h : KExpr.Denotes E ℓ k₁ ke e) :
    KExpr.Denotes E ℓ k₂ ke (cast (congrArg (Expr ζ ℓ) hk) e) := by
  subst hk; exact h

theorem PosState.Denotes.unique {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {st : PosState} {st₁ st₂ : NestedState E₀ I}
    (h₁ : PosState.Denotes E₀ I st st₁) (h₂ : PosState.Denotes E₀ I st st₂)
    (hnp : ∀ q (hq : q < st.params.size), st.params[q].noProj = true) :
    st₁ = st₂ := by
  cases st₁ with | mk sig₁ head₁ sort₁ levels₁ params₁ =>
  cases st₂ with | mk sig₂ head₂ sort₂ levels₂ params₂ =>
  have hlu := Option.some.inj (h₁.lookup.symm.trans h₂.lookup)
  obtain ⟨hsig, hhead⟩ := Sigma.mk.inj hlu
  cases hsig
  have hhead' := eq_of_heq hhead
  subst hhead'
  have hsort : sort₁ = sort₂ := Fin.ext (h₁.sortEq.symm.trans h₂.sortEq)
  subst hsort
  have hlv : levels₁ = levels₂ := funext fun j => by
    obtain ⟨r₁, hr₁, heq₁⟩ := h₁.levels j
    obtain ⟨r₂, hr₂, heq₂⟩ := h₂.levels j
    change ⟦r₁⟧ = levels₁ j at heq₁
    change ⟦r₂⟧ = levels₂ j at heq₂
    rw [← heq₁, ← heq₂]
    exact congrArg Quotient.mk' (FLevel.denotes_unique hr₁ hr₂)
  have hps : params₁ = params₂ := funext fun q =>
    KExpr.Denotes.unique_of_noProj (hnp q.val (h₁.paramsSize.symm ▸ q.isLt)) (h₁.params q) (h₂.params q)
  subst hlv; subst hps; rfl

theorem PosState.Denotes.substParams {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {st : PosState} {st' : NestedState E₀ I} (hst : PosState.Denotes E₀ I st st')
    {k : Nat} {e : KExpr} {e₀ : Expr ζ₀ st'.sig.nlevels (st'.sig.nparams + k)}
    (he : KExpr.Denotes E₀ st'.sig.nlevels (st'.sig.nparams + k) e e₀) :
    KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + k)
      (e.instSubst st.levels (st.params.map (·.lift 0 k) ++ Array.ofFn (fun q : Fin k => KExpr.bvar (k - 1 - q.val))) 0)
      (st'.substParams e₀) := by
  let rls : Fin st'.sig.nlevels → RawLevel ι.nlevels := fun j => (hst.levels j).choose
  have hrls : ∀ j, FLevel.Denotes (st.levels[j.val]'(hst.levelsSize.symm ▸ j.isLt)) (rls j) :=
    fun j => (hst.levels j).choose_spec.1
  have hrlsEq : (fun j => (⟦rls j⟧ : Level ι.nlevels)) = st'.levels :=
    funext fun j => (hst.levels j).choose_spec.2
  let sub := st.params.map (·.lift 0 k) ++ Array.ofFn (fun q : Fin k => KExpr.bvar (k - 1 - q.val))
  have hsubSz : sub.size = st'.sig.nparams + k := by simp [sub, hst.paramsSize]
  have hsubDen : ∀ i : Fin (st'.sig.nparams + k),
      KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + k)
        (sub[i.val]'(hsubSz.symm ▸ i.isLt)) (Subst.liftN st'.params k i) := by
    intro i
    cases i using Fin.addCases with
    | left p =>
      have hget : sub[(p.castAdd k).val]'(hsubSz.symm ▸ (p.castAdd k).isLt) =
          (st.params[p.val]'(hst.paramsSize.symm ▸ p.isLt)).lift 0 k := by
        simp [sub, hst.paramsSize, p.isLt]
      rw [hget, subst_liftN_left]
      exact KExpr.lift0_denotes (d := k) (hst.params p)
    | right q =>
      have hget : sub[(Fin.natAdd st'.sig.nparams q).val]'(hsubSz.symm ▸ (Fin.natAdd st'.sig.nparams q).isLt) =
          .bvar (k - 1 - q.val) := by
        simp [sub, hst.paramsSize]
      rw [hget, subst_liftN_right]
      have hb := KExpr.Denotes.bvar (E := E₀.snoc (.inductive I)) (ℓ := ι.nlevels) (k := ι.nparams + k)
        (idx := k - 1 - q.val) (by omega)
      have hidx : (⟨ι.nparams + k - 1 - (k - 1 - q.val), by omega⟩ : Var (ι.nparams + k)) = Fin.natAdd ι.nparams q := by
        ext; simp; omega
      simpa [hidx] using hb
  have h := KExpr.instSubst0_denotes hst.levelsSize hrls hsubSz hsubDen (he.map (.step .refl))
  rw [hrlsEq] at h
  exact h

theorem PosState.Denotes.substParams₂ {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {st : PosState} {st' : NestedState E₀ I} (hst : PosState.Denotes E₀ I st st')
    {k₁ k₂ : Nat} {e : KExpr} {e₀ : Expr ζ₀ st'.sig.nlevels (st'.sig.nparams + k₁ + k₂)}
    (he : KExpr.Denotes E₀ st'.sig.nlevels (st'.sig.nparams + k₁ + k₂) e e₀) :
    KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + k₁ + k₂)
      (e.instSubst st.levels
        (st.params.map (·.lift 0 (k₁ + k₂)) ++
          Array.ofFn (fun q : Fin (k₁ + k₂) => KExpr.bvar (k₁ + k₂ - 1 - q.val))) 0)
      (st'.substParams₂ e₀) := by
  let rls : Fin st'.sig.nlevels → RawLevel ι.nlevels := fun j => (hst.levels j).choose
  have hrls : ∀ j, FLevel.Denotes (st.levels[j.val]'(hst.levelsSize.symm ▸ j.isLt)) (rls j) :=
    fun j => (hst.levels j).choose_spec.1
  have hrlsEq : (fun j => (⟦rls j⟧ : Level ι.nlevels)) = st'.levels :=
    funext fun j => (hst.levels j).choose_spec.2
  let sub := st.params.map (·.lift 0 (k₁ + k₂)) ++
    Array.ofFn (fun q : Fin (k₁ + k₂) => KExpr.bvar (k₁ + k₂ - 1 - q.val))
  have hsubSz : sub.size = st'.sig.nparams + k₁ + k₂ := by simp [sub, hst.paramsSize, Nat.add_assoc]
  have hsubDen : ∀ i : Fin (st'.sig.nparams + k₁ + k₂),
      KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + k₁ + k₂)
        (sub[i.val]'(hsubSz.symm ▸ i.isLt)) (Subst.liftN (Subst.liftN st'.params k₁) k₂ i) := by
    intro i
    cases i using Fin.addCases with
    | left u =>
      cases u using Fin.addCases with
      | left p =>
        have hget : sub[((p.castAdd k₁).castAdd k₂).val]'(hsubSz.symm ▸ ((p.castAdd k₁).castAdd k₂).isLt) =
            (st.params[p.val]'(hst.paramsSize.symm ▸ p.isLt)).lift 0 (k₁ + k₂) := by
          simp [sub, hst.paramsSize, p.isLt]
        rw [hget, subst_liftN_left, subst_liftN_left, expr_wkN_wkN]
        exact kexpr_denotes_cast (Nat.add_assoc ι.nparams k₁ k₂).symm (KExpr.lift0_denotes (d := k₁ + k₂) (hst.params p))
      | right q₁ =>
        have hget : sub[((Fin.natAdd st'.sig.nparams q₁).castAdd k₂).val]'(hsubSz.symm ▸ ((Fin.natAdd st'.sig.nparams q₁).castAdd k₂).isLt) =
            .bvar (k₁ + k₂ - 1 - q₁.val) := by
          simp [sub, hst.paramsSize]
        rw [hget, subst_liftN_left, subst_liftN_right, expr_wkN_var]
        have hb := KExpr.Denotes.bvar (E := E₀.snoc (.inductive I)) (ℓ := ι.nlevels) (k := ι.nparams + k₁ + k₂)
          (idx := k₁ + k₂ - 1 - q₁.val) (by omega)
        have hidx : (⟨ι.nparams + k₁ + k₂ - 1 - (k₁ + k₂ - 1 - q₁.val), by omega⟩ : Var (ι.nparams + k₁ + k₂)) =
            (Fin.natAdd ι.nparams q₁).castAdd k₂ := by
          ext; simp; omega
        simpa [hidx] using hb
    | right q₂ =>
      have hget : sub[(Fin.natAdd (st'.sig.nparams + k₁) q₂).val]'(hsubSz.symm ▸ (Fin.natAdd (st'.sig.nparams + k₁) q₂).isLt) =
          .bvar (k₁ + k₂ - 1 - (k₁ + q₂.val)) := by
        simp only [sub, Fin.val_natAdd]
        rw [Array.getElem_append_right (by simp [hst.paramsSize]; omega)]
        simp [hst.paramsSize]; omega
      rw [hget, subst_liftN_right]
      have hb := KExpr.Denotes.bvar (E := E₀.snoc (.inductive I)) (ℓ := ι.nlevels) (k := ι.nparams + k₁ + k₂)
        (idx := k₁ + k₂ - 1 - (k₁ + q₂.val)) (by omega)
      have hidx : (⟨ι.nparams + k₁ + k₂ - 1 - (k₁ + k₂ - 1 - (k₁ + q₂.val)), by omega⟩ : Var (ι.nparams + k₁ + k₂)) =
          Fin.natAdd (ι.nparams + k₁) q₂ := by
        ext; simp; omega
      simpa [hidx] using hb
  have h := KExpr.instSubst0_denotes hst.levelsSize hrls hsubSz hsubDen (he.map (.step .refl))
  rw [hrlsEq] at h
  exact h

/-! ### Part 5b: Semantic `PosState` equality, lifting/substitution helpers, and `NoRec` telescope/index soundness -/

private theorem sigs_lookup_pos_inj {ζ : Sigs} {p₁ p₂ : Nat} {s : Sig} {η : Head ζ s}
    (h₁ : ζ.lookup p₁ = some ⟨s, η⟩) (h₂ : ζ.lookup p₂ = some ⟨s, η⟩) : p₁ = p₂ := by
  induction ζ generalizing p₁ p₂ with
  | nil => simp [Sigs.lookup] at h₁
  | snoc ζ s₀ ih =>
    by_cases hp₁ : p₁ = ζ.length
    · subst hp₁
      simp only [Sigs.lookup, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at h₁
      obtain ⟨rfl, hη₁⟩ := h₁
      have hηhere : η = .here := eq_of_heq hη₁.symm
      subst hηhere
      by_cases hp₂ : p₂ = ζ.length
      · exact hp₂.symm
      · simp only [Sigs.lookup, hp₂, ↓reduceIte] at h₂
        cases h0 : ζ.lookup p₂ with
        | none => simp [h0] at h₂
        | some pair =>
          rcases pair with ⟨s₂, η₂⟩
          simp only [h0, Option.map_some, Option.some.injEq, Sigma.mk.injEq] at h₂
          obtain ⟨rfl, hη₂⟩ := h₂
          cases eq_of_heq hη₂
    · simp only [Sigs.lookup, hp₁, ↓reduceIte] at h₁
      cases h0₁ : ζ.lookup p₁ with
      | none => simp [h0₁] at h₁
      | some pair₁ =>
        rcases pair₁ with ⟨s₁, η₁⟩
        simp only [h0₁, Option.map_some, Option.some.injEq, Sigma.mk.injEq] at h₁
        obtain ⟨rfl, hη₁⟩ := h₁
        have hηth : η = .there η₁ := eq_of_heq hη₁.symm
        subst hηth
        by_cases hp₂ : p₂ = ζ.length
        · subst hp₂
          simp only [Sigs.lookup, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at h₂
          obtain ⟨rfl, hη₂⟩ := h₂
          cases eq_of_heq hη₂
        · simp only [Sigs.lookup, hp₂, ↓reduceIte] at h₂
          cases h0₂ : ζ.lookup p₂ with
          | none => simp [h0₂] at h₂
          | some pair₂ =>
            rcases pair₂ with ⟨s₂, η₂⟩
            simp only [h0₂, Option.map_some, Option.some.injEq, Sigma.mk.injEq] at h₂
            obtain ⟨rfl, hη₂⟩ := h₂
            have hηeq : η₂ = η₁ := by
              have h := eq_of_heq hη₂
              cases h; rfl
            subst hηeq
            exact ih h0₁ h0₂

private theorem kLevelEq_complete {ℓ : Nat} {fl₁ fl₂ : FLevel} {r₁ r₂ : RawLevel ℓ}
    (h₁ : FLevel.Denotes fl₁ r₁) (h₂ : FLevel.Denotes fl₂ r₂)
    (heq : (⟦r₁⟧ : Level ℓ) = ⟦r₂⟧) : kLevelEq ℓ fl₁ fl₂ = true := by
  unfold kLevelEq
  split
  · rfl
  · rw [FLevel.toRaw_eq_some_iff.mpr h₁, FLevel.toRaw_eq_some_iff.mpr h₂]
    simp [heq]

private theorem kLevelsEq_complete {ℓ m : Nat} {ls₁ ls₂ : Array FLevel}
    {rs₁ rs₂ : Fin m → RawLevel ℓ}
    (hs₁ : ls₁.size = m) (hs₂ : ls₂.size = m)
    (hd₁ : ∀ i : Fin m, FLevel.Denotes (ls₁[i.val]'(hs₁.symm ▸ i.isLt)) (rs₁ i))
    (hd₂ : ∀ i : Fin m, FLevel.Denotes (ls₂[i.val]'(hs₂.symm ▸ i.isLt)) (rs₂ i))
    (heq : (fun i => (⟦rs₁ i⟧ : Level ℓ)) = fun i => ⟦rs₂ i⟧) :
    kLevelsEq ℓ ls₁ ls₂ = true := by
  unfold kLevelsEq
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨by omega, fun i hi => ?_⟩
  have him : i < m := by omega
  have hg₁ : ls₁[i]?.getD .zero = ls₁[i]'(hs₁.symm ▸ him) := by
    simp [Array.getElem?_eq_getElem hi]
  have hg₂ : ls₂[i]?.getD .zero = ls₂[i]'(hs₂.symm ▸ him) := by
    simp [Array.getElem?_eq_getElem (show i < ls₂.size by omega)]
  rw [hg₁, hg₂]
  exact kLevelEq_complete (hd₁ ⟨i, him⟩) (hd₂ ⟨i, him⟩) (congrFun heq ⟨i, him⟩)

private theorem kExprListSemEq_length {ℓ : Nat} {xs ys : List KExpr}
    (h : kExprListSemEq ℓ xs ys = true) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [kExprListSemEq] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [kExprListSemEq] at h
    | cons y ys =>
      simp only [kExprListSemEq, Bool.and_eq_true] at h
      exact congrArg (· + 1) (ih h.2)

private theorem kExprListSemEq_get {ℓ : Nat} {xs ys : List KExpr}
    (h : kExprListSemEq ℓ xs ys = true) (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length) :
    kExprSemEq ℓ xs[i] ys[i] = true := by
  induction xs generalizing ys i with
  | nil => simp at h1
  | cons x xs ih =>
    cases ys with
    | nil => simp at h2
    | cons y ys =>
      simp only [kExprListSemEq, Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i =>
        simp only [List.length_cons] at h1 h2
        exact ih h.2 i (by omega) (by omega)

private theorem kExprArrSemEq_size {ℓ : Nat} {xs ys : Array KExpr}
    (h : kExprArrSemEq ℓ xs ys = true) : xs.size = ys.size := by
  unfold kExprArrSemEq at h
  have := kExprListSemEq_length h
  simpa using this

private theorem kExprArrSemEq_get {ℓ : Nat} {xs ys : Array KExpr}
    (h : kExprArrSemEq ℓ xs ys = true) (i : Nat) (h1 : i < xs.size) (h2 : i < ys.size) :
    kExprSemEq ℓ xs[i] ys[i] = true := by
  unfold kExprArrSemEq at h
  exact kExprListSemEq_get h i h1 h2

private theorem kExprListSemEq_of_get {ℓ : Nat} {xs ys : List KExpr}
    (hlen : xs.length = ys.length)
    (h : ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), kExprSemEq ℓ xs[i] ys[i] = true) :
    kExprListSemEq ℓ xs ys = true := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [kExprListSemEq, Bool.and_eq_true]
      exact ⟨h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _),
        ih (Nat.succ.inj hlen) fun i h1 h2 => h (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩

private theorem kExprArrSemEq_of_get {ℓ : Nat} {xs ys : Array KExpr}
    (hsz : xs.size = ys.size)
    (h : ∀ (i : Nat) (h1 : i < xs.size) (h2 : i < ys.size), kExprSemEq ℓ xs[i] ys[i] = true) :
    kExprArrSemEq ℓ xs ys = true := by
  unfold kExprArrSemEq
  exact kExprListSemEq_of_get (by simpa using hsz) h

private theorem kExprArrNoLitProjHead_get {xs : Array KExpr}
    (h : kExprArrNoLitProjHead xs = true) (i : Nat) (hi : i < xs.size) :
    kExprNoLitProjHead xs[i] = true := by
  unfold kExprArrNoLitProjHead at h
  have hmem : xs[i] ∈ xs.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hi)
  generalize xs.toList = l at h hmem
  induction l with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [kExprListNoLitProjHead, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact h.1
    · exact ih h.2 hmem'

private theorem motiveIdx_surj (ι : IndSig) (i : Nat) (hi : i < ι.motiveCount) :
    ∃ t : ι.SortIdx, ι.motiveIdx t = i := by
  by_cases h : i < ι.nsorts
  · exact ⟨.inl ⟨i, h⟩, rfl⟩
  · exact ⟨.inr ⟨i - ι.nsorts, by simp [IndSig.motiveCount] at hi; omega⟩,
      by simp [IndSig.motiveIdx]; omega⟩

private theorem minorIdx_surj (ι : IndSig) (i : Nat) (hi : i < ι.minorCount) :
    ∃ (t : ι.SortIdx) (c : Fin (ι.allNctors t)), ι.minorIdx t c = i := by
  have hprim : ∀ k (hk : k ≤ ι.nsorts) (i : Nat), i < ι.primaryMinorOffset k →
      ∃ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)), ι.primaryMinorOffset s.val + c.val = i := by
    intro k
    induction k with
    | zero => intro _ _ h; simp [IndSig.primaryMinorOffset] at h
    | succ k ih =>
      intro hk i hi
      simp only [IndSig.primaryMinorOffset, show k < ι.nsorts by omega, ↓reduceDIte] at hi
      by_cases hlt : i < ι.primaryMinorOffset k
      · exact ih (by omega) i hlt
      · exact ⟨⟨k, by omega⟩, ⟨i - ι.primaryMinorOffset k, by omega⟩, by dsimp only; omega⟩
  have haux : ∀ k (hk : k ≤ ι.nnested) (i : Nat),
      ι.primaryMinorOffset ι.nsorts ≤ i → i < ι.auxMinorOffset k →
      ∃ (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)), ι.auxMinorOffset a.val + c.val = i := by
    intro k
    induction k with
    | zero => intro _ _ h1 h2; simp [IndSig.auxMinorOffset] at h2; omega
    | succ k ih =>
      intro hk i h1 h2
      simp only [IndSig.auxMinorOffset, show k < ι.nnested by omega, ↓reduceDIte] at h2
      by_cases hlt : i < ι.auxMinorOffset k
      · exact ih (by omega) i h1 hlt
      · exact ⟨⟨k, by omega⟩, ⟨i - ι.auxMinorOffset k, by omega⟩, by dsimp only; omega⟩
  by_cases hp : i < ι.primaryMinorOffset ι.nsorts
  · obtain ⟨s, c, heq⟩ := hprim ι.nsorts le_rfl i hp
    exact ⟨.inl s, c, heq⟩
  · obtain ⟨a, c, heq⟩ := haux ι.nnested le_rfl i (by omega) hi
    exact ⟨.inr a, c, heq⟩

private theorem kExprSemEq_sound {ζ : Sigs} {E : Env ζ} {ℓ k : Nat} {e₁ e₂ : KExpr}
    {x y : Expr ζ ℓ k}
    (h₁ : KExpr.Denotes E ℓ k e₁ x) (h₂ : KExpr.Denotes E ℓ k e₂ y)
    (heq : kExprSemEq ℓ e₁ e₂ = true) : x = y := by
  induction h₁ generalizing e₂ with
  | bvar _ =>
    cases e₂ <;> simp [kExprSemEq] at heq
    subst heq; cases h₂; rfl
  | sort hl₁ =>
    cases e₂ <;> simp [kExprSemEq] at heq
    cases h₂ with | sort hl₂ => exact congrArg Expr.sort (kLevelEq_sound heq hl₁ hl₂)
  | const hlu₁ hsz₁ hdls₁ =>
    cases e₂ <;> simp [kExprSemEq] at heq
    obtain ⟨rfl, hlsEq⟩ := heq
    cases h₂ with
    | const hlu₂ hsz₂ hdls₂ =>
      have hp := Option.some.inj (hlu₁.symm.trans hlu₂)
      obtain ⟨hsig, hη⟩ := Sigma.mk.inj hp
      cases hsig; cases eq_of_heq hη
      exact congrArg (Expr.const _) (kLevelsEq_sound hlsEq hsz₁ hsz₂ hdls₁ hdls₂)
  | head _ => cases e₂ <;> simp [kExprSemEq] at heq
  | ind hs₁ hlu₁ hls₁ hdls₁ hps₁ hdp₁ his₁ hdi₁ ihp ihi =>
    cases e₂ <;> simp [kExprSemEq] at heq
    obtain ⟨⟨⟨⟨rfl, rfl⟩, hlsEq⟩, hpsEq⟩, hisEq⟩ := heq
    cases h₂ with
    | ind hs₂ hlu₂ hls₂ hdls₂ hps₂ hdp₂ his₂ hdi₂ =>
      have hp := Option.some.inj (hlu₁.symm.trans hlu₂)
      obtain ⟨hsig, hη⟩ := Sigma.mk.inj hp
      cases hsig; cases eq_of_heq hη
      have hlv := kLevelsEq_sound hlsEq hls₁ hls₂ hdls₁ hdls₂
      have hp' : _ = _ := funext fun p => ihp p (hdp₂ p) (kExprArrSemEq_get hpsEq p.val _ _)
      have hi' : _ = _ := funext fun i => ihi i (hdi₂ i) (kExprArrSemEq_get hisEq i.val _ _)
      rw [hlv, hp', hi']
  | ctor hs₁ hc₁ hlu₁ hls₁ hdls₁ hps₁ hdp₁ hfds₁ hdf₁ hrec₁ hdr₁ ihp ihf ihr =>
    cases e₂ <;> simp [kExprSemEq] at heq
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hlsEq⟩, hpsEq⟩, hfdsEq⟩, hrecEq⟩ := heq
    cases h₂ with
    | ctor hs₂ hc₂ hlu₂ hls₂ hdls₂ hps₂ hdp₂ hfds₂ hdf₂ hrec₂ hdr₂ =>
      have hp := Option.some.inj (hlu₁.symm.trans hlu₂)
      obtain ⟨hsig, hη⟩ := Sigma.mk.inj hp
      cases hsig; cases eq_of_heq hη
      have hlv := kLevelsEq_sound hlsEq hls₁ hls₂ hdls₁ hdls₂
      have hp' : _ = _ := funext fun p => ihp p (hdp₂ p) (kExprArrSemEq_get hpsEq p.val _ _)
      have hf' : _ = _ := funext fun f => ihf f (hdf₂ f) (kExprArrSemEq_get hfdsEq f.val _ _)
      have hr' : _ = _ := funext fun r => ihr r (hdr₂ r) (kExprArrSemEq_get hrecEq r.val _ _)
      rw [hlv, hp', hf', hr']
  | recr hlu₁ hsNat₁ hls₁ hdls₁ hl₁ hps₁ hdp₁ hms₁ hdm₁ hmins₁ hdmin₁ his₁ hdi₁ hmaj₁ ihp ihm ihmin ihi ihmaj =>
    cases e₂ <;> simp [kExprSemEq] at heq
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hlsEq⟩, hlEq⟩, hpsEq⟩, hmsEq⟩, hminsEq⟩, hisEq⟩, hmajEq⟩ := heq
    cases h₂ with
    | recr hlu₂ hsNat₂ hls₂ hdls₂ hl₂ hps₂ hdp₂ hms₂ hdm₂ hmins₂ hdmin₂ his₂ hdi₂ hmaj₂ =>
      have hp := Option.some.inj (hlu₁.symm.trans hlu₂)
      obtain ⟨hsig, hη⟩ := Sigma.mk.inj hp
      cases hsig; cases eq_of_heq hη
      have hsEq := IndSig.sortIdxToSum_inj (hsNat₁.symm.trans hsNat₂)
      subst hsEq
      have hlv := kLevelsEq_sound hlsEq hls₁ hls₂ hdls₁ hdls₂
      have hl' := kLevelEq_sound hlEq hl₁ hl₂
      have hp' : _ = _ := funext fun p => ihp p (hdp₂ p) (kExprArrSemEq_get hpsEq p.val _ _)
      have hm' : _ = _ := funext fun t => ihm t (hdm₂ t) (kExprArrSemEq_get hmsEq _ _ _)
      have hmin' : _ = _ := funext fun t => funext fun c => ihmin t c (hdmin₂ t c) (kExprArrSemEq_get hminsEq _ _ _)
      have hi' : _ = _ := funext fun i => ihi i (hdi₂ i) (kExprArrSemEq_get hisEq i.val _ _)
      have hmj' := ihmaj hmaj₂ hmajEq
      rw [hlv, hl', hp', hm', hmin', hi', hmj']
  | quot hlu₁ hl₁ hα₁ hr₁ ihα ihr =>
    cases e₂ <;> simp [kExprSemEq] at heq
    obtain ⟨⟨⟨rfl, hlEq⟩, hαEq⟩, hrEq⟩ := heq
    cases h₂ with
    | quot hlu₂ hl₂ hα₂ hr₂ =>
      have hp := Option.some.inj (hlu₁.symm.trans hlu₂)
      obtain ⟨_, hη⟩ := Sigma.mk.inj hp; cases eq_of_heq hη
      rw [kLevelEq_sound hlEq hl₁ hl₂, ihα hα₂ hαEq, ihr hr₂ hrEq]
  | quotMk hlu₁ hl₁ hα₁ hr₁ ha₁ ihα ihr iha =>
    cases e₂ <;> simp [kExprSemEq] at heq
    obtain ⟨⟨⟨⟨rfl, hlEq⟩, hαEq⟩, hrEq⟩, haEq⟩ := heq
    cases h₂ with
    | quotMk hlu₂ hl₂ hα₂ hr₂ ha₂ =>
      have hp := Option.some.inj (hlu₁.symm.trans hlu₂)
      obtain ⟨_, hη⟩ := Sigma.mk.inj hp; cases eq_of_heq hη
      rw [kLevelEq_sound hlEq hl₁ hl₂, ihα hα₂ hαEq, ihr hr₂ hrEq, iha ha₂ haEq]
  | quotLift hlu₁ hl₁a hl₁b hα₁ hr₁ hβ₁ hf₁ hh₁ ha₁ ihα ihr ihβ ihf ihh iha =>
    cases e₂ <;> simp [kExprSemEq] at heq
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, hl1⟩, hl2⟩, hαE⟩, hrE⟩, hβE⟩, hfE⟩, hhE⟩, haE⟩ := heq
    cases h₂ with
    | quotLift hlu₂ hl₂a hl₂b hα₂ hr₂ hβ₂ hf₂ hh₂ ha₂ =>
      have hp := Option.some.inj (hlu₁.symm.trans hlu₂)
      obtain ⟨_, hη⟩ := Sigma.mk.inj hp; cases eq_of_heq hη
      rw [kLevelEq_sound hl1 hl₁a hl₂a, kLevelEq_sound hl2 hl₁b hl₂b,
        ihα hα₂ hαE, ihr hr₂ hrE, ihβ hβ₂ hβE, ihf hf₂ hfE, ihh hh₂ hhE, iha ha₂ haE]
  | quotInd hlu₁ hl₁ hα₁ hr₁ hβ₁ hf₁ ha₁ ihα ihr ihβ ihf iha =>
    cases e₂ <;> simp [kExprSemEq] at heq
    obtain ⟨⟨⟨⟨⟨⟨rfl, hlE⟩, hαE⟩, hrE⟩, hβE⟩, hfE⟩, haE⟩ := heq
    cases h₂ with
    | quotInd hlu₂ hl₂ hα₂ hr₂ hβ₂ hf₂ ha₂ =>
      have hp := Option.some.inj (hlu₁.symm.trans hlu₂)
      obtain ⟨_, hη⟩ := Sigma.mk.inj hp; cases eq_of_heq hη
      rw [kLevelEq_sound hlE hl₁ hl₂,
        ihα hα₂ hαE, ihr hr₂ hrE, ihβ hβ₂ hβE, ihf hf₂ hfE, iha ha₂ haE]
  | natLit _ => cases e₂ <;> simp [kExprSemEq] at heq
  | strLit => cases e₂ <;> simp [kExprSemEq] at heq
  | proj => cases e₂ <;> simp [kExprSemEq] at heq
  | app _ _ ihf iha =>
    cases e₂ <;> simp [kExprSemEq] at heq
    cases h₂ with | app hf₂ ha₂ => rw [ihf hf₂ heq.1, iha ha₂ heq.2]
  | lam _ _ iht ihb =>
    cases e₂ <;> simp [kExprSemEq] at heq
    cases h₂ with | lam ht₂ hb₂ => rw [iht ht₂ heq.1, ihb hb₂ heq.2]
  | forallE _ _ iht ihb =>
    cases e₂ <;> simp [kExprSemEq] at heq
    cases h₂ with | forallE ht₂ hb₂ => rw [iht ht₂ heq.1, ihb hb₂ heq.2]
  | letE _ _ _ iht ihv ihb =>
    cases e₂ <;> simp [kExprSemEq] at heq
    cases h₂ with | letE ht₂ hv₂ hb₂ => rw [iht ht₂ heq.1.1, ihv hv₂ heq.1.2, ihb hb₂ heq.2]

private theorem kExprSemEq_complete {ζ : Sigs} {E : Env ζ} {ℓ k : Nat} {e₁ e₂ : KExpr}
    {x y : Expr ζ ℓ k}
    (h₁ : KExpr.Denotes E ℓ k e₁ x) (h₂ : KExpr.Denotes E ℓ k e₂ y) (hxy : x = y)
    (hp₁ : kExprNoLitProjHead e₁ = true) (hp₂ : kExprNoLitProjHead e₂ = true) :
    kExprSemEq ℓ e₁ e₂ = true := by
  induction h₁ generalizing e₂ with
  | @bvar k idx₁ hlt₁ =>
    cases h₂ with
    | @bvar _ idx₂ hlt₂ =>
      injection hxy with _ hv
      have hval := congrArg Fin.val hv
      dsimp only at hval
      simp only [kExprSemEq, beq_iff_eq]; omega
    | head _ => simp [kExprNoLitProjHead] at hp₂
    | natLit _ => simp [kExprNoLitProjHead] at hp₂
    | strLit => simp [kExprNoLitProjHead] at hp₂
    | proj => simp [kExprNoLitProjHead] at hp₂
    | _ => cases hxy
  | sort hl₁ =>
    cases h₂ with
    | sort hl₂ =>
      injection hxy with _ hlEq
      exact kLevelEq_complete hl₁ hl₂ hlEq
    | head _ => simp [kExprNoLitProjHead] at hp₂
    | natLit _ => simp [kExprNoLitProjHead] at hp₂
    | strLit => simp [kExprNoLitProjHead] at hp₂
    | proj => simp [kExprNoLitProjHead] at hp₂
    | _ => cases hxy
  | const hlu₁ hsz₁ hdls₁ =>
    cases h₂ with
    | const hlu₂ hsz₂ hdls₂ =>
      injection hxy with _ hkind hnl hη hlsEq
      cases hkind; cases hnl; cases eq_of_heq hη
      simp only [kExprSemEq, Bool.and_eq_true, beq_iff_eq]
      exact ⟨sigs_lookup_pos_inj hlu₁ hlu₂, kLevelsEq_complete hsz₁ hsz₂ hdls₁ hdls₂ (eq_of_heq hlsEq)⟩
    | head _ => simp [kExprNoLitProjHead] at hp₂
    | natLit _ => simp [kExprNoLitProjHead] at hp₂
    | strLit => simp [kExprNoLitProjHead] at hp₂
    | proj => simp [kExprNoLitProjHead] at hp₂
    | _ => cases hxy
  | head _ => simp [kExprNoLitProjHead] at hp₁
  | ind hs₁ hlu₁ hls₁ hdls₁ hps₁ hdp₁ his₁ hdi₁ ihp ihi =>
    simp only [kExprNoLitProjHead, Bool.and_eq_true] at hp₁
    cases h₂ with
    | ind hs₂ hlu₂ hls₂ hdls₂ hps₂ hdp₂ his₂ hdi₂ =>
      injection hxy with _ hsig hη hsEq hlsEq hpsEq hisEq
      cases hsig; cases eq_of_heq hη; cases eq_of_heq hsEq
      simp only [kExprNoLitProjHead, Bool.and_eq_true] at hp₂
      simp only [kExprSemEq, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨⟨⟨sigs_lookup_pos_inj hlu₁ hlu₂, trivial⟩,
        kLevelsEq_complete hls₁ hls₂ hdls₁ hdls₂ (eq_of_heq hlsEq)⟩, ?_⟩, ?_⟩
      · exact kExprArrSemEq_of_get (hps₁.trans hps₂.symm) fun i h1 h2 =>
          ihp ⟨i, by omega⟩ (hdp₂ ⟨i, by omega⟩) (congrFun (eq_of_heq hpsEq) ⟨i, by omega⟩)
            (kExprArrNoLitProjHead_get hp₁.1 i h1) (kExprArrNoLitProjHead_get hp₂.1 i h2)
      · exact kExprArrSemEq_of_get (his₁.trans his₂.symm) fun i h1 h2 =>
          ihi ⟨i, by omega⟩ (hdi₂ ⟨i, by omega⟩) (congrFun (eq_of_heq hisEq) ⟨i, by omega⟩)
            (kExprArrNoLitProjHead_get hp₁.2 i h1) (kExprArrNoLitProjHead_get hp₂.2 i h2)
    | head _ => simp [kExprNoLitProjHead] at hp₂
    | natLit _ => simp [kExprNoLitProjHead] at hp₂
    | strLit => simp [kExprNoLitProjHead] at hp₂
    | proj => simp [kExprNoLitProjHead] at hp₂
    | _ => cases hxy
  | ctor hs₁ hc₁ hlu₁ hls₁ hdls₁ hps₁ hdp₁ hfds₁ hdf₁ hrec₁ hdr₁ ihp ihf ihr =>
    simp only [kExprNoLitProjHead, Bool.and_eq_true] at hp₁
    cases h₂ with
    | ctor hs₂ hc₂ hlu₂ hls₂ hdls₂ hps₂ hdp₂ hfds₂ hdf₂ hrec₂ hdr₂ =>
      injection hxy with _ hsig hη hsEq hcEq hlsEq hpsEq hfdsEq hrecEq
      cases hsig; cases eq_of_heq hη; cases eq_of_heq hsEq; cases eq_of_heq hcEq
      simp only [kExprNoLitProjHead, Bool.and_eq_true] at hp₂
      simp only [kExprSemEq, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨⟨⟨⟨⟨sigs_lookup_pos_inj hlu₁ hlu₂, trivial⟩, trivial⟩,
        kLevelsEq_complete hls₁ hls₂ hdls₁ hdls₂ (eq_of_heq hlsEq)⟩, ?_⟩, ?_⟩, ?_⟩
      · exact kExprArrSemEq_of_get (hps₁.trans hps₂.symm) fun i h1 h2 =>
          ihp ⟨i, by omega⟩ (hdp₂ ⟨i, by omega⟩) (congrFun (eq_of_heq hpsEq) ⟨i, by omega⟩)
            (kExprArrNoLitProjHead_get hp₁.1.1 i h1) (kExprArrNoLitProjHead_get hp₂.1.1 i h2)
      · exact kExprArrSemEq_of_get (hfds₁.trans hfds₂.symm) fun i h1 h2 =>
          ihf ⟨i, by omega⟩ (hdf₂ ⟨i, by omega⟩) (congrFun (eq_of_heq hfdsEq) ⟨i, by omega⟩)
            (kExprArrNoLitProjHead_get hp₁.1.2 i h1) (kExprArrNoLitProjHead_get hp₂.1.2 i h2)
      · exact kExprArrSemEq_of_get (hrec₁.trans hrec₂.symm) fun i h1 h2 =>
          ihr ⟨i, by omega⟩ (hdr₂ ⟨i, by omega⟩) (congrFun (eq_of_heq hrecEq) ⟨i, by omega⟩)
            (kExprArrNoLitProjHead_get hp₁.2 i h1) (kExprArrNoLitProjHead_get hp₂.2 i h2)
    | head _ => simp [kExprNoLitProjHead] at hp₂
    | natLit _ => simp [kExprNoLitProjHead] at hp₂
    | strLit => simp [kExprNoLitProjHead] at hp₂
    | proj => simp [kExprNoLitProjHead] at hp₂
    | _ => cases hxy
  | @recr _ _ _ ι _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlu₁ hsNat₁ hls₁ hdls₁ hl₁ hps₁ hdp₁ hms₁ hdm₁ hmins₁ hdmin₁ his₁ hdi₁ hmaj₁ ihp ihm ihmin ihi ihmaj =>
    simp only [kExprNoLitProjHead, Bool.and_eq_true] at hp₁
    cases h₂ with
    | recr hlu₂ hsNat₂ hls₂ hdls₂ hl₂ hps₂ hdp₂ hms₂ hdm₂ hmins₂ hdmin₂ his₂ hdi₂ hmaj₂ =>
      injection hxy with _ hsig hη hsEq hlsEq hlEq hpsEq hmsEq hminsEq hisEq hmajEq
      cases hsig; cases eq_of_heq hη; cases eq_of_heq hsEq
      simp only [kExprNoLitProjHead, Bool.and_eq_true] at hp₂
      simp only [kExprSemEq, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨sigs_lookup_pos_inj hlu₁ hlu₂, hsNat₁.trans hsNat₂.symm⟩,
        kLevelsEq_complete hls₁ hls₂ hdls₁ hdls₂ (eq_of_heq hlsEq)⟩,
        kLevelEq_complete hl₁ hl₂ hlEq⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
        ihmaj hmaj₂ hmajEq hp₁.2 hp₂.2⟩
      · exact kExprArrSemEq_of_get (hps₁.trans hps₂.symm) fun i h1 h2 =>
          ihp ⟨i, by omega⟩ (hdp₂ ⟨i, by omega⟩) (congrFun (eq_of_heq hpsEq) ⟨i, by omega⟩)
            (kExprArrNoLitProjHead_get hp₁.1.1.1.1 i h1) (kExprArrNoLitProjHead_get hp₂.1.1.1.1 i h2)
      · exact kExprArrSemEq_of_get (hms₁.trans hms₂.symm) fun i h1 h2 => by
          obtain ⟨t, ht⟩ := motiveIdx_surj ι i (by omega)
          subst ht
          exact ihm t (hdm₂ t) (congrFun (eq_of_heq hmsEq) t)
            (kExprArrNoLitProjHead_get hp₁.1.1.1.2 _ h1) (kExprArrNoLitProjHead_get hp₂.1.1.1.2 _ h2)
      · exact kExprArrSemEq_of_get (hmins₁.trans hmins₂.symm) fun i h1 h2 => by
          obtain ⟨t, c, htc⟩ := minorIdx_surj ι i (by omega)
          subst htc
          exact ihmin t c (hdmin₂ t c) (congrFun (congrFun (eq_of_heq hminsEq) t) c)
            (kExprArrNoLitProjHead_get hp₁.1.1.2 _ h1) (kExprArrNoLitProjHead_get hp₂.1.1.2 _ h2)
      · exact kExprArrSemEq_of_get (his₁.trans his₂.symm) fun i h1 h2 =>
          ihi ⟨i, by omega⟩ (hdi₂ ⟨i, by omega⟩) (congrFun (eq_of_heq hisEq) ⟨i, by omega⟩)
            (kExprArrNoLitProjHead_get hp₁.1.2 i h1) (kExprArrNoLitProjHead_get hp₂.1.2 i h2)
    | head _ => simp [kExprNoLitProjHead] at hp₂
    | natLit _ => simp [kExprNoLitProjHead] at hp₂
    | strLit => simp [kExprNoLitProjHead] at hp₂
    | proj => simp [kExprNoLitProjHead] at hp₂
    | _ => cases hxy
  | quot hlu₁ hl₁ hα₁ hr₁ ihα ihr =>
    simp only [kExprNoLitProjHead, Bool.and_eq_true] at hp₁
    cases h₂ with
    | quot hlu₂ hl₂ hα₂ hr₂ =>
      injection hxy with _ hη hlEq hαEq hrEq
      cases hη
      simp only [kExprNoLitProjHead, Bool.and_eq_true] at hp₂
      simp only [kExprSemEq, Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨⟨sigs_lookup_pos_inj hlu₁ hlu₂, kLevelEq_complete hl₁ hl₂ hlEq⟩,
        ihα hα₂ hαEq hp₁.1 hp₂.1⟩, ihr hr₂ hrEq hp₁.2 hp₂.2⟩
    | head _ => simp [kExprNoLitProjHead] at hp₂
    | natLit _ => simp [kExprNoLitProjHead] at hp₂
    | strLit => simp [kExprNoLitProjHead] at hp₂
    | proj => simp [kExprNoLitProjHead] at hp₂
    | _ => cases hxy
  | quotMk hlu₁ hl₁ hα₁ hr₁ ha₁ ihα ihr iha =>
    simp only [kExprNoLitProjHead, Bool.and_eq_true] at hp₁
    cases h₂ with
    | quotMk hlu₂ hl₂ hα₂ hr₂ ha₂ =>
      injection hxy with _ hη hlEq hαEq hrEq haEq
      cases hη
      simp only [kExprNoLitProjHead, Bool.and_eq_true] at hp₂
      simp only [kExprSemEq, Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨⟨⟨sigs_lookup_pos_inj hlu₁ hlu₂, kLevelEq_complete hl₁ hl₂ hlEq⟩,
        ihα hα₂ hαEq hp₁.1.1 hp₂.1.1⟩, ihr hr₂ hrEq hp₁.1.2 hp₂.1.2⟩, iha ha₂ haEq hp₁.2 hp₂.2⟩
    | head _ => simp [kExprNoLitProjHead] at hp₂
    | natLit _ => simp [kExprNoLitProjHead] at hp₂
    | strLit => simp [kExprNoLitProjHead] at hp₂
    | proj => simp [kExprNoLitProjHead] at hp₂
    | _ => cases hxy
  | quotLift hlu₁ hl₁a hl₁b hα₁ hr₁ hβ₁ hf₁ hh₁ ha₁ ihα ihr ihβ ihf ihh iha =>
    simp only [kExprNoLitProjHead, Bool.and_eq_true] at hp₁
    cases h₂ with
    | quotLift hlu₂ hl₂a hl₂b hα₂ hr₂ hβ₂ hf₂ hh₂ ha₂ =>
      injection hxy with _ hη hl1Eq hl2Eq hαEq hrEq hβEq hfEq hhEq haEq
      cases hη
      simp only [kExprNoLitProjHead, Bool.and_eq_true] at hp₂
      simp only [kExprSemEq, Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨sigs_lookup_pos_inj hlu₁ hlu₂, kLevelEq_complete hl₁a hl₂a hl1Eq⟩,
        kLevelEq_complete hl₁b hl₂b hl2Eq⟩,
        ihα hα₂ hαEq hp₁.1.1.1.1.1 hp₂.1.1.1.1.1⟩, ihr hr₂ hrEq hp₁.1.1.1.1.2 hp₂.1.1.1.1.2⟩,
        ihβ hβ₂ hβEq hp₁.1.1.1.2 hp₂.1.1.1.2⟩, ihf hf₂ hfEq hp₁.1.1.2 hp₂.1.1.2⟩,
        ihh hh₂ hhEq hp₁.1.2 hp₂.1.2⟩, iha ha₂ haEq hp₁.2 hp₂.2⟩
    | head _ => simp [kExprNoLitProjHead] at hp₂
    | natLit _ => simp [kExprNoLitProjHead] at hp₂
    | strLit => simp [kExprNoLitProjHead] at hp₂
    | proj => simp [kExprNoLitProjHead] at hp₂
    | _ => cases hxy
  | quotInd hlu₁ hl₁ hα₁ hr₁ hβ₁ hf₁ ha₁ ihα ihr ihβ ihf iha =>
    simp only [kExprNoLitProjHead, Bool.and_eq_true] at hp₁
    cases h₂ with
    | quotInd hlu₂ hl₂ hα₂ hr₂ hβ₂ hf₂ ha₂ =>
      injection hxy with _ hη hlEq hαEq hrEq hβEq hfEq haEq
      cases hη
      simp only [kExprNoLitProjHead, Bool.and_eq_true] at hp₂
      simp only [kExprSemEq, Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨⟨⟨⟨⟨sigs_lookup_pos_inj hlu₁ hlu₂, kLevelEq_complete hl₁ hl₂ hlEq⟩,
        ihα hα₂ hαEq hp₁.1.1.1.1 hp₂.1.1.1.1⟩, ihr hr₂ hrEq hp₁.1.1.1.2 hp₂.1.1.1.2⟩,
        ihβ hβ₂ hβEq hp₁.1.1.2 hp₂.1.1.2⟩, ihf hf₂ hfEq hp₁.1.2 hp₂.1.2⟩, iha ha₂ haEq hp₁.2 hp₂.2⟩
    | head _ => simp [kExprNoLitProjHead] at hp₂
    | natLit _ => simp [kExprNoLitProjHead] at hp₂
    | strLit => simp [kExprNoLitProjHead] at hp₂
    | proj => simp [kExprNoLitProjHead] at hp₂
    | _ => cases hxy
  | natLit _ => simp [kExprNoLitProjHead] at hp₁
  | strLit => simp [kExprNoLitProjHead] at hp₁
  | proj => simp [kExprNoLitProjHead] at hp₁
  | app _ _ ihf iha =>
    simp only [kExprNoLitProjHead, Bool.and_eq_true] at hp₁
    cases h₂ with
    | app hf₂ ha₂ =>
      injection hxy with _ hfEq haEq
      simp only [kExprNoLitProjHead, Bool.and_eq_true] at hp₂
      simp only [kExprSemEq, Bool.and_eq_true]
      exact ⟨ihf hf₂ hfEq hp₁.1 hp₂.1, iha ha₂ haEq hp₁.2 hp₂.2⟩
    | head _ => simp [kExprNoLitProjHead] at hp₂
    | natLit _ => simp [kExprNoLitProjHead] at hp₂
    | strLit => simp [kExprNoLitProjHead] at hp₂
    | proj => simp [kExprNoLitProjHead] at hp₂
    | _ => cases hxy
  | lam _ _ iht ihb =>
    simp only [kExprNoLitProjHead, Bool.and_eq_true] at hp₁
    cases h₂ with
    | lam ht₂ hb₂ =>
      injection hxy with _ htEq hbEq
      simp only [kExprNoLitProjHead, Bool.and_eq_true] at hp₂
      simp only [kExprSemEq, Bool.and_eq_true]
      exact ⟨iht ht₂ htEq hp₁.1 hp₂.1, ihb hb₂ hbEq hp₁.2 hp₂.2⟩
    | head _ => simp [kExprNoLitProjHead] at hp₂
    | natLit _ => simp [kExprNoLitProjHead] at hp₂
    | strLit => simp [kExprNoLitProjHead] at hp₂
    | proj => simp [kExprNoLitProjHead] at hp₂
    | _ => cases hxy
  | forallE _ _ iht ihb =>
    simp only [kExprNoLitProjHead, Bool.and_eq_true] at hp₁
    cases h₂ with
    | forallE ht₂ hb₂ =>
      injection hxy with _ htEq hbEq
      simp only [kExprNoLitProjHead, Bool.and_eq_true] at hp₂
      simp only [kExprSemEq, Bool.and_eq_true]
      exact ⟨iht ht₂ htEq hp₁.1 hp₂.1, ihb hb₂ hbEq hp₁.2 hp₂.2⟩
    | head _ => simp [kExprNoLitProjHead] at hp₂
    | natLit _ => simp [kExprNoLitProjHead] at hp₂
    | strLit => simp [kExprNoLitProjHead] at hp₂
    | proj => simp [kExprNoLitProjHead] at hp₂
    | _ => cases hxy
  | letE _ _ _ iht ihv ihb =>
    simp only [kExprNoLitProjHead, Bool.and_eq_true] at hp₁
    cases h₂ with
    | letE ht₂ hv₂ hb₂ =>
      injection hxy with _ htEq hvEq hbEq
      simp only [kExprNoLitProjHead, Bool.and_eq_true] at hp₂
      simp only [kExprSemEq, Bool.and_eq_true]
      exact ⟨⟨iht ht₂ htEq hp₁.1.1 hp₂.1.1, ihv hv₂ hvEq hp₁.1.2 hp₂.1.2⟩, ihb hb₂ hbEq hp₁.2 hp₂.2⟩
    | head _ => simp [kExprNoLitProjHead] at hp₂
    | natLit _ => simp [kExprNoLitProjHead] at hp₂
    | strLit => simp [kExprNoLitProjHead] at hp₂
    | proj => simp [kExprNoLitProjHead] at hp₂
    | _ => cases hxy

private theorem kPosStateSemEq_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {st₁ st₂ : PosState} {st₁' st₂' : NestedState E₀ I}
    (h₁ : PosState.Denotes E₀ I st₁ st₁') (h₂ : PosState.Denotes E₀ I st₂ st₂')
    (heq : kPosStateSemEq ι.nlevels st₁ st₂ = true) : st₁' = st₂' := by
  unfold kPosStateSemEq at heq
  simp only [Bool.and_eq_true, beq_iff_eq] at heq
  obtain ⟨⟨⟨hcPos, hsort⟩, hlsEq⟩, hpsEq⟩ := heq
  cases st₁' with | mk sig₁ head₁ sort₁ levels₁ params₁ =>
  cases st₂' with | mk sig₂ head₂ sort₂ levels₂ params₂ =>
  have hlu1 := h₁.lookup; rw [hcPos] at hlu1
  have hpair := Option.some.inj (hlu1.symm.trans h₂.lookup)
  obtain ⟨hsig, hhead⟩ := Sigma.mk.inj hpair
  cases hsig; have hhead' := eq_of_heq hhead; subst hhead'
  have hsort' : sort₁ = sort₂ := Fin.ext (h₁.sortEq.symm.trans (hsort.trans h₂.sortEq))
  subst hsort'
  have hlv : levels₁ = levels₂ := by
    let rs₁ : Fin sig₁.nlevels → RawLevel ι.nlevels := fun j => (h₁.levels j).choose
    let rs₂ : Fin sig₁.nlevels → RawLevel ι.nlevels := fun j => (h₂.levels j).choose
    have hEq := kLevelsEq_sound hlsEq h₁.levelsSize h₂.levelsSize
      (fun j => (h₁.levels j).choose_spec.1) (fun j => (h₂.levels j).choose_spec.1)
    funext j
    have h1j := (h₁.levels j).choose_spec.2
    have h2j := (h₂.levels j).choose_spec.2
    dsimp only at h1j h2j
    rw [← h1j, ← h2j]
    exact congrFun hEq j
  have hps : params₁ = params₂ := funext fun q =>
    kExprSemEq_sound (h₁.params q) (h₂.params q) (kExprArrSemEq_get hpsEq q.val _ _)
  subst hlv; subst hps; rfl

private theorem findPosStateIdx_some {ℓ : Nat} {useSemEq : Bool} {S : List PosState}
    {st : PosState} {k : Nat}
    (h : findPosStateIdx ℓ useSemEq S st = some k) :
    ∃ hk : k < S.length, posStateEq ℓ useSemEq (S[k]'hk) st = true := by
  unfold findPosStateIdx at h
  obtain ⟨hk, hmatch, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  exact ⟨hk, hmatch⟩

theorem PosState.Denotes.substParams₃ {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {st : PosState} {st' : NestedState E₀ I} (hst : PosState.Denotes E₀ I st st')
    {k₁ k₂ k₃ : Nat} {e : KExpr} {e₀ : Expr ζ₀ st'.sig.nlevels (st'.sig.nparams + k₁ + k₂ + k₃)}
    (he : KExpr.Denotes E₀ st'.sig.nlevels (st'.sig.nparams + k₁ + k₂ + k₃) e e₀) :
    KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + k₁ + k₂ + k₃)
      (e.instSubst st.levels
        (st.params.map (·.lift 0 (k₁ + k₂ + k₃)) ++
          Array.ofFn (fun q : Fin (k₁ + k₂ + k₃) => KExpr.bvar (k₁ + k₂ + k₃ - 1 - q.val))) 0)
      (st'.substParams₃ e₀) := by
  let rls : Fin st'.sig.nlevels → RawLevel ι.nlevels := fun j => (hst.levels j).choose
  have hrls : ∀ j, FLevel.Denotes (st.levels[j.val]'(hst.levelsSize.symm ▸ j.isLt)) (rls j) :=
    fun j => (hst.levels j).choose_spec.1
  have hrlsEq : (fun j => (⟦rls j⟧ : Level ι.nlevels)) = st'.levels :=
    funext fun j => (hst.levels j).choose_spec.2
  let sc := k₁ + k₂ + k₃
  let sub := st.params.map (·.lift 0 sc) ++ Array.ofFn (fun q : Fin sc => KExpr.bvar (sc - 1 - q.val))
  have hsubSz : sub.size = st'.sig.nparams + k₁ + k₂ + k₃ := by simp [sub, sc, hst.paramsSize]; omega
  have hsubDen : ∀ i : Fin (st'.sig.nparams + k₁ + k₂ + k₃),
      KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + k₁ + k₂ + k₃)
        (sub[i.val]'(hsubSz.symm ▸ i.isLt))
        (Subst.liftN (Subst.liftN (Subst.liftN st'.params k₁) k₂) k₃ i) := by
    intro i
    cases i using Fin.addCases with
    | left u₁ =>
      cases u₁ using Fin.addCases with
      | left u₀ =>
        cases u₀ using Fin.addCases with
        | left p =>
          have hget : sub[(((p.castAdd k₁).castAdd k₂).castAdd k₃).val]'(hsubSz.symm ▸ (((p.castAdd k₁).castAdd k₂).castAdd k₃).isLt) =
              (st.params[p.val]'(hst.paramsSize.symm ▸ p.isLt)).lift 0 sc := by
            simp [sub, hst.paramsSize, p.isLt]
          rw [hget, subst_liftN_left, subst_liftN_left, subst_liftN_left, expr_wkN_wkN, expr_wkN_wkN]
          have hden := kexpr_denotes_cast (show ι.nparams + sc = ι.nparams + k₁ + k₂ + k₃ by omega)
            (KExpr.lift0_denotes (d := sc) (hst.params p))
          have hEq : ∀ (m₁ m₂ : Nat) (hm : m₁ = m₂) (b₁ b₂ : Nat)
              (h1 : ι.nparams + m₁ = b₁) (h2 : b₁ = b₂) (h3 : ι.nparams + m₂ = b₂),
              cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) h2)
                (cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) h1) ((st'.params p).wkN m₁)) =
              cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) h3) ((st'.params p).wkN m₂) := by
            intro m₁ m₂ hm b₁ b₂ h1 h2 h3; subst hm; subst h1; subst h2; rfl
          rw [hEq (k₁ + (k₂ + k₃)) sc (by simp [sc, Nat.add_assoc]) _ _ (by omega) (by omega) (by omega)]
          exact hden
        | right q₁ =>
          have hget : sub[(((Fin.natAdd st'.sig.nparams q₁).castAdd k₂).castAdd k₃).val]'(hsubSz.symm ▸ (((Fin.natAdd st'.sig.nparams q₁).castAdd k₂).castAdd k₃).isLt) =
              .bvar (sc - 1 - q₁.val) := by
            simp [sub, hst.paramsSize, sc]
          rw [hget, subst_liftN_left, subst_liftN_left, subst_liftN_right, expr_wkN_var, expr_wkN_var]
          have hb := KExpr.Denotes.bvar (E := E₀.snoc (.inductive I)) (ℓ := ι.nlevels) (k := ι.nparams + k₁ + k₂ + k₃)
            (idx := sc - 1 - q₁.val) (by omega)
          have hidx : (⟨ι.nparams + k₁ + k₂ + k₃ - 1 - (sc - 1 - q₁.val), by omega⟩ : Var (ι.nparams + k₁ + k₂ + k₃)) =
              ((Fin.natAdd ι.nparams q₁).castAdd k₂).castAdd k₃ := by ext; simp [sc]; omega
          simpa [hidx] using hb
      | right q₂ =>
        have hget : sub[((Fin.natAdd (st'.sig.nparams + k₁) q₂).castAdd k₃).val]'(hsubSz.symm ▸ ((Fin.natAdd (st'.sig.nparams + k₁) q₂).castAdd k₃).isLt) =
            .bvar (sc - 1 - (k₁ + q₂.val)) := by
          simp only [sub, Fin.val_castAdd, Fin.val_natAdd]
          rw [Array.getElem_append_right (by simp [hst.paramsSize]; omega)]
          simp [hst.paramsSize, sc]; omega
        rw [hget, subst_liftN_left, subst_liftN_right, expr_wkN_var]
        have hb := KExpr.Denotes.bvar (E := E₀.snoc (.inductive I)) (ℓ := ι.nlevels) (k := ι.nparams + k₁ + k₂ + k₃)
          (idx := sc - 1 - (k₁ + q₂.val)) (by omega)
        have hidx : (⟨ι.nparams + k₁ + k₂ + k₃ - 1 - (sc - 1 - (k₁ + q₂.val)), by omega⟩ : Var (ι.nparams + k₁ + k₂ + k₃)) =
            (Fin.natAdd (ι.nparams + k₁) q₂).castAdd k₃ := by ext; simp [sc]; omega
        rwa [hidx] at hb
    | right q₃ =>
      have hget : sub[(Fin.natAdd (st'.sig.nparams + k₁ + k₂) q₃).val]'(hsubSz.symm ▸ (Fin.natAdd (st'.sig.nparams + k₁ + k₂) q₃).isLt) =
          .bvar (sc - 1 - (k₁ + k₂ + q₃.val)) := by
        simp only [sub, Fin.val_natAdd]
        rw [Array.getElem_append_right (by simp [hst.paramsSize]; omega)]
        simp [hst.paramsSize, sc]; omega
      rw [hget, subst_liftN_right]
      have hb := KExpr.Denotes.bvar (E := E₀.snoc (.inductive I)) (ℓ := ι.nlevels) (k := ι.nparams + k₁ + k₂ + k₃)
        (idx := sc - 1 - (k₁ + k₂ + q₃.val)) (by omega)
      have hidx : (⟨ι.nparams + k₁ + k₂ + k₃ - 1 - (sc - 1 - (k₁ + k₂ + q₃.val)), by omega⟩ : Var (ι.nparams + k₁ + k₂ + k₃)) =
          Fin.natAdd (ι.nparams + k₁ + k₂) q₃ := by ext; simp [sc]; omega
      rwa [hidx] at hb
  have h := KExpr.instSubst0_denotes hst.levelsSize hrls hsubSz hsubDen (he.map (.step .refl))
  rw [hrlsEq] at h
  unfold NestedState.substParams₃
  exact h

private theorem rawLevel_inst_mk {ℓ₁ ℓ₂ : Nat} (rl : RawLevel ℓ₁) (rls : Param ℓ₁ → RawLevel ℓ₂) :
    (⟦rl{rls}⟧ : Level ℓ₂) = (⟦rl⟧ : Level ℓ₁){fun j : Param ℓ₁ => (⟦rls j⟧ : Level ℓ₂)} := by
  induction rl with
  | zero => rfl
  | succ l ih => exact congrArg Level.succ ih
  | max l₁ l₂ ih₁ ih₂ => exact congrArg₂ Level.max ih₁ ih₂
  | imax l₁ l₂ ih₁ ih₂ => exact congrArg₂ Level.imax ih₁ ih₂
  | param i => rfl

private theorem KExpr.lift_wkInsertCastRen {ζ : Sigs} {E : Env ζ} {ℓ base nF d₁ d₂ : Nat}
    (hbase : base ≤ nF) (hd : d₁ = d₂) {e : KExpr} {e' : Expr ζ ℓ (base + d₁)}
    (he : KExpr.Denotes E ℓ (base + d₁) e e') :
    KExpr.Denotes E ℓ (nF + d₂) (e.lift d₁ (nF - base))
      (e'.rename (wkInsertCastRen hbase hd)) := by
  subst hd
  have h1 := KExpr.lift_denotes (k := base) (c := d₁) (d := nF - base) he
  have hcast : base + (nF - base) + d₁ = nF + d₁ := by omega
  have h2 := kexpr_denotes_cast hcast h1
  have hr : cast (congrArg (Expr ζ ℓ) hcast) (e'.rename (Ren.liftN (Ren.wkN (nF - base)) d₁)) =
      e'.rename (wkInsertCastRen hbase rfl) := by
    have hgen : ∀ (m : Nat) (hm : m = nF) (e : Expr ζ ℓ (base + d₁))
        (ρ₁ : Ren (base + d₁) (m + d₁)) (ρ₂ : Ren (base + d₁) (nF + d₁)),
        (∀ v, (ρ₁ v).val = (ρ₂ v).val) →
        cast (congrArg (Expr ζ ℓ) (by rw [hm])) (e.rename ρ₁) = e.rename ρ₂ := by
      intro m hm e ρ₁ ρ₂ hρ
      subst hm
      have hEq : ρ₁ = ρ₂ := funext fun v => Fin.ext (hρ v)
      rw [hEq]; rfl
    refine hgen (base + (nF - base)) (by omega) e' _ _ fun v => ?_
    have hwk : ∀ c (v : Var (base + c)), (Ren.liftN (Ren.wkN (nF - base)) c v).val =
        if v.val < base then v.val else v.val + (nF - base) := by
      intro c
      induction c with
      | zero =>
        intro v
        have hlt : v.val < base := v.isLt
        simp [Ren.liftN, Ren.wkN, hlt]
      | succ c ih =>
        intro v
        cases v using Fin.lastCases with
        | last =>
          have hnot : ¬ (base + c < base) := by omega
          simp [Ren.liftN, Ren.lift, hnot, Fin.last]; omega
        | cast v' =>
          change (Ren.lift (Ren.liftN (Ren.wkN (nF - base)) c) v'.castSucc).val = _
          rw [Ren.lift_castSucc, Fin.val_castSucc, ih v']
          split <;> simp [*]
    have hwk2 : ∀ c (v : Var (base + c)), (wkInsertCastRen hbase (d₁ := c) (d₂ := c) rfl v).val =
        if v.val < base then v.val else v.val + (nF - base) := by
      intro c
      induction c with
      | zero =>
        intro v
        have hlt : v.val < base := v.isLt
        simp [wkInsertCastRen, Ren.liftN, hlt]
      | succ c ih =>
        intro v
        cases v using Fin.lastCases with
        | last =>
          have hnot : ¬ (base + c < base) := by omega
          simp [wkInsertCastRen, Ren.liftN, Ren.lift, hnot, Fin.last]; omega
        | cast v' =>
          have hih := ih v'
          unfold wkInsertCastRen at hih ⊢
          simp only [Fin.val_cast] at hih ⊢
          change (Ren.lift (Ren.liftN (Fin.castLE hbase) c) v'.castSucc).val = _
          rw [Ren.lift_castSucc, Fin.val_castSucc, hih]
          split <;> simp [*]
    rw [hwk d₁ v, hwk2 d₁ v]
  rwa [hr] at h2

private theorem ctx_proj_renameN {ζ : Sigs} {ℓ m n k : Nat} (ρ : Ren m n)
    (Δ : Ctx ζ ℓ m (m + k)) (j : Fin k) :
    (Ctx.renameN ρ Δ).proj j = (Δ.proj j).rename (ρ.liftN j.val) := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    cases Δ with
    | snoc Δ t =>
      cases j using Fin.lastCases with
      | last =>
        simp only [Ctx.renameN, Ctx.proj_eq_entry, Fin.val_last]
        rw [Ctx.entry_snoc_self, Ctx.entry_snoc_self]
      | cast j' =>
        simp only [Ctx.renameN, Ctx.proj_eq_entry, Fin.val_castSucc]
        have hlt1 : n + j'.val < n + k := by omega
        have hlt2 : m + j'.val < m + k := by omega
        rw [Ctx.entry_snoc_of_lt _ _ _ _ hlt1, Ctx.entry_snoc_of_lt _ _ _ _ hlt2]
        rw [← Ctx.proj_eq_entry j' (Ctx.renameN ρ Δ), ← Ctx.proj_eq_entry j' Δ]
        exact ih Δ j'

private theorem KTele.Denotes.renameN_castEnd {ζ : Sigs} {E : Env ζ} {ℓ base nF d₁ d₂ : Nat}
    (hbase : base ≤ nF) (hd : d₁ = d₂) {tele : Array KExpr}
    {Δ : Ctx ζ ℓ base (base + d₁)}
    (hΔ : KTele.Denotes E ℓ base (base + d₁) tele Δ) :
    KTele.Denotes E ℓ nF (nF + d₂)
      (Array.ofFn fun j : Fin tele.size => tele[j].lift j.val (nF - base))
      ((Ctx.renameN (Fin.castLE hbase) Δ).castEnd (by omega)) := by
  subst hd
  have hsz : tele.size = d₁ := by have := hΔ.size; omega
  refine ⟨by simp [hsz], fun j hj => ?_⟩
  have hjLt : j < d₁ := by omega
  have hget : (Array.ofFn fun j : Fin tele.size => tele[j].lift j.val (nF - base))[j]'(by simp [hsz]; omega) =
      (tele[j]'(hsz.symm ▸ hjLt)).lift j (nF - base) := by simp
  rw [hget]
  have hent := hΔ.entries j (by omega)
  rw [← Ctx.proj_eq_entry ⟨j, hjLt⟩ Δ] at hent
  have hl := KExpr.lift_wkInsertCastRen hbase (d₁ := j) (d₂ := j) rfl hent
  have hproj : Ctx.entry ((Ctx.renameN (Fin.castLE hbase) Δ).castEnd rfl) (Nat.le_add_right nF j) (by omega) =
      (Δ.proj ⟨j, hjLt⟩).rename (wkInsertCastRen hbase rfl) := by
    change Ctx.entry (Ctx.renameN (Fin.castLE hbase) Δ) (Nat.le_add_right nF j) (by omega) = _
    rw [← Ctx.proj_eq_entry ⟨j, hjLt⟩ _, ctx_proj_renameN]
    rfl
  rw [hproj]; exact hl

private theorem allFieldTele_here_eq_fieldTele {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    {I : Inductive ζ₀ ι} (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) :
    let st := NestedState.ofAux (E₀ := E₀) I a
    let aux := I.auxSorts a
    let c' := c.cast aux.nctors_eq.symm
    let E' := E₀.snoc (.inductive I)
    let I_a := (E'.get (.there st.head)).block
    I.params.map (.step (sig := .inductive ι) .refl) ++
      E'.allFieldTele .here Level.param .var (.inr a) c =
    (I.params.map (.step (sig := .inductive ι) .refl) ++
      (I_a.ctors st.sort c').fieldTele I_a (.there st.head) st.levels st.params).castEnd
      (by rcases aux.ctorArity_eq c with ⟨h1, h2⟩
          dsimp only [st, NestedState.ofAux, aux, c', IndSig.allCtorNfields, IndSig.allCtorNrecFields] at h1 h2 ⊢; omega) := by
  intro st aux c' E' I_a
  have hAr := aux.ctorArity_eq c
  dsimp only [Env.allFieldTele, st, NestedState.ofAux, aux, c', E', I_a] at hAr ⊢
  have hgen : ∀ (n₁ n₂ m₁ m₂ : Nat) (h1 : n₁ = m₁) (h2 : n₂ = m₂)
      (Δ₁ Δ₂ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams (ι.nparams + n₁ + n₂)),
      Δ₁ = Δ₂ →
      I.params.map (.step (sig := .inductive ι) .refl) ++
        Δ₁.castEnd (by omega : ι.nparams + n₁ + n₂ = ι.nparams + m₁ + m₂) =
      (I.params.map (.step (sig := .inductive ι) .refl) ++ Δ₂).castEnd (by omega) := by
    intro n₁ n₂ m₁ m₂ h1 h2 Δ₁ Δ₂ hΔ; subst h1; subst h2; subst hΔ; rfl
  refine hgen _ _ _ _ hAr.1 hAr.2 _ _ ?_
  change (I_a.ctors st.sort c').fieldTele I_a (.there st.head)
      ((I.map (.step (sig := .inductive ι) .refl)).auxLevels a Level.param)
      ((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a Level.param .var) =
    (I_a.ctors st.sort c').fieldTele I_a (.there st.head) st.levels st.params
  congr 1
  · funext j; exact Level.inst_id _
  · funext q
    exact (Expr.subst_id _).trans ((Expr.instL_param _).trans (Expr.instSelf_liftSelf_step _))

/-! ### Part 6: Context prefix helpers for `ctorOrdCtx` -/

private theorem ctorOrdCtx_zero {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (st' : NestedState E₀ I) (c : Fin (st'.sig.nctors st'.sort)) :
    st'.ctorOrdCtx c 0 (Nat.zero_le _) = I.params.map (.step .refl) := rfl

private theorem ctorOrdCtx_snoc {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (st' : NestedState E₀ I) (c : Fin (st'.sig.nctors st'.sort))
    (f : Nat) (hf : f < (st'.sig.ctors st'.sort c).nfields) :
    st'.ctorOrdCtx c (f + 1) hf =
      (st'.ctorOrdCtx c f (Nat.le_of_lt hf)).snoc
        (st'.substParams (((E₀.get st'.head).block.ctors st'.sort c).ordinary ⟨f, hf⟩).type) := rfl

private theorem ctx_pi_cons {ζ : Sigs} {ℓ a b : Nat}
    (dom : Expr ζ ℓ a) (Δ : Ctx ζ ℓ (a + 1) b) (body : Expr ζ ℓ b) :
    Ctx.pi body (((Ctx.nil.snoc dom) ++ Δ)) = .forallE dom (Ctx.pi body Δ) := by
  induction Δ with
  | nil => rfl
  | snoc Δ t ih => exact ih (.forallE t body)

private theorem ctx_append_snoc_assoc {ζ : Sigs} {ℓ a b c : Nat}
    (Γ : Ctx ζ ℓ a b) (dom : Expr ζ ℓ b) (Δ : Ctx ζ ℓ (b + 1) c) :
    (Γ.snoc dom) ++ Δ = Γ ++ ((Ctx.nil.snoc dom) ++ Δ) := by
  induction Δ with
  | nil => rfl
  | snoc Δ t ih => exact congrArg (·.snoc t) ih

private theorem teleWFNoRec_cons {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {a b : Nat} {P : Level ι.nlevels → Prop}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 a}
    {dom : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels a}
    {Δ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels (a + 1) b}
    (hdom : ∃ u, P u ∧ DefeqNoRec E₀ I Γ dom dom (.sort u))
    (hΔ : TeleWFNoRec E₀ I P (Γ.snoc dom) Δ) :
    TeleWFNoRec E₀ I P Γ ((Ctx.nil.snoc dom) ++ Δ) := by
  induction hΔ with
  | nil => exact .snoc .nil hdom
  | @snoc b' Δ' A _ ht ih =>
    obtain ⟨u, hu, hdef⟩ := ht
    refine .snoc ih ⟨u, hu, ?_⟩
    have hEq := ctx_append_snoc_assoc Γ dom Δ'
    change DefeqNoRec E₀ I (Γ ++ ((Ctx.nil.snoc dom) ++ Δ')) A A (.sort u)
    rw [← hEq]
    exact hdef

private theorem ctx_proj_cons_zero {ζ : Sigs} {ℓ a k : Nat}
    (dom : Expr ζ ℓ a) (Δ : Ctx ζ ℓ (a + 1) (a + (k + 1))) :
    ((Ctx.nil.snoc dom) ++ Δ).proj ⟨0, Nat.zero_lt_succ k⟩ = dom := by
  have h1 : ∀ {m : Nat} (Δ' : Ctx ζ ℓ (a + 1) m) (hm : a < m),
      ((Ctx.nil.snoc dom) ++ Δ').entry (by omega) hm = dom := by
    intro m Δ'
    induction Δ' with
    | nil => intro _; exact Ctx.entry_snoc_self Ctx.nil dom le_rfl (Nat.lt_succ_self a)
    | @snoc b' Δ' t ih =>
      intro hm
      have hlt : a < b' := by have := Δ'.le; omega
      change (((Ctx.nil.snoc dom) ++ Δ').snoc t).entry (by omega) hm = dom
      rw [Ctx.entry_snoc_of_lt _ _ _ _ hlt]
      exact ih hlt
  rw [Ctx.proj_eq_entry]
  exact h1 Δ (by omega)

private theorem ctx_entry_snoc_eq {ζ : Sigs} {ℓ a b' m : Nat} (Δ' : Ctx ζ ℓ a b') (t : Expr ζ ℓ b')
    (hb : a ≤ m) (hmb : m = b') (hp : m < b' + 1) :
    Ctx.entry (Δ'.snoc t) hb hp = cast (congrArg (Expr ζ ℓ) hmb.symm) t := by
  subst hmb; exact Ctx.entry_snoc_self Δ' t hb hp

private theorem ctx_proj_cons_succ {ζ : Sigs} {ℓ a k : Nat}
    (dom : Expr ζ ℓ a) (Δ : Ctx ζ ℓ (a + 1) (a + (k + 1))) (j : Fin k) :
    ((Ctx.nil.snoc dom) ++ Δ).proj ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ =
      cast (congrArg (Expr ζ ℓ) (show a + 1 + j.val = a + (j.val + 1) by omega))
        ((cast (congrArg (Ctx ζ ℓ (a + 1)) (show a + (k + 1) = a + 1 + k by omega)) Δ : Ctx ζ ℓ (a + 1) (a + 1 + k)).proj j) := by
  have h1 : ∀ {m : Nat} (Δ' : Ctx ζ ℓ (a + 1) m) (hjm : a + 1 + j.val < m),
      ((Ctx.nil.snoc dom) ++ Δ').entry (by omega) (by omega) =
        cast (congrArg (Expr ζ ℓ) (show a + 1 + j.val = a + (j.val + 1) by omega)) (Δ'.entry (by omega) hjm) := by
    intro m Δ'
    induction Δ' with
    | nil => intro hjm; omega
    | @snoc b' Δ' t ih =>
      intro hjm
      by_cases hlast : a + 1 + j.val = b'
      · have h2 : a + (j.val + 1) = b' := by omega
        subst h2
        change (((Ctx.nil.snoc dom) ++ Δ').snoc t).entry _ _ = _
        rw [Ctx.entry_snoc_self, ctx_entry_snoc_eq Δ' t (by omega) (by omega) hjm, cast_cast, cast_eq]
      · have hlt1 : a + (j.val + 1) < b' := by omega
        have hlt2 : a + 1 + j.val < b' := by omega
        change (((Ctx.nil.snoc dom) ++ Δ').snoc t).entry _ _ = _
        rw [Ctx.entry_snoc_of_lt _ _ _ _ hlt1, Ctx.entry_snoc_of_lt _ _ _ _ hlt2]
        exact ih hlt2
  rw [Ctx.proj_eq_entry, Ctx.proj_eq_entry]
  have hcast : ∀ {m : Nat} (hm : m = a + 1 + k) (Δ' : Ctx ζ ℓ (a + 1) m) (hjm : a + 1 + j.val < m),
      (cast (congrArg (Ctx ζ ℓ (a + 1)) hm) Δ' : Ctx ζ ℓ (a + 1) (a + 1 + k)).entry (by omega) (by omega) =
      Δ'.entry (by omega) hjm := by
    intro m hm Δ' hjm; subst hm; rfl
  have hjm : a + 1 + j.val < a + (k + 1) := by have := j.isLt; omega
  rw [hcast (by omega) Δ hjm]
  exact h1 Δ hjm

/-! ### Part 7: Soundness of `checkPosFieldType`, `checkPosOrdFields`, `checkPosStateIn`, and `checkNestedConsistency` -/

private theorem nestedState_paramsSubstEq {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {st' : NestedState E₀ I}
    (hparamsDefeq : ∀ q : Fin st'.sig.nparams,
      DefeqNoRec E₀ I (I.params.map (.step .refl)) (st'.params q) (st'.params q)
        (((E₀.snoc (.inductive I)).get (.there st'.head)).block.paramType st'.levels st'.params q)) :
    SubstEqR (E₀.snoc (.inductive I)) .noRec
      (((E₀.get st'.head).block.params.map (.step .refl)){st'.levels})
      (I.params.map (.step .refl)) st'.params st'.params := by
  intro q
  have h := hparamsDefeq q
  have hblk : ((E₀.snoc (.inductive I)).get (.there st'.head)).block =
      (E₀.get st'.head).block.map (.step .refl) :=
    Entry.block_map (E₀.get st'.head) (.step .refl)
  rw [hblk, ← Inductive.paramType_eq_get_subst, Ctx.get_instL] at h
  exact h

private theorem nestedState_liftN_substEq {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {st' : NestedState E₀ I}
    (hσ : SubstEqR (E₀.snoc (.inductive I)) .noRec
      (((E₀.get st'.head).block.params.map (.step (sig := .inductive ι) .refl)){st'.levels})
      (I.params.map (.step (sig := .inductive ι) .refl)) st'.params st'.params)
    {k : Nat} (Δ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels st'.sig.nparams (st'.sig.nparams + k))
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec
      ((I.params.map (.step (sig := .inductive ι) .refl)) ++ Ctx.substN st'.params k Δ)) :
    SubstEqR (E₀.snoc (.inductive I)) .noRec
      ((((E₀.get st'.head).block.params.map (.step (sig := .inductive ι) .refl)){st'.levels}) ++ Δ)
      ((I.params.map (.step (sig := .inductive ι) .refl)) ++ Ctx.substN st'.params k Δ)
      (Subst.liftN st'.params k) (Subst.liftN st'.params k) := by
  induction Δ using Tele.addInduction with
  | nil => simpa [Ctx.substN, Subst.liftN] using hσ
  | snoc k Δ' t ih =>
    simp only [Ctx.substN] at hΓ ⊢
    have hvar := hΓ.var (Fin.last _)
    cases hΓ with | snoc hΓ' _ =>
    have hprev := ih hΓ'
    intro v
    cases v using Fin.lastCases with
    | last =>
      simpa [Subst.liftN, Subst.lift, Ctx.get_last] using hvar
    | cast v =>
      simpa [Subst.liftN, Subst.lift] using (hprev v).wk (t.subst (Subst.liftN st'.params k))

private theorem nestedState_ord_self_defeq {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (hE₀ : EnvWF E₀) {st' : NestedState E₀ I}
    (hparamsDefeq : ∀ q : Fin st'.sig.nparams,
      DefeqNoRec E₀ I (I.params.map (.step .refl)) (st'.params q) (st'.params q)
        (((E₀.snoc (.inductive I)).get (.there st'.head)).block.paramType st'.levels st'.params q))
    (c : Fin (st'.sig.nctors st'.sort)) {f : Fin (st'.sig.ctors st'.sort c).nfields}
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec (st'.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt))) :
    ∃ u : Level ι.nlevels,
      DefeqNoRec E₀ I (st'.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt))
        (st'.substParams (((E₀.get st'.head).block.ctors st'.sort c).ordinary f).type)
        (st'.substParams (((E₀.get st'.head).block.ctors st'.sort c).ordinary f).type)
        (.sort u) := by
  obtain ⟨ζ_a, E_a, I_a, pre_a, hpre_a, _, hBa, -, -⟩ := hE₀.inductiveWF st'.head
  have hblk : (E₀.get st'.head).block = (I_a.map (.step .refl)).map pre_a.sigs := by
    have h1 := congrArg Entry.block (Env.get_map pre_a (Head.here (sig := .inductive st'.sig)))
    rw [← hpre_a, Entry.block_map] at h1
    exact h1
  obtain ⟨u, hfld⟩ := ((hBa.ctors st'.sort c).ordinary f).type
  have hfld0 : E₀[(E₀.get st'.head).block.params ++
      ((E₀.get st'.head).block.ctors st'.sort c).ordinaryTeleAux f.val (Nat.le_of_lt f.isLt)] ⊢
      (((E₀.get st'.head).block.ctors st'.sort c).ordinary f).type : .sort u := by
    rw [hblk]
    have hm := Defeq.map pre_a (Defeq.map (E₂ := E_a.snoc (.inductive I_a)) (.step .refl) hfld)
    rw [Ctx.map_append, Ctx.map_append] at hm
    have hsigs : (Env.Prefix.step (E₁ := E_a) (entry := .inductive I_a) .refl).sigs =
        Sigs.Prefix.step (sig := .inductive st'.sig) .refl := rfl
    rw [hsigs] at hm
    simpa [Inductive.map, Ctor.map, Field.map, Ctor.ordinaryTeleAux_map] using hm
  have hnoRec : DefeqNoRec E₀ I
      (((E₀.get st'.head).block.params ++
        ((E₀.get st'.head).block.ctors st'.sort c).ordinaryTeleAux f.val (Nat.le_of_lt f.isLt)).map (.step .refl))
      ((((E₀.get st'.head).block.ctors st'.sort c).ordinary f).type.map (.step .refl))
      ((((E₀.get st'.head).block.ctors st'.sort c).ordinary f).type.map (.step .refl))
      (.sort u) :=
    DefeqR.map (E₂ := E₀.snoc (.inductive I)) (K₂ := .noRec) (.step .refl) (fun _ _ _ => trivial) hfld0
  have hinst := hnoRec.instLevel st'.levels
  rw [Ctx.map_append, Ctx.instL_append] at hinst
  have hsub := nestedState_liftN_substEq (nestedState_paramsSubstEq hparamsDefeq)
    ((((E₀.get st'.head).block.ctors st'.sort c).ordinaryTeleAux f.val (Nat.le_of_lt f.isLt)).map (.step .refl)){st'.levels}
    hΓ
  exact ⟨u{st'.levels}, hinst.substitution hsub⟩

private theorem kExprSemEq_lift {ℓ : Nat} (e₁ e₂ : KExpr) (c d : Nat)
    (h : kExprSemEq ℓ e₁ e₂ = true) : kExprSemEq ℓ (e₁.lift c d) (e₂.lift c d) = true := by
  have harr : ∀ (xs ys : Array KExpr) (c d : Nat),
      (∀ (i : Nat) (h1 : i < xs.size) (h2 : i < ys.size),
        kExprSemEq ℓ (xs[i].lift c d) (ys[i].lift c d) = true) →
      xs.size = ys.size →
      kExprArrSemEq ℓ (xs.attach.map fun ⟨e, _⟩ => e.lift c d)
        (ys.attach.map fun ⟨e, _⟩ => e.lift c d) = true := by
    intro xs ys c d h hsz
    refine kExprArrSemEq_of_get (by simp [hsz]) fun i h1 h2 => ?_
    simp only [Array.size_map, Array.size_attach] at h1 h2
    simp only [Array.getElem_map, Array.getElem_attach]
    exact h i h1 h2
  match e₁ with
  | .bvar i₁ =>
    cases e₂ with
    | bvar i₂ =>
      simp only [kExprSemEq, beq_iff_eq] at h
      subst h; simp [KExpr.lift, kExprSemEq]
    | _ => cases h
  | .sort l₁ =>
    cases e₂ with
    | sort l₂ =>
      simp only [kExprSemEq] at h
      simp [KExpr.lift, kExprSemEq, h]
    | _ => cases h
  | .const p₁ ls₁ =>
    cases e₂ with
    | const p₂ ls₂ =>
      simp only [kExprSemEq, Bool.and_eq_true, beq_iff_eq] at h
      simp [KExpr.lift, kExprSemEq, h.1, h.2]
    | _ => cases h
  | .head _ => cases e₂ <;> cases h
  | .ind p₁ s₁ ls₁ ps₁ is₁ =>
    cases e₂ with
    | ind p₂ s₂ ls₂ ps₂ is₂ =>
      simp only [kExprSemEq, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨rfl, rfl⟩, hls⟩, hps⟩, his⟩ := h
      simp only [KExpr.lift, kExprSemEq, beq_self_eq_true, Bool.true_and, hls, Bool.and_eq_true]
      exact ⟨harr _ _ c d (fun i h1 h2 => kExprSemEq_lift ps₁[i] _ c d (kExprArrSemEq_get hps i h1 h2))
        (kExprArrSemEq_size hps),
        harr _ _ c d (fun i h1 h2 => kExprSemEq_lift is₁[i] _ c d (kExprArrSemEq_get his i h1 h2))
        (kExprArrSemEq_size his)⟩
    | _ => cases h
  | .ctor p₁ s₁ c₁ ls₁ ps₁ fds₁ rs₁ =>
    cases e₂ with
    | ctor p₂ s₂ c₂ ls₂ ps₂ fds₂ rs₂ =>
      simp only [kExprSemEq, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hls⟩, hps⟩, hfds⟩, hrs⟩ := h
      simp only [KExpr.lift, kExprSemEq, beq_self_eq_true, Bool.true_and, hls, Bool.and_eq_true]
      exact ⟨⟨harr _ _ c d (fun i h1 h2 => kExprSemEq_lift ps₁[i] _ c d (kExprArrSemEq_get hps i h1 h2))
        (kExprArrSemEq_size hps),
        harr _ _ c d (fun i h1 h2 => kExprSemEq_lift fds₁[i] _ c d (kExprArrSemEq_get hfds i h1 h2))
        (kExprArrSemEq_size hfds)⟩,
        harr _ _ c d (fun i h1 h2 => kExprSemEq_lift rs₁[i] _ c d (kExprArrSemEq_get hrs i h1 h2))
        (kExprArrSemEq_size hrs)⟩
    | _ => cases h
  | .recr p₁ s₁ ls₁ l₁ ps₁ ms₁ mins₁ is₁ maj₁ =>
    cases e₂ with
    | recr p₂ s₂ ls₂ l₂ ps₂ ms₂ mins₂ is₂ maj₂ =>
      simp only [kExprSemEq, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hls⟩, hl⟩, hps⟩, hms⟩, hmins⟩, his⟩, hmaj⟩ := h
      simp only [KExpr.lift, kExprSemEq, beq_self_eq_true, Bool.true_and, hls, hl, Bool.and_eq_true]
      exact ⟨⟨⟨⟨harr _ _ c d (fun i h1 h2 => kExprSemEq_lift ps₁[i] _ c d (kExprArrSemEq_get hps i h1 h2))
        (kExprArrSemEq_size hps),
        harr _ _ c d (fun i h1 h2 => kExprSemEq_lift ms₁[i] _ c d (kExprArrSemEq_get hms i h1 h2))
        (kExprArrSemEq_size hms)⟩,
        harr _ _ c d (fun i h1 h2 => kExprSemEq_lift mins₁[i] _ c d (kExprArrSemEq_get hmins i h1 h2))
        (kExprArrSemEq_size hmins)⟩,
        harr _ _ c d (fun i h1 h2 => kExprSemEq_lift is₁[i] _ c d (kExprArrSemEq_get his i h1 h2))
        (kExprArrSemEq_size his)⟩,
        kExprSemEq_lift maj₁ _ c d hmaj⟩
    | _ => cases h
  | .quot p₁ l₁ α₁ r₁ =>
    cases e₂ with
    | quot p₂ l₂ α₂ r₂ =>
      simp only [kExprSemEq, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, hl⟩, hα⟩, hr⟩ := h
      simp only [KExpr.lift, kExprSemEq, beq_self_eq_true, Bool.true_and, hl, Bool.and_eq_true]
      exact ⟨kExprSemEq_lift α₁ _ c d hα, kExprSemEq_lift r₁ _ c d hr⟩
    | _ => cases h
  | .quotMk p₁ l₁ α₁ r₁ a₁ =>
    cases e₂ with
    | quotMk p₂ l₂ α₂ r₂ a₂ =>
      simp only [kExprSemEq, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨rfl, hl⟩, hα⟩, hr⟩, ha⟩ := h
      simp only [KExpr.lift, kExprSemEq, beq_self_eq_true, Bool.true_and, hl, Bool.and_eq_true]
      exact ⟨⟨kExprSemEq_lift α₁ _ c d hα, kExprSemEq_lift r₁ _ c d hr⟩, kExprSemEq_lift a₁ _ c d ha⟩
    | _ => cases h
  | .quotLift p₁ l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁ =>
    cases e₂ with
    | quotLift p₂ l₁' l₂' α₂ r₂ β₂ f₂ h₂ a₂ =>
      simp only [kExprSemEq, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, hl1⟩, hl2⟩, hα⟩, hr⟩, hβ⟩, hf⟩, hh⟩, ha⟩ := h
      simp only [KExpr.lift, kExprSemEq, beq_self_eq_true, Bool.true_and, hl1, hl2, Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨kExprSemEq_lift α₁ _ c d hα, kExprSemEq_lift r₁ _ c d hr⟩, kExprSemEq_lift β₁ _ c d hβ⟩,
        kExprSemEq_lift f₁ _ c d hf⟩, kExprSemEq_lift h₁ _ c d hh⟩, kExprSemEq_lift a₁ _ c d ha⟩
    | _ => cases h
  | .quotInd p₁ l₁ α₁ r₁ β₁ f₁ a₁ =>
    cases e₂ with
    | quotInd p₂ l₂ α₂ r₂ β₂ f₂ a₂ =>
      simp only [kExprSemEq, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨rfl, hl⟩, hα⟩, hr⟩, hβ⟩, hf⟩, ha⟩ := h
      simp only [KExpr.lift, kExprSemEq, beq_self_eq_true, Bool.true_and, hl, Bool.and_eq_true]
      exact ⟨⟨⟨⟨kExprSemEq_lift α₁ _ c d hα, kExprSemEq_lift r₁ _ c d hr⟩, kExprSemEq_lift β₁ _ c d hβ⟩,
        kExprSemEq_lift f₁ _ c d hf⟩, kExprSemEq_lift a₁ _ c d ha⟩
    | _ => cases h
  | .natLit _ _ => cases e₂ <;> cases h
  | .strLit _ _ => cases e₂ <;> cases h
  | .proj _ _ _ _ _ => cases e₂ <;> cases h
  | .app f₁ a₁ =>
    cases e₂ with
    | app f₂ a₂ =>
      simp only [kExprSemEq, Bool.and_eq_true] at h
      simp only [KExpr.lift, kExprSemEq, Bool.and_eq_true]
      exact ⟨kExprSemEq_lift f₁ _ c d h.1, kExprSemEq_lift a₁ _ c d h.2⟩
    | _ => cases h
  | .lam t₁ b₁ =>
    cases e₂ with
    | lam t₂ b₂ =>
      simp only [kExprSemEq, Bool.and_eq_true] at h
      simp only [KExpr.lift, kExprSemEq, Bool.and_eq_true]
      exact ⟨kExprSemEq_lift t₁ _ c d h.1, kExprSemEq_lift b₁ _ (c + 1) d h.2⟩
    | _ => cases h
  | .forallE t₁ b₁ =>
    cases e₂ with
    | forallE t₂ b₂ =>
      simp only [kExprSemEq, Bool.and_eq_true] at h
      simp only [KExpr.lift, kExprSemEq, Bool.and_eq_true]
      exact ⟨kExprSemEq_lift t₁ _ c d h.1, kExprSemEq_lift b₁ _ (c + 1) d h.2⟩
    | _ => cases h
  | .letE t₁ v₁ b₁ =>
    cases e₂ with
    | letE t₂ v₂ b₂ =>
      simp only [kExprSemEq, Bool.and_eq_true] at h
      simp only [KExpr.lift, kExprSemEq, Bool.and_eq_true]
      exact ⟨⟨kExprSemEq_lift t₁ _ c d h.1.1, kExprSemEq_lift v₁ _ c d h.1.2⟩, kExprSemEq_lift b₁ _ (c + 1) d h.2⟩
    | _ => cases h
termination_by sizeOf e₁
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := Array.sizeOf_lt_of_mem (Array.getElem_mem h1); omega)

private def PosFieldMatches {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {nStates : Nat} (S' : Fin nStates → NestedState E₀ I)
    (st' : NestedState E₀ I) (c : Fin (st'.sig.nctors st'.sort))
    {isChild : Fin (st'.sig.ctors st'.sort c).nfields → Bool}
    (f : Fin (st'.sig.ctors st'.sort c).nfields)
    (pf : NestedPosField (E₀ := E₀) (I := I) S' st' c isChild f)
    (info : PosFieldInfo) : Prop :=
  info.target = Sum.map Fin.val Fin.val pf.target ∧
  KTele.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + f.val) (ι.nparams + f.val + pf.arity)
    info.tele.toArray (pf.tele.map (.step .refl)) ∧
  ∃ hisSz : info.indices.size = NestedTarget.nindices S' pf.target,
    ∀ i : Fin (NestedTarget.nindices S' pf.target),
      KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + f.val + pf.arity)
        (info.indices[i.val]'(hisSz.symm ▸ i.isLt)) ((pf.indices i).map (.step .refl))

private def PosFieldIdxTyped {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {nStates : Nat} (S' : Fin nStates → NestedState E₀ I)
    (st' : NestedState E₀ I) (c : Fin (st'.sig.nctors st'.sort))
    {isChild : Fin (st'.sig.ctors st'.sort c).nfields → Bool}
    (f : Fin (st'.sig.ctors st'.sort c).nfields)
    (pf : NestedPosField (E₀ := E₀) (I := I) S' st' c isChild f) : Prop :=
  ∀ (k' : Fin nStates) (htgt : pf.target = .inr k'),
    NestedTarget.IdxEqNoRec S' (by omega)
      (st'.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt) ++ pf.tele.map (.step (sig := .inductive ι) .refl))
      (.inr k')
      (fun i => (pf.indices (i.cast (congrArg (NestedTarget.nindices S') htgt.symm))).map (.step .refl))
      (fun i => (pf.indices (i.cast (congrArg (NestedTarget.nindices S') htgt.symm))).map (.step .refl))

private theorem ktele_denotes_cons {ζ : Sigs} {E : Env ζ} {ℓ base k : Nat}
    {domRep : KExpr} {rest : List KExpr} {domRep' : Expr ζ ℓ base}
    {Δ' : Ctx ζ ℓ (base + 1) (base + 1 + k)}
    (hdom : KExpr.Denotes E ℓ base domRep domRep')
    (hrest : KTele.Denotes E ℓ (base + 1) (base + 1 + k) rest.toArray Δ') :
    KTele.Denotes E ℓ base (base + (k + 1)) (domRep :: rest).toArray
      ((Ctx.nil.snoc domRep') ++
        cast (congrArg (Ctx ζ ℓ (base + 1)) (show base + 1 + k = base + (k + 1) by omega)) Δ') := by
  have hsz : rest.length = k := by have := hrest.size; simp at this; omega
  refine ⟨by simp [hsz], fun j hj => ?_⟩
  cases j with
  | zero =>
    have h0 : ((Ctx.nil.snoc domRep') ++
        cast (congrArg (Ctx ζ ℓ (base + 1)) (show base + 1 + k = base + (k + 1) by omega)) Δ').entry
        (Nat.le_add_right base 0) (by omega) = domRep' := by
      have hc := ctx_proj_cons_zero domRep'
        (cast (congrArg (Ctx ζ ℓ (base + 1)) (show base + 1 + k = base + (k + 1) by omega)) Δ')
      simp only [Ctx.proj_eq_entry] at hc
      exact hc
    rw [h0]
    simpa using hdom
  | succ j' =>
    have hj'Lt : j' < k := by omega
    have hs : ((Ctx.nil.snoc domRep') ++
        cast (congrArg (Ctx ζ ℓ (base + 1)) (show base + 1 + k = base + (k + 1) by omega)) Δ').entry
        (Nat.le_add_right base (j' + 1)) (by omega) =
        cast (congrArg (Expr ζ ℓ) (show base + 1 + j' = base + (j' + 1) by omega))
          (Δ'.entry (Nat.le_add_right (base + 1) j') (by omega)) := by
      have hc := ctx_proj_cons_succ domRep'
        (cast (congrArg (Ctx ζ ℓ (base + 1)) (show base + 1 + k = base + (k + 1) by omega)) Δ')
        ⟨j', hj'Lt⟩
      simpa [Ctx.proj_eq_entry] using hc
    rw [hs]
    have he := hrest.entries j' (by omega)
    simpa using kexpr_denotes_cast (show base + 1 + j' = base + (j' + 1) by omega) he

private theorem checkPosFieldType_sound_ind_other {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {kE₀ : KEnv} {kI : KInductive} {fuel' : Nat}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I)
    {nStates : Nat} {S : List PosState} {S' : Fin nStates → NestedState E₀ I}
    (hSlen : S.length = nStates)
    (hSDen : ∀ k : Fin nStates, PosState.Denotes E₀ I (S[k.val]'(hSlen.symm ▸ k.isLt)) (S' k))
    (useSemEq : Bool)
    {nOrd : Nat} {isChild : Fin nOrd → Bool} {f : Fin nOrd}
    {dDepth : Nat} {curCtx : Array KExpr}
    {curΓ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 (ι.nparams + f.val + dDepth)}
    {binderLevels : List FLevel} {binderRaw : List (RawLevel ι.nlevels)}
    {ty' w' : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + f.val + dDepth)}
    {info : PosFieldInfo}
    {p s' : Nat} {ls' : Array FLevel} {ps' is' : Array KExpr}
    {rlW : RawLevel ι.nlevels}
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec curΓ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ι.nlevels 0 (ι.nparams + f.val + dDepth) curCtx curΓ)
    (hbl : List.Forall₂ FLevel.Denotes binderLevels binderRaw)
    (hnoProjW : (KExpr.ind p s' ls' ps' is').noProj = true)
    (hwDen : KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + f.val + dDepth) (.ind p s' ls' ps' is') w')
    (hdefeqW : DefeqNoRec E₀ I curΓ ty' w' (.sort ⟦rlW⟧))
    (hpEq : ¬ p = kE₀.size)
    (h : ((if hp : p < kE₀.size then
          if kExprArrNoOcc kE₀.size is' then
            match kExprArrLower (f.val + dDepth) 0 ps' with
            | none => .error false
            | some psBase =>
              match findPosStateIdx kI.nlevels useSemEq S ⟨p, s', ls', psBase⟩ with
              | none => .error false
              | some k' =>
                if ((!match kE₀[p] with
                    | .«inductive» kIa' => (kIa'.ctors[s']?.map (fun cs => !cs.isEmpty)).getD true
                    | _ => true) ||
                    binderLevels.all (fun u => kLevelLe kI.nlevels (u.imax kI.level) kI.level)) then
                  if !useSemEq then
                    .ok ⟨.inr k', [], is'⟩
                  else
                    match kE₀[p] with
                    | .«inductive» kIa' =>
                      if hs' : s' < kIa'.indices.size then
                        if noRecCheckTeleArgs kE₀ kI kI.nlevels (fuel' + 1) curCtx ls'
                            (psBase.map (·.lift 0 (f.val + dDepth))) kIa'.indices[s'] is' then
                          .ok ⟨.inr k', [], is'⟩
                        else .error true
                      else .error false
                    | _ => .error false
                else .error false
          else .error false
        else .error false) : Except Bool PosFieldInfo) = .ok info) :
    ∃ (arity : Nat)
      (tele : Ctx ζ₀ ι.nlevels (ι.nparams + f.val + dDepth) (ι.nparams + f.val + dDepth + arity))
      (tgt : Sum (Fin ι.nsorts) (Fin nStates))
      (idxs : Fin (NestedTarget.nindices S' tgt) → Expr ζ₀ ι.nlevels (ι.nparams + f.val + dDepth + arity)),
      (∀ j : Fin arity, (cast (congrArg (Expr ζ₀ ι.nlevels) (Nat.add_assoc (ι.nparams + f.val) dDepth j.val)) (tele.proj j)).avoidsVar
        (childAvoidMask (ι := ι) isChild f.val (dDepth + j.val) (Nat.le_of_lt f.isLt)) = true) ∧
      TypeEqNoRec E₀ I curΓ ty'
        (Ctx.pi (cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) (Nat.add_assoc (ι.nparams + f.val) dDepth arity).symm)
          (NestedTarget.sortExpr S' f.val (dDepth + arity) tgt
            (fun i => cast (congrArg (Expr ζ₀ ι.nlevels) (Nat.add_assoc (ι.nparams + f.val) dDepth arity)) (idxs i))))
          (tele.map (.step .refl))) ∧
      (NestedTarget.isLive S' tgt →
        TeleWFNoRec E₀ I I.LevelOK curΓ (tele.map (.step .refl)) ∧
        ∀ r ∈ binderRaw, I.LevelOK ⟦r⟧) ∧
      info.target = Sum.map Fin.val Fin.val tgt ∧
      KTele.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + f.val + dDepth)
        (ι.nparams + f.val + dDepth + arity) info.tele.toArray (tele.map (.step .refl)) ∧
      (∃ hisSz : info.indices.size = NestedTarget.nindices S' tgt,
        ∀ i : Fin (NestedTarget.nindices S' tgt),
          KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + f.val + dDepth + arity)
            (info.indices[i.val]'(hisSz.symm ▸ i.isLt)) ((idxs i).map (.step .refl))) ∧
      (useSemEq = true → ∀ (k' : Fin nStates) (htgt : tgt = .inr k'),
        NestedTarget.IdxEqNoRec S' (by omega) (curΓ ++ tele.map (.step (sig := .inductive ι) .refl)) (.inr k')
          (fun i => (idxs (i.cast (congrArg (NestedTarget.nindices S') htgt.symm))).map (.step .refl))
          (fun i => (idxs (i.cast (congrArg (NestedTarget.nindices S') htgt.symm))).map (.step .refl))) := by
  by_cases hpLt : p < kE₀.size
  · simp only [hpLt, ↓reduceDIte] at h
    split at h; swap; cases h
    rename_i hnoIs
    cases hl : kExprArrLower (f.val + dDepth) 0 ps' with
    | none => rw [hl] at h; cases h
    | some psBase =>
      rw [hl] at h; dsimp only at h
      cases hfind : findPosStateIdx kI.nlevels useSemEq S ⟨p, s', ls', psBase⟩ with
      | none => rw [hfind] at h; cases h
      | some idxNat =>
        rw [hfind] at h; dsimp only at h
        obtain ⟨hidxLt, hmatch⟩ := findPosStateIdx_some hfind
        let k' : Fin nStates := ⟨idxNat, hSlen ▸ hidxLt⟩
        let stK' : PosState := S[k'.val]'(hSlen.symm ▸ k'.isLt)
        have hk'Den := hSDen k'
        let isLive : Bool := match kE₀[p] with
          | .«inductive» kIa' => (kIa'.ctors[s']?.map (fun cs => !cs.isEmpty)).getD true
          | _ => true
        cases hliveB : (!isLive || binderLevels.all fun u => kLevelLe kI.nlevels (u.imax kI.level) kI.level) with
        | false =>
          change (if (!isLive || binderLevels.all fun u => kLevelLe kI.nlevels (u.imax kI.level) kI.level) = true then _ else _) = _ at h
          rw [hliveB] at h; cases h
        | true =>
        have hliveOK : (!isLive || binderLevels.all fun u => kLevelLe kI.nlevels (u.imax kI.level) kI.level) = true := hliveB
        change (if (!isLive || binderLevels.all fun u => kLevelLe kI.nlevels (u.imax kI.level) kI.level) = true then _ else _) = _ at h
        rw [hliveB] at h; simp only [↓reduceIte] at h
        have hinfoEq : info = ⟨.inr k'.val, List.nil, is'⟩ ∧
            (useSemEq = true →
              ∃ (kIa' : KInductive) (hs' : s' < kIa'.indices.size),
                kE₀[p] = .«inductive» kIa' ∧
                noRecCheckTeleArgs kE₀ kI kI.nlevels (fuel' + 1) curCtx ls'
                  (psBase.map (·.lift 0 (f.val + dDepth))) kIa'.indices[s'] is' = true) := by
          cases useSemEq with
          | false =>
            simp only [Bool.not_false, ↓reduceIte, Except.ok.injEq] at h
            exact ⟨h.symm, fun hc => by cases hc⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            cases hget : kE₀[p] with
            | «inductive» kIa' =>
              rw [hget] at h; dsimp only at h
              split at h; swap; cases h
              rename_i hs'
              split at h; swap; cases h
              rename_i hchkIdx
              cases h
              exact ⟨rfl, fun _ => ⟨kIa', hs', rfl, hchkIdx⟩⟩
            | _ => rw [hget] at h; cases h
        obtain ⟨rfl, hidxCheck⟩ := hinfoEq
        cases hwDen with
        | @ind _ _ _ _ _ _ _ _ rlsW psW hs isW hlu hls hdls hps hdp his hdi =>
          have hne : p ≠ ζ₀.length := hkE₀.size ▸ hpEq
          obtain ⟨η₀, hlu₀, rfl⟩ := sigs_lookup_snoc_unstep hlu hne
          have hcPosEq : stK'.cPos = p := by
            cases useSemEq with
            | false =>
              simp only [posStateEq, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hmatch
              exact congrArg PosState.cPos hmatch
            | true =>
              simp only [posStateEq, ↓reduceIte, kPosStateSemEq, Bool.and_eq_true, beq_iff_eq] at hmatch
              exact hmatch.1.1.1
          have hsortMatch : stK'.sort = s' := by
            cases useSemEq with
            | false =>
              simp only [posStateEq, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hmatch
              exact congrArg PosState.sort hmatch
            | true =>
              simp only [posStateEq, ↓reduceIte, kPosStateSemEq, Bool.and_eq_true, beq_iff_eq] at hmatch
              exact hmatch.1.1.2
          have hluK := hk'Den.lookup; rw [hcPosEq] at hluK
          have hpair := Option.some.inj (hlu₀.symm.trans hluK)
          obtain ⟨hsigEq, hheadEq⟩ := Sigma.mk.inj hpair
          cases hsigEq
          have hηEq : η₀ = (S' k').head := eq_of_heq hheadEq
          subst hηEq
          have hsEq : (⟨s', hs⟩ : Fin (S' k').sig.nsorts) = (S' k').sort :=
            Fin.ext (hsortMatch.symm.trans hk'Den.sortEq)
          have hlsEq : (fun j => (⟦rlsW j⟧ : Level ι.nlevels)) = (S' k').levels := by
            cases useSemEq with
            | false =>
              simp only [posStateEq, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hmatch
              funext j
              obtain ⟨rl', hrl', hEq'⟩ := hk'Den.levels j
              have hlvEq : stK'.levels = ls' := congrArg PosState.levels hmatch
              dsimp only [stK'] at hlvEq
              have hrl'' : FLevel.Denotes (ls'[j.val]'(hls.symm ▸ j.isLt)) rl' := by
                simpa [hlvEq] using hrl'
              rw [← hEq', FLevel.denotes_unique (hdls j) hrl'']
            | true =>
              simp only [posStateEq, ↓reduceIte, kPosStateSemEq, Bool.and_eq_true, beq_iff_eq] at hmatch
              have hlvEq := kLevelsEq_sound (hHdr.nlevelsEq ▸ hmatch.1.2) hk'Den.levelsSize hls
                (fun j => (hk'Den.levels j).choose_spec.1) hdls
              funext j
              rw [← (hk'Den.levels j).choose_spec.2, congrFun hlvEq j]
          obtain ⟨hlowSz, hlowGet⟩ := kExprArrLower_get hl
          have hpsEq : psW =
              (fun q : Fin (S' k').sig.nparams => (((S' k').params q).wkN f.val).wkN dDepth) := by
            funext q
            have hqLow := hlowGet q.val (hps.symm ▸ q.isLt)
            have hwk2 := expr_wkN_wkN ((S' k').params q) f.val dDepth
            have hwk3 : cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) (Nat.add_assoc ι.nparams f.val dDepth).symm)
                (((S' k').params q).wkN (f.val + dDepth)) = (((S' k').params q).wkN f.val).wkN dDepth := hwk2.symm
            have hcastBack : ∀ {a b : Nat} (h : a = b) (x : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels a)
                (y : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels b),
                cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) h) x = y →
                x = cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) h.symm) y := by
              intro a b h x y hxy; subst h; exact hxy
            have hwk : cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) (Nat.add_assoc ι.nparams f.val dDepth)) (psW q) =
                ((S' k').params q).wkN (f.val + dDepth) := by
              cases useSemEq with
              | false =>
                simp only [posStateEq, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hmatch
                have hnpQ : (ps'[q.val]'(hps.symm ▸ q.isLt)).noProj = true := by
                  simp only [KExpr.noProj, Bool.and_eq_true] at hnoProjW
                  exact kExprNoProj_arr_get hnoProjW.1 q.val (hps.symm ▸ q.isLt)
                have hqDen : KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels ι.nparams
                    (psBase[q.val]'(hlowSz.symm ▸ hps.symm ▸ q.isLt)) ((S' k').params q) := by
                  have hpEq : (S[k'.val]'(hSlen.symm ▸ k'.isLt)).params = psBase := congrArg PosState.params hmatch
                  simpa [hpEq] using hk'Den.params q
                exact kExprLower0_denotes_eq (shift := f.val + dDepth)
                  (kexpr_denotes_cast (Nat.add_assoc ι.nparams f.val dDepth) (hdp q)) hnpQ hqDen hqLow
              | true =>
                simp only [posStateEq, ↓reduceIte, kPosStateSemEq, Bool.and_eq_true, beq_iff_eq] at hmatch
                have hqSem := kExprArrSemEq_get (hHdr.nlevelsEq ▸ hmatch.2) q.val
                  (hk'Den.paramsSize.symm ▸ q.isLt) (by rw [hlowSz, hps]; exact q.isLt)
                have hqLiftSem := kExprSemEq_lift _ _ 0 (f.val + dDepth) hqSem
                rw [kExprLower_lift_eq _ hqLow] at hqLiftSem
                have hdenK := KExpr.lift0_denotes (d := f.val + dDepth) (hk'Den.params q)
                have hdenW := kexpr_denotes_cast (Nat.add_assoc ι.nparams f.val dDepth) (hdp q)
                exact (kExprSemEq_sound hdenK hdenW hqLiftSem).symm
            exact (hcastBack (Nat.add_assoc ι.nparams f.val dDepth) _ _ hwk).trans hwk3
          let hcastI : ∀ i : Fin ((S' k').sig.nindices (S' k').sort), Fin ((S' k').sig.nindices ⟨s', hs⟩) :=
            fun i => i.cast (congrArg (S' k').sig.nindices hsEq.symm)
          have his₀ := fun i : Fin ((S' k').sig.nindices (S' k').sort) =>
            kExprNoOcc_denotes_map (hdi (hcastI i))
              (hkE₀.size ▸ kExprArrAll_get hnoIs i.val (his.symm ▸ (hcastI i).isLt))
          refine ⟨0, .nil, .inr k', fun i => (his₀ i).choose,
            fun j => j.elim0, ?_, fun hlive => ⟨.nil, fun r hr => ?_⟩, rfl,
            ⟨by simp, fun _ hj => by omega⟩, ⟨his.trans (congrArg (S' k').sig.nindices hsEq), fun i => by
              rw [← (his₀ i).choose_spec.2]; exact hdi (hcastI i)⟩,
            fun huse k₂ htgt => ?_⟩
          · have hIndCongr : ∀ (s₁ s₂ : Fin (S' k').sig.nsorts) (heq : s₁ = s₂)
                (f₁ : Fin ((S' k').sig.nindices s₁) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + f.val + dDepth))
                (f₂ : Fin ((S' k').sig.nindices s₂) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + f.val + dDepth)),
                (∀ i, f₁ (i.cast (congrArg (S' k').sig.nindices heq.symm)) = f₂ i) →
                Expr.ind (.there (S' k').head) s₁ (S' k').levels (fun q => (((S' k').params q).wkN f.val).wkN dDepth) f₁ =
                Expr.ind (.there (S' k').head) s₂ (S' k').levels (fun q => (((S' k').params q).wkN f.val).wkN dDepth) f₂ := by
              intro s₁ s₂ heq f₁ f₂ hf; subst heq; congr 1; funext i; exact hf i
            have hEqSort : Expr.ind (.there (S' k').head) ⟨s', hs⟩ (fun j => ⟦rlsW j⟧) psW isW =
                NestedTarget.sortExpr S' f.val (dDepth + 0) (.inr k') (fun i => (his₀ i).choose) := by
              simp only [NestedTarget.sortExpr, hlsEq, hpsEq]
              exact hIndCongr ⟨s', hs⟩ (S' k').sort hsEq isW _ fun i => (his₀ i).choose_spec.2
            simpa [Ctx.pi, hEqSort] using TypeEqR.ofDefEq hdefeqW
          · have hliveAll : (binderLevels.all fun u => kLevelLe kI.nlevels (u.imax kI.level) kI.level) = true := by
              have hent := hkE₀.entries p hpLt
              dsimp only [isLive] at hliveOK
              cases hget : kE₀[p] with
              | «inductive» kIa' =>
                rw [hget] at hent hliveOK
                cases hent with
                | «inductive» hluA hdenA =>
                  have hpairA := Option.some.inj (hluA.symm.trans hluK)
                  obtain ⟨h1, _⟩ := Sigma.mk.inj hpairA
                  cases h1
                  have hcsLt : s' < kIa'.ctors.size := by
                    have := hdenA.ctorsSize; have := (S' k').sort.isLt; have := hk'Den.sortEq; omega
                  dsimp only at hliveOK
                  rw [Array.getElem?_eq_getElem hcsLt, Option.map_some, Option.getD_some] at hliveOK
                  have hrow := hdenA.ctorsRow (S' k').sort
                  have hpos : 0 < (S' k').sig.nctors (S' k').sort := hlive
                  have hszPos : kIa'.ctors[s'].size ≠ 0 := by
                    have : s' = (S' k').sort.val := hsortMatch.symm.trans hk'Den.sortEq
                    subst this; omega
                  have hneEmpty : kIa'.ctors[s'].isEmpty = false := by
                    simpa [Array.isEmpty_iff_size_eq_zero] using hszPos
                  rw [hneEmpty] at hliveOK
                  simpa using hliveOK
              | _ => rw [hget] at hliveOK; simpa using hliveOK
            obtain ⟨fl, hflMem, hflDen⟩ : ∃ fl ∈ binderLevels, FLevel.Denotes fl r := by
              clear h hliveB hliveOK hliveAll isLive
              induction hbl with
              | nil => cases hr
              | cons h1 _ ihb =>
                rcases List.mem_cons.mp hr with rfl | hr'
                · exact ⟨_, List.mem_cons_self, h1⟩
                · obtain ⟨fl, hm, hd⟩ := ihb hr'
                  exact ⟨fl, List.mem_cons_of_mem _ hm, hd⟩
            have hle := List.all_eq_true.mp hliveAll fl hflMem
            obtain ⟨rlI, hrlI, hIeq⟩ := hHdr.level
            change Level.imax ⟦r⟧ I.level ≤ I.level
            rw [← hIeq]
            exact kLevelLe_sound (hHdr.nlevelsEq ▸ hle) (.imax hflDen hrlI) hrlI
          · cases htgt
            obtain ⟨kIa', hs', hget', hchkIdx⟩ := hidxCheck huse
            have hent := hkE₀.entries p hpLt
            rw [hget'] at hent
            cases hent with
            | «inductive» hluA hdenA =>
              have hpairA := Option.some.inj (hluA.symm.trans hluK)
              obtain ⟨h1, h2⟩ := Sigma.mk.inj hpairA
              cases h1; cases eq_of_heq h2
              have hpreSz : (psBase.map (·.lift 0 (f.val + dDepth))).size = (S' k').sig.nparams := by
                simp [hlowSz, hps]
              have hdpre : ∀ q : Fin (S' k').sig.nparams,
                  KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + f.val + dDepth)
                    ((psBase.map (·.lift 0 (f.val + dDepth)))[q.val]'(hpreSz.symm ▸ q.isLt))
                    (((S' k').params q).rename (Fin.castLE (by omega))) := by
                intro q
                simp only [Array.getElem_map]
                rw [kExprLower_lift_eq _ (hlowGet q.val (hps.symm ▸ q.isLt))]
                have hdpq := hdp q
                rw [hpsEq] at hdpq; dsimp only at hdpq
                have hwkRen : (((S' k').params q).wkN f.val).wkN dDepth =
                    ((S' k').params q).rename (Fin.castLE (by omega)) := by
                  rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename]
                  congr 1
                rwa [hwkRen] at hdpq
              have hidxTele : KTele.Denotes (E₀.snoc (.inductive I)) (S' k').sig.nlevels
                  (S' k').sig.nparams ((S' k').sig.nparams + (S' k').sig.nindices (S' k').sort)
                  kIa'.indices[s'] (((E₀.get (S' k').head).block.indices (S' k').sort).map (.step .refl)) := by
                have h1 := (hdenA.indices (S' k').sort).map (E₂ := E₀.snoc (.inductive I)) (.step .refl)
                have hEq : kIa'.indices[s'] = kIa'.indices[(S' k').sort.val]'(hdenA.indicesSize.symm ▸ (S' k').sort.isLt) := by
                  simp only [show s' = (S' k').sort.val from hsortMatch.symm.trans hk'Den.sortEq]
                rwa [hEq]
              obtain ⟨_, args', hda', hdefeq'⟩ :=
                noRecCheckTeleArgs_sound hE₀ hkE₀ hHdr hΓ hctx hls hdls hpreSz hdpre hidxTele
                  (hHdr.nlevelsEq ▸ hchkIdx)
              have hEqArgs : args' = fun i => ((his₀ i).choose).map (.step .refl) := funext fun i => by
                have hnpI := kExprNoOcc_noProj (kExprArrAll_get hnoIs i.val (his.symm ▸ (hcastI i).isLt))
                have hdi' : KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + f.val + dDepth)
                    (is'[i.val]'(his.symm ▸ (hcastI i).isLt)) (((his₀ i).choose).map (.step .refl)) := by
                  rw [← (his₀ i).choose_spec.2]; exact hdi (hcastI i)
                exact KExpr.Denotes.unique_of_noProj hnpI (hda' i) hdi'
              subst hEqArgs
              intro i
              have hi := hdefeq' i
              rw [hlsEq] at hi
              exact hi
  · simp only [hpLt, ↓reduceDIte] at h; cases h

/-- Soundness of `checkPosFieldType`: given `EnvWF E₀`, `KEnv.Denotes kE₀ E₀`, header/graph/context/
expression/binder-level denotations, and `CtxWFR ... .noRec curΓ`, acceptance yields a positive
child telescope, target, predecessor-scoped indices, `TypeEqNoRec` conversion, live binder smallness,
`PosFieldInfo` denotation correspondence, and (when `useSemEq = true`) index typing for `.inr k'`. -/
private theorem checkPosFieldType_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {kE₀ : KEnv} {kI : KInductive} {fuel : Nat}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I)
    {nStates : Nat} {S : List PosState} {S' : Fin nStates → NestedState E₀ I}
    (hSlen : S.length = nStates)
    (hSDen : ∀ k : Fin nStates, PosState.Denotes E₀ I (S[k.val]'(hSlen.symm ▸ k.isLt)) (S' k))
    (useSemEq : Bool)
    {nOrd : Nat} {isChild : Fin nOrd → Bool} {f : Fin nOrd} {childFields : List Nat}
    (hcf : ∀ g : Fin nOrd, isChild g = true → g.val < f.val → g.val ∈ childFields) :
    ∀ {dDepth : Nat} {curCtx : Array KExpr}
      {curΓ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 (ι.nparams + f.val + dDepth)}
      {binderLevels : List FLevel} {binderRaw : List (RawLevel ι.nlevels)}
      {ty : KExpr} {ty' : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + f.val + dDepth)}
      {info : PosFieldInfo},
      CtxWFR (E₀.snoc (.inductive I)) .noRec curΓ →
      KTele.Denotes (E₀.snoc (.inductive I)) ι.nlevels 0 (ι.nparams + f.val + dDepth) curCtx curΓ →
      KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + f.val + dDepth) ty ty' →
      List.Forall₂ FLevel.Denotes binderLevels binderRaw →
      checkPosFieldType fuel kE₀ kI S useSemEq f.val childFields dDepth curCtx binderLevels ty = .ok info →
      ∃ (arity : Nat)
        (tele : Ctx ζ₀ ι.nlevels (ι.nparams + f.val + dDepth) (ι.nparams + f.val + dDepth + arity))
        (tgt : Sum (Fin ι.nsorts) (Fin nStates))
        (idxs : Fin (NestedTarget.nindices S' tgt) → Expr ζ₀ ι.nlevels (ι.nparams + f.val + dDepth + arity)),
        (∀ j : Fin arity, (cast (congrArg (Expr ζ₀ ι.nlevels) (Nat.add_assoc (ι.nparams + f.val) dDepth j.val)) (tele.proj j)).avoidsVar
          (childAvoidMask (ι := ι) isChild f.val (dDepth + j.val) (Nat.le_of_lt f.isLt)) = true) ∧
        TypeEqNoRec E₀ I curΓ ty'
          (Ctx.pi (cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) (Nat.add_assoc (ι.nparams + f.val) dDepth arity).symm)
            (NestedTarget.sortExpr S' f.val (dDepth + arity) tgt
              (fun i => cast (congrArg (Expr ζ₀ ι.nlevels) (Nat.add_assoc (ι.nparams + f.val) dDepth arity)) (idxs i))))
            (tele.map (.step .refl))) ∧
        (NestedTarget.isLive S' tgt →
          TeleWFNoRec E₀ I I.LevelOK curΓ (tele.map (.step .refl)) ∧
          ∀ r ∈ binderRaw, I.LevelOK ⟦r⟧) ∧
        info.target = Sum.map Fin.val Fin.val tgt ∧
        KTele.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + f.val + dDepth)
          (ι.nparams + f.val + dDepth + arity) info.tele.toArray (tele.map (.step .refl)) ∧
        (∃ hisSz : info.indices.size = NestedTarget.nindices S' tgt,
          ∀ i : Fin (NestedTarget.nindices S' tgt),
            KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + f.val + dDepth + arity)
              (info.indices[i.val]'(hisSz.symm ▸ i.isLt)) ((idxs i).map (.step .refl))) ∧
        (useSemEq = true → ∀ (k' : Fin nStates) (htgt : tgt = .inr k'),
          NestedTarget.IdxEqNoRec S' (by omega) (curΓ ++ tele.map (.step (sig := .inductive ι) .refl)) (.inr k')
            (fun i => (idxs (i.cast (congrArg (NestedTarget.nindices S') htgt.symm))).map (.step .refl))
            (fun i => (idxs (i.cast (congrArg (NestedTarget.nindices S') htgt.symm))).map (.step .refl))) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ h; simp [checkPosFieldType] at h
  | succ fuel' ih =>
    intro dDepth curCtx curΓ binderLevels binderRaw ty ty' info hΓ hctx htyDen hbl h
    unfold checkPosFieldType at h; dsimp only at h
    cases hw : noRecWhnfType kE₀ kI kI.nlevels (fuel' + 1) curCtx ty with
    | none => rw [hw] at h; cases h
    | some res =>
      rcases res with ⟨w, _⟩
      rw [hw] at h
      have hw' : noRecWhnfType kE₀ kI ι.nlevels (fuel' + 1) curCtx ty = some (w, _) := hHdr.nlevelsEq ▸ hw
      obtain ⟨t', w', rlW, htDen, hwDen, _, hdefeqW⟩ := noRecWhnfType_sound hE₀ hkE₀ hHdr hΓ hctx hw'
      have htEq : t' = ty' := KExpr.Denotes.unique_of_noProj (noRecWhnfType_noProj hw').1 htDen htyDen
      subst htEq
      cases w with
      | forallE dom body =>
        dsimp only at h
        cases hdw : noRecWhnfType kE₀ kI kI.nlevels (fuel' + 1) curCtx dom with
        | none => rw [hdw] at h; cases h
        | some dres =>
          rcases dres with ⟨dom', uDom⟩
          rw [hdw] at h; dsimp only at h
          have hdw' : noRecWhnfType kE₀ kI ι.nlevels (fuel' + 1) curCtx dom = some (dom', uDom) := hHdr.nlevelsEq ▸ hdw
          obtain ⟨d₁', d₂', rlDom, hd₁Den, hd₂Den, hrlDom, hdefeqDom⟩ := noRecWhnfType_sound hE₀ hkE₀ hHdr hΓ hctx hdw'
          cases hwDen with
          | forallE hdDomDen hdBodyDen =>
            have hdEq : d₁' = _ := KExpr.Denotes.unique_of_noProj (noRecWhnfType_noProj hdw').1 hd₁Den hdDomDen
            subst hdEq
            have hrep : ∃ (domRep : KExpr) (domRep' : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + f.val + dDepth))
                (dom₀ : Expr ζ₀ ι.nlevels (ι.nparams + f.val + dDepth)) (info' : PosFieldInfo),
                domRep' = dom₀.map (.step .refl) ∧
                KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + f.val + dDepth) domRep domRep' ∧
                dom₀.avoidsVar (childAvoidMask (ι := ι) isChild f.val dDepth (Nat.le_of_lt f.isLt)) = true ∧
                DefeqNoRec E₀ I curΓ d₁' domRep' (.sort ⟦rlDom⟧) ∧
                info = { info' with tele := domRep :: info'.tele } ∧
                checkPosFieldType fuel' kE₀ kI S useSemEq f.val childFields (dDepth + 1)
                  (curCtx.push domRep) (uDom :: binderLevels) body = .ok info' := by
              by_cases hcond1 : (kExprNoOcc kE₀.size dom && kExprAvoidsFields childFields f.val dDepth dom) = true
              · simp only [hcond1, ↓reduceIte] at h
                simp only [Bool.and_eq_true] at hcond1
                obtain ⟨dom₀, hdom₀Den, hdomEq⟩ := kExprNoOcc_denotes_map hd₁Den (hkE₀.size ▸ hcond1.1)
                have hav := kExprAvoidsFields_denotes (Nat.le_of_lt f.isLt) hcf hdom₀Den
                  (kExprNoOcc_noProj hcond1.1) hcond1.2
                cases hrec : checkPosFieldType fuel' kE₀ kI S useSemEq f.val childFields (dDepth + 1)
                    (curCtx.push dom) (uDom :: binderLevels) body with
                | error _ => rw [hrec] at h; cases h
                | «ok» info' =>
                  rw [hrec] at h; cases h
                  exact ⟨dom, d₁', dom₀, info', hdomEq, hd₁Den, hav, hdefeqDom.left, rfl, hrec⟩
              · simp only [hcond1, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hcond2 : (kExprNoOcc kE₀.size dom' && kExprAvoidsFields childFields f.val dDepth dom') = true
                · simp only [hcond2, ↓reduceIte] at h
                  simp only [Bool.and_eq_true] at hcond2
                  obtain ⟨dom₀, hdom₀Den, hdomEq⟩ := kExprNoOcc_denotes_map hd₂Den (hkE₀.size ▸ hcond2.1)
                  have hav := kExprAvoidsFields_denotes (Nat.le_of_lt f.isLt) hcf hdom₀Den
                    (kExprNoOcc_noProj hcond2.1) hcond2.2
                  cases hrec : checkPosFieldType fuel' kE₀ kI S useSemEq f.val childFields (dDepth + 1)
                      (curCtx.push dom') (uDom :: binderLevels) body with
                  | error _ => rw [hrec] at h; cases h
                  | «ok» info' =>
                    rw [hrec] at h; cases h
                    exact ⟨dom', d₂', dom₀, info', hdomEq, hd₂Den, hav, hdefeqDom, rfl, hrec⟩
                · simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at h; cases h
            obtain ⟨domRep, domRep', dom₀, info', hdomEq, hdomRepDen, hdomAvoid, hdomDefeq, rfl, hbodyCheck⟩ := hrep
            have hΓ' : CtxWFR (E₀.snoc (.inductive I)) .noRec (curΓ.snoc domRep') :=
              .snoc hΓ ⟨_, hdomDefeq.right⟩
            have hctx' : KTele.Denotes (E₀.snoc (.inductive I)) ι.nlevels 0 (ι.nparams + f.val + (dDepth + 1))
                (curCtx.push domRep) (curΓ.snoc domRep') := hctx.snoc hdomRepDen
            obtain ⟨arity', tele', tgt, idxs', hteleAv', hconvBody, hlive', htgtInfo', hteleInfo', hidxInfo', hidxTy'⟩ :=
              ih (dDepth := dDepth + 1) hΓ' hctx' hdBodyDen (.cons hrlDom hbl) hbodyCheck
            have hEqEnd : ι.nparams + f.val + (dDepth + 1) + arity' = ι.nparams + f.val + dDepth + (arity' + 1) := by omega
            let tele : Ctx ζ₀ ι.nlevels (ι.nparams + f.val + dDepth) (ι.nparams + f.val + dDepth + (arity' + 1)) :=
              (Ctx.nil.snoc dom₀) ++ cast (congrArg (Ctx ζ₀ ι.nlevels (ι.nparams + f.val + dDepth + 1)) hEqEnd) tele'
            let idxs : Fin (NestedTarget.nindices S' tgt) → Expr ζ₀ ι.nlevels (ι.nparams + f.val + dDepth + (arity' + 1)) :=
              fun i => cast (congrArg (Expr ζ₀ ι.nlevels) hEqEnd) (idxs' i)
            refine ⟨arity' + 1, tele, tgt, idxs, ?_, ?_, ?_, htgtInfo', ?_, ?_, ?_⟩
            · intro j
              cases j using Fin.cases with
              | zero =>
                have h0 : tele.proj 0 = dom₀ := ctx_proj_cons_zero dom₀ _
                rw [h0]
                have hcastEq : ∀ (n₁ n₂ : Nat) (h12 : n₁ = n₂) (e : Expr ζ₀ ι.nlevels n₁) (p₁ : Var n₁ → Bool) (p₂ : Var n₂ → Bool),
                    (∀ v : Var n₁, p₁ v = p₂ (v.cast h12)) →
                    e.avoidsVar p₁ = (cast (congrArg (Expr ζ₀ ι.nlevels) h12) e).avoidsVar p₂ := by
                  intro n₁ n₂ h12 e p₁ p₂ hp; subst h12; have : p₁ = p₂ := funext hp; subst this; rfl
                exact (hcastEq _ _ (Nat.add_assoc (ι.nparams + f.val) dDepth 0) dom₀
                  (childAvoidMask (ι := ι) isChild f.val dDepth (Nat.le_of_lt f.isLt))
                  (childAvoidMask (ι := ι) isChild f.val (dDepth + 0) (Nat.le_of_lt f.isLt))
                  (fun v => by simp [childAvoidMask])).symm.trans hdomAvoid
              | succ j' =>
                have h1 := hteleAv' j'
                have hproj : tele.proj j'.succ =
                    cast (congrArg (Expr ζ₀ ι.nlevels)
                      (show ι.nparams + f.val + (dDepth + 1) + j'.val = ι.nparams + f.val + dDepth + j'.succ.val by simp [Fin.val_succ]; omega))
                      (tele'.proj j') := by
                  have hc := ctx_proj_cons_succ dom₀
                    (cast (congrArg (Ctx ζ₀ ι.nlevels (ι.nparams + f.val + dDepth + 1)) hEqEnd) tele') j'
                  simpa [tele, Fin.succ] using hc
                rw [hproj]
                have hcastEq : ∀ (n₁ n₂ : Nat) (h12 : n₁ = n₂) (e : Expr ζ₀ ι.nlevels n₁) (p₁ : Var n₁ → Bool) (p₂ : Var n₂ → Bool),
                    (∀ v : Var n₁, p₁ v = p₂ (v.cast h12)) →
                    e.avoidsVar p₁ = (cast (congrArg (Expr ζ₀ ι.nlevels) h12) e).avoidsVar p₂ := by
                  intro n₁ n₂ h12 e p₁ p₂ hp; subst h12
                  have : p₁ = p₂ := funext hp
                  subst this; rfl
                have hEqJ : ι.nparams + f.val + (dDepth + 1 + j'.val) = ι.nparams + f.val + (dDepth + (j'.val + 1)) := by omega
                have hStep := hcastEq _ _ hEqJ
                  (cast (congrArg (Expr ζ₀ ι.nlevels) (Nat.add_assoc (ι.nparams + f.val) (dDepth + 1) j'.val)) (tele'.proj j'))
                  (childAvoidMask (ι := ι) isChild f.val (dDepth + 1 + j'.val) (Nat.le_of_lt f.isLt))
                  (childAvoidMask (ι := ι) isChild f.val (dDepth + (j'.val + 1)) (Nat.le_of_lt f.isLt))
                  (fun v => by simp [childAvoidMask])
                rw [h1] at hStep
                simpa [cast_cast] using hStep.symm
            · have hconvBody1 : TypeEqNoRec E₀ I (curΓ.snoc d₁') _ _ :=
                TypeEqR.snocConvTy (TypeEqR.ofDefEq hdomDefeq).symm hconvBody
              obtain ⟨uB, huB⟩ := hconvBody1.left
              have hpiDom : TypeEqNoRec E₀ I curΓ (.forallE d₁' _) (.forallE domRep' _) :=
                TypeEqR.forallE_dom (TypeEqR.ofDefEq hdomDefeq) huB
              have hpiCod : TypeEqNoRec E₀ I curΓ (.forallE domRep' _) (.forallE domRep' (Ctx.pi _ (tele'.map (.step .refl)))) :=
                TypeEqR.forallE_cod hdomDefeq.right hconvBody
              have htot := (TypeEqR.ofDefEq hdefeqW).trans (hpiDom.trans hpiCod)
              have hpiEq : Ctx.pi (cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) (Nat.add_assoc (ι.nparams + f.val) dDepth (arity' + 1)).symm)
                    (NestedTarget.sortExpr S' f.val (dDepth + (arity' + 1)) tgt
                      (fun i => cast (congrArg (Expr ζ₀ ι.nlevels) (Nat.add_assoc (ι.nparams + f.val) dDepth (arity' + 1))) (idxs i))))
                    (tele.map (.step .refl)) =
                  .forallE domRep' (Ctx.pi (cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) (Nat.add_assoc (ι.nparams + f.val) (dDepth + 1) arity').symm)
                    (NestedTarget.sortExpr S' f.val (dDepth + 1 + arity') tgt
                      (fun i => cast (congrArg (Expr ζ₀ ι.nlevels) (Nat.add_assoc (ι.nparams + f.val) (dDepth + 1) arity')) (idxs' i))))
                    (tele'.map (.step .refl))) := by
                have hgen : ∀ (d₁ d₂ : Nat) (hd12 : d₁ = d₂) (m₁ m₂ : Nat) (hm1 : m₁ = ι.nparams + f.val + d₁)
                    (hm2 : m₂ = ι.nparams + f.val + d₂) (hm12 : m₁ = m₂)
                    (Δ' : Ctx ζ₀ ι.nlevels (ι.nparams + f.val + dDepth + 1) m₁)
                    (is' : Fin (NestedTarget.nindices S' tgt) → Expr ζ₀ ι.nlevels m₁),
                    Ctx.pi (cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) hm2.symm)
                      (NestedTarget.sortExpr S' f.val d₂ tgt
                        (fun i => cast (congrArg (Expr ζ₀ ι.nlevels) hm2) (cast (congrArg (Expr ζ₀ ι.nlevels) hm12) (is' i)))))
                      (((Ctx.nil.snoc dom₀) ++ cast (congrArg (Ctx ζ₀ ι.nlevels (ι.nparams + f.val + dDepth + 1)) hm12) Δ').map (.step .refl)) =
                    .forallE (dom₀.map (.step .refl))
                      (Ctx.pi (cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) hm1.symm)
                        (NestedTarget.sortExpr S' f.val d₁ tgt
                          (fun i => cast (congrArg (Expr ζ₀ ι.nlevels) hm1) (is' i))))
                        (Δ'.map (.step .refl))) := by
                  intro d₁ d₂ hd12 m₁ m₂ hm1 hm2 hm12 Δ' is'
                  subst hd12; subst hm12
                  rw [Ctx.map_append]
                  exact ctx_pi_cons (dom₀.map (.step .refl)) (Δ'.map (.step .refl)) _
                rw [hdomEq]
                exact hgen (dDepth + 1 + arity') (dDepth + (arity' + 1)) (by omega)
                  (ι.nparams + f.val + (dDepth + 1) + arity') (ι.nparams + f.val + dDepth + (arity' + 1))
                  (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _) hEqEnd tele' idxs'
              rw [hpiEq]
              exact htot
            · intro hlive
              obtain ⟨htwf', hbl'⟩ := hlive' hlive
              have hdomOK : I.LevelOK ⟦rlDom⟧ := hbl' rlDom List.mem_cons_self
              have htwf : TeleWFNoRec E₀ I I.LevelOK curΓ (tele.map (.step .refl)) := by
                have hgen : ∀ (m₁ m₂ : Nat) (hm12 : m₁ = m₂)
                    (Δ' : Ctx ζ₀ ι.nlevels (ι.nparams + f.val + dDepth + 1) m₁),
                    TeleWFNoRec E₀ I I.LevelOK (curΓ.snoc (dom₀.map (.step .refl))) (Δ'.map (.step .refl)) →
                    TeleWFNoRec E₀ I I.LevelOK curΓ
                      (((Ctx.nil.snoc dom₀) ++ cast (congrArg (Ctx ζ₀ ι.nlevels (ι.nparams + f.val + dDepth + 1)) hm12) Δ').map (.step .refl)) := by
                  intro m₁ m₂ hm12 Δ' hΔ'
                  subst hm12
                  rw [Ctx.map_append]
                  have hdomDef : DefeqNoRec E₀ I curΓ (dom₀.map (.step .refl)) (dom₀.map (.step .refl)) (.sort ⟦rlDom⟧) := by
                    rw [← hdomEq]; exact hdomDefeq.right
                  exact teleWFNoRec_cons ⟨⟦rlDom⟧, hdomOK, hdomDef⟩ hΔ'
                exact hgen _ _ hEqEnd tele' (hdomEq ▸ htwf')
              exact ⟨htwf, fun r hr => hbl' r (List.mem_cons_of_mem _ hr)⟩
            · have hteleMap : tele.map (.step (sig := .inductive ι) .refl) =
                  (Ctx.nil.snoc domRep') ++
                    cast (congrArg (Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + f.val + dDepth + 1)) hEqEnd)
                      (tele'.map (.step .refl)) := by
                dsimp only [tele]
                have hgen : ∀ (m₁ m₂ : Nat) (hm : m₁ = m₂)
                    (Δ' : Ctx ζ₀ ι.nlevels (ι.nparams + f.val + dDepth + 1) m₁),
                    (((Ctx.nil.snoc dom₀) ++ cast (congrArg (Ctx ζ₀ ι.nlevels (ι.nparams + f.val + dDepth + 1)) hm) Δ').map (.step (sig := .inductive ι) .refl)) =
                    (Ctx.nil.snoc (dom₀.map (.step (sig := .inductive ι) .refl))) ++
                      cast (congrArg (Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + f.val + dDepth + 1)) hm)
                        (Δ'.map (.step .refl)) := by
                  intro m₁ m₂ hm Δ'; subst hm; rw [Ctx.map_append]; rfl
                rw [hdomEq]
                exact hgen _ _ hEqEnd tele'
              rw [hteleMap]
              exact ktele_denotes_cons hdomRepDen hteleInfo'
            · obtain ⟨hisSz, hisDen⟩ := hidxInfo'
              refine ⟨hisSz, fun i => ?_⟩
              have hmapCast : (idxs i).map (.step (sig := .inductive ι) .refl) =
                  cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) hEqEnd)
                    ((idxs' i).map (.step .refl)) := by
                have hgen : ∀ (m₁ m₂ : Nat) (hm : m₁ = m₂) (e : Expr ζ₀ ι.nlevels m₁),
                    (cast (congrArg (Expr ζ₀ ι.nlevels) hm) e).map (.step (sig := .inductive ι) .refl) =
                    cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) hm) (e.map (.step .refl)) := by
                  intro m₁ m₂ hm e; subst hm; rfl
                exact hgen _ _ hEqEnd (idxs' i)
              rw [hmapCast]
              exact kexpr_denotes_cast hEqEnd (hisDen i)
            · intro huse k' htgt
              have hty' := hidxTy' huse k' htgt
              have hgen : ∀ (m₁ m₂ : Nat) (hm : m₁ = m₂) (hge₁ : ι.nparams ≤ m₁)
                  (Δ' : Ctx ζ₀ ι.nlevels (ι.nparams + f.val + dDepth + 1) m₁)
                  (is' : Fin (NestedTarget.nindices S' tgt) → Expr ζ₀ ι.nlevels m₁),
                  NestedTarget.IdxEqNoRec S' hge₁ ((curΓ.snoc domRep') ++ Δ'.map (.step (sig := .inductive ι) .refl)) (.inr k')
                    (fun i => (is' (i.cast (congrArg (NestedTarget.nindices S') htgt.symm))).map (.step .refl))
                    (fun i => (is' (i.cast (congrArg (NestedTarget.nindices S') htgt.symm))).map (.step .refl)) →
                  NestedTarget.IdxEqNoRec S' (by omega)
                    (curΓ ++ (((Ctx.nil.snoc dom₀) ++ cast (congrArg (Ctx ζ₀ ι.nlevels (ι.nparams + f.val + dDepth + 1)) hm) Δ').map (.step (sig := .inductive ι) .refl)))
                    (.inr k')
                    (fun i => (cast (congrArg (Expr ζ₀ ι.nlevels) hm)
                      (is' (i.cast (congrArg (NestedTarget.nindices S') htgt.symm)))).map (.step .refl))
                    (fun i => (cast (congrArg (Expr ζ₀ ι.nlevels) hm)
                      (is' (i.cast (congrArg (NestedTarget.nindices S') htgt.symm)))).map (.step .refl)) := by
                intro m₁ m₂ hm hge₁ Δ' is' hIn
                subst hm
                simp only [cast_eq]
                rw [Ctx.map_append]
                have hctxEq : curΓ ++ ((Ctx.nil.snoc dom₀).map (.step (sig := .inductive ι) .refl) ++ Δ'.map (.step (sig := .inductive ι) .refl)) =
                    (curΓ.snoc domRep') ++ Δ'.map (.step (sig := .inductive ι) .refl) := by
                  change curΓ ++ (Ctx.nil.snoc (dom₀.map (.step (sig := .inductive ι) .refl)) ++ Δ'.map (.step (sig := .inductive ι) .refl)) = _
                  rw [← hdomEq, ← ctx_append_snoc_assoc]
                rw [hctxEq]; exact hIn
              exact hgen _ _ hEqEnd (by omega) tele' idxs' hty'
      | ind p s' ls' ps' is' =>
        dsimp only at h
        by_cases hpEq : p = kE₀.size
        · subst hpEq
          simp only [beq_self_eq_true, ↓reduceIte] at h
          split at h; swap; cases h
          rename_i hcond
          cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          obtain ⟨⟨⟨⟨hsLt, hlsEq⟩, hpsEq⟩, hnoIs⟩, hblOK⟩ := hcond
          cases hwDen with
          | @ind _ _ _ _ _ _ _ _ rlsW psW hs isW hlu hls hdls hps hdp his hdi =>
            have hluSelf := hkE₀.size ▸ hlu
            simp only [Sigs.lookup, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hluSelf
            obtain ⟨hιEq, hηEq⟩ := hluSelf
            cases hιEq
            have hη : _ = Head.here := eq_of_heq hηEq.symm
            subst hη
            have his₀ := fun i : Fin (ι.nindices ⟨s', hs⟩) =>
              kExprNoOcc_denotes_map (hdi i) (hkE₀.size ▸ kExprArrAll_get hnoIs i.val (his.symm ▸ i.isLt))
            have hlsId : (fun j => (⟦rlsW j⟧ : Level ι.nlevels)) = Level.param := by
              funext j
              have hdj : FLevel.Denotes (ls'[j.val]'(hls.symm ▸ j.isLt)) (.param j) := by
                have h1 : ls'[j.val]'(hls.symm ▸ j.isLt) = .param j.val := by
                  simp [hlsEq, FLevel.params]
                rw [h1]; exact .param j.isLt
              rw [FLevel.denotes_unique (hdls j) hdj]; rfl
            have hpsId : psW = (fun q : Fin ι.nparams => Expr.var ⟨q.val, by omega⟩) := by
              funext q
              have hq := hdp q
              have hqv : ps'[q.val]'(hps.symm ▸ q.isLt) = .bvar (kI.params.size + f.val + dDepth - 1 - q.val) := by
                simp [hpsEq]
              rw [hqv] at hq
              generalize heq : psW q = ep at hq ⊢
              cases hq with
              | bvar _ => congr 1; ext; dsimp; have := hHdr.params.size; have := q.isLt; omega
            refine ⟨0, .nil, .inl ⟨s', hs⟩, fun i => (his₀ i).choose,
              fun j => j.elim0, ?_, fun _ => ⟨.nil, fun r hr => ?_⟩, rfl,
              ⟨by simp, fun _ hj => by omega⟩, ⟨his, fun i => by
                rw [← (his₀ i).choose_spec.2]; exact hdi i⟩,
              fun _ _ htgt => by cases htgt⟩
            · have hEqSort : Expr.ind .here ⟨s', hs⟩ (fun j => ⟦rlsW j⟧) psW isW =
                  NestedTarget.sortExpr S' f.val (dDepth + 0) (.inl ⟨s', hs⟩) (fun i => (his₀ i).choose) := by
                simp only [NestedTarget.sortExpr, hlsId, hpsId]
                congr 1
                funext i; exact (his₀ i).choose_spec.2
              simpa [Ctx.pi, hEqSort] using TypeEqR.ofDefEq hdefeqW
            · obtain ⟨fl, hflMem, hflDen⟩ : ∃ fl ∈ binderLevels, FLevel.Denotes fl r := by
                clear hblOK
                induction hbl with
                | nil => cases hr
                | cons h1 _ ihb =>
                  rcases List.mem_cons.mp hr with rfl | hr'
                  · exact ⟨_, List.mem_cons_self, h1⟩
                  · obtain ⟨fl, hm, hd⟩ := ihb hr'
                    exact ⟨fl, List.mem_cons_of_mem _ hm, hd⟩
              have hle := List.all_eq_true.mp hblOK fl hflMem
              obtain ⟨rlI, hrlI, hIeq⟩ := hHdr.level
              change Level.imax ⟦r⟧ I.level ≤ I.level
              rw [← hIeq]
              exact kLevelLe_sound (hHdr.nlevelsEq ▸ hle) (.imax hflDen hrlI) hrlI
        · simp only [beq_iff_eq, hpEq, ↓reduceIte] at h
          exact checkPosFieldType_sound_ind_other hE₀ hkE₀ hHdr hSlen hSDen useSemEq hΓ hctx hbl
            (noRecWhnfType_noProj hw').2 hwDen hdefeqW hpEq h
      | _ => cases h

/-- Soundness of `checkPosOrdFields`: given `EnvWF E₀`, `KEnv.Denotes kE₀ E₀`, header/graph/state/
ordinary-field denotations, well-formed outer parameter context, and typed state parameters,
acceptance partitions ordinary fields into avoiding predecessor-convertible non-child fields and
certified `NestedPosField` child fields with `PosFieldInfo` correspondence and (when `useSemEq = true`)
container-target index typing. -/
private theorem checkPosOrdFields_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {kE₀ : KEnv} {kI : KInductive} {fuel : Nat}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I)
    (hIParamsWF : CtxWFR (E₀.snoc (.inductive I)) .noRec (I.params.map (.step .refl)))
    {nStates : Nat} {S : List PosState} {S' : Fin nStates → NestedState E₀ I}
    (hSlen : S.length = nStates)
    (hSDen : ∀ k : Fin nStates, PosState.Denotes E₀ I (S[k.val]'(hSlen.symm ▸ k.isLt)) (S' k))
    (useSemEq : Bool)
    {st : PosState} {st' : NestedState E₀ I} (hst : PosState.Denotes E₀ I st st')
    (hparamsDefeq : ∀ q : Fin st'.sig.nparams,
      DefeqNoRec E₀ I (I.params.map (.step .refl)) (st'.params q) (st'.params q)
        (((E₀.snoc (.inductive I)).get (.there st'.head)).block.paramType st'.levels st'.params q))
    {c : Fin (st'.sig.nctors st'.sort)} {ords : Array KField}
    {childFields : List Nat} {childInfos : List (Nat × PosFieldInfo)}
    (hordSz : ords.size = (st'.sig.ctors st'.sort c).nfields)
    (hordDen : ∀ f : Fin (st'.sig.ctors st'.sort c).nfields,
      KExpr.Denotes E₀ st'.sig.nlevels (st'.sig.nparams + f.val)
        (ords[f.val]'(hordSz.symm ▸ f.isLt)).type
        (((E₀.get st'.head).block.ctors st'.sort c).ordinary f).type)
    (h : checkPosOrdFields fuel kE₀ kI S useSemEq st ords = .ok (childFields, childInfos)) :
    let isChild : Fin (st'.sig.ctors st'.sort c).nfields → Bool := fun f => childFields.contains f.val
    (∀ f, isChild f = true → f.val ∈ childFields) ∧
    (∀ f, isChild f = false →
      ∃ ty₀ : Expr ζ₀ ι.nlevels (ι.nparams + f.val),
        TypeEqNoRec E₀ I (st'.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt))
          (st'.substParams (((E₀.get st'.head).block.ctors st'.sort c).ordinary f).type)
          (ty₀.map (.step .refl)) ∧
        ty₀.avoidsVar (childAvoidMask (ι := ι) isChild f.val 0 (Nat.le_of_lt f.isLt)) = true) ∧
    (∀ f, isChild f = true →
      ∃ info : PosFieldInfo,
        childInfos.find? (fun p => p.1 == f.val) = some (f.val, info) ∧
        ∃ pf : NestedPosField (E₀ := E₀) (I := I) S' st' c isChild f,
          PosFieldMatches S' st' c f pf info ∧
          (useSemEq = true → PosFieldIdxTyped S' st' c f pf)) := by
  unfold checkPosOrdFields at h
  let nOrd := (st'.sig.ctors st'.sort c).nfields
  have hgo : ∀ (f : Nat) (hf : f ≤ nOrd) (ordCtx : Array KExpr) (cur : List Nat)
      (curInfos : List (Nat × PosFieldInfo)),
      (∀ q ∈ cur, q < f) →
      CtxWFR (E₀.snoc (.inductive I)) .noRec (st'.ctorOrdCtx c f hf) →
      KTele.Denotes (E₀.snoc (.inductive I)) ι.nlevels 0 (ι.nparams + f) ordCtx (st'.ctorOrdCtx c f hf) →
      (∀ g : Fin nOrd, g.val < f →
        let isCh : Fin nOrd → Bool := fun x => cur.contains x.val
        (isCh g = false →
          ∃ ty₀ : Expr ζ₀ ι.nlevels (ι.nparams + g.val),
            TypeEqNoRec E₀ I (st'.ctorOrdCtx c g.val (Nat.le_of_lt g.isLt))
              (st'.substParams (((E₀.get st'.head).block.ctors st'.sort c).ordinary g).type)
              (ty₀.map (.step .refl)) ∧
            ty₀.avoidsVar (childAvoidMask (ι := ι) isCh g.val 0 (Nat.le_of_lt g.isLt)) = true) ∧
        (isCh g = true →
          ∃ info : PosFieldInfo,
            curInfos.find? (fun p => p.1 == g.val) = some (g.val, info) ∧
            ∃ pf : NestedPosField (E₀ := E₀) (I := I) S' st' c isCh g,
              PosFieldMatches S' st' c g pf info ∧
              (useSemEq = true → PosFieldIdxTyped S' st' c g pf))) →
      checkPosOrdFields.go fuel kE₀ kI S useSemEq st ords f ordCtx cur curInfos = .ok (childFields, childInfos) →
      (∀ g : Fin nOrd,
        let isCh : Fin nOrd → Bool := fun x => childFields.contains x.val
        (isCh g = false →
          ∃ ty₀ : Expr ζ₀ ι.nlevels (ι.nparams + g.val),
            TypeEqNoRec E₀ I (st'.ctorOrdCtx c g.val (Nat.le_of_lt g.isLt))
              (st'.substParams (((E₀.get st'.head).block.ctors st'.sort c).ordinary g).type)
              (ty₀.map (.step .refl)) ∧
            ty₀.avoidsVar (childAvoidMask (ι := ι) isCh g.val 0 (Nat.le_of_lt g.isLt)) = true) ∧
        (isCh g = true →
          ∃ info : PosFieldInfo,
            childInfos.find? (fun p => p.1 == g.val) = some (g.val, info) ∧
            ∃ pf : NestedPosField (E₀ := E₀) (I := I) S' st' c isCh g,
              PosFieldMatches S' st' c g pf info ∧
              (useSemEq = true → PosFieldIdxTyped S' st' c g pf))) := by
    intro f
    induction hrem : nOrd - f generalizing f with
    | zero =>
      intro hf ordCtx cur curInfos _ _ _ hprev hcall g
      unfold checkPosOrdFields.go at hcall
      have hge : ¬ (f < ords.size) := by omega
      simp only [hge, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at hcall
      obtain ⟨rfl, rfl⟩ := hcall
      exact hprev g (by omega)
    | succ d ih =>
      intro hf ordCtx cur curInfos hltCur hΓ hctx hprev hcall
      unfold checkPosOrdFields.go at hcall
      have hfLt : f < ords.size := by omega
      simp only [hfLt, ↓reduceDIte] at hcall
      let fFin : Fin nOrd := ⟨f, by omega⟩
      let args := st.params.map (·.lift 0 f) ++ Array.ofFn (fun q : Fin f => KExpr.bvar (f - 1 - q.val))
      let ty := ords[f].type.instSubst st.levels args 0
      have htyDen : KExpr.Denotes (E₀.snoc (.inductive I)) ι.nlevels (ι.nparams + f) ty
          (st'.substParams (((E₀.get st'.head).block.ctors st'.sort c).ordinary fFin).type) :=
        hst.substParams (hordDen fFin)
      have hctx' : KTele.Denotes (E₀.snoc (.inductive I)) ι.nlevels 0 (ι.nparams + (f + 1))
          (ordCtx.push ty) (st'.ctorOrdCtx c (f + 1) (by omega)) := by
        rw [ctorOrdCtx_snoc st' c f (by omega)]
        exact hctx.snoc htyDen
      have hnotIn : f ∉ cur := fun hm => Nat.lt_irrefl f (hltCur f hm)
      have hcfCur : ∀ g : Fin nOrd, cur.contains g.val = true → g.val < f → g.val ∈ cur :=
        fun g hg _ => List.contains_iff_mem.mp hg
      by_cases hfast : (kExprNoOcc kE₀.size ty && kExprAvoidsFields cur f 0 ty) = true
      · rw [ite_eq_left hfast] at hcall
        simp only [Bool.and_eq_true] at hfast
        obtain ⟨uSelf, hself⟩ := nestedState_ord_self_defeq hE₀ hparamsDefeq c (f := fFin) hΓ
        have hΓ' : CtxWFR (E₀.snoc (.inductive I)) .noRec (st'.ctorOrdCtx c (f + 1) (by omega)) := by
          rw [ctorOrdCtx_snoc st' c f (by omega)]
          exact .snoc hΓ ⟨uSelf, hself⟩
        refine ih (f + 1) (by omega) (by omega) (ordCtx.push ty) cur curInfos
          (fun q hq => Nat.lt_trans (hltCur q hq) (Nat.lt_succ_self f)) hΓ' hctx' (fun g hg => ?_) hcall
        by_cases hgf : g.val < f
        · exact hprev g hgf
        · have hgEq : g = fFin := Fin.ext (show g.val = f by omega)
          subst hgEq
          have hcfF : cur.contains fFin.val = false := by
            cases hc : cur.contains fFin.val with
            | false => rfl
            | true => exact absurd (List.contains_iff_mem.mp hc) hnotIn
          refine ⟨fun _ => ?_, fun hT => by dsimp only at hT; rw [hcfF] at hT; cases hT⟩
          obtain ⟨ty₀, hty₀Den, hty₀Eq⟩ := kExprNoOcc_denotes_map htyDen (hkE₀.size ▸ hfast.1)
          have hav := kExprAvoidsFields_denotes (Nat.le_of_lt fFin.isLt) hcfCur hty₀Den
            (kExprNoOcc_noProj hfast.1) hfast.2
          exact ⟨ty₀, hty₀Eq ▸ TypeEqR.ofDefEq hself, hav⟩
      · rw [ite_eq_right hfast] at hcall
        cases hw : noRecWhnfType kE₀ kI kI.nlevels fuel ordCtx ty with
        | none => rw [hw] at hcall; cases hcall
        | some res =>
          rcases res with ⟨ty', uTy⟩
          rw [hw] at hcall; dsimp only at hcall
          have hw' : noRecWhnfType kE₀ kI ι.nlevels fuel ordCtx ty = some (ty', uTy) := hHdr.nlevelsEq ▸ hw
          obtain ⟨t', w', rl, htDen, hwDen, _, hdefeq⟩ := noRecWhnfType_sound hE₀ hkE₀ hHdr hΓ hctx hw'
          have htEq : t' = st'.substParams (((E₀.get st'.head).block.ctors st'.sort c).ordinary fFin).type :=
            KExpr.Denotes.unique_of_noProj (noRecWhnfType_noProj hw').1 htDen htyDen
          subst htEq
          have hΓ' : CtxWFR (E₀.snoc (.inductive I)) .noRec (st'.ctorOrdCtx c (f + 1) (by omega)) := by
            rw [ctorOrdCtx_snoc st' c f (by omega)]
            exact .snoc hΓ ⟨_, hdefeq.left⟩
          split at hcall
          · rename_i hnonChild
            refine ih (f + 1) (by omega) (by omega) (ordCtx.push ty) cur curInfos
              (fun q hq => Nat.lt_trans (hltCur q hq) (Nat.lt_succ_self f)) hΓ' hctx' (fun g hg => ?_) hcall
            by_cases hgf : g.val < f
            · exact hprev g hgf
            · have hgEq : g = fFin := Fin.ext (show g.val = f by omega)
              subst hgEq
              have hcfF : cur.contains fFin.val = false := by
                cases hc : cur.contains fFin.val with
                | false => rfl
                | true => exact absurd (List.contains_iff_mem.mp hc) hnotIn
              refine ⟨fun _ => ?_, fun hT => by dsimp only at hT; rw [hcfF] at hT; cases hT⟩
              simp only [Bool.and_eq_true] at hnonChild
              obtain ⟨ty₀, hty₀Den, hty₀Eq⟩ := kExprNoOcc_denotes_map hwDen (hkE₀.size ▸ hnonChild.1)
              have hav := kExprAvoidsFields_denotes (Nat.le_of_lt fFin.isLt) hcfCur hty₀Den
                (kExprNoOcc_noProj hnonChild.1) hnonChild.2
              exact ⟨ty₀, hty₀Eq ▸ TypeEqR.ofDefEq hdefeq, hav⟩
          · cases hpos : checkPosFieldType fuel kE₀ kI S useSemEq f cur 0 ordCtx List.nil ty with
            | error _ => rw [hpos] at hcall; cases hcall
            | «ok» info =>
            rw [hpos] at hcall
            refine ih (f + 1) (by omega) (by omega) (ordCtx.push ty) (f :: cur) ((f, info) :: curInfos)
              (fun q hq => by
                rcases List.mem_cons.mp hq with hqf | hq'
                · subst hqf; exact Nat.lt_succ_self q
                · exact Nat.lt_trans (hltCur q hq') (Nat.lt_succ_self f))
              hΓ' hctx' (fun g hg => ?_) hcall
            by_cases hgf : g.val < f
            · have hmaskEq : ∀ extra,
                  childAvoidMask (ι := ι) (fun x : Fin nOrd => (f :: cur).contains x.val) g.val extra (Nat.le_of_lt g.isLt) =
                  childAvoidMask (ι := ι) (fun x : Fin nOrd => cur.contains x.val) g.val extra (Nat.le_of_lt g.isLt) := by
                intro extra; funext v
                simp only [childAvoidMask]
                split
                · split
                  · have hne : v.val - ι.nparams ≠ f := by omega
                    simp [hne]
                  · rfl
                · rfl
              have hmemEq : (f :: cur).contains g.val = cur.contains g.val := by
                simp [Nat.ne_of_lt hgf]
              obtain ⟨hnc, hch⟩ := hprev g hgf
              refine ⟨fun hF => ?_, fun hT => ?_⟩
              · dsimp only at hF
                rw [hmemEq] at hF
                obtain ⟨ty₀, hconv, hav⟩ := hnc hF
                exact ⟨ty₀, hconv, by rw [hmaskEq 0]; exact hav⟩
              · dsimp only at hT
                rw [hmemEq] at hT
                obtain ⟨infoG, hfindG, pf, hmatchG, hidxG⟩ := hch hT
                have hne : (f == g.val) = false := beq_false_of_ne (Nat.ne_of_gt hgf)
                refine ⟨infoG, by simp [List.find?, hne, hfindG], {
                  arity := pf.arity
                  tele := pf.tele
                  teleAvoids := fun j => by rw [hmaskEq j.val]; exact pf.teleAvoids j
                  target := pf.target
                  indices := pf.indices
                  conv := pf.conv
                  teleSmall := pf.teleSmall
                }, hmatchG, fun huse k' htgt => hidxG huse k' htgt⟩
            · have hgEq : g = fFin := Fin.ext (show g.val = f by omega)
              subst hgEq
              have hcfT : (f :: cur).contains fFin.val = true := by simp [fFin]
              refine ⟨fun hF => (by dsimp only at hF; rw [hcfT] at hF; cases hF), fun _ => ?_⟩
              have hcfCons : ∀ x : Fin nOrd, (f :: cur).contains x.val = true → x.val < fFin.val → x.val ∈ cur := by
                intro x hx hlt
                have hm := List.contains_iff_mem.mp hx
                rcases List.mem_cons.mp hm with hxf | hxc
                · omega
                · exact hxc
              obtain ⟨arity, tele, tgt, idxs, hteleAv, hconv, hlive, htgtInfo, hteleInfo, hidxInfo, hidxTy⟩ :=
                checkPosFieldType_sound hE₀ hkE₀ hHdr hSlen hSDen useSemEq hcfCons
                  (dDepth := 0) hΓ hctx htyDen .nil hpos
              let pf : NestedPosField (E₀ := E₀) (I := I) S' st' c (fun x => (f :: cur).contains x.val) fFin := {
                arity := arity
                tele := tele
                teleAvoids := fun j => by
                  have h := hteleAv j
                  have hcast : ∀ (n₁ n₂ : Nat) (h12 : n₁ = n₂) (e : Expr ζ₀ ι.nlevels n₁) (p₁ : Var n₁ → Bool) (p₂ : Var n₂ → Bool),
                      (∀ v : Var n₁, p₁ v = p₂ (v.cast h12)) →
                      (cast (congrArg (Expr ζ₀ ι.nlevels) h12) e).avoidsVar p₂ = e.avoidsVar p₁ := by
                    intro n₁ n₂ h12 e p₁ p₂ hp; subst h12; have : p₁ = p₂ := funext hp; subst this; rfl
                  rw [hcast _ _ (Nat.add_assoc (ι.nparams + fFin.val) 0 j.val) (tele.proj j)
                    (childAvoidMask (ι := ι) (fun x => (f :: cur).contains x.val) fFin.val j.val (Nat.le_of_lt fFin.isLt))
                    (childAvoidMask (ι := ι) (fun x => (f :: cur).contains x.val) fFin.val (0 + j.val) (Nat.le_of_lt fFin.isLt))
                    (fun v => by simp [childAvoidMask])] at h
                  exact h
                target := tgt
                indices := idxs
                conv := by
                  have hEq : cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) (Nat.add_assoc (ι.nparams + fFin.val) 0 arity).symm)
                      (NestedTarget.sortExpr S' fFin.val (0 + arity) tgt
                        (fun i => cast (congrArg (Expr ζ₀ ι.nlevels) (Nat.add_assoc (ι.nparams + fFin.val) 0 arity)) (idxs i))) =
                      NestedTarget.sortExpr S' fFin.val arity tgt idxs := by
                    have hgen : ∀ (a₁ a₂ : Nat) (h12 : a₁ = a₂) (is : Fin (NestedTarget.nindices S' tgt) → Expr ζ₀ ι.nlevels (ι.nparams + fFin.val + a₁)),
                        cast (congrArg (Expr (ζ₀.snoc (.inductive ι)) ι.nlevels) (by rw [h12]))
                          (NestedTarget.sortExpr S' fFin.val a₂ tgt
                            (fun i => cast (congrArg (Expr ζ₀ ι.nlevels) (by rw [h12])) (is i))) =
                        NestedTarget.sortExpr S' fFin.val a₁ tgt is := by
                      intro a₁ a₂ h12 is; subst h12; rfl
                    exact hgen arity (0 + arity) (Nat.zero_add arity).symm idxs
                  rwa [hEq] at hconv
                teleSmall := fun hl => (hlive hl).1
              }
              refine ⟨info, by simp [List.find?, fFin], pf, ⟨htgtInfo, hteleInfo, hidxInfo⟩, hidxTy⟩
  have hall := hgo 0 (Nat.zero_le _) kI.params List.nil List.nil (fun _ h => nomatch h)
    (by rw [ctorOrdCtx_zero]; exact hIParamsWF)
    (by rw [ctorOrdCtx_zero]; exact hHdr.params.map (.step .refl))
    (fun g hg => absurd hg (Nat.not_lt_zero _)) h
  exact ⟨fun _ h => List.contains_iff_mem.mp h, fun f hf => (hall f).1 hf, fun f hf => (hall f).2 hf⟩

/-- State metadata extracted during Pass 1 of `checkNestedConsistency_sound`. -/
private structure StateData {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (kE₀ : KEnv) (st : PosState) (st' : NestedState E₀ I) where
  kIa : KInductive
  hlt : st.cPos < kE₀.size
  hget : kE₀[st.cPos] = .«inductive» kIa
  hdenA : KInductive.Denotes E₀ st'.head kIa (E₀.get st'.head).block
  hstDen : PosState.Denotes E₀ I st st'
  hnp : ∀ q (hq : q < st.params.size), st.params[q].noProj = true
  hparamsDefeq : ∀ q, DefeqNoRec E₀ I (I.params.map (.step .refl)) (st'.params q) (st'.params q)
    (((E₀.snoc (.inductive I)).get (.there st'.head)).block.paramType st'.levels st'.params q)

private theorem ktele_castEnd {ζ : Sigs} {E : Env ζ} {ℓ a b₁ b₂ : Nat} (hb : b₁ = b₂)
    {xs : Array KExpr} {Δ : Ctx ζ ℓ a b₁}
    (h : KTele.Denotes E ℓ a b₁ xs Δ) :
    KTele.Denotes E ℓ a b₂ xs (Δ.castEnd hb) := by
  subst hb; exact h

private theorem ctxwf_castEnd {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ b₁ b₂ : Nat} (hb : b₁ = b₂)
    {Γ : Ctx ζ ℓ 0 b₁} (h : CtxWFR E K Γ) : CtxWFR E K (Γ.castEnd hb) := by
  subst hb; exact h

end Metalean.Checker.Value
