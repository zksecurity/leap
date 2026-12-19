/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.Syntax
public import Metalean.Checker.Value.Projection
public import Metalean.Checker.Acceleration.Operations
public import Metalean.Checker.Fast.Acceleration.Operations
import Metalean.Typing.Map

/-!
# Accelerated Primitives and Internal `PUnit` Metadata (`KAccel`)

Provides pure, read-only environment metadata `KAccel` recording:
1. Optional internal `PUnit` seed position (`punitPos?`) for generalized derived projections.
2. Optional `Nat`, `Bool`, and `String` literal positions (`natPos?`, `boolPos?`, `strPos?`).
3. Optional positions of the 14 verified binary `Nat` operations (`add`, `sub`, `mul`, `pow`,
   `beq`, `ble`, `div`, `mod`, `gcd`, `land`, `lor`, `xor`, `shiftLeft`, `shiftRight`).

`KAccel.Valid` ties every populated position to its logical denotation (`PUnit.block`, `Nat.sig`,
`Bool.sig`, `Expr.strLit` typing, and `Acceleration.NatOpEq` / `BoolOpEq`), is preserved across
arbitrary environment extensions (`KAccel.Valid.snoc`, including nested inductives), and imports
certificates directly from `Fast.Accel` (`KAccel.ofFastAccel_valid`).
-/

@[expose] public section

namespace Metalean.Checker.Value

open Metalean.Checker.Acceleration (NatOpEq BoolOpEq)

/-- Positions and result type needed to type and elaborate `String` literals via `Expr.strLit`. -/
structure KStrAccel where
  pos : KStrPos
  stringType : KExpr
  deriving Inhabited

/-- Pure read-only table of recognized accelerated primitives and internal `PUnit` seed. -/
structure KAccel where
  punitPos? : Option Nat := none
  natPos? : Option Nat := none
  boolPos? : Option Nat := none
  strPos? : Option KStrAccel := none
  addPos? : Option Nat := none
  subPos? : Option Nat := none
  mulPos? : Option Nat := none
  powPos? : Option Nat := none
  beqPos? : Option Nat := none
  blePos? : Option Nat := none
  divPos? : Option Nat := none
  modPos? : Option Nat := none
  gcdPos? : Option Nat := none
  landPos? : Option Nat := none
  lorPos? : Option Nat := none
  xorPos? : Option Nat := none
  shlPos? : Option Nat := none
  shrPos? : Option Nat := none
  deriving Inhabited

/-- Semantic validity of `KStrAccel` in a logical environment `E`. -/
inductive KStrAccel.Valid {ζ : Sigs} (E : Env ζ) (sa : KStrAccel) : Prop where
  | mk
      (ηNat : Head ζ (.inductive Nat.sig))
      (hNat : ζ.lookup sa.pos.natPos = some ⟨.inductive Nat.sig, ηNat⟩)
      (ηList : Head ζ (.inductive List.sig))
      (hList : ζ.lookup sa.pos.listPos = some ⟨.inductive List.sig, ηList⟩)
      (hListBlock : (E.get ηList).block = List.block)
      (ηChar : Head ζ (.inductive Char.sig))
      (hChar : ζ.lookup sa.pos.charPos = some ⟨.inductive Char.sig, ηChar⟩)
      (hCharLevel : (E.get ηChar).block.level = .succ .zero)
      (ηOfNat : Head ζ (.const .def 0))
      (hOfNat : ζ.lookup sa.pos.charOfNatPos = some ⟨.const .def 0, ηOfNat⟩)
      (hOfNatTy : E[.nil] ⊢ (.const ηOfNat ![] : Expr ζ 0 0) : .forallE (.nat ηNat) (.char ηChar))
      (ηOfList : Head ζ (.const .def 0))
      (hOfList : ζ.lookup sa.pos.stringOfListPos = some ⟨.const .def 0, ηOfList⟩)
      (strTy : Expr ζ 0 0)
      (hStrTyDen : KExpr.Denotes E 0 0 sa.stringType strTy)
      (strLevel : Level 0)
      (hStrTySort : E[.nil] ⊢ strTy : .sort strLevel)
      (hOfListTy : E[.nil] ⊢ (.const ηOfList ![] : Expr ζ 0 0) :
        .forallE (.list ηList .zero (.char ηChar)) strTy.wk)

private theorem list_block_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) :
    (List.block (ζ := ζ₁)).map pre = List.block (ζ := ζ₂) := by
  simp only [Inductive.map, List.block]
  congr 1
  · funext s c
    cases s with | mk sv hs =>
    cases c with | mk cv hc =>
    have hsv : sv = 0 := by omega
    subst hsv
    match cv, hc with
    | 0, _ =>
      simp only [List.nilDecl, Ctor.map]
      congr 1 <;> (funext f; exact f.elim0)
    | 1, _ =>
      simp only [List.consDecl, Ctor.map]
      congr 1
      · funext f; rcases f with ⟨fv, hf⟩
        match fv, hf with
        | 0, _ =>
          simp only [RecField.map]
          congr 1; funext i; exact i.elim0
      · funext f; exact f.elim0
  · funext a; exact a.elim0

private theorem punit_block_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) :
    (PUnit.block (ζ := ζ₁)).map pre = PUnit.block (ζ := ζ₂) := by
  simp only [Inductive.map, PUnit.block]
  congr 1
  · funext s c
    cases s with | mk sv hs =>
    cases c with | mk cv hc =>
    have hsv : sv = 0 := by omega
    have hcv : cv = 0 := by omega
    subst hsv; subst hcv
    simp only [PUnit.ctorDecl, Ctor.map]
    congr 1 <;> (funext f; exact f.elim0)
  · funext a; exact a.elim0

private theorem kExpr_denotes_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ℓ k : Nat} {e : KExpr} {e' : Expr ζ₁ ℓ k}
    (h : KExpr.Denotes E₁ ℓ k e e') :
    KExpr.Denotes E₂ ℓ k e (e'.map pre.sigs) := by
  induction h with
  | bvar hlt => exact .bvar hlt
  | sort hl => exact .sort hl
  | const hlu hsz hls => exact .const (Env.lookup_map pre hlu) hsz hls
  | head hd =>
    simpa only [Expr.wkClosed_map, HeadSpec.term_map] using KExpr.Denotes.head (hd.map pre)
  | ind hs hlu hls hdls hps _ his _ ihps ihis =>
    exact .ind hs (Env.lookup_map pre hlu) hls hdls hps ihps his ihis
  | ctor hs hc hlu hls hdls hps _ hfds _ hrec _ ihps ihfds ihrec =>
    exact .ctor hs hc (Env.lookup_map pre hlu) hls hdls hps ihps hfds ihfds hrec ihrec
  | recr hlu hs hls hdls hdl hps _ hms _ hmins _ his _ _ ihps ihms ihmins ihis ihmaj =>
    exact .recr (Env.lookup_map pre hlu) hs hls hdls hdl hps ihps hms ihms hmins ihmins his ihis ihmaj
  | quot hlu hl _ _ ihα ihr => exact .quot (Env.lookup_map pre hlu) hl ihα ihr
  | quotMk hlu hl _ _ _ ihα ihr iha => exact .quotMk (Env.lookup_map pre hlu) hl ihα ihr iha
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

theorem KStrAccel.Valid.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {sa : KStrAccel} (hv : sa.Valid E₁) : sa.Valid E₂ := by
  obtain ⟨ηNat, hNat, ηList, hList, hListBlock, ηChar, hChar, hCharLevel,
    ηOfNat, hOfNat, hOfNatTy, ηOfList, hOfList, strTy, hStrTyDen, strLevel, hStrTySort, hOfListTy⟩ := hv
  refine .mk (ηNat.map pre.sigs) (Env.lookup_map pre hNat)
    (ηList.map pre.sigs) (Env.lookup_map pre hList) ?_
    (ηChar.map pre.sigs) (Env.lookup_map pre hChar) ?_
    (ηOfNat.map pre.sigs) (Env.lookup_map pre hOfNat) ?_
    (ηOfList.map pre.sigs) (Env.lookup_map pre hOfList)
    (strTy.map pre.sigs) (kExpr_denotes_map pre hStrTyDen) strLevel ?_ ?_
  · have h1 := Env.get_map pre ηList
    have h2 : (E₂.get (ηList.map pre.sigs)).block = (E₁.get ηList).block.map pre.sigs := by
      cases he : E₁.get ηList; rw [he] at h1; exact congrArg Entry.block h1
    rw [h2, hListBlock, list_block_map]
  · have h1 := Env.get_map pre ηChar
    have h2 : (E₂.get (ηChar.map pre.sigs)).block = (E₁.get ηChar).block.map pre.sigs := by
      cases he : E₁.get ηChar; rw [he] at h1; exact congrArg Entry.block h1
    rw [h2, Inductive.map]; exact hCharLevel
  · simpa [Expr.nat, Expr.char, Fin.fun_vecEmpty] using hOfNatTy.map pre
  · simpa using hStrTySort.map pre
  · simpa [Expr.list, Expr.char, Fin.fun_vecEmpty, Fin.const_fin_one] using hOfListTy.map pre

/-- Semantic validity of one binary `Nat → Nat → Nat` accelerated op position. -/
def NatOpValid {ζ : Sigs} (E : Env ζ) (natPos? opPos? : Option Nat) (f : Nat → Nat → Nat) : Prop :=
  ∀ p, opPos? = some p →
    ∃ (natP : Nat) (ηNat : Head ζ (.inductive Nat.sig)) (kind : ConstKind) (ηOp : Head ζ (.const kind 0)),
      natPos? = some natP ∧
      ζ.lookup natP = some ⟨.inductive Nat.sig, ηNat⟩ ∧
      ζ.lookup p = some ⟨.const kind 0, ηOp⟩ ∧
      NatOpEq E ηNat ηOp f

/-- Semantic validity of one binary `Nat → Nat → Bool` accelerated op position. -/
def BoolOpValid {ζ : Sigs} (E : Env ζ) (natPos? boolPos? opPos? : Option Nat)
    (f : Nat → Nat → Bool) : Prop :=
  ∀ p, opPos? = some p →
    ∃ (natP boolP : Nat) (ηNat : Head ζ (.inductive Nat.sig)) (ηBool : Head ζ (.inductive Bool.sig))
      (kind : ConstKind) (ηOp : Head ζ (.const kind 0)),
      natPos? = some natP ∧
      boolPos? = some boolP ∧
      ζ.lookup natP = some ⟨.inductive Nat.sig, ηNat⟩ ∧
      ζ.lookup boolP = some ⟨.inductive Bool.sig, ηBool⟩ ∧
      ζ.lookup p = some ⟨.const kind 0, ηOp⟩ ∧
      BoolOpEq E ηNat ηBool ηOp f

theorem NatOpValid.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {natPos? opPos? : Option Nat} {f : Nat → Nat → Nat}
    (h : NatOpValid E₁ natPos? opPos? f) : NatOpValid E₂ natPos? opPos? f := by
  intro p hp
  obtain ⟨natP, ηNat, kind, ηOp, hnatP, hluNat, hluOp, heq⟩ := h p hp
  exact ⟨natP, ηNat.map pre.sigs, kind, ηOp.map pre.sigs, hnatP,
    Env.lookup_map pre hluNat, Env.lookup_map pre hluOp, heq.map pre⟩

theorem BoolOpValid.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {natPos? boolPos? opPos? : Option Nat} {f : Nat → Nat → Bool}
    (h : BoolOpValid E₁ natPos? boolPos? opPos? f) : BoolOpValid E₂ natPos? boolPos? opPos? f := by
  intro p hp
  obtain ⟨natP, boolP, ηNat, ηBool, kind, ηOp, hnatP, hboolP, hluNat, hluBool, hluOp, heq⟩ := h p hp
  exact ⟨natP, boolP, ηNat.map pre.sigs, ηBool.map pre.sigs, kind, ηOp.map pre.sigs, hnatP, hboolP,
    Env.lookup_map pre hluNat, Env.lookup_map pre hluBool, Env.lookup_map pre hluOp, heq.map pre⟩

/-- Semantic validity of `KAccel` in a logical environment `E`. -/
structure KAccel.Valid {ζ : Sigs} (E : Env ζ) (ka : KAccel) : Prop where
  punit : ∀ p, ka.punitPos? = some p →
    ∃ ηU : Head ζ (.inductive PUnit.sig),
      ζ.lookup p = some ⟨.inductive PUnit.sig, ηU⟩ ∧ (E.get ηU).block = PUnit.block
  nat : ∀ p, ka.natPos? = some p →
    ∃ ηNat : Head ζ (.inductive Nat.sig), ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩
  bool : ∀ p, ka.boolPos? = some p →
    ∃ ηBool : Head ζ (.inductive Bool.sig), ζ.lookup p = some ⟨.inductive Bool.sig, ηBool⟩
  str : ∀ sp, ka.strPos? = some sp → sp.Valid E
  add : NatOpValid E ka.natPos? ka.addPos? Nat.add
  sub : NatOpValid E ka.natPos? ka.subPos? Nat.sub
  mul : NatOpValid E ka.natPos? ka.mulPos? Nat.mul
  pow : NatOpValid E ka.natPos? ka.powPos? Nat.pow
  beq : BoolOpValid E ka.natPos? ka.boolPos? ka.beqPos? Nat.beq
  ble : BoolOpValid E ka.natPos? ka.boolPos? ka.blePos? Nat.ble
  div : NatOpValid E ka.natPos? ka.divPos? Nat.div
  mod : NatOpValid E ka.natPos? ka.modPos? Nat.mod
  gcd : NatOpValid E ka.natPos? ka.gcdPos? Nat.gcd
  land : NatOpValid E ka.natPos? ka.landPos? Nat.land
  lor : NatOpValid E ka.natPos? ka.lorPos? Nat.lor
  xor : NatOpValid E ka.natPos? ka.xorPos? Nat.xor
  shl : NatOpValid E ka.natPos? ka.shlPos? Nat.shiftLeft
  shr : NatOpValid E ka.natPos? ka.shrPos? Nat.shiftRight

theorem KAccel.Valid.empty {ζ : Sigs} (E : Env ζ) : KAccel.Valid E {} where
  punit _ h := nomatch h
  nat _ h := nomatch h
  bool _ h := nomatch h
  str _ h := nomatch h
  add _ h := nomatch h
  sub _ h := nomatch h
  mul _ h := nomatch h
  pow _ h := nomatch h
  beq _ h := nomatch h
  ble _ h := nomatch h
  div _ h := nomatch h
  mod _ h := nomatch h
  gcd _ h := nomatch h
  land _ h := nomatch h
  lor _ h := nomatch h
  xor _ h := nomatch h
  shl _ h := nomatch h
  shr _ h := nomatch h

theorem KAccel.Valid.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ka : KAccel} (h : ka.Valid E₁) : ka.Valid E₂ where
  punit p hp := by
    obtain ⟨ηU, hlu, hblk⟩ := h.punit p hp
    refine ⟨ηU.map pre.sigs, Env.lookup_map pre hlu, ?_⟩
    have h1 := Env.get_map pre ηU
    have h2 : (E₂.get (ηU.map pre.sigs)).block = (E₁.get ηU).block.map pre.sigs := by
      cases he : E₁.get ηU; rw [he] at h1; exact congrArg Entry.block h1
    rw [h2, hblk, punit_block_map]
  nat p hp := by
    obtain ⟨ηNat, hlu⟩ := h.nat p hp
    exact ⟨ηNat.map pre.sigs, Env.lookup_map pre hlu⟩
  bool p hp := by
    obtain ⟨ηBool, hlu⟩ := h.bool p hp
    exact ⟨ηBool.map pre.sigs, Env.lookup_map pre hlu⟩
  str sp hsp := (h.str sp hsp).map pre
  add := h.add.map pre
  sub := h.sub.map pre
  mul := h.mul.map pre
  pow := h.pow.map pre
  beq := h.beq.map pre
  ble := h.ble.map pre
  div := h.div.map pre
  mod := h.mod.map pre
  gcd := h.gcd.map pre
  land := h.land.map pre
  lor := h.lor.map pre
  xor := h.xor.map pre
  shl := h.shl.map pre
  shr := h.shr.map pre

/-- Pure expansion of a `String` literal into its underlying `String.ofList (List.cons ...)` `KExpr`. -/
def KStrPos.expandCharList (sp : KStrPos) : List Char → KExpr
  | [] => .ctor sp.listPos 0 0 #[.zero] #[.ind sp.charPos 0 #[] #[] #[]] #[] #[]
  | c :: cs =>
    .ctor sp.listPos 0 1 #[.zero] #[.ind sp.charPos 0 #[] #[] #[]]
      #[.app (.const sp.charOfNatPos #[]) (.natLit sp.natPos c.toNat)]
      #[sp.expandCharList cs]

/-- Pure expansion of a `String` literal into `String.ofList [Char.ofNat c₁, ...]`. -/
def KStrPos.expand (sp : KStrPos) (str : String) : KExpr :=
  .app (.const sp.stringOfListPos #[]) (sp.expandCharList str.toList)

theorem KStrPos.expandCharList_denotes {ζ : Sigs} {E : Env ζ} {ℓ k : Nat} {sp : KStrPos}
    {ηNat : Head ζ (.inductive Nat.sig)}
    {ηList : Head ζ (.inductive List.sig)}
    {ηChar : Head ζ (.inductive Char.sig)}
    {ηOfNat : Head ζ (.const .def 0)}
    (hNat : ζ.lookup sp.natPos = some ⟨.inductive Nat.sig, ηNat⟩)
    (hList : ζ.lookup sp.listPos = some ⟨.inductive List.sig, ηList⟩)
    (hChar : ζ.lookup sp.charPos = some ⟨.inductive Char.sig, ηChar⟩)
    (hOfNat : ζ.lookup sp.charOfNatPos = some ⟨.const .def 0, ηOfNat⟩)
    (cs : List Char) :
    KExpr.Denotes E ℓ k (sp.expandCharList cs) (Expr.charList ηNat ηList ηChar ηOfNat cs) := by
  have hcharDen : KExpr.Denotes E ℓ k (.ind sp.charPos 0 #[] #[] #[]) (Expr.char ηChar) := by
    have := KExpr.Denotes.ind (E := E) (ℓ := ℓ) (k := k) (s := 0) (fls := #[]) (fps := #[]) (fis := #[])
      (rls := ![]) (ps' := ![]) (is' := ![]) (by decide) hChar rfl (fun j => j.elim0) rfl (fun p => p.elim0)
      rfl (fun i => i.elim0)
    simpa [Expr.char, Fin.fun_vecEmpty] using this
  induction cs with
  | nil =>
    rw [Expr.charList_nil]
    have h := KExpr.Denotes.ctor (E := E) (ℓ := ℓ) (k := k) (ι := List.sig) (s := 0) (c := 0)
      (fls := #[.zero]) (fps := #[.ind sp.charPos 0 #[] #[] #[]]) (ffds := #[]) (frecFds := #[])
      (rls := fun _ => .zero) (ps' := ![Expr.char ηChar]) (fds' := ![]) (recFds' := ![])
      (by decide) (by decide) hList rfl
      (fun j => match j with | ⟨0, _⟩ => .zero)
      rfl (fun p => match p with | ⟨0, _⟩ => hcharDen)
      rfl (fun f => f.elim0) rfl (fun r => r.elim0)
    have hlv : (fun _ : Fin List.sig.nlevels => (⟦RawLevel.zero⟧ : Level ℓ)) = ![Level.zero] := by
      funext ⟨j, hj⟩; match j, hj with | 0, _ => rfl
    simpa [expandCharList, Expr.char, hlv] using h
  | cons c cs ih =>
    rw [Expr.charList_cons]
    have hofNat : KExpr.Denotes E ℓ k (.const sp.charOfNatPos #[]) (.const ηOfNat ![]) := by
      have := KExpr.Denotes.const (E := E) (ℓ := ℓ) (k := k) (fls := #[]) (rls := ![])
        hOfNat rfl (fun j => j.elim0)
      simpa [Fin.fun_vecEmpty] using this
    have h := KExpr.Denotes.ctor (E := E) (ℓ := ℓ) (k := k) (ι := List.sig) (s := 0) (c := 1)
      (fls := #[.zero]) (fps := #[.ind sp.charPos 0 #[] #[] #[]])
      (ffds := #[.app (.const sp.charOfNatPos #[]) (.natLit sp.natPos c.toNat)])
      (frecFds := #[sp.expandCharList cs])
      (rls := fun _ => .zero) (ps' := ![Expr.char ηChar])
      (fds' := ![.app (.const ηOfNat ![]) (Expr.natLit ηNat c.toNat)])
      (recFds' := ![Expr.charList ηNat ηList ηChar ηOfNat cs])
      (by decide) (by decide) hList rfl
      (fun j => match j with | ⟨0, _⟩ => .zero)
      rfl (fun p => match p with | ⟨0, _⟩ => hcharDen)
      rfl (fun f => match f with | ⟨0, _⟩ => .app hofNat (.natLit hNat))
      rfl (fun r => match r with | ⟨0, _⟩ => ih)
    have hlv : (fun _ : Fin List.sig.nlevels => (⟦RawLevel.zero⟧ : Level ℓ)) = ![Level.zero] := by
      funext ⟨j, hj⟩; match j, hj with | 0, _ => rfl
    simpa [expandCharList, Expr.char, hlv] using h

theorem KStrPos.expand_denotes {ζ : Sigs} {E : Env ζ} {ℓ k : Nat} {sp : KStrPos}
    {ηNat : Head ζ (.inductive Nat.sig)}
    {ηList : Head ζ (.inductive List.sig)}
    {ηChar : Head ζ (.inductive Char.sig)}
    {ηOfNat ηOfList : Head ζ (.const .def 0)}
    (hNat : ζ.lookup sp.natPos = some ⟨.inductive Nat.sig, ηNat⟩)
    (hList : ζ.lookup sp.listPos = some ⟨.inductive List.sig, ηList⟩)
    (hChar : ζ.lookup sp.charPos = some ⟨.inductive Char.sig, ηChar⟩)
    (hOfNat : ζ.lookup sp.charOfNatPos = some ⟨.const .def 0, ηOfNat⟩)
    (hOfList : ζ.lookup sp.stringOfListPos = some ⟨.const .def 0, ηOfList⟩)
    (str : String) :
    KExpr.Denotes E ℓ k (sp.expand str) (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str) := by
  have hofList : KExpr.Denotes E ℓ k (.const sp.stringOfListPos #[]) (.const ηOfList ![]) := by
    have := KExpr.Denotes.const (E := E) (ℓ := ℓ) (k := k) (fls := #[]) (rls := ![])
      hOfList rfl (fun j => j.elim0)
    simpa [Fin.fun_vecEmpty] using this
  exact .app hofList (sp.expandCharList_denotes hNat hList hChar hOfNat str.toList)

/-- Fast O(1) check whether `pos` is one of the 14 recognized accelerated binary `Nat` ops. -/
def KAccel.isBinOp (ka : KAccel) (pos : Nat) : Bool :=
  ka.addPos? == some pos || ka.subPos? == some pos || ka.mulPos? == some pos ||
  ka.powPos? == some pos || ka.beqPos? == some pos || ka.blePos? == some pos ||
  ka.divPos? == some pos || ka.modPos? == some pos || ka.gcdPos? == some pos ||
  ka.landPos? == some pos || ka.lorPos? == some pos || ka.xorPos? == some pos ||
  ka.shlPos? == some pos || ka.shrPos? == some pos

/-- Pure binary `Nat` operation evaluator for `whnfM`: returns `some (inl (natPos, res))`
for a `Nat → Nat → Nat` op, or `some (inr (boolPos, res))` for `Nat.beq` / `Nat.ble`. -/
def KAccel.evalBinOp (ka : KAccel) (pos a b : Nat) : Option (Sum (Nat × Nat) (Nat × Bool)) :=
  if ka.addPos? == some pos then ka.natPos?.map (fun np => .inl (np, Nat.add a b))
  else if ka.subPos? == some pos then ka.natPos?.map (fun np => .inl (np, Nat.sub a b))
  else if ka.mulPos? == some pos then ka.natPos?.map (fun np => .inl (np, Nat.mul a b))
  else if ka.powPos? == some pos then ka.natPos?.map (fun np => .inl (np, Nat.pow a b))
  else if ka.beqPos? == some pos then ka.boolPos?.map (fun bp => .inr (bp, Nat.beq a b))
  else if ka.blePos? == some pos then ka.boolPos?.map (fun bp => .inr (bp, Nat.ble a b))
  else if ka.divPos? == some pos then ka.natPos?.map (fun np => .inl (np, Nat.div a b))
  else if ka.modPos? == some pos then ka.natPos?.map (fun np => .inl (np, Nat.mod a b))
  else if ka.gcdPos? == some pos then ka.natPos?.map (fun np => .inl (np, Nat.gcd a b))
  else if ka.landPos? == some pos then ka.natPos?.map (fun np => .inl (np, Nat.land a b))
  else if ka.lorPos? == some pos then ka.natPos?.map (fun np => .inl (np, Nat.lor a b))
  else if ka.xorPos? == some pos then ka.natPos?.map (fun np => .inl (np, Nat.xor a b))
  else if ka.shlPos? == some pos then ka.natPos?.map (fun np => .inl (np, Nat.shiftLeft a b))
  else if ka.shrPos? == some pos then ka.natPos?.map (fun np => .inl (np, Nat.shiftRight a b))
  else none

/-- Soundness of `KAccel.evalBinOp`: every hit produces a logically definitionally equal
`Nat` or `Bool` literal for `Expr.op₂ ηOp (Expr.natLit ηNat a) (Expr.natLit ηNat b)`. -/
theorem KAccel.evalBinOp_sound {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {ka : KAccel} (hka : ka.Valid E) {pos natP a b : Nat}
    {ηNat : Head ζ (.inductive Nat.sig)} {kind : ConstKind} {ηOp : Head ζ (.const kind 0)}
    (hluNat : ζ.lookup natP = some ⟨.inductive Nat.sig, ηNat⟩)
    (hluOp : ζ.lookup pos = some ⟨.const kind 0, ηOp⟩)
    {out : Sum (Nat × Nat) (Nat × Bool)}
    (h : ka.evalBinOp pos a b = some out) :
    match out with
    | .inl (natP', r) =>
      ∃ ηNat' : Head ζ (.inductive Nat.sig),
        ζ.lookup natP' = some ⟨.inductive Nat.sig, ηNat'⟩ ∧
        (natP' = natP → E[Γ] ⊢ Expr.op₂ ηOp (Expr.natLit ηNat a) (Expr.natLit ηNat b) ≡
          Expr.natLit ηNat' r : Expr.nat ηNat)
    | .inr (boolP', r) =>
      ∃ ηBool : Head ζ (.inductive Bool.sig),
        ζ.lookup boolP' = some ⟨.inductive Bool.sig, ηBool⟩ ∧
        (ka.natPos? = some natP →
          E[Γ] ⊢ Expr.op₂ ηOp (Expr.natLit ηNat a) (Expr.natLit ηNat b) ≡
            Expr.boolLit ηBool r : Expr.bool ηBool) := by
  have hnat : ∀ {opPos? : Option Nat} {f : Nat → Nat → Nat},
      NatOpValid E ka.natPos? opPos? f →
      (opPos? == some pos) = true →
      ka.natPos?.map (fun np => Sum.inl (np, f a b)) = some out →
      match out with
      | .inl (natP', r) =>
        ∃ ηNat' : Head ζ (.inductive Nat.sig),
          ζ.lookup natP' = some ⟨.inductive Nat.sig, ηNat'⟩ ∧
          (natP' = natP → E[Γ] ⊢ Expr.op₂ ηOp (Expr.natLit ηNat a) (Expr.natLit ηNat b) ≡
            Expr.natLit ηNat' r : Expr.nat ηNat)
      | .inr _ => False := by
    intro opPos? f hv hop hmap
    obtain ⟨natP0, ηNat0, kind0, ηOp0, hnatP0, hluNat0, hluOp0, heq0⟩ := hv pos (beq_iff_eq.mp hop)
    rw [hnatP0] at hmap
    simp only [Option.map_some, Option.some.injEq] at hmap
    subst hmap
    refine ⟨ηNat0, hluNat0, fun hEq => ?_⟩
    subst hEq
    cases Option.some.inj (hluNat0.symm.trans hluNat)
    cases Option.some.inj (hluOp0.symm.trans hluOp)
    exact heq0 Γ a b
  have hbool : ∀ {opPos? : Option Nat} {f : Nat → Nat → Bool},
      BoolOpValid E ka.natPos? ka.boolPos? opPos? f →
      (opPos? == some pos) = true →
      ka.boolPos?.map (fun bp => Sum.inr (bp, f a b)) = some out →
      match out with
      | .inl _ => False
      | .inr (boolP', r) =>
        ∃ ηBool : Head ζ (.inductive Bool.sig),
          ζ.lookup boolP' = some ⟨.inductive Bool.sig, ηBool⟩ ∧
          (ka.natPos? = some natP →
            E[Γ] ⊢ Expr.op₂ ηOp (Expr.natLit ηNat a) (Expr.natLit ηNat b) ≡
              Expr.boolLit ηBool r : Expr.bool ηBool) := by
    intro opPos? f hv hop hmap
    obtain ⟨natP0, boolP0, ηNat0, ηBool0, kind0, ηOp0, hnatP0, hboolP0, hluNat0, hluBool0, hluOp0, heq0⟩ :=
      hv pos (beq_iff_eq.mp hop)
    rw [hboolP0] at hmap
    simp only [Option.map_some, Option.some.injEq] at hmap
    subst hmap
    refine ⟨ηBool0, hluBool0, fun hnp => ?_⟩
    obtain rfl := Option.some.inj (hnatP0.symm.trans hnp)
    cases Option.some.inj (hluNat0.symm.trans hluNat)
    cases Option.some.inj (hluOp0.symm.trans hluOp)
    exact heq0 Γ a b
  unfold KAccel.evalBinOp at h
  by_cases h1 : (ka.addPos? == some pos) = true
  · simp only [h1, ↓reduceIte] at h
    have hr := hnat hka.add h1 (by simpa using h)
    cases out with | inl p => exact hr | inr _ => exact hr.elim
  simp only [h1] at h
  by_cases h2 : (ka.subPos? == some pos) = true
  · simp only [h2, ↓reduceIte] at h
    have hr := hnat hka.sub h2 (by simpa using h)
    cases out with | inl p => exact hr | inr _ => exact hr.elim
  simp only [h2] at h
  by_cases h3 : (ka.mulPos? == some pos) = true
  · simp only [h3, ↓reduceIte] at h
    have hr := hnat hka.mul h3 (by simpa using h)
    cases out with | inl p => exact hr | inr _ => exact hr.elim
  simp only [h3] at h
  by_cases h4 : (ka.powPos? == some pos) = true
  · simp only [h4, ↓reduceIte] at h
    have hr := hnat hka.pow h4 (by simpa using h)
    cases out with | inl p => exact hr | inr _ => exact hr.elim
  simp only [h4] at h
  by_cases h5 : (ka.beqPos? == some pos) = true
  · simp only [h5, ↓reduceIte] at h
    have hr := hbool hka.beq h5 h
    cases out with | inl _ => exact hr.elim | inr p => exact hr
  simp only [h5] at h
  by_cases h6 : (ka.blePos? == some pos) = true
  · simp only [h6, ↓reduceIte] at h
    have hr := hbool hka.ble h6 h
    cases out with | inl _ => exact hr.elim | inr p => exact hr
  simp only [h6] at h
  by_cases h7 : (ka.divPos? == some pos) = true
  · simp only [h7, ↓reduceIte] at h
    have hr := hnat hka.div h7 (by simpa using h)
    cases out with | inl p => exact hr | inr _ => exact hr.elim
  simp only [h7] at h
  by_cases h8 : (ka.modPos? == some pos) = true
  · simp only [h8, ↓reduceIte] at h
    have hr := hnat hka.mod h8 (by simpa using h)
    cases out with | inl p => exact hr | inr _ => exact hr.elim
  simp only [h8] at h
  by_cases h9 : (ka.gcdPos? == some pos) = true
  · simp only [h9, ↓reduceIte] at h
    have hr := hnat hka.gcd h9 (by simpa using h)
    cases out with | inl p => exact hr | inr _ => exact hr.elim
  simp only [h9] at h
  by_cases h10 : (ka.landPos? == some pos) = true
  · simp only [h10, ↓reduceIte] at h
    have hr := hnat hka.land h10 (by simpa using h)
    cases out with | inl p => exact hr | inr _ => exact hr.elim
  simp only [h10] at h
  by_cases h11 : (ka.lorPos? == some pos) = true
  · simp only [h11, ↓reduceIte] at h
    have hr := hnat hka.lor h11 (by simpa using h)
    cases out with | inl p => exact hr | inr _ => exact hr.elim
  simp only [h11] at h
  by_cases h12 : (ka.xorPos? == some pos) = true
  · simp only [h12, ↓reduceIte] at h
    have hr := hnat hka.xor h12 (by simpa using h)
    cases out with | inl p => exact hr | inr _ => exact hr.elim
  simp only [h12] at h
  by_cases h13 : (ka.shlPos? == some pos) = true
  · simp only [h13, ↓reduceIte] at h
    have hr := hnat hka.shl h13 (by simpa using h)
    cases out with | inl p => exact hr | inr _ => exact hr.elim
  simp only [h13] at h
  by_cases h14 : (ka.shrPos? == some pos) = true
  · simp only [h14, ↓reduceIte] at h
    have hr := hnat hka.shr h14 (by simpa using h)
    cases out with | inl p => exact hr | inr _ => exact hr.elim
  simp only [h14] at h
  cases h

/-- Import verified `Fast.Accel` op positions into `KAccel` when `natPos?`/`boolPos?` agree. -/
def KAccel.mergeFastAccel (ka : KAccel) {F : Fast.FEnv} (accel : Fast.Accel F) : KAccel :=
  let takeNat {f : Nat → Nat → Nat} (cur : Option Nat) (op? : Option (Fast.NatOp F f)) : Option Nat :=
    match op? with
    | some op => if ka.natPos? == some op.nat then some op.pos else cur
    | none => cur
  let takeBool {f : Nat → Nat → Bool} (cur : Option Nat) (op? : Option (Fast.BoolOp F f)) : Option Nat :=
    match op? with
    | some op =>
      if ka.natPos? == some op.nat && ka.boolPos? == some op.bool then some op.pos else cur
    | none => cur
  { ka with
    addPos? := takeNat ka.addPos? accel.Nat_add?
    subPos? := takeNat ka.subPos? accel.Nat_sub?
    mulPos? := takeNat ka.mulPos? accel.Nat_mul?
    powPos? := takeNat ka.powPos? accel.Nat_pow?
    beqPos? := takeBool ka.beqPos? accel.Nat_beq?
    blePos? := takeBool ka.blePos? accel.Nat_ble?
    divPos? := takeNat ka.divPos? accel.Nat_div?
    modPos? := takeNat ka.modPos? accel.Nat_mod?
    gcdPos? := takeNat ka.gcdPos? accel.Nat_gcd?
    landPos? := takeNat ka.landPos? accel.Nat_land?
    lorPos? := takeNat ka.lorPos? accel.Nat_lor?
    xorPos? := takeNat ka.xorPos? accel.Nat_xor?
    shlPos? := takeNat ka.shlPos? accel.Nat_shiftLeft?
    shrPos? := takeNat ka.shrPos? accel.Nat_shiftRight? }

private theorem takeNat_valid {ζ : Sigs} {E : Env ζ} {F : Fast.FEnv}
    (hF : Fast.FEnv.Denotes F E) (hE : EnvWF E)
    {natPos? cur : Option Nat} {f : Nat → Nat → Nat} {op? : Option (Fast.NatOp F f)}
    (hcur : NatOpValid E natPos? cur f) :
    NatOpValid E natPos?
      (match op? with
        | some op => if natPos? == some op.nat then some op.pos else cur
        | none => cur) f := by
  cases op? with
  | none => exact hcur
  | some op =>
    dsimp only
    by_cases hnat : (natPos? == some op.nat) = true
    · simp only [hnat, ↓reduceIte]
      intro p hp
      obtain rfl := Option.some.inj hp
      obtain ⟨_, hnatSig⟩ := op.spec.natSig
      obtain ⟨_, _, hopDef⟩ := op.spec.opDef
      obtain ⟨ηNat, hluNat, _⟩ := hF.inductive hnatSig
      obtain ⟨kind, ηOp, hluOp, _⟩ := Fast.FEnv.Denotes.constType (E := ⟨ζ, E⟩) hopDef rfl hF
      exact ⟨op.nat, ηNat, kind, ηOp, beq_iff_eq.mp hnat, hluNat, hluOp,
        op.spec.eq hF hE hluNat hluOp⟩
    · simp only [hnat]; exact hcur

private theorem takeBool_valid {ζ : Sigs} {E : Env ζ} {F : Fast.FEnv}
    (hF : Fast.FEnv.Denotes F E) (hE : EnvWF E)
    {natPos? boolPos? cur : Option Nat} {f : Nat → Nat → Bool} {op? : Option (Fast.BoolOp F f)}
    (hcur : BoolOpValid E natPos? boolPos? cur f) :
    BoolOpValid E natPos? boolPos?
      (match op? with
        | some op =>
          if natPos? == some op.nat && boolPos? == some op.bool then some op.pos else cur
        | none => cur) f := by
  cases op? with
  | none => exact hcur
  | some op =>
    dsimp only
    by_cases hcond : (natPos? == some op.nat && boolPos? == some op.bool) = true
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      intro p hp
      obtain rfl := Option.some.inj hp
      obtain ⟨_, hnatSig⟩ := op.spec.natSig
      obtain ⟨_, hboolSig⟩ := op.spec.boolSig
      obtain ⟨_, _, hopDef⟩ := op.spec.opDef
      obtain ⟨ηNat, hluNat, _⟩ := hF.inductive hnatSig
      obtain ⟨ηBool, hluBool, _⟩ := hF.inductive hboolSig
      obtain ⟨kind, ηOp, hluOp, _⟩ := Fast.FEnv.Denotes.constType (E := ⟨ζ, E⟩) hopDef rfl hF
      exact ⟨op.nat, op.bool, ηNat, ηBool, kind, ηOp, hcond.1, hcond.2, hluNat, hluBool, hluOp,
        op.spec.eq hF hE hluNat hluBool hluOp⟩
    · simp only [hcond]; exact hcur

/-- Soundness of importing verified `Fast.Accel` certificates into `KAccel`. -/
theorem KAccel.mergeFastAccel_valid {ζ : Sigs} {E : Env ζ} {F : Fast.FEnv}
    (hF : Fast.FEnv.Denotes F E) (hE : EnvWF E)
    {ka : KAccel} (hka : ka.Valid E) (accel : Fast.Accel F) :
    (ka.mergeFastAccel accel).Valid E where
  punit := hka.punit
  nat := hka.nat
  bool := hka.bool
  str := hka.str
  add := takeNat_valid hF hE hka.add
  sub := takeNat_valid hF hE hka.sub
  mul := takeNat_valid hF hE hka.mul
  pow := takeNat_valid hF hE hka.pow
  beq := takeBool_valid hF hE hka.beq
  ble := takeBool_valid hF hE hka.ble
  div := takeNat_valid hF hE hka.div
  mod := takeNat_valid hF hE hka.mod
  gcd := takeNat_valid hF hE hka.gcd
  land := takeNat_valid hF hE hka.land
  lor := takeNat_valid hF hE hka.lor
  xor := takeNat_valid hF hE hka.xor
  shl := takeNat_valid hF hE hka.shl
  shr := takeNat_valid hF hE hka.shr

end Metalean.Checker.Value
