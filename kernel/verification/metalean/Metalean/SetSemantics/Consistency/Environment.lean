/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Environment.Inductive.Model
public import Metalean.SetSemantics.Inductive.Nested
public import Metalean.SetSemantics.Environment.Quotient
public import Metalean.Typing.InstLevel
import Metalean.Typing.Map

@[expose] public section

universe u

namespace Metalean

open CategoryTheory ZFSet

variable {ζ : Sigs}

def atomBelow {sig : Sig} (previous : Atom ζ 0 → ZFSet.{u}) :
    (Atom (.snoc ζ sig) 0 → ZFSet.{u}) →
    Atom (.snoc ζ sig) 0 → ZFSet.{u} :=
  fun fresh a => match a.unstep sig with
    | some old => previous old
    | none => fresh a

/-- Public semantic properties shared by every modeled inductive block (ordinary or nested)
at level instantiation `ls`. -/
structure Inductive.PublicSound (E : Env ζ) (ε : Atom ζ 0 → ZFSet.{u})
    {ι : IndSig} (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) : Prop where
  rules : Inductive.RulesSound E ε η ls
  ordSmall : ∀ s c f, (E.get η).block.LevelOK (((E.get η).block.ctors s c).ordinary f).level
  recSmall : ∀ s c r, TeleWF E (E.get η).block.LevelOK
    ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele)
    (((E.get η).block.ctors s c).recursive r).tele
  emptySort : ∀ s, ι.nctors s = 0 → ∀ vps vis, ε (.ind η s ls vps vis) = ∅
  ctorPack : ∀ s c vps vfds vrecFds,
    let I := (E.get η).block
    I.level{ls}.eval ![] ≠ 0 →
    ε[![]] ⊨ Fin.append vps vfds : (I.params ++ (I.ctors s c).ordinaryTele){ls} →
    (∀ r, vrecFds r ∈ ε[Fin.append vps vfds]⟦
      ((I.ctors s c).recursive r).instantiatedType I η ls
        (fun p => .var (p.castAdd _)) Subst.id⟧) →
    ε (.ctor η s c ls vps vfds vrecFds) =
      entryValue (tagOf s c) (packFin vfds (tuple vrecFds))
  posDecode : ∀ s vps vis v,
    let I := (E.get η).block
    I.level{ls}.eval ![] ≠ 0 →
    ε[![]] ⊨ vps : I.params{ls} →
    v ∈ ε (.ind η s ls vps vis) →
    ∃ (c : Fin (ι.nctors s)) (vfds : Slots (ι.ctors s c).nfields)
      (vrecFds : Slots (ι.ctors s c).nrecFields),
      ε[![]] ⊨ Fin.append vps vfds : (I.params ++ (I.ctors s c).ordinaryTele){ls} ∧
      (∀ r, vrecFds r ∈ ε[Fin.append vps vfds]⟦
        ((I.ctors s c).recursive r).instantiatedType I η ls
          (fun p => .var (p.castAdd _)) Subst.id⟧) ∧
      (∀ i, ε[Fin.append vps vfds]⟦((I.ctors s c).targetIndices i){ls}⟧ = vis i) ∧
      v = entryValue (tagOf s c) (packFin vfds (tuple vrecFds))

theorem Ctor.ordinaryTele_map {ζ₁ ζ₂ : Sigs} {ι : IndSig} {s : Fin ι.nsorts}
    {csig : CtorSig ι.nsorts ι.nnested} (pre : ζ₁ ⟶ ζ₂) (c : Ctor ζ₁ ι s csig) :
    (c.map pre).ordinaryTele = c.ordinaryTele.map pre :=
  (Ctor.ordinaryTeleAux_map pre c csig.nfields le_rfl).symm

theorem Inductive.PublicSound.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
    {ι : IndSig} {η : Head ζ₁ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    (h : Inductive.PublicSound E₁ ε₁ η ls)
    (pre : E₁.as ⟶ E₂.as) (hatoms : AtomsMap pre.sigs ε₁ ε₂) :
    Inductive.PublicSound E₂ ε₂ (η.map pre.sigs) ls := by
  have hblk : (E₂.get (η.map pre.sigs)).block = (E₁.get η).block.map pre.sigs := by
    rw [Env.get_map pre, Entry.block_map]
  have hsemCtx {n : Nat} {Γ : Ctx ζ₁ 0 0 n} {γ : Slots n} :
      ε₂[![]] ⊨ γ : Γ.map pre.sigs ↔ ε₁[![]] ⊨ γ : Γ := by
    constructor <;> intro hctx v
    · have hv := hctx v
      rw [Ctx.get_map, Expr.denote_map pre.sigs hatoms] at hv
      exact hv
    · rw [Ctx.get_map, Expr.denote_map pre.sigs hatoms]
      exact hctx v
  have hrecTy {s c} (r : Fin (ι.ctors s c).nrecFields) (γ : Slots (ι.nparams + (ι.ctors s c).nfields)) :
      ε₂[γ]⟦((((E₁.get η).block.map pre.sigs).ctors s c).recursive r).instantiatedType
        ((E₁.get η).block.map pre.sigs) (η.map pre.sigs) ls (fun p => .var (p.castAdd _)) Subst.id⟧ =
      ε₁[γ]⟦(((E₁.get η).block.ctors s c).recursive r).instantiatedType
        (E₁.get η).block η ls (fun p => .var (p.castAdd _)) Subst.id⟧ := by
    have hmap : ((((E₁.get η).block.ctors s c).recursive r).instantiatedType
        (E₁.get η).block η ls (fun p => .var (p.castAdd _)) Subst.id).map pre.sigs =
        ((((E₁.get η).block.map pre.sigs).ctors s c).recursive r).instantiatedType
          ((E₁.get η).block.map pre.sigs) (η.map pre.sigs) ls (fun p => .var (p.castAdd _)) Subst.id := by
      simp [Inductive.map, Ctor.map, RecField.instantiatedType_map]
    rw [← hmap, Expr.denote_map pre.sigs hatoms]
  refine
    { rules := Inductive.RulesSound.map h.rules pre hatoms
      ordSmall := fun s c f => by simpa [hblk, Inductive.LevelOK, Inductive.map, Ctor.map, Field.map] using h.ordSmall s c f
      recSmall := fun s c r => by
        rw [hblk]
        have h' := TeleWF.map pre (h.recSmall s c r)
        rw [Ctx.map_append, ← Ctor.ordinaryTele_map] at h'
        exact h'
      emptySort := fun s h0 vps vis => (congrFun hatoms (.ind η s ls vps vis)).trans (h.emptySort s h0 vps vis)
      ctorPack := fun s c vps vfds vrecFds hnz hctx hrec => by
        rw [hblk] at hnz hctx hrec
        have hctx' : ε₁[![]] ⊨ Fin.append vps vfds : ((E₁.get η).block.params ++ ((E₁.get η).block.ctors s c).ordinaryTele){ls} := by
          apply hsemCtx.mp
          simpa [Inductive.map, Ctor.map, Ctor.ordinaryTele_map, Ctx.map_append, Ctx.map_instL] using hctx
        have hrec' : ∀ r, vrecFds r ∈ ε₁[Fin.append vps vfds]⟦
            (((E₁.get η).block.ctors s c).recursive r).instantiatedType
              (E₁.get η).block η ls (fun p => .var (p.castAdd _)) Subst.id⟧ :=
          fun r => hrecTy r _ ▸ hrec r
        exact (congrFun hatoms (.ctor η s c ls vps vfds vrecFds)).trans
          (h.ctorPack s c vps vfds vrecFds hnz hctx' hrec')
      posDecode := fun s vps vis v hnz hps hv => by
        rw [hblk] at hnz hps ⊢
        have hps' : ε₁[![]] ⊨ vps : (E₁.get η).block.params{ls} := by
          apply hsemCtx.mp
          simpa [Inductive.map, Ctx.map_instL] using hps
        have hv' : v ∈ ε₁ (.ind η s ls vps vis) := by
          rwa [← congrFun hatoms (.ind η s ls vps vis)]
        obtain ⟨c, vfds, vrecFds, hctx, hrec, htgt, hpack⟩ := h.posDecode s vps vis v hnz hps' hv'
        refine ⟨c, vfds, vrecFds, ?_, fun r => hrecTy r _ ▸ hrec r, fun i => ?_, hpack⟩
        · have hctx' := hsemCtx.mpr hctx
          simpa [Inductive.map, Ctor.map, Ctor.ordinaryTele_map, Ctx.map_append, Ctx.map_instL] using hctx'
        · simpa [Inductive.map, Ctor.map, ← Expr.map_instL, Expr.denote_map pre.sigs hatoms] using htgt i }

inductive Entry.Sound (pre : Env ζ) : {sig : Sig} → Entry ζ sig →
    (Atom (.snoc ζ sig) 0 → ZFSet.{u}) → Prop
  | axiom {nlevels : Nat} {type : Expr ζ nlevels 0} {ε}
    (mem : ∀ ls, ε (.const .here ls) ∈ ε[![]]⟦(type.map (.step .refl)){ls}⟧) :
    Sound pre (.axiom type) ε
  | opaque {nlevels : Nat} {type : Expr ζ nlevels 0} {ε}
    (mem : ∀ ls, ε (.const .here ls) ∈ ε[![]]⟦(type.map (.step .refl)){ls}⟧) :
    Sound pre (.opaque type) ε
  | def {nlevels : Nat} {type value : Expr ζ nlevels 0} {ε}
    (mem : ∀ ls, ε (.const .here ls) ∈ ε[![]]⟦(type.map (.step .refl)){ls}⟧)
    (unfolds : ∀ ls, ε (.const .here ls) = ε[![]]⟦(value.map (.step .refl)){ls}⟧) :
    Sound pre (.def type value) ε
  | inductive {ι : IndSig} {block : Inductive ζ ι} {ε}
    (sound : ∀ ls, ∃ w : InductiveModel.{u} ι,
      w.Sound (pre.snoc (.inductive block)) ε
        (block.map (.step .refl)) .here ls)
    (pub : ∀ ls, Inductive.PublicSound (pre.snoc (.inductive block)) ε .here ls) :
    Sound pre (.inductive block) ε
  | inductiveNested {ι : IndSig} {block : Inductive ζ ι} {ε}
    (hne : ι.nnested ≠ 0)
    (pub : ∀ ls, Inductive.PublicSound (pre.snoc (.inductive block)) ε .here ls) :
    Sound pre (.inductive block) ε
  | quot {qr : QuotRule} {eqHead : Head ζ (.inductive Eq.sig)} {ε}
    (sound : Quot.RulesSound (pre.snoc (.quot (qr := qr) eqHead)) ε .here) :
    Sound pre (.quot (qr := qr) eqHead) ε

theorem atomBelow.map {sig : Sig} (ε : Atom ζ 0 → ZFSet.{u})
    (fresh : Atom (.snoc ζ sig) 0 → ZFSet.{u}) :
    AtomsMap (.step .refl : ζ ⟶ ζ.snoc sig) ε (atomBelow ε fresh) := by
  funext a
  change atomBelow ε fresh (a.map (.step .refl)) = _
  rw [atomBelow, Atom.unstep_map_step]

inductive Env.Sound : {ζ : Sigs} → Env ζ → (Atom ζ 0 → ZFSet.{u}) → Prop
  | nil {ε} : Sound .nil ε
  | snoc {ζ : Sigs} {sig : Sig} {pre : Env ζ} {entry : Entry ζ sig}
    {ε : Atom ζ 0 → ZFSet.{u}} {fresh : Atom (.snoc ζ sig) 0 → ZFSet.{u}}
    (previous : Sound pre ε)
    (latest : Entry.Sound pre entry (atomBelow ε fresh)) :
    Sound (pre.snoc entry) (atomBelow ε fresh)

structure Env.Model (E : Env ζ) where
  atoms : Atom ζ 0 → ZFSet.{u}
  sound : E.Sound atoms

def Env.Model.nil : Model.{u} .nil := ⟨fun _ => ∅, .nil⟩

def Env.Model.snoc {pre : Env ζ} {sig : Sig} {entry : Entry ζ sig}
    (m : Model.{u} pre) (fresh : Atom (.snoc ζ sig) 0 → ZFSet.{u})
    (h : Entry.Sound pre entry (atomBelow m.atoms fresh)) : Model.{u} (pre.snoc entry) :=
  ⟨atomBelow m.atoms fresh, .snoc m.sound h⟩

theorem Env.Model.atomsMap_snoc {pre : Env ζ} {sig : Sig} {entry : Entry ζ sig}
    (m : Model.{u} pre) (fresh : Atom (.snoc ζ sig) 0 → ZFSet.{u})
    (h : Entry.Sound pre entry (atomBelow m.atoms fresh)) :
    AtomsMap (.step .refl : ζ ⟶ ζ.snoc sig) m.atoms (m.snoc fresh h).atoms :=
  atomBelow.map m.atoms fresh

theorem Env.Sound.constMem {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}} (h : Env.Sound E ε)
    {kind : ConstKind} {nlevels : Nat} (η : Head ζ (.const kind nlevels))
    (ls : Fin nlevels → Level 0) :
    ε (.const η ls) ∈ ε[![]]⟦(E.get η).constType{ls}⟧ := by
  induction h with
  | nil => nomatch η
  | @snoc ζ sig pre entry ε fresh previous latest ih =>
    cases η with
    | here =>
      cases latest with
      | «axiom» hmem => exact hmem ls
      | «opaque» hmem => exact hmem ls
      | «def» hmem _ => exact hmem ls
    | there η =>
      let step : pre.as ⟶ (pre.snoc entry).as := .step .refl
      have hatoms : AtomsMap step.sigs ε (atomBelow ε fresh) := atomBelow.map ε fresh
      change ε (.const η ls) ∈
        (atomBelow ε fresh)[![]]⟦((pre.get η).map step.sigs).constType{ls}⟧
      rw [show ((pre.get η).map step.sigs).constType = (pre.get η).constType.map step.sigs from
        (Entry.constTypeNatTrans _ _).naturality_apply step.sigs (pre.get η),
        ← Expr.map_instL, Expr.denote_map _ hatoms]
      exact ih η

theorem Env.Sound.defEq {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}} (h : Env.Sound E ε)
    {nlevels : Nat} (η : Head ζ (.const .def nlevels)) (ls : Fin nlevels → Level 0) :
    ε (.const η ls) = ε[![]]⟦(E.get η).defValue{ls}⟧ := by
  induction h with
  | nil => nomatch η
  | @snoc ζ sig pre entry ε fresh previous latest ih =>
    cases η with
    | here =>
      have .def _ hunfolds := latest
      exact hunfolds ls
    | there η =>
      let step : pre.as ⟶ (pre.snoc entry).as := .step .refl
      have hatoms : AtomsMap step.sigs ε (atomBelow ε fresh) := atomBelow.map ε fresh
      change ε (.const η ls) =
        (atomBelow ε fresh)[![]]⟦((pre.get η).map step.sigs).defValue{ls}⟧
      rw [show ((pre.get η).map step.sigs).defValue = (pre.get η).defValue.map step.sigs from
        (Entry.defValueNatTrans _).naturality_apply step.sigs (pre.get η),
        ← Expr.map_instL, Expr.denote_map _ hatoms]
      exact ih η

theorem Env.Sound.quotientRules {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}}
    (h : Env.Sound E ε) {qr : QuotRule} (η : Head ζ (.quot qr)) :
    Quot.RulesSound E ε η := by
  induction h with
  | nil => nomatch η
  | @snoc ζ sig pre entry ε fresh previous latest ih =>
    cases η with
    | here =>
      have .quot hsound := latest
      exact hsound
    | there η => exact (ih η).map (.step .refl) (atomBelow.map ε fresh)

theorem Env.Sound.inductiveModel {E : Env ζ} {ι : IndSig} {ε : Atom ζ 0 → ZFSet.{u}}
    (h : Env.Sound E ε) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level 0) (h0 : ι.nnested = 0) :
    ∃ w : InductiveModel.{u} ι,
      InductiveModel.Sound E ε (E.get η).block η ls w := by
  induction h with
  | nil => nomatch η
  | @snoc ζ sig pre entry ε fresh previous latest ih =>
    cases η with
    | here =>
      cases latest with
      | «inductive» hsound _ => exact hsound ls
      | inductiveNested hne _ => exact (hne h0).elim
    | there η =>
      have ⟨w, hmodel⟩ := ih η
      rw [Env.get, Entry.block_map]
      exact ⟨w, hmodel.map (.step .refl) (atomBelow.map ε fresh)⟩

theorem Env.Sound.inductivePublic {E : Env ζ} {ι : IndSig} {ε : Atom ζ 0 → ZFSet.{u}}
    (h : Env.Sound E ε) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level 0) :
    Inductive.PublicSound E ε η ls := by
  induction h with
  | nil => nomatch η
  | @snoc ζ sig pre entry ε fresh previous latest ih =>
    cases η with
    | here =>
      cases latest with
      | «inductive» _ hpub => exact hpub ls
      | inductiveNested _ hpub => exact hpub ls
    | there η =>
      exact (ih η).map (.step .refl) (atomBelow.map ε fresh)

theorem Env.Sound.inductiveRules {E : Env ζ} {ι : IndSig} {ε : Atom ζ 0 → ZFSet.{u}}
    (h : Env.Sound E ε) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level 0) :
    Inductive.RulesSound E ε η ls :=
  (h.inductivePublic η ls).rules

theorem InductiveModel.Sound.uniqueCtor_of_mem_sort {ι : IndSig} {E : Env ζ}
    {ε : Atom ζ 0 → ZFSet.{u}} {I : Inductive ζ ι} {η : Head ζ (.inductive ι)}
    {ls : Fin ι.nlevels → Level 0} {w : InductiveModel.{u} ι}
    (h : InductiveModel.Sound E ε I η ls w) (hlevel : w.level = 0)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hs : ∀ s₁ : Fin ι.nsorts, s₁ = s) (hc : ∀ c₁ : Fin (ι.nctors s), c₁ = c)
    {vps : Slots ι.nparams} {vis : Slots (ι.nindices s)} {raw : ZFSet.{u}}
    (hraw : raw ∈ ε (.ind η s ls vps vis)) :
    ∃ vargs, vargs ∈ (w.codes s c).argSet (w.block vps) vps ∧
      (w.codes s c).targetIndex vps vargs = sortKey s.val (encode vis) := by
  rw [h.sortAtom, InductiveModel.sortValue, hlevel] at hraw
  have ⟨value, hvalue, _⟩ := mem_squash.mp hraw
  exact h.uniqueCtor_of_mem_fibre s c hs hc vps hvalue

theorem Env.Model.semDecls {E : Env ζ} (m : Env.Model.{u} E) :
    SemDecls E m.atoms ![] :=
  fun η ls => m.sound.constMem η ls

theorem Env.Model.semDeclRules {E : Env ζ} (m : Env.Model.{u} E) :
    SemDeclRules E m.atoms ![] :=
  have hatoms : AtomsMap (𝟙 ζ) m.atoms m.atoms :=
    funext fun a => congrArg m.atoms ((Atom.functor _).map_id_apply _ a)
  { inductiveRules := fun _ {ι} η ls => m.sound.inductiveRules η ls .refl hatoms
    quotientRules := fun _ {_} η => (m.sound.quotientRules η).rules .refl hatoms
    delta := fun {_ _ _ η ls} _ =>
      ⟨by simpa! using m.sound.defEq η ls, by simpa! using m.sound.constMem η ls⟩ }

def Env.Model.addConst {pre : Env ζ} {kind : ConstKind} {nlevels : Nat}
    {entry : Entry ζ (.const kind nlevels)} (m : Model.{u} pre)
    (v : (Fin nlevels → Level 0) → ZFSet.{u})
    (hsound : ∀ ε : Atom (.snoc ζ (.const kind nlevels)) 0 → ZFSet.{u},
      AtomsMap (.step .refl) m.atoms ε →
      (∀ ls, ε (.const .here ls) = v ls) →
      Entry.Sound pre entry ε) : Model.{u} (pre.snoc entry) :=
  let fresh : Atom (.snoc ζ (.const kind nlevels)) 0 → ZFSet.{u}
    | .const .here ls => v ls
    | _ => ∅
  m.snoc fresh (hsound _ (atomBelow.map m.atoms fresh) fun _ => rfl)

noncomputable def Env.Model.addAxiom {pre : Env ζ} {nlevels : Nat}
    {type : Expr ζ nlevels 0} (m : Model.{u} pre)
    (hvalid : ∀ ls : Fin nlevels → Level 0, ∃ v, v ∈ m.atoms[![]]⟦type{ls}⟧) :
    Model.{u} (pre.snoc (.axiom type)) := by
  apply m.addConst fun ls => (hvalid ls).choose
  intro ε hatoms hvalue
  refine .axiom fun ls => ?_
  rw [hvalue, ← Expr.map_instL, Expr.denote_map _ hatoms]
  exact (hvalid ls).choose_spec

noncomputable def Env.Model.addOpaque {pre : Env ζ} {ℓ : Nat}
    {t : Expr ζ ℓ 0} (m : Model.{u} pre) (hE : EnvWF pre)
    (hwf : EntryWF pre (.opaque t)) : Model.{u} (pre.snoc (.opaque t)) := by
  have hex : ∃ e, pre[.nil] ⊢ e : t :=
    have @EntryWF.opaque _ _ _ e _ heq _ := hwf
    ⟨e, heq⟩
  apply m.addConst (m.atoms[![]]⟦hex.choose{·}⟧)
  intro ε hatoms heq
  refine .opaque fun ls => ?_
  rw [heq, ← Expr.map_instL, Expr.denote_map _ hatoms]
  exact (soundness m.semDecls m.semDeclRules hE (hex.choose_spec.instLevel ls) ![] .nil).mem

noncomputable def Env.Model.addDef {pre : Env ζ} {ℓ : Nat}
    {t e : Expr ζ ℓ 0} (m : Model.{u} pre) (hE : EnvWF pre)
    (hwf : EntryWF pre (.def t e)) : Model.{u} (pre.snoc (.def t e)) := by
  apply m.addConst (m.atoms[![]]⟦e{·}⟧)
  intro ε hatoms heq
  refine .def (fun ls => ?_) fun ls => ?_
  · have .def _ htyped := hwf
    rw [heq, ← Expr.map_instL, Expr.denote_map _ hatoms]
    exact (soundness m.semDecls m.semDeclRules hE (htyped.instLevel ls) ![] .nil).mem
  · rw [heq, ← Expr.map_instL, Expr.denote_map _ hatoms]

theorem Env.Model.atomsMap_addConst {pre : Env ζ} {kind : ConstKind} {nlevels : Nat}
    {entry : Entry ζ (.const kind nlevels)} (m : Model.{u} pre)
    (v : (Fin nlevels → Level 0) → ZFSet.{u})
    (hsound : ∀ ε : Atom (.snoc ζ (.const kind nlevels)) 0 → ZFSet.{u},
      AtomsMap (.step .refl) m.atoms ε →
      (∀ ls, ε (.const .here ls) = v ls) →
      Entry.Sound pre entry ε) :
    AtomsMap (.step .refl : ζ ⟶ ζ.snoc (.const kind nlevels)) m.atoms
      (m.addConst v hsound).atoms :=
  atomBelow.map m.atoms _

theorem Env.Model.atomsMap_addAxiom {pre : Env ζ} {nlevels : Nat}
    {type : Expr ζ nlevels 0} (m : Model.{u} pre)
    (hvalid : ∀ ls : Fin nlevels → Level 0, ∃ v, v ∈ m.atoms[![]]⟦type{ls}⟧) :
    AtomsMap (.step .refl : ζ ⟶ ζ.snoc (.const .axiom nlevels)) m.atoms
      (m.addAxiom hvalid).atoms :=
  atomBelow.map m.atoms _

theorem Env.Model.atomsMap_addOpaque {pre : Env ζ} {ℓ : Nat}
    {t : Expr ζ ℓ 0} (m : Model.{u} pre) (hE : EnvWF pre)
    (hwf : EntryWF pre (.opaque t)) :
    AtomsMap (.step .refl : ζ ⟶ ζ.snoc (.const .opaque ℓ)) m.atoms
      (m.addOpaque hE hwf).atoms :=
  atomBelow.map m.atoms _

theorem Env.Model.atomsMap_addDef {pre : Env ζ} {ℓ : Nat}
    {t e : Expr ζ ℓ 0} (m : Model.{u} pre) (hE : EnvWF pre)
    (hwf : EntryWF pre (.def t e)) :
    AtomsMap (.step .refl : ζ ⟶ ζ.snoc (.const .def ℓ)) m.atoms
      (m.addDef hE hwf).atoms :=
  atomBelow.map m.atoms _

end Metalean
