/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Inductive
public import Metalean.Typing.Env.Defs
import Metalean.Typing.InstLevel
import Metalean.Typing.Map
import Metalean.Typing.Substitution
import Metalean.Typing.Telescope
import Metalean.Syntax.Eq
import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean

open CategoryTheory

variable {ζ ζ₁ ζ₂ : Sigs} {E : Env ζ} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

namespace EntryWF

theorem value {entry : Entry ζ (.const .def ℓ)} :
    EntryWF E entry →
    E[.nil] ⊢ entry.defValue : entry.constType
  | «def» _ he => he

theorem type {kind : ConstKind} {entry : Entry ζ (.const kind ℓ)} :
    EntryWF E entry →
    E[.nil] ⊢ entry.constType typ
  | «axiom» ht | «opaque» _ ht | «def» ht _ => ht

theorem map_const {kind : ConstKind} {ℓ' : Nat} {entry : Entry ζ₁ (.const kind ℓ')}
    (pre : E₁.as ⟶ E₂.as) :
    EntryWF E₁ entry →
    EntryWF E₂ (entry.map pre.sigs) := by
  intro h
  cases h with
  | «axiom» ht =>
    have ⟨l, ht⟩ := ht
    exact .axiom ⟨l, by simpa using Defeq.map pre ht⟩
  | «opaque» he ht =>
    have ⟨l, ht⟩ := ht
    exact .opaque (by simpa using Defeq.map pre he) ⟨l, by simpa using Defeq.map pre ht⟩
  | «def» ht he =>
    have ⟨l, ht⟩ := ht
    exact .def ⟨l, by simpa using Defeq.map pre ht⟩ (by simpa using Defeq.map pre he)

theorem map_quot {qr : QuotRule} {entry : Entry ζ₁ (.quot qr)} (pre : E₁.as ⟶ E₂.as) :
    EntryWF E₁ entry →
    EntryWF E₂ (entry.map pre.sigs) := by
  intro h
  cases h with
  | quot heq =>
    exact .quot <| by
      simpa [Env.get_map] using congrArg (Inductive.map pre.sigs) heq

theorem constType {kind : ConstKind} {ℓ' : Nat}
    {η : Head ζ (.const kind ℓ')} (h : EntryWF E (E.get η)) (ls : Fin ℓ' → Level ℓ) :
    E[Γ] ⊢ (E.get η).constType{ls}.wkClosed typ :=
  have ⟨l, ht⟩ := h.type
  ⟨l{ls}, by simpa! using (ht.instLevel ls).wkClosed⟩

theorem defValue {ℓ' : Nat} {η : Head ζ (.const .def ℓ')}
    (h : EntryWF E (E.get η)) (ls : Fin ℓ' → Level ℓ) :
    E[Γ] ⊢ (E.get η).defValue{ls}.wkClosed :
      (E.get η).constType{ls}.wkClosed :=
  (h.value.instLevel ls).wkClosed

end EntryWF

theorem EnvWF.constEntryWF {kind : ConstKind} {ℓ' : Nat} (η : Head ζ (.const kind ℓ')) :
    EnvWF E →
    EntryWF E (E.get η) := by
  intro hE
  induction hE with
  | nil => exact nomatch η
  | snoc _ hentry ih =>
    cases η with
    | here => exact hentry.map_const (.step .refl)
    | there η => exact (ih η).map_const (.step .refl)

theorem EnvWF.quotEntryWF {qr : QuotRule} (η : Head ζ (.quot qr)) :
    EnvWF E →
    EntryWF E (E.get η) := by
  intro hE
  induction hE with
  | nil => exact nomatch η
  | snoc _ hentry ih =>
    cases η with
    | here => exact hentry.map_quot (.step .refl)
    | there η => exact (ih η).map_quot (.step .refl)

theorem EnvWF.eqBlock {qr : QuotRule} (η : Head ζ (.quot qr)) :
    EnvWF E →
    (E.get (E.get η).eqHead).block = Eq.block := by
  intro hE
  have hη := hE.quotEntryWF η
  generalize E.get η = entry at hη
  have .quot heq := hη
  exact heq

theorem EnvWF.block_spec {ι : IndSig} {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE : EnvWF E₀)
    (pre : E₀.as ⟶ E.as) (η : Head ζ₀ (.inductive ι)) :
    ∃ (ζ₂ : Sigs) (E₂ : Env ζ₂) (pre₂ : E₂.as ⟶ E₀.as) (I : Inductive ζ₂ ι),
      ζ₂.length < ζ₀.length ∧ EnvWF E₂ ∧ InductiveBlockWF E₂ I ∧
        (E.get (η.map pre.sigs)).block = I.map (pre₂ ≫ pre).sigs := by
  induction hE with
  | nil => cases η
  | @snoc ζ₁ sig E₀ entry hE hentry ih =>
    cases η with
    | here =>
      cases entry with
      | «inductive» I =>
        have .«inductive» hi := hentry
        refine ⟨_, E₀, .step .refl, I, Nat.lt_succ_self _, hE, hi, ?_⟩
        rw [dsimp% (Env.lookup _).naturality_apply pre Head.here]
        exact (Functor.map_comp_apply (Env.forget ⋙ Inductive.functor ι) (X := E₀.as)
          (Y := (E₀.snoc (.inductive I)).as) (Z := E.as) (.step .refl) pre I).symm
    | there η =>
      have ⟨ζ₂, E₂, pre₂, I, hlen, hE₂, hi, hget⟩ := ih (.step .refl ≫ pre) η
      refine ⟨ζ₂, E₂, pre₂ ≫ .step .refl, I, Nat.lt_succ_of_lt hlen, hE₂, hi, ?_⟩
      have hsigs := Env.forget.map_comp (X := E₀.as) (Y := (E₀.snoc entry).as) (Z := E.as)
        (.step .refl) pre
      have hη := ConcreteCategory.congr_hom ((Head.functor _).map_comp
        (Sigs.Prefix.step .refl : ζ₁ ⟶ ζ₁.snoc sig) pre.sigs) η
      dsimp at hsigs hη
      rw [Category.assoc, ← hget, hsigs]
      exact congrArg (fun η => (E.get η).block) hη.symm

open CategoryTheory in
theorem EnvWF.def_spec {ℓ' : Nat} {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE : EnvWF E₀)
    (pre : E₀.as ⟶ E.as) (η : Head ζ₀ (.const .def ℓ')) :
    ∃ (ζ₂ : Sigs) (E₂ : Env ζ₂) (pre₂ : E₂.as ⟶ E₀.as) (t e : Expr ζ₂ ℓ' 0),
      ζ₂.length < ζ₀.length ∧ E₂[.nil] ⊢ e : t ∧
        E.get (η.map pre.sigs) = (Entry.def t e).map (pre₂ ≫ pre).sigs := by
  induction hE with
  | nil => cases η
  | @snoc ζ₁ sig E₀ entry hE hentry ih =>
    cases η with
    | here =>
      cases entry with
      | «def» t e =>
        have .«def» _ he := hentry
        refine ⟨_, E₀, .step .refl, t, e, Nat.lt_succ_self _, he, ?_⟩
        rw [dsimp% (Env.lookup _).naturality_apply pre Head.here]
        exact (Functor.map_comp_apply (Env.forget ⋙ Entry.functor _) (X := E₀.as)
          (Y := (E₀.snoc (.def t e)).as) (Z := E.as) (.step .refl) pre (.def t e)).symm
    | there η =>
      have ⟨ζ₂, E₂, pre₂, t, e, hlen, he, hget⟩ := ih (.step .refl ≫ pre) η
      refine ⟨ζ₂, E₂, pre₂ ≫ .step .refl, t, e, Nat.lt_succ_of_lt hlen, he, ?_⟩
      have hsigs := Env.forget.map_comp (X := E₀.as) (Y := (E₀.snoc entry).as) (Z := E.as)
        (.step .refl) pre
      have hη := ConcreteCategory.congr_hom ((Head.functor _).map_comp
        (Sigs.Prefix.step .refl : ζ₁ ⟶ ζ₁.snoc sig) pre.sigs) η
      dsimp at hsigs hη
      rw [Category.assoc, ← hget, hsigs]
      exact congrArg E.get hη.symm

namespace DefeqR

variable {t : Expr ζ ℓ n}
variable {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
  {c : Fin (ι.nctors s)} {sAll : ι.SortIdx} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : ι.SortIdx → Expr ζ ℓ n}
  {mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n}
  {isAll : Fin (ι.allNindices sAll) → Expr ζ ℓ n} {maj : Expr ζ ℓ n}
  {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
  {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}

theorem ind_typed :
    EnvWF E →
    E[Γ] ⊢ .ind η s ls ps is : t →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) ∧
    ∀ i, E[Γ] ⊢ is i : (E.get η).block.indexType ls s ps is i := by
  intro hE h
  have ⟨_, _, hps, his, _⟩ := h.ind_inv
  have hB := hE.inductiveWF η
  exact ⟨fun p => hB.paramType_conv p hps, fun i => hB.indexType_conv i hps his⟩

theorem ctor_typed :
    EnvWF E →
    E[Γ] ⊢ .ctor η s c ls ps fds recFds : t →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) ∧
    (∀ f, E[Γ] ⊢ fds f : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fds f) ∧
    ∀ f, E[Γ] ⊢ recFds f : ((E.get η).block.ctors s c).recursiveFieldExpr (E.get η).block η ls ps fds f := by
  intro hE h
  have ⟨_, _, _, hps, hfds, hrecFds, _, _⟩ := h.ctor_inv
  have hB := hE.inductiveWF η
  refine ⟨fun p => hB.paramType_conv p hps, fun f => ?_, fun f => ?_⟩
  · exact (TypeEq.ofDefEq (hB.ordinaryFieldExpr_congr s c f hps
      fun g _ => hfds g)).conv (hfds f).right
  · have ⟨_, hrec⟩ := hB.recursiveFieldExpr_congr s c f hps hfds
    exact (TypeEq.ofDefEq hrec).conv (hrecFds f).right

theorem recr_typed :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .recr η sAll ls l ps ms mins isAll maj : t →
    (E.get η).block.RecAllowed ls l ∧
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) ∧
    (∀ t, E[Γ] ⊢ ms t : E.allMotiveType η ls ps l t) ∧
    (∀ t c₁, E[Γ] ⊢ mins t c₁ : E.allCaseFnType η ls ps ms t c₁) ∧
    (∀ i, E[Γ] ⊢ isAll i : E.allIndexType η ls sAll ps isAll i) ∧
    E[Γ] ⊢ maj : (E.get η).block.sortType η sAll ls ps isAll := by
  intro hE hΓ h
  have ⟨_, _, _, _, _, hrec, hps, hms, hmins, his, hmaj, _, _⟩ := h.recr_inv
  have hB := hE.inductiveWF η
  exact ⟨hrec, fun p => hB.paramType_conv p hps,
    fun t => (hB.allMotiveType_congr t hΓ hps).conv (hms t).right,
    fun t c₁ => hB.allCaseFnType_conv t c₁ hΓ hps hms (hmins t c₁),
    fun i => hB.allIndexType_conv sAll i hps his,
    (TypeEq.ofDefEq (hB.sortType_congr sAll hps his)).conv hmaj.right⟩

end DefeqR

namespace Defeq

export DefeqR (ind_typed ctor_typed recr_typed)

end Defeq

end Metalean
