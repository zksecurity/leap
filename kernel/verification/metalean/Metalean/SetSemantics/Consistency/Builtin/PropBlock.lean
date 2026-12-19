/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Builtin.Blocks
public import Metalean.SetSemantics.Consistency.Environment
import Mathlib.Tactic.FinCases

/-!
# Generic one-step transfer for ordinary `Prop`-level inductive blocks

Proves a single characterization `propBlock_inhabited_iff` for ordinary non-recursive
`Prop`-level inductive blocks, plus Pi-inhabitation (`pi_inhabited_iff`, `imp_inhabited_iff`),
and instantiates it for canonical `True`, `And`, `Or`, and `Exists`.
-/

public section

universe u

namespace Metalean

open ZFSet

/-- A dependent function space `Aczel.pi A B` is inhabited iff every fiber `B x` (`x ∈ A`) is. -/
theorem pi_inhabited_iff {A : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}} :
    (∃ f, f ∈ Aczel.pi A B) ↔ ∀ x ∈ A, ∃ y, y ∈ B x := by
  constructor
  · rintro ⟨f, hf⟩ x hx
    exact ⟨Aczel.app f x, by simpa [app_map hx] using Aczel.app_mem hf hx⟩
  · intro h
    refine ⟨Aczel.lam A (fun x => Classical.epsilon (· ∈ B x)), Aczel.lam_mem_piMap fun x hx => ?_⟩
    rw [app_map hx]
    exact Classical.epsilon_spec (h x hx)

/-- Implication `A → B` in the set model is inhabited iff `A` inhabited implies `B` inhabited. -/
theorem imp_inhabited_iff {A B : ZFSet.{u}} :
    (∃ f, f ∈ Aczel.pi A (fun _ => B)) ↔ ((∃ x, x ∈ A) → (∃ y, y ∈ B)) := by
  rw [pi_inhabited_iff]
  constructor
  · rintro h ⟨x, hx⟩
    exact h x hx
  · intro h x hx
    exact h ⟨x, hx⟩

/-- Every ordinary `Prop`-level inductive sort atom belongs to `truth = S_ 0`. -/
theorem propBlock_mem_truth {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    (m : Env.Model.{u} E) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0)
    (h0 : ι.nnested = 0) (s : Fin ι.nsorts)
    (hlevel : (E.get η).block.level{ls}.eval ![] = 0)
    (vps : Slots.{u} ι.nparams) (vis : Slots.{u} (ι.nindices s)) :
    m.atoms (.ind η s ls vps vis) ∈ truth := by
  obtain ⟨w, hclause⟩ := m.sound.inductiveModel η ls h0
  rw [hclause.sortAtom, InductiveModel.sortValue,
    show w.level = 0 by simpa [hlevel] using hclause.realizes.level_eq, propSet_zero]
  exact squash_mem_truth _

/-- Generic one-step characterization of inhabitation for any ordinary, single-sort,
non-recursive `Prop`-level inductive block. -/
theorem propBlock_inhabited_iff {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    (m : Env.Model.{u} E) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0)
    (h0 : ι.nnested = 0) (s : Fin ι.nsorts) (hs : ∀ s₁ : Fin ι.nsorts, s₁ = s)
    (hlevel : (E.get η).block.level{ls}.eval ![] = 0)
    (hnorec : ∀ c : Fin (ι.nctors s), (ι.ctors s c).nrecFields = 0)
    {vps : Slots.{u} ι.nparams} {vis : Slots.{u} (ι.nindices s)}
    (hps : m.atoms[![]] ⊨ vps : (E.get η).block.params{ls}) :
    (∃ v, v ∈ m.atoms (.ind η s ls vps vis)) ↔
      ∃ (c : Fin (ι.nctors s)) (vfds : Slots.{u} (ι.ctors s c).nfields),
        (m.atoms[![]] ⊨ Fin.append vps vfds :
          ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){ls}) ∧
        (∀ i : Fin (ι.nindices s),
          m.atoms[Fin.append vps vfds]⟦(((E.get η).block.ctors s c).targetIndices i){ls}⟧ = vis i) := by
  obtain ⟨w, hclause⟩ := m.sound.inductiveModel η ls h0
  have hwlevel : w.level = 0 := by simpa [hlevel] using hclause.realizes.level_eq
  constructor
  · rintro ⟨raw, hraw⟩
    rw [hclause.sortAtom, InductiveModel.sortValue, hwlevel] at hraw
    obtain ⟨value, hvalue, _⟩ := mem_squash.mp hraw
    have hentry := mem_fibre.mp hvalue
    unfold InductiveModel.block at hentry
    rw [← indSet_unfold (hclause.realizes.bounded vps)] at hentry
    obtain ⟨s₁, c, vargs, hargs, hentryEq⟩ := mem_indOp.mp hentry
    have hs₁ : s₁ = s := hs s₁
    subst hs₁
    have hkey : (w.codes s₁ c).targetIndex vps vargs = sortKey s₁.val (encode vis) := by
      simpa [entry_eq] using congrArg fst hentryEq
    have hreach : Reachable ⊤ w.paramsSem vps :=
      hclause.realizes.params.reachable_of_semCtx (Γ := #t[]) vps
        (by simpa [Tele.nil_append] using hps) trivial
    let vfds : Slots.{u} (ι.ctors s₁ c).nfields :=
      fun f => w.ordinaryOf s₁ c vps vargs (Fin.natAdd ι.nparams f)
    have hordEq : Fin.append vps vfds = w.ordinaryOf s₁ c vps vargs := by
      funext x
      cases x using Fin.addCases with
      | left p =>
        rw [Fin.append_left]
        exact (hclause.realizes.ordinaryOf_castLE s₁ c vps vargs p).symm
      | right f =>
        rw [Fin.append_right]
    refine ⟨c, vfds, ?_, ?_⟩
    · rw [hordEq]
      exact hclause.realizes.fieldsRealize s₁ c vps hreach vargs hargs
    · intro i
      rw [hordEq, hclause.realizes.targetRealizes s₁ c vps hreach vargs hargs i]
      rw [hclause.realizes.targetIndex_eq] at hkey
      have hvis : w.targetValues s₁ c (w.ordinaryOf s₁ c vps vargs) = vis :=
        Encode.injective (congrArg Prod.snd (sortKey_injective hkey))
      exact congrFun hvis i
  · rintro ⟨c, vfds, hctx, htgt⟩
    let γ : Slots.{u} (ι.nparams + (ι.ctors s c).nfields) := Fin.append vps vfds
    have hpsRule : ∀ p : Fin ι.nparams,
        m.atoms[γ] ⊨ (Expr.var (p.castAdd (ι.ctors s c).nfields) :
          Expr ζ 0 (ι.nparams + (ι.ctors s c).nfields)) ≡
          .var (p.castAdd (ι.ctors s c).nfields) :
          (E.get η).block.paramType ls (fun q => .var (q.castAdd (ι.ctors s c).nfields)) p := by
      intro p
      refine ⟨rfl, ?_⟩
      have hv := hctx (p.castAdd (ι.ctors s c).nfields)
      rw [Ctx.get_eq_entry_rename _ (p.castAdd (ι.ctors s c).nfields) p.val (by omega) rfl,
        Ctx.instL_append, Ctx.entry_append_left _ _ (Nat.zero_le _) p.isLt,
        ← Ctx.entry_instL, Expr.denote_rename] at hv
      have hden : m.atoms[γ]⟦(E.get η).block.paramType ls
            (fun q : Fin ι.nparams => .var (q.castAdd (ι.ctors s c).nfields)) p⟧ =
          m.atoms[γ ∘ (fun i : Fin p.val => Fin.castLE (by omega) i)]⟦
            ((E.get η).block.params.entry (Nat.zero_le _) p.isLt){ls}⟧ := by
        rw [Inductive.paramType, Expr.denote_subst]
        congr 1
      rw [hden]
      exact hv
    have hfdsRule : ∀ f : Fin (ι.ctors s c).nfields,
        m.atoms[γ] ⊨ (Expr.var (Fin.natAdd ι.nparams f) :
          Expr ζ 0 (ι.nparams + (ι.ctors s c).nfields)) ≡
          .var (Fin.natAdd ι.nparams f) :
          (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
            (Fin.append (fun q : Fin ι.nparams => .var (q.castAdd (ι.ctors s c).nfields))
              fun prev : Fin f.val => .var (Fin.natAdd ι.nparams (prev.castLE f.isLt.le))) := by
      intro f
      refine ⟨rfl, ?_⟩
      have hv := hctx (Fin.natAdd ι.nparams f)
      rw [Ctx.get_eq_entry_rename _ (Fin.natAdd ι.nparams f) (ι.nparams + f.val) (by omega) rfl,
        Ctx.instL_append, Ctx.entry_append_right _ _ (Nat.zero_le _) (by omega) (by omega),
        ← Ctx.entry_instL, Ctor.ordinaryTele, Ctor.ordinaryTeleAux_entry, Expr.denote_rename] at hv
      have hden : m.atoms[γ]⟦(((E.get η).block.ctors s c).ordinary f).type{ls}.subst
            (Fin.append (fun q : Fin ι.nparams => .var (q.castAdd (ι.ctors s c).nfields))
              fun prev : Fin f.val => .var (Fin.natAdd ι.nparams (prev.castLE f.isLt.le)))⟧ =
          m.atoms[γ ∘ (fun i : Fin (ι.nparams + f.val) => Fin.castLE (by omega) i)]⟦
            (((E.get η).block.ctors s c).ordinary f).type{ls}⟧ := by
        rw [Expr.denote_subst]
        congr 1
        funext x
        cases x using Fin.addCases with
        | left p => rw [Fin.append_left]; rfl
        | right g =>
          simp only [Fin.append_right, Expr.denote, Function.comp_apply]
          rfl
      rw [hden]
      exact hv
    have hatoms : AtomsMap (.refl : ζ ⟶ ζ) m.atoms m.atoms :=
      funext fun a => congrArg m.atoms ((Atom.functor _).map_id_apply _ a)
    have hctor := (hclause.rules (E₂ := E) (ε₂ := m.atoms) .refl hatoms).ctor
      (γ := γ) (s := s) (c := c)
      (ps₁ := fun q => .var (q.castAdd _)) (ps₂ := fun q => .var (q.castAdd _))
      (fds₁ := fun f => .var (Fin.natAdd _ f)) (fds₂ := fun f => .var (Fin.natAdd _ f))
      (recFds₁ := fun r => Fin.elim0 (r.cast (hnorec c)))
      (recFds₂ := fun r => Fin.elim0 (r.cast (hnorec c)))
      hpsRule hfdsRule (fun r => Fin.elim0 (r.cast (hnorec c)))
    have hmem := hctor.mem
    have hpsEq : (fun q : Fin ι.nparams => m.atoms[γ]⟦(.var (q.castAdd _) :
        Expr ζ 0 (ι.nparams + (ι.ctors s c).nfields))⟧) = vps := by
      funext q; simp [γ, Expr.denote]
    have hisEq : (fun i : Fin (ι.nindices s) =>
        m.atoms[γ]⟦((E.get η).block.ctors s c).targetIndex ls
          (fun q => .var (q.castAdd _)) (fun f => .var (Fin.natAdd _ f)) i⟧) = vis := by
      funext i
      rw [Ctor.targetIndex, Expr.denote_subst]
      have hsub : (fun x : Fin (ι.nparams + (ι.ctors s c).nfields) =>
          m.atoms[γ]⟦Fin.append (fun q : Fin ι.nparams =>
            (Expr.var (q.castAdd (ι.ctors s c).nfields) :
              Expr ζ 0 (ι.nparams + (ι.ctors s c).nfields)))
            (fun f => .var (Fin.natAdd ι.nparams f)) x⟧) = γ := by
        funext x
        cases x using Fin.addCases <;> simp [Expr.denote]
      rw [hsub]
      exact htgt i
    simp only [Env.Prefix.sigs, Head.map, id_eq, Expr.denote] at hmem
    rw [show (fun q : Fin ι.nparams => γ (q.castAdd (ι.ctors s c).nfields)) = vps from hpsEq,
      hisEq] at hmem
    exact ⟨_, hmem⟩

/-! ## Canonical `Prop`-level connectives (`True`, `And`, `Or`, `Exists`) -/

namespace True

structure Sem {ζ : Sigs} (ε : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive True.sig)) : Prop where
  mem_truth : ε (.ind η 0 ![] ![] ![]) ∈ truth
  inhabited : ∃ v, v ∈ ε (.ind η 0 ![] ![] ![])

namespace Sem

theorem of_model {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive True.sig)}
    (m : Env.Model.{u} E) (hblock : (E.get η).block = True.block) :
    Sem m.atoms η where
  mem_truth := propBlock_mem_truth m η ![] rfl 0 (by simp [hblock, True.block]) ![] ![]
  inhabited := (propBlock_inhabited_iff m η ![] rfl 0 Fin.eq_zero
    (by simp [hblock, True.block]) (fun _ => rfl) (by rw [hblock]; exact nofun)).mpr
    ⟨0, ![], by rw [hblock]; exact nofun, nofun⟩

theorem inhabited_iff {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}} {η : Head ζ (.inductive True.sig)}
    (h : Sem ε η) :
    (∃ v, v ∈ ε (.ind η 0 ![] ![] ![])) ↔ True :=
  iff_true_intro h.inhabited

end Sem

end True

namespace And

structure Sem {ζ : Sigs} (ε : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive And.sig)) : Prop where
  mem_truth (a b : ZFSet.{u}) : ε (.ind η 0 ![] ![a, b] ![]) ∈ truth
  inhabited_iff {a b : ZFSet.{u}} (ha : a ∈ truth) (hb : b ∈ truth) :
    (∃ v, v ∈ ε (.ind η 0 ![] ![a, b] ![])) ↔ (∃ x, x ∈ a) ∧ (∃ y, y ∈ b)

namespace Sem

theorem of_model {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive And.sig)}
    (m : Env.Model.{u} E) (hblock : (E.get η).block = And.block) :
    Sem m.atoms η where
  mem_truth a b := propBlock_mem_truth m η ![] rfl 0 (by simp [hblock, And.block]) ![a, b] ![]
  inhabited_iff {a b} ha hb := by
    have hps : m.atoms[![]] ⊨ ![a, b] : (E.get η).block.params{(![] : Fin 0 → Level 0)} := by
      rw [hblock]
      simpa [Ctx.instL] using ((.nil : m.atoms[![]] ⊨ ![] : #t[]).snoc ha).snoc hb
    rw [propBlock_inhabited_iff m η ![] rfl 0 Fin.eq_zero
      (by simp [hblock, And.block]) (fun _ => rfl) hps]
    constructor
    · rintro ⟨c, vfds, hctx, _⟩
      obtain rfl := Fin.eq_zero c
      rw [hblock] at hctx
      have h0 := hctx ⟨2, by decide⟩
      have h1 := hctx ⟨3, by decide⟩
      have heq0 : Fin.append ![a, b] vfds 0 = a := Fin.append_left ![a, b] vfds 0
      have heq1 : Fin.append ![a, b] vfds 1 = b := Fin.append_left ![a, b] vfds 1
      have heq2 : Fin.append ![a, b] vfds 2 = vfds 0 := Fin.append_right ![a, b] vfds 0
      have heq3 : Fin.append ![a, b] vfds 3 = vfds 1 := Fin.append_right ![a, b] vfds 1
      exact ⟨⟨vfds 0, by
          simpa [Ctor.ordinaryTele, Ctor.ordinaryTeleAux, Ctx.instL, Ctx.get,
            Expr.denote, Expr.wk, heq0, heq2] using h0⟩,
        ⟨vfds 1, by
          simpa [Ctor.ordinaryTele, Ctor.ordinaryTeleAux, Ctx.instL, Ctx.get,
            Expr.denote, Expr.wk, heq1, heq3] using h1⟩⟩
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      refine ⟨0, ![x, y], ?_, nofun⟩
      rw [hblock]
      have happ : Fin.append ![a, b] ![x, y] =
          Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![] a) b) x) y := by
        funext i; fin_cases i <;> rfl
      rw [happ]
      simpa [Ctor.ordinaryTele, Ctor.ordinaryTeleAux, Ctx.instL] using
        ((((.nil : m.atoms[![]] ⊨ ![] : #t[]).snoc ha).snoc hb).snoc
          (by simpa [Expr.denote] using hx)).snoc (by simpa [Expr.denote] using hy)

end Sem

end And

namespace Or

structure Sem {ζ : Sigs} (ε : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive Or.sig)) : Prop where
  mem_truth (a b : ZFSet.{u}) : ε (.ind η 0 ![] ![a, b] ![]) ∈ truth
  inhabited_iff {a b : ZFSet.{u}} (ha : a ∈ truth) (hb : b ∈ truth) :
    (∃ v, v ∈ ε (.ind η 0 ![] ![a, b] ![])) ↔ (∃ x, x ∈ a) ∨ (∃ y, y ∈ b)

namespace Sem

private theorem inl_witness {ζ : Sigs} {E : Env ζ}
    (m : Env.Model.{u} E) {a b x : ZFSet.{u}}
    (ha : a ∈ truth) (hb : b ∈ truth) (hx : x ∈ a) :
    m.atoms[![]] ⊨ Fin.append ![a, b] ![x] :
      ((Or.block (ζ := ζ)).params ++ ((Or.block (ζ := ζ)).ctors 0 0).ordinaryTele){(![] : Fin 0 → Level 0)} := by
  have happ : Fin.append ![a, b] ![x] = Fin.snoc (Fin.snoc (Fin.snoc ![] a) b) x := by
    funext i; fin_cases i <;> rfl
  rw [happ]
  simpa [Ctor.ordinaryTele, Ctor.ordinaryTeleAux, Ctx.instL] using
    (((.nil : m.atoms[![]] ⊨ ![] : #t[]).snoc ha).snoc hb).snoc
      (by simpa [Expr.denote] using hx)

private theorem inr_witness {ζ : Sigs} {E : Env ζ}
    (m : Env.Model.{u} E) {a b y : ZFSet.{u}}
    (ha : a ∈ truth) (hb : b ∈ truth) (hy : y ∈ b) :
    m.atoms[![]] ⊨ Fin.append ![a, b] ![y] :
      ((Or.block (ζ := ζ)).params ++ ((Or.block (ζ := ζ)).ctors 0 1).ordinaryTele){(![] : Fin 0 → Level 0)} := by
  have happ : Fin.append ![a, b] ![y] = Fin.snoc (Fin.snoc (Fin.snoc ![] a) b) y := by
    funext i; fin_cases i <;> rfl
  rw [happ]
  simpa [Ctor.ordinaryTele, Ctor.ordinaryTeleAux, Ctx.instL] using
    (((.nil : m.atoms[![]] ⊨ ![] : #t[]).snoc ha).snoc hb).snoc
      (by simpa [Expr.denote] using hy)

theorem of_model {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive Or.sig)}
    (m : Env.Model.{u} E) (hblock : (E.get η).block = Or.block) :
    Sem m.atoms η where
  mem_truth a b := propBlock_mem_truth m η ![] rfl 0 (by simp [hblock, Or.block]) ![a, b] ![]
  inhabited_iff {a b} ha hb := by
    have hps : m.atoms[![]] ⊨ ![a, b] : (E.get η).block.params{(![] : Fin 0 → Level 0)} := by
      rw [hblock]
      simpa [Ctx.instL] using ((.nil : m.atoms[![]] ⊨ ![] : #t[]).snoc ha).snoc hb
    rw [propBlock_inhabited_iff m η ![] rfl 0 Fin.eq_zero
      (by simp [hblock, Or.block]) (fun c => by fin_cases c <;> rfl) hps]
    constructor
    · rintro ⟨c, vfds, hctx, _⟩
      rw [hblock] at hctx
      fin_cases c
      · left
        have h0 := hctx ⟨2, by decide⟩
        have heq0 : Fin.append ![a, b] vfds 0 = a := Fin.append_left ![a, b] vfds 0
        have heq2 : Fin.append ![a, b] vfds 2 = vfds 0 := Fin.append_right ![a, b] vfds 0
        exact ⟨vfds 0, by
          simpa [Ctor.ordinaryTele, Ctor.ordinaryTeleAux, Ctx.instL, Ctx.get,
            Expr.denote, Expr.wk, heq0, heq2] using h0⟩
      · right
        have h0 := hctx ⟨2, by decide⟩
        have heq1 : Fin.append ![a, b] vfds 1 = b := Fin.append_left ![a, b] vfds 1
        have heq2 : Fin.append ![a, b] vfds 2 = vfds 0 := Fin.append_right ![a, b] vfds 0
        exact ⟨vfds 0, by
          simpa [Ctor.ordinaryTele, Ctor.ordinaryTeleAux, Ctx.instL, Ctx.get,
            Expr.denote, Expr.wk, heq1, heq2] using h0⟩
    · rintro (⟨x, hx⟩ | ⟨y, hy⟩)
      · exact ⟨0, ![x], by rw [hblock]; exact inl_witness m ha hb hx, nofun⟩
      · exact ⟨1, ![y], by rw [hblock]; exact inr_witness m ha hb hy, nofun⟩

end Sem

end Or

namespace Exists

structure Sem {ζ : Sigs} (ε : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive Exists.sig)) : Prop where
  mem_truth (l : Level 0) (α p : ZFSet.{u}) : ε (.ind η 0 ![l] ![α, p] ![]) ∈ truth
  inhabited_iff {l : Level 0} {α p : ZFSet.{u}}
    (hα : α ∈ S_ (l.eval ![])) (hp : p ∈ Aczel.pi α (fun _ => truth)) :
    (∃ v, v ∈ ε (.ind η 0 ![l] ![α, p] ![])) ↔ ∃ w ∈ α, ∃ h, h ∈ Aczel.app p w

namespace Sem

theorem of_model {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive Exists.sig)}
    (m : Env.Model.{u} E) (hblock : (E.get η).block = Exists.block) :
    Sem m.atoms η where
  mem_truth l α p := propBlock_mem_truth m η ![l] rfl 0 (by simp [hblock, Exists.block]) ![α, p] ![]
  inhabited_iff {l α p} hα hp := by
    have hps : m.atoms[![]] ⊨ ![α, p] : (E.get η).block.params{![l]} := by
      rw [hblock]
      have hα' : α ∈ m.atoms[![]]⟦Expr.sort l⟧ := by simpa [Expr.denote] using hα
      have hp' : p ∈ m.atoms[Fin.snoc ![] α]⟦Expr.forallE #0 .prop⟧ := hp
      have hpair : ![α, p] = Fin.snoc (Fin.snoc ![] α) p := by
        funext i; fin_cases i <;> rfl
      rw [hpair]
      simpa [Ctx.instL] using ((.nil : m.atoms[![]] ⊨ ![] : #t[]).snoc hα').snoc hp'
    rw [propBlock_inhabited_iff m η ![l] rfl 0 Fin.eq_zero
      (by simp [hblock, Exists.block]) (fun _ => rfl) hps]
    constructor
    · rintro ⟨c, vfds, hctx, _⟩
      obtain rfl := Fin.eq_zero c
      rw [hblock] at hctx
      have h2 := hctx ⟨2, by decide⟩
      have h3 := hctx ⟨3, by decide⟩
      have heq0 : Fin.append ![α, p] vfds 0 = α := Fin.append_left ![α, p] vfds 0
      have heq1 : Fin.append ![α, p] vfds 1 = p := Fin.append_left ![α, p] vfds 1
      have heq2 : Fin.append ![α, p] vfds 2 = vfds 0 := Fin.append_right ![α, p] vfds 0
      have heq3 : Fin.append ![α, p] vfds 3 = vfds 1 := Fin.append_right ![α, p] vfds 1
      exact ⟨vfds 0,
        by simpa [Ctor.ordinaryTele, Ctor.ordinaryTeleAux, Ctx.instL, Ctx.get,
          Expr.denote, Expr.wk, heq0, heq2] using h2,
        vfds 1,
        by simpa [Ctor.ordinaryTele, Ctor.ordinaryTeleAux, Ctx.instL, Ctx.get,
          Expr.denote, Expr.wk, heq1, heq2, heq3] using h3⟩
    · rintro ⟨w, hw, h, hh⟩
      refine ⟨0, ![w, h], ?_, nofun⟩
      rw [hblock]
      have happ : Fin.append ![α, p] ![w, h] =
          Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![] α) p) w) h := by
        funext i; fin_cases i <;> rfl
      rw [happ]
      have hα' : α ∈ m.atoms[![]]⟦Expr.sort l⟧ := by simpa [Expr.denote] using hα
      have hp' : p ∈ m.atoms[Fin.snoc ![] α]⟦Expr.forallE #0 .prop⟧ := hp
      have hw' : w ∈ m.atoms[Fin.snoc (Fin.snoc ![] α) p]⟦(Expr.var ⟨0, by decide⟩ : Expr ζ 0 2)⟧ := by
        simpa [Expr.denote] using hw
      have hh' : h ∈ m.atoms[Fin.snoc (Fin.snoc (Fin.snoc ![] α) p) w]⟦
          (Expr.app (.var ⟨1, by decide⟩) (.var ⟨2, by decide⟩) : Expr ζ 0 3)⟧ := by
        simpa [Expr.denote] using hh
      simpa [Ctor.ordinaryTele, Ctor.ordinaryTeleAux, Ctx.instL] using
        ((((.nil : m.atoms[![]] ⊨ ![] : #t[]).snoc hα').snoc hp').snoc hw').snoc hh'

end Sem

end Exists

end Metalean
