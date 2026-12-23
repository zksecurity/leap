module

public import Model.Inductive.Block

/-! Elimination and projection permissions from checked predicative constructor domains. -/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value Leap.EndStatement
open Leap.SessionTheory (CtorEv)

/-- A non-recursive block installs constructors without recursive fields. -/
theorem blockOf_nrecFields_zero (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (hexOrd : ∀ j c g, syn.exits j c g = .ordinary)
    (s' : Fin (blockSig P b syn bev).nsorts) (c' : Fin ((blockSig P b syn bev).nctors s')) :
    ((blockSig P b syn bev).ctors s' c').nrecFields = 0 := by
  let j' := Fin.castAdd syn.registry.length s'
  let cExp := c'.cast (bev.dims_prim_ctors s')
  let ev := bev.ctor j' cExp
  change ev.recFields.length = 0
  have hallFalse : ∀ g : Fin ev.nf, ev.isRec g = false := by
    have hBySyn : ∀ gSyn : Fin (syn.fields j' cExp).length,
        ev.isRec ⟨gSyn.val, by rw [bev.dims_ctor]; exact gSyn.isLt⟩ = false := by
      intro gSyn
      have hge := bev.reads.2.2.1 j' cExp gSyn
      have hord := hexOrd j' cExp gSyn
      dsimp only at hge
      have hord' : syn.exits j' cExp gSyn = .ordinary := hord
      generalize hEx : ev.exit ⟨gSyn.val, by rw [bev.dims_ctor]; exact gSyn.isLt⟩ = ex at hge
      rw [hord'] at hge
      cases ex with
      | ordinary _ _ => simp [CtorEv.isRec, hEx]
      | recursive _ _ _ _ _ _ => exact False.elim hge
    intro g
    have h := hBySyn ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
    exact h
  have hfil : ev.recFields = [] := by
    dsimp only [CtorEv.recFields]
    rw [List.filter_eq_nil_iff]
    intro g _
    simp [hallFalse g]
  simp [hfil]

namespace Admission

variable {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι}

/-- Bounds for ordinary fields apply also at valuations where the result is in Prop. -/
def OrdinaryBounds (I : Inductive ζ ι) : Prop :=
  ∀ s c (f : Fin (ι.ctors s c).nfields), ((I.ctors s c).ordinary f).level ≤ I.level

/-- The nonrecursion test covers all siblings, including those without constructors. -/
structure Nonrecursive (ι : IndSig) : Prop where
  primary : ι.nnested = 0
  fields : ∀ s c, (ι.ctors s c).nrecFields = 0

theorem projectable {ℓ : Nat} {a L : Level ℓ} (h : a ≤ L) : a ≤ Level.imax a L := by
  intro ν
  have ha := h ν
  simp only [Level.eval_imax, Nat.imax]
  split
  · omega
  · exact Nat.le_max_left _ _

theorem structure_of_eta (bounds : OrdinaryBounds I) (shape : Nonrecursive ι)
    {s : Fin ι.nsorts} (c : Fin (ι.nctors s)) (hc : ι.nctors s = 1)
    (hi : ι.nindices s = 0) : I.IsStructure s c where
  ctor_unique := fun c' => Fin.ext (by omega)
  no_nested := shape.primary
  no_indices := ⟨fun i => Fin.elim0 (i.cast hi)⟩
  no_recursive := fun s' c' => ⟨fun r => Fin.elim0 (r.cast (shape.fields s' c'))⟩
  projectable := fun f => projectable (bounds s c f)

theorem subsingleton_of_bounds (bounds : OrdinaryBounds I) (shape : Nonrecursive ι)
    (hu : ∀ s, ι.nctors s ≤ 1) : I.Subsingleton :=
  .intro shape.primary (fun s c c' => Fin.ext (by have := hu s; omega))
    (fun s c => ⟨fun f => .inl (bounds s c f),
      fun r => Fin.elim0 (r.cast (shape.fields s c))⟩)

/-- Only the singleton alternatives constrain the number of translated members. -/
def Large (I : Inductive ζ ι) : Prop :=
  Level.one ≤ I.level ∨
    (ι.nsorts = 1 ∧ ι.nnested = 0 ∧ ∀ s, ι.nctors s = 0) ∨
    (ι.nsorts = 1 ∧ Nonrecursive ι ∧ (∀ s, ι.nctors s = 1) ∧ OrdinaryBounds I)

theorem recAllowed {onlyProp : Bool} (h : onlyProp = false → Large I)
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (hm : onlyProp = true → l = .zero) : I.RecAllowed ls l := by
  cases onlyProp with
  | true =>
    rw [hm rfl]
    exact Or.inr (Level.le_imax_iff.mpr fun _ _ => by simp)
  | false =>
    rcases h rfl with hpos | ⟨_, hn, hc⟩ | ⟨_, shape, hc, bounds⟩
    · refine Or.inr (Level.le_imax_iff.mpr ?_)
      intro ν hz
      have hp := hpos (Level.eval ν ∘ ls)
      rw [Level.eval_inst] at hz
      simp only [Level.eval_one] at hp
      omega
    · exact Or.inl (.intro hn (fun s c => Fin.elim0 (c.cast (hc s)))
        (fun s c => Fin.elim0 (c.cast (hc s))))
    · exact Or.inl (subsingleton_of_bounds bounds shape (fun s => (hc s).le))

variable {P : Pred} {b : BlockDecl} {syn : BlockSyn b}

/-- Per-domain evidence for predicative admission, including recursive domains and
the case where the result universe is uniformly zero. -/
def BoundedDomains (bev : BlockEv P b syn) : Prop :=
  ∀ j c g, (bev.ctor j c).u g ≤ bev.fe.level

theorem BoundedDomains.ordinary {bev : BlockEv P b syn} (h : BoundedDomains bev) :
    OrdinaryBounds (blockOf P b syn bev) := by
  intro s c f
  let j := Fin.castAdd syn.registry.length s
  let k := c.cast (bev.dims_prim_ctors s)
  exact h j k (bev.ctor j k).ordFields[f]

/-- Translate the expanded counts and field positions into the primary signature. -/
theorem large_of_predicative {bev : BlockEv P b syn}
    (h : syn.PredicativeEliminationEv bev.fe bev.ctor)
    (hne : b.types ≠ []) (hop : syn.onlyProp = false) : Large (blockOf P b syn bev) := by
  have hp := List.length_pos_of_ne_nil hne
  have counts : ∀ n : Nat, (∀ j : Fin (memberCountT b syn.registry),
      ctorsOfT syn.outss j.val = n) → ∀ s, (blockSig P b syn bev).nctors s = n := by
    intro n hc s
    exact (bev.dims_prim_ctors s).trans (hc (Fin.castAdd syn.registry.length s))
  rcases h.2 hop with hpos | ⟨hm, hc⟩ | ⟨hm, hs, hc⟩
  · exact .inl hpos
  · unfold memberCountT at hm
    exact .inr (.inl ⟨show b.types.length = 1 by omega,
      show syn.registry.length = 0 by omega, counts 0 hc⟩)
  · unfold memberCountT at hm
    have shape : Nonrecursive (blockSig P b syn bev) :=
      ⟨show syn.registry.length = 0 by omega, blockOf_nrecFields_zero P b syn bev hs⟩
    have hb : BoundedDomains bev := h.1
    exact .inr (.inr ⟨show b.types.length = 1 by omega, shape,
      counts 1 hc, hb.ordinary⟩)

theorem block_recAllowed {bev : BlockEv P b syn} (hne : b.types ≠ [])
    (h : syn.PredicativeEliminationEv bev.fe bev.ctor)
    {ℓ : Nat} (ls : Fin syn.universes.length → Level ℓ) (l : Level ℓ)
    (hm : syn.onlyProp = true → l = .zero) :
    (blockOf P b syn bev).RecAllowed ls l :=
  recAllowed (large_of_predicative h hne) ls l hm

end Admission
end Model
