module

public import Model.Inductive.NestedTargets

/-!
# Installing induction hypotheses at written fields
-/

@[expose] public section

namespace Model.Nested
open Metalean Leap.EndStatement
open Leap.SessionTheory (DExpr SessionHead FormerEv CtorEv)

private theorem sortAt {p n : Nat} {s : Fin p ⊕ Fin n} {t : Fin (p + n)}
    (h : (match s with | .inl i => i.val | .inr a => p + a.val) = t.val) :
    toSortIdx p n t = s := by
  cases s with
  | inl i =>
    have he : i.val = t.val := h
    unfold toSortIdx
    rw [dite_eq_left (show t.val < p by omega)]
    exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
  | inr a =>
    have he : p + a.val = t.val := h
    unfold toSortIdx
    rw [dite_eq_right (show ¬ t.val < p by omega)]
    exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))

section Exit
variable {ζ : Sigs} {E : Env ζ} {ℓ p n : Nat} {fe : FormerEv E ℓ (p + n)} {j : Fin (p + n)}

/-- The IH ordinal counts the recursive exits strictly before this written
field. This also fixes its arity and its unmodified installing target. -/
private theorem readSlot (ev : CtorEv fe j) (g : Fin ev.nf)
    {arity : Nat} {t : Fin (p + n)} {Δ κ h₁ h₂}
    (hex : ev.exit g = .recursive arity Δ t κ h₁ h₂) :
    ∃ f : Fin ev.recFields.length, f.val = (ev.recBefore g.val).length ∧
      ev.recFields[f] = g ∧ ev.recArity f = arity ∧ ev.recTargetFin f = t := by
  have hr : ev.isRec g = true := by simp [CtorEv.isRec, hex]
  refine ⟨⟨_, ev.recBefore_lt_recFields g hr⟩, rfl, ev.recFields_get_recBefore g hr, ?_⟩
  have aux : ∀ (k : Fin ev.nf) (_ : k = g) (hk : ev.isRec k = true),
      (ev.recExitAux k hk).arity = arity ∧ (ev.recExitAux k hk).target = t := by
    intro k eq hk
    subst k
    unfold CtorEv.recExitAux
    split <;> rename_i h <;> rw [hex] at h <;> cases h
    exact ⟨rfl, rfl⟩
  exact aux _ (ev.recFields_get_recBefore g hr) _

end Exit

variable {P : Pred} {b : BlockDecl} {syn : BlockSyn b} (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))

/-- Position in the constructor telescope of the installing block. -/
def written (p : Fin ((bev.entry a).J.allCtorArity (.inl (bev.entry a).sort) c)) :
    Fin (syn.fields (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).length :=
  (((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c).toLean p).cast
    ((bev.dims_aux_nf a c).symm.trans (bev.dims_ctor _ _))

theorem written_ord (f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    written bev a c (f.castAdd ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields) =
      wr bev a c f := rfl

theorem written_rec (r : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields) :
    written bev a c (Fin.natAdd ((bev.entry a).J.ctors (bev.entry a).sort c).nfields r) =
      wrRec bev a c r := rfl

abbrev installingCtor :=
  bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))

/-- At a recursive written exit, the installing signature has the exact IH
for this positional field. The IH order is independent of the field permutation. -/
theorem exit_slot (p : Fin ((bev.entry a).J.allCtorArity (.inl (bev.entry a).sort) c))
    {t : Fin b.types.length ⊕ Fin syn.registry.length} {idx : List OpenTerm}
    (hex : syn.exits (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
      (written bev a c p) = .recursive t idx) :
    let cs := (blockSig P b syn bev).auxCtors a c
    let g := written bev a c p
    ∃ f : Fin cs.nIhs, f.val = ((installingCtor bev a c).recBefore g.val).length ∧
      cs.ihFieldPos f = p ∧ cs.ihTarget f = t ∧
      cs.ihArity f = (syn.args (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a)) g).length := by
  intro cs g
  let ev := installingCtor bev a c
  let k : Fin ev.nf := ⟨g.val, by rw [bev.dims_ctor]; exact g.isLt⟩
  have hr := bev.reads.2.2.1 (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a)) g
  dsimp only [ExitReadsT] at hr
  rw [hex] at hr
  cases he : ev.exit k with
  | ordinary => rw [he] at hr; exact hr.elim
  | recursive arity Δ t' κ h₁ h₂ =>
    rw [he] at hr
    obtain ⟨f, hf, hk, ha, ht⟩ := readSlot ev k he
    have hp : (ev.recFields[f]).cast (bev.dims_aux_nf a c) =
        ((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c).toLean p :=
      by have hval := congrArg Fin.val hk; exact Fin.ext hval
    refine ⟨f, hf, ?_, ?_, ha.trans hr.1.symm⟩
    · dsimp only [cs, blockSig, IndSig.auxCtors]
      rw [hp, ((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c).right_inv]
    · change toSortIdx _ _ (ev.recTargetFin f) = t
      rw [ht]
      apply sortAt; cases t <;> exact hr.2.1

/-- Two hypotheses cannot be attached to the same field of one constructor. -/
theorem ihFieldPos_injective :
    Function.Injective ((blockSig P b syn bev).auxCtors a c).ihFieldPos := by
  intro f g h
  let perm := (bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c
  let ev := installingCtor bev a c
  have eq := congrArg perm.toLean h
  change perm.toLean (perm.toMeta (ev.recFields[f].cast (bev.dims_aux_nf a c))) =
    perm.toLean (perm.toMeta (ev.recFields[g].cast (bev.dims_aux_nf a c))) at eq
  rw [perm.left_inv, perm.left_inv] at eq
  have hval := congrArg Fin.val eq
  have hfg : ev.recFields[f] = ev.recFields[g] := Fin.ext hval
  have hnd : ev.recFields.Nodup := (List.nodup_finRange ev.nf).filter _
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hfg)

private theorem same_written {J K : IndSig} (h : J = K)
    {η : Head P.ζ (.inductive J)} {θ : Head P.ζ (.inductive K)} (hh : HEq η θ)
    {s : Fin J.nsorts} {t : Fin K.nsorts} (hs : HEq s t)
    {d : IndBlockDecor P.E η} {e : IndBlockDecor P.E θ}
    (hd : P.ρ.indDecor η = some d) (he : P.ρ.indDecor θ = some e)
    {u : Fin (J.nctors s)} {v : Fin (K.nctors t)} (hc : u.val = v.val)
    {x : Fin (J.allCtorArity (.inl s) u)} {y : Fin (K.allCtorArity (.inl t) v)}
    (hp : x.val = y.val) :
    ((d.ctorPerm (.inl s) u).toLean x).val = ((e.ctorPerm (.inl t) v).toLean y).val := by
  subst K
  cases hh
  cases hs
  obtain rfl := Option.some.inj (hd.symm.trans he)
  obtain rfl := Fin.ext hc
  obtain rfl := Fin.ext hp
  rfl

/-- Corresponding constructor and field positions have the same written
offset because the installed decoration is preserved by both extensions. -/
theorem written_transport {J : IndSig} {η : Head P.ζ (.inductive J)} (i : InstalledBlock P η)
    (τ : Fin i.syn.registry.length) (u : Fin ((i.bev.entry τ).J.nctors (i.bev.entry τ).sort))
    (hJ : (bev.entry a).J = (i.bev.entry τ).J)
    (hη : HEq (bev.entry a).η (((i.bev.entry τ).η.map (.step .refl)).map i.ext.sigs))
    (hs : HEq (bev.entry a).sort (i.bev.entry τ).sort)
    (hc : c.val = u.val)
    (x : Fin ((bev.entry a).J.allCtorArity (.inl (bev.entry a).sort) c))
    (y : Fin ((i.bev.entry τ).J.allCtorArity (.inl (i.bev.entry τ).sort) u))
    (hp : x.val = y.val) :
    (written bev a c x).val = (written i.bev τ u y).val := by
  have he := i.roles.indDecor_mono _ _
    ((blockRoles_extends i.P₀ i.b i.syn i.bev).indDecor_mono _ _ (i.bev.entryDecor_eq τ))
  exact same_written (P := P) hJ hη hs (bev.entryDecor_eq a) he hc hp

/-- Transport the exact installing slot, retaining both positions, the arity
and the target in its given direction. -/
theorem slot_transport {J K : IndSig} (h : J = K)
    {i : Fin J.nnested} {j : Fin K.nnested} (hi : i.val = j.val)
    {u : Fin (J.auxNctors i)} {v : Fin (K.auxNctors j)} (hc : u.val = v.val)
    (f : Fin (J.auxCtors i u).nIhs) :
    ∃ g : Fin (K.auxCtors j v).nIhs, g.val = f.val ∧
      ((K.auxCtors j v).ihFieldPos g).val = ((J.auxCtors i u).ihFieldPos f).val ∧
      (K.auxCtors j v).ihArity g = (J.auxCtors i u).ihArity f ∧
      (K.auxCtors j v).ihTarget g = sortIdxCast h ((J.auxCtors i u).ihTarget f) := by
  subst K
  obtain rfl := Fin.ext hi
  obtain rfl := Fin.ext hc
  exact ⟨f, rfl, rfl, rfl, rfl⟩

end Model.Nested
