import SessionTheory.Rows

/-!
# Row readings over cells that agree at every slot

The cell walks of a row reading (`PiBodyAt`, `PiDomainAt`, `NodesAvoids`) read the cells only at the index of a slot. Two cell functions that agree at every slot's index therefore give the same raw uses, the same prefix supports, the same support conversions and the same written constructor telescope.
-/

set_option autoImplicit false

open Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory

namespace Layered.Check

variable {H : Type} {index : H → Nat} {nodes₀ nodes₁ : Nat → Option (NodeView H)}

theorem piBodyAt_nodes (hN : ∀ h, nodes₁ (index h) = nodes₀ (index h)) {e : H} {k : Nat} {r : H}
    (h : PiBodyAt index nodes₀ e k r) : PiBodyAt index nodes₁ e k r := by
  induction h with
  | zero hc => exact .zero ((hN _).trans hc)
  | succ hc _ ih => exact .succ ((hN _).trans hc) ih

theorem piDomainAt_nodes (hN : ∀ h, nodes₁ (index h) = nodes₀ (index h)) {e : H} {k : Nat} {r : H}
    (h : PiDomainAt index nodes₀ e k r) : PiDomainAt index nodes₁ e k r := by
  induction h with
  | zero hc => exact .zero ((hN _).trans hc)
  | succ hc _ ih => exact .succ ((hN _).trans hc) ih

theorem nodesAvoids_nodes (hN : ∀ h, nodes₁ (index h) = nodes₀ (index h)) {e : H} {i : Nat}
    (h : NodesAvoids index nodes₀ e i) : NodesAvoids index nodes₁ e i := by
  induction h with
  | bound hc hne => exact .bound ((hN _).trans hc) hne
  | free hc => exact .free ((hN _).trans hc)
  | sort hc => exact .sort ((hN _).trans hc)
  | const hc => exact .const ((hN _).trans hc)
  | nat hc => exact .nat ((hN _).trans hc)
  | str hc => exact .str ((hN _).trans hc)
  | bytes hc => exact .bytes ((hN _).trans hc)
  | app hc _ _ ih1 ih2 => exact .app ((hN _).trans hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam ((hN _).trans hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi ((hN _).trans hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE ((hN _).trans hc) ih1 ih2 ih3
  | proj hc _ ih => exact .proj ((hN _).trans hc) ih

theorem rawUses_nodes (hN : ∀ h, nodes₁ (index h) = nodes₀ (index h)) {t : H} {np f : Nat} :
    RawUses index nodes₁ t np f ↔ RawUses index nodes₀ t np f :=
  ⟨fun ⟨b, hb, hav⟩ => ⟨b, piBodyAt_nodes (fun h => (hN h).symm) hb, fun h => hav (nodesAvoids_nodes hN h)⟩,
   fun ⟨b, hb, hav⟩ => ⟨b, piBodyAt_nodes hN hb, fun h => hav (nodesAvoids_nodes (fun h => (hN h).symm) h)⟩⟩

theorem rawSupport_of_nodes (hN : ∀ h, nodes₁ (index h) = nodes₀ (index h)) {t : H} {np g j : Nat}
    (h : RawSupport index nodes₀ t np g j) : RawSupport index nodes₁ t np g j := by
  have back : ∀ {d : H} {i : Nat}, ¬ NodesAvoids index nodes₀ d i → ¬ NodesAvoids index nodes₁ d i :=
    fun hav h => hav (nodesAvoids_nodes (fun h => (hN h).symm) h)
  induction h with
  | direct hj hd hav => exact .direct hj (piDomainAt_nodes hN hd) (back hav)
  | trans _ hj hd hav ih => exact .trans ih hj (piDomainAt_nodes hN hd) (back hav)

theorem rawSupport_nodes (hN : ∀ h, nodes₁ (index h) = nodes₀ (index h)) {t : H} {np g j : Nat} :
    RawSupport index nodes₁ t np g j ↔ RawSupport index nodes₀ t np g j :=
  ⟨rawSupport_of_nodes (fun h => (hN h).symm), rawSupport_of_nodes hN⟩

theorem supportConv_of_nodes (hN : ∀ h, nodes₁ (index h) = nodes₀ (index h)) {ζ : Sigs} {E : Env ζ} {t : H}
    {nl np k : Nat} {PW posCtx : Ctx ζ nl 0 (np + k)} {p : Perm k} {nf : Nat} {g : Fin k}
    (h : SupportConv index E nodes₀ t PW posCtx p nf g) : SupportConv index E nodes₁ t PW posCtx p nf g := by
  obtain ⟨m, ΓS, incl, A, τ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨m, ΓS, incl, A, τ, h1, h2, fun j hj => (rawSupport_nodes hN).trans (h3 j hj), h4, h5, h6,
    fun q' hq' hnf hmen => ?_, h8⟩
  obtain ⟨hlt, hsup, huse, v, hv, hτ⟩ := h7 q' hq' hnf hmen
  exact ⟨hlt, (rawSupport_nodes hN).mpr hsup, (rawUses_nodes hN).mpr huse, v, hv, hτ⟩

/-- The written constructor telescope moves to cells that agree at every slot. -/
theorem writtenCtorTele_of_nodes (hN : ∀ h, nodes₁ (index h) = nodes₀ (index h)) {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable H E pre} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)} {hi : IsEmpty (Fin (ι.nindices sSort))}
    {dec : IndBlockDecor E η} {t : H} {ty : Expr ζ ι.nlevels 0}
    (h : WrittenCtorTele index E η B nodes₀ t sSort c hi dec ty) :
    WrittenCtorTele index E η B nodes₁ t sSort c hi dec ty := by
  obtain ⟨Pw, w, hty, hPw, hok₁, hok₂, hw, hhd, huses, hsupp⟩ := h
  exact ⟨Pw, w, hty, hPw, hok₁, hok₂, hw, hhd, fun f hf => (rawUses_nodes hN).trans (huses f hf),
    fun g => supportConv_of_nodes hN (hsupp g)⟩

/-! ### Cells that agree below a slot -/

/-- The slots the cell walks from `t` reach. -/
inductive SlotBelow (index : H → Nat) (nodes : Nat → Option (NodeView H)) (t : H) : H → Prop where
  | refl : SlotBelow index nodes t t
  | appF {p f a : H} : SlotBelow index nodes t p → nodes (index p) = some (.app f a) → SlotBelow index nodes t f
  | appA {p f a : H} : SlotBelow index nodes t p → nodes (index p) = some (.app f a) → SlotBelow index nodes t a
  | lamD {p d b : H} : SlotBelow index nodes t p → nodes (index p) = some (.lam d b) → SlotBelow index nodes t d
  | lamB {p d b : H} : SlotBelow index nodes t p → nodes (index p) = some (.lam d b) → SlotBelow index nodes t b
  | piD {p d b : H} : SlotBelow index nodes t p → nodes (index p) = some (.pi d b) → SlotBelow index nodes t d
  | piB {p d b : H} : SlotBelow index nodes t p → nodes (index p) = some (.pi d b) → SlotBelow index nodes t b
  | letT {p a v b : H} : SlotBelow index nodes t p → nodes (index p) = some (.letE a v b) → SlotBelow index nodes t a
  | letV {p a v b : H} : SlotBelow index nodes t p → nodes (index p) = some (.letE a v b) → SlotBelow index nodes t v
  | letB {p a v b : H} : SlotBelow index nodes t p → nodes (index p) = some (.letE a v b) → SlotBelow index nodes t b
  | projS {p n : H} {f : Nat} {s : H} : SlotBelow index nodes t p → nodes (index p) = some (.proj n f s) →
      SlotBelow index nodes t s

section Below

variable {t : H} (hA : ∀ h, SlotBelow index nodes₀ t h → nodes₁ (index h) = nodes₀ (index h))
include hA

theorem piBodyAt_below {e : H} {k : Nat} {r : H} (he : SlotBelow index nodes₀ t e)
    (h : PiBodyAt index nodes₀ e k r) : PiBodyAt index nodes₁ e k r ∧ SlotBelow index nodes₀ t r := by
  induction h with
  | zero hc => exact ⟨.zero ((hA _ he).trans hc), .piB he hc⟩
  | succ hc _ ih =>
    obtain ⟨h1, h2⟩ := ih (.piB he hc)
    exact ⟨.succ ((hA _ he).trans hc) h1, h2⟩

theorem piBodyAt_below_back {e : H} {k : Nat} {r : H} (he : SlotBelow index nodes₀ t e)
    (h : PiBodyAt index nodes₁ e k r) : PiBodyAt index nodes₀ e k r ∧ SlotBelow index nodes₀ t r := by
  induction h with
  | zero hc =>
    have hc0 := (hA _ he).symm.trans hc
    exact ⟨.zero hc0, .piB he hc0⟩
  | succ hc _ ih =>
    have hc0 := (hA _ he).symm.trans hc
    obtain ⟨h1, h2⟩ := ih (.piB he hc0)
    exact ⟨.succ hc0 h1, h2⟩

theorem piDomainAt_below {e : H} {k : Nat} {r : H} (he : SlotBelow index nodes₀ t e)
    (h : PiDomainAt index nodes₀ e k r) : PiDomainAt index nodes₁ e k r ∧ SlotBelow index nodes₀ t r := by
  induction h with
  | zero hc => exact ⟨.zero ((hA _ he).trans hc), .piD he hc⟩
  | succ hc _ ih =>
    obtain ⟨h1, h2⟩ := ih (.piB he hc)
    exact ⟨.succ ((hA _ he).trans hc) h1, h2⟩

theorem piDomainAt_below_back {e : H} {k : Nat} {r : H} (he : SlotBelow index nodes₀ t e)
    (h : PiDomainAt index nodes₁ e k r) : PiDomainAt index nodes₀ e k r ∧ SlotBelow index nodes₀ t r := by
  induction h with
  | zero hc =>
    have hc0 := (hA _ he).symm.trans hc
    exact ⟨.zero hc0, .piD he hc0⟩
  | succ hc _ ih =>
    have hc0 := (hA _ he).symm.trans hc
    obtain ⟨h1, h2⟩ := ih (.piB he hc0)
    exact ⟨.succ hc0 h1, h2⟩

theorem nodesAvoids_below {e : H} {i : Nat} (he : SlotBelow index nodes₀ t e)
    (h : NodesAvoids index nodes₀ e i) : NodesAvoids index nodes₁ e i := by
  induction h with
  | bound hc hne => exact .bound ((hA _ he).trans hc) hne
  | free hc => exact .free ((hA _ he).trans hc)
  | sort hc => exact .sort ((hA _ he).trans hc)
  | const hc => exact .const ((hA _ he).trans hc)
  | nat hc => exact .nat ((hA _ he).trans hc)
  | str hc => exact .str ((hA _ he).trans hc)
  | bytes hc => exact .bytes ((hA _ he).trans hc)
  | app hc _ _ ih1 ih2 => exact .app ((hA _ he).trans hc) (ih1 (.appF he hc)) (ih2 (.appA he hc))
  | lam hc _ _ ih1 ih2 => exact .lam ((hA _ he).trans hc) (ih1 (.lamD he hc)) (ih2 (.lamB he hc))
  | pi hc _ _ ih1 ih2 => exact .pi ((hA _ he).trans hc) (ih1 (.piD he hc)) (ih2 (.piB he hc))
  | letE hc _ _ _ ih1 ih2 ih3 =>
    exact .letE ((hA _ he).trans hc) (ih1 (.letT he hc)) (ih2 (.letV he hc)) (ih3 (.letB he hc))
  | proj hc _ ih => exact .proj ((hA _ he).trans hc) (ih (.projS he hc))

theorem nodesAvoids_below_back {e : H} {i : Nat} (he : SlotBelow index nodes₀ t e)
    (h : NodesAvoids index nodes₁ e i) : NodesAvoids index nodes₀ e i := by
  induction h with
  | bound hc hne => exact .bound ((hA _ he).symm.trans hc) hne
  | free hc => exact .free ((hA _ he).symm.trans hc)
  | sort hc => exact .sort ((hA _ he).symm.trans hc)
  | const hc => exact .const ((hA _ he).symm.trans hc)
  | nat hc => exact .nat ((hA _ he).symm.trans hc)
  | str hc => exact .str ((hA _ he).symm.trans hc)
  | bytes hc => exact .bytes ((hA _ he).symm.trans hc)
  | app hc _ _ ih1 ih2 =>
    have hc0 := (hA _ he).symm.trans hc
    exact .app hc0 (ih1 (.appF he hc0)) (ih2 (.appA he hc0))
  | lam hc _ _ ih1 ih2 =>
    have hc0 := (hA _ he).symm.trans hc
    exact .lam hc0 (ih1 (.lamD he hc0)) (ih2 (.lamB he hc0))
  | pi hc _ _ ih1 ih2 =>
    have hc0 := (hA _ he).symm.trans hc
    exact .pi hc0 (ih1 (.piD he hc0)) (ih2 (.piB he hc0))
  | letE hc _ _ _ ih1 ih2 ih3 =>
    have hc0 := (hA _ he).symm.trans hc
    exact .letE hc0 (ih1 (.letT he hc0)) (ih2 (.letV he hc0)) (ih3 (.letB he hc0))
  | proj hc _ ih =>
    have hc0 := (hA _ he).symm.trans hc
    exact .proj hc0 (ih (.projS he hc0))

theorem rawUses_below {np f : Nat} : RawUses index nodes₁ t np f ↔ RawUses index nodes₀ t np f :=
  ⟨fun ⟨b, hb, hav⟩ =>
    let ⟨hb0, hbb⟩ := piBodyAt_below_back hA .refl hb
    ⟨b, hb0, fun h => hav (nodesAvoids_below hA hbb h)⟩,
   fun ⟨b, hb, hav⟩ =>
    let ⟨hb1, hbb⟩ := piBodyAt_below hA .refl hb
    ⟨b, hb1, fun h => hav (nodesAvoids_below_back hA hbb h)⟩⟩

theorem rawSupport_below {np g j : Nat} :
    RawSupport index nodes₁ t np g j ↔ RawSupport index nodes₀ t np g j := by
  constructor
  · intro h
    induction h with
    | direct hj hd hav =>
      obtain ⟨hd0, hdb⟩ := piDomainAt_below_back hA .refl hd
      exact .direct hj hd0 (fun h => hav (nodesAvoids_below hA hdb h))
    | trans _ hj hd hav ih =>
      obtain ⟨hd0, hdb⟩ := piDomainAt_below_back hA .refl hd
      exact .trans ih hj hd0 (fun h => hav (nodesAvoids_below hA hdb h))
  · intro h
    induction h with
    | direct hj hd hav =>
      obtain ⟨hd1, hdb⟩ := piDomainAt_below hA .refl hd
      exact .direct hj hd1 (fun h => hav (nodesAvoids_below_back hA hdb h))
    | trans _ hj hd hav ih =>
      obtain ⟨hd1, hdb⟩ := piDomainAt_below hA .refl hd
      exact .trans ih hj hd1 (fun h => hav (nodesAvoids_below_back hA hdb h))

theorem supportConv_below {ζ : Sigs} {E : Env ζ} {nl np k : Nat} {PW posCtx : Ctx ζ nl 0 (np + k)}
    {p : Perm k} {nf : Nat} {g : Fin k}
    (h : SupportConv index E nodes₀ t PW posCtx p nf g) : SupportConv index E nodes₁ t PW posCtx p nf g := by
  obtain ⟨m, ΓS, incl, A, τ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨m, ΓS, incl, A, τ, h1, h2, fun j hj => (rawSupport_below hA).trans (h3 j hj), h4, h5, h6,
    fun q' hq' hnf hmen => ?_, h8⟩
  obtain ⟨hlt, hsup, huse, v, hv, hτ⟩ := h7 q' hq' hnf hmen
  exact ⟨hlt, (rawSupport_below hA).mpr hsup, (rawUses_below hA).mpr huse, v, hv, hτ⟩

/-- The written constructor telescope at `t` moves to cells that agree at every slot below `t`. -/
theorem writtenCtorTele_below {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable H E pre} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)} {hi : IsEmpty (Fin (ι.nindices sSort))}
    {dec : IndBlockDecor E η} {ty : Expr ζ ι.nlevels 0}
    (h : WrittenCtorTele index E η B nodes₀ t sSort c hi dec ty) :
    WrittenCtorTele index E η B nodes₁ t sSort c hi dec ty := by
  obtain ⟨Pw, w, hty, hPw, hok₁, hok₂, hw, hhd, huses, hsupp⟩ := h
  exact ⟨Pw, w, hty, hPw, hok₁, hok₂, hw, hhd, fun f hf => (rawUses_below hA).trans (huses f hf),
    fun g => supportConv_below hA (hsupp g)⟩

end Below

end Layered.Check
