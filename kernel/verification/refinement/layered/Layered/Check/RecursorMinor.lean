import Layered.Check.RecursorCanon

/-!
# A Recursor's Minor Premises Against the Public Ones

Each minor premise binds its constructor's fields, the induction hypotheses of its recursive fields, and returns the
motive at the constructor's target indices applied to the constructor. Read over the parameters and motives, it is
convertible to the public minor premise type `publicCaseType`.

Coverage restriction: a recursive field has an empty argument telescope (its type is the family applied to the
parameters and indices); `Acc`-like and infinitary families such as `Nat → T` fields are not covered.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalTele ExprDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell UnivDenotes listToFinFun
    publicRecrTele publicPrimaryCaseBinders publicAuxCaseBinders recrHeadSpecWithPerm publicCaseType
    publicCaseTele)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

theorem PeelRaw.toRawPiPeel {r r' : RawTerm} {n : Nat} (h : PeelRaw r n r') :
    rawPiPeel r n = some r' ∧ ∀ j < n, ∃ a b, rawPiPeel r j = some (.pi a b) := by
  induction h with
  | zero => exact ⟨by rename_i r; cases r <;> rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | @succ ra rb rbF m _ ih =>
    refine ⟨by simpa [Layered.Check.rawPiPeel] using ih.1, fun j hj => ?_⟩
    cases j with
    | zero => exact ⟨ra, rb, rfl⟩
    | succ j =>
      obtain ⟨a, b, hab⟩ := ih.2 j (by omega)
      exact ⟨a, b, by simpa [Layered.Check.rawPiPeel] using hab⟩

theorem PeelRaw.maxBound_le {r r' : RawTerm} {n : Nat} (h : PeelRaw r n r') : r'.maxBound ≤ r.maxBound + n := by
  induction h with
  | zero => omega
  | @succ ra rb rbF m _ ih =>
    simp only [RawTerm.maxBound]
    omega

/-- **A constructor's fields over the parameters and motives.** A constructor whose type reads as a type convertible to
`Π Pc, B` has its parameter-instantiated tail, at the handle the minor premise walk starts from, read over the
parameters `Δ1` extended by the motives `ΔM` as a type convertible to `B` weakened past the motives. -/
theorem ctor_base_read {L : LogicalWorld} {np : Nat} {Pc : Metalean.Ctx L.ζ L.ps.length 0 np}
    {B : Expr L.ζ L.ps.length np} {pqs : List (U32 × RawTerm)}
    (hn : np = 0 + ((pqs.map (·.1)).reverse).length)
    {Δ1 : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((pqs.map (·.1)).reverse).length)} (hok1 : L.E[Δ1] ⊢ ok)
    (hΓP : CtxEquiv L.E Δ1 (ctxRecast rfl hn Pc)) {S : List U32}
    {ΔM : Metalean.Ctx L.ζ L.ps.length (0 + ((pqs.map (·.1)).reverse).length)
      (0 + (S ++ (pqs.map (·.1)).reverse).length)} (hok2 : L.E[Δ1 ++ ΔM] ⊢ ok)
    (hndP : (pqs.map (·.1)).Nodup) (hdisj : ∀ x ∈ S, x ∉ (pqs.map (·.1)).reverse)
    {ty : U32} {R rbP : RawTerm} {ty' : Expr L.ζ L.ps.length 0} (hR : RawTermDenotes L.nodes ty R)
    (hmb : R.maxBound = 0)
    (hd : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ty ty')
    (hpt : ExprProjTeleOK L.E L.B L.nodes ty ty') (hEq : L.E[.nil] ⊢ ty' ≡ Pc.pi B typ)
    (hpeel : PeelRaw R np rbP) {h : U32}
    (hh : RawTermDenotes L.nodes h (rbP.substBlock (pqs.map fun q => RawTerm.free q.1) 0)) :
    ∃ T : Expr L.ζ L.ps.length (0 + (S ++ (pqs.map (·.1)).reverse).length),
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Δ1 ++ ΔM))
        (extendFreeStack (k := 0) (fun _ => none) (S ++ (pqs.map (·.1)).reverse)) h T ∧
      ExprProjTeleOK L.E L.B L.nodes h T ∧
      L.E[Δ1 ++ ΔM] ⊢ T ≡ (exprRecast rfl hn B).rename (midRen (Tele.le ΔM) 0) typ := by
  obtain ⟨hpp, hlit⟩ := hpeel.toRawPiPeel
  have hEq' : L.E[.nil] ⊢ ty' ≡ (ctxRecast rfl hn Pc).pi (exprRecast rfl hn B) typ := by
    rw [pi_ctxRecast]; exact hEq
  obtain ⟨c', R', T, hR', hc', hdT, hpT, hTB⟩ := family_tail_read (k := np) (by omega) hR hd hpt hlit hEq' hΓP
  rw [hpp] at hR'
  cases hR'
  have hlenX : (pqs.map (·.1)).length = np := by simp at hn; simp; omega
  obtain ⟨hdO, hpO⟩ := exprDenotes_openFree_aux (k := 0) (fun _ => none) (pqs.map (·.1)) (fun _ _ => rfl) hndP
    hdT hpT 0 (by simp) (fun fv => by rw [liftFreeN_none']; rfl) hc'
    (by have := hpeel.maxBound_le; omega) (by rw [List.map_map]; exact hh)
  have hφO : (fun fv => (liftFreeN 0 (extendFreeStack (k := 0) (fun _ => none) (pqs.map (·.1)).reverse) fv).map
      (fun v => (⟨v.val, by have := revLen (pqs.map (·.1)); omega⟩ :
        Var (0 + ((pqs.map (·.1)).reverse).length)))) =
      extendFreeStack (k := 0) (fun _ => none) (pqs.map (·.1)).reverse := by
    funext fv
    simp only [liftFreeN]
    cases extendFreeStack (k := 0) (fun _ => none) (pqs.map (·.1)).reverse fv <;> rfl
  rw [hφO] at hdO
  obtain ⟨u, hu⟩ := hTB.left
  have hφ : ∀ fv v, extendFreeStack (k := 0) (fun _ => none) (pqs.map (·.1)).reverse fv = some v →
      extendFreeStack (k := 0) (fun _ => none) (S ++ (pqs.map (·.1)).reverse) fv =
        some (midRen (Tele.le ΔM) 0 v) := by
    intro fv v hv
    have hfc := mem_of_extendFreeStack_none hv
    rw [extendFreeStack_append_lift _ S _ (fun hm => hdisj fv hm hfc), hv]
    simp only [Option.map_some]
    congr 1
    unfold midRen
    split
    · rfl
    · rename_i hlt; exact absurd v.isLt (by omega)
  obtain ⟨hdW, hpW⟩ := exprDenotes_weaken_mid (X := ΔM) (Δ := .nil) (k := 0) hok2 .nil hok1 hdO hpO hh
    (by
      have hmbS := maxBound_substBlock_free (pqs.map (·.1)) rbP 0 (by have := hpeel.maxBound_le; simp at hlenX ⊢; omega)
      simp only [List.map_map, Function.comp_def] at hmbS
      exact Nat.le_zero.mp hmbS)
    ⟨_, hu⟩ hφ
  refine ⟨_, hdW, hpW, ?_⟩
  have hs := TypeEq.substitution (substWF_append_weaken Δ1 ΔM hok2) hTB
  rw [subst_emb_eq_rename (Tele.le ΔM), subst_emb_eq_rename (Tele.le ΔM)] at hs
  exact hs

#print axioms ctor_base_read

theorem exprRecast_trans {ζ : Sigs} {ℓ n n' n'' : Nat} (h : n = n') (h' : n' = n'') (e : Expr ζ ℓ n) :
    exprRecast rfl h' (exprRecast rfl h e) = exprRecast rfl (h.trans h') e := by
  subst h h'; rfl

theorem rename_exprRecast_pi {ζ : Sigs} {ℓ np n M N a : Nat} (hn : np = n) (hM : M = N) (h : n ≤ N)
    (hb' : M + a = N + a) (SF : Metalean.Ctx ζ ℓ np (np + a)) (Ret : Expr ζ ℓ (np + a)) :
    (exprRecast rfl hn (SF.pi Ret)).rename (midRen h 0) =
      (teleRecast hM hb' (Metalean.Ctx.substN (fun v : Var np => (Expr.var ⟨v.val, by omega⟩ : Expr ζ ℓ M)) a SF)).pi
        (exprRecast rfl hb' (Ret.subst (Subst.liftN (fun v : Var np => (Expr.var ⟨v.val, by omega⟩ : Expr ζ ℓ M)) a))) := by
  subst hn hM
  change (SF.pi Ret).rename (midRen h 0) = (Metalean.Ctx.substN _ a SF).pi (Ret.subst _)
  rw [← subst_emb_eq_rename h, Metalean.Ctx.pi_subst]

/-- **A minor premise's fields.** The field locals a minor premise's `FieldPeel` walk opens over the constructor's
parameter-instantiated tail read, over the parameters and motives `Γ2`, as a telescope entrywise convertible to the
public fields, ending at a type convertible to the public return type. -/
theorem minor_fields_read {L : LogicalWorld} {gs : Option inductive.Gadgets}
    (hG : ∀ g, gs = some g → GadgetsSound L g.unary.val g.binary.val)
    {c2 : List U32} {Γ2 : Metalean.Ctx L.ζ L.ps.length 0 (0 + c2.length)} (hok2 : L.E[Γ2] ⊢ ok)
    {np M a : Nat} (hle : np ≤ M) (hM : M = 0 + c2.length)
    {SF : Metalean.Ctx L.ζ L.ps.length np (np + a)} {Ret : Expr L.ζ L.ps.length (np + a)}
    {h : U32} {r rbF : RawTerm} {T : Expr L.ζ L.ps.length (0 + c2.length)}
    (hh : RawTermDenotes L.nodes h r) (hmb : r.maxBound = 0)
    (hdT : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ2)
      (extendFreeStack (k := 0) (fun _ => none) c2) h T)
    (hpT : ExprProjTeleOK L.E L.B L.nodes h T)
    (hTE : L.E[Γ2] ⊢ T ≡ (teleRecast hM (by omega) (Metalean.Ctx.substN
      (fun v : Var np => (Expr.var ⟨v.val, by omega⟩ : Expr L.ζ L.ps.length M)) a SF)).pi
        (exprRecast rfl (by omega : M + a = 0 + c2.length + a) (Ret.subst (Subst.liftN
          (fun v : Var np => (Expr.var ⟨v.val, by omega⟩ : Expr L.ζ L.ps.length M)) a))) typ)
    {fqs : List (U32 × RawTerm)} (hpeel : FieldPeel gs r List.nil fqs rbF)
    (hpw : fqs.Pairwise (fun a b => a.1.val < b.1.val))
    (hfr : ∀ q ∈ fqs, extendFreeStack (k := 0) (fun _ => none) c2 q.1 = none)
    (hloc : ∀ q ∈ fqs, ∃ a, RawTermDenotes L.nodes a q.2) (hlen : fqs.length = a) :
    ∃ (ΔF : Metalean.Ctx L.ζ L.ps.length (0 + c2.length) (0 + c2.length + ((fqs.map (·.1)).reverse).length))
      (t' : Expr L.ζ L.ps.length (0 + c2.length + ((fqs.map (·.1)).reverse).length))
      (hbF : M + a = 0 + c2.length + ((fqs.map (·.1)).reverse).length),
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (extendFreeStack (k := 0) (fun _ => none) c2)
        List.nil (varTele Γ2) fqs ((fqs.map (·.1)).reverse) ΔF (varTele (Γ2 ++ ΔF)) ∧
      L.E[Γ2 ++ ΔF] ⊢ ok ∧ (∀ q ∈ fqs, q.2.maxBound = 0) ∧
      CtxEquiv L.E (Γ2 ++ ΔF) (Γ2 ++ teleRecast hM hbF (Metalean.Ctx.substN
        (fun v : Var np => (Expr.var ⟨v.val, by omega⟩ : Expr L.ζ L.ps.length M)) a SF)) ∧
      L.E[Γ2 ++ ΔF] ⊢ t' ≡ exprRecast rfl hbF (Ret.subst (Subst.liftN
        (fun v : Var np => (Expr.var ⟨v.val, by omega⟩ : Expr L.ζ L.ps.length M)) a)) typ ∧
      ∃ cEnd, RawTermDenotes L.nodes cEnd rbF ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Γ2 ++ ΔF))
          (liftFreeN ((fqs.map (·.1)).reverse).length (extendFreeStack (k := 0) (fun _ => none) c2)) cEnd t' ∧
        ExprProjTeleOK L.E L.B L.nodes cEnd t' := by
  obtain ⟨u, hu⟩ := hTE.left
  obtain ⟨clos', ΔF, t', hclos', hbind, hok, hpi, hmbq, cEnd, hcR, hcD, hcP⟩ :=
    fieldPeel_read hG hpeel List.nil Γ2 h T rfl (by simpa using hpw) (by simpa using hfr) hloc hok2 ⟨u, hu⟩ hh
      (by simp [hmb]) hdT hpT
  simp only [List.nil_append] at hclos'
  subst hclos'
  have hlenF : ((fqs.map (·.1)).reverse).length = a := by simp [hlen]
  have hbF : M + a = 0 + c2.length + ((fqs.map (·.1)).reverse).length := by omega
  have htot := hpi.trans (ctxEquiv_pi_typeEq L.hE hok2 (CtxEquiv.refl hok2) hTE)
  obtain ⟨hctx, ht'⟩ := ctx_rel_pi_inj L.hE (by omega : 0 + c2.length + ((fqs.map (·.1)).reverse).length =
    0 + c2.length + a) hok htot
  rw [teleRecast_trans] at hctx
  rw [exprRecast_trans] at ht'
  exact ⟨ΔF, t', hbF, hbind, hok, hmbq, hctx, ht', cEnd, hcR, hcD, hcP⟩

#print axioms minor_fields_read

/-- Convertible family types of the same family have convertible indices. -/
theorem typeEq_ind_inj {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls ls' : Fin ι.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}
    (h : E[Γ] ⊢ .ind η s ls ps₁ is₁ ≡ .ind η s ls' ps₂ is₂ typ) :
    ls = ls' ∧ ∀ i, ∃ t : Expr ζ ℓ n, E[Γ] ⊢ is₁ i ≡ is₂ i : t := by
  obtain ⟨l, hd⟩ := h.sort_uniq hE hΓ
  obtain ⟨_, _, -, -, hsort⟩ := DefeqR.ind_inv hd.left
  have hd' := Defeq.retype hE hΓ hd (hsort.conv hd.left)
  obtain ⟨hls, -, his⟩ := Defeq.ind_inj hE hΓ hd'
  exact ⟨hls, his⟩

#print axioms typeEq_ind_inj

end Layered.Check
