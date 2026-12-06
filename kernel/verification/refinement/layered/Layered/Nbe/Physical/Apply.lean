import Layered.Nbe.Physical.Contracts

/-!
# Physical-Gate Proof 5: `apply` (`Proof.Core.apply`)

Proves `apply_step` on the 178-component `Proof.Core` block:
- `Neutral (.Const n _ .Constructor) 0#u32` with `some n = en.known.nat_succ` and `nat_value a = some bu`:
  allocates `nat (bu + 1)` via `Inv.of_nat` (`Derives.succLit`).
- All other `Neutral head sp`: allocates via `Inv.of_neutral_apply_slice`, using `Inv.spinesPos`
  (`sp ≠ 0#u32 → args ≠ []`) and `Inv.valsClass` to establish `NeutralApplication`
  (`Derives.neutralApp`).
- `Lam d env1 body`: extends via `Inv.of_extend`, combines `ClosureOriginOK` (`HasFree W body →
  ∃ c, G.handles.val f = .dependent c`) with `hc.eval` (`Derives.beta`).
- Non-function values: returns `Err` via `diagnostic`, preserving `EnginePost.refl`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

private def ApplyResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (f a : nbe.V) (vf va : CVal) (r : core.result.Result nbe.V nbe.Failure) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err _ => True
    | .Ok out =>
      ∃ vr, ReadsVal (EngineRd en') out vr ∧
        ScopedBy (fun k => vf.Below k ∧ va.Below k) vr ∧
        UsableBy ((G.handles.val f).join (G.handles.val a)) (G'.handles.val out) ∧
        Evidence W G'.locals ((G.handles.val f).join (G.handles.val a)) (.apply vf va vr)

private theorem view_nat_value_none {en : nbe.Engine} {vw : nbe.View} {v : nbe.V} {a : CVal}
    (hvw : nbe.Engine.view en = ok vw) (hread : ReadsVal (EngineRd en) v a)
    (hnat : nbe.View.nat_value vw v = ok none) :
    ∀ k, a ≠ .nat k := by
  unfold nbe.View.nat_value at hnat
  obtain ⟨v1, hv1, hnat⟩ := bind_eq_ok hnat
  obtain ⟨sl, _, _, hsv⟩ := view_val_spec hvw hv1
  cases v1 with
  | Nat idx =>
    simp only [lift, bind_ok] at hnat
    obtain ⟨_, _, hnat⟩ := bind_eq_ok hnat
    cases Result.ok_injective hnat
  | «Sort» _ | Str _ | Neutral _ _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
    intro k hEq; subst hEq
    cases hread with
    | nat hv _ => rw [hsv] at hv; cases hv

private theorem option_u32_eq_iff {x y : Option U32} {b : Bool}
    (h : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 x y = ok b) :
    b = true ↔ x = y := by
  unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq at h
  cases x <;> cases y <;> simp at h
  · subst h; simp
  · subst h; simp
  · subst h; simp
  · cases h; simp

private theorem evalOrigin_refines_join {W : World} {Δ : Ctx} {H : Handles}
    {f a : nbe.V} {env1 env2 : nbe.EnvId} {body : U32}
    (hallowF : (H.val f).Allows Δ) (hallowA : (H.val a).Allows Δ)
    (hlamUs : UsableBy (H.val f) (H.env env1))
    (hlamFree : HasFree W body → ∃ c, H.val f = .dependent c)
    (henv2 : UsableBy ((H.env env1).join (H.val a)) (H.env env2)) :
    (evalOrigin W Δ H env2 body).Refines ((H.val f).join (H.val a)) := by
  intro Δ' hΔ'
  have hfa := LocalOrigin.join_allows_refines hallowF hallowA
  have hF' : (H.val f).Allows Δ' := hfa.2.1 Δ' hΔ'
  have hA' : (H.val a).Allows Δ' := hfa.2.2 Δ' hΔ'
  unfold evalOrigin
  by_cases hfree : HasFree W body
  · simp only [hfree, ↓reduceIte]
    obtain ⟨c, hfc⟩ := hlamFree hfree
    have hcΔ : Δ.context = c := by rw [hfc] at hallowF; exact hallowF
    have hcΔ' : Δ'.context = c := by rw [hfc] at hF'; exact hF'
    change Δ'.context = Δ.context
    omega
  · simp only [hfree, ↓reduceIte]
    have he1A' : ((H.env env1).join (H.val a)).Allows Δ' :=
      (LocalOrigin.join_allows_refines (hlamUs Δ' hF') hA').1
    exact henv2 Δ' he1A'

private theorem apply_neutral_ok {W G Δ} {en en' : nbe.Engine}
    {f a : nbe.V} {hd : nbe.Head} {sp : U32} {ch : CHead} {args : List CVal}
    {bvs : List nbe.V} {va : CVal} {r : core.result.Result nbe.V nbe.Failure}
    (hinv : Inv W G Δ en)
    (hsv : (EngineRd en).slotVal f = some (.Neutral hd sp))
    (hh : Reads (EngineRd en) .head hd ch)
    (hspR : Reads (EngineRd en) .spine sp args)
    (hbvs : SpineHandles (EngineRd en) sp bvs)
    (hreadA : ReadsVal (EngineRd en) a va)
    (hallowF : (G.handles.val f).Allows Δ)
    (hallowA : (G.handles.val a).Allows Δ)
    (hna : NeutralApplication W ch args va)
    (h : (do
      let s ← lift (Array.to_slice (Array.make 1#usize [a]))
      let (v2, self1) ← nbe.Engine.neutral_apply_slice en hd sp s
      ok (core.result.Result.Ok v2, self1)) = ok (r, en')) :
    ApplyResult W G Δ en en' f a (.neutral ch args) va r := by
  simp only [lift, bind_ok] at h
  obtain ⟨⟨v2, self1⟩, hnas, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hsliceVal : (Array.to_slice (Array.make 1#usize [a])).val = [a] := rfl
  have hextra : List.Forall₂ (ReadsVal (EngineRd en))
      (Array.to_slice (Array.make 1#usize [a])).val [va] := by
    rw [hsliceVal]
    exact .cons hreadA .nil
  have ⟨hGfEq, hargUs⟩ := hinv.neuOrigin f hd sp bvs hsv hbvs
  have hfa := LocalOrigin.join_allows_refines hallowF hallowA
  have hjoinEq :
      ((headOrigin G (EngineRd en) hd).join (LocalOrigin.joinList (bvs.map G.handles.val))).join
        (LocalOrigin.joinList ((Array.to_slice (Array.make 1#usize [a])).val.map G.handles.val)) =
      (G.handles.val f).join (G.handles.val a) := by
    rw [← hGfEq, hsliceVal]
    simp [LocalOrigin.joinList, LocalOrigin.join_independent_right]
  have hcompat : ∀ u ∈ bvs ++ (Array.to_slice (Array.make 1#usize [a])).val,
      UsableBy (((headOrigin G (EngineRd en) hd).join (LocalOrigin.joinList (bvs.map G.handles.val))).join
        (LocalOrigin.joinList ((Array.to_slice (Array.make 1#usize [a])).val.map G.handles.val)))
        (G.handles.val u) := by
    rw [hjoinEq]
    intro u hu
    rw [hsliceVal] at hu
    rcases List.mem_append.mp hu with hub | hua
    · exact (hargUs u hub).trans hfa.2.1
    · simp at hua; subst hua; exact hfa.2.2
  obtain ⟨G', hp, hreadV2, hGv2⟩ := Inv.of_neutral_apply_slice hinv hh hspR hbvs hextra
    (fun n ls c hh' => hinv.valsClass f hd sp n ls c hsv hh') hcompat hnas
  rw [hjoinEq] at hGv2
  refine ⟨G', hp, .neutral ch (args ++ [va]), hreadV2, ?_, ?_, fun _ _ _ => .neutralApp hna⟩
  · intro k ⟨hfB, haB⟩
    cases hfB with
    | neutral hhB hargsB =>
      refine .neutral hhB (fun x hx => ?_)
      rcases List.mem_append.mp hx with hx | hx
      · exact hargsB x hx
      · simp at hx; subst hx; exact haB
  · rw [hGv2]; exact LocalOrigin.Refines.refl _

/-- Physical-gate step theorem for `nbe.Engine.apply` on `Proof.Core`. -/
theorem apply_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ApplySpec W (Proof.Core.apply (Proof.Core.body fs)) := by
  rw [Proof.Core.apply.eq_body]
  intro G Δ en en' f a vf va r hinv hreadF hreadA hbelF hbelA hallowF hallowA h
  core_opaque dsimp only [Proof.Core.apply.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨slot, _, _, hsv⟩ := view_val_spec hvw hv1
  cases v1 with
  | Neutral hd sp =>
    cases hreadF with
    | @neutral _ _ _ ch args hv hh hspR =>
      rw [hsv] at hv; cases hv
      obtain ⟨bvs, hbvs, _⟩ := SpineHandles.of_reads hspR
      cases hd with
      | Const n lvls c =>
        cases hh with
        | @const _ _ _ us hlvls =>
          dsimp only at h
          split at h
          · have hargsNil : args = [] := by
              cases hspR with
              | @spine _ nd vs _ hnd hvs hlen _ _ =>
                change (EngineRd en).s.spines.val[0]? = some nd at hnd
                rw [hinv.cache.spines0] at hnd; cases hnd
                exact List.eq_nil_of_length_eq_zero (by rw [← hlen, hvs]; rfl)
            subst hargsNil
            cases c with
            | Constructor =>
              obtain ⟨b, hb, h⟩ := bind_eq_ok h
              have hbIff := option_u32_eq_iff hb
              cases b with
              | true =>
                have hns : W.known.nat_succ = some n := by
                  rw [← hinv.world.known]; exact (hbIff.mp rfl).symm
                obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
                obtain ⟨o, ho, h⟩ := bind_eq_ok h
                cases o with
                | some bu0 =>
                  have hvaEq : va = .nat bu0.val := view_nat_value_spec hv2 hreadA ho
                  subst hvaEq
                  obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
                  obtain ⟨bu, hbu, h⟩ := bind_eq_ok h
                  obtain ⟨bu1, hbu1, h⟩ := bind_eq_ok h
                  obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
                  obtain ⟨⟨v3, self1⟩, hnat, h⟩ := bind_eq_ok h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  cases o1 with
                  | none => exact absurd rfl (view_nat_value_none hv2 hreadA ho1 bu0.val)
                  | some bu' =>
                    have hbu'Val : bu0.val = bu'.val :=
                      CVal.nat.inj (view_nat_value_spec hv2 hreadA ho1)
                    have hbuEq : bu = bu' := by
                      unfold core.option.Option.unwrap at hbu
                      exact (Result.ok_injective hbu).symm
                    subst hbuEq
                    have hbu1Eq : bu1 = ⟨1⟩ := by
                      rw [num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.one_spec] at hbu1
                      exact (Result.ok_injective hbu1).symm
                    subst hbu1Eq
                    have hn1Eq : n1 = ⟨bu.val + 1⟩ := by
                      rw [Shared0BigUint.Insts.CoreOpsArithAddBigUintBigUint.add_spec] at hn1
                      exact (Result.ok_injective hn1).symm
                    subst hn1Eq
                    obtain ⟨G', hp, hreadV3, hGv3⟩ := Inv.of_nat hinv hnat
                    rw [← hbu'Val] at hreadV3
                    refine ⟨G', hp, .nat (bu0.val + 1), hreadV3, fun _ _ => CVal.Below.nat, ?_, ?_⟩
                    · rw [hGv3]; exact LocalOrigin.Refines.independent _
                    · exact fun _ _ _ => .succLit hns
                | none =>
                  have hnotNat : ∀ k, va ≠ .nat k := view_nat_value_none hv2 hreadA ho
                  have hna : NeutralApplication W (.const n us .Constructor) [] va :=
                    ⟨fun ⟨_, _, k, _, _, _, hnatEq⟩ => hnotNat k hnatEq,
                     fun _ _ k _ _ hnatEq => absurd hnatEq (hnotNat k)⟩
                  exact apply_neutral_ok hinv hsv (.const hlvls) hspR hbvs hreadA
                    hallowF hallowA hna h
              | false =>
                have hnsNe : W.known.nat_succ ≠ some n := by
                  intro heq
                  have h1 : some n = en.known.nat_succ := by rw [hinv.world.known]; exact heq.symm
                  exact Bool.false_ne_true (hbIff.mpr h1)
                have hcis : W.ClassIs n .Constructor := by
                  rcases hinv.valsClass f (.Const n lvls .Constructor) 0#u32 n lvls .Constructor hsv rfl with
                    heq | hne
                  · exact ⟨heq.symm, fun h' => by cases h'⟩
                  · cases hne
                have hna : NeutralApplication W (.const n us .Constructor) [] va :=
                  ⟨fun ⟨n', _, _, hns', hhd, _, _⟩ => by
                    cases hhd; exact hnsNe hns',
                   fun n' _ _ hhd _ _ => by
                    cases hhd; exact hcis⟩
                exact apply_neutral_ok hinv hsv (.const hlvls) hspR hbvs hreadA
                  hallowF hallowA hna h
            | Opaque | Definition | Inductive | Recursor | QuotMk | QuotLift | QuotInd =>
              exact apply_neutral_ok hinv hsv (.const hlvls) hspR hbvs hreadA
                hallowF hallowA
                ⟨(fun ⟨_, _, _, _, hhd, _, _⟩ => by cases hhd),
                 (fun _ _ _ hhd _ _ => by cases hhd)⟩ h
          · rename_i hspNe
            have hargsNe : args ≠ [] := hinv.spine_nonempty_of_ne_zero hspR hspNe
            have hna : NeutralApplication W (.const n us c) args va :=
              ⟨fun ⟨_, _, _, _, _, hnil, _⟩ => hargsNe hnil,
               fun _ _ _ _ hnil _ => absurd hnil hargsNe⟩
            exact apply_neutral_ok hinv hsv (.const hlvls) hspR hbvs hreadA
              hallowF hallowA hna h
      | Var _ _ | Local _ | Proj _ _ _ =>
        dsimp only at h
        have hna : NeutralApplication W ch args va :=
          ⟨(fun ⟨_, _, _, _, hhd, _, _⟩ => by cases hh; cases hhd),
           (fun _ _ _ hhd _ _ => by cases hh; cases hhd)⟩
        exact apply_neutral_ok hinv hsv hh hspR hbvs hreadA hallowF hallowA hna h
    | sort hv | nat hv | str hv | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | Lam d env1 body =>
    cases hreadF with
    | @lam _ _ _ _ σ hv hσ =>
      rw [hsv] at hv; cases hv
      obtain ⟨hlamUs, _, hlamFree⟩ := hinv.closureOrigin.1 f d env1 body (.inl hsv)
      obtain ⟨⟨env2, self1⟩, hext, h⟩ := bind_eq_ok h
      obtain ⟨G1, hp1, hσ2, hGenv2⟩ := Inv.of_extend hinv hσ hreadA (hlamUs Δ hallowF) hallowA hext
      have hfa := LocalOrigin.join_allows_refines hallowF hallowA
      have hGf1 : G1.handles.val f = G.handles.val f := hp1.ghost.vals f _ hsv
      have hGa1 : G1.handles.val a = G.handles.val a := hp1.ghost.valOrigin hreadA
      have hGenv1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hσ
      have hGenv2' : UsableBy ((G1.handles.env env1).join (G1.handles.val a)) (G1.handles.env env2) := by
        rw [hGenv1, hGa1]; exact hGenv2
      have hlamUs1 : UsableBy (G1.handles.val f) (G1.handles.env env1) := by
        rw [hGf1, hGenv1]; exact hlamUs
      have hlamFree1 : HasFree W body → ∃ c, G1.handles.val f = .dependent c := by
        rw [hGf1]; exact hlamFree
      have hevRef : (evalOrigin W Δ G1.handles env2 body).Refines ((G.handles.val f).join (G.handles.val a)) := by
        rw [← hGf1, ← hGa1]
        exact evalOrigin_refines_join (hGf1.symm ▸ hallowF) (hGa1.symm ▸ hallowA)
          hlamUs1 hlamFree1 hGenv2'
      have hallowEnv2 : (G1.handles.env env2).Allows Δ :=
        hGenv2 Δ (LocalOrigin.join_allows_refines (hlamUs Δ hallowF) hallowA).1
      have hbel2 : (σ.push va).Below self1.d.val :=
        hp1.sameD.symm ▸ CEnv.Below.push (CVal.Below.lam_inv hbelF) hbelA
      obtain ⟨G2, hp2, hevOut⟩ := hc.eval hp1.inv hσ2 hbel2 hallowEnv2 h
      have hp12 := hp1.trans hp2
      cases r with
      | Err e0 => exact ⟨G2, hp12, trivial⟩
      | Ok out =>
        obtain ⟨vr, hvr, hsc, hu, hev⟩ := hevOut
        have hevOrig2 : evalOrigin W Δ G2.handles env2 body = evalOrigin W Δ G1.handles env2 body := by
          unfold evalOrigin
          rw [hp2.ghost.envOrigin hσ2]
        rw [hevOrig2] at hu hev
        refine ⟨G2, hp12, vr, hvr, ?_, hu.trans hevRef, ?_⟩
        · intro k ⟨hfB, haB⟩
          cases hfB with
          | lam hσB => exact hsc k (CEnv.Below.push hσB haB)
        · intro Δ' hcur hΔ'
          exact .beta (hev Δ' hcur (hevRef Δ' hΔ'))
    | sort hv | nat hv | str hv | neutral hv _ _ | pi hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | «Sort» _ | Nat _ | Str _ | Pi _ _ _ | LamType _ _ _ | Unused =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, trivial⟩

end Layered.Nbe.Physical
