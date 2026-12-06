import Layered.Nbe.Physical.Contracts

/-!
# Physical-Gate Proof 1: `eval_leaf` (`Proof.Core.eval_leaf`)

Proves `eval_leaf_step`: under `CoreContract W fs`, the body of `nbe.Engine.eval_leaf`
in the 178-component `Proof.Core` block satisfies `EvalFnSpec W` (including `prop_val`
caching, `s.consts` caching for `Sort` and `Const`, `Free` delegation to `local`, and
`Nat`/`Str` literal interning, with uniform `EnginePost` on both `Ok` and `Err`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

private theorem forall₂_unique {α β : Type} {P : α → β → Prop}
    (hf : ∀ x y₁ y₂, P x y₁ → P x y₂ → y₁ = y₂) :
    ∀ {xs : List α} {ys₁ ys₂ : List β}, List.Forall₂ P xs ys₁ → List.Forall₂ P xs ys₂ → ys₁ = ys₂
  | [], [], [], .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons h1 t1, .cons h2 t2 => by
    rw [hf _ _ _ h1 h2, forall₂_unique hf t1 t2]

private theorem substReads_functional {R : Rd} {s : U32} {f₁ f₂ : Assign → Assign}
    (h₁ : R.SubstReads s f₁) (h₂ : R.SubstReads s f₂) : f₁ = f₂ := by
  rcases h₁ with ⟨hn1, hf1⟩ | ⟨hne1, sb1, us1, hg1, hl1, hf1⟩
  · rcases h₂ with ⟨_, hf2⟩ | ⟨hne2, _⟩
    · exact hf1.trans hf2.symm
    · exact absurd hn1 hne2
  · rcases h₂ with ⟨hn2, _⟩ | ⟨_, sb2, us2, hg2, hl2, hf2⟩
    · exact absurd hn2 hne1
    · rw [hg1] at hg2; cases hg2
      have hus : us1 = us2 := by
        obtain ⟨l1, h1, hf1'⟩ := hl1
        obtain ⟨l2, h2, hf2'⟩ := hl2
        rw [h1] at h2; cases h2
        exact forall₂_unique (P := R.LvlReads) (fun _ _ _ ha hb => LvlEval.functional ha hb) hf1' hf2'
      subst hus
      exact hf1.trans hf2.symm

private theorem pack_inj_u32 {a b c d : U32}
    (h : a.val * 2 ^ 32 + b.val = c.val * 2 ^ 32 + d.val) : a = c ∧ b = d := by
  have hb : b.val < 2 ^ 32 := b.hBounds
  have hd : d.val < 2 ^ 32 := d.hBounds
  exact ⟨UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega)⟩

private theorem eval_leaf_consts_hit {W G Δ} {en : nbe.Engine} {env1 : nbe.EnvId}
    {e : U32} {σ : CEnv} {v1 : nbe.V} {nd : nbe.EnvNode} {key : U64}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ)
    (hgetE : (EngineRd en).envAt env1 = some (Rd.EnvCore.ofNode nd))
    (hkey : table.pack nd.subst e = ok key)
    (hget : table.Table.get nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      en.s.consts key = ok (some v1)) :
    EvalResult W G Δ en en env1 e σ (.Ok v1) := by
  obtain ⟨s0, e0, f0, a, hkEq, hsr0, hrV, hclA, hGv, hev⟩ :=
    hinv.cache.consts key v1 (table_get_has' hget)
  have hkv : key.val = nd.subst.val * 2 ^ 32 + e.val := pack_val hkey
  obtain ⟨hsEq, heEq⟩ := pack_inj_u32 (hkEq.symm.trans hkv)
  subst hsEq; subst heEq
  have hfEq : f0 = σ.subst := substReads_functional hsr0 (envRep_subst_reads hrep hgetE)
  refine ⟨G, EnginePost.refl hinv, a, hrV, fun k _ => hclA k,
    by rw [hGv]; exact LocalOrigin.Refines.independent _, ?_⟩
  intro Δ' hcur _
  exact hev σ hfEq.symm Δ' hcur trivial

/-- Physical-gate step theorem for `nbe.Engine.eval_leaf` on `Proof.Core`. -/
theorem eval_leaf_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalFnSpec W (Proof.Core.eval_leaf (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_leaf.eq_body]
  intro G Δ en en' env1 e σ r hinv hrep _hbel hallow h
  core_opaque dsimp only [Proof.Core.eval_leaf.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
  have hndW : W.node e = some nd := hinv.world.node vw e nd hvw hnd
  cases nd with
  | Free i =>
    obtain ⟨G', hpost, hloc⟩ := hc.local_ hinv h
    refine ⟨G', hpost, ?_⟩
    cases r with
    | Err _ => trivial
    | Ok v =>
      obtain ⟨lid, l, hGl, hidx, hread, hcl, hGv⟩ := hloc
      have hhf : HasFree W e := .free hndW
      refine ⟨l.code lid, hread, fun k _ => hcl k, ?_, ?_⟩
      · rw [evalOrigin_has_free hhf, hGv]; exact LocalOrigin.Refines.refl _
      · rw [evalOrigin_has_free hhf]
        intro Δ' hcur hΔ'
        have hloc' : Δ'.locals lid = some l := by
          rw [hcur lid, hΔ']; exact hGl
        exact .free hndW hloc' hidx
  | «Sort» l =>
    core_opaque dsimp only at h
    split at h
    · -- `Sort 0` (`prop_val` fast path)
      have hl0 : W.level 0#u32 = some Lvl.zero := world_level_zero hinv.world
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      have hbEq : b = decide (en.s.prop_val ≠ nbe.UNUSED) := by
        unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
          nbe.V.Insts.CoreCmpPartialEqV nbe.V.Insts.CoreCmpPartialEqV.eq at hb
        obtain ⟨b0, hb0, hb⟩ := bind_eq_ok hb
        cases Result.ok_injective hb0
        simpa [decide_not] using (Result.ok_injective hb).symm
      cases b with
      | true =>
        change ok (core.result.Result.Ok en.s.prop_val, en) = ok (r, en') at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hne : en.s.prop_val ≠ nbe.UNUSED := of_decide_eq_true hbEq.symm
        obtain ⟨hrP, hGp⟩ := hinv.cache.propVal hne
        refine ⟨G, EnginePost.refl hinv, .sort Lvl.zero, hrP, fun _ _ => .sort,
          by rw [hGp]; exact LocalOrigin.Refines.independent _, ?_⟩
        intro Δ' _ _
        exact .sort hndW hl0 rfl
      | false =>
        change (do let (v1, self1) ← en.sort 0#u32; _) = ok (r, en') at h
        obtain ⟨⟨v1, self1⟩, hsort, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have h0R : (EngineRd en).LvlReads 0#u32 Lvl.zero := LvlEval.zero hinv.levels.zeroAt0
        obtain ⟨G1, hp1, hr1, hGv1⟩ := hinv.of_sort h0R hsort
        have hp2 := hp1.inv.setPropVal hr1 hGv1
        refine ⟨G1, hp1.trans hp2, .sort Lvl.zero, hr1.mono hp2.ext, fun _ _ => .sort,
          by rw [hGv1]; exact LocalOrigin.Refines.independent _, ?_⟩
        intro Δ' _ _
        exact .sort hndW hl0 rfl
    · -- `Sort l` (`l ≠ 0`, `s.consts` cache)
      simp only [lift, bind_ok] at h
      obtain ⟨envNd, henvNd, h⟩ := bind_eq_ok h
      obtain ⟨key, hkey, h⟩ := bind_eq_ok h
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      have hgetE : (EngineRd en).envAt env1 = some (Rd.EnvCore.ofNode envNd) := by
        have hg := vec_index_usize_eq henvNd
        rw [cast_u32_usize_val] at hg; simp [Rd.envAt, hg]
      cases o with
      | some v1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact eval_leaf_consts_hit hinv hrep hgetE hkey ho
      | none =>
        obtain ⟨⟨l1, self1⟩, himp, h⟩ := bind_eq_ok h
        obtain ⟨⟨l2, self2⟩, hsubL, h⟩ := bind_eq_ok h
        obtain ⟨⟨v1, self3⟩, hsort, h⟩ := bind_eq_ok h
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hinv.world.levelDefined e l hndW)
        obtain ⟨hp1, hl1⟩ := hinv.of_import_level hu himp
        obtain ⟨hp2, hl2⟩ := hp1.inv.of_subst_level (hrep.mono hp1.ext) hl1 hsubL
        obtain ⟨G3, hp3, hr3, hGv3⟩ := hp2.inv.of_sort hl2 hsort
        have hp13 := (hp1.trans hp2).trans hp3
        have hevAll : ∀ σ', σ'.subst = σ.subst →
            Evidence W G3.locals .independent (.eval σ' e (.sort (u.under σ))) := by
          intro σ' hsub' Δ' _ _
          have huEq : u.under σ' = u.under σ := by
            unfold Lvl.under; rw [hsub']
          exact .sort hndW hu (congrArg CVal.sort huEq.symm)
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨t', ht', h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          have hsr3 : (EngineRd self3).SubstReads envNd.subst σ.subst :=
            hp13.ext.subst (envRep_subst_reads hrep hgetE)
          have hp4 := hp3.inv.setConsts ht' (pack_val hkey) hsr3 hr3 (fun _ => .sort) hGv3 hevAll
          refine ⟨G3, hp13.trans hp4, .sort (u.under σ), hr3.mono hp4.ext, fun _ _ => .sort,
            by rw [hGv3]; exact LocalOrigin.Refines.independent _,
            fun Δ' hcur _ => hevAll σ rfl Δ' hcur trivial⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          refine ⟨G3, hp13, .sort (u.under σ), hr3, fun _ _ => .sort,
            by rw [hGv3]; exact LocalOrigin.Refines.independent _,
            fun Δ' hcur _ => hevAll σ rfl Δ' hcur trivial⟩
  | Const n1 us =>
    obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      change (do let (v1, self1) ← en.constant n1 0#u32; _) = ok (r, en') at h
      obtain ⟨⟨v1, self1⟩, hconst, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hargs : W.args us = some [] := world_args_empty hsl hb
      have hl0 : (EngineRd en).LvlsReads 0#u32 [] :=
        ⟨emptyU32Slice, hinv.cache.lists0, by
          have hem : emptyU32Slice.val = [] := by decide
          rw [hem]; exact .nil⟩
      obtain ⟨G1, c, hp1, hfit, hr1, hGv1⟩ := hinv.of_constant hl0 hconst
      refine ⟨G1, hp1, .neutral (.const n1 [] c) [], hr1,
        fun _ _ => .neutral .const (fun _ h' => nomatch h'),
        by rw [hGv1]; exact LocalOrigin.Refines.independent _, ?_⟩
      intro Δ' _ _
      exact .const hndW hargs hfit rfl
    | false =>
      change (do let i ← lift _; _) = ok (r, en') at h
      simp only [lift, bind_ok] at h
      obtain ⟨envNd, henvNd, h⟩ := bind_eq_ok h
      obtain ⟨key, hkey, h⟩ := bind_eq_ok h
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      have hgetE : (EngineRd en).envAt env1 = some (Rd.EnvCore.ofNode envNd) := by
        have hg := vec_index_usize_eq henvNd
        rw [cast_u32_usize_val] at hg; simp [Rd.envAt, hg]
      cases o with
      | some v1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact eval_leaf_consts_hit hinv hrep hgetE hkey ho
      | none =>
        obtain ⟨⟨lvls, self1⟩, hclvls, h⟩ := bind_eq_ok h
        obtain ⟨⟨lvls1, self2⟩, hsubL, h⟩ := bind_eq_ok h
        obtain ⟨⟨v1, self3⟩, hconst, h⟩ := bind_eq_ok h
        obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp (hinv.world.argsDefined e n1 us hndW)
        obtain ⟨hp1, hl1⟩ := hinv.of_const_levels hndW hls hclvls
        obtain ⟨hp2, hl2⟩ := hp1.inv.of_subst_list (hrep.mono hp1.ext) hl1 hsubL
        obtain ⟨G3, c, hp3, hfit, hr3, hGv3⟩ := hp2.inv.of_constant hl2 hconst
        have hp13 := (hp1.trans hp2).trans hp3
        have hclA : Closed (.neutral (.const n1 (ls.map (·.under σ)) c) []) :=
          fun _ => .neutral .const (fun _ h' => nomatch h')
        have hevAll : ∀ σ', σ'.subst = σ.subst →
            Evidence W G3.locals .independent
              (.eval σ' e (.neutral (.const n1 (ls.map (·.under σ)) c) [])) := by
          intro σ' hsub' Δ' _ _
          have hmapEq : ls.map (·.under σ') = ls.map (·.under σ) :=
            List.map_congr_left (fun u _ => by unfold Lvl.under; rw [hsub'])
          exact .const hndW hls hfit (by rw [hmapEq])
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨b1, _, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨t', ht', h⟩ := bind_eq_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            have hsr3 : (EngineRd self3).SubstReads envNd.subst σ.subst :=
              hp13.ext.subst (envRep_subst_reads hrep hgetE)
            have hp4 := hp3.inv.setConsts ht' (pack_val hkey) hsr3 hr3 hclA hGv3 hevAll
            refine ⟨G3, hp13.trans hp4, _, hr3.mono hp4.ext,
              fun k _ => hclA k,
              by rw [hGv3]; exact LocalOrigin.Refines.independent _,
              fun Δ' hcur _ => hevAll σ rfl Δ' hcur trivial⟩
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            refine ⟨G3, hp13, _, hr3, fun k _ => hclA k,
              by rw [hGv3]; exact LocalOrigin.Refines.independent _,
              fun Δ' hcur _ => hevAll σ rfl Δ' hcur trivial⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          refine ⟨G3, hp13, _, hr3, fun k _ => hclA k,
            by rw [hGv3]; exact LocalOrigin.Refines.independent _,
            fun Δ' hcur _ => hevAll σ rfl Δ' hcur trivial⟩
  | Nat k =>
    obtain ⟨⟨v1, self1⟩, hlit, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨G1, a, hp1, hr1, hcases, hGv1⟩ := hinv.of_literal (.inl ⟨k, hndW⟩) hlit
    have ha : a = .nat k.val := by
      rcases hcases with ⟨k', hn', ha'⟩ | ⟨_, hn', _⟩
      · rw [hndW] at hn'; cases hn'; exact ha'
      · rw [hndW] at hn'; cases hn'
    subst ha
    refine ⟨G1, hp1, .nat k.val, hr1, fun _ _ => .nat,
      by rw [hGv1]; exact LocalOrigin.Refines.independent _, ?_⟩
    intro Δ' _ _
    exact .nat hndW
  | Str s =>
    obtain ⟨⟨v1, self1⟩, hlit, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨G1, a, hp1, hr1, hcases, hGv1⟩ := hinv.of_literal (.inr ⟨s, hndW⟩) hlit
    have ha : a = .str e := by
      rcases hcases with ⟨_, hn', _⟩ | ⟨_, hn', ha'⟩
      · rw [hndW] at hn'; cases hn'
      · exact ha'
    subst ha
    refine ⟨G1, hp1, .str e, hr1, fun _ _ => .str,
      by rw [hGv1]; exact LocalOrigin.Refines.independent _, ?_⟩
    intro Δ' _ _
    exact .str hndW
  | Bound _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Proj _ _ _ =>
    exact absurd h (by simp)

end Layered.Nbe.Physical
