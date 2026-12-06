import Layered.Nbe.Physical.Contracts

/-!
# Physical-Gate Proof 3: `project` (`Proof.Core.project`)

Proves `project_step`: under `CoreContract W fs`, the body of `nbe.Engine.project`
in the 178-component `Proof.Core` block satisfies `ProjectSpec W`, covering:
- `Val.Str` expansion via `string_constructor` + `whnf` (`Derives.strProj`) or unsupported
  fallback (`Derives.neutralProj`),
- Constructor projection with `never_zero = true` (`Derives.ctorProjNever`) and
  `never_zero = false` via `checked_type` + `projection_type` (`Derives.ctorProjChecked`),
- Stuck neutral projections (`Derives.neutralProj`),
- Non-structure error exit via `projection_error` with uniform `EnginePost.refl`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

private theorem forall₂_getElem_some {α β : Type} {P : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} {k : Nat} {x : α},
      List.Forall₂ P xs ys → xs[k]? = some x → ∃ y, ys[k]? = some y ∧ P x y
  | [], [], _, _, .nil, h => by simp at h
  | x0 :: xs, y0 :: ys, 0, x, .cons hp _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact ⟨y0, rfl, hp⟩
  | _ :: xs, _ :: ys, k + 1, x, .cons _ hrest, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact forall₂_getElem_some hrest h

private theorem slice_index_usize_eq {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  have hlt : i.val < s.val.length := by
    unfold Slice.index_usize at h
    cases hg : s.val[i.val]? with
    | none => simp [hg] at h
    | some _ => exact (List.getElem?_eq_some_iff.mp hg).1
  have hsp := Slice.index_usize_spec s i hlt
  rw [h, WP.spec_ok] at hsp
  rw [List.getElem?_eq_getElem hlt, ← hsp]

private theorem usize_add_val {a b c : Usize} (h : a + b = ok c) : c.val = a.val + b.val := by
  have hadd : UScalar.add a b = ok c := h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hadd
  split at hadd
  · cases Result.ok_injective hadd; rfl
  · exact absurd hadd (by simp)

private def ProjectResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (s : nbe.V) (n i : U32) (vs : CVal) (r : core.result.Result nbe.V nbe.Failure) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err _ => True
    | .Ok out =>
      ∃ vr, ReadsVal (EngineRd en') out vr ∧ ScopedBy vs.Below vr ∧
        UsableBy (G.handles.val s) (G'.handles.val out) ∧
        Evidence W G'.locals (G.handles.val s) (.project vs n i.val vr)

private theorem neutral_proj_ok {W G Δ} {en en' : nbe.Engine} {s out : nbe.V} {n i : U32}
    {vs : CVal}
    (hinv : Inv W G Δ en) (hread : ReadsVal (EngineRd en) s vs)
    (hstuck : ProjStuck W vs n i.val)
    (hnp : nbe.Engine.neutral_proj en s n i = ok (out, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      ∃ vr, ReadsVal (EngineRd en') out vr ∧ ScopedBy vs.Below vr ∧
        UsableBy (G.handles.val s) (G'.handles.val out) ∧
        Evidence W G'.locals (G.handles.val s) (.project vs n i.val vr) := by
  obtain ⟨G', hp, hread', hGv'⟩ := hinv.of_neutral_proj hread hnp
  refine ⟨G', hp, .neutral (.proj n i.val vs) [], hread', fun _ hv => CVal.Below.neutral_proj hv,
    by rw [hGv']; exact LocalOrigin.Refines.refl _, fun Δ' _ _ => .neutralProj hstuck⟩

private theorem project_stage2 {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs)
    {G Δ} {en en' : nbe.Engine} {s : nbe.V} {n i : U32} {vs : CVal}
    {r : core.result.Result nbe.V nbe.Failure}
    (hinv : Inv W G Δ en) (hread : ReadsVal (EngineRd en) s vs)
    (hbel : vs.Below en.d.val)
    (hallow : (G.handles.val s).Allows Δ)
    (h : (do
      let v2 ← nbe.Engine.view en
      let v3 ← nbe.View.val v2 s
      match v3 with
      | nbe.Val.Neutral head sp =>
        match head with
        | nbe.Head.Const c _ c1 =>
          match c1 with
          | nbe.Class.Constructor =>
            let r0 ← nbe.View.decl v2 c
            match r0 with
            | core.result.Result.Ok val =>
              match val.kind with
              | env.Kind.Constructor induct params fields =>
                if induct = n then
                  let i1 ← lift (UScalar.cast .Usize i)
                  if i1 < fields then
                    let i2 ← nbe.View.spine_len v2 sp
                    let i3 ← lift (UScalar.cast .Usize i2)
                    let i4 ← params + fields
                    if i3 = i4 then
                      let (r1, self2) ← nbe.Engine.never_zero en n
                      match r1 with
                      | core.result.Result.Ok val1 =>
                        if val1 = true then
                          let v4 ← nbe.Engine.view self2
                          let s3 ← nbe.View.args v4 sp
                          let i5 ← lift (UScalar.cast .Usize i)
                          let i6 ← params + i5
                          let v5 ← Slice.index_usize s3 i6
                          ok (core.result.Result.Ok v5, self2)
                        else
                          let (r2, self3) ← Proof.Core.checked_type fs self2 s
                          match r2 with
                          | core.result.Result.Ok val2 =>
                            let (r3, self4) ← Proof.Core.projection_type fs self3 s val2 n i true
                            match r3 with
                            | core.result.Result.Ok _ =>
                              let v4 ← nbe.Engine.view self4
                              let s3 ← nbe.View.args v4 sp
                              let i5 ← lift (UScalar.cast .Usize i)
                              let i6 ← params + i5
                              let v5 ← Slice.index_usize s3 i6
                              ok (core.result.Result.Ok v5, self4)
                            | core.result.Result.Err _ => ok (r3, self4)
                          | core.result.Result.Err _ => ok (r2, self3)
                      | core.result.Result.Err e => ok (core.result.Result.Err e, self2)
                    else
                      let (v4, self2) ← nbe.Engine.neutral_proj en s n i
                      ok (core.result.Result.Ok v4, self2)
                  else
                    let (v4, self2) ← nbe.Engine.neutral_proj en s n i
                    ok (core.result.Result.Ok v4, self2)
                else
                  let (v4, self2) ← nbe.Engine.neutral_proj en s n i
                  ok (core.result.Result.Ok v4, self2)
              | _ =>
                let (v4, self2) ← nbe.Engine.neutral_proj en s n i
                ok (core.result.Result.Ok v4, self2)
            | core.result.Result.Err e => ok (core.result.Result.Err e, en)
          | _ =>
            let (v4, self2) ← nbe.Engine.neutral_proj en s n i
            ok (core.result.Result.Ok v4, self2)
        | _ =>
          let (v4, self2) ← nbe.Engine.neutral_proj en s n i
          ok (core.result.Result.Ok v4, self2)
      | _ =>
        let (f, self2) ← nbe.Engine.projection_error en s n i (toStr "projection of a non-structure value")
        ok (core.result.Result.Err f, self2)) = ok (r, en')) :
    ProjectResult W G Δ en en' s n i vs r := by
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  obtain ⟨v3, hv3, h⟩ := bind_eq_ok h
  obtain ⟨sl, _, _, hsv⟩ := view_val_spec hv2 hv3
  cases v3 with
  | Neutral head sp =>
    cases hread with
    | @neutral _ _ _ _ args hv hh hspR =>
      rw [hsv] at hv; cases hv
      obtain ⟨bvs, hbvs, hforB⟩ := SpineHandles.of_reads hspR
      have hargUs := (hinv.neuOrigin s head sp bvs hsv hbvs).2
      cases head with
      | Const c lvls c1 =>
        cases hh with
        | @const _ _ _ us hlvls =>
          cases c1 with
          | Constructor =>
            obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
            cases r0 with
            | Err e0 =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G, EnginePost.refl hinv, trivial⟩
            | Ok val =>
              obtain ⟨di, hdi, _, _, hkind, _, _⟩ := hinv.world.decl v2 c val hv2 hr0
              change (match val.kind with | env.Kind.Constructor _ _ _ => _ | _ => _) = ok (r, en') at h
              cases hk : val.kind with
              | Constructor induct params fields =>
                rw [hk] at hkind h
                dsimp only at h
                have hdiKind : di.kind = .Constructor induct params fields := hkind
                split at h
                · rename_i hindEq
                  subst induct
                  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
                  have hi1Val : i1.val = i.val := by
                    cases Result.ok_injective hi1; exact cast_u32_usize_val i
                  split at h
                  · rename_i hiLt
                    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
                    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
                    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
                    have hi2Val : i2.val = bvs.length := view_spine_len_spec hv2 hbvs hi2
                    have hi3Val : i3.val = bvs.length := by
                      cases Result.ok_injective hi3
                      rw [cast_u32_usize_val]; exact hi2Val
                    have hi4Val : i4.val = params.val + fields.val := usize_add_val hi4
                    have hargsLen : args.length = bvs.length := (List.Forall₂.length_eq hforB).symm
                    split at h
                    · rename_i hlenEq
                      have hargsEq : args.length = params.val + fields.val := by
                        rw [hargsLen, ← hi3Val, hlenEq, hi4Val]
                      obtain ⟨⟨r1, self2⟩, hnz, h⟩ := bind_eq_ok h
                      obtain ⟨hself2Eq, hnzOut⟩ := hinv.of_never_zero hnz
                      subst self2
                      cases r1 with
                      | Err e0 =>
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                        exact ⟨G, EnginePost.refl hinv, trivial⟩
                      | Ok val1 =>
                        cases val1 with
                        | true =>
                          change (do
                            let v4 ← nbe.Engine.view en
                            let s3 ← nbe.View.args v4 sp
                            let i5 ← lift (UScalar.cast .Usize i)
                            let i6 ← params + i5
                            let v5 ← Slice.index_usize s3 i6
                            ok (core.result.Result.Ok v5, en)) = ok (r, en') at h
                          obtain ⟨v4, hv4, h⟩ := bind_eq_ok h
                          obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
                          obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
                          obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
                          obtain ⟨v5, hv5, h⟩ := bind_eq_ok h
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                          have hs3Val : s3.val = bvs :=
                            view_args_spec hv4 hbvs hs3
                          have hi5Val : i5.val = i.val := by
                            cases Result.ok_injective hi5; exact cast_u32_usize_val i
                          have hi6Val : i6.val = params.val + i.val := by
                            rw [usize_add_val hi6, hi5Val]
                          have hgetB : bvs[params.val + i.val]? = some v5 := by
                            have hg := slice_index_usize_eq hv5
                            rw [hs3Val, hi6Val] at hg; exact hg
                          obtain ⟨vr, hgetA, hreadV5⟩ := forall₂_getElem_some hforB hgetB
                          refine ⟨G, EnginePost.refl hinv, vr, hreadV5,
                            fun _ hbel => CVal.Below.neutral_arg hbel hgetA,
                            hargUs v5 (List.mem_of_getElem? hgetB),
                            fun Δ' _ _ => .ctorProjNever hdi hdiKind hargsEq hgetA (hnzOut rfl)⟩
                        | false =>
                          change (do
                            let (r2, self3) ← Proof.Core.checked_type fs en s
                            match r2 with
                            | core.result.Result.Ok val2 => _
                            | core.result.Result.Err _ => _) = ok (r, en') at h
                          obtain ⟨⟨r2, self3⟩, hct, h⟩ := bind_eq_ok h
                          have hsRead2 : ReadsVal (EngineRd en) s (.neutral (.const c us .Constructor) args) :=
                            Reads.neutral hsv (.const hlvls) hspR
                          obtain ⟨G3, hp2, hctOut⟩ := hc.checked_type
                            hinv hsRead2 hbel hallow hct
                          cases r2 with
                          | Err e0 =>
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                            exact ⟨G3, hp2, trivial⟩
                          | Ok val2 =>
                            obtain ⟨τA, hval2R, hscA, hval2Us, hscEv⟩ := hctOut
                            have hsOrig3 : G3.handles.val s = G.handles.val s :=
                              hp2.ghost.vals s _ hsv
                            obtain ⟨⟨r3, self4⟩, hpt, h⟩ := bind_eq_ok h
                            obtain ⟨G4, hp3, hptOut⟩ := hc.projection_type
                              hp2.inv (hsRead2.mono hp2.ext) hval2R
                              (hp2.sameD.symm ▸ hbel) (hp2.sameD.symm ▸ hscA _ hbel)
                              (hsOrig3 ▸ hallow) (hval2Us Δ hallow) hpt
                            have hp13 := hp2.trans hp3
                            cases r3 with
                            | Err e0 =>
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                              exact ⟨G4, hp13, trivial⟩
                            | Ok tProj =>
                              obtain ⟨τP, _, _, _, hptEv⟩ := hptOut
                              obtain ⟨v4, hv4, h⟩ := bind_eq_ok h
                              obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
                              obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
                              obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
                              obtain ⟨v5, hv5, h⟩ := bind_eq_ok h
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                              have hs3Val : s3.val = bvs :=
                                view_args_spec hv4 (hbvs.mono hp13.ext) hs3
                              have hi5Val : i5.val = i.val := by
                                cases Result.ok_injective hi5; exact cast_u32_usize_val i
                              have hi6Val : i6.val = params.val + i.val := by
                                rw [usize_add_val hi6, hi5Val]
                              have hgetB : bvs[params.val + i.val]? = some v5 := by
                                have hg := slice_index_usize_eq hv5
                                rw [hs3Val, hi6Val] at hg; exact hg
                              obtain ⟨vr, hgetA, hreadV5⟩ := forall₂_getElem_some hforB hgetB
                              have hv5Orig : G4.handles.val v5 = G.handles.val v5 :=
                                hp13.ghost.valOrigin hreadV5
                              have hscEv4 := hscEv.mono hp3.ghost.locals hp3.ghost.scopes
                              obtain ⟨info', hsc', hscDer⟩ := hscEv4
                              simp only [↓reduceIte] at hptEv
                              obtain ⟨info2, hsc2, hptScDer⟩ := hptEv
                              have hinfoEq : info2 = info' := Option.some.inj (hsc2.symm.trans hsc')
                              subst hinfoEq
                              refine ⟨G4, hp13, vr, hreadV5.mono hp13.ext,
                                fun _ hbel => CVal.Below.neutral_arg hbel hgetA,
                                by rw [hv5Orig]; exact hargUs v5 (List.mem_of_getElem? hgetB), ?_⟩
                              intro Δ' hcur hΔ'
                              have hvtype : Derives W (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_)
                                  (.vtype .full _ τA) :=
                                hscDer (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_)
                                  hcur rfl rfl rfl rfl (by
                                    cases h : G.handles.val s with
                                    | independent => trivial
                                    | dependent c => rw [h] at hΔ'; exact hΔ')
                              have hjoinAllows : ((G3.handles.val s).join (G3.handles.val val2)).Allows
                                  (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_) := by
                                rw [hsOrig3]
                                exact (LocalOrigin.join_allows_refines
                                  (by cases h : G.handles.val s with
                                      | independent => trivial
                                      | dependent c => rw [h] at hΔ'; exact hΔ')
                                  (hval2Us (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_)
                                    (by cases h : G.handles.val s with
                                        | independent => trivial
                                        | dependent c => rw [h] at hΔ'; exact hΔ'))).1
                              have hptDer : Derives W (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_)
                                  (.projType .full _ τA n i.val τP) :=
                                hptScDer (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_)
                                  hcur rfl rfl rfl rfl hjoinAllows
                              exact .ctorProjChecked hdi hdiKind hargsEq hgetA hvtype hptDer
                    · rename_i hlenNe
                      obtain ⟨⟨v4, self2⟩, hnp, h⟩ := bind_eq_ok h
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                      have hstuck : ProjStuck W (.neutral (.const c us .Constructor) args) n i.val :=
                        ⟨di, hdi, fun n' p' f' hk' => by
                          rw [hdiKind] at hk'; cases hk'
                          right; left
                          intro hEq
                          apply hlenNe
                          apply UScalar.eq_of_val_eq
                          omega⟩
                      exact neutral_proj_ok hinv (.neutral hsv (.const hlvls) hspR) hstuck hnp
                  · rename_i hiGe
                    obtain ⟨⟨v4, self2⟩, hnp, h⟩ := bind_eq_ok h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    have hstuck : ProjStuck W (.neutral (.const c us .Constructor) args) n i.val :=
                      ⟨di, hdi, fun n' p' f' hk' => by
                        rw [hdiKind] at hk'; cases hk'
                        simp only [UScalar.lt_equiv, hi1Val] at hiGe
                        right; right; omega⟩
                    exact neutral_proj_ok hinv (.neutral hsv (.const hlvls) hspR) hstuck hnp
                · rename_i hindNe
                  obtain ⟨⟨v4, self2⟩, hnp, h⟩ := bind_eq_ok h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  have hstuck : ProjStuck W (.neutral (.const c us .Constructor) args) n i.val :=
                    ⟨di, hdi, fun n' p' f' hk' => by
                      rw [hdiKind] at hk'; cases hk'
                      left; exact hindNe⟩
                  exact neutral_proj_ok hinv (.neutral hsv (.const hlvls) hspR) hstuck hnp
              | Axiom | Definition _ _ | Inductive _ _ _ _ _ _ _ _ _ | Recursor _ _ _ _ _ _ _ | Quot _ | Opaque =>
                rw [hk] at hkind h
                dsimp only at h
                obtain ⟨⟨v4, self2⟩, hnp, h⟩ := bind_eq_ok h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                have hstuck : ProjStuck W (.neutral (.const c us .Constructor) args) n i.val :=
                  ⟨di, hdi, fun _ _ _ hk' => by
                    rw [hkind] at hk'; cases hk'⟩
                exact neutral_proj_ok hinv (.neutral hsv (.const hlvls) hspR) hstuck hnp
          | Opaque | Definition | Inductive | Recursor | QuotMk | QuotLift | QuotInd =>
            obtain ⟨⟨v4, self2⟩, hnp, h⟩ := bind_eq_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact neutral_proj_ok hinv (.neutral hsv (.const hlvls) hspR) trivial hnp
      | Var _ _ | Local _ | Proj _ _ _ =>
        obtain ⟨⟨v4, self2⟩, hnp, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact neutral_proj_ok hinv (.neutral hsv hh hspR) (by cases hh; trivial) hnp
    | sort hv | nat hv | str hv | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | «Sort» _ | Nat _ | Str _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
    obtain ⟨⟨f, self2⟩, hpe, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hEq := projection_error_spec hpe
    subst hEq
    exact ⟨G, EnginePost.refl hinv, trivial⟩

/-- Physical-gate step theorem for `nbe.Engine.project` on `Proof.Core`. -/
theorem project_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ProjectSpec W (Proof.Core.project (Proof.Core.body fs)) := by
  rw [Proof.Core.project.eq_body]
  intro G Δ en en' s n i vs r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.project.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨sl, _, _, hsv⟩ := view_val_spec hvw hv1
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases v1 with
  | Str e =>
    cases hread with
    | str hv =>
      rw [hsv] at hv; cases hv
      obtain ⟨⟨r0, self1⟩, hsc, hs1⟩ := bind_eq_ok hs1
      obtain ⟨G1, hp1, hscOut⟩ := hc.string_constructor hinv (.str hsv) hsc
      cases r0 with
      | Err e0 =>
        cases Result.ok_injective hs1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, trivial⟩
      | Ok opt =>
        cases opt with
        | none =>
          obtain ⟨⟨v2, self2⟩, hnp, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          have hsOrig1 : G1.handles.val s = G.handles.val s := hp1.ghost.vals s _ hsv
          obtain ⟨G2, hp2, vr, hvr, hbel, hu2, hev2⟩ :=
            neutral_proj_ok hp1.inv ((Reads.str hsv).mono hp1.ext) hscOut hnp
          exact ⟨G2, hp1.trans hp2, vr, hvr, hbel, hsOrig1 ▸ hu2, hsOrig1 ▸ hev2⟩
        | some c =>
          obtain ⟨vc, hcRead, hclC, hGc, hscEv⟩ := hscOut
          obtain ⟨⟨r1, self2⟩, hwh, hs1⟩ := bind_eq_ok hs1
          obtain ⟨G2, hp2, hwhOut⟩ := hc.whnf
            hp1.inv hcRead (hclC _) (by rw [hGc]; trivial) hwh
          have hp12 := hp1.trans hp2
          cases r1 with
          | Err e0 =>
            cases Result.ok_injective hs1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G2, hp12, trivial⟩
          | Ok val1 =>
            cases Result.ok_injective hs1
            obtain ⟨vc', hval1R, hscW, huW, hwhEv⟩ := hwhOut
            have hval1Allow : (G2.handles.val val1).Allows Δ := by
              rw [hGc] at huW; exact huW Δ trivial
            obtain ⟨G3, hp3, hst2⟩ := project_stage2 hc hp2.inv hval1R (hscW _ (hclC _)) hval1Allow h
            refine ⟨G3, hp12.trans hp3, ?_⟩
            cases r with
            | Err _ => trivial
            | Ok out =>
              obtain ⟨vr, hvr, hscP, huP, hpEv⟩ := hst2
              have hclC' : Closed vc' := fun k => hscW k (hclC k)
              have huOut : UsableBy (G.handles.val s) (G3.handles.val out) := by
                rw [hGc] at huW
                exact (huP.trans huW).trans (LocalOrigin.Refines.independent _)
              refine ⟨vr, hvr, fun k _ => hscP k (hclC' k), huOut, ?_⟩
              intro Δ' hcur _
              have hscEv3 := Evidence.mono_locals (hp2.trans hp3).ghost.locals hscEv
              have hwhEv3 := Evidence.mono_locals hp3.ghost.locals (hGc ▸ hwhEv)
              exact .strProj (hscEv3 Δ' hcur trivial) (hwhEv3 Δ' hcur trivial)
                (hpEv Δ' hcur (huW Δ' (by rw [hGc]; trivial)))
    | sort hv | nat hv | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | «Sort» _ | Nat _ | Neutral _ _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
    cases Result.ok_injective hs1
    exact project_stage2 hc hinv hread hbel hallow h

end Layered.Nbe.Physical
