import Layered.Nbe.Physical.ApplySpine
import SessionTheory.ListLemmas
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L016_1

/-!
# Physical-Gate Proof 3: `try_project`, `project`, `step_proj`

Proves `try_project_step`, `project_step`, `step_proj_step` on `Proof.Core`, and their Twin
replays `try_project_stepP`, `project_stepP`, `step_proj_stepP`:
- `try_project`: `Val.Str` UTF-8 projection (`Derives.strProjBytes`), `Val.ByteArray` expansion via
  `byte_array_type` + `byte_array_data` (`Derives.byteArrayProj`), optional opaque `decl` check
  when `check_opaque = true`, constructor field selection (`Derives.ctorProjNever` /
  `Derives.ctorProjChecked`), internal-value guard on `LamType`/`Unused`, and `Ok none` with
  `ProjStuck` for all stuck receivers.
- `project`: calls `try_project` with `check_opaque = false` and wraps `Ok none` in
  `neutral_proj` (`Derives.neutralProj`).
- `step_proj`: reduces the receiver via `whnf`, optionally checks opaque `decl` if unchanged,
  calls `try_project` with `check_opaque = true`, and applies the spine via `apply_spine`
  (`Derives.stepProj`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

private theorem known_slot_eq_pr {k : Option U32} {n : U32}
    (hb : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 (some n) k = ok true) :
    k = some n := by
  unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq at hb
  cases k with
  | none => simp at hb
  | some z =>
    simp only [core.cmp.impls.PartialEqU32.eq, liftFun2, Result.ok.injEq] at hb
    rw [of_decide_eq_true hb]

private theorem map_uint8_ofNat_u8_ofNatCore_pr (bs : List UInt8) :
    (bs.map (fun b => U8.ofNatCore b.toNat (by have := b.toNat_lt; simp only [UScalarTy.U8_numBits_eq]; omega))).map
      (fun b => UInt8.ofNat b.val) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, ih]
    congr 1
    apply UInt8.eq_of_toBitVec_eq
    simp [UInt8.ofNat]

private theorem byteArray_toList_loop_eq_pr (b : ByteArray) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop b i acc = acc.reverse ++ b.data.toList.drop i := by
  rw [ByteArray.toList.loop.eq_1]
  by_cases hi : i < b.size
  · simp only [hi, ↓reduceIte]
    have ih := byteArray_toList_loop_eq_pr b (i + 1) (b.get! i :: acc)
    rw [ih]
    have hlt : i < b.data.toList.length := by rw [Array.length_toList]; exact hi
    have hget : b.get! i = b.data.toList[i] := by
      change b.data[i]! = b.data.toList[i]
      rw [getElem!_pos b.data i hi, Array.getElem_toList]
    rw [hget, List.reverse_cons, List.append_assoc, List.singleton_append,
      ← List.cons_getElem_drop_succ (h := hlt)]
  · simp only [hi, ↓reduceIte]
    have hge : b.data.toList.length ≤ i := by rw [Array.length_toList]; exact Nat.le_of_not_lt hi
    simp only [List.drop_eq_nil_of_le hge, List.append_nil]
termination_by b.size - i

private theorem str_literal_world_pr {W G Δ} {en : nbe.Engine} {vw : nbe.View} {e : U32}
    {sa : alloc.sync.Arc String} {s1 : Str}
    (hinv : Inv W G Δ en) (hvw : nbe.Engine.view en = ok vw)
    (hsa : W.node e = some (.Str sa)) (h : nbe.View.str_literal vw e = ok s1) :
    StdModel.strOfString sa = ok s1 := by
  have h0 := h
  unfold nbe.View.str_literal at h0
  obtain ⟨st, -, h0⟩ := bind_eq_ok h0
  obtain ⟨pn, hpn, -⟩ := bind_eq_ok h0
  obtain ⟨n, hWn, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hBa, hStr⟩ := hinv.world.packed vw e pn hvw hpn
  rw [hsa] at hWn
  cases hWn
  cases hk : pn.kind with
  | Str =>
    obtain ⟨s, hs, hlit⟩ := hStr hk
    cases hs
    exact hlit s1 h
  | Bound => cases hB hk
  | Free => cases hF hk
  | «Sort» => cases hS hk
  | Const => obtain ⟨us, hus, -⟩ := hC hk; cases hus
  | App => cases hA hk
  | Lam => cases hL hk
  | Pi => cases hP hk
  | Let => obtain ⟨v, b, hv, -⟩ := hLet hk; cases hv
  | Proj => obtain ⟨tn, idx, hv, -⟩ := hPr hk; cases hv
  | Nat => obtain ⟨bv, hv, -⟩ := hN hk; cases hv
  | ByteArray => obtain ⟨bs, hv, -⟩ := hBa hk; cases hv

private theorem str_as_bytes_to_vec_eq {sa : String} {s2 : Str} {s3 : Slice U8}
    {bytes : alloc.vec.Vec U8}
    (hs : StdModel.strOfString sa = ok s2)
    (hb : core.str.Str.as_bytes s2 = ok s3)
    (hv : alloc.slice.Slice.to_vec core.clone.CloneU8 s3 = ok bytes) :
    bytes.val.map (fun b => UInt8.ofNat b.val) = sa.toUTF8.data.toList := by
  have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s3 (fun _ _ => rfl)
  rw [hv, WP.spec_ok] at hsp
  have hval : bytes.val = s3.val := by cases hsp; rfl
  unfold StdModel.strOfString at hs
  dsimp only at hs
  split at hs
  · cases Result.ok_injective hs
    unfold core.str.Str.as_bytes at hb
    cases Result.ok_injective hb
    rw [hval]
    simp only [Slice.from_val, map_uint8_ofNat_u8_ofNatCore_pr]
    simpa [ByteArray.toList] using byteArray_toList_loop_eq_pr sa.toUTF8 0 []
  · simp at hs

private theorem field_index_val {params fields arity index offset : Usize}
    (h : lift (Usize.wrapping_add params index) = ok offset)
    (harity : arity.val = params.val + fields.val) (hlt : index.val < fields.val) :
    offset.val = params.val + index.val := by
  rw [← Result.ok_injective h]
  apply Leap.Refinement.Models.usize_wrapping_add_val
  have bound := arity.hBounds
  rw [harity] at bound
  simp only [Usize.max, Usize.numBits]
  omega

private def TryProjectResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (s : nbe.V) (n i : U32) (vs : CVal)
    (r : core.result.Result (Option nbe.V) nbe.Fail) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err f => FailureIn W G' Δ en' f
    | .Ok none => ProjStuck W vs n i.val
    | .Ok (some out) =>
      ∃ vr, ReadsVal (EngineRd en') out vr ∧ ScopedBy vs.Below vr ∧
        UsableBy (G.handles.val s) (G'.handles.val out) ∧
        Evidence W G'.locals (G.handles.val s) (.project vs n i.val vr)

private def ProjectResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (s : nbe.V) (n i : U32) (vs : CVal) (r : core.result.Result nbe.V nbe.Fail) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err f => FailureIn W G' Δ en' f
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

private theorem origin_join_refines_pr {a b o : LocalOrigin}
    (ha : a.Refines o) (hb : b.Refines o) : (a.join b).Refines o := by
  intro Δ' hΔ'
  exact (LocalOrigin.join_allows_refines (ha Δ' hΔ') (hb Δ' hΔ')).1

private theorem origin_joinList_refines_pr {os : List LocalOrigin} {o : LocalOrigin}
    (hos : ∀ x ∈ os, x.Refines o) : (LocalOrigin.joinList os).Refines o := by
  induction os with
  | nil => exact LocalOrigin.Refines.independent o
  | cons x xs ih =>
    exact origin_join_refines_pr (hos x (List.mem_cons_self ..))
      (ih (fun y hy => hos y (List.mem_cons_of_mem _ hy)))

private theorem try_project_stage2 {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs)
    {G Δ} {en en' : nbe.Engine} {s : nbe.V} {n i : U32} {checkOpaque : Bool} {vs : CVal}
    {r : core.result.Result (Option nbe.V) nbe.Fail}
    (hinv : Inv W G Δ en) (hread : ReadsVal (EngineRd en) s vs)
    (hbel : vs.Below en.d.val)
    (hallow : (G.handles.val s).Allows Δ)
    (h : (do
      let v2 ← nbe.Engine.view en
      let v3 ← nbe.View.val v2 s
      match v3 with
      | nbe.Val.Neutral head sp =>
        let s3 : _root_.Sum nbe.Head ((core.result.Result (Option nbe.V) nbe.Fail) × nbe.Engine) ←
          if checkOpaque
          then
            match head with
            | nbe.Head.Const c l c1 =>
              do
              let s4 : _root_.Sum nbe.Class ((core.result.Result (Option nbe.V) nbe.Fail) × nbe.Engine) ←
                match c1 with
                | nbe.Class.Definition => ok (Sum.inl nbe.Class.Definition)
                | nbe.Class.Recursor => ok (Sum.inl nbe.Class.Recursor)
                | nbe.Class.QuotLift => ok (Sum.inl nbe.Class.QuotLift)
                | nbe.Class.QuotInd => ok (Sum.inl nbe.Class.QuotInd)
                | nbe.Class.QuotMk => ok (Sum.inl nbe.Class.QuotMk)
                | nbe.Class.Constructor => ok (Sum.inl nbe.Class.Constructor)
                | nbe.Class.Inductive => ok (Sum.inl nbe.Class.Inductive)
                | nbe.Class.Opaque =>
                  do
                  let (r0, self2) ← nbe.Engine.decl en c
                  match r0 with
                  | core.result.Result.Ok _ => ok (Sum.inr (core.result.Result.Ok none, self2))
                  | core.result.Result.Err e => ok (Sum.inr (core.result.Result.Err e, self2))
              match s4 with
              | Sum.inl c2 => ok (Sum.inl (nbe.Head.Const c l c2))
              | Sum.inr p1 => ok (Sum.inr p1)
            | _ => ok (Sum.inl head)
          else ok (Sum.inl head)
        match s3 with
        | Sum.inl head1 =>
          match head1 with
          | nbe.Head.Const c _ c1 =>
            match c1 with
            | nbe.Class.Constructor =>
              let (r0, self2) ← nbe.Engine.decl en c
              match r0 with
              | core.result.Result.Ok val =>
                match val.kind with
                | env.Kind.Constructor induct params fields =>
                  if induct = n
                  then
                    let i1 ← lift (UScalar.cast .Usize i)
                    if i1 < fields
                    then
                      let v4 ← nbe.Engine.view self2
                      let i2 ← nbe.View.spine_len v4 sp
                      let i3 ← lift (UScalar.cast .Usize i2)
                      let i4 ← nbe.add_arity params fields
                      if i3 = i4
                      then
                        let (r1, self3) ← nbe.Engine.never_zero self2 n
                        match r1 with
                        | core.result.Result.Ok val1 =>
                          if val1
                          then
                            let v5 ← nbe.Engine.view self3
                            let s4 ← nbe.View.args v5 sp
                            let i5 ← lift (UScalar.cast .Usize i)
                            let i6 ← lift (Std.Usize.wrapping_add params i5)
                            let v6 ← Slice.index_usize s4 i6
                            ok (core.result.Result.Ok (some v6), self3)
                          else
                            let (r2, self4) ← Proof.Core.checked_type fs self3 s
                            match r2 with
                            | core.result.Result.Ok val2 =>
                              let (r3, self5) ←
                                Proof.Core.projection_type fs self4 s val2 n i true
                              match r3 with
                              | core.result.Result.Ok _ =>
                                let v5 ← nbe.Engine.view self5
                                let s4 ← nbe.View.args v5 sp
                                let i5 ← lift (UScalar.cast .Usize i)
                                let i6 ← lift (Std.Usize.wrapping_add params i5)
                                let v6 ← Slice.index_usize s4 i6
                                ok (core.result.Result.Ok (some v6), self5)
                              | core.result.Result.Err e =>
                                ok (core.result.Result.Err e, self5)
                            | core.result.Result.Err e =>
                              ok (core.result.Result.Err e, self4)
                        | core.result.Result.Err e =>
                          ok (core.result.Result.Err e, self3)
                      else ok (core.result.Result.Ok none, self2)
                    else ok (core.result.Result.Ok none, self2)
                  else ok (core.result.Result.Ok none, self2)
                | _ => ok (core.result.Result.Ok none, self2)
              | core.result.Result.Err e => ok (core.result.Result.Err e, self2)
            | _ => ok (core.result.Result.Ok none, en)
          | _ => ok (core.result.Result.Ok none, en)
        | Sum.inr p1 => ok p1
      | _ =>
        let v4 ← nbe.Engine.view en
        let v5 ← nbe.View.val v4 s
        match v5 with
        | nbe.Val.LamType _ _ _ =>
          let (f, self2) ← nbe.Engine.fail_str en (toStr "projection of an internal value")
          ok (core.result.Result.Err f, self2)
        | nbe.Val.Unused =>
          let (f, self2) ← nbe.Engine.fail_str en (toStr "projection of an internal value")
          ok (core.result.Result.Err f, self2)
        | _ => ok (core.result.Result.Ok none, en)) = ok (r, en')) :
    TryProjectResult W G Δ en en' s n i vs r := by
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  obtain ⟨v3, hv3, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hv2 hv3
  cases v3 with
  | Neutral head sp =>
    cases hread with
    | @neutral _ _ _ _ args hv hh hspR =>
      rw [hsv] at hv; cases hv
      obtain ⟨bvs, hbvs, hforB⟩ := SpineHandles.of_reads hspR
      have hargUs := (hinv.neuOrigin s head sp bvs hsv hbvs).2.1
      have h_prev := h; clear h
      obtain ⟨s3, hs3, h⟩ := bind_eq_ok h_prev; clear h_prev
      have hs3Cases :
          (s3 = Sum.inl head) ∨
          (∃ c lvls, head = .Const c lvls .Opaque ∧
            ∃ r0 self2, nbe.Engine.decl en c = ok (r0, self2) ∧
              match r0 with
              | .Ok _ => s3 = Sum.inr (.Ok none, self2)
              | .Err e => s3 = Sum.inr (.Err e, self2)) := by
        cases checkOpaque with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs3
          exact Or.inl (Result.ok_injective hs3).symm
        | true =>
          simp only [↓reduceIte] at hs3
          cases head with
          | Const c lvls c1 =>
            obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
            cases c1 with
            | Opaque =>
              obtain ⟨⟨r0, self2⟩, hdecl, hs4⟩ := bind_eq_ok hs4
              cases r0 with
              | Ok v0 =>
                cases Result.ok_injective hs4
                cases Result.ok_injective hs3
                exact Or.inr ⟨c, lvls, rfl, .Ok v0, self2, hdecl, rfl⟩
              | Err e =>
                cases Result.ok_injective hs4
                cases Result.ok_injective hs3
                exact Or.inr ⟨c, lvls, rfl, .Err e, self2, hdecl, rfl⟩
            | Definition | Recursor | QuotLift | QuotInd | QuotMk | Constructor | Inductive =>
              cases Result.ok_injective hs4
              cases Result.ok_injective hs3
              exact Or.inl rfl
          | Var _ _ | Local _ | Let _ _ | Proj _ _ _ | Stuck _ =>
            cases Result.ok_injective hs3; exact Or.inl rfl
      rcases hs3Cases with rfl | ⟨c, lvls, rfl, r0, self2, hdecl, hs3Eq⟩
      · cases head with
        | Const c lvls c1 =>
          cases hh with
          | @const _ _ _ us hlvls =>
            cases c1 with
            | Constructor =>
              obtain ⟨⟨r0, en2⟩, hr0, h⟩ := bind_eq_ok h
              cases r0 with
              | Err e0 =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G, (Inv.of_decl hinv hr0).1, FailureIn.of_plain (engine_decl_err hr0)⟩
              | Ok val =>
                obtain ⟨hen2, di, hdi, _, _, hkind, _, _⟩ := hinv.of_decl_ok hr0
                subst en2
                have h : (match val.kind with
                  | env.Kind.Constructor induct params fields =>
                    if induct = n then
                      do
                      let i1 ← lift (UScalar.cast .Usize i)
                      if i1 < fields then
                        let v4 ← nbe.Engine.view en
                        let i2 ← nbe.View.spine_len v4 sp
                        let i3 ← lift (UScalar.cast .Usize i2)
                        let i4 ← nbe.add_arity params fields
                        if i3 = i4 then
                          let (r1, self3) ← nbe.Engine.never_zero en n
                          match r1 with
                          | core.result.Result.Ok val1 =>
                            if val1 then
                              let v5 ← nbe.Engine.view self3
                              let s4 ← nbe.View.args v5 sp
                              let i5 ← lift (UScalar.cast .Usize i)
                              let i6 ← lift (Std.Usize.wrapping_add params i5)
                              let v6 ← Slice.index_usize s4 i6
                              ok (core.result.Result.Ok (some v6), self3)
                            else
                              let (r2, self4) ← Proof.Core.checked_type fs self3 s
                              match r2 with
                              | core.result.Result.Ok val2 =>
                                let (r3, self5) ← Proof.Core.projection_type fs self4 s val2 n i true
                                match r3 with
                                | core.result.Result.Ok _ =>
                                  let v5 ← nbe.Engine.view self5
                                  let s4 ← nbe.View.args v5 sp
                                  let i5 ← lift (UScalar.cast .Usize i)
                                  let i6 ← lift (Std.Usize.wrapping_add params i5)
                                  let v6 ← Slice.index_usize s4 i6
                                  ok (core.result.Result.Ok (some v6), self5)
                                | core.result.Result.Err e => ok (core.result.Result.Err e, self5)
                              | core.result.Result.Err e => ok (core.result.Result.Err e, self4)
                          | core.result.Result.Err e => ok (core.result.Result.Err e, self3)
                        else ok (core.result.Result.Ok none, en)
                      else ok (core.result.Result.Ok none, en)
                    else ok (core.result.Result.Ok none, en)
                  | _ => ok (core.result.Result.Ok none, en)) = ok (r, en') := h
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
                      obtain ⟨vw4, hvw4, h⟩ := bind_eq_ok h
                      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
                      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
                      obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
                      have hi2Val : i2.val = bvs.length := view_spine_len_spec hvw4 hbvs hi2
                      have hi3Val : i3.val = bvs.length := by
                        cases Result.ok_injective hi3
                        rw [cast_u32_usize_val]; exact hi2Val
                      have hi4Val : i4.val = params.val + fields.val := add_arity_val hi4
                      have hargsLen : args.length = bvs.length := (List.Forall₂.length_eq hforB).symm
                      split at h
                      · rename_i hlenEq
                        have hargsEq : args.length = params.val + fields.val := by
                          rw [hargsLen, ← hi3Val, hlenEq, hi4Val]
                        obtain ⟨⟨r1, self2⟩, hnz, h⟩ := bind_eq_ok h
                        obtain ⟨hpNZ, hnzOut⟩ := hinv.of_never_zero hnz
                        cases r1 with
                        | Err e0 =>
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                          exact ⟨G, hpNZ, FailureIn.of_plain (never_zero_err hnz)⟩
                        | Ok val1 =>
                          cases val1 with
                          | true =>
                            obtain ⟨v4, hv4, h⟩ := bind_eq_ok h
                            obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
                            obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
                            obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
                            obtain ⟨v5, hv5, h⟩ := bind_eq_ok h
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                            have hs4Val : s4.val = bvs :=
                              view_args_spec hv4 (hbvs.mono hpNZ.ext) hs4
                            have hi5Val : i5.val = i.val := by
                              cases Result.ok_injective hi5; exact cast_u32_usize_val i
                            have hi6Val : i6.val = params.val + i.val := by
                              rw [field_index_val hi6 hi4Val (by rw [hi5Val, ← hi1Val]; exact hiLt), hi5Val]
                            have hgetB : bvs[params.val + i.val]? = some v5 := by
                              have hg := slice_index_usize_eq hv5
                              rw [hs4Val, hi6Val] at hg; exact hg
                            obtain ⟨vr, hgetA, hreadV5⟩ := List.Forall₂.getElem?_left hforB hgetB
                            refine ⟨G, hpNZ, vr, hreadV5.mono hpNZ.ext,
                              fun _ hbel => CVal.Below.neutral_arg hbel hgetA,
                              hargUs v5 (List.mem_of_getElem? hgetB),
                              fun Δ' _ _ => .ctorProjNever hdi hdiKind hargsEq hgetA (hnzOut rfl)⟩
                          | false =>
                            obtain ⟨⟨r2, self3⟩, hct, h⟩ := bind_eq_ok h
                            have hsRead2 : ReadsVal (EngineRd en) s (.neutral (.const c us .Constructor) args) :=
                              Reads.neutral hsv (.const hlvls) hspR
                            obtain ⟨G3, hp2', hctOut⟩ := hc.checked_type
                              hpNZ.inv (hsRead2.mono hpNZ.ext) (hpNZ.sameD.symm ▸ hbel) hallow hct
                            have hp2 := hpNZ.trans hp2'
                            cases r2 with
                            | Err e0 =>
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                              exact ⟨G3, hp2, hctOut⟩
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
                                exact ⟨G4, hp13, hptOut⟩
                              | Ok tProj =>
                                obtain ⟨τP, _, _, _, hptEv⟩ := hptOut
                                obtain ⟨v4, hv4, h⟩ := bind_eq_ok h
                                obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
                                obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
                                obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
                                obtain ⟨v5, hv5, h⟩ := bind_eq_ok h
                                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                                have hs4Val : s4.val = bvs :=
                                  view_args_spec hv4 (hbvs.mono hp13.ext) hs4
                                have hi5Val : i5.val = i.val := by
                                  cases Result.ok_injective hi5; exact cast_u32_usize_val i
                                have hi6Val : i6.val = params.val + i.val := by
                                  rw [field_index_val hi6 hi4Val (by rw [hi5Val, ← hi1Val]; exact hiLt), hi5Val]
                                have hgetB : bvs[params.val + i.val]? = some v5 := by
                                  have hg := slice_index_usize_eq hv5
                                  rw [hs4Val, hi6Val] at hg; exact hg
                                obtain ⟨vr, hgetA, hreadV5⟩ := List.Forall₂.getElem?_left hforB hgetB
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
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                        exact ⟨G, EnginePost.refl hinv, di, hdi, fun n' p' f' hk' => by
                          rw [hdiKind] at hk'; cases hk'
                          right; left; intro hEq; apply hlenNe; apply UScalar.eq_of_val_eq; omega⟩
                    · rename_i hiGe
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                      exact ⟨G, EnginePost.refl hinv, di, hdi, fun n' p' f' hk' => by
                        rw [hdiKind] at hk'; cases hk'
                        simp only [UScalar.lt_equiv, hi1Val] at hiGe; right; right; omega⟩
                  · rename_i hindNe
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    exact ⟨G, EnginePost.refl hinv, di, hdi, fun n' p' f' hk' => by
                      rw [hdiKind] at hk'; cases hk'; left; exact hindNe⟩
                | Axiom | Definition _ _ | Inductive _ _ _ _ _ _ _ _ _ _ _ _ _ | Recursor _ _ _ _ _ _ _ | Quot _ | Opaque =>
                  rw [hk] at hkind h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨G, EnginePost.refl hinv, di, hdi, fun _ _ _ hk' => by rw [hkind] at hk'; cases hk'⟩
            | Opaque | Definition | Inductive | Recursor | QuotMk | QuotLift | QuotInd =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G, EnginePost.refl hinv, trivial⟩
        | Var _ _ | Local _ | Let _ _ | Proj _ _ _ | Stuck _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, EnginePost.refl hinv, by cases hh; trivial⟩
      · cases hh with
        | const _ =>
          cases r0 with
          | Ok _ =>
            dsimp only at hs3Eq
            rw [hs3Eq] at h
            dsimp only at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, (Inv.of_decl hinv hdecl).1, trivial⟩
          | Err e =>
            dsimp only at hs3Eq
            rw [hs3Eq] at h
            dsimp only at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, (Inv.of_decl hinv hdecl).1, FailureIn.of_plain (engine_decl_err hdecl)⟩
    | sort hv | nat hv | str hv | byteArray hv _ | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | «Sort» _ | Nat _ | Str _ | ByteArray _ | Lam _ _ _ | Pi _ _ _ =>
    obtain ⟨v4, hv4, h⟩ := bind_eq_ok h
    obtain ⟨v5, hv5, h⟩ := bind_eq_ok h
    obtain ⟨_, _, _, hsv5⟩ := view_val_spec hv4 hv5
    rw [hsv] at hsv5; cases hsv5
    have hst : ProjStuck W vs n i.val := by
      cases hread with
      | neutral hv _ _ | lamType hv _ _ | unused hv => rw [hsv] at hv; cases hv
      | _ => trivial
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, hst⟩
  | LamType _ _ _ | Unused =>
    obtain ⟨v4, hv4, h⟩ := bind_eq_ok h
    obtain ⟨v5, hv5, h⟩ := bind_eq_ok h
    obtain ⟨_, _, _, hsv5⟩ := view_val_spec hv4 hv5
    rw [hsv] at hsv5; cases hsv5
    obtain ⟨⟨f, self2⟩, hfs, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.of_fail_str hinv hfs, FailureIn.of_plain (fail_str_plain hfs)⟩

/-- Physical-gate step theorem for `nbe.Engine.try_project` on `Proof.Core`. -/
private theorem prod_bind_eq_ok_pr {α β γ : Type} {x : Result (α × β)}
    {f : α → β → Result γ} {r : γ}
    (h : (do
      let (a, b) ← x
      f a b) = ok r) :
    ∃ a b, x = ok (a, b) ∧ f a b = ok r := by
  obtain ⟨⟨a, b⟩, hx, hf⟩ := bind_eq_ok h
  exact ⟨a, b, hx, hf⟩

theorem try_project_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    TryProjectSpec W (Proof.Core.try_project (Proof.Core.body fs)) := by
  rw [Proof.Core.try_project.eq_body]
  intro G Δ en en' s n i checkOpaque vs r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.try_project.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  have hfall : s1 = .inl (en.env, en.context, en.known) → TryProjectResult W G Δ en en' s n i vs r := by
    intro hs1Eq; subst hs1Eq
    exact try_project_stage2 hc hinv hread hbel hallow h
  cases v1 with
  | Str e =>
    cases hread with
    | str hv =>
      rw [hsv] at hv; cases hv
      obtain ⟨b, hb, hs1⟩ := bind_eq_ok hs1
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs1
        exact hfall (Result.ok_injective hs1).symm
      | true =>
        simp only [↓reduceIte] at hs1
        have hnStr : W.known.string = some n := hinv.world.known ▸ known_slot_eq_pr hb
        by_cases hi0 : i = 0#u32
        · subst hi0
          simp only [↓reduceIte] at hs1
          obtain ⟨b1, self1, hsup, hs1⟩ := prod_bind_eq_ok_pr hs1
          obtain ⟨hp1, hsupPost⟩ := Inv.of_string_shape_supported hinv hsup
          cases b1 with
          | false =>
            rw [ite_eq_right Bool.false_ne_true] at hs1
            cases Result.ok_injective hs1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, hp1, trivial⟩
          | true =>
            rw [ite_eq_left rfl] at hs1
            obtain ⟨text, hWNode⟩ := hinv.extra.valsStr s e hsv
            have hStrSch : W.StringTypeSchema e := (hsupPost rfl).2 e text hWNode
            obtain ⟨⟨r0, self2⟩, hkn, hs1⟩ := bind_eq_ok hs1
            obtain ⟨hpKn, hknOk⟩ := hp1.inv.of_known hkn
            cases r0 with
            | Err err =>
              cases Result.ok_injective hs1
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G, hp1.trans hpKn, (by receipt)⟩
            | Ok ol =>
              have := hknOk ol rfl; subst self2
              have hKnOl : W.Known W.known.string_of_list ol :=
                hp1.inv.world.known ▸ hp1.inv.world.knownDecl self1.known.string_of_list _ ol self1 (by simp) hkn
              obtain ⟨r1, self3, hna, hs1⟩ := prod_bind_eq_ok_pr hs1
              obtain ⟨hpNa, hnaPost⟩ := Inv.of_native_allowed hp1.inv hna
              cases r1 with
              | Err err =>
                cases Result.ok_injective hs1
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G, hp1.trans hpNa, hnaPost⟩
              | Ok allowed =>
                dsimp only at hs1
                cases allowed with
                | false =>
                  rw [ite_eq_right Bool.false_ne_true] at hs1
                  cases Result.ok_injective hs1
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨G, hp1.trans hpNa, trivial⟩
                | true =>
                  rw [ite_eq_left rfl] at hs1
                  obtain ⟨hself3, _, _, hAuthOl⟩ := hnaPost
                  subst self3
                  have hAuth : W.authorized ol := hAuthOl hKnOl
                  obtain ⟨vw2, hvw2, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨bytes, hbytes, hs1⟩ := bind_eq_ok hs1
                  simp only [lift, alloc.sync.Arc.new, bind_ok] at hs1
                  obtain ⟨⟨v3, self4⟩, hba, hs1⟩ := bind_eq_ok hs1
                  cases Result.ok_injective hs1
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  obtain ⟨G4, hp4, hv3R, hv3O⟩ := Inv.of_byte_array hp1.inv hba
                  have hBytesEq : bytes.val.map (fun b => UInt8.ofNat b.val) = text.toUTF8.data.toList :=
                    str_as_bytes_to_vec_eq (str_literal_world_pr hp1.inv hvw2 hWNode hs2) hs3 hbytes
                  rw [hBytesEq] at hv3R
                  refine ⟨G4, hp1.trans hp4, .byteArray text.toUTF8.data.toList, hv3R,
                    fun _ _ => .byteArray, by rw [hv3O]; exact LocalOrigin.Refines.independent _, ?_⟩
                  intro Δ' _ _
                  exact .strProjBytes hWNode hnStr hStrSch hKnOl.1 hAuth
        · rw [ite_eq_right hi0] at hs1
          exact hfall (Result.ok_injective hs1).symm
    | sort hv | nat hv | byteArray hv _ | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | ByteArray idx =>
    cases hread with
    | @byteArray _ _ bs hv hAt =>
      rw [hsv] at hv; cases hv
      obtain ⟨b, hb, hs1⟩ := bind_eq_ok hs1
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs1
        exact hfall (Result.ok_injective hs1).symm
      | true =>
        simp only [↓reduceIte] at hs1
        have hnBa : W.known.byte_array = some n := hinv.world.known ▸ known_slot_eq_pr hb
        by_cases hi0 : i = 0#u32
        · subst hi0
          simp only [↓reduceIte] at hs1
          obtain ⟨⟨r0, self1⟩, hbat, hs1⟩ := bind_eq_ok hs1
          obtain ⟨G1, hp1, hbatPost⟩ := byte_array_type_step hinv hbat
          cases r0 with
          | Err err =>
            cases Result.ok_injective hs1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G1, hp1, hbatPost⟩
          | Ok _ =>
            obtain ⟨nBa, τBa, hKnBa, hNmBa, _, _, _, hBaSch⟩ := hbatPost
            obtain ⟨⟨r1, self2⟩, hdata, hs1⟩ := bind_eq_ok hs1
            obtain ⟨G2, hp2, hdataPost⟩ := hc.byte_array_data hp1.inv hBaSch
              (by
                obtain ⟨b0, hb0, hbs0⟩ := hAt
                exact ⟨b0, hp1.ext.byte_arrays _ _ hb0, hbs0⟩) hdata
            have hp02 := hp1.trans hp2
            obtain ⟨r2, hr2, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            cases r1 with
            | Err err =>
              unfold core.result.Result.map at hr2
              cases Result.ok_injective hr2
              exact ⟨G2, hp02, hdataPost⟩
            | Ok out =>
              unfold core.result.Result.map core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption
                core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once at hr2
              simp only [bind_ok] at hr2
              cases Result.ok_injective hr2
              obtain ⟨vOut, hvOutR, hvOutCl, hvOutO, hvOutEv⟩ := hdataPost
              refine ⟨G2, hp02, vOut, hvOutR, fun k _ => hvOutCl k,
                by rw [hvOutO]; exact LocalOrigin.Refines.independent _, ?_⟩
              intro Δ' hcur _
              exact .byteArrayProj hnBa (.byteArrayTypeIO hKnBa hNmBa hBaSch) (hvOutEv Δ' hcur trivial)
        · rw [ite_eq_right hi0] at hs1
          exact hfall (Result.ok_injective hs1).symm
    | sort hv | nat hv | str hv | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | «Sort» _ | Nat _ | Neutral _ _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
    exact hfall (Result.ok_injective hs1).symm

/-- Physical-gate step theorem for `nbe.Engine.project` on `Proof.Core`. -/
theorem project_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ProjectSpec W (Proof.Core.project (Proof.Core.body fs)) := by
  rw [Proof.Core.project.eq_body]
  intro G Δ en en' s n i vs r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.project.body] at h
  obtain ⟨⟨r0, self1⟩, htp, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, htpOut⟩ := hc.try_project hinv hread hbel hallow htp
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, htpOut⟩
  | Ok opt =>
    cases opt with
    | some field =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, htpOut⟩
    | none =>
      obtain ⟨⟨v, self2⟩, hnp, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hsOrig1 : G1.handles.val s = G.handles.val s := hp1.ghost.valOrigin hread
      obtain ⟨G2, hp2, vr, hvr, hsc, hu2, hev2⟩ :=
        neutral_proj_ok hp1.inv (hread.mono hp1.ext) htpOut hnp
      exact ⟨G2, hp1.trans hp2, vr, hvr, hsc, hsOrig1 ▸ hu2, hsOrig1 ▸ hev2⟩

/-- Physical-gate step theorem for `nbe.Engine.step_proj` on `Proof.Core`. -/
theorem step_proj_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    StepProjSpec W (Proof.Core.step_proj (Proof.Core.body fs)) := by
  rw [Proof.Core.step_proj.eq_body]
  intro G Δ en en' n i s sp vs args bvs r hinv hread hspR hbvs hbelS hbelArgs hallowS hallowBvs h
  core_opaque dsimp only [Proof.Core.step_proj.body] at h
  let o := (G.handles.val s).join (LocalOrigin.joinList (bvs.map G.handles.val))
  obtain ⟨hoAllow, hsRef, hargUs⟩ := LocalOrigin.joinList_allows_refines hallowS (fun y hy => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy; exact hallowBvs u hu)
  have hargUs' : ∀ u ∈ bvs, UsableBy o (G.handles.val u) := fun u hu => hargUs _ (List.mem_map_of_mem hu)
  obtain ⟨bvs', hbvs', hforB⟩ := SpineHandles.of_reads hspR
  have hbvsEq : bvs' = bvs := hbvs'.functional hbvs
  subst bvs'
  obtain ⟨⟨r0, self1⟩, hwh, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hwhOut⟩ := hc.whnf hinv hread hbelS hallowS hwh
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, hwhOut⟩
  | Ok val =>
    obtain ⟨vrecv', hvalR, hscW, huW, hwhEv⟩ := hwhOut
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases s1 with
    | inr p =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases b with
      | false => cases Result.ok_injective hs1
      | true =>
        obtain ⟨vw, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨v1, -, hs1⟩ := bind_eq_ok hs1
        cases v1 with
        | Neutral hd _ =>
          cases hd with
          | Const c _ c1 =>
            cases c1 with
            | Opaque =>
              obtain ⟨⟨r1, self2⟩, hdecl, hs1⟩ := bind_eq_ok hs1
              cases r1 with
              | Ok _ =>
                cases Result.ok_injective hs1
                exact ⟨G1, hp1.trans (hp1.inv.of_decl hdecl).1, trivial⟩
              | Err e =>
                cases Result.ok_injective hs1
                exact ⟨G1, hp1.trans (hp1.inv.of_decl hdecl).1, FailureIn.of_plain (engine_decl_err hdecl)⟩
            | _ => cases Result.ok_injective hs1; exact ⟨G1, hp1, trivial⟩
          | _ => cases Result.ok_injective hs1; exact ⟨G1, hp1, trivial⟩
        | Str _ | ByteArray _ => cases Result.ok_injective hs1
        | _ => cases Result.ok_injective hs1; exact ⟨G1, hp1, trivial⟩
    | inl self2 =>
      have hself2 : self2 = self1 := by
        cases b with
        | false => exact (Sum.inl.inj (Result.ok_injective hs1)).symm
        | true =>
          obtain ⟨vw, -, hs1⟩ := bind_eq_ok hs1
          obtain ⟨v1, -, hs1⟩ := bind_eq_ok hs1
          cases v1 with
          | Str _ | ByteArray _ => exact (Sum.inl.inj (Result.ok_injective hs1)).symm
          | Neutral hd _ =>
            cases hd with
            | Const c _ c1 =>
              cases c1 with
              | Opaque =>
                obtain ⟨⟨r1, _⟩, _, hs1⟩ := bind_eq_ok hs1
                cases r1 <;> cases Result.ok_injective hs1
              | _ => cases Result.ok_injective hs1
            | _ => cases Result.ok_injective hs1
          | _ => cases Result.ok_injective hs1
      subst self2
      obtain ⟨⟨r1, self3⟩, htp, h⟩ := bind_eq_ok h
      obtain ⟨G2, hp2, htpOut⟩ := hc.try_project hp1.inv hvalR (hp1.sameD.symm ▸ hscW _ hbelS)
        (huW Δ hallowS) htp
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, htpOut⟩
      | Ok opt =>
        cases opt with
        | none =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G2, hp12, trivial⟩
        | some field =>
          obtain ⟨vg, hfieldR, hscP, huP, hprojEv⟩ := htpOut
          have hfieldUs : UsableBy o (G2.handles.val field) := (huP.trans huW).trans hsRef
          have hargsUs2 : ∀ u ∈ bvs, UsableBy o (G2.handles.val u) := fun u hu => by
            rw [forall₂_valOrigin_eq hp12.ghost hforB u hu]
            exact hargUs' u hu
          obtain ⟨⟨r2, self4⟩, has, h⟩ := bind_eq_ok h
          obtain ⟨r3, hr3, h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨G3, hp3, hasOut⟩ := hc.apply_spine hp2.inv hfieldR
            (hspR.mono hp12.ext) (hbvs.mono hp12.ext)
            (hp12.sameD.symm ▸ hscP _ (hscW _ hbelS))
            (fun a ha => hp12.sameD.symm ▸ hbelArgs a ha)
            (hfieldUs Δ hoAllow) (fun u hu => hargsUs2 u hu Δ hoAllow) has
          have hp13 := hp12.trans hp3
          cases r2 with
          | Err e =>
            unfold core.result.Result.map at hr3
            cases Result.ok_injective hr3
            exact ⟨G3, hp13, hasOut⟩
          | Ok out =>
            unfold core.result.Result.map
              core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption
              core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once at hr3
            simp only [bind_ok] at hr3
            cases Result.ok_injective hr3
            obtain ⟨vr, hvr, hscAS, huAS, hasEv⟩ := hasOut
            have hjoinRef : ((G2.handles.val field).join (LocalOrigin.joinList (bvs.map G2.handles.val))).Refines o :=
              origin_join_refines_pr hfieldUs
                (origin_joinList_refines_pr (fun x hx => by
                  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact hargsUs2 u hu))
            refine ⟨G3, hp13, vr, hvr, fun k ⟨hsB, hargsB⟩ => hscAS k ⟨hscP k (hscW k hsB), hargsB⟩,
              huAS.trans hjoinRef, fun Δ' hcur hΔ' => ?_⟩
            have hwh3 := Evidence.mono_locals (hp2.trans hp3).ghost.locals hwhEv
            have hproj3 := Evidence.mono_locals hp3.ghost.locals hprojEv
            exact .stepProj (hwh3 Δ' hcur (hsRef Δ' hΔ'))
              (hproj3 Δ' hcur ((huW.trans hsRef) Δ' hΔ'))
              (hasEv Δ' hcur (hjoinRef Δ' hΔ'))

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

#decompose Leap.Host.Twin.Body.Kernel.nbe.Engine.try_project.member TryProjT.split
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 6 (full))))) => TryProjT.stage1
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 4 (lam 1 (full)))))))) => TryProjT.stage2

private theorem try_project_stuckP {W : World}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    {q rest : Cursor pureSignature} {G Δ} {en en' : nbe.Engine}
    {s : nbe.V} {n i : U32} {vs : CVal} {v3 : nbe.Val}
    {r : core.result.Result (Option nbe.V) nbe.Fail}
    {m1 m2 : Result (core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine)}
    (hinv : Inv W G Δ en) (hread : ReadsVal (EngineRd en) s vs)
    (hsv : (EngineRd en).slotVal s = some v3)
    (hnot : match v3 with | .LamType _ _ _ | .Unused | .Neutral _ _ => False | _ => True)
    (run' : (MBody.lift (do
      let v4 ← en.view
      let v5 ← v4.val s
      match v5 with
      | nbe.Val.LamType _ _ _ => m1
      | nbe.Val.Unused => m2
      | _ => ok (core.result.Result.Ok none, en)) :
      MBody pureSignature _ _ _ (core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine)).evalWith cc
      (MBody.lift (do
        let v4 ← en.view
        let v5 ← v4.val s
        match v5 with
        | nbe.Val.LamType _ _ _ => m1
        | nbe.Val.Unused => m2
        | _ => ok (core.result.Result.Ok none, en)) :
        MBody pureSignature _ _ _ (core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine)).entry q =
      ok ((r, en'), rest)) :
    TryProjectResult W G Δ en en' s n i vs r := by
  obtain ⟨run', -⟩ := MBody.evalWith_lift_ok run'
  obtain ⟨v4, hv4, run'⟩ := bind_eq_ok run'
  obtain ⟨v5, hv5, run'⟩ := bind_eq_ok run'
  obtain ⟨_, _, _, hsv5⟩ := view_val_spec hv4 hv5
  rw [hsv] at hsv5; cases hsv5
  cases v3 with
  | Neutral _ _ | LamType _ _ _ | Unused => exact hnot.elim
  | «Sort» _ | Nat _ | Str _ | ByteArray _ | Lam _ _ _ | Pi _ _ _ =>
    have hst : ProjStuck W vs n i.val := by
      cases hread with
      | neutral hv _ _ | lamType hv _ _ | unused hv => rw [hsv] at hv; cases hv
      | _ => trivial
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run')
    exact ⟨G, EnginePost.refl hinv, hst⟩

private theorem try_project_stage2P {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hCheckedType : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index) q (en, v)))
    (hProjType : ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeSpec W (fun en s ty n i chk =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.projection_type.index) q (en, s, ty, n, i, chk)))
    (hDecl : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n : U32} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → nbe.Engine.decl en n = ok out)
    (hNeverZero : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n : U32} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.never_zero en n).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.never_zero en n).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → nbe.Engine.never_zero en n = ok out)
    {q rest : Cursor pureSignature} {G Δ} {en en' : nbe.Engine}
    {s : nbe.V} {n i : U32} {checkOpaque : Bool} {vs : CVal}
    {r : core.result.Result (Option nbe.V) nbe.Fail}
    (hq : AllReplies (LegalReply cl own) q)
    (hinv : Inv W G Δ en) (hread : ReadsVal (EngineRd en) s vs)
    (hbel : vs.Below en.d.val)
    (hallow : (G.handles.val s).Allows Δ)
    (run : (TryProjT.stage2 (en, s, n, i, checkOpaque) (en.env, en.context, en.known)).evalWith cc
      (TryProjT.stage2 (en, s, n, i, checkOpaque) (en.env, en.context, en.known)).entry q = ok ((r, en'), rest)) :
    TryProjectResult W G Δ en en' s n i vs r := by
  unfold TryProjT.stage2 at run
  dsimp only at run
  obtain ⟨v2, hv2, run⟩ := bind_lift_ok run
  obtain ⟨v3, hv3, run⟩ := bind_lift_ok run
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hv2 hv3
  cases v3 with
  | Neutral head sp =>
    cases hread with
    | @neutral _ _ _ _ args hv hh hspR =>
      rw [hsv] at hv; cases hv
      obtain ⟨bvs, hbvs, hforB⟩ := SpineHandles.of_reads hspR
      have hargUs := (hinv.neuOrigin s head sp bvs hsv hbvs).2.1
      have run_prev := run; clear run
      obtain ⟨s3, q3, hs3, run⟩ := MBody.evalWith_bind_ok run_prev; clear run_prev
      have hq3 : AllReplies (LegalReply cl own) q3 := by
        obtain ⟨u, rfl⟩ := member_prefix hpre _ _ hs3; exact allReplies_suffix hq
      have hs3Cases :
          (s3 = Sum.inl head) ∨
          (∃ c lvls, head = .Const c lvls .Opaque ∧
            ∃ r0 self2, nbe.Engine.decl en c = ok (r0, self2) ∧
              match r0 with
              | .Ok _ => s3 = Sum.inr (.Ok none, self2)
              | .Err e => s3 = Sum.inr (.Err e, self2)) := by
        cases checkOpaque with
        | false =>
          rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hs3
          obtain ⟨hs3, -⟩ := MBody.evalWith_lift_ok hs3
          exact Or.inl (Result.ok_injective hs3).symm
        | true =>
          rw [evalWith_dite_pos (p := (true = true)) rfl] at hs3
          cases head with
          | Const c lvls c1 =>
            obtain ⟨s4, _, hs4, hs3⟩ := MBody.evalWith_bind_ok hs3
            obtain ⟨hs3, -⟩ := MBody.evalWith_lift_ok hs3
            cases c1 with
            | Opaque =>
              obtain ⟨⟨r0, self2⟩, _, hdeclT, hs4⟩ := bind_body_ok hs4
              have hdecl := hDecl hinv hdeclT hq
              obtain ⟨hs4, -⟩ := MBody.evalWith_lift_ok hs4
              cases r0 with
              | Ok _ =>
                cases Result.ok_injective hs4
                cases Result.ok_injective hs3
                exact Or.inr ⟨c, lvls, rfl, .Ok _, self2, hdecl, rfl⟩
              | Err e =>
                cases Result.ok_injective hs4
                cases Result.ok_injective hs3
                exact Or.inr ⟨c, lvls, rfl, .Err e, self2, hdecl, rfl⟩
            | Definition | Recursor | QuotLift | QuotInd | QuotMk | Constructor | Inductive =>
              obtain ⟨hs4, -⟩ := MBody.evalWith_lift_ok hs4
              cases Result.ok_injective hs4
              cases Result.ok_injective hs3
              exact Or.inl rfl
          | Var _ _ | Local _ | Let _ _ | Proj _ _ _ | Stuck _ =>
            obtain ⟨hs3, -⟩ := MBody.evalWith_lift_ok hs3
            exact Or.inl (Result.ok_injective hs3).symm
      rcases hs3Cases with rfl | ⟨c, lvls, rfl, r0, self2, hdecl, hs3Eq⟩
      · cases head with
        | Const c lvls c1 =>
          cases hh with
          | @const _ _ _ us hlvls =>
            cases c1 with
            | Constructor =>
              obtain ⟨⟨r0, en2⟩, qD, hr0T, run⟩ := bind_body_ok run
              have hqD : AllReplies (LegalReply cl own) qD := by
                obtain ⟨u, rfl⟩ := body_prefix _ _ hr0T; exact allReplies_suffix hq3
              have hr0 := hDecl hinv hr0T hq3
              cases r0 with
              | Err e0 =>
                obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                exact ⟨G, (Inv.of_decl hinv hr0).1, FailureIn.of_plain (engine_decl_err hr0)⟩
              | Ok val =>
                obtain ⟨hen2, di, hdi, _, _, hkind, _, _⟩ := hinv.of_decl_ok hr0
                subst en2
                dsimp only at run
                cases hk : val.kind with
                | Constructor induct params fields =>
                  rw [hk] at hkind run
                  dsimp only at run
                  have hdiKind : di.kind = .Constructor induct params fields := hkind
                  by_cases hindEq : induct = n
                  · rw [evalWith_dite_pos hindEq] at run
                    subst induct
                    obtain ⟨i1, hi1, run⟩ := bind_lift_ok run
                    have hi1Val : i1.val = i.val := by
                      cases Result.ok_injective hi1; exact cast_u32_usize_val i
                    by_cases hiLt : i1 < fields
                    · rw [evalWith_dite_pos hiLt] at run
                      obtain ⟨vw4, hvw4, run⟩ := bind_lift_ok run
                      obtain ⟨i2, hi2, run⟩ := bind_lift_ok run
                      obtain ⟨i3, hi3, run⟩ := bind_lift_ok run
                      obtain ⟨i4, hi4, run⟩ := bind_lift_ok run
                      have hi2Val : i2.val = bvs.length := view_spine_len_spec hvw4 hbvs hi2
                      have hi3Val : i3.val = bvs.length := by
                        cases Result.ok_injective hi3
                        rw [cast_u32_usize_val]; exact hi2Val
                      have hi4Val : i4.val = params.val + fields.val := add_arity_val hi4
                      have hargsLen : args.length = bvs.length := (List.Forall₂.length_eq hforB).symm
                      by_cases hlenEq : i3 = i4
                      · rw [evalWith_dite_pos hlenEq] at run
                        have hargsEq : args.length = params.val + fields.val := by
                          rw [hargsLen, ← hi3Val, hlenEq, hi4Val]
                        obtain ⟨⟨r1, self2⟩, qNZ, hnzT, run⟩ := bind_body_ok run
                        have hqNZ : AllReplies (LegalReply cl own) qNZ := by
                          obtain ⟨u, rfl⟩ := body_prefix _ _ hnzT; exact allReplies_suffix hqD
                        have hnz := hNeverZero hinv hnzT hqD
                        obtain ⟨hpNZ, hnzOut⟩ := hinv.of_never_zero hnz
                        cases r1 with
                        | Err e0 =>
                          obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                          exact ⟨G, hpNZ, FailureIn.of_plain (never_zero_err hnz)⟩
                        | Ok val1 =>
                          cases val1 with
                          | true =>
                            rw [evalWith_dite_pos (p := (true = true)) rfl] at run
                            obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
                            obtain ⟨v4, hv4, run⟩ := bind_eq_ok run
                            obtain ⟨s4, hs4, run⟩ := bind_eq_ok run
                            obtain ⟨i5, hi5, run⟩ := bind_eq_ok run
                            obtain ⟨i6, hi6, run⟩ := bind_eq_ok run
                            obtain ⟨v5, hv5, run⟩ := bind_eq_ok run
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                            have hs4Val : s4.val = bvs :=
                              view_args_spec hv4 (hbvs.mono hpNZ.ext) hs4
                            have hi5Val : i5.val = i.val := by
                              cases Result.ok_injective hi5; exact cast_u32_usize_val i
                            have hi6Val : i6.val = params.val + i.val := by
                              rw [field_index_val hi6 hi4Val (by rw [hi5Val, ← hi1Val]; exact hiLt), hi5Val]
                            have hgetB : bvs[params.val + i.val]? = some v5 := by
                              have hg := slice_index_usize_eq hv5
                              rw [hs4Val, hi6Val] at hg; exact hg
                            obtain ⟨vr, hgetA, hreadV5⟩ := List.Forall₂.getElem?_left hforB hgetB
                            refine ⟨G, hpNZ, vr, hreadV5.mono hpNZ.ext,
                              fun _ hbel => CVal.Below.neutral_arg hbel hgetA,
                              hargUs v5 (List.mem_of_getElem? hgetB),
                              fun Δ' _ _ => .ctorProjNever hdi hdiKind hargsEq hgetA (hnzOut rfl)⟩
                          | false =>
                            rw [evalWith_dite_neg (p := (false = true)) (by decide)] at run
                            obtain ⟨⟨r2, self3⟩, qCT, hct, run⟩ := bind_call_ok run
                            have hqCT : AllReplies (LegalReply cl own) qCT := by
                              obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hct; exact allReplies_suffix hqNZ
                            have hsRead2 : ReadsVal (EngineRd en) s (.neutral (.const c us .Constructor) args) :=
                              Reads.neutral hsv (.const hlvls) hspR
                            obtain ⟨G3, hp2', hctOut⟩ := hCheckedType qNZ hqNZ
                              hpNZ.inv (hsRead2.mono hpNZ.ext) (hpNZ.sameD.symm ▸ hbel) hallow (atCursor_of hct)
                            have hp2 := hpNZ.trans hp2'
                            cases r2 with
                            | Err e0 =>
                              obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                              exact ⟨G3, hp2, hctOut⟩
                            | Ok val2 =>
                              obtain ⟨τA, hval2R, hscA, hval2Us, hscEv⟩ := hctOut
                              have hsOrig3 : G3.handles.val s = G.handles.val s :=
                                hp2.ghost.vals s _ hsv
                              obtain ⟨⟨r3, self4⟩, _, hpt, run⟩ := bind_call_ok run
                              obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
                              obtain ⟨G4, hp3, hptOut⟩ := hProjType qCT hqCT
                                hp2.inv (hsRead2.mono hp2.ext) hval2R
                                (hp2.sameD.symm ▸ hbel) (hp2.sameD.symm ▸ hscA _ hbel)
                                (hsOrig3 ▸ hallow) (hval2Us Δ hallow) (atCursor_of hpt)
                              have hp13 := hp2.trans hp3
                              cases r3 with
                              | Err e0 =>
                                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                                exact ⟨G4, hp13, hptOut⟩
                              | Ok tProj =>
                                obtain ⟨τP, _, _, _, hptEv⟩ := hptOut
                                obtain ⟨v4, hv4, run⟩ := bind_eq_ok run
                                obtain ⟨s4, hs4, run⟩ := bind_eq_ok run
                                obtain ⟨i5, hi5, run⟩ := bind_eq_ok run
                                obtain ⟨i6, hi6, run⟩ := bind_eq_ok run
                                obtain ⟨v5, hv5, run⟩ := bind_eq_ok run
                                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                                have hs4Val : s4.val = bvs :=
                                  view_args_spec hv4 (hbvs.mono hp13.ext) hs4
                                have hi5Val : i5.val = i.val := by
                                  cases Result.ok_injective hi5; exact cast_u32_usize_val i
                                have hi6Val : i6.val = params.val + i.val := by
                                  rw [field_index_val hi6 hi4Val (by rw [hi5Val, ← hi1Val]; exact hiLt), hi5Val]
                                have hgetB : bvs[params.val + i.val]? = some v5 := by
                                  have hg := slice_index_usize_eq hv5
                                  rw [hs4Val, hi6Val] at hg; exact hg
                                obtain ⟨vr, hgetA, hreadV5⟩ := List.Forall₂.getElem?_left hforB hgetB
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
                      · rw [evalWith_dite_neg hlenEq] at run
                        obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                        exact ⟨G, EnginePost.refl hinv, di, hdi, fun n' p' f' hk' => by
                          rw [hdiKind] at hk'; cases hk'
                          right; left; intro hEq; apply hlenEq; apply UScalar.eq_of_val_eq; omega⟩
                    · rw [evalWith_dite_neg hiLt] at run
                      obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                      exact ⟨G, EnginePost.refl hinv, di, hdi, fun n' p' f' hk' => by
                        rw [hdiKind] at hk'; cases hk'
                        simp only [UScalar.lt_equiv, hi1Val] at hiLt; right; right; omega⟩
                  · rw [evalWith_dite_neg hindEq] at run
                    obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                    exact ⟨G, EnginePost.refl hinv, di, hdi, fun n' p' f' hk' => by
                      rw [hdiKind] at hk'; cases hk'; left; exact hindEq⟩
                | Axiom | Definition _ _ | Inductive _ _ _ _ _ _ _ _ _ _ _ _ _ | Recursor _ _ _ _ _ _ _ | Quot _ | Opaque =>
                  rw [hk] at hkind run
                  obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                  exact ⟨G, EnginePost.refl hinv, di, hdi, fun _ _ _ hk' => by rw [hkind] at hk'; cases hk'⟩
            | Opaque | Definition | Inductive | Recursor | QuotMk | QuotLift | QuotInd =>
              obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
              exact ⟨G, EnginePost.refl hinv, trivial⟩
        | Var _ _ | Local _ | Let _ _ | Proj _ _ _ | Stuck _ =>
          obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact ⟨G, EnginePost.refl hinv, by cases hh; trivial⟩
      · cases hh with
        | const _ =>
          cases r0 with
          | Ok _ =>
            dsimp only at hs3Eq
            rw [hs3Eq] at run
            dsimp only at run
            obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
            exact ⟨G, (Inv.of_decl hinv hdecl).1, trivial⟩
          | Err e =>
            dsimp only at hs3Eq
            rw [hs3Eq] at run
            dsimp only at run
            obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
            exact ⟨G, (Inv.of_decl hinv hdecl).1, FailureIn.of_plain (engine_decl_err hdecl)⟩
    | sort hv | nat hv | str hv | byteArray hv _ | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | «Sort» _ | Nat _ | Str _ | ByteArray _ | Lam _ _ _ | Pi _ _ _ =>
    exact try_project_stuckP hinv hread hsv trivial run
  | LamType _ _ _ | Unused =>
    obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
    obtain ⟨v4, hv4, run⟩ := bind_eq_ok run
    obtain ⟨v5, hv5, run⟩ := bind_eq_ok run
    obtain ⟨_, _, _, hsv5⟩ := view_val_spec hv4 hv5
    rw [hsv] at hsv5; cases hsv5
    obtain ⟨⟨f, self2⟩, hfs, run⟩ := bind_eq_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨G, EnginePost.of_fail_str hinv hfs, FailureIn.of_plain (fail_str_plain hfs)⟩

private theorem try_project_stage1P {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hByteArrayData : ∀ q, AllReplies (LegalReply cl own) q →
      ByteArrayDataSpec W (fun en idx =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.byte_array_data.index) q (en, idx)))
    (hStrSup : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.string_shape_supported en).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.string_shape_supported en).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → nbe.Engine.impl.string_shape_supported en = ok out)
    (hKnown : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {k : Option U32} {what : Str} {out}
        {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known en k what).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known en k what).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → nbe.Engine.impl.known en k what = ok out)
    (hStrLit : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {vw : nbe.View} {e : U32} {out}
        {q q' : Cursor pureSignature},
      Inv W G Δ en → en.view = ok vw →
      (Leap.Host.Twin.Body.Kernel.nbe.View.str_literal vw e).eval
          (Leap.Host.Twin.Body.Kernel.nbe.View.str_literal vw e).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → nbe.View.str_literal vw e = ok out)
    (hByteArrayType : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.byte_array_type en).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.byte_array_type en).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → nbe.Engine.byte_array_type en = ok out)
    {q q1 : Cursor pureSignature} {G Δ} {en : nbe.Engine}
    {s : nbe.V} {n i : U32} {checkOpaque : Bool} {vs : CVal} {v1 : nbe.Val}
    {s1 : (env.Environment × synthetic.Context × nbe.Known) ⊕ (core.result.Result (Option nbe.V) nbe.Fail × nbe.Engine)}
    (hq : AllReplies (LegalReply cl own) q)
    (hinv : Inv W G Δ en) (hread : ReadsVal (EngineRd en) s vs)
    (hsv : (EngineRd en).slotVal s = some v1)
    (hs1 : (TryProjT.stage1 (en, s, n, i, checkOpaque) v1).evalWith cc
      (TryProjT.stage1 (en, s, n, i, checkOpaque) v1).entry q = ok (s1, q1)) :
    (∀ t, s1 = .inl t → t = (en.env, en.context, en.known)) ∧
    (∀ r en', s1 = .inr (r, en') → TryProjectResult W G Δ en en' s n i vs r) := by
  unfold TryProjT.stage1 at hs1
  dsimp only at hs1
  cases v1 with
  | Str e =>
    cases hread with
    | str hv =>
      rw [hsv] at hv; cases hv
      obtain ⟨b, hb, hs1⟩ := bind_lift_ok hs1
      cases b with
      | false =>
        rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hs1
        obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
        cases Result.ok_injective hs1
        exact ⟨(fun _ hc => Sum.inl.inj hc.symm), (fun _ _ hc => by cases hc)⟩
      | true =>
        rw [evalWith_dite_pos (p := (true = true)) rfl] at hs1
        have hnStr : W.known.string = some n := hinv.world.known ▸ known_slot_eq_pr hb
        by_cases hi0 : i = 0#u32
        · subst hi0
          rw [evalWith_dite_pos (p := (0#u32 = 0#u32)) rfl] at hs1
          obtain ⟨⟨b1, self1⟩, qSup, hsupT, hs1⟩ := bind_body_ok hs1
          have hsup := hStrSup hinv hsupT hq
          have hqSup : AllReplies (LegalReply cl own) qSup := by
            obtain ⟨u, rfl⟩ := body_prefix _ _ hsupT; exact allReplies_suffix hq
          obtain ⟨hp1, hsupPost⟩ := Inv.of_string_shape_supported hinv hsup
          cases b1 with
          | false =>
            rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hs1
            obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
            cases Result.ok_injective hs1
            exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hc); exact ⟨G, hp1, trivial⟩)⟩
          | true =>
            rw [evalWith_dite_pos (p := (true = true)) rfl] at hs1
            obtain ⟨text, hWNode⟩ := hinv.extra.valsStr s e hsv
            have hStrSch : W.StringTypeSchema e := (hsupPost rfl).2 e text hWNode
            obtain ⟨⟨r0, self2⟩, qKn, hknT, hs1⟩ := bind_body_ok hs1
            have hkn := hKnown hp1.inv hknT hqSup
            have hqKn : AllReplies (LegalReply cl own) qKn := by
              obtain ⟨u, rfl⟩ := body_prefix _ _ hknT; exact allReplies_suffix hqSup
            obtain ⟨hpKn, hknOk⟩ := hp1.inv.of_known hkn
            cases r0 with
            | Err err =>
              obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
              cases Result.ok_injective hs1
              exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hc); exact ⟨G, hp1.trans hpKn, (by receipt)⟩)⟩
            | Ok ol =>
              have := hknOk ol rfl; subst self2
              have hKnOl : W.Known W.known.string_of_list ol :=
                hp1.inv.world.known ▸ hp1.inv.world.knownDecl self1.known.string_of_list _ ol self1 (by simp) hkn
              obtain ⟨⟨r1, self3⟩, qNa, hnaT, hs1⟩ := bind_body_ok hs1
              have hqNa : AllReplies (LegalReply cl own) qNa := by
                obtain ⟨u, rfl⟩ := body_prefix _ _ hnaT; exact allReplies_suffix hqKn
              obtain ⟨hpNa, hnaPost⟩ := Inv.of_native_allowedP hp1.inv hnaT
              cases r1 with
              | Err err =>
                obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
                cases Result.ok_injective hs1
                exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hc); exact ⟨G, hp1.trans hpNa, hnaPost⟩)⟩
              | Ok allowed =>
                cases allowed with
                | false =>
                  rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hs1
                  obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
                  cases Result.ok_injective hs1
                  exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hc); exact ⟨G, hp1.trans hpNa, trivial⟩)⟩
                | true =>
                  rw [evalWith_dite_pos (p := (true = true)) rfl] at hs1
                  obtain ⟨hself3, _, _, hAuthOl⟩ := hnaPost
                  subst self3
                  have hAuth : W.authorized ol := hAuthOl hKnOl
                  obtain ⟨vw2, hvw2, hs1⟩ := bind_lift_ok hs1
                  obtain ⟨s2, qLit, hs2T, hs1⟩ := bind_body_ok hs1
                  have hs2 := hStrLit hp1.inv hvw2 hs2T hqNa
                  obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
                  obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨bytes, hbytes, hs1⟩ := bind_eq_ok hs1
                  simp only [lift, alloc.sync.Arc.new, bind_ok] at hs1
                  obtain ⟨⟨v3, self4⟩, hba, hs1⟩ := bind_eq_ok hs1
                  cases Result.ok_injective hs1
                  obtain ⟨G4, hp4, hv3R, hv3O⟩ := Inv.of_byte_array hp1.inv hba
                  have hBytesEq : bytes.val.map (fun b => UInt8.ofNat b.val) = text.toUTF8.data.toList :=
                    str_as_bytes_to_vec_eq (str_literal_world_pr hp1.inv hvw2 hWNode hs2) hs3 hbytes
                  rw [hBytesEq] at hv3R
                  refine ⟨(fun _ hc => by cases hc), fun _ _ hc => ?_⟩
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hc)
                  refine ⟨G4, hp1.trans hp4, .byteArray text.toUTF8.data.toList, hv3R,
                    fun _ _ => .byteArray, by rw [hv3O]; exact LocalOrigin.Refines.independent _, ?_⟩
                  intro Δ' _ _
                  exact .strProjBytes hWNode hnStr hStrSch hKnOl.1 hAuth
        · rw [evalWith_dite_neg hi0] at hs1
          obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
          cases Result.ok_injective hs1
          exact ⟨(fun _ hc => Sum.inl.inj hc.symm), (fun _ _ hc => by cases hc)⟩
    | sort hv | nat hv | byteArray hv _ | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | ByteArray idx =>
    cases hread with
    | @byteArray _ _ bs hv hAt =>
      rw [hsv] at hv; cases hv
      obtain ⟨b, hb, hs1⟩ := bind_lift_ok hs1
      cases b with
      | false =>
        rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hs1
        obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
        cases Result.ok_injective hs1
        exact ⟨(fun _ hc => Sum.inl.inj hc.symm), (fun _ _ hc => by cases hc)⟩
      | true =>
        rw [evalWith_dite_pos (p := (true = true)) rfl] at hs1
        have hnBa : W.known.byte_array = some n := hinv.world.known ▸ known_slot_eq_pr hb
        by_cases hi0 : i = 0#u32
        · subst hi0
          rw [evalWith_dite_pos (p := (0#u32 = 0#u32)) rfl] at hs1
          obtain ⟨⟨r0, self1⟩, qBat, hbatT, hs1⟩ := bind_body_ok hs1
          have hbat := hByteArrayType hinv hbatT hq
          have hqBat : AllReplies (LegalReply cl own) qBat := by
            obtain ⟨u, rfl⟩ := body_prefix _ _ hbatT; exact allReplies_suffix hq
          obtain ⟨G1, hp1, hbatPost⟩ := byte_array_type_step hinv hbat
          cases r0 with
          | Err err =>
            obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
            cases Result.ok_injective hs1
            exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hc); exact ⟨G1, hp1, hbatPost⟩)⟩
          | Ok _ =>
            obtain ⟨nBa, τBa, hKnBa, hNmBa, _, _, _, hBaSch⟩ := hbatPost
            obtain ⟨⟨r1, self2⟩, _, hdataT, hs1⟩ := bind_call_ok hs1
            obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
            obtain ⟨G2, hp2, hdataPost⟩ := hByteArrayData qBat hqBat hp1.inv hBaSch
              (by
                obtain ⟨b0, hb0, hbs0⟩ := hAt
                exact ⟨b0, hp1.ext.byte_arrays _ _ hb0, hbs0⟩) (atCursor_of hdataT)
            have hp02 := hp1.trans hp2
            obtain ⟨r2, hr2, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
            refine ⟨(fun _ hc => by cases hc), fun _ _ hc => ?_⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hc)
            cases r1 with
            | Err err =>
              unfold core.result.Result.map at hr2
              cases Result.ok_injective hr2
              exact ⟨G2, hp02, hdataPost⟩
            | Ok out =>
              unfold core.result.Result.map core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption
                core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once at hr2
              simp only [bind_ok] at hr2
              cases Result.ok_injective hr2
              obtain ⟨vOut, hvOutR, hvOutCl, hvOutO, hvOutEv⟩ := hdataPost
              refine ⟨G2, hp02, vOut, hvOutR, fun k _ => hvOutCl k,
                by rw [hvOutO]; exact LocalOrigin.Refines.independent _, ?_⟩
              intro Δ' hcur _
              exact .byteArrayProj hnBa (.byteArrayTypeIO hKnBa hNmBa hBaSch) (hvOutEv Δ' hcur trivial)
        · rw [evalWith_dite_neg hi0] at hs1
          obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
          cases Result.ok_injective hs1
          exact ⟨(fun _ hc => Sum.inl.inj hc.symm), (fun _ _ hc => by cases hc)⟩
    | sort hv | nat hv | str hv | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | «Sort» _ | Nat _ | Neutral _ _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
    obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
    cases Result.ok_injective hs1
    exact ⟨(fun _ hc => Sum.inl.inj hc.symm), (fun _ _ hc => by cases hc)⟩

/-- Twin replay of `try_project_step` over `Twin.Body.Kernel.nbe.Engine.try_project.member`. -/
theorem try_project_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hCheckedType : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index) q (en, v)))
    (hProjType : ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeSpec W (fun en s ty n i chk =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.projection_type.index) q (en, s, ty, n, i, chk)))
    (hByteArrayData : ∀ q, AllReplies (LegalReply cl own) q →
      ByteArrayDataSpec W (fun en idx =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.byte_array_data.index) q (en, idx)))
    (hDecl : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n : U32} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → nbe.Engine.decl en n = ok out)
    (hNeverZero : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n : U32} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.never_zero en n).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.never_zero en n).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → nbe.Engine.never_zero en n = ok out)
    (hStrSup : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.string_shape_supported en).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.string_shape_supported en).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → nbe.Engine.impl.string_shape_supported en = ok out)
    (hKnown : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {k : Option U32} {what : Str} {out}
        {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known en k what).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known en k what).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → nbe.Engine.impl.known en k what = ok out)
    (hStrLit : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {vw : nbe.View} {e : U32} {out}
        {q q' : Cursor pureSignature},
      Inv W G Δ en → en.view = ok vw →
      (Leap.Host.Twin.Body.Kernel.nbe.View.str_literal vw e).eval
          (Leap.Host.Twin.Body.Kernel.nbe.View.str_literal vw e).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → nbe.View.str_literal vw e = ok out)
    (hByteArrayType : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.byte_array_type en).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.byte_array_type en).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → nbe.Engine.byte_array_type en = ok out) :
    ∀ q, AllReplies (LegalReply cl own) q →
      TryProjectSpec W (fun en s n i chk =>
        atCursor (fun p =>
          (Twin.Body.Kernel.nbe.Engine.try_project.member p).evalWith cc
            (Twin.Body.Kernel.nbe.Engine.try_project.member p).entry) q (en, s, n, i, chk)) := by
  intro q hq G Δ en en' s n i checkOpaque vs r hinv hread hbel hallow run
  obtain ⟨rest, run⟩ := of_atCursor run
  rw [TryProjT.split] at run
  obtain ⟨vw, hvw, run⟩ := bind_lift_ok run
  obtain ⟨v1, hv1, run⟩ := bind_lift_ok run
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  obtain ⟨s1, q1, hs1, run⟩ := MBody.evalWith_bind_ok run
  have hq1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := member_prefix hpre _ _ hs1; exact allReplies_suffix hq
  obtain ⟨hs1L, hs1R⟩ := try_project_stage1P hByteArrayData hStrSup hKnown hStrLit hByteArrayType
    hq hinv hread hsv hs1
  cases s1 with
  | inl t =>
    obtain rfl := hs1L t rfl
    exact try_project_stage2P hpre hCheckedType hProjType hDecl hNeverZero hq1 hinv hread hbel hallow run
  | inr p =>
    rcases p with ⟨r0, en0⟩
    obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact hs1R r0 en0 rfl

/-- Twin replay of `project_step` over `Twin.Body.Kernel.nbe.Engine.project.member`. -/
theorem project_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hTryProject : ∀ q, AllReplies (LegalReply cl own) q →
      TryProjectSpec W (fun en v n i chk =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.try_project.index) q (en, v, n, i, chk))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ProjectSpec W (fun en v n i =>
        atCursor (fun p =>
          (Twin.Body.Kernel.nbe.Engine.project.member p).evalWith cc
            (Twin.Body.Kernel.nbe.Engine.project.member p).entry) q (en, v, n, i)) := by
  intro q hq G Δ en en' s n i vs r hinv hread hbel hallow run
  obtain ⟨rest, run⟩ := of_atCursor run
  rw [Twin.Body.Kernel.nbe.Engine.project.member.eq_body] at run
  obtain ⟨⟨r0, self1⟩, q1, htp, run⟩ := bind_call_ok run
  obtain ⟨G1, hp1, htpOut⟩ := hTryProject q hq hinv hread hbel hallow (atCursor_of htp)
  obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨G1, hp1, htpOut⟩
  | Ok opt =>
    cases opt with
    | some field =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨G1, hp1, htpOut⟩
    | none =>
      obtain ⟨⟨v, self2⟩, hnp, run⟩ := bind_eq_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      have hsOrig1 : G1.handles.val s = G.handles.val s := hp1.ghost.valOrigin hread
      obtain ⟨G2, hp2, vr, hvr, hsc, hu2, hev2⟩ :=
        neutral_proj_ok hp1.inv (hread.mono hp1.ext) htpOut hnp
      exact ⟨G2, hp1.trans hp2, vr, hvr, hsc, hsOrig1 ▸ hu2, hsOrig1 ▸ hev2⟩

/-- Twin replay of `step_proj_step` over `Twin.Body.Kernel.nbe.Engine.step_proj.member`. -/
theorem step_proj_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (en, v)))
    (hTryProject : ∀ q, AllReplies (LegalReply cl own) q →
      TryProjectSpec W (fun en v n i chk =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.try_project.index) q (en, v, n, i, chk)))
    (hApplySpine : ∀ q, AllReplies (LegalReply cl own) q →
      ApplySpineSpec W (fun en f sp =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_spine.index) q (en, f, sp)))
    (hDecl : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n : U32} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → nbe.Engine.decl en n = ok out) :
    ∀ q, AllReplies (LegalReply cl own) q →
      StepProjSpec W (fun en n i s sp =>
        atCursor (fun p =>
          (Twin.Body.Kernel.nbe.Engine.step_proj.member p).evalWith cc
            (Twin.Body.Kernel.nbe.Engine.step_proj.member p).entry) q (en, n, i, s, sp)) := by
  intro q hq G Δ en en' n i s sp vs args bvs r hinv hread hspR hbvs hbelS hbelArgs hallowS hallowBvs run
  obtain ⟨rest, run⟩ := of_atCursor run
  rw [Twin.Body.Kernel.nbe.Engine.step_proj.member.eq_body] at run
  let o := (G.handles.val s).join (LocalOrigin.joinList (bvs.map G.handles.val))
  obtain ⟨hoAllow, hsRef, hargUs⟩ := LocalOrigin.joinList_allows_refines hallowS (fun y hy => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy; exact hallowBvs u hu)
  have hargUs' : ∀ u ∈ bvs, UsableBy o (G.handles.val u) := fun u hu => hargUs _ (List.mem_map_of_mem hu)
  obtain ⟨bvs', hbvs', hforB⟩ := SpineHandles.of_reads hspR
  have hbvsEq : bvs' = bvs := hbvs'.functional hbvs
  subst bvs'
  obtain ⟨⟨r0, self1⟩, q1, hwh, run⟩ := bind_call_ok run
  have hq1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwh; exact allReplies_suffix hq
  obtain ⟨G1, hp1, hwhOut⟩ := hWhnf q hq hinv hread hbelS hallowS (atCursor_of hwh)
  cases r0 with
  | Err e =>
    obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨G1, hp1, hwhOut⟩
  | Ok val =>
    obtain ⟨vrecv', hvalR, hscW, huW, hwhEv⟩ := hwhOut
    obtain ⟨b, -, run⟩ := bind_lift_ok run
    obtain ⟨s1, q1b, hs1, run⟩ := MBody.evalWith_bind_ok run
    have hq1b : AllReplies (LegalReply cl own) q1b := by
      obtain ⟨u, rfl⟩ := member_prefix hpre _ _ hs1; exact allReplies_suffix hq1
    cases s1 with
    | inr p =>
      obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      cases b with
      | false =>
        rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hs1
        obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
        cases Result.ok_injective hs1
      | true =>
        rw [evalWith_dite_pos (p := (true = true)) rfl] at hs1
        obtain ⟨vw, -, hs1⟩ := bind_lift_ok hs1
        obtain ⟨v1, -, hs1⟩ := bind_lift_ok hs1
        cases v1 with
        | Neutral hd _ =>
          cases hd with
          | Const c _ c1 =>
            cases c1 with
            | Opaque =>
              obtain ⟨⟨r1, self2⟩, _, hdeclT, hs1⟩ := bind_body_ok hs1
              have hdecl := hDecl hp1.inv hdeclT hq1
              obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
              cases r1 with
              | Ok _ =>
                cases Result.ok_injective hs1
                exact ⟨G1, hp1.trans (hp1.inv.of_decl hdecl).1, trivial⟩
              | Err e =>
                cases Result.ok_injective hs1
                exact ⟨G1, hp1.trans (hp1.inv.of_decl hdecl).1, FailureIn.of_plain (engine_decl_err hdecl)⟩
            | _ =>
              obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
              cases Result.ok_injective hs1; exact ⟨G1, hp1, trivial⟩
          | _ =>
            obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
            cases Result.ok_injective hs1; exact ⟨G1, hp1, trivial⟩
        | Str _ | ByteArray _ =>
          obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
          cases Result.ok_injective hs1
        | _ =>
          obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
          cases Result.ok_injective hs1; exact ⟨G1, hp1, trivial⟩
    | inl self2 =>
      have hself2 : self2 = self1 := by
        cases b with
        | false =>
          rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hs1
          obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
          exact (Sum.inl.inj (Result.ok_injective hs1)).symm
        | true =>
          rw [evalWith_dite_pos (p := (true = true)) rfl] at hs1
          obtain ⟨vw, -, hs1⟩ := bind_lift_ok hs1
          obtain ⟨v1, -, hs1⟩ := bind_lift_ok hs1
          cases v1 with
          | Str _ | ByteArray _ =>
            obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
            exact (Sum.inl.inj (Result.ok_injective hs1)).symm
          | Neutral hd _ =>
            cases hd with
            | Const c _ c1 =>
              cases c1 with
              | Opaque =>
                obtain ⟨⟨r1, _⟩, _, _, hs1⟩ := bind_body_ok hs1
                obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
                cases r1 <;> cases Result.ok_injective hs1
              | _ =>
                obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
                cases Result.ok_injective hs1
            | _ =>
              obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
              cases Result.ok_injective hs1
          | _ =>
            obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
            cases Result.ok_injective hs1
      subst self2
      obtain ⟨⟨r1, self3⟩, q2, htp, run⟩ := bind_call_ok run
      have hq2 : AllReplies (LegalReply cl own) q2 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ htp; exact allReplies_suffix hq1b
      obtain ⟨G2, hp2, htpOut⟩ := hTryProject q1b hq1b hp1.inv hvalR (hp1.sameD.symm ▸ hscW _ hbelS)
        (huW Δ hallowS) (atCursor_of htp)
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e =>
        obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact ⟨G2, hp12, htpOut⟩
      | Ok opt =>
        cases opt with
        | none =>
          obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact ⟨G2, hp12, trivial⟩
        | some field =>
          obtain ⟨vg, hfieldR, hscP, huP, hprojEv⟩ := htpOut
          have hfieldUs : UsableBy o (G2.handles.val field) := (huP.trans huW).trans hsRef
          have hargsUs2 : ∀ u ∈ bvs, UsableBy o (G2.handles.val u) := fun u hu => by
            rw [forall₂_valOrigin_eq hp12.ghost hforB u hu]
            exact hargUs' u hu
          obtain ⟨⟨r2, self4⟩, q3, has, run⟩ := bind_call_ok run
          obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
          obtain ⟨r3, hr3, run⟩ := bind_eq_ok run
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          obtain ⟨G3, hp3, hasOut⟩ := hApplySpine q2 hq2 hp2.inv hfieldR
            (hspR.mono hp12.ext) (hbvs.mono hp12.ext)
            (hp12.sameD.symm ▸ hscP _ (hscW _ hbelS))
            (fun a ha => hp12.sameD.symm ▸ hbelArgs a ha)
            (hfieldUs Δ hoAllow) (fun u hu => hargsUs2 u hu Δ hoAllow) (atCursor_of has)
          have hp13 := hp12.trans hp3
          cases r2 with
          | Err e =>
            unfold core.result.Result.map at hr3
            cases Result.ok_injective hr3
            exact ⟨G3, hp13, hasOut⟩
          | Ok out =>
            unfold core.result.Result.map
              core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption
              core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once at hr3
            simp only [bind_ok] at hr3
            cases Result.ok_injective hr3
            obtain ⟨vr, hvr, hscAS, huAS, hasEv⟩ := hasOut
            have hjoinRef : ((G2.handles.val field).join (LocalOrigin.joinList (bvs.map G2.handles.val))).Refines o :=
              origin_join_refines_pr hfieldUs
                (origin_joinList_refines_pr (fun x hx => by
                  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact hargsUs2 u hu))
            refine ⟨G3, hp13, vr, hvr, fun k ⟨hsB, hargsB⟩ => hscAS k ⟨hscP k (hscW k hsB), hargsB⟩,
              huAS.trans hjoinRef, fun Δ' hcur hΔ' => ?_⟩
            have hwh3 := Evidence.mono_locals (hp2.trans hp3).ghost.locals hwhEv
            have hproj3 := Evidence.mono_locals hp3.ghost.locals hprojEv
            exact .stepProj (hwh3 Δ' hcur (hsRef Δ' hΔ'))
              (hproj3 Δ' hcur ((huW.trans hsRef) Δ' hΔ'))
              (hasEv Δ' hcur (hjoinRef Δ' hΔ'))

end Layered.Nbe.Physical
