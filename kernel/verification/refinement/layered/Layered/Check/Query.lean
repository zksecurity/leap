import Layered.Check.Transaction
import Layered.Check.CheckBlockNested

/-!
# Queries (`parse/query.rs`)

`Input::whnf_under`, `Input::infer_under` and `Input::is_def_eq_under` flush, open the first `n` binders
of their operands as locals of a fresh checker and run reduction, inference or conversion on the
bodies. Without binders to open, `open` gives back the operands themselves and leaves the checker as
it is.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- `Terms::subst_many` with no values returns its term and keeps the terms. -/
theorem subst_many_nil_eq {t t' : term.Terms} {e r : U32} {values : Slice U32} (hvs : values.val = [])
    (h : term.Terms.subst_many t e values = Result.ok (r, t')) : r = e ∧ t' = t := by
  refine ⟨?_, subst_many_nil hvs h⟩
  unfold term.Terms.subst_many term.scope_adapter.many at h
  dsimp only at h
  split at h
  · rename_i hone
    have hlen : values.val.length = 1 := by simpa [Slice.len] using congrArg UScalar.val hone
    rw [hvs] at hlen
    cases hlen
  · obtain ⟨v, hvv, h⟩ := bind_eq_ok h
    have hvval : v.val = values.val := by
      have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 values (fun _ _ => rfl)
      rw [hvv, WP.spec_ok] at hsp
      rw [hsp]
      rfl
    obtain ⟨⟨o, s⟩, hs, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold scope_backend.Storage.many at hs
    obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
    unfold alloc.vec.Vec.is_empty at hb
    cases Result.ok_injective hb
    split at hs
    · cases Result.ok_injective hs
      simp only [core.option.Option.expect] at hi
      exact (Result.ok_injective hi).symm
    · rename_i hne
      simp [hvval, hvs] at hne

/-- Opening no binders stops at once with the term itself. -/
theorem open_loop0_loop0_stop (n q : Usize) :
    ∀ (c : check.Checker) (locals : alloc.vec.Vec U32) (e : U32) (i : Usize) out,
      parse.query.open_loop0_loop0 c n locals q e i = Result.ok out → ¬ i.val < n.val →
        out = Sum.inr (c, locals, e) := by
  partial_induct parse.query.open_loop0_loop0
  intro loop ih c locals e i out h hge
  have hlt : ¬ i < n := hge
  simp only [hlt, ↓reduceIte] at h
  exact (Result.ok_injective h).symm

theorem open_loop0_zero (n : Usize) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (c : check.Checker)
      (locals bodies : alloc.vec.Vec U32) out,
      parse.query.open_loop0 iter c n locals bodies = Result.ok out → n.val = 0 → locals.val = [] →
        ∃ bodies' : alloc.vec.Vec U32, out = (.Ok (locals, bodies'), c) ∧
          bodies'.val = bodies.val ++ iter.iter.slice.val.drop iter.iter.i := by
  partial_induct parse.query.open_loop0
  intro loop ih iter c locals bodies out h hn hl
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases enumerate_next_cases' hnext with ⟨hge, rfl⟩ | ⟨hlt, rfl, hsl, hi, -⟩
  · refine ⟨bodies, (Result.ok_injective h).symm, ?_⟩
    rw [List.drop_eq_nil_of_le hge, List.append_nil]
  · obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases open_loop0_loop0_stop _ _ _ _ _ _ _ hs (by rw [hn]; exact Nat.not_lt_zero _)
    obtain ⟨⟨i0, t1⟩, hsub, h⟩ := bind_eq_ok h
    obtain ⟨hi0, ht1⟩ := subst_many_nil_eq (h := hsub) (by simpa [alloc.vec.Vec.deref] using hl)
    subst hi0
    subst ht1
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨bodies', hout, hval⟩ := ih iter1 c locals b1 out h hn hl
    refine ⟨bodies', hout, ?_⟩
    rw [hval, Leap.Refinement.Models.vec_push_val hb1, hsl, hi, List.append_assoc]
    congr 1
    exact (List.drop_eq_getElem_cons hlt).symm

/-- `open` with no binders to open (`parse/query.rs:54-84`) gives back the operands as bodies, with
no locals, and leaves the checker as it is. -/
theorem open_zero {ck ck' : check.Checker} {es : Slice U32} {n : Usize}
    {r : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    (hn : n.val = 0) (h : parse.query.open ck es n = Result.ok (r, ck')) :
    ∃ bodies : alloc.vec.Vec U32, r = .Ok (alloc.vec.Vec.new U32, bodies) ∧ bodies.val = es.val ∧ ck' = ck := by
  unfold parse.query.open at h
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  obtain ⟨en, hen, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hit
  cases Result.ok_injective hit
  unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at hen
  cases Result.ok_injective hen
  obtain ⟨bodies', hout, hval⟩ := open_loop0_zero _ _ _ _ _ _ h hn rfl
  obtain ⟨hr, rfl⟩ := Prod.mk.inj hout
  exact ⟨bodies', hr, by simpa [alloc.vec.Vec.new] using hval, rfl⟩

#print axioms open_zero

theorem vec_index_usize_val {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  cases hg : v.val[i.val]? with
  | none => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; exact absurd h (by simp)
  | some y => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; cases Result.ok_injective h; rfl

/-- `Input::is_def_eq_under` with no binders to open (`parse/query.rs:41-50`) answers `true` only after
a successful flush, from `Checker::defeq` on the operands themselves in a fresh checker over the
flushed terms and environment, whose terms it keeps. -/
theorem is_def_eq_under_zero_frame {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {a b : U32}
    {n : Usize} (hn : n.val = 0)
    (h : parse.query.Input.is_def_eq_under inp params a b n = Result.ok (.Ok true, inp')) :
    ∃ inp1 s ck ck', parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧
      nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s ∧
      check.Checker.new inp1.t inp1.env synthetic.Context.LIVE s params = Result.ok ck ∧
      check.Checker.defeq ck a b = Result.ok (.Ok true, ck') ∧
      inp' = { inp1 with t := ck'.en.t } := by
  unfold parse.query.Input.is_def_eq_under at h
  obtain ⟨⟨r0, self1⟩, hfl, h⟩ := bind_eq_ok h
  cases r0 with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
    cases u
    obtain ⟨⟨t, td⟩, ht, h⟩ := bind_eq_ok h
    have htt : t = self1.t := by
      unfold core.mem.take at ht
      obtain ⟨d, -, ht⟩ := bind_eq_ok ht
      exact (Prod.mk.inj (Result.ok_injective ht)).1.symm
    subst htt
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨ck, hck, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, c, cb⟩, hcall, h⟩ := bind_eq_ok h
    unfold parse.query.Input.is_def_eq_under.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolErrorDiagnostic.call_mut
      at hcall
    obtain ⟨sl, hsl, hc1⟩ := bind_eq_ok hcall
    obtain ⟨rc, hop, hc2⟩ := bind_eq_ok hc1
    obtain ⟨r2, c2⟩ := rc
    obtain ⟨bodies, hr2, hbv, hck2⟩ := open_zero hn hop
    subst hr2
    subst hck2
    have hslv : sl.val = [a, b] := by
      rw [← Result.ok_injective hsl]
      rfl
    obtain ⟨i3, hi3, hc3⟩ := bind_eq_ok hc2
    obtain ⟨i4, hi4, hc4⟩ := bind_eq_ok hc3
    have h3 := vec_index_usize_val hi3
    have h4 := vec_index_usize_val hi4
    rw [hbv, hslv] at h3 h4
    have ha3 : a = i3 := Option.some.inj h3
    have hb4 : b = i4 := Option.some.inj h4
    subst ha3
    subst hb4
    obtain ⟨⟨r3, c3⟩, hdef, hc5⟩ := bind_eq_ok hc4
    have hc := Result.ok_injective hc5
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    obtain ⟨⟨t1, st⟩, hip, h6⟩ := bind_eq_ok h
    obtain ⟨hr1, rfl⟩ := Prod.mk.inj (Result.ok_injective h6)
    unfold check.Checker.into_parts nbe.Engine.into_parts at hip
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hip)
    rw [hr1] at hdef
    exact ⟨self1, s, _, c3, hfl, hs, hck, hdef, rfl⟩

#print axioms is_def_eq_under_zero_frame

open Metalean Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Leap.Refinement.Levels in
/-- `Input::is_def_eq_under` answering `true` with no binders to open (`parse/query.rs:41-50`): after its
flush, over a flushed input satisfying the term-store and environment invariants, any two typed
readings of the operands are definitionally equal in every logical world agreeing with the flushed
input's static world on the operands' names. -/
theorem is_def_eq_under_zero_sound {g : GenContextC} {rows : U32 → Option env.Decl} {kn : nbe.Known}
    {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {a b : U32} {n : Usize} (hn : n.val = 0)
    (h : parse.query.Input.is_def_eq_under inp params a b n = Result.ok (.Ok true, inp')) :
    ∃ inp1, parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧ inp' = { inp1 with t := inp'.t } ∧
      (StoreOK inp1.t.u.levels inp1.t.scope → LevelArenaWF inp1.t.u.levels → InstOK inp1.t →
        EnvOK inp1.t inp1.env synthetic.Context.LIVE rows →
        nbe.Known.new inp1.env synthetic.Context.LIVE = Result.ok kn →
        (∀ m, (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn).authorized m →
          NatReservedOK (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn)) →
        GenKnownMatch (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn) g →
        ∀ (L : LogicalWorld),
          WorldAgreesC (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn) g
            (fun c => CTermNames (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn).node a c ∨
              CTermNames (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn).node b c) L →
          ∀ (a' b' Ta Tb : Expr L.ζ L.ps.length 0),
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) a a' →
            ExprProjTeleOK L.E L.B L.nodes a a' →
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) b b' →
            ExprProjTeleOK L.E L.B L.nodes b b' →
            (L.E[.nil] ⊢ a' : Ta) → (L.E[.nil] ⊢ b' : Tb) → L.E[.nil] ⊢ a' ≡ b' : Ta) := by
  obtain ⟨inp1, s, ck, ck', hfl, hs, hck, hdef, hout⟩ := is_def_eq_under_zero_frame hn h
  refine ⟨inp1, hfl, by rw [hout], ?_⟩
  intro hok hlw hinst hE hK hNat hkm L hL a' b' Ta Tb hdA hpA hdB hpB htA htB
  have hst := (store_default_inv (W := staticWorld inp1.t inp1.env synthetic.Context.LIVE kn)
    (env := inp1.env) hs).1
  obtain ⟨G', Δ, hinv, -, hWe, -, -, -, -, -, hloc, -⟩ :=
    checker_with_safety_ok (rows := rows) (by unfold check.Checker.new at hck; exact hck) hok hlw hinst hE hK
      (worldOf_static _ _ _) hNat hst
  rw [hWe] at hinv
  obtain ⟨G'', va, vb, hpost, -, hEvA, hEvB, hConv⟩ := checker_defeq_true _ hinv hdef
  have hnl : ∀ lid, G''.locals Δ.context lid = none := fun lid => by
    cases hgl : G''.locals Δ.context lid with
    | none => rfl
    | some l =>
      obtain ⟨_, hget, _⟩ := hpost.inv.extra.openLocals lid l hgl
      rw [hpost.sameLocalsVec, hloc] at hget
      cases hget
  have hL' : WorldAgreesC (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn) g
      (OpenPairNames (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn)
        { Δ with locals := G''.locals Δ.context } a b) L :=
    hL.of_sub fun c hc => by
      rcases hc with hctx | ha | hb
      · obtain ⟨lid, l, hl, _⟩ := hctx
        change G''.locals Δ.context lid = some l at hl
        rw [hnl] at hl
        cases hl
      · exact .inl ha
      · exact .inr hb
  have hEq := checker_defeq_sound hkm hEvA hEvB hConv L hL' 0 .nil VarMap.empty .nil (fun _ => none) Subst.id
    a' b' Ta Tb .nil (fun v => v.elim0) (fun _ h => absurd rfl h) (fun _ _ _ _ h => by cases h)
    FreeMapSound.empty (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ hi => absurd hi (Nat.not_lt_zero _))
    hdA hpA hdB hpB (by rwa [Expr.subst_id]) (by rwa [Expr.subst_id])
  rw [Expr.subst_id, Expr.subst_id] at hEq
  exact hEq.1

#print axioms is_def_eq_under_zero_sound

/-! ### Opening binders -/

/-- The binders `open` peels off a query operand (`parse/query.rs:54-84`): on the first operand
(`q = 0`) every λ or let opens a checker local over its type, and its value for a let, with the earlier
locals substituted for the bound variables; on the others it only steps under the binder. -/
inductive OpenSteps (q : Usize) :
    check.Checker → alloc.vec.Vec U32 → U32 → Nat → check.Checker → alloc.vec.Vec U32 → U32 → Prop
  | done {c ls e} : OpenSteps q c ls e 0 c ls e
  | lamFirst {c ls e ty b ty1 t1 x c1 ls1 k c' ls' body} :
      q = 0#usize →
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index c.en.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (.Lam ty b) →
      term.Terms.subst_many c.en.t ty (alloc.vec.Vec.deref ls) = Result.ok (ty1, t1) →
      check.Checker.local { c with en := { c.en with t := t1 } } ty1 none none = Result.ok (x, c1) →
      alloc.vec.Vec.push ls x = Result.ok ls1 →
      OpenSteps q c1 ls1 b k c' ls' body → OpenSteps q c ls e (k + 1) c' ls' body
  | letFirst {c ls e ty v b ty1 t1 v1 t2 x c1 ls1 k c' ls' body} :
      q = 0#usize →
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index c.en.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (.Let ty v b) →
      term.Terms.subst_many c.en.t ty (alloc.vec.Vec.deref ls) = Result.ok (ty1, t1) →
      term.Terms.subst_many t1 v (alloc.vec.Vec.deref ls) = Result.ok (v1, t2) →
      check.Checker.local { c with en := { c.en with t := t2 } } ty1 (some v1) none = Result.ok (x, c1) →
      alloc.vec.Vec.push ls x = Result.ok ls1 →
      OpenSteps q c1 ls1 b k c' ls' body → OpenSteps q c ls e (k + 1) c' ls' body
  | lamLater {c ls e ty b k c' ls' body} :
      q ≠ 0#usize →
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index c.en.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (.Lam ty b) →
      OpenSteps q c ls b k c' ls' body → OpenSteps q c ls e (k + 1) c' ls' body
  | letLater {c ls e ty v b k c' ls' body} :
      q ≠ 0#usize →
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index c.en.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (.Let ty v b) →
      OpenSteps q c ls b k c' ls' body → OpenSteps q c ls e (k + 1) c' ls' body

theorem usize_add_one_val {x y : Usize} (h : x + 1#usize = Result.ok y) : y.val = x.val + 1 := by
  have hs := UScalar.add_equiv x 1#usize
  rw [h] at hs
  simp only [Result.match.ok] at hs
  simpa using hs.2.1

/-- The binder loop of `open` (`parse/query.rs:60-80`) peels the binders from position `i` to `n`. -/
theorem open_loop0_loop0_ok (n q : Usize) :
    ∀ (c : check.Checker) (locals : alloc.vec.Vec U32) (e : U32) (i : Usize) out,
      parse.query.open_loop0_loop0 c n locals q e i = Result.ok out → i.val ≤ n.val →
        ∀ c' ls' body, out = Sum.inr (c', ls', body) → OpenSteps q c locals e (n.val - i.val) c' ls' body := by
  partial_induct parse.query.open_loop0_loop0
  intro loop ih c locals e i out h hle c' ls' body hout
  subst hout
  by_cases hlt : i < n
  · have hlt' : i.val < n.val := hlt
    simp only [hlt, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
    obtain ⟨n1, hn1, h1⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h1
    have hk : n.val - i.val = (n.val - (i.val + 1)) + 1 := by omega
    cases n1 with
    | Lam ty b =>
      by_cases hq : q = 0#usize
      · simp only [hq, ↓reduceIte] at hs1
        obtain ⟨⟨c1, ls1⟩, hin, h3⟩ := bind_eq_ok hs1
        cases Result.ok_injective h3
        obtain ⟨⟨ty1, t1⟩, hty, hin1⟩ := bind_eq_ok hin
        obtain ⟨⟨x, ck⟩, hloc, hin2⟩ := bind_eq_ok hin1
        obtain ⟨ls2, hpush, hin3⟩ := bind_eq_ok hin2
        cases Result.ok_injective hin3
        obtain ⟨i2, hi2, h6⟩ := bind_eq_ok h2
        rw [hk]
        refine .lamFirst hq hn1 hty hloc hpush ?_
        have := usize_add_one_val hi2
        have h' := ih _ _ _ _ _ h6 (by omega) _ _ _ rfl
        rwa [this] at h'
      · simp only [hq, ↓reduceIte] at hs1
        obtain ⟨_, hx, h3⟩ := bind_eq_ok hs1
        cases Result.ok_injective hx
        cases Result.ok_injective h3
        obtain ⟨i2, hi2, h6⟩ := bind_eq_ok h2
        rw [hk]
        refine .lamLater hq hn1 ?_
        have := usize_add_one_val hi2
        have h' := ih _ _ _ _ _ h6 (by omega) _ _ _ rfl
        rwa [this] at h'
    | Let ty v b =>
      by_cases hq : q = 0#usize
      · simp only [hq, ↓reduceIte] at hs1
        obtain ⟨⟨c1, ls1⟩, hin, h3⟩ := bind_eq_ok hs1
        cases Result.ok_injective h3
        obtain ⟨⟨ty1, t1⟩, hty, hin1⟩ := bind_eq_ok hin
        obtain ⟨⟨v1, t2⟩, hv1, hin2⟩ := bind_eq_ok hin1
        obtain ⟨⟨x, ck⟩, hloc, hin3⟩ := bind_eq_ok hin2
        obtain ⟨ls2, hpush, hin4⟩ := bind_eq_ok hin3
        cases Result.ok_injective hin4
        obtain ⟨i2, hi2, h6⟩ := bind_eq_ok h2
        rw [hk]
        refine .letFirst hq hn1 hty hv1 hloc hpush ?_
        have := usize_add_one_val hi2
        have h' := ih _ _ _ _ _ h6 (by omega) _ _ _ rfl
        rwa [this] at h'
      · simp only [hq, ↓reduceIte] at hs1
        obtain ⟨_, hx, h3⟩ := bind_eq_ok hs1
        cases Result.ok_injective hx
        cases Result.ok_injective h3
        obtain ⟨i2, hi2, h6⟩ := bind_eq_ok h2
        rw [hk]
        refine .letLater hq hn1 ?_
        have := usize_add_one_val hi2
        have h' := ih _ _ _ _ _ h6 (by omega) _ _ _ rfl
        rwa [this] at h'
    | _ =>
      iterate 6 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1
      cases Result.ok_injective h2
  · simp only [hlt, ↓reduceIte] at h
    cases Result.ok_injective h
    have : n.val - i.val = 0 := by have : ¬ i.val < n.val := hlt; omega
    rw [this]
    exact .done

#print axioms open_loop0_loop0_ok

/-- `open` over the operands from the `q`-th on (`parse/query.rs:54-84`): each operand's binders are
peeled, its body has the opened locals substituted for its bound variables and is collected. -/
inductive OpenRun (n : Usize) :
    check.Checker → alloc.vec.Vec U32 → alloc.vec.Vec U32 → List U32 → Usize →
      check.Checker → alloc.vec.Vec U32 → alloc.vec.Vec U32 → Prop
  | nil {c ls bs q} : OpenRun n c ls bs List.nil q c ls bs
  | cons {c ls bs e es q q' c1 ls1 body r t1 bs1 c' ls' bs'} :
      OpenSteps q c ls e n.val c1 ls1 body →
      term.Terms.subst_many c1.en.t body (alloc.vec.Vec.deref ls1) = Result.ok (r, t1) →
      alloc.vec.Vec.push bs r = Result.ok bs1 →
      q'.val = q.val + 1 →
      OpenRun n { c1 with en := { c1.en with t := t1 } } ls1 bs1 es q' c' ls' bs' →
      OpenRun n c ls bs (e :: es) q c' ls' bs'

theorem open_loop0_ok (n : Usize) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (c : check.Checker)
      (locals bodies : alloc.vec.Vec U32) out,
      parse.query.open_loop0 iter c n locals bodies = Result.ok out →
        ∀ ls' bs' c', out = (.Ok (ls', bs'), c') →
          OpenRun n c locals bodies (iter.iter.slice.val.drop iter.iter.i) iter.count c' ls' bs' := by
  partial_induct parse.query.open_loop0
  intro loop ih iter c locals bodies out h ls' bs' c' hout
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  rcases enumerate_next_cases' hnext with ⟨hge, rfl⟩ | ⟨hlt, rfl, hsl, hi, hc⟩
  · obtain ⟨h1a, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
    cases h1a
    rw [List.drop_eq_nil_of_le hge]
    exact .nil
  · obtain ⟨sm, hs, h2⟩ := bind_eq_ok h1
    cases sm with
    | inl p =>
      obtain ⟨e1, c1⟩ := p
      cases (Prod.mk.inj (Result.ok_injective h2)).1
    | inr p =>
      obtain ⟨c1, ls1, body⟩ := p
      have hsteps := open_loop0_loop0_ok n _ _ _ _ _ _ hs (Nat.zero_le _) _ _ _ rfl
      obtain ⟨⟨r, t1⟩, hsub, h3⟩ := bind_eq_ok h2
      obtain ⟨bs1, hpush, h4⟩ := bind_eq_ok h3
      have hrun := ih _ _ _ _ _ h4 _ _ _ rfl
      rw [List.drop_eq_getElem_cons hlt]
      rw [hsl, hi] at hrun
      exact .cons (by simpa using hsteps) hsub hpush hc hrun

/-- `open` (`parse/query.rs:54-84`) peels each operand in turn, opening locals on the first. -/
theorem open_ok {ck ck' : check.Checker} {es : Slice U32} {n : Usize} {ls bs : alloc.vec.Vec U32}
    (h : parse.query.open ck es n = Result.ok (.Ok (ls, bs), ck')) :
    OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) es.val 0#usize ck' ls bs := by
  unfold parse.query.open at h
  obtain ⟨it, hit, h1⟩ := bind_eq_ok h
  obtain ⟨en, hen, h2⟩ := bind_eq_ok h1
  unfold core.slice.Slice.iter at hit
  cases Result.ok_injective hit
  unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at hen
  cases Result.ok_injective hen
  simpa using open_loop0_ok n _ _ _ _ _ h2 _ _ _ rfl

#print axioms open_ok

theorem rtd_lam_of_cell {nodes : Nat → Option expr_ast.Node} {e t b : U32} {te : RawTerm}
    (hc : nodes e.val = some (.Lam t b)) (h : RawTermDenotes nodes e te) :
    ∃ rt rb, te = .lam rt rb ∧ RawTermDenotes nodes t rt ∧ RawTermDenotes nodes b rb := by
  cases h <;> simp_all

theorem rtd_let_of_cell {nodes : Nat → Option expr_ast.Node} {e t v b : U32} {te : RawTerm}
    (hc : nodes e.val = some (.Let t v b)) (h : RawTermDenotes nodes e te) :
    ∃ rt rv rb, te = .letE rt rv rb ∧ RawTermDenotes nodes t rt ∧ RawTermDenotes nodes v rv ∧
      RawTermDenotes nodes b rb := by
  cases h <;> simp_all

open Layered.Nbe Layered.Nbe.Physical in
/-- `open`'s binder steps keep the checker invariants, leave the gadgets alone and give the body and the
opened locals raw readings in the final term store. -/
theorem openSteps_post (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx} {q : Usize}
    {c c' : check.Checker} {ls ls' : alloc.vec.Vec U32} {e body : U32} {k : Nat}
    (hs : OpenSteps q c ls e k c' ls' body) :
    ∀ {te : RawTerm} {fs : List RawTerm},
      Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → c.en.«meta».val = [] →
      RawTermDenotes (arenaCell c.en.t.scope.nodes) e te →
      List.Forall₂ (RawTermDenotes (arenaCell c.en.t.scope.nodes)) ls.val fs →
      (ls.val ≠ [] → c.en.locals.val ≠ []) →
      QuotePost rows G Δ c.en c'.en G ∧ c'.en.«meta».val = [] ∧ c'.gadgets = c.gadgets ∧
        (ls'.val ≠ [] → c'.en.locals.val ≠ []) ∧
        ∃ tb fs', RawTermDenotes (arenaCell c'.en.t.scope.nodes) body tb ∧
          List.Forall₂ (RawTermDenotes (arenaCell c'.en.t.scope.nodes)) ls'.val fs' := by
  induction hs with
  | done =>
    intro te fs hinv ho hmeta he hfs hne
    exact ⟨QuotePost.refl hinv ho, hmeta, rfl, hne, te, fs, he, hfs⟩
  | @lamFirst c ls e ty b ty1 t1 x c1 ls1 k c' ls' body _ hidx hty hloc hpush _ ih =>
    intro te fs hinv ho hmeta he hfs hne
    have hcell := arena_index_cell ho.store.terms.nodesWF hidx
    rw [cast_usize_val] at hcell
    obtain ⟨_, _, rfl, hrt, hrb⟩ := rtd_lam_of_cell hcell he
    obtain ⟨hp1, hr1⟩ := subst_many_post hF (rows := rows) (values := alloc.vec.Vec.deref ls) hinv ho hmeta
      (by simpa [alloc.vec.Vec.deref] using hne) hrt (by simpa [alloc.vec.Vec.deref] using hfs) hty
    obtain ⟨x', -, hl1, hxc, hg1, hp2, hm2⟩ := checker_local_post hF (ck := { c with en := { c.en with t := t1 } }) hp1.inv hp1.outer hmeta hloc
    have hls1 := vec_push_val hpush
    have hx2 := hp1.xN.trans hp2.xN
    obtain ⟨hp3, hm3, hg3, hne3, tb, fs', htb, hfs'⟩ := ih hp2.inv hp2.outer hm2
      (RawTermDenotes.mono hx2 hrb)
      (fs := fs ++ [.free x']) (by
        rw [hls1]
        exact List.rel_append (hfs.imp (fun _ _ h => RawTermDenotes.mono hx2 h)) (.cons (.free hxc) .nil))
      (fun _ => by rw [hl1]; simp)
    exact ⟨(hp1.trans hp2).trans hp3, hm3, hg3.trans hg1, hne3, tb, fs', htb, hfs'⟩
  | @letFirst c ls e ty v b ty1 t1 v1 t2 x c1 ls1 k c' ls' body _ hidx hty hv1 hloc hpush _ ih =>
    intro te fs hinv ho hmeta he hfs hne
    have hcell := arena_index_cell ho.store.terms.nodesWF hidx
    rw [cast_usize_val] at hcell
    obtain ⟨_, _, _, rfl, hrt, hrv, hrb⟩ := rtd_let_of_cell hcell he
    obtain ⟨hp1, hr1⟩ := subst_many_post hF (rows := rows) (values := alloc.vec.Vec.deref ls) hinv ho hmeta
      (by simpa [alloc.vec.Vec.deref] using hne) hrt (by simpa [alloc.vec.Vec.deref] using hfs) hty
    obtain ⟨hp1v, hr1v⟩ := subst_many_post hF (rows := rows) (en := { c.en with t := t1 }) (values := alloc.vec.Vec.deref ls)
      hp1.inv hp1.outer hmeta (by simpa [alloc.vec.Vec.deref] using hne) (RawTermDenotes.mono hp1.xN hrv)
      (by simpa [alloc.vec.Vec.deref] using hfs.imp (fun _ _ h => RawTermDenotes.mono hp1.xN h)) hv1
    obtain ⟨x', -, hl1, hxc, hg1, hp2, hm2⟩ := checker_local_post hF (ck := { c with en := { c.en with t := t2 } }) hp1v.inv hp1v.outer hmeta hloc
    have hls1 := vec_push_val hpush
    have hx2 := (hp1.xN.trans hp1v.xN).trans hp2.xN
    obtain ⟨hp3, hm3, hg3, hne3, tb, fs', htb, hfs'⟩ := ih hp2.inv hp2.outer hm2
      (RawTermDenotes.mono hx2 hrb)
      (fs := fs ++ [.free x']) (by
        rw [hls1]
        exact List.rel_append (hfs.imp (fun _ _ h => RawTermDenotes.mono hx2 h)) (.cons (.free hxc) .nil))
      (fun _ => by rw [hl1]; simp)
    exact ⟨((hp1.trans hp1v).trans hp2).trans hp3, hm3, hg3.trans hg1, hne3, tb, fs', htb, hfs'⟩
  | @lamLater c ls e ty b k c' ls' body _ hidx _ ih =>
    intro te fs hinv ho hmeta he hfs hne
    have hcell := arena_index_cell ho.store.terms.nodesWF hidx
    rw [cast_usize_val] at hcell
    obtain ⟨_, _, rfl, hrt, hrb⟩ := rtd_lam_of_cell hcell he
    exact ih hinv ho hmeta hrb hfs hne
  | @letLater c ls e ty v b k c' ls' body _ hidx _ ih =>
    intro te fs hinv ho hmeta he hfs hne
    have hcell := arena_index_cell ho.store.terms.nodesWF hidx
    rw [cast_usize_val] at hcell
    obtain ⟨_, _, _, rfl, hrt, hrv, hrb⟩ := rtd_let_of_cell hcell he
    exact ih hinv ho hmeta hrb hfs hne

#print axioms openSteps_post

open Layered.Nbe Layered.Nbe.Physical in
/-- `open` over the operands keeps the checker invariants and gives every collected body and every
opened local a raw reading in the final term store. -/
theorem openRun_post (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {n q : Usize} {c c' : check.Checker} {ls bs ls' bs' : alloc.vec.Vec U32} {es : List U32}
    (hr : OpenRun n c ls bs es q c' ls' bs') :
    ∀ {tes fs gs : List RawTerm},
      Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → c.en.«meta».val = [] →
      List.Forall₂ (RawTermDenotes (arenaCell c.en.t.scope.nodes)) es tes →
      List.Forall₂ (RawTermDenotes (arenaCell c.en.t.scope.nodes)) ls.val fs →
      List.Forall₂ (RawTermDenotes (arenaCell c.en.t.scope.nodes)) bs.val gs →
      (ls.val ≠ [] → c.en.locals.val ≠ []) →
      QuotePost rows G Δ c.en c'.en G ∧ c'.en.«meta».val = [] ∧ c'.gadgets = c.gadgets ∧
        ∃ fs' gs', List.Forall₂ (RawTermDenotes (arenaCell c'.en.t.scope.nodes)) ls'.val fs' ∧
          List.Forall₂ (RawTermDenotes (arenaCell c'.en.t.scope.nodes)) bs'.val gs' := by
  induction hr with
  | nil =>
    intro tes fs gs hinv ho hmeta _ hfs hgs _
    exact ⟨QuotePost.refl hinv ho, hmeta, rfl, fs, gs, hfs, hgs⟩
  | @cons c ls bs e es q q' c1 ls1 body r t1 bs1 c' ls' bs' hs hsub hpush _ _ ih =>
    intro tes fs gs hinv ho hmeta hes hfs hgs hne
    cases hes with
    | cons he hes =>
      obtain ⟨hp1, hm1, hg1, hne1, tb, fs1, htb, hfs1⟩ := openSteps_post hF hs hinv ho hmeta he hfs hne
      obtain ⟨hp2, hr2⟩ := subst_many_post hF (rows := rows) (values := alloc.vec.Vec.deref ls1) hp1.inv
        hp1.outer hm1 (by simpa [alloc.vec.Vec.deref] using hne1) htb
        (by simpa [alloc.vec.Vec.deref] using hfs1) hsub
      have hx := hp1.xN.trans hp2.xN
      have hbs1 := vec_push_val hpush
      obtain ⟨hp3, hm3, hg3, fs', gs', hfs', hgs'⟩ := ih (tes := _) (fs := fs1) (gs := gs ++ [_]) hp2.inv
        hp2.outer hm1 (hes.imp (fun _ _ h => RawTermDenotes.mono hx h))
        (hfs1.imp (fun _ _ h => RawTermDenotes.mono hp2.xN h))
        (by
          rw [hbs1]
          exact List.rel_append (hgs.imp (fun _ _ h => RawTermDenotes.mono hx h)) (.cons hr2 .nil))
        hne1
      exact ⟨(hp1.trans hp2).trans hp3, hm3, hg3.trans hg1, fs', gs', hfs', hgs'⟩

#print axioms openRun_post

/-- One binder opened by `open`'s first operand: the local's recorded type, and value for a let, is
the binder's type, and value, with the arguments `args` substituted for its bound variables. -/
def OpenedBinder (nodes : Nat → Option expr_ast.Node) (args : List RawTerm) :
    (U32 ⊕ (U32 × U32)) → (U32 × Option U32) → Prop
  | .inl t, z => z.2 = none ∧ ∃ rt, RawTermDenotes nodes t rt ∧ RawTermDenotes nodes z.1 (rt.substBlock args 0)
  | .inr (t, v), z => ∃ rt rv v1, z.2 = some v1 ∧ RawTermDenotes nodes t rt ∧
      RawTermDenotes nodes z.1 (rt.substBlock args 0) ∧ RawTermDenotes nodes v rv ∧
      RawTermDenotes nodes v1 (rv.substBlock args 0)

/-- The binders opened by `open`'s first operand, outermost first: each opens the local slot `p` with
free identity `p`, substituting the free variables opened so far. -/
def OpenedBinders (nodes : Nat → Option expr_ast.Node) :
    List RawTerm → Nat → List (U32 ⊕ (U32 × U32)) → List U32 → List (U32 × Option U32) → Prop
  | _, _, [], [], [] => True
  | args, p, b :: bs, i :: ids, z :: zs =>
    i.val = p ∧ OpenedBinder nodes args b z ∧ OpenedBinders nodes (args ++ [.free i]) (p + 1) bs ids zs
  | _, _, _, _, _ => False

theorem OpenedBinders.mono {a a' : verified_arena.Arena expr_ast.Node} (hx : ArenaExtends a a') :
    ∀ {args : List RawTerm} {p : Nat} {bs : List (U32 ⊕ (U32 × U32))} {ids : List U32}
      {zs : List (U32 × Option U32)},
      OpenedBinders (arenaCell a) args p bs ids zs → OpenedBinders (arenaCell a') args p bs ids zs
  | _, _, [], [], [], _ => trivial
  | _, _, .inl _ :: _, _ :: _, _ :: _, ⟨hi, ⟨hz, rt, h1, h2⟩, hr⟩ =>
    ⟨hi, ⟨hz, rt, h1.mono hx, h2.mono hx⟩, OpenedBinders.mono hx hr⟩
  | _, _, .inr _ :: _, _ :: _, _ :: _, ⟨hi, ⟨rt, rv, v1, hz, h1, h2, h3, h4⟩, hr⟩ =>
    ⟨hi, ⟨rt, rv, v1, hz, h1.mono hx, h2.mono hx, h3.mono hx, h4.mono hx⟩, OpenedBinders.mono hx hr⟩

theorem peelWrittenBinders_mono {a a' : verified_arena.Arena expr_ast.Node} (hx : ArenaExtends a a') :
    ∀ (k : Nat) (e : U32) {r}, peelWrittenBinders (arenaCell a) k e = some r →
      peelWrittenBinders (arenaCell a') k e = some r
  | 0, _, _, h => h
  | k + 1, e, r, h => by
    unfold peelWrittenBinders at h ⊢
    cases hc : arenaCell a e.val with
    | none => rw [hc] at h; cases h
    | some nd =>
      rw [hc] at h
      rw [hx _ _ hc]
      cases nd <;> try cases h
      all_goals
        obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
        simp [peelWrittenBinders_mono hx k _ hq]

theorem peelWrittenBinders_lam {nodes : Nat → Option expr_ast.Node} {e t b body : U32} {k : Nat}
    {bs : List (U32 ⊕ (U32 × U32))} (hc : nodes e.val = some (.Lam t b))
    (h : peelWrittenBinders nodes k b = some (bs, body)) :
    peelWrittenBinders nodes (k + 1) e = some (.inl t :: bs, body) := by
  simp [peelWrittenBinders, hc, h]

theorem peelWrittenBinders_let {nodes : Nat → Option expr_ast.Node} {e t v b body : U32} {k : Nat}
    {bs : List (U32 ⊕ (U32 × U32))} (hc : nodes e.val = some (.Let t v b))
    (h : peelWrittenBinders nodes k b = some (bs, body)) :
    peelWrittenBinders nodes (k + 1) e = some (.inr (t, v) :: bs, body) := by
  simp [peelWrittenBinders, hc, h]

/-- On a later operand `open` only steps under the binders. -/
theorem openSteps_later {q : Usize} {c c' : check.Checker} {ls ls' : alloc.vec.Vec U32} {e body : U32}
    {k : Nat} (hs : OpenSteps q c ls e k c' ls' body) (hq : q ≠ 0#usize)
    (hwf : InMemoryArenaWF c.en.t.scope.nodes) :
    c' = c ∧ ls' = ls ∧ ∃ bs, peelWrittenBinders (arenaCell c.en.t.scope.nodes) k e = some (bs, body) := by
  induction hs with
  | done => exact ⟨rfl, rfl, [], rfl⟩
  | lamFirst h0 => exact absurd h0 hq
  | letFirst h0 => exact absurd h0 hq
  | lamLater _ hidx _ ih =>
    obtain ⟨rfl, rfl, bs, hp⟩ := ih hwf
    have hcell := arena_index_cell hwf hidx
    rw [cast_usize_val] at hcell
    exact ⟨rfl, rfl, _, peelWrittenBinders_lam hcell hp⟩
  | letLater _ hidx _ ih =>
    obtain ⟨rfl, rfl, bs, hp⟩ := ih hwf
    have hcell := arena_index_cell hwf hidx
    rw [cast_usize_val] at hcell
    exact ⟨rfl, rfl, _, peelWrittenBinders_let hcell hp⟩

#print axioms openSteps_later

open Layered.Nbe Layered.Nbe.Physical in
/-- On the first operand `open` peels the written binders and opens one local per binder, in order,
over the binder's type, and value, with the locals opened so far substituted. -/
theorem openSteps_first (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {q : Usize} {c c' : check.Checker} {ls ls' : alloc.vec.Vec U32} {e body : U32} {k : Nat}
    (hs : OpenSteps q c ls e k c' ls' body) :
    ∀ {te : RawTerm} {fs : List RawTerm},
      Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → c.en.«meta».val = [] →
      RawTermDenotes (arenaCell c.en.t.scope.nodes) e te →
      List.Forall₂ (RawTermDenotes (arenaCell c.en.t.scope.nodes)) ls.val fs →
      (ls.val ≠ [] → c.en.locals.val ≠ []) → q = 0#usize →
      ∃ bs xs ids zs, peelWrittenBinders (arenaCell c'.en.t.scope.nodes) k e = some (bs, body) ∧
        ls'.val = ls.val ++ xs ∧ c'.en.locals.val = c.en.locals.val ++ zs ∧
        List.Forall₂ (fun (x i : U32) => arenaCell c'.en.t.scope.nodes x.val = some (.Free i)) xs ids ∧
        OpenedBinders (arenaCell c'.en.t.scope.nodes) fs c.en.locals.val.length bs ids zs := by
  induction hs with
  | done =>
    intro te fs _ _ _ _ _ _ _
    exact ⟨[], [], [], [], rfl, by simp, by simp, .nil, trivial⟩
  | @lamFirst c ls e ty b ty1 t1 x c1 ls1 k c' ls' body h0 hidx hty hloc hpush htail ih =>
    intro te fs hinv ho hmeta he hfs hne _
    have hcell := arena_index_cell ho.store.terms.nodesWF hidx
    rw [cast_usize_val] at hcell
    obtain ⟨rt, rb, rfl, hrt, hrb⟩ := rtd_lam_of_cell hcell he
    obtain ⟨hp1, hr1⟩ := subst_many_post hF (rows := rows) (values := alloc.vec.Vec.deref ls) hinv ho hmeta
      (by simpa [alloc.vec.Vec.deref] using hne) hrt (by simpa [alloc.vec.Vec.deref] using hfs) hty
    obtain ⟨x', hxv, hl1, hxc, -, hp2, hm2⟩ :=
      checker_local_post hF (ck := { c with en := { c.en with t := t1 } }) hp1.inv hp1.outer hmeta hloc
    have hls1 := vec_push_val hpush
    have hx2 := hp1.xN.trans hp2.xN
    have hfs1 : List.Forall₂ (RawTermDenotes (arenaCell c1.en.t.scope.nodes)) ls1.val (fs ++ [.free x']) := by
      rw [hls1]
      exact List.rel_append (hfs.imp (fun _ _ h => RawTermDenotes.mono hx2 h)) (.cons (.free hxc) .nil)
    have hne1 : ls1.val ≠ [] → c1.en.locals.val ≠ [] := fun _ => by rw [hl1]; simp
    obtain ⟨hp3, -, -, -, -⟩ := openSteps_post hF htail hp2.inv hp2.outer hm2 (hrb.mono hx2) hfs1 hne1
    obtain ⟨bs, xs, ids, zs, hpeel, hls', hlocs, hxs, hob⟩ :=
      ih hp2.inv hp2.outer hm2 (hrb.mono hx2) hfs1 hne1 h0
    have hx3 := hp3.xN
    refine ⟨.inl ty :: bs, x :: xs, x' :: ids, (ty1, none) :: zs,
      peelWrittenBinders_lam (hx2.trans hx3 _ _ hcell) hpeel, ?_, ?_, .cons (hx3 _ _ hxc) hxs, ?_⟩
    · rw [hls', hls1]; simp
    · rw [hlocs, hl1]; simp
    · have hlen : c1.en.locals.val.length = c.en.locals.val.length + 1 := by rw [hl1]; simp
      rw [hlen] at hob
      exact ⟨hxv, ⟨rfl, rt, (hrt.mono (hx2.trans hx3)), hr1.mono (hp2.xN.trans hx3)⟩, hob⟩
  | @letFirst c ls e ty v b ty1 t1 v1 t2 x c1 ls1 k c' ls' body h0 hidx hty hv1 hloc hpush htail ih =>
    intro te fs hinv ho hmeta he hfs hne _
    have hcell := arena_index_cell ho.store.terms.nodesWF hidx
    rw [cast_usize_val] at hcell
    obtain ⟨rt, rv, rb, rfl, hrt, hrv, hrb⟩ := rtd_let_of_cell hcell he
    obtain ⟨hp1, hr1⟩ := subst_many_post hF (rows := rows) (values := alloc.vec.Vec.deref ls) hinv ho hmeta
      (by simpa [alloc.vec.Vec.deref] using hne) hrt (by simpa [alloc.vec.Vec.deref] using hfs) hty
    obtain ⟨hp1v, hr1v⟩ := subst_many_post hF (rows := rows) (en := { c.en with t := t1 })
      (values := alloc.vec.Vec.deref ls) hp1.inv hp1.outer hmeta (by simpa [alloc.vec.Vec.deref] using hne)
      (RawTermDenotes.mono hp1.xN hrv)
      (by simpa [alloc.vec.Vec.deref] using hfs.imp (fun _ _ h => RawTermDenotes.mono hp1.xN h)) hv1
    obtain ⟨x', hxv, hl1, hxc, -, hp2, hm2⟩ :=
      checker_local_post hF (ck := { c with en := { c.en with t := t2 } }) hp1v.inv hp1v.outer hmeta hloc
    have hls1 := vec_push_val hpush
    have hx2 := (hp1.xN.trans hp1v.xN).trans hp2.xN
    have hfs1 : List.Forall₂ (RawTermDenotes (arenaCell c1.en.t.scope.nodes)) ls1.val (fs ++ [.free x']) := by
      rw [hls1]
      exact List.rel_append (hfs.imp (fun _ _ h => RawTermDenotes.mono hx2 h)) (.cons (.free hxc) .nil)
    have hne1 : ls1.val ≠ [] → c1.en.locals.val ≠ [] := fun _ => by rw [hl1]; simp
    obtain ⟨hp3, -, -, -, -⟩ := openSteps_post hF htail hp2.inv hp2.outer hm2 (hrb.mono hx2) hfs1 hne1
    obtain ⟨bs, xs, ids, zs, hpeel, hls', hlocs, hxs, hob⟩ :=
      ih hp2.inv hp2.outer hm2 (hrb.mono hx2) hfs1 hne1 h0
    have hx3 := hp3.xN
    refine ⟨.inr (ty, v) :: bs, x :: xs, x' :: ids, (ty1, some v1) :: zs,
      peelWrittenBinders_let (hx2.trans hx3 _ _ hcell) hpeel, ?_, ?_, .cons (hx3 _ _ hxc) hxs, ?_⟩
    · rw [hls', hls1]; simp
    · rw [hlocs, hl1]; simp
    · have hlen : c1.en.locals.val.length = c.en.locals.val.length + 1 := by rw [hl1]; simp
      rw [hlen] at hob
      exact ⟨hxv, ⟨rt, rv, v1, rfl, hrt.mono (hx2.trans hx3),
        hr1.mono ((hp1v.xN.trans hp2.xN).trans hx3), hrv.mono (hx2.trans hx3),
        hr1v.mono (hp2.xN.trans hx3)⟩, hob⟩
  | lamLater h0 => intro _ _ _ _ _ _ _ _ hq; exact absurd hq h0
  | letLater h0 => intro _ _ _ _ _ _ _ _ hq; exact absurd hq h0

#print axioms openSteps_first

theorem openRun_bodies {n q : Usize} {c c' : check.Checker} {ls bs ls' bs' : alloc.vec.Vec U32}
    {es : List U32} (hr : OpenRun n c ls bs es q c' ls' bs') :
    ∃ rs, bs'.val = bs.val ++ rs ∧ rs.length = es.length := by
  induction hr with
  | nil => exact ⟨[], by simp, rfl⟩
  | @cons c ls bs e es q q' c1 ls1 body r t1 bs1 c' ls' bs' _ _ hpush _ _ ih =>
    obtain ⟨rs, hrs, hl⟩ := ih
    rw [vec_push_val hpush] at hrs
    exact ⟨r :: rs, by simp [hrs], by simp [hl]⟩

/-- `Input::is_def_eq_under` answering `true` (`parse/query.rs:41-50`): after a successful flush, a fresh
checker opens the operands' first `n` binders and `Checker::defeq` answers `true` on the opened bodies. -/
theorem is_def_eq_under_frame {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {a b : U32}
    {n : Usize} (h : parse.query.Input.is_def_eq_under inp params a b n = Result.ok (.Ok true, inp')) :
    ∃ inp1 s ck ck1 ls bs ra rb ck', parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧
      nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s ∧
      check.Checker.new inp1.t inp1.env synthetic.Context.LIVE s params = Result.ok ck ∧
      OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (a :: b :: List.nil) 0#usize ck1 ls bs ∧
      bs.val = [ra, rb] ∧
      check.Checker.defeq ck1 ra rb = Result.ok (.Ok true, ck') ∧
      inp' = { inp1 with t := ck'.en.t } := by
  unfold parse.query.Input.is_def_eq_under at h
  obtain ⟨⟨r0, self1⟩, hfl, h⟩ := bind_eq_ok h
  cases r0 with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
    cases u
    obtain ⟨⟨t, td⟩, ht, h⟩ := bind_eq_ok h
    have htt : t = self1.t := by
      unfold core.mem.take at ht
      obtain ⟨d, -, ht⟩ := bind_eq_ok ht
      exact (Prod.mk.inj (Result.ok_injective ht)).1.symm
    subst htt
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨ck, hck, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, c, cb⟩, hcall, h⟩ := bind_eq_ok h
    unfold parse.query.Input.is_def_eq_under.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolErrorDiagnostic.call_mut
      at hcall
    obtain ⟨sl, hsl, hc1⟩ := bind_eq_ok hcall
    obtain ⟨rc, hop, hc2⟩ := bind_eq_ok hc1
    obtain ⟨r2, c2⟩ := rc
    cases r2 with
    | Err e =>
      simp only at hc2
      cases Result.ok_injective hc2
      obtain ⟨⟨t1, st⟩, hip, h6⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h6)).1
    | Ok p =>
      obtain ⟨ls, bs⟩ := p
      have hrun := open_ok hop
      have hslv : sl.val = a :: b :: List.nil := by
        rw [← Result.ok_injective hsl]
        rfl
      rw [hslv] at hrun
      obtain ⟨rs, hrs, hlen⟩ := openRun_bodies hrun
      simp only [alloc.vec.Vec.new] at hrs
      obtain ⟨i3, hi3, hc3⟩ := bind_eq_ok hc2
      obtain ⟨i4, hi4, hc4⟩ := bind_eq_ok hc3
      have h3 := vec_index_usize_val hi3
      have h4 := vec_index_usize_val hi4
      match rs, hlen with
      | [ra, rb], _ =>
        rw [hrs] at h3 h4
        obtain rfl : ra = i3 := by simpa using h3
        obtain rfl : rb = i4 := by simpa using h4
        obtain ⟨⟨r3, c3⟩, hdef, hc5⟩ := bind_eq_ok hc4
        have hc := Result.ok_injective hc5
        simp only [Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        obtain ⟨⟨t1, st⟩, hip, h6⟩ := bind_eq_ok h
        obtain ⟨hr1, rfl⟩ := Prod.mk.inj (Result.ok_injective h6)
        unfold check.Checker.into_parts nbe.Engine.into_parts at hip
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hip)
        rw [hr1] at hdef
        exact ⟨self1, s, _, c2, ls, bs, ra, rb, _, hfl, hs, hck, hrun, hrs, hdef, rfl⟩

#print axioms is_def_eq_under_frame

/-! ### Reading opened bodies -/

section
open Metalean Metalean.Checker.Value CategoryTheory Layered.Nbe Layered.Nbe.Sound

/-- A term read under a telescope of `n` binders has no loose bound variable at or above `n`. -/
theorem exprDenotes_maxBound {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {n m : Nat} {Ξ : LocalTele ζ ps.length n m}
    {φ : U32 → Option (Var n)} {e : U32} {e' : Expr ζ ps.length n}
    (h : ExprDenotes E K B nodes levels ps hnodup Ξ φ e e') :
    ∀ {rb : RawTerm}, RawTermDenotes nodes e rb → rb.maxBound ≤ n := by
  induction h with
  | @bound n m Ξ φ e idx hlt hc =>
    intro rb hrb
    cases hrb with
    | bound hc' => rw [hc] at hc'; cases hc'; simp only [RawTerm.maxBound]; omega
    | _ => simp_all
  | free hc =>
    intro rb hrb
    cases hrb with
    | free _ => simp [RawTerm.maxBound]
    | _ => simp_all
  | sort hc =>
    intro rb hrb
    cases hrb with
    | sort _ => simp [RawTerm.maxBound]
    | _ => simp_all
  | const hc =>
    intro rb hrb
    cases hrb with
    | const _ => simp [RawTerm.maxBound]
    | _ => simp_all
  | @app n m Ξ φ e f a f' a' hc _ _ ihf iha =>
    intro rb hrb
    cases hrb with
    | app hc' hrf hra =>
      rw [hc] at hc'; cases hc'
      have h1 := ihf hrf
      have h2 := iha hra
      simp only [RawTerm.maxBound]; omega
    | _ => simp_all
  | @lam n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro rb hrb
    cases hrb with
    | lam hc' hrt hrb' =>
      rw [hc] at hc'; cases hc'
      have h1 := iht hrt
      have h2 := ihb hrb'
      simp only [RawTerm.maxBound]; omega
    | _ => simp_all
  | @pi n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro rb hrb
    cases hrb with
    | pi hc' hrt hrb' =>
      rw [hc] at hc'; cases hc'
      have h1 := iht hrt
      have h2 := ihb hrb'
      simp only [RawTerm.maxBound]; omega
    | _ => simp_all
  | @letE n m Ξ φ e t v b t' v' b' hc _ _ _ iht ihv ihb =>
    intro rb hrb
    cases hrb with
    | letE hc' hrt hrv hrb' =>
      rw [hc] at hc'; cases hc'
      have h1 := iht hrt
      have h2 := ihv hrv
      have h3 := ihb hrb'
      simp only [RawTerm.maxBound]; omega
    | _ => simp_all
  | natLit hc =>
    intro rb hrb
    cases hrb with
    | natLit _ => simp [RawTerm.maxBound]
    | _ => simp_all
  | strLit hc =>
    intro rb hrb
    cases hrb with
    | strLit _ => simp [RawTerm.maxBound]
    | _ => simp_all
  | @proj ι η n m Ξ φ e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx dec
      hc hres hco hdec huniq hlt hfi _ hsty hok hgp ihs =>
    intro rb hrb
    cases hrb with
    | proj hc' hrs =>
      rw [hc] at hc'; cases hc'
      simpa only [RawTerm.maxBound] using ihs hrs
    | _ => simp_all

theorem OpenedBinders.length {nodes : Nat → Option expr_ast.Node} :
    ∀ {args : List RawTerm} {p : Nat} {bs : List (U32 ⊕ (U32 × U32))} {ids : List U32}
      {zs : List (U32 × Option U32)},
      OpenedBinders nodes args p bs ids zs → ids.length = bs.length ∧ zs.length = bs.length
  | _, _, [], [], [], _ => ⟨rfl, rfl⟩
  | _, _, _ :: _, _ :: _, _ :: _, ⟨_, _, h⟩ => by
    obtain ⟨h1, h2⟩ := OpenedBinders.length h
    exact ⟨by simp [h1], by simp [h2]⟩

theorem OpenedBinders.ids_ge {nodes : Nat → Option expr_ast.Node} :
    ∀ {args : List RawTerm} {p : Nat} {bs : List (U32 ⊕ (U32 × U32))} {ids : List U32}
      {zs : List (U32 × Option U32)},
      OpenedBinders nodes args p bs ids zs → (∀ x ∈ ids, p ≤ x.val) ∧ ids.Nodup
  | _, _, [], [], [], _ => ⟨by simp, .nil⟩
  | _, _, _ :: _, i :: _, _ :: _, ⟨hi, _, h⟩ => by
    obtain ⟨h1, h2⟩ := OpenedBinders.ids_ge h
    refine ⟨fun x hx => ?_, .cons (fun hy => ?_) h2⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := h1 x hx; omega
    · have := h1 i hy; omega

theorem OpenedBinders.of_snoc {nodes : Nat → Option expr_ast.Node} {b : U32 ⊕ (U32 × U32)} {i : U32}
    {z : U32 × Option U32} :
    ∀ {args : List RawTerm} {p : Nat} {bs : List (U32 ⊕ (U32 × U32))} {ids : List U32}
      {zs : List (U32 × Option U32)}, ids.length = bs.length → zs.length = bs.length →
      OpenedBinders nodes args p (bs ++ [b]) (ids ++ [i]) (zs ++ [z]) →
      OpenedBinders nodes args p bs ids zs ∧ i.val = p + bs.length ∧
        OpenedBinder nodes (args ++ ids.map .free) b z
  | _, _, [], [], [], _, _, ⟨hi, hb, _⟩ => ⟨trivial, by simpa using hi, by simpa using hb⟩
  | _, _, _ :: _, _ :: _, _ :: _, h1, h2, ⟨hi, hb, h⟩ => by
    obtain ⟨h', hi', hb'⟩ := OpenedBinders.of_snoc (by simpa using h1) (by simpa using h2) h
    refine ⟨⟨hi, hb, h'⟩, by simp only [List.length_cons] at hi' ⊢; omega, by simpa using hb'⟩

theorem extendFreeStack_none_some {ids : List U32} (hnd : ids.Nodup) {fv : U32}
    {v : Var (0 + ids.reverse.length)}
    (h : extendFreeStack (fun _ => (none : Option (Var 0))) ids.reverse fv = some v) :
    ∃ p, ∃ hp : p < ids.length, ids[p] = fv ∧ v.val = p := by
  by_cases hm : fv ∈ ids.reverse
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    rw [extendFreeStack_getElem _ ids.reverse (List.nodup_reverse.mpr hnd) j hj] at h
    obtain rfl := Option.some.inj h
    have hj' : j < ids.length := by simpa using hj
    refine ⟨ids.length - 1 - j, by omega, by rw [List.getElem_reverse], by simp⟩
  · rw [extendFreeStack_not_mem _ _ _ hm] at h
    simp at h

theorem extendFreeStack_none_getElem {ids : List U32} (hnd : ids.Nodup) (p : Nat) (hp : p < ids.length) :
    ∃ v, extendFreeStack (fun _ => (none : Option (Var 0))) ids.reverse ids[p] = some v ∧ v.val = p := by
  have hj : ids.length - 1 - p < ids.reverse.length := by simp; omega
  have h := extendFreeStack_getElem (fun _ => (none : Option (Var 0))) ids.reverse (List.nodup_reverse.mpr hnd) _ hj
  have e : ids.reverse[ids.length - 1 - p] = ids[p] := by
    rw [List.getElem_reverse]; congr 1; omega
  rw [e] at h
  exact ⟨_, h, by simp; omega⟩

/-- The binders `open` peels, read as a telescope: each entry's type, and value for a let, with
well-formed projections. -/
inductive PeelTeleReads (L : LogicalWorld) :
    List (U32 ⊕ (U32 × U32)) → {k m : Nat} → LocalTele L.ζ L.ps.length k m → Prop
  | nil : PeelTeleReads L List.nil .nil
  | snocVar {bs : List (U32 ⊕ (U32 × U32))} {k m : Nat} {Ξ : LocalTele L.ζ L.ps.length k m} {t : U32}
      {A : Expr L.ζ L.ps.length k} :
      PeelTeleReads L bs Ξ →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) t A →
      ExprProjTeleOK L.E L.B L.nodes t A →
      PeelTeleReads L (bs ++ [.inl t]) (Ξ.snocVar A)
  | snocLet {bs : List (U32 ⊕ (U32 × U32))} {k m : Nat} {Ξ : LocalTele L.ζ L.ps.length k m} {t v : U32}
      {A V : Expr L.ζ L.ps.length k} :
      PeelTeleReads L bs Ξ →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) t A →
      ExprProjTeleOK L.E L.B L.nodes t A →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) v V →
      ExprProjTeleOK L.E L.B L.nodes v V →
      PeelTeleReads L (bs ++ [.inr (t, v)]) (Ξ.snocLet A V)

theorem rawTermDenotes_congr {n₁ n₂ : Nat → Option expr_ast.Node} (h : ∀ u : U32, n₁ u.val = n₂ u.val)
    {e : U32} {r : RawTerm} (hr : RawTermDenotes n₁ e r) : RawTermDenotes n₂ e r := by
  induction hr with
  | bound hc => exact .bound (by rw [← h]; exact hc)
  | free hc => exact .free (by rw [← h]; exact hc)
  | sort hc => exact .sort (by rw [← h]; exact hc)
  | const hc => exact .const (by rw [← h]; exact hc)
  | app hc _ _ ih1 ih2 => exact .app (by rw [← h]; exact hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam (by rw [← h]; exact hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi (by rw [← h]; exact hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE (by rw [← h]; exact hc) ih1 ih2 ih3
  | proj hc _ ih => exact .proj (by rw [← h]; exact hc) ih
  | natLit hc => exact .natLit (by rw [← h]; exact hc)
  | strLit hc => exact .strLit (by rw [← h]; exact hc)

theorem OpenedBinders.congr {n₁ n₂ : Nat → Option expr_ast.Node} (h : ∀ u : U32, n₁ u.val = n₂ u.val) :
    ∀ {args : List RawTerm} {p : Nat} {bs : List (U32 ⊕ (U32 × U32))} {ids : List U32}
      {zs : List (U32 × Option U32)},
      OpenedBinders n₁ args p bs ids zs → OpenedBinders n₂ args p bs ids zs
  | _, _, [], [], [], _ => trivial
  | _, _, .inl _ :: _, _ :: _, _ :: _, ⟨hi, ⟨hz, rt, h1, h2⟩, hr⟩ =>
    ⟨hi, ⟨hz, rt, rawTermDenotes_congr h h1, rawTermDenotes_congr h h2⟩, OpenedBinders.congr h hr⟩
  | _, _, .inr _ :: _, _ :: _, _ :: _, ⟨hi, ⟨rt, rv, v1, hz, h1, h2, h3, h4⟩, hr⟩ =>
    ⟨hi, ⟨rt, rv, v1, hz, rawTermDenotes_congr h h1, rawTermDenotes_congr h h2, rawTermDenotes_congr h h3, rawTermDenotes_congr h h4⟩, OpenedBinders.congr h hr⟩

theorem peelWrittenBinders_congr {n₁ n₂ : Nat → Option expr_ast.Node} (h : ∀ u : U32, n₁ u.val = n₂ u.val) :
    ∀ (k : Nat) (e : U32), peelWrittenBinders n₁ k e = peelWrittenBinders n₂ k e
  | 0, _ => rfl
  | k + 1, e => by
    unfold peelWrittenBinders
    rw [h e]
    cases n₂ e.val with
    | none => rfl
    | some nd => cases nd <;> simp [peelWrittenBinders_congr h k]

theorem peelWrittenBinders_raw {nodes : Nat → Option expr_ast.Node} :
    ∀ (k : Nat) {e body : U32} {bs : List (U32 ⊕ (U32 × U32))} {te : RawTerm},
      peelWrittenBinders nodes k e = some (bs, body) → RawTermDenotes nodes e te →
      ∃ tb, RawTermDenotes nodes body tb
  | 0, _, _, _, te, h, he => by
    simp only [peelWrittenBinders, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨te, he⟩
  | k + 1, e, body, bs, te, h, he => by
    unfold peelWrittenBinders at h
    cases hc : nodes e.val with
    | none => rw [hc] at h; cases h
    | some nd =>
      rw [hc] at h
      cases nd with
      | Lam t b =>
        obtain ⟨⟨q1, q2⟩, hq, hqe⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨_, _, -, -, hrb⟩ := rtd_lam_of_cell hc he
        simp only [Prod.mk.injEq] at hqe
        obtain ⟨-, rfl⟩ := hqe
        exact peelWrittenBinders_raw k hq hrb
      | Let t v b =>
        obtain ⟨⟨q1, q2⟩, hq, hqe⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨_, _, _, -, -, -, hrb⟩ := rtd_let_of_cell hc he
        simp only [Prod.mk.injEq] at hqe
        obtain ⟨-, rfl⟩ := hqe
        exact peelWrittenBinders_raw k hq hrb
      | _ => cases h

theorem PeelTeleReads.length {L : LogicalWorld} {bs : List (U32 ⊕ (U32 × U32))} {k m : Nat}
    {Ξ : LocalTele L.ζ L.ps.length k m} (h : PeelTeleReads L bs Ξ) : bs.length = k := by
  induction h with
  | nil => rfl
  | snocVar _ _ _ ih => simp [ih]
  | snocLet _ _ _ _ _ ih => simp [ih]

theorem freeArgs_eq {nodes : Nat → Option expr_ast.Node} :
    ∀ {xs ids : List U32} {fs : List RawTerm},
      List.Forall₂ (fun (x i : U32) => nodes x.val = some (.Free i)) xs ids →
      List.Forall₂ (RawTermDenotes nodes) xs fs → fs = ids.map .free
  | [], [], [], .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons hx hxs, .cons hf hfs => by
    rw [freeArgs_eq hxs hfs, RawTermDenotes.functional hf (.free hx)]
    rfl

open Layered.Nbe.Physical in
/-- The locals `open` creates for a well-formed telescope are valid in the telescope's context: each
local slot `p` stands for the telescope's variable `p`, a λ entry as a context variable and a let entry
as its substituted value, and every materialized checker local over these slots has a type
representing the entry's type, and a value reading as the entry's value. -/
theorem openedTele_sound {W : Nbe.World} {g : GenContextC} {T : LocalTable} {Δ : Ctx} {L : LogicalWorld}
    {K : U32 → Prop} (hkm : GenKnownMatch W g) (hL : WorldAgreesC W g K L)
    (hnd : ∀ u : U32, W.node u = L.nodes u.val) {zsF : List (U32 × Option U32)}
    (hOL : ∀ lid l, T Δ.context lid = some l → ∃ tyExpr, zsF[l.index]? = some (tyExpr, l.value) ∧
      Replays W T Δ (.eval CEnv.empty tyExpr l.ty))
    (hKctx : ∀ c, CCtxNames W.node { Δ with locals := T Δ.context } c → K c)
    (hKz : ∀ z ∈ zsF, ∀ c, CTermNames W.node z.1 c → K c)
    {bs : List (U32 ⊕ (U32 × U32))} {k m : Nat} {Ξ : LocalTele L.ζ L.ps.length k m}
    (hP : PeelTeleReads L bs Ξ) :
    LocalTeleWF L.E Ξ →
    ∀ {ids : List U32} {zs : List (U32 × Option U32)} (hlen : ids.length = k),
      OpenedBinders L.nodes List.nil 0 bs ids zs → zs <+: zsF →
      ∃ ρ : VarMap L.ζ L.ps.length m,
        (L.E[Ξ.toCtx] ⊢ ok) ∧ Metalean.Checker.Value.EnvTyped L.E Ξ.toCtx Ξ.letSubst ∧
        (∀ i, ρ.rigid i = none) ∧ (∀ i, k ≤ i → ρ.loc i = none) ∧
        FreeMapSound ρ.loc (fun fv => (extendFreeStack (fun _ => (none : Option (Var 0))) ids.reverse fv).map
          (fun v => (⟨v.val, by have := v.isLt; have := revLen ids; omega⟩ : Var k))) Ξ.letSubst ∧
        LocalsPartialOK W L Ξ.toCtx ρ (T Δ.context) := by
  induction hP with
  | nil =>
    intro _ ids zs hlen _ _
    have hids : ids = [] := List.eq_nil_of_length_eq_zero hlen
    subst hids
    refine ⟨VarMap.empty, .nil, fun v => v.elim0, fun _ => rfl, fun _ _ => rfl, fun fv v h => ?_,
      fun _ _ _ _ h => by cases h⟩
    simp [extendFreeStack] at h
  | @snocVar bs k m Ξ t A hP' hden hpt ih =>
    intro hwf ids zs hlen hob hpre
    cases hwf with
    | snocVar hwf' hA =>
    rename_i u
    obtain ⟨hlb, hlz⟩ := hob.length
    have hidsne : ids ≠ [] := by intro h; simp [h] at hlen
    obtain ⟨ids', i, rfl⟩ : ∃ ids' i, ids = ids' ++ [i] :=
      ⟨ids.dropLast, ids.getLast hidsne, (List.dropLast_append_getLast hidsne).symm⟩
    have hzsne : zs ≠ [] := by intro h; simp [h] at hlz
    obtain ⟨zs', z, rfl⟩ : ∃ zs' z, zs = zs' ++ [z] :=
      ⟨zs.dropLast, zs.getLast hzsne, (List.dropLast_append_getLast hzsne).symm⟩
    simp only [List.length_append, List.length_singleton] at hlb hlz hlen
    obtain ⟨hob', hi, hb⟩ := OpenedBinders.of_snoc (by omega) (by omega) hob
    simp only [OpenedBinder, List.nil_append] at hb
    obtain ⟨hz2, rt, hrt, hz1⟩ := hb
    have hpre' : zs' <+: zsF := (List.prefix_append _ _).trans hpre
    obtain ⟨ρ, hΓ, hEnv, hrig, hfresh, hFree, hLoc⟩ := ih hwf' (by omega) hob' hpre'
    have hzF : zsF[k]? = some z := by
      obtain ⟨rest, hrest⟩ := hpre
      rw [← hrest, List.append_assoc, List.getElem?_append_right (by omega)]
      simp [show k - zs'.length = 0 by omega]
    have hnd' := (OpenedBinders.ids_ge hob').2
    have hΓ' : L.E[Ξ.toCtx.snoc (A.subst Ξ.letSubst)] ⊢ ok := hΓ.snoc ⟨u, hA⟩
    simp only [LocalTele.toCtx, LocalTele.letSubst]
    refine ⟨ρ.wk.extendLoc k (.var (Fin.last m)), hΓ', ?_, ?_, ?_, ?_, ?_⟩
    · intro v
      cases v using Fin.lastCases with
      | last => exact ⟨(A.subst Ξ.letSubst).wk, by simpa [Subst.lift] using hΓ'.var (Fin.last m)⟩
      | cast w =>
        obtain ⟨Tw, hTw⟩ := hEnv w
        exact ⟨Tw.wk, by rw [Subst.lift_castSucc]; exact Defeq.wk _ hTw⟩
    · intro j; simp [VarMap.extendLoc, VarMap.wk, hrig]
    · intro j hj
      simp [VarMap.extendLoc, VarMap.wk, show j ≠ k by omega, hfresh j (by omega)]
    · intro fv v hv
      beta_reduce at hv
      have hndF := (OpenedBinders.ids_ge hob).2
      obtain ⟨w0, hw0, hvw⟩ := Option.map_eq_some_iff.mp hv
      obtain ⟨p, hp, hfv, hpv⟩ := extendFreeStack_none_some hndF hw0
      simp only [List.length_append, List.length_singleton] at hp
      by_cases hpk : p = ids'.length
      · have hfi : fv = i := by rw [← hfv]; simp [hpk]
        have hv' : v = Fin.last k := by rw [← hvw]; exact Fin.ext (show w0.val = k by omega)
        have hk : fv.val = k := by rw [hfi]; omega
        subst hv'
        simp [VarMap.extendLoc, hk, Subst.lift]
      · have hp' : p < ids'.length := by omega
        have hfv' : ids'[p] = fv := by rw [← hfv, List.getElem_append_left hp']
        obtain ⟨w1, hw1, hw1v⟩ := extendFreeStack_none_getElem hnd' p hp'
        rw [hfv'] at hw1
        have hold := hFree fv ⟨p, by omega⟩
          (by beta_reduce; rw [hw1]; simp only [Option.map_some, Option.some.injEq]; exact Fin.ext hw1v)
        have hfk : fv.val ≠ k := by
          intro h; rw [hfresh fv.val (by omega)] at hold; cases hold
        have hv' : v = Fin.castSucc ⟨p, by omega⟩ := by rw [← hvw]; exact Fin.ext (show w0.val = p by omega)
        subst hv'
        rw [Subst.lift_castSucc]
        simp [VarMap.extendLoc, VarMap.wk, hfk, hold]
    · refine LocalsPartialOK.snocVar (idx := k) hΓ' (hfresh k le_rfl) hLoc ?_
      intro lid l hl hidx
      obtain ⟨tyExpr, hget, hrep⟩ := hOL lid l hl
      rw [hidx, hzF] at hget
      obtain rfl := Option.some.inj hget
      have hmb := exprDenotes_maxBound hden hrt
      obtain ⟨hdenT, hptT⟩ := exprDenotes_openFree_aux (k := 0) (fun _ => none) ids' (fun _ _ => rfl) hnd'
        hden hpt 0 (by omega) (fun fv => by simp [liftFreeN, liftFreeN_apply]) hrt (by omega) hz1
      have hav : ∀ j, j < k → Avoids W tyExpr j := fun j _ =>
        avoids_of_maxBound hnd hz1 (d := 0) (by simpa using maxBound_substBlock_free ids' rt 0 (by omega))
          (Nat.zero_le j)
      have hMEv := derives_sound hkm hrep.derives_current
      have hL_ev : WorldAgreesC W g
          (Form.inputNames W { Δ with locals := T Δ.context } (.eval CEnv.empty tyExpr l.ty)) L :=
        hL.of_sub fun c hc => by
          rcases hc with h1 | h2 | h3
          · exact hKctx c h1
          · exact (CEnvNames.empty_cells h2).elim
          · exact hKz _ (List.mem_of_getElem? hzF) c h3
      obtain ⟨hb0, r, hRep, hEqr⟩ := hMEv.2 L hL_ev 0 Ξ.toCtx ρ L.ps L.hnodup k Ξ _ Level.param
        Ξ.letSubst A hΓ (fun lvl h => absurd (hrig lvl) h) hLoc (CEnv.Below.mk (fun _ h => by cases h))
        hFree (cenvRepOn_empty_of_avoids hEnv hav) hdenT hptT ⟨.sort u, by simpa using hA⟩
      have hEqD : L.E[Ξ.toCtx] ⊢ A.subst Ξ.letSubst ≡ r : .sort u := by
        simpa using hEqr (.sort u) (by simpa using hA)
      refine ⟨hb0, by simpa using hz2, r.wk, ?_, TypeEq.ofDefEq (Defeq.wk _ hEqD)⟩
      refine repC_mono_loc (ρ₁ := ρ.wk) (ρ₂ := ρ.wk.extendLoc k (.var (Fin.last m))) rfl (fun j e hj => ?_)
        (repC_wk L Ξ.toCtx (A.subst Ξ.letSubst) ρ l.ty r hRep)
      by_cases hjk : j = k
      · subst hjk; simp [VarMap.wk, hfresh j le_rfl] at hj
      · simp [VarMap.extendLoc, hjk, hj]
  | @snocLet bs k m Ξ t v A V hP' hdenA hptA hdenV hptV ih =>
    intro hwf ids zs hlen hob hpre
    cases hwf with
    | snocLet hwf' hA hV =>
    rename_i u
    obtain ⟨hlb, hlz⟩ := hob.length
    have hidsne : ids ≠ [] := by intro h; simp [h] at hlen
    obtain ⟨ids', i, rfl⟩ : ∃ ids' i, ids = ids' ++ [i] :=
      ⟨ids.dropLast, ids.getLast hidsne, (List.dropLast_append_getLast hidsne).symm⟩
    have hzsne : zs ≠ [] := by intro h; simp [h] at hlz
    obtain ⟨zs', z, rfl⟩ : ∃ zs' z, zs = zs' ++ [z] :=
      ⟨zs.dropLast, zs.getLast hzsne, (List.dropLast_append_getLast hzsne).symm⟩
    simp only [List.length_append, List.length_singleton] at hlb hlz hlen
    obtain ⟨hob', hi, hb⟩ := OpenedBinders.of_snoc (by omega) (by omega) hob
    simp only [OpenedBinder, List.nil_append] at hb
    obtain ⟨rt, rv, v1, hz2, hrt, hz1, hrv, hv1⟩ := hb
    have hpre' : zs' <+: zsF := (List.prefix_append _ _).trans hpre
    obtain ⟨ρ, hΓ, hEnv, hrig, hfresh, hFree, hLoc⟩ := ih hwf' (by omega) hob' hpre'
    have hzF : zsF[k]? = some z := by
      obtain ⟨rest, hrest⟩ := hpre
      rw [← hrest, List.append_assoc, List.getElem?_append_right (by omega)]
      simp [show k - zs'.length = 0 by omega]
    have hnd' := (OpenedBinders.ids_ge hob').2
    simp only [LocalTele.toCtx, LocalTele.letSubst]
    refine ⟨ρ.extendLoc k (V.subst Ξ.letSubst), hΓ, ?_, ?_, ?_, ?_, ?_⟩
    · intro w
      cases w using Fin.lastCases with
      | last => exact ⟨A.subst Ξ.letSubst, by simpa [Subst.extend] using hV⟩
      | cast w => rw [Subst.extend_castSucc]; exact hEnv w
    · intro j; simp [VarMap.extendLoc, hrig]
    · intro j hj
      simp [VarMap.extendLoc, show j ≠ k by omega, hfresh j (by omega)]
    · intro fv v hv
      beta_reduce at hv
      have hndF := (OpenedBinders.ids_ge hob).2
      obtain ⟨w0, hw0, hvw⟩ := Option.map_eq_some_iff.mp hv
      obtain ⟨p, hp, hfv, hpv⟩ := extendFreeStack_none_some hndF hw0
      simp only [List.length_append, List.length_singleton] at hp
      by_cases hpk : p = ids'.length
      · have hfi : fv = i := by rw [← hfv]; simp [hpk]
        have hv' : v = Fin.last k := by rw [← hvw]; exact Fin.ext (show w0.val = k by omega)
        have hk : fv.val = k := by rw [hfi]; omega
        subst hv'
        simp [VarMap.extendLoc, hk, Subst.extend]
      · have hp' : p < ids'.length := by omega
        have hfv' : ids'[p] = fv := by rw [← hfv, List.getElem_append_left hp']
        obtain ⟨w1, hw1, hw1v⟩ := extendFreeStack_none_getElem hnd' p hp'
        rw [hfv'] at hw1
        have hold := hFree fv ⟨p, by omega⟩
          (by beta_reduce; rw [hw1]; simp only [Option.map_some, Option.some.injEq]; exact Fin.ext hw1v)
        have hfk : fv.val ≠ k := by
          intro h; rw [hfresh fv.val (by omega)] at hold; cases hold
        have hv' : v = Fin.castSucc ⟨p, by omega⟩ := by rw [← hvw]; exact Fin.ext (show w0.val = p by omega)
        subst hv'
        rw [Subst.extend_castSucc]
        simp [VarMap.extendLoc, hfk, hold]
    · refine LocalsPartialOK.snocLet (idx := k) (hfresh k le_rfl) hLoc ?_
      intro lid l hl hidx
      obtain ⟨tyExpr, hget, hrep⟩ := hOL lid l hl
      rw [hidx, hzF] at hget
      obtain rfl := Option.some.inj hget
      obtain ⟨hdenT, hptT⟩ := exprDenotes_openFree_aux (k := 0) (fun _ => none) ids' (fun _ _ => rfl) hnd'
        hdenA hptA 0 (by omega) (fun fv => by simp [liftFreeN, liftFreeN_apply]) hrt
        (by have := exprDenotes_maxBound hdenA hrt; omega) hz1
      obtain ⟨hdenV', hptV'⟩ := exprDenotes_openFree_aux (k := 0) (fun _ => none) ids' (fun _ _ => rfl) hnd'
        hdenV hptV 0 (by omega) (fun fv => by simp [liftFreeN, liftFreeN_apply]) hrv
        (by have := exprDenotes_maxBound hdenV hrv; omega) hv1
      have hav : ∀ j, j < k → Avoids W tyExpr j := fun j _ =>
        avoids_of_maxBound hnd hz1 (d := 0)
          (by simpa using maxBound_substBlock_free ids' rt 0 (by have := exprDenotes_maxBound hdenA hrt; omega))
          (Nat.zero_le j)
      have hMEv := derives_sound hkm hrep.derives_current
      have hL_ev : WorldAgreesC W g
          (Form.inputNames W { Δ with locals := T Δ.context } (.eval CEnv.empty tyExpr l.ty)) L :=
        hL.of_sub fun c hc => by
          rcases hc with h1 | h2 | h3
          · exact hKctx c h1
          · exact (CEnvNames.empty_cells h2).elim
          · exact hKz _ (List.mem_of_getElem? hzF) c h3
      obtain ⟨hb0, r, hRep, hEqr⟩ := hMEv.2 L hL_ev 0 Ξ.toCtx ρ L.ps L.hnodup k Ξ _ Level.param
        Ξ.letSubst A hΓ (fun lvl h => absurd (hrig lvl) h) hLoc (CEnv.Below.mk (fun _ h => by cases h))
        hFree (cenvRepOn_empty_of_avoids hEnv hav) hdenT hptT ⟨.sort u, by simpa using hA⟩
      have hEqD : L.E[Ξ.toCtx] ⊢ A.subst Ξ.letSubst ≡ r : .sort u := by
        simpa using hEqr (.sort u) (by simpa using hA)
      have hmono : ∀ j e, ρ.loc j = some e → (ρ.extendLoc k (V.subst Ξ.letSubst)).loc j = some e := by
        intro j e hj
        by_cases hjk : j = k
        · subst hjk; rw [hfresh j le_rfl] at hj; cases hj
        · simp [VarMap.extendLoc, hjk, hj]
      refine ⟨hb0, ⟨r, repC_mono_loc (ρ₁ := ρ) (ρ₂ := ρ.extendLoc k (V.subst Ξ.letSubst)) rfl hmono hRep, (TypeEq.ofDefEq hEqD).conv hV⟩, fun eVal hev => ?_⟩
      have hz2' : l.value = some v1 := hz2
      rw [hz2'] at hev
      obtain rfl := Option.some.inj hev
      refine ⟨fun j => avoids_of_maxBound hnd hv1 (d := 0)
          (by simpa using maxBound_substBlock_free ids' rv 0 (by have := exprDenotes_maxBound hdenV hrv; omega))
          (Nat.zero_le j), k, m, Ξ, _, Ξ.letSubst, V, A.subst Ξ.letSubst, hEnv, hFree, hdenV', hptV', hV⟩

#print axioms openedTele_sound

open Layered.Nbe.Physical Leap.Refinement.Levels in
/-- `Input::is_def_eq_under` answering `true` (`parse/query.rs:41-50`): after its flush, over a flushed
input satisfying the term-store and environment invariants, for every well-formed telescope read from the
first operand's peeled binders, any two readings of the peeled bodies typed at a common type are
definitionally equal in the telescope's context, in every logical world agreeing with the opened checker's
world on the opened bodies, the opened locals' types and the materialized local frame. The opened checker
keeps the flushed input's environment, context and known constants and extends its term store, which the
returned input keeps with its invariants. The hypothesis that no scope record of the flushed input has a free
variable is the one a fresh checker needs (`CheckSoundness.lean:630-631`); for `n ≥ 1` the returned input holds
`Free` nodes, so the hypothesis does not carry over to a later query. -/
theorem is_def_eq_under_sound (hF : NativeAuthorizedFrame) {g : GenContextC} {rows : U32 → Option env.Decl}
    {kn : nbe.Known} {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {a b : U32} {n : Usize}
    (h : parse.query.Input.is_def_eq_under inp params a b n = Result.ok (.Ok true, inp')) :
    ∃ (inp1 : parse.Input) (s : nbe.Store) (ck ck1 ck' : check.Checker) (ls bs : alloc.vec.Vec U32) (ra rb : U32),
      parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧
      nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s ∧
      check.Checker.new inp1.t inp1.env synthetic.Context.LIVE s params = Result.ok ck ∧
      OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (a :: b :: List.nil) 0#usize ck1 ls bs ∧
      bs.val = [ra, rb] ∧ check.Checker.defeq ck1 ra rb = Result.ok (.Ok true, ck') ∧
      inp' = { inp1 with t := ck'.en.t } ∧
      (StoreOK inp1.t.u.levels inp1.t.scope → LevelArenaWF inp1.t.u.levels → InstOK inp1.t →
        EnvOK inp1.t inp1.env synthetic.Context.LIVE rows →
        nbe.Known.new inp1.env synthetic.Context.LIVE = Result.ok kn →
        (∀ m, (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn).authorized m →
          NatReservedOK (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn)) →
        a.val < arenaLen inp1.t.scope.nodes → b.val < arenaLen inp1.t.scope.nodes →
        ck1.en.env = inp1.env ∧ ck1.en.context = synthetic.Context.LIVE ∧ ck1.en.known = kn ∧
        ArenaExtends inp1.t.scope.nodes ck1.en.t.scope.nodes ∧ ArenaExtends inp1.t.u.levels ck1.en.t.u.levels ∧
        inp'.t = ck1.en.t ∧ StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
        ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
          WorldAgreesC (engineWorld ck1.en) g (fun c => OpenPairNames (engineWorld ck1.en) Δfin ra rb c ∨
            ∃ z ∈ ck1.en.locals.val, CTermNames (engineWorld ck1.en).node z.1 c) L →
          ∀ (bs₁ : List (U32 ⊕ (U32 × U32))) (body₁ : U32),
            peelWrittenBinders L.nodes n.val a = some (bs₁, body₁) →
          ∀ (m : Nat) (Ξ : LocalTele L.ζ L.ps.length n.val m), PeelTeleReads L bs₁ Ξ → LocalTeleWF L.E Ξ →
          ∀ (bs₂ : List (U32 ⊕ (U32 × U32))) (body₂ : U32),
            peelWrittenBinders L.nodes n.val b = some (bs₂, body₂) →
          ∀ (e₁ e₂ : Expr L.ζ L.ps.length n.val) (T : Expr L.ζ L.ps.length m),
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) body₁ e₁ →
            ExprProjTeleOK L.E L.B L.nodes body₁ e₁ →
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) body₂ e₂ →
            ExprProjTeleOK L.E L.B L.nodes body₂ e₂ →
            (L.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst : T) → (L.E[Ξ.toCtx] ⊢ e₂.subst Ξ.letSubst : T) →
            L.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst ≡ e₂.subst Ξ.letSubst : T) := by
  obtain ⟨inp1, s, ck, ck1, ls, bs, ra, rb, ck', hfl, hs, hck, hrun, hbs, hdef, hout⟩ := is_def_eq_under_frame h
  refine ⟨inp1, s, ck, ck1, ck', ls, bs, ra, rb, hfl, hs, hck, hrun, hbs, hdef, hout, ?_⟩
  intro hok hlw hinst hE hK hNat hlta hltb
  cases hrun with
  | @cons _ _ _ _ _ _ q1 c1 ls1 bodyA r1 t1 bs1 _ _ _ hsA hsubA hpushA hqA hrun2 =>
  cases hrun2 with
  | @cons _ _ _ _ _ _ q2 c2 ls2 bodyB r2 t2 bs2 _ _ _ hsB hsubB hpushB _ hrun3 =>
  cases hrun3 with
  | nil =>
  obtain ⟨rfl, rfl⟩ : r1 = ra ∧ r2 = rb := by
    have e1 := vec_push_val hpushA
    have e2 := vec_push_val hpushB
    rw [e1] at e2
    rw [e2] at hbs
    simpa [alloc.vec.Vec.new] using hbs
  have hst := (store_default_inv (W := staticWorld inp1.t inp1.env synthetic.Context.LIVE kn)
    (env := inp1.env) hs).1
  obtain ⟨G', Δ, hinv, ho, -, -, hckt, hcke, hckc, hckk, hloc, hmeta, -⟩ :=
    checker_with_safety_ok (rows := rows) (by unfold check.Checker.new at hck; exact hck) hok hlw hinst hE hK
      (worldOf_static _ _ _) hNat hst
  obtain ⟨ta, hta⟩ := ho.decodes (by rw [hckt]; exact hlta)
  obtain ⟨tb, htb⟩ := ho.decodes (by rw [hckt]; exact hltb)
  have hnil : List.Forall₂ (RawTermDenotes (arenaCell ck.en.t.scope.nodes)) (alloc.vec.Vec.new U32).val
      ([] : List RawTerm) := .nil
  have hne0 : (alloc.vec.Vec.new U32).val ≠ [] → ck.en.locals.val ≠ [] := fun h => absurd rfl h
  obtain ⟨hpA, hmA, -, hneA, tbA, fsA, htbA, hfsA⟩ := openSteps_post hF hsA hinv ho hmeta hta hnil hne0
  obtain ⟨hpSA, hrA⟩ := subst_many_post hF (rows := rows) (values := alloc.vec.Vec.deref ls1) hpA.inv hpA.outer
    hmA (by simpa [alloc.vec.Vec.deref] using hneA) htbA (by simpa [alloc.vec.Vec.deref] using hfsA) hsubA
  have hq1 : q1 ≠ 0#usize := fun h0 => by subst h0; simp at hqA
  obtain ⟨hc2, hls2, bsB, hpeelB⟩ := openSteps_later hsB hq1 hpSA.outer.store.terms.nodesWF
  rw [hls2] at hsubB
  have hinv2 : Inv (engineWorld c2.en) G' Δ c2.en := by rw [hc2]; exact hpSA.inv
  have ho2 : OuterOK rows c2.en := by rw [hc2]; exact hpSA.outer
  have hm2 : c2.en.«meta».val = [] := by rw [hc2]; exact hmA
  have hx12 : ArenaExtends c1.en.t.scope.nodes c2.en.t.scope.nodes := by rw [hc2]; exact hpSA.xN
  rw [← hc2] at hpeelB
  obtain ⟨tbB, htbB⟩ := peelWrittenBinders_raw n.val hpeelB (htb.mono (hpA.xN.trans hx12))
  obtain ⟨hpSB, hrB⟩ := subst_many_post hF (rows := rows) (values := alloc.vec.Vec.deref ls1) hinv2
    ho2 hm2 (by rw [hc2]; simpa [alloc.vec.Vec.deref] using hneA) htbB
    (by simpa [alloc.vec.Vec.deref] using hfsA.imp (fun _ _ h => RawTermDenotes.mono hx12 h)) hsubB
  obtain ⟨G'', va, vb, hpost, -, hEvA, hEvB, hConv⟩ :=
    checker_defeq_true _ hpSB.inv hdef
  obtain ⟨bsA, xs, ids, zs, hpeelA, hls1, hlocs1, hxs, hob⟩ :=
    openSteps_first hF hsA hinv ho hmeta hta hnil hne0 rfl
  have hpAll : QuotePost rows G' Δ ck.en { c2.en with t := t2 } G' :=
    (show QuotePost rows G' Δ ck.en c2.en G' by rw [hc2]; exact hpA.trans hpSA).trans hpSB
  have ht' : inp'.t = t2 := by rw [hout]; exact hpost.sameT
  refine ⟨hpAll.env.trans hcke, hpAll.context.trans hckc, hpAll.known.trans hckk, hckt ▸ hpAll.xN,
    hckt ▸ hpAll.xL, ht', ?_, ?_, ?_, { Δ with locals := G''.locals Δ.context }, ?_⟩
  · rw [ht']; exact hpAll.outer.store
  · rw [ht']; exact hpAll.outer.levels
  · rw [ht']; exact hpAll.outer.inst
  intro L hL bs₁ body₁ hpeel1 m Ξ hP hwf bs₂ body₂ hpeel2 e₁ e₂ T hd1 hp1 hd2 hp2 ht1 ht2
  have hnd : ∀ u : U32, (engineWorld { c2 with en := { c2.en with t := t2 } }.en).node u = L.nodes u.val := by
    intro u
    cases hw : (engineWorld { c2 with en := { c2.en with t := t2 } }.en).node u with
    | some nd => exact (hL.nodesAgree u nd hw).symm
    | none =>
      cases hl : L.nodes u.val with
      | none => rfl
      | some nd => rw [hL.nodesAgreeInv u nd hl] at hw; cases hw
  have hnd' : ∀ u : U32, arenaCell t2.scope.nodes u.val = L.nodes u.val := hnd
  have hx2 : ArenaExtends t1.scope.nodes t2.scope.nodes := by
    have := hpSB.xN; rw [hc2] at this; exact this
  have hxA : ArenaExtends c1.en.t.scope.nodes t2.scope.nodes := hx12.trans hpSB.xN
  have hA1 : peelWrittenBinders L.nodes n.val a = some (bsA, bodyA) := by
    rw [← peelWrittenBinders_congr hnd' n.val a]; exact peelWrittenBinders_mono hxA n.val a hpeelA
  have hB1 : peelWrittenBinders L.nodes n.val b = some (bsB, bodyB) := by
    rw [← peelWrittenBinders_congr hnd' n.val b]; exact peelWrittenBinders_mono hpSB.xN n.val b hpeelB
  rw [hA1] at hpeel1
  rw [hB1] at hpeel2
  obtain ⟨rfl, rfl⟩ : bsA = bs₁ ∧ bodyA = body₁ := by simpa using hpeel1
  obtain ⟨rfl, rfl⟩ : bsB = bs₂ ∧ bodyB = body₂ := by simpa using hpeel2
  have hlen0 : ck.en.locals.val.length = 0 := by rw [hloc]; rfl
  rw [hlen0] at hob
  have hobL : OpenedBinders L.nodes List.nil 0 bsA ids zs := OpenedBinders.congr hnd' (hob.mono hxA)
  have hlenids : ids.length = n.val := by rw [(OpenedBinders.length hobL).1, hP.length]
  have hlocF : ({ c2 with en := { c2.en with t := t2 } } : check.Checker).en.locals.val = zs := by
    change c2.en.locals.val = zs
    rw [hc2]
    change c1.en.locals.val = zs
    rw [hlocs1, hloc]; rfl
  have hOL : ∀ lid l, G''.locals Δ.context lid = some l → ∃ tyExpr, zs[l.index]? = some (tyExpr, l.value) ∧
      Replays (engineWorld ({ c2 with en := { c2.en with t := t2 } } : check.Checker).en) G''.locals Δ
        (.eval CEnv.empty tyExpr l.ty) := by
    intro lid l hl
    obtain ⟨tyExpr, hget, hev⟩ := hpost.inv.extra.openLocals lid l hl
    rw [hpost.sameLocalsVec, hlocF] at hget
    exact ⟨tyExpr, hget, Evidence.replays hev rfl⟩
  obtain ⟨ρ, hΓ, hEnv, hrig, hfresh, hFree, hLoc⟩ := openedTele_sound hL.knownMatch hL hnd hOL
    (fun c hc => .inl (.inl hc)) (fun z hz c hc => .inr ⟨z, by rw [hlocF]; exact hz, hc⟩) hP hwf hlenids hobL
    (List.prefix_refl _)
  have hnd_ids := (OpenedBinders.ids_ge hobL).2
  have hfsE : fsA = ids.map .free := by
    have h1 : List.Forall₂ (RawTermDenotes (arenaCell c1.en.t.scope.nodes)) xs fsA := by
      have := hfsA; rw [hls1] at this; simpa [alloc.vec.Vec.new] using this
    exact freeArgs_eq hxs h1
  subst hfsE
  have hbodyA : RawTermDenotes L.nodes bodyA tbA := rawTermDenotes_congr hnd' (htbA.mono hxA)
  have hbodyB : RawTermDenotes L.nodes bodyB tbB := rawTermDenotes_congr hnd' (htbB.mono hpSB.xN)
  have hraL : RawTermDenotes L.nodes r1 (tbA.substBlock (ids.map .free) 0) := rawTermDenotes_congr hnd' (hrA.mono hx2)
  have hrbL : RawTermDenotes L.nodes r2 (tbB.substBlock (ids.map .free) 0) := rawTermDenotes_congr hnd' hrB
  have hmbA := exprDenotes_maxBound hd1 hbodyA
  have hmbB := exprDenotes_maxBound hd2 hbodyB
  obtain ⟨hdA, hpA'⟩ := exprDenotes_openFree_aux (k := 0) (fun _ => none) ids (fun _ _ => rfl) hnd_ids hd1 hp1
    0 (by omega) (fun fv => by simp [liftFreeN, liftFreeN_apply]) hbodyA (by omega) hraL
  obtain ⟨hdB, hpB'⟩ := exprDenotes_openFree_aux (k := 0) (fun _ => none) ids (fun _ _ => rfl) hnd_ids hd2 hp2
    0 (by omega) (fun fv => by simp [liftFreeN, liftFreeN_apply]) hbodyB (by omega) hrbL
  have havA : ∀ i, i < n.val → Avoids (engineWorld ({ c2 with en := { c2.en with t := t2 } } : check.Checker).en) r1 i :=
    fun i _ => avoids_of_maxBound hnd hraL (d := 0)
      (by simpa using maxBound_substBlock_free ids tbA 0 (by omega)) (Nat.zero_le i)
  have havB : ∀ i, i < n.val → Avoids (engineWorld ({ c2 with en := { c2.en with t := t2 } } : check.Checker).en) r2 i :=
    fun i _ => avoids_of_maxBound hnd hrbL (d := 0)
      (by simpa using maxBound_substBlock_free ids tbB 0 (by omega)) (Nat.zero_le i)
  exact (checker_defeq_sound hL.knownMatch hEvA hEvB hConv L (hL.of_sub fun c hc => .inl hc) 0 Ξ.toCtx ρ Ξ _
    Ξ.letSubst e₁ e₂ T T hΓ hEnv (fun lvl h => absurd (hrig lvl) h) hLoc hFree havA havB hdA hpA' hdB hpB'
    ht1 ht2).1

#print axioms is_def_eq_under_sound

end

end Layered.Check
