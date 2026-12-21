module

public import LeapRefinement.Reader.SessionLifecycle

/-!
# Session Finish-Read Preservation

Generic environment-predicate preservation across `Kernel.parse.Input.check_queued_with_order`,
`parse.Input.flush_with_order`, `parse.Input.flush`, and `parse.Input.finish_read`, together with
arena-equality helpers for `env.Environment.drop_intern_for_checking` and
`parse.Input.release_ingest_tables`.

Also exposes normal-return preservation of `SessionCoreWF`, `SessionArenaFlatOK`, `clique`,
`env.written`, `views` (including `views.copies`, `views.copy_of`, and `views.minted`), and
`sessionArenaLen env.names` across `Kernel.parse.Input.finish_read`, the views,
`sessionArenaLen env.names`, and name-interner (`env.name_intern` and `env.compact_name_intern`)
preservation helpers across `parse.Input.check_queued_with_order` and
`parse.Input.flush_with_order`, the views and `env.names` equality helper across
`parse.Input.release_ingest_tables`, and the explicit projection preserving `views.copies`,
`views.copy_of`, `views.minted`, and nondecreasing `sessionArenaLen env.names`.

## Scope and Non-Claims

- Normal-return preservation (`= .ok ...`) on `SessionCoreWF` and `SessionArenaFlatOK`; the two
  `SessionArenaFlatOK` entry premises are assumed from the caller rather than supplied across
  ingestion.
- Covers `parse.Input.release_ingest_tables` explicitly on both the `Ok` / `metadata_seen = true`
  path and the `Err` / nonempty-`jobs` path when `drop_ingest = true`.
- With `drop_ingest = true`, `release_ingest_tables` resets `names`, `levels`, and `exprs` to
  default index maps (and drops both interners), so open index-map snapshot stacks are not carried;
  no index-map frame is asserted on the remaining paths either.
- The interner equalities on `check_queued_with_order` and `flush_with_order` establish equality of
  the full ordinary map (including its undo log) and the compact option, without claiming compact
  absence or identifying an active checkpoint.
- Does not claim termination, byte provenance, view copy-value invariants, or pulled reader-loop
  equivalence.
-/

@[expose] public section

namespace LeapRefinement.Reader.SessionFinishRead

open Aeneas Aeneas.Std Kernel Leap.Refinement.Fixpoint
open LeapRefinement.Reader

private def ViewsEnvEq (a b : parse.Input) : Prop :=
  b.views = a.views ∧ b.env = a.env

private theorem viewsEnvEq_refl (a : parse.Input) : ViewsEnvEq a a := ⟨rfl, rfl⟩

private theorem viewsEnvEq_trans {a b c : parse.Input}
    (h1 : ViewsEnvEq a b) (h2 : ViewsEnvEq b c) : ViewsEnvEq a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

private theorem if_eq_ok_fr {A : Type} {P : Prop} [Decidable P] {t e : Result A} {x : A}
    (h : (if P then t else e) = .ok x) : (P ∧ t = .ok x) ∨ (¬ P ∧ e = .ok x) := by
  by_cases hP : P
  · exact Or.inl ⟨hP, by simpa [hP] using h⟩
  · exact Or.inr ⟨hP, by simpa [hP] using h⟩

private theorem sessionCoreWF_of_same_fields {a b : parse.Input}
    (hwf : SessionCoreWF a)
    (he : b.env = a.env) (hcl : b.clique = a.clique)
    (hn : b.names = a.names) (hv : b.views = a.views) :
    SessionCoreWF b := by
  unfold SessionCoreWF SessionCliqueBoundsInv at hwf ⊢
  rw [he, hcl, hn, hv]
  exact hwf

private theorem pooled_store_viewsEnvEq {self self' : parse.Input} {store : nbe.Store}
    (h : parse.Input.pooled_store self = .ok (store, self')) : ViewsEnvEq self self' := by
  unfold parse.Input.pooled_store at h
  rcases bind_eq_ok h with ⟨⟨o, _⟩, _, h⟩
  cases o with
  | none =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact viewsEnvEq_refl self
  | some _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact viewsEnvEq_refl self

private theorem join_abandoned_loop_viewsEnvEq :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (self self' : parse.Input),
      parse.Input.join_abandoned_loop iter self = .ok self' → ViewsEnvEq self self' := by
  partial_induct parse.Input.join_abandoned_loop
  intro loop ih iter self self' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none => cases Result.ok_injective h; exact viewsEnvEq_refl self
  | some _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, store, _, _, _⟩, _, h1⟩
    cases store with
    | none =>
      have hrec := ih iter1 _ self' h1
      exact viewsEnvEq_trans ⟨rfl, rfl⟩ hrec
    | some _ =>
      rcases bind_eq_ok h1 with ⟨_, _, h1⟩
      have hrec := ih iter1 _ self' h1
      exact viewsEnvEq_trans ⟨rfl, rfl⟩ hrec

private theorem join_abandoned_viewsEnvEq {self self' : parse.Input}
    {dispatched : alloc.vec.Vec parse.Dispatched}
    (h : parse.Input.join_abandoned self dispatched = .ok self') : ViewsEnvEq self self' := by
  unfold parse.Input.join_abandoned at h
  rcases bind_eq_ok h with ⟨iter, _, h⟩
  exact join_abandoned_loop_viewsEnvEq iter self self' h

private theorem dispatch_loop_viewsEnvEq {T0 : Type}
    (inst : core.ops.function.FnMut T0 (Std.Usize × term.Terms × nbe.Store) parse.Work) :
    ∀ (iter : core.ops.range.Range Std.Usize) (self : parse.Input) (work : T0)
      (dispatched : alloc.vec.Vec parse.Dispatched)
      (r : core.result.Result (alloc.vec.Vec parse.Dispatched) String)
      (self' : parse.Input),
      parse.Input.dispatch_loop inst iter self work dispatched = .ok (r, self') →
      ViewsEnvEq self self' := by
  partial_induct parse.Input.dispatch_loop
  intro loop ih iter self work dispatched r self' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none => rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact viewsEnvEq_refl self
  | some _ =>
    rcases bind_eq_ok h with ⟨⟨⟨_, _⟩, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, self1⟩, hps, h⟩
    have hpsF := pooled_store_viewsEnvEq hps
    have hf1 : ViewsEnvEq self self1 := viewsEnvEq_trans ⟨rfl, rfl⟩ hpsF
    rcases bind_eq_ok h with ⟨⟨_, work1⟩, _, h⟩
    rcases bind_eq_ok h with ⟨res, _, h⟩
    cases res with
    | Ok _ =>
      rcases bind_eq_ok h with ⟨dispatched1, _, h⟩
      exact viewsEnvEq_trans hf1 (ih iter1 self1 work1 dispatched1 r self' h)
    | Err _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨self2, hj, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      have hjF := join_abandoned_viewsEnvEq hj
      exact viewsEnvEq_trans hf1 (viewsEnvEq_trans ⟨rfl, rfl⟩ hjF)

private theorem dispatch_viewsEnvEq {T0 : Type}
    {inst : core.ops.function.FnMut T0 (Std.Usize × term.Terms × nbe.Store) parse.Work}
    {self self' : parse.Input} {workers : Std.Usize} {work : T0}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched) String}
    (h : parse.Input.dispatch inst self workers work = .ok (r, self')) :
    ViewsEnvEq self self' := by
  unfold parse.Input.dispatch at h
  exact dispatch_loop_viewsEnvEq inst _ self work _ r self' h

private theorem release_batch_env_pred {P : env.Environment → Prop}
    {self self' : parse.Input} {batch : parse.Batch}
    (hret : ∀ {e e' lease}, P e → env.Environment.retire_snapshot e lease = .ok e' → P e')
    (hP : P self.env)
    (h : parse.Input.release_batch self batch = .ok self') :
    P self'.env ∧ self'.views = self.views := by
  unfold parse.Input.release_batch at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨e, he, h⟩
  cases Result.ok_injective h
  exact ⟨hret hP he, rfl⟩

private theorem dispatch_batch_env_pred {P : env.Environment → Prop}
    {self self' : parse.Input} {p : Std.Usize × Std.Usize} {use_ns_lex : Bool}
    {r : core.result.Result ((alloc.vec.Vec parse.Dispatched) × parse.Batch)
      (error_ast.Error error.Diagnostic)}
    (hsnap : ∀ {e e' snap lease}, P e →
      env.Environment.snapshot_for_checking e = .ok ((snap, lease), e') → P e')
    (hret : ∀ {e e' lease}, P e → env.Environment.retire_snapshot e lease = .ok e' → P e')
    (hP : P self.env)
    (h : parse.Input.dispatch_batch self p use_ns_lex = .ok (r, self')) :
    P self'.env ∧ self'.views = self.views := by
  unfold parse.Input.dispatch_batch at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨⟨_, _⟩, e⟩, hs, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨self1, dispatched⟩, hdisp, h⟩
  have hPe : P e := hsnap hP hs
  have hf1 : ViewsEnvEq { self with env := e } self1 := by
    split at hdisp
    · rcases bind_eq_ok hdisp with ⟨⟨_, self2⟩, hd, hdisp⟩
      rcases Prod.mk.inj (Result.ok_injective hdisp) with ⟨rfl, -⟩
      have hdF := dispatch_viewsEnvEq hd
      exact viewsEnvEq_trans ⟨rfl, rfl⟩ hdF
    · rcases bind_eq_ok hdisp with ⟨_, _, hdisp⟩
      rcases bind_eq_ok hdisp with ⟨_, _, hdisp⟩
      rcases bind_eq_ok hdisp with ⟨_, _, hdisp⟩
      rcases bind_eq_ok hdisp with ⟨⟨_, self2⟩, hd, hdisp⟩
      rcases Prod.mk.inj (Result.ok_injective hdisp) with ⟨rfl, -⟩
      have hdF := dispatch_viewsEnvEq hd
      exact viewsEnvEq_trans ⟨rfl, rfl⟩ hdF
  rcases hf1 with ⟨hv1, he1⟩
  have hP1 : P self1.env := by rw [he1]; exact hPe
  cases dispatched with
  | Ok _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hP1, hv1⟩
  | Err _ =>
    rcases bind_eq_ok h with ⟨self2, hrel, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    obtain ⟨hP2, hv2⟩ := release_batch_env_pred hret hP1 hrel
    exact ⟨hP2, hv2.trans hv1⟩

private theorem settle_batch_loop_viewsEnvEq (b : parse.Batch) :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched)
      (self : parse.Input)
      (seen : alloc.vec.Vec Bool) (cc : Std.Usize) (okB : Bool)
      (earl pan : Option (Std.Usize × error_ast.Error error.Diagnostic))
      (self' : parse.Input) (seen' : alloc.vec.Vec Bool) (cc' : Std.Usize) (okB' : Bool)
      (earl' pan' : Option (Std.Usize × error_ast.Error error.Diagnostic)),
      parse.Input.settle_batch_loop iter self b seen cc okB earl pan =
        .ok (self', seen', cc', okB', earl', pan') →
      ViewsEnvEq self self' := by
  partial_induct parse.Input.settle_batch_loop
  intro loop ih iter self seen cc okB earl pan self' seen' cc' okB' earl' pan' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none => rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, -⟩; exact viewsEnvEq_refl self
  | some _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _, _, _, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨⟨o1, _⟩, _, h1⟩
    cases o1 with
    | none =>
      have hrec := ih iter1 _ _ cc false _ _ self' seen' cc' okB' earl' pan' h1
      exact viewsEnvEq_trans ⟨rfl, rfl⟩ hrec
    | some _ =>
      rcases bind_eq_ok h1 with ⟨_, _, h1⟩
      have hrec := ih iter1 _ _ _ okB _ _ self' seen' cc' okB' earl' pan' h1
      exact viewsEnvEq_trans ⟨rfl, rfl⟩ hrec

private theorem recheck_viewsEnvEq {self self' : parse.Input} {batch : parse.Batch}
    {seen : Slice Bool} {before : Std.Usize}
    {o : Option (error_ast.Error error.Diagnostic)}
    (h : parse.Input.recheck self batch seen before = .ok (o, self')) :
    ViewsEnvEq self self' := by
  unfold parse.Input.recheck at h
  rcases bind_eq_ok h with ⟨⟨⟨_, _⟩, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, self1⟩, hps, h⟩
  have hpsF := pooled_store_viewsEnvEq hps
  have hf1 : ViewsEnvEq self self1 := viewsEnvEq_trans ⟨rfl, rfl⟩ hpsF
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨res, _⟩, _, h⟩
  cases res with
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact hf1
  | Err _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact hf1

private theorem settle_batch_env_pred {P : env.Environment → Prop}
    {self self' : parse.Input}
    {dispatched : alloc.vec.Vec parse.Dispatched} {batch : parse.Batch}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hret : ∀ {e e' lease}, P e → env.Environment.retire_snapshot e lease = .ok e' → P e')
    (hP : P self.env)
    (h : parse.Input.settle_batch self dispatched batch = .ok (r, self')) :
    P self'.env ∧ self'.views = self.views := by
  unfold parse.Input.settle_batch at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨self1, seen1, cc1, ok1, earl, pan⟩, hloop, h1⟩
  have hf1 := settle_batch_loop_viewsEnvEq batch _ self _ _ _ _ _ _ _ _ _ _ _ hloop
  have finish : ∀ (s : parse.Input) (hr : ViewsEnvEq self1 s)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      (do
        let self2 ← parse.Input.release_batch s batch
        let (r0, c) ←
          core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1
            res self2.t
        Result.ok (r0, { self2 with t := c })) = .ok (r, self') →
      P self'.env ∧ self'.views = self.views := by
    intro s hr _ hm
    rcases bind_eq_ok hm with ⟨self2, hrel, hm⟩
    rcases bind_eq_ok hm with ⟨⟨_, _⟩, _, hm⟩
    rcases Prod.mk.inj (Result.ok_injective hm) with ⟨-, rfl⟩
    rcases viewsEnvEq_trans hf1 hr with ⟨hvS, heS⟩
    have hPS : P s.env := by rw [heS]; exact hP
    obtain ⟨hP2, hv2⟩ := release_batch_env_pred hret hPS hrel
    exact ⟨hP2, hv2.trans hvS⟩
  cases pan with
  | some _ => exact finish self1 (viewsEnvEq_refl self1) _ h1
  | none =>
    cases earl with
    | none =>
      cases ok1 with
      | true =>
        rcases if_eq_ok_fr h1 with ⟨_, h1⟩ | ⟨_, h1⟩
        · rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨⟨_, _⟩, _, h1⟩
          rcases if_eq_ok_fr h1 with ⟨_, h1⟩ | ⟨_, h1⟩
          · exact finish self1 (viewsEnvEq_refl self1) _ h1
          · rcases bind_eq_ok h1 with ⟨_, _, h1⟩
            exact finish self1 (viewsEnvEq_refl self1) _ h1
        · rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          exact finish self1 (viewsEnvEq_refl self1) _ h1
      | false =>
        rcases bind_eq_ok h1 with ⟨_, _, h1⟩
        exact finish self1 (viewsEnvEq_refl self1) _ h1
    | some p =>
      rcases p with ⟨err_idx, err⟩
      rcases if_eq_ok_fr h1 with ⟨_, h1⟩ | ⟨_, h1⟩
      · rcases if_eq_ok_fr h1 with ⟨_, h1⟩ | ⟨_, h1⟩
        · rcases bind_eq_ok h1 with ⟨⟨_, self2⟩, hrc, h1⟩
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          exact finish self2 (recheck_viewsEnvEq hrc) _ h1
        · exact finish self1 (viewsEnvEq_refl self1) _ h1
      · exact finish self1 (viewsEnvEq_refl self1) _ h1

private theorem release_ingest_tables_drop_bridge {self self' : parse.Input}
    (h : parse.Input.release_ingest_tables self = .ok self') :
    self'.views = self.views ∧
    env.Environment.drop_intern_for_checking self.env = .ok self'.env := by
  unfold parse.Input.release_ingest_tables at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨e, he, h⟩
  cases Result.ok_injective h
  exact ⟨rfl, he⟩

/-- `env.Environment.drop_intern_for_checking` leaves `names` and `name_keys` identically
unchanged. -/
theorem env_drop_intern_for_checking_arenas_eq {e e' : env.Environment}
    (h : env.Environment.drop_intern_for_checking e = .ok e') :
    e'.names = e.names ∧ e'.name_keys = e.name_keys := by
  unfold env.Environment.drop_intern_for_checking at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  exact ⟨rfl, rfl⟩

/-- `parse.Input.release_ingest_tables` preserves `views`, `env.names`, and `env.name_keys`
identically. -/
theorem parse_input_release_ingest_tables_env_arenas_eq {self self' : parse.Input}
    (h : parse.Input.release_ingest_tables self = .ok self') :
    self'.views = self.views ∧
    self'.env.names = self.env.names ∧
    self'.env.name_keys = self.env.name_keys := by
  obtain ⟨hv, hdrop⟩ := release_ingest_tables_drop_bridge h
  obtain ⟨hn, hk⟩ := env_drop_intern_for_checking_arenas_eq hdrop
  exact ⟨hv, hn, hk⟩

/-- `parse.Input.release_ingest_tables` preserves `views` and `env.names` identically. -/
theorem parse_input_release_ingest_tables_views_eq {self self' : parse.Input}
    (h : parse.Input.release_ingest_tables self = .ok self') :
    self'.views = self.views ∧ self'.env.names = self.env.names := by
  obtain ⟨hv, hn, _⟩ := parse_input_release_ingest_tables_env_arenas_eq h
  exact ⟨hv, hn⟩

private theorem dispatch_batch_env_pred_of_same
    {P : env.Environment → Prop}
    {self self0 self' : parse.Input} {budget : Std.Usize × Std.Usize} {use_ns_lex : Bool}
    {r : core.result.Result ((alloc.vec.Vec parse.Dispatched) × parse.Batch)
      (error_ast.Error error.Diagnostic)}
    (h : parse.Input.dispatch_batch self0 budget use_ns_lex = .ok (r, self'))
    (hsnap : ∀ {e e' snap lease}, P e →
      env.Environment.snapshot_for_checking e = .ok ((snap, lease), e') → P e')
    (hret : ∀ {e e' lease}, P e →
      env.Environment.retire_snapshot e lease = .ok e' → P e')
    (hP : P self.env)
    (he : self0.env = self.env) (hv : self0.views = self.views) :
    P self'.env ∧ self'.views = self.views := by
  have hP0 : P self0.env := by rw [he]; exact hP
  obtain ⟨hP', hv'⟩ := dispatch_batch_env_pred hsnap hret hP0 h
  exact ⟨hP', hv'.trans hv⟩

/-- Generic environment-predicate preservation across `parse.Input.check_queued_with_order`, on
either inner reply. Any predicate `P : env.Environment → Prop` closed under
`snapshot_for_checking` and `retire_snapshot` is preserved together with `self'.views = self.views`. -/
theorem parse_input_check_queued_with_order_env_pred
    {P : env.Environment → Prop}
    {self self' : parse.Input} {budget : Std.Usize × Std.Usize} {use_ns_lex : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hsnap : ∀ {e e' snap lease}, P e →
      env.Environment.snapshot_for_checking e = .ok ((snap, lease), e') → P e')
    (hret : ∀ {e e' lease}, P e →
      env.Environment.retire_snapshot e lease = .ok e' → P e')
    (hP : P self.env)
    (h : parse.Input.check_queued_with_order self budget use_ns_lex = .ok (r, self')) :
    P self'.env ∧ self'.views = self.views := by
  unfold parse.Input.check_queued_with_order at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  split at h
  · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact ⟨hP, rfl⟩
  · unfold parse.Input.guarded at h
    rcases bind_eq_ok h with ⟨⟨_, self1⟩, hcall, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    unfold parse.Input.check_queued_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleMut2InputResultTupleErrorDiagnostic
      parse.Input.check_queued_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleMut2InputResultTupleErrorDiagnostic.call_once at hcall
    dsimp only at hcall
    rcases bind_eq_ok hcall with ⟨⟨rd, self2⟩, hdb, hcall⟩
    obtain ⟨hP2, hv2⟩ := dispatch_batch_env_pred_of_same hdb hsnap hret hP rfl rfl
    cases rd with
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective hcall) with ⟨-, rfl⟩
      exact ⟨hP2, hv2⟩
    | Ok _ =>
      obtain ⟨hP3, hv3⟩ := settle_batch_env_pred hret hP2 hcall
      exact ⟨hP3, hv3.trans hv2⟩

/-- Generic environment-predicate preservation across `parse.Input.flush_with_order`, on either
inner reply. -/
theorem parse_input_flush_with_order_env_pred
    {P : env.Environment → Prop}
    {self self' : parse.Input} {use_ns_lex : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hsnap : ∀ {e e' snap lease}, P e →
      env.Environment.snapshot_for_checking e = .ok ((snap, lease), e') → P e')
    (hret : ∀ {e e' lease}, P e →
      env.Environment.retire_snapshot e lease = .ok e' → P e')
    (hP : P self.env)
    (h : parse.Input.flush_with_order self use_ns_lex = .ok (r, self')) :
    P self'.env ∧ self'.views = self.views := by
  unfold parse.Input.flush_with_order at h
  rcases bind_eq_ok h with ⟨rt, _, h⟩
  cases rt with
  | Err _ => rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact ⟨hP, rfl⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, self1⟩, hcq, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    obtain ⟨hP1, hv1⟩ := parse_input_check_queued_with_order_env_pred hsnap hret hP hcq
    unfold parse.transaction.Input.transaction_result at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    split at h <;> (rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact ⟨hP1, hv1⟩)

/-- Generic environment-predicate preservation across `parse.Input.flush`, on either inner reply. -/
theorem parse_input_flush_env_pred
    {P : env.Environment → Prop}
    {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hsnap : ∀ {e e' snap lease}, P e →
      env.Environment.snapshot_for_checking e = .ok ((snap, lease), e') → P e')
    (hret : ∀ {e e' lease}, P e →
      env.Environment.retire_snapshot e lease = .ok e' → P e')
    (hP : P self.env)
    (h : parse.Input.flush self = .ok (r, self')) :
    P self'.env ∧ self'.views = self.views := by
  unfold parse.Input.flush at h
  exact parse_input_flush_with_order_env_pred hsnap hret hP h

private theorem release_ingest_tables_env_pred_of_same
    {P : env.Environment → Prop} {self self0 self1 : parse.Input}
    (hrel : parse.Input.release_ingest_tables self0 = .ok self1)
    (hdrop : ∀ {e e'}, P e → env.Environment.drop_intern_for_checking e = .ok e' → P e')
    (hP : P self.env)
    (he : self0.env = self.env) (hv : self0.views = self.views) :
    P self1.env ∧ self1.views = self.views := by
  have hP0 : P self0.env := by rw [he]; exact hP
  obtain ⟨hv1, hd1⟩ := release_ingest_tables_drop_bridge hrel
  exact ⟨hdrop hP0 hd1, hv1.trans hv⟩

private theorem flush_with_order_env_pred_of_same
    {P : env.Environment → Prop} {self self0 self' : parse.Input} {monotonic_deps : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.flush_with_order self0 monotonic_deps = .ok (r, self'))
    (hsnap : ∀ {e e' snap lease}, P e →
      env.Environment.snapshot_for_checking e = .ok ((snap, lease), e') → P e')
    (hret : ∀ {e e' lease}, P e →
      env.Environment.retire_snapshot e lease = .ok e' → P e')
    (hP : P self.env)
    (he : self0.env = self.env) (hv : self0.views = self.views) :
    P self'.env ∧ self'.views = self.views := by
  have hP0 : P self0.env := by rw [he]; exact hP
  obtain ⟨hP', hv'⟩ := parse_input_flush_with_order_env_pred hsnap hret hP0 h
  exact ⟨hP', hv'.trans hv⟩

private theorem finish_read_ok_env_pred
    {P : env.Environment → Prop}
    {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {metadata_seen drop_ingest prev_import_hints monotonic_deps : Bool}
    (hsnap : ∀ {e e' snap lease}, P e →
      env.Environment.snapshot_for_checking e = .ok ((snap, lease), e') → P e')
    (hret : ∀ {e e' lease}, P e →
      env.Environment.retire_snapshot e lease = .ok e' → P e')
    (hdrop : ∀ {e e'}, P e →
      env.Environment.drop_intern_for_checking e = .ok e' → P e')
    (hP : P self.env)
    (h : parse.Input.finish_read self (.Ok ()) metadata_seen drop_ingest
      prev_import_hints monotonic_deps = .ok (r, self')) :
    P self'.env ∧ self'.views = self.views := by
  cases metadata_seen with
  | true =>
    unfold parse.Input.finish_read at h
    simp only [↓reduceIte] at h
    rcases bind_eq_ok h with ⟨nm, _, h⟩
    cases drop_ingest with
    | true =>
      simp only [↓reduceIte] at h
      rcases bind_eq_ok h with ⟨self1, hrel, h⟩
      obtain ⟨hP1, hv1⟩ := release_ingest_tables_env_pred_of_same hrel hdrop hP rfl rfl
      obtain ⟨hP', hv'⟩ := parse_input_flush_with_order_env_pred hsnap hret hP1 h
      exact ⟨hP', hv'.trans hv1⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact flush_with_order_env_pred_of_same h hsnap hret hP rfl rfl
  | false =>
    unfold parse.Input.finish_read at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hP, rfl⟩

private theorem finish_read_err_env_pred
    {P : env.Environment → Prop}
    {self self' : parse.Input} {err : error_ast.Error error.Diagnostic}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {metadata_seen drop_ingest prev_import_hints monotonic_deps : Bool}
    (hsnap : ∀ {e e' snap lease}, P e →
      env.Environment.snapshot_for_checking e = .ok ((snap, lease), e') → P e')
    (hret : ∀ {e e' lease}, P e →
      env.Environment.retire_snapshot e lease = .ok e' → P e')
    (hdrop : ∀ {e e'}, P e →
      env.Environment.drop_intern_for_checking e = .ok e' → P e')
    (hP : P self.env)
    (h : parse.Input.finish_read self (.Err err) metadata_seen drop_ingest
      prev_import_hints monotonic_deps = .ok (r, self')) :
    P self'.env ∧ self'.views = self.views := by
  unfold parse.Input.finish_read at h
  rcases bind_eq_ok h with ⟨sm, _, h⟩
  rcases bind_eq_ok h with ⟨b, _, h⟩
  split at h
  · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hP, rfl⟩
  · rcases bind_eq_ok h with ⟨self1, hself1, h⟩
    have h1 : P self1.env ∧ self1.views = self.views := by
      cases drop_ingest with
      | true =>
        simp only [↓reduceIte] at hself1
        exact release_ingest_tables_env_pred_of_same hself1 hdrop hP rfl rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hself1
        cases Result.ok_injective hself1
        exact ⟨hP, rfl⟩
    rcases h1 with ⟨hP1, hv1⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨r1, self2⟩, hcq, h⟩
    obtain ⟨hP2, hv2⟩ := parse_input_check_queued_with_order_env_pred hsnap hret hP1 hcq
    cases r1 with
    | Ok _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨hP2, hv2.trans hv1⟩
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨hP2, hv2.trans hv1⟩

/-- Generic environment-predicate preservation across `parse.Input.finish_read`, on either inner
reply. Any predicate `P : env.Environment → Prop` closed under `snapshot_for_checking`,
`retire_snapshot`, and `drop_intern_for_checking` is preserved together with
`self'.views = self.views`. -/
theorem parse_input_finish_read_env_pred
    {P : env.Environment → Prop}
    {self self' : parse.Input}
    {read_result r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {metadata_seen drop_ingest prev_import_hints monotonic_deps : Bool}
    (hsnap : ∀ {e e' snap lease}, P e →
      env.Environment.snapshot_for_checking e = .ok ((snap, lease), e') → P e')
    (hret : ∀ {e e' lease}, P e →
      env.Environment.retire_snapshot e lease = .ok e' → P e')
    (hdrop : ∀ {e e'}, P e →
      env.Environment.drop_intern_for_checking e = .ok e' → P e')
    (hP : P self.env)
    (h : parse.Input.finish_read self read_result metadata_seen drop_ingest
      prev_import_hints monotonic_deps = .ok (r, self')) :
    P self'.env ∧ self'.views = self.views := by
  cases read_result with
  | Ok u =>
    cases u
    exact finish_read_ok_env_pred hsnap hret hdrop hP h
  | Err _ =>
    exact finish_read_err_env_pred hsnap hret hdrop hP h

private def QueueEnvInv (e0 e : env.Environment) : Prop :=
  SessionArenaWF alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e.names ∧
  SessionArenaWF env.NameKey.Insts.Leap_kernelStoragePageRecord e.name_keys ∧
  SessionArenaFlatOK e.names ∧ SessionArenaFlatOK e.name_keys ∧
  sessionArenaLen e.names = sessionArenaLen e0.names ∧
  e.name_intern = e0.name_intern ∧ e.compact_name_intern = e0.compact_name_intern

private theorem queueEnvInv_snap (w64 : System.Platform.numBits = 64) {e0 e e' : env.Environment}
    {snap : alloc.sync.Arc env.Environment} {lease : env.SnapshotLease}
    (hP : QueueEnvInv e0 e)
    (h : env.Environment.snapshot_for_checking e = .ok ((snap, lease), e')) :
    QueueEnvInv e0 e' := by
  rcases hP with ⟨hn, hk, hfn, hfk, hln, hni, hcni⟩
  rcases env_snapshot_for_checking_session_wf w64 hn hk hfn hfk h with
    ⟨hn', hk', hfn', hfk', hln', _, hni', hcni', _⟩
  exact ⟨hn', hk', hfn', hfk', hln'.trans hln, hni'.trans hni, hcni'.trans hcni⟩

private theorem queueEnvInv_ret {e0 e e' : env.Environment} {lease : env.SnapshotLease}
    (hP : QueueEnvInv e0 e)
    (h : env.Environment.retire_snapshot e lease = .ok e') :
    QueueEnvInv e0 e' := by
  rcases hP with ⟨hn, hk, hfn, hfk, hln, hni, hcni⟩
  rcases env_retire_snapshot_session_wf hn hk hfn hfk h with
    ⟨hn', hk', hfn', hfk', hln', _, hni', hcni', _⟩
  exact ⟨hn', hk', hfn', hfk', hln'.trans hln, hni'.trans hni, hcni'.trans hcni⟩

/-- `parse.Input.check_queued_with_order` preserves `views`, `sessionArenaLen env.names`,
`env.name_intern`, and `env.compact_name_intern` on either inner reply. -/
theorem parse_input_check_queued_with_order_views_len (w64 : System.Platform.numBits = 64)
    {self self' : parse.Input} {budget : Std.Usize × Std.Usize} {use_ns_lex : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : parse.Input.check_queued_with_order self budget use_ns_lex = .ok (r, self')) :
    self'.views = self.views ∧
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
    self'.env.name_intern = self.env.name_intern ∧
    self'.env.compact_name_intern = self.env.compact_name_intern := by
  have hP0 : QueueEnvInv self.env self.env := ⟨hwf.1, hwf.2.1, hfn, hfk, rfl, rfl, rfl⟩
  obtain ⟨⟨_, _, _, _, hln, hni, hcni⟩, hv⟩ :=
    parse_input_check_queued_with_order_env_pred (P := QueueEnvInv self.env)
      (queueEnvInv_snap w64) queueEnvInv_ret hP0 h
  exact ⟨hv, hln, hni, hcni⟩

/-- `parse.Input.flush_with_order` preserves `views`, `sessionArenaLen env.names`,
`env.name_intern`, and `env.compact_name_intern` on either inner reply. -/
theorem parse_input_flush_with_order_views_len (w64 : System.Platform.numBits = 64)
    {self self' : parse.Input} {use_ns_lex : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : parse.Input.flush_with_order self use_ns_lex = .ok (r, self')) :
    self'.views = self.views ∧
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
    self'.env.name_intern = self.env.name_intern ∧
    self'.env.compact_name_intern = self.env.compact_name_intern := by
  have hP0 : QueueEnvInv self.env self.env := ⟨hwf.1, hwf.2.1, hfn, hfk, rfl, rfl, rfl⟩
  obtain ⟨⟨_, _, _, _, hln, hni, hcni⟩, hv⟩ :=
    parse_input_flush_with_order_env_pred (P := QueueEnvInv self.env)
      (queueEnvInv_snap w64) queueEnvInv_ret hP0 h
  exact ⟨hv, hln, hni, hcni⟩

private theorem release_ingest_tables_of_same_fields {self self0 self1 : parse.Input}
    (hrel : parse.Input.release_ingest_tables self0 = .ok self1)
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (he : self0.env = self.env) (hcl : self0.clique = self.clique)
    (hn : self0.names = self.names) (hv : self0.views = self.views) :
    SessionCoreWF self1 ∧
    SessionArenaFlatOK self1.env.names ∧ SessionArenaFlatOK self1.env.name_keys ∧
    self1.clique = self.clique ∧ self1.env.written = self.env.written ∧
    self1.views = self.views ∧
    sessionArenaLen self1.env.names = sessionArenaLen self.env.names := by
  have hwf0 := sessionCoreWF_of_same_fields hwf he hcl hn hv
  have hfn0 : SessionArenaFlatOK self0.env.names := by rw [he]; exact hfn
  have hfk0 : SessionArenaFlatOK self0.env.name_keys := by rw [he]; exact hfk
  rcases parse_input_release_ingest_tables_lifecycle_wf hwf0 hfn0 hfk0 hrel with
    ⟨hwf1, hfn1, hfk1, hln1, hcl1, hw1, _, _⟩
  obtain ⟨hv1, _⟩ := parse_input_release_ingest_tables_views_eq hrel
  exact ⟨hwf1, hfn1, hfk1, hcl1.trans hcl, by rw [hw1, he], hv1.trans hv, by rw [hln1, he]⟩

private theorem flush_with_order_of_same_fields (w64 : System.Platform.numBits = 64)
    {self self0 self' : parse.Input} {monotonic_deps : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.flush_with_order self0 monotonic_deps = .ok (r, self'))
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (he : self0.env = self.env) (hcl : self0.clique = self.clique)
    (hn : self0.names = self.names) (hv : self0.views = self.views) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written ∧
    self'.views = self.views ∧
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names := by
  have hwf0 := sessionCoreWF_of_same_fields hwf he hcl hn hv
  have hfn0 : SessionArenaFlatOK self0.env.names := by rw [he]; exact hfn
  have hfk0 : SessionArenaFlatOK self0.env.name_keys := by rw [he]; exact hfk
  rcases parse_input_flush_with_order_session_wf w64 hwf0 hfn0 hfk0 h with
    ⟨hwf', hfn', hfk', hcl', hw'⟩
  obtain ⟨hv', hln', _, _⟩ := parse_input_flush_with_order_views_len w64 hwf0 hfn0 hfk0 h
  exact ⟨hwf', hfn', hfk', hcl'.trans hcl, by rw [hw', he], hv'.trans hv, by rw [hln', he]⟩

/-- Normal-return preservation of `SessionCoreWF`, `SessionArenaFlatOK`, `clique`,
`env.written`, `views` (hence `views.copies`, `views.copy_of`, `views.minted`), and
`sessionArenaLen env.names` across `parse.Input.finish_read`. -/
theorem parse_input_finish_read_session_wf (w64 : System.Platform.numBits = 64)
    {self self' : parse.Input}
    {read_result r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {metadata_seen drop_ingest prev_import_hints monotonic_deps : Bool}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : parse.Input.finish_read self read_result metadata_seen drop_ingest
      prev_import_hints monotonic_deps = .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written ∧
    self'.views = self.views ∧
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names := by
  cases read_result with
  | Ok u =>
    cases u
    cases metadata_seen with
    | true =>
      unfold parse.Input.finish_read at h
      simp only [↓reduceIte] at h
      rcases bind_eq_ok h with ⟨nm, _, h⟩
      cases drop_ingest with
      | true =>
        simp only [↓reduceIte] at h
        rcases bind_eq_ok h with ⟨self1, hrel, h⟩
        rcases release_ingest_tables_of_same_fields hrel hwf hfn hfk rfl rfl rfl rfl with
          ⟨hwf1, hfn1, hfk1, hcl1, hw1, hv1, hln1⟩
        rcases parse_input_flush_with_order_session_wf w64 hwf1 hfn1 hfk1 h with
          ⟨hwf', hfn', hfk', hcl', hw'⟩
        obtain ⟨hv', hln', _, _⟩ := parse_input_flush_with_order_views_len w64 hwf1 hfn1 hfk1 h
        exact ⟨hwf', hfn', hfk', hcl'.trans hcl1, hw'.trans hw1, hv'.trans hv1, hln'.trans hln1⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact flush_with_order_of_same_fields w64 h hwf hfn hfk rfl rfl rfl rfl
    | false =>
      unfold parse.Input.finish_read at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨sessionCoreWF_of_same_fields hwf rfl rfl rfl rfl, hfn, hfk, rfl, rfl, rfl, rfl⟩
  | Err _ =>
    unfold parse.Input.finish_read at h
    rcases bind_eq_ok h with ⟨sm, _, h⟩
    rcases bind_eq_ok h with ⟨b, _, h⟩
    split at h
    · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨sessionCoreWF_of_same_fields hwf rfl rfl rfl rfl, hfn, hfk, rfl, rfl, rfl, rfl⟩
    · rcases bind_eq_ok h with ⟨self1, hself1, h⟩
      have h1 : SessionCoreWF self1 ∧ SessionArenaFlatOK self1.env.names ∧
          SessionArenaFlatOK self1.env.name_keys ∧
          self1.clique = self.clique ∧ self1.env.written = self.env.written ∧
          self1.views = self.views ∧
          sessionArenaLen self1.env.names = sessionArenaLen self.env.names := by
        cases drop_ingest with
        | true =>
          simp only [↓reduceIte] at hself1
          exact release_ingest_tables_of_same_fields hself1 hwf hfn hfk rfl rfl rfl rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hself1
          cases Result.ok_injective hself1
          exact ⟨sessionCoreWF_of_same_fields hwf rfl rfl rfl rfl, hfn, hfk, rfl, rfl, rfl, rfl⟩
      rcases h1 with ⟨hwf1, hfn1, hfk1, hcl1, hw1, hv1, hln1⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨⟨r1, self2⟩, hcq, h⟩
      rcases parse_input_check_queued_with_order_session_wf w64 hwf1 hfn1 hfk1 hcq with
        ⟨hwf2, hfn2, hfk2, hcl2, hw2⟩
      obtain ⟨hv2, hln2, _, _⟩ := parse_input_check_queued_with_order_views_len w64 hwf1 hfn1 hfk1 hcq
      cases r1 with
      | Ok _ =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact ⟨hwf2, hfn2, hfk2, hcl2.trans hcl1, hw2.trans hw1, hv2.trans hv1, hln2.trans hln1⟩
      | Err _ =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact ⟨hwf2, hfn2, hfk2, hcl2.trans hcl1, hw2.trans hw1, hv2.trans hv1, hln2.trans hln1⟩

/-- Explicit views-copies frame projection of `parse_input_finish_read_session_wf`:
preserves `views.copies`, `views.copy_of`, `views.minted`, and nondecreasing
`sessionArenaLen env.names`. -/
theorem parse_input_finish_read_views_copies_frame (w64 : System.Platform.numBits = 64)
    {self self' : parse.Input}
    {read_result r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {metadata_seen drop_ingest prev_import_hints monotonic_deps : Bool}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : parse.Input.finish_read self read_result metadata_seen drop_ingest
      prev_import_hints monotonic_deps = .ok (r, self')) :
    self'.views.copies = self.views.copies ∧
    self'.views.copy_of = self.views.copy_of ∧
    self'.views.minted = self.views.minted ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names := by
  obtain ⟨_, _, _, _, _, hv, hln⟩ := parse_input_finish_read_session_wf w64 hwf hfn hfk h
  exact ⟨congrArg parse.views.ModuleViews.copies hv,
    congrArg parse.views.ModuleViews.copy_of hv,
    congrArg parse.views.ModuleViews.minted hv,
    Nat.le_of_eq hln.symm⟩

end LeapRefinement.Reader.SessionFinishRead
