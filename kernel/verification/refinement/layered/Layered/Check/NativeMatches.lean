import Layered.Check.EngineWorld
import Layered.Check.NativeFrame

/-!
# Native Matching on an Agreeing Store

`native::matches` walks the declarations reachable from a name in a reference package, matching each
against the environment's declaration of the same name. A run that accepts reads the term store
only at handles reachable from the matched declarations, resolves names to declarations that are
present, and reads name keys only at occupied cells; so it accepts again on a store and an
environment that agree with the original on those reads.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

theorem bind_of_ok {α β : Type} {x : Result α} {v : α} {f : α → Result β} (hx : x = ok v) :
    (x >>= f) = f v := by
  rw [hx]
  exact bind_ok v f

/-- The dependency loop of `matches`, named apart for its replay. -/
noncomputable def depPushReplay := native.matches_loop0_loop0

/-- The dependency loop of `matches` only queues the matcher's dependencies: its answer does not
read the term store, the environment or the matchers it is handed. -/
theorem dep_push_frame {r t env1 context nm root visited members n paired n1 paired1 actual_name text a d
    actual t1 e c r1 hs hs1 s s1 d1 m s2 s3 t2 e1 c1 r2 s4 s5}
    {t' env1' t1' e' m' t2' e1' context' c' c1'} :
    ∀ iter todo x,
      native.matches_loop0_loop0 iter r t env1 context nm root todo visited members n paired n1 paired1
        actual_name text a d actual t1 e c r1 hs hs1 s s1 d1 m s2 s3 t2 e1 c1 r2 s4 s5 = ok x →
      depPushReplay iter r t' env1' context' nm root todo visited members n paired n1 paired1
        actual_name text a d actual t1' e' c' r1 hs hs1 s s1 d1 m' s2 s3 t2' e1' c1' r2 s4 s5 = ok x := by
  partial_induct native.matches_loop0_loop0
  intro loop ih iter todo x h
  unfold depPushReplay
  rw [native.matches_loop0_loop0.eq_def]
  obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
  rw [hn, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair] at h ⊢
  cases o with
  | none => exact h
  | some p =>
    obtain ⟨b, a1⟩ := p
    obtain ⟨todo1, hp, h⟩ := bind_eq_ok h
    exact (bind_of_ok hp).trans (ih iter1 todo1 x h)

#print axioms dep_push_frame

/-- The group loop of `matches`, named apart for its replay. -/
noncomputable def groupPushReplay := native.matches_loop0_loop1

/-- The group loop of `matches` only queues the group's other members. -/
theorem group_push_frame {r t env1 context nm root visited members n paired n1 paired1 actual_name text a d
    actual t1 e c r1 hs hs1 s s1 d1 group m s2 s3 t2 e1 c1 r2 s4 s5}
    {t' env1' t1' e' m' t2' e1' context' c' c1'} :
    ∀ todo gi x,
      native.matches_loop0_loop1 r t env1 context nm root todo visited members n paired n1 paired1
        actual_name text a d actual t1 e c r1 hs hs1 s s1 d1 group gi m s2 s3 t2 e1 c1 r2 s4 s5 = ok x →
      groupPushReplay r t' env1' context' nm root todo visited members n paired n1 paired1
        actual_name text a d actual t1' e' c' r1 hs hs1 s s1 d1 group gi m' s2 s3 t2' e1' c1' r2 s4 s5 = ok x := by
  partial_induct native.matches_loop0_loop1
  intro loop ih todo gi x h
  unfold groupPushReplay
  rw [native.matches_loop0_loop1.eq_def]
  dsimp only at h ⊢
  split at h
  · rename_i hlt
    simp only [hlt, ↓reduceIte]
    obtain ⟨g, hg, h⟩ := bind_eq_ok h
    simp only [hg, bind_ok]
    obtain ⟨todo1, hp, h⟩ := bind_eq_ok h
    simp only [hp, bind_ok]
    obtain ⟨gi1, hgi, h⟩ := bind_eq_ok h
    simp only [hgi, bind_ok]
    exact ih todo1 gi1 x h
  · rename_i hlt
    simp only [hlt, ↓reduceIte]
    exact h

#print axioms group_push_frame

theorem opt_u32_ne_false {o : Option U32} {x : U32}
    (h : core.cmp.PartialEq.ne.trait_default (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU32)
      o (some x) = ok false) : o = some x := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  have hc' : c = true := by simpa using (Result.ok_injective h)
  subst hc'
  cases o <;> simp_all [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqU32.eq]

set_option hygiene false in
/-- A run whose step result `s4` is a rejection does not accept. -/
local macro "reject4" : tactic => `(tactic| (
  cases Result.ok_injective hs4; simp only at hs1; cases Result.ok_injective hs1
  simp only at hs2; cases Result.ok_injective hs2; simp at h))

set_option hygiene false in
/-- A run whose candidate result `s5` is a rejection does not accept. -/
local macro "reject5" : tactic => `(tactic| (
  cases Result.ok_injective hs5; simp only at hs4; reject4))

/-- The step of the main loop of `matches` that resolves an unpaired reference name answers the same
over an environment that keeps the resolutions, unless it fails to resolve. -/
theorem unpaired_stage_frame {evs evt : env.Environment}
    {ctx ctxt : synthetic.Context}
    (hres : ∀ text m, synthetic.resolve evs ctx text = ok (some m) → synthetic.resolve evt ctxt text = ok (some m))
    (r : native.Reference) (members : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (n : U32) (ret1 : alloc.vec.Vec (U32 × Option U32))
    (visited1 : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)
    (s : (alloc.vec.Vec (U32 × Option U32) × Option U32 × U32) ⊕
      (Unit ⊕ (alloc.vec.Vec (U32 × Option U32) ×
        std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)))
    (h : (do
        let b ← std.collections.hash.set.HashSet.contains core.cmp.EqU32 U32.Insts.CoreHashHash
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (core.borrow.Borrow.Blanket U32)
          U32.Insts.CoreHashHash core.cmp.EqU32 members n
        if b then Result.ok (Sum.inr (Sum.inr (ret1, visited1)))
        else do
          let a ← env.Environment.impl.names r.input.env
          let i ← lift (UScalar.cast .Usize n)
          let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
          let s1 ← lift (alloc.sync.Arc.deref a1)
          let o1 ← synthetic.resolve evs ctx s1
          match o1 with
          | none => Result.ok (Sum.inr (Sum.inl ()))
          | some a2 => Result.ok (Sum.inl (ret1, none, a2))) = Result.ok s)
    (hne : s ≠ Sum.inr (Sum.inl ())) :
    (do
        let b ← std.collections.hash.set.HashSet.contains core.cmp.EqU32 U32.Insts.CoreHashHash
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (core.borrow.Borrow.Blanket U32)
          U32.Insts.CoreHashHash core.cmp.EqU32 members n
        if b then Result.ok (Sum.inr (Sum.inr (ret1, visited1)))
        else do
          let a ← env.Environment.impl.names r.input.env
          let i ← lift (UScalar.cast .Usize n)
          let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
          let s1 ← lift (alloc.sync.Arc.deref a1)
          let o1 ← synthetic.resolve evt ctxt s1
          match o1 with
          | none => Result.ok (Sum.inr (Sum.inl ()))
          | some a2 => Result.ok (Sum.inl (ret1, none, a2))) = Result.ok s := by
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  simp only [hb, bind_ok]
  rcases b with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h ⊢
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    simp only [ha, bind_ok]
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    simp only [ha1, bind_ok]
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    rcases o1 with _ | a2
    · exact absurd (Result.ok_injective h).symm hne
    · simp only [hres _ _ ho1, bind_ok]
      exact h
  · simp only [↓reduceIte] at h ⊢
    exact h

/-- The main loop of `matches`, named apart for its replay. -/
noncomputable def matchesLoopReplay := native.matches_loop0

/-- What a declaration of the environment offers `Match::expr` and `Match::kind`: its type, its value
and its recursor rules' right-hand sides are compared handles. -/
def DeclHandles (P : U32 → Prop) (d : env.Decl) : Prop :=
  P d.ty ∧ (∀ v hints, d.kind = .Definition v hints → P v) ∧
    ∀ np ni nm nmin rules kk ind, d.kind = .Recursor np ni nm nmin rules kk ind → ∀ r ∈ rules.val, P r.rhs

/-- An accepting run of the main loop of `matches` accepts again on a term store agreeing on the
handles of the environment's declarations, over an environment that keeps the resolutions and
declarations the run reads and whose name keys extend. -/
theorem matches_loop_frame {ts tt : term.Terms} {evs evt : env.Environment}
    {ctx ctxt : synthetic.Context} {P Q : U32 → Prop}
    (hP : NodesAgree P Q ts tt) (hQ : LevelsAgree Q ts tt)
    (hK : IndexExtends evs.name_keys evt.name_keys)
    (hres : ∀ text m, synthetic.resolve evs ctx text = ok (some m) → synthetic.resolve evt ctxt text = ok (some m))
    (hdecl : ∀ n d, lookupDeclInMap evs.decls n = ok (some d) → lookupDeclInMap evt.decls n = ok (some d))
    (hPd : ∀ n d, lookupDeclInMap evs.decls n = ok (some d) → DeclHandles P d)
    {visited : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global} :
    ∀ ret r t env1 context nm root visited1 members,
      native.matches_loop0 visited ret r t env1 context nm root visited1 members = ok (Sum.inl ()) →
      t = ts → env1 = evs → context = ctx →
      matchesLoopReplay visited ret r tt evt ctxt nm root visited1 members = ok (Sum.inl ()) := by
  partial_induct native.matches_loop0
  intro loop ih ret r t env1 context nm root visited1 members h ht he hc
  subst t env1 context
  unfold matchesLoopReplay
  rw [native.matches_loop0.eq_def]
  obtain ⟨⟨o, ret1⟩, hpop, h⟩ := bind_eq_ok h
  simp only [hpop, bind_ok, Aeneas.Std.uncurry_apply_pair] at h ⊢
  cases o with
  | none => exact h
  | some p =>
  obtain ⟨n, paired⟩ := p
  simp only at h ⊢
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  have hsne : s ≠ Sum.inr (Sum.inl ()) := by
    rintro rfl
    simp only at hs1
    cases Result.ok_injective hs1
    simp only at hs2
    cases Result.ok_injective hs2
    simp at h
  simp only [Aeneas.Std.uncurry_apply_pair] at h ⊢
  refine (bind_of_ok (v := s) ?hsT).trans ?_
  case hsT =>
    clear h hs1 hs2
    cases paired with
    | some a => exact hs
    | none => exact unpaired_stage_frame hres _ _ _ _ _ _ hs hsne
  cases s with
  | inr s' =>
    rcases s' with ⟨⟩ | p1
    · exact absurd rfl hsne
    simp only at hs1 ⊢
    cases Result.ok_injective hs1
    simp only at hs2
    cases Result.ok_injective hs2
    obtain ⟨todo, visited2⟩ := p1
    simp only at h ⊢
    have hih := ih _ _ _ _ _ _ _ _ _ h rfl rfl rfl
    unfold matchesLoopReplay at hih
    simp only [bind_ok]
    exact hih
  | inl t1 =>
  obtain ⟨todo, paired1, actual_name⟩ := t1
  dsimp only at hs1 ⊢
  obtain ⟨⟨b, visited2⟩, hins, hs1⟩ := bind_eq_ok hs1
  simp only [hins, bind_ok, Aeneas.Std.uncurry_apply_pair] at hs1 ⊢
  rcases b with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
    cases Result.ok_injective hs1
    simp only at hs2
    cases Result.ok_injective hs2
    simp only at h ⊢
    have hih := ih _ _ _ _ _ _ _ _ _ h rfl rfl rfl
    unfold matchesLoopReplay at hih
    simp only [bind_ok]
    exact hih
  simp only [↓reduceIte, lift, alloc.sync.Arc.as_ref, bind_ok] at hs1 ⊢
  obtain ⟨a, ha, hs1⟩ := bind_eq_ok hs1
  simp only [ha, bind_ok]
  obtain ⟨text, htext, hs1⟩ := bind_eq_ok hs1
  simp only [htext, bind_ok]
  obtain ⟨b1, hb1, hs1⟩ := bind_eq_ok hs1
  simp only [hb1, bind_ok]
  obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
  obtain ⟨s4, hs4, hs1⟩ := bind_eq_ok hs1
  rcases b1 with _ | _
  on_goal 2 =>
    simp only [↓reduceIte] at hs3 ⊢
    obtain ⟨o1, ho1, hs3a⟩ := bind_eq_ok hs3
    obtain ⟨b2, hb2, hs3b⟩ := bind_eq_ok hs3a
    clear hs3 hs3a
    rcases b2 with _ | _
    on_goal 2 =>
      simp only [↓reduceIte] at hs3b
      cases Result.ok_injective hs3b
      simp only at hs4
      reject4
    obtain rfl := opt_u32_ne_false hb2
    simp only [hres _ _ ho1, hb2, bind_ok, Bool.false_eq_true, ↓reduceIte]
    cases Result.ok_injective hs3b
  on_goal 1 =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs3 ⊢
    cases Result.ok_injective hs3
  all_goals
    obtain ⟨⟨u, members1⟩, hm, hs4⟩ := bind_eq_ok hs4
    simp only [Aeneas.Std.uncurry_apply_pair] at hs4
    obtain ⟨oe, hoe, hs4⟩ := bind_eq_ok hs4
    rcases oe with _ | expected
    · reject4
    simp only [env.Environment.impl.decls, bind_ok] at hs4
    obtain ⟨o2, ho2, hs4⟩ := bind_eq_ok hs4
    rcases o2 with _ | actual
    · reject4
    have ho2' : storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
        (alloc.sync.Arc.deref evt.decls) actual_name = ok (some actual) := hdecl _ _ ho2
    obtain ⟨hPty, hPdef, hPrec⟩ := hPd _ _ ho2
    obtain ⟨s5, hs5, hs4⟩ := bind_eq_ok hs4
    split at hs5
    · reject5
    rename_i hne
    split at hs5
    · reject5
    rename_i hu
    split at hs5
    · reject5
    rename_i hpa
    obtain ⟨b2, hb2, hs5⟩ := bind_eq_ok hs5
    rcases b2 with _ | _
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs5
      reject5
    simp only [↓reduceIte] at hs5
    obtain ⟨⟨b3, matcher⟩, hex, hs5⟩ := bind_eq_ok hs5
    simp only [Aeneas.Std.uncurry_apply_pair] at hs5
    rcases b3 with _ | _
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs5
      reject5
    simp only [↓reduceIte] at hs5
    obtain ⟨⟨b4, matcher1⟩, hk, hs5⟩ := bind_eq_ok hs5
    simp only [Aeneas.Std.uncurry_apply_pair] at hs5
    rcases b4 with _ | _
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs5
      reject5
    simp only [↓reduceIte] at hs5
    obtain ⟨todo1, hrs, hs5⟩ := bind_eq_ok hs5
    obtain ⟨iter, hit, hs5⟩ := bind_eq_ok hs5
    obtain ⟨⟨r1, todo2, d6, d7⟩, hdep, hs5⟩ := bind_eq_ok hs5
    simp only [Aeneas.Std.uncurry_apply_pair] at hs5
    have hb2' := match_name_frame (t' := tt) (ev' := evt) (c' := ctxt) (by exact hK) hb2
    simp only [retarget] at hb2'
    obtain ⟨a2, e2, c2, r2⟩ := expr_true_frame hP hQ hK hres _ _ _ (true, matcher) hex rfl
      rfl rfl rfl hPty
    unfold exprReplay at r2
    obtain ⟨a3, e3, c3, r3⟩ := kind_true_frame hP hQ hK hres hk a2 e2 c2 hPdef hPrec
    simp only [retarget] at r2 r3
    have hdepT := dep_push_frame (t' := tt) (env1' := evt) (context' := ctxt)
      (t1' := tt) (e' := evt) (c' := ctxt) (m' := alloc.sync.Arc.deref evt.decls)
      (t2' := tt) (e1' := evt) (c1' := ctxt) _ _ _ hdep
    unfold depPushReplay at hdepT
    obtain ⟨o3, ho3, hs5⟩ := bind_eq_ok hs5
    rcases o3 with _ | group
    · cases Result.ok_injective hs5
      simp only at hs4
      cases Result.ok_injective hs4
      simp only at hs1
      cases Result.ok_injective hs1
      simp only at hs2
      cases Result.ok_injective hs2
      simp only at h
      have hih := ih _ _ _ _ _ _ _ _ _ h rfl rfl rfl
      unfold matchesLoopReplay at hih
      simp only [hm, hoe, ho2', hne, hu, hpa, hb2', r2, r3, hrs, hit, hdepT, ho3, env.Environment.impl.decls,
        bind_ok, Aeneas.Std.uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true]
      exact hih
    obtain ⟨⟨r2', todo3⟩, hgr, hs5⟩ := bind_eq_ok hs5
    have hgrT := group_push_frame (t' := tt) (env1' := evt) (context' := ctxt)
      (t1' := tt) (e' := evt) (c' := ctxt) (m' := alloc.sync.Arc.deref evt.decls)
      (t2' := tt) (e1' := evt) (c1' := ctxt) _ _ _ hgr
    unfold groupPushReplay at hgrT
    cases Result.ok_injective hs5
    simp only at hs4
    cases Result.ok_injective hs4
    simp only at hs1
    cases Result.ok_injective hs1
    simp only at hs2
    cases Result.ok_injective hs2
    simp only at h
    have hih := ih _ _ _ _ _ _ _ _ _ h rfl rfl rfl
    unfold matchesLoopReplay at hih
    simp only [hm, hoe, ho2', hne, hu, hpa, hb2', r2, r3, hrs, hit, hdepT, ho3, hgrT, env.Environment.impl.decls,
      bind_ok, Aeneas.Std.uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true]
    exact hih

#print axioms matches_loop_frame

/-- An accepting `matches` accepts again on a term store agreeing on the handles of the environment's
declarations, over an environment that keeps the resolutions and declarations it reads and whose name
arenas extend. -/
theorem matches_true_frame {ts tt : term.Terms} {evs evt : env.Environment}
    {ctx ctxt : synthetic.Context} {P Q : U32 → Prop}
    (hP : NodesAgree P Q ts tt) (hQ : LevelsAgree Q ts tt)
    (hK : IndexExtends evs.name_keys evt.name_keys) (hM : IndexExtends evs.names evt.names)
    (hres : ∀ text m, synthetic.resolve evs ctx text = ok (some m) → synthetic.resolve evt ctxt text = ok (some m))
    (hdecl : ∀ n d, lookupDeclInMap evs.decls n = ok (some d) → lookupDeclInMap evt.decls n = ok (some d))
    (hPd : ∀ n d, lookupDeclInMap evs.decls n = ok (some d) → DeclHandles P d)
    {ref : native.Reference} {nm : U32}
    (h : native.matches ref ts evs ctx nm = ok true) : native.matches ref tt evt ctxt nm = ok true := by
  unfold native.matches at h ⊢
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  simp only [hm, bind_ok]
  simp only [env.Environment.impl.names, lift, bind_ok] at h ⊢
  obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
  rw [hM _ _ ha1, bind_ok]
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  simp only [ho, bind_ok]
  rcases o with _ | root
  · simp at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  have hb' := same_name_frame hK _ _ _ hb
  unfold sameNameReplay at hb'
  simp only [hb', bind_ok]
  rcases b with _ | _
  · simp at h
  simp only [↓reduceIte] at h ⊢
  obtain ⟨visited, hv, h⟩ := bind_eq_ok h
  simp only [hv, bind_ok]
  obtain ⟨members, hmb, h⟩ := bind_eq_ok h
  simp only [hmb, bind_ok]
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  rcases s with ⟨⟩ | ⟨⟩
  · have hl := matches_loop_frame hP hQ hK hres hdecl hPd _ _ _ _ _ _ _ _ _ hs rfl rfl rfl
    unfold matchesLoopReplay at hl
    simp only [hl, bind_ok]
  · simp at h

#print axioms matches_true_frame

theorem nodesAgree_of_extends {ts tt : term.Terms} (hx : ArenaExtends ts.scope.nodes tt.scope.nodes) :
    NodesAgree (fun _ => True) (fun _ => True) ts tt := fun _ x _ h =>
  ⟨hx _ _ h, fun _ _ => trivial, by cases x <;> simp [NodeLevelsOK]⟩

theorem levelsAgree_of_extends {ts tt : term.Terms} (hx : ArenaExtends ts.u.levels tt.u.levels) :
    LevelsAgree (fun _ => True) ts tt := fun _ _ _ h => ⟨hx _ _ h, fun _ _ => trivial⟩

/-- Generalization of `NativeMatch.mono` allowing the synthetic context to change while preserving
all spelling resolutions. -/
theorem NativeMatch.mono_ctx {ts tt : term.Terms} {evs evt : env.Environment}
    {ctxs ctxt : synthetic.Context} {n : U32}
    (hxN : ArenaExtends ts.scope.nodes tt.scope.nodes) (hxL : ArenaExtends ts.u.levels tt.u.levels)
    (hK : IndexExtends evs.name_keys evt.name_keys) (hM : IndexExtends evs.names evt.names)
    (hres : ∀ text m, synthetic.resolve evs ctxs text = ok (some m) → synthetic.resolve evt ctxt text = ok (some m))
    (hdecl : ∀ n d, lookupDeclInMap evs.decls n = ok (some d) → lookupDeclInMap evt.decls n = ok (some d))
    (h : NativeMatch ts evs ctxs n) : NativeMatch tt evt ctxt n := by
  obtain ⟨i, r, hi, hr, hm⟩ := h
  exact ⟨i, r, hi, hr, matches_true_frame (nodesAgree_of_extends hxN) (levelsAgree_of_extends hxL)
    hK hM hres hdecl (fun _ _ _ => ⟨trivial, fun _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩)
    hm⟩

/-- A name that matches a reference package still matches on a term store whose arenas extend, over
an environment whose name arenas extend and that keeps the resolutions and declarations. -/
theorem NativeMatch.mono {ts tt : term.Terms} {evs evt : env.Environment} {ctx : synthetic.Context} {n : U32}
    (hxN : ArenaExtends ts.scope.nodes tt.scope.nodes) (hxL : ArenaExtends ts.u.levels tt.u.levels)
    (hK : IndexExtends evs.name_keys evt.name_keys) (hM : IndexExtends evs.names evt.names)
    (hres : ∀ text m, synthetic.resolve evs ctx text = ok (some m) → synthetic.resolve evt ctx text = ok (some m))
    (hdecl : ∀ n d, lookupDeclInMap evs.decls n = ok (some d) → lookupDeclInMap evt.decls n = ok (some d))
    (h : NativeMatch ts evs ctx n) : NativeMatch tt evt ctx n :=
  NativeMatch.mono_ctx hxN hxL hK hM hres hdecl h

theorem rawDenotes_children {N : Nat → Option expr_ast.Node} {e : U32} {raw : RawTerm}
    (hd : RawTermDenotes N e raw) : ∃ x, N e.val = some x ∧ ∀ c ∈ nodeChildren x, ∃ raw', RawTermDenotes N c raw' := by
  cases hd with
  | bound h | free h | sort h | const h | natLit h | strLit h => exact ⟨_, h, by simp [nodeChildren]⟩
  | app h h1 h2 | lam h h1 h2 | pi h h1 h2 =>
    refine ⟨_, h, ?_⟩
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl)
    exacts [⟨_, h1⟩, ⟨_, h2⟩]
  | letE h h1 h2 h3 =>
    refine ⟨_, h, ?_⟩
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl | rfl)
    exacts [⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩]
  | proj h h1 =>
    refine ⟨_, h, ?_⟩
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false]
    rintro c rfl
    exact ⟨_, h1⟩

/-- The handles that decode in a term store. -/
def Decodes (t : term.Terms) (e : U32) : Prop := ∃ raw, RawTermDenotes (arenaCell t.scope.nodes) e raw

/-- A store extending `tt` agrees with it on the handles that decode in `tt`. -/
theorem nodesAgree_decodes {ts tt : term.Terms} (hok : StoreOK tt.u.levels tt.scope)
    (hx : ArenaExtends tt.scope.nodes ts.scope.nodes) :
    NodesAgree (Decodes tt) (fun l => l.val < arenaLen tt.u.levels) ts tt := fun e x ⟨_, hd⟩ h => by
  obtain ⟨y, hy, hc⟩ := rawDenotes_children hd
  have hy' := hx _ _ hy
  rw [h] at hy'
  cases Option.some.inj hy'
  exact ⟨hy, hc, ArenasOK.levelsIn hok.terms _ _ hy⟩

/-- A level arena extending `tt`'s agrees with it below `tt`'s length. -/
theorem levelsAgree_below {ts tt : term.Terms} (hlw : LevelArenaWF tt.u.levels)
    (hx : ArenaExtends tt.u.levels ts.u.levels) :
    LevelsAgree (fun l => l.val < arenaLen tt.u.levels) ts tt := fun l u hl h => by
  obtain ⟨u', hu'⟩ := arenaCell_of_lt hlw.mem hl
  have h' := hx _ _ hu'
  rw [h] at h'
  obtain rfl := Option.some.inj h'
  refine ⟨hu', fun c hc => ?_⟩
  have he := hlw.earlier _ _ hu'
  cases u with
  | Succ a =>
    simp only [univChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    simp only [UnivNodeEarlier] at he
    omega
  | Max a b | IMax a b =>
    simp only [univChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    simp only [UnivNodeEarlier] at he
    rcases hc with rfl | rfl <;> omega
  | _ => simp [univChildren] at hc

/-- A name that matches a reference package on a store extending one the environment's declarations
live in already matches on that store. -/
theorem NativeMatch.of_extends {ts tt : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {n : U32} (hok : StoreOK tt.u.levels tt.scope) (hlw : LevelArenaWF tt.u.levels)
    (hE : EnvOK tt ev ctx rows)
    (hxN : ArenaExtends tt.scope.nodes ts.scope.nodes) (hxL : ArenaExtends tt.u.levels ts.u.levels)
    (h : NativeMatch ts ev ctx n) : NativeMatch tt ev ctx n := by
  obtain ⟨i, r, hi, hr, hm⟩ := h
  refine ⟨i, r, hi, hr, matches_true_frame (nodesAgree_decodes hok hxN)
    (levelsAgree_below hlw hxL) (IndexExtends.refl _) (IndexExtends.refl _) (fun _ _ h => h)
    (fun _ _ h => h) (fun m d hd => ?_) hm⟩
  have hrow : rows m = some d := by
    have := hE.table.map m
    rw [hd] at this
    exact (Result.ok_injective this).symm
  refine ⟨?_, fun v hints hk => ?_, fun np ni nm nmin rules kk ind hk r hr => ?_⟩
  · obtain ⟨raw, hraw, -⟩ := hE.tyClosed m d hrow
    exact ⟨raw, hraw⟩
  · obtain ⟨raw, hraw, -⟩ := hE.valueClosed m d v hints hrow hk
    exact ⟨raw, hraw⟩
  · obtain ⟨raw, hraw, -⟩ := hE.rhsClosed m d np ni nm nmin rules kk ind r hrow hk hr
    exact ⟨raw, hraw⟩

end Layered.Check
