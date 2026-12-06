import Layered.Check.M4Framing
import Layered.Check.EnvTransaction
import Layered.Check.NativeMatches

/-!
# M4 Part I (Step 3): Module Views & Partial-Axiom Masks (`enter_module`, `enter_root_view`)

Implements Step 3 of `ideas/m4-entry-points-and-footprint.md` Part I:

1. **Non-safe row replacement (`env.Environment.replace_view_declaration`):**
   - `replace_view_declaration_envOK`: updates `rows` at `d.name` to `some d`, clears `checking_cache`,
     preserves `EnvOK`, `NameTablesOK`, domain of `decls`, and every safe row
     (`unsafe_ = false ∧ partial = false`).
   - `nativeMatch_of_safe_decls`: because `native.matches` rejects any declaration with
     `unsafe_ = true ∨ partial = true`, replacing non-safe rows preserves `NativeMatch` in BOTH
     directions (`↔`).
   - `worldAgreesC_of_safe_decls_eq`: preserves `WorldAgreesC` across any non-safe row
     replacement when all safe rows are already resolved (e.g. `jobs = []`).
2. **Partial-axiom masking & restoration (`select_partial_axioms`, `restore_partial_definitions`):**
   - `select_partial_axioms_empty`: exact identity (`r = .Ok () ∧ mv' = mv ∧ ev' = ev`) when
     `axioms.val = []`.
   - `select_partial_axioms_sound`: masks only `partial = true` declarations as `unsafe_ = true`
     axioms, preserving `EnvOK`, `NameTablesOK`, `PartialMaskCoherent`, distinct masked names,
     `decls` domain, and every safe row (`↔`).
   - `restore_partial_definitions_sound` & `input_restore_partial_definitions_coupled`: drains
     `partial_definitions` to `[]`, restores every masked declaration (recovering exact `rows_orig`
     when restoring a fresh mask), clears `stores` and resets `checks` to fresh default `StoreInv`,
     preserving `M4InputCoupled` and `WorldAgreesC`.
3. **View selection & entry (`select_all`, `enter_module_view`, `enter_module`, `enter_root_view`):**
   - `select_all_views_frame`: `ModuleViews.select_all` only touches `views.{local, generation}`
     (and leaves `mv` unchanged on `.Err`).
   - `enter_module_view_coupled`: preserves `M4InputCoupled`, `WorldAgreesC`, and `EnvJournaled`
     on BOTH `.Ok ()` and `.Err e` (including rollback of `select_partial_axioms` / `select_all`
     failures).
   - `enter_module_coupled`: refuses root inputs (`inp.root = true`), models `enter_module` as-is
     on both unpoisoned and poisoned inputs (`transaction_failed` unchanged), leaves `env`, `t`,
     `context`, `stores`, `checks`, and `jobs` unchanged, and preserves `M4InputCoupled`,
     `WorldAgreesC`, and `EnvJournaled`.
   - `enter_root_view_coupled`: refuses non-root or poisoned inputs, activates root view
     (`inp'.root_view = some module`) and partial-axiom mask on `.Ok ()`, and preserves
     `M4InputCoupled`, `WorldAgreesC`, and `EnvJournaled`.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes lookupDeclInMap)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check Layered.Builtins

namespace Layered.Check

/-! ### 1. `env.Environment.replace_view_declaration`, Safe-Row `NativeMatch`, & `Base` Index Framing -/

private theorem lawfulEq_U32_views : LawfulEq core.cmp.EqU32 := fun a b => by
  simp [core.cmp.impls.PartialEqU32.eq, liftFun2]

/-- Replacing a single non-safe row (`unsafe_ = true ∨ partial = true`) via
`env.Environment.replace_view_declaration` updates `rows` at `d.name`, sets `checking_cache := none`,
leaves all name arenas/tables identical, preserves `EnvOK` and `NameTablesOK`, and keeps every
safe row (`unsafe_ = false ∧ partial = false`) identical. -/
theorem replace_view_declaration_envOK (hArc : ArcGetMutLaw)
    {t : term.Terms} {ev ev' : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {d : env.Decl}
    (hE : EnvOK t ev ctx rows)
    (hRowOK : DeclRowOK t ev d)
    (hOldNonSafe : ∀ d0, rows d.name = some d0 → d0.unsafe_ = true ∨ d0.«partial» = true)
    (hNewNonSafe : d.unsafe_ = true ∨ d.«partial» = true)
    (hRep : env.Environment.replace_view_declaration ev d = Result.ok ev') :
    let rows' := Function.update rows d.name (some d)
    ev'.names = ev.names ∧
    ev'.name_keys = ev.name_keys ∧
    ev'.name_map = ev.name_map ∧
    ev'.name_intern = ev.name_intern ∧
    ev'.checking_cache = none ∧
    EnvOK t ev' ctx rows' ∧
    (NameTablesOK ev → NameTablesOK ev') ∧
    (∀ m d', rows' m = some d' → d'.unsafe_ = false → d'.«partial» = false → rows m = some d') ∧
    (∀ m d', rows m = some d' → d'.unsafe_ = false → d'.«partial» = false → rows' m = some d') := by
  unfold env.Environment.replace_view_declaration at hRep
  obtain ⟨b, hb, hRep⟩ := bind_eq_ok hRep
  obtain ⟨_, hm, hRep⟩ := bind_eq_ok hRep
  obtain ⟨⟨i, i1⟩, _, hRep⟩ := bind_eq_ok hRep
  obtain ⟨⟨m, back⟩, hex, hRep⟩ := bind_eq_ok hRep
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at hRep
  obtain ⟨m1, hins, hRep⟩ := bind_eq_ok hRep
  cases Result.ok_injective hRep
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hex
  have hdecls : back m1 = m1 := hback m1
  let rows' := Function.update rows d.name (some d)
  let evNew : env.Environment :=
    { ev with
      decls := back m1, checking_cache := none,
      decls_ledger := { ev.decls_ledger with label := i }, last_label := i1 }
  have hMap : ∀ n, lookupDeclInMap (back m1) n = Result.ok (rows' n) := by
    intro n
    rw [hdecls]
    unfold lookupDeclInMap
    have hget := map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash (B := core.borrow.Borrow.Blanket U32) (f := id)
      core.clone.CloneU32 lawfulEq_U32_views (fun _ => rfl) lawfulEq_U32_views hins n
    rw [hget]
    by_cases hn : n = d.name
    · subst hn; simp [rows']
    · simp only [id, hn, ↓reduceIte, rows', Function.update_of_ne hn]
      exact hE.table.map n
  have hRows : EnvRows evNew rows' :=
    { map := hMap
      names := fun n d' hr => by
        by_cases hn : n = d.name
        · subst hn; simp [rows'] at hr; cases hr; rfl
        · simp [rows', hn] at hr; exact hE.table.names n d' hr
      dense := fun _ _ hc => by cases hc
      metaAbsent := fun _ _ hc => by cases hc
      metaClass := fun _ _ hc => by cases hc
      metaNonrec := fun _ _ hc => by cases hc
      metaPresent := fun _ _ hc => by cases hc }
  obtain ⟨hty, hval, hrhs, hres, hctor, hresSafe, hlt, hquot⟩ := hRowOK
  have hE' : EnvOK t evNew ctx rows' :=
    { table := hRows
      tyClosed := fun n d' hr => by
        by_cases hn : n = d.name
        · subst hn; simp [rows'] at hr; cases hr; exact hty
        · simp [rows', hn] at hr; exact hE.tyClosed n d' hr
      valueClosed := fun n d' val hints hr hk => by
        by_cases hn : n = d.name
        · subst hn; simp [rows'] at hr; cases hr; exact hval val hints hk
        · simp [rows', hn] at hr; exact hE.valueClosed n d' val hints hr hk
      rhsClosed := fun n d' np ni nm nmin rules k ind r hr hk hmem => by
        by_cases hn : n = d.name
        · subst hn; simp [rows'] at hr; cases hr; exact hrhs np ni nm nmin rules k ind r hk hmem
        · simp [rows', hn] at hr; exact hE.rhsClosed n d' np ni nm nmin rules k ind r hr hk hmem
      resLevel := fun n d' np ni ctors rec refl nst all res idx hr hk => by
        by_cases hn : n = d.name
        · subst hn; simp [rows'] at hr; cases hr; exact hres np ni ctors rec refl nst all res idx hk
        · simp [rows', hn] at hr; exact hE.resLevel n d' np ni ctors rec refl nst all res idx hr hk
      ctorFields := fun n d' parent cparams fields hr hk => by
        by_cases hn : n = d.name
        · subst hn; simp [rows'] at hr; cases hr; exact hctor parent cparams fields hk
        · simp [rows', hn] at hr; exact hE.ctorFields n d' parent cparams fields hr hk
      reservedSafe := fun n d' text hr hc ht => by
        by_cases hn : n = d.name
        · subst hn; simp [rows'] at hr; cases hr; exact hresSafe text hc ht
        · simp [rows', hn] at hr; exact hE.reservedSafe n d' text hr hc ht
      reservedNamed := fun text n ht hr => by
        exact hE.reservedNamed text n ht (by
          have : synthetic.resolve evNew ctx text = synthetic.resolve ev ctx text :=
            resolve_congr (fun _ => rfl) ctx text
          rw [this] at hr; exact hr)
      rowsNamed := fun n d' hr => by
        by_cases hn : n = d.name
        · subst hn; simp [rows'] at hr; cases hr; exact hlt
        · simp [rows', hn] at hr; exact hE.rowsNamed n d' hr
      namesWF := hE.namesWF
      quotKind := fun n d' q hr hk => by
        by_cases hn : n = d.name
        · subst hn; simp [rows'] at hr; cases hr; exact hquot q hk
        · simp [rows', hn] at hr; exact hE.quotKind n d' q hr hk }
  have hSafeBack : ∀ m d', rows' m = some d' → d'.unsafe_ = false → d'.«partial» = false → rows m = some d' := by
    intro m d' hr hu hp
    by_cases hm : m = d.name
    · subst hm; simp [rows'] at hr; cases hr
      rcases hNewNonSafe with h | h <;> simp [h] at hu hp
    · simp [rows', hm] at hr; exact hr
  have hSafeFwd : ∀ m d', rows m = some d' → d'.unsafe_ = false → d'.«partial» = false → rows' m = some d' := by
    intro m d' hr hu hp
    by_cases hm : m = d.name
    · subst hm
      rcases hOldNonSafe d' hr with h | h <;> simp [h] at hu hp
    · simp [rows', hm, hr]
  exact ⟨rfl, rfl, rfl, rfl, rfl, hE', fun hnt => hnt, hSafeBack, hSafeFwd⟩

local macro "reject4" h4:ident h1:ident h2:ident h:ident : tactic => `(tactic| (
  cases Result.ok_injective $h4; simp only at $h1:ident; cases Result.ok_injective $h1
  simp only at $h2:ident; cases Result.ok_injective $h2; simp at $h:ident))

local macro "reject5" h5:ident h4:ident h1:ident h2:ident h:ident : tactic => `(tactic| (
  cases Result.ok_injective $h5; simp only at $h4:ident; reject4 $h4 $h1 $h2 $h))

private theorem matches_loop_frame_safe {t : term.Terms} {evs evt : env.Environment} {ctx : synthetic.Context}
    (hK : IndexExtends evs.name_keys evt.name_keys)
    (hres : ∀ text m, synthetic.resolve evs ctx text = Result.ok (some m) →
      synthetic.resolve evt ctx text = Result.ok (some m))
    (hdecl : ∀ n d, lookupDeclInMap evs.decls n = Result.ok (some d) →
      d.unsafe_ = false → d.«partial» = false → lookupDeclInMap evt.decls n = Result.ok (some d))
    {visited : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global} :
    ∀ ret r t1 env1 context nm root visited1 members,
      native.matches_loop0 visited ret r t1 env1 context nm root visited1 members = Result.ok (Sum.inl ()) →
      t1 = t → env1 = evs → context = ctx →
      matchesLoopReplay visited ret r t evt context nm root visited1 members = Result.ok (Sum.inl ()) := by
  partial_induct native.matches_loop0
  intro loop ih ret r t1 env1 context nm root visited1 members h ht he hc
  have hQ : LevelsAgree (fun _ => True) t t := fun _ _ _ hc => ⟨hc, fun _ _ => trivial⟩
  have hP : NodesAgree (fun _ => True) (fun _ => True) t t :=
    fun _ x _ hc => ⟨hc, fun _ _ => trivial, by cases x <;> simp [NodeLevelsOK]⟩
  subst t1 env1 context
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
    simp only at hs1; cases Result.ok_injective hs1
    simp only at hs2; cases Result.ok_injective hs2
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
    simp only at hs1 ⊢; cases Result.ok_injective hs1
    simp only at hs2 ⊢; cases Result.ok_injective hs2
    obtain ⟨todo, visited2⟩ := p1
    simp only at h ⊢
    have hih := ih _ _ _ _ _ _ _ _ _ h rfl rfl rfl
    unfold matchesLoopReplay at hih
    simp only [bind_ok]
    exact hih
  | inl t2 =>
  obtain ⟨todo, paired1, actual_name⟩ := t2
  dsimp only at hs1 ⊢
  obtain ⟨⟨b, visited2⟩, hins, hs1⟩ := bind_eq_ok hs1
  simp only [hins, bind_ok, Aeneas.Std.uncurry_apply_pair] at hs1 ⊢
  rcases b with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
    cases Result.ok_injective hs1
    simp only at hs2 ⊢; cases Result.ok_injective hs2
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
      simp only [↓reduceIte] at hs3b; cases Result.ok_injective hs3b
      simp only at hs4; reject4 hs4 hs1 hs2 h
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
    · reject4 hs4 hs1 hs2 h
    simp only [env.Environment.impl.decls, bind_ok] at hs4
    obtain ⟨o2, ho2, hs4⟩ := bind_eq_ok hs4
    rcases o2 with _ | actual
    · reject4 hs4 hs1 hs2 h
    obtain ⟨s5, hs5, hs4⟩ := bind_eq_ok hs4
    split at hs5
    · reject5 hs5 hs4 hs1 hs2 h
    rename_i hne
    split at hs5
    · reject5 hs5 hs4 hs1 hs2 h
    rename_i hu
    split at hs5
    · reject5 hs5 hs4 hs1 hs2 h
    rename_i hpa
    have huF : actual.unsafe_ = false := Bool.eq_false_iff.mpr hu
    have hpF : actual.«partial» = false := Bool.eq_false_iff.mpr hpa
    have ho2' : storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
        (alloc.sync.Arc.deref evt.decls) actual_name = Result.ok (some actual) := hdecl _ _ ho2 huF hpF
    obtain ⟨b2, hb2, hs5⟩ := bind_eq_ok hs5
    rcases b2 with _ | _
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs5
      reject5 hs5 hs4 hs1 hs2 h
    simp only [↓reduceIte] at hs5
    obtain ⟨⟨b3, matcher⟩, hex, hs5⟩ := bind_eq_ok hs5
    simp only [Aeneas.Std.uncurry_apply_pair] at hs5
    rcases b3 with _ | _
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs5
      reject5 hs5 hs4 hs1 hs2 h
    simp only [↓reduceIte] at hs5
    obtain ⟨⟨b4, matcher1⟩, hk, hs5⟩ := bind_eq_ok hs5
    simp only [Aeneas.Std.uncurry_apply_pair] at hs5
    rcases b4 with _ | _
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs5
      reject5 hs5 hs4 hs1 hs2 h
    simp only [↓reduceIte] at hs5
    obtain ⟨todo1, hrs, hs5⟩ := bind_eq_ok hs5
    obtain ⟨iter, hit, hs5⟩ := bind_eq_ok hs5
    obtain ⟨⟨r1, todo2, d6, d7⟩, hdep, hs5⟩ := bind_eq_ok hs5
    simp only [Aeneas.Std.uncurry_apply_pair] at hs5
    have hb2' := match_name_frame (t' := t) (ev' := evt) (c' := ctx) (by exact hK) hb2
    simp only [retarget] at hb2'
    obtain ⟨a2, e2, c2, r2⟩ := expr_true_frame hP hQ hK hres _ _ _ (true, matcher) hex rfl rfl rfl rfl trivial
    unfold exprReplay at r2
    obtain ⟨a3, e3, c3, r3⟩ := kind_true_frame hP hQ hK hres hk a2 e2 c2 (fun _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ _ _ => trivial)
    simp only [retarget] at r2 r3
    have hdepT := dep_push_frame (t' := t) (env1' := evt) (context' := ctx)
      (t1' := t) (e' := evt) (c' := ctx) (m' := alloc.sync.Arc.deref evt.decls)
      (t2' := t) (e1' := evt) (c1' := ctx) _ _ _ hdep
    unfold depPushReplay at hdepT
    obtain ⟨o3, ho3, hs5⟩ := bind_eq_ok hs5
    rcases o3 with _ | group
    · cases Result.ok_injective hs5
      simp only at hs4; cases Result.ok_injective hs4
      simp only at hs1; cases Result.ok_injective hs1
      simp only at hs2; cases Result.ok_injective hs2
      simp only at h
      have hih := ih _ _ _ _ _ _ _ _ _ h rfl rfl rfl
      unfold matchesLoopReplay at hih
      simp only [hm, hoe, ho2', hne, hu, hpa, hb2', r2, r3, hrs, hit, hdepT, ho3, env.Environment.impl.decls,
        bind_ok, Aeneas.Std.uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true]
      exact hih
    obtain ⟨⟨r2', todo3⟩, hgr, hs5⟩ := bind_eq_ok hs5
    have hgrT := group_push_frame (t' := t) (env1' := evt) (context' := ctx)
      (t1' := t) (e' := evt) (c' := ctx) (m' := alloc.sync.Arc.deref evt.decls)
      (t2' := t) (e1' := evt) (c1' := ctx) _ _ _ hgr
    unfold groupPushReplay at hgrT
    cases Result.ok_injective hs5
    simp only at hs4; cases Result.ok_injective hs4
    simp only at hs1; cases Result.ok_injective hs1
    simp only at hs2; cases Result.ok_injective hs2
    simp only at h
    have hih := ih _ _ _ _ _ _ _ _ _ h rfl rfl rfl
    unfold matchesLoopReplay at hih
    simp only [hm, hoe, ho2', hne, hu, hpa, hb2', r2, r3, hrs, hit, hdepT, ho3, hgrT, env.Environment.impl.decls,
      bind_ok, Aeneas.Std.uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true]
    exact hih

/-- `NativeMatch` depends only on SAFE (`unsafe_ = false ∧ partial = false`) declarations
in `ev.decls`, so replacing non-safe rows preserves `NativeMatch` in both directions. -/
theorem nativeMatch_of_safe_decls {t : term.Terms} {evs evt : env.Environment} {ctx : synthetic.Context}
    {n : U32}
    (hK : IndexExtends evs.name_keys evt.name_keys)
    (hM : IndexExtends evs.names evt.names)
    (hres : ∀ text m, synthetic.resolve evs ctx text = Result.ok (some m) →
      synthetic.resolve evt ctx text = Result.ok (some m))
    (hdecl : ∀ m d, lookupDeclInMap evs.decls m = Result.ok (some d) →
      d.unsafe_ = false → d.«partial» = false → lookupDeclInMap evt.decls m = Result.ok (some d))
    (h : NativeMatch t evs ctx n) :
    NativeMatch t evt ctx n := by
  obtain ⟨i, r, hi, hr, hm⟩ := h
  refine ⟨i, r, hi, hr, ?_⟩
  unfold native.matches at hm ⊢
  obtain ⟨m, hmr, hm⟩ := bind_eq_ok hm
  simp only [hmr, bind_ok]
  simp only [env.Environment.impl.names, lift, bind_ok] at hm ⊢
  obtain ⟨a1, ha1, hm⟩ := bind_eq_ok hm
  rw [hM _ _ ha1, bind_ok]
  obtain ⟨o, ho, hm⟩ := bind_eq_ok hm
  simp only [ho, bind_ok]
  rcases o with _ | root
  · simp at hm
  obtain ⟨b, hb, hm⟩ := bind_eq_ok hm
  have hb' := same_name_frame hK _ _ _ hb
  unfold sameNameReplay at hb'
  simp only [hb', bind_ok]
  rcases b with _ | _
  · simp at hm
  simp only [↓reduceIte] at hm ⊢
  obtain ⟨visited, hv, hm⟩ := bind_eq_ok hm
  simp only [hv, bind_ok]
  obtain ⟨members, hmb, hm⟩ := bind_eq_ok hm
  simp only [hmb, bind_ok]
  obtain ⟨s, hs, hm⟩ := bind_eq_ok hm
  rcases s with ⟨⟩ | ⟨⟩
  · have hl := matches_loop_frame_safe hK hres hdecl _ _ _ _ _ _ _ _ _ hs rfl rfl rfl
    unfold matchesLoopReplay at hl
    simp only [hl, bind_ok]
  · simp at hm

private theorem worldAgreesC_of_safe_world {W W' : World} {g : GenContextC} {K : U32 → Prop} {L : LogicalWorld}
    (hDeclSafeBack : ∀ m d, W'.decl m = some d → d.Safe → W.decl m = some d)
    (hDeclSafeFwd : ∀ m d, W.decl m = some d → d.Safe → W'.decl m = some d)
    (hAllSafeRes : ∀ m d, W'.decl m = some d → d.Safe → ∃ occ, L.B.resolve m = some occ)
    (hAuthBack : ∀ m, W'.authorized m → W.authorized m)
    (hNatOpEq : ∀ m, W'.natOp m = W.natOp m)
    (hNodes : W'.node = W.node) (hSrcLevels : W'.srcLevel = W.srcLevel)
    (hLevels : W'.level = W.level) (hKnown : W'.known = W.known)
    (hWA : WorldAgreesC W g K L) :
    WorldAgreesC W' g K L := by
  have hNatResBack : ∀ op x y r, NativeResult W' op x y r → NativeResult W op x y r := by
    intro op x y r hnr
    have hBoolBack : ∀ slot, (∃ b, W'.ReservedSafe slot b ∧ W'.Named b List.nil r) →
        ∃ b, W.ReservedSafe slot b ∧ W.Named b List.nil r := by
      rintro slot ⟨b, ⟨hs, d, hd, hsafe⟩, cls, hfits, hr⟩
      have hd0 := hDeclSafeBack b d hd hsafe
      refine ⟨b, ⟨hs, d, hd0, hsafe⟩, cls, ?_, hr⟩
      unfold World.ClassFits World.cls at hfits ⊢
      rw [hd] at hfits; rw [hd0]; exact hfits
    cases op <;> simp only [NativeResult] at hnr ⊢
    case Beq => rw [hKnown] at hnr; split at hnr <;> (split <;> try contradiction) <;> exact hBoolBack _ hnr
    case Ble => rw [hKnown] at hnr; split at hnr <;> (split <;> try contradiction) <;> exact hBoolBack _ hnr
    all_goals exact hnr
  exact
    { declSound := fun m d occ hd hres => by
        obtain ⟨d0, hd0, hs0⟩ := hWA.resolveSafe m occ hres
        have hd' := hDeclSafeFwd m d0 hd0 hs0
        rw [hd'] at hd; cases Option.some.inj hd
        exact hWA.declSound m d occ hd0 hres
      resolveSafe := fun m occ hres => by
        obtain ⟨d0, hd0, hs0⟩ := hWA.resolveSafe m occ hres
        exact ⟨d0, hDeclSafeFwd m d0 hd0 hs0, hs0⟩
      resolvesSafeFoot := fun m d _ hd hs => hAllSafeRes m d hd hs
      spellingsAgree := fun sp hsp => by
        have h0 := hWA.spellingsAgree sp hsp
        cases hg : g.resolve sp with
        | none => rw [hg] at h0; exact h0
        | some n =>
          rw [hg] at h0; dsimp only at h0 ⊢
          cases hd' : W'.decl n with
          | none =>
            cases hd : W.decl n with
            | none => rw [hd] at h0; exact h0
            | some d =>
              rw [hd] at h0; dsimp only at h0
              by_cases hs : d.unsafe_ = false ∧ d.partial_ = false
              · have := hDeclSafeFwd n d hd hs; rw [this] at hd'; cases hd'
              · simp [hs] at h0; exact h0
          | some d' =>
            by_cases hs' : d'.unsafe_ = false ∧ d'.partial_ = false
            · have hd := hDeclSafeBack n d' hd' hs'
              rw [hd] at h0; simpa [hs'] using h0
            · simp only [hs', ↓reduceIte]
              cases hd : W.decl n with
              | none => rw [hd] at h0; exact h0
              | some d =>
                rw [hd] at h0; dsimp only at h0
                by_cases hs : d.unsafe_ = false ∧ d.partial_ = false
                · have := hDeclSafeFwd n d hd hs; rw [this] at hd'; cases Option.some.inj hd'; exact (hs' hs).elim
                · simp [hs] at h0; exact h0
      knownMatch := by cases hWA.knownMatch; constructor <;> rw [hKnown] <;> assumption
      nodesAgree := by rw [hNodes]; exact hWA.nodesAgree
      nodesAgreeInv := by rw [hNodes]; exact hWA.nodesAgreeInv
      ctorCoordKind := fun m d occ {_} η sSort c hd hres hco => by
        obtain ⟨d0, hd0, hs0⟩ := hWA.resolveSafe m occ hres
        have hd' := hDeclSafeFwd m d0 hd0 hs0
        rw [hd'] at hd; cases Option.some.inj hd
        exact hWA.ctorCoordKind m d occ η sSort c hd0 hres hco
      srcLevelsAgree := by rw [hSrcLevels]; exact hWA.srcLevelsAgree
      levelsAgree := by rw [hLevels]; exact hWA.levelsAgree
      reservedBuiltins := by
        obtain ⟨r1, r2, r3, r4, r5⟩ := hWA.reservedBuiltins
        exact ⟨fun n d hg hd hs => r1 n d hg (hDeclSafeBack n d hd hs) hs,
          fun n d hg hd hs => r2 n d hg (hDeclSafeBack n d hd hs) hs,
          fun n d hg hd hs => r3 n d hg (hDeclSafeBack n d hd hs) hs,
          fun n d hg hd hs => r4 n d hg (hDeclSafeBack n d hd hs) hs, r5⟩
      nativeSound := fun cname op x y r occ rc hcls hnop hauth hnr hres hco => by
        obtain ⟨d0, hd0, hs0⟩ := hWA.resolveSafe cname occ hres
        have hd' := hDeclSafeFwd cname d0 hd0 hs0
        have hcls0 : W.ClassIs cname .Definition := by
          unfold World.ClassIs World.cls at hcls ⊢
          rw [hd'] at hcls; rw [hd0]; exact hcls
        exact hWA.nativeSound cname op x y r occ rc hcls0
          (by rw [← hNatOpEq cname]; exact hnop) (hAuthBack cname hauth)
          (hNatResBack op x y r hnr) hres hco
      propProjMotiveOK := hWA.propProjMotiveOK }

/-- Replacing any non-safe rows in `ev` preserves `WorldAgreesC` when every safe row
already resolves in `L.B.resolve` (for instance whenever `inp.jobs.val = []`). -/
theorem worldAgreesC_of_safe_decls_eq {t : term.Terms} {ev ev' : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known}
    {rows rows' : U32 → Option env.Decl}
    {g : GenContextC} {K : U32 → Prop} {L : LogicalWorld}
    (hE : EnvOK t ev ctx rows) (hE' : EnvOK t ev' ctx rows')
    (hNm : ev'.names = ev.names)
    (hKeys : ev'.name_keys = ev.name_keys)
    (hMap : ev'.name_map = ev.name_map)
    (hSafeBack : ∀ m d, rows' m = some d → d.unsafe_ = false → d.«partial» = false → rows m = some d)
    (hSafeFwd : ∀ m d, rows m = some d → d.unsafe_ = false → d.«partial» = false → rows' m = some d)
    (hAllSafeRes : ∀ m d, rows' m = some d → d.unsafe_ = false → d.«partial» = false →
      ∃ occ, L.B.resolve m = some occ)
    (hWA : WorldAgreesC (staticWorld t ev ctx kn) g K L) :
    WorldAgreesC (staticWorld t ev' ctx kn) g K L := by
  refine worldAgreesC_of_safe_world (W := staticWorld t ev ctx kn) (W' := staticWorld t ev' ctx kn)
    ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl hWA
  · intro m d hd hsafe
    rw [staticWorld_decl_eq_rows hE'] at hd
    cases hr : rows' m with
    | none => rw [hr] at hd; cases hd
    | some d0 =>
      rw [hr] at hd; cases Option.some.inj hd
      have h0 := hSafeBack m d0 hr hsafe.1 hsafe.2
      rw [staticWorld_decl_eq_rows hE, h0]; rfl
  · intro m d hd hsafe
    rw [staticWorld_decl_eq_rows hE] at hd
    cases hr : rows m with
    | none => rw [hr] at hd; cases hd
    | some d0 =>
      rw [hr] at hd; cases Option.some.inj hd
      have h0 := hSafeFwd m d0 hr hsafe.1 hsafe.2
      rw [staticWorld_decl_eq_rows hE', h0]; rfl
  · intro m d hd hsafe
    rw [staticWorld_decl_eq_rows hE'] at hd
    cases hr : rows' m with
    | none => rw [hr] at hd; cases hd
    | some d0 =>
      rw [hr] at hd; cases Option.some.inj hd
      exact hAllSafeRes m d0 hr hsafe.1 hsafe.2
  · intro m h
    dsimp only [staticWorld] at h ⊢
    obtain ⟨hnat, hnm⟩ := h
    refine ⟨by unfold env.Environment.impl.names at hnat ⊢; rw [hNm] at hnat; exact hnat, ?_⟩
    refine nativeMatch_of_safe_decls (by rw [hKeys]; exact IndexExtends.refl _)
      (by rw [hNm]; exact IndexExtends.refl _)
      (fun text k hr => (resolve_congr (fun _ => by unfold nameGet; rw [hMap]) ctx text).symm.trans hr)
      (fun k d hd hu hp => ?_) hnm
    have hr' : rows' k = some d := by
      have := hE'.table.map k; rw [hd] at this; exact (Result.ok_injective this).symm
    rw [hE.table.map k, hSafeBack k d hr' hu hp]
  · intro m
    unfold staticWorld env.Environment.impl.names; dsimp only; rw [hNm]

/-! #### `declaration_identity` monotonicity helper (reuses `storage.Base` push/pop lemmas from `M4Framing`) -/

private theorem declaration_identity_mono {inp inp' : parse.Input}
    {ctx ctx' : synthetic.Context}
    {rows rows' : U32 → Option env.Decl}
    (hE : EnvOK inp.t inp.env ctx rows)
    (hE' : EnvOK inp'.t inp'.env ctx' rows')
    (hDom : ∀ n, (rows' n).isSome = (rows n).isSome)
    (hdr : inp'.views.declaration_rows = inp.views.declaration_rows)
    (how : inp'.views.owner = inp.views.owner)
    (hba : inp'.views.base = inp.views.base)
    (hIdMono : ∀ i v,
      storage.Base.Insts.CoreOpsIndexIndexUsizeT.index inp.views.identities i = Result.ok v →
      storage.Base.Insts.CoreOpsIndexIndexUsizeT.index inp'.views.identities i = Result.ok v)
    (n : U32) (d : parse.DeclarationIdentity)
    (h : parse.views.Input.declaration_identity inp n = Result.ok (some d)) :
    parse.views.Input.declaration_identity inp' n = Result.ok (some d) := by
  unfold parse.views.Input.declaration_identity at h ⊢
  rw [hdr, how, hba]
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  rw [ho, bind_ok]
  cases o with
  | none =>
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    rw [ho1, bind_ok]
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    rw [hs, bind_ok]
    cases s with
    | inr o2 => exact h
    | inl _ =>
      unfold env.Environment.impl.decls at h ⊢
      simp only [alloc.sync.Arc.deref, bind_ok] at h ⊢
      have hck : storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
          inp.env.decls n = Result.ok (rows n).isSome := by
        unfold storage.Map.contains_key
        have hm := hE.table.map n
        unfold lookupDeclInMap at hm
        rw [hm, bind_ok]
        cases rows n <;> rfl
      have hck' : storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
          inp'.env.decls n = Result.ok (rows' n).isSome := by
        unfold storage.Map.contains_key
        have hm := hE'.table.map n
        unfold lookupDeclInMap at hm
        rw [hm, bind_ok]
        cases rows' n <;> rfl
      rw [hck] at h; rw [hck', hDom n]; exact h
  | some p =>
    rcases p with ⟨mod0, row0⟩
    simp only [Aeneas.Std.uncurry_apply_pair, lift, bind_ok] at h ⊢
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    rw [hIdMono _ _ ho1, bind_ok]; exact h

/-! ### 2. Partial-Axiom Masking & Restoration (`select_partial_axioms`, `restore_partial_definitions`) -/

private theorem declRowOK_of_envOK {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {n : U32} {d : env.Decl}
    (hE : EnvOK t ev ctx rows) (hr : rows n = some d) :
    DeclRowOK t ev d :=
  DeclRowOK.ofEnvOK hE hr

private theorem vec_clone_u32_eq {v v' : alloc.vec.Vec U32}
    (h : alloc.vec.CloneVec.clone core.clone.CloneU32 v = Result.ok v') : v' = v := by
  unfold alloc.vec.CloneVec.clone at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hsp := Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
  rw [hs, WP.spec_ok] at hsp
  cases v; dsimp only at hsp ⊢; rw [← hsp]

private theorem option_u32_eq_some_true {o : Option U32} {val : U32}
    (h : core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (core.cmp.PartialEqShared core.cmp.PartialEqU32) o (some val) = Result.ok true) :
    o = some val := by
  cases o with
  | none =>
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq] at h
  | some x =>
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.cmp.impls.PartialEqU32.eq, liftFun2] at h
    exact congrArg some h

private theorem select_partial_axioms_loop1_owner
    {mv : parse.views.ModuleViews} {ev : env.Environment} {cur mod0 disp0 mod1 disp1 val : U32}
    {iter : core.slice.iter.Iter (U32 × U32)} {copies : alloc.vec.Vec U32} {s s1 : Str} :
    ∀ (ci : Usize) (cand : U32),
      parse.views.ModuleViews.select_partial_axioms_loop0_loop0 mv ev cur mod0 disp0 iter mod1 disp1
        val copies ci s s1 = Result.ok (some cand) →
      mapGetU32 mv.owner cand = Result.ok (some val) ∧ cand ∈ copies.val := by
  partial_induct parse.views.ModuleViews.select_partial_axioms_loop0_loop0
  intro loop ih ci cand h
  dsimp only at h
  split at h
  · obtain ⟨c, hcIdx, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      cases Option.some.inj (Result.ok_injective h)
      rw [option_u32_eq_some_true hb] at ho
      have hmem : cand ∈ copies.val := by
        unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index at hcIdx
        dsimp only at hcIdx
        unfold Slice.index_usize at hcIdx
        split at hcIdx
        · simp at hcIdx
        · rename_i v hv; cases Result.ok_injective hcIdx
          exact List.mem_of_getElem? hv
      exact ⟨ho, hmem⟩
    | false =>
      obtain ⟨ci1, _, h⟩ := bind_eq_ok h
      exact ih ci1 cand h
  · cases Result.ok_injective h

private theorem declRowOK_mask_axiom {t : term.Terms} {ev : env.Environment} {d : env.Decl}
    {v : alloc.vec.Vec U32}
    (hdPart : d.«partial» = true)
    (hRow : DeclRowOK t ev d) :
    DeclRowOK t ev { d with params := v, kind := env.Kind.Axiom, unsafe_ := true, «partial» := false, identity := none } := by
  obtain ⟨hty, _, _, _, _, hRes, hlt, _⟩ := hRow
  exact ⟨hty, (fun _ _ hk => by cases hk), (fun _ _ _ _ _ _ _ _ hk => by cases hk),
    (fun _ _ _ _ _ _ _ _ _ hk => by cases hk), (fun _ _ _ hk => by cases hk),
    (fun text hc ht => by have h := hRes text hc ht; rw [hdPart] at h; cases h.2),
    hlt, fun _ hk => by cases hk⟩

/-- When `axioms.val = []` and `mv.current = some cur`, `ModuleViews.select_partial_axioms`
is the exact identity returning `(.Ok (), mv, ev)`. -/
theorem select_partial_axioms_empty {mv mv' : parse.views.ModuleViews} {ev ev' : env.Environment}
    {axioms : Slice (U32 × U32)} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hempty : axioms.val = [])
    (h : parse.views.ModuleViews.select_partial_axioms mv ev axioms = Result.ok (r, mv', ev')) :
    r = .Ok () ∧ mv' = mv ∧ ev' = ev := by
  unfold parse.views.ModuleViews.select_partial_axioms at h
  obtain ⟨cur, _, h⟩ := bind_eq_ok h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  rw [parse.views.ModuleViews.select_partial_axioms_loop0.eq_def] at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  have hnone : o = none := by
    have hlen0 : axioms.len.val = 0 := by simp [Slice.len, hempty]
    unfold core.slice.iter.IteratorSliceIter.next at hnext
    simp [hlen0] at hnext
    exact hnext.1.symm
  subst hnone
  obtain ⟨rfl, h2⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  exact ⟨rfl, rfl, rfl⟩

/-- Loop invariant for `ModuleViews.select_partial_axioms_loop0`: masks only `partial = true`
declarations owned by an imported module (`owner ≠ cur ∧ includes cur owner`, matching the
requested `(modIdx, display)` pair) as `Kind.Axiom` rows preserving original `params`/`ty` with
`unsafe_ = true`, `partial = false`, `identity = none`, preserving `EnvOK`, `NameTablesOK`,
`EnvJournaled`, safe rows (`↔`), `decls` domain, and building a pairwise-disjoint list of newly
saved original partial rows. -/
private theorem select_partial_axioms_loop_sound (hArc : ArcGetMutLaw)
    {t : term.Terms} {ctx : synthetic.Context} {cur : U32} {s : Str} :
    ∀ (iter : core.slice.iter.Iter (U32 × U32)) (mv : parse.views.ModuleViews) (ev : env.Environment)
      (r : core.result.Result Unit (error_ast.Error error.Diagnostic))
      (mv' : parse.views.ModuleViews) (ev' : env.Environment)
      (rows : U32 → Option env.Decl),
      EnvOK t ev ctx rows →
      parse.views.ModuleViews.select_partial_axioms_loop0 iter mv ev cur s = Result.ok (r, mv', ev') →
      ∃ (rows' : U32 → Option env.Decl) (added : List env.Decl),
        mv' = { mv with partial_definitions := mv'.partial_definitions } ∧
        mv'.partial_definitions.val = mv.partial_definitions.val ++ added ∧
        ev'.names = ev.names ∧
        ev'.name_keys = ev.name_keys ∧
        ev'.name_map = ev.name_map ∧
        ev'.name_intern = ev.name_intern ∧
        EnvOK t ev' ctx rows' ∧
        (NameTablesOK ev → NameTablesOK ev') ∧
        (∀ snaps, EnvJournaled ev snaps → EnvJournaled ev' snaps) ∧
        (∀ m, (rows' m).isSome = (rows m).isSome) ∧
        (∀ m d, rows' m = some d → d.unsafe_ = false → d.«partial» = false → rows m = some d) ∧
        (∀ m d, rows m = some d → d.unsafe_ = false → d.«partial» = false → rows' m = some d) ∧
        (∀ orig ∈ added,
          orig.«partial» = true ∧
          DeclRowOK t ev' orig ∧
          rows orig.name = some orig ∧
          (∃ owner, mapGetU32 mv.owner orig.name = Result.ok (some owner) ∧
            owner ≠ cur ∧ parse.views.ModuleViews.includes mv cur owner = Result.ok true ∧
            ∃ modIdx display,
              mapGetU32 mv.modules modIdx = Result.ok (some owner) ∧
              (orig.name = display ∨
                ∃ copies, mapGetU32Vec mv.copies display = Result.ok (some copies) ∧
                  orig.name ∈ copies.val)) ∧
          ∃ masked,
            rows' orig.name = some masked ∧
            masked.name = orig.name ∧
            masked.params = orig.params ∧
            masked.ty = orig.ty ∧
            masked.kind = env.Kind.Axiom ∧
            masked.unsafe_ = true ∧
            masked.«partial» = false ∧
            masked.identity = none) ∧
        added.Pairwise (fun a b => a.name ≠ b.name) ∧
        (∀ m, rows' m ≠ rows m → ∃ orig ∈ added, orig.name = m) ∧
        (∀ m d, rows m = some d → d.«partial» = false → rows' m = some d) := by
  partial_induct parse.views.ModuleViews.select_partial_axioms_loop0
  intro loop ih iter mv ev r mv' ev' rows hE h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨rfl, h2⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact ⟨rows, [], rfl, by simp, rfl, rfl, rfl, rfl, hE, fun hnt => hnt, fun _ hj => hj,
      fun _ => rfl, fun _ _ hr _ _ => hr, fun _ _ hr _ _ => hr,
      (fun _ hm => by cases hm), List.Pairwise.nil, fun _ hne => (hne rfl).elim, fun _ _ hr _ => hr⟩
  | some p =>
    rcases p with ⟨module, display⟩
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
    cases r1 with
    | Err e =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨rfl, h2⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      exact ⟨rows, [], rfl, by simp, rfl, rfl, rfl, rfl, hE, fun hnt => hnt, fun _ hj => hj,
        fun _ => rfl, fun _ _ hr _ _ => hr, fun _ _ hr _ _ => hr,
        (fun _ hm => by cases hm), List.Pairwise.nil, fun _ hne => (hne rfl).elim, fun _ _ hr _ => hr⟩
    | Ok val =>
      have hModVal : mapGetU32 mv.modules module = Result.ok (some val) := by
        unfold core.option.Option.ok_or at hr1
        cases o1 with
        | none => cases Result.ok_injective hr1
        | some v => cases core.result.Result.Ok.inj (Result.ok_injective hr1); exact ho1
      dsimp only at h
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨rfl, h2⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        exact ⟨rows, [], rfl, by simp, rfl, rfl, rfl, rfl, hE, fun hnt => hnt, fun _ hj => hj,
          fun _ => rfl, fun _ _ hr _ _ => hr, fun _ _ hr _ _ => hr,
          (fun _ hm => by cases hm), List.Pairwise.nil, fun _ hne => (hne rfl).elim, fun _ _ hr _ => hr⟩
      · rename_i hValNeCur
        obtain ⟨b, hbInc, h⟩ := bind_eq_ok h
        cases b with
        | false =>
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨rfl, h2⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          exact ⟨rows, [], rfl, by simp, rfl, rfl, rfl, rfl, hE, fun hnt => hnt, fun _ hj => hj,
            fun _ => rfl, fun _ _ hr _ _ => hr, fun _ _ hr _ _ => hr,
            (fun _ hm => by cases hm), List.Pairwise.nil, fun _ hne => (hne rfl).elim, fun _ _ hr _ => hr⟩
        | true =>
          obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
          obtain ⟨nOpt, hnOpt, h⟩ := bind_eq_ok h
          obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          cases r2 with
          | Err e =>
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨rfl, h2⟩ := Prod.mk.inj (Result.ok_injective h)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
            exact ⟨rows, [], rfl, by simp, rfl, rfl, rfl, rfl, hE, fun hnt => hnt, fun _ hj => hj,
              fun _ => rfl, fun _ _ hr _ _ => hr, fun _ _ hr _ _ => hr,
              (fun _ hm => by cases hm), List.Pairwise.nil, fun _ hne => (hne rfl).elim, fun _ _ hr _ => hr⟩
          | Ok val1 =>
            have hOwVal1 : mapGetU32 mv.owner val1 = Result.ok (some val) ∧
                (val1 = display ∨
                  ∃ copies, mapGetU32Vec mv.copies display = Result.ok (some copies) ∧
                    val1 ∈ copies.val) := by
              unfold core.option.Option.ok_or at hr2
              cases nOpt with
              | none => cases Result.ok_injective hr2
              | some n1 =>
                cases core.result.Result.Ok.inj (Result.ok_injective hr2)
                cases o2 with
                | none =>
                  obtain ⟨o3, ho3, hnOpt⟩ := bind_eq_ok hnOpt
                  obtain ⟨b1, hb1, hnOpt⟩ := bind_eq_ok hnOpt
                  unfold core.bool.Bool.then_some at hnOpt
                  cases b1 with
                  | false => simp at hnOpt
                  | true =>
                    simp only [↓reduceIte] at hnOpt
                    cases Option.some.inj (Result.ok_injective hnOpt)
                    rw [option_u32_eq_some_true hb1] at ho3
                    exact ⟨ho3, .inl rfl⟩
                | some copies =>
                  obtain ⟨how1, hmem1⟩ := select_partial_axioms_loop1_owner 0#usize val1 hnOpt
                  exact ⟨how1, .inr ⟨copies, ho2, hmem1⟩⟩
            obtain ⟨m, hm, h⟩ := bind_eq_ok h
            obtain ⟨o3, ho3, h⟩ := bind_eq_ok h
            obtain ⟨r3, hr3, h⟩ := bind_eq_ok h
            cases r3 with
            | Err e =>
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              obtain ⟨rfl, h2⟩ := Prod.mk.inj (Result.ok_injective h)
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
              exact ⟨rows, [], rfl, by simp, rfl, rfl, rfl, rfl, hE, fun hnt => hnt, fun _ hj => hj,
                fun _ => rfl, fun _ _ hr _ _ => hr, fun _ _ hr _ _ => hr,
                (fun _ hm => by cases hm), List.Pairwise.nil, fun _ hne => (hne rfl).elim, fun _ _ hr _ => hr⟩
            | Ok val2 =>
              have hRowVal2 : rows val1 = some val2 := by
                unfold env.Environment.impl.decls at hm
                cases Result.ok_injective hm
                unfold core.option.Option.ok_or at hr3
                cases o3 with
                | none => cases Result.ok_injective hr3
                | some d0 =>
                  cases core.result.Result.Ok.inj (Result.ok_injective hr3)
                  have hmap := hE.table.map val1
                  unfold lookupDeclInMap at hmap
                  simp only [alloc.sync.Arc.deref] at ho3
                  rw [ho3] at hmap
                  exact (Result.ok_injective hmap).symm
              have hNameEq : val2.name = val1 := hE.table.names val1 val2 hRowVal2
              simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
              split at h
              · rename_i hpart
                obtain ⟨v, hvClone, h⟩ := bind_eq_ok h
                have hvEq : v = val2.params := vec_clone_u32_eq hvClone
                simp only [alloc.sync.Arc.clone] at h
                obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
                simp only [alloc.sync.Arc.new] at h
                obtain ⟨ev2, hrep, h⟩ := bind_eq_ok h
                have hv1Eq := vec_push_val_eq_m4 hv1
                let dMask : env.Decl :=
                  { val2 with
                    «name» := val1, params := v, kind := env.Kind.Axiom,
                    unsafe_ := true, «partial» := false, identity := none }
                have hRowOrig : DeclRowOK t ev val2 := declRowOK_of_envOK hE hRowVal2
                have hRowMask : DeclRowOK t ev dMask := by
                  have := declRowOK_mask_axiom (v := v) hpart hRowOrig
                  simpa [dMask, hNameEq] using this
                obtain ⟨hNm2, hK2, hMap2, hInt2, _, hE2, hnt2, hSB2, hSF2⟩ :=
                  replace_view_declaration_envOK hArc hE hRowMask
                    (fun d0 hd0 => by
                      have : d0 = val2 := Option.some.inj (hd0.symm.trans hRowVal2)
                      subst this; exact .inr hpart)
                    (.inl rfl) hrep
                have hJ2 : ∀ snaps, EnvJournaled ev snaps → EnvJournaled ev2 snaps :=
                  fun _ hj => replace_view_declaration_journaled hArc hj hrep
                let rows2 := Function.update rows val1 (some dMask)
                have hE2' : EnvOK t ev2 ctx rows2 := hE2
                obtain ⟨rows', added', hmv', hpd', hNm', hK', hMap', hInt', hE', hnt', hJ',
                  hDom', hSB', hSF', hAdded', hPW', hDiff', hKeepUnsafe'⟩ :=
                  ih iter1 { mv with partial_definitions := v1 } ev2 r mv' ev' rows2 hE2' h
                refine ⟨rows', val2 :: added', ?_, ?_, hNm'.trans hNm2, hK'.trans hK2,
                  hMap'.trans hMap2, hInt'.trans hInt2, hE', fun hnt => hnt' (hnt2 hnt),
                  fun snaps hj => hJ' snaps (hJ2 snaps hj),
                  ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · rw [hmv']
                · rw [hpd', hv1Eq, List.append_assoc, List.singleton_append]
                · intro m'
                  rw [hDom']
                  by_cases hm' : m' = val1
                  · subst hm'; simp [rows2, hRowVal2]
                  · simp [rows2, hm']
                · intro m' d' hr hu hp
                  exact hSB2 m' d' (hSB' m' d' hr hu hp) hu hp
                · intro m' d' hr hu hp
                  exact hSF' m' d' (hSF2 m' d' hr hu hp) hu hp
                · intro orig horig
                  rcases List.mem_cons.mp horig with rfl | hmem
                  · refine ⟨hpart, ?_, by rw [hNameEq]; exact hRowVal2,
                      ⟨val, by rw [hNameEq]; exact hOwVal1.1, hValNeCur, hbInc,
                        module, display, hModVal, by rw [hNameEq]; exact hOwVal1.2⟩,
                      dMask, ?_, by rw [hNameEq], hvEq, rfl, rfl, rfl, rfl, rfl⟩
                    · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hRowOrig
                      exact ⟨c1, c2, c3, c4, c5, fun text hc ht => c6 text (by rw [hNm', hNm2] at hc; exact hc) ht,
                        by rw [hNm', hNm2]; exact c7, c8⟩
                    · rw [hNameEq]
                      exact hKeepUnsafe' val1 dMask (by simp [rows2]) rfl
                  · obtain ⟨hpO, hRO, hr2O, hOwO, masked, hmR, hmN, hmP, hmT, hmK, hmU, hmPa, hmId⟩ := hAdded' orig hmem
                    have hne : orig.name ≠ val1 := by
                      intro hEq; rw [hEq] at hr2O
                      simp [rows2] at hr2O; cases hr2O; simp [dMask] at hpO
                    exact ⟨hpO, hRO, by simpa [rows2, hne] using hr2O, hOwO,
                      masked, hmR, hmN, hmP, hmT, hmK, hmU, hmPa, hmId⟩
                · refine List.Pairwise.cons ?_ hPW'
                  intro b hb heq
                  obtain ⟨hpB, _, hr2B, _⟩ := hAdded' b hb
                  rw [← heq, hNameEq] at hr2B
                  simp [rows2] at hr2B; cases hr2B; simp [dMask] at hpB
                · intro m' hne
                  by_cases hm' : m' = val1
                  · exact ⟨val2, List.mem_cons_self .., hNameEq.trans hm'.symm⟩
                  · have hne2 : rows' m' ≠ rows2 m' := by simpa [rows2, hm'] using hne
                    obtain ⟨orig, horig, hnm⟩ := hDiff' m' hne2
                    exact ⟨orig, List.mem_cons_of_mem _ horig, hnm⟩
                · intro m' d' hr hnp
                  by_cases hm' : m' = val1
                  · subst hm'
                    have : d' = val2 := Option.some.inj (hr.symm.trans hRowVal2)
                    subst this; rw [hpart] at hnp; cases hnp
                  · exact hKeepUnsafe' m' d' (by simpa [rows2, hm'] using hr) hnp
              · obtain ⟨_, _, h⟩ := bind_eq_ok h
                obtain ⟨rfl, h2⟩ := Prod.mk.inj (Result.ok_injective h)
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
                exact ⟨rows, [], rfl, by simp, rfl, rfl, rfl, rfl, hE, fun hnt => hnt, fun _ hj => hj,
                  fun _ => rfl, fun _ _ hr _ _ => hr, fun _ _ hr _ _ => hr,
                  (fun _ hm => by cases hm), List.Pairwise.nil, fun _ hne => (hne rfl).elim, fun _ _ hr _ => hr⟩

/-- `ModuleViews.select_partial_axioms` preserves `EnvOK`, `NameTablesOK`, `EnvJournaled`,
`decls` domain, safe rows (`↔`), and appends a pairwise-disjoint list of masked `partial = true`
original rows satisfying the full `PartialMaskCoherent` metadata. -/
theorem select_partial_axioms_sound (hArc : ArcGetMutLaw)
    {t : term.Terms} {ctx : synthetic.Context}
    {mv mv' : parse.views.ModuleViews} {ev ev' : env.Environment}
    {axioms : Slice (U32 × U32)} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows)
    (h : parse.views.ModuleViews.select_partial_axioms mv ev axioms = Result.ok (r, mv', ev')) :
    ∃ (cur : U32) (rows' : U32 → Option env.Decl) (added : List env.Decl),
      mv.current = some cur ∧
      mv' = { mv with partial_definitions := mv'.partial_definitions } ∧
      mv'.partial_definitions.val = mv.partial_definitions.val ++ added ∧
      ev'.names = ev.names ∧
      ev'.name_keys = ev.name_keys ∧
      ev'.name_map = ev.name_map ∧
      ev'.name_intern = ev.name_intern ∧
      EnvOK t ev' ctx rows' ∧
      (NameTablesOK ev → NameTablesOK ev') ∧
      (∀ snaps, EnvJournaled ev snaps → EnvJournaled ev' snaps) ∧
      (∀ m, (rows' m).isSome = (rows m).isSome) ∧
      (∀ m d, rows' m = some d → d.unsafe_ = false → d.«partial» = false → rows m = some d) ∧
      (∀ m d, rows m = some d → d.unsafe_ = false → d.«partial» = false → rows' m = some d) ∧
      (∀ orig ∈ added,
        orig.«partial» = true ∧
        DeclRowOK t ev' orig ∧
        rows orig.name = some orig ∧
        (∃ owner, mapGetU32 mv.owner orig.name = Result.ok (some owner) ∧
          owner ≠ cur ∧ parse.views.ModuleViews.includes mv cur owner = Result.ok true ∧
          ∃ modIdx display,
            mapGetU32 mv.modules modIdx = Result.ok (some owner) ∧
            (orig.name = display ∨
              ∃ copies, mapGetU32Vec mv.copies display = Result.ok (some copies) ∧
                orig.name ∈ copies.val)) ∧
        ∃ masked,
          rows' orig.name = some masked ∧
          masked.name = orig.name ∧
          masked.params = orig.params ∧
          masked.ty = orig.ty ∧
          masked.kind = env.Kind.Axiom ∧
          masked.unsafe_ = true ∧
          masked.«partial» = false ∧
          masked.identity = none) ∧
      added.Pairwise (fun a b => a.name ≠ b.name) ∧
      (∀ m, rows' m ≠ rows m → ∃ orig ∈ added, orig.name = m) ∧
      (∀ m d, rows m = some d → d.«partial» = false → rows' m = some d) := by
  unfold parse.views.ModuleViews.select_partial_axioms at h
  obtain ⟨cur, hcurExp, h⟩ := bind_eq_ok h
  have hCurEq : mv.current = some cur := by
    unfold core.option.Option.expect at hcurExp
    cases h0 : mv.current with
    | none => simp [h0] at hcurExp
    | some c => rw [h0] at hcurExp; cases Result.ok_injective hcurExp; rfl
  obtain ⟨iter, _, h⟩ := bind_eq_ok h
  obtain ⟨rows', added, rest⟩ := select_partial_axioms_loop_sound hArc iter mv ev r mv' ev' rows hE h
  exact ⟨cur, rows', added, hCurEq, rest⟩

private theorem restore_partial_definitions_loop_sound (hArc : ArcGetMutLaw)
    {t : term.Terms} {ctx : synthetic.Context} :
    ∀ (xs : List env.Decl) (ev ev' : env.Environment) (rows : U32 → Option env.Decl),
      EnvOK t ev ctx rows →
      (∀ orig ∈ xs,
        orig.«partial» = true ∧
        DeclRowOK t ev orig ∧
        ∃ masked, rows orig.name = some masked ∧ masked.name = orig.name ∧
          (masked.unsafe_ = true ∨ masked.«partial» = true)) →
      parse.views.ModuleViews.restore_partial_definitions_loop ⟨xs⟩ ev = Result.ok ev' →
      ∃ rows' : U32 → Option env.Decl,
        ev'.names = ev.names ∧
        ev'.name_keys = ev.name_keys ∧
        ev'.name_map = ev.name_map ∧
        ev'.name_intern = ev.name_intern ∧
        EnvOK t ev' ctx rows' ∧
        (NameTablesOK ev → NameTablesOK ev') ∧
        (∀ snaps, EnvJournaled ev snaps → EnvJournaled ev' snaps) ∧
        (∀ m, (rows' m).isSome = (rows m).isSome) ∧
        (∀ m d, rows' m = some d → d.unsafe_ = false → d.«partial» = false → rows m = some d) ∧
        (∀ m d, rows m = some d → d.unsafe_ = false → d.«partial» = false → rows' m = some d) ∧
        (∀ m, (∀ orig ∈ xs, orig.name ≠ m) → rows' m = rows m) ∧
        (xs.Pairwise (fun a b => a.name ≠ b.name) → ∀ orig ∈ xs, rows' orig.name = some orig) := by
  intro xs
  induction xs with
  | nil =>
    intro ev ev' rows hE _ h
    rw [parse.views.ModuleViews.restore_partial_definitions_loop.eq_def] at h
    simp only [alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.drainIterator, StdModel.drainNext, bind_ok] at h
    cases Result.ok_injective h
    exact ⟨rows, rfl, rfl, rfl, rfl, hE, fun hnt => hnt, fun _ hj => hj, fun _ => rfl,
      fun _ _ hr _ _ => hr, fun _ _ hr _ _ => hr, fun _ _ => rfl, fun _ _ hm => by cases hm⟩
  | cons d rest ih =>
    intro ev ev' rows hE hxs h
    rw [parse.views.ModuleViews.restore_partial_definitions_loop.eq_def] at h
    simp only [alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.drainIterator, StdModel.drainNext, bind_ok] at h
    obtain ⟨ev1, hrep, h⟩ := bind_eq_ok h
    obtain ⟨hdPart, hdRow, masked, hMasked, _, hMaskedNS⟩ := hxs d (List.mem_cons_self ..)
    obtain ⟨hNm1, hK1, hMap1, hInt1, _, hE1, hnt1, hSB1, hSF1⟩ :=
      replace_view_declaration_envOK hArc hE hdRow
        (fun d0 hd0 => by
          have : d0 = masked := Option.some.inj (hd0.symm.trans hMasked)
          subst this; exact hMaskedNS)
        (.inr hdPart) hrep
    have hJ1 : ∀ snaps, EnvJournaled ev snaps → EnvJournaled ev1 snaps :=
      fun _ hj => replace_view_declaration_journaled hArc hj hrep
    let rows1 := Function.update rows d.name (some d)
    have hE1' : EnvOK t ev1 ctx rows1 := hE1
    have hRest : ∀ orig ∈ rest, orig.«partial» = true ∧ DeclRowOK t ev1 orig ∧
        ∃ m0, rows1 orig.name = some m0 ∧ m0.name = orig.name ∧ (m0.unsafe_ = true ∨ m0.«partial» = true) := by
      intro orig horig
      obtain ⟨hpO, hRO, m0, hm0, hm0n, hm0ns⟩ := hxs orig (List.mem_cons_of_mem _ horig)
      refine ⟨hpO, ?_, ?_⟩
      · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hRO
        exact ⟨c1, c2, c3, c4, c5, fun text hc ht => c6 text (by rw [hNm1] at hc; exact hc) ht,
          by rw [hNm1]; exact c7, c8⟩
      · by_cases hEq : orig.name = d.name
        · exact ⟨d, by simp [rows1, hEq], hEq.symm, .inr hdPart⟩
        · exact ⟨m0, by simpa [rows1, hEq] using hm0, hm0n, hm0ns⟩
    obtain ⟨rows', hNm', hK', hMap', hInt', hE', hnt', hJ', hDom', hSB', hSF', hOther', hSet'⟩ :=
      ih ev1 ev' rows1 hE1' hRest h
    refine ⟨rows', hNm'.trans hNm1, hK'.trans hK1, hMap'.trans hMap1, hInt'.trans hInt1,
      hE', fun hnt => hnt' (hnt1 hnt), fun snaps hj => hJ' snaps (hJ1 snaps hj),
      ?_, ?_, ?_, ?_, ?_⟩
    · intro m
      rw [hDom']
      by_cases hm : m = d.name
      · subst hm; simp [rows1, hMasked]
      · simp [rows1, hm]
    · intro m d' hr hu hp
      exact hSB1 m d' (hSB' m d' hr hu hp) hu hp
    · intro m d' hr hu hp
      exact hSF' m d' (hSF1 m d' hr hu hp) hu hp
    · intro m hnot
      have hne : m ≠ d.name := (hnot d (List.mem_cons_self ..)).symm
      rw [hOther' m (fun orig horig => hnot orig (List.mem_cons_of_mem _ horig))]
      simp [rows1, hne]
    · intro hpw orig horig
      obtain ⟨hNotIn, hpwRest⟩ := List.pairwise_cons.mp hpw
      rcases List.mem_cons.mp horig with rfl | hmem
      · rw [hOther' orig.name (fun b hb => (hNotIn b hb).symm)]
        simp [rows1]
      · exact hSet' hpwRest orig hmem

/-- `ModuleViews.restore_partial_definitions` drains `mv.partial_definitions` to `[]`, restores
every masked partial declaration in `ev`, preserves `EnvOK`, `NameTablesOK`, **`EnvJournaled`**,
`decls` domain, and safe rows (`↔`), and restores exact `rows_orig` whenever all differences from
`rows_orig` are covered by a pairwise-disjoint `mv.partial_definitions`. -/
theorem restore_partial_definitions_sound (hArc : ArcGetMutLaw)
    {t : term.Terms} {ctx : synthetic.Context}
    {mv mv' : parse.views.ModuleViews} {ev ev' : env.Environment}
    {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows)
    (hPart : ∀ orig ∈ mv.partial_definitions.val,
      orig.«partial» = true ∧
      DeclRowOK t ev orig ∧
      ∃ masked, rows orig.name = some masked ∧ masked.name = orig.name ∧
        (masked.unsafe_ = true ∨ masked.«partial» = true))
    (h : parse.views.ModuleViews.restore_partial_definitions mv ev = Result.ok (mv', ev')) :
    ∃ rows' : U32 → Option env.Decl,
      mv' = { mv with partial_definitions := mv'.partial_definitions } ∧
      mv'.partial_definitions.val = [] ∧
      ev'.names = ev.names ∧
      ev'.name_keys = ev.name_keys ∧
      ev'.name_map = ev.name_map ∧
      ev'.name_intern = ev.name_intern ∧
      EnvOK t ev' ctx rows' ∧
      (NameTablesOK ev → NameTablesOK ev') ∧
      (∀ snaps, EnvJournaled ev snaps → EnvJournaled ev' snaps) ∧
      (∀ m, (rows' m).isSome = (rows m).isSome) ∧
      (∀ m d, rows' m = some d → d.unsafe_ = false → d.«partial» = false → rows m = some d) ∧
      (∀ m d, rows m = some d → d.unsafe_ = false → d.«partial» = false → rows' m = some d) ∧
      (∀ m, (∀ orig ∈ mv.partial_definitions.val, orig.name ≠ m) → rows' m = rows m) ∧
      (mv.partial_definitions.val.Pairwise (fun a b => a.name ≠ b.name) →
        ∀ orig ∈ mv.partial_definitions.val, rows' orig.name = some orig) := by
  unfold parse.views.ModuleViews.restore_partial_definitions at h
  obtain ⟨⟨iter, v⟩, hdrain, h⟩ := bind_eq_ok h
  have hdrainEq : iter = ⟨mv.partial_definitions.val⟩ ∧ v.val = [] := by
    unfold alloc.vec.Vec.drain core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds at hdrain
    simp only [core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound,
      core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound,
      alloc.vec.Vec.len, bind_ok] at hdrain
    split at hdrain
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hdrain)
      exact ⟨by simp, by simp⟩
    · simp at hdrain
  rcases hdrainEq with ⟨rfl, hvEmpty⟩
  obtain ⟨ev2, hloop, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨rows', hNm, hK, hMap, hInt, hE', hnt, hJ, hDom, hSB, hSF, hOther, hSet⟩ :=
    restore_partial_definitions_loop_sound hArc mv.partial_definitions.val ev ev2 rows hE hPart hloop
  exact ⟨rows', rfl, hvEmpty, hNm, hK, hMap, hInt, hE', hnt, hJ, hDom, hSB, hSF, hOther, hSet⟩

private theorem envOK_ctx_of_rows_eq {t : term.Terms} {ev ev' : env.Environment}
    {ctx ctx' : synthetic.Context} {rows : U32 → Option env.Decl}
    (hNm : ev'.names = ev.names)
    (hMap : ev'.name_map = ev.name_map)
    (hE' : EnvOK t ev' ctx rows)
    (hEc : EnvOK t ev ctx' rows) :
    EnvOK t ev' ctx' rows :=
  { hE' with
    reservedNamed := fun text n ht hr => by
      rw [hNm]
      exact hEc.reservedNamed text n ht ((resolve_congr (fun _ => by unfold nameGet; rw [hMap]) ctx' text).symm.trans hr) }

private theorem staticWorld_eq_of_rows_eq {t : term.Terms} {ev ev' : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows) (hE' : EnvOK t ev' ctx rows)
    (hNm : ev'.names = ev.names) (hK : ev'.name_keys = ev.name_keys) (hMap : ev'.name_map = ev.name_map) :
    staticWorld t ev' ctx kn = staticWorld t ev ctx kn := by
  have hAuthEq : ∀ m, (staticWorld t ev' ctx kn).authorized m ↔ (staticWorld t ev ctx kn).authorized m := fun m => by
    constructor
    · intro h
      dsimp only [staticWorld] at h ⊢
      obtain ⟨hnat, hnm⟩ := h
      refine ⟨by unfold env.Environment.impl.names at hnat ⊢; rw [hNm] at hnat; exact hnat, ?_⟩
      exact nativeMatch_of_safe_decls (by rw [hK]; exact IndexExtends.refl _)
        (by rw [hNm]; exact IndexExtends.refl _)
        (fun text k hr => (resolve_congr (fun _ => by unfold nameGet; rw [hMap]) ctx text).symm.trans hr)
        (fun k d hd _ _ => by
          have h1' := hE'.table.map k; rw [hd] at h1'
          rw [hE.table.map k, ← Result.ok_injective h1']) hnm
    · intro h
      dsimp only [staticWorld] at h ⊢
      obtain ⟨hnat, hnm⟩ := h
      refine ⟨by unfold env.Environment.impl.names at hnat ⊢; rw [hNm]; exact hnat, ?_⟩
      exact nativeMatch_of_safe_decls (by rw [hK]; exact IndexExtends.refl _)
        (by rw [hNm]; exact IndexExtends.refl _)
        (fun text k hr => (resolve_congr (fun _ => by unfold nameGet; rw [hMap]) ctx text).trans hr)
        (fun k d hd _ _ => by
          have h0' := hE.table.map k; rw [hd] at h0'
          rw [hE'.table.map k, ← Result.ok_injective h0']) hnm
  have hDeclEq : (staticWorld t ev' ctx kn).decl = (staticWorld t ev ctx kn).decl := by
    funext m
    rw [staticWorld_decl_eq_rows hE', staticWorld_decl_eq_rows hE]
  have hNatOpEq : (staticWorld t ev' ctx kn).natOp = (staticWorld t ev ctx kn).natOp := by
    funext m; unfold staticWorld env.Environment.impl.names; dsimp only; rw [hNm]
  cases hW' : staticWorld t ev' ctx kn with | mk n1 sl1 l1 d1 k1 no1 a1 =>
  cases hW : staticWorld t ev ctx kn with | mk n2 sl2 l2 d2 k2 no2 a2 =>
  have hd : d1 = d2 := by rw [hW', hW] at hDeclEq; exact hDeclEq
  have hno : no1 = no2 := by rw [hW', hW] at hNatOpEq; exact hNatOpEq
  have ha : a1 = a2 := by
    funext m; apply propext
    have := hAuthEq m; rw [hW', hW] at this; exact this
  have hnd : n1 = n2 := by
    have : (staticWorld t ev' ctx kn).node = (staticWorld t ev ctx kn).node := rfl
    rw [hW', hW] at this; exact this
  have hsl : sl1 = sl2 := by
    have : (staticWorld t ev' ctx kn).srcLevel = (staticWorld t ev ctx kn).srcLevel := rfl
    rw [hW', hW] at this; exact this
  have hlv : l1 = l2 := by
    have : (staticWorld t ev' ctx kn).level = (staticWorld t ev ctx kn).level := rfl
    rw [hW', hW] at this; exact this
  have hkn : k1 = k2 := by
    have : (staticWorld t ev' ctx kn).known = (staticWorld t ev ctx kn).known := rfl
    rw [hW', hW] at this; exact this
  subst hd hno ha hnd hsl hlv hkn; rfl

private theorem storePoolEntryOK_of_rows_eq {inp inp' : parse.Input} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {st : nbe.Store}
    (ht : inp'.t = inp.t) (hctx : inp'.context = inp.context)
    (hgen : inp'.generations = inp.generations) (hjb : inp'.jobs = inp.jobs)
    (hNm : inp'.env.names = inp.env.names) (hK : inp'.env.name_keys = inp.env.name_keys)
    (hMap : inp'.env.name_map = inp.env.name_map)
    (hE' : EnvOK inp.t inp'.env ctx rows)
    (h : StorePoolEntryOK inp rows st) :
    StorePoolEntryOK inp' rows st := by
  rcases h with hNone | ⟨ctx', G', g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
  · exact .inl hNone
  · refine .inr ⟨ctx', G', g1, g2, by rw [hgen]; exact g3,
      by rw [hctx]; exact g4, by rw [hjb]; exact g5,
      fun o s0 hm => (resolve_congr (fun _ => by unfold nameGet; rw [hMap]) ctx' s0).trans (g6 o s0 hm),
      by rw [ht]; exact envOK_ctx_of_rows_eq hNm hMap hE' g7, ?_, g9⟩
    have hE'c : EnvOK inp.t inp'.env ctx' rows := envOK_ctx_of_rows_eq hNm hMap hE' g7
    have hW := staticWorld_eq_of_rows_eq (kn := ctx'.known) g7 hE'c hNm hK hMap
    rw [ht, hW]
    exact StoreInv.env_congr_rows g8 g7 hE'c

private theorem clear_checking_stores_frame {inp inp' : parse.Input}
    (h : parse.transaction.Input.clear_checking_stores inp = Result.ok inp') :
    inp' = { inp with stores := inp'.stores, checks := inp'.checks, context_reset := true } ∧
    inp'.stores.val = [] ∧
    (∀ W' ev', StoreInv W' Ghost.init inp'.checks ev') := by
  unfold parse.transaction.Input.clear_checking_stores at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hvEmpty : v.val = [] := by
    unfold alloc.vec.Vec.clear at hv; cases Result.ok_injective hv; rfl
  exact ⟨rfl, hvEmpty, fun W' ev' => (store_default_inv hs).1⟩

private theorem poisoned_cov_of_safe_eq {T : M4Target} {rows rows' : U32 → Option env.Decl}
    (hSF : ∀ m d, rows m = some d → d.unsafe_ = false → d.«partial» = false → rows' m = some d)
    (hOld : ∃ rows_clean : U32 → Option env.Decl,
      (∀ n d, rows_clean n = some d → rows n = some d) ∧
      (∀ n d, rows_clean n = some d → d.unsafe_ = false → d.«partial» = false →
        ∃ occ, T.base.B.resolve n = some occ) ∧
      (∀ n occ, T.base.B.resolve n = some occ →
        ∃ d, rows_clean n = some d ∧ d.unsafe_ = false ∧ d.«partial» = false)) :
    ∃ rows_clean : U32 → Option env.Decl,
      (∀ n d, rows_clean n = some d → rows' n = some d) ∧
      (∀ n d, rows_clean n = some d → d.unsafe_ = false → d.«partial» = false →
        ∃ occ, T.base.B.resolve n = some occ) ∧
      (∀ n occ, T.base.B.resolve n = some occ →
        ∃ d, rows_clean n = some d ∧ d.unsafe_ = false ∧ d.«partial» = false) := by
  obtain ⟨rc, hSub, hCov, hRet⟩ := hOld
  refine ⟨fun n => match rc n with
      | some d => if d.unsafe_ = false ∧ d.«partial» = false then some d else none
      | none => none, ?_, ?_, ?_⟩
  · intro n d h
    dsimp only at h
    cases hr : rc n with
    | none => rw [hr] at h; cases h
    | some d0 =>
      rw [hr] at h; dsimp only at h
      split at h
      · rename_i hs; cases Option.some.inj h
        exact hSF n d (hSub n d hr) hs.1 hs.2
      · cases h
  · intro n d h hu hp
    dsimp only at h
    cases hr : rc n with
    | none => rw [hr] at h; cases h
    | some d0 =>
      rw [hr] at h; dsimp only at h
      split at h
      · cases Option.some.inj h; exact hCov n d hr hu hp
      · cases h
  · intro n occ hres
    obtain ⟨d, hrc, hu, hp⟩ := hRet n occ hres
    exact ⟨d, by dsimp only; rw [hrc]; simp only [hu, hp, and_self, ↓reduceIte], hu, hp⟩

private theorem viewRoutingCoherent_of_dom_eq {inp inp' : parse.Input}
    {rows rows' : U32 → Option env.Decl}
    (hVrc : ViewRoutingCoherent inp rows)
    (hDom : ∀ m, (rows' m).isSome = (rows m).isSome)
    (hMap : inp'.env.name_map = inp.env.name_map)
    (hcur : inp'.views.current = inp.views.current)
    (hloc : inp'.views.«local» = inp.views.«local»)
    (hmint : inp'.views.minted = inp.views.minted)
    (hcop : inp'.views.copies = inp.views.copies)
    (hcopOf : inp'.views.copy_of = inp.views.copy_of)
    (how : inp'.views.owner = inp.views.owner)
    (hclo : inp'.views.closures = inp.views.closures) :
    ViewRoutingCoherent inp' rows' := by
  have hNoneEq : ∀ c, rows c = none → rows' c = none := fun c hr => by
    have hd := hDom c; rw [hr] at hd
    cases h' : rows' c with
    | none => rfl
    | some _ => rw [h'] at hd; simp at hd
  refine ⟨fun h0 => by rw [hloc, hmint]; exact hVrc.1 (hcur ▸ h0), fun cur hcur' => ?_,
    ⟨by rw [hloc]; exact hVrc.2.2.1,
     fun text => by unfold nameGet; rw [hMap]; exact hVrc.2.2.2.1 text,
     by rw [how]; exact hVrc.2.2.2.2.1,
     fun cur hc => by rw [hclo]; exact hVrc.2.2.2.2.2.1 cur (hcur.symm.trans hc),
     by rw [hclo]; exact hVrc.2.2.2.2.2.2⟩⟩
  have hcur0 : inp.views.current = some cur := hcur.symm.trans hcur'
  refine ⟨fun d c hl => ?_, fun c d hm => ?_⟩
  · rw [hloc] at hl
    rcases (hVrc.2.1 cur hcur0).1 d c hl with ⟨hcd, hv, copies, hcp, hmem⟩ | hm
    · refine .inl ⟨hcd, ?_, copies, by rw [hcop]; exact hcp, hmem⟩
      unfold ViewVisible parse.views.ModuleViews.visible parse.views.ModuleViews.includes at hv ⊢
      rw [hcur, how, hclo]; exact hv
    · exact .inr (by rw [hmint]; exact hm)
  · rw [hmint] at hm
    obtain ⟨hl, hstM⟩ := (hVrc.2.1 cur hcur0).2 c d hm
    refine ⟨by rw [hloc]; exact hl, ?_⟩
    rcases hstM with hr | ⟨hne, how0, hco0, copies, hcp, hcm⟩
    · exact .inl (hNoneEq c hr)
    · exact .inr ⟨hne, by rw [how]; exact how0, by rw [hcopOf]; exact hco0, copies, by rw [hcop]; exact hcp, hcm⟩

/-- **Headline Theorem (`parse.views.Input.restore_partial_definitions` Soundness):**
when `inp.jobs.val = []`, restores every masked partial definition to its exact original
`partial = true` row (using `PartialMaskCoherent`'s built-in `Pairwise`), drains
`inp'.views.partial_definitions.val = []`, clears `stores` and resets `checks` when any mask was
active, preserves `M4InputCoupled` and **`EnvJournaled`** unconditionally (both unpoisoned and
poisoned), and preserves `WorldAgreesC` when unpoisoned and non-reset. -/
theorem input_restore_partial_definitions_coupled (hArc : ArcGetMutLaw)
    {inp inp' : parse.Input} {T : M4Target}
    (hJobsEmpty : inp.jobs.val = [])
    (hC : M4InputCoupled inp T)
    (h : parse.views.Input.restore_partial_definitions inp = Result.ok inp') :
    inp'.views.partial_definitions.val = [] ∧
    inp'.t = inp.t ∧ inp'.context = inp.context ∧ inp'.root = inp.root ∧
    inp'.views.current = inp.views.current ∧ inp'.views.«local» = inp.views.«local» ∧
    inp'.views.minted = inp.views.minted ∧ inp'.views.copies = inp.views.copies ∧
    inp'.jobs = inp.jobs ∧ inp'.transaction = inp.transaction ∧
    inp'.transaction_failed = inp.transaction_failed ∧
    (∀ orig ∈ inp.views.partial_definitions.val,
      env.Environment.get inp'.env orig.name = Result.ok (.Ok orig)) ∧
    M4InputCoupled inp' T ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) ∧
    (∀ {hE₀ : EnvWF T.base.E},
      inp.transaction_failed = false →
      inp.context_reset = false →
      inp.pending_batch = none →
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE₀) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE₀)) := by
  obtain ⟨rows, ctx, hroot, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hknOK, hPmc, hVrc, hFp,
    hNoPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC
  unfold parse.views.Input.restore_partial_definitions at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | false =>
    cases Result.ok_injective h
    have hpdEmpty : inp.views.partial_definitions.val = [] := by
      unfold parse.views.Input.has_partial_axioms at hb
      obtain ⟨b1, hb1, hb⟩ := bind_eq_ok hb
      have hb1T : b1 = true := by cases b1 <;> simp_all
      unfold alloc.vec.Vec.is_empty at hb1
      cases hval : inp.views.partial_definitions.val with
      | nil => rfl
      | cons a tl => simp [hval, hb1T] at hb1
    exact ⟨hpdEmpty, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (fun orig horig => by rw [hpdEmpty] at horig; cases horig),
      ⟨rows, ctx, hroot, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hknOK, hPmc, hVrc, hFp,
       hNoPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩,
      fun _ hj => hj, fun _ _ _ hWA => hWA⟩
  | true =>
    obtain ⟨⟨mv1, ev1⟩, hrest, h⟩ := bind_eq_ok h
    obtain ⟨hClrEq, hStEmpty, hChk1⟩ := clear_checking_stores_frame h
    obtain ⟨rows', hmv1Eq, hpdEmpty, hNm, hK, hMap, hInt, hE', hnt', hJ', hDom, hSB, hSF, _, hSet⟩ :=
      restore_partial_definitions_sound hArc hE
        (fun orig horig => by
          obtain ⟨hp, hr, _, m0, hm0, hm0n, _, _, _, hm0u, _, _⟩ := hPmc.2.2 orig horig
          exact ⟨hp, hr, m0, hm0, hm0n, .inl hm0u⟩) hrest
    have hInpEq : inp' = { inp with
        env := ev1, views := mv1,
        stores := inp'.stores, checks := inp'.checks, context_reset := true } := hClrEq
    have hRestored : ∀ orig ∈ inp.views.partial_definitions.val,
        env.Environment.get inp'.env orig.name = Result.ok (.Ok orig) := fun orig horig => by
      rw [hInpEq]; dsimp only
      exact (env_get_rows hE'.table orig.name orig).mpr (hSet hPmc.2.1 orig horig)
    have hFpa : FingerprintsAgree inp inp' := by
      refine ⟨fun _ _ hx => by rw [hInpEq]; exact hx, fun _ _ hx => by rw [hInpEq]; exact hx,
        fun _ _ hx => by
          rw [hInpEq]; dsimp only
          unfold env.Environment.name_key at hx ⊢
          rw [hK]; exact hx,
        fun q d hd => declaration_identity_mono hE (by rw [hInpEq]; exact hE') hDom
          (by rw [hInpEq, hmv1Eq]) (by rw [hInpEq, hmv1Eq]) (by rw [hInpEq, hmv1Eq])
          (fun i v hi => by rw [hInpEq, hmv1Eq]; exact hi) q d hd⟩
    have hVrc' : ViewRoutingCoherent inp' rows' :=
      viewRoutingCoherent_of_dom_eq hVrc hDom (by rw [hInpEq]; exact hMap)
        (by rw [hInpEq, hmv1Eq]) (by rw [hInpEq, hmv1Eq]) (by rw [hInpEq, hmv1Eq])
        (by rw [hInpEq, hmv1Eq]) (by rw [hInpEq, hmv1Eq]) (by rw [hInpEq, hmv1Eq])
        (by rw [hInpEq, hmv1Eq])
    have hPb' : PendingBatchOK inp' rows' := by
      unfold PendingBatchOK at hNoPb ⊢
      rw [hInpEq]; dsimp only
      cases hpb0 : inp.pending_batch with
      | none => simp only [hpb0] at hNoPb; exact hNoPb
      | some batch =>
        simp only [hpb0] at hNoPb
        refine ⟨fun job hj => ?_, hNoPb.2⟩
        obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8⟩ := hNoPb.1 job hj
        exact ⟨j1, j2, hSF _ _ j3 j1 j2, j4, j5, j6,
          fun o s0 hm => (resolve_congr (fun _ => by unfold nameGet; rw [hMap]) _ s0).trans (j7 o s0 hm),
          { hE' with reservedNamed := (fun text n ht hr => by
              rw [hNm]
              exact j8.reservedNamed text n ht ((resolve_congr (fun _ => by unfold nameGet; rw [hMap]) _ text).symm.trans hr)) }⟩
    have hCov' :
        if inp'.transaction_failed = false then
          ∀ n d, rows' n = some d → d.unsafe_ = false → d.«partial» = false →
            (∃ occ, T.base.B.resolve n = some occ) ∨
            (∃ job ∈ inp'.jobs.val, job.decl.name = n) ∨
            (∃ batch, inp'.pending_batch = some batch ∧ ∃ job ∈ batch.jobs.val, job.decl.name = n)
        else
          ∃ rows_clean : U32 → Option env.Decl,
            (∀ n d, rows_clean n = some d → rows' n = some d) ∧
            (∀ n d, rows_clean n = some d → d.unsafe_ = false → d.«partial» = false →
              ∃ occ, T.base.B.resolve n = some occ) ∧
            (∀ n occ, T.base.B.resolve n = some occ →
              ∃ d, rows_clean n = some d ∧ d.unsafe_ = false ∧ d.«partial» = false) := by
      have htfEq : inp'.transaction_failed = inp.transaction_failed := by rw [hInpEq]
      rw [htfEq]
      cases htf : inp.transaction_failed with
      | false =>
        simp only [htf, ↓reduceIte] at hCov ⊢
        intro n d hr hu hp
        rcases hCov n d (hSB n d hr hu hp) hu hp with hres | ⟨job, hjm, _⟩ | ⟨batch, hpb, hjb⟩
        · exact .inl hres
        · rw [hJobsEmpty] at hjm; cases hjm
        · exact .inr (.inr ⟨batch, by rw [hInpEq]; exact hpb, hjb⟩)
      | true =>
        simp only [htf, Bool.true_eq_false, ↓reduceIte] at hCov ⊢
        exact poisoned_cov_of_safe_eq hSF hCov
    obtain ⟨ctx', hEff', hE'c, hkn'c⟩ := exists_effectiveCtx_of_mapsTotal
      (by rw [hInpEq]) (by rw [hInpEq]; exact hnt' hnt) (by rw [hInpEq]; exact hE') hVrc'.2.2
    have hC' : M4InputCoupled inp' T := by
      refine ⟨rows', ctx', by rw [hInpEq]; exact hroot, by rw [hInpEq]; exact hok,
        by rw [hInpEq]; exact hlw, by rw [hInpEq]; exact hinst,
        by rw [hInpEq]; exact hnt' hnt, hEff',
        by rw [hInpEq]; exact hlive, by rw [hInpEq]; exact hgenLe, hE'c, hkn'c,
        ⟨(fun _ => by rw [hInpEq]; exact hpdEmpty),
         (by rw [hInpEq]; dsimp only; rw [hpdEmpty]; exact .nil),
         (fun orig horig => by rw [hInpEq] at horig; rw [hpdEmpty] at horig; cases horig)⟩,
        hVrc',
        (by
          have hFp1 : FingerprintsValidFor inp' inp.fingerprints := hFp.mono hFpa
          have hfpEq : inp'.fingerprints = inp.fingerprints := by rw [hInpEq]
          rwa [hfpEq]),
        hPb',
        (fun _ s hs => by rw [hStEmpty] at hs; cases hs),
        hChk1,
        (fun job hj => by rw [hInpEq] at hj; rw [hJobsEmpty] at hj; cases hj),
        (fun j1 hj1 => by rw [hInpEq] at hj1; rw [hJobsEmpty] at hj1; cases hj1),
        hCov'⟩
    refine ⟨by rw [hInpEq]; exact hpdEmpty, by rw [hInpEq], by rw [hInpEq], by rw [hInpEq],
      by rw [hInpEq, hmv1Eq], by rw [hInpEq, hmv1Eq], by rw [hInpEq, hmv1Eq], by rw [hInpEq, hmv1Eq],
      by rw [hInpEq], by rw [hInpEq], by rw [hInpEq], hRestored, hC',
      fun snaps hj => by rw [hInpEq]; exact hJ' snaps hj,
      fun {hE₀} hNotFail hNoReset hNoPb0 hWA => ?_⟩
    have hctxC : ctx = inp.context := hEff.2.2.1 hNoReset
    subst hctxC
    simp only [hNotFail, ↓reduceIte] at hCov
    have hAllSafeRes : ∀ m d, rows' m = some d → d.unsafe_ = false → d.«partial» = false →
        ∃ occ, T.base.B.resolve m = some occ := fun m d hr hu hp => by
      rcases hCov m d (hSB m d hr hu hp) hu hp with hres | ⟨job, hjm, _⟩ | ⟨_, hpb, _⟩
      · exact hres
      · rw [hJobsEmpty] at hjm; cases hjm
      · rw [hNoPb0] at hpb; cases hpb
    have hL : T.toLogicalWorld inp' hE₀ = T.toLogicalWorld inp hE₀ := by
      unfold M4Target.toLogicalWorld M1Target.toLogicalWorld; rw [hInpEq]
    rw [hL, hInpEq]; dsimp only
    exact worldAgreesC_of_safe_decls_eq hE hE' hNm hK hMap hSB hSF hAllSafeRes hWA

/-! ### 3. Active-View Copy Selection (`select`, `select_all`) & Entry (`enter_module_view`, `enter_module`, `enter_root_view`) -/

/-- Reflexive-transitive closure of `parse.views.subsumes t ev`: `a` subsumes `b` (directly or via
the tournament chain of `select_loop`). -/
inductive SubsumesStar (t : term.Terms) (ev : env.Environment) : U32 → U32 → Prop where
  | refl {a} : SubsumesStar t ev a a
  | step {a b c} : parse.views.subsumes t ev a b = Result.ok true →
      SubsumesStar t ev b c → SubsumesStar t ev a c

theorem SubsumesStar.trans {t : term.Terms} {ev : env.Environment} {a b c : U32}
    (h1 : SubsumesStar t ev a b) (h2 : SubsumesStar t ev b c) : SubsumesStar t ev a c := by
  induction h1 with
  | refl => exact h2
  | step hab _ ih => exact .step hab (ih h2)

/-- **Selected-Copy / Subsumes-Winner Specification (`views.rs:294-328`):**
`w` is a visible copy of `display` in `mv.copies[display]` that subsumes (via `SubsumesStar`) every
visible copy in `mv.copies[display]` (with no incomparable visible clash). -/
def SelectWinner (mv : parse.views.ModuleViews) (t : term.Terms) (ev : env.Environment)
    (display w : U32) : Prop :=
  ∃ copies,
    mapGetU32Vec mv.copies display = Result.ok (some copies) ∧
    w ∈ copies.val ∧
    parse.views.ModuleViews.visible mv w = Result.ok true ∧
    ∀ c ∈ copies.val, parse.views.ModuleViews.visible mv c = Result.ok true →
      SubsumesStar t ev w c

private theorem vec_index_u32_mem {v : alloc.vec.Vec U32} {i : Usize} {c : U32}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i = Result.ok c) :
    v.val[i.val]? = some c ∧ c ∈ v.val := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  cases hg : v.val[i.val]? with
  | none =>
    rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h
    exact absurd h (by simp)
  | some x =>
    rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h
    cases Result.ok_injective h
    exact ⟨rfl, List.mem_of_getElem? hg⟩

private theorem select_loop_sound {mv : parse.views.ModuleViews} {t : term.Terms}
    {ev : env.Environment} {display : U32} {copies : alloc.vec.Vec U32} :
    ∀ (ranks : Option (alloc.vec.Vec Usize)) (chosen : Option U32) (i : Usize)
      (r : core.result.Result (Option U32) (error_ast.Error error.Diagnostic))
      (ranks' : Option (alloc.vec.Vec Usize)),
      (chosen = none → ∀ j < i.val, ∀ c, copies.val[j]? = some c →
        parse.views.ModuleViews.visible mv c = Result.ok false) →
      (∀ w, chosen = some w →
        w ∈ copies.val ∧ parse.views.ModuleViews.visible mv w = Result.ok true ∧
        ∀ j < i.val, ∀ c, copies.val[j]? = some c →
          parse.views.ModuleViews.visible mv c = Result.ok true → SubsumesStar t ev w c) →
      parse.views.ModuleViews.select_loop mv t ev display ranks copies chosen i = Result.ok (r, ranks') →
      (r = .Ok none → ∀ c ∈ copies.val, parse.views.ModuleViews.visible mv c = Result.ok false) ∧
      (∀ w, r = .Ok (some w) →
        w ∈ copies.val ∧ parse.views.ModuleViews.visible mv w = Result.ok true ∧
        ∀ c ∈ copies.val, parse.views.ModuleViews.visible mv c = Result.ok true →
          SubsumesStar t ev w c) := by
  partial_induct parse.views.ModuleViews.select_loop
  intro loop ih ranks chosen i r ranks' hNone hSome h
  dsimp only at h
  split at h
  · rename_i hlt
    obtain ⟨c, hcIdx, h⟩ := bind_eq_ok h
    obtain ⟨hcGet, hcMem⟩ := vec_index_u32_mem hcIdx
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have hi2v : i2.val = i.val + 1 := by
      have ha := UScalar.add_equiv i 1#usize
      rw [hi2] at ha; simp only [Result.match.ok] at ha
      have h1v : (1#usize).val = 1 := rfl; omega
    obtain ⟨b, hbVis, h⟩ := bind_eq_ok h
    cases b with
    | false =>
      have hNone' : chosen = none → ∀ j < i2.val, ∀ c0, copies.val[j]? = some c0 →
          parse.views.ModuleViews.visible mv c0 = Result.ok false := by
        intro hn j hj c0 hget
        rw [hi2v] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt' | rfl
        · exact hNone hn j hlt' c0 hget
        · rw [hcGet] at hget; cases Option.some.inj hget; exact hbVis
      have hSome' : ∀ w, chosen = some w → w ∈ copies.val ∧
          parse.views.ModuleViews.visible mv w = Result.ok true ∧
          ∀ j < i2.val, ∀ c0, copies.val[j]? = some c0 →
            parse.views.ModuleViews.visible mv c0 = Result.ok true → SubsumesStar t ev w c0 := by
        intro w hw
        obtain ⟨hwm, hwv, hws⟩ := hSome w hw
        refine ⟨hwm, hwv, fun j hj c0 hget hv => ?_⟩
        rw [hi2v] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt' | rfl
        · exact hws j hlt' c0 hget hv
        · rw [hcGet] at hget; cases Option.some.inj hget
          have := Result.ok_injective (hv.symm.trans hbVis); cases this
      exact ih ranks chosen i2 r ranks' hNone' hSome' h
    | true =>
      cases chosen with
      | none =>
        have hSome' : ∀ w, some c = some w → w ∈ copies.val ∧
            parse.views.ModuleViews.visible mv w = Result.ok true ∧
            ∀ j < i2.val, ∀ c0, copies.val[j]? = some c0 →
              parse.views.ModuleViews.visible mv c0 = Result.ok true → SubsumesStar t ev w c0 := by
          intro w hw; cases Option.some.inj hw
          refine ⟨hcMem, hbVis, fun j hj c0 hget hv => ?_⟩
          rw [hi2v] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt' | rfl
          · have := Result.ok_injective (hv.symm.trans (hNone rfl j hlt' c0 hget)); cases this
          · rw [hcGet] at hget; cases Option.some.inj hget; exact .refl
        exact ih ranks (some c) i2 r ranks' (fun hc => by cases hc) hSome' h
      | some prev =>
        obtain ⟨hpm, hpv, hps⟩ := hSome prev rfl
        obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
        have hChooseC : parse.views.subsumes t ev c prev = Result.ok true →
            ∀ w, some c = some w → w ∈ copies.val ∧
              parse.views.ModuleViews.visible mv w = Result.ok true ∧
              ∀ j < i2.val, ∀ c0, copies.val[j]? = some c0 →
                parse.views.ModuleViews.visible mv c0 = Result.ok true → SubsumesStar t ev w c0 := by
          intro hcp w hw; cases Option.some.inj hw
          refine ⟨hcMem, hbVis, fun j hj c0 hget hv => ?_⟩
          rw [hi2v] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt' | rfl
          · exact .step hcp (hps j hlt' c0 hget hv)
          · rw [hcGet] at hget; cases Option.some.inj hget; exact .refl
        have hKeepPrev : parse.views.subsumes t ev prev c = Result.ok true →
            ∀ w, some prev = some w → w ∈ copies.val ∧
              parse.views.ModuleViews.visible mv w = Result.ok true ∧
              ∀ j < i2.val, ∀ c0, copies.val[j]? = some c0 →
                parse.views.ModuleViews.visible mv c0 = Result.ok true → SubsumesStar t ev w c0 := by
          intro hpc w hw; cases Option.some.inj hw
          refine ⟨hpm, hpv, fun j hj c0 hget hv => ?_⟩
          rw [hi2v] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt' | rfl
          · exact hps j hlt' c0 hget hv
          · rw [hcGet] at hget; cases Option.some.inj hget; exact .step hpc .refl
        cases b1 with
        | true =>
          obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
          cases b2 with
          | true =>
            obtain ⟨ranks1, _, h⟩ := bind_eq_ok h
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            split at h
            · exact ih ranks1 (some c) i2 r ranks' (fun hc => by cases hc) (hChooseC hb1) h
            · exact ih ranks1 (some prev) i2 r ranks' (fun hc => by cases hc) (hKeepPrev hb2) h
          | false =>
            exact ih ranks (some c) i2 r ranks' (fun hc => by cases hc) (hChooseC hb1) h
        | false =>
          obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
          cases b2 with
          | true =>
            exact ih ranks (some prev) i2 r ranks' (fun hc => by cases hc) (hKeepPrev hb2) h
          | false =>
            simp only [lift, bind_ok] at h
            iterate 7 obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨(fun hc => by cases hc), fun _ hc => by cases hc⟩
  · rename_i hge
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective h)
    have hLenLe : copies.val.length ≤ i.val := by
      have hlenEq : (alloc.vec.Vec.len copies).val = copies.val.length := by
        simp [alloc.vec.Vec.len]
      scalar_tac
    refine ⟨fun hEq => ?_, fun w hEq => ?_⟩
    · cases core.result.Result.Ok.inj hEq
      intro c hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      exact hNone rfl j (Nat.lt_of_lt_of_le hj hLenLe) copies.val[j] (List.getElem?_eq_getElem hj)
    · cases core.result.Result.Ok.inj hEq
      obtain ⟨hwm, hwv, hws⟩ := hSome w rfl
      refine ⟨hwm, hwv, fun c hc hv => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      exact hws j (Nat.lt_of_lt_of_le hj hLenLe) copies.val[j] (List.getElem?_eq_getElem hj) hv

/-- `ModuleViews.select` either proves no copy of `display` is visible (`r = .Ok none`) or returns
a `SelectWinner` copy subsuming every visible copy in `mv.copies[display]` (`r = .Ok (some w)`). -/
theorem select_sound {mv : parse.views.ModuleViews} {t : term.Terms} {ev : env.Environment}
    {display : U32} {ranks ranks' : Option (alloc.vec.Vec Usize)}
    {r : core.result.Result (Option U32) (error_ast.Error error.Diagnostic)}
    (h : parse.views.ModuleViews.select mv t ev display ranks = Result.ok (r, ranks')) :
    (r = .Ok none → ∃ copies, mapGetU32Vec mv.copies display = Result.ok (some copies) ∧
      ∀ c ∈ copies.val, parse.views.ModuleViews.visible mv c = Result.ok false) ∧
    (∀ w, r = .Ok (some w) → SelectWinner mv t ev display w) := by
  unfold parse.views.ModuleViews.select at h
  obtain ⟨copies, hidx, h⟩ := bind_eq_ok h
  have hget : mapGetU32Vec mv.copies display = Result.ok (some copies) := by
    unfold storage.Map.Insts.CoreOpsIndexIndexShared0QV.index at hidx
    obtain ⟨o, ho, hidx⟩ := bind_eq_ok hidx
    unfold core.option.Option.expect at hidx
    cases o with
    | none => simp at hidx
    | some v => cases Result.ok_injective hidx; exact ho
  obtain ⟨hNone, hSome⟩ :=
    select_loop_sound ranks none 0#usize r ranks'
      (fun _ j hj => by scalar_tac) (fun _ hc => by cases hc) h
  exact ⟨fun hr => ⟨copies, hget, hNone hr⟩, fun w hr => ⟨copies, hget, hSome w hr⟩⟩

private theorem select_all_loop_sound {mv : parse.views.ModuleViews} {t : term.Terms}
    {ev : env.Environment} :
    ∀ (loc : storage.Map U32 U32) (i : Usize) (ranks : Option (alloc.vec.Vec Usize))
      (s : Sum (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.views.ModuleViews)
               (parse.views.ModuleViews × storage.Map U32 U32)),
      loc.flat = none →
      (∀ d c, mapGetU32 loc d = Result.ok (some c) → c ≠ d ∧ SelectWinner mv t ev d c) →
      parse.views.ModuleViews.select_all_loop mv t ev loc i ranks = Result.ok s →
      (∀ r mv', s = Sum.inl (r, mv') → mv' = mv) ∧
      (∀ mv' loc', s = Sum.inr (mv', loc') →
        mv' = mv ∧ loc'.flat = none ∧
        ∀ d c, mapGetU32 loc' d = Result.ok (some c) → c ≠ d ∧ SelectWinner mv t ev d c) := by
  partial_induct parse.views.ModuleViews.select_all_loop
  intro loop ih loc i ranks s hFlat hInv h
  dsimp only at h
  obtain ⟨len, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨display, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, ranks1⟩, hsel, h⟩ := bind_eq_ok h
    cases r with
    | Err e =>
      cases Result.ok_injective h
      exact ⟨fun _ _ he => (Prod.mk.inj (Sum.inl.inj he)).2.symm, fun _ _ he => by cases he⟩
    | Ok val =>
      obtain ⟨loc1, hloc1, h⟩ := bind_eq_ok h
      have hFlat1 : loc1.flat = none := by
        cases val with
        | none => cases Result.ok_injective hloc1; exact hFlat
        | some chosen =>
          dsimp only at hloc1
          split at hloc1
          · exact (map_insert_flat hloc1).trans hFlat
          · cases Result.ok_injective hloc1; exact hFlat
      have hInv1 : ∀ d c, mapGetU32 loc1 d = Result.ok (some c) → c ≠ d ∧ SelectWinner mv t ev d c := by
        cases val with
        | none =>
          cases Result.ok_injective hloc1; exact hInv
        | some chosen =>
          dsimp only at hloc1
          split at hloc1
          · rename_i hne
            have hne' : chosen ≠ display := by simpa using hne
            have hWin := (select_sound hsel).2 chosen rfl
            intro d c hd
            have hget := map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32
              U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
              U32.Insts.Leap_kernelStorageStableHash (B := core.borrow.Borrow.Blanket U32) (f := id)
              core.clone.CloneU32 lawfulEq_U32_views (fun _ => rfl) lawfulEq_U32_views hloc1 d
            unfold mapGetU32 at hd
            rw [hget] at hd
            by_cases hdd : d = display
            · subst hdd; simp only [id, ↓reduceIte] at hd
              cases Option.some.inj (Result.ok_injective hd)
              exact ⟨hne', hWin⟩
            · simp only [id, hdd, ↓reduceIte] at hd
              exact hInv d c hd
          · cases Result.ok_injective hloc1; exact hInv
      obtain ⟨i2, _, h⟩ := bind_eq_ok h
      exact ih loc1 i2 ranks1 s hFlat1 hInv1 h
  · cases Result.ok_injective h
    exact ⟨(fun _ _ he => by cases he), fun _ _ he => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj he)
      exact ⟨rfl, hFlat, hInv⟩⟩

/-- **`ModuleViews.select_all` Soundness & Active-View Routing Theorem:**
leaves `mv` untouched on `.Err`, and on `.Ok ()` modifies ONLY `mv.{local, generation}` while
guaranteeing `mv'.local.flat = none` and that every routed entry `(d, c)` in `mv'.local` satisfies
`c ≠ d` and is a genuine `SelectWinner` (visible copy in `mv.copies[d]` subsuming every visible copy
of `d`). -/
theorem select_all_views_frame {mv mv' : parse.views.ModuleViews} {t : term.Terms} {ev : env.Environment}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.views.ModuleViews.select_all mv t ev = Result.ok (r, mv')) :
    mv' = { mv with «local» := mv'.«local», generation := mv'.generation } ∧
    (∀ e, r = .Err e → mv' = mv) ∧
    (r = .Ok () → mv'.«local».flat = none ∧
      ∀ d c, mapGetU32 mv'.«local» d = Result.ok (some c) →
        c ≠ d ∧ SelectWinner mv t ev d c) := by
  unfold parse.views.ModuleViews.select_all at h
  obtain ⟨loc0, hloc0, h⟩ := bind_eq_ok h
  have hFlat0 : loc0.flat = none := map_default_flat_none hloc0
  have hInv0 : ∀ d c, mapGetU32 loc0 d = Result.ok (some c) → c ≠ d ∧ SelectWinner mv t ev d c := by
    intro d c hd
    have hnone := map_default_get_none hloc0 d
    have := Result.ok_injective (hd.symm.trans hnone); cases this
  obtain ⟨s, hs, h1⟩ := bind_eq_ok h
  have hloop := select_all_loop_sound loc0 0#usize none s hFlat0 hInv0 hs
  cases s with
  | inl p =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
    have hErr : ∃ e, p.1 = .Err e := by
      clear hloop
      have : ∀ loc i ranks s, parse.views.ModuleViews.select_all_loop mv t ev loc i ranks = Result.ok s →
          ∀ r0 mv0, s = Sum.inl (r0, mv0) → ∃ e, r0 = .Err e := by
        partial_induct parse.views.ModuleViews.select_all_loop
        intro l ih loc i ranks s hl r0 mv0 hs0
        dsimp only at hl
        obtain ⟨_, _, hl⟩ := bind_eq_ok hl
        split at hl
        · obtain ⟨_, _, hl⟩ := bind_eq_ok hl
          obtain ⟨⟨rs, _⟩, _, hl⟩ := bind_eq_ok hl
          cases rs with
          | Err e =>
            cases Result.ok_injective hl
            exact ⟨e, (Prod.mk.inj (Sum.inl.inj hs0)).1.symm⟩
          | Ok _ =>
            obtain ⟨_, _, hl⟩ := bind_eq_ok hl
            obtain ⟨_, _, hl⟩ := bind_eq_ok hl
            exact ih _ _ _ _ hl r0 mv0 hs0
        · cases Result.ok_injective hl; cases hs0
      exact this loc0 0#usize none (.inl p) hs p.1 p.2 rfl
    have hmv := hloop.1 p.1 p.2 rfl
    subst hmv
    exact ⟨rfl, fun _ _ => rfl, fun hok => by obtain ⟨_, he⟩ := hErr; rw [hok] at he; cases he⟩
  | inr p =>
    rcases p with ⟨mv1, loc1⟩
    obtain ⟨hmv, hFlat1, hlocSpec⟩ := hloop.2 mv1 loc1 rfl
    subst mv1
    obtain ⟨len, _, h1⟩ := bind_eq_ok h1
    split at h1
    · obtain ⟨_, _, h1⟩ := bind_eq_ok h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
      exact ⟨rfl, (fun _ hc => by cases hc), fun _ => ⟨hFlat1, hlocSpec⟩⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
      exact ⟨rfl, (fun _ hc => by cases hc), fun _ => ⟨hFlat1, hlocSpec⟩⟩

/-- Helper: when `mv.current ≠ none`, `mv.minted` is empty (`∀ c, get c = ok none`), and
`ViewsMapsTotal inp` holds, the result of a successful `select_all` satisfies the full active-view
`ViewRoutingCoherent` for ANY `rows`. -/
theorem select_all_viewRoutingCoherent {inp : parse.Input} {mv' : parse.views.ModuleViews}
    {rows : U32 → Option env.Decl}
    (hcurNe : inp.views.current ≠ none)
    (hmintNone : ∀ c, mapGetU32 inp.views.minted c = Result.ok none)
    (hTot : ViewsMapsTotal inp)
    (hsel : parse.views.ModuleViews.select_all inp.views inp.t inp.env = Result.ok (.Ok (), mv')) :
    ViewRoutingCoherent { inp with views := mv' } rows := by
  obtain ⟨hmvEq, _, hOk⟩ := select_all_views_frame hsel
  obtain ⟨hFlat, hWin⟩ := hOk rfl
  refine ⟨fun h0 => (hcurNe (by rw [hmvEq] at h0; exact h0)).elim, fun _ _ => ⟨?_, ?_⟩,
    ⟨hFlat, hTot.2.1, by rw [hmvEq]; exact hTot.2.2.1,
     fun cur hc => by rw [hmvEq]; exact hTot.2.2.2.1 cur (by rw [hmvEq] at hc; exact hc),
     by rw [hmvEq]; exact hTot.2.2.2.2⟩⟩
  · intro d c hl
    obtain ⟨hne, copies, hcp, hcmem, hvis, _⟩ := hWin d c hl
    refine .inl ⟨hne, ?_, copies, by rw [hmvEq]; exact hcp, hcmem⟩
    unfold ViewVisible
    unfold parse.views.ModuleViews.visible parse.views.ModuleViews.includes at hvis ⊢
    rw [hmvEq]; exact hvis
  · intro c d hm
    have hm' : mapGetU32 inp.views.minted c = Result.ok (some d) := by
      dsimp only at hm; rw [hmvEq] at hm; exact hm
    have := Result.ok_injective (hm'.symm.trans (hmintNone c)); cases this

/-- **Headline Theorem (`parse.views.Input.enter_module_view` Soundness):**
works on both unpoisoned and poisoned inputs (`transaction_failed` is never mutated), handles
both empty and non-empty `partial_axioms`, and on BOTH `.Ok ()` and `.Err e` (including rollback
of `select_partial_axioms` / `select_all` failures):
- preserves `M4InputCoupled` and `EnvJournaled` unconditionally (even when `partial_axioms ≠ []`),
- on `.Ok ()`, proves every routed entry `(d, c)` in `inp'.views.local` is a `SelectWinner`
  subsuming all visible copies of `d`, and
- preserves `WorldAgreesC` when unpoisoned, non-reset, and idle `pending_batch = none` (with
  view-scoped `WorldAgreesC` and `BindingTableAtView` obtained via
  `enter_module_view_scoped_worldAgreesC`). -/
theorem enter_module_view_coupled (hArc : ArcGetMutLaw)
    {inp inp' : parse.Input} {module : U32} {nm : Str}
    {imports : Slice U32} {partial_axioms : Slice (U32 × U32)}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {T : M4Target}
    (hC : M4InputCoupled inp T)
    (h : parse.views.Input.enter_module_view inp module nm imports partial_axioms = Result.ok (r, inp')) :
    inp'.t = inp.t ∧
    inp'.context = inp.context ∧
    inp'.generations = inp.generations ∧
    inp'.root = inp.root ∧
    inp'.transaction = inp.transaction ∧
    inp'.transaction_failed = inp.transaction_failed ∧
    inp'.pending_batch = inp.pending_batch ∧
    inp'.jobs = inp.jobs ∧
    inp'.fingerprints = inp.fingerprints ∧
    inp'.root_view = inp.root_view ∧
    (partial_axioms.val = [] →
      inp'.env = inp.env ∧ inp'.stores = inp.stores ∧ inp'.checks = inp.checks ∧
      inp'.context_reset = inp.context_reset ∧
      inp'.views.partial_definitions.val = inp.views.partial_definitions.val) ∧
    (∀ e, r = .Err e → inp'.views.current = inp.views.current ∧ inp'.views.«local» = inp.views.«local») ∧
    (r = .Ok () →
      inp.transaction.isSome = true ∧ inp.views.current = none ∧ inp'.views.current.isSome = true ∧
      ∀ d c, mapGetU32 inp'.views.«local» d = Result.ok (some c) →
        c ≠ d ∧ SelectWinner inp'.views inp'.t inp'.env d c) ∧
    M4InputCoupled inp' T ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) ∧
    (∀ {hE₀ : EnvWF T.base.E},
      inp.transaction_failed = false →
      inp.context_reset = false →
      inp.pending_batch = none →
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE₀) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE₀)) := by
  unfold parse.views.Input.enter_module_view at h
  by_cases htx : core.option.Option.is_none inp.transaction = true
  · simp only [htx, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
      fun _ _ => ⟨rfl, rfl⟩, (fun hc => by cases hc), hC, fun _ hj => hj, fun _ _ _ hWA => hWA⟩
  · have htxF : core.option.Option.is_none inp.transaction = false := by
      cases hc : core.option.Option.is_none inp.transaction <;> simp_all
    have htxSome : inp.transaction.isSome = true := by
      cases h0 : inp.transaction with
      | none => simp [h0, core.option.Option.is_none] at htxF
      | some _ => rfl
    simp only [htxF, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hcur : core.option.Option.is_some inp.views.current = true
    · simp only [hcur, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
        fun _ _ => ⟨rfl, rfl⟩, (fun hc => by cases hc), hC, fun _ hj => hj, fun _ _ _ hWA => hWA⟩
    · have hcurF : core.option.Option.is_some inp.views.current = false := by
        cases hc : core.option.Option.is_some inp.views.current <;> simp_all
      have hcurNone : inp.views.current = none := by
        cases h0 : inp.views.current with
        | none => rfl
        | some _ => simp [h0, core.option.Option.is_some] at hcurF
      simp only [hcurF, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
      obtain ⟨s, hs, h1⟩ := bind_eq_ok h
      have hsSpec :
          (s = Sum.inl () → partial_axioms.val = [] ∨ (inp.jobs.val = [] ∧ inp.pending.val = [])) ∧
          (∀ r0 i0, s = Sum.inr (r0, i0) → (∃ e, r0 = .Err e) ∧ i0 = inp) := by
        cases b2 with
        | true =>
          cases Result.ok_injective hs
          have hpaE : partial_axioms.val = [] := by
            unfold core.slice.Slice.is_empty at hb2
            cases hval : partial_axioms.val with
            | nil => rfl
            | cons a tl => simp [hval] at hb2
          exact ⟨fun _ => .inl hpaE, fun _ _ he => by cases he⟩
        | false =>
          obtain ⟨b3, hb3, hs⟩ := bind_eq_ok hs
          cases b3 with
          | false =>
            obtain ⟨_, _, hs⟩ := bind_eq_ok hs
            cases Result.ok_injective hs
            exact ⟨(fun he => by cases he), fun _ _ he => by
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj he); exact ⟨⟨_, rfl⟩, rfl⟩⟩
          | true =>
            obtain ⟨b4, hb4, hs⟩ := bind_eq_ok hs
            cases b4 with
            | false =>
              obtain ⟨_, _, hs⟩ := bind_eq_ok hs
              cases Result.ok_injective hs
              exact ⟨(fun he => by cases he), fun _ _ he => by
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj he); exact ⟨⟨_, rfl⟩, rfl⟩⟩
            | true =>
              cases Result.ok_injective hs
              have hjbE : inp.jobs.val = [] := by
                unfold alloc.vec.Vec.is_empty at hb3
                cases hv : inp.jobs.val with
                | nil => rfl
                | cons a tl => simp [hv] at hb3
              have hpdE : inp.pending.val = [] := by
                unfold alloc.vec.Vec.is_empty at hb4
                cases hv : inp.pending.val with
                | nil => rfl
                | cons a tl => simp [hv] at hb4
              exact ⟨fun _ => .inr ⟨hjbE, hpdE⟩, fun _ _ he => by cases he⟩
      cases s with
      | inr p =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
        obtain ⟨⟨e, hr0⟩, hi0⟩ := hsSpec.2 p.1 p.2 rfl
        rw [hi0, hr0]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
          fun _ _ => ⟨rfl, rfl⟩, (fun hc => by cases hc), hC, fun _ hj => hj, fun _ _ _ hWA => hWA⟩
      | inl _ =>
        have hEmptyOrDrained := hsSpec.1 rfl
        obtain ⟨_, _, h1⟩ := bind_eq_ok h1
        obtain ⟨b3, _, h1⟩ := bind_eq_ok h1
        cases b3 with
        | true =>
          obtain ⟨_, _, h1⟩ := bind_eq_ok h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
            fun _ _ => ⟨rfl, rfl⟩, (fun hc => by cases hc), hC, fun _ hj => hj, fun _ _ _ hWA => hWA⟩
        | false =>
          obtain ⟨⟨rAdd, mv⟩, hadd, h1⟩ := bind_eq_ok h1
          obtain ⟨hAddCur, hAddLoc, hAddMint, hAddCop, hAddCopOf, hAddPd, hAddOw, hAddBa, hAddDr,
            hAddErrEq, hAddOkPush⟩ := add_module_views_frame hadd
          obtain ⟨rows, ctx, hroot, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hknOK, hPmc, hVrc, hFp,
            hNoPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC
          have hPdEmpty0 : inp.views.partial_definitions.val = [] := hPmc.1 hcurNone
          obtain ⟨hLoc0, hLocGet0, hMint0, hMintGet0⟩ := hVrc.1 hcurNone
          cases rAdd with
          | Err e =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
            have hmvEq : mv = inp.views := hAddErrEq e rfl
            subst hmvEq
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, (fun hc => by cases hc),
              ⟨rows, ctx, hroot, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hknOK, hPmc, hVrc, hFp,
               hNoPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩,
              fun _ hj => hj, fun _ _ _ hWA => hWA⟩
          | Ok val =>
            obtain ⟨hValLen, _, _, ⟨clNew, hCloPush⟩, ⟨oId, hIdPush⟩⟩ := hAddOkPush val rfl
            obtain ⟨hCloExt, hCloSelf⟩ := base_push_extends_and_index hVrc.2.2.2.2.2.2 hCloPush
            have hCloAtVal : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index mv.closures
                (UScalar.cast .Usize val) = Result.ok clNew := by
              have hcast : (UScalar.cast .Usize val : Usize) = inp.views.closures.len := by
                apply UScalar.eq_of_val_eq
                have hbv : val.val < 2 ^ UScalarTy.Usize.numBits := by
                  have := inp.views.closures.len.hBounds; omega
                change (BitVec.setWidth UScalarTy.Usize.numBits val.bv).toNat = inp.views.closures.len.val
                rw [BitVec.toNat_setWidth]
                change val.val % 2 ^ UScalarTy.Usize.numBits = inp.views.closures.len.val
                rw [Nat.mod_eq_of_lt hbv, hValLen]
              rw [hcast]; exact hCloSelf
            obtain ⟨⟨r1, mv1, ev1⟩, hselPart, h1⟩ := bind_eq_ok h1
            obtain ⟨cur1, rows1, added, hCur1Eq, hmv1Eq, hpd1Val, hNm1, hK1, hMap1, hInt1, hE1, hnt1,
              hJ1, hDom1, hSB1, hSF1, hAdded1, hPW1, hDiff1, _⟩ :=
              select_partial_axioms_sound hArc hE hselPart
            have hCurVal : cur1 = val := Option.some.inj hCur1Eq.symm
            subst cur1
            have hpd1Added : mv1.partial_definitions.val = added := by
              rw [hpd1Val, hAddPd, hPdEmpty0, List.nil_append]
            have hEmptyPas : partial_axioms.val = [] → r1 = .Ok () ∧ mv1 = { mv with current := some val } ∧ ev1 = inp.env :=
              fun he => select_partial_axioms_empty he hselPart
            obtain ⟨⟨selected, c⟩, hand, h1⟩ := bind_eq_ok h1
            have handSpec :
                ∃ mv2, c = ((inp.t, ev1, mv2) : parse.views.Input.enter_module_view.closure_1) ∧
                  mv2 = { mv1 with «local» := mv2.«local», generation := mv2.generation } ∧
                  (∀ e, selected = .Err e → mv2 = mv1) ∧
                  (selected = .Ok () →
                    parse.views.ModuleViews.select_all mv1 inp.t ev1 = Result.ok (.Ok (), mv2) ∧
                    ∀ d c0, mapGetU32 mv2.«local» d = Result.ok (some c0) →
                      c0 ≠ d ∧ SelectWinner mv1 inp.t ev1 d c0) := by
              unfold core.result.Result.and_thenTupleErrorDiagnosticTupleenter_module_viewclosure_1 at hand
              obtain ⟨⟨r', b', back⟩, hinner, hand⟩ := bind_eq_ok hand
              cases r1 with
              | Err e =>
                obtain ⟨rfl, h2'⟩ := Prod.mk.inj (Result.ok_injective hinner)
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
                simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at hand
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hand)
                exact ⟨mv1, rfl, rfl, fun _ _ => rfl, fun hc => by cases hc⟩
              | Ok _ =>
                obtain ⟨⟨r2, c2⟩, hcall, hinner⟩ := bind_eq_ok hinner
                unfold parse.views.Input.enter_module_view.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hcall
                obtain ⟨⟨r2', mv2⟩, hselAll, hcall⟩ := bind_eq_ok hcall
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                obtain ⟨rfl, h2'⟩ := Prod.mk.inj (Result.ok_injective hinner)
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
                simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hand
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hand)
                obtain ⟨hmv2Eq, hmv2Err, hmv2Win⟩ := select_all_views_frame hselAll
                exact ⟨mv2, rfl, hmv2Eq, hmv2Err, fun hok => ⟨by rw [hok] at hselAll; exact hselAll, (hmv2Win hok).2⟩⟩
            obtain ⟨mv2, rfl, hmv2Eq, hmv2Err, hmv2Ok⟩ := handSpec
            cases selected with
            | Ok _ =>
              obtain ⟨hselAllOk, hWin2⟩ := hmv2Ok rfl
              simp only [lift, bind_ok] at h1
              obtain ⟨o1, _, h1⟩ := bind_eq_ok h1
              obtain ⟨vDir, _, h1⟩ := bind_eq_ok h1
              obtain ⟨b5, hb5, h1⟩ := bind_eq_ok h1
              have hb5Spec : (b5 = false → mv2.partial_definitions.val = []) ∧
                  (b5 = true → mv2.partial_definitions.val ≠ []) := by
                unfold parse.views.Input.has_partial_axioms at hb5
                obtain ⟨bi, hbi, hb5⟩ := bind_eq_ok hb5
                have hbiEq : bi = !b5 := by cases b5 <;> cases bi <;> simp at hb5 ⊢
                unfold alloc.vec.Vec.is_empty at hbi
                constructor
                · intro hbf; subst hbf
                  cases hval : mv2.partial_definitions.val with
                  | nil => rfl
                  | cons a tl => simp [hval, hbiEq] at hbi
                · intro hbt hnil; subst hbt
                  simp [hnil, hbiEq] at hbi
              have hmv2Cur : mv2.current = some val := by rw [hmv2Eq, hmv1Eq]
              have hmv2Pd : mv2.partial_definitions = mv1.partial_definitions := by rw [hmv2Eq]
              have hmv2Ow : mv2.owner = inp.views.owner := by rw [hmv2Eq, hmv1Eq]; exact hAddOw
              have hmv2Ba : mv2.base = inp.views.base := by rw [hmv2Eq, hmv1Eq]; exact hAddBa
              have hmv2Dr : mv2.declaration_rows = inp.views.declaration_rows := by rw [hmv2Eq, hmv1Eq]; exact hAddDr
              have hmv2Id : mv2.identities = mv.identities := by rw [hmv2Eq, hmv1Eq]
              have hmv1MintGet : ∀ c, mapGetU32 mv1.minted c = Result.ok none := fun c => by
                rw [hmv1Eq]; dsimp only; rw [hAddMint]; exact hMintGet0 c
              have hMv1Tot : ViewsMapsTotal { inp with env := ev1, views := mv1 } := by
                refine ⟨by rw [hmv1Eq]; dsimp only; rw [hAddLoc]; exact hVrc.2.2.1,
                  fun text => by unfold nameGet; rw [hMap1]; exact hVrc.2.2.2.1 text,
                  by rw [hmv1Eq]; dsimp only; rw [hAddOw]; exact hVrc.2.2.2.2.1,
                  fun cur hc => by
                    rw [hmv1Eq] at hc; dsimp only at hc; cases Option.some.inj hc
                    exact ⟨clNew, by rw [hmv1Eq]; exact hCloAtVal⟩,
                  by rw [hmv1Eq]; exact hCloExt.2.1⟩
              have hVrcMv2 : ∀ (inpX : parse.Input) (rowsX : U32 → Option env.Decl),
                  inpX.env.name_map = ev1.name_map →
                  inpX.views.current = some val →
                  inpX.views.«local» = mv2.«local» →
                  inpX.views.minted = mv2.minted →
                  inpX.views.copies = mv2.copies →
                  inpX.views.copy_of = mv2.copy_of →
                  inpX.views.owner = mv2.owner →
                  inpX.views.closures = mv2.closures →
                  ViewRoutingCoherent inpX rowsX := by
                intro inpX rowsX xnm xc xl xm xcp xco xo xcl
                have hBase := select_all_viewRoutingCoherent (inp := { inp with env := ev1, views := mv1 })
                  (rows := rowsX) (by rw [hmv1Eq]; simp) hmv1MintGet hMv1Tot hselAllOk
                exact viewRoutingCoherent_of_dom_eq hBase (fun _ => rfl) xnm
                  (by rw [xc, hmv2Cur]) xl xm xcp xco xo xcl
              have hWinTransfer : ∀ (mvX : parse.views.ModuleViews),
                  mvX.copies = mv1.copies → mvX.current = mv1.current →
                  mvX.owner = mv1.owner → mvX.closures = mv1.closures →
                  mvX.«local» = mv2.«local» →
                  ∀ d c0, mapGetU32 mvX.«local» d = Result.ok (some c0) →
                    c0 ≠ d ∧ SelectWinner mvX inp.t ev1 d c0 := by
                intro mvX xcp xcu xo xcl xl d c0 hd
                rw [xl] at hd
                obtain ⟨hne, copies, hcp, hcmem, hvis, hsub⟩ := hWin2 d c0 hd
                refine ⟨hne, copies, by rw [xcp]; exact hcp, hcmem, ?_, fun c1 hc1 hv1 => ?_⟩
                · unfold parse.views.ModuleViews.visible parse.views.ModuleViews.includes at hvis ⊢
                  rw [xcu, xo, xcl]; exact hvis
                · refine hsub c1 hc1 ?_
                  unfold parse.views.ModuleViews.visible parse.views.ModuleViews.includes at hv1 ⊢
                  rw [← xcu, ← xo, ← xcl]; exact hv1
              cases b5 with
              | false =>
                obtain ⟨s1, hcd, h1⟩ := bind_eq_ok h1
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
                have hs1Eq : s1 = { inp with
                    env := ev1, views := { mv2 with direct_imports := vDir },
                    dep_graph := s1.dep_graph, dependencies := s1.dependencies, string_package := false } := by
                  unfold parse.Input.clear_dependencies at hcd
                  obtain ⟨_, _, hcd⟩ := bind_eq_ok hcd
                  obtain ⟨_, _, hcd⟩ := bind_eq_ok hcd
                  cases Result.ok_injective hcd; rfl
                have hAddedEmpty : added = [] := by
                  rw [← hpd1Added, ← hmv2Pd]; exact hb5Spec.1 rfl
                have hRowsEq : ∀ m, rows1 m = rows m := fun m => by
                  by_contra hne
                  obtain ⟨orig, horig, _⟩ := hDiff1 m hne
                  rw [hAddedEmpty] at horig; cases horig
                have hE1Rows : EnvOK inp.t ev1 ctx rows := by
                  have : rows1 = rows := funext hRowsEq; rwa [← this]
                have hStore1 : s1.transaction_failed = false → ∀ s ∈ s1.stores.val, StorePoolEntryOK s1 rows s := by
                  intro htf1 st hst
                  rw [hs1Eq] at hst htf1; dsimp only at hst htf1
                  exact storePoolEntryOK_of_rows_eq (by rw [hs1Eq]) (by rw [hs1Eq]) (by rw [hs1Eq])
                    (by rw [hs1Eq]) (by rw [hs1Eq]; exact hNm1) (by rw [hs1Eq]; exact hK1)
                    (by rw [hs1Eq]; exact hMap1) (by rw [hs1Eq]; exact hE1Rows) (hStores htf1 st hst)
                have hJobMap1 : ∀ job, JobRowOK inp rows job → JobRowOK s1 rows job := fun job hj0 => by
                  obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8⟩ := hj0
                  exact ⟨j1, j2, j3, j4, by rw [hs1Eq]; exact j5, by rw [hs1Eq]; exact j6,
                    by rw [hs1Eq]; dsimp only; exact fun o s0 hm => (resolve_congr (fun _ => by unfold nameGet; rw [hMap1]) _ s0).trans (j7 o s0 hm),
                    by rw [hs1Eq]; dsimp only; exact envOK_ctx_of_rows_eq hNm1 hMap1 hE1Rows j8⟩
                have hPb1 : PendingBatchOK s1 rows := by
                  unfold PendingBatchOK at hNoPb ⊢
                  have hpbEq : s1.pending_batch = inp.pending_batch := by rw [hs1Eq]
                  rw [hpbEq]
                  cases hpb0 : inp.pending_batch with
                  | none =>
                    simp only [hpb0] at hNoPb ⊢
                    rw [hs1Eq]; exact hNoPb
                  | some batch =>
                    simp only [hpb0] at hNoPb ⊢
                    exact ⟨fun j hj => hJobMap1 j (hNoPb.1 j hj), hNoPb.2⟩
                have hFpa : FingerprintsAgree inp s1 :=
                  ⟨fun _ _ hx => by rw [hs1Eq]; exact hx, fun _ _ hx => by rw [hs1Eq]; exact hx,
                   fun _ _ hx => by
                     rw [hs1Eq]; dsimp only
                     unfold env.Environment.name_key at hx ⊢
                     rw [hK1]; exact hx,
                   fun q d hd => declaration_identity_mono hE (by rw [hs1Eq]; exact hE1Rows) (fun _ => rfl)
                     (by rw [hs1Eq]; exact hmv2Dr) (by rw [hs1Eq]; exact hmv2Ow) (by rw [hs1Eq]; exact hmv2Ba)
                     (fun i v hi => by rw [hs1Eq]; dsimp only; rw [hmv2Id]; exact base_push_index_mono hIdPush hi) q d hd⟩
                have hVrc1 : ViewRoutingCoherent s1 rows :=
                  hVrcMv2 s1 rows (by rw [hs1Eq]) (by rw [hs1Eq]; exact hmv2Cur) (by rw [hs1Eq]) (by rw [hs1Eq])
                    (by rw [hs1Eq]) (by rw [hs1Eq]) (by rw [hs1Eq]) (by rw [hs1Eq])
                have hEff1Pair : ∃ ctx1, EffectiveCtx s1 ctx1 ∧ EnvOK s1.t s1.env ctx1 rows ∧
                    KnownOK s1.env ctx1 ctx1.known := by
                  cases hcr0 : inp.context_reset with
                  | false =>
                    refine ⟨ctx, ⟨hEff.1, by rw [hs1Eq]; exact hEff.2.1,
                      fun _ => by rw [hs1Eq]; exact hEff.2.2.1 hcr0,
                      fun h0 => by rw [hs1Eq] at h0; dsimp only at h0; rw [hcr0] at h0; cases h0⟩,
                      by rw [hs1Eq]; exact hE1Rows,
                      by rw [hs1Eq]; dsimp only; exact fun o s0 hm => (resolve_congr (fun _ => by unfold nameGet; rw [hMap1]) ctx s0).trans (hknOK o s0 hm)⟩
                  | true =>
                    exact exists_effectiveCtx_of_mapsTotal (by rw [hs1Eq]; exact hcr0)
                      (by rw [hs1Eq]; exact hnt1 hnt) (by rw [hs1Eq]; exact hE1Rows) hVrc1.2.2
                obtain ⟨ctx1, hEff1, hE1c, hkn1c⟩ := hEff1Pair
                refine ⟨by rw [hs1Eq], by rw [hs1Eq], by rw [hs1Eq], by rw [hs1Eq], by rw [hs1Eq],
                  by rw [hs1Eq], by rw [hs1Eq], by rw [hs1Eq], by rw [hs1Eq], by rw [hs1Eq],
                  (fun he => by
                    obtain ⟨_, hmv1', hev1'⟩ := hEmptyPas he
                    exact ⟨by rw [hs1Eq]; exact hev1', by rw [hs1Eq], by rw [hs1Eq], by rw [hs1Eq],
                      by rw [hs1Eq]; dsimp only; rw [hmv2Pd, hmv1']; dsimp only; rw [hAddPd]⟩),
                  (fun _ hc => by cases hc),
                  (fun _ => ⟨htxSome, hcurNone, by rw [hs1Eq]; dsimp only; rw [hmv2Cur]; rfl,
                    by
                      rw [hs1Eq]; dsimp only
                      exact hWinTransfer { mv2 with direct_imports := vDir }
                        (by rw [hmv2Eq]) (by rw [hmv2Eq]) (by rw [hmv2Eq]) (by rw [hmv2Eq]) rfl⟩),
                  ⟨rows, ctx1, by rw [hs1Eq]; exact hroot, by rw [hs1Eq]; exact hok, by rw [hs1Eq]; exact hlw,
                   by rw [hs1Eq]; exact hinst, by rw [hs1Eq]; exact hnt1 hnt, hEff1,
                   by rw [hs1Eq]; exact hlive, by rw [hs1Eq]; exact hgenLe, hE1c, hkn1c,
                   ⟨(fun hc => by rw [hs1Eq] at hc; dsimp only at hc; rw [hmv2Cur] at hc; cases hc),
                    (by rw [hs1Eq]; dsimp only; rw [hb5Spec.1 rfl]; exact .nil),
                    (fun orig horig => by rw [hs1Eq] at horig; dsimp only at horig; rw [hb5Spec.1 rfl] at horig; cases horig)⟩,
                   hVrc1,
                   (by
                     have hFp1 : FingerprintsValidFor s1 inp.fingerprints := hFp.mono hFpa
                     have hfpEq : s1.fingerprints = inp.fingerprints := by rw [hs1Eq]
                     rwa [hfpEq]),
                   hPb1, hStore1, (by rw [hs1Eq]; exact hChkInv),
                   fun job hj => hJobMap1 job (hJobsInv job (by rw [hs1Eq] at hj; exact hj)),
                   (by rw [hs1Eq]; exact hJobsUniq), (by rw [hs1Eq]; exact hCov)⟩,
                  fun snaps hj => by rw [hs1Eq]; exact hJ1 snaps hj,
                  fun {hE₀} _ hNoReset _ hWA => by
                    have hctxC : ctx = inp.context := hEff.2.2.1 hNoReset
                    subst hctxC
                    have hW_eq : staticWorld s1.t s1.env s1.context s1.context.known =
                        staticWorld inp.t inp.env inp.context inp.context.known := by
                      rw [hs1Eq]; dsimp only
                      exact staticWorld_eq_of_rows_eq hE hE1Rows hNm1 hK1 hMap1
                    have hL_eq : T.toLogicalWorld s1 hE₀ = T.toLogicalWorld inp hE₀ := by
                      unfold M4Target.toLogicalWorld M1Target.toLogicalWorld; rw [hs1Eq]
                    rw [hW_eq, hL_eq]; exact hWA⟩
              | true =>
                have hPaNonEmpty : partial_axioms.val ≠ [] := fun he => by
                  obtain ⟨_, hmv1', _⟩ := hEmptyPas he
                  exact hb5Spec.2 rfl (by rw [hmv2Pd, hmv1']; dsimp only; rw [hAddPd, hPdEmpty0])
                have hJobsEmpty : inp.jobs.val = [] := by
                  rcases hEmptyOrDrained with he | ⟨hj, _⟩
                  · exact (hPaNonEmpty he).elim
                  · exact hj
                obtain ⟨s1, hclr, h1⟩ := bind_eq_ok h1
                obtain ⟨s2, hcd, h1⟩ := bind_eq_ok h1
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
                obtain ⟨hs1Eq, hStEmpty, hChk1⟩ := clear_checking_stores_frame hclr
                have hs2Eq : s2 = { s1 with
                    dep_graph := s2.dep_graph, dependencies := s2.dependencies,
                    string_package := false } := by
                  unfold parse.Input.clear_dependencies at hcd
                  obtain ⟨_, _, hcd⟩ := bind_eq_ok hcd
                  obtain ⟨_, _, hcd⟩ := bind_eq_ok hcd
                  cases Result.ok_injective hcd; rfl
                have hFpa : FingerprintsAgree inp s2 :=
                  ⟨fun _ _ hx => by rw [hs2Eq, hs1Eq]; exact hx,
                   fun _ _ hx => by rw [hs2Eq, hs1Eq]; exact hx,
                   fun _ _ hx => by
                     rw [hs2Eq, hs1Eq]; dsimp only
                     unfold env.Environment.name_key at hx ⊢
                     rw [hK1]; exact hx,
                   fun q d hd => declaration_identity_mono hE (by rw [hs2Eq, hs1Eq]; exact hE1) hDom1
                     (by rw [hs2Eq, hs1Eq]; exact hmv2Dr) (by rw [hs2Eq, hs1Eq]; exact hmv2Ow)
                     (by rw [hs2Eq, hs1Eq]; exact hmv2Ba)
                     (fun i v hi => by rw [hs2Eq, hs1Eq]; dsimp only; rw [hmv2Id]; exact base_push_index_mono hIdPush hi) q d hd⟩
                have hVrc2 : ViewRoutingCoherent s2 rows1 :=
                  hVrcMv2 s2 rows1 (by rw [hs2Eq, hs1Eq]) (by rw [hs2Eq, hs1Eq]; exact hmv2Cur)
                    (by rw [hs2Eq, hs1Eq]) (by rw [hs2Eq, hs1Eq]) (by rw [hs2Eq, hs1Eq])
                    (by rw [hs2Eq, hs1Eq]) (by rw [hs2Eq, hs1Eq]) (by rw [hs2Eq, hs1Eq])
                have hPb2 : PendingBatchOK s2 rows1 := by
                  unfold PendingBatchOK at hNoPb ⊢
                  rw [hs2Eq, hs1Eq]; dsimp only
                  cases hpb0 : inp.pending_batch with
                  | none => simp only [hpb0] at hNoPb; exact hNoPb
                  | some batch =>
                    simp only [hpb0] at hNoPb
                    refine ⟨fun job hj => ?_, hNoPb.2⟩
                    obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8⟩ := hNoPb.1 job hj
                    exact ⟨j1, j2, hSF1 _ _ j3 j1 j2, j4, j5, j6,
                      fun o s0 hm => (resolve_congr (fun _ => by unfold nameGet; rw [hMap1]) _ s0).trans (j7 o s0 hm),
                      { hE1 with reservedNamed := (fun text n ht hr => by
                          rw [hNm1]
                          exact j8.reservedNamed text n ht ((resolve_congr (fun _ => by unfold nameGet; rw [hMap1]) _ text).symm.trans hr)) }⟩
                have hCov2 :
                    if s2.transaction_failed = false then
                      ∀ n d, rows1 n = some d → d.unsafe_ = false → d.«partial» = false →
                        (∃ occ, T.base.B.resolve n = some occ) ∨
                        (∃ job ∈ s2.jobs.val, job.decl.name = n) ∨
                        (∃ batch, s2.pending_batch = some batch ∧ ∃ job ∈ batch.jobs.val, job.decl.name = n)
                    else
                      ∃ rows_clean : U32 → Option env.Decl,
                        (∀ n d, rows_clean n = some d → rows1 n = some d) ∧
                        (∀ n d, rows_clean n = some d → d.unsafe_ = false → d.«partial» = false →
                          ∃ occ, T.base.B.resolve n = some occ) ∧
                        (∀ n occ, T.base.B.resolve n = some occ →
                          ∃ d, rows_clean n = some d ∧ d.unsafe_ = false ∧ d.«partial» = false) := by
                  have htfEq : s2.transaction_failed = inp.transaction_failed := by rw [hs2Eq, hs1Eq]
                  rw [htfEq]
                  cases htf : inp.transaction_failed with
                  | false =>
                    simp only [htf, ↓reduceIte] at hCov ⊢
                    intro n d hr hu hp
                    rcases hCov n d (hSB1 n d hr hu hp) hu hp with hres | ⟨job, hjm, _⟩ | ⟨batch, hpb, hjb⟩
                    · exact .inl hres
                    · rw [hJobsEmpty] at hjm; cases hjm
                    · exact .inr (.inr ⟨batch, by rw [hs2Eq, hs1Eq]; exact hpb, hjb⟩)
                  | true =>
                    simp only [htf, Bool.true_eq_false, ↓reduceIte] at hCov ⊢
                    exact poisoned_cov_of_safe_eq hSF1 hCov
                obtain ⟨ctx2, hEff2, hE2c, hkn2c⟩ := exists_effectiveCtx_of_mapsTotal
                  (by rw [hs2Eq, hs1Eq]) (by rw [hs2Eq, hs1Eq]; exact hnt1 hnt)
                  (by rw [hs2Eq, hs1Eq]; exact hE1) hVrc2.2.2
                refine ⟨by rw [hs2Eq, hs1Eq], by rw [hs2Eq, hs1Eq], by rw [hs2Eq, hs1Eq],
                  by rw [hs2Eq, hs1Eq], by rw [hs2Eq, hs1Eq], by rw [hs2Eq, hs1Eq],
                  by rw [hs2Eq, hs1Eq], by rw [hs2Eq, hs1Eq], by rw [hs2Eq, hs1Eq],
                  by rw [hs2Eq, hs1Eq],
                  (fun he => (hPaNonEmpty he).elim),
                  (fun _ hc => by cases hc),
                  (fun _ => ⟨htxSome, hcurNone, by rw [hs2Eq, hs1Eq]; dsimp only; rw [hmv2Cur]; rfl,
                    by
                      rw [hs2Eq, hs1Eq]; dsimp only
                      exact hWinTransfer { mv2 with direct_imports := vDir }
                        (by rw [hmv2Eq]) (by rw [hmv2Eq]) (by rw [hmv2Eq]) (by rw [hmv2Eq]) rfl⟩),
                  ⟨rows1, ctx2, by rw [hs2Eq, hs1Eq]; exact hroot, by rw [hs2Eq, hs1Eq]; exact hok,
                   by rw [hs2Eq, hs1Eq]; exact hlw, by rw [hs2Eq, hs1Eq]; exact hinst,
                   by rw [hs2Eq, hs1Eq]; exact hnt1 hnt, hEff2,
                   by rw [hs2Eq, hs1Eq]; exact hlive, by rw [hs2Eq, hs1Eq]; exact hgenLe, hE2c, hkn2c,
                   ⟨(fun hc => by rw [hs2Eq, hs1Eq] at hc; dsimp only at hc; rw [hmv2Cur] at hc; cases hc),
                    (by rw [hs2Eq, hs1Eq]; dsimp only; rw [hmv2Pd, hpd1Added]; exact hPW1),
                    (fun orig horig => by
                      rw [hs2Eq, hs1Eq] at horig; dsimp only at horig; rw [hmv2Pd, hpd1Added] at horig
                      obtain ⟨hpO, hRO, _, ⟨ow, howO, howNe, hincO, modIdx, disp, hmodO, hdispO⟩,
                        masked, hmR, hmN, hmP, hmT, hmK, hmU, hmPa, hmId⟩ := hAdded1 orig horig
                      refine ⟨hpO, by rw [hs2Eq, hs1Eq]; exact hRO,
                        ⟨val, ow, by rw [hs2Eq, hs1Eq]; exact hmv2Cur,
                         by rw [hs2Eq, hs1Eq]; dsimp only; rw [hmv2Eq, hmv1Eq]; exact howO,
                         howNe,
                         by unfold parse.views.ModuleViews.includes at hincO ⊢
                            rw [hs2Eq, hs1Eq]; dsimp only; rw [hmv2Eq, hmv1Eq]; exact hincO,
                         modIdx, disp,
                         by rw [hs2Eq, hs1Eq]; dsimp only; rw [hmv2Eq, hmv1Eq]; exact hmodO,
                         ?_⟩,
                        masked, hmR, hmN, hmP, hmT, hmK, hmU, hmPa, hmId⟩
                      rcases hdispO with rfl | ⟨copies, hcp, hcm⟩
                      · exact .inl rfl
                      · exact .inr ⟨copies, by rw [hs2Eq, hs1Eq]; dsimp only; rw [hmv2Eq, hmv1Eq]; exact hcp, hcm⟩)⟩,
                   hVrc2,
                   (by
                     have hFp1 : FingerprintsValidFor s2 inp.fingerprints := hFp.mono hFpa
                     have hfpEq : s2.fingerprints = inp.fingerprints := by rw [hs2Eq, hs1Eq]
                     rwa [hfpEq]),
                   hPb2,
                   (fun _ s hs => by rw [hs2Eq] at hs; rw [hStEmpty] at hs; cases hs),
                   (by rw [hs2Eq]; exact hChk1),
                   (fun job hj => by rw [hs2Eq, hs1Eq] at hj; rw [hJobsEmpty] at hj; cases hj),
                   (fun j1 hj1 => by rw [hs2Eq, hs1Eq] at hj1; rw [hJobsEmpty] at hj1; cases hj1),
                   hCov2⟩,
                  fun snaps hj => by rw [hs2Eq, hs1Eq]; exact hJ1 snaps hj,
                  fun {hE₀} hNotFail hNoReset hNoPb0 hWA => by
                    have hctxC : ctx = inp.context := hEff.2.2.1 hNoReset
                    subst hctxC
                    simp only [hNotFail, ↓reduceIte] at hCov
                    have hAllSafeRes : ∀ m d, rows1 m = some d → d.unsafe_ = false → d.«partial» = false →
                        ∃ occ, T.base.B.resolve m = some occ := fun m d hr hu hp => by
                      rcases hCov m d (hSB1 m d hr hu hp) hu hp with hres | ⟨job, hjm, _⟩ | ⟨_, hpb, _⟩
                      · exact hres
                      · rw [hJobsEmpty] at hjm; cases hjm
                      · rw [hNoPb0] at hpb; cases hpb
                    have hL : T.toLogicalWorld s2 hE₀ = T.toLogicalWorld inp hE₀ := by
                      unfold M4Target.toLogicalWorld M1Target.toLogicalWorld; rw [hs2Eq, hs1Eq]
                    rw [hL, hs2Eq, hs1Eq]; dsimp only
                    exact worldAgreesC_of_safe_decls_eq hE hE1 hNm1 hK1 hMap1 hSB1 hSF1 hAllSafeRes hWA⟩
            | Err e =>
              obtain ⟨⟨mv3, ev2⟩, hrest, h1⟩ := bind_eq_ok h1
              obtain ⟨mv4, hrem, h1⟩ := bind_eq_ok h1
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
              have hmv2Eq1 : mv2 = mv1 := hmv2Err e rfl
              subst mv2
              obtain ⟨rows2, hmv3Eq, hpd3Empty, hNm2, hK2, hMap2, hInt2, hE2, hnt2, hJ2,
                _, _, _, hOther2, hSet2⟩ :=
                restore_partial_definitions_sound hArc hE1
                  (fun orig horig => by
                    rw [hpd1Added] at horig
                    obtain ⟨hpO, hRO, _, _, masked, hmR, hmN, _, _, _, hmU, _, _⟩ := hAdded1 orig horig
                    exact ⟨hpO, hRO, masked, hmR, hmN, .inl hmU⟩) hrest
              have hRows2Eq : rows2 = rows := by
                funext m
                by_cases hex : ∃ orig ∈ added, orig.name = m
                · obtain ⟨orig, horig, hnm⟩ := hex
                  subst hnm
                  have h1 := hSet2 (by rw [hpd1Added]; exact hPW1) orig (by rw [hpd1Added]; exact horig)
                  have h0 := (hAdded1 orig horig).2.2.1
                  rw [h1, h0]
                · rw [hOther2 m (fun orig horig heq => hex ⟨orig, by rwa [← hpd1Added], heq⟩)]
                  by_contra hne
                  exact hex (hDiff1 m hne)
              have hE2Rows : EnvOK inp.t ev2 ctx rows := by rwa [← hRows2Eq]
              obtain ⟨hRemCur, hRemLoc, hRemMint, hRemCop, hRemCopOf, hRemPd, hRemOw, hRemBa, hRemDr,
                _, ⟨oPopC, hCloPop⟩, ⟨oPop, hIdPop⟩⟩ := remove_last_module_views_frame hrem
              have hCloEq : mv4.closures = inp.views.closures := by
                have h3 : mv3.closures = mv.closures := by rw [hmv3Eq, hmv1Eq]
                exact base_push_pop_eq hCloPush (by simpa [h3] using hCloPop)
              have hIdEq : mv4.identities = inp.views.identities := by
                have h3 : mv3.identities = mv.identities := by rw [hmv3Eq, hmv1Eq]
                exact base_push_pop_eq hIdPush (by simpa [h3] using hIdPop)
              have hNmEq : ev2.names = inp.env.names := hNm2.trans hNm1
              have hKEq : ev2.name_keys = inp.env.name_keys := hK2.trans hK1
              have hMapEq : ev2.name_map = inp.env.name_map := hMap2.trans hMap1
              have hMv4Cur : mv4.current = none := by rw [hRemCur]
              have hMv4Loc : mv4.«local» = inp.views.«local» := by
                rw [hRemLoc, hmv3Eq, hmv1Eq]; exact hAddLoc
              have hMv4Mint : mv4.minted = inp.views.minted := by
                rw [hRemMint, hmv3Eq, hmv1Eq]; exact hAddMint
              have hMv4Ow : mv4.owner = inp.views.owner := by
                rw [hRemOw, hmv3Eq, hmv1Eq]; exact hAddOw
              have hMv4PdEmpty : mv4.partial_definitions.val = [] := by
                rw [hRemPd]; exact hpd3Empty
              have hFpa : FingerprintsAgree inp { inp with env := ev2, views := mv4 } :=
                ⟨fun _ _ hx => hx, fun _ _ hx => hx,
                 fun _ _ hx => by
                   dsimp only
                   unfold env.Environment.name_key at hx ⊢
                   rw [hKEq]; exact hx,
                 fun q d hd => declaration_identity_mono hE hE2Rows (fun _ => rfl)
                   (by rw [hRemDr, hmv3Eq, hmv1Eq]; exact hAddDr)
                   hMv4Ow
                   (by rw [hRemBa, hmv3Eq, hmv1Eq]; exact hAddBa)
                   (fun _ _ hi => by rw [hIdEq]; exact hi) q d hd⟩
              have hStore2 : inp.transaction_failed = false → ∀ s ∈ inp.stores.val, StorePoolEntryOK { inp with env := ev2, views := mv4 } rows s := by
                intro htf0 st hst
                exact storePoolEntryOK_of_rows_eq (inp := inp) (inp' := { inp with env := ev2, views := mv4 })
                  rfl rfl rfl rfl hNmEq hKEq hMapEq hE2Rows (hStores htf0 st hst)
              have hJobMap2 : ∀ job, JobRowOK inp rows job →
                  JobRowOK { inp with env := ev2, views := mv4 } rows job := fun job hj0 => by
                obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8⟩ := hj0
                exact ⟨j1, j2, j3, j4, j5, j6,
                  fun o s0 hm => (resolve_congr (fun _ => by unfold nameGet; rw [hMapEq]) _ s0).trans (j7 o s0 hm),
                  envOK_ctx_of_rows_eq hNmEq hMapEq hE2Rows j8⟩
              have hPb2 : PendingBatchOK { inp with env := ev2, views := mv4 } rows := by
                unfold PendingBatchOK at hNoPb ⊢
                dsimp only
                cases hpb0 : inp.pending_batch with
                | none => simp only [hpb0] at hNoPb; exact hNoPb
                | some batch =>
                  simp only [hpb0] at hNoPb
                  exact ⟨fun j hj => hJobMap2 j (hNoPb.1 j hj), hNoPb.2⟩
              have hVrc4 : ViewRoutingCoherent { inp with env := ev2, views := mv4 } rows :=
                ⟨(fun _ => ⟨by rw [hMv4Loc]; exact hLoc0, fun d => by rw [hMv4Loc]; exact hLocGet0 d,
                    by rw [hMv4Mint]; exact hMint0, fun c => by rw [hMv4Mint]; exact hMintGet0 c⟩),
                 (fun _ hc => by dsimp only at hc; rw [hMv4Cur] at hc; cases hc),
                 ⟨by rw [hMv4Loc]; exact hVrc.2.2.1,
                  (fun text => by unfold nameGet; rw [hMapEq]; exact hVrc.2.2.2.1 text),
                  by rw [hMv4Ow]; exact hVrc.2.2.2.2.1,
                  (fun _ hc => by dsimp only at hc; rw [hMv4Cur] at hc; cases hc),
                  by rw [hCloEq]; exact hVrc.2.2.2.2.2.2⟩⟩
              have hEff4Pair : ∃ ctx4, EffectiveCtx { inp with env := ev2, views := mv4 } ctx4 ∧
                  EnvOK inp.t ev2 ctx4 rows ∧ KnownOK ev2 ctx4 ctx4.known := by
                by_cases hcr0 : inp.context_reset = true
                · exact exists_effectiveCtx_of_mapsTotal (inp := { inp with env := ev2, views := mv4 }) hcr0 (hnt2 (hnt1 hnt)) hE2Rows hVrc4.2.2
                · have hcrF : inp.context_reset = false := Bool.eq_false_iff.mpr hcr0
                  exact ⟨ctx, ⟨hEff.1, hEff.2.1, fun _ => hEff.2.2.1 hcrF,
                    fun h0 => (hcr0 h0).elim⟩, hE2Rows,
                    fun o s0 hm => (resolve_congr (fun _ => by unfold nameGet; rw [hMapEq]) ctx s0).trans (hknOK o s0 hm)⟩
              obtain ⟨ctx4, hEff4, hE4c, hkn4c⟩ := hEff4Pair
              refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                (fun he => by
                  obtain ⟨_, hmv1', hev1'⟩ := hEmptyPas he
                  have hev2Eq : ev2 = inp.env := by
                    unfold parse.views.ModuleViews.restore_partial_definitions at hrest
                    obtain ⟨⟨iter, v⟩, hdrain, hrest⟩ := bind_eq_ok hrest
                    have hit : iter = ⟨[]⟩ := by
                      unfold alloc.vec.Vec.drain core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds at hdrain
                      simp only [core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound,
                        core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound,
                        alloc.vec.Vec.len, bind_ok] at hdrain
                      split at hdrain
                      · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hdrain)
                        have hnil : mv1.partial_definitions.val = [] := by rw [hmv1']; dsimp only; rw [hAddPd, hPdEmpty0]
                        simp [hnil]
                      · simp at hdrain
                    rw [hit] at hrest
                    obtain ⟨ev2', hloop, hrest⟩ := bind_eq_ok hrest
                    rw [parse.views.ModuleViews.restore_partial_definitions_loop.eq_def] at hloop
                    simp only [alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
                      StdModel.drainIterator, StdModel.drainNext, bind_ok] at hloop
                    cases Result.ok_injective hloop
                    cases (Prod.mk.inj (Result.ok_injective hrest)).2
                    exact hev1'
                  exact ⟨hev2Eq, rfl, rfl, rfl, hMv4PdEmpty.trans hPdEmpty0.symm⟩),
                (fun _ _ => ⟨hMv4Cur.trans hcurNone.symm, hMv4Loc⟩),
                (fun hc => by cases hc),
                ⟨rows, ctx4, hroot, hok, hlw, hinst, hnt2 (hnt1 hnt), hEff4, hlive, hgenLe, hE4c, hkn4c,
                 ⟨(fun _ => hMv4PdEmpty), (by rw [hMv4PdEmpty]; exact .nil),
                  (fun orig horig => by rw [hMv4PdEmpty] at horig; cases horig)⟩,
                 hVrc4, hFp.mono hFpa, hPb2, hStore2, hChkInv,
                 fun job hj => hJobMap2 job (hJobsInv job hj), hJobsUniq, hCov⟩,
                fun snaps hj => hJ2 snaps (hJ1 snaps hj),
                fun {hE₀} _ hNoReset _ hWA => by
                  have hctxC : ctx = inp.context := hEff.2.2.1 hNoReset
                  subst hctxC
                  have hW_eq : staticWorld inp.t ev2 inp.context inp.context.known =
                      staticWorld inp.t inp.env inp.context inp.context.known :=
                    staticWorld_eq_of_rows_eq hE hE2Rows hNmEq hKEq hMapEq
                  have hL_eq : T.toLogicalWorld { inp with env := ev2, views := mv4 } hE₀ =
                      T.toLogicalWorld inp hE₀ := rfl
                  rw [hW_eq, hL_eq]; exact hWA⟩

/-- **View-Scoped `WorldAgreesC`, `ProtectedSpellingsUnshadowed`, & `BindingTableAtView` Corollary
for `enter_module_view`:**
entering a module view whose visible slice is closed under `CRowEdge` and literal support, with
unshadowed fixed spellings (no fixed spelling routed in `views.local`), yields:
1. `ProtectedSpellingsUnshadowed inp' rows'` on the entered view,
2. view-scoped `WorldAgreesC` on `viewScopedWorld inp' (staticWorld ...)` and
   `T.toScopedLogicalWorld inp' hE₀`, and
3. a physical binding table `B_phys` satisfying `BindingTableAtView inp' rows' B_phys
   (viewScopedBinding inp' T.base.g T.base.B)` when settled (`inp.jobs = []`, `pending_batch = none`). -/
theorem enter_module_view_scoped_worldAgreesC (hArc : ArcGetMutLaw)
    {inp inp' : parse.Input} {module : U32} {nm : Str}
    {imports : Slice U32} {partial_axioms : Slice (U32 × U32)}
    {T : M4Target} {hE₀ : EnvWF T.base.E}
    (hC : M4InputCoupled inp T)
    (hNotFail : inp.transaction_failed = false)
    (hNoReset : inp.context_reset = false)
    (hNoPb : inp.pending_batch = none)
    (hWA : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
      (T.toLogicalWorld inp hE₀))
    (h : parse.views.Input.enter_module_view inp module nm imports partial_axioms = Result.ok (.Ok (), inp'))
    (hEdgeVis : ∀ n m, ViewVisible inp' n →
      CRowEdge (staticWorld inp'.t inp'.env inp'.context inp'.context.known) n m → ViewVisible inp' m)
    (hUnshadow : ∀ sp ∈ fixedSpellings, ∀ n,
      nameGet inp'.env (toStr sp.toString) = Result.ok (some n) →
      mapGetU32 inp'.views.«local» n = Result.ok none)
    (hGenName : ∀ sp ∈ fixedSpellings, ∀ n,
      nameGet inp'.env (toStr sp.toString) = Result.ok (some n) → T.base.g.resolve sp = some n)
    (hNameGen : ∀ sp ∈ fixedSpellings, ∀ n,
      T.base.g.resolve sp = some n → nameGet inp'.env (toStr sp.toString) = Result.ok (some n))
    (hLitVis : ∀ sp,
      sp ∈ [`Nat, `Nat.zero, `Nat.succ, `Bool, `Bool.true, `Bool.false,
            `Char, `Char.ofNat, `List.nil, `List.cons, `String, `String.ofList] →
      ∀ n, T.base.g.resolve sp = some n → (T.base.B.support sp).isSome → ViewVisible inp' n) :
    WorldAgreesC (viewScopedWorld inp' (staticWorld inp'.t inp'.env inp'.context inp'.context.known))
      T.base.g (fun n => T.base.K n ∧ ViewVisible inp' n)
      (T.toScopedLogicalWorld inp' hE₀) ∧
    (∀ rows', EnvRows inp'.env rows' → ProtectedSpellingsUnshadowed inp' rows') ∧
    (inp.jobs.val = [] →
      ∀ (occNone : Occurrence), T.base.B.coord occNone = none →
      ∃ rows' B_phys, EnvRows inp'.env rows' ∧
        BindingTableAtView inp' rows' B_phys (viewScopedBinding inp' T.base.g T.base.B)) := by
  have hRes := enter_module_view_coupled hArc hC h
  have hWA' := hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hNotFail hNoReset hNoPb hWA
  have hProtG : ∀ sp ∈ fixedSpellings, ∀ n d,
      T.base.g.resolve sp = some n →
      (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d →
      d.unsafe_ = false → d.partial_ = false →
      ViewVisible inp' n → parse.views.Input.visible_constant inp' n = Result.ok n :=
    fun sp hsp n _ hg _ _ _ _ => visible_constant_eq_of_local_none (hUnshadow sp hsp n (hNameGen sp hsp n hg))
  refine ⟨worldAgreesC_view_scoped hWA' hEdgeVis hProtG hLitVis,
    fun rows' _ => protectedSpellingsUnshadowed_of_local_none hUnshadow,
    fun hJobsE occNone hOccNone => ?_⟩
  have hC' := hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨rows', ctx', _, _, _, _, hnt', _, hlive', _, hE', _, _, _, _, _, _, _, _, _, hCov'⟩ := hC'
  have htf' : inp'.transaction_failed = false := hRes.2.2.2.2.2.1.trans hNotFail
  have hjb' : inp'.jobs.val = [] := by rw [hRes.2.2.2.2.2.2.2.1]; exact hJobsE
  have hpb' : inp'.pending_batch = none := hRes.2.2.2.2.2.2.1.trans hNoPb
  simp only [htf', ↓reduceIte] at hCov'
  have hSettled : ∀ n d, rows' n = some d → d.unsafe_ = false → d.«partial» = false →
      ∃ occ, T.base.B.resolve n = some occ := fun n d hr hu hp => by
    rcases hCov' n d hr hu hp with h1 | ⟨_, hm, _⟩ | ⟨_, hpb, _⟩
    · exact h1
    · rw [hjb'] at hm; cases hm
    · rw [hpb'] at hpb; cases hpb
  obtain ⟨B_phys, hBtv⟩ := bindingTableAtView_of_coupled hE'.table hSettled hWA' hGenName occNone hOccNone
  exact ⟨rows', B_phys, hE'.table, hBtv⟩

/-- **Headline Theorem (`parse.views.Input.enter_module` Soundness):**
refuses root inputs (`inp.root = true`) with `inp' = inp`, models `enter_module` honestly on both
unpoisoned and poisoned inputs (`transaction_failed` unchanged), leaves `t`, `env`, `context`,
`stores`, `checks`, and `jobs` completely unchanged, proves `SelectWinner` routing on `.Ok ()`,
and preserves `M4InputCoupled` and `EnvJournaled` unconditionally (and `WorldAgreesC` when
unpoisoned and non-reset). -/
theorem enter_module_coupled (hArc : ArcGetMutLaw)
    {inp inp' : parse.Input} {module : U32} {nm : Str} {imports : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {T : M4Target}
    (hC : M4InputCoupled inp T)
    (h : parse.views.Input.enter_module inp module nm imports = Result.ok (r, inp')) :
    (inp.root = true → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.context = inp.context ∧
    inp'.context_reset = inp.context_reset ∧
    inp'.root = inp.root ∧ inp'.stores = inp.stores ∧ inp'.checks = inp.checks ∧
    inp'.jobs = inp.jobs ∧ inp'.transaction = inp.transaction ∧
    inp'.transaction_failed = inp.transaction_failed ∧ inp'.root_view = inp.root_view ∧
    (r = .Ok () →
      inp.root = false ∧ inp.transaction.isSome = true ∧ inp.views.current = none ∧
      inp'.views.current.isSome = true ∧
      ∀ d c, mapGetU32 inp'.views.«local» d = Result.ok (some c) →
        c ≠ d ∧ SelectWinner inp'.views inp'.t inp'.env d c) ∧
    M4InputCoupled inp' T ∧
    (∀ hist, EnvJournaled inp.env hist → EnvJournaled inp'.env hist) ∧
    (∀ {hE₀ : EnvWF T.base.E},
      inp.transaction_failed = false →
      inp.context_reset = false →
      inp.pending_batch = none →
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE₀) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE₀)) := by
  unfold parse.views.Input.enter_module at h
  by_cases hrt : inp.root = true
  · simp only [hrt, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨fun _ => ⟨⟨_, rfl⟩, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (fun hc => by cases hc), hC, fun _ hj => hj, fun _ _ _ hWA => hWA⟩
  · have hrtF : inp.root = false := by cases hc : inp.root <;> simp_all
    simp only [hrtF, Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
    have hempty : (Array.to_slice (Std.Array.empty (U32 × U32))).val = [] := rfl
    obtain ⟨ht, hctx, _, hroot, htx, htf, _, hjb, _, hrv, hNoPart, _, hOk, hC', hJ', hWA'⟩ :=
      enter_module_view_coupled hArc hC h
    obtain ⟨hev, hst, hchk, hcr, _⟩ := hNoPart hempty
    exact ⟨(fun hc => by rw [hrtF] at hc; cases hc), ht, hev, hctx, hcr, hroot, hst, hchk, hjb, htx, htf, hrv,
      fun hr => ⟨hrtF, hOk hr⟩, hC', hJ', hWA'⟩

/-- **Headline Theorem (`parse.views.Input.enter_root_view` Soundness):**
refuses non-root (`inp.root = false`) or poisoned (`inp.transaction_failed = true`) inputs with
`inp' = inp`, activates root view (`inp'.root_view = some module`), `SelectWinner` routing, and
partial-axiom mask on `.Ok ()`, and preserves `M4InputCoupled` and `EnvJournaled`
unconditionally on BOTH `.Ok ()` and `.Err e` (even when `partial_axioms ≠ []`),
plus `WorldAgreesC` when unpoisoned, non-reset, and idle `pending_batch = none`. -/
theorem enter_root_view_coupled (hArc : ArcGetMutLaw)
    {inp inp' : parse.Input} {module : U32} {nm : Str}
    {imports : Slice U32} {partial_axioms : Slice (U32 × U32)}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {T : M4Target}
    (hC : M4InputCoupled inp T)
    (h : parse.views.Input.enter_root_view inp module nm imports partial_axioms = Result.ok (r, inp')) :
    (inp.root = false → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    (inp.transaction_failed = true → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    inp'.t = inp.t ∧ inp'.context = inp.context ∧ inp'.root = inp.root ∧
    inp'.jobs = inp.jobs ∧ inp'.transaction = inp.transaction ∧
    inp'.transaction_failed = inp.transaction_failed ∧
    (r = .Ok () →
      inp.root = true ∧ inp.transaction_failed = false ∧ inp.transaction.isSome = true ∧
      inp.views.current = none ∧ inp'.views.current.isSome = true ∧ inp'.root_view = some module ∧
      ∀ d c, mapGetU32 inp'.views.«local» d = Result.ok (some c) →
        c ≠ d ∧ SelectWinner inp'.views inp'.t inp'.env d c) ∧
    M4InputCoupled inp' T ∧
    (∀ hist, EnvJournaled inp.env hist → EnvJournaled inp'.env hist) ∧
    (∀ {hE₀ : EnvWF T.base.E},
      inp.transaction_failed = false →
      inp.context_reset = false →
      inp.pending_batch = none →
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE₀) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE₀)) := by
  unfold parse.views.Input.enter_root_view at h
  obtain ⟨rdy, hrdy, h⟩ := bind_eq_ok h
  have hrdySpec : (inp.transaction_failed = true → ∃ e, rdy = .Err e) ∧
      (rdy = .Ok () → inp.transaction_failed = false) := by
    unfold parse.transaction.Input.transaction_ready at hrdy
    cases htf : inp.transaction_failed with
    | true =>
      simp only [htf, ↓reduceIte] at hrdy
      obtain ⟨_, _, hrdy⟩ := bind_eq_ok hrdy
      cases Result.ok_injective hrdy
      exact ⟨fun _ => ⟨_, rfl⟩, fun hc => by cases hc⟩
    | false =>
      simp only [htf, Bool.false_eq_true, ↓reduceIte] at hrdy
      cases Result.ok_injective hrdy
      exact ⟨(fun hc => by cases hc), fun _ => rfl⟩
  cases rdy with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨fun _ => ⟨⟨e, rfl⟩, rfl⟩, fun _ => ⟨⟨e, rfl⟩, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
      (fun hc => by cases hc), hC, fun _ hj => hj, fun _ _ _ hWA => hWA⟩
  | Ok _ =>
    have htfF : inp.transaction_failed = false := hrdySpec.2 rfl
    cases hrt : inp.root with
    | false =>
      simp only [hrt, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨fun _ => ⟨⟨_, rfl⟩, rfl⟩, (fun hc => by rw [htfF] at hc; cases hc),
        rfl, rfl, hrt, rfl, rfl, rfl, (fun hc => by cases hc), hC, fun _ hj => hj, fun _ _ _ hWA => hWA⟩
    | true =>
      simp only [hrt, ↓reduceIte] at h
      obtain ⟨o, _, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨(fun hc => by cases hc), (fun hc => by rw [htfF] at hc; cases hc),
          rfl, rfl, hrt, rfl, rfl, rfl, (fun hc => by cases hc), hC, fun _ hj => hj, fun _ _ _ hWA => hWA⟩
      · obtain ⟨⟨r1, s1⟩, hemv, h⟩ := bind_eq_ok h
        obtain ⟨ht, hctx, _, hroot, htx, htf, _, hjb, _, _, _, _, hOk, hC1, hJ1, hWA1⟩ :=
          enter_module_view_coupled hArc hC hemv
        cases r1 with
        | Err e =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨(fun hc => by cases hc), (fun hc => by rw [htfF] at hc; cases hc),
            ht, hctx, hroot.trans hrt, hjb, htx, htf, (fun hc => by cases hc), hC1, hJ1, hWA1⟩
        | Ok _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          have hC' : M4InputCoupled { s1 with root_view := some module } T :=
            m4_coupled_reframe hC1 rfl rfl rfl rfl rfl (fun _ hc => hc) rfl rfl rfl rfl rfl rfl rfl
              (fun _ hv => hv) (fun _ _ ho => ho) (fun ht => ht)
              (fun _ _ _ _ _ _ ho hi hm => ⟨ho, hi, hm⟩)
              (fun hf => hf.mono (FingerprintsAgree.refl s1)) rfl rfl rfl rfl rfl
          exact ⟨(fun hc => by cases hc), (fun hc => by rw [htfF] at hc; cases hc),
            ht, hctx, hroot.trans hrt, hjb, htx, htf,
            fun _ => ⟨rfl, htfF, (hOk rfl).1, (hOk rfl).2.1, (hOk rfl).2.2.1, rfl, (hOk rfl).2.2.2⟩,
            hC', hJ1, fun hnf hnr hnpb hWA => hWA1 hnf hnr hnpb hWA⟩

#print axioms replace_view_declaration_envOK
#print axioms replace_view_declaration_journaled
#print axioms nativeMatch_of_safe_decls
#print axioms worldAgreesC_of_safe_decls_eq
#print axioms select_partial_axioms_empty
#print axioms select_partial_axioms_sound
#print axioms restore_partial_definitions_sound
#print axioms input_restore_partial_definitions_coupled
#print axioms select_sound
#print axioms select_all_views_frame
#print axioms select_all_viewRoutingCoherent
#print axioms enter_module_view_coupled
#print axioms enter_module_view_scoped_worldAgreesC
#print axioms enter_module_coupled
#print axioms enter_root_view_coupled

end Layered.Check
