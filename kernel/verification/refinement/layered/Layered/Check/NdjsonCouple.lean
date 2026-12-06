import Layered.Check.NdjsonRead
import Layered.Check.EntryPointsSoundness
import Layered.Check.RewindWorld

/-!
# The M1 Coupling Across the Lines of a Read

The lines of an NDJSON stream move the input as the typed entry points do: builder lines intern names,
universes and expressions; declaration lines install rows. The M1 coupling (`M1InputCoupled`, `WorldAgreesC`)
of the typed entry points is kept by each line under the premises the corresponding typed step carries.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check Layered.Builtins

namespace Layered.Check

/-- The native operation of a declared constant reads its name, which a grown name arena keeps. -/
theorem staticWorld_natOp_back {t t' : term.Terms} {ev ev' : env.Environment} {ctx ctx' : synthetic.Context}
    {kn kn' : nbe.Known} {rows : U32 → Option env.Decl} (hE : EnvOK t ev ctx rows) (hE' : EnvOK t' ev' ctx' rows)
    (hxNm : ArenaExtends ev.names ev'.names) (m : U32) (op : nbe.NatOp)
    (hdne : (staticWorld t' ev' ctx' kn').decl m ≠ none)
    (hnop : (staticWorld t' ev' ctx' kn').natOp m = some op) :
    (staticWorld t ev ctx kn).natOp m = some op := by
  rw [staticWorld_decl_eq_rows hE'] at hdne
  cases hr : rows m with
  | none => rw [hr] at hdne; exact (hdne rfl).elim
  | some d =>
    have hmLt : m.val < arenaLen ev.names := hE.rowsNamed m d hr
    obtain ⟨s0, hs0⟩ := arenaCell_of_lt hE.namesWF hmLt
    have hIdxEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev'.names (UScalar.cast .Usize m) =
        verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev.names (UScalar.cast .Usize m) := by
      unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
      have hg0 : verified_arena.Arena.try_get ev.names (UScalar.cast .Usize m) =
          Result.ok (arenaCell ev.names (UScalar.cast .Usize m).val) := by
        rw [arena_try_get_eq_append _ hE.namesWF, arenaCell_eq_append hE.namesWF]
      have hg1 : verified_arena.Arena.try_get ev'.names (UScalar.cast .Usize m) =
          Result.ok (arenaCell ev'.names (UScalar.cast .Usize m).val) := by
        rw [arena_try_get_eq_append _ hE'.namesWF, arenaCell_eq_append hE'.namesWF]
      unfold verified_arena.Arena.try_get at hg0 hg1
      simp only [lift, alloc.sync.Arc.deref, bind_ok] at hg0 hg1 ⊢
      rw [hg0, hg1]
      have hc0 : arenaCell ev.names (UScalar.cast .Usize m).val = some s0 := by simpa using hs0
      rw [hc0, hxNm _ _ hc0]
    dsimp only [staticWorld] at hnop ⊢
    split at hnop
    · rename_i h1
      have hEqOp : h1.choose = op := Option.some.inj hnop
      obtain ⟨s1, hs1, hnat1⟩ := h1.choose_spec
      obtain ⟨a, ha, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective ha
      obtain ⟨i, hi, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective hi
      obtain ⟨a1, ha1, hs1⟩ := bind_eq_ok hs1
      rw [hIdxEq] at ha1
      have hs1' : (do
        let a ← env.Environment.impl.names ev
        let i ← lift (UScalar.cast .Usize m)
        let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
        Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s1 := by
        rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs1
      split
      · rename_i h0
        obtain ⟨s0', hs0', hnat0⟩ := h0.choose_spec
        rw [hs1'] at hs0'
        cases Result.ok_injective hs0'
        rw [hnat1] at hnat0
        rw [← Option.some.inj (Result.ok_injective hnat0), hEqOp]
      · rename_i h0
        exact (h0 ⟨h1.choose, s1, hs1', hnat1⟩).elim
    · cases hnop

/-- The fields of an input that the M1 coupling does not read beyond the terms and the environment stay. -/
def CoupleFrame (inp inp' : parse.Input) : Prop :=
  inp'.context = inp.context ∧ inp'.generations = inp.generations ∧ inp'.views.current = inp.views.current ∧
    inp'.views.«local» = inp.views.«local» ∧ inp'.transaction_failed = inp.transaction_failed ∧
    inp'.pending_batch = inp.pending_batch ∧ inp'.stores = inp.stores ∧ inp'.checks = inp.checks ∧
    inp'.jobs = inp.jobs

/-- A builder step keeps the M1 coupling: the terms grow, the environment keeps its rows and grows its names,
and the remaining coupled fields stay; native authorization is unchanged, also for the contexts of the pooled
stores (`hAuthEq`, `hStoreAuth`, the premises of the typed name steps). -/
theorem coupled_builder {inp inp' : parse.Input} {T : M1Target} {hE₀ : EnvWF T.E}
    (hC : M1InputCoupled inp T)
    (hWA : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.g T.K
      (T.toLogicalWorld inp hE₀))
    (hfr : CoupleFrame inp inp')
    (hok' : StoreOK inp'.t.u.levels inp'.t.scope) (hlw' : LevelArenaWF inp'.t.u.levels) (hinst' : InstOK inp'.t)
    (hnt' : NameTablesOK inp'.env)
    (hE' : ∀ rows, EnvOK inp.t inp.env inp.context rows → EnvOK inp'.t inp'.env inp.context rows)
    (hxN : ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes) (hxL : ArenaExtends inp.t.u.levels inp'.t.u.levels)
    (hxNm : ArenaExtends inp.env.names inp'.env.names)
    (hAuthEq : ∀ m, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized m =
      (staticWorld inp.t inp.env inp.context inp.context.known).authorized m)
    (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
      ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
      ∀ m, NativeMatch inp.t inp.env ctx m → NativeMatch inp'.t inp'.env ctx m) :
    M1InputCoupled inp' T ∧
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.g T.K
        (T.toLogicalWorld inp' hE₀) := by
  obtain ⟨hctx, hgen, hcur, hloc, htf, hpb, hst, hchk, hjb⟩ := hfr
  obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
    htf0, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC
  have hE1 := hE' rows hE
  have hE1c : EnvOK inp'.t inp'.env inp'.context rows := by rw [hctx]; exact hE1
  have hDeclEq : ∀ m, (staticWorld inp'.t inp'.env inp.context inp.context.known).decl m =
      (staticWorld inp.t inp.env inp.context inp.context.known).decl m := fun m => by
    rw [staticWorld_decl_eq_rows hE1, staticWorld_decl_eq_rows hE]
  have hkm₁ : GenKnownMatch (staticWorld inp'.t inp'.env inp.context inp.context.known) T.g := by
    cases hWA.knownMatch; constructor <;> assumption
  have hWBuild := worldAgreesC_of_builder_step (t₁ := inp'.t) (ev₁ := inp'.env) hE hWA rfl rfl hDeclEq
    (by simpa [hctx] using hAuthEq) (staticWorld_natOp_back hE hE1 hxNm) hxN hxL hkm₁
  have hknOK' : KnownOK inp'.env inp'.context inp'.context.known := by
    intro slot text hsm
    rw [hctx] at hsm ⊢
    rw [resolve_dead inp.env inp'.env inp.context text hlive]
    exact hknOK slot text hsm
  have hStores' := storePool_extend_rows hE1c hxN hxL hxNm (fun _ _ h => h) hst (by rw [hgen])
    (Or.inl hctx) (fun j hj => Or.inl (by rw [hjb] at hj; exact hj)) (fun s hs hg ctx hl hsg _ => hStoreAuth s hs hg ctx hl hsg) hStores
  refine ⟨⟨rows, hok', hlw', hinst', hnt', hE1c, by rw [hctx]; exact hlive, by rw [hctx, hgen]; exact hgenLe,
    hknOK', by rw [hcur]; exact hvwCur, by rw [hloc]; exact hvwLoc, by rw [htf]; exact htf0,
    by rw [hpb]; exact hNoPb, hStores', by rw [hchk]; exact hChkInv, fun job hj => ?_,
    by rw [hjb]; exact hJobsGenUniq, by rw [hjb]; exact hCov⟩,
    by simpa [M1Target.toLogicalWorld, hctx] using hWBuild.1⟩
  rw [hjb] at hj
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj
  refine ⟨h1, h2, h3, h4, by rw [hgen]; exact h5, by rw [hctx]; exact h6, fun slot text hsm => ?_,
    { hE1 with reservedNamed := fun text n hrt hres => ?_ }⟩
  · rw [resolve_dead inp.env inp'.env job.context text h4]
    exact h7 slot text hsm
  · rw [resolve_dead inp.env inp'.env job.context text h4] at hres
    exact hxNm n.val text (h8.reservedNamed text n hrt hres)

#print axioms coupled_builder

/-- The premises of a step that adds rows without a logical entry (`declareConst` of the typed path): the new
generation context `g₁` resolves the footprint and the fixed spellings into the binding table, matches the known
constants, keeps the reserved builtins and the native arithmetic of the resolved constants, and the pooled stores
keep their native authorization. -/
def RowPremises (inp inp' : parse.Input) (T : M1Target) (g₁ : GenContextC) : Prop :=
  (∀ n d0, CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ T.K n →
    (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d0 → d0.Safe →
    ∃ occ, T.B.resolve n = some occ) ∧
  (∀ sp ∈ fixedSpellings,
    match g₁.resolve sp with
    | none => T.B.support sp = none
    | some n =>
      match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
      | some d0 =>
        if d0.unsafe_ = false ∧ d0.partial_ = false then
          ∃ occ, T.B.resolve n = some occ ∧ T.B.support sp = some occ
        else T.B.support sp = none
      | none => T.B.support sp = none) ∧
  GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ ∧
  ((∀ n d0, g₁.resolve `Nat = some n →
      (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d0 → d0.Safe →
      T.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d0) ∧
    (∀ n d0, g₁.resolve `Nat.zero = some n →
      (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d0 → d0.Safe →
      T.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d0) ∧
    (∀ n d0, g₁.resolve `Nat.succ = some n →
      (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d0 → d0.Safe →
      T.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d0) ∧
    (∀ n d0, g₁.resolve `Bool = some n →
      (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d0 → d0.Safe →
      T.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d0)) ∧
  (∀ cname op x y r occ rc,
    (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
    (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
    (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
    NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
    T.B.resolve cname = some occ → T.B.coord occ = some rc →
    (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
    (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
    NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r) ∧
  (∀ s ∈ inp.stores.val, s.generation ≠ none →
    ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
    ∀ m, NativeMatch inp.t inp.env ctx m → NativeMatch inp'.t inp'.env ctx m)

/-- A safe declaration installed while submission is deferred (`parse.rs:1276-1369`) is queued: the M1
coupling moves to the new generation context `g₁` under the premises of the typed `declareConst`. -/
theorem coupled_install_safe {inp inp' : parse.Input} {T : M1Target} {hE₀ : EnvWF T.E} {g₁ : GenContextC}
    {d0 : env.Decl} {valOpt : Option U32} {thm fp : Bool}
    (hC : M1InputCoupled inp T)
    (hWA : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.g T.K
      (T.toLogicalWorld inp hE₀))
    (hdefer : inp.defer_submit = true) (huns0 : d0.unsafe_ = false) (hpart0 : d0.«partial» = false)
    (hkind0 : d0.kind = .Axiom ∨ (∃ v hints, d0.kind = .Definition v hints ∧ valOpt = some v) ∨ d0.kind = .Opaque)
    (hnamed0 : d0.name.val < arenaLen inp.env.names)
    (hinstC : parse.Input.install inp d0 valOpt thm fp = Result.ok (.Ok (), inp'))
    (hP : RowPremises inp inp' T g₁) :
    M1InputCoupled inp' { T with g := g₁ } ∧
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ T.K
        (M1Target.toLogicalWorld { T with g := g₁ } inp' hE₀) ∧
      inp'.stores = inp.stores ∧ inp.generations.val ≤ inp'.generations.val ∧
      (inp'.context = inp.context ∨ inp.generations.val < inp'.context.generation.val) ∧
      (∀ j ∈ inp'.jobs.val, j ∈ inp.jobs.val ∨ j.context = inp'.context) ∧
      ArenaExtends inp.env.names inp'.env.names ∧
      (∀ n d, env.Environment.get inp.env n = Result.ok (.Ok d) → env.Environment.get inp'.env n = Result.ok (.Ok d)) := by
  obtain ⟨hResolvesFoot, hSpellings, hKnown, hReservedStep, hNatStep, hStoreAuth⟩ := hP
  obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
    htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC
  obtain ⟨hNone0, _, _, d1, inpMid, lim, hd1Name, _, _, _, hd1Uns, hd1Part,
    htM, hchkM, hpdM, hpbM, hstM, hvwM, htrM, htfM, hdefM,
    henN, henNM, henNK, henNI, hntM, hliveM, hgenStepM, hknOKM, _, hEM, hjbM, hNoAutoOrSub⟩ :=
    input_install_safe_ok hok hnt hE hlive hknOK hvwLoc ⟨huns0, hpart0⟩ hkind0 hnamed0 hinstC
  have hinp'Eq : inp' = { inpMid with count := inp'.count } := by
    rcases hNoAutoOrSub with heq | ⟨hdefFalse, _, _⟩
    · exact heq
    · rw [hdefM, hdefer] at hdefFalse; cases hdefFalse
  have ht' : inp'.t = inp.t := by rw [hinp'Eq]; exact htM
  have henv' : inp'.env = inpMid.env := by rw [hinp'Eq]
  have hctx' : inp'.context = inpMid.context := by rw [hinp'Eq]
  have hgen' : inp'.generations = inpMid.generations := by rw [hinp'Eq]
  have hjb' : inp'.jobs.val = inp.jobs.val ++
      [{ decl := d1, value := valOpt, «theorem» := thm, limits := lim, context := inp'.context }] := by
    rw [hctx', hinp'Eq]; exact hjbM
  have hE' : EnvOK inp'.t inp'.env inp'.context (Function.update rows d0.name (some d1)) := by
    rw [hinp'Eq]; exact hEM
  have hSubRows : ∀ n d', rows n = some d' → Function.update rows d0.name (some d1) n = some d' := by
    intro n d' hr
    have hne : n ≠ d0.name := fun heq => by rw [heq, hNone0] at hr; cases hr
    simp [Function.update, hne, hr]
  have hDeclOld : ∀ n d' occ,
      (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d' →
      T.B.resolve n = some occ →
      (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d' := by
    intro n d' occ hd' hres
    obtain ⟨dOld, hdOld, _⟩ := hWA.resolveSafe n occ hres
    have hne : n ≠ d0.name := by
      intro heq; rw [heq, staticWorld_decl_eq_rows hE, hNone0] at hdOld; cases hdOld
    rw [staticWorld_decl_eq_rows hE'] at hd'
    rw [staticWorld_decl_eq_rows hE]
    simpa [Function.update, hne] using hd'
  have hResolveSafe' : ∀ n occ, T.B.resolve n = some occ →
      ∃ d', (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d' ∧ d'.Safe := by
    intro n occ hres
    obtain ⟨dOld, hdOld, hsafeOld⟩ := hWA.resolveSafe n occ hres
    rw [staticWorld_decl_eq_rows hE] at hdOld
    cases hr : rows n with
    | none => simp [hr] at hdOld
    | some dr =>
      simp only [hr, Option.map_some, Option.some.injEq] at hdOld
      subst hdOld
      refine ⟨declInfo dr, ?_, hsafeOld⟩
      rw [staticWorld_decl_eq_rows hE', hSubRows n dr hr]; rfl
  have hWA1 : WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
      g₁ T.K (M1Target.toLogicalWorld { T with g := g₁ } inp' hE₀) :=
    worldAgreesC_retarget hWA (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
      T.ps T.hnodup T.unsafe_ T.partial_
      (fun _ _ h => by rw [ht']; exact h) (fun _ _ h => by rw [ht']; exact h)
      hDeclOld hResolveSafe' hResolvesFoot hSpellings hKnown
      (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
      hReservedStep hNatStep
  have hGenLe' : inp.generations.val ≤ inp'.generations.val ∧
      inp'.context.generation.val ≤ inp'.generations.val ∧
      (inp'.context = inp.context ∨ inp.generations.val < inp'.context.generation.val) := by
    rw [hctx', hgen']
    rcases hgenStepM with ⟨hce, hge⟩ | ⟨hlt, hcg, _, _, _⟩
    · exact ⟨by rw [hge], by rw [hce, hge]; exact hgenLe, Or.inl hce⟩
    · exact ⟨Nat.le_of_lt hlt, by rw [hcg], Or.inr (by rw [hcg]; exact hlt)⟩
  have hxN : ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes := by rw [ht']; exact ArenaExtends.refl _
  have hxL : ArenaExtends inp.t.u.levels inp'.t.u.levels := by rw [ht']; exact ArenaExtends.refl _
  have hxNm : ArenaExtends inp.env.names inp'.env.names := by
    rw [henv', henN]; exact ArenaExtends.refl _
  have hStores' := storePool_extend_rows hE' hxN hxL hxNm hSubRows
    (by rw [hinp'Eq]; exact hstM) hGenLe'.1 hGenLe'.2.2
    (fun j hj => by
      rw [hjb'] at hj
      rcases List.mem_append.mp hj with h0 | h1
      · exact Or.inl h0
      · simp only [List.mem_singleton] at h1; exact Or.inr (by rw [h1]))
    (fun s hs hg ctx hl hsg _ => hStoreAuth s hs hg ctx hl hsg) hStores
  refine ⟨⟨Function.update rows d0.name (some d1),
    by rw [ht']; exact hok, by rw [ht']; exact hlw, by rw [ht']; exact hinst,
    by rw [henv']; exact hntM, hE',
    by rw [hctx']; exact hliveM, hGenLe'.2.1, by rw [henv', hctx']; exact hknOKM,
    by rw [hinp'Eq, hvwM]; exact hvwCur, by rw [hinp'Eq, hvwM]; exact hvwLoc,
    by rw [hinp'Eq, htfM]; exact htf, by rw [hinp'Eq, hpbM]; exact hNoPb, hStores',
    by rw [hinp'Eq, hchkM]; exact hChkInv, ?_, ?_, ?_⟩, hWA1, by rw [hinp'Eq]; exact hstM, hGenLe'.1,
    hGenLe'.2.2, fun j hj => by
      rw [hjb'] at hj
      rcases List.mem_append.mp hj with h0 | h1
      · exact Or.inl h0
      · simp only [List.mem_singleton] at h1; exact Or.inr (by rw [h1]),
    hxNm, fun n d' hd => (env_get_rows hE'.table n d').mpr (hSubRows n d' ((env_get_rows hE.table n d').mp hd))⟩
  · intro job hj
    rw [hjb'] at hj
    rcases List.mem_append.mp hj with hj0 | hj1
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj0
      have hknJ' : KnownOK inp'.env job.context job.context.known := by
        intro slot text hsm
        rw [resolve_dead inp.env inp'.env job.context text h4]
        exact h7 slot text hsm
      have hRN : ∀ text n, text ∈ reservedTexts → synthetic.resolve inp'.env job.context text = Result.ok (some n) →
          arenaCell inp'.env.names n.val = some text := fun text n hrt hres => by
        rw [resolve_dead inp.env inp'.env job.context text h4] at hres
        exact hxNm n.val text (h8.reservedNamed text n hrt hres)
      have hEJ' : EnvOK inp'.t inp'.env job.context (Function.update rows d0.name (some d1)) :=
        { hE' with reservedNamed := hRN }
      have hCtxJ' : job.context.generation = inp'.context.generation → job.context = inp'.context := by
        intro heq
        rcases hGenLe'.2.2 with hce | hlt
        · rw [hce] at heq ⊢; exact h6 heq
        · have hval : job.context.generation.val = inp'.context.generation.val := congrArg UScalar.val heq
          omega
      exact ⟨h1, h2, hSubRows _ _ h3, h4, Nat.le_trans h5 hGenLe'.1, hCtxJ', hknJ', hEJ'⟩
    · simp only [List.mem_singleton] at hj1
      subst hj1
      exact ⟨hd1Uns, hd1Part, by simp [Function.update, hd1Name],
        by rw [hctx']; exact hliveM, hGenLe'.2.1, fun _ => rfl,
        by rw [henv', hctx']; exact hknOKM, hE'⟩
  · intro j1 hj1 j2 hj2 hgenEq
    rw [hjb'] at hj1 hj2
    rcases List.mem_append.mp hj1 with h1a | h1b <;> rcases List.mem_append.mp hj2 with h2a | h2b
    · exact hJobsGenUniq j1 h1a j2 h2a hgenEq
    · simp only [List.mem_singleton] at h2b; subst h2b
      obtain ⟨_, _, _, _, h5, h6, _, _⟩ := hJobsInv j1 h1a
      rcases hGenLe'.2.2 with hce | hlt
      · rw [hce] at hgenEq ⊢; exact h6 hgenEq
      · dsimp only at hgenEq
        have hval : j1.context.generation.val = inp'.context.generation.val := congrArg UScalar.val hgenEq
        omega
    · simp only [List.mem_singleton] at h1b; subst h1b
      obtain ⟨_, _, _, _, h5, h6, _, _⟩ := hJobsInv j2 h2a
      rcases hGenLe'.2.2 with hce | hlt
      · rw [hce] at hgenEq ⊢; exact (h6 hgenEq.symm).symm
      · dsimp only at hgenEq
        have hval : inp'.context.generation.val = j2.context.generation.val := congrArg UScalar.val hgenEq
        omega
    · simp only [List.mem_singleton] at h1b h2b; rw [h1b, h2b]
  · intro n d' hr hu hp
    by_cases hne : n = d0.name
    · subst hne
      exact Or.inr ⟨{ decl := d1, value := valOpt, «theorem» := thm, limits := lim, context := inp'.context },
        by rw [hjb']; simp, hd1Name⟩
    · simp only [Function.update, hne] at hr
      rcases hCov n d' hr hu hp with hRes | ⟨j, hj, hjn⟩
      · exact Or.inl hRes
      · exact Or.inr ⟨j, by rw [hjb']; exact List.mem_append_left _ hj, hjn⟩

#print axioms coupled_install_safe

/-- An unsafe or partial declaration installed (`parse.rs:1187-1250`) adds its row without a job: the M1
coupling moves to the new generation context `g₁` under the premises of the typed `declareConst`. -/
theorem coupled_install_unsafe (hbv : BuiltinsValidateFrame) {inp inp' : parse.Input} {T : M1Target}
    {hE₀ : EnvWF T.E} {g₁ : GenContextC} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    (hC : M1InputCoupled inp T)
    (hWA : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.g T.K
      (T.toLogicalWorld inp hE₀))
    (hu : d.unsafe_ = true ∨ d.«partial» = true)
    (hKind : d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ value = some v) ∨ d.kind = .Opaque)
    (hNamed : d.name.val < arenaLen inp.env.names)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp'))
    (hP : RowPremises inp inp' T g₁) :
    M1InputCoupled inp' { T with g := g₁ } ∧
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ T.K
        (M1Target.toLogicalWorld { T with g := g₁ } inp' hE₀) ∧
      inp'.stores = inp.stores ∧ inp.generations.val ≤ inp'.generations.val ∧
      (inp'.context = inp.context ∨ inp.generations.val < inp'.context.generation.val) ∧
      (∀ j ∈ inp'.jobs.val, j ∈ inp.jobs.val ∨ j.context = inp'.context) ∧
      ArenaExtends inp.env.names inp'.env.names ∧
      (∀ n d, env.Environment.get inp.env n = Result.ok (.Ok d) → env.Environment.get inp'.env n = Result.ok (.Ok d)) := by
  obtain ⟨hResolvesFoot, hSpellings, hKnown, hReservedStep, hNatStep, hStoreAuth⟩ := hP
  obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
    htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC
  obtain ⟨hNone0, inp1, d1, hcore, heq, hn1, -, -, -, hu1, hp1, hv, hE1, hnm, hmap, hkeys, hint⟩ :=
    install_uninterpreted_ok hok hE hu hNamed hKind h
  obtain ⟨hok', hlw', hinst', hxN, hxL⟩ := hbv _ _ _ _ _ _ hv hok hlw hinst
  have hctx : inp'.context = inp.context := by rw [heq]; exact hcore.2.2.2.2.2.2.2.2.2.2.2.1
  have hgen : inp'.generations = inp.generations := by rw [heq]; exact hcore.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hjb : inp'.jobs = inp.jobs := by rw [heq]; exact hcore.2.2.2.2.1
  have hvw : inp'.views = inp.views := by rw [heq]; exact hcore.2.2.2.2.2.2.2.2.1
  have hst : inp'.stores = inp.stores := by rw [heq]; exact hcore.2.2.2.2.2.2.2.1
  have hpb : inp'.pending_batch = inp.pending_batch := by rw [heq]; exact hcore.2.2.2.2.2.2.1
  have htf' : inp'.transaction_failed = inp.transaction_failed := by
    rw [heq]; exact hcore.2.2.2.2.2.2.2.2.2.2.1
  have hchk : inp'.checks = inp.checks := by rw [heq]; exact hcore.2.2.1
  have hxNm : ArenaExtends inp.env.names inp'.env.names := by rw [hnm]; exact ArenaExtends.refl _
  have hE' : EnvOK inp'.t inp'.env inp'.context (Function.update rows d.name (some d1)) := by
    rw [hctx]; exact hE1.grow hxN hlw.mem hlw'.mem hxL
  have hSubRows : ∀ n d', rows n = some d' → Function.update rows d.name (some d1) n = some d' := by
    intro n d' hr
    have hne : n ≠ d.name := fun he => by rw [he, hNone0] at hr; cases hr
    simp [Function.update, hne, hr]
  have hDeclOld : ∀ n d' occ,
      (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d' →
      T.B.resolve n = some occ →
      (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d' := by
    intro n d' occ hd' hres
    obtain ⟨dOld, hdOld, _⟩ := hWA.resolveSafe n occ hres
    have hne : n ≠ d.name := by
      intro he; rw [he, staticWorld_decl_eq_rows hE, hNone0] at hdOld; cases hdOld
    rw [staticWorld_decl_eq_rows hE'] at hd'
    rw [staticWorld_decl_eq_rows hE]
    simpa [Function.update, hne] using hd'
  have hResolveSafe' : ∀ n occ, T.B.resolve n = some occ →
      ∃ d', (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d' ∧ d'.Safe := by
    intro n occ hres
    obtain ⟨dOld, hdOld, hsafeOld⟩ := hWA.resolveSafe n occ hres
    rw [staticWorld_decl_eq_rows hE] at hdOld
    cases hr : rows n with
    | none => simp [hr] at hdOld
    | some dr =>
      simp only [hr, Option.map_some, Option.some.injEq] at hdOld
      subst hdOld
      refine ⟨declInfo dr, ?_, hsafeOld⟩
      rw [staticWorld_decl_eq_rows hE', hSubRows n dr hr]; rfl
  have hWA1 : WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
      g₁ T.K (M1Target.toLogicalWorld { T with g := g₁ } inp' hE₀) :=
    worldAgreesC_retarget hWA (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
      T.ps T.hnodup T.unsafe_ T.partial_
      (fun e nd h => hxN e nd h) (fun l v h => hxL l v h)
      hDeclOld hResolveSafe' hResolvesFoot hSpellings hKnown
      (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
      hReservedStep hNatStep
  have hStores' := storePool_extend_rows hE' hxN hxL hxNm hSubRows hst (by rw [hgen])
    (Or.inl hctx) (fun j hj => Or.inl (by rw [hjb] at hj; exact hj)) (fun s hs hg ctx hl hsg _ => hStoreAuth s hs hg ctx hl hsg) hStores
  refine ⟨⟨Function.update rows d.name (some d1), hok', hlw', hinst', hnt.congr hnm hmap hkeys hint, hE',
    by rw [hctx]; exact hlive, by rw [hctx, hgen]; exact hgenLe,
    fun slot text hs => ?_, by rw [hvw]; exact hvwCur, by rw [hvw]; exact hvwLoc,
    by rw [htf']; exact htf, by rw [hpb]; exact hNoPb, hStores', by rw [hchk]; exact hChkInv,
    fun job hj => ?_, by rw [hjb]; exact hJobsGenUniq, fun n d' hr hun hpn => ?_⟩, hWA1, hst,
    by rw [hgen], Or.inl hctx, fun j hj => Or.inl (by rw [hjb] at hj; exact hj), hxNm,
    fun n d' hd => (env_get_rows hE'.table n d').mpr (hSubRows n d' ((env_get_rows hE.table n d').mp hd))⟩
  · rw [hctx] at hs ⊢
    rw [resolve_dead inp.env inp'.env inp.context text hlive]
    exact hknOK slot text hs
  · rw [hjb] at hj
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj
    have hRN : ∀ text n, text ∈ reservedTexts → synthetic.resolve inp'.env job.context text =
        Result.ok (some n) → arenaCell inp'.env.names n.val = some text := fun text n hrt hres => by
      rw [resolve_dead inp.env inp'.env job.context text h4] at hres
      exact hxNm n.val text (h8.reservedNamed text n hrt hres)
    refine ⟨h1, h2, hSubRows _ _ h3, h4, by rw [hgen]; exact h5, by rw [hctx]; exact h6,
      fun slot text hsm => ?_, { hE' with reservedNamed := hRN }⟩
    rw [resolve_dead inp.env inp'.env job.context text h4]
    exact h7 slot text hsm
  · by_cases hne : n = d.name
    · subst hne
      simp only [Function.update_self, Option.some.injEq] at hr
      subst hr
      rcases hu with hu | hu
      · rw [hu1, hu] at hun; cases hun
      · rw [hp1, hu] at hpn; cases hpn
    · rw [Function.update_of_ne hne] at hr
      rcases hCov n d' hr hun hpn with hRes | ⟨j, hj, hjn⟩
      · exact Or.inl hRes
      · exact Or.inr ⟨j, by rw [hjb]; exact hj, hjn⟩

#print axioms coupled_install_unsafe

/-- An unsafe or partial mutual definition block installed (`declaration.rs:310-338`, `parse.rs:1373-1399`) adds
its rows without a job: the M1 coupling moves to the new generation context `g₁` under the premises of the
typed `declareConst`. -/
theorem coupled_mutual_block {inp inp' : parse.Input} {T : M1Target} {hE₀ : EnvWF T.E} {g₁ : GenContextC}
    {defs : alloc.vec.Vec declaration.MutualDefinition} {sf : declaration.Safety}
    (hC : M1InputCoupled inp T)
    (hWA : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.g T.K
      (T.toLogicalWorld inp hE₀))
    (h : declaration.Input.mutual_definition_block inp defs sf = Result.ok (.Ok (), inp'))
    (hP : RowPremises inp inp' T g₁) :
    M1InputCoupled inp' { T with g := g₁ } ∧
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ T.K
        (M1Target.toLogicalWorld { T with g := g₁ } inp' hE₀) ∧
      inp'.stores = inp.stores ∧ inp.generations.val ≤ inp'.generations.val ∧
      (inp'.context = inp.context ∨ inp.generations.val < inp'.context.generation.val) ∧
      (∀ j ∈ inp'.jobs.val, j ∈ inp.jobs.val ∨ j.context = inp'.context) ∧
      ArenaExtends inp.env.names inp'.env.names ∧
      (∀ n d, env.Environment.get inp.env n = Result.ok (.Ok d) → env.Environment.get inp'.env n = Result.ok (.Ok d)) := by
  obtain ⟨hResolvesFoot, hSpellings, hKnown, hReservedStep, hNatStep, hStoreAuth⟩ := hP
  obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
    htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC
  have hfr := mutual_definition_block_frame hok hE h
  obtain ⟨u, p, decls, -, hup, hF, -, -, -, hE2, hnm, hmap, hkeys, hint, hSubRows⟩ :=
    mutual_definition_block_ok hok hE h
  have hfl : ∀ q ∈ decls.val, q.1.unsafe_ = true ∨ q.1.«partial» = true := by
    intro q hq
    obtain ⟨m, -, -, -, -, -, hu1, hp1, -⟩ := forall₂_left_exists hF.flip q hq
    rcases hup with ⟨-, rfl, -⟩ | ⟨-, -, rfl⟩
    · exact .inl hu1
    · exact .inr hp1
  have ht : inp'.t = inp.t := by rw [hfr]
  have hctx : inp'.context = inp.context := by rw [hfr]
  have hgen : inp'.generations = inp.generations := by rw [hfr]
  have hjb : inp'.jobs = inp.jobs := by rw [hfr]
  have hvw : inp'.views = inp.views := by rw [hfr]
  have hst : inp'.stores = inp.stores := by rw [hfr]
  have hpb : inp'.pending_batch = inp.pending_batch := by rw [hfr]
  have htf' : inp'.transaction_failed = inp.transaction_failed := by rw [hfr]
  have hchk : inp'.checks = inp.checks := by rw [hfr]
  have hxNm : ArenaExtends inp.env.names inp'.env.names := by rw [hnm]; exact ArenaExtends.refl _
  have hxN : ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes := by rw [ht]; exact ArenaExtends.refl _
  have hxL : ArenaExtends inp.t.u.levels inp'.t.u.levels := by rw [ht]; exact ArenaExtends.refl _
  set rows' := decls.val.foldl (fun (r : U32 → Option env.Decl) q => Function.update r q.1.name (some q.1)) rows
    with hrows'
  have hE' : EnvOK inp'.t inp'.env inp'.context rows' := by rw [hctx]; exact hE2
  have hDeclOld : ∀ n d' occ,
      (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d' →
      T.B.resolve n = some occ →
      (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d' := by
    intro n d' occ hd' hres
    obtain ⟨dOld, hdOld, _⟩ := hWA.resolveSafe n occ hres
    rw [staticWorld_decl_eq_rows hE] at hdOld ⊢
    rw [staticWorld_decl_eq_rows hE'] at hd'
    cases hr : rows n with
    | none => simp [hr] at hdOld
    | some dr => rw [hSubRows n dr hr] at hd'; exact hd'
  have hResolveSafe' : ∀ n occ, T.B.resolve n = some occ →
      ∃ d', (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d' ∧ d'.Safe := by
    intro n occ hres
    obtain ⟨dOld, hdOld, hsafeOld⟩ := hWA.resolveSafe n occ hres
    rw [staticWorld_decl_eq_rows hE] at hdOld
    cases hr : rows n with
    | none => simp [hr] at hdOld
    | some dr =>
      simp only [hr, Option.map_some, Option.some.injEq] at hdOld
      subst hdOld
      refine ⟨declInfo dr, ?_, hsafeOld⟩
      rw [staticWorld_decl_eq_rows hE', hSubRows n dr hr]; rfl
  have hWA1 : WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
      g₁ T.K (M1Target.toLogicalWorld { T with g := g₁ } inp' hE₀) :=
    worldAgreesC_retarget hWA (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
      T.ps T.hnodup T.unsafe_ T.partial_
      (fun e nd h => hxN e nd h) (fun l v h => hxL l v h)
      hDeclOld hResolveSafe' hResolvesFoot hSpellings hKnown
      (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
      hReservedStep hNatStep
  have hStores' := storePool_extend_rows hE' hxN hxL hxNm hSubRows hst (by rw [hgen])
    (Or.inl hctx) (fun j hj => Or.inl (by rw [hjb] at hj; exact hj)) (fun s hs hg ctx hl hsg _ => hStoreAuth s hs hg ctx hl hsg) hStores
  refine ⟨⟨rows', by rw [ht]; exact hok, by rw [ht]; exact hlw, by rw [ht]; exact hinst,
    hnt.congr hnm hmap hkeys hint, hE',
    by rw [hctx]; exact hlive, by rw [hctx, hgen]; exact hgenLe,
    fun slot text hs => ?_, by rw [hvw]; exact hvwCur, by rw [hvw]; exact hvwLoc,
    by rw [htf']; exact htf, by rw [hpb]; exact hNoPb, hStores', by rw [hchk]; exact hChkInv,
    fun job hj => ?_, by rw [hjb]; exact hJobsGenUniq, fun n d' hr hun hpn => ?_⟩, hWA1, hst,
    by rw [hgen], Or.inl hctx, fun j hj => Or.inl (by rw [hjb] at hj; exact hj), hxNm,
    fun n d' hd => (env_get_rows hE'.table n d').mpr (hSubRows n d' ((env_get_rows hE.table n d').mp hd))⟩
  · rw [hctx] at hs ⊢
    rw [resolve_dead inp.env inp'.env inp.context text hlive]
    exact hknOK slot text hs
  · rw [hjb] at hj
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj
    have hRN : ∀ text n, text ∈ reservedTexts → synthetic.resolve inp'.env job.context text =
        Result.ok (some n) → arenaCell inp'.env.names n.val = some text := fun text n hrt hres => by
      rw [resolve_dead inp.env inp'.env job.context text h4] at hres
      exact hxNm n.val text (h8.reservedNamed text n hrt hres)
    refine ⟨h1, h2, hSubRows _ _ h3, h4, by rw [hgen]; exact h5, by rw [hctx]; exact h6,
      fun slot text hsm => ?_, { hE' with reservedNamed := hRN }⟩
    rw [resolve_dead inp.env inp'.env job.context text h4]
    exact h7 slot text hsm
  · rcases foldl_update_mem_or (fun q : env.Decl × U32 => q.1.name) (fun q => q.1) decls.val rows n d' hr with
      ⟨q, hq, -, rfl⟩ | ⟨hr0, -⟩
    · rcases hfl q hq with hu | hu
      · rw [hu] at hun; cases hun
      · rw [hu] at hpn; cases hpn
    · rcases hCov n d' hr0 hun hpn with hRes | ⟨j, hj, hjn⟩
      · exact Or.inl hRes
      · exact Or.inr ⟨j, by rw [hjb]; exact hj, hjn⟩

#print axioms coupled_mutual_block

/-- `commit_inner` cuts the node arena back to the checkpoint and closes the write log (`parse.rs:681-694`):
the coupling of the input after the record holds of the rewound input when the rows decode below the
checkpoint. The pooled stores keep their invariant from before the record. -/
theorem coupled_rewind {pre mid : parse.Input} {t : term.Terms} {T₀ T : M1Target} {hE₀ : EnvWF T.E}
    (hCpre : M1InputCoupled pre T₀) (hCmid : M1InputCoupled mid T)
    (hWA : WorldAgreesC (staticWorld mid.t mid.env mid.context mid.context.known) T.g T.K
      (T.toLogicalWorld mid hE₀))
    (hokT : StoreOK t.u.levels t.scope) (hinstT : InstOK t) (hu : t.u = mid.t.u)
    (hcells : ∀ k, arenaCell t.scope.nodes k = arenaCell pre.t.scope.nodes k)
    (hxN : ArenaExtends pre.t.scope.nodes mid.t.scope.nodes) (hxL : ArenaExtends pre.t.u.levels mid.t.u.levels)
    (hxNm : ArenaExtends pre.env.names mid.env.names)
    (hR : ∀ rows, EnvOK mid.t mid.env mid.context rows → RowsIn pre.t.scope.nodes rows)
    (hSub : ∀ n d, env.Environment.get pre.env n = Result.ok (.Ok d) →
      env.Environment.get mid.env n = Result.ok (.Ok d))
    (hst : mid.stores = pre.stores) (hGenLe : pre.generations.val ≤ mid.generations.val)
    (hCtxStep : mid.context = pre.context ∨ pre.generations.val < mid.context.generation.val)
    (hJobsStep : ∀ j ∈ mid.jobs.val, j ∈ pre.jobs.val ∨ j.context = mid.context)
    (hStoreAuth : ∀ s ∈ pre.stores.val, s.generation ≠ none →
      ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
      ∀ m, NativeMatch pre.t pre.env ctx m → NativeMatch mid.t mid.env ctx m) :
    M1InputCoupled { mid with t := t, env := { mid.env with written := none } } T ∧
      WorldAgreesC (staticWorld t { mid.env with written := none } mid.context mid.context.known) T.g T.K
        (T.toLogicalWorld { mid with t := t, env := { mid.env with written := none } } hE₀) := by
  obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
    htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hCmid
  obtain ⟨rows0, -, -, -, -, hE0, -, -, -, -, -, -, -, hStores0, -⟩ := hCpre
  have hcellsF : arenaCell t.scope.nodes = arenaCell pre.t.scope.nodes := funext hcells
  have hxT : ArenaExtends t.scope.nodes mid.t.scope.nodes := fun i x h => hxN i x (by rw [← hcells]; exact h)
  have hlwT : LevelArenaWF t.u.levels := by rw [hu]; exact hlw
  have hxLT : ArenaExtends t.u.levels mid.t.u.levels := by rw [hu]; exact ArenaExtends.refl _
  have hRt : RowsIn t.scope.nodes rows := (hR rows hE).congr hcellsF
  have hEe : ∀ {ctx : synthetic.Context}, EnvOK mid.t mid.env ctx rows →
      EnvOK t { mid.env with written := none } ctx rows := fun h =>
    (h.env_congr (ev' := { mid.env with written := none }) rfl rfl rfl rfl).shrink hxT hu hRt
  have hE' := hEe hE
  have hSubRows : ∀ n d, rows0 n = some d → rows n = some d := fun n d h =>
    (env_get_rows hE.table n d).mp (hSub n d ((env_get_rows hE0.table n d).mpr h))
  have hStoreAuth' : ∀ s ∈ pre.stores.val, s.generation ≠ none →
      ∀ ctx, ctx.live = false → s.generation = some ctx.generation → EnvOK pre.t pre.env ctx rows0 →
      ∀ m, NativeMatch pre.t pre.env ctx m → NativeMatch t { mid.env with written := none } ctx m := by
    intro s hs hg ctx hl hsg hcE m hm
    have h1 := hStoreAuth s hs hg ctx hl hsg m hm
    have hRN : ∀ text n, text ∈ reservedTexts →
        synthetic.resolve { mid.env with written := none } ctx text = Result.ok (some n) →
        arenaCell { mid.env with written := none }.names n.val = some text := fun text n hrt hres => by
      rw [resolve_dead pre.env _ ctx text hl] at hres
      exact hxNm n.val text (hcE.reservedNamed text n hrt hres)
    have hEc : EnvOK t { mid.env with written := none } ctx rows := { hE' with reservedNamed := hRN }
    have h2 := (authorizedEnvCongr mid.t mid.env { mid.env with written := none } ctx m rfl rfl rfl rfl rfl rfl).mpr h1
    exact (nativeAuthorizedFrame t mid.t _ ctx rows m hokT hlwT hEc hxT hxLT).mp h2
  have hStores' := storePool_extend_rows (inp := pre) (inp' := { mid with t := t, env := { mid.env with written := none } })
    hE' (fun i x h => by rw [hcells]; exact h) (by rw [hu]; exact hxL) hxNm hSubRows hst hGenLe hCtxStep hJobsStep
    hStoreAuth' hStores0
  have hdecl : (staticWorld t { mid.env with written := none } mid.context mid.context.known).decl =
      (staticWorld mid.t mid.env mid.context mid.context.known).decl := funext fun n => by
    rw [staticWorld_decl_eq_rows hE', staticWorld_decl_eq_rows hE]
  have hWA' := worldAgreesC_rewind hWA (arenaCell t.scope.nodes) (fun _ => rfl) (fun i x h => hxT i x h)
    (fun n d hd => by
      rw [staticWorld_decl_eq_rows hE] at hd
      cases hr : rows n with
      | none => rw [hr] at hd; cases hd
      | some dr =>
        rw [hr] at hd
        cases hd
        exact hRt n dr hr)
    hdecl (by unfold staticWorld; simp only [hu]) (by unfold staticWorld; dsimp only; rw [hu]) rfl rfl
    (fun n ⟨hop, hm⟩ => ⟨hop, (nativeAuthorizedFrame t mid.t mid.env mid.context rows n hokT hlwT
      (hE.shrink hxT hu hRt) hxT hxLT).mpr
        ((authorizedEnvCongr t mid.env { mid.env with written := none } mid.context n rfl rfl rfl rfl rfl rfl).mp hm)⟩)
  refine ⟨⟨rows, hokT, hlwT, hinstT, hnt.congr rfl rfl rfl rfl, hE', hlive, hgenLe,
    fun slot text hs => ?_, hvwCur, hvwLoc, htf, hNoPb, hStores', hChkInv, fun job hj => ?_, hJobsGenUniq, hCov⟩,
    by simpa only [M1Target.toLogicalWorld, hu] using hWA'⟩
  · rw [resolve_dead mid.env _ mid.context text hlive]
    exact hknOK slot text hs
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj
    refine ⟨h1, h2, h3, h4, h5, h6, fun slot text hsm => ?_, hEe h8⟩
    rw [resolve_dead mid.env _ job.context text h4]
    exact h7 slot text hsm

#print axioms coupled_rewind

theorem log_writes_env {e e' : env.Environment} (h : env.Environment.log_writes e = Result.ok e') :
    ∃ w, e' = { e with written := w } := by
  unfold env.Environment.log_writes at h
  obtain ⟨⟨o, o1⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  exact ⟨o1, (Result.ok_injective h).symm⟩

/-- The M1 coupling and world agreement read the environment only through its rows and name tables, so an
environment differing from the input's only in its write log keeps them. -/
theorem coupled_written {inp : parse.Input} {T : M1Target} {hE₀ : EnvWF T.E}
    (w : Option (alloc.vec.Vec U32)) (hC : M1InputCoupled inp T)
    (hWA : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.g T.K
      (T.toLogicalWorld inp hE₀)) :
    M1InputCoupled { inp with env := { inp.env with written := w } } T ∧
      WorldAgreesC (staticWorld inp.t { inp.env with written := w } inp.context inp.context.known) T.g T.K
        (T.toLogicalWorld { inp with env := { inp.env with written := w } } hE₀) := by
  have hW : ∀ ctx kn, staticWorld inp.t { inp.env with written := w } ctx kn = staticWorld inp.t inp.env ctx kn :=
    fun _ _ => staticWorld_env_congr authorizedEnvCongr rfl rfl rfl rfl rfl rfl
  obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
    htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC
  have hEw : ∀ {ctx : synthetic.Context}, EnvOK inp.t inp.env ctx rows →
      EnvOK inp.t { inp.env with written := w } ctx rows := fun h => h.env_congr rfl rfl rfl rfl
  refine ⟨⟨rows, hok, hlw, hinst, hnt.congr_get rfl rfl rfl (fun _ => rfl), hEw hE, hlive, hgenLe,
    fun slot text hs => ?_, hvwCur, hvwLoc, htf, hNoPb, fun s hs => ?_, hChkInv, fun job hj => ?_,
    hJobsGenUniq, hCov⟩, by rw [hW]; exact hWA⟩
  · rw [resolve_dead inp.env _ inp.context text hlive]
    exact hknOK slot text hs
  · rcases hStores s hs with hNone | ⟨ctx, G, hsgen, hclive, hcgen, hcctx, hcjb, hckn, hcE, hcinv, hcloc⟩
    · exact Or.inl hNone
    · refine Or.inr ⟨ctx, G, hsgen, hclive, hcgen, hcctx, hcjb, fun slot text hsm => ?_, hEw hcE,
        by rw [hW]; exact Layered.Check.StoreInv.env_congr hcinv rfl rfl, hcloc⟩
      rw [resolve_dead inp.env _ ctx text hclive]
      exact hckn slot text hsm
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj
    refine ⟨h1, h2, h3, h4, h5, h6, fun slot text hsm => ?_, hEw h8⟩
    rw [resolve_dead inp.env _ job.context text h4]
    exact h7 slot text hsm

#print axioms coupled_written

/-- An environment with the same declarations and names whose checking cache is cleared has the same rows. -/
theorem EnvOK.cache_none {t : term.Terms} {ev ev' : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (h : EnvOK t ev ctx rows) (hd : ev'.decls = ev.decls)
    (hc : ev'.checking_cache = none) (hn : ev'.names = ev.names) (hm : ev'.name_map = ev.name_map) :
    EnvOK t ev' ctx rows where
  table :=
    { map := fun n => by rw [hd]; exact h.table.map n
      names := h.table.names
      dense := fun c ds e => by rw [hc] at e; cases e
      metaAbsent := fun c ms e => by rw [hc] at e; cases e
      metaClass := fun c ms e => by rw [hc] at e; cases e
      metaNonrec := fun c ms e => by rw [hc] at e; cases e
      metaPresent := fun c ms e => by rw [hc] at e; cases e }
  tyClosed := h.tyClosed
  valueClosed := h.valueClosed
  rhsClosed := h.rhsClosed
  resLevel := h.resLevel
  ctorFields := h.ctorFields
  reservedSafe n d text hd' hc' ht := h.reservedSafe n d text hd' (by rw [← hn]; exact hc') ht
  reservedNamed text n ht hr := by
    rw [hn]
    exact h.reservedNamed text n ht (by rw [← resolve_name_map hm]; exact hr)
  rowsNamed n d hd' := by rw [hn]; exact h.rowsNamed n d hd'
  namesWF := by rw [hn]; exact h.namesWF
  quotKind := h.quotKind

theorem view_class_rows_congr {t t' : term.Terms} {ev ev' : env.Environment} {ctx ctx' : synthetic.Context}
    {rows : U32 → Option env.Decl} (hE : EnvOK t ev ctx rows) (hE' : EnvOK t' ev' ctx' rows) {vw : nbe.View}
    (hvw : vw.env = ev') (n : U32) : nbe.View.class vw n = nbe.View.class { vw with env := ev } n := by
  obtain ⟨c, hc⟩ := view_class_total hE' hvw n
  obtain ⟨c', hc'⟩ := view_class_total hE (vw := { vw with env := ev }) rfl n
  rw [hc, hc', view_class_rows_env hE'.table hvw hc, view_class_rows_env hE.table rfl hc']

theorem contains_decl_rows_congr {ev ev' : env.Environment} {rows : U32 → Option env.Decl} (hr : EnvRows ev rows)
    (hr' : EnvRows ev' rows) (n : U32) : ev'.contains_decl n = ev.contains_decl n := by
  obtain ⟨b, hb⟩ := contains_decl_total hr' n
  obtain ⟨b', hb'⟩ := contains_decl_total hr n
  rw [hb, hb']
  have h1 := contains_decl_rows hr' hb
  have h2 := contains_decl_rows hr hb'
  cases b <;> cases b' <;> simp_all

/-- A store's invariant reads the environment only through its rows. -/
theorem StoreInv.env_congr_rows {W : World} {G : Ghost} {s : nbe.Store} {t t' : term.Terms}
    {ev ev' : env.Environment} {ctx ctx' : synthetic.Context} {rows : U32 → Option env.Decl}
    (h : StoreInv W G s ev) (hE : EnvOK t ev ctx rows) (hE' : EnvOK t' ev' ctx' rows) : StoreInv W G s ev' :=
  h.transport h.clearable (fun _ _ h => h) rfl rfl (fun _ _ h => h) h.cache.scopes h.scopesValid h.scopesBound
    h.lastScopeValid (hheadsEnv := fun hh k v n ls hpack hhas => by
      obtain ⟨c, hslot, hcls, hcont⟩ := hh k v n ls hpack hhas
      refine ⟨c, hslot, fun vw hvw => ?_, by rw [contains_decl_rows_congr hE.table hE'.table]; exact hcont⟩
      rw [view_class_rows_congr hE hE' hvw]
      exact hcls _ rfl)

/-- The M1 coupling holds of an input whose environment keeps the declarations, the name tables and the rows,
whatever its checking cache. -/
theorem coupled_env_rows {inp : parse.Input} {T : M1Target} {hE₀ : EnvWF T.E} {ev' : env.Environment}
    (hC : M1InputCoupled inp T)
    (hWA : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.g T.K
      (T.toLogicalWorld inp hE₀))
    (hd : ev'.decls = inp.env.decls) (hc : ev'.checking_cache = inp.env.checking_cache ∨ ev'.checking_cache = none)
    (hn : ev'.names = inp.env.names) (hm : ev'.name_map = inp.env.name_map)
    (hk : ev'.name_keys = inp.env.name_keys) (hi : ev'.name_intern = inp.env.name_intern) :
    M1InputCoupled { inp with env := ev' } T ∧
      WorldAgreesC (staticWorld inp.t ev' inp.context inp.context.known) T.g T.K
        (T.toLogicalWorld { inp with env := ev' } hE₀) := by
  obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
    htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC
  have hEw : ∀ {ctx : synthetic.Context}, EnvOK inp.t inp.env ctx rows → EnvOK inp.t ev' ctx rows := fun h => by
    rcases hc with hc | hc
    · exact h.env_congr hd hc hn hm
    · exact h.cache_none hd hc hn hm
  have hW : ∀ {ctx : synthetic.Context} kn, ctx.live = false → EnvOK inp.t inp.env ctx rows →
      staticWorld inp.t ev' ctx kn = staticWorld inp.t inp.env ctx kn :=
    fun _ hl hE1 => staticWorld_congr_env_cells hl hE1 (hEw hE1) (fun _ => rfl) (fun _ => rfl)
      (fun _ => by rw [hn]) (fun _ => by rw [hk])
  refine ⟨⟨rows, hok, hlw, hinst, hnt.congr_get hn hm hk (fun _ => by unfold internGet; rw [hi]), hEw hE, hlive,
    hgenLe, fun slot text hs => ?_, hvwCur, hvwLoc, htf, hNoPb, fun s hs => ?_, hChkInv, fun job hj => ?_,
    hJobsGenUniq, hCov⟩, by rw [hW _ hlive hE]; exact hWA⟩
  · rw [resolve_dead inp.env _ inp.context text hlive]
    exact hknOK slot text hs
  · rcases hStores s hs with hNone | ⟨ctx, G, hsgen, hclive, hcgen, hcctx, hcjb, hckn, hcE, hcinv, hcloc⟩
    · exact Or.inl hNone
    · refine Or.inr ⟨ctx, G, hsgen, hclive, hcgen, hcctx, hcjb, fun slot text hsm => ?_, hEw hcE,
        by rw [hW _ hclive hcE]; exact Layered.Check.StoreInv.env_congr_rows hcinv hcE (hEw hcE), hcloc⟩
      rw [resolve_dead inp.env _ ctx text hclive]
      exact hckn slot text hsm
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj
    refine ⟨h1, h2, h3, h4, h5, h6, fun slot text hsm => ?_, hEw h8⟩
    rw [resolve_dead inp.env _ job.context text h4]
    exact h7 slot text hsm

#print axioms coupled_env_rows

end Layered.Check
