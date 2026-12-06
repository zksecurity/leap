import Layered.Check.NdjsonTrace
import Layered.Check.NdjsonExport

/-!
# An Export Inductive Record as a Line of a Read

A safe inductive record (`inductive.rs:474-482`), committed with its checkpoint, write log and rewind, keeps the
read invariant and moves the logical world by the block's entry, under the premises of the typed
`declareInductive` step and the binding obligations `ExportIndAdmit`. The binding table after the record does not
resolve the recursors the record omits.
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

theorem readStep_export (hNP : NestedPassFrame) (hRA : RecursorNamesAuthFrame) (hbv : BuiltinsValidateFrame)
    (hccr : ComputationRulesFrame) (hNR : AuthorizedNatReserved) (hArc : ArcGetMutLaw)
    {pre post inp inp' m1 : parse.Input} {e : env.Environment} {v w : json.Value} {T₀ : M1Target}
    {hE₀ : EnvWF T₀.E} {knLive0 knLive1 : nbe.Known}
    (hI : ReadInv pre T₀ hE₀)
    (hc : parse.Input.commit_inner pre (.Other v) = Result.ok (.Ok (), post))
    (hlog : env.Environment.log_writes pre.env = Result.ok e) (hinp : inp = { pre with env := e })
    (hrec : parse.Input.record inp v = Result.ok (.Ok (), inp'))
    (hadd : inductive.add inp w = Result.ok (.Ok (), m1))
    (hfp : parse.Input.finish_package m1 (.Ok ()) = Result.ok (.Ok (), inp'))
    (hKI : nbe.Known.new inp.env synthetic.Context.LIVE = Result.ok knLive0)
    (hKOut : nbe.Known.new m1.env synthetic.Context.LIVE = Result.ok knLive1)
      (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
        ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
        ∀ m, NativeMatch inp.t inp.env ctx m →
          NativeMatch inp'.t inp'.env ctx m)
      (gLive0 gLive1 g₁ : GenContextC) (KLive0 KLive1 K₁ : U32 → Prop)
      {ι : IndSig} (I : Inductive T₀.ζ ι)
      (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
      (B₁ B₂ : BindingTable (T₀.E.snoc (.inductive I)) T₀.pre.step)
      (hext : BindingTableExtends T₀.B B₁ (.step .refl))
      (hLiveBridge0 :
        (∀ n d, CFootprint (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0) gLive0 KLive0 n →
          (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d → d.Safe →
          ∃ occ, T₀.B.resolve n = some occ) ∧
        (∀ sp ∈ fixedSpellings,
          match gLive0.resolve sp with
          | none => T₀.B.support sp = none
          | some n =>
            match (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n with
            | some d =>
              if d.unsafe_ = false ∧ d.partial_ = false then
                ∃ occ, T₀.B.resolve n = some occ ∧ T₀.B.support sp = some occ
              else T₀.B.support sp = none
            | none => T₀.B.support sp = none) ∧
        GenKnownMatch (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0) gLive0 ∧
        ((∀ n d, gLive0.resolve `Nat = some n →
            (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d → d.Safe →
            T₀.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gLive0.resolve `Nat.zero = some n →
            (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d → d.Safe →
            T₀.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gLive0.resolve `Nat.succ = some n →
            (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d → d.Safe →
            T₀.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gLive0.resolve `Bool = some n →
            (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d → d.Safe →
            T₀.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d)) ∧
        (∀ cname op x y r occ rc,
          (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).ClassIs cname .Definition →
          (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).natOp cname = some op →
          (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).authorized cname →
          NativeResult (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0) op x y r →
          T₀.B.resolve cname = some occ → T₀.B.coord occ = some rc →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r))
      (hLiveBridge1 :
        (∀ n d, CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁ n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          ∃ occ, B₂.resolve n = some occ) ∧
        (∀ sp ∈ fixedSpellings,
          match g₁.resolve sp with
          | none => B₂.support sp = none
          | some n =>
            match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
            | some d =>
              if d.unsafe_ = false ∧ d.partial_ = false then
                ∃ occ, B₂.resolve n = some occ ∧ B₂.support sp = some occ
              else B₂.support sp = none
            | none => B₂.support sp = none) ∧
        GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ ∧
        ((∀ n d, g₁.resolve `Nat = some n →
            (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
            gLive1.resolve `Nat = some n ∧ (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).decl n = some d) ∧
         (∀ n d, g₁.resolve `Nat.zero = some n →
            (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
            gLive1.resolve `Nat.zero = some n ∧ (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).decl n = some d) ∧
         (∀ n d, g₁.resolve `Nat.succ = some n →
            (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
            gLive1.resolve `Nat.succ = some n ∧ (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).decl n = some d) ∧
         (∀ n d, g₁.resolve `Bool = some n →
            (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
            gLive1.resolve `Bool = some n ∧ (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).decl n = some d)) ∧
        (∀ cname op x y r occ rc,
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
          NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
          B₂.resolve cname = some occ → B₂.coord occ = some rc →
          (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).natOp cname = some op ∧
          (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).authorized cname ∧
          NativeResult (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1) op x y r))
    (hMono : ∀ n d, env.Environment.get inp.env n = Result.ok (.Ok d) →
      env.Environment.get inp'.env n = Result.ok (.Ok d))
    (hCovNew : ∀ n d, env.Environment.get inp'.env n = Result.ok (.Ok d) →
      (∀ d', env.Environment.get inp.env n ≠ Result.ok (.Ok d')) → d.unsafe_ = false → d.«partial» = false →
      ∃ occ, B₂.resolve n = some occ)
    (hAdmit : ∀ rows, EnvOK inp.t inp.env inp.context rows →
      ExportIndAdmit inp m1 rows knLive0 knLive1 gLive0 (T₀.toLogicalWorld inp hE₀) I gLive1 KLive1 B₁ B₂) :
    ∃ hE₁ : EnvWF (T₀.E.snoc (.inductive I)),
      ReadInv post ⟨g₁, K₁, _, T₀.E.snoc (.inductive I), T₀.pre.step, B₂, ps₁, hnodup₁, u₁, p₁⟩ hE₁ ∧
      Nonempty (Σ' st : DeclStreamStep (T₀.toCheckedWorld pre hE₀)
          (M1Target.toCheckedWorld ⟨g₁, K₁, _, T₀.E.snoc (.inductive I), T₀.pre.step, B₂, ps₁, hnodup₁, u₁, p₁⟩
            post hE₁),
        Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre) := by
  subst hinp
  obtain ⟨wl, rfl⟩ := log_writes_env hlog
  rcases commit_inner_frame hc with hct | ⟨v', self1, nodes, lv, e', self2, written, e1, t, hct, hck, hlw', hrec',
    htw, hrw, hkh, rfl⟩
  · unfold parse.Input.commit_term at hct; cases (Prod.mk.inj (Result.ok_injective hct)).1
  unfold parse.Input.commit_term at hct
  obtain ⟨hv, rfl⟩ := Prod.mk.inj (Result.ok_injective hct)
  cases hv
  rw [hlw'] at hlog
  cases Result.ok_injective hlog
  rw [hrec] at hrec'
  cases (Prod.mk.inj (Result.ok_injective hrec')).2
  obtain ⟨hC, hWA, hT, hdc, hdefer, hclq⟩ := hI
  obtain ⟨hCw, hWAw⟩ := coupled_written (hE₀ := hE₀) wl hC hWA
  have hCw0 := hCw
  obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
    htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hCw0
  have hEL := envOK_live_of_nameTablesOK hE hnt
  have hWALive0 : WorldAgreesC (staticWorld pre.t { pre.env with written := wl } synthetic.Context.LIVE knLive0)
      gLive0 KLive0 (T₀.toLogicalWorld { pre with env := { pre.env with written := wl } } hE₀) :=
    worldAgreesC_retarget hWAw (arenaCell pre.t.scope.nodes) (arenaCell pre.t.u.levels)
      T₀.ps T₀.hnodup T₀.unsafe_ T₀.partial_ (fun _ _ h => h) (fun _ _ h => h)
      (fun n _ _ hd _ => hd) (fun n occ hres => hWAw.resolveSafe n occ hres)
      hLiveBridge0.1 hLiveBridge0.2.1 hLiveBridge0.2.2.1
      (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
      hLiveBridge0.2.2.2.1 hLiveBridge0.2.2.2.2
  obtain ⟨⟨rowsOut, hEOutL⟩, hokO, hlwO, hinstO, hntO, -, hdcO, hmkO, hxNO, hxLO, hOuter, hclO, hxNmO, -, -, hOld, hE₁,
    hWALive1, st₀, hst₀⟩ :=
    inductive_add_export_step hNP hRA hbv hccr hNR hok hlw hinst hEL hKI
      (fun en _ henv _ _ => ⟨Ghost.init, by rw [← henv]; exact hChkInv _ _⟩) hnt hT
      (show NoLocalViews _ from hvwLoc).visible hdc hadd hKOut hWALive0 rfl rfl I gLive1 KLive1 ps₁ hnodup₁ u₁ p₁ B₁ B₂
      (hAdmit rows hE)
  obtain ⟨_, -, -, -, -, -, -, -, -, -, -, -, hstF⟩ := finish_package_ok hfp
  have hfr : inp' = { m1 with checks := inp'.checks, count := inp'.count } := by
    unfold parse.Input.finish_package at hfp
    obtain ⟨_, -, hfp⟩ := bind_eq_ok hfp
    obtain ⟨_, -, hfp⟩ := bind_eq_ok hfp
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hfp)
    rfl
  have hOm : InputOuterEq inp' { pre with env := { pre.env with written := wl } } := by
    rw [hfr]; exact hOuter
  have ht' : inp'.t = m1.t := by rw [hfr]
  have he' : inp'.env = m1.env := by rw [hfr]
  have hctx' : inp'.context = pre.context := hOm.2.2.2.2.2.2.2.1
  -- the world agreement at the record's output, in the dead context
  have hWALive1' : WorldAgreesC (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1) gLive1 KLive1
      (M1Target.toLogicalWorld ⟨g₁, K₁, _, T₀.E.snoc (.inductive I), T₀.pre.step, B₂, ps₁, hnodup₁, u₁, p₁⟩ inp' hE₁) := by
    dsimp only [M1Target.toLogicalWorld]
    rw [ht', he']
    exact hWALive1
  have hWAm : WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁
      (M1Target.toLogicalWorld ⟨g₁, K₁, _, T₀.E.snoc (.inductive I), T₀.pre.step, B₂, ps₁, hnodup₁, u₁, p₁⟩ inp' hE₁) :=
    worldAgreesC_retarget hWALive1' (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
      ps₁ hnodup₁ u₁ p₁ (fun _ _ h => h) (fun _ _ h => h)
      (fun _ _ _ hd _ => hd) (fun n occ hres => hWALive1'.resolveSafe n occ hres)
      hLiveBridge1.1 hLiveBridge1.2.1 hLiveBridge1.2.2.1
      (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
      hLiveBridge1.2.2.2.1 hLiveBridge1.2.2.2.2
  -- the coupling at the record's output
  have hxNm' : ArenaExtends pre.env.names inp'.env.names := by rw [he']; exact hxNmO
  have hxN' : ArenaExtends pre.t.scope.nodes inp'.t.scope.nodes := by rw [ht']; exact hxNO
  have hxL' : ArenaExtends pre.t.u.levels inp'.t.u.levels := by rw [ht']; exact hxLO
  have hEOutD : ∀ {ctx : synthetic.Context}, ctx.live = false → EnvOK pre.t pre.env ctx rows →
      EnvOK inp'.t inp'.env ctx rowsOut := fun {ctx} hl hc =>
    { (show EnvOK inp'.t inp'.env synthetic.Context.LIVE rowsOut by rw [ht', he']; exact hEOutL) with
      reservedNamed := fun text n hrt hres => by
        rw [resolve_dead pre.env _ ctx text hl] at hres
        exact hxNm' n.val text (hc.reservedNamed text n hrt hres) }
  have hE'ctx : EnvOK inp'.t inp'.env inp'.context rowsOut := by
    rw [hctx']; exact hEOutD hlive (hE.env_congr rfl rfl rfl rfl)
  have hSubRows : ∀ n d, rows n = some d → rowsOut n = some d := fun n d h =>
    (env_get_rows hE'ctx.table n d).mp (hMono n d ((env_get_rows hE.table n d).mpr h))
  have hStores' := storePool_extend_rows (inp := { pre with env := { pre.env with written := wl } }) hE'ctx
    hxN' hxL' hxNm' hSubRows hOm.2.2.2.1 (by rw [hOm.2.2.2.2.2.2.2.2.1]) (Or.inl hctx')
    (fun j hj => Or.inl (by rw [hOm.1] at hj; exact hj))
    (fun s hs hg ctx hl hsg _ => hStoreAuth s hs hg ctx hl hsg) hStores
  have hCm : M1InputCoupled inp' ⟨g₁, K₁, _, T₀.E.snoc (.inductive I), T₀.pre.step, B₂, ps₁, hnodup₁, u₁, p₁⟩ := by
    refine ⟨rowsOut, by rw [ht']; exact hokO, by rw [ht']; exact hlwO, by rw [ht']; exact hinstO,
      by rw [he']; exact hntO, hE'ctx, by rw [hctx']; exact hlive, by rw [hctx', hOm.2.2.2.2.2.2.2.2.1]; exact hgenLe,
      fun slot text hsm => ?_, by rw [hOm.2.2.2.2.1]; exact hvwCur, by rw [hOm.2.2.2.2.1]; exact hvwLoc,
      by rw [hOm.2.2.2.2.2.2.1]; exact htf, by rw [hOm.2.2.1]; exact hNoPb, hStores', hstF,
      fun job hj => ?_, by rw [hOm.1]; exact hJobsGenUniq, fun n d' hr hu hp => ?_⟩
    · rw [hctx'] at hsm ⊢
      rw [resolve_dead pre.env _ pre.context text hlive]
      exact hknOK slot text hsm
    · rw [hOm.1] at hj
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj
      refine ⟨h1, h2, hSubRows _ _ h3, h4, by rw [hOm.2.2.2.2.2.2.2.2.1]; exact h5, by rw [hctx']; exact h6,
        fun slot text hsm => ?_, hEOutD h4 (h8.env_congr rfl rfl rfl rfl)⟩
      rw [resolve_dead pre.env _ job.context text h4]
      exact h7 slot text hsm
    · cases h0r : rows n with
      | none =>
        refine Or.inl (hCovNew n d' ((env_get_rows hE'ctx.table n d').mpr hr) (fun d0 hg => ?_) hu hp)
        rw [(env_get_rows hE.table n d0).mp hg] at h0r; cases h0r
      | some dOld =>
        have hdEq : d' = dOld := Option.some.inj (hr.symm.trans (hSubRows n dOld h0r))
        subst hdEq
        rcases hCov n d' h0r hu hp with ⟨occ, hocc⟩ | ⟨j, hj, hjn⟩
        · exact Or.inl ⟨occ, hOld n occ d' ((env_get_rows hE.table n d').mpr h0r) (hext.resolve_mono n occ hocc)⟩
        · exact Or.inr ⟨j, by rw [hOm.1]; exact hj, hjn⟩
  -- the rewind
  have hdc2 : DepClosed inp' := by rw [hfr]; exact hdcO
  have hn := checkpoint_nodes hck
  have hmb2 : MarksBelow inp' (arenaLen pre.t.scope.nodes) := by
    rw [hfr]; exact hmkO (DepClosed.marksBelow hok.terms.nodesWF hdc)
  have hok2 : StoreOK inp'.t.u.levels inp'.t.scope := by rw [ht']; exact hokO
  obtain ⟨hokT, hinstT, hu, hcells, he1, hdc', -, -⟩ :=
    commit_rewind_ok (self1 := { pre with env := { pre.env with written := wl } }) hArc hok hok2 hxN' hn hdc2 hmb2
      htw hrw hkh
  subst he1
  have hrows2 : ∀ rows', EnvOK inp'.t inp'.env inp'.context rows' → RowsIn pre.t.scope.nodes rows' := by
    intro rows' hE' n d hd
    have hg : env.Environment.get m1.env n = Result.ok (.Ok d) := by
      rw [← he']; exact (env_get_rows hE'.table n d).mpr hd
    obtain ⟨h1, h2, h3⟩ := hclO n d hg
    exact ⟨h1.decodes, fun val hints hk => (h2 val hints hk).decodes,
      fun np ni nm nmin rules k ind hk r hr => (h3 np ni nm nmin rules k ind hk r hr).decodes⟩
  have hStoreAuth' : ∀ s ∈ pre.stores.val, s.generation ≠ none →
      ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
      ∀ m, NativeMatch pre.t pre.env ctx m → NativeMatch inp'.t inp'.env ctx m := fun s hs hg ctx hl hsg m hm =>
    hStoreAuth s hs hg ctx hl hsg m
      ((authorizedEnvCongr pre.t pre.env { pre.env with written := wl } ctx m rfl rfl rfl rfl rfl rfl).mpr hm)
  have hrw' := fun (hW : WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁
      (M1Target.toLogicalWorld ⟨g₁, K₁, _, T₀.E.snoc (.inductive I), T₀.pre.step, B₂, ps₁, hnodup₁, u₁, p₁⟩ inp' hE₁)) =>
    coupled_rewind (pre := pre) hC hCm hW hokT hinstT hu hcells hxN' hxL' hxNm' hrows2
      (fun n d h => hMono n d (by rw [env_get_congr rfl rfl rfl]; exact h)) hOm.2.2.2.1
      (by rw [hOm.2.2.2.2.2.2.2.2.1]) (Or.inl hctx') (fun j hj => Or.inl (by rw [hOm.1] at hj; exact hj))
      hStoreAuth'
  obtain ⟨hCp, hWAp⟩ := hrw' hWAm
  have hcellsF : arenaCell t.scope.nodes = arenaCell pre.t.scope.nodes := funext hcells
  have hTp : IngestTablesOK { inp' with t := t, env := { inp'.env with written := none } } := by
    unfold IngestTablesOK
    rw [hOm.maps.1, hOm.maps.2.1, hOm.maps.2.2.1]
    exact ⟨hT.1.mono fun _ h => nameOK_of_names_extend hnt (by rw [he']; exact hntO) hxNm' h,
      hT.2.1.mono fun _ ⟨u, hc⟩ => ⟨u, by rw [hu]; exact hxL' _ _ hc⟩,
      hT.2.2.mono fun _ ⟨raw, hraw, h0⟩ => ⟨raw, by rw [hcellsF]; exact hraw, h0⟩⟩
  refine ⟨hE₁, ⟨hCp, hWAp, hTp, hdc', hOm.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hdefer,
    hclq.of_cells hOm.2.2.2.2.2.2.2.2.2.2.2.2.1 hcellsF⟩,
    ⟨⟨⟨st₀.stepPre, st₀.preEq, fun h => (hrw' ?_).2⟩, hst₀⟩⟩⟩
  have hWw := (coupled_written (hE₀ := hE₀) wl hC h).2
  have h1 := st₀.preserves (worldAgreesC_retarget hWw (arenaCell pre.t.scope.nodes) (arenaCell pre.t.u.levels)
      T₀.ps T₀.hnodup T₀.unsafe_ T₀.partial_ (fun _ _ h => h) (fun _ _ h => h)
      (fun n _ _ hd _ => hd) (fun n occ hres => hWw.resolveSafe n occ hres)
      hLiveBridge0.1 hLiveBridge0.2.1 hLiveBridge0.2.2.1
      (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
      hLiveBridge0.2.2.2.1 hLiveBridge0.2.2.2.2)
  have h2 : WorldAgreesC (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1) gLive1 KLive1
      (M1Target.toLogicalWorld ⟨g₁, K₁, _, T₀.E.snoc (.inductive I), T₀.pre.step, B₂, ps₁, hnodup₁, u₁, p₁⟩ inp' hE₁) := by
    dsimp only [M1Target.toLogicalWorld]
    rw [ht', he']
    exact h1
  exact worldAgreesC_retarget h2 (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
    ps₁ hnodup₁ u₁ p₁ (fun _ _ h => h) (fun _ _ h => h)
    (fun _ _ _ hd _ => hd) (fun n occ hres => h2.resolveSafe n occ hres)
    hLiveBridge1.1 hLiveBridge1.2.1 hLiveBridge1.2.2.1
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
    hLiveBridge1.2.2.2.1 hLiveBridge1.2.2.2.2

#print axioms readStep_export

end Layered.Check
