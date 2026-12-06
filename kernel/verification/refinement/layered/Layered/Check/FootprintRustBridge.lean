import Layered.Check.FootprintConsistent
import Layered.Check.EntryPointsSoundness
import Layered.Check.BuiltinsValidateFrame

/-!
# Rust `parse.Input` → `RawOpTrace` Footprint Bridge (M4 Part II)

Connects the M4 Part II footprint structural-restriction and relative-consistency theorems
(`FootprintRestrict.lean`, `FootprintConsistent.lean`) directly to actual Rust `parse.Input`
execution (`parse.Input.new`, `parse.Input.str_name`, `parse.Input.num_name`,
`parse.Input.level`, `parse.Input.node`, `declaration.Input.declare`, `parse.Input.flush`):

1. **`check_declaration_derives_cert` & `flush_derives_certs`:** extract raw `Derives` checking
   certificates directly from `check.check_declaration` / `parse.Input.flush` via `check_typed_sound`
   — WITHOUT `ClassicalAxiomOK` or `hJobsKindOrName`, so arbitrary safe axioms (including `sorryAx`),
   opaques/theorems, and definitions are all certified directly from real Rust execution.
2. **`declDerivesCert_strengthen`:** strengthens a post-batch `Derives` certificate from
   `parse.Input.flush` (where `parse.Input.install` inserted the new declaration into `inp.env`
   before checking) down to the pre-declaration world `W₀` via `derives_strengthen_stage1`.
3. **`input_new_seed` & `input_new_restrictedSeed`:** construct `SeedData` and `RestrictedSeed`
   directly from `parse.Input.new threads = Result.ok inp` via `input_new_entry_sound`.
4. **`RustRawTrace` & `rust_input_footprint_sound_and_consistent`:** compile real Rust
   `parse.Input` operational traces directly into `RawOpTrace` and compose with Theorems II.A and
   II.B to prove footprint coverage, entry/body preservation, model existence, and consistency even
   when `sorryAx` or other dropped axioms/flagged declarations are declared and flushed in Rust
   outside `Keep`.
5. **`RustSorryAxDefWitness.rust_sorryAx_def_footprint_witness`:** concrete end-to-end Rust witness
   executing `parse.Input.new → str_name → level → node → declare (axiom sorryAx : ∀ P : Prop, P)
   → flush → declare (def myDef : Sort 1 := Sort 0) → flush`, dropping `sorryAx`, and deriving
   consistency + model existence for `myDef`'s restricted `Metalean` environment with clean axioms.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes UniverseArgs.toList)
open Metalean.Checker.Value (GenericProjOK HeadSpec quotHeadSpec KQuotKind punitSigs punitEnv punitEnv_wf)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Builtins

namespace Layered.Check

/-! ### 1. Direct `Derives` Certificates from Rust `check_declaration` and `parse.Input.flush` -/

/-- Raw `Derives` checking certificate extracted from `check.check_typed` / `check.check_declaration`
WITHOUT `ClassicalAxiomOK` (so arbitrary safe axioms including `sorryAx` are covered). -/
def DeclDerivesCert (W : World) (d : env.Decl) (value : Option U32) (thm : Bool) : Prop :=
  ∃ (Δ : Ctx) (τ : CVal) (u : Lvl),
    NoLocals Δ ∧
    Δ.unsafe_ = false ∧
    Δ.params = d.params.val ∧
    Derives W Δ (.infer .full CEnv.empty d.ty τ) ∧
    Derives W Δ (.whnf τ (.sort u)) ∧
    (thm = true → u = Lvl.zero) ∧
    (∀ v, value = some v → Derives W Δ (.checkValue true CEnv.empty v d.ty))

private theorem invWithDepthAndBudget_bridge {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    (hinv : Inv W G Δ en) (dl : U32) (b : limits.Budget) :
    Inv W G Δ { { en with depth_limit := dl } with budget := b } := by
  have hx : StoreExtends (EngineRd en)
      (EngineRd { { en with depth_limit := dl } with budget := b }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := hinv.clearable
      localEvalClearable := hinv.localEvalClearable
      cache := hinv.cache
      valsRead := hinv.valsRead
      envsRead := hinv.envsRead
      envOrigin := hinv.envOrigin
      valsClass := hinv.valsClass
      closureOrigin := hinv.closureOrigin
      neuOrigin := hinv.neuOrigin
      localHead := hinv.localHead
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := hinv.localEval
      trialEvals := hinv.trialEvals
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }

private theorem vec_clone_u32_val_bridge {v v' : alloc.vec.Vec U32}
    (h : alloc.vec.CloneVec.clone core.clone.CloneU32 v = Result.ok v') : v'.val = v.val := by
  unfold alloc.vec.CloneVec.clone at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hsp := Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
  rw [hs, WP.spec_ok] at hsp
  exact (congrArg Slice.val hsp).symm

/-- Direct `Derives`-level soundness of `check.check_declaration`: mirrors
`check_declaration_engineWorld_metalean_sound_post` but calls `check_typed_sound` directly,
requiring NO `GenKnownMatch` and NO `ClassicalAxiomOK` (covering `sorryAx` and arbitrary safe
axioms, opaques, theorems, and definitions). -/
theorem check_declaration_derives_cert {G : Ghost}
    {t t' : term.Terms} {env1 : env.Environment} {context : synthetic.Context}
    {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {store store' : nbe.Store} {d : env.Decl} {value : Option U32} {thm : Bool}
    {lim : limits.Limits}
    (hkn : nbe.Known.new env1 context = Result.ok kn)
    (hok : StoreOK t.u.levels t.scope)
    (hlw : LevelArenaWF t.u.levels)
    (hE : EnvOK t env1 context rows)
    (hdead : context.live = false → KnownOK env1 context context.known)
    (hNat : ∀ (n : U32), (staticWorld t env1 context kn).authorized n →
      (∀ z, (staticWorld t env1 context kn).known.nat_zero = some z →
        (staticWorld t env1 context kn).ReservedSafe (staticWorld t env1 context kn).known.nat_zero z) ∧
      (∀ s, (staticWorld t env1 context kn).known.nat_succ = some s →
        (staticWorld t env1 context kn).ReservedSafe (staticWorld t env1 context kn).known.nat_succ s))
    (hstore : StoreInv (staticWorld t env1 context kn) G store env1)
    (hfresh : ∀ lid, G.locals store.context.val lid = none)
    (huns : d.unsafe_ = false)
    (h : check.check_declaration t env1 context store d value thm lim = Result.ok (t', store', .Ok ())) :
    let W := staticWorld t env1 context kn
    ∃ G', StoreInv W G' store' env1 ∧
      (∀ lid, G'.locals store'.context.val lid = none) ∧
      t' = t ∧ store'.context = store.context ∧
      store'.generation = store.generation ∧
      DeclDerivesCert W d value thm := by
  unfold check.check_declaration at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨frozen, hfrozen, h⟩ := bind_eq_ok h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨en, hnew, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨en1, hlim, h⟩ := bind_eq_ok h
  unfold nbe.Engine.limit_recursion at hlim
  obtain ⟨dl, hdl, hlim⟩ := bind_eq_ok hlim
  cases Result.ok_injective hlim
  obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, en2⟩, hct, h⟩ := bind_eq_ok h
  obtain ⟨r1, hfin, h⟩ := bind_eq_ok h
  obtain ⟨⟨t1, s1⟩, hparts, h⟩ := bind_eq_ok h
  unfold nbe.Engine.into_parts at hparts
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hparts)
  obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl, rfl⟩ : en2.t = t' ∧ en2.s = store' ∧ r2 = .Ok () := by
    cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
  have hr1 : r1 = .Ok () := by
    cases r1 with
    | Ok _ => rfl
    | Err _ =>
      obtain ⟨_, _, hr2⟩ := bind_eq_ok hr2
      obtain ⟨_, _, hr2⟩ := bind_eq_ok hr2
      cases Result.ok_injective hr2
  subst hr1
  have hr : r = .Ok () := by
    unfold limits.Budget.finish at hfin
    split at hfin
    · exact Result.ok_injective hfin
    · obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
      cases Result.ok_injective hfin
  subst hr
  obtain ⟨ht, henv, hctx, hkn', hnodes, hmeta, henLoc⟩ :=
    engine_new_frozen_fields hfrozen hb1 hb2 hnew
  have hknEq : en.known = kn := Result.ok_injective (hkn'.symm.trans hkn)
  have hWeq : engineWorld en = staticWorld t env1 context kn :=
    engineWorld_eq_staticWorld ht henv hctx hknEq
  have hwm : WorldMatches (staticWorld t env1 context kn) en := by
    have hnb : NodeOverlayOK en := nodeOverlayOK_of_base (ht ▸ hok.terms.nodesWF) (ht ▸ hnodes)
    have hmb : MetaOverlayOK en := metaOverlayOK_of_base (ht ▸ hok.terms.metasWF) (ht ▸ hmeta)
    have hK : KnownOK en.env en.context en.known := by
      rw [henv, hctx]
      exact knownOK_of_context hdead hkn'
    rw [← hWeq]
    exact engineWorld_matches (ht ▸ hok) (ht ▸ hlw) hnb hmb
      (ht ▸ henv ▸ hctx ▸ hE) hK (hWeq ▸ hNat)
  obtain ⟨G1, hinv, _, _, hctxEq, _⟩ := engine_new_of_store_inv hstore hfresh hnew hwm
  have hinv1 := invWithDepthAndBudget_bridge hinv dl b3
  have hvEq : v.val = d.params.val := vec_clone_u32_val_bridge hv
  obtain ⟨G', hp, hcert⟩ := check_typed_sound (staticWorld t env1 context kn) hinv1 hct
  have hstore' : StoreInv (staticWorld t env1 context kn) G' en2.s env1 := by
    have hs := hp.inv.toStoreInv
    have henv2 : en2.env = env1 := hp.sameEnv.trans henv
    rwa [henv2] at hs
  have hctx' : en2.s.context = store.context := hp.sameContext.trans hctxEq
  have hgen0 : en.s.generation = store.generation := engine_new_same_generation hnew
  have hgen' : en2.s.generation = store.generation := hp.sameGeneration.trans hgen0
  have hloc' : en2.locals.val = [] := by rw [hp.sameLocalsVec]; exact henLoc
  have hfresh' : ∀ lid, G'.locals en2.s.context.val lid = none := by
    intro lid
    cases hgl : G'.locals en2.s.context.val lid with
    | none => rfl
    | some l =>
      obtain ⟨_, hget, _⟩ := hp.inv.extra.openLocals lid l (by dsimp only; rw [hctxEq, ← hctx']; exact hgl)
      rw [hloc'] at hget
      cases hget
  -- Instantiate `DeclCertificate` at the empty-locals context `Δ'` via `noLocals_scopeFrame_of_empty_locals`.
  obtain ⟨Δ', hnl, hSf⟩ := noLocals_scopeFrame_of_empty_locals hp.inv hloc'
  obtain ⟨τ, u, htyD, hthm, hvalD⟩ := hcert
  obtain ⟨hInf, hWhnf⟩ := htyD Δ' hSf
  refine ⟨G', hstore', hfresh', hp.sameT.trans ht, hctx', hgen',
    Δ', τ, u, hnl, by rw [hSf.2.2.2.2.1]; exact huns, by rw [hSf.2.2.1]; exact hvEq,
    hInf, hWhnf, hthm, fun val hvEq' => ?_⟩
  exact hvalD val hvEq' Δ' hSf

private theorem envOK_of_cells_eq_bridge {t t' : term.Terms} {ev ev' : env.Environment}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows)
    (hD : ev'.decls = ev.decls) (hNM : ev'.name_map = ev.name_map)
    (hCC : ev'.checking_cache = ev.checking_cache)
    (hNWF : InMemoryArenaWF ev'.names) (hLenN : arenaLen ev'.names = arenaLen ev.names)
    (hCellsN : ∀ k, arenaCell ev'.names k = arenaCell ev.names k)
    (hNodes : ∀ k, arenaCell t'.scope.nodes k = arenaCell t.scope.nodes k)
    (hLenL : arenaLen t'.u.levels = arenaLen t.u.levels) :
    EnvOK t' ev' ctx rows := by
  have hfnN : arenaCell t'.scope.nodes = arenaCell t.scope.nodes := funext hNodes
  have hResEq : ∀ text, synthetic.resolve ev' ctx text = synthetic.resolve ev ctx text := by
    intro text
    unfold synthetic.resolve env.Environment.impl.name_map
    rw [hNM]
  refine
    { table :=
        { map := fun n => by unfold Leap.EndStatement.lookupDeclInMap; rw [hD]; exact hE.table.map n
          names := hE.table.names
          dense := fun c ds hc => hE.table.dense c ds (hCC ▸ hc)
          metaAbsent := fun c ms hc => hE.table.metaAbsent c ms (hCC ▸ hc)
          metaClass := fun c ms hc => hE.table.metaClass c ms (hCC ▸ hc)
          metaNonrec := fun c ms hc => hE.table.metaNonrec c ms (hCC ▸ hc)
          metaPresent := fun c ms hc => hE.table.metaPresent c ms (hCC ▸ hc) }
      tyClosed := fun n d hd => by
        obtain ⟨raw, hr, hb⟩ := hE.tyClosed n d hd
        exact ⟨raw, by rw [hfnN]; exact hr, hb⟩
      valueClosed := fun n d val hints hd hk => by
        obtain ⟨raw, hr, hb⟩ := hE.valueClosed n d val hints hd hk
        exact ⟨raw, by rw [hfnN]; exact hr, hb⟩
      rhsClosed := fun n d np ni nm nmin rules k ind r hd hk hr' => by
        obtain ⟨raw, hr, hb⟩ := hE.rhsClosed n d np ni nm nmin rules k ind r hd hk hr'
        exact ⟨raw, by rw [hfnN]; exact hr, hb⟩
      resLevel := fun n d np ni ctors rec refl nst all res idx hd hk => by
        rw [hLenL]; exact hE.resLevel n d np ni ctors rec refl nst all res idx hd hk
      ctorFields := hE.ctorFields
      reservedSafe := fun n d text hd hc ht => hE.reservedSafe n d text hd (by rw [← hCellsN]; exact hc) ht
      reservedNamed := fun text n ht hr => by
        rw [hCellsN]; exact hE.reservedNamed text n ht ((hResEq text).symm.trans hr)
      rowsNamed := fun n d hd => by rw [hLenN]; exact hE.rowsNamed n d hd
      namesWF := hNWF
      quotKind := hE.quotKind }

private theorem natOp_eq_of_names_cells {ev0 ev1 : env.Environment}
    (hwf0 : InMemoryArenaWF ev0.names) (hwf1 : InMemoryArenaWF ev1.names)
    (hcnE : ∀ k, arenaCell ev1.names k = arenaCell ev0.names k)
    (t0 t1 : term.Terms) (ctx0 ctx1 : synthetic.Context) (kn0 kn1 : nbe.Known) :
    (staticWorld t1 ev1 ctx1 kn1).natOp = (staticWorld t0 ev0 ctx0 kn0).natOp := by
  have hIdxN : ∀ i : Usize,
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev1.names i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev0.names i := by
    intro i
    unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
    have h1 : verified_arena.Arena.try_get ev1.names i = Result.ok (arenaCell ev1.names i.val) := by
      rw [arena_try_get_eq_append i hwf1, arenaCell_eq_append hwf1]
    have h2 : verified_arena.Arena.try_get ev0.names i = Result.ok (arenaCell ev0.names i.val) := by
      rw [arena_try_get_eq_append i hwf0, arenaCell_eq_append hwf0]
    unfold verified_arena.Arena.try_get at h1 h2
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h1 h2 ⊢
    rw [h1, h2, hcnE]
  funext n
  unfold staticWorld; dsimp only
  have hNatEq :
      (∃ op s,
        (do
          let a ← env.Environment.impl.names ev1
          let i ← lift (UScalar.cast .Usize n)
          let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
          Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧
        nbe.nat_op s = Result.ok (some op)) ↔
      (∃ op s,
        (do
          let a ← env.Environment.impl.names ev0
          let i ← lift (UScalar.cast .Usize n)
          let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
          Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧
        nbe.nat_op s = Result.ok (some op)) := by
    constructor <;> rintro ⟨op, s, hs, hnat⟩ <;> refine ⟨op, s, ?_, hnat⟩ <;>
      (obtain ⟨a, ha, hs⟩ := bind_eq_ok hs; cases Result.ok_injective ha
       obtain ⟨i, hi, hs⟩ := bind_eq_ok hs; cases Result.ok_injective hi
       obtain ⟨a1, ha1, hs⟩ := bind_eq_ok hs)
    · rw [hIdxN] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs
    · rw [← hIdxN] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs
  split
  · rename_i h1
    split
    · rename_i h2
      obtain ⟨s1, hs1, hn1⟩ := h1.choose_spec
      obtain ⟨s2, hs2, hn2⟩ := h2.choose_spec
      obtain ⟨_, ha, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective ha
      obtain ⟨_, hi, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective hi
      obtain ⟨_, ha1, hs1⟩ := bind_eq_ok hs1
      obtain ⟨_, ha', hs2⟩ := bind_eq_ok hs2; cases Result.ok_injective ha'
      obtain ⟨_, hi', hs2⟩ := bind_eq_ok hs2; cases Result.ok_injective hi'
      obtain ⟨_, ha1', hs2⟩ := bind_eq_ok hs2
      rw [hIdxN] at ha1; rw [ha1] at ha1'; cases Result.ok_injective ha1'
      rw [hs1] at hs2; cases Result.ok_injective hs2
      rw [hn1] at hn2; rw [Option.some.inj (Result.ok_injective hn2)]
    · rename_i h2; exact (h2 (hNatEq.mp h1)).elim
  · rename_i h1
    split
    · rename_i h2; exact (h1 (hNatEq.mpr h2)).elim
    · rfl

private theorem staticWorld_congr_env_cells_bridge {t0 t1 : term.Terms}
    {ev0 ev1 : env.Environment} {ctx : synthetic.Context} {kn : nbe.Known}
    {rows : U32 → Option env.Decl}
    (hlive : ctx.live = false)
    (hE0 : EnvOK t0 ev0 ctx rows) (hE1 : EnvOK t1 ev1 ctx rows)
    (hcn : ∀ k, arenaCell t1.scope.nodes k = arenaCell t0.scope.nodes k)
    (hcl : ∀ k, arenaCell t1.u.levels k = arenaCell t0.u.levels k)
    (hcnE : ∀ k, arenaCell ev1.names k = arenaCell ev0.names k)
    (hckE : ∀ k, arenaCell ev1.name_keys k = arenaCell ev0.name_keys k) :
    staticWorld t1 ev1 ctx kn = staticWorld t0 ev0 ctx kn := by
  have hfnL : arenaCell t1.u.levels = arenaCell t0.u.levels := funext hcl
  have hIdxN : ∀ i : Usize,
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev1.names i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev0.names i := by
    intro i
    unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
    have h1 : verified_arena.Arena.try_get ev1.names i = Result.ok (arenaCell ev1.names i.val) := by
      rw [arena_try_get_eq_append i hE1.namesWF, arenaCell_eq_append hE1.namesWF]
    have h2 : verified_arena.Arena.try_get ev0.names i = Result.ok (arenaCell ev0.names i.val) := by
      rw [arena_try_get_eq_append i hE0.namesWF, arenaCell_eq_append hE0.namesWF]
    unfold verified_arena.Arena.try_get at h1 h2
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h1 h2 ⊢
    rw [h1, h2, hcnE]
  have hGetEq : ∀ n d,
      (do
        let r ← env.Environment.get ev1 n
        match r with
        | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
        | core.result.Result.Err e => do
          let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
          Result.ok (core.result.Result.Err (T := env.Decl) e1)) = Result.ok (.Ok d) ↔
      (do
        let r ← env.Environment.get ev0 n
        match r with
        | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
        | core.result.Result.Err e => do
          let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
          Result.ok (core.result.Result.Err (T := env.Decl) e1)) = Result.ok (.Ok d) := by
    intro n d
    have hSide : ∀ (ev : env.Environment), EnvRows ev rows →
        ((do
          let r ← env.Environment.get ev n
          match r with
          | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
          | core.result.Result.Err e => do
            let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
            Result.ok (core.result.Result.Err (T := env.Decl) e1)) = Result.ok (.Ok d) ↔
         rows n = some d) := by
      intro ev hr
      constructor
      · intro h
        obtain ⟨r, hget, h⟩ := bind_eq_ok h
        cases r with
        | Ok v =>
          have hv := core.result.Result.Ok.inj (Result.ok_injective h)
          subst hv; exact (env_get_rows hr n v).mp hget
        | Err _ =>
          obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h
      · intro hrn
        have hget := (env_get_rows hr n d).mpr hrn
        rw [hget, bind_ok]
    exact (hSide ev1 hE1.table).trans (hSide ev0 hE0.table).symm
  unfold staticWorld
  congr 1
  · funext e; exact hcn e.val
  · funext l; exact hcl l.val
  · funext l; rw [hfnL]
  · funext n
    split
    · rename_i h1
      split
      · rename_i h0
        have heq0 := (hGetEq n h1.choose).mp h1.choose_spec
        have hch : h1.choose = h0.choose := by
          have h1r := (env_get_rows hE0.table n h1.choose).mp (by
            obtain ⟨r, hg, he⟩ := bind_eq_ok heq0
            cases r with
            | Ok v => rw [← core.result.Result.Ok.inj (Result.ok_injective he)]; exact hg
            | Err _ => obtain ⟨_, _, he⟩ := bind_eq_ok he; cases Result.ok_injective he)
          have h0r := (env_get_rows hE0.table n h0.choose).mp (by
            obtain ⟨r, hg, he⟩ := bind_eq_ok h0.choose_spec
            cases r with
            | Ok v => rw [← core.result.Result.Ok.inj (Result.ok_injective he)]; exact hg
            | Err _ => obtain ⟨_, _, he⟩ := bind_eq_ok he; cases Result.ok_injective he)
          rw [h1r] at h0r; exact Option.some.inj h0r
        rw [hch]
      · rename_i h0; exact (h0 ⟨h1.choose, (hGetEq n h1.choose).mp h1.choose_spec⟩).elim
    · rename_i h1
      split
      · rename_i h0; exact (h1 ⟨h0.choose, (hGetEq n h0.choose).mpr h0.choose_spec⟩).elim
      · rfl
  · funext n
    have hCond :
        (∃ op s, (do
          let a ← env.Environment.impl.names ev1
          let i ← lift (UScalar.cast .Usize n)
          let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
          Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧ nbe.nat_op s = Result.ok (some op)) ↔
        (∃ op s, (do
          let a ← env.Environment.impl.names ev0
          let i ← lift (UScalar.cast .Usize n)
          let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
          Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧ nbe.nat_op s = Result.ok (some op)) := by
      constructor <;> rintro ⟨op, s, hs, hnat⟩ <;> refine ⟨op, s, ?_, hnat⟩ <;>
        (obtain ⟨a, ha, hs⟩ := bind_eq_ok hs; cases Result.ok_injective ha;
         obtain ⟨i, hi, hs⟩ := bind_eq_ok hs; cases Result.ok_injective hi;
         obtain ⟨a1, ha1, hs⟩ := bind_eq_ok hs)
      · rw [hIdxN] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs
      · rw [← hIdxN] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs
    split
    · rename_i h1
      split
      · rename_i h0
        obtain ⟨s1, hs1, hnat1⟩ := h1.choose_spec
        obtain ⟨s0, hs0, hnat0⟩ := h0.choose_spec
        obtain ⟨a, ha, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective ha
        obtain ⟨i, hi, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective hi
        obtain ⟨a1, ha1, hs1⟩ := bind_eq_ok hs1
        obtain ⟨a', ha', hs0⟩ := bind_eq_ok hs0; cases Result.ok_injective ha'
        obtain ⟨i', hi', hs0⟩ := bind_eq_ok hs0; cases Result.ok_injective hi'
        obtain ⟨a1', ha1', hs0⟩ := bind_eq_ok hs0
        rw [hIdxN] at ha1; rw [ha1] at ha1'; cases Result.ok_injective ha1'
        rw [hs1] at hs0; cases Result.ok_injective hs0
        rw [hnat1] at hnat0; rw [Option.some.inj (Result.ok_injective hnat0)]
      · rename_i h0; exact (h0 (hCond.mp h1)).elim
    · rename_i h1
      split
      · rename_i h0; exact (h1 (hCond.mpr h0)).elim
      · rfl
  · funext n
    rw [nativeAuthorizedEnvFrame t0 t1 ev0 ev1 ctx rows n hlive hE0 hE1 hcn hcl hcnE hckE]
    apply propext
    constructor <;> rintro ⟨⟨op, s, hs, hnat⟩, hauth⟩ <;> refine ⟨⟨op, s, ?_, hnat⟩, hauth⟩ <;>
      (obtain ⟨a, ha, hs⟩ := bind_eq_ok hs; cases Result.ok_injective ha;
       obtain ⟨i, hi, hs⟩ := bind_eq_ok hs; cases Result.ok_injective hi;
       obtain ⟨a1, ha1, hs⟩ := bind_eq_ok hs)
    · rw [hIdxN] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs
    · rw [← hIdxN] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs

private theorem storeInv_of_rows_extend_bridge {W : World} {G : Ghost} {s : nbe.Store}
    {t t' : term.Terms} {ev ev' : env.Environment} {ctx ctx' : synthetic.Context}
    {rows rows' : U32 → Option env.Decl}
    (h : StoreInv W G s ev) (hE : EnvOK t ev ctx rows) (hE' : EnvOK t' ev' ctx' rows')
    (hSub : ∀ n d, rows n = some d → rows' n = some d) :
    StoreInv W G s ev' := by
  refine h.transport h.clearable (fun _ _ h0 => h0) rfl rfl (fun _ _ h0 => h0)
    h.cache.scopes h.scopesValid h.scopesBound h.lastScopeValid (hheadsEnv := fun hh => ?_)
  intro k v n ls hpack hhas
  obtain ⟨c, hslot, hcls, hcont⟩ := hh k v n ls hpack hhas
  have ⟨d, hd⟩ : ∃ d, rows n = some d := by
    have h1 := (contains_decl_rows hE.table hcont).mp rfl
    cases hr : rows n with
    | none => simp [hr] at h1
    | some d => exact ⟨d, rfl⟩
  have hd' : rows' n = some d := hSub n d hd
  refine ⟨c, hslot, ?_, ?_⟩
  · intro vw hvw
    have hcl0 := hcls { vw with env := ev } rfl
    have hcl1 := view_class_rows_env hE.table (vw := { vw with env := ev }) rfl hcl0
    obtain ⟨c', hc'⟩ := view_class_total hE' hvw n
    have hc'Eq := view_class_rows_env hE'.table hvw hc'
    rw [hd] at hcl1; rw [hd'] at hc'Eq; rw [← hcl1] at hc'Eq
    rwa [hc'Eq] at hc'
  · obtain ⟨b, hb⟩ := contains_decl_total hE'.table n
    have h2 := (contains_decl_rows hE'.table hb).mpr (by simp [hd'])
    rwa [h2] at hb

/-- A job whose `builtins.validate` leaves the worker's `Terms` unchanged
(`builtins_validate_nonreserved_eq`). -/
def NonReservedJob (ev : env.Environment) (job : parse.Job) : Prop :=
  (∃ v h, job.decl.kind = .Definition v h) ∨ job.decl.kind = .Opaque ∨
  (job.decl.kind = .Axiom ∧ ∀ s, arenaCell ev.names job.decl.name.val = some s →
    s ≠ toStr "propext" ∧ s ≠ toStr "Classical.choice" ∧
    s ≠ toStr "Quot.sound" ∧ s ≠ toStr "Lean.trustCompiler")

private theorem check_one_ok_branches {t t' : term.Terms} {env1 : env.Environment}
    {store store' : nbe.Store} {job : parse.Job} {base : Usize × Usize}
    {budget budget' : parse.CheckingBudget}
    (h : parse.check_one t env1 store job base budget = Result.ok ((t', store', .Ok ()), budget')) :
    ∃ storeMid tVal tChk stChk,
      nbe.Store.for_context store job.context.generation = Result.ok storeMid ∧
      builtins.validate t env1 job.context job.decl = Result.ok (.Ok (), tVal) ∧
      check.check_declaration tVal env1 job.context storeMid job.decl job.value job.«theorem»
        job.limits = Result.ok (tChk, stChk, .Ok ()) ∧
      ((t' = tChk ∧ store' = stChk) ∨
       (nbe.Store.release_values stChk = Result.ok store' ∧ term.Terms.rewind tChk base = Result.ok t') ∨
       (nbe.Store.clear stChk = Result.ok store' ∧ term.Terms.rewind tChk base = Result.ok t')) := by
  unfold parse.check_one at h
  obtain ⟨⟨t1, st1, r⟩, hjob, h⟩ := bind_eq_ok h
  obtain ⟨sz, _, h⟩ := bind_eq_ok h
  obtain ⟨lim, _, h⟩ := bind_eq_ok h
  cases r with
  | Err _ =>
    iterate 7 obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  | Ok u =>
    cases u
    dsimp only at h
    obtain ⟨storeMid, tVal, hfc, hval, hcd⟩ := check_job_ok hjob
    refine ⟨storeMid, tVal, t1, st1, hfc, hval, hcd, ?_⟩
    split at h
    · split at h
      · obtain ⟨st2, hrel, h⟩ := bind_eq_ok h
        obtain ⟨t2, hrew, h⟩ := bind_eq_ok h
        have hinj := Result.ok_injective h
        simp only [Prod.mk.injEq] at hinj
        obtain ⟨⟨rfl, rfl, _⟩, _⟩ := hinj
        exact .inr (.inl ⟨hrel, hrew⟩)
      · obtain ⟨st2, hcl, h⟩ := bind_eq_ok h
        obtain ⟨t2, hrew, h⟩ := bind_eq_ok h
        have hinj := Result.ok_injective h
        simp only [Prod.mk.injEq] at hinj
        obtain ⟨⟨rfl, rfl, _⟩, _⟩ := hinj
        exact .inr (.inr ⟨hcl, hrew⟩)
    · have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨⟨rfl, rfl, _⟩, _⟩ := hinj
      exact .inl ⟨rfl, rfl⟩

private theorem arena_tail_nil_of_same_base_cells_bridge {α : Type} {a b : verified_arena.Arena α}
    (hwa : InMemoryArenaWF a) (hwb : InMemoryArenaWF b)
    (hbase : a.base = b.base) (hbt : b.tail.val = [])
    (hcells : ∀ k, arenaCell a k = arenaCell b k) :
    a.tail.val = [] := by
  cases ht : a.tail.val with
  | nil => rfl
  | cons x xs =>
    exfalso
    let k := (alloc.sync.Arc.deref b.base).values.val.length
    have ha : arenaCell a k = some x := by
      rw [arenaCell_eq_append hwa, hbase, ht]
      simp only [k, alloc.sync.Arc.deref, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
    have hb : arenaCell b k = none := by
      rw [arenaCell_eq_append hwb, hbt, List.append_nil]
      exact List.getElem?_eq_none (Nat.le_refl _)
    rw [hcells k, hb] at ha
    cases ha

private theorem worker_entry_inv_bridge {T0 : Type} (RangesInst : parse.Ranges T0)
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    {terms : term.Terms} {env1 : env.Environment} {store store' : nbe.Store}
    {jobs : Slice parse.Job} {order : Slice Usize} {ranges : T0} {store_budget : Usize}
    {lr pan okFlag : Bool} {covered : alloc.vec.Vec (Usize × Usize)}
    (I : term.Terms → nbe.Store → Prop)
    (hI : I terms store)
    (hStep : ∀ (base : Usize × Usize), term.Terms.checkpoint terms = Result.ok base →
      ∀ (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (job : parse.Job)
        (bud0 bud1 : parse.CheckingBudget),
        I t0 st0 → job ∈ jobs.val →
        parse.check_one t0 env1 st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) →
        I t1 st1)
    (h : parse.worker_entry RangesInst terms env1 store jobs order ranges store_budget =
      Result.ok ((.Ok (), store', lr, pan, covered), okFlag)) :
    ∃ terms', I terms' store' := by
  unfold parse.worker_entry at h
  obtain ⟨base, hbase, h⟩ := bind_eq_ok h
  obtain ⟨⟨rc, prog⟩, hcw, h⟩ := bind_eq_ok h
  cases rc with
  | Err _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    cases hinj.1.1
  | Ok tup =>
    rcases tup with ⟨r1, st1, cov1⟩
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := hinj
    have hrun := hCatch
      (parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTupleResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize
        RangesInst)
      { terms, store, ranges, env := env1, jobs, order, base }
      { «at» := 0#usize, budget := { bytes := store_budget, large_release := false } }
      prog () (.Ok (), st1, cov1) hcw
    unfold
      parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTupleResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize
      parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTupleResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize.call_once
      at hrun
    simp only [Aeneas.Std.uncurry_apply_pair] at hrun
    exact (worker_run_ok RangesInst I (hStep base hbase) hI hrun).1 rfl

/-- Generalized worker invariant allowing `builtins.validate` to extend the worker's private
`Terms` tail (`TermsPrivExt tBase t`) across arbitrary declarations (including prelude reserved
axioms `propext`, `Classical.choice`, `Quot.sound`, `Lean.trustCompiler`). -/
private def BatchWorkerInvExt (pb : parse.PendingBatch) (tBase : term.Terms)
    (knOf : synthetic.Context → nbe.Known)
    (t : term.Terms) (st : nbe.Store) : Prop :=
  StoreOK t.u.levels t.scope ∧
  LevelArenaWF t.u.levels ∧
  InstOK t ∧
  t.scope.nodes.base = tBase.scope.nodes.base ∧
  t.scope.«meta».base = tBase.scope.«meta».base ∧
  t.u.levels.base = tBase.u.levels.base ∧
  t.scope.nodes.private = true ∧ t.scope.«meta».private = true ∧ t.u.levels.private = true ∧
  ArenaExtends tBase.scope.nodes t.scope.nodes ∧
  ArenaExtends tBase.u.levels t.u.levels ∧
  (st.generation = none → ∀ W', StoreInv W' Ghost.init st pb.env ∧
    ∀ lid, Ghost.init.locals st.context.val lid = none) ∧
  (∀ gen, st.generation = some gen →
    ∀ job ∈ pb.jobs.val, job.context.generation = gen →
      ∃ G, StoreInv (staticWorld t pb.env job.context (knOf job.context)) G st pb.env ∧
        ∀ lid, G.locals st.context.val lid = none)

private theorem finish_workers_all_jobs_checked_ext {inp inp' : parse.Input} {pb : parse.PendingBatch}
    (Iinit I : term.Terms → nbe.Store → Prop)
    (hInitImp : ∀ t st, Iinit t st → I t st)
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hStep : ∀ (terms : term.Terms) (st : nbe.Store) (base : Usize × Usize),
      Iinit terms st → term.Terms.checkpoint terms = Result.ok base →
      ∀ (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (job : parse.Job)
        (bud0 bud1 : parse.CheckingBudget),
        I t0 st0 → job ∈ pb.jobs.val →
        parse.check_one t0 pb.env st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) →
        I t1 st1)
    (hWorkers : ∀ d ∈ inp.pending.val, ∀ res,
      parse.checkers.Handle.wait d.handle = Result.ok (.Ok res) →
      ∃ (T0 : Type) (RangesInst : parse.Ranges T0) (terms : term.Terms) (st : nbe.Store)
        (ranges : T0) (okFlag : Bool),
        Iinit terms st ∧
        parse.worker_entry RangesInst terms pb.env st pb.jobs.slice pb.order.slice ranges
          pb.store_budget = Result.ok (res, okFlag))
    (hpb : inp.pending_batch = some pb)
    (h : parse.Input.finish inp = Result.ok (.Ok (), inp')) :
    ∀ idx : Nat, idx < pb.jobs.val.length →
      ∃ (job : parse.Job) (t0 : term.Terms) (st0 storeMid : nbe.Store) (tVal tChk : term.Terms) (stChk : nbe.Store),
        I t0 st0 ∧
        pb.jobs.val[idx]? = some job ∧
        nbe.Store.for_context st0 job.context.generation = Result.ok storeMid ∧
        builtins.validate t0 pb.env job.context job.decl = Result.ok (.Ok (), tVal) ∧
        check.check_declaration tVal pb.env job.context storeMid job.decl job.value job.«theorem»
          job.limits = Result.ok (tChk, stChk, .Ok ()) := by
  have ⟨_, hcov, _⟩ := finish_ok hMapErrOk hpb h
  intro idx hidx
  obtain ⟨d, hd, store, lr, pan, covered, hwait, r, hr, h1, h2, p, hp1, hp2, u, hpu, hu_eq⟩ :=
    hcov idx hidx
  obtain ⟨T0, RangesInst, terms, st, ranges, okFlag, hIinit, hentry⟩ := hWorkers d hd _ hwait
  obtain ⟨base, orig_idx, job, t0, t1, st0, st1, bud0, bud1, hI0, hbase, hord, hjob, hco⟩ :=
    worker_entry_ok RangesInst hCatch I (hInitImp terms st hIinit)
      (fun base hbase => hStep terms st base hIinit hbase) hentry r p hr hp1 hp2
  have horig_eq : orig_idx = u := by
    have hord' : pb.order.val[p]? = some orig_idx := hord
    rw [hpu] at hord'
    exact (Option.some.inj hord').symm
  have hjob_idx : pb.jobs.val[idx]? = some job := by
    rw [← hu_eq, ← horig_eq]
    exact hjob
  obtain ⟨tChk, stChk, hcj⟩ := check_one_ok hco
  obtain ⟨storeMid, tVal, hfc, hval, hcd⟩ := check_job_ok hcj
  exact ⟨job, t0, st0, storeMid, tVal, tChk, stChk, hI0, hjob_idx, hfc, hval, hcd⟩

private theorem store_for_context_from_inv {W : World} {st0 storeMid : nbe.Store} {ev : env.Environment}
    {gen : U64}
    (hNone : st0.generation = none → StoreInv W Ghost.init st0 ev ∧ ∀ lid, Ghost.init.locals st0.context.val lid = none)
    (hSome : st0.generation = some gen → ∃ G0, StoreInv W G0 st0 ev ∧ ∀ lid, G0.locals st0.context.val lid = none)
    (hfc : nbe.Store.for_context st0 gen = Result.ok storeMid) :
    ∃ G1, StoreInv W G1 storeMid ev ∧
      (∀ lid, G1.locals storeMid.context.val lid = none) ∧
      storeMid.generation = some gen := by
  cases hsg : st0.generation with
  | none =>
    obtain ⟨hinv0, hfr0⟩ := hNone hsg
    obtain ⟨G1, hinv1, hgen1, hsame, _⟩ :=
      store_for_context_inv (W := W) (G := Ghost.init) (fun _ => hinv0) hfc
    obtain ⟨rfl, rfl⟩ := hsame (.inl hsg)
    exact ⟨Ghost.init, hinv1, hfr0, hgen1⟩
  | some g0 =>
    by_cases heq : g0 = gen
    · subst heq
      obtain ⟨G0, hinv0, hfr0⟩ := hSome hsg
      obtain ⟨G1, hinv1, hgen1, hsame, _⟩ :=
        store_for_context_inv (W := W) (G := G0) (fun _ => hinv0) hfc
      obtain ⟨rfl, rfl⟩ := hsame (.inr hsg)
      exact ⟨G1, hinv1, hfr0, hgen1⟩
    · obtain ⟨G1, hinv1, hgen1, _, hdiff⟩ :=
        store_for_context_inv (W := W) (G := Ghost.init)
          (fun hc => by rcases hc with h1 | h2; rw [hsg] at h1; cases h1; rw [hsg] at h2; exact (heq (Option.some.inj h2)).elim) hfc
      obtain ⟨rfl, hctx0, _, _⟩ := hdiff g0 hsg heq
      exact ⟨Ghost.init, hinv1, fun lid => by rw [hctx0]; rfl, hgen1⟩

private theorem authorized_transport_priv_ext {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hok0 : StoreOK t₀.u.levels t₀.scope) (hlw0 : LevelArenaWF t₀.u.levels)
    (hE0 : EnvOK t₀ ev ctx rows)
    (hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes)
    (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    (hAuth0 : ∀ n, (staticWorld t₀ ev ctx kn).authorized n →
      (∀ z, (staticWorld t₀ ev ctx kn).known.nat_zero = some z →
        (staticWorld t₀ ev ctx kn).ReservedSafe (staticWorld t₀ ev ctx kn).known.nat_zero z) ∧
      (∀ s, (staticWorld t₀ ev ctx kn).known.nat_succ = some s →
        (staticWorld t₀ ev ctx kn).ReservedSafe (staticWorld t₀ ev ctx kn).known.nat_succ s)) :
    ∀ n, (staticWorld t₁ ev ctx kn).authorized n →
      (∀ z, (staticWorld t₁ ev ctx kn).known.nat_zero = some z →
        (staticWorld t₁ ev ctx kn).ReservedSafe (staticWorld t₁ ev ctx kn).known.nat_zero z) ∧
      (∀ s, (staticWorld t₁ ev ctx kn).known.nat_succ = some s →
        (staticWorld t₁ ev ctx kn).ReservedSafe (staticWorld t₁ ev ctx kn).known.nat_succ s) := by
  intro n ⟨hnat, hauth⟩
  exact hAuth0 n ⟨hnat, (nativeAuthorizedFrame t₀ t₁ ev ctx rows n hok0 hlw0 hE0 hxN hxL).mp hauth⟩

private theorem batchWorkerInvExt_step
    {pb : parse.PendingBatch} {tBase : term.Terms}
    {rows : U32 → Option env.Decl} {knOf : synthetic.Context → nbe.Known}
    (htailBase : tBase.scope.nodes.tail.val = [] ∧ tBase.scope.«meta».tail.val = [] ∧ tBase.u.levels.tail.val = [])
    (hkn : ∀ job ∈ pb.jobs.val, nbe.Known.new pb.env job.context = Result.ok (knOf job.context))
    (hdead : ∀ job ∈ pb.jobs.val, job.context.live = false → KnownOK pb.env job.context job.context.known)
    (hSafe : ∀ job ∈ pb.jobs.val, job.decl.unsafe_ = false)
    (hGenUniq : ∀ j1 ∈ pb.jobs.val, ∀ j2 ∈ pb.jobs.val,
      j1.context.generation = j2.context.generation → j1.context = j2.context)
    (hBaseOK : ∀ job ∈ pb.jobs.val,
      job.context.live = false ∧
      EnvOK tBase pb.env job.context rows ∧
      ∀ n, (staticWorld tBase pb.env job.context (knOf job.context)).authorized n →
        (∀ z, (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_zero = some z →
          (staticWorld tBase pb.env job.context (knOf job.context)).ReservedSafe
            (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_zero z) ∧
        (∀ s, (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_succ = some s →
          (staticWorld tBase pb.env job.context (knOf job.context)).ReservedSafe
            (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_succ s))
    (hokBase : StoreOK tBase.u.levels tBase.scope) (hlwBase : LevelArenaWF tBase.u.levels) :
    ∀ (terms : term.Terms) (st : nbe.Store) (base : Usize × Usize),
      BatchWorkerInv pb tBase knOf terms st →
      term.Terms.checkpoint terms = Result.ok base →
      ∀ (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (job : parse.Job)
        (bud0 bud1 : parse.CheckingBudget),
        BatchWorkerInvExt pb tBase knOf t0 st0 → job ∈ pb.jobs.val →
        parse.check_one t0 pb.env st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) →
        BatchWorkerInvExt pb tBase knOf t1 st1 := by
  intro terms st base hIinit hckpt t0 t1 st0 st1 job bud0 bud1 hI0 hmem hchk
  obtain ⟨hokInit, hlwInit, _, _, _, _, hbnInit, hbmInit, hblInit, hcnInit, hcmInit, hclInit, _, _⟩ := hIinit
  obtain ⟨hok0, hlw0, hinst0, hbn0, hbm0, hbl0, hpn0, hpm0, hpl0, hxN0, hxL0, hst0None, hst0Some⟩ := hI0
  obtain ⟨hliveJ, hEBase, hAuthBase⟩ := hBaseOK job hmem
  obtain ⟨storeMid, tVal, tChk, stChk, hfc, hval, hcd, hbr⟩ := check_one_ok_branches hchk
  have hE0 : EnvOK t0 pb.env job.context rows :=
    hEBase.grow hxN0 hlwBase.mem hlw0.mem hxL0
  obtain ⟨G1, hinv1, hfr1, hgenMid⟩ := store_for_context_from_inv
    (W := staticWorld t0 pb.env job.context (knOf job.context))
    (fun hnone => hst0None hnone _)
    (fun hsome => hst0Some _ hsome job hmem rfl) hfc
  have hExtVal : TermsPrivExt t0 tVal := builtins_validate_priv_ext hok0 hlw0 hinst0 hval
  have hxNVal : ArenaExtends tBase.scope.nodes tVal.scope.nodes :=
    fun k v hv => hExtVal.nodesExt k v (hxN0 k v hv)
  have hxLVal : ArenaExtends tBase.u.levels tVal.u.levels :=
    fun k v hv => hExtVal.levelsExt k v (hxL0 k v hv)
  have hbnVal : tVal.scope.nodes.base = tBase.scope.nodes.base := hExtVal.2.2.2.1.trans hbn0
  have hbmVal : tVal.scope.«meta».base = tBase.scope.«meta».base := hExtVal.2.2.2.2.1.trans hbm0
  have hblVal : tVal.u.levels.base = tBase.u.levels.base := hExtVal.2.2.2.2.2.1.trans hbl0
  have hpnVal : tVal.scope.nodes.private = true := hExtVal.2.2.2.2.2.2.1.trans hpn0
  have hpmVal : tVal.scope.«meta».private = true := hExtVal.2.2.2.2.2.2.2.1.trans hpm0
  have hplVal : tVal.u.levels.private = true := hExtVal.2.2.2.2.2.2.2.2.1.trans hpl0
  have hWExt0Val : WorldExtends (staticWorld t0 pb.env job.context (knOf job.context))
      (staticWorld tVal pb.env job.context (knOf job.context)) :=
    staticWorld_extends_of_priv_ext hExtVal hok0 hlw0 hE0
  have hinv1Val : StoreInv (staticWorld tVal pb.env job.context (knOf job.context)) G1 storeMid pb.env :=
    StoreInv.mono_world hWExt0Val hinv1
  have hEVal : EnvOK tVal pb.env job.context rows :=
    hEBase.grow hxNVal hlwBase.mem hExtVal.2.1.mem hxLVal
  have hAuthVal := authorized_transport_priv_ext hokBase hlwBase hEBase hxNVal hxLVal hAuthBase
  obtain ⟨G2, hinv2, hfr2, htChkEq, _, hgenChk, _⟩ :=
    check_declaration_derives_cert (hkn job hmem) hExtVal.1 hExtVal.2.1 hEVal (hdead job hmem)
      hAuthVal hinv1Val hfr1 (hSafe job hmem) hcd
  subst htChkEq
  have hgenChk' : stChk.generation = some job.context.generation := hgenChk.trans hgenMid
  rcases hbr with ⟨rfl, rfl⟩ | ⟨hrel, hrew⟩ | ⟨hcl, hrew⟩
  · refine ⟨hExtVal.1, hExtVal.2.1, hExtVal.2.2.1, hbnVal, hbmVal, hblVal, hpnVal, hpmVal, hplVal,
      hxNVal, hxLVal, (fun hnone => by rw [hgenChk'] at hnone; cases hnone), ?_⟩
    intro gen hgs job' hmem' hgen'
    rw [hgenChk'] at hgs; cases Option.some.inj hgs
    rw [hGenUniq job' hmem' job hmem hgen']
    exact ⟨G2, hinv2, hfr2⟩
  · have hInitTail : terms.scope.nodes.tail.val = [] ∧ terms.scope.«meta».tail.val = [] ∧
        terms.u.levels.tail.val = [] :=
      ⟨arena_tail_nil_of_same_base_cells_bridge hokInit.terms.nodesWF hokBase.terms.nodesWF hbnInit htailBase.1 hcnInit,
       arena_tail_nil_of_same_base_cells_bridge hokInit.terms.metasWF hokBase.terms.metasWF hbmInit htailBase.2.1 hcmInit,
       arena_tail_nil_of_same_base_cells_bridge hlwInit.mem hlwBase.mem hblInit htailBase.2.2 hclInit⟩
    obtain ⟨hok1, hlw1, hinst1, hbn1, hbm1, hbl1, hpn1, hpm1, hpl1, _, _, _, hcn1, _, hcl1⟩ :=
      terms_rewind_private_at_base hokInit hlwInit hInitTail hckpt
        ⟨hbnVal.trans hbnInit.symm, hbmVal.trans hbmInit.symm, hblVal.trans hblInit.symm,
         hpnVal, hpmVal, hplVal⟩
        hExtVal.1 hrew
    have hcn1B : ∀ k, arenaCell t1.scope.nodes k = arenaCell tBase.scope.nodes k := fun k => (hcn1 k).trans (hcnInit k)
    have hcl1B : ∀ k, arenaCell t1.u.levels k = arenaCell tBase.u.levels k := fun k => (hcl1 k).trans (hclInit k)
    have hxN1 : ArenaExtends tBase.scope.nodes t1.scope.nodes := fun k v hv => by rw [hcn1B]; exact hv
    have hxL1 : ArenaExtends tBase.u.levels t1.u.levels := fun k v hv => by rw [hcl1B]; exact hv
    obtain ⟨hinvBase, hctx0, _, _, hgenRel⟩ :=
      store_release_values_restrict_arenas hokBase hlwBase hEBase hxNVal hxLVal hinv2 hrel
    have hE1 : EnvOK t1 pb.env job.context rows :=
      hEBase.grow hxN1 hlwBase.mem hlw1.mem hxL1
    have hW1Eq : staticWorld t1 pb.env job.context (knOf job.context) =
        staticWorld tBase pb.env job.context (knOf job.context) :=
      staticWorld_congr_env_cells_bridge hliveJ hEBase hE1 hcn1B hcl1B (fun _ => rfl) (fun _ => rfl)
    refine ⟨hok1, hlw1, hinst1, hbn1.trans hbnInit, hbm1.trans hbmInit, hbl1.trans hblInit,
      hpn1, hpm1, hpl1, hxN1, hxL1, (fun hnone => by rw [hgenRel, hgenChk'] at hnone; cases hnone), ?_⟩
    intro gen hgs job' hmem' hgen'
    rw [hgenRel, hgenChk'] at hgs; cases Option.some.inj hgs
    rw [hGenUniq job' hmem' job hmem hgen', hW1Eq]
    exact ⟨Ghost.init, hinvBase, fun lid => by rw [hctx0]; rfl⟩
  · have hInitTail : terms.scope.nodes.tail.val = [] ∧ terms.scope.«meta».tail.val = [] ∧
        terms.u.levels.tail.val = [] :=
      ⟨arena_tail_nil_of_same_base_cells_bridge hokInit.terms.nodesWF hokBase.terms.nodesWF hbnInit htailBase.1 hcnInit,
       arena_tail_nil_of_same_base_cells_bridge hokInit.terms.metasWF hokBase.terms.metasWF hbmInit htailBase.2.1 hcmInit,
       arena_tail_nil_of_same_base_cells_bridge hlwInit.mem hlwBase.mem hblInit htailBase.2.2 hclInit⟩
    obtain ⟨hok1, hlw1, hinst1, hbn1, hbm1, hbl1, hpn1, hpm1, hpl1, _, _, _, hcn1, _, hcl1⟩ :=
      terms_rewind_private_at_base hokInit hlwInit hInitTail hckpt
        ⟨hbnVal.trans hbnInit.symm, hbmVal.trans hbmInit.symm, hblVal.trans hblInit.symm,
         hpnVal, hpmVal, hplVal⟩
        hExtVal.1 hrew
    have hcn1B : ∀ k, arenaCell t1.scope.nodes k = arenaCell tBase.scope.nodes k := fun k => (hcn1 k).trans (hcnInit k)
    have hcl1B : ∀ k, arenaCell t1.u.levels k = arenaCell tBase.u.levels k := fun k => (hcl1 k).trans (hclInit k)
    have hxN1 : ArenaExtends tBase.scope.nodes t1.scope.nodes := fun k v hv => by rw [hcn1B]; exact hv
    have hxL1 : ArenaExtends tBase.u.levels t1.u.levels := fun k v hv => by rw [hcl1B]; exact hv
    obtain ⟨hinvBase, hctx0, _, _, hgenCl⟩ :=
      store_clear_restrict_arenas hokBase hlwBase hEBase hxNVal hxLVal hinv2 hcl
    have hE1 : EnvOK t1 pb.env job.context rows :=
      hEBase.grow hxN1 hlwBase.mem hlw1.mem hxL1
    have hW1Eq : staticWorld t1 pb.env job.context (knOf job.context) =
        staticWorld tBase pb.env job.context (knOf job.context) :=
      staticWorld_congr_env_cells_bridge hliveJ hEBase hE1 hcn1B hcl1B (fun _ => rfl) (fun _ => rfl)
    refine ⟨hok1, hlw1, hinst1, hbn1.trans hbnInit, hbm1.trans hbmInit, hbl1.trans hblInit,
      hpn1, hpm1, hpl1, hxN1, hxL1, (fun hnone => by rw [hgenCl, hgenChk'] at hnone; cases hnone), ?_⟩
    intro gen hgs job' hmem' hgen'
    rw [hgenCl, hgenChk'] at hgs; cases Option.some.inj hgs
    rw [hGenUniq job' hmem' job hmem hgen', hW1Eq]
    exact ⟨Ghost.init, hinvBase, fun lid => by rw [hctx0]; rfl⟩

private theorem batchWorkerInv_step_cert
    {pb : parse.PendingBatch} {tBase : term.Terms}
    {rows : U32 → Option env.Decl} {knOf : synthetic.Context → nbe.Known}
    (htailBase : tBase.scope.nodes.tail.val = [] ∧ tBase.scope.«meta».tail.val = [] ∧ tBase.u.levels.tail.val = [])
    (hkn : ∀ job ∈ pb.jobs.val, nbe.Known.new pb.env job.context = Result.ok (knOf job.context))
    (hdead : ∀ job ∈ pb.jobs.val, job.context.live = false → KnownOK pb.env job.context job.context.known)
    (hSafe : ∀ job ∈ pb.jobs.val, job.decl.unsafe_ = false)
    (hGenUniq : ∀ j1 ∈ pb.jobs.val, ∀ j2 ∈ pb.jobs.val,
      j1.context.generation = j2.context.generation → j1.context = j2.context)
    (hValEq : ∀ (t0 : term.Terms) (job : parse.Job) (t1 : term.Terms),
      job ∈ pb.jobs.val → builtins.validate t0 pb.env job.context job.decl = Result.ok (.Ok (), t1) → t1 = t0)
    (hBaseOK : ∀ job ∈ pb.jobs.val,
      job.context.live = false ∧
      EnvOK tBase pb.env job.context rows ∧
      ∀ n, (staticWorld tBase pb.env job.context (knOf job.context)).authorized n →
        (∀ z, (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_zero = some z →
          (staticWorld tBase pb.env job.context (knOf job.context)).ReservedSafe
            (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_zero z) ∧
        (∀ s, (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_succ = some s →
          (staticWorld tBase pb.env job.context (knOf job.context)).ReservedSafe
            (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_succ s))
    (hokBase : StoreOK tBase.u.levels tBase.scope) (hlwBase : LevelArenaWF tBase.u.levels) :
    ∀ (terms : term.Terms) (st : nbe.Store) (base : Usize × Usize),
      BatchWorkerInv pb tBase knOf terms st →
      term.Terms.checkpoint terms = Result.ok base →
      ∀ (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (job : parse.Job)
        (bud0 bud1 : parse.CheckingBudget),
        BatchWorkerInv pb tBase knOf t0 st0 → job ∈ pb.jobs.val →
        parse.check_one t0 pb.env st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) →
        BatchWorkerInv pb tBase knOf t1 st1 ∧ st1.generation = some job.context.generation := by
  intro terms st base hIinit hckpt t0 t1 st0 st1 job bud0 bud1 hI0 hmem hchk
  obtain ⟨hokInit, hlwInit, _, _, _, _, hbnInit, hbmInit, hblInit, hcnInit, hcmInit, hclInit, _, _⟩ := hIinit
  obtain ⟨hok0, hlw0, hinst0, hpn0, hpm0, hpl0, hbn0, hbm0, hbl0, hcn0, hcm0, hcl0, hst0None, hst0Some⟩ := hI0
  obtain ⟨hliveJ, hEBase, hAuthBase⟩ := hBaseOK job hmem
  obtain ⟨storeMid, tVal, tChk, stChk, hfc, hval, hcd, hbr⟩ := check_one_ok_branches hchk
  have htValEq : tVal = t0 := hValEq t0 job tVal hmem hval
  subst htValEq
  have hE0 : EnvOK tVal pb.env job.context rows :=
    hEBase.grow (fun k v hv => by rw [hcn0]; exact hv) hlwBase.mem hlw0.mem (fun k v hv => by rw [hcl0]; exact hv)
  have hW0Eq : staticWorld tVal pb.env job.context (knOf job.context) =
      staticWorld tBase pb.env job.context (knOf job.context) :=
    staticWorld_congr_env_cells_bridge hliveJ hEBase hE0 hcn0 hcl0 (fun _ => rfl) (fun _ => rfl)
  obtain ⟨G1, hinv1, hfr1, hgenMid⟩ := store_for_context_from_inv
    (W := staticWorld tVal pb.env job.context (knOf job.context))
    (fun hnone => hst0None hnone _)
    (fun hsome => hst0Some _ hsome job hmem rfl) hfc
  obtain ⟨G2, hinv2, hfr2, htChkEq, _, hgenChk, _⟩ :=
    check_declaration_derives_cert (hkn job hmem) hok0 hlw0 hE0 (hdead job hmem)
      (by rw [hW0Eq]; exact hAuthBase) hinv1 hfr1 (hSafe job hmem) hcd
  subst htChkEq
  have hgenChk' : stChk.generation = some job.context.generation := hgenChk.trans hgenMid
  rcases hbr with ⟨rfl, rfl⟩ | ⟨hrel, hrew⟩ | ⟨hcl, hrew⟩
  · refine ⟨⟨hok0, hlw0, hinst0, hpn0, hpm0, hpl0, hbn0, hbm0, hbl0, hcn0, hcm0, hcl0,
      (fun hnone => by rw [hgenChk'] at hnone; cases hnone), ?_⟩, hgenChk'⟩
    intro gen hgs job' hmem' hgen'
    rw [hgenChk'] at hgs; cases Option.some.inj hgs
    rw [hGenUniq job' hmem' job hmem hgen']
    exact ⟨G2, hinv2, hfr2⟩
  · have hInitTail : terms.scope.nodes.tail.val = [] ∧ terms.scope.«meta».tail.val = [] ∧
        terms.u.levels.tail.val = [] :=
      ⟨arena_tail_nil_of_same_base_cells_bridge hokInit.terms.nodesWF hokBase.terms.nodesWF hbnInit htailBase.1 hcnInit,
       arena_tail_nil_of_same_base_cells_bridge hokInit.terms.metasWF hokBase.terms.metasWF hbmInit htailBase.2.1 hcmInit,
       arena_tail_nil_of_same_base_cells_bridge hlwInit.mem hlwBase.mem hblInit htailBase.2.2 hclInit⟩
    obtain ⟨hok1, hlw1, hinst1, hbn1, hbm1, hbl1, hpn1, hpm1, hpl1, _, _, _, hcn1, hcm1, hcl1⟩ :=
      terms_rewind_private_at_base hokInit hlwInit hInitTail hckpt
        ⟨hbn0.trans hbnInit.symm, hbm0.trans hbmInit.symm, hbl0.trans hblInit.symm, hpn0, hpm0, hpl0⟩
        hok0 hrew
    have hcn1B : ∀ k, arenaCell t1.scope.nodes k = arenaCell tBase.scope.nodes k := fun k => (hcn1 k).trans (hcnInit k)
    have hcm1B : ∀ k, arenaCell t1.scope.«meta» k = arenaCell tBase.scope.«meta» k := fun k => (hcm1 k).trans (hcmInit k)
    have hcl1B : ∀ k, arenaCell t1.u.levels k = arenaCell tBase.u.levels k := fun k => (hcl1 k).trans (hclInit k)
    obtain ⟨hinvRel, hctx0, _, _, hgenRel⟩ := store_release_values_inv hinv2 hrel
    have hE1 : EnvOK t1 pb.env job.context rows :=
      hEBase.grow (fun k v hv => by rw [hcn1B]; exact hv) hlwBase.mem hlw1.mem (fun k v hv => by rw [hcl1B]; exact hv)
    have hW1Eq : staticWorld t1 pb.env job.context (knOf job.context) =
        staticWorld tChk pb.env job.context (knOf job.context) := by
      rw [staticWorld_congr_env_cells_bridge hliveJ hEBase hE1 hcn1B hcl1B (fun _ => rfl) (fun _ => rfl), hW0Eq]
    refine ⟨⟨hok1, hlw1, hinst1, hpn1, hpm1, hpl1, hbn1.trans hbnInit, hbm1.trans hbmInit, hbl1.trans hblInit,
      hcn1B, hcm1B, hcl1B, (fun hnone => by rw [hgenRel, hgenChk'] at hnone; cases hnone), ?_⟩, hgenRel.trans hgenChk'⟩
    intro gen hgs job' hmem' hgen'
    rw [hgenRel, hgenChk'] at hgs; cases Option.some.inj hgs
    rw [hGenUniq job' hmem' job hmem hgen', hW1Eq]
    exact ⟨Ghost.init, hinvRel, fun lid => by rw [hctx0]; rfl⟩
  · have hInitTail : terms.scope.nodes.tail.val = [] ∧ terms.scope.«meta».tail.val = [] ∧
        terms.u.levels.tail.val = [] :=
      ⟨arena_tail_nil_of_same_base_cells_bridge hokInit.terms.nodesWF hokBase.terms.nodesWF hbnInit htailBase.1 hcnInit,
       arena_tail_nil_of_same_base_cells_bridge hokInit.terms.metasWF hokBase.terms.metasWF hbmInit htailBase.2.1 hcmInit,
       arena_tail_nil_of_same_base_cells_bridge hlwInit.mem hlwBase.mem hblInit htailBase.2.2 hclInit⟩
    obtain ⟨hok1, hlw1, hinst1, hbn1, hbm1, hbl1, hpn1, hpm1, hpl1, _, _, _, hcn1, hcm1, hcl1⟩ :=
      terms_rewind_private_at_base hokInit hlwInit hInitTail hckpt
        ⟨hbn0.trans hbnInit.symm, hbm0.trans hbmInit.symm, hbl0.trans hblInit.symm, hpn0, hpm0, hpl0⟩
        hok0 hrew
    have hcn1B : ∀ k, arenaCell t1.scope.nodes k = arenaCell tBase.scope.nodes k := fun k => (hcn1 k).trans (hcnInit k)
    have hcm1B : ∀ k, arenaCell t1.scope.«meta» k = arenaCell tBase.scope.«meta» k := fun k => (hcm1 k).trans (hcmInit k)
    have hcl1B : ∀ k, arenaCell t1.u.levels k = arenaCell tBase.u.levels k := fun k => (hcl1 k).trans (hclInit k)
    obtain ⟨hinvCl, hctx0, _, _, hgenCl⟩ := store_clear_inv hinv2 hcl
    have hE1 : EnvOK t1 pb.env job.context rows :=
      hEBase.grow (fun k v hv => by rw [hcn1B]; exact hv) hlwBase.mem hlw1.mem (fun k v hv => by rw [hcl1B]; exact hv)
    have hW1Eq : staticWorld t1 pb.env job.context (knOf job.context) =
        staticWorld tChk pb.env job.context (knOf job.context) := by
      rw [staticWorld_congr_env_cells_bridge hliveJ hEBase hE1 hcn1B hcl1B (fun _ => rfl) (fun _ => rfl), hW0Eq]
    refine ⟨⟨hok1, hlw1, hinst1, hpn1, hpm1, hpl1, hbn1.trans hbnInit, hbm1.trans hbmInit, hbl1.trans hblInit,
      hcn1B, hcm1B, hcl1B, (fun hnone => by rw [hgenCl, hgenChk'] at hnone; cases hnone), ?_⟩, hgenCl.trans hgenChk'⟩
    intro gen hgs job' hmem' hgen'
    rw [hgenCl, hgenChk'] at hgs; cases Option.some.inj hgs
    rw [hGenUniq job' hmem' job hmem hgen', hW1Eq]
    exact ⟨Ghost.init, hinvCl, fun lid => by rw [hctx0]; rfl⟩

/-- **End-to-end `parse.Input.flush` `Derives`-certificate extraction (NO `ClassicalAxiomOK`,
NO `hJobsKindOrName`, NO `GenKnownMatch`):** when `parse.Input.flush inp = Result.ok (.Ok (), inp')`
with `inp.pending_batch = none`, EVERY queued safe job `job = inp.jobs.val[idx]` — including
`sorryAx`, prelude reserved axioms (`propext`, `Classical.choice`, `Quot.sound`,
`Lean.trustCompiler`), opaques, theorems, and definitions — yields a real `DeclDerivesCert` at
`staticWorld inp'.t inp'.env job.context job.context.known` directly from `check_typed_sound` +
`builtins_validate_priv_ext` + `derives_restrict_arenas`. -/
theorem flush_derives_certs
    (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {inp inp' : parse.Input} {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t)
    (hnt : NameTablesOK inp.env) (hE : EnvOK inp.t inp.env inp.context rows)
    (hNoPb : inp.pending_batch = none)
    (hStores : ∀ s ∈ inp.stores.val, StorePoolEntryOK inp rows s)
    (hJobsSafe : ∀ job ∈ inp.jobs.val, job.decl.unsafe_ = false)
    (hJobsDeadCtx : ∀ job ∈ inp.jobs.val,
      job.context.live = false ∧
      job.context.generation.val ≤ inp.generations.val ∧
      (job.context.generation = inp.context.generation → job.context = inp.context))
    (hJobsDead : ∀ job ∈ inp.jobs.val, KnownOK inp.env job.context job.context.known)
    (hJobsEnv : ∀ job ∈ inp.jobs.val, EnvOK inp.t inp.env job.context rows)
    (hJobsGenUniq : ∀ j1 ∈ inp.jobs.val, ∀ j2 ∈ inp.jobs.val,
      j1.context.generation = j2.context.generation → j1.context = j2.context)
    (hJobsAuth : ∀ job ∈ inp.jobs.val,
      ∀ n, (staticWorld inp.t inp.env job.context job.context.known).authorized n →
        (∀ z, (staticWorld inp.t inp.env job.context job.context.known).known.nat_zero = some z →
          (staticWorld inp.t inp.env job.context job.context.known).ReservedSafe
            (staticWorld inp.t inp.env job.context job.context.known).known.nat_zero z) ∧
        (∀ s, (staticWorld inp.t inp.env job.context job.context.known).known.nat_succ = some s →
          (staticWorld inp.t inp.env job.context job.context.known).ReservedSafe
            (staticWorld inp.t inp.env job.context job.context.known).known.nat_succ s))
    (hJobsInBounds : ∀ job ∈ inp.jobs.val,
      job.decl.ty.val < arenaLen inp.t.scope.nodes ∧
      ∀ v, job.value = some v → v.val < arenaLen inp.t.scope.nodes)
    (h : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
    inp.transaction_failed = false ∧
    inp'.transaction_failed = false ∧
    inp'.jobs.val = [] ∧
    inp'.pending.val = [] ∧
    inp'.pending_batch = none ∧
    inp'.views = inp.views ∧
    inp'.transaction = inp.transaction ∧
    inp'.context = inp.context ∧
    inp'.generations = inp.generations ∧
    inp'.checks = inp.checks ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧
    LevelArenaWF inp'.t.u.levels ∧
    InstOK inp'.t ∧
    (∀ k, arenaCell inp'.t.scope.nodes k = arenaCell inp.t.scope.nodes k) ∧
    (∀ k, arenaCell inp'.t.scope.«meta» k = arenaCell inp.t.scope.«meta» k) ∧
    (∀ k, arenaCell inp'.t.u.levels k = arenaCell inp.t.u.levels k) ∧
    inp'.env.decls = inp.env.decls ∧
    inp'.env.name_map = inp.env.name_map ∧
    inp'.env.name_intern = inp.env.name_intern ∧
    inp'.env.checking_cache = inp.env.checking_cache ∧
    (∀ k, arenaCell inp'.env.names k = arenaCell inp.env.names k) ∧
    (∀ k, arenaCell inp'.env.name_keys k = arenaCell inp.env.name_keys k) ∧
    NameTablesOK inp'.env ∧
    EnvOK inp'.t inp'.env inp'.context rows ∧
    ((∀ job ∈ inp.jobs.val, NonReservedJob inp.env job) →
      ∀ s ∈ inp'.stores.val, StorePoolEntryOK inp' rows s) ∧
    ∀ idx : Nat, (hidx : idx < inp.jobs.val.length) →
      let job := inp.jobs.val[idx]'hidx
      DeclDerivesCert (staticWorld inp'.t inp'.env job.context job.context.known)
        job.decl job.value job.«theorem» := by
  let knOf : synthetic.Context → nbe.Known := fun c => c.known
  have hMapErr1 : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () := fun r t t' h0 => (hMapErrOk r t t' h0).1
  obtain ⟨htf0, htf', hjb', hpd', hpb', _, _, _, inp1, inp2, hfin1, hMid, hfin2⟩ := flush_ok hMapErr1 h
  obtain ⟨_, _, hjb1, hvw1, htr1, _, hctx1, hgen1, hchk1, hok1, hlw1, hinst1, _, hll1,
    hcn1, hcm1, hcl1, hdecls1, hnm1, hni1, hcc1, hcnE1, hckE1, hnt1, hE1, hst1⟩ :=
    finish_framing hMapErrOk hok hlw hinst hnt.flush hE hfin1
  have hLenFromCells : ∀ {α : Type} {a b : verified_arena.Arena α},
      InMemoryArenaWF a → InMemoryArenaWF b → (∀ k, arenaCell b k = arenaCell a k) →
      arenaLen b = arenaLen a := by
    intro α a b hwa hwb hce
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨x, hx⟩ := arenaCell_of_lt hwa hlt
      rw [← hce] at hx; have := arenaCell_some_lt hwb hx; omega
    · obtain ⟨x, hx⟩ := arenaCell_of_lt hwb hgt
      rw [hce] at hx; have := arenaCell_some_lt hwa hx; omega
  have hStores1Mem : ∀ s ∈ inp1.stores.val, s ∈ inp.stores.val := by
    intro s hs
    rcases hst1 s hs with hs0 | ⟨d, hd, _, _, _, _⟩
    · exact hs0
    · exfalso
      unfold parse.Input.finish at hfin1
      simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at hfin1
      obtain ⟨⟨r0, self1⟩, hset, hfin1⟩ := bind_eq_ok hfin1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin1)
      unfold parse.Input.settle_batch at hset
      simp only [core.option.Option.take, hNoPb, Aeneas.Std.uncurry_apply_pair,
        core.option.Option.as_ref, core.option.Option.map_or, bind_ok] at hset
      obtain ⟨_, _, hset⟩ := bind_eq_ok hset
      obtain ⟨⟨v, v1⟩, htk, hset⟩ := bind_eq_ok hset
      obtain ⟨iter, hit, hset⟩ := bind_eq_ok hset
      obtain ⟨⟨_, _, _, _, _, _⟩, hloop, hset⟩ := bind_eq_ok hset
      have hiterEq : iter.val = inp.pending.val := by
        unfold core.mem.take at htk
        simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at htk
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htk)
        unfold alloc.vec.IntoIteratorVec.into_iter at hit
        cases Result.ok_injective hit; rfl
      cases hpend : inp.pending.val with
      | nil => rw [hpend] at hd; cases hd
      | cons d0 ds0 =>
        rw [← hiterEq] at hpend
        unfold parse.Input.settle_batch_loop at hloop
        obtain ⟨⟨o, iter1⟩, hnext, hloop⟩ := bind_eq_ok hloop
        rcases intoIter_next_cases hnext with ⟨_, hemp⟩ | ⟨d', rfl, _⟩
        · rw [hpend] at hemp; cases hemp
        · obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
          obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
          obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
          obtain ⟨⟨_, _, _, _, _⟩, _, hloop⟩ := bind_eq_ok hloop
          obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
          obtain ⟨⟨_, _⟩, _, hloop⟩ := bind_eq_ok hloop
          obtain ⟨o1, ho1, hloop⟩ := bind_eq_ok hloop
          unfold core.option.Option.as_ref at ho1
          cases Result.ok_injective ho1
          obtain ⟨_, hbad, _⟩ := bind_eq_ok hloop
          simp [core.option.Option.expect] at hbad
  rcases hMid with ⟨hJ1Nil, rfl⟩ | ⟨_, sb, _, hsubJ⟩
  · -- Empty-batch fast path (`inp2 = inp1`, `inp.jobs.val = []`):
    have hE1c : EnvOK inp2.t inp2.env inp2.context rows := by rw [hctx1]; exact hE1
    obtain ⟨_, _, _, hvw2, htr2, _, hctx2, hgen2, hchk2, hok2, hlw2, hinst2, _, _,
      hcn2, hcm2, hcl2, hdecls2, hnm2, hni2, hcc2, hcnE2, hckE2, hnt2, hE2, hst2⟩ :=
      finish_framing hMapErrOk hok1 hlw1 hinst1 hnt1 hE1c hfin2
    have hNil : inp.jobs.val = [] := by rw [← hjb1]; exact hJ1Nil
    have hcn' : ∀ k, arenaCell inp'.t.scope.nodes k = arenaCell inp.t.scope.nodes k := fun k => (hcn2 k).trans (hcn1 k)
    have hcm' : ∀ k, arenaCell inp'.t.scope.«meta» k = arenaCell inp.t.scope.«meta» k := fun k => (hcm2 k).trans (hcm1 k)
    have hcl' : ∀ k, arenaCell inp'.t.u.levels k = arenaCell inp.t.u.levels k := fun k => (hcl2 k).trans (hcl1 k)
    have hcnE' : ∀ k, arenaCell inp'.env.names k = arenaCell inp.env.names k := fun k => (hcnE2 k).trans (hcnE1 k)
    have hckE' : ∀ k, arenaCell inp'.env.name_keys k = arenaCell inp.env.name_keys k := fun k => (hckE2 k).trans (hckE1 k)
    have hni' : inp'.env.name_intern = inp.env.name_intern := hni2.trans hni1
    have hdecls' : inp'.env.decls = inp.env.decls := hdecls2.trans hdecls1
    have hnm' : inp'.env.name_map = inp.env.name_map := hnm2.trans hnm1
    have hcc' : inp'.env.checking_cache = inp.env.checking_cache := hcc2.trans hcc1
    have hctx' : inp'.context = inp.context := hctx2.trans hctx1
    have hE' : EnvOK inp'.t inp'.env inp'.context rows := by rw [hctx2]; exact hE2
    refine ⟨htf0, htf', hjb', hpd', hpb', hvw2.trans hvw1, htr2.trans htr1, hctx',
      hgen2.trans hgen1, hchk2.trans hchk1, hok2, hlw2, hinst2, hcn', hcm', hcl',
      hdecls', hnm', hni', hcc', hcnE', hckE', NameTablesOK.of_flush hnt2 hnt hni' hckE', hE', ?_, ?_⟩
    · intro _ s hs
      have hs0 : s ∈ inp.stores.val := by
        rcases hst2 s hs with h1 | ⟨d, hd, _, _, _, _⟩
        · exact hStores1Mem s h1
        · have hpd1 : inp2.pending.val = [] := by
            obtain ⟨hpd1', _⟩ := finish_framing hMapErrOk hok hlw hinst hnt.flush hE hfin1
            exact hpd1'
          rw [hpd1] at hd; cases hd
      rcases hStores s hs0 with ⟨hgn, hinv⟩ | ⟨ctx, G, hgs, hclive, hcgen, hcctx, hcjb, hckn, hcE, hcinv, hcloc⟩
      · exact .inl ⟨hgn, hinv⟩
      · refine .inr ⟨ctx, G, hgs, hclive, (by rw [hgen2, hgen1]; exact hcgen),
          (by rw [hctx']; exact hcctx), (fun j hj => by rw [hjb'] at hj; cases hj),
          (fun slot text hsm => by
            have h0 := hckn slot text hsm
            unfold synthetic.resolve at h0 ⊢
            simp only [hclive, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0), ?_, ?_, hcloc⟩
        · exact envOK_of_cells_eq_bridge hcE hdecls' hnm' hcc' hE'.namesWF
            (hLenFromCells hE.namesWF hE'.namesWF hcnE') hcnE' hcn' (hLenFromCells hlw.mem hlw2.mem hcl')
        · have hE'c : EnvOK inp'.t inp'.env ctx rows :=
            envOK_of_cells_eq_bridge hcE hdecls' hnm' hcc' hE'.namesWF
              (hLenFromCells hE.namesWF hE'.namesWF hcnE') hcnE' hcn' (hLenFromCells hlw.mem hlw2.mem hcl')
          have hWeq := staticWorld_congr_env_cells_bridge (kn := ctx.known) hclive hcE hE'c hcn' hcl' hcnE' hckE'
          rw [hWeq]
          exact storeInv_of_rows_extend_bridge hcinv hcE hE'c (fun _ _ h0 => h0)
    · intro idx hidx; rw [hNil] at hidx; cases hidx
  · -- Non-empty batch (`submit_jobs` → `finish`):
    let Pstore : nbe.Store → Prop := StorePoolEntryOK inp rows
    have hDefPstore : ∀ s, nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s → Pstore s := by
      intro s hs
      obtain ⟨_, hctx, _, _⟩ := store_default_inv (W := staticWorld inp.t inp.env inp.context inp.context.known) (env := inp.env) hs
      have hgen : s.generation = none := (store_default_spec hs).2.2.2
      exact Or.inl ⟨hgen, fun W' ev' => ⟨(store_default_inv (W := W') (env := ev') hs).1,
        fun lid => by rw [hctx]; rfl⟩⟩
    obtain ⟨pb, tBase, hpb2, _, hpbJobs, hpbD, hpbNM, hpbNames, hpbKeys, hpbEnvOK,
      hdecls2, hnm2, hni2, hcc2, hcnE2, hckE2, hnt2, hE2Fn,
      hvw2, htr2, _, hctx2, hgen2, hchk2,
      hokB, hlwB, _, htnB, htmB, htlB, hcnB, hcmB, hclB, hllB,
      hok2, hlw2, hinst2, hcn2, hcm2, hcl2, hst2Pool, hWrk2⟩ :=
      submit_jobs_ok (inp := { inp1 with transaction_failed := true })
        (inp' := { inp2 with transaction_failed := true })
        hPool hArcGetMut Pstore hDefPstore (fun s hs => hStores s (hStores1Mem s hs))
        hok1 hlw1 hinst1 hnt1 hsubJ
    have hE2 : EnvOK inp2.t inp2.env inp2.context rows := by
      have h1 : EnvOK inp1.t inp1.env inp1.context rows := by rw [hctx1]; exact hE1
      have h2 := hE2Fn inp1.context rows h1
      rw [hctx2]; exact h2
    have hok2' : StoreOK inp2.t.u.levels inp2.t.scope := hok2
    have hlw2' : LevelArenaWF inp2.t.u.levels := hlw2
    have hinst2' : InstOK inp2.t := hinst2
    have hnt2' : FlushNameTablesOK inp2.env := hnt2
    obtain ⟨_, _, _, hvw3, htr3, _, hctx3, hgen3, hchk3, hok3, hlw3, hinst3, _, _,
      hcn3, hcm3, hcl3, hdecls3, hnm3, hni3, hcc3, hcnE3, hckE3, hnt3, hE3, hst3⟩ :=
      finish_framing hMapErrOk hok2' hlw2' hinst2' hnt2' hE2 hfin2
    have hcn' : ∀ k, arenaCell inp'.t.scope.nodes k = arenaCell inp.t.scope.nodes k :=
      fun k => (hcn3 k).trans ((hcn2 k).trans (hcn1 k))
    have hcm' : ∀ k, arenaCell inp'.t.scope.«meta» k = arenaCell inp.t.scope.«meta» k :=
      fun k => (hcm3 k).trans ((hcm2 k).trans (hcm1 k))
    have hcl' : ∀ k, arenaCell inp'.t.u.levels k = arenaCell inp.t.u.levels k :=
      fun k => (hcl3 k).trans ((hcl2 k).trans (hcl1 k))
    have hcnE' : ∀ k, arenaCell inp'.env.names k = arenaCell inp.env.names k :=
      fun k => (hcnE3 k).trans ((hcnE2 k).trans (hcnE1 k))
    have hckE' : ∀ k, arenaCell inp'.env.name_keys k = arenaCell inp.env.name_keys k :=
      fun k => (hckE3 k).trans ((hckE2 k).trans (hckE1 k))
    have hdecls' : inp'.env.decls = inp.env.decls := hdecls3.trans (hdecls2.trans hdecls1)
    have hnm' : inp'.env.name_map = inp.env.name_map := hnm3.trans (hnm2.trans hnm1)
    have hni' : inp'.env.name_intern = inp.env.name_intern := hni3.trans (hni2.trans hni1)
    have hcc' : inp'.env.checking_cache = inp.env.checking_cache := hcc3.trans (hcc2.trans hcc1)
    have hctx' : inp'.context = inp.context := hctx3.trans (hctx2.trans hctx1)
    have hgen' : inp'.generations = inp.generations := hgen3.trans (hgen2.trans hgen1)
    have hE' : EnvOK inp'.t inp'.env inp'.context rows := by rw [hctx3]; exact hE3
    have hpb2' : inp2.pending_batch = some pb := hpb2
    have hpbJobsInp : pb.jobs.val = inp.jobs.val := by rw [hpbJobs, hjb1]
    have hpbNamesInp : ∀ k, arenaCell pb.env.names k = arenaCell inp.env.names k :=
      fun k => (hpbNames k).trans (hcnE1 k)
    have hpbKeysInp : ∀ k, arenaCell pb.env.name_keys k = arenaCell inp.env.name_keys k :=
      fun k => (hpbKeys k).trans (hckE1 k)
    have hcnBInp : ∀ k, arenaCell tBase.scope.nodes k = arenaCell inp.t.scope.nodes k :=
      fun k => (hcnB k).trans (hcn1 k)
    have hclBInp : ∀ k, arenaCell tBase.u.levels k = arenaCell inp.t.u.levels k :=
      fun k => (hclB k).trans (hcl1 k)
    have hLenE1 : arenaLen inp1.env.names = arenaLen inp.env.names :=
      hLenFromCells hE.namesWF hE1.namesWF hcnE1
    have hknPb : ∀ job ∈ pb.jobs.val, nbe.Known.new pb.env job.context = Result.ok (knOf job.context) := by
      intro job hmem; rw [hpbJobsInp] at hmem
      unfold nbe.Known.new synthetic.known
      simp only [(hJobsDeadCtx job hmem).1, Bool.false_eq_true, ↓reduceIte]; rfl
    have hdeadPb : ∀ job ∈ pb.jobs.val, job.context.live = false → KnownOK pb.env job.context job.context.known := by
      intro job hmem hcl; rw [hpbJobsInp] at hmem
      intro slot text hsm
      have h0 := hJobsDead job hmem slot text hsm
      unfold synthetic.resolve at h0 ⊢
      simp only [hcl, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
    have hSafePb : ∀ job ∈ pb.jobs.val, job.decl.unsafe_ = false := by
      intro job hmem; rw [hpbJobsInp] at hmem; exact hJobsSafe job hmem
    have hGenUniqPb : ∀ j1 ∈ pb.jobs.val, ∀ j2 ∈ pb.jobs.val,
        j1.context.generation = j2.context.generation → j1.context = j2.context := by
      intro j1 h1 j2 h2; rw [hpbJobsInp] at h1 h2; exact hJobsGenUniq j1 h1 j2 h2
    have hEnvOKPbOfDead : ∀ (ctx : synthetic.Context), EnvOK inp.t inp.env ctx rows →
        EnvOK tBase pb.env ctx rows := fun ctx hEc => by
      have hE1c : EnvOK inp1.t inp1.env ctx rows :=
        envOK_of_cells_eq_bridge hEc hdecls1 hnm1 hcc1 hE1.namesWF hLenE1 hcnE1 hcn1 hll1
      have hEBc : EnvOK tBase inp1.env ctx rows :=
        envOK_of_cells_eq_bridge hE1c rfl rfl rfl hE1.namesWF rfl (fun _ => rfl) hcnB hllB
      exact hpbEnvOK tBase ctx rows hEBc
    have hBaseOKPb : ∀ job ∈ pb.jobs.val,
        job.context.live = false ∧
        EnvOK tBase pb.env job.context rows ∧
        ∀ n, (staticWorld tBase pb.env job.context (knOf job.context)).authorized n →
          (∀ z, (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_zero = some z →
            (staticWorld tBase pb.env job.context (knOf job.context)).ReservedSafe
              (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_zero z) ∧
          (∀ s, (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_succ = some s →
            (staticWorld tBase pb.env job.context (knOf job.context)).ReservedSafe
              (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_succ s) := by
      intro job hmem; rw [hpbJobsInp] at hmem
      have hEjob := hEnvOKPbOfDead job.context (hJobsEnv job hmem)
      have hWjobEq := staticWorld_congr_env_cells_bridge (kn := knOf job.context) (hJobsDeadCtx job hmem).1
        (hJobsEnv job hmem) hEjob hcnBInp hclBInp hpbNamesInp hpbKeysInp
      rw [hWjobEq]; exact ⟨(hJobsDeadCtx job hmem).1, hEjob, hJobsAuth job hmem⟩
    have hWorkersPb : ∀ d ∈ inp2.pending.val, ∀ res,
        parse.checkers.Handle.wait d.handle = Result.ok (.Ok res) →
        ∃ (T0 : Type) (RangesInst : parse.Ranges T0) (terms : term.Terms) (st : nbe.Store)
          (ranges : T0) (okFlag : Bool),
          BatchWorkerInv pb tBase knOf terms st ∧
          parse.worker_entry RangesInst terms pb.env st pb.jobs.slice pb.order.slice ranges
            pb.store_budget = Result.ok (res, okFlag) := by
      intro d hd res hwait
      obtain ⟨T0, RangesInst, terms, st, ranges, okFlag, hPst, hokC, hlwC, hinstC,
        hpnc, hpmc, hplc, _, _, _, hbnc, hbmc, hblc, hcnC, hcmC, hclC, hentry⟩ := hWrk2 d hd res hwait
      refine ⟨T0, RangesInst, terms, st, ranges, okFlag,
        batchWorkerInv_of_fork hokC hlwC hinstC hpnc hpmc hplc hbnc hbmc hblc hcnC hcmC hclC ?_ ?_, hentry⟩
      · intro hnone W'
        rcases hPst with ⟨_, hNone⟩ | ⟨_, _, hsome, _⟩
        · exact hNone W' pb.env
        · rw [hnone] at hsome; cases hsome
      · intro gen hgs job hmem hgen
        rcases hPst with ⟨hnone, _⟩ | ⟨ctx, G, hsome, hclive, _, _, hcjb, _, hcE, hcinv, hcloc⟩
        · rw [hnone] at hgs; cases hgs
        · rw [hsome] at hgs; cases Option.some.inj hgs
          have hctxEq : job.context = ctx := hcjb job (by rw [← hpbJobsInp]; exact hmem) hgen
          rw [hctxEq]
          have hEctxB : EnvOK tBase pb.env ctx rows := hEnvOKPbOfDead ctx hcE
          have hllC : arenaLen terms.u.levels = arenaLen tBase.u.levels :=
            hLenFromCells hlwB.mem hlwC.mem hclC
          have hEctxT : EnvOK terms pb.env ctx rows :=
            envOK_of_cells_eq_bridge hEctxB rfl rfl rfl hEctxB.namesWF rfl (fun _ => rfl) hcnC hllC
          have hWT := staticWorld_congr_env_cells_bridge (kn := ctx.known) hclive hcE hEctxT
            (fun k => (hcnC k).trans (hcnBInp k)) (fun k => (hclC k).trans (hclBInp k)) hpbNamesInp hpbKeysInp
          exact ⟨G, by rw [hWT]; exact storeInv_of_rows_extend_bridge hcinv hcE hEctxT (fun _ _ h0 => h0), hcloc⟩
    refine ⟨htf0, htf', hjb', hpd', hpb', hvw3.trans (hvw2.trans hvw1), htr3.trans (htr2.trans htr1), hctx',
      hgen', hchk3.trans (hchk2.trans hchk1), hok3, hlw3, hinst3, hcn', hcm', hcl',
      hdecls', hnm', hni', hcc', hcnE', hckE', NameTablesOK.of_flush hnt3 hnt hni' hckE', hE', ?_, ?_⟩
    · -- Store pool preservation for non-reserved batches:
      have hPoolTransport : ∀ s, StorePoolEntryOK inp rows s → StorePoolEntryOK inp' rows s := by
        intro s hs0
        rcases hs0 with ⟨hgn, hinv⟩ | ⟨ctx, G, hgs, hclive, hcgen, hcctx, hcjb, hckn, hcE, hcinv, hcloc⟩
        · exact .inl ⟨hgn, hinv⟩
        · refine .inr ⟨ctx, G, hgs, hclive, (by rw [hgen']; exact hcgen),
            (by rw [hctx']; exact hcctx), (fun j hj => by rw [hjb'] at hj; cases hj),
            (fun slot text hsm => by
              have h0 := hckn slot text hsm
              unfold synthetic.resolve at h0 ⊢
              simp only [hclive, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0), ?_, ?_, hcloc⟩
          · exact envOK_of_cells_eq_bridge hcE hdecls' hnm' hcc' hE'.namesWF
              (hLenFromCells hE.namesWF hE'.namesWF hcnE') hcnE' hcn' (hLenFromCells hlw.mem hlw3.mem hcl')
          · have hE'c : EnvOK inp'.t inp'.env ctx rows :=
              envOK_of_cells_eq_bridge hcE hdecls' hnm' hcc' hE'.namesWF
                (hLenFromCells hE.namesWF hE'.namesWF hcnE') hcnE' hcn' (hLenFromCells hlw.mem hlw3.mem hcl')
            have hWeq := staticWorld_congr_env_cells_bridge (kn := ctx.known) hclive hcE hE'c hcn' hcl' hcnE' hckE'
            rw [hWeq]
            exact storeInv_of_rows_extend_bridge hcinv hcE hE'c (fun _ _ h0 => h0)
      intro hNonRes s hs
      rcases hst3 s hs with hs2 | ⟨d, hd, lr, pan, cov, hwait⟩
      · exact hPoolTransport s (hst2Pool s hs2)
      · have hValEqPb : ∀ (t0 : term.Terms) (job : parse.Job) (t1 : term.Terms),
            job ∈ pb.jobs.val → builtins.validate t0 pb.env job.context job.decl = Result.ok (.Ok (), t1) →
            t1 = t0 := by
          intro t0 job t1 hmem hv; rw [hpbJobsInp] at hmem
          have hNwf : InMemoryArenaWF pb.env.names := (hBaseOKPb job (by rw [hpbJobsInp]; exact hmem)).2.1.namesWF
          refine builtins_validate_nonreserved_eq ?_ hNwf hv
          rcases hNonRes job hmem with ⟨v, h0, hk⟩ | hk | ⟨hk, hnm⟩
          · exact .inl ⟨v, h0, hk⟩
          · exact .inr (.inl hk)
          · exact .inr (.inr ⟨hk, fun str hs => hnm str (by rw [← hpbNamesInp]; exact hs)⟩)
        obtain ⟨T0, RangesInst, terms, stInit, ranges, okFlag, hPst, hokC, hlwC, hinstC,
          hpnc, hpmc, hplc, _, _, _, hbnc, hbmc, hblc, hcnC, hcmC, hclC, hentry⟩ := hWrk2 d hd _ hwait
        have hIinit : BatchWorkerInv pb tBase knOf terms stInit := by
          refine batchWorkerInv_of_fork hokC hlwC hinstC hpnc hpmc hplc hbnc hbmc hblc hcnC hcmC hclC ?_ ?_
          · intro hnone W'
            rcases hPst with ⟨_, hNone⟩ | ⟨_, _, hsome, _⟩
            · exact hNone W' pb.env
            · rw [hnone] at hsome; cases hsome
          · intro gen hgs job hmem hgen
            rcases hPst with ⟨hnone, _⟩ | ⟨ctx, G, hsome, hclive, _, _, hcjb, _, hcE, hcinv, hcloc⟩
            · rw [hnone] at hgs; cases hgs
            · rw [hsome] at hgs; cases Option.some.inj hgs
              have hctxEq : job.context = ctx := hcjb job (by rw [← hpbJobsInp]; exact hmem) hgen
              rw [hctxEq]
              have hEctxB : EnvOK tBase pb.env ctx rows := hEnvOKPbOfDead ctx hcE
              have hllC : arenaLen terms.u.levels = arenaLen tBase.u.levels :=
                hLenFromCells hlwB.mem hlwC.mem hclC
              have hEctxT : EnvOK terms pb.env ctx rows :=
                envOK_of_cells_eq_bridge hEctxB rfl rfl rfl hEctxB.namesWF rfl (fun _ => rfl) hcnC hllC
              have hWT := staticWorld_congr_env_cells_bridge (kn := ctx.known) hclive hcE hEctxT
                (fun k => (hcnC k).trans (hcnBInp k)) (fun k => (hclC k).trans (hclBInp k)) hpbNamesInp hpbKeysInp
              exact ⟨G, by rw [hWT]; exact storeInv_of_rows_extend_bridge hcinv hcE hEctxT (fun _ _ h0 => h0), hcloc⟩
        let Ipool : term.Terms → nbe.Store → Prop := fun t st =>
          BatchWorkerInv pb tBase knOf t st ∧
          (StorePoolEntryOK inp rows st ∨ ∃ job ∈ pb.jobs.val, st.generation = some job.context.generation)
        have hStepC := batchWorkerInv_step_cert ⟨htnB, htmB, htlB⟩ hknPb hdeadPb hSafePb hGenUniqPb hValEqPb hBaseOKPb hokB hlwB
        obtain ⟨tFin, hIfin, hPstOrJob⟩ := worker_entry_inv_bridge RangesInst hCatch Ipool
          ⟨hIinit, .inl hPst⟩
          (fun base hbase t0 t1 st0 st1 job bud0 bud1 hI0 hmem hchk =>
            let ⟨hInv1, hGen1⟩ := hStepC terms stInit base hIinit hbase t0 t1 st0 st1 job bud0 bud1 hI0.1 hmem hchk
            ⟨hInv1, .inr ⟨job, hmem, hGen1⟩⟩)
          hentry
        rcases hPstOrJob with hPstFin | ⟨job, hmemPb, hsg⟩
        · exact hPoolTransport s hPstFin
        · obtain ⟨hokF, hlwF, _, _, _, _, _, _, _, hcnF, _, hclF, _, hstFSome⟩ := hIfin
          have hmemInp : job ∈ inp.jobs.val := by rw [← hpbJobsInp]; exact hmemPb
          obtain ⟨G, hinvF, hfrF⟩ := hstFSome job.context.generation hsg job hmemPb rfl
          obtain ⟨hjcLive, hjcLe, hjcEq⟩ := hJobsDeadCtx job hmemInp
          have hE'job : EnvOK inp'.t inp'.env job.context rows :=
            envOK_of_cells_eq_bridge (hJobsEnv job hmemInp) hdecls' hnm' hcc' hE'.namesWF
              (hLenFromCells hE.namesWF hE'.namesWF hcnE') hcnE' hcn' (hLenFromCells hlw.mem hlw3.mem hcl')
          have hEF : EnvOK tFin pb.env job.context rows :=
            (hBaseOKPb job hmemPb).2.1.grow (fun k v hv => by rw [hcnF]; exact hv) hlwB.mem hlwF.mem
              (fun k v hv => by rw [hclF]; exact hv)
          have hWFEq : staticWorld inp'.t inp'.env job.context job.context.known =
              staticWorld tFin pb.env job.context (knOf job.context) := by
            have h1 := staticWorld_congr_env_cells_bridge (kn := knOf job.context) hjcLive
              (hJobsEnv job hmemInp) hEF (fun k => (hcnF k).trans (hcnBInp k))
              (fun k => (hclF k).trans (hclBInp k)) hpbNamesInp hpbKeysInp
            have h2 := staticWorld_congr_env_cells_bridge (kn := knOf job.context) hjcLive
              (hJobsEnv job hmemInp) hE'job hcn' hcl' hcnE' hckE'
            exact h2.trans h1.symm
          refine .inr ⟨job.context, G, hsg, hjcLive, (by rw [hgen']; exact hjcLe),
            (by rw [hctx']; exact hjcEq), (fun j hj => by rw [hjb'] at hj; cases hj),
            (fun slot text hsm => by
              have h0 := hJobsDead job hmemInp slot text hsm
              unfold synthetic.resolve at h0 ⊢
              simp only [hjcLive, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0),
            hE'job, (by rw [hWFEq]; exact storeInv_of_rows_extend_bridge hinvF hEF hE'job (fun _ _ h0 => h0)), hfrF⟩
    · -- Unconditional `DeclDerivesCert` for EVERY job (including prelude reserved axioms!):
      have hInitImp : ∀ t st, BatchWorkerInv pb tBase knOf t st → BatchWorkerInvExt pb tBase knOf t st := by
        intro t st ⟨hokT, hlwT, hinstT, hpnT, hpmT, hplT, hbnT, hbmT, hblT, hcnT, _, hclT, hNoneT, hSomeT⟩
        exact ⟨hokT, hlwT, hinstT, hbnT, hbmT, hblT, hpnT, hpmT, hplT,
          (fun k v hv => by rw [hcnT]; exact hv), (fun k v hv => by rw [hclT]; exact hv), hNoneT, hSomeT⟩
      have hStepExt := batchWorkerInvExt_step ⟨htnB, htmB, htlB⟩ hknPb hdeadPb hSafePb hGenUniqPb hBaseOKPb hokB hlwB
      have hAllChk := finish_workers_all_jobs_checked_ext
        (BatchWorkerInv pb tBase knOf) (BatchWorkerInvExt pb tBase knOf) hInitImp
        hMapErr1 hCatch hStepExt hWorkersPb hpb2' hfin2
      intro idx hidx
      have hidxPb : idx < pb.jobs.val.length := by rw [hpbJobsInp]; exact hidx
      obtain ⟨job, t0, st0, storeMid, tVal, tChk, stChk, hI0, hjobAt, hfc, hval, hcd⟩ := hAllChk idx hidxPb
      have hjobEq : job = inp.jobs.val[idx]'hidx := by
        have h1 : pb.jobs.val[idx]? = some (inp.jobs.val[idx]'hidx) := by
          rw [hpbJobsInp]; exact List.getElem?_eq_getElem hidx
        rw [hjobAt] at h1; exact Option.some.inj h1
      have hmemPb : job ∈ pb.jobs.val := List.mem_of_getElem? hjobAt
      have hmemInp : job ∈ inp.jobs.val := by rw [← hpbJobsInp]; exact hmemPb
      obtain ⟨hok0, hlw0, hinst0, _, _, _, _, _, _, hxN0, hxL0, hst0None, hst0Some⟩ := hI0
      obtain ⟨hliveJ, hEBase, hAuthBase⟩ := hBaseOKPb job hmemPb
      have hE0 : EnvOK t0 pb.env job.context rows :=
        hEBase.grow hxN0 hlwB.mem hlw0.mem hxL0
      obtain ⟨G1, hinv1, hfr1, _⟩ := store_for_context_from_inv
        (W := staticWorld t0 pb.env job.context (knOf job.context))
        (fun hnone => hst0None hnone _)
        (fun hsome => hst0Some _ hsome job hmemPb rfl) hfc
      have hExtVal : TermsPrivExt t0 tVal := builtins_validate_priv_ext hok0 hlw0 hinst0 hval
      have hxNVal : ArenaExtends tBase.scope.nodes tVal.scope.nodes :=
        fun k v hv => hExtVal.nodesExt k v (hxN0 k v hv)
      have hxLVal : ArenaExtends tBase.u.levels tVal.u.levels :=
        fun k v hv => hExtVal.levelsExt k v (hxL0 k v hv)
      have hinv1Val : StoreInv (staticWorld tVal pb.env job.context (knOf job.context)) G1 storeMid pb.env :=
        StoreInv.mono_world (staticWorld_extends_of_priv_ext hExtVal hok0 hlw0 hE0) hinv1
      have hEVal : EnvOK tVal pb.env job.context rows :=
        hEBase.grow hxNVal hlwB.mem hExtVal.2.1.mem hxLVal
      have hAuthVal := authorized_transport_priv_ext hokB hlwB hEBase hxNVal hxLVal hAuthBase
      obtain ⟨_, _, _, _, _, _, hCertVal⟩ :=
        check_declaration_derives_cert (hknPb job hmemPb) hExtVal.1 hExtVal.2.1 hEVal (hdeadPb job hmemPb)
          hAuthVal hinv1Val hfr1 (hSafePb job hmemPb) hcd
      obtain ⟨Δ, τ, u, hnl, huns, hps, hInf, hWhnf, hthm, hChk⟩ := hCertVal
      have hLoc0 : LocalsInBase (arenaLen tBase.scope.nodes) Δ := fun lid l hl => by
        rw [hnl lid] at hl; cases hl
      have hLenBaseNodes : arenaLen tBase.scope.nodes = arenaLen inp.t.scope.nodes :=
        hLenFromCells hok.terms.nodesWF hokB.terms.nodesWF hcnBInp
      have hTyLt : job.decl.ty.val < arenaLen tBase.scope.nodes := by
        rw [hLenBaseNodes]; exact (hJobsInBounds job hmemInp).1
      have hValLt : ∀ v, job.value = some v → v.val < arenaLen tBase.scope.nodes := by
        intro v hv; rw [hLenBaseNodes]; exact (hJobsInBounds job hmemInp).2 v hv
      obtain ⟨hInfB, hτB⟩ := derives_restrict_arenas hokB hlwB hEBase hxNVal hxLVal hInf hLoc0 ⟨trivial, hTyLt⟩
      obtain ⟨hWhnfB, _⟩ := derives_restrict_arenas hokB hlwB hEBase hxNVal hxLVal hWhnf hLoc0 hτB
      have hChkB : ∀ v, job.value = some v →
          Derives (staticWorld tBase pb.env job.context (knOf job.context)) Δ
            (.checkValue true CEnv.empty v job.decl.ty) := fun v hv =>
        (derives_restrict_arenas hokB hlwB hEBase hxNVal hxLVal (hChk v hv) hLoc0 ⟨trivial, hValLt v hv, hTyLt⟩).1
      have hE'job : EnvOK inp'.t inp'.env job.context rows :=
        envOK_of_cells_eq_bridge (hJobsEnv job hmemInp) hdecls' hnm' hcc' hE'.namesWF
          (hLenFromCells hE.namesWF hE'.namesWF hcnE') hcnE' hcn' (hLenFromCells hlw.mem hlw3.mem hcl')
      have hWBaseEq : staticWorld tBase pb.env job.context (knOf job.context) =
          staticWorld inp'.t inp'.env job.context job.context.known := by
        have h1 := staticWorld_congr_env_cells_bridge (kn := knOf job.context) hliveJ
          (hJobsEnv job hmemInp) hEBase hcnBInp hclBInp hpbNamesInp hpbKeysInp
        have h2 := staticWorld_congr_env_cells_bridge (kn := knOf job.context) hliveJ
          (hJobsEnv job hmemInp) hE'job hcn' hcl' hcnE' hckE'
        exact h1.trans h2.symm
      rw [hWBaseEq] at hInfB hWhnfB hChkB
      rw [← hjobEq]
      exact ⟨Δ, τ, u, hnl, huns, hps, hInfB, hWhnfB, hthm, hChkB⟩

/-! ### 2. Post-Batch → Pre-Declaration `DeclDerivesCert` Strengthening -/

/-- Strengthen a `DeclDerivesCert` from a post-install/post-batch world `W` down to a
pre-declaration world `W₀` satisfying `WorldSubClosed W₀ W S_new` and `KnownClean W₀ S_new`,
whenever `d.ty` (and `value` if present) only references declarations outside `S_new`. -/
theorem declDerivesCert_strengthen {W₀ W : World} {S_new : U32 → Bool}
    {d : env.Decl} {value : Option U32} {thm : Bool}
    (hSub : WorldSubClosed W₀ W S_new)
    (hKnown : KnownClean W₀ S_new)
    (hCert : DeclDerivesCert W d value thm)
    (hTyClean : CleanTerm W₀ S_new (fun _ => False) d.ty)
    (hValClean : ∀ v, value = some v → CleanTerm W₀ S_new (fun _ => False) v) :
    DeclDerivesCert W₀ d value thm := by
  obtain ⟨Δ, τ, u, hnl, huns, hps, hInf, hWhnf, hthm, hChk⟩ := hCert
  have hLocSub : LocalsSubClosed W₀ S_new (fun _ => False) Δ Δ :=
    { depth_eq := rfl
      params_eq := rfl
      scope_eq := rfl
      unsafe_eq := rfl
      partial_eq := rfl
      context_eq := rfl
      index_closed := fun lid l h _ => (by rw [hnl lid] at h; cases h)
      clean_ty := fun lid l h _ => (by rw [hnl lid] at h; cases h)
      clean_val := fun lid l _ h _ _ => (by rw [hnl lid] at h; cases h) }
  have hEmptyClean : ∀ e, CleanEnvFor W₀ S_new (fun _ => False) e CEnv.empty := fun _ => trivial
  obtain ⟨cτ, hInf₀⟩ :=
    derives_strengthen_stage1 hSub hKnown hInf hLocSub ⟨hEmptyClean d.ty, hTyClean⟩
  obtain ⟨_, hWhnf₀⟩ :=
    derives_strengthen_stage1 hSub hKnown hWhnf hLocSub cτ
  refine ⟨Δ, maskVal W₀ S_new (fun _ => False) τ, u, hnl, huns, hps, ?_, ?_, hthm, ?_⟩
  · simpa [maskForm, maskEnv, maskCells, CEnv.empty] using hInf₀
  · simpa [maskForm, maskVal] using hWhnf₀
  · intro v hv
    obtain ⟨_, hChk₀⟩ :=
      derives_strengthen_stage1 hSub hKnown (hChk v hv) hLocSub
        ⟨hEmptyClean v, hEmptyClean d.ty, hValClean v hv, hTyClean⟩
    simpa [maskForm, maskEnv, maskCells, CEnv.empty] using hChk₀

/-! ### 3. `parse.Input` State Projection and `parse.Input.new` Seed Construction -/

/-- Settled physical state of an actual Rust `parse.Input` session paired with its generation
spelling map `g`, occurrence resolution map `resOcc`, and `Eq`/`Quot`/`Quot.mk` anchor metadata. -/
structure RustRawState where
  inp : parse.Input
  g : GenContextC
  resOcc : U32 → Option Occurrence
  eqAt : U32 → Occurrence → Prop := fun _ _ => False
  quotAt : U32 → Occurrence → U32 → Occurrence → Prop := fun _ _ _ _ => False
  quotMkAt : U32 → Occurrence → U32 → Occurrence → Prop := fun _ _ _ _ => False

/-- Project a concrete `RustRawState` to the abstract `RawState` consumed by `RawOpTrace` and
Theorems II.A / II.B. -/
noncomputable def RustRawState.toRawState (S : RustRawState) : RawState where
  W := staticWorld S.inp.t S.inp.env S.inp.context S.inp.context.known
  g := S.g
  nodes := arenaCell S.inp.t.scope.nodes
  srcLevels := arenaCell S.inp.t.u.levels
  resOcc := S.resOcc
  eqAt := S.eqAt
  quotAt := S.quotAt
  quotMkAt := S.quotMkAt

/-- Initial `RustRawState` right after `parse.Input.new threads = Result.ok inp`. -/
def RustRawState.ofNew (inp : parse.Input) : RustRawState where
  inp := inp
  g := emptyGen
  resOcc := fun _ => none
  eqAt := fun _ _ => False
  quotAt := fun _ _ _ _ => False
  quotMkAt := fun _ _ _ _ => False

private theorem staticWorld_decl_none_of_empty {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known}
    (hE : EnvOK t ev ctx (fun _ => none)) (n : U32) :
    (staticWorld t ev ctx kn).decl n = none := by
  unfold staticWorld
  dsimp only
  split
  · rename_i h
    obtain ⟨d, hd⟩ := h
    obtain ⟨r, hget, hd⟩ := bind_eq_ok hd
    cases r with
    | Ok v =>
      have hv := core.result.Result.Ok.inj (Result.ok_injective hd)
      subst hv
      have hnone := (env_get_rows hE.table n v).mp hget
      cases hnone
    | Err _ =>
      obtain ⟨_, _, hd⟩ := bind_eq_ok hd; cases Result.ok_injective hd
  · rfl

/-- Construct `SeedData` directly from a real `parse.Input.new threads = Result.ok inp` call. -/
noncomputable def input_new_seed
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input}
    (hnew : parse.Input.new threads = Result.ok inp) :
    SeedData (RustRawState.ofNew inp).toRawState := by
  have hlive : inp.context.live = false := by
    unfold parse.Input.new at hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨c, hc, hnew⟩ := bind_eq_ok hnew
    simp only [lift, alloc.sync.Arc.new, bind_ok] at hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    cases Result.ok_injective hnew
    unfold synthetic.Context.new at hc
    obtain ⟨_, _, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc; rfl
  have hkn : nbe.Known.new inp.env inp.context = Result.ok inp.context.known := by
    unfold nbe.Known.new synthetic.known
    simp only [hlive, Bool.false_eq_true, ↓reduceIte]
  have hEnt := input_new_entry_sound (K := fun _ => True) hnew hkn
  have hWA := hEnt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNodesEq : (initLogicalWorld inputNewSrcLevels).nodes = arenaCell inp.t.scope.nodes :=
    hEnt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLvlsEq : (initLogicalWorld inputNewSrcLevels).srcLevels = arenaCell inp.t.u.levels :=
    hEnt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAg : WorldAgreesC (RustRawState.ofNew inp).toRawState.W emptyGen (fun _ => True)
      (LogicalWorld.mk punitSigs punitEnv punitEnv_wf .refl emptyBinding
        (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels) List.nil .nil false false) := by
    rw [← hNodesEq, ← hLvlsEq]
    exact hWA
  exact
    { ζ₀ := punitSigs
      E₀ := punitEnv
      hE₀ := punitEnv_wf
      preSeed := .refl
      B₀ := emptyBinding
      hAgrees := hAg
      hPropStable := propProjMotiveOKStable_punit
      hSupportEq := by funext sp; simp [emptyBinding, supportOf, RustRawState.toRawState, RustRawState.ofNew, emptyGen]
      hResOcc := fun n occ => by simp [emptyBinding, RustRawState.toRawState, RustRawState.ofNew]
      hCoordDom := fun _ _ h => by cases h
      hQuotCoord := fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
      hEqAt := fun _ _ h => h.elim
      hQuotAt := fun _ _ _ _ h => h.elim
      hQuotMkAt := fun _ _ _ _ h => h.elim }

/-- Construct `RestrictedSeed (input_new_seed hnew) Keep` directly from `parse.Input.new`. -/
noncomputable def input_new_restrictedSeed
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input}
    (hnew : parse.Input.new threads = Result.ok inp)
    (Keep : Occurrence → Bool) :
    RestrictedSeed (input_new_seed hnew) Keep := by
  have hlive : inp.context.live = false := by
    unfold parse.Input.new at hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨c, hc, hnew⟩ := bind_eq_ok hnew
    simp only [lift, alloc.sync.Arc.new, bind_ok] at hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    cases Result.ok_injective hnew
    unfold synthetic.Context.new at hc
    obtain ⟨_, _, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc; rfl
  have hkn : nbe.Known.new inp.env inp.context = Result.ok inp.context.known := by
    unfold nbe.Known.new synthetic.known
    simp only [hlive, Bool.false_eq_true, ↓reduceIte]
  have hEnt := input_new_entry_sound (K := fun _ => True) hnew hkn
  have hE0 : EnvOK inp.t inp.env inp.context (fun _ => none) :=
    hEnt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDeclNone : ∀ n, (RustRawState.ofNew inp).toRawState.W.decl n = none :=
    staticWorld_decl_none_of_empty hE0
  have hMaskEq : maskWorld (RustRawState.ofNew inp).toRawState.W
      (dropOfKeep (RustRawState.ofNew inp).toRawState.resOcc Keep) =
      (RustRawState.ofNew inp).toRawState.W := by
    cases hW : (RustRawState.ofNew inp).toRawState.W with
    | mk nd sl lv dc kn no au =>
      unfold maskWorld
      congr 1; funext n
      have hdn : dc n = none := by
        have := hDeclNone n; rw [hW] at this; exact this
      split <;> [exact hdn.symm; rfl]
  exact
    { ζ₀' := punitSigs
      E₀' := punitEnv
      hE₀' := punitEnv_wf
      preSeed' := .refl
      ι₀ := .keep .nil
      B₀' := emptyBinding
      hSub₀ := .keep .nil (by simp [entryMapHead])
      hBMap₀ := by
        refine ⟨rfl, ?_, ?_, ?_⟩
        · intro _ _ _ h _; cases h
        · intro _ _ _ h; cases h
        · intro _ _ _ h _; cases h
      hAgrees' := by rw [hMaskEq]; exact (input_new_seed hnew).hAgrees
      hPropStable' := propProjMotiveOKStable_punit
      hSupportEq' := by
        rw [hMaskEq]; exact (input_new_seed hnew).hSupportEq
      hResKeep := fun _ _ => by simp [input_new_seed, emptyBinding]
      hCoordMap := fun _ _ h => by cases h
      hCoordDom' := fun _ _ h => by cases h
      hDecorInj := fun _ _ h => by cases h
      hEqAt' := fun _ _ h _ => h.elim
      hQuotAt' := fun _ _ _ _ h _ => h.elim
      hQuotMkAt' := fun _ _ _ _ h _ => h.elim }


/-! ### 4. Physical Settled Invariant, Real Rust `parse.Input` Operational Trace & Headline Theorem -/

private theorem staticWorld_decl_of_rows {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows) (n : U32) :
    (staticWorld t ev ctx kn).decl n = (rows n).map declInfo := by
  unfold staticWorld; dsimp only
  cases hr : rows n with
  | none =>
    split
    · rename_i hex
      obtain ⟨d, hd⟩ := hex
      obtain ⟨r, hget, hd⟩ := bind_eq_ok hd
      cases r with
      | Ok v =>
        have hv := core.result.Result.Ok.inj (Result.ok_injective hd); subst hv
        have hr' := (env_get_rows hE.table n v).mp hget
        rw [hr] at hr'; cases hr'
      | Err _ => obtain ⟨_, _, hd⟩ := bind_eq_ok hd; cases Result.ok_injective hd
    · rfl
  | some d =>
    have hget := (env_get_rows hE.table n d).mpr hr
    have hex : ∃ d', (do
        let r ← env.Environment.get ev n
        match r with
        | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
        | core.result.Result.Err e => do
          let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
          Result.ok (core.result.Result.Err (T := env.Decl) e1)) = Result.ok (.Ok d') :=
      ⟨d, by rw [hget, bind_ok]⟩
    split
    · rename_i h
      simp only [Option.map_some]
      congr 1; congr 1
      have hspec := h.choose_spec
      obtain ⟨r, hg, hs⟩ := bind_eq_ok hspec
      rw [hget] at hg; cases Result.ok_injective hg
      exact (core.result.Result.Ok.inj (Result.ok_injective hs)).symm
    · rename_i h; exact (h hex).elim

private theorem natOp_eq_of_names_extends_at {ev0 ev1 : env.Environment}
    (hwf0 : InMemoryArenaWF ev0.names) (hwf1 : InMemoryArenaWF ev1.names)
    (hxNm : ArenaExtends ev0.names ev1.names)
    {n : U32} (hn : n.val < arenaLen ev0.names)
    (t0 t1 : term.Terms) (ctx0 ctx1 : synthetic.Context) (kn0 kn1 : nbe.Known) :
    (staticWorld t1 ev1 ctx1 kn1).natOp n = (staticWorld t0 ev0 ctx0 kn0).natOp n := by
  obtain ⟨s0, hs0⟩ := arenaCell_of_lt hwf0 hn
  have hIdxEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev1.names (UScalar.cast .Usize n) =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev0.names (UScalar.cast .Usize n) := by
    unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
    have hg0 : verified_arena.Arena.try_get ev0.names (UScalar.cast .Usize n) =
        Result.ok (arenaCell ev0.names (UScalar.cast .Usize n).val) := by
      rw [arena_try_get_eq_append _ hwf0, arenaCell_eq_append hwf0]
    have hg1 : verified_arena.Arena.try_get ev1.names (UScalar.cast .Usize n) =
        Result.ok (arenaCell ev1.names (UScalar.cast .Usize n).val) := by
      rw [arena_try_get_eq_append _ hwf1, arenaCell_eq_append hwf1]
    unfold verified_arena.Arena.try_get at hg0 hg1
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at hg0 hg1 ⊢
    rw [hg0, hg1]
    have hc0 : arenaCell ev0.names (UScalar.cast .Usize n).val = some s0 := by simpa using hs0
    rw [hc0, hxNm _ _ hc0]
  have hCond :
      (∃ op s, (do
        let a ← env.Environment.impl.names ev1
        let i ← lift (UScalar.cast .Usize n)
        let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
        Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧ nbe.nat_op s = Result.ok (some op)) ↔
      (∃ op s, (do
        let a ← env.Environment.impl.names ev0
        let i ← lift (UScalar.cast .Usize n)
        let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
        Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧ nbe.nat_op s = Result.ok (some op)) := by
    constructor <;> rintro ⟨op, s, hs, hnat⟩ <;> refine ⟨op, s, ?_, hnat⟩ <;>
      (obtain ⟨_, ha, hs⟩ := bind_eq_ok hs; cases Result.ok_injective ha
       obtain ⟨_, hi, hs⟩ := bind_eq_ok hs; cases Result.ok_injective hi
       obtain ⟨_, ha1, hs⟩ := bind_eq_ok hs)
    · rw [hIdxEq] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs
    · rw [← hIdxEq] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs
  unfold staticWorld; dsimp only
  split
  · rename_i h1
    split
    · rename_i h0
      obtain ⟨s1, hs1, hn1⟩ := h1.choose_spec
      obtain ⟨s0', hs0', hn0⟩ := h0.choose_spec
      obtain ⟨_, ha, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective ha
      obtain ⟨_, hi, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective hi
      obtain ⟨_, ha1, hs1⟩ := bind_eq_ok hs1
      obtain ⟨_, ha', hs0'⟩ := bind_eq_ok hs0'; cases Result.ok_injective ha'
      obtain ⟨_, hi', hs0'⟩ := bind_eq_ok hs0'; cases Result.ok_injective hi'
      obtain ⟨_, ha1', hs0'⟩ := bind_eq_ok hs0'
      rw [hIdxEq] at ha1; rw [ha1] at ha1'; cases Result.ok_injective ha1'
      rw [hs1] at hs0'; cases Result.ok_injective hs0'
      rw [hn1] at hn0; rw [Option.some.inj (Result.ok_injective hn0)]
    · rename_i h0; exact (h0 (hCond.mp h1)).elim
  · rename_i h1
    split
    · rename_i h0; exact (h1 (hCond.mpr h0)).elim
    · rfl

private theorem worldExtends_of_mono_bridge {t0 t1 : term.Terms} {ev0 ev1 : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows0 rows1 : U32 → Option env.Decl}
    (hlive : ctx.live = false)
    (hE0 : EnvOK t0 ev0 ctx rows0) (hE1 : EnvOK t1 ev1 ctx rows1)
    (hxN : ArenaExtends t0.scope.nodes t1.scope.nodes)
    (hxL : ArenaExtends t0.u.levels t1.u.levels)
    (hxNm : ArenaExtends ev0.names ev1.names)
    (hxK : ArenaExtends ev0.name_keys ev1.name_keys)
    (hSub : ∀ n d, rows0 n = some d → rows1 n = some d) :
    WorldExtends (staticWorld t0 ev0 ctx kn) (staticWorld t1 ev1 ctx kn) := by
  have hIdxMono : ∀ i v,
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev0.names i = Result.ok v →
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev1.names i = Result.ok v :=
    IndexExtends.of_extends hxNm
  have hNatMono : ∀ n op,
      (staticWorld t0 ev0 ctx kn).natOp n = some op →
      (staticWorld t1 ev1 ctx kn).natOp n = some op := by
    intro n op hnop
    unfold staticWorld at hnop ⊢; dsimp only at hnop ⊢
    split at hnop
    · rename_i h0
      have hEqOp : h0.choose = op := Option.some.inj hnop
      obtain ⟨s0, hs0, hn0⟩ := h0.choose_spec
      obtain ⟨_, ha, hs0⟩ := bind_eq_ok hs0; cases Result.ok_injective ha
      obtain ⟨_, hi, hs0⟩ := bind_eq_ok hs0; cases Result.ok_injective hi
      obtain ⟨a1, ha1, hs0⟩ := bind_eq_ok hs0
      have hs1 : (do
          let a ← env.Environment.impl.names ev1
          let i ← lift (UScalar.cast .Usize n)
          let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
          Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s0 := by
        rw [env.Environment.impl.names, bind_ok, lift, bind_ok, hIdxMono _ _ ha1, bind_ok]; exact hs0
      split
      · rename_i h1
        obtain ⟨s1, hs1', hn1⟩ := h1.choose_spec
        rw [hs1] at hs1'; cases Result.ok_injective hs1'
        rw [hn0] at hn1; rw [← Option.some.inj (Result.ok_injective hn1), hEqOp]
      · rename_i h1; exact (h1 ⟨h0.choose, s0, hs1, hn0⟩).elim
    · cases hnop
  refine
    { node := fun e nd h => hxN e.val nd h
      srcLevel := fun l lv h => hxL l.val lv h
      level := fun l u h => by
        have hev : LvlEval (arenaCell t0.u.levels) l u := by
          unfold staticWorld at h; dsimp only at h
          split at h
          · rename_i hex; cases Option.some.inj h; exact hex.choose_spec
          · cases h
        have hev1 : LvlEval (arenaCell t1.u.levels) l u := hev.mono hxL
        unfold staticWorld; dsimp only
        have hex : ∃ u', LvlEval (arenaCell t1.u.levels) l u' := ⟨u, hev1⟩
        simp only [hex, ↓reduceDIte]
        congr 1; exact LvlEval.functional hex.choose_spec hev1
      decl := fun n d hd => by
        rw [staticWorld_decl_of_rows hE0] at hd
        rw [staticWorld_decl_of_rows hE1]
        cases hr : rows0 n with
        | none => rw [hr] at hd; cases hd
        | some r =>
          rw [hr] at hd; simp only [Option.map_some] at hd
          rw [hSub n r hr]; exact hd
      known := rfl
      natOp := hNatMono
      authorized := fun n ⟨⟨op, s0, hs0, hn0⟩, hnm0⟩ => by
        obtain ⟨_, ha, hs0⟩ := bind_eq_ok hs0; cases Result.ok_injective ha
        obtain ⟨_, hi, hs0⟩ := bind_eq_ok hs0; cases Result.ok_injective hi
        obtain ⟨a1, ha1, hs0⟩ := bind_eq_ok hs0
        refine ⟨⟨op, s0, ?_, hn0⟩, ?_⟩
        · rw [env.Environment.impl.names, bind_ok, lift, bind_ok, hIdxMono _ _ ha1, bind_ok]; exact hs0
        · refine NativeMatch.mono hxN hxL (IndexExtends.of_extends hxK) (IndexExtends.of_extends hxNm)
            (fun text m h => by
              unfold synthetic.resolve at h ⊢
              simp only [hlive, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h)
            (fun m d hd => by
              have hr := hE0.table.map m
              rw [hd] at hr
              rw [hE1.table.map m, hSub m d (Result.ok_injective hr).symm]) hnm0 }

private theorem cTermNames_of_extends {N₁ N₂ : Nat → Option expr_ast.Node}
    (hx : ∀ k v, N₁ k = some v → N₂ k = some v) :
    ∀ {e : U32} {raw : RawTerm}, RawTermDenotes N₁ e raw →
      ∀ {m : U32}, CTermNames (fun x => N₂ x.val) e m → CTermNames (fun x => N₁ x.val) e m := by
  intro e raw hd
  induction hd with
  | bound h | free h | sort h | natLit h | strLit h =>
    intro m hc; have h2 := hx _ _ h
    cases hc <;> simp_all
  | const h =>
    intro m hc; have h2 := hx _ _ h
    cases hc with
    | const h' => rw [h2] at h'; cases h'; exact .const h
    | _ => simp_all
  | app h h1 h2 ih1 ih2 =>
    intro m hc; have h2' := hx _ _ h
    cases hc with
    | appL h' c' => rw [h2'] at h'; cases h'; exact .appL h (ih1 c')
    | appR h' c' => rw [h2'] at h'; cases h'; exact .appR h (ih2 c')
    | _ => simp_all
  | lam h h1 h2 ih1 ih2 =>
    intro m hc; have h2' := hx _ _ h
    cases hc with
    | lamDom h' c' => rw [h2'] at h'; cases h'; exact .lamDom h (ih1 c')
    | lamBody h' c' => rw [h2'] at h'; cases h'; exact .lamBody h (ih2 c')
    | _ => simp_all
  | pi h h1 h2 ih1 ih2 =>
    intro m hc; have h2' := hx _ _ h
    cases hc with
    | piDom h' c' => rw [h2'] at h'; cases h'; exact .piDom h (ih1 c')
    | piBody h' c' => rw [h2'] at h'; cases h'; exact .piBody h (ih2 c')
    | _ => simp_all
  | letE h h1 h2 h3 ih1 ih2 ih3 =>
    intro m hc; have h2' := hx _ _ h
    cases hc with
    | letTy h' c' => rw [h2'] at h'; cases h'; exact .letTy h (ih1 c')
    | letVal h' c' => rw [h2'] at h'; cases h'; exact .letVal h (ih2 c')
    | letBody h' c' => rw [h2'] at h'; cases h'; exact .letBody h (ih3 c')
    | _ => simp_all
  | proj h h1 ih1 =>
    intro m hc; have h2' := hx _ _ h
    cases hc with
    | projOwner h' => rw [h2'] at h'; cases h'; exact .projOwner h
    | projRecv h' c' => rw [h2'] at h'; cases h'; exact .projRecv h (ih1 c')
    | _ => simp_all

private theorem termClosed_no_frees {t : term.Terms} {e : U32}
    (hc : TermClosed t e) : ∀ f, ¬ CTermFrees (fun x => arenaCell t.scope.nodes x.val) e f := by
  obtain ⟨raw, hr, hfb⟩ := hc
  exact (freeBound_zero_iff_noFrees (fun _ => rfl) hr).mp hfb

private theorem termClosed_lt {t : term.Terms} {e : U32}
    (hwf : InMemoryArenaWF t.scope.nodes) (hc : TermClosed t e) :
    e.val < arenaLen t.scope.nodes := by
  obtain ⟨raw, hr, _⟩ := hc
  cases hr with
  | bound h | free h | sort h | const h | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _
  | natLit h | strLit h | proj h _ => exact arenaCell_some_lt hwf h

private theorem reservedSafe_of_envOK {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl} {g : GenContextC}
    (hE : EnvOK t ev ctx rows) (hkn : KnownOK ev ctx ctx.known)
    (hkm : GenKnownMatch (staticWorld t ev ctx ctx.known) g)
    (hGenInRows : ∀ sp m, g.resolve sp = some m → ∃ d, rows m = some d) :
    (∀ z, (staticWorld t ev ctx ctx.known).known.nat_zero = some z →
      (staticWorld t ev ctx ctx.known).ReservedSafe (staticWorld t ev ctx ctx.known).known.nat_zero z) ∧
    (∀ s, (staticWorld t ev ctx ctx.known).known.nat_succ = some s →
      (staticWorld t ev ctx ctx.known).ReservedSafe (staticWorld t ev ctx ctx.known).known.nat_succ s) := by
  refine ⟨fun z hz => ⟨hz, ?_⟩, fun s hs => ⟨hs, ?_⟩⟩
  · have hgz : g.resolve `Nat.zero = some z := hkm.nat_zero.symm.trans hz
    obtain ⟨r, hr⟩ := hGenInRows `Nat.zero z hgz
    have hz' : ctx.known.nat_zero = some z := hz
    have hres : synthetic.resolve ev ctx (toStr "Nat.zero") = Result.ok (some z) :=
      hkn (some z) (toStr "Nat.zero") (by rw [← hz']; simp [knownSlots])
    have hnm := hE.reservedNamed (toStr "Nat.zero") z (by simp [reservedTexts]) hres
    have hsafe := hE.reservedSafe z r (toStr "Nat.zero") hr hnm (by simp [reservedTexts])
    exact ⟨declInfo r, by rw [staticWorld_decl_of_rows hE, hr]; rfl, hsafe⟩
  · have hgs : g.resolve `Nat.succ = some s := hkm.nat_succ.symm.trans hs
    obtain ⟨r, hr⟩ := hGenInRows `Nat.succ s hgs
    have hs' : ctx.known.nat_succ = some s := hs
    have hres : synthetic.resolve ev ctx (toStr "Nat.succ") = Result.ok (some s) :=
      hkn (some s) (toStr "Nat.succ") (by rw [← hs']; simp [knownSlots])
    have hnm := hE.reservedNamed (toStr "Nat.succ") s (by simp [reservedTexts]) hres
    have hsafe := hE.reservedSafe s r (toStr "Nat.succ") hr hnm (by simp [reservedTexts])
    exact ⟨declInfo r, by rw [staticWorld_decl_of_rows hE, hr]; rfl, hsafe⟩

/-- Physical settled invariant of a `RustRawState` backed by row table `rows`:
empty pending queues, no open module view, settled dead `context`, well-formed arenas/tables/stores,
`GenKnownMatch`, `g` resolutions contained in `rows`, `resOcc` injectivity & domain, and
self-containment of existing rows (so adding any fresh declaration `n` with `rows n = none`
automatically yields `WorldSubClosed`, `KnownClean`, and `StringKnownClean`). -/
def RustRawStateInv (S : RustRawState) (rows : U32 → Option env.Decl) : Prop :=
  S.inp.jobs.val = [] ∧
  S.inp.pending.val = [] ∧
  S.inp.pending_batch = none ∧
  S.inp.views.current = none ∧
  storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash S.inp.views.«local» = Result.ok 0#usize ∧
  S.inp.context.live = false ∧
  S.inp.context.generation.val ≤ S.inp.generations.val ∧
  StoreOK S.inp.t.u.levels S.inp.t.scope ∧
  LevelArenaWF S.inp.t.u.levels ∧
  InstOK S.inp.t ∧
  NameTablesOK S.inp.env ∧
  KnownOK S.inp.env S.inp.context S.inp.context.known ∧
  EnvOK S.inp.t S.inp.env S.inp.context rows ∧
  (∀ s ∈ S.inp.stores.val, StorePoolEntryOK S.inp rows s) ∧
  GenKnownMatch S.toRawState.W S.g ∧
  (∀ sp m, S.g.resolve sp = some m → ∃ d, rows m = some d) ∧
  (∀ n₁ n₂ occ, S.resOcc n₁ = some occ → S.resOcc n₂ = some occ → n₁ = n₂) ∧
  (∀ n occ, S.resOcc n = some occ → ∃ d, rows n = some d) ∧
  (∀ n d, rows n = some d →
    (∀ m, CTermNames (fun x => arenaCell S.inp.t.scope.nodes x.val) d.ty m → ∃ dm, rows m = some dm) ∧
    (∀ val hints, d.kind = .Definition val hints →
      ∀ m, CTermNames (fun x => arenaCell S.inp.t.scope.nodes x.val) val m → ∃ dm, rows m = some dm) ∧
    (∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
      (∃ dm, rows ind = some dm) ∧
      ∀ r ∈ rules.val, (∃ dm, rows r.ctor = some dm) ∧
        ∀ m, CTermNames (fun x => arenaCell S.inp.t.scope.nodes x.val) r.rhs m → ∃ dm, rows m = some dm) ∧
    (∀ ind np nf, d.kind = .Constructor ind np nf → ∃ dm, rows ind = some dm) ∧
    (∀ np ni ctors rec refl nst all res idx, d.kind = .Inductive np ni ctors rec refl nst all res idx →
      (∀ c ∈ ctors.val, ∃ dm, rows c = some dm) ∧ (∀ a ∈ all.val, ∃ dm, rows a = some dm)))

/-- Establish `RustRawStateInv` directly from `parse.Input.new threads = Result.ok inp`. -/
theorem input_new_rustRawStateInv
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input}
    (hnew : parse.Input.new threads = Result.ok inp) :
    RustRawStateInv (RustRawState.ofNew inp) (fun _ => none) := by
  have hlive : inp.context.live = false := by
    unfold parse.Input.new at hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew; obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew; obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew; obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨c, hc, hnew⟩ := bind_eq_ok hnew
    simp only [lift, alloc.sync.Arc.new, bind_ok] at hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew; obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew; obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
    cases Result.ok_injective hnew
    unfold synthetic.Context.new at hc
    obtain ⟨_, _, hc⟩ := bind_eq_ok hc; cases Result.ok_injective hc; rfl
  have hkn : nbe.Known.new inp.env inp.context = Result.ok inp.context.known := by
    unfold nbe.Known.new synthetic.known; simp only [hlive, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hJobs, hPend, hPb, hStores, _, _, hVwCur, hVwLoc, hLive, hGen, hCtxGen,
    hok, hlw, hinst, hE, _, hknOK, hnt, _, hWA, _, _, _⟩ :=
    input_new_entry_sound (K := fun _ => True) hnew hkn
  refine ⟨hJobs, hPend, hPb, hVwCur, hVwLoc, hLive, by dsimp [RustRawState.ofNew]; rw [hGen, hCtxGen], hok, hlw, hinst,
    hnt, hknOK, hE, (fun s hs => by dsimp [RustRawState.ofNew] at hs; rw [hStores] at hs; cases hs), hWA.knownMatch,
    (fun _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ h => by cases h),
    (fun _ _ h => by cases h)⟩

private theorem str_or_num_name_step_sound {S₁ S₂ : RustRawState} {rows : U32 → Option env.Decl}
    (hInv₁ : RustRawStateInv S₁ rows)
    (hinp' : S₂.inp = { S₁.inp with env := S₂.inp.env })
    (hDK : DeclsKept S₁.inp.env S₂.inp.env)
    (hNG : NamesGrow S₁.inp.env S₂.inp.env)
    (hNK : NamesKeep S₁.inp.env S₂.inp.env)
    (hNC : NewCells S₁.inp.env S₂.inp.env)
    (hxNm : ArenaExtends S₁.inp.env.names S₂.inp.env.names)
    (hxK : ArenaExtends S₁.inp.env.name_keys S₂.inp.env.name_keys)
    (hnt' : NameTablesOK S₂.inp.env)
    (hE' : EnvOK S₂.inp.t S₂.inp.env S₁.inp.context rows)
    (hg : S₂.g = S₁.g) (hResEq : S₂.resOcc = S₁.resOcc)
    (hAuthClean : ∀ m, S₁.toRawState.W.decl m ≠ none →
      (S₂.toRawState.W.authorized m ↔ S₁.toRawState.W.authorized m)) :
    RawStepMono S₁.toRawState S₂.toRawState (fun _ => False) ∧ RustRawStateInv S₂ rows := by
  obtain ⟨hJobs1, hPend1, hPb1, hVwCur1, hVwLoc1, hLive1, hGenLe1, hok1, hlw1, hinst1,
    hnt1, hknOK1, hE1, hStores1, hKm1, hGenInRows1, hResInj1, hResDom1, hSelf1⟩ := hInv₁
  have htEq : S₂.inp.t = S₁.inp.t := by rw [hinp']
  have hctxEq : S₂.inp.context = S₁.inp.context := by rw [hinp']
  have hE2 : EnvOK S₂.inp.t S₂.inp.env S₂.inp.context rows := by rw [hctxEq]; exact hE'
  have hxN : ArenaExtends S₁.inp.t.scope.nodes S₂.inp.t.scope.nodes := by rw [htEq]; exact ArenaExtends.refl _
  have hxL : ArenaExtends S₁.inp.t.u.levels S₂.inp.t.u.levels := by rw [htEq]; exact ArenaExtends.refl _
  have hKm2 : GenKnownMatch S₂.toRawState.W S₂.g := by
    dsimp only [RustRawState.toRawState] at hKm1 ⊢
    rw [hg, hctxEq]; cases hKm1; constructor <;> assumption
  have hDeclEq : ∀ n, S₂.toRawState.W.decl n = S₁.toRawState.W.decl n := fun n => by
    dsimp only [RustRawState.toRawState]
    rw [staticWorld_decl_of_rows hE2, staticWorld_decl_of_rows hE1]
  have hMono : RawStepMono S₁.toRawState S₂.toRawState (fun _ => False) := by
    refine ⟨(fun n d hd => by rw [hDeclEq]; exact hd), (fun n d hd => .inl (by rw [← hDeclEq]; exact hd)),
      (fun _ h => h.elim), (fun e nd h => by dsimp [RustRawState.toRawState] at h ⊢; rw [htEq]; exact h),
      (fun l u h => by dsimp [RustRawState.toRawState] at h ⊢; rw [htEq]; exact h),
      (fun _ _ => Iff.rfl), (fun _ _ h => h),
      (fun l u h => staticWorld_levels_eval l u h),
      hKm2, (fun sp n h => by dsimp [RustRawState.toRawState] at h ⊢; rw [hg]; exact h),
      (fun sp n h1 h0 => by dsimp [RustRawState.toRawState] at h1 h0; rw [hg] at h1; rw [h0] at h1; cases h1),
      (fun n d hd => ?_),
      (fun n occ h => by dsimp [RustRawState.toRawState] at h ⊢; rw [hResEq]; exact h),
      (fun n _ => by dsimp [RustRawState.toRawState]; rw [hResEq]),
      (fun _ h => h.elim),
      (fun n₁ n₂ occ h1 h2 => by dsimp [RustRawState.toRawState] at h1 h2; rw [hResEq] at h1 h2; exact hResInj1 n₁ n₂ occ h1 h2)⟩
    have hdne : S₁.toRawState.W.decl n ≠ none := by rw [hd]; simp
    have hnLt : n.val < arenaLen S₁.inp.env.names := by
      dsimp [RustRawState.toRawState] at hd; rw [staticWorld_decl_of_rows hE1] at hd
      cases hr : rows n with
      | none => rw [hr] at hd; cases hd
      | some r => exact hE1.rowsNamed n r hr
    exact ⟨natOp_eq_of_names_extends_at hE1.namesWF hE2.namesWF hxNm hnLt _ _ _ _ _ _, hAuthClean n hdne⟩
  have hknOK2 : KnownOK S₂.inp.env S₂.inp.context S₂.inp.context.known := by
    intro slot text hsm; rw [hctxEq] at hsm ⊢
    have h0 := hknOK1 slot text hsm
    unfold synthetic.resolve at h0 ⊢
    simp only [hLive1, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
  have hStores2 : ∀ s ∈ S₂.inp.stores.val, StorePoolEntryOK S₂.inp rows s := by
    intro s hs
    have hs1 : s ∈ S₁.inp.stores.val := by rw [hinp'] at hs; exact hs
    rcases hStores1 s hs1 with ⟨hgn, hinv⟩ | ⟨ctx, G, hgs, hclive, hcgen, hcctx, hcjb, hckn, hcE, hcinv, hcloc⟩
    · exact .inl ⟨hgn, hinv⟩
    · have hcE2 : EnvOK S₂.inp.t S₂.inp.env ctx rows := by
        rw [htEq]; exact hcE.intern hDK hNG hNK hNC
      have hWext : WorldExtends (staticWorld S₁.inp.t S₁.inp.env ctx ctx.known)
          (staticWorld S₂.inp.t S₂.inp.env ctx ctx.known) :=
        worldExtends_of_mono_bridge hclive hcE hcE2 hxN hxL hxNm hxK (fun _ _ h => h)
      refine .inr ⟨ctx, G, hgs, hclive, by rw [hinp']; exact hcgen,
        by rw [hctxEq]; exact hcctx, fun j hj => by rw [hinp'] at hj; exact hcjb j hj,
        fun slot text hsm => by
          have h0 := hckn slot text hsm
          unfold synthetic.resolve at h0 ⊢
          simp only [hclive, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0,
        hcE2, storeInv_of_rows_extend_bridge (StoreInv.mono_world hWext hcinv) hcE hcE2 (fun _ _ h => h), hcloc⟩
  refine ⟨hMono, by rw [hinp']; exact hJobs1, by rw [hinp']; exact hPend1, by rw [hinp']; exact hPb1,
    by rw [hinp']; exact hVwCur1, by rw [hinp']; exact hVwLoc1, by rw [hctxEq]; exact hLive1,
    by rw [hinp']; exact hGenLe1, by rw [htEq]; exact hok1, by rw [htEq]; exact hlw1,
    by rw [htEq]; exact hinst1, hnt', hknOK2, hE2, hStores2, hKm2,
    (fun sp m h => hGenInRows1 sp m (by rw [← hg]; exact h)),
    (fun n₁ n₂ occ h1 h2 => hResInj1 n₁ n₂ occ (by rw [← hResEq]; exact h1) (by rw [← hResEq]; exact h2)),
    (fun n occ h => hResDom1 n occ (by rw [← hResEq]; exact h)),
    (by rw [htEq]; exact hSelf1)⟩

private theorem level_or_node_step_sound {S₁ S₂ : RustRawState} {rows : U32 → Option env.Decl}
    (hInv₁ : RustRawStateInv S₁ rows)
    (hinp' : S₂.inp = { S₁.inp with t := S₂.inp.t })
    (hok2 : StoreOK S₂.inp.t.u.levels S₂.inp.t.scope)
    (hlw2 : LevelArenaWF S₂.inp.t.u.levels) (hinst2 : InstOK S₂.inp.t)
    (hxN : ArenaExtends S₁.inp.t.scope.nodes S₂.inp.t.scope.nodes)
    (hxL : ArenaExtends S₁.inp.t.u.levels S₂.inp.t.u.levels)
    (hE' : EnvOK S₂.inp.t S₂.inp.env S₁.inp.context rows)
    (hg : S₂.g = S₁.g) (hResEq : S₂.resOcc = S₁.resOcc) :
    RawStepMono S₁.toRawState S₂.toRawState (fun _ => False) ∧ RustRawStateInv S₂ rows := by
  obtain ⟨hJobs1, hPend1, hPb1, hVwCur1, hVwLoc1, hLive1, hGenLe1, hok1, hlw1, hinst1,
    hnt1, hknOK1, hE1, hStores1, hKm1, hGenInRows1, hResInj1, hResDom1, hSelf1⟩ := hInv₁
  have hevEq : S₂.inp.env = S₁.inp.env := by rw [hinp']
  have hctxEq : S₂.inp.context = S₁.inp.context := by rw [hinp']
  have hE2 : EnvOK S₂.inp.t S₂.inp.env S₂.inp.context rows := by rw [hctxEq]; exact hE'
  have hKm2 : GenKnownMatch S₂.toRawState.W S₂.g := by
    dsimp only [RustRawState.toRawState] at hKm1 ⊢
    rw [hg, hctxEq]; cases hKm1; constructor <;> assumption
  have hDeclEq : ∀ n, S₂.toRawState.W.decl n = S₁.toRawState.W.decl n := fun n => by
    dsimp only [RustRawState.toRawState]
    rw [staticWorld_decl_of_rows hE2, staticWorld_decl_of_rows hE1]
  have hMono : RawStepMono S₁.toRawState S₂.toRawState (fun _ => False) := by
    refine ⟨(fun n d hd => by rw [hDeclEq]; exact hd), (fun n d hd => .inl (by rw [← hDeclEq]; exact hd)),
      (fun _ h => h.elim), (fun e nd h => hxN e nd h), (fun l u h => hxL l u h),
      (fun _ _ => Iff.rfl), (fun _ _ h => h),
      (fun l u h => staticWorld_levels_eval l u h),
      hKm2, (fun sp n h => by dsimp [RustRawState.toRawState] at h ⊢; rw [hg]; exact h),
      (fun sp n h1 h0 => by dsimp [RustRawState.toRawState] at h1 h0; rw [hg] at h1; rw [h0] at h1; cases h1),
      (fun n _ _ => ?_),
      (fun n occ h => by dsimp [RustRawState.toRawState] at h ⊢; rw [hResEq]; exact h),
      (fun n _ => by dsimp [RustRawState.toRawState]; rw [hResEq]),
      (fun _ h => h.elim),
      (fun n₁ n₂ occ h1 h2 => by dsimp [RustRawState.toRawState] at h1 h2; rw [hResEq] at h1 h2; exact hResInj1 n₁ n₂ occ h1 h2)⟩
    refine ⟨by unfold RustRawState.toRawState staticWorld; dsimp only; rw [hevEq], ?_⟩
    unfold RustRawState.toRawState staticWorld; dsimp only
    rw [hevEq, hctxEq]
    have hAuth := nativeAuthorizedFrame S₁.inp.t S₂.inp.t S₁.inp.env S₁.inp.context rows n hok1 hlw1 hE1 hxN hxL
    exact ⟨fun ⟨a, b⟩ => ⟨a, hAuth.mp b⟩, fun ⟨a, b⟩ => ⟨a, hAuth.mpr b⟩⟩
  have hStores2 : ∀ s ∈ S₂.inp.stores.val, StorePoolEntryOK S₂.inp rows s := by
    intro s hs
    have hs1 : s ∈ S₁.inp.stores.val := by rw [hinp'] at hs; exact hs
    rcases hStores1 s hs1 with ⟨hgn, hinv⟩ | ⟨ctx, G, hgs, hclive, hcgen, hcctx, hcjb, hckn, hcE, hcinv, hcloc⟩
    · exact .inl ⟨hgn, hinv⟩
    · have hcE2 : EnvOK S₂.inp.t S₂.inp.env ctx rows := by
        rw [hevEq]; exact hcE.grow hxN hlw1.mem hlw2.mem hxL
      have hWext : WorldExtends (staticWorld S₁.inp.t S₁.inp.env ctx ctx.known)
          (staticWorld S₂.inp.t S₂.inp.env ctx ctx.known) :=
        worldExtends_of_mono_bridge hclive hcE hcE2 hxN hxL
          (by rw [hevEq]; exact ArenaExtends.refl _) (by rw [hevEq]; exact ArenaExtends.refl _) (fun _ _ h => h)
      refine .inr ⟨ctx, G, hgs, hclive, by rw [hinp']; exact hcgen,
        by rw [hctxEq]; exact hcctx, fun j hj => by rw [hinp'] at hj; exact hcjb j hj,
        by rw [hevEq]; exact hckn, hcE2,
        by rw [hevEq]; exact StoreInv.mono_world (by rw [hevEq] at hWext; exact hWext) hcinv, hcloc⟩
  have hSelf2 : ∀ n d, rows n = some d →
      (∀ m, CTermNames (fun x => arenaCell S₂.inp.t.scope.nodes x.val) d.ty m → ∃ dm, rows m = some dm) ∧
      (∀ val hints, d.kind = .Definition val hints →
        ∀ m, CTermNames (fun x => arenaCell S₂.inp.t.scope.nodes x.val) val m → ∃ dm, rows m = some dm) ∧
      (∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
        (∃ dm, rows ind = some dm) ∧
        ∀ r ∈ rules.val, (∃ dm, rows r.ctor = some dm) ∧
          ∀ m, CTermNames (fun x => arenaCell S₂.inp.t.scope.nodes x.val) r.rhs m → ∃ dm, rows m = some dm) ∧
      (∀ ind np nf, d.kind = .Constructor ind np nf → ∃ dm, rows ind = some dm) ∧
      (∀ np ni ctors rec refl nst all res idx, d.kind = .Inductive np ni ctors rec refl nst all res idx →
        (∀ c ∈ ctors.val, ∃ dm, rows c = some dm) ∧ (∀ a ∈ all.val, ∃ dm, rows a = some dm)) := by
    intro n d hd
    obtain ⟨hsTy, hsDef, hsRec, hsCtor, hsInd⟩ := hSelf1 n d hd
    refine ⟨fun m hc => hsTy m (cTermNames_of_extends hxN (hE1.tyClosed n d hd).choose_spec.1 hc),
      fun val hints hk m hc => hsDef val hints hk m (cTermNames_of_extends hxN (hE1.valueClosed n d val hints hd hk).choose_spec.1 hc),
      fun np ni nm nmin rules k ind hk => ⟨(hsRec np ni nm nmin rules k ind hk).1,
        fun r hr => ⟨((hsRec np ni nm nmin rules k ind hk).2 r hr).1,
          fun m hc => ((hsRec np ni nm nmin rules k ind hk).2 r hr).2 m
            (cTermNames_of_extends hxN (hE1.rhsClosed n d np ni nm nmin rules k ind r hd hk hr).choose_spec.1 hc)⟩⟩,
      hsCtor, hsInd⟩
  refine ⟨hMono, by rw [hinp']; exact hJobs1, by rw [hinp']; exact hPend1, by rw [hinp']; exact hPb1,
    by rw [hinp']; exact hVwCur1, by rw [hinp']; exact hVwLoc1, by rw [hctxEq]; exact hLive1,
    by rw [hinp']; exact hGenLe1, hok2, hlw2, hinst2, by rw [hevEq]; exact hnt1,
    by rw [hevEq, hctxEq]; exact hknOK1, hE2, hStores2, hKm2,
    (fun sp m h => hGenInRows1 sp m (by rw [← hg]; exact h)),
    (fun n₁ n₂ occ h1 h2 => hResInj1 n₁ n₂ occ (by rw [← hResEq]; exact h1) (by rw [← hResEq]; exact h2)),
    (fun n occ h => hResDom1 n occ (by rw [← hResEq]; exact h)), hSelf2⟩

/-- Core single-declaration `declare + flush` step: derives `dRow`, `Nodup`, `Safe`, `W₂.decl`,
`RawStepMono`, `WorldSubClosed`, `KnownClean`, `CleanTerm`, pre-declaration `DeclDerivesCert`
(via `flush_derives_certs` + `declDerivesCert_strengthen`), and `RustRawStateInv` preservation
directly from `into_decl`, `install`, and `parse.Input.flush`. -/
private theorem declare_flush_step_sound
    (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {S₁ S₂ : RustRawState} {inpMid : parse.Input} {rows : U32 → Option env.Decl}
    {sig : declaration.Signature} {k : env.Kind} {value : Option U32} {thm fp : Bool}
    {occNew : Occurrence}
    (hInv₁ : RustRawStateInv S₁ rows)
    (hArm : ∃ d0, declaration.Signature.into_decl sig S₁.inp k false false = Result.ok (.Ok d0) ∧
      parse.Input.install S₁.inp d0 value thm fp = Result.ok (.Ok (), inpMid))
    (hKind : k = .Axiom ∨ (∃ v hints, k = .Definition v hints ∧ value = some v) ∨ k = .Opaque)
    (hNonRes : ∀ (d0 : env.Decl), d0.name = sig.name → d0.kind = k →
      (∃ v h, d0.kind = .Definition v h) ∨ d0.kind = .Opaque ∨
      (d0.kind = .Axiom ∧ ∀ s, arenaCell S₁.inp.env.names d0.name.val = some s →
        s ≠ toStr "propext" ∧ s ≠ toStr "Classical.choice" ∧
        s ≠ toStr "Quot.sound" ∧ s ≠ toStr "Lean.trustCompiler"))
    (hflush : parse.Input.flush inpMid = Result.ok (.Ok (), S₂.inp))
    (hg : S₂.g = S₁.g)
    (hKnownEq : S₂.inp.context.known = S₁.inp.context.known)
    (hResEq : S₂.resOcc = Function.update S₁.resOcc sig.name (some occNew))
    (hOccFresh : ∀ m, S₁.resOcc m ≠ some occNew)
    (hAuthClean : ∀ m, m ≠ sig.name → (S₁.toRawState.W.authorized m ↔ S₂.toRawState.W.authorized m))
    (hTyRefs : ∀ m, CTermNames (fun x => arenaCell S₁.inp.t.scope.nodes x.val) sig.ty m →
      S₁.toRawState.W.decl m ≠ none)
    (hValRefs : ∀ v, value = some v →
      ∀ m, CTermNames (fun x => arenaCell S₁.inp.t.scope.nodes x.val) v m →
      S₁.toRawState.W.decl m ≠ none) :
    ∃ (dRow : env.Decl),
      dRow.name = sig.name ∧ dRow.params = sig.params ∧ dRow.ty = sig.ty ∧ dRow.kind = k ∧
      dRow.unsafe_ = false ∧ dRow.«partial» = false ∧
      dRow.params.val.Nodup ∧ (declInfo dRow).Safe ∧
      S₂.toRawState.W.decl sig.name = some (declInfo dRow) ∧
      S₂.resOcc sig.name = some occNew ∧
      RawStepMono S₁.toRawState S₂.toRawState (· = sig.name) ∧
      DeclDerivesCert S₁.toRawState.W dRow value thm ∧
      RustRawStateInv S₂ (Function.update rows sig.name (some dRow)) := by
  obtain ⟨hJobs1, hPend1, hPb1, hVwCur1, hVwLoc1, hLive1, hGenLe1, hok1, hlw1, hinst1,
    hnt1, hknOK1, hE1, hStores1, hKm1, hGenInRows1, hResInj1, hResDom1, hSelf1⟩ := hInv₁
  obtain ⟨d0, hinto, hinst⟩ := hArm
  obtain ⟨hd0n, hd0p, hd0ty, hd0k, hd0u, hd0pt, _, ⟨nmStr, hnmCell⟩, hd0nd, _⟩ :=
    signature_into_decl_ok hinto
  have hNamed0 : d0.name.val < arenaLen S₁.inp.env.names := arenaCell_some_lt hE1.namesWF hnmCell
  have hKind0 : d0.kind = .Axiom ∨ (∃ v hints, d0.kind = .Definition v hints ∧ value = some v) ∨ d0.kind = .Opaque := by
    rw [hd0k]; exact hKind
  obtain ⟨hFreshRows, hTyCl0, hValCl0, dRow, inpPre, lim,
    hd1n, hd1p, hd1ty, hd1k, hd1u, hd1pt,
    htPre, _, hPendPre, hPbPre, hStPre, hVwPre, _, _, _, heNPre, heNMPre, heNKPre, heNIPre,
    hntPre, hLivePre, hGenStepPre, hknOKPre, _, hEPre, hJbPre, hPostPre⟩ :=
    input_install_safe_ok hok1 hnt1 hE1 hLive1 hknOK1 hVwLoc1 ⟨hd0u, hd0pt⟩ hKind0 hNamed0 hinst
  have hinpMidEq : inpMid = { inpPre with count := inpMid.count } := by
    rcases hPostPre with h1 | ⟨_, hge, _⟩
    · exact h1
    · exfalso; rw [hJbPre, hJobs1] at hge; simp [parse.BATCH] at hge
  have hFreshSig : rows sig.name = none := by rw [← hd0n]; exact hFreshRows
  have hRowFields : dRow.name = sig.name ∧ dRow.params = sig.params ∧ dRow.ty = sig.ty ∧ dRow.kind = k ∧
      dRow.unsafe_ = false ∧ dRow.«partial» = false :=
    ⟨hd1n.trans hd0n, hd1p.trans hd0p, hd1ty.trans hd0ty, hd1k.trans hd0k, hd1u, hd1pt⟩
  have hRowNd : dRow.params.val.Nodup := by rw [hRowFields.2.1, ← hd0p]; exact hd0nd
  let rows2 : U32 → Option env.Decl := Function.update rows sig.name (some dRow)
  have hRowsSub : ∀ m r, rows m = some r → rows2 m = some r := by
    intro m r hr
    by_cases hm : m = sig.name
    · subst hm; rw [hFreshSig] at hr; cases hr
    · simp [rows2, hm, hr]
  have htMid : inpMid.t = S₁.inp.t := by rw [hinpMidEq]; exact htPre
  have heNMid : inpMid.env.names = S₁.inp.env.names := by rw [hinpMidEq]; exact heNPre
  have heNKMid : inpMid.env.name_keys = S₁.inp.env.name_keys := by rw [hinpMidEq]; exact heNKPre
  have hokMid : StoreOK inpMid.t.u.levels inpMid.t.scope := by rw [htMid]; exact hok1
  have hlwMid : LevelArenaWF inpMid.t.u.levels := by rw [htMid]; exact hlw1
  have hinstMid : InstOK inpMid.t := by rw [htMid]; exact hinst1
  have hntMid : NameTablesOK inpMid.env := by rw [hinpMidEq]; exact hntPre
  have hLiveMid : inpMid.context.live = false := by rw [hinpMidEq]; exact hLivePre
  have hknOKMid : KnownOK inpMid.env inpMid.context inpMid.context.known := by rw [hinpMidEq]; exact hknOKPre
  have hEMid : EnvOK inpMid.t inpMid.env inpMid.context rows2 := by
    rw [hinpMidEq]; dsimp only; rw [hd0n] at hEPre; exact hEPre
  have hPbMid : inpMid.pending_batch = none := by rw [hinpMidEq]; dsimp only; rw [hPbPre]; exact hPb1
  have hJbMid : inpMid.jobs.val = [{ decl := dRow, value := value, «theorem» := thm, limits := lim, context := inpMid.context }] := by
    rw [hinpMidEq]; dsimp only; rw [hJbPre, hJobs1, List.nil_append]
  have hCtxGenMid : inpMid.context.generation.val ≤ inpMid.generations.val := by
    rw [hinpMidEq]; dsimp only
    rcases hGenStepPre with ⟨hce, hge⟩ | ⟨_, hcg, _⟩
    · rw [hce, hge]; exact hGenLe1
    · rw [hcg]
  have hStoresMid : ∀ s ∈ inpMid.stores.val, StorePoolEntryOK inpMid rows2 s := by
    intro s hs
    have hs1 : s ∈ S₁.inp.stores.val := by rw [hinpMidEq] at hs; dsimp only at hs; rw [hStPre] at hs; exact hs
    rcases hStores1 s hs1 with ⟨hgn, hinv⟩ | ⟨ctx, G, hgs, hclive, hcgen, hcctx, _, hckn, hcE, hcinv, hcloc⟩
    · exact .inl ⟨hgn, hinv⟩
    · have hcE2 : EnvOK inpMid.t inpMid.env ctx rows2 :=
        { table := hEMid.table
          tyClosed := hEMid.tyClosed
          valueClosed := hEMid.valueClosed
          rhsClosed := hEMid.rhsClosed
          resLevel := hEMid.resLevel
          ctorFields := hEMid.ctorFields
          reservedSafe := hEMid.reservedSafe
          reservedNamed := fun text m ht hres => by
            rw [heNMid]
            have hres1 : synthetic.resolve S₁.inp.env ctx text = Result.ok (some m) := by
              unfold synthetic.resolve at hres ⊢
              simp only [hclive, Bool.false_eq_true, ↓reduceIte] at hres ⊢; exact hres
            exact hcE.reservedNamed text m ht hres1
          rowsNamed := hEMid.rowsNamed
          namesWF := hEMid.namesWF
          quotKind := hEMid.quotKind }
      have hWext : WorldExtends (staticWorld S₁.inp.t S₁.inp.env ctx ctx.known)
          (staticWorld inpMid.t inpMid.env ctx ctx.known) :=
        worldExtends_of_mono_bridge hclive hcE hcE2
          (by rw [htMid]; exact ArenaExtends.refl _) (by rw [htMid]; exact ArenaExtends.refl _)
          (by rw [heNMid]; exact ArenaExtends.refl _) (by rw [heNKMid]; exact ArenaExtends.refl _) hRowsSub
      have hGenLe2 : ctx.generation.val ≤ inpMid.generations.val := by
        rw [hinpMidEq]; dsimp only
        rcases hGenStepPre with ⟨_, hge⟩ | ⟨hlt, _, _⟩
        · rw [hge]; exact hcgen
        · omega
      have hCtxMatch2 : ctx.generation = inpMid.context.generation → ctx = inpMid.context := by
        intro hEq; rw [hinpMidEq] at hEq ⊢; dsimp only at hEq ⊢
        rcases hGenStepPre with ⟨hce, _⟩ | ⟨hlt, hcg, _⟩
        · rw [hce] at hEq ⊢; exact hcctx hEq
        · exfalso; have : ctx.generation.val = inpPre.generations.val := by rw [hEq, hcg]
          omega
      refine .inr ⟨ctx, G, hgs, hclive, hGenLe2, hCtxMatch2,
        (fun j hj hjeq => by rw [hJbMid, List.mem_singleton] at hj; subst hj; exact (hCtxMatch2 hjeq.symm).symm),
        (fun slot text hsm => by
          have h0 := hckn slot text hsm
          unfold synthetic.resolve at h0 ⊢
          simp only [hclive, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0),
        hcE2, storeInv_of_rows_extend_bridge (StoreInv.mono_world hWext hcinv) hcE hcE2 hRowsSub, hcloc⟩
  -- Check `inpMid.context.known = S₁.inp.context.known` (since `flush` preserves `context`!):
  -- Apply `flush_derives_certs`!
  have hJobsAuthMid : ∀ job ∈ inpMid.jobs.val,
      ∀ n, (staticWorld inpMid.t inpMid.env job.context job.context.known).authorized n →
        (∀ z, (staticWorld inpMid.t inpMid.env job.context job.context.known).known.nat_zero = some z →
          (staticWorld inpMid.t inpMid.env job.context job.context.known).ReservedSafe
            (staticWorld inpMid.t inpMid.env job.context job.context.known).known.nat_zero z) ∧
        (∀ s, (staticWorld inpMid.t inpMid.env job.context job.context.known).known.nat_succ = some s →
          (staticWorld inpMid.t inpMid.env job.context job.context.known).ReservedSafe
            (staticWorld inpMid.t inpMid.env job.context job.context.known).known.nat_succ s) := by
    intro job hmem
    rw [hJbMid, List.mem_singleton] at hmem; subst hmem
    -- We get `inpMid.context.known = S₁.inp.context.known` from `finish_framing` / `flush_ok` below;
    -- use `flush_ok` first to establish `S₂.inp.context = inpMid.context`, hence `inpMid.context.known = S₁.inp.context.known`!
    have hCtxFlush : S₂.inp.context = inpMid.context := by
      have hMapErr1 : ∀ r t t',
          core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
            Result.ok (.Ok (), t') → r = .Ok () := fun r t t' h0 => (hMapErrOk r t t' h0).1
      obtain ⟨_, _, _, _, _, _, _, _, i1, i2, hf1, hmid, hf2⟩ := flush_ok hMapErr1 hflush
      obtain ⟨_, _, _, _, _, _, hc1, _, _, hok1', hlw1', hinst1', _, _, _, _, _, _, _, _, _, _, _, hnt1', hE1', _⟩ :=
        finish_framing hMapErrOk hokMid hlwMid hinstMid hntMid.flush hEMid hf1
      rcases hmid with ⟨_, rfl⟩ | ⟨_, _, _, hsub⟩
      · have hE1c : EnvOK i2.t i2.env i2.context rows2 := by rw [hc1]; exact hE1'
        obtain ⟨_, _, _, _, _, _, hc2, _⟩ := finish_framing hMapErrOk hok1' hlw1' hinst1' hnt1' hE1c hf2
        exact hc2.trans hc1
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnt2', hE2Fn, _, _, _, hc2, _, _,
          _, _, _, _, _, _, _, _, _, _, hok2', hlw2', hinst2', _, _, _, _, _⟩ :=
          submit_jobs_ok (inp := { i1 with transaction_failed := true })
            (inp' := { i2 with transaction_failed := true }) hPool hArcGetMut (fun _ => True)
            (fun _ _ => trivial) (fun _ _ => trivial) hok1' hlw1' hinst1' hnt1' hsub
        have hE1c : EnvOK i1.t i1.env i1.context rows2 := by rw [hc1]; exact hE1'
        have hE2c : EnvOK i2.t i2.env i2.context rows2 := by rw [hc2]; exact hE2Fn i1.context rows2 hE1c
        have hok2'' : StoreOK i2.t.u.levels i2.t.scope := hok2'
        have hlw2'' : LevelArenaWF i2.t.u.levels := hlw2'
        have hinst2'' : InstOK i2.t := hinst2'
        have hnt2'' : FlushNameTablesOK i2.env := hnt2'
        obtain ⟨_, _, _, _, _, _, hc3, _⟩ := finish_framing hMapErrOk hok2'' hlw2'' hinst2'' hnt2'' hE2c hf2
        exact hc3.trans (hc2.trans hc1)
    have hKnMidEq : inpMid.context.known = S₁.inp.context.known := by
      rw [← hCtxFlush]; exact hKnownEq
    have hKmMid : GenKnownMatch (staticWorld inpMid.t inpMid.env inpMid.context inpMid.context.known) S₁.g := by
      unfold staticWorld; rw [hKnMidEq]; cases hKm1; constructor <;> assumption
    intro _ _
    exact reservedSafe_of_envOK hEMid hknOKMid hKmMid (fun sp m h =>
      let ⟨r, hr⟩ := hGenInRows1 sp m h; ⟨r, hRowsSub m r hr⟩)
  have hJobsBoundsMid : ∀ job ∈ inpMid.jobs.val,
      job.decl.ty.val < arenaLen inpMid.t.scope.nodes ∧
      ∀ v, job.value = some v → v.val < arenaLen inpMid.t.scope.nodes := by
    intro job hmem; rw [hJbMid, List.mem_singleton] at hmem; subst hmem
    rw [htMid, hd1ty]
    exact ⟨termClosed_lt hok1.terms.nodesWF hTyCl0, fun v hv => termClosed_lt hok1.terms.nodesWF (hValCl0 v hv)⟩
  obtain ⟨_, _, hJobs2, hPend2, hPb2, hVw2, _, hCtx2, hGen2, _,
    hok2, hlw2, hinst2, hcn2, _, hcl2, hdecls2, hnm2, _, _, hcnE2, hckE2,
    hnt2, hE2, hStores2Fn, hCerts2⟩ :=
    flush_derives_certs hPool hCatch hArcGetMut hMapErrOk hokMid hlwMid hinstMid hntMid hEMid hPbMid hStoresMid
      (fun j hj => by rw [hJbMid, List.mem_singleton] at hj; subst hj; exact hRowFields.2.2.2.2.1)
      (fun j hj => by rw [hJbMid, List.mem_singleton] at hj; subst hj; exact ⟨hLiveMid, hCtxGenMid, fun _ => rfl⟩)
      (fun j hj => by rw [hJbMid, List.mem_singleton] at hj; subst hj; exact hknOKMid)
      (fun j hj => by rw [hJbMid, List.mem_singleton] at hj; subst hj; exact hEMid)
      (fun j1 h1 j2 h2 _ => by rw [hJbMid, List.mem_singleton] at h1 h2; rw [h1, h2])
      hJobsAuthMid hJobsBoundsMid hflush
  have hNonResMid : ∀ job ∈ inpMid.jobs.val, NonReservedJob inpMid.env job := by
    intro job hj; rw [hJbMid, List.mem_singleton] at hj; subst hj
    dsimp only [NonReservedJob]
    rw [heNMid]
    exact hNonRes dRow hRowFields.1 hRowFields.2.2.2.1
  have hStores2 : ∀ s ∈ S₂.inp.stores.val, StorePoolEntryOK S₂.inp rows2 s := hStores2Fn hNonResMid
  have hCertPost : DeclDerivesCert S₂.toRawState.W dRow value thm := by
    have h0 := hCerts2 0 (by rw [hJbMid]; simp)
    simpa [RustRawState.toRawState, hJbMid, hCtx2] using h0
  have hcn12 : ∀ idx, arenaCell S₂.inp.t.scope.nodes idx = arenaCell S₁.inp.t.scope.nodes idx :=
    fun idx => by rw [hcn2, htMid]
  have hcl12 : ∀ idx, arenaCell S₂.inp.t.u.levels idx = arenaCell S₁.inp.t.u.levels idx :=
    fun idx => by rw [hcl2, htMid]
  have hcnE12 : ∀ idx, arenaCell S₂.inp.env.names idx = arenaCell S₁.inp.env.names idx :=
    fun idx => by rw [hcnE2, heNMid]
  have hKnownClean1 : KnownClean S₁.toRawState.W (fun m => decide (m = sig.name)) := by
    have hSlot : ∀ sp m, S₁.g.resolve sp = some m → decide (m = sig.name) = false := by
      intro sp m hsp
      obtain ⟨r, hr⟩ := hGenInRows1 sp m hsp
      have hne : m ≠ sig.name := fun heq => by subst heq; rw [hFreshSig] at hr; cases hr
      simp [hne]
    exact ⟨fun m h => hSlot `Nat m (hKm1.nat.symm.trans h),
      fun m h => hSlot `Nat.zero m (hKm1.nat_zero.symm.trans h),
      fun m h => hSlot `Nat.succ m (hKm1.nat_succ.symm.trans h),
      fun m h => hSlot `Bool.true m (hKm1.bool_true.symm.trans h),
      fun m h => hSlot `Bool.false m (hKm1.bool_false.symm.trans h)⟩
  have hStrKnownClean1 : StringKnownClean S₁.toRawState.W (fun m => decide (m = sig.name)) := by
    have hSlot : ∀ sp m, S₁.g.resolve sp = some m → decide (m = sig.name) = false := by
      intro sp m hsp
      obtain ⟨r, hr⟩ := hGenInRows1 sp m hsp
      have hne : m ≠ sig.name := fun heq => by subst heq; rw [hFreshSig] at hr; cases hr
      simp [hne]
    exact ⟨fun m h => hSlot `String m (hKm1.string.symm.trans h),
      fun m h => hSlot `String.ofList m (hKm1.string_of_list.symm.trans h),
      fun m h => hSlot `Char m (hKm1.char_.symm.trans h),
      fun m h => hSlot `Char.ofNat m (hKm1.char_of_nat.symm.trans h),
      fun m h => hSlot `List m (hKm1.list.symm.trans h),
      fun m h => hSlot `List.nil m (hKm1.list_nil.symm.trans h),
      fun m h => hSlot `List.cons m (hKm1.list_cons.symm.trans h)⟩
  have hNeSigOfRows : ∀ m, (∃ r, rows m = some r) → decide (m = sig.name) = false := by
    intro m ⟨r, hr⟩
    have hne : m ≠ sig.name := fun heq => by subst heq; rw [hFreshSig] at hr; cases hr
    simp [hne]
  have hSub12 : WorldSubClosed S₁.toRawState.W S₂.toRawState.W (fun m => decide (m = sig.name)) := by
    refine
      { node_eq := funext fun e => (hcn12 e.val).symm
        srcLevel_eq := funext fun l => (hcl12 l.val).symm
        level_eq := funext fun l => by
          unfold RustRawState.toRawState staticWorld; dsimp only
          have hfn : arenaCell S₁.inp.t.u.levels = arenaCell S₂.inp.t.u.levels := funext fun j => (hcl12 j).symm
          rw [hfn]
        known_eq := by dsimp [RustRawState.toRawState, staticWorld]; exact hKnownEq.symm
        natOp_eq := (natOp_eq_of_names_cells hE1.namesWF hE2.namesWF hcnE12 _ _ _ _ _ _).symm
        authorized_clean := fun m hm => hAuthClean m (by simpa using hm)
        decl_clean := fun m hm => by
          have hne : m ≠ sig.name := by simpa using hm
          dsimp [RustRawState.toRawState]
          rw [staticWorld_decl_of_rows hE1, staticWorld_decl_of_rows hE2]
          simp [rows2, hne]
        decl_new := fun m hm => by
          have heq : m = sig.name := by simpa using hm
          subst heq; dsimp [RustRawState.toRawState]
          rw [staticWorld_decl_of_rows hE1, hFreshSig]; rfl
        row_closed := fun n d m hd hedge => by
          dsimp [RustRawState.toRawState] at hd
          rw [staticWorld_decl_of_rows hE1] at hd
          cases hr : rows n with
          | none => rw [hr] at hd; cases hd
          | some r =>
            rw [hr] at hd; simp only [Option.map_some] at hd
            have hdeq : declInfo r = d := Option.some.inj hd
            obtain ⟨hsTy, hsDef, hsRec, hsCtor, hsInd⟩ := hSelf1 n r hr
            have hGetRow : ∀ d', S₁.toRawState.W.decl n = some d' → d' = declInfo r := fun d' hd' => by
              dsimp [RustRawState.toRawState] at hd'; rw [staticWorld_decl_of_rows hE1, hr] at hd'
              exact (Option.some.inj hd').symm
            cases hedge with
            | ty hd' hct =>
              have hEq := hGetRow _ hd'; subst hEq
              exact hNeSigOfRows m (hsTy m hct)
            | defVal hd' _ hk hct =>
              have hEq := hGetRow _ hd'; subst hEq
              exact hNeSigOfRows m (hsDef _ _ hk m hct)
            | recRuleCtor hd' hk hmem =>
              have hEq := hGetRow _ hd'; subst hEq
              exact hNeSigOfRows _ ((hsRec _ _ _ _ _ _ _ hk).2 _ hmem).1
            | recRuleRhs hd' hk hmem hct =>
              have hEq := hGetRow _ hd'; subst hEq
              exact hNeSigOfRows _ (((hsRec _ _ _ _ _ _ _ hk).2 _ hmem).2 _ hct)
            | ctorInduct hd' hk =>
              have hEq := hGetRow _ hd'; subst hEq
              exact hNeSigOfRows _ (hsCtor _ _ _ hk)
            | recInduct hd' hk =>
              have hEq := hGetRow _ hd'; subst hEq
              exact hNeSigOfRows _ (hsRec _ _ _ _ _ _ _ hk).1
            | indCtor hd' hk hmem =>
              have hEq := hGetRow _ hd'; subst hEq
              exact hNeSigOfRows _ ((hsInd _ _ _ _ _ _ _ _ _ hk).1 _ hmem)
            | indAll hd' hk hmem =>
              have hEq := hGetRow _ hd'; subst hEq
              exact hNeSigOfRows _ ((hsInd _ _ _ _ _ _ _ _ _ hk).2 _ hmem)
        decl_ty_clean := fun n d hd => by
          dsimp [RustRawState.toRawState] at hd; rw [staticWorld_decl_of_rows hE1] at hd
          cases hr : rows n with
          | none => rw [hr] at hd; cases hd
          | some r =>
            rw [hr] at hd; cases Option.some.inj hd
            exact ⟨fun m hc => hNeSigOfRows m ((hSelf1 n r hr).1 m hc),
              fun f hf => (termClosed_no_frees (hE1.tyClosed n r hr) f hf).elim,
              fun _ => hStrKnownClean1⟩
        decl_def_clean := fun n d val hints hd _ hk => by
          dsimp [RustRawState.toRawState] at hd; rw [staticWorld_decl_of_rows hE1] at hd
          cases hr : rows n with
          | none => rw [hr] at hd; cases hd
          | some r =>
            rw [hr] at hd; cases Option.some.inj hd
            exact ⟨fun m hc => hNeSigOfRows m ((hSelf1 n r hr).2.1 val hints hk m hc),
              fun f hf => (termClosed_no_frees (hE1.valueClosed n r val hints hr hk) f hf).elim,
              fun _ => hStrKnownClean1⟩
        decl_rec_clean := fun n d np ni nm nmin rules kk ind rule hd hk hmem => by
          dsimp [RustRawState.toRawState] at hd; rw [staticWorld_decl_of_rows hE1] at hd
          cases hr : rows n with
          | none => rw [hr] at hd; cases hd
          | some r =>
            rw [hr] at hd; cases Option.some.inj hd
            exact ⟨fun m hc => hNeSigOfRows m ((((hSelf1 n r hr).2.2.1 np ni nm nmin rules kk ind hk).2 rule hmem).2 m hc),
              fun f hf => (termClosed_no_frees (hE1.rhsClosed n r np ni nm nmin rules kk ind rule hr hk hmem) f hf).elim,
              fun _ => hStrKnownClean1⟩ }
  have hTyClean1 : CleanTerm S₁.toRawState.W (fun m => decide (m = sig.name)) (fun _ => False) dRow.ty := by
    rw [hRowFields.2.2.1]
    refine ⟨fun m hc => ?_, fun f hf => (termClosed_no_frees (by rw [← hd0ty]; exact hTyCl0) f hf).elim, fun _ => hStrKnownClean1⟩
    have hne : m ≠ sig.name := fun heq => by
      subst heq
      have := hTyRefs sig.name hc
      dsimp [RustRawState.toRawState] at this
      rw [staticWorld_decl_of_rows hE1, hFreshSig] at this; exact this rfl
    simp [hne]
  have hValClean1 : ∀ v, value = some v → CleanTerm S₁.toRawState.W (fun m => decide (m = sig.name)) (fun _ => False) v := by
    intro v hv
    refine ⟨fun m hc => ?_, fun f hf => (termClosed_no_frees (hValCl0 v hv) f hf).elim, fun _ => hStrKnownClean1⟩
    have hne : m ≠ sig.name := fun heq => by
      subst heq
      have := hValRefs v hv sig.name hc
      dsimp [RustRawState.toRawState] at this
      rw [staticWorld_decl_of_rows hE1, hFreshSig] at this; exact this rfl
    simp [hne]
  have hCertPre : DeclDerivesCert S₁.toRawState.W dRow value thm :=
    declDerivesCert_strengthen hSub12 hKnownClean1 hCertPost hTyClean1 hValClean1
  have hKm2 : GenKnownMatch S₂.toRawState.W S₂.g := by
    dsimp [RustRawState.toRawState, staticWorld] at hKm1 ⊢
    rw [hg, hKnownEq]; cases hKm1; constructor <;> assumption
  have hResInj2 : ∀ n₁ n₂ occ, S₂.resOcc n₁ = some occ → S₂.resOcc n₂ = some occ → n₁ = n₂ := by
    intro n₁ n₂ occ h1 h2
    rw [hResEq] at h1 h2
    by_cases h1s : n₁ = sig.name <;> by_cases h2s : n₂ = sig.name
    · rw [h1s, h2s]
    · subst h1s; simp only [Function.update, h2s, ↓reduceDIte] at h1 h2
      cases Option.some.inj h1; exact (hOccFresh n₂ h2).elim
    · subst h2s; simp only [Function.update, h1s, ↓reduceDIte] at h1 h2
      cases Option.some.inj h2; exact (hOccFresh n₁ h1).elim
    · simp only [Function.update, h1s, h2s, ↓reduceDIte] at h1 h2
      exact hResInj1 n₁ n₂ occ h1 h2
  have hMono12 : RawStepMono S₁.toRawState S₂.toRawState (· = sig.name) := by
    refine
      ⟨(fun n d hd => by
        dsimp [RustRawState.toRawState] at hd ⊢
        rw [staticWorld_decl_of_rows hE1] at hd; rw [staticWorld_decl_of_rows hE2]
        cases hr : rows n with
        | none => rw [hr] at hd; cases hd
        | some r => rw [hr] at hd; rw [hRowsSub n r hr]; exact hd),
       (fun n d hd => by
        by_cases hn : n = sig.name
        · exact .inr hn
        · left; dsimp [RustRawState.toRawState] at hd ⊢
          rw [staticWorld_decl_of_rows hE2] at hd; rw [staticWorld_decl_of_rows hE1]
          simpa [rows2, hn] using hd),
       (fun n hn => by
        subst hn
        refine ⟨by dsimp [RustRawState.toRawState]; rw [staticWorld_decl_of_rows hE1, hFreshSig]; rfl, ?_⟩
        cases hro : S₁.resOcc sig.name with
        | none => exact hro
        | some o =>
          obtain ⟨r, hr⟩ := hResDom1 sig.name o hro
          rw [hFreshSig] at hr; cases hr),
       (fun e nd h => by dsimp [RustRawState.toRawState] at h ⊢; rw [hcn12]; exact h),
       (fun l u h => by dsimp [RustRawState.toRawState] at h ⊢; rw [hcl12]; exact h),
       (fun _ _ => Iff.rfl), (fun _ _ h => h), (fun l u h => staticWorld_levels_eval l u h),
       hKm2, (fun sp n h => by dsimp [RustRawState.toRawState] at h ⊢; rw [hg]; exact h),
       (fun sp n h1 h0 => by dsimp [RustRawState.toRawState] at h1 h0; rw [hg] at h1; rw [h0] at h1; cases h1),
       (fun n d hd => by
        have hne : n ≠ sig.name := fun heq => by
          subst heq; dsimp [RustRawState.toRawState] at hd
          rw [staticWorld_decl_of_rows hE1, hFreshSig] at hd; cases hd
        exact ⟨(congrFun hSub12.natOp_eq n).symm, (hAuthClean n hne).symm⟩),
       (fun n occ h => by
        dsimp [RustRawState.toRawState] at h ⊢; rw [hResEq]
        have hne : n ≠ sig.name := fun heq => by
          subst heq; obtain ⟨r, hr⟩ := hResDom1 sig.name occ h; rw [hFreshSig] at hr; cases hr
        simp [Function.update, hne, h]),
       (fun n hne => by dsimp [RustRawState.toRawState]; rw [hResEq]; simp [Function.update, hne]),
       (fun n hn m occ hm => by
        subst hn; dsimp [RustRawState.toRawState] at hm ⊢; rw [hResEq]
        simp only [Function.update, ↓reduceDIte]
        intro hEq; cases Option.some.inj hEq; exact hOccFresh m hm),
       hResInj2⟩
  have hSelf2 : ∀ n d, rows2 n = some d →
      (∀ m, CTermNames (fun x => arenaCell S₂.inp.t.scope.nodes x.val) d.ty m → ∃ dm, rows2 m = some dm) ∧
      (∀ val hints, d.kind = .Definition val hints →
        ∀ m, CTermNames (fun x => arenaCell S₂.inp.t.scope.nodes x.val) val m → ∃ dm, rows2 m = some dm) ∧
      (∀ np ni nm nmin rules kk ind, d.kind = .Recursor np ni nm nmin rules kk ind →
        (∃ dm, rows2 ind = some dm) ∧
        ∀ r ∈ rules.val, (∃ dm, rows2 r.ctor = some dm) ∧
          ∀ m, CTermNames (fun x => arenaCell S₂.inp.t.scope.nodes x.val) r.rhs m → ∃ dm, rows2 m = some dm) ∧
      (∀ ind np nf, d.kind = .Constructor ind np nf → ∃ dm, rows2 ind = some dm) ∧
      (∀ np ni ctors rec refl nst all res idx, d.kind = .Inductive np ni ctors rec refl nst all res idx →
        (∀ c ∈ ctors.val, ∃ dm, rows2 c = some dm) ∧ (∀ a ∈ all.val, ∃ dm, rows2 a = some dm)) := by
    have hNodesEq : (fun x : U32 => arenaCell S₂.inp.t.scope.nodes x.val) =
        (fun x : U32 => arenaCell S₁.inp.t.scope.nodes x.val) := funext fun x => hcn12 x.val
    rw [hNodesEq]
    intro n d hd
    by_cases hn : n = sig.name
    · subst hn; simp only [rows2, Function.update, ↓reduceDIte] at hd; cases Option.some.inj hd
      have hDeclToRows2 : ∀ m, S₁.toRawState.W.decl m ≠ none → ∃ dm, rows2 m = some dm := by
        intro m hm; dsimp [RustRawState.toRawState] at hm; rw [staticWorld_decl_of_rows hE1] at hm
        cases hr : rows m with
        | none => rw [hr] at hm; exact (hm rfl).elim
        | some r => exact ⟨r, hRowsSub m r hr⟩
      refine ⟨fun m hc => hDeclToRows2 m (hTyRefs m (by rw [← hRowFields.2.2.1]; exact hc)),
        fun val hints hk m hc => ?_,
        (fun _ _ _ _ _ _ _ hk => by rcases hKind with h | ⟨_, _, h, _⟩ | h <;> rw [hRowFields.2.2.2.1, h] at hk <;> cases hk),
        (fun _ _ _ hk => by rcases hKind with h | ⟨_, _, h, _⟩ | h <;> rw [hRowFields.2.2.2.1, h] at hk <;> cases hk),
        (fun _ _ _ _ _ _ _ _ _ hk => by rcases hKind with h | ⟨_, _, h, _⟩ | h <;> rw [hRowFields.2.2.2.1, h] at hk <;> cases hk)⟩
      rcases hKind with h | ⟨v0, hi0, h, hv0⟩ | h
      · rw [hRowFields.2.2.2.1, h] at hk; cases hk
      · rw [hRowFields.2.2.2.1, h] at hk; cases hk
        exact hDeclToRows2 m (hValRefs val hv0 m hc)
      · rw [hRowFields.2.2.2.1, h] at hk; cases hk
    · simp only [rows2, Function.update, hn, ↓reduceDIte] at hd
      obtain ⟨hsTy, hsDef, hsRec, hsCtor, hsInd⟩ := hSelf1 n d hd
      exact ⟨fun m hc => let ⟨r, hr⟩ := hsTy m hc; ⟨r, hRowsSub m r hr⟩,
        fun val hints hk m hc => let ⟨r, hr⟩ := hsDef val hints hk m hc; ⟨r, hRowsSub m r hr⟩,
        fun np ni nm nmin rules kk ind hk =>
          ⟨let ⟨r, hr⟩ := (hsRec np ni nm nmin rules kk ind hk).1; ⟨r, hRowsSub _ r hr⟩,
           fun ru hru =>
             ⟨let ⟨r, hr⟩ := ((hsRec np ni nm nmin rules kk ind hk).2 ru hru).1; ⟨r, hRowsSub _ r hr⟩,
              fun m hc => let ⟨r, hr⟩ := ((hsRec np ni nm nmin rules kk ind hk).2 ru hru).2 m hc; ⟨r, hRowsSub m r hr⟩⟩⟩,
        fun ind np nf hk => let ⟨r, hr⟩ := hsCtor ind np nf hk; ⟨r, hRowsSub _ r hr⟩,
        fun np ni ctors rec refl nst all res idx hk =>
          ⟨fun c hc => let ⟨r, hr⟩ := (hsInd np ni ctors rec refl nst all res idx hk).1 c hc; ⟨r, hRowsSub _ r hr⟩,
           fun a ha => let ⟨r, hr⟩ := (hsInd np ni ctors rec refl nst all res idx hk).2 a ha; ⟨r, hRowsSub _ r hr⟩⟩⟩
  have hInv2 : RustRawStateInv S₂ rows2 := by
    have hVwMid : inpMid.views = S₁.inp.views := by rw [hinpMidEq]; exact hVwPre
    have hknOK2 : KnownOK S₂.inp.env S₂.inp.context S₂.inp.context.known := by
      intro slot text hsm; rw [hCtx2] at hsm ⊢
      have h0 := hknOKMid slot text hsm
      unfold synthetic.resolve at h0 ⊢
      simp only [hLiveMid, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
    refine ⟨hJobs2, hPend2, hPb2, by rw [hVw2, hVwMid]; exact hVwCur1, by rw [hVw2, hVwMid]; exact hVwLoc1,
      by rw [hCtx2]; exact hLiveMid, by rw [hCtx2, hGen2]; exact hCtxGenMid,
      hok2, hlw2, hinst2, hnt2, hknOK2, hE2, hStores2, hKm2,
      (fun sp m h => let ⟨r, hr⟩ := hGenInRows1 sp m (by rw [← hg]; exact h); ⟨r, hRowsSub m r hr⟩),
      hResInj2,
      (fun n occ h => by
        rw [hResEq] at h
        by_cases hn : n = sig.name
        · subst hn; exact ⟨dRow, by simp [rows2]⟩
        · simp only [Function.update, hn, ↓reduceDIte] at h
          let ⟨r, hr⟩ := hResDom1 n occ h; exact ⟨r, hRowsSub n r hr⟩),
      hSelf2⟩
  refine ⟨dRow, hRowFields.1, hRowFields.2.1, hRowFields.2.2.1, hRowFields.2.2.2.1,
    hRowFields.2.2.2.2.1, hRowFields.2.2.2.2.2, hRowNd, ⟨hRowFields.2.2.2.2.1, hRowFields.2.2.2.2.2⟩,
    ?_, ?_, hMono12, hCertPre, hInv2⟩
  · dsimp [RustRawState.toRawState]
    rw [staticWorld_decl_of_rows hE2]; simp [rows2]
  · rw [hResEq]; simp [Function.update]

/-- Operational trace directly over real Rust `parse.Input` transitions:
- builder calls (`str_name`, `num_name`, `level`, `node`),
- safe axiom declarations (INCLUDING `sorryAx` — NO `ClassicalAxiomOK`!) + `parse.Input.flush`,
- safe opaque/theorem declarations (explicitly tied to `if thm then .Theorem sig val else .Opaque sig val false`) + `parse.Input.flush`,
- safe definitions + `parse.Input.flush`.

Every constructor carries its actual Rust call witness (`hcall` / `hdecl` + `hflush`);
`rustRawTrace_to_rawOpTrace` actively consumes EVERY witness to derive `RawStepMono`, `dRow`,
`Nodup`, `Safe`, `W.decl`, `WorldSubClosed`, `KnownClean`, `CleanTerm`, `DeclDerivesCert`
(via `flush_derives_certs` + `declDerivesCert_strengthen`), and `RustRawStateInv` preservation. -/
inductive RustRawTrace : RustRawState → RustRawState → Type 1 where
  | nil (S : RustRawState) : RustRawTrace S S
  | snocStrName {S₀ S₁ S₂ : RustRawState} {pre n : U32} {part : Str}
      (prev : RustRawTrace S₀ S₁)
      (hcall : parse.Input.str_name S₁.inp pre part = Result.ok (n, S₂.inp))
      (hg : S₂.g = S₁.g)
      (hResEq : S₂.resOcc = S₁.resOcc)
      (hMeta : RawMetaPreserved S₁.toRawState S₂.toRawState)
      (hAuthClean : ∀ m, S₁.toRawState.W.decl m ≠ none →
        (S₂.toRawState.W.authorized m ↔ S₁.toRawState.W.authorized m)) :
      RustRawTrace S₀ S₂
  | snocNumName {S₀ S₁ S₂ : RustRawState} {pre n : U32} {part : num_bigint.biguint.BigUint}
      (prev : RustRawTrace S₀ S₁)
      (hcall : parse.Input.num_name S₁.inp pre part = Result.ok (n, S₂.inp))
      (hg : S₂.g = S₁.g)
      (hResEq : S₂.resOcc = S₁.resOcc)
      (hMeta : RawMetaPreserved S₁.toRawState S₂.toRawState)
      (hAuthClean : ∀ m, S₁.toRawState.W.decl m ≠ none →
        (S₂.toRawState.W.authorized m ↔ S₁.toRawState.W.authorized m)) :
      RustRawTrace S₀ S₂
  | snocLevel {S₀ S₁ S₂ : RustRawState} {lv : level_ast.Univ} {idx : U32}
      (prev : RustRawTrace S₀ S₁)
      (hcall : parse.Input.level S₁.inp lv = Result.ok (idx, S₂.inp))
      (hg : S₂.g = S₁.g)
      (hResEq : S₂.resOcc = S₁.resOcc)
      (hMeta : RawMetaPreserved S₁.toRawState S₂.toRawState) :
      RustRawTrace S₀ S₂
  | snocNode {S₀ S₁ S₂ : RustRawState} {nd : expr_ast.Node} {idx : U32}
      (prev : RustRawTrace S₀ S₁)
      (hcall : parse.Input.node S₁.inp nd = Result.ok (idx, S₂.inp))
      (hraw : ∃ raw, RawOfNode (arenaCell S₁.inp.t.scope.nodes) nd raw)
      (hg : S₂.g = S₁.g)
      (hResEq : S₂.resOcc = S₁.resOcc)
      (hMeta : RawMetaPreserved S₁.toRawState S₂.toRawState) :
      RustRawTrace S₀ S₂
  | snocAxiomFlush {S₀ S₁ S₂ : RustRawState} {inpMid : parse.Input}
      {sig : declaration.Signature}
      (prev : RustRawTrace S₀ S₁)
      (hFresh : declaration.identical.Input.identical_redeclaration S₁.inp (.Axiom sig false) =
        Result.ok (.Ok false))
      (hdecl : declaration.Input.declare S₁.inp (.Axiom sig false) = Result.ok (.Ok (), inpMid))
      (hflush : parse.Input.flush inpMid = Result.ok (.Ok (), S₂.inp))
      (occNew : Occurrence)
      (hg : S₂.g = S₁.g)
      (hKnownEq : S₂.inp.context.known = S₁.inp.context.known)
      (hResEq : S₂.resOcc = Function.update S₁.resOcc sig.name (some occNew))
      (hOccFresh : ∀ m, S₁.resOcc m ≠ some occNew)
      (hMeta : RawMetaPreserved S₁.toRawState S₂.toRawState)
      (hNotRes : S₂.g.resolve `Nat ≠ some sig.name ∧ S₂.g.resolve `Nat.zero ≠ some sig.name ∧
        S₂.g.resolve `Nat.succ ≠ some sig.name ∧ S₂.g.resolve `Bool ≠ some sig.name ∧
        S₂.g.resolve `Bool.true ≠ some sig.name ∧ S₂.g.resolve `Bool.false ≠ some sig.name ∧
        S₂.g.resolve `String.ofList ≠ some sig.name)
      (hNonResAx : ∀ s, arenaCell S₁.inp.env.names sig.name.val = some s →
        s ≠ toStr "propext" ∧ s ≠ toStr "Classical.choice" ∧
        s ≠ toStr "Quot.sound" ∧ s ≠ toStr "Lean.trustCompiler")
      (hAuthClean : ∀ m, m ≠ sig.name →
        (S₁.toRawState.W.authorized m ↔ S₂.toRawState.W.authorized m))
      (hTyRefs : ∀ m, CTermNames (fun x => arenaCell S₁.inp.t.scope.nodes x.val) sig.ty m →
        S₁.toRawState.W.decl m ≠ none) :
      RustRawTrace S₀ S₂
  | snocOpaqueFlush {S₀ S₁ S₂ : RustRawState} {inpMid : parse.Input}
      {sig : declaration.Signature} {val : U32} {thm : Bool}
      (prev : RustRawTrace S₀ S₁)
      (hFresh : declaration.identical.Input.identical_redeclaration S₁.inp
        (if thm then .Theorem sig val else .Opaque sig val false) = Result.ok (.Ok false))
      (hdecl : declaration.Input.declare S₁.inp
        (if thm then .Theorem sig val else .Opaque sig val false) = Result.ok (.Ok (), inpMid))
      (hflush : parse.Input.flush inpMid = Result.ok (.Ok (), S₂.inp))
      (occNew : Occurrence)
      (hg : S₂.g = S₁.g)
      (hKnownEq : S₂.inp.context.known = S₁.inp.context.known)
      (hResEq : S₂.resOcc = Function.update S₁.resOcc sig.name (some occNew))
      (hOccFresh : ∀ m, S₁.resOcc m ≠ some occNew)
      (hMeta : RawMetaPreserved S₁.toRawState S₂.toRawState)
      (hNotRes : S₂.g.resolve `Nat ≠ some sig.name ∧ S₂.g.resolve `Nat.zero ≠ some sig.name ∧
        S₂.g.resolve `Nat.succ ≠ some sig.name ∧ S₂.g.resolve `Bool ≠ some sig.name ∧
        S₂.g.resolve `Bool.true ≠ some sig.name ∧ S₂.g.resolve `Bool.false ≠ some sig.name ∧
        S₂.g.resolve `String.ofList ≠ some sig.name)
      (hAuthClean : ∀ m, m ≠ sig.name →
        (S₁.toRawState.W.authorized m ↔ S₂.toRawState.W.authorized m))
      (hTyRefs : ∀ m, CTermNames (fun x => arenaCell S₁.inp.t.scope.nodes x.val) sig.ty m →
        S₁.toRawState.W.decl m ≠ none)
      (hValRefs : ∀ m, CTermNames (fun x => arenaCell S₁.inp.t.scope.nodes x.val) val m →
        S₁.toRawState.W.decl m ≠ none) :
      RustRawTrace S₀ S₂
  | snocDefFlush {S₀ S₁ S₂ : RustRawState} {inpMid : parse.Input}
      {sig : declaration.Signature} {val : U32} {hints : env.Hints}
      (prev : RustRawTrace S₀ S₁)
      (hFresh : declaration.identical.Input.identical_redeclaration S₁.inp
        (.Definition sig val hints .Safe) = Result.ok (.Ok false))
      (hdecl : declaration.Input.declare S₁.inp (.Definition sig val hints .Safe) =
        Result.ok (.Ok (), inpMid))
      (hflush : parse.Input.flush inpMid = Result.ok (.Ok (), S₂.inp))
      (occNew : Occurrence)
      (hg : S₂.g = S₁.g)
      (hKnownEq : S₂.inp.context.known = S₁.inp.context.known)
      (hResEq : S₂.resOcc = Function.update S₁.resOcc sig.name (some occNew))
      (hOccFresh : ∀ m, S₁.resOcc m ≠ some occNew)
      (hMeta : RawMetaPreserved S₁.toRawState S₂.toRawState)
      (hNotRes : S₂.g.resolve `Nat ≠ some sig.name ∧ S₂.g.resolve `Nat.zero ≠ some sig.name ∧
        S₂.g.resolve `Nat.succ ≠ some sig.name ∧ S₂.g.resolve `Bool ≠ some sig.name ∧
        S₂.g.resolve `Bool.true ≠ some sig.name ∧ S₂.g.resolve `Bool.false ≠ some sig.name)
      (hAuthClean : ∀ m, m ≠ sig.name →
        (S₁.toRawState.W.authorized m ↔ S₂.toRawState.W.authorized m))
      (hTyRefs : ∀ m, CTermNames (fun x => arenaCell S₁.inp.t.scope.nodes x.val) sig.ty m →
        S₁.toRawState.W.decl m ≠ none)
      (hValRefs : ∀ m, CTermNames (fun x => arenaCell S₁.inp.t.scope.nodes x.val) val m →
        S₁.toRawState.W.decl m ≠ none)
      (hStrOfList : S₂.g.resolve `String.ofList = some sig.name →
        ∃ (nStr : U32) (dStr : DeclInfo) (dom cod : U32) (us : expr_ast.universe_args.UniverseArgs),
          S₁.toRawState.W.decl nStr = some dStr ∧ dStr.Safe ∧ dStr.params = List.nil ∧
          sig.params.val = List.nil ∧ S₂.g.resolve `String = some nStr ∧
          S₁.toRawState.nodes sig.ty.val = some (.Pi dom cod) ∧
          S₁.toRawState.nodes cod.val = some (.Const nStr us) ∧
          UniverseArgs.toList us = List.nil)
      (hNatAuth : S₂.toRawState.W.authorized sig.name →
        ∃ op, S₂.toRawState.W.natOp sig.name = some op ∧
          sig.params.val = List.nil ∧
          (∃ (dom₁ cod₁ dom₂ cod₂ nNat nRet : U32) (dNat dRet : DeclInfo)
             (us₁ us₂ us₃ : expr_ast.universe_args.UniverseArgs),
             S₁.toRawState.W.decl nNat = some dNat ∧ dNat.Safe ∧ dNat.params = List.nil ∧
             S₁.toRawState.W.decl nRet = some dRet ∧ dRet.Safe ∧ dRet.params = List.nil ∧
             S₂.g.resolve `Nat = some nNat ∧
             (if natOpReturnsBool op then S₂.g.resolve `Bool = some nRet else nRet = nNat) ∧
             S₁.toRawState.nodes sig.ty.val = some (.Pi dom₁ cod₁) ∧
             S₁.toRawState.nodes dom₁.val = some (.Const nNat us₁) ∧ UniverseArgs.toList us₁ = List.nil ∧
             S₁.toRawState.nodes cod₁.val = some (.Pi dom₂ cod₂) ∧
             S₁.toRawState.nodes dom₂.val = some (.Const nNat us₂) ∧ UniverseArgs.toList us₂ = List.nil ∧
             S₁.toRawState.nodes cod₂.val = some (.Const nRet us₃) ∧ UniverseArgs.toList us₃ = List.nil) ∧
          (∀ x y r, NativeResult S₂.toRawState.W op x y r →
            ∃ Δn : Ctx, NoLocals Δn ∧ Δn.unsafe_ = false ∧ Δn.params = List.nil ∧
              Derives (S₂.toRawState.W.withoutAuth sig.name) Δn
                (.conv (.neutral (.const sig.name List.nil .Definition) (List.cons (.nat x) (List.cons (.nat y) List.nil))) r))) :
      RustRawTrace S₀ S₂

/-- Compile any real Rust `parse.Input` trace `RustRawTrace S₀ S₁` (from an initial settled
invariant `RustRawStateInv S₀ rows₀`) into an unfiltered `RawOpTrace S₀.toRawState S₁.toRawState`
paired with the preserved settled invariant `∃ rows₁, RustRawStateInv S₁ rows₁`, actively
consuming EVERY Rust `hcall` / `hdecl` / `hflush` witness via `input_*_sound`,
`declare_ok_dispatch`, `signature_into_decl_ok`, `input_install_safe_ok`, `flush_derives_certs`,
and `declDerivesCert_strengthen`. -/
noncomputable def rustRawTrace_to_rawOpTrace
    (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {S₀ : RustRawState} {rows₀ : U32 → Option env.Decl}
    (hInv₀ : RustRawStateInv S₀ rows₀) :
    ∀ {S₁ : RustRawState}, RustRawTrace S₀ S₁ →
      Σ' (_ : RawOpTrace S₀.toRawState S₁.toRawState), ∃ rows₁, RustRawStateInv S₁ rows₁
  | _, .nil _ => ⟨.nil S₀.toRawState, ⟨rows₀, hInv₀⟩⟩
  | _, .snocStrName (S₁ := S₁) (S₂ := S₂) prev hcall hg hResEq hMeta hAuthClean =>
      let prevRes := rustRawTrace_to_rawOpTrace hPool hCatch hArcGetMut hMapErrOk hInv₀ prev
      have hStep : RawStepMono S₁.toRawState S₂.toRawState (fun _ => False) ∧ ∃ rows₂, RustRawStateInv S₂ rows₂ := by
        obtain ⟨rows₁, hInv₁⟩ := prevRes.2
        obtain ⟨hinp', hDK, hNG, hNK, hNC, hxNm, hnt', hE', _⟩ :=
          input_str_name_sound hInv₁.2.2.2.2.2.2.2.2.2.2.1 hInv₁.2.2.2.2.2.2.2.2.2.2.2.2.1 hcall
        have hxK : ArenaExtends S₁.inp.env.name_keys S₂.inp.env.name_keys := by
          unfold parse.Input.str_name at hcall
          obtain ⟨⟨_, ev'⟩, hs, hcall⟩ := bind_eq_ok hcall
          obtain ⟨_, hEq⟩ := Prod.mk.inj (Result.ok_injective hcall)
          have hev : S₂.inp.env = ev' := by rw [← hEq]
          rw [hev]; exact (str_name_tables hInv₁.2.2.2.2.2.2.2.2.2.2.1 hs).2.2.2
        obtain ⟨hMono, hInv₂⟩ :=
          str_or_num_name_step_sound hInv₁ hinp' hDK hNG hNK hNC hxNm hxK hnt' hE' hg hResEq hAuthClean
        exact ⟨hMono, rows₁, hInv₂⟩
      ⟨.snocFlagged prevRes.1 (fun _ => False) (fun _ _ h => h.elim)
        (fun n => by dsimp [RustRawState.toRawState]; rw [hResEq]) hStep.1 hMeta, hStep.2⟩
  | _, .snocNumName (S₁ := S₁) (S₂ := S₂) prev hcall hg hResEq hMeta hAuthClean =>
      let prevRes := rustRawTrace_to_rawOpTrace hPool hCatch hArcGetMut hMapErrOk hInv₀ prev
      have hStep : RawStepMono S₁.toRawState S₂.toRawState (fun _ => False) ∧ ∃ rows₂, RustRawStateInv S₂ rows₂ := by
        obtain ⟨rows₁, hInv₁⟩ := prevRes.2
        obtain ⟨hinp', hDK, hNG, hNK, hNC, hxNm, hnt', hE', _⟩ :=
          input_num_name_sound hInv₁.2.2.2.2.2.2.2.2.2.2.1 hInv₁.2.2.2.2.2.2.2.2.2.2.2.2.1 hcall
        have hxK : ArenaExtends S₁.inp.env.name_keys S₂.inp.env.name_keys := by
          unfold parse.Input.num_name env.Environment.num_name at hcall
          obtain ⟨⟨_, ev'⟩, hs, hcall⟩ := bind_eq_ok hcall
          obtain ⟨_, hEq⟩ := Prod.mk.inj (Result.ok_injective hcall)
          have hev : S₂.inp.env = ev' := by rw [← hEq]
          rw [hev]; exact (intern_name_tables hInv₁.2.2.2.2.2.2.2.2.2.2.1 hs).2.2.2
        obtain ⟨hMono, hInv₂⟩ :=
          str_or_num_name_step_sound hInv₁ hinp' hDK hNG hNK hNC hxNm hxK hnt' hE' hg hResEq hAuthClean
        exact ⟨hMono, rows₁, hInv₂⟩
      ⟨.snocFlagged prevRes.1 (fun _ => False) (fun _ _ h => h.elim)
        (fun n => by dsimp [RustRawState.toRawState]; rw [hResEq]) hStep.1 hMeta, hStep.2⟩
  | _, .snocLevel (S₁ := S₁) (S₂ := S₂) prev hcall hg hResEq hMeta =>
      let prevRes := rustRawTrace_to_rawOpTrace hPool hCatch hArcGetMut hMapErrOk hInv₀ prev
      have hStep : RawStepMono S₁.toRawState S₂.toRawState (fun _ => False) ∧ ∃ rows₂, RustRawStateInv S₂ rows₂ := by
        obtain ⟨rows₁, hInv₁⟩ := prevRes.2
        obtain ⟨hinp', ht', hok2, hlw2, hinst2, hxL, _, hE'⟩ :=
          input_level_sound hInv₁.2.2.2.2.2.2.2.1 hInv₁.2.2.2.2.2.2.2.2.1
            hInv₁.2.2.2.2.2.2.2.2.2.1 hInv₁.2.2.2.2.2.2.2.2.2.2.2.2.1 hcall
        have hxN : ArenaExtends S₁.inp.t.scope.nodes S₂.inp.t.scope.nodes := by rw [ht']; exact ArenaExtends.refl _
        obtain ⟨hMono, hInv₂⟩ := level_or_node_step_sound hInv₁ hinp' hok2 hlw2 hinst2 hxN hxL hE' hg hResEq
        exact ⟨hMono, rows₁, hInv₂⟩
      ⟨.snocFlagged prevRes.1 (fun _ => False) (fun _ _ h => h.elim)
        (fun n => by dsimp [RustRawState.toRawState]; rw [hResEq]) hStep.1 hMeta, hStep.2⟩
  | _, .snocNode (S₁ := S₁) (S₂ := S₂) prev hcall hraw hg hResEq hMeta =>
      let prevRes := rustRawTrace_to_rawOpTrace hPool hCatch hArcGetMut hMapErrOk hInv₀ prev
      have hStep : RawStepMono S₁.toRawState S₂.toRawState (fun _ => False) ∧ ∃ rows₂, RustRawStateInv S₂ rows₂ := by
        obtain ⟨rows₁, hInv₁⟩ := prevRes.2
        obtain ⟨raw, hraw'⟩ := hraw
        obtain ⟨hinp', ht', hok2, hlw2, hinst2, hxN, _, _, hE'⟩ :=
          input_node_sound hInv₁.2.2.2.2.2.2.2.1 hInv₁.2.2.2.2.2.2.2.2.1
            hInv₁.2.2.2.2.2.2.2.2.2.1 hInv₁.2.2.2.2.2.2.2.2.2.2.2.2.1 hraw' hcall
        have hxL : ArenaExtends S₁.inp.t.u.levels S₂.inp.t.u.levels := by rw [ht']; exact ArenaExtends.refl _
        obtain ⟨hMono, hInv₂⟩ := level_or_node_step_sound hInv₁ hinp' hok2 hlw2 hinst2 hxN hxL hE' hg hResEq
        exact ⟨hMono, rows₁, hInv₂⟩
      ⟨.snocFlagged prevRes.1 (fun _ => False) (fun _ _ h => h.elim)
        (fun n => by dsimp [RustRawState.toRawState]; rw [hResEq]) hStep.1 hMeta, hStep.2⟩
  | _, .snocAxiomFlush (S₁ := S₁) (S₂ := S₂) (sig := sig) prev hFresh hdecl hflush occNew hg hKnownEq hResEq hOccFresh
      hMeta hNotRes hNonResAx hAuthClean hTyRefs =>
      let prevRes := rustRawTrace_to_rawOpTrace hPool hCatch hArcGetMut hMapErrOk hInv₀ prev
      let dCanon : DeclInfo := ⟨sig.params.val, sig.ty, .Axiom, false, false⟩
      have hStep :
          dCanon.params.Nodup ∧ dCanon.Safe ∧
          S₂.toRawState.W.decl sig.name = some dCanon ∧ S₂.toRawState.resOcc sig.name = some occNew ∧
          RawStepMono S₁.toRawState S₂.toRawState (· = sig.name) ∧
          (∃ (Δ : Ctx) (τ : CVal) (u : Lvl),
            NoLocals Δ ∧ Δ.unsafe_ = false ∧ Δ.params = dCanon.params ∧
            Derives S₁.toRawState.W Δ (.infer .full CEnv.empty dCanon.ty τ) ∧
            Derives S₁.toRawState.W Δ (.whnf τ (.sort u))) ∧
          (∃ rows₂, RustRawStateInv S₂ rows₂) := by
        obtain ⟨rows₁, hInv₁⟩ := prevRes.2
        have hMapErr1 := fun r t t' h0 => (hMapErrOk r t t' h0).1
        obtain ⟨_, _, _, _, hDisj⟩ := declare_ok_dispatch hMapErr1 hInv₁.2.2.2.1 hdecl
        have hArm := match hDisj with
          | .inl ⟨hIdT, _⟩ => by rw [hFresh] at hIdT; cases core.result.Result.Ok.inj (Result.ok_injective hIdT)
          | .inr ⟨_, hA⟩ => hA
        obtain ⟨dRow, hdn, hdp, hdty, hdk, hdu, hdpt, hnd, hsafe, hDecl2, hRes2, hMono, hCert, hInv2⟩ :=
          declare_flush_step_sound hPool hCatch hArcGetMut hMapErrOk hInv₁ hArm (.inl rfl)
            (fun d0 hd0n hd0k => .inr (.inr ⟨hd0k, fun s hs => hNonResAx s (by rw [← hd0n]; exact hs)⟩))
            hflush hg hKnownEq hResEq hOccFresh hAuthClean hTyRefs (fun _ h => by cases h)
        have hEqCanon : declInfo dRow = dCanon := by
          unfold declInfo dCanon; rw [hdp, hdty, hdk, hdu, hdpt]
        rw [hEqCanon] at hsafe hDecl2
        obtain ⟨Δ, τ, u, hnl, huns, hps, hInf, hWhnf, _, _⟩ := hCert
        exact ⟨by dsimp [dCanon]; rw [← hdp]; exact hnd, hsafe, hDecl2, hRes2, hMono,
          ⟨Δ, τ, u, hnl, huns, by dsimp [dCanon]; rw [← hdp]; exact hps,
            by dsimp [dCanon]; rw [← hdty]; exact hInf, hWhnf⟩, ⟨_, hInv2⟩⟩
      let hCertEx := hStep.2.2.2.2.2.1
      let Δ := Classical.choose hCertEx
      let h1 := Classical.choose_spec hCertEx
      let τ := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let u := Classical.choose h2
      let h3 := Classical.choose_spec h2
      ⟨.snocAxiom prevRes.1 sig.name dCanon occNew
        hStep.1 hStep.2.1 rfl hStep.2.2.1 hStep.2.2.2.1 hStep.2.2.2.2.1 hMeta hNotRes
        Δ h3.1 h3.2.1 h3.2.2.1 τ u h3.2.2.2.1 h3.2.2.2.2, hStep.2.2.2.2.2.2⟩
  | _, .snocOpaqueFlush (S₁ := S₁) (S₂ := S₂) (inpMid := inpMid) (sig := sig) (val := val) (thm := thm)
      prev hFresh hdecl hflush occNew hg
      hKnownEq hResEq hOccFresh hMeta hNotRes hAuthClean hTyRefs hValRefs =>
      let prevRes := rustRawTrace_to_rawOpTrace hPool hCatch hArcGetMut hMapErrOk hInv₀ prev
      let dCanon : DeclInfo := ⟨sig.params.val, sig.ty, .Opaque, false, false⟩
      have hStep :
          dCanon.params.Nodup ∧ dCanon.Safe ∧
          S₂.toRawState.W.decl sig.name = some dCanon ∧ S₂.toRawState.resOcc sig.name = some occNew ∧
          RawStepMono S₁.toRawState S₂.toRawState (· = sig.name) ∧
          (∃ (Δ : Ctx) (τ : CVal) (u : Lvl),
            NoLocals Δ ∧ Δ.unsafe_ = false ∧ Δ.params = dCanon.params ∧
            Derives S₁.toRawState.W Δ (.infer .full CEnv.empty dCanon.ty τ) ∧
            Derives S₁.toRawState.W Δ (.whnf τ (.sort u)) ∧
            (thm = true → u = Lvl.zero) ∧
            Derives S₁.toRawState.W Δ (.checkValue true CEnv.empty val dCanon.ty)) ∧
          (∃ rows₂, RustRawStateInv S₂ rows₂) := by
        obtain ⟨rows₁, hInv₁⟩ := prevRes.2
        have hMapErr1 := fun r t t' h0 => (hMapErrOk r t t' h0).1
        obtain ⟨_, _, _, _, hDisj⟩ := declare_ok_dispatch hMapErr1 hInv₁.2.2.2.1 hdecl
        have hArmRaw := match hDisj with
          | .inl ⟨hIdT, _⟩ => by rw [hFresh] at hIdT; cases core.result.Result.Ok.inj (Result.ok_injective hIdT)
          | .inr ⟨_, hA⟩ => hA
        have hArm : ∃ d0, declaration.Signature.into_decl sig S₁.inp .Opaque false false = Result.ok (.Ok d0) ∧
            parse.Input.install S₁.inp d0 (some val) thm thm = Result.ok (.Ok (), inpMid) := by
          cases thm with
          | true => exact hArmRaw.2
          | false => exact hArmRaw.2
        obtain ⟨dRow, hdn, hdp, hdty, hdk, hdu, hdpt, hnd, hsafe, hDecl2, hRes2, hMono, hCert, hInv2⟩ :=
          declare_flush_step_sound hPool hCatch hArcGetMut hMapErrOk hInv₁ hArm (.inr (.inr rfl))
            (fun _ _ hd0k => .inr (.inl hd0k))
            hflush hg hKnownEq hResEq hOccFresh hAuthClean hTyRefs (fun v hv => by cases hv; exact hValRefs)
        have hEqCanon : declInfo dRow = dCanon := by
          unfold declInfo dCanon; rw [hdp, hdty, hdk, hdu, hdpt]
        rw [hEqCanon] at hsafe hDecl2
        obtain ⟨Δ, τ, u, hnl, huns, hps, hInf, hWhnf, hthm, hChk⟩ := hCert
        exact ⟨by dsimp [dCanon]; rw [← hdp]; exact hnd, hsafe, hDecl2, hRes2, hMono,
          ⟨Δ, τ, u, hnl, huns, by dsimp [dCanon]; rw [← hdp]; exact hps,
            by dsimp [dCanon]; rw [← hdty]; exact hInf, hWhnf, hthm,
            by dsimp [dCanon]; rw [← hdty]; exact hChk val rfl⟩, ⟨_, hInv2⟩⟩
      let hCertEx := hStep.2.2.2.2.2.1
      let Δ := Classical.choose hCertEx
      let h1 := Classical.choose_spec hCertEx
      let τ := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let u := Classical.choose h2
      let h3 := Classical.choose_spec h2
      ⟨.snocOpaque prevRes.1 sig.name dCanon occNew val thm
        hStep.1 hStep.2.1 rfl hStep.2.2.1 hStep.2.2.2.1 hStep.2.2.2.2.1 hMeta hNotRes
        Δ h3.1 h3.2.1 h3.2.2.1 τ u h3.2.2.2.1 h3.2.2.2.2.1 h3.2.2.2.2.2.1 h3.2.2.2.2.2.2,
        hStep.2.2.2.2.2.2⟩
  | _, .snocDefFlush (S₁ := S₁) (S₂ := S₂) (sig := sig) (val := val) (hints := hints) prev hFresh hdecl hflush occNew hg
      hKnownEq hResEq hOccFresh hMeta hNotRes hAuthClean hTyRefs hValRefs hStrOfList hNatAuth =>
      let prevRes := rustRawTrace_to_rawOpTrace hPool hCatch hArcGetMut hMapErrOk hInv₀ prev
      let dCanon : DeclInfo := ⟨sig.params.val, sig.ty, .Definition val hints, false, false⟩
      have hStep :
          dCanon.params.Nodup ∧ dCanon.Safe ∧
          S₂.toRawState.W.decl sig.name = some dCanon ∧ S₂.toRawState.resOcc sig.name = some occNew ∧
          RawStepMono S₁.toRawState S₂.toRawState (· = sig.name) ∧
          (∃ (Δ : Ctx) (τ : CVal) (u : Lvl),
            NoLocals Δ ∧ Δ.unsafe_ = false ∧ Δ.params = dCanon.params ∧
            Derives S₁.toRawState.W Δ (.infer .full CEnv.empty dCanon.ty τ) ∧
            Derives S₁.toRawState.W Δ (.whnf τ (.sort u)) ∧
            Derives S₁.toRawState.W Δ (.checkValue true CEnv.empty val dCanon.ty)) ∧
          (∃ rows₂, RustRawStateInv S₂ rows₂) := by
        obtain ⟨rows₁, hInv₁⟩ := prevRes.2
        have hMapErr1 := fun r t t' h0 => (hMapErrOk r t t' h0).1
        obtain ⟨_, _, _, _, hDisj⟩ := declare_ok_dispatch hMapErr1 hInv₁.2.2.2.1 hdecl
        have hArmRaw := match hDisj with
          | .inl ⟨hIdT, _⟩ => by rw [hFresh] at hIdT; cases core.result.Result.Ok.inj (Result.ok_injective hIdT)
          | .inr ⟨_, hA⟩ => hA
        obtain ⟨dRow, hdn, hdp, hdty, hdk, hdu, hdpt, hnd, hsafe, hDecl2, hRes2, hMono, hCert, hInv2⟩ :=
          declare_flush_step_sound hPool hCatch hArcGetMut hMapErrOk hInv₁ hArmRaw.2
            (.inr (.inl ⟨val, hints, rfl, rfl⟩)) (fun _ _ hd0k => .inl ⟨val, hints, hd0k⟩)
            hflush hg hKnownEq hResEq hOccFresh hAuthClean hTyRefs (fun v hv => by cases hv; exact hValRefs)
        have hEqCanon : declInfo dRow = dCanon := by
          unfold declInfo dCanon; rw [hdp, hdty, hdk, hdu, hdpt]
        rw [hEqCanon] at hsafe hDecl2
        obtain ⟨Δ, τ, u, hnl, huns, hps, hInf, hWhnf, _, hChk⟩ := hCert
        exact ⟨by dsimp [dCanon]; rw [← hdp]; exact hnd, hsafe, hDecl2, hRes2, hMono,
          ⟨Δ, τ, u, hnl, huns, by dsimp [dCanon]; rw [← hdp]; exact hps,
            by dsimp [dCanon]; rw [← hdty]; exact hInf, hWhnf,
            by dsimp [dCanon]; rw [← hdty]; exact hChk val rfl⟩, ⟨_, hInv2⟩⟩
      let hCertEx := hStep.2.2.2.2.2.1
      let Δ := Classical.choose hCertEx
      let h1 := Classical.choose_spec hCertEx
      let τ := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let u := Classical.choose h2
      let h3 := Classical.choose_spec h2
      ⟨.snocDef prevRes.1 sig.name dCanon occNew val hints
        hStep.1 hStep.2.1 rfl hStep.2.2.1 hStep.2.2.2.1 hStep.2.2.2.2.1 hMeta hNotRes
        Δ h3.1 h3.2.1 h3.2.2.1 τ u h3.2.2.2.1 h3.2.2.2.2.1 h3.2.2.2.2.2 hStrOfList hNatAuth,
        hStep.2.2.2.2.2.2⟩

/-- **End-to-End Rust `parse.Input` Footprint Soundness & Relative Consistency:**
starting from a real `parse.Input.new threads = Result.ok inp₀` and any `RustRawTrace` to `S₁`,
for any pre-erasure-closed selection `Keep : Occurrence → Bool` whose retained entries are
modeled (`PreModeledOn`), the restricted `Metalean` environment `R.E'` has exact footprint
coverage, embeds into `R.E`, preserves target entries and bodies, admits a `Metalean.Env.Model.{0}`,
and is logically consistent (`R.E'.Con ∧ ¬ ∃ e, R.E'[.nil] ⊢ e : Expr.falseTy`) — even when
`sorryAx` or other dropped axioms were executed and flushed in `parse.Input` outside `Keep`. -/
theorem rust_input_footprint_sound_and_consistent
    (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ : parse.Input} {S₁ : RustRawState}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (tr : RustRawTrace (RustRawState.ofNew inp₀) S₁)
    (Keep : Occurrence → Bool)
    (hClosed : PreErasureClosed
      (rustRawTrace_to_rawOpTrace hPool hCatch hArcGetMut hMapErrOk
        (input_new_rustRawStateInv hnew) tr).1 Keep)
    (hSupp' :
      let rawTr := (rustRawTrace_to_rawOpTrace hPool hCatch hArcGetMut hMapErrOk
        (input_new_rustRawStateInv hnew) tr).1
      let R := footprint_structural_restriction rawTr Keep (input_new_restrictedSeed hnew Keep) hClosed
      PreModeledOn R.pre') :
    let rawTr := (rustRawTrace_to_rawOpTrace hPool hCatch hArcGetMut hMapErrOk
      (input_new_rustRawStateInv hnew) tr).1
    let R := footprint_structural_restriction rawTr Keep (input_new_restrictedSeed hnew Keep) hClosed
    (∃ (_m' : Env.Model.{0} R.E'),
      R.E'.Con ∧ ¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.falseTy) ∧
    (∀ n occ, R.B'.resolve n = some occ ↔ R.B.resolve n = some occ ∧ Keep occ = true) ∧
    (∀ {n : U32} {occ : Occurrence} {d : DeclInfo},
      S₁.toRawState.W.decl n = some d → S₁.resOcc n = some occ → d.Safe → Keep occ = true →
      ∃ rc' : RoleCoord (ζ := R.ζ'),
        R.B'.resolve n = some occ ∧
        R.B'.coord occ = some rc' ∧
        R.B.resolve n = some occ ∧
        R.B.coord occ = some (roleCoordMapHead R.ι.toHeadRen rc')) := by
  intro rawTr R
  obtain ⟨m', hCon', hNoFalse', _, _, _⟩ :=
    footprint_relative_soundness_and_consistency rawTr Keep (input_new_restrictedSeed hnew Keep) hClosed
      punitModel hSupp'
  refine ⟨⟨m', hCon', hNoFalse'⟩, (footprint_exact_coverage rawTr Keep (input_new_restrictedSeed hnew Keep) hClosed).2.1, ?_⟩
  intro n occ d hd hro hsafe hk
  have hResFull : R.B.resolve n = some occ := (R.hResOcc n occ).mpr ⟨hro, d, hd, hsafe⟩
  have hRes' : R.B'.resolve n = some occ := (R.hResKeep n occ).mpr ⟨hResFull, hk⟩
  have hd' : (maskWorld S₁.toRawState.W (dropOfKeep S₁.resOcc Keep)).decl n = some d := by
    simp [maskWorld, dropOfKeep, KeepName, hro, hk, hd]
  obtain ⟨rc', _, _, _, hCo', _⟩ := R.hAgrees'.declSound n d occ hd' hRes'
  exact ⟨rc', hRes', hCo', hResFull, R.hCoordMap occ rc' hCo'⟩

/-! ### 5. Concrete End-to-End Rust Witness: `parse.Input` with `axiom sorryAx : ∀ P : Prop, P` + `def myDef : Sort 1 := Sort 0` -/

namespace RustSorryAxDefWitness

private theorem rawOpTrace_last_decl_mono {S₀ S₁ : RawState} (tr : RawOpTrace S₀ S₁) :
    match tr with
    | @RawOpTrace.snocAxiom _ S₁' S₂' _ n d .. => S₂'.W.decl n = some d ∧ RawStepMono S₁' S₂' (· = n)
    | @RawOpTrace.snocDef _ S₁' S₂' _ n d .. => S₂'.W.decl n = some d ∧ RawStepMono S₁' S₂' (· = n)
    | _ => True := by
  cases tr <;> first | exact ⟨‹_›, ‹_›⟩ | trivial

private theorem head_position_lt_len : ∀ {ζ : Sigs} {s : Sig} (η : Head ζ s), η.position < ζ.length
  | _, _, .here => Nat.lt_succ_self _
  | _, _, .there η => Nat.lt_trans (head_position_lt_len η) (Nat.lt_succ_self _)

private theorem head_sig_eq_of_position {ζ : Sigs} {s₁ s₂ : Sig}
    {η₁ : Head ζ s₁} {η₂ : Head ζ s₂} (h : η₁.position = η₂.position) : s₁ = s₂ := by
  induction η₁ with
  | here =>
    cases η₂ with
    | here => rfl
    | there η₂' => have := head_position_lt_len η₂'; simp only [Head.position] at h; omega
  | there η₁' ih =>
    cases η₂ with
    | here => have := head_position_lt_len η₁'; simp only [Head.position] at h; omega
    | there η₂' => exact ih h

private theorem known_eq_empty_of_genKnownMatch {W : World} (h : GenKnownMatch W emptyGen) :
    W.known = emptyKnown := by
  cases h
  cases hkn : W.known with
  | mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 =>
    simp only [hkn, emptyKnown, emptyGen] at *
    congr 1

private theorem genKnownMatch_empty_of_resolve_none {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context}
    (hkn : KnownOK ev ctx ctx.known)
    (hEag : synthetic.resolve ev ctx nbe.EAGER_REDUCE_NAME = Result.ok ctx.known.eager_reduce)
    (hAnd : synthetic.resolve ev ctx (toStr "And") = Result.ok ctx.known.and)
    (hNo : ∀ K ∈ knownTexts, ∀ n, synthetic.resolve ev ctx (toStr K) ≠ Result.ok (some n)) :
    GenKnownMatch (staticWorld t ev ctx ctx.known) emptyGen := by
  have hSlot : ∀ (o : Option U32) (K : String),
      (o, toStr K) ∈ knownSlots ctx.known → K ∈ knownTexts → o = none := by
    intro o K hm hK
    cases ho : o with
    | none => rfl
    | some n =>
      subst ho
      exact (hNo K hK n (hkn (some n) (toStr K) hm)).elim
  have hEagN : ctx.known.eager_reduce = none := by
    cases he : ctx.known.eager_reduce with
    | none => rfl
    | some n =>
      rw [he, nbe.EAGER_REDUCE_NAME] at hEag
      exact (hNo "eagerReduce" (by decide) n hEag).elim
  have hAndN : ctx.known.and = none := by
    cases ha : ctx.known.and with
    | none => rfl
    | some n => rw [ha] at hAnd; exact (hNo "And" (by decide) n hAnd).elim
  refine
    { nat := hSlot ctx.known.nat "Nat" (by simp [knownSlots]) (by decide)
      nat_zero := hSlot ctx.known.nat_zero "Nat.zero" (by simp [knownSlots]) (by decide)
      nat_succ := hSlot ctx.known.nat_succ "Nat.succ" (by simp [knownSlots]) (by decide)
      string := hSlot ctx.known.string "String" (by simp [knownSlots]) (by decide)
      string_of_list := hSlot ctx.known.string_of_list "String.ofList" (by simp [knownSlots]) (by decide)
      char_ := hSlot ctx.known.char_ "Char" (by simp [knownSlots]) (by decide)
      char_of_nat := hSlot ctx.known.char_of_nat "Char.ofNat" (by simp [knownSlots]) (by decide)
      list := hSlot ctx.known.list "List" (by simp [knownSlots]) (by decide)
      list_nil := hSlot ctx.known.list_nil "List.nil" (by simp [knownSlots]) (by decide)
      list_cons := hSlot ctx.known.list_cons "List.cons" (by simp [knownSlots]) (by decide)
      bool_true := hSlot ctx.known.bool_true "Bool.true" (by simp [knownSlots]) (by decide)
      bool_false := hSlot ctx.known.bool_false "Bool.false" (by simp [knownSlots]) (by decide)
      eager_reduce := hEagN
      and_ := hAndN }

private theorem leaf_no_const (W : World) (e : U32)
    (hleaf : (∃ u, W.node e = some (.«Sort» u)) ∨ (∃ k, W.node e = some (.Bound k))) :
    (∀ m, ¬ CTermNames W.node e m) ∧ (∀ f, ¬ CTermFrees W.node e f) ∧ (¬ CTermHasStr W.node e) := by
  refine ⟨fun m hc => ?_, fun f hf => ?_, fun hs => ?_⟩
  · cases hc <;> (rcases hleaf with ⟨_, hl⟩ | ⟨_, hl⟩ <;> simp_all)
  · cases hf <;> (rcases hleaf with ⟨_, hl⟩ | ⟨_, hl⟩ <;> simp_all)
  · cases hs <;> (rcases hleaf with ⟨_, hl⟩ | ⟨_, hl⟩ <;> simp_all)

private theorem sort_clean (W : World) (Sd : U32 → Bool) (e u : U32)
    (hnd : W.node e = some (.«Sort» u)) : CleanTerm W Sd (fun _ => False) e := by
  have hL := leaf_no_const W e (.inl ⟨u, hnd⟩)
  exact ⟨fun m hct => (hL.1 m hct).elim, fun f hcf => (hL.2.1 f hcf).elim, fun hcs => (hL.2.2 hcs).elim⟩

private theorem pi_sort_bound_no_const (node : U32 → Option expr_ast.Node) (e tS bS u kB : U32)
    (h1 : node e = some (.Pi tS bS)) (h2 : node tS = some (.«Sort» u)) (h3 : node bS = some (.Bound kB)) :
    ∀ m, ¬ CTermNames node e m := by
  intro m hct
  cases hct with
  | piDom hp h' => rw [h1] at hp; cases hp; cases h' <;> simp_all
  | piBody hp h' => rw [h1] at hp; cases hp; cases h' <;> simp_all
  | const hc | appL hc _ | appR hc _ | lamDom hc _ | lamBody hc _ | letTy hc _ | letVal hc _
  | letBody hc _ | projRecv hc _ | projOwner hc => rw [h1] at hc; cases hc

/-- Helper: when `nameGet` maps no known-table spelling in `S₁.inp.env`, a `declare + flush` step
keeps `S₂.inp.context.known = S₁.inp.context.known` (empty), and preserves `name_map`, `names`,
`t.scope.nodes` cells, and `rows` updates. -/
private theorem declare_flush_known_empty
    (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {S₁ : RustRawState} {inpMid inp₂ : parse.Input} {rows : U32 → Option env.Decl}
    {sig : declaration.Signature} {k : env.Kind} {value : Option U32}
    {thm fp : Bool}
    (hInv₁ : RustRawStateInv S₁ rows)
    (hEmpty₁ : S₁.inp.context.known = emptyKnown)
    (hNoKnown₁ : ∀ K ∈ knownTexts, ∀ n, nameGet S₁.inp.env (toStr K) ≠ Result.ok (some n))
    (hArm : ∃ d0, declaration.Signature.into_decl sig S₁.inp k false false = Result.ok (.Ok d0) ∧
      parse.Input.install S₁.inp d0 value thm fp = Result.ok (.Ok (), inpMid))
    (hKind : k = .Axiom ∨ (∃ v hints, k = .Definition v hints ∧ value = some v) ∨ k = .Opaque)
    (hflush : parse.Input.flush inpMid = Result.ok (.Ok (), inp₂)) :
    inp₂.context.known = S₁.inp.context.known ∧
    inp₂.env.name_map = S₁.inp.env.name_map ∧
    (∀ idx, arenaCell inp₂.t.scope.nodes idx = arenaCell S₁.inp.t.scope.nodes idx) ∧
    (∀ idx, arenaCell inp₂.env.names idx = arenaCell S₁.inp.env.names idx) ∧
    rows sig.name = none := by
  obtain ⟨hJobs1, _, _, _, hVwLoc1, hLive1, _, hok1, hlw1, hinst1, hnt1, hknOK1, hE1, _⟩ := hInv₁
  obtain ⟨d0, hinto, hinst⟩ := hArm
  obtain ⟨hd0n, _, _, hd0k, hd0u, hd0pt, _, ⟨_, hnmCell⟩, _, _⟩ := signature_into_decl_ok hinto
  have hNamed0 : d0.name.val < arenaLen S₁.inp.env.names := arenaCell_some_lt hE1.namesWF hnmCell
  obtain ⟨hFreshRows, _, _, dRow, inpPre, lim, _, _, _, _, _, _,
    htPre, _, _, _, _, _, _, _, _, heNPre, heNMPre, _, _,
    hntPre, hLivePre, hGenStepPre, hknOKPre, _, hEPre, hJbPre, hPostPre⟩ :=
    input_install_safe_ok hok1 hnt1 hE1 hLive1 hknOK1 hVwLoc1 ⟨hd0u, hd0pt⟩ (by rw [hd0k]; exact hKind) hNamed0 hinst
  have hinpMidEq : inpMid = { inpPre with count := inpMid.count } := by
    rcases hPostPre with h1 | ⟨_, hge, _⟩
    · exact h1
    · exfalso; rw [hJbPre, hJobs1] at hge; simp [parse.BATCH] at hge
  have hMidKn : inpMid.context.known = S₁.inp.context.known := by
    rw [hinpMidEq]; dsimp only
    rcases hGenStepPre with ⟨hce, _⟩ | ⟨_, _, hResGet, hEag, hAnd⟩
    · rw [hce]
    · have hNoKn : ∀ K ∈ knownTexts, ∀ n,
          synthetic.resolve inpPre.env inpPre.context (toStr K) ≠ Result.ok (some n) := by
        intro K hK n hres
        have hng := hResGet (toStr K) n hres
        unfold nameGet at hng; rw [heNMPre] at hng
        exact hNoKnown₁ K hK n hng
      have hkm := genKnownMatch_empty_of_resolve_none (t := inpPre.t) hknOKPre hEag hAnd hNoKn
      rw [hEmpty₁]; exact known_eq_empty_of_genKnownMatch hkm
  have hokMid : StoreOK inpMid.t.u.levels inpMid.t.scope := by rw [hinpMidEq]; dsimp only; rw [htPre]; exact hok1
  have hlwMid : LevelArenaWF inpMid.t.u.levels := by rw [hinpMidEq]; dsimp only; rw [htPre]; exact hlw1
  have hinstMid : InstOK inpMid.t := by rw [hinpMidEq]; dsimp only; rw [htPre]; exact hinst1
  have hntMid : NameTablesOK inpMid.env := by rw [hinpMidEq]; exact hntPre
  have hEMid : EnvOK inpMid.t inpMid.env inpMid.context (Function.update rows d0.name (some dRow)) := by
    rw [hinpMidEq]; exact hEPre
  have hMapErr1 : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () := fun r t t' h0 => (hMapErrOk r t t' h0).1
  obtain ⟨_, _, _, _, _, _, _, _, i1, i2, hf1, hmid, hf2⟩ := flush_ok hMapErr1 hflush
  obtain ⟨_, _, _, _, _, _, hc1, _, _, hok1', hlw1', hinst1', _, _, hcn1, _, _, _, hnm1, _, _, hcnE1, _, hnt1', hE1', _⟩ :=
    finish_framing hMapErrOk hokMid hlwMid hinstMid hntMid.flush hEMid hf1
  rcases hmid with ⟨_, rfl⟩ | ⟨_, _, _, hsub⟩
  · have hE1c : EnvOK i2.t i2.env i2.context (Function.update rows d0.name (some dRow)) := by rw [hc1]; exact hE1'
    obtain ⟨_, _, _, _, _, _, hc2, _, _, _, _, _, _, _, hcn2, _, _, _, hnm2, _, _, hcnE2, _, _, _, _⟩ :=
      finish_framing hMapErrOk hok1' hlw1' hinst1' hnt1' hE1c hf2
    refine ⟨by rw [hc2, hc1]; exact hMidKn, by rw [hnm2, hnm1, hinpMidEq]; exact heNMPre,
      fun idx => by rw [hcn2, hcn1, hinpMidEq]; dsimp only; rw [htPre],
      fun idx => by rw [hcnE2, hcnE1, hinpMidEq]; dsimp only; rw [heNPre], by rw [← hd0n]; exact hFreshRows⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hnm2, _, _, hcnE2, _, hnt2', hE2Fn, _, _, _, hc2, _, _,
      _, _, _, _, _, _, _, _, _, _, hok2', hlw2', hinst2', hcn2, _, _, _, _⟩ :=
      submit_jobs_ok (inp := { i1 with transaction_failed := true })
        (inp' := { i2 with transaction_failed := true }) hPool hArcGetMut (fun _ => True)
        (fun _ _ => trivial) (fun _ _ => trivial) hok1' hlw1' hinst1' hnt1' hsub
    have hE2' : EnvOK i2.t i2.env i2.context (Function.update rows d0.name (some dRow)) := by
      have h1 : EnvOK i1.t i1.env i1.context (Function.update rows d0.name (some dRow)) := by rw [hc1]; exact hE1'
      have h2 := hE2Fn i1.context (Function.update rows d0.name (some dRow)) h1
      rw [hc2]; exact h2
    have hok2'' : StoreOK i2.t.u.levels i2.t.scope := hok2'
    have hlw2'' : LevelArenaWF i2.t.u.levels := hlw2'
    have hinst2'' : InstOK i2.t := hinst2'
    have hnt2'' : FlushNameTablesOK i2.env := hnt2'
    obtain ⟨_, _, _, _, _, _, hc3, _, _, _, _, _, _, _, hcn3, _, _, _, hnm3, _, _, hcnE3, _, _, _, _⟩ :=
      finish_framing hMapErrOk hok2'' hlw2'' hinst2'' hnt2'' hE2' hf2
    refine ⟨by rw [hc3, hc2, hc1]; exact hMidKn, by rw [hnm3, hnm2, hnm1, hinpMidEq]; exact heNMPre,
      fun idx => by rw [hcn3, hcn2, hcn1, hinpMidEq]; dsimp only; rw [htPre],
      fun idx => by rw [hcnE3, hcnE2, hcnE1, hinpMidEq]; dsimp only; rw [heNPre], by rw [← hd0n]; exact hFreshRows⟩

/-- Concrete end-to-end Rust witness chaining REAL `parse.Input.new → str_name ("sorryAx") →
str_name ("myDef") → level .Zero → level (.Succ u0) → node (.Sort u0) → node (.Sort u1) →
node (.Bound 0) → node (.Pi eProp eB0) → declare (axiom sorryAx : ∀ P : Prop, P) → flush →
declare (def myDef : Sort 1 := Sort 0) → flush`, dropping `sorryAx` outside `Keep`, and proving
via `rustRawTrace_to_rawOpTrace` + `rust_input_footprint_sound_and_consistent` that:
1. `sorryAx` is admitted in the full Rust environment (`R.B.resolve nmSorry = some occSorry`) and
   erased from the restricted environment (`R.B'.resolve nmSorry = none`),
2. `myDef` survives in `R.B'` (`R.B'.resolve nmDef = some occDef`) at coordinate `.const .def 0 η'`
   with exact entry `R.E'.get η' = .def T' v'`, `ExprDenotes` of `eType0 → T'` and `eProp → v'`,
   `(R.E'[.nil] ⊢ T' : .sort uDef)`, `(R.E'[.nil] ⊢ v' : T')`, and `PreBodyAtPred`, and
3. `R.E'` has a `Metalean.Env.Model.{0}` and is logically consistent
   (`R.E'.Con ∧ ¬ ∃ e, R.E'[.nil] ⊢ e : Expr.falseTy`). -/
theorem rust_sorryAx_def_footprint_witness
    (hPool : ∀ {T0 F : Type} (inst : core.ops.function.FnOnce F Unit (T0 × Bool))
      (f : F) (h : parse.checkers.Handle T0) (res : T0),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ inp₁ inp₂ inp₃ inp₄ inp₅ inp₆ inp₇ inp₈ inp₉ inp₁₀ inp₁₁ inp₁₂ : parse.Input}
    {nmSorry nmDef u0 u1 eProp eType0 eB0 eSorryTy : U32} {hints : env.Hints}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (hnameS : parse.Input.str_name inp₀ 0#u32 (toStr "sorryAx") = Result.ok (nmSorry, inp₁))
    (hnameD : parse.Input.str_name inp₁ 0#u32 (toStr "myDef") = Result.ok (nmDef, inp₂))
    (hlev0 : parse.Input.level inp₂ .Zero = Result.ok (u0, inp₃))
    (hlev1 : parse.Input.level inp₃ (.Succ u0) = Result.ok (u1, inp₄))
    (hndProp : parse.Input.node inp₄ (.«Sort» u0) = Result.ok (eProp, inp₅))
    (hndType0 : parse.Input.node inp₅ (.«Sort» u1) = Result.ok (eType0, inp₆))
    (hndB0 : parse.Input.node inp₆ (.Bound 0#u32) = Result.ok (eB0, inp₇))
    (hndSorryTy : parse.Input.node inp₇ (.Pi eProp eB0) = Result.ok (eSorryTy, inp₈))
    (hFreshS : declaration.identical.Input.identical_redeclaration inp₈
      (.Axiom { «name» := nmSorry, params := alloc.vec.Vec.new U32, ty := eSorryTy } false) =
      Result.ok (.Ok false))
    (hdeclS : declaration.Input.declare inp₈
      (.Axiom { «name» := nmSorry, params := alloc.vec.Vec.new U32, ty := eSorryTy } false) =
      Result.ok (.Ok (), inp₉))
    (hflushS : parse.Input.flush inp₉ = Result.ok (.Ok (), inp₁₀))
    (hFreshD : declaration.identical.Input.identical_redeclaration inp₁₀
      (.Definition { «name» := nmDef, params := alloc.vec.Vec.new U32, ty := eType0 } eProp hints .Safe) =
      Result.ok (.Ok false))
    (hdeclD : declaration.Input.declare inp₁₀
      (.Definition { «name» := nmDef, params := alloc.vec.Vec.new U32, ty := eType0 } eProp hints .Safe) =
      Result.ok (.Ok (), inp₁₁))
    (hflushD : parse.Input.flush inp₁₁ = Result.ok (.Ok (), inp₁₂))
    (hNoAuth : ∀ inp (m : U32),
      inp = inp₀ ∨ inp = inp₁ ∨ inp = inp₂ ∨ inp = inp₃ ∨ inp = inp₄ ∨ inp = inp₅ ∨
      inp = inp₆ ∨ inp = inp₇ ∨ inp = inp₈ ∨ inp = inp₉ ∨ inp = inp₁₀ ∨ inp = inp₁₁ ∨ inp = inp₁₂ →
      ¬ (staticWorld inp.t inp.env inp.context inp.context.known).authorized m) :
    let occSorry : Occurrence := ⟨0, 0, 0⟩
    let occDef : Occurrence := ⟨0, 1, 0⟩
    let Keep : Occurrence → Bool := fun o => o == occDef
    let dDef : DeclInfo := ⟨[], eType0, .Definition eProp hints, false, false⟩
    ∃ (S₁₂ : RustRawState) (tr : RustRawTrace (RustRawState.ofNew inp₀) S₁₂)
      (hClosed : PreErasureClosed
        (rustRawTrace_to_rawOpTrace hPool hCatch hArcGetMut hMapErrOk
          (input_new_rustRawStateInv hnew) tr).1 Keep),
      S₁₂.inp = inp₁₂ ∧
      let rawTr := (rustRawTrace_to_rawOpTrace hPool hCatch hArcGetMut hMapErrOk
        (input_new_rustRawStateInv hnew) tr).1
      let R := footprint_structural_restriction rawTr Keep
        (input_new_restrictedSeed hnew Keep) hClosed
      Keep occSorry = false ∧
      R.B.resolve nmSorry = some occSorry ∧
      R.B'.resolve nmSorry = none ∧
      R.B'.resolve nmDef = some occDef ∧
      (∃ (η' : Head R.ζ' (.const .«def» 0)) (uDef : Level 0) (T' v' : Expr R.ζ' 0 0),
        R.B'.coord occDef = some (.const .«def» 0 η') ∧
        R.E'.get η' = .«def» T' v' ∧
        ExprDenotes R.E' .all R.B' S₁₂.toRawState.nodes S₁₂.toRawState.srcLevels
          List.nil List.nodup_nil .nil (fun _ => none) eType0 T' ∧
        ExprDenotes R.E' .all R.B' S₁₂.toRawState.nodes S₁₂.toRawState.srcLevels
          List.nil List.nodup_nil .nil (fun _ => none) eProp v' ∧
        (R.E'[.nil] ⊢ T' : .sort uDef) ∧
        (R.E'[.nil] ⊢ v' : T') ∧
        PreBodyAtPred rawTr R.ι R.B R.B' nmDef dDef eProp List.nodup_nil uDef T' v') ∧
      (∃ (_m' : Env.Model.{0} R.E'),
        R.E'.Con ∧ ¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.falseTy) := by
  intro occSorry occDef Keep dDef
  have hMapErr1 : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () := fun r t t' h0 => (hMapErrOk r t t' h0).1
  have hInv0 := input_new_rustRawStateInv hnew
  obtain ⟨_, _, _, _, _, _, _, hok0, hlw0, hinst0, hnt0, _, hE0, _, hKm0, _⟩ := input_new_rustRawStateInv hnew
  have hToStrInj : ∀ {A B : String}, A.length ≤ 1000 → B.length ≤ 1000 → toStr A = toStr B → A = B := by
    intro A B hA hB hEq
    exact (strOfString_eq_toStr (strOfString_toStr (lit_fits A hA)) (lit_fits B hB)).mp hEq
  have hLitDisplayNe : ∀ {ev : env.Environment} {pre : U32} {p K : String} {d : alloc.sync.Arc Str},
      p.length ≤ 1000 → K.length ≤ 1000 →
      K ≠ p → K ≠ "«" ++ p ++ "»" →
      ¬ ('.' :: p.toList) <:+ K.toList → ¬ ('.' :: ("«" ++ p ++ "»").toList) <:+ K.toList →
      keyDisplay ev (.Str pre (toStr p)) = Result.ok (some d) → d ≠ toStr K := by
    intro ev pre p K d hpl hKl h1 h2 h3 h4 hkd hdK
    obtain ⟨S, hS, hd⟩ := keyDisplay_lit (by have := lit_size p; rw [u32_max_val]; omega) hkd
    have hK := lit_fits K hKl
    rcases hd with hd | ⟨P, hd⟩
    · have hSK := (strOfString_eq_toStr hd hK).mp hdK
      rcases hS with rfl | rfl
      · exact h1 hSK.symm
      · exact h2 hSK.symm
    · have hP := (strOfString_eq_toStr hd hK).mp hdK
      have hsuf : ('.' :: S.toList) <:+ K.toList :=
        ⟨P.toList, by rw [← hP]; simp [String.toList_append, String.toList_push]⟩
      rcases hS with rfl | rfl
      · exact h3 hsuf
      · exact h4 hsuf
  have hKnownNotEmpty : ∀ K ∈ knownTexts, K.length ≤ 1000 ∧ K ≠ "" := by decide
  have hSorryNotKnown : ∀ K ∈ knownTexts ++ ["propext", "Classical.choice", "Quot.sound", "Lean.trustCompiler"],
      K.length ≤ 1000 ∧ K ≠ "sorryAx" ∧ K ≠ "«sorryAx»" ∧
      ¬ ('.' :: "sorryAx".toList) <:+ K.toList ∧ ¬ ('.' :: "«sorryAx»".toList) <:+ K.toList := by decide
  have hDefNotKnown : ∀ K ∈ knownTexts,
      K.length ≤ 1000 ∧ K ≠ "myDef" ∧ K ≠ "«myDef»" ∧
      ¬ ('.' :: "myDef".toList) <:+ K.toList ∧ ¬ ('.' :: "«myDef»".toList) <:+ K.toList := by decide
  have hNoKnown0 : ∀ K ∈ knownTexts, ∀ n, nameGet inp₀.env (toStr K) ≠ Result.ok (some n) := by
    intro K hK n hng
    have h0len : arenaCell inp₀.env.names n.val = some (toStr K) := hnt0.2.2.2.2.2.1 (toStr K) n hng
    have hlen1 : arenaLen inp₀.env.names = 1 := by
      unfold parse.Input.new at hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew; obtain ⟨e, he, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew; obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew; obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      simp only [lift, alloc.sync.Arc.new, bind_ok] at hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew; obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew; obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      cases Result.ok_injective hnew
      unfold env.Environment.new at he
      obtain ⟨e0, he0, he⟩ := bind_eq_ok he; obtain ⟨_, _, he⟩ := bind_eq_ok he
      obtain ⟨a1, ha1, he⟩ := bind_eq_ok he; obtain ⟨_, _, he⟩ := bind_eq_ok he
      obtain ⟨_, _, he⟩ := bind_eq_ok he; obtain ⟨⟨_, _⟩, hnm, he⟩ := bind_eq_ok he
      obtain ⟨_, _, he⟩ := bind_eq_ok he; cases Result.ok_injective he
      unfold env.Environment.name_map_mut at hnm
      obtain ⟨⟨_, _⟩, _, hnm⟩ := bind_eq_ok hnm; obtain ⟨⟨_, _⟩, hmk, hnm⟩ := bind_eq_ok hnm
      unfold alloc.sync.Arc.make_mut at hmk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmk)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnm)
      unfold env.Environment.Insts.CoreDefaultDefault.default at he0
      obtain ⟨_, _, he0⟩ := bind_eq_ok he0; obtain ⟨an, han, he0⟩ := bind_eq_ok he0
      obtain ⟨_, _, he0⟩ := bind_eq_ok he0; obtain ⟨_, _, he0⟩ := bind_eq_ok he0
      obtain ⟨_, _, he0⟩ := bind_eq_ok he0; obtain ⟨_, _, he0⟩ := bind_eq_ok he0
      obtain ⟨_, _, he0⟩ := bind_eq_ok he0; obtain ⟨_, _, he0⟩ := bind_eq_ok he0
      rw [← Result.ok_injective he0] at ha1
      have hwn0 : InMemoryArenaWF an ∧ arenaLen an = 0 := by
        unfold verified_arena.Arena.Insts.CoreDefaultDefault.default at han
        obtain ⟨b, hb, han⟩ := bind_eq_ok han
        simp only [lift, alloc.sync.Arc.new, bind_ok] at han; cases Result.ok_injective han
        unfold storage.Base.new at hb; cases Result.ok_injective hb
        exact ⟨⟨rfl, rfl, by simp [arenaLen, alloc.vec.Vec.new]⟩, rfl⟩
      obtain ⟨_, _, hln1, _, _⟩ := arena_push_spec hwn0.1 (by rw [hwn0.2]; omega) ha1
      rw [hwn0.2] at hln1; exact hln1
    have hnlt : n.val < arenaLen inp₀.env.names := arenaCell_some_lt hE0.namesWF h0len
    have hn0 : n.val = 0 := by omega
    have hnt0Zero : arenaCell inp₀.env.names 0 = some (toStr "") := hnt0.2.2.2.2.1
    rw [hn0, hnt0Zero] at h0len
    have ⟨hKl, hKne⟩ := hKnownNotEmpty K hK
    exact hKne (hToStrInj hKl (by decide) (Option.some.inj h0len).symm)
  -- Track builder cells (`str_name`, `level`, `node`) for `hraw`, `hNoKnown2`, `hNonResAx`, `hTyRefs`, `hValRefs`:
  obtain ⟨hinp1, _, _, _, _, _, hnt1, hE1, _⟩ := input_str_name_sound hnt0 hE0 hnameS
  obtain ⟨hinp2, _, _, _, _, hxN2, hnt2, hE2, _⟩ := input_str_name_sound hnt1 hE1 hnameD
  have hSKey1 : arenaCell inp₁.env.name_keys nmSorry.val = some (.Str 0#u32 (toStr "sorryAx")) ∧
      (∀ q, nameGet inp₁.env q = nameGet inp₀.env q ∨
        ∃ d, keyDisplay inp₀.env (.Str 0#u32 (toStr "sorryAx")) = Result.ok (some d) ∧ q = d ∧
          nameGet inp₁.env q = Result.ok (some nmSorry)) := by
    unfold parse.Input.str_name at hnameS
    obtain ⟨⟨_, _⟩, hs, hnameS⟩ := bind_eq_ok hnameS
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnameS)
    have hst := str_name_tables hnt0 hs; exact ⟨hst.2.2.1, hst.2.1⟩
  have hDKey2 : arenaCell inp₂.env.name_keys nmDef.val = some (.Str 0#u32 (toStr "myDef")) ∧
      (∀ q, nameGet inp₂.env q = nameGet inp₁.env q ∨
        ∃ d, keyDisplay inp₁.env (.Str 0#u32 (toStr "myDef")) = Result.ok (some d) ∧ q = d ∧
          nameGet inp₂.env q = Result.ok (some nmDef)) := by
    unfold parse.Input.str_name at hnameD
    obtain ⟨⟨_, _⟩, hs, hnameD⟩ := bind_eq_ok hnameD
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnameD)
    have hst := str_name_tables hnt1 hs; exact ⟨hst.2.2.1, hst.2.1⟩
  have hSName2 : ∃ d, keyDisplay inp₁.env (.Str 0#u32 (toStr "sorryAx")) = Result.ok (some d) ∧
      arenaCell inp₂.env.names nmSorry.val = some d := by
    have hpos : 0 < nmSorry.val := by
      rcases Nat.eq_zero_or_pos nmSorry.val with h0 | h0
      · rw [h0, hnt1.2.2.2.1] at hSKey1; cases hSKey1.1
      · exact h0
    obtain ⟨d, hkd, hc⟩ := hnt1.2.2.2.2.2.2.2.2 nmSorry.val _ hpos hSKey1.1
    exact ⟨d, hkd, hxN2 nmSorry.val d hc⟩
  have hNoKnown2 : ∀ K ∈ knownTexts, ∀ n, nameGet inp₂.env (toStr K) ≠ Result.ok (some n) := by
    intro K hK n hng
    rcases hDKey2.2 (toStr K) with hEq2 | ⟨d, hkd, hq, _⟩
    · rw [hEq2] at hng
      rcases hSKey1.2 (toStr K) with hEq1 | ⟨d, hkd, hq, _⟩
      · rw [hEq1] at hng; exact hNoKnown0 K hK n hng
      · obtain ⟨hKl, h1, h2, h3, h4⟩ := hSorryNotKnown K (List.mem_append_left _ hK)
        exact hLitDisplayNe (by decide) hKl h1 h2 h3 h4 hkd hq.symm
    · obtain ⟨hKl, h1, h2, h3, h4⟩ := hDefNotKnown K hK
      exact hLitDisplayNe (by decide) hKl h1 h2 h3 h4 hkd hq.symm
  obtain ⟨hinp3, _, hok3, hlw3, hinst3, _, _, hE3⟩ :=
    input_level_sound (by rw [hinp2, hinp1]; exact hok0) (by rw [hinp2, hinp1]; exact hlw0)
      (by rw [hinp2, hinp1]; exact hinst0) hE2 hlev0
  obtain ⟨hinp4, _, hok4, hlw4, hinst4, _, _, hE4⟩ := input_level_sound hok3 hlw3 hinst3 hE3 hlev1
  obtain ⟨hinp5, _, hok5, hlw5, hinst5, hxN5, _, hDenProp5, hE5⟩ :=
    input_node_sound (nd := .«Sort» u0) (raw := .sort u0) hok4 hlw4 hinst4 hE4 rfl hndProp
  obtain ⟨hinp6, _, hok6, hlw6, hinst6, hxN6, _, hDenType6, hE6⟩ :=
    input_node_sound (nd := .«Sort» u1) (raw := .sort u1) hok5 hlw5 hinst5 hE5 rfl hndType0
  obtain ⟨hinp7, _, hok7, hlw7, hinst7, hxN7, _, hDenB07, hE7⟩ :=
    input_node_sound (nd := .Bound 0#u32) (raw := .bound 0) hok6 hlw6 hinst6 hE6 rfl hndB0
  have hPropCell7 : arenaCell inp₇.t.scope.nodes eProp.val = some (.«Sort» u0) :=
    hxN7 _ _ (hxN6 _ _ (match hDenProp5 with | .sort h => h))
  have hType0Cell7 : arenaCell inp₇.t.scope.nodes eType0.val = some (.«Sort» u1) :=
    hxN7 _ _ (match hDenType6 with | .sort h => h)
  obtain ⟨hinp8, _, _, _, _, hxN8, _, hDenSorry8, _⟩ :=
    input_node_sound (nd := .Pi eProp eB0) (raw := .pi (.sort u0) (.bound 0)) hok7 hlw7 hinst7 hE7
      ⟨.sort u0, .bound 0, rfl, .sort hPropCell7, hDenB07⟩ hndSorryTy
  have hPropCell8 : arenaCell inp₈.t.scope.nodes eProp.val = some (.«Sort» u0) := hxN8 _ _ hPropCell7
  have hType0Cell8 : arenaCell inp₈.t.scope.nodes eType0.val = some (.«Sort» u1) := hxN8 _ _ hType0Cell7
  have hSorryCells8 : ∃ tS bS kB, arenaCell inp₈.t.scope.nodes eSorryTy.val = some (.Pi tS bS) ∧
      arenaCell inp₈.t.scope.nodes tS.val = some (.«Sort» u0) ∧
      arenaCell inp₈.t.scope.nodes bS.val = some (.Bound kB) := by
    cases hDenSorry8 with
    | pi hpi h1 h2 =>
      rename_i tS bS
      cases h1 with
      | sort hs =>
        have hBoundInv : ∀ {nodes : Nat → Option expr_ast.Node} {e : U32} {k : Nat},
            RawTermDenotes nodes e (.bound k) → ∃ kB, nodes e.val = some (.Bound kB) := by
          intro nodes e k h; cases h with | bound hc => exact ⟨_, hc⟩
        obtain ⟨kB, hkb⟩ := hBoundInv h2
        exact ⟨tS, bS, kB, hpi, hs, hkb⟩
  -- Build the 8-step builder trace `tr8` directly (ZERO `RawStepMono` boilerplate!):
  let mkB (i : parse.Input) : RustRawState :=
    ⟨i, emptyGen, fun _ => none, fun _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ => False⟩
  let tr1 : RustRawTrace (RustRawState.ofNew inp₀) (mkB inp₁) :=
    .snocStrName (.nil _) hnameS rfl rfl ⟨rfl, rfl, rfl⟩
      (fun m _ => ⟨fun h => (hNoAuth inp₁ m (.inr (.inl rfl)) h).elim,
        fun h => (hNoAuth inp₀ m (.inl rfl) h).elim⟩)
  let tr2 : RustRawTrace (RustRawState.ofNew inp₀) (mkB inp₂) :=
    .snocStrName tr1 hnameD rfl rfl ⟨rfl, rfl, rfl⟩
      (fun m _ => ⟨fun h => (hNoAuth inp₂ m (.inr (.inr (.inl rfl))) h).elim,
        fun h => (hNoAuth inp₁ m (.inr (.inl rfl)) h).elim⟩)
  let tr3 : RustRawTrace (RustRawState.ofNew inp₀) (mkB inp₃) :=
    .snocLevel tr2 hlev0 rfl rfl ⟨rfl, rfl, rfl⟩
  let tr4 : RustRawTrace (RustRawState.ofNew inp₀) (mkB inp₄) :=
    .snocLevel tr3 hlev1 rfl rfl ⟨rfl, rfl, rfl⟩
  let tr5 : RustRawTrace (RustRawState.ofNew inp₀) (mkB inp₅) :=
    .snocNode tr4 hndProp ⟨.sort u0, rfl⟩ rfl rfl ⟨rfl, rfl, rfl⟩
  let tr6 : RustRawTrace (RustRawState.ofNew inp₀) (mkB inp₆) :=
    .snocNode tr5 hndType0 ⟨.sort u1, rfl⟩ rfl rfl ⟨rfl, rfl, rfl⟩
  let tr7 : RustRawTrace (RustRawState.ofNew inp₀) (mkB inp₇) :=
    .snocNode tr6 hndB0 ⟨.bound 0, rfl⟩ rfl rfl ⟨rfl, rfl, rfl⟩
  let tr8 : RustRawTrace (RustRawState.ofNew inp₀) (mkB inp₈) :=
    .snocNode tr7 hndSorryTy ⟨.pi (.sort u0) (.bound 0), .sort u0, .bound 0, rfl, .sort hPropCell7, hDenB07⟩ rfl rfl ⟨rfl, rfl, rfl⟩
  -- Extract `RustRawStateInv` at `inp₈` from `rustRawTrace_to_rawOpTrace tr8`!
  let res8 := rustRawTrace_to_rawOpTrace hPool hCatch hArcGetMut hMapErrOk hInv0 tr8
  obtain ⟨rows8, hInv8⟩ := res8.2
  have hEmpty8 : inp₈.context.known = emptyKnown := by
    have hEq := known_eq_empty_of_genKnownMatch hInv8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact hEq
  have hNoKnown8 : ∀ K ∈ knownTexts, ∀ n, nameGet inp₈.env (toStr K) ≠ Result.ok (some n) := by
    rw [hinp8, hinp7, hinp6, hinp5, hinp4, hinp3]; exact hNoKnown2
  -- Step 9–10: `declare (axiom sorryAx : ∀ P : Prop, P)` + `flush`:
  obtain ⟨_, _, _, _, hDisjS⟩ := declare_ok_dispatch hMapErr1 hInv8.2.2.2.1 hdeclS
  have hArmS := match hDisjS with
    | .inl ⟨hIdT, _⟩ => by rw [hFreshS] at hIdT; cases core.result.Result.Ok.inj (Result.ok_injective hIdT)
    | .inr ⟨_, hA⟩ => hA
  obtain ⟨hKn10_8, hNM10_8, hcn10_8, _, _⟩ :=
    declare_flush_known_empty hPool hArcGetMut hMapErrOk hInv8 hEmpty8 hNoKnown8 hArmS (.inl rfl) hflushS
  let resOcc10 : U32 → Option Occurrence := Function.update (fun _ => none) nmSorry (some occSorry)
  let S10 : RustRawState := ⟨inp₁₀, emptyGen, resOcc10, fun _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ => False⟩
  let tr10 : RustRawTrace (RustRawState.ofNew inp₀) S10 :=
    .snocAxiomFlush tr8 hFreshS hdeclS hflushS occSorry rfl hKn10_8 rfl (fun _ h => by cases h)
      ⟨rfl, rfl, rfl⟩ ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
      (fun s hs => by
        obtain ⟨d, hkd, hc⟩ := hSName2
        have hc8 : arenaCell inp₈.env.names nmSorry.val = some d := by
          rw [hinp8, hinp7, hinp6, hinp5, hinp4, hinp3]; exact hc
        rw [hc8] at hs; cases Option.some.inj hs
        refine ⟨?_, ?_, ?_, ?_⟩
        · obtain ⟨hKl, h1, h2, h3, h4⟩ := hSorryNotKnown "propext" (by decide)
          exact hLitDisplayNe (by decide) hKl h1 h2 h3 h4 hkd
        · obtain ⟨hKl, h1, h2, h3, h4⟩ := hSorryNotKnown "Classical.choice" (by decide)
          exact hLitDisplayNe (by decide) hKl h1 h2 h3 h4 hkd
        · obtain ⟨hKl, h1, h2, h3, h4⟩ := hSorryNotKnown "Quot.sound" (by decide)
          exact hLitDisplayNe (by decide) hKl h1 h2 h3 h4 hkd
        · obtain ⟨hKl, h1, h2, h3, h4⟩ := hSorryNotKnown "Lean.trustCompiler" (by decide)
          exact hLitDisplayNe (by decide) hKl h1 h2 h3 h4 hkd)
      (fun m _ => ⟨fun h => (hNoAuth inp₈ m (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) h).elim,
        fun h => (hNoAuth inp₁₀ m (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) h).elim⟩)
      (fun m hc => by
        obtain ⟨tS, bS, kB, h1, h2, h3⟩ := hSorryCells8
        exact (pi_sort_bound_no_const _ eSorryTy tS bS u0 kB h1 h2 h3 m hc).elim)
  -- Extract `RustRawStateInv` at `S10` from `rustRawTrace_to_rawOpTrace tr10`!
  let res10 := rustRawTrace_to_rawOpTrace hPool hCatch hArcGetMut hMapErrOk hInv0 tr10
  obtain ⟨rows10, hInv10⟩ := res10.2
  have hEmpty10 : inp₁₀.context.known = emptyKnown := hKn10_8.trans hEmpty8
  have hNoKnown10 : ∀ K ∈ knownTexts, ∀ n, nameGet inp₁₀.env (toStr K) ≠ Result.ok (some n) := by
    intro K hK n hng; unfold nameGet at hng; rw [hNM10_8] at hng; exact hNoKnown8 K hK n hng
  -- Step 11–12: `declare (def myDef : Sort 1 := Sort 0)` + `flush`:
  obtain ⟨_, _, _, _, hDisjD⟩ := declare_ok_dispatch hMapErr1 hInv10.2.2.2.1 hdeclD
  have hArmD := match hDisjD with
    | .inl ⟨hIdT, _⟩ => by rw [hFreshD] at hIdT; cases core.result.Result.Ok.inj (Result.ok_injective hIdT)
    | .inr ⟨_, hA⟩ => hA
  obtain ⟨hKn12_10, _, hcn12_10, _, hFreshDef10⟩ :=
    declare_flush_known_empty hPool hArcGetMut hMapErrOk hInv10 hEmpty10 hNoKnown10 hArmD.2
      (.inr (.inl ⟨eProp, hints, rfl, rfl⟩)) hflushD
  have hNeOcc : occDef ≠ occSorry := by decide
  have hOccFresh10 : ∀ m, resOcc10 m ≠ some occDef := by
    intro m hm
    by_cases hms : m = nmSorry
    · subst hms; simp only [resOcc10, Function.update, ↓reduceDIte] at hm
      exact hNeOcc (Option.some.inj hm).symm
    · simp only [resOcc10, Function.update, hms, ↓reduceDIte] at hm; cases hm
  have hType0Cell10 : arenaCell inp₁₀.t.scope.nodes eType0.val = some (.«Sort» u1) := by
    rw [hcn10_8]; exact hType0Cell8
  have hPropCell10 : arenaCell inp₁₀.t.scope.nodes eProp.val = some (.«Sort» u0) := by
    rw [hcn10_8]; exact hPropCell8
  let resOcc12 : U32 → Option Occurrence := Function.update resOcc10 nmDef (some occDef)
  let S12 : RustRawState := ⟨inp₁₂, emptyGen, resOcc12, fun _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ => False⟩
  let tr12 : RustRawTrace (RustRawState.ofNew inp₀) S12 :=
    .snocDefFlush tr10 hFreshD hdeclD hflushD occDef rfl hKn12_10 rfl hOccFresh10
      ⟨rfl, rfl, rfl⟩ ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
      (fun m _ => ⟨fun h => (hNoAuth inp₁₀ m (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) h).elim,
        fun h => (hNoAuth inp₁₂ m (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))) h).elim⟩)
      (fun m hc => (leaf_no_const S10.toRawState.W eType0 (.inl ⟨u1, hType0Cell10⟩)).1 m hc |>.elim)
      (fun m hc => (leaf_no_const S10.toRawState.W eProp (.inl ⟨u0, hPropCell10⟩)).1 m hc |>.elim)
      nofun
      (fun hauth => (hNoAuth inp₁₂ nmDef (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))) hauth).elim)
  -- Prove `nmDef ≠ nmSorry` directly from `hFreshDef10` + `S10.W.decl nmSorry = some _` (from `tr10`):
  obtain ⟨hDeclSorry10, hMono10⟩ :
      S10.toRawState.W.decl nmSorry = some ⟨[], eSorryTy, .Axiom, false, false⟩ ∧
      RawStepMono (mkB inp₈).toRawState S10.toRawState (· = nmSorry) :=
    rawOpTrace_last_decl_mono res10.1
  have hNeqDS : nmDef ≠ nmSorry := by
    intro hEq; subst hEq
    have hNone : S10.toRawState.W.decl nmDef = none := by
      dsimp [RustRawState.toRawState]; rw [staticWorld_decl_of_rows hInv10.2.2.2.2.2.2.2.2.2.2.2.2.1, hFreshDef10]; rfl
    rw [hNone] at hDeclSorry10; cases hDeclSorry10
  -- Prove `PreErasureClosed` on `rawTr12`:
  let res12 := rustRawTrace_to_rawOpTrace hPool hCatch hArcGetMut hMapErrOk hInv0 tr12
  have hE0' : EnvOK inp₀.t inp₀.env inp₀.context (fun _ => none) := hE0
  have hE8 : EnvOK inp₈.t inp₈.env inp₈.context (fun _ => none) := by
    have hctx8 : inp₈.context = inp₀.context := by
      rw [hinp8, hinp7, hinp6, hinp5, hinp4, hinp3, hinp2, hinp1]; rfl
    have hE8_0 : EnvOK inp₈.t inp₈.env inp₀.context (fun _ => none) :=
      (input_node_sound (nd := .Pi eProp eB0) (raw := .pi (.sort u0) (.bound 0)) hok7 hlw7 hinst7 hE7
        ⟨.sort u0, .bound 0, rfl, .sort hPropCell7, hDenB07⟩ hndSorryTy).2.2.2.2.2.2.2.2
    rw [hctx8]; exact hE8_0
  have hSt0 : StatePreErasureClosed (RustRawState.ofNew inp₀).toRawState Keep := fun n d hd _ => by
    dsimp [RustRawState.toRawState, RustRawState.ofNew] at hd
    rw [staticWorld_decl_none_of_empty (kn := inp₀.context.known) hE0'] at hd; cases hd
  have hSt8 : StatePreErasureClosed (mkB inp₈).toRawState Keep := fun n d hd _ => by
    dsimp [RustRawState.toRawState, mkB] at hd
    rw [staticWorld_decl_none_of_empty (kn := inp₈.context.known) hE8] at hd; cases hd
  have hDecl10 : ∀ n, S10.toRawState.W.decl n = if n = nmSorry then some ⟨[], eSorryTy, .Axiom, false, false⟩ else none := by
    intro n
    by_cases hns : n = nmSorry
    · subst hns; simp [hDeclSorry10]
    · simp only [hns, ↓reduceIte]
      cases hdn : S10.toRawState.W.decl n with
      | none => rfl
      | some d =>
        rcases hMono10.2.1 n d hdn with hpre | hEq
        · dsimp [RustRawState.toRawState, mkB] at hpre
          rw [staticWorld_decl_none_of_empty (kn := inp₈.context.known) hE8] at hpre; cases hpre
        · exact (hns hEq).elim
  obtain ⟨hDeclDef12, hMono12⟩ :
      S12.toRawState.W.decl nmDef = some dDef ∧
      RawStepMono S10.toRawState S12.toRawState (· = nmDef) :=
    rawOpTrace_last_decl_mono res12.1
  have hDecl12 : ∀ n, S12.toRawState.W.decl n =
      if n = nmDef then some dDef else if n = nmSorry then some ⟨[], eSorryTy, .Axiom, false, false⟩ else none := by
    intro n
    by_cases hnd : n = nmDef
    · subst hnd; simp [hDeclDef12]
    · simp only [hnd, ↓reduceIte]
      cases hdn : S12.toRawState.W.decl n with
      | none =>
        by_cases hns : n = nmSorry
        · subst n
          have h1 := hMono12.1 nmSorry _ hDeclSorry10; rw [hdn] at h1; cases h1
        · simp [hns]
      | some d =>
        rcases hMono12.2.1 n d hdn with hpre | hEq
        · rw [hDecl10] at hpre; exact hpre.symm
        · exact (hnd hEq).elim
  have hSt10 : StatePreErasureClosed S10.toRawState Keep := fun n d hd hndrop => by
    rw [hDecl10] at hd
    by_cases hns : n = nmSorry
    · subst n
      simp [dropOfKeep, KeepName, RustRawState.toRawState, S10, resOcc10, Function.update, Keep, occSorry, occDef] at hndrop
    · simp only [hns, ↓reduceIte] at hd; cases hd
  have hSt12 : StatePreErasureClosed S12.toRawState Keep := fun n d hd hndrop => by
    rw [hDecl12] at hd
    by_cases hnd : n = nmDef
    · subst n; simp only [↓reduceIte] at hd; cases Option.some.inj hd
      have hTyL := leaf_no_const S12.toRawState.W eType0
        (.inl ⟨u1, by unfold RustRawState.toRawState staticWorld; dsimp only [S12]; rw [hcn12_10]; exact hType0Cell10⟩)
      have hValL := leaf_no_const S12.toRawState.W eProp
        (.inl ⟨u0, by unfold RustRawState.toRawState staticWorld; dsimp only [S12]; rw [hcn12_10]; exact hPropCell10⟩)
      refine ⟨fun m hedge => ?_, fun m hct => (hTyL.1 m hct).elim,
        fun k hcf => (hTyL.2.1 k hcf).elim, fun hcs => (hTyL.2.2 hcs).elim,
        fun v hi hk => ?_, fun _ _ _ _ _ _ _ hk => ?_⟩
      · cases hedge with
        | ty hd' hct =>
          rw [hDecl12] at hd'; simp only [↓reduceIte] at hd'; cases Option.some.inj hd'
          exact (hTyL.1 m hct).elim
        | defVal hd' _ hk hct =>
          rw [hDecl12] at hd'; simp only [↓reduceIte] at hd'; cases Option.some.inj hd'
          cases hk; exact (hValL.1 m hct).elim
        | recRuleCtor hd' hk _ | recRuleRhs hd' hk _ _ | ctorInduct hd' hk
        | recInduct hd' hk | indCtor hd' hk _ | indAll hd' hk _ =>
          rw [hDecl12] at hd'; simp only [↓reduceIte] at hd'; cases Option.some.inj hd'; cases hk
      · cases hk
        exact ⟨fun m hct => (hValL.1 m hct).elim, fun k hcf => (hValL.2.1 k hcf).elim,
          fun hcs => (hValL.2.2 hcs).elim⟩
      · cases hk
    · simp only [hnd, ↓reduceIte] at hd
      by_cases hns : n = nmSorry
      · subst n
        simp [dropOfKeep, KeepName, RustRawState.toRawState, S12, resOcc12, resOcc10,
          Function.update, hnd, Keep, occSorry, occDef] at hndrop
      · simp only [hns, ↓reduceIte] at hd; cases hd
  have hClosed : PreErasureClosed res12.1 Keep := by
    refine ⟨⟨hSt0, hSt8, fun hk => by simp [Keep, occSorry, occDef] at hk⟩, hSt10, hSt12, fun _ => ?_⟩
    refine ⟨sort_clean _ _ eType0 u1 hType0Cell10, sort_clean _ _ eProp u0 hPropCell10, ?_, ?_⟩
    · intro _; dsimp [KnownClean, maskWorld, RustRawState.toRawState, staticWorld, S12]; rw [hKn12_10, hEmpty10]; simp [emptyKnown]
    · exact .inl (by dsimp [KnownClean, maskWorld, RustRawState.toRawState, staticWorld, S10]; rw [hEmpty10]; simp [emptyKnown])
  let R := footprint_structural_restriction res12.1 Keep (input_new_restrictedSeed hnew Keep) hClosed
  have hDropSorry : Keep occSorry = false := by decide
  have hKeepDef : Keep occDef = true := by decide
  have hResSorryFull : R.B.resolve nmSorry = some occSorry :=
    (R.hResOcc nmSorry occSorry).mpr
      ⟨by dsimp [RustRawState.toRawState, S12, resOcc12, resOcc10, Function.update]; simp [hNeqDS.symm],
       ⟨[], eSorryTy, .Axiom, false, false⟩, by rw [hDecl12]; simp [hNeqDS.symm], ⟨rfl, rfl⟩⟩
  have hResSorry' : R.B'.resolve nmSorry = none := by
    cases h : R.B'.resolve nmSorry with
    | none => rfl
    | some o =>
      have ⟨hFull, hKo⟩ := (R.hResKeep nmSorry o).mp h
      rw [hResSorryFull] at hFull; cases Option.some.inj hFull
      rw [hDropSorry] at hKo; cases hKo
  have hResDefFull : R.B.resolve nmDef = some occDef :=
    (R.hResOcc nmDef occDef).mpr
      ⟨by dsimp [RustRawState.toRawState, S12, resOcc12, Function.update]; simp,
       dDef, hDeclDef12, ⟨rfl, rfl⟩⟩
  have hResDef' : R.B'.resolve nmDef = some occDef :=
    (R.hResKeep nmDef occDef).mpr ⟨hResDefFull, hKeepDef⟩
  have hPreBodyDef : TraceHasPreBody res12.1 nmDef dDef eProp := Or.inl ⟨rfl, rfl, rfl⟩
  obtain ⟨hndDef, uDef, T', v', hDenTy', hDenVal', hTyTyped', hValTyped', _, _, _, hCoordOr, hPreAt⟩ :=
    R.hPreBody nmDef dDef eProp hPreBodyDef occDef hResDefFull hKeepDef
  -- `dDef.kind = .Definition eProp hints` directly selects the `.const .def` branch of `R.hPreBody`:
  have hDefCoord : ∃ η' : Head R.ζ' (.const .«def» 0),
      R.B'.coord occDef = some (.const .«def» 0 η') ∧ R.E'.get η' = .«def» T' v' := by
    rcases hCoordOr with ⟨hkOp, _⟩ | ⟨_, ηDef, hcoDef, hgetDef⟩
    · cases hkOp
    · exact ⟨ηDef, hcoDef, hgetDef⟩
  obtain ⟨η', hcoDef', hgetDef'⟩ := hDefCoord
  have hSupp' : PreModeledOn R.pre' :=
    preModeledOn_of_entriesCovered R fun {sig} η'' n occ rc' hres hk hco hidx {ζ₁} {E₁} e q _ => by
      have hro := ((R.hResOcc n occ).mp ((R.hResKeep n occ).mp hres).1).1
      dsimp [RustRawState.toRawState, S12, resOcc12, resOcc10, Function.update] at hro
      by_cases hnd : n = nmDef
      · subst hnd; simp only [↓reduceDIte] at hro; cases Option.some.inj hro
        rw [hcoDef'] at hco; cases hco
        have hsig : sig = .const .«def» 0 := (head_sig_eq_of_position hidx).symm
        subst hsig; cases e; trivial
      · simp only [hnd, ↓reduceDIte] at hro
        by_cases hns : n = nmSorry
        · subst hns; simp only [↓reduceDIte] at hro; cases Option.some.inj hro
          rw [hDropSorry] at hk; cases hk
        · simp only [hns, ↓reduceDIte] at hro; cases hro
  obtain ⟨⟨m', hCon', hNoFalseTy'⟩, _, _⟩ :=
    rust_input_footprint_sound_and_consistent hPool hCatch hArcGetMut hMapErrOk hnew tr12 Keep hClosed hSupp'
  exact ⟨S12, tr12, hClosed, rfl, hDropSorry, hResSorryFull, hResSorry', hResDef',
    ⟨η', uDef, T', v', hcoDef', hgetDef', hDenTy', hDenVal', hTyTyped', hValTyped', hPreAt⟩,
    ⟨m', hCon', hNoFalseTy'⟩⟩

end RustSorryAxDefWitness

#print axioms check_declaration_derives_cert
#print axioms flush_derives_certs
#print axioms declDerivesCert_strengthen
#print axioms input_new_seed
#print axioms input_new_restrictedSeed
#print axioms input_new_rustRawStateInv
#print axioms rustRawTrace_to_rawOpTrace
#print axioms rust_input_footprint_sound_and_consistent
#print axioms RustSorryAxDefWitness.rust_sorryAx_def_footprint_witness

end Layered.Check
