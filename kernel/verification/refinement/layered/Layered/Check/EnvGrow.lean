import Layered.Check.WorldPrefix
import Layered.Nbe.Physical.InitEngine

/-!
# An Environment That Gains Rows

Installing declarations adds rows to the environment and keeps its names. The world of an engine over
the grown environment extends the world of an engine over the earlier one, when the term arenas
extend, the known constants agree and native arithmetic authorization persists. A store's invariant
reads the environment only through its interned constant heads, which keep their classes, so it
carries over to the grown environment.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem view_name_names {vw1 vw2 : nbe.View} (h : vw1.env.names = vw2.env.names) :
    nbe.View.name vw1 = nbe.View.name vw2 := by
  funext n
  unfold nbe.View.name env.Environment.impl.names
  rw [h]

/-- The world of an engine over an environment with more rows and the same names extends the world
of an engine over the earlier environment. -/
theorem engineWorld_extends_rows {M F : nbe.Engine} {rows rows' : U32 → Option env.Decl}
    (hxN : TermArenasExtend M.t.scope F.t.scope) (hxL : ArenaExtends M.t.u.levels F.t.u.levels)
    (hE : EnvRows M.env rows) (hE' : EnvRows F.env rows') (hsub : ∀ n d, rows n = some d → rows' n = some d)
    (hnames : F.env.names = M.env.names) (hkn : F.known = M.known) (hauth : NativeAuthorizedPersists M F) :
    WorldExtends (engineWorld M) (engineWorld F) := by
  refine
    { node := fun _ _ h => hxN.cells _ _ h
      srcLevel := fun _ _ h => hxL _ _ h
      level := fun _ _ h => engineWorld_level.mpr (LvlEval.mono hxL (engineWorld_level.mp h))
      decl := fun n d h => ?_
      known := hkn
      natOp := fun n op h => ?_
      authorized := fun n h => ?_ }
  · rw [engineWorld_decl_rows hE] at h
    rw [engineWorld_decl_rows hE']
    obtain ⟨d0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [hsub n d0 h0]
    rfl
  · have hname : nbe.View.name (engineView F) = nbe.View.name (engineView M) := view_name_names hnames
    have hop : (engineWorld F).natOp = (engineWorld M).natOp := by
      funext n; simp only [engineWorld]; rw [hname]
    rw [hop]; exact h
  · have hname : nbe.View.name (engineView F) = nbe.View.name (engineView M) := view_name_names hnames
    simp only [engineWorld, hname] at h ⊢
    exact ⟨h.1, hauth n h.2⟩

/-- A store's invariant over an environment that gains rows: only the interned constant heads read the
environment. -/
theorem StoreInv.env_grow {W : World} {G : Ghost} {s : nbe.Store} {ev ev' : env.Environment}
    {t t' : term.Terms} {ctx ctx' : synthetic.Context} {rows rows' : U32 → Option env.Decl}
    (h : StoreInv W G s ev) (hE : EnvOK t ev ctx rows) (hE' : EnvOK t' ev' ctx' rows')
    (hsub : ∀ n d, rows n = some d → rows' n = some d) : StoreInv W G s ev' :=
  h.transport h.clearable (fun _ _ h => h) rfl rfl (fun _ _ h => h) h.cache.scopes h.scopesValid h.scopesBound
    h.lastScopeValid (hnat := h.native) (hheadsEnv := fun hh => HeadsTableOK.env_grow hh hE hE' hsub)

/-! ### Environments with the same declarations -/

theorem unknown_constant_congr {ev ev' : env.Environment} (hn : ev'.names = ev.names) (n : U32) :
    env.Environment.unknown_constant ev' n = env.Environment.unknown_constant ev n := by
  simp only [env.Environment.unknown_constant, hn]

theorem get_closure_congr {ev ev' : env.Environment} (hn : ev'.names = ev.names) (n : U32) :
    env.Environment.get.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once (ev', n) () =
      env.Environment.get.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once (ev, n) () :=
  unknown_constant_congr hn n

/-- The cached-row read depends only on the checking cache and the declarations. -/
theorem get_opt_congr {ev ev' : env.Environment} (hc : ev'.checking_cache = ev.checking_cache)
    (hd : ev'.decls = ev.decls) (n : U32) : ev'.get_opt n = ev.get_opt n := by
  simp only [env.Environment.get_opt, env.Environment.impl.checking_cache, hc, hd]

theorem env_get_congr {ev ev' : env.Environment} (hc : ev'.checking_cache = ev.checking_cache)
    (hd : ev'.decls = ev.decls) (hn : ev'.names = ev.names) (n : U32) :
    env.Environment.get ev' n = env.Environment.get ev n := by
  simp only [env.Environment.get, core.option.Option.ok_or_else,
    get_opt_congr hc hd, get_closure_congr hn]

theorem view_decl_congr {vw vw' : nbe.View} (hc : vw'.env.checking_cache = vw.env.checking_cache)
    (hd : vw'.env.decls = vw.env.decls) (n : U32) :
    nbe.View.decl vw' n = nbe.View.decl vw n := by
  unfold nbe.View.decl
  rw [get_opt_congr hc hd]

theorem view_class_congr {vw vw' : nbe.View}
    (hd : vw'.env.decls = vw.env.decls) (hm : vw'.decl_meta = vw.decl_meta) (n : U32) :
    nbe.View.class vw' n = nbe.View.class vw n := by
  simp only [nbe.View.class, env.Environment.impl.decls, hd, hm]

theorem contains_decl_congr {ev ev' : env.Environment} (hc : ev'.checking_cache = ev.checking_cache)
    (hd : ev'.decls = ev.decls) (n : U32) : ev'.contains_decl n = ev.contains_decl n := by
  simp only [env.Environment.contains_decl, env.Environment.impl.checking_cache, hc, hd]

/-- A store's invariant reads the environment only through its checking cache and declarations. -/
theorem StoreInv.env_congr {W : World} {G : Ghost} {s : nbe.Store} {ev ev' : env.Environment}
    (h : StoreInv W G s ev) (hc : ev'.checking_cache = ev.checking_cache) (hd : ev'.decls = ev.decls) :
    StoreInv W G s ev' :=
  h.transport h.clearable (fun _ _ h => h) rfl rfl (fun _ _ h => h) h.cache.scopes h.scopesValid h.scopesBound
    h.lastScopeValid (hnat := h.native) (hheadsEnv := fun hh k v n ls hpack hhas => by
      obtain ⟨c, hslot, hcls, hcont⟩ := hh k v n ls hpack hhas
      refine ⟨c, hslot, fun vw hvw hdm => ?_, by rw [contains_decl_congr hc hd]; exact hcont⟩
      rw [view_class_congr (vw := { vw with env := ev }) (vw' := vw) (by rw [hvw]; exact hd) rfl]
      exact hcls _ rfl hdm)

theorem resolve_name_map {ev ev' : env.Environment} (hm : ev'.name_map = ev.name_map) (ctx : synthetic.Context)
    (text : Str) : synthetic.resolve ev' ctx text = synthetic.resolve ev ctx text := by
  unfold synthetic.resolve
  simp only [env.Environment.impl.name_map, hm]

/-- The environment invariant reads the environment only through its declarations, its checking cache,
its names and its name map. -/
theorem EnvOK.env_congr {t : term.Terms} {ev ev' : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (h : EnvOK t ev ctx rows) (hd : ev'.decls = ev.decls)
    (hc : ev'.checking_cache = ev.checking_cache) (hn : ev'.names = ev.names) (hm : ev'.name_map = ev.name_map) :
    EnvOK t ev' ctx rows where
  table :=
    { map := fun n => by rw [hd]; exact h.table.map n
      names := h.table.names
      dense := fun c ds e => h.table.dense c ds (by rw [← hc]; exact e)
      metaAbsent := fun c ms e => h.table.metaAbsent c ms (by rw [← hc]; exact e)
      metaClass := fun c ms e => h.table.metaClass c ms (by rw [← hc]; exact e)
      metaNonrec := fun c ms e => h.table.metaNonrec c ms (by rw [← hc]; exact e)
      metaPresent := fun c ms e => h.table.metaPresent c ms (by rw [← hc]; exact e) }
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
  declsFlat := by rw [hd]; exact h.declsFlat
  nameMapFlat := by rw [hm]; exact h.nameMapFlat
  quotKind := h.quotKind

end Layered.Check
