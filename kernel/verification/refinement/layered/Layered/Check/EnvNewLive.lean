import Layered.Check.EnvTransaction
import Layered.Check.EnvOKSteps
import Layered.Check.EnvInsert
import Layered.Check.NameTables

/-!
# The environment of `Environment::new`

A fresh environment has an empty declaration map and unmapped name, intern and declaration maps, and it satisfies
the live `EnvOK` with no rows.
-/

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `storage::Map::default` has no flat part and no local entries. -/
theorem initMapEmpty {K V : Type} {m : storage.Map K V}
    (h : storage.Map.Insts.CoreDefaultDefault.default K V = .ok m) :
    m.flat = none ∧ m.«local».contents.entries = [] := by
  unfold storage.Map.Insts.CoreDefaultDefault.default at h
  obtain ⟨_, hhm, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, _, hhm⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hhm
  cases Result.ok_injective hhm
  exact ⟨rfl, rfl⟩

theorem initDeclMap {m : storage.Map U32 (alloc.sync.Arc env.Decl)}
    (h : storage.Map.Insts.CoreDefaultDefault.default U32 (alloc.sync.Arc env.Decl) = .ok m)
    (n : U32) : lookupDeclInMap m n = .ok none := by
  unfold storage.Map.Insts.CoreDefaultDefault.default at h
  obtain ⟨hm, hhm, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, -, hhm⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hhm
  cases Result.ok_injective hhm
  unfold lookupDeclInMap storage.Map.get
  rw [hashmap_get _ _ _ (f := id) (fun _ => rfl) _ lawfulEq_u32]
  simp [KernelModel.FiniteMap.empty, core.option.Option.is_none]

/-- A fresh environment's declaration map is empty and has no flat table, and neither do its name and intern
maps. -/
theorem initEnvMaps {ev : env.Environment} (h : env.Environment.new = .ok ev) :
    (∀ n, lookupDeclInMap ev.decls n = .ok none) ∧ ev.name_map.flat = none ∧
    ev.name_intern.flat = none ∧ ev.decls.flat = none ∧ ev.decls.«local».contents.entries = [] := by
  unfold env.Environment.new at h
  obtain ⟨ev0, newRun, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, bind_ok] at h
  obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, intern, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨_, back⟩, mapMut, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, names, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases (Result.ok_injective h).symm
  unfold env.Environment.name_map_mut alloc.sync.Arc.make_mut at mapMut
  obtain ⟨⟨_, _⟩, _, mapMut⟩ := Leap.Refinement.Fixpoint.bind_eq_ok mapMut
  simp only [bind_ok] at mapMut
  rcases Prod.mk.inj (Result.ok_injective mapMut) with ⟨rfl, rfl⟩
  unfold env.Environment.Insts.CoreDefaultDefault.default at newRun
  obtain ⟨decls, declsRun, newRun⟩ := Leap.Refinement.Fixpoint.bind_eq_ok newRun
  obtain ⟨_, _, newRun⟩ := Leap.Refinement.Fixpoint.bind_eq_ok newRun
  obtain ⟨nameMap, mapRun, newRun⟩ := Leap.Refinement.Fixpoint.bind_eq_ok newRun
  obtain ⟨_, _, newRun⟩ := Leap.Refinement.Fixpoint.bind_eq_ok newRun
  obtain ⟨_, internRun, newRun⟩ := Leap.Refinement.Fixpoint.bind_eq_ok newRun
  iterate 5 obtain ⟨_, _, newRun⟩ := Leap.Refinement.Fixpoint.bind_eq_ok newRun
  cases (Result.ok_injective newRun).symm
  unfold alloc.sync.Arc.default at declsRun mapRun
  exact ⟨initDeclMap declsRun, (map_insert_flat names).trans (initMapEmpty mapRun).1,
    (map_insert_flat intern).trans (initMapEmpty internRun).1, (initMapEmpty declsRun).1, (initMapEmpty declsRun).2⟩

/-- A fresh environment with valid name tables satisfies the live `EnvOK` with no rows. -/
theorem initLiveEnv {t : term.Terms} {ev : env.Environment}
    (h : env.Environment.new = .ok ev) (tables : NameTablesOK ev) :
    EnvOK t ev synthetic.Context.LIVE (fun _ => none) := by
  have hmaps := initEnvMaps h
  have emptyRows : EnvRows ev (fun _ => none) := by
    constructor
    · exact hmaps.1
    all_goals simp [env_new_cache h]
  refine ⟨emptyRows, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, tables.1,
    fun _ hf => by simp [alloc.sync.Arc.deref, hmaps.2.2.2.1] at hf,
    fun _ hf => by simp [alloc.sync.Arc.deref, hmaps.2.1] at hf, ?_⟩
  all_goals
    first
    | simp
    | (intro text n _ hr
       rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE])] at hr
       obtain ⟨o, ho, hr⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hr
       cases Result.ok_injective hr
       exact tables.2.2.2.2.2.1 text n ho)

end Layered.Check
