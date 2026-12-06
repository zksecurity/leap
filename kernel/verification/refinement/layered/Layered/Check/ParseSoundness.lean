import Layered.Builtins.Validate
import Layered.Check.CheckSoundness
import Layered.Check.InductiveBridge
import Layered.Check.GenerateInner
import Layered.Nbe.Sound.NatOpEquations
import LeapRefinement.EndStatement.Statement
import Metalean.SetSemantics.Consistency.RelativeSoundness

/-!
# `parse.rs` Checking, Batch Settlement, Declaration-Stream & Consistency Soundness

Provides four components for the top-level soundness proof chain:

1. **Initial World & Seed `PUnit` Model (§1, wired to `parse.Input.new`):**
   - `initLogicalWorld`, `initWorld_worldAgreesC`, `emptyWorld_worldAgreesC`, and
     `input_new_worldAgreesC` proving `WorldAgreesC` for every freshly constructed
     `parse.Input.new` (accounting for `Universes::default()`'s slot-`0` `Univ::Zero`).
   - `punitModel : Env.Model.{0} punitEnv` and `punit_model_sound` (`punitEnv.Con` and
     uninhabitability of `Expr.falseTy`).
2. **Extracted `parse.rs` Checking, Worker Coverage, Settlement & Recheck (§2, wired to Rust):**
   - `check_validated_ok`, `check_job_ok`, `check_one_ok`, and store-invariant-threaded
     Metalean soundness `check_validated_metalean_sound`, `check_job_metalean_sound` (covering
     both same-generation store retention and cross-generation reset via `store_for_context_inv`),
     and `check_one_metalean_sound` (covering `Store::clear` / `Store::release_values` budget
     rewinds).
   - Worker-side coverage proofs `cover_spec`, `check_positions_{loop_,}ok`,
     `worker_loop_{loop_,}ok`, `worker_run_ok`, and `worker_entry_ok` (parameterized by
     `catchWorkerLaw`), connecting every reported `covered` interval to `parse.check_one = .Ok ()`.
   - Batch-settlement proofs `keep_earliest_spec`, `settle_worker_outcome_ok`,
     `covered_indices_{inner_,outer_,}spec`, `all_true`, `settle_batch_loop_ok`,
     `settle_batch_ok`, `settle_batch_none_ok`, `finish_ok` (with `inp'` state framing),
     `finish_workers_all_jobs_checked`, and cold `recheck_run_{loop_,}ok`.
3. **Single-Step `WorldAgreesC` Preservation Combinators (§3):**
   - `const_decl_step_{axiom,opaque,def}_sound`, `quot_decl_step_{type,member}_sound`, and
     `inductive_block_step_sound` wrapping `worldAgrees_extend_step` + `rowReadsAsC_new_*` /
     `ctorCoordKind_lift_step` / `reservedBuiltins_lift_step` / `nativeSound_lift_step`.
4. **Multi-Step Declaration-Stream Combinators & End-Statement Consistency (§4):**
   - `DeclStreamStep` (carrying `preEq` and `StepOK Entry.SetSupported`), `DeclStream`,
     `declStream_worldAgreesC`, `declStream_classical_model_exists`, `declStream_consistent`,
     and `kernel_consistent : Leap.EndStatement.KernelConsistentStmt` (the Metalean model-soundness
     corollary of `FamilyOK D`; constructing `FamilyOK D` from a full `RustPrefix` is separate).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable denoteCoord ExprDenotes fixedSpellings
   litC litN)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-! ### 1. Initial Empty World & Seed `PUnit` Model -/

/-- The all-`none` `nbe.Known` table for an empty environment with no declared builtins. -/
def emptyKnown : nbe.Known :=
  { nat := none, nat_zero := none, nat_succ := none, string := none, string_of_list := none,
    char_ := none, char_of_nat := none, list := none, list_nil := none, list_cons := none,
    bool_true := none, bool_false := none, eager_reduce := none, and := none }

/-- The empty generation-context resolver (no fixed-spelling constants resolved yet). -/
def emptyGen : GenContextC where
  resolve _ := none
  domainOnly _ _ := rfl
  injective _ _ _ h := by cases h

/-- The empty binding table over the initial `PUnit` seed environment. -/
def emptyBinding : BindingTable Metalean.Checker.Value.punitEnv Env.Prefix.refl where
  resolve _ := none
  coord _ := none
  indDecor _ := none
  coordInj _ _ _ h := by cases h
  seedPriv _ _ h := by cases h
  support _ := none

/-- Initial logical world over `Metalean.Checker.Value.punitEnv` with empty declaration/node
tables, empty binding table, and an arbitrary initial source-level arena `srcLevels`. -/
def initLogicalWorld (srcLevels : Nat → Option level_ast.Univ) : LogicalWorld where
  ζ := Metalean.Checker.Value.punitSigs
  E := Metalean.Checker.Value.punitEnv
  hE := Metalean.Checker.Value.punitEnv_wf
  pre := Env.Prefix.refl
  B := emptyBinding
  nodes _ := none
  srcLevels := srcLevels
  ps := []
  hnodup := .nil
  unsafe_ := false
  partial_ := false

/-- The all-`none` initial logical world (no pre-seeded source levels). -/
abbrev emptyLogicalWorld : LogicalWorld := initLogicalWorld (fun _ => none)

/-- The initial source-level arena created by `parse.Input.new` (`Universes::default()` seeds
index `0` with `Univ::Zero`). -/
abbrev inputNewSrcLevels : Nat → Option level_ast.Univ :=
  fun k => if k = 0 then some .Zero else none

/-- Reusable abbreviation for the `Prop`-projection motive obligation carried by `WorldAgreesC`. -/
def PropProjMotiveOK (L : LogicalWorld) : Prop :=
  ∀ {ι : IndSig} (η : Head L.ζ (.inductive ι)) (sSort : Fin ι.nsorts)
    (c : Fin (ι.nctors sSort)) (hi : IsEmpty (Fin (ι.nindices sSort)))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (fieldIdx : Fin (ι.ctors sSort c).nfields ⊕ Fin (ι.ctors sSort c).nrecFields),
    (L.E.get η).block.level = .zero →
    (∀ c' : Fin (ι.nctors sSort), c' = c) →
    match fieldIdx with
    | .inl f =>
      (∀ (j : Fin (ι.ctors sSort c).nfields) (_ : j.val < f.val),
        (((L.E.get η).block.ctors sSort c).ordinary f).type.mentions ⟨ι.nparams + j.val, by omega⟩ = true →
        Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi ls
          ((((L.E.get η).block.ctors sSort c).ordinary j).level{ls}) (.inl j)) →
      L.E[(L.E.get η).block.params{ls}.snoc (.ind η sSort ls Subst.id hi.elim)] ⊢
        Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs) sSort c hi ls Subst.id (.inl f) :
        .sort ((((L.E.get η).block.ctors sSort c).ordinary f).level{ls})
    | .inr r =>
      (∀ (j : Fin (ι.ctors sSort c).nfields),
        (Metalean.Checker.Value.recFieldBaseType L.E η sSort c r).mentions ⟨ι.nparams + j.val, by omega⟩ = true →
        Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi ls
          ((((L.E.get η).block.ctors sSort c).ordinary j).level{ls}) (.inl j)) →
      ∃ u_r : Level ℓ,
        L.E[(L.E.get η).block.params{ls}.snoc (.ind η sSort ls Subst.id hi.elim)] ⊢
          Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs) sSort c hi ls Subst.id (.inr r) :
          .sort u_r

/-- `PUnit` has universe level `Level.param 0 ≠ .zero`, so `PropProjMotiveOK (initLogicalWorld srcLevels)`
holds vacuously for every initial source-level arena `srcLevels`. -/
theorem propProjMotiveOK_init (srcLevels : Nat → Option level_ast.Univ) :
    PropProjMotiveOK (initLogicalWorld srcLevels) := by
  intro ι η sSort c hi ℓ ls fieldIdx hlv0 _
  cases η with
  | here =>
    exfalso
    have h1 : (Level.param (⟨0, by decide⟩ : Param 1)).eval (fun _ => 1) =
        (Level.zero : Level 1).eval (fun _ => 1) := by
      have hblk : (Metalean.Checker.Value.punitEnv.get Head.here).block.level =
          Level.param ⟨0, by decide⟩ := rfl
      change (Metalean.Checker.Value.punitEnv.get Head.here).block.level = Level.zero at hlv0
      rw [← hblk, hlv0]
    simp at h1
  | there η' => cases η'

/-- `PUnit` has universe level `Level.param 0 ≠ .zero`, so `PropProjMotiveOK emptyLogicalWorld`
holds vacuously. -/
theorem propProjMotiveOK_empty : PropProjMotiveOK emptyLogicalWorld :=
  propProjMotiveOK_init _

/-- **Generalized base case of declaration-stream soundness:** any initial physical world with no
declarations, no term nodes, empty known builtins, and source levels matching `srcLevels`
satisfies `WorldAgreesC` with `initLogicalWorld srcLevels` for every footprint predicate `K`. -/
theorem initWorld_worldAgreesC {W : World} {K : U32 → Prop}
    (srcLevels : Nat → Option level_ast.Univ)
    (hDecl : ∀ n, W.decl n = none)
    (hNode : ∀ e, W.node e = none)
    (hSrc : ∀ l u, W.srcLevel l = some u → srcLevels l.val = some u)
    (hLvl : ∀ l u, W.level l = some u → RawUnivEval srcLevels l u)
    (hKnown : W.known = emptyKnown) :
    WorldAgreesC W emptyGen K (initLogicalWorld srcLevels) where
  declSound := fun _ _ _ _ hres => by cases hres
  resolveSafe := fun _ _ hres => by cases hres
  resolvesSafeFoot := fun n _ _ hd _ => by rw [hDecl n] at hd; cases hd
  spellingsAgree := fun _ _ => rfl
  knownMatch := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hKnown, emptyKnown, emptyGen]
  nodesAgree := fun e _ h => by rw [hNode e] at h; cases h
  nodesAgreeInv := fun _ _ h => by cases h
  ctorCoordKind := fun _ _ _ _ _ _ _ _ hres _ => by cases hres
  srcLevelsAgree := hSrc
  levelsAgree := hLvl
  reservedBuiltins :=
    ⟨(fun _ _ h _ _ => by cases h),
     (fun _ _ h _ _ => by cases h),
     (fun _ _ h _ _ => by cases h),
     (fun _ _ h _ _ => by cases h),
     (fun _ h => by simp [litC, initLogicalWorld, emptyBinding] at h)⟩
  nativeSound := fun _ _ _ _ _ _ _ _ _ _ _ hres => by cases hres
  propProjMotiveOK := propProjMotiveOK_init srcLevels

/-- Specialization of `initWorld_worldAgreesC` to an empty source-level arena. -/
theorem emptyWorld_worldAgreesC {W : World} {K : U32 → Prop}
    (hDecl : ∀ n, W.decl n = none)
    (hNode : ∀ e, W.node e = none)
    (hSrc : ∀ l, W.srcLevel l = none)
    (hLvl : ∀ l, W.level l = none)
    (hKnown : W.known = emptyKnown) :
    WorldAgreesC W emptyGen K emptyLogicalWorld :=
  initWorld_worldAgreesC (fun _ => none) hDecl hNode
    (fun l _ h => by rw [hSrc l] at h; cases h)
    (fun l _ h => by rw [hLvl l] at h; cases h)
    hKnown

private theorem arena_default_wf' {α : Type} {a : verified_arena.Arena α}
    (h : verified_arena.Arena.Insts.CoreDefaultDefault.default α = Result.ok a) :
    InMemoryArenaWF a ∧ Leap.EndStatement.arenaLen a = 0 ∧
      ∀ i, Leap.EndStatement.arenaCell a i = none := by
  unfold verified_arena.Arena.Insts.CoreDefaultDefault.default storage.Base.new at h
  simp only [lift, bind_ok] at h
  cases Result.ok_injective h
  have hlen : Leap.EndStatement.arenaLen {
      base := alloc.sync.Arc.new { values := alloc.vec.Vec.new α, len := 0#usize, flat := none }
      tail := alloc.vec.Vec.new α
      «private» := false
      leases := 0#usize } = 0 := by
    simp [Leap.EndStatement.arenaLen, alloc.sync.Arc.new, alloc.vec.Vec.new]
  have hwf : InMemoryArenaWF {
      base := alloc.sync.Arc.new { values := alloc.vec.Vec.new α, len := 0#usize, flat := none }
      tail := alloc.vec.Vec.new α
      «private» := false
      leases := 0#usize } :=
    ⟨rfl, by simp [alloc.sync.Arc.new, alloc.vec.Vec.new], by rw [hlen]; omega⟩
  refine ⟨hwf, hlen, fun i => ?_⟩
  rw [arenaCell_eq_append hwf]
  simp [alloc.sync.Arc.new, alloc.vec.Vec.new]

/-- Exact cell characterization of `term.Universes.default`: slot `0` holds `Univ::Zero` and all
other slots are `none`. -/
private theorem universes_default_cells {u : term.Universes}
    (h : term.Universes.Insts.CoreDefaultDefault.default = Result.ok u) :
    ∀ k : Nat, Leap.EndStatement.arenaCell u.levels k = inputNewSrcLevels k := by
  unfold term.Universes.Insts.CoreDefaultDefault.default at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨m, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, u'⟩, hlv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hwA, hlenA, hcellA⟩ := arena_default_wf' ha
  unfold term.Universes.level at hlv
  obtain ⟨⟨o, a1, m1⟩, hint, hlv⟩ := bind_eq_ok hlv
  obtain ⟨i1, hi1, hlv⟩ := bind_eq_ok hlv
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hlv)
  cases o with
  | none =>
    unfold core.option.Option.expect at hi1
    simp at hi1
  | some idx =>
    unfold verified_level_store.intern at hint
    obtain ⟨length, hlen, hint⟩ := bind_eq_ok hint
    have hlenVal : length.val = 0 := by
      have hsp := arena_len_spec hlen
      dsimp only at hsp; omega
    obtain ⟨b, hb, hint⟩ := bind_eq_ok hint
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hint
      obtain ⟨hno, _, _⟩ := Prod.mk.inj (Result.ok_injective hint)
      cases hno
    | true =>
      simp only [↓reduceIte] at hint
      obtain ⟨o0, _, hint⟩ := bind_eq_ok hint
      obtain ⟨s, hs, hint⟩ := bind_eq_ok hint
      have hsInl : s = .inl () := by
        cases o0 with
        | none => cases Result.ok_injective hs; rfl
        | some j =>
          simp only [lift, bind_ok] at hs
          obtain ⟨o1, ho1, hs⟩ := bind_eq_ok hs
          cases o1 with
          | none => simp only [bind_ok] at hs; cases Result.ok_injective hs; rfl
          | some old =>
            have hcell := arena_try_get ho1 hwA
            rw [hcellA] at hcell; cases hcell
      subst hsInl
      dsimp only at hint
      split at hint
      · obtain ⟨hno, _, _⟩ := Prod.mk.inj (Result.ok_injective hint); cases hno
      · simp only [lift, bind_ok] at hint
        split at hint
        · obtain ⟨hno, _, _⟩ := Prod.mk.inj (Result.ok_injective hint); cases hno
        · obtain ⟨a2, hpush, hint⟩ := bind_eq_ok hint
          obtain ⟨m2, _, hint⟩ := bind_eq_ok hint
          obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Result.ok_injective hint)
          have hbound : Leap.EndStatement.arenaLen a ≤ Usize.max := by rw [hlenA]; omega
          obtain ⟨_, _, hzero, hother⟩ := level_arena_push_spec hwA hbound hpush
          intro k
          by_cases hk : k = 0
          · subst hk
            simp only [inputNewSrcLevels, ↓reduceIte]
            simpa [hlenA] using hzero
          · simp only [inputNewSrcLevels, hk, ↓reduceIte]
            cases hc : Leap.EndStatement.arenaCell a1 k with
            | none => rfl
            | some nd =>
              rcases hother k nd hc with ⟨hk0, _⟩ | hprev
              · rw [hlenA] at hk0; exact absurd hk0 hk
              · rw [hcellA] at hprev; cases hprev

private theorem array_repeat_index_usize {α : Type} {n idx : Usize} {x res : α}
    (h : Array.index_usize (Array.repeat n x) idx = Result.ok res) :
    res = x := by
  have hget : (Array.repeat n x).val[idx.val]? = some res := by
    unfold Array.index_usize at h
    split at h
    · simp at h
    · rename_i v hv
      cases Result.ok_injective h
      exact hv
  have hrep : (Array.repeat n x).val = List.replicate n.val x := by
    simp [Array.repeat]
  rw [hrep, List.getElem?_replicate] at hget
  split at hget
  · exact (Option.some.inj hget).symm
  · cases hget

/-- Every lookup in `synthetic.Context.new`'s initial all-`none` table returns `none`. -/
private theorem synthetic_context_new_call_none {s : Str} {res : Option U32}
    (h : synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call
      (Array.repeat 120#usize (none : Option U32)) s = Result.ok res) :
    res = none := by
  unfold synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    unfold core.option.Option.and_then at h
    exact (Result.ok_injective h).symm
  | some idx =>
    unfold core.option.Option.and_then
      synthetic.Context.new.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32
      synthetic.Context.new.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once at h
    exact array_repeat_index_usize h

/-- **Concrete `parse.Input.new` base-world theorem:** for any freshly constructed `parse.Input`
(whose `Terms::new` / `Universes::default` pre-seeds slot `0` with `Univ::Zero`), the initial
`staticWorld` satisfies `WorldAgreesC` with `initLogicalWorld inputNewSrcLevels` for every
footprint predicate `K`. -/
theorem input_new_worldAgreesC {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input} {kn : nbe.Known} {K : U32 → Prop}
    (hnew : parse.Input.new threads = Result.ok inp)
    (hkn : nbe.Known.new inp.env inp.context = Result.ok kn) :
    WorldAgreesC (staticWorld inp.t inp.env inp.context kn) emptyGen K
      (initLogicalWorld inputNewSrcLevels) := by
  unfold parse.Input.new at hnew
  obtain ⟨t, ht, hnew⟩ := bind_eq_ok hnew
  obtain ⟨e, he, hnew⟩ := bind_eq_ok hnew
  obtain ⟨im, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨im1, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨dg, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨s, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨c, hc, hnew⟩ := bind_eq_ok hnew
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hnew
  obtain ⟨hm, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨hm1, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨mv, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨f, _, hnew⟩ := bind_eq_ok hnew
  cases Result.ok_injective hnew
  -- 1. Term store: `nodes` is empty, `u.levels` has `Univ::Zero` at 0 and `none` elsewhere.
  have hTerms : (∀ x : U32, Leap.EndStatement.arenaCell t.scope.nodes x.val = none) ∧
      (∀ k : Nat, Leap.EndStatement.arenaCell t.u.levels k = inputNewSrcLevels k) := by
    unfold term.Terms.new term.Terms.Insts.CoreDefaultDefault.default at ht
    obtain ⟨st, hst, ht⟩ := bind_eq_ok ht
    obtain ⟨u, hu, ht⟩ := bind_eq_ok ht
    obtain ⟨_, _, ht⟩ := bind_eq_ok ht
    obtain ⟨_, _, ht⟩ := bind_eq_ok ht
    cases Result.ok_injective ht
    refine ⟨?_, universes_default_cells hu⟩
    unfold scope_backend.Storage.Insts.CoreDefaultDefault.default at hst
    obtain ⟨an, han, hst⟩ := bind_eq_ok hst
    obtain ⟨_, _, hst⟩ := bind_eq_ok hst
    obtain ⟨_, _, hst⟩ := bind_eq_ok hst
    obtain ⟨_, _, hst⟩ := bind_eq_ok hst
    cases Result.ok_injective hst
    exact fun x => (arena_default_wf' han).2.2 x.val
  -- 2. Environment: `checking_cache = none` and `decls` is the empty `storage.Map`.
  have hEnvEmpty : e.checking_cache = none ∧
      (alloc.sync.Arc.deref e.decls).flat = none ∧
      (alloc.sync.Arc.deref e.decls).«local».contents.entries = [] := by
    unfold env.Environment.new at he
    obtain ⟨e0, he0, he⟩ := bind_eq_ok he
    obtain ⟨_, _, he⟩ := bind_eq_ok he
    obtain ⟨_, _, he⟩ := bind_eq_ok he
    obtain ⟨_, _, he⟩ := bind_eq_ok he
    obtain ⟨_, _, he⟩ := bind_eq_ok he
    obtain ⟨⟨m1, back⟩, hnm, he⟩ := bind_eq_ok he
    obtain ⟨m2, _, he⟩ := bind_eq_ok he
    cases Result.ok_injective he
    unfold env.Environment.name_map_mut at hnm
    obtain ⟨⟨_, _⟩, _, hnm⟩ := bind_eq_ok hnm
    obtain ⟨⟨_, _⟩, _, hnm⟩ := bind_eq_ok hnm
    cases Result.ok_injective hnm
    unfold env.Environment.Insts.CoreDefaultDefault.default at he0
    obtain ⟨ad, had, he0⟩ := bind_eq_ok he0
    obtain ⟨_, _, he0⟩ := bind_eq_ok he0
    obtain ⟨_, _, he0⟩ := bind_eq_ok he0
    obtain ⟨_, _, he0⟩ := bind_eq_ok he0
    obtain ⟨_, _, he0⟩ := bind_eq_ok he0
    obtain ⟨occ, hocc, he0⟩ := bind_eq_ok he0
    obtain ⟨_, _, he0⟩ := bind_eq_ok he0
    obtain ⟨_, _, he0⟩ := bind_eq_ok he0
    cases Result.ok_injective he0
    unfold core.option.Option.Insts.CoreDefaultDefault.default at hocc
    cases Result.ok_injective hocc
    unfold alloc.sync.Arc.default at had
    dsimp only [storage.Map.Insts.CoreDefaultDefault] at had
    unfold storage.Map.Insts.CoreDefaultDefault.default at had
    obtain ⟨dm, hdm, had⟩ := bind_eq_ok had
    obtain ⟨_, _, had⟩ := bind_eq_ok had
    cases Result.ok_injective had
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hdm
    obtain ⟨_, _, hdm⟩ := bind_eq_ok hdm
    cases Result.ok_injective hdm
    exact ⟨rfl, rfl, rfl⟩
  have hDeclNone : ∀ n, (staticWorld t e c kn).decl n = none := by
    intro n
    simp only [staticWorld]
    split
    · rename_i hex
      obtain ⟨d, hd⟩ := hex
      obtain ⟨r, hr, hd⟩ := bind_eq_ok hd
      unfold env.Environment.get env.Environment.impl.checking_cache at hr
      rw [hEnvEmpty.1] at hr
      simp only [core.option.Option.as_deref, bind_ok, core.option.Option.and_then, lift] at hr
      obtain ⟨o2, ho2, hr⟩ := bind_eq_ok hr
      have ho2_none : o2 = none := by
        unfold storage.Map.get std.collections.hash.map.HashMap.get at ho2
        obtain ⟨o0, ho0, ho2⟩ := bind_eq_ok ho2
        have ho0_none : o0 = none := by
          obtain ⟨q0, hq0, ho0⟩ := bind_eq_ok ho0
          rw [hEnvEmpty.2.2] at hq0
          simp only [KernelModel.FiniteMap.search] at hq0
          cases Result.ok_injective hq0
          exact (Result.ok_injective ho0).symm
        subst ho0_none
        rw [hEnvEmpty.2.1] at ho2
        simp only [core.option.Option.is_none] at ho2
        exact (Result.ok_injective ho2).symm
      subst ho2_none
      simp only [core.option.Option.map, bind_ok, core.option.Option.ok_or_else] at hr
      obtain ⟨err0, _, hr⟩ := bind_eq_ok hr
      cases Result.ok_injective hr
      obtain ⟨_, _, hd⟩ := bind_eq_ok hd
      cases Result.ok_injective hd
    · rfl
  -- 3. Known builtins: `c.live = false` and `c.known = emptyKnown`.
  have hKnEq : kn = emptyKnown := by
    unfold synthetic.Context.new at hc
    obtain ⟨k0, hk0, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc
    unfold nbe.Known.new synthetic.known at hkn
    simp only [Bool.false_eq_true, ↓reduceIte] at hkn
    cases Result.ok_injective hkn
    unfold nbe.Known.resolved at hk0
    obtain ⟨o0, ho0, hk0⟩ := bind_eq_ok hk0
    obtain ⟨o1, ho1, hk0⟩ := bind_eq_ok hk0
    obtain ⟨o2, ho2, hk0⟩ := bind_eq_ok hk0
    obtain ⟨o3, ho3, hk0⟩ := bind_eq_ok hk0
    obtain ⟨o4, ho4, hk0⟩ := bind_eq_ok hk0
    obtain ⟨o5, ho5, hk0⟩ := bind_eq_ok hk0
    obtain ⟨o6, ho6, hk0⟩ := bind_eq_ok hk0
    obtain ⟨o7, ho7, hk0⟩ := bind_eq_ok hk0
    obtain ⟨o8, ho8, hk0⟩ := bind_eq_ok hk0
    obtain ⟨o9, ho9, hk0⟩ := bind_eq_ok hk0
    obtain ⟨o10, ho10, hk0⟩ := bind_eq_ok hk0
    obtain ⟨o11, ho11, hk0⟩ := bind_eq_ok hk0
    obtain ⟨o12, ho12, hk0⟩ := bind_eq_ok hk0
    obtain ⟨o13, ho13, hk0⟩ := bind_eq_ok hk0
    cases Result.ok_injective hk0
    simp only [synthetic_context_new_call_none ho0, synthetic_context_new_call_none ho1,
      synthetic_context_new_call_none ho2, synthetic_context_new_call_none ho3,
      synthetic_context_new_call_none ho4, synthetic_context_new_call_none ho5,
      synthetic_context_new_call_none ho6, synthetic_context_new_call_none ho7,
      synthetic_context_new_call_none ho8, synthetic_context_new_call_none ho9,
      synthetic_context_new_call_none ho10, synthetic_context_new_call_none ho11,
      synthetic_context_new_call_none ho12, synthetic_context_new_call_none ho13]
    rfl
  refine initWorld_worldAgreesC inputNewSrcLevels hDeclNone hTerms.1 ?_ ?_ hKnEq
  · intro l u hsrc
    simp only [staticWorld] at hsrc
    rw [hTerms.2 l.val] at hsrc
    exact hsrc
  · intro l u hlvl
    simp only [staticWorld] at hlvl
    split at hlvl
    · rename_i hex
      cases Option.some.inj hlvl
      have hlv' : LvlEval inputNewSrcLevels l hex.choose := by
        simpa [funext hTerms.2] using hex.choose_spec
      exact rawUnivEval_of_lvlEval hlv'
    · cases hlvl

/-- Standard set-theoretic model of the initial `PUnit` seed environment. -/
noncomputable def punitModel : Env.Model.{0} Metalean.Checker.Value.punitEnv :=
  Env.Model.nil.addInductive .nil
    (Metalean.Checker.Value.PUnit.wf Env.nil)
    Metalean.Checker.Value.punit_setSmall

/-- The initial `PUnit` seed environment is consistent and cannot inhabit `Expr.falseTy`. -/
theorem punit_model_sound :
    Metalean.Checker.Value.punitEnv.Con ∧
    ¬ ∃ e : Expr Metalean.Checker.Value.punitSigs 0 0,
      Metalean.Checker.Value.punitEnv[.nil] ⊢ e : Expr.falseTy :=
  let h := Metalean.model_sound Metalean.Checker.Value.punitEnv_wf punitModel
  ⟨h.1, h.2.1⟩

/-! ### 2. Extracted `parse.rs` Worker, Coverage, and Batch-Settlement Soundness -/

/-- `parse::check_validated` (`parse.rs:2700-2705`) returns `.Ok ()` only after both
`builtins::validate` and `check::check_declaration` succeed with `.Ok ()`. -/
theorem check_validated_ok {t t' : term.Terms} {env1 : env.Environment}
    {store store' : nbe.Store} {job : parse.Job}
    (h : parse.check_validated t env1 store job = Result.ok (t', store', .Ok ())) :
    ∃ t1,
      builtins.validate t env1 job.context job.decl = Result.ok (.Ok (), t1) ∧
      check.check_declaration t1 env1 job.context store job.decl job.value job.theorem job.limits =
        Result.ok (t', store', .Ok ()) := by
  unfold parse.check_validated at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨⟨r, t1⟩, hval, h⟩ := bind_eq_ok h
  cases r with
  | Err e =>
    cases Result.ok_injective h
  | Ok u =>
    cases u
    exact ⟨t1, hval, h⟩

/-- `parse::check_job` (`parse.rs:2682-2697`) resets the store to `job.context.generation` and
delegates to `parse::check_validated`. -/
theorem check_job_ok {t t' : term.Terms} {env1 : env.Environment}
    {store store' : nbe.Store} {job : parse.Job}
    (h : parse.check_job t env1 store job = Result.ok (t', store', .Ok ())) :
    ∃ store1 t1,
      nbe.Store.for_context store job.context.generation = Result.ok store1 ∧
      builtins.validate t env1 job.context job.decl = Result.ok (.Ok (), t1) ∧
      check.check_declaration t1 env1 job.context store1 job.decl job.value job.theorem job.limits =
        Result.ok (t', store', .Ok ()) := by
  unfold parse.check_job at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨store1, hfc, hcv⟩ := bind_eq_ok h
  obtain ⟨t1, hval, hchk⟩ := check_validated_ok hcv
  exact ⟨store1, t1, hfc, hval, hchk⟩

/-- `parse::check_one` (`parse.rs:2609-2636`) returns `.Ok ()` only when `parse::check_job`
returns `.Ok ()` (the post-check memory-budget rewind/release cannot turn an `Err` into `Ok`). -/
theorem check_one_ok {t t' : term.Terms} {env1 : env.Environment}
    {store store' : nbe.Store} {job : parse.Job} {base : Usize × Usize}
    {budget budget' : parse.CheckingBudget}
    (h : parse.check_one t env1 store job base budget = Result.ok ((t', store', .Ok ()), budget')) :
    ∃ t1 store1,
      parse.check_job t env1 store job = Result.ok (t1, store1, .Ok ()) := by
  unfold parse.check_one at h
  obtain ⟨⟨t1, store1, r⟩, hjob, h⟩ := bind_eq_ok h
  obtain ⟨sz, _, h⟩ := bind_eq_ok h
  obtain ⟨lim, _, h⟩ := bind_eq_ok h
  cases r with
  | Ok u =>
    cases u
    exact ⟨t1, store1, hjob⟩
  | Err e =>
    iterate 7 obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h

/-- Closed `Metalean` typing and single-step `EnvWF` soundness conclusion for a checked declaration
`(d, value, thm)` at world `W` and generation context `g`. -/
abbrev DeclMetaleanSound (W : World) (g : GenContextC) (d : env.Decl)
    (value : Option U32) (thm : Bool) : Prop :=
  ∀ (L : LogicalWorld),
    WorldAgreesC W g (DeclInputNames W d value) L →
    L.ps = d.params.val → L.unsafe_ = false →
    ∃ (lv : Level L.ps.length) (ty' : Expr L.ζ L.ps.length 0),
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty' ∧
      ExprProjTeleOK L.E L.B L.nodes d.ty ty' ∧
      (L.E[.nil] ⊢ ty' : .sort lv) ∧
      (thm = true → lv = .zero) ∧
      EnvWF (L.E.snoc (.axiom ty')) ∧
      (∀ ty₂ : Expr L.ζ L.ps.length 0,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty₂ →
        L.E[.nil] ⊢ ty' ≡ ty₂ : .sort lv) ∧
      (∀ v, value = some v →
        ∃ v' : Expr L.ζ L.ps.length 0,
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v' ∧
          ExprProjTeleOK L.E L.B L.nodes v v' ∧
          (L.E[.nil] ⊢ v' : ty') ∧
          EnvWF (L.E.snoc (.def ty' v')) ∧
          EnvWF (L.E.snoc (.opaque ty')) ∧
          (∀ v₂ : Expr L.ζ L.ps.length 0,
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v₂ →
            L.E[.nil] ⊢ v' ≡ v₂ : ty'))

private theorem invWithDepthAndBudget' {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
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

private theorem vec_clone_u32_val'' {v v' : alloc.vec.Vec U32}
    (h : alloc.vec.CloneVec.clone core.clone.CloneU32 v = Result.ok v') : v'.val = v.val := by
  unfold alloc.vec.CloneVec.clone at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hsp := Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
  rw [hs, WP.spec_ok] at hsp
  exact (congrArg Slice.val hsp).symm

/-- Store-invariant-threading strengthening of `check_declaration_engineWorld_metalean_sound`:
accepts any reusable `store` satisfying `StoreInv` and empty active-context locals `hfresh`, and on
the non-fallback branch exports the output `StoreInv`, preserved empty active-context locals
(`hfresh'`), `t' = t`, and `store'.context = store.context` for chaining consecutive jobs. -/
theorem check_declaration_engineWorld_metalean_sound_post {g : GenContextC} {G : Ghost}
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
    (hkm : GenKnownMatch (staticWorld t env1 context kn) g)
    (hstore : StoreInv (staticWorld t env1 context kn) G store env1)
    (hfresh : ∀ lid, G.locals store.context.val lid = none)
    (huns : d.unsafe_ = false)
    (h : check.check_declaration t env1 context store d value thm lim = Result.ok (t', store', .Ok ())) :
    let W := staticWorld t env1 context kn
    ∃ G', StoreInv W G' store' env1 ∧
      (∀ lid, G'.locals store'.context.val lid = none) ∧
      t' = t ∧ store'.context = store.context ∧
      store'.generation = store.generation ∧
      DeclMetaleanSound W g d value thm := by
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
  have hinv1 := invWithDepthAndBudget' hinv dl b3
  have hvEq : v.val = d.params.val := vec_clone_u32_val'' hv
  obtain ⟨G', hp, hM⟩ := check_typed_metalean_sound hkm hinv1 huns hct henLoc
  have hstore' : StoreInv (staticWorld t env1 context kn) G' en2.s env1 := by
    have hs := hp.inv.toStoreInv
    have henv2 : en2.env = env1 := hp.sameEnv.trans henv
    rwa [henv2] at hs
  have hctx' : en2.s.context = store.context := hp.sameContext.trans hctxEq
  have hgen0 : en.s.generation = store.generation := engine_new_same_generation hnew
  have hgen' : en2.s.generation = store.generation := hp.sameGeneration.trans hgen0
  have hfresh' : ∀ lid, G'.locals en2.s.context.val lid = none := by
    intro lid
    cases hgl : G'.locals en2.s.context.val lid with
    | none => rfl
    | some l =>
      have hgl' : G'.locals en.s.context.val lid = some l := by
        rw [← hp.sameContext]; exact hgl
      obtain ⟨_, hget, _⟩ := hp.inv.extra.openLocals lid l hgl'
      rw [hp.sameLocalsVec, henLoc] at hget
      cases hget
  have ht' : en2.t = t := hp.sameT.trans ht
  exact ⟨G', hstore', hfresh', ht', hctx', hgen',
    fun L hL hLps hLu => hM L hL (hLps.trans hvEq.symm) hLu⟩

/-- End-to-end store-invariant-threaded Metalean soundness of `parse::check_validated`
(`parse.rs:2700-2705`): accepts any store satisfying `StoreInv` and empty active-context locals
`hfresh` (in particular any `store1` returned by `Store::for_context` in `parse::check_job`),
combines `Layered.Builtins.validate_reserved_safe` with
`check_declaration_engineWorld_metalean_sound_post`, and propagates `StoreInv` + `hfresh` on the
returned `store'`. -/
theorem check_validated_metalean_sound {g : GenContextC} {G : Ghost}
    {t t' : term.Terms} {env1 : env.Environment} {kn : nbe.Known}
    {rows : U32 → Option env.Decl} {store store' : nbe.Store} {job : parse.Job}
    (hkn : nbe.Known.new env1 job.context = Result.ok kn)
    (hval_inv : ∀ t1, builtins.validate t env1 job.context job.decl = Result.ok (.Ok (), t1) →
      StoreOK t1.u.levels t1.scope ∧ LevelArenaWF t1.u.levels ∧
      EnvOK t1 env1 job.context rows ∧
      (∀ (n : U32), (staticWorld t1 env1 job.context kn).authorized n →
        (∀ z, (staticWorld t1 env1 job.context kn).known.nat_zero = some z →
          (staticWorld t1 env1 job.context kn).ReservedSafe
            (staticWorld t1 env1 job.context kn).known.nat_zero z) ∧
        (∀ s, (staticWorld t1 env1 job.context kn).known.nat_succ = some s →
          (staticWorld t1 env1 job.context kn).ReservedSafe
            (staticWorld t1 env1 job.context kn).known.nat_succ s)) ∧
      GenKnownMatch (staticWorld t1 env1 job.context kn) g ∧
      StoreInv (staticWorld t1 env1 job.context kn) G store env1)
    (hfresh : ∀ lid, G.locals store.context.val lid = none)
    (hdead : job.context.live = false → KnownOK env1 job.context job.context.known)
    (huns : job.decl.unsafe_ = false)
    (h : parse.check_validated t env1 store job = Result.ok (t', store', .Ok ())) :
    ∃ t1,
      builtins.validate t env1 job.context job.decl = Result.ok (.Ok (), t1) ∧
      (∀ nm, Layered.Builtins.declName env1 job.decl.name = Result.ok nm →
        (nm ∈ Layered.Builtins.reservedNames ∨ nm ∈ Layered.Builtins.quotientNames) →
        job.decl.unsafe_ = false ∧ job.decl.partial = false) ∧
      let W := staticWorld t1 env1 job.context kn
      ∃ G', StoreInv W G' store' env1 ∧
        (∀ lid, G'.locals store'.context.val lid = none) ∧
        t' = t1 ∧ store'.context = store.context ∧
        store'.generation = store.generation ∧
        DeclMetaleanSound W g job.decl job.value job.theorem := by
  obtain ⟨t1, hval, hchk⟩ := check_validated_ok h
  obtain ⟨hok, hlw, hE, hNat, hkm, hstore⟩ := hval_inv t1 hval
  refine ⟨t1, hval, fun nm hnm hres => Layered.Builtins.validate_reserved_safe hval hnm hres, ?_⟩
  exact check_declaration_engineWorld_metalean_sound_post
    hkn hok hlw hE hdead hNat hkm hstore hfresh huns hchk

/-- End-to-end Metalean soundness of `parse::check_job` (`parse.rs:2682-2697`), handling both:
1. **Same-generation / fresh store reuse** (`store.generation = none ∨ store.generation = some job.context.generation`), where `Store::for_context` retains `store` and reuses its `StoreInv` + `hfresh`; and
2. **Cross-generation reset** (`store.generation = some g`, `g ≠ job.context.generation`), where `Store::for_context` resets via `Store::default` and requires no `StoreInv` on the stale old-generation `store`. -/
theorem check_job_metalean_sound {g : GenContextC} {G : Ghost}
    {t t' : term.Terms} {env1 : env.Environment} {kn : nbe.Known}
    {rows : U32 → Option env.Decl} {store store' : nbe.Store} {job : parse.Job}
    (hkn : nbe.Known.new env1 job.context = Result.ok kn)
    (hval_inv : ∀ t1, builtins.validate t env1 job.context job.decl = Result.ok (.Ok (), t1) →
      StoreOK t1.u.levels t1.scope ∧ LevelArenaWF t1.u.levels ∧
      EnvOK t1 env1 job.context rows ∧
      (∀ (n : U32), (staticWorld t1 env1 job.context kn).authorized n →
        (∀ z, (staticWorld t1 env1 job.context kn).known.nat_zero = some z →
          (staticWorld t1 env1 job.context kn).ReservedSafe
            (staticWorld t1 env1 job.context kn).known.nat_zero z) ∧
        (∀ s, (staticWorld t1 env1 job.context kn).known.nat_succ = some s →
          (staticWorld t1 env1 job.context kn).ReservedSafe
            (staticWorld t1 env1 job.context kn).known.nat_succ s)) ∧
      GenKnownMatch (staticWorld t1 env1 job.context kn) g ∧
      ((store.generation = none ∨ store.generation = some job.context.generation) →
        StoreInv (staticWorld t1 env1 job.context kn) G store env1 ∧
        (∀ lid, G.locals store.context.val lid = none)))
    (hdead : job.context.live = false → KnownOK env1 job.context job.context.known)
    (huns : job.decl.unsafe_ = false)
    (h : parse.check_job t env1 store job = Result.ok (t', store', .Ok ())) :
    ∃ store1 t1,
      nbe.Store.for_context store job.context.generation = Result.ok store1 ∧
      store1.generation = some job.context.generation ∧
      builtins.validate t env1 job.context job.decl = Result.ok (.Ok (), t1) ∧
      (∀ nm, Layered.Builtins.declName env1 job.decl.name = Result.ok nm →
        (nm ∈ Layered.Builtins.reservedNames ∨ nm ∈ Layered.Builtins.quotientNames) →
        job.decl.unsafe_ = false ∧ job.decl.partial = false) ∧
      let W := staticWorld t1 env1 job.context kn
      ∃ G', StoreInv W G' store' env1 ∧
        (∀ lid, G'.locals store'.context.val lid = none) ∧
        t' = t1 ∧ store'.context = store1.context ∧
        store'.generation = some job.context.generation ∧
        DeclMetaleanSound W g job.decl job.value job.theorem := by
  obtain ⟨store1, t1, hfc, hval, hchk⟩ := check_job_ok h
  obtain ⟨hok, hlw, hE, hNat, hkm, hstoreCond⟩ := hval_inv t1 hval
  obtain ⟨G1, hinv1, hgen1, hsame, hdiff⟩ :=
    store_for_context_inv (W := staticWorld t1 env1 job.context kn) (G := G)
      (fun hcond => (hstoreCond hcond).1) hfc
  have hfresh1 : ∀ lid, G1.locals store1.context.val lid = none := by
    cases hsg : store.generation with
    | none =>
      obtain ⟨rfl, rfl⟩ := hsame (.inl hsg)
      exact (hstoreCond (.inl hsg)).2
    | some gen =>
      by_cases heq : gen = job.context.generation
      · subst heq
        obtain ⟨rfl, rfl⟩ := hsame (.inr hsg)
        exact (hstoreCond (.inr hsg)).2
      · obtain ⟨rfl, hctx0, _, _⟩ := hdiff gen hsg heq
        intro lid
        rw [hctx0]
        rfl
  refine ⟨store1, t1, hfc, hgen1, hval,
    fun nm hnm hres => Layered.Builtins.validate_reserved_safe hval hnm hres, ?_⟩
  obtain ⟨G', hinv', hfresh', ht', hctx', hgen', hM⟩ :=
    check_declaration_engineWorld_metalean_sound_post
      hkn hok hlw hE hdead hNat hkm hinv1 hfresh1 huns hchk
  exact ⟨G', hinv', hfresh', ht', hctx', hgen'.trans hgen1, hM⟩

/-- End-to-end Metalean soundness of `parse::check_one` (`parse.rs:2609-2636`): wraps
`check_job_metalean_sound`, preserves `StoreInv` + empty active-context locals across all three
post-check memory-budget branches, and exports the exact post-check term/store relation (in-budget
`t' = tVal` vs over-budget `term.Terms.rewind tVal base = Result.ok t'` with cleared `Ghost.init`
store and preserved `signatures`/`native`/`generation`) for chaining consecutive jobs. -/
theorem check_one_metalean_sound {g : GenContextC} {G : Ghost}
    {t t' : term.Terms} {env1 : env.Environment} {kn : nbe.Known}
    {rows : U32 → Option env.Decl} {store store' : nbe.Store} {job : parse.Job}
    {base : Usize × Usize} {budget budget' : parse.CheckingBudget}
    (hkn : nbe.Known.new env1 job.context = Result.ok kn)
    (hval_inv : ∀ t1, builtins.validate t env1 job.context job.decl = Result.ok (.Ok (), t1) →
      StoreOK t1.u.levels t1.scope ∧ LevelArenaWF t1.u.levels ∧
      EnvOK t1 env1 job.context rows ∧
      (∀ (n : U32), (staticWorld t1 env1 job.context kn).authorized n →
        (∀ z, (staticWorld t1 env1 job.context kn).known.nat_zero = some z →
          (staticWorld t1 env1 job.context kn).ReservedSafe
            (staticWorld t1 env1 job.context kn).known.nat_zero z) ∧
        (∀ s, (staticWorld t1 env1 job.context kn).known.nat_succ = some s →
          (staticWorld t1 env1 job.context kn).ReservedSafe
            (staticWorld t1 env1 job.context kn).known.nat_succ s)) ∧
      GenKnownMatch (staticWorld t1 env1 job.context kn) g ∧
      ((store.generation = none ∨ store.generation = some job.context.generation) →
        StoreInv (staticWorld t1 env1 job.context kn) G store env1 ∧
        (∀ lid, G.locals store.context.val lid = none)))
    (hdead : job.context.live = false → KnownOK env1 job.context job.context.known)
    (huns : job.decl.unsafe_ = false)
    (h : parse.check_one t env1 store job base budget = Result.ok ((t', store', .Ok ()), budget')) :
    ∃ store1 tVal,
      nbe.Store.for_context store job.context.generation = Result.ok store1 ∧
      store1.generation = some job.context.generation ∧
      builtins.validate t env1 job.context job.decl = Result.ok (.Ok (), tVal) ∧
      (∀ nm, Layered.Builtins.declName env1 job.decl.name = Result.ok nm →
        (nm ∈ Layered.Builtins.reservedNames ∨ nm ∈ Layered.Builtins.quotientNames) →
        job.decl.unsafe_ = false ∧ job.decl.partial = false) ∧
      let W := staticWorld tVal env1 job.context kn
      ∃ G', StoreInv W G' store' env1 ∧
        (∀ lid, G'.locals store'.context.val lid = none) ∧
        store'.generation = some job.context.generation ∧
        ((t' = tVal ∧ store'.context = store1.context) ∨
         (term.Terms.rewind tVal base = Result.ok t' ∧
          G' = Ghost.init ∧
          store'.context = 0#u32 ∧
          ∃ G1 stChk,
            (nbe.Store.release_values stChk = Result.ok store' ∨
             nbe.Store.clear stChk = Result.ok store') ∧
            StoreInv W G1 stChk env1 ∧
            store'.signatures = stChk.signatures ∧
            store'.native = stChk.native ∧
            store'.generation = stChk.generation)) ∧
        DeclMetaleanSound W g job.decl job.value job.theorem := by
  unfold parse.check_one at h
  obtain ⟨⟨t1, st1, r⟩, hjob, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨sz, _, h⟩ := bind_eq_ok h
  obtain ⟨lim, _, h⟩ := bind_eq_ok h
  cases r with
  | Err e =>
    iterate 7 obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  | Ok u =>
    cases u
    dsimp only at h
    obtain ⟨store1, tVal, hfc, hgen1, hval, hres, G1, hinv1, hfresh1, ht1Eq, hctx1Eq, hgen1Eq, hM⟩ :=
      check_job_metalean_sound hkn hval_inv hdead huns hjob
    refine ⟨store1, tVal, hfc, hgen1, hval, hres, ?_⟩
    subst ht1Eq
    split at h
    · split at h
      · obtain ⟨st2, hrel, h⟩ := bind_eq_ok h
        obtain ⟨t2, hrew, h⟩ := bind_eq_ok h
        have hinj := Result.ok_injective h
        simp only [Prod.mk.injEq] at hinj
        obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hinj
        obtain ⟨hinv2, hctx2, hsig2, hnat2, hgen2⟩ := store_release_values_inv hinv1 hrel
        exact ⟨Ghost.init, hinv2, fun lid => by rw [hctx2]; rfl, hgen2.trans hgen1Eq,
          .inr ⟨hrew, rfl, hctx2, G1, st1, .inl hrel, hinv1, hsig2, hnat2, hgen2⟩, hM⟩
      · obtain ⟨st2, hclr, h⟩ := bind_eq_ok h
        obtain ⟨t2, hrew, h⟩ := bind_eq_ok h
        have hinj := Result.ok_injective h
        simp only [Prod.mk.injEq] at hinj
        obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hinj
        obtain ⟨hinv2, hctx2, hsig2, hnat2, hgen2⟩ := store_clear_inv hinv1 hclr
        exact ⟨Ghost.init, hinv2, fun lid => by rw [hctx2]; rfl, hgen2.trans hgen1Eq,
          .inr ⟨hrew, rfl, hctx2, G1, st1, .inr hclr, hinv1, hsig2, hnat2, hgen2⟩, hM⟩
    · have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hinj
      exact ⟨G1, hinv1, hfresh1, hgen1Eq, .inl ⟨rfl, hctx1Eq⟩, hM⟩

private theorem vec_push_val' {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = Result.ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

private theorem usize_add_one_val {x y : Usize} (h : x + 1#usize = Result.ok y) :
    y.val = x.val + 1 := by
  have h' : UScalar.add x 1#usize = Result.ok y := h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h'
  split at h'
  · cases Result.ok_injective h'; rfl
  · simp at h'

/-- `parse::cover` (`parse.rs:2373-2378`) extends the covered interval list by `position` only:
every index `p` inside any interval `r ∈ covered'` either equals `position` or was already inside
some interval `r0 ∈ covered`. -/
theorem cover_spec {covered covered' : alloc.vec.Vec (Usize × Usize)} {position : Usize}
    (h : parse.cover covered position = Result.ok covered') :
    ∀ (r : Usize × Usize) (p : Nat),
      r ∈ covered'.val → r.1.val ≤ p → p < r.2.val →
      p = position.val ∨
      ∃ r0 ∈ covered.val, r0.1.val ≤ p ∧ p < r0.2.val := by
  unfold parse.cover at h
  simp only [lift, alloc.vec.Vec.deref_mut, bind_ok] at h
  obtain ⟨⟨o, last_mut_back⟩, hlast, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.last_mut at hlast
  split at hlast
  · rename_i hrev
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlast)
    dsimp only at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    have hival : i.val = position.val + 1 := usize_add_one_val hi
    have hpush := vec_push_val' h
    have hcov_nil : covered.val = [] := by
      have h1 : covered.slice.val = [] := by
        have := congrArg List.reverse hrev
        simpa using this
      exact h1
    intro r p hr hlo hhi
    rw [hpush, hcov_nil] at hr
    simp only [List.nil_append, List.mem_singleton] at hr
    subst hr
    dsimp only at hlo hhi
    left; omega
  · rename_i seg revInit hrev
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlast)
    have hcov_eq : covered.val = revInit.reverse ++ [seg] := by
      have h1 : covered.slice.val = revInit.reverse ++ [seg] := by
        have := congrArg List.reverse hrev
        simpa using this
      exact h1
    rcases seg with ⟨st, en⟩
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    by_cases heq : en = position
    · subst heq
      simp only [↓reduceIte] at h
      obtain ⟨end1, hend1, h⟩ := bind_eq_ok h
      have hend1_val : end1.val = en.val + 1 := usize_add_one_val hend1
      cases Result.ok_injective h
      intro r p hr hlo hhi
      have hval : ∀ {α : Type} (l : List α) (hl : l.length ≤ Usize.max),
          ({ slice := Slice.from l hl } : alloc.vec.Vec α).val = l := fun l hl => Slice.from_val l hl
      rw [hval] at hr
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr_init | rfl
      · exact .inr ⟨r, by rw [hcov_eq]; exact List.mem_append_left _ hr_init, hlo, hhi⟩
      · dsimp only at hlo hhi
        by_cases hp : p = en.val
        · exact .inl hp
        · exact .inr ⟨(st, en), by rw [hcov_eq]; exact List.mem_append_right _ (.head _),
            hlo, by dsimp only; omega⟩
    · simp only [heq, ↓reduceIte] at h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have hi1_val : i1.val = position.val + 1 := usize_add_one_val hi1
      have hpush := vec_push_val' h
      intro r p hr hlo hhi
      rw [hpush] at hr
      have hval : ∀ {α : Type} (l : List α) (hl : l.length ≤ Usize.max),
          ({ slice := Slice.from l hl } : alloc.vec.Vec α).val = l := fun l hl => Slice.from_val l hl
      rw [hval] at hr
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with (hr_init | rfl) | rfl
      · exact .inr ⟨r, by rw [hcov_eq]; exact List.mem_append_left _ hr_init, hlo, hhi⟩
      · exact .inr ⟨(st, en), by rw [hcov_eq]; exact List.mem_append_right _ (.head _), hlo, hhi⟩
      · dsimp only at hlo hhi; left; omega

/-- Inner loop of `parse::check_positions` (`parse.rs:2594-2605`): threads a step invariant
`I : term.Terms → nbe.Store → Prop` preserved across every `.Ok ()` `parse::check_one` call on jobs
in `jobs`. Returns `res = .Ok () → I t' store'`, and certifies that every position `p` covered by
`covered'` either was already covered by `covered` or corresponds to a job `jobs[order[p]]` that
passed `parse::check_one` with `.Ok ()` from a state `(t0, st0)` satisfying `I t0 st0`. -/
theorem check_positions_loop_ok (jobs : Slice parse.Job) (order : Slice Usize)
    (env1 : env.Environment) (base : Usize × Usize) (end_ : Usize)
    (I : term.Terms → nbe.Store → Prop)
    (hStep : ∀ (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (job : parse.Job)
      (bud0 bud1 : parse.CheckingBudget),
      I t0 st0 → job ∈ jobs.val →
      parse.check_one t0 env1 st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) →
      I t1 st1) :
    ∀ (t : term.Terms) (store : nbe.Store) (covered : alloc.vec.Vec (Usize × Usize))
      (budget : parse.CheckingBudget) (position : Usize)
      (t' : term.Terms) (store' : nbe.Store)
      (res : core.result.Result Unit (Usize × (error_ast.Error error.Diagnostic)))
      (covered' : alloc.vec.Vec (Usize × Usize)) (budget' : parse.CheckingBudget),
      I t store →
      parse.check_positions_loop jobs order t env1 store covered base budget end_ position =
        Result.ok (t', store', res, covered', budget') →
      (res = .Ok () → I t' store') ∧
      ∀ (r : Usize × Usize) (p : Nat),
        r ∈ covered'.val → r.1.val ≤ p → p < r.2.val →
        (∃ r0 ∈ covered.val, r0.1.val ≤ p ∧ p < r0.2.val) ∨
        (∃ (orig_idx : Usize) (job : parse.Job) (t0 t1 : term.Terms) (st0 st1 : nbe.Store)
           (bud0 bud1 : parse.CheckingBudget),
          I t0 st0 ∧
          order.val[p]? = some orig_idx ∧
          jobs.val[orig_idx.val]? = some job ∧
          parse.check_one t0 env1 st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1)) := by
  partial_induct parse.check_positions_loop
  intro loop ih t store covered budget position t' store' res covered' budget' hI h
  beta_reduce at h
  split at h
  · obtain ⟨orig_idx, horig, h⟩ := bind_eq_ok h
    obtain ⟨job, hjob, h⟩ := bind_eq_ok h
    obtain ⟨⟨⟨t1, st1, r1⟩, bud1⟩, hco, h⟩ := bind_eq_ok h
    cases r1 with
    | Err e =>
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨-, -, rfl, rfl, -⟩ := hinj
      exact ⟨fun hok => (by cases hok), fun r p hr hlo hhi => .inl ⟨r, hr, hlo, hhi⟩⟩
    | Ok u =>
      cases u
      obtain ⟨cov1, hcov1, h⟩ := bind_eq_ok h
      obtain ⟨pos1, _, h⟩ := bind_eq_ok h
      have hjobEq : jobs.val[orig_idx.val]? = some job := Layered.Nbe.slice_index_usize_eq hjob
      have hI1 : I t1 st1 := hStep t t1 store st1 job budget bud1 hI (List.mem_of_getElem? hjobEq) hco
      obtain ⟨hIend, hcovEnd⟩ := ih t1 st1 cov1 bud1 pos1 t' store' res covered' budget' hI1 h
      refine ⟨hIend, fun r p hr hlo hhi => ?_⟩
      rcases hcovEnd r p hr hlo hhi with ⟨r1, hr1, hlo1, hhi1⟩ | hchecked
      · rcases cover_spec hcov1 r1 p hr1 hlo1 hhi1 with rfl | hold
        · exact .inr ⟨orig_idx, job, t, t1, store, st1, budget, bud1, hI,
            Layered.Nbe.slice_index_usize_eq horig, hjobEq, hco⟩
        · exact .inl hold
      · exact .inr hchecked
  · have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨rfl, rfl, -, rfl, -⟩ := hinj
    exact ⟨fun _ => hI, fun r p hr hlo hhi => .inl ⟨r, hr, hlo, hhi⟩⟩

/-- `parse::check_positions` (`parse.rs:2582-2605`): threads step invariant `I` across all checked
positions in `range` and certifies every newly covered position `p` in `covered'` passed
`parse::check_one` with `.Ok ()` from a state `(t0, st0)` satisfying `I t0 st0`. -/
theorem check_positions_ok {t t' : term.Terms} {env1 : env.Environment}
    {store store' : nbe.Store} {jobs : Slice parse.Job} {order : Slice Usize}
    {range : Usize × Usize} {covered covered' : alloc.vec.Vec (Usize × Usize)}
    {base : Usize × Usize} {budget budget' : parse.CheckingBudget}
    {res : core.result.Result Unit (Usize × (error_ast.Error error.Diagnostic))}
    (I : term.Terms → nbe.Store → Prop)
    (hStep : ∀ (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (job : parse.Job)
      (bud0 bud1 : parse.CheckingBudget),
      I t0 st0 → job ∈ jobs.val →
      parse.check_one t0 env1 st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) →
      I t1 st1)
    (hI : I t store)
    (h : parse.check_positions t env1 store jobs order range covered base budget =
      Result.ok ((t', store', res), covered', budget')) :
    (res = .Ok () → I t' store') ∧
    ∀ (r : Usize × Usize) (p : Nat),
      r ∈ covered'.val → r.1.val ≤ p → p < r.2.val →
      (∃ r0 ∈ covered.val, r0.1.val ≤ p ∧ p < r0.2.val) ∨
      (∃ (orig_idx : Usize) (job : parse.Job) (t0 t1 : term.Terms) (st0 st1 : nbe.Store)
         (bud0 bud1 : parse.CheckingBudget),
        I t0 st0 ∧
        order.val[p]? = some orig_idx ∧
        jobs.val[orig_idx.val]? = some job ∧
        parse.check_one t0 env1 st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1)) := by
  unfold parse.check_positions at h
  rcases range with ⟨st, en⟩
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨t1, s1, r1, cov1, bud1⟩, hloop, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩ := hinj
  exact check_positions_loop_ok jobs order env1 base en I hStep t store covered budget st
    t1 s1 r1 cov1 bud1 hI hloop

/-- `parse::worker_loop` loop (`parse.rs:2503-2512`): threads step invariant `I` across all claimed
ranges and certifies every newly covered position `p` in `covered'` passed `parse::check_one` with
`.Ok ()` on `jobs[order[p]]` from a state `(t0, st0)` satisfying `I t0 st0`. -/
theorem worker_loop_loop_ok {T0 : Type} (RangesInst : parse.Ranges T0)
    (jobs : Slice parse.Job) (order : Slice Usize) (env1 : env.Environment)
    (base : Usize × Usize) (I : term.Terms → nbe.Store → Prop)
    (hStep : ∀ (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (job : parse.Job)
      (bud0 bud1 : parse.CheckingBudget),
      I t0 st0 → job ∈ jobs.val →
      parse.check_one t0 env1 st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) →
      I t1 st1) :
    ∀ (ranges : T0) (terms : term.Terms) (store : nbe.Store)
      (progress : parse.Progress) (covered : alloc.vec.Vec (Usize × Usize))
      (terms' : term.Terms) (store' : nbe.Store)
      (res : core.result.Result Unit (Usize × (error_ast.Error error.Diagnostic)))
      (ranges' : T0) (progress' : parse.Progress) (covered' : alloc.vec.Vec (Usize × Usize)),
      I terms store →
      parse.worker_loop_loop RangesInst jobs order ranges terms env1 store base progress covered =
        Result.ok (terms', store', res, ranges', progress', covered') →
      (res = .Ok () → I terms' store') ∧
      ∀ (r : Usize × Usize) (p : Nat),
        r ∈ covered'.val → r.1.val ≤ p → p < r.2.val →
        (∃ r0 ∈ covered.val, r0.1.val ≤ p ∧ p < r0.2.val) ∨
        (∃ (orig_idx : Usize) (job : parse.Job) (t0 t1 : term.Terms) (st0 st1 : nbe.Store)
           (bud0 bud1 : parse.CheckingBudget),
          I t0 st0 ∧
          order.val[p]? = some orig_idx ∧
          jobs.val[orig_idx.val]? = some job ∧
          parse.check_one t0 env1 st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1)) := by
  partial_induct parse.worker_loop_loop
  intro loop ih ranges terms store progress covered terms' store' res ranges' progress' covered'
    hI h
  beta_reduce at h
  obtain ⟨⟨o, ranges1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨rfl, rfl, -, -, -, rfl⟩ := hinj
    exact ⟨fun _ => hI, fun r p hr hlo hhi => .inl ⟨r, hr, hlo, hhi⟩⟩
  | some range =>
    rcases range with ⟨i, j⟩
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨i1, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨⟨t1, st1, r1⟩, cov1, cb⟩, hcp, h⟩ := bind_eq_ok h
    obtain ⟨hI1_ok, hcov1⟩ := check_positions_ok I hStep hI hcp
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      simp only [↓reduceIte] at h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, rfl, rfl, -, -, rfl⟩ := hinj
      exact ⟨hI1_ok, hcov1⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hr1Ok : r1 = .Ok () := by
        cases r1 with
        | Err _ => simp [core.result.Result.is_err] at hb
        | Ok u => cases u; rfl
      have hI1 : I t1 st1 := hI1_ok hr1Ok
      obtain ⟨hIend, hcovEnd⟩ := ih ranges1 t1 st1 { «at» := i1, budget := cb } cov1
        terms' store' res ranges' progress' covered' hI1 h
      refine ⟨hIend, fun r p hr hlo hhi => ?_⟩
      rcases hcovEnd r p hr hlo hhi with ⟨r1, hr1, hlo1, hhi1⟩ | hchecked
      · exact hcov1 r1 p hr1 hlo1 hhi1
      · exact .inr hchecked

/-- `parse::worker_loop` (`parse.rs:2492-2512`): threads step invariant `I` and certifies every
newly covered position `p` in `covered'` passed `parse::check_one` with `.Ok ()` on
`jobs[order[p]]` from a state `(t0, st0)` satisfying `I t0 st0`. -/
theorem worker_loop_ok {T0 : Type} (RangesInst : parse.Ranges T0)
    {terms terms' : term.Terms} {env1 : env.Environment} {store store' : nbe.Store}
    {jobs : Slice parse.Job} {order : Slice Usize} {ranges ranges' : T0}
    {base : Usize × Usize} {progress progress' : parse.Progress}
    {covered covered' : alloc.vec.Vec (Usize × Usize)}
    {res : core.result.Result Unit (Usize × (error_ast.Error error.Diagnostic))}
    (I : term.Terms → nbe.Store → Prop)
    (hStep : ∀ (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (job : parse.Job)
      (bud0 bud1 : parse.CheckingBudget),
      I t0 st0 → job ∈ jobs.val →
      parse.check_one t0 env1 st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) →
      I t1 st1)
    (hI : I terms store)
    (h : parse.worker_loop RangesInst terms env1 store jobs order ranges base progress covered =
      Result.ok ((terms', store', res), ranges', progress', covered')) :
    (res = .Ok () → I terms' store') ∧
    ∀ (r : Usize × Usize) (p : Nat),
      r ∈ covered'.val → r.1.val ≤ p → p < r.2.val →
      (∃ r0 ∈ covered.val, r0.1.val ≤ p ∧ p < r0.2.val) ∨
      (∃ (orig_idx : Usize) (job : parse.Job) (t0 t1 : term.Terms) (st0 st1 : nbe.Store)
         (bud0 bud1 : parse.CheckingBudget),
        I t0 st0 ∧
        order.val[p]? = some orig_idx ∧
        jobs.val[orig_idx.val]? = some job ∧
        parse.check_one t0 env1 st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1)) := by
  unfold parse.worker_loop at h
  obtain ⟨⟨t1, s1, r1, rg1, p1, cov1⟩, hloop, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := hinj
  exact worker_loop_loop_ok RangesInst jobs order env1 base I hStep ranges terms store progress
    covered t1 s1 r1 rg1 p1 cov1 hI hloop

/-- `parse::worker_run` (`parse.rs:2538-2555`): starts from an empty `covered` vector and threads
step invariant `I` from `(state.terms, state.store)`, so EVERY position `p` inside any interval
`r ∈ covered` passed `parse::check_one` with `.Ok ()` on `state.jobs[state.order[p]]` from a state
`(t0, st0)` satisfying `I t0 st0`. -/
theorem worker_run_ok {R : Type} (RangesInst : parse.Ranges R)
    {state : parse.WorkerState R} {progress progress' : parse.Progress}
    {res : core.result.Result Unit (Usize × (error_ast.Error error.Diagnostic))}
    {store' : nbe.Store} {covered : alloc.vec.Vec (Usize × Usize)}
    (I : term.Terms → nbe.Store → Prop)
    (hStep : ∀ (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (job : parse.Job)
      (bud0 bud1 : parse.CheckingBudget),
      I t0 st0 → job ∈ state.jobs.val →
      parse.check_one t0 state.env st0 job state.base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) →
      I t1 st1)
    (hI : I state.terms state.store)
    (h : parse.worker_run RangesInst state progress =
      Result.ok ((res, store', covered), progress')) :
    (res = .Ok () → ∃ terms', I terms' store') ∧
    ∀ (r : Usize × Usize) (p : Nat),
      r ∈ covered.val → r.1.val ≤ p → p < r.2.val →
      ∃ (orig_idx : Usize) (job : parse.Job) (t0 t1 : term.Terms) (st0 st1 : nbe.Store)
        (bud0 bud1 : parse.CheckingBudget),
        I t0 st0 ∧
        state.order.val[p]? = some orig_idx ∧
        state.jobs.val[orig_idx.val]? = some job ∧
        parse.check_one t0 state.env st0 job state.base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) := by
  unfold parse.worker_run at h
  obtain ⟨⟨⟨t1, s1, r1⟩, rg1, p1, cov1⟩, hloop, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hinj
  obtain ⟨hIend, hcov⟩ := worker_loop_ok RangesInst I hStep hI hloop
  refine ⟨fun hok => ⟨t1, hIend hok⟩, fun r p hr hlo hhi => ?_⟩
  rcases hcov r p hr hlo hhi with ⟨r0, hr0, _, _⟩ | hchecked
  · simp [alloc.vec.Vec.new] at hr0
  · exact hchecked

/-- `parse::worker_entry` (`parse.rs:2559-2578`): parameterized by `catch_worker` attribution
(`InHouseShellOps.catchWorkerLaw`) and a step invariant `I : term.Terms → nbe.Store → Prop` holding
at the worker's initial `(terms, store)`. Every position `p` inside any interval `r ∈ covered`
returned by `worker_entry` passed `parse::check_one` with `.Ok ()` on `jobs[order[p]]` from a state
`(t0, st0)` satisfying `I t0 st0` (with `term.Terms.checkpoint terms = Result.ok base`). -/
theorem worker_entry_ok {T0 : Type} (RangesInst : parse.Ranges T0)
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    {terms : term.Terms} {env1 : env.Environment} {store store' : nbe.Store}
    {jobs : Slice parse.Job} {order : Slice Usize} {ranges : T0} {store_budget : Usize}
    {res : core.result.Result Unit (Usize × (error_ast.Error error.Diagnostic))}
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
      Result.ok ((res, store', lr, pan, covered), okFlag)) :
    ∀ (r : Usize × Usize) (p : Nat),
      r ∈ covered.val → r.1.val ≤ p → p < r.2.val →
      ∃ (base : Usize × Usize) (orig_idx : Usize) (job : parse.Job)
        (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (bud0 bud1 : parse.CheckingBudget),
        I t0 st0 ∧
        term.Terms.checkpoint terms = Result.ok base ∧
        order.val[p]? = some orig_idx ∧
        jobs.val[orig_idx.val]? = some job ∧
        parse.check_one t0 env1 st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) := by
  unfold parse.worker_entry at h
  obtain ⟨base, hbase, h⟩ := bind_eq_ok h
  obtain ⟨⟨rc, prog⟩, hcw, h⟩ := bind_eq_ok h
  cases rc with
  | Err _ =>
    obtain ⟨e, _, h⟩ := bind_eq_ok h
    obtain ⟨s, _, h⟩ := bind_eq_ok h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨⟨-, -, -, -, rfl⟩, -⟩ := hinj
    intro r p hr _ _
    simp [alloc.vec.Vec.new] at hr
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
      prog () (r1, st1, cov1) hcw
    unfold
      parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTupleResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize
      parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTupleResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize.call_once
      at hrun
    simp only [Aeneas.Std.uncurry_apply_pair] at hrun
    intro r p hr hlo hhi
    obtain ⟨_, hcov⟩ := worker_run_ok RangesInst I (hStep base hbase) hI hrun
    obtain ⟨orig_idx, job, t0, t1, st0, st1', bud0, bud1, hI0, hord, hjob, hco⟩ :=
      hcov r p hr hlo hhi
    exact ⟨base, orig_idx, job, t0, t1, st0, st1', bud0, bud1, hI0, hbase, hord, hjob, hco⟩

/-- `parse::keep_earliest` (`parse.rs:2407-2411`) never drops a failure: its output is always
`some best` with `best.1.val ≤ failure.1.val` (and `≤ s.1.val` if `slot = some s`). -/
theorem keep_earliest_spec
    {slot out : Option (Usize × (error_ast.Error error.Diagnostic))}
    {failure : Usize × (error_ast.Error error.Diagnostic)}
    (h : parse.keep_earliest slot failure = Result.ok out) :
    ∃ best, out = some best ∧
      best.1.val ≤ failure.1.val ∧
      (∀ s, slot = some s → best.1.val ≤ s.1.val) := by
  unfold parse.keep_earliest at h
  rcases failure with ⟨fi, fe⟩
  simp only [core.option.Option.as_ref, Aeneas.Std.uncurry_apply_pair, bind_ok] at h
  cases slot with
  | none =>
    simp only [core.option.Option.is_none_or, bind_ok, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨(fi, fe), rfl, Nat.le_refl _, fun _ h' => by cases h'⟩
  | some s =>
    rcases s with ⟨si, se⟩
    simp only [core.option.Option.is_none_or,
      parse.keep_earliest.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PairUsizeErrorDiagnosticBool.call_once,
      Aeneas.Std.uncurry_apply_pair, bind_ok] at h
    by_cases hlt : fi < si
    · simp only [hlt, decide_true, ↓reduceIte] at h
      cases Result.ok_injective h
      refine ⟨(fi, fe), rfl, Nat.le_refl _, fun s' hs => ?_⟩
      cases hs
      exact Nat.le_of_lt (by simpa using hlt)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      cases Result.ok_injective h
      refine ⟨(si, se), rfl, ?_, fun s' hs => by cases hs; exact Nat.le_refl _⟩
      exact Nat.le_of_not_lt (by simpa [UScalar.lt_equiv] using hlt)

/-- `parse::settle_worker_outcome` (`parse.rs:2397-2404`) returns `failure = none` only when the
worker completed normally (`received = some (.Ok (), store, ...)`). A missing/panicked worker
(`none`) or an error worker (`some (.Err e, ...)`) always yields `failure = some _`. -/
theorem settle_worker_outcome_ok
    {received : Option ((core.result.Result Unit (Usize × (error_ast.Error error.Diagnostic))) ×
      nbe.Store × Bool × Bool × (alloc.vec.Vec (Usize × Usize)))}
    {maybe_store : Option nbe.Store} {large_release lost : Bool}
    {covered : alloc.vec.Vec (Usize × Usize)}
    (h : parse.settle_worker_outcome received =
      Result.ok (none, maybe_store, large_release, lost, covered)) :
    ∃ store,
      received = some (.Ok (), store, large_release, lost, covered) ∧
      maybe_store = some store := by
  unfold parse.settle_worker_outcome at h
  cases received with
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  | some t =>
    rcases t with ⟨r, store, lr, pan, cov⟩
    simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.err] at h
    cases r with
    | Ok u =>
      cases u
      simp only [bind_ok] at h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hinj
      exact ⟨store, rfl, rfl⟩
    | Err e =>
      simp only [bind_ok] at h
      cases Result.ok_injective h

/-- Inner loop of `parse::covered_indices` (`parse.rs:2645-2647`): preserves slice length, keeps
previously `true` entries `true`, and marks `seen[idx] = true` iff `idx` was already `true` or
occurs in `sliceRest iter`. -/
theorem covered_indices_inner_spec :
    ∀ (iter : core.slice.iter.Iter Usize) (seen seen' : Slice Bool),
      parse.covered_indices_loop0_loop0 iter seen = Result.ok seen' →
      seen'.val.length = seen.val.length ∧
      (∀ idx : Nat, seen'.val[idx]? = some true ↔
        seen.val[idx]? = some true ∨
        (idx < seen.val.length ∧ ∃ u ∈ sliceRest iter, u.val = idx)) := by
  partial_induct parse.covered_indices_loop0_loop0
  intro loop ih iter seen seen' h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases hr : sliceRest iter with
  | nil =>
    rw [hr] at ho; subst ho
    cases Result.ok_injective h
    exact ⟨rfl, fun idx => by simp⟩
  | cons orig rest =>
    rw [hr] at ho hrest
    simp only [List.head?_cons] at ho
    simp only [List.tail_cons] at hrest
    subst ho
    dsimp only at h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hs1_spec : orig.val < seen.val.length ∧ s1.val = seen.val.set orig.val true := by
      unfold Slice.update at hs1
      split at hs1
      · simp at hs1
      · rename_i v hv
        cases Result.ok_injective hs1
        have hlt : orig.val < seen.val.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hv
          cases hv
        exact ⟨hlt, Slice.set_val_eq _ _ _⟩
    obtain ⟨hlen, hiff⟩ := ih iter1 s1 seen' h
    rw [hs1_spec.2, List.length_set] at hlen
    rw [hrest, hs1_spec.2, List.length_set] at hiff
    refine ⟨hlen, fun idx => ?_⟩
    rw [hiff idx]
    by_cases heq : orig.val = idx
    · subst heq
      rw [List.getElem?_set_self hs1_spec.1]
      simp [hs1_spec.1]
    · rw [List.getElem?_set_ne heq]
      constructor
      · rintro (hseen | ⟨hlt, u, hu, rfl⟩)
        · exact .inl hseen
        · exact .inr ⟨hlt, u, .tail _ hu, rfl⟩
      · rintro (hseen | ⟨hlt, u, hu, rfl⟩)
        · exact .inl hseen
        · rcases List.mem_cons.mp hu with rfl | hu'
          · exact absurd rfl heq
          · exact .inr ⟨hlt, u, hu', rfl⟩

/-- Slice range indexing `order[start..end]` yields `order.val.extract start.val end_.val`. -/
private theorem slice_index_range_val {α : Type} {order s : Slice α} {start end_ : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α)
      order { start := start, «end» := end_ } = Result.ok s) :
    start.val ≤ end_.val ∧ end_.val ≤ order.val.length ∧
      s.val = (order.val.drop start.val).take (end_.val - start.val) := by
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
    core.slice.index.SliceIndexRangeUsizeSlice.index at h
  dsimp only at h
  split at h
  · rename_i hle
    cases Result.ok_injective h
    refine ⟨hle.1, hle.2, ?_⟩
    simp [List.slice, List.take_drop]
  · simp at h

/-- Outer loop of `parse::covered_indices` (`parse.rs:2641-2650`): when returning `true`, every
entry marked `true` in `seen'` was either already `true` in `seen` or equals `order[p]` for some
range `(start, end_) ∈ sliceRest iter` with `start ≤ p < end_ ≤ order.length`. -/
theorem covered_indices_outer_spec (order : Slice Usize) :
    ∀ (iter : core.slice.iter.Iter (Usize × Usize)) (seen seen' : Slice Bool),
      parse.covered_indices_loop0 order iter seen = Result.ok (true, seen') →
      seen'.val.length = seen.val.length ∧
      (∀ idx : Nat, seen'.val[idx]? = some true ↔
        seen.val[idx]? = some true ∨
        (idx < seen.val.length ∧
          ∃ r ∈ sliceRest iter,
            r.1.val ≤ r.2.val ∧ r.2.val ≤ order.val.length ∧
            ∃ p, r.1.val ≤ p ∧ p < r.2.val ∧
              ∃ u, order.val[p]? = some u ∧ u.val = idx)) := by
  partial_induct parse.covered_indices_loop0
  intro loop ih iter seen seen' h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases hr : sliceRest iter with
  | nil =>
    rw [hr] at ho; subst ho
    cases Result.ok_injective h
    exact ⟨rfl, fun idx => by simp⟩
  | cons seg rest =>
    rw [hr] at ho hrest
    simp only [List.head?_cons] at ho
    simp only [List.tail_cons] at hrest
    subst ho
    rcases seg with ⟨st, en⟩
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · cases Result.ok_injective h
    split at h
    · cases Result.ok_injective h
    obtain ⟨sub, hsub, h⟩ := bind_eq_ok h
    obtain ⟨hst_le, hen_le, hsub_val⟩ := slice_index_range_val hsub
    obtain ⟨iter2, hiter2, h⟩ := bind_eq_ok h
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter2
    cases Result.ok_injective hiter2
    obtain ⟨seen1, hinner, h⟩ := bind_eq_ok h
    obtain ⟨hlen1, hiff1⟩ := covered_indices_inner_spec _ seen seen1 hinner
    obtain ⟨hlen2, hiff2⟩ := ih iter1 seen1 seen' h
    rw [hlen1] at hlen2
    rw [hrest, hlen1] at hiff2
    refine ⟨hlen2, fun idx => ?_⟩
    rw [hiff2 idx, hiff1 idx]
    have hmem_sub : ∀ u : Usize,
        u ∈ sliceRest { slice := sub, i := 0 } ↔
        ∃ p, st.val ≤ p ∧ p < en.val ∧ order.val[p]? = some u := by
      intro u
      simp only [sliceRest, List.drop_zero, hsub_val, List.mem_iff_getElem?]
      constructor
      · rintro ⟨j, hj⟩
        have hjl : j < en.val - st.val := by
          by_contra hge
          rw [List.getElem?_eq_none (by simp; omega)] at hj
          cases hj
        rw [List.getElem?_take_of_lt hjl, List.getElem?_drop] at hj
        exact ⟨st.val + j, by omega, by omega, hj⟩
      · rintro ⟨p, hlo, hhi, hp⟩
        refine ⟨p - st.val, ?_⟩
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
        have heq : st.val + (p - st.val) = p := by omega
        rwa [heq]
    constructor
    · rintro ((hseen | ⟨hlt, u, hu, rfl⟩) | ⟨hlt, r, hr', h1, h2, p, hp1, hp2, u, hpu, rfl⟩)
      · exact .inl hseen
      · obtain ⟨p, hp1, hp2, hpu⟩ := (hmem_sub u).mp hu
        exact .inr ⟨hlt, (st, en), .head _, hst_le, hen_le, p, hp1, hp2, u, hpu, rfl⟩
      · exact .inr ⟨hlt, r, .tail _ hr', h1, h2, p, hp1, hp2, u, hpu, rfl⟩
    · rintro (hseen | ⟨hlt, r, hr', h1, h2, p, hp1, hp2, u, hpu, rfl⟩)
      · exact .inl (.inl hseen)
      · rcases List.mem_cons.mp hr' with rfl | hr''
        · exact .inl (.inr ⟨hlt, u, (hmem_sub u).mpr ⟨p, hp1, hp2, hpu⟩, rfl⟩)
        · exact .inr ⟨hlt, r, hr'', h1, h2, p, hp1, hp2, u, hpu, rfl⟩

/-- `parse::covered_indices` (`parse.rs:2640-2650`) returning `true` characterizes `seen'`
exactly in terms of `seen` and the worker-covered ranges in `covered`. -/
theorem covered_indices_spec {order : Slice Usize} {covered : Slice (Usize × Usize)}
    {seen seen' : Slice Bool}
    (h : parse.covered_indices order covered seen = Result.ok (true, seen')) :
    seen'.val.length = seen.val.length ∧
    (∀ idx : Nat, seen'.val[idx]? = some true ↔
      seen.val[idx]? = some true ∨
      (idx < seen.val.length ∧
        ∃ r ∈ covered.val,
          r.1.val ≤ r.2.val ∧ r.2.val ≤ order.val.length ∧
          ∃ p, r.1.val ≤ p ∧ p < r.2.val ∧
            ∃ u, order.val[p]? = some u ∧ u.val = idx)) := by
  unfold parse.covered_indices at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  simpa [sliceRest] using covered_indices_outer_spec order _ seen seen' h

/-- Dual of `Iter.any_false`: `StdModel.all` with a stateless predicate answering `true` only on
elements satisfying `Q` returns `true` only when every remaining element satisfies `Q`. -/
theorem all_true {I P T : Type} {it : core.iter.traits.iterator.Iterator I T} {rest : I → List T}
    (hit : NextPops it.next rest) {pred : core.ops.function.FnMut P T Bool} {Q : T → Prop} {p0 : P}
    (hq : ∀ x b p', pred.call_mut p0 x = Result.ok (b, p') → p' = p0 ∧ (b = true → Q x)) :
    ∀ (self : I) (p : P) (r : I), StdModel.all it pred self p = Result.ok (true, r) → p = p0 →
      ∀ x ∈ rest self, Q x := by
  partial_induct StdModel.all
  intro loop ih self p r h hp x hx
  subst hp
  beta_reduce at h
  obtain ⟨⟨item, self1⟩, hn, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := hit _ _ _ hn
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases hr : rest self with
  | nil => rw [hr] at hx; cases hx
  | cons y ys =>
    rw [hr] at ho hrest hx
    simp only [List.head?_cons] at ho
    subst ho
    simp only [List.tail_cons] at hrest
    dsimp only at h
    obtain ⟨⟨keep, p1⟩, hk, h⟩ := bind_eq_ok h
    obtain ⟨rfl, hQ⟩ := hq y keep p1 hk
    cases keep with
    | false => simp [Aeneas.Std.uncurry_apply_pair] at h
    | true =>
      simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hQ rfl
      · exact ih _ _ _ h rfl x (by rw [hrest]; exact hx)

/-- `parse::Input::settle_batch` loop (`parse.rs:1910-1924`): returning `(earliest = none,
panic = none)` guarantees that:
1. every dispatched worker in `iter` returned `.Ok (.Ok (), store, lr, pan, covered)` (zero
   panics and zero checking errors), and
2. every index `idx` marked `true` in `seen'` was either already `true` in `seen` or lies in
   `pb.order[r.1..r.2]` for some dispatched worker's `covered` range whose `Handle.wait` returned
   `.Ok (.Ok (), ...)`. -/
theorem settle_batch_loop_ok (batch : Option parse.PendingBatch) :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (t : term.Terms)
      (b : Bool) (v : alloc.vec.Vec nbe.Store)
      (seen : alloc.vec.Vec Bool)
      (earliest panic1 : Option (Usize × (error_ast.Error error.Diagnostic)))
      (t' : term.Terms) (b' : Bool) (v' : alloc.vec.Vec nbe.Store)
      (seen' : alloc.vec.Vec Bool),
      parse.Input.settle_batch_loop iter t b v batch seen earliest panic1 =
        Result.ok (t', b', v', seen', none, none) →
      earliest = none ∧ panic1 = none ∧
      seen'.val.length = seen.val.length ∧
      (∀ d ∈ iter.val, ∃ store lr pan covered,
        parse.checkers.Handle.wait d.handle = Result.ok (.Ok (.Ok (), store, lr, pan, covered))) ∧
      (∀ idx : Nat, seen'.val[idx]? = some true →
        seen.val[idx]? = some true ∨
        ∃ pb, batch = some pb ∧
          ∃ d ∈ iter.val, ∃ store lr pan covered,
            parse.checkers.Handle.wait d.handle = Result.ok (.Ok (.Ok (), store, lr, pan, covered)) ∧
            ∃ r ∈ covered.val,
              r.1.val ≤ r.2.val ∧ r.2.val ≤ pb.order.val.length ∧
              ∃ p, r.1.val ≤ p ∧ p < r.2.val ∧
                ∃ u, pb.order.val[p]? = some u ∧ u.val = idx) := by
  partial_induct parse.Input.settle_batch_loop
  intro loop ih iter t b v seen earliest panic1 t' b' v' seen' h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases intoIter_next_cases hnext with ⟨rfl, hemp⟩ | ⟨d, rfl, hcons⟩
  · simp only at h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨-, -, -, rfl, rfl, rfl⟩ := hinj
    refine ⟨rfl, rfl, rfl, ?_, fun idx hidx => .inl hidx⟩
    intro d hd; rw [hemp] at hd; cases hd
  · simp only at h
    obtain ⟨rwait, hwait, h⟩ := bind_eq_ok h
    obtain ⟨received, hrec, h⟩ := bind_eq_ok h
    obtain ⟨t1, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨failure, maybe_store, lr, lost, covered⟩, hsettle, h⟩ := bind_eq_ok h
    obtain ⟨v1, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨earliest1, panic2⟩, hfail, h⟩ := bind_eq_ok h
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    obtain ⟨pb, hpb, h⟩ := bind_eq_ok h
    have hbatch : batch = some pb := by
      unfold core.option.Option.as_ref at ho1
      cases Result.ok_injective ho1
      unfold core.option.Option.expect at hpb
      cases batch with
      | none => simp at hpb
      | some pb' => cases Result.ok_injective hpb; rfl
    simp only [lift, alloc.sync.Arc.deref, alloc.vec.Vec.deref_mut,
      Aeneas.Std.uncurry_apply_pair, bind_ok] at h
    obtain ⟨⟨b1, s3⟩, hcov, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases b1 with
    | false => simp [massert] at h
    | true =>
      simp only [massert, ↓reduceIte, bind_ok] at h
      obtain ⟨he1, hp2, hlen_tail, hworkers_tail, hseen_tail⟩ := ih iter1 t1 _ v1
        { slice := s3 } earliest1 panic2 t' b' v' seen' h
      -- From `earliest1 = none ∧ panic2 = none`, `failure` must be `none` (since `keep_earliest`
      -- always returns `some _`).
      have hfail_none : failure = none ∧ earliest = none ∧ panic1 = none := by
        cases failure with
        | none =>
          cases Result.ok_injective hfail
          exact ⟨rfl, he1, hp2⟩
        | some f1 =>
          obtain ⟨⟨p3, back⟩, hif, hfail1⟩ := bind_eq_ok hfail
          simp only [Aeneas.Std.uncurry_apply_pair] at hfail1
          obtain ⟨p4, hke, hfail2⟩ := bind_eq_ok hfail1
          obtain ⟨best, rfl, -, -⟩ := keep_earliest_spec hke
          cases lost with
          | true =>
            simp only [↓reduceIte] at hif
            cases Result.ok_injective hif
            cases Result.ok_injective hfail2
            cases hp2
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hif
            cases Result.ok_injective hif
            cases Result.ok_injective hfail2
            cases he1
      obtain ⟨rfl, rfl, rfl⟩ := hfail_none
      obtain ⟨store, hrec_eq, _⟩ := settle_worker_outcome_ok hsettle
      have hwait_ok : parse.checkers.Handle.wait d.handle =
          Result.ok (.Ok (.Ok (), store, lr, lost, covered)) := by
        unfold core.result.Result.ok at hrec
        cases rwait with
        | Ok res =>
          cases Result.ok_injective hrec
          cases hrec_eq
          exact hwait
        | Err _ =>
          cases Result.ok_injective hrec
          cases hrec_eq
      obtain ⟨hlen_cov, hiff_cov⟩ := covered_indices_spec hcov
      simp only [alloc.vec.Vec.deref, Slice.from_val] at hlen_cov hiff_cov
      refine ⟨rfl, rfl, hlen_tail.trans hlen_cov, ?_, ?_⟩
      · intro d' hd'
        rw [hcons] at hd'
        rcases List.mem_cons.mp hd' with rfl | hd''
        · exact ⟨store, lr, lost, covered, hwait_ok⟩
        · exact hworkers_tail d' hd''
      · intro idx hidx
        rcases hseen_tail idx hidx with hs3 | ⟨pb', hpb', d', hd', st', lr', pan', cov', hw', hr'⟩
        · rcases (hiff_cov idx).mp hs3 with hseen0 | ⟨_, r, hr, h1, h2, p, hp1, hp2, u, hpu, rfl⟩
          · exact .inl hseen0
          · exact .inr ⟨pb, hbatch, d, by rw [hcons]; exact .head _, store, lr, lost, covered,
              hwait_ok, r, hr, h1, h2, p, hp1, hp2, u, hpu, rfl⟩
        · exact .inr ⟨pb', hpb', d', by rw [hcons]; exact .tail _ hd', st', lr', pan', cov', hw', hr'⟩

private theorem retire_snapshot_framing {e e' : env.Environment} {lease : env.SnapshotLease}
    (h : env.Environment.retire_snapshot e lease = Result.ok e') :
    e'.decls = e.decls ∧ e'.name_map = e.name_map ∧ e'.checking_cache = e.checking_cache := by
  unfold env.Environment.retire_snapshot at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl⟩

/-- **Batch settlement soundness (`parse::Input::settle_batch`, `parse.rs:1904-1946`):**
assuming only that `Result::map_err` on `.Ok` preserves `.Ok` (so an `Err` verdict cannot be turned
into `Ok`), whenever `settle_batch` returns `.Ok ()` on a pending batch `pb`:
1. every dispatched worker in `self.pending` returned `.Ok (.Ok (), ...)`,
2. **every job index `idx < pb.jobs.val.length`** was covered by some dispatched worker's
   `covered` range in `pb.order`, and
3. `inp'` preserves `jobs`, `transaction_failed`, `views`, `transaction`, clears `pending` and
   `pending_batch`, and retires `pb.snapshot` on `inp.env` (preserving `env.decls`, `env.name_map`,
   and `env.checking_cache`). -/
theorem settle_batch_ok {inp inp' : parse.Input} {pb : parse.PendingBatch}
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    (hpb : inp.pending_batch = some pb)
    (h : parse.Input.settle_batch inp = Result.ok (.Ok (), inp')) :
    (∀ d ∈ inp.pending.val, ∃ store lr pan covered,
      parse.checkers.Handle.wait d.handle = Result.ok (.Ok (.Ok (), store, lr, pan, covered))) ∧
    (∀ idx : Nat, idx < pb.jobs.val.length →
      ∃ d ∈ inp.pending.val, ∃ store lr pan covered,
        parse.checkers.Handle.wait d.handle = Result.ok (.Ok (.Ok (), store, lr, pan, covered)) ∧
        ∃ r ∈ covered.val,
          r.1.val ≤ r.2.val ∧ r.2.val ≤ pb.order.val.length ∧
          ∃ p, r.1.val ≤ p ∧ p < r.2.val ∧
            ∃ u, pb.order.val[p]? = some u ∧ u.val = idx) ∧
    inp'.pending.val = [] ∧
    inp'.pending_batch = none ∧
    inp'.jobs = inp.jobs ∧
    inp'.transaction_failed = inp.transaction_failed ∧
    inp'.views = inp.views ∧
    inp'.transaction = inp.transaction ∧
    env.Environment.retire_snapshot inp.env pb.snapshot = Result.ok inp'.env ∧
    inp'.env.decls = inp.env.decls ∧
    inp'.env.name_map = inp.env.name_map ∧
    inp'.env.checking_cache = inp.env.checking_cache := by
  unfold parse.Input.settle_batch at h
  simp only [core.option.Option.take, hpb, Aeneas.Std.uncurry_apply_pair,
    core.option.Option.as_ref, core.option.Option.map_or,
    parse.Input.settle_batch.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0PendingBatchUsize.call_once,
    lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨seen0, hseen0, h⟩ := bind_eq_ok h
  obtain ⟨⟨v, v1⟩, htake, h⟩ := bind_eq_ok h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  obtain ⟨⟨t1, b1, v2, seen1, earliest, panic1⟩, hloop, h⟩ := bind_eq_ok h
  obtain ⟨⟨self1, batch1, verdict⟩, hmatch, h⟩ := bind_eq_ok h
  -- Extract `verdict = .Ok ()` from the final `map_err` call
  have hver : verdict = .Ok () := by
    cases batch1 with
    | none =>
      obtain ⟨⟨r, c⟩, hme, h⟩ := bind_eq_ok h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, -⟩ := hinj
      exact hMapErrOk verdict _ _ hme
    | some batch2 =>
      obtain ⟨self2, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨r, c⟩, hme, h⟩ := bind_eq_ok h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, -⟩ := hinj
      exact hMapErrOk verdict _ _ hme
  subst hver
  -- Only `panic1 = none ∧ earliest = none` can produce `verdict = .Ok ()`
  have hnp : panic1 = none ∧ earliest = none := by
    cases panic1 with
    | some _ => cases Result.ok_injective hmatch
    | none =>
      cases earliest with
      | some _ =>
        obtain ⟨⟨_, _, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
        cases Result.ok_injective hmatch
      | none => exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hnp
  -- Extract `all` check on `seen1` and `self1` / `batch1`
  simp only at hmatch
  obtain ⟨it1, hit1, hmatch⟩ := bind_eq_ok hmatch
  unfold core.slice.Slice.iter at hit1
  cases Result.ok_injective hit1
  obtain ⟨⟨ball, _⟩, hall, hmatch⟩ := bind_eq_ok hmatch
  cases ball with
  | false => simp [massert] at hmatch
  | true =>
    simp only [Aeneas.Std.uncurry_apply_pair, massert, ↓reduceIte, bind_ok] at hmatch
    have hmInj := Result.ok_injective hmatch
    simp only [Prod.mk.injEq] at hmInj
    obtain ⟨rfl, rfl, -⟩ := hmInj
    -- Unpack final `release_batch` + `map_err` for `inp'` framing
    obtain ⟨self2, hrel, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, c⟩, _, h⟩ := bind_eq_ok h
    have houtInj := Result.ok_injective h
    simp only [Prod.mk.injEq] at houtInj
    obtain ⟨-, rfl⟩ := houtInj
    unfold parse.Input.release_batch at hrel
    simp only [core.mem.drop, bind_ok] at hrel
    obtain ⟨eRet, hret, hrel⟩ := bind_eq_ok hrel
    cases Result.ok_injective hrel
    obtain ⟨hdecls, hnmap, hcache⟩ := retire_snapshot_framing hret
    -- Unpack `v1.val = []` and `iter.val = inp.pending.val`
    have hv1_iter : v1.val = [] ∧ iter.val = inp.pending.val := by
      unfold core.mem.take at htake
      simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at htake
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htake)
      unfold alloc.vec.IntoIteratorVec.into_iter at hiter
      cases Result.ok_injective hiter
      exact ⟨rfl, rfl⟩
    have hall_true : ∀ x ∈ seen1.val, x = true := by
      have hspec := all_true slice_pops
        (pred := parse.Input.settle_batch.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0BoolBool)
        (Q := fun b => b = true) (p0 := ())
        (fun x b p' h => by
          unfold parse.Input.settle_batch.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0BoolBool
            parse.Input.settle_batch.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0BoolBool.call_mut at h
          have hinj := Result.ok_injective h
          simp only [Prod.mk.injEq] at hinj
          obtain ⟨rfl, -⟩ := hinj
          exact ⟨rfl, id⟩)
        _ () _ hall rfl
      simpa [sliceRest, alloc.vec.Vec.deref] using hspec
    have hseen0_val : seen0.val = List.replicate pb.jobs.val.length false := by
      have hsp := alloc.vec.from_elem_spec core.clone.CloneBool false (alloc.vec.Vec.len pb.jobs) rfl
      rw [hseen0, WP.spec_ok] at hsp
      simpa [alloc.vec.Vec.len] using hsp.1
    obtain ⟨-, -, hlen_seen, hworkers, hseen_spec⟩ :=
      settle_batch_loop_ok (some pb) iter inp.t inp.large_checking_release inp.stores
        seen0 none none t1 b1 v2 seen1 hloop
    rw [hv1_iter.2] at hworkers hseen_spec
    refine ⟨hworkers, ?_, hv1_iter.1, rfl, rfl, rfl, rfl, rfl, hret, hdecls, hnmap, hcache⟩
    intro idx hidx
    have hlen1 : seen1.val.length = pb.jobs.val.length := by
      rw [hlen_seen, hseen0_val, List.length_replicate]
    have hget_true : seen1.val[idx]? = some true := by
      have hlt : idx < seen1.val.length := by omega
      have hmem : seen1.val[idx] ∈ seen1.val := List.getElem_mem hlt
      rw [List.getElem?_eq_getElem hlt, hall_true _ hmem]
    rcases hseen_spec idx hget_true with h0 | ⟨pb', hpb', rest⟩
    · rw [hseen0_val, List.getElem?_replicate] at h0
      simp [hidx] at h0
    · cases hpb'
      exact rest

/-- Idle-batch framing for `parse::Input::settle_batch` when `inp.pending_batch = none`:
preserves `inp.env` identically (no snapshot retirement occurs), clears `pending`, and preserves
`jobs`, `transaction_failed`, `views`, and `transaction`. -/
theorem settle_batch_none_ok {inp inp' : parse.Input}
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    (hpb : inp.pending_batch = none)
    (h : parse.Input.settle_batch inp = Result.ok (.Ok (), inp')) :
    inp'.pending.val = [] ∧
    inp'.pending_batch = none ∧
    inp'.jobs = inp.jobs ∧
    inp'.transaction_failed = inp.transaction_failed ∧
    inp'.env = inp.env ∧
    inp'.views = inp.views ∧
    inp'.transaction = inp.transaction := by
  unfold parse.Input.settle_batch at h
  simp only [core.option.Option.take, hpb, Aeneas.Std.uncurry_apply_pair,
    core.option.Option.as_ref, core.option.Option.map_or, bind_ok] at h
  obtain ⟨seen0, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨v, v1⟩, htake, h⟩ := bind_eq_ok h
  obtain ⟨iter, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨t1, b1, v2, seen1, earliest, panic1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨self1, batch1, verdict⟩, hmatch, h⟩ := bind_eq_ok h
  have hver : verdict = .Ok () := by
    cases batch1 with
    | none =>
      obtain ⟨⟨r, c⟩, hme, h⟩ := bind_eq_ok h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, -⟩ := hinj
      exact hMapErrOk verdict _ _ hme
    | some batch2 =>
      obtain ⟨self2, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨r, c⟩, hme, h⟩ := bind_eq_ok h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, -⟩ := hinj
      exact hMapErrOk verdict _ _ hme
  subst hver
  have hnp : panic1 = none ∧ earliest = none := by
    cases panic1 with
    | some _ => cases Result.ok_injective hmatch
    | none =>
      cases earliest with
      | some _ => cases Result.ok_injective hmatch
      | none => exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hnp
  simp only at hmatch
  obtain ⟨it1, hit1, hmatch⟩ := bind_eq_ok hmatch
  unfold core.slice.Slice.iter at hit1
  cases Result.ok_injective hit1
  obtain ⟨⟨ball, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
  cases ball with
  | false => simp [massert] at hmatch
  | true =>
    simp only [Aeneas.Std.uncurry_apply_pair, massert, ↓reduceIte, bind_ok] at hmatch
    have hmInj := Result.ok_injective hmatch
    simp only [Prod.mk.injEq] at hmInj
    obtain ⟨rfl, rfl, -⟩ := hmInj
    obtain ⟨⟨r, c⟩, _, h⟩ := bind_eq_ok h
    have houtInj := Result.ok_injective h
    simp only [Prod.mk.injEq] at houtInj
    obtain ⟨-, rfl⟩ := houtInj
    have hv1 : v1.val = [] := by
      unfold core.mem.take at htake
      simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at htake
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htake)
      rfl
    exact ⟨hv1, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `parse::Input::finish` (`parse.rs:1894-1901`) delegates directly to `settle_batch` and restores
`inp.transaction_failed`, so returning `.Ok ()` on a pending batch `pb` yields the exact same
zero-panic, zero-error, 100%-coverage guarantee plus full `inp'` state framing. -/
theorem finish_ok {inp inp' : parse.Input} {pb : parse.PendingBatch}
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    (hpb : inp.pending_batch = some pb)
    (h : parse.Input.finish inp = Result.ok (.Ok (), inp')) :
    (∀ d ∈ inp.pending.val, ∃ store lr pan covered,
      parse.checkers.Handle.wait d.handle = Result.ok (.Ok (.Ok (), store, lr, pan, covered))) ∧
    (∀ idx : Nat, idx < pb.jobs.val.length →
      ∃ d ∈ inp.pending.val, ∃ store lr pan covered,
        parse.checkers.Handle.wait d.handle = Result.ok (.Ok (.Ok (), store, lr, pan, covered)) ∧
        ∃ r ∈ covered.val,
          r.1.val ≤ r.2.val ∧ r.2.val ≤ pb.order.val.length ∧
          ∃ p, r.1.val ≤ p ∧ p < r.2.val ∧
            ∃ u, pb.order.val[p]? = some u ∧ u.val = idx) ∧
    inp'.pending.val = [] ∧
    inp'.pending_batch = none ∧
    inp'.jobs = inp.jobs ∧
    inp'.transaction_failed = inp.transaction_failed ∧
    inp'.views = inp.views ∧
    inp'.transaction = inp.transaction ∧
    env.Environment.retire_snapshot inp.env pb.snapshot = Result.ok inp'.env ∧
    inp'.env.decls = inp.env.decls ∧
    inp'.env.name_map = inp.env.name_map ∧
    inp'.env.checking_cache = inp.env.checking_cache := by
  unfold parse.Input.finish at h
  simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨r, self1⟩, hset, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨rfl, rfl⟩ := hinj
  obtain ⟨hw, hcov, hp, hpb', hj, -, hv, htr, hret, hd, hnm, hc⟩ :=
    settle_batch_ok (inp := { inp with transaction_failed := true }) hMapErrOk hpb hset
  exact ⟨hw, hcov, hp, hpb', hj, rfl, hv, htr, hret, hd, hnm, hc⟩

/-- Idle-batch framing for `parse::Input::finish` when `inp.pending_batch = none`. -/
theorem finish_none_ok {inp inp' : parse.Input}
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    (hpb : inp.pending_batch = none)
    (h : parse.Input.finish inp = Result.ok (.Ok (), inp')) :
    inp'.pending.val = [] ∧
    inp'.pending_batch = none ∧
    inp'.jobs = inp.jobs ∧
    inp'.transaction_failed = inp.transaction_failed ∧
    inp'.env = inp.env ∧
    inp'.views = inp.views ∧
    inp'.transaction = inp.transaction := by
  unfold parse.Input.finish at h
  simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨r, self1⟩, hset, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨rfl, rfl⟩ := hinj
  obtain ⟨hp, hpb', hj, -, henv, hv, htr⟩ :=
    settle_batch_none_ok (inp := { inp with transaction_failed := true }) hMapErrOk hpb hset
  exact ⟨hp, hpb', hj, rfl, henv, hv, htr⟩

/-- **End-to-end batch-to-job checking bridge (`parse::Input::finish` + `worker_entry_ok`):**
combining `finish_ok` with worker-handle attribution (from `InHouseShellOps.poolRunAndWaitLaw`),
`catch_worker` attribution (`InHouseShellOps.catchWorkerLaw`), and a step invariant
`I : term.Terms → nbe.Store → Prop` holding at each worker's initial `(terms, st)` and preserved by
`parse::check_one`, whenever `finish` returns `.Ok ()` on a pending batch `pb`, **every job
`pb.jobs[idx]` (`idx < pb.jobs.val.length`)** passed `parse::check_one` with `.Ok ()` from a state
`(t0, st0)` satisfying `I t0 st0` (and therefore passed `nbe.Store.for_context`,
`builtins::validate = .Ok ()`, and `check::check_declaration = .Ok ()`). -/
theorem finish_workers_all_jobs_checked {inp inp' : parse.Input} {pb : parse.PendingBatch}
    (I : term.Terms → nbe.Store → Prop)
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hStep : ∀ (terms : term.Terms) (st : nbe.Store) (base : Usize × Usize),
      I terms st → term.Terms.checkpoint terms = Result.ok base →
      ∀ (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (job : parse.Job)
        (bud0 bud1 : parse.CheckingBudget),
        I t0 st0 → job ∈ pb.jobs.val →
        parse.check_one t0 pb.env st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) →
        I t1 st1)
    (hWorkers : ∀ d ∈ inp.pending.val, ∀ res,
      parse.checkers.Handle.wait d.handle = Result.ok (.Ok res) →
      ∃ (T0 : Type) (RangesInst : parse.Ranges T0) (terms : term.Terms) (st : nbe.Store)
        (ranges : T0) (okFlag : Bool),
        I terms st ∧
        parse.worker_entry RangesInst terms pb.env st pb.jobs.slice pb.order.slice ranges
          pb.store_budget = Result.ok (res, okFlag))
    (hpb : inp.pending_batch = some pb)
    (h : parse.Input.finish inp = Result.ok (.Ok (), inp')) :
    ∀ idx : Nat, idx < pb.jobs.val.length →
      ∃ (job : parse.Job) (terms0 : term.Terms) (stInit : nbe.Store)
        (t0 t1 : term.Terms) (st0 st1 : nbe.Store)
        (base : Usize × Usize) (bud0 bud1 : parse.CheckingBudget)
        (storeMid : nbe.Store) (tVal tChk : term.Terms) (stChk : nbe.Store),
        I terms0 stInit ∧
        term.Terms.checkpoint terms0 = Result.ok base ∧
        I t0 st0 ∧
        I t1 st1 ∧
        pb.jobs.val[idx]? = some job ∧
        parse.check_one t0 pb.env st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) ∧
        nbe.Store.for_context st0 job.context.generation = Result.ok storeMid ∧
        builtins.validate t0 pb.env job.context job.decl = Result.ok (.Ok (), tVal) ∧
        check.check_declaration tVal pb.env job.context storeMid job.decl job.value job.theorem
          job.limits = Result.ok (tChk, stChk, .Ok ()) := by
  have ⟨_, hcov, _⟩ := finish_ok hMapErrOk hpb h
  intro idx hidx
  obtain ⟨d, hd, store, lr, pan, covered, hwait, r, hr, h1, h2, p, hp1, hp2, u, hpu, hu_eq⟩ :=
    hcov idx hidx
  obtain ⟨T0, RangesInst, terms, st, ranges, okFlag, hIinit, hentry⟩ := hWorkers d hd _ hwait
  obtain ⟨base, orig_idx, job, t0, t1, st0, st1, bud0, bud1, hI0, hbase, hord, hjob, hco⟩ :=
    worker_entry_ok RangesInst hCatch I hIinit
      (fun base hbase => hStep terms st base hIinit hbase) hentry r p hr hp1 hp2
  have horig_eq : orig_idx = u := by
    have hord' : pb.order.val[p]? = some orig_idx := hord
    rw [hpu] at hord'
    exact (Option.some.inj hord').symm
  have hjob_idx : pb.jobs.val[idx]? = some job := by
    rw [← hu_eq, ← horig_eq]
    exact hjob
  have hI1 : I t1 st1 :=
    hStep terms st base hIinit hbase t0 t1 st0 st1 job bud0 bud1 hI0
      (List.mem_of_getElem? hjob_idx) hco
  obtain ⟨tChk, stChk, hcj⟩ := check_one_ok hco
  obtain ⟨storeMid, tVal, hfc, hval, hcd⟩ := check_job_ok hcj
  exact ⟨job, terms, st, t0, t1, st0, st1, base, bud0, bud1, storeMid, tVal, tChk, stChk,
    hIinit, hbase, hI0, hI1, hjob_idx, hco, hfc, hval, hcd⟩

/-- `parse::recheck_run` loop (`parse.rs:2666-2680`): threads a step invariant
`I : term.Terms → nbe.Store → Prop` across rechecked jobs; returning `none` certifies that every
unseen job index `orig_idx ≤ j < before` was checked by `parse::check_one` with `.Ok ()` from a
state `(t0, st0)` satisfying `I t0 st0`. -/
theorem recheck_run_loop_ok (state : parse.RecheckState) (before : Usize) (base : Usize × Usize)
    (I : term.Terms → nbe.Store → Prop) :
    ∀ (t : term.Terms) (s : nbe.Store) (pb : parse.PendingBatch)
      (progress : parse.Progress) (orig_idx : Usize)
      (s' : nbe.Store) (progress' : parse.Progress),
      I t s →
      (∀ (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (job : parse.Job)
        (bud0 bud1 : parse.CheckingBudget),
        I t0 st0 → job ∈ pb.jobs.val →
        parse.check_one t0 pb.env st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) →
        I t1 st1) →
      parse.recheck_run_loop state t s pb before base progress orig_idx =
        Result.ok (none, s', progress') →
      ∀ (j : Nat), orig_idx.val ≤ j → j < before.val →
        state.seen.val[j]? = some false →
        ∃ (job : parse.Job) (t0 t1 : term.Terms) (st0 st1 : nbe.Store)
          (bud0 bud1 : parse.CheckingBudget),
          I t0 st0 ∧
          pb.jobs.val[j]? = some job ∧
          parse.check_one t0 pb.env st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) := by
  partial_induct parse.recheck_run_loop
  intro loop ih t s pb progress orig_idx s' progress' hI hStep h j hlo hhi hfalse
  beta_reduce at h
  split at h
  · rename_i hlt
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    have hb_eq : state.seen.val[orig_idx.val]? = some b := Layered.Nbe.slice_index_usize_eq hb
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases s1 with
    | inr errPair =>
      cases Result.ok_injective h
      cases b with
      | true => simp only [↓reduceIte] at hs1; cases Result.ok_injective hs1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, lift, alloc.sync.Arc.deref, bind_ok] at hs1
        obtain ⟨job, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨⟨t1, st1, r⟩, cb⟩, _, hs1⟩ := bind_eq_ok hs1
        cases r with
        | Ok _ => cases Result.ok_injective hs1
        | Err _ => cases Result.ok_injective hs1
    | inl cont =>
      rcases cont with ⟨t2, s2, pb1, progress1⟩
      obtain ⟨next_idx, hadd, h⟩ := bind_eq_ok h
      have hnext_val : next_idx.val = orig_idx.val + 1 := by
        have hadd' : UScalar.add orig_idx 1#usize = Result.ok next_idx := hadd
        unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hadd'
        split at hadd'
        · cases Result.ok_injective hadd'; rfl
        · simp at hadd'
      have hStep2 : pb1 = pb ∧ I t2 s2 := by
        cases b with
        | true =>
          simp only [↓reduceIte] at hs1
          have hinj := Result.ok_injective hs1
          simp only [Sum.inl.injEq, Prod.mk.injEq] at hinj
          obtain ⟨rfl, rfl, rfl, -⟩ := hinj
          exact ⟨rfl, hI⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, lift, alloc.sync.Arc.deref, bind_ok] at hs1
          obtain ⟨job, hjob, hs1⟩ := bind_eq_ok hs1
          obtain ⟨⟨⟨t1, st1, r⟩, cb⟩, hco, hs1⟩ := bind_eq_ok hs1
          cases r with
          | Ok u =>
            cases u
            have hinj := Result.ok_injective hs1
            simp only [Sum.inl.injEq, Prod.mk.injEq] at hinj
            obtain ⟨rfl, rfl, rfl, -⟩ := hinj
            have hjob_eq : pb.jobs.val[orig_idx.val]? = some job := by
              unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice at hjob
              exact Layered.Nbe.slice_index_usize_eq hjob
            exact ⟨rfl, hStep t t1 s st1 job progress.budget cb hI
              (List.mem_of_getElem? hjob_eq) hco⟩
          | Err _ => cases Result.ok_injective hs1
      obtain ⟨hpb_eq, hI2⟩ := hStep2
      subst pb1
      by_cases hj : j = orig_idx.val
      · subst hj
        rw [hfalse] at hb_eq
        cases Option.some.inj hb_eq
        simp only [Bool.false_eq_true, ↓reduceIte, lift, alloc.sync.Arc.deref, bind_ok] at hs1
        obtain ⟨job, hjob, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨⟨t1, st1, r⟩, cb⟩, hco, hs1⟩ := bind_eq_ok hs1
        cases r with
        | Err _ => cases Result.ok_injective hs1
        | Ok u =>
          cases u
          have hjob_eq : pb.jobs.val[orig_idx.val]? = some job := by
            unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice at hjob
            exact Layered.Nbe.slice_index_usize_eq hjob
          exact ⟨job, t, t1, s, st1, progress.budget, cb, hI, hjob_eq, hco⟩
      · exact ih t2 s2 pb progress1 next_idx s' progress' hI2 hStep h j (by omega) hhi hfalse
  · rename_i hnlt
    have : ¬ orig_idx.val < before.val := by simpa using hnlt
    omega

/-- `parse::recheck_run` (`parse.rs:2664-2680`): threads step invariant `I` from
`(state.terms, state.store)`; returning `none` certifies every unseen job `< state.before` passed
`parse::check_one` with `.Ok ()` from a state `(t0, st0)` satisfying `I t0 st0`. -/
theorem recheck_run_ok {state : parse.RecheckState} {progress progress' : parse.Progress}
    {s' : nbe.Store}
    (I : term.Terms → nbe.Store → Prop)
    (hI : I state.terms state.store)
    (hStep : ∀ (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (job : parse.Job)
      (bud0 bud1 : parse.CheckingBudget),
      I t0 st0 → job ∈ state.batch.jobs.val →
      parse.check_one t0 state.batch.env st0 job state.base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) →
      I t1 st1)
    (h : parse.recheck_run state progress = Result.ok ((none, s'), progress')) :
    ∀ (j : Nat), j < state.before.val → state.seen.val[j]? = some false →
      ∃ (job : parse.Job) (t0 t1 : term.Terms) (st0 st1 : nbe.Store)
        (bud0 bud1 : parse.CheckingBudget),
        I t0 st0 ∧
        state.batch.jobs.val[j]? = some job ∧
        parse.check_one t0 state.batch.env st0 job state.base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) := by
  unfold parse.recheck_run at h
  obtain ⟨⟨o, s1, p1⟩, hloop, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hinj
  intro j hhi hfalse
  exact recheck_run_loop_ok state state.before state.base I state.terms state.store state.batch
    progress 0#usize s1 p1 hI hStep hloop j (Nat.zero_le _) hhi hfalse

/-! ### 3. Single-Step `WorldAgreesC` + `EnvWF` Preservation -/

/-- A checked kernel state pairing a physical world, generation context, footprint predicate, and
agreeing `LogicalWorld`. -/
structure CheckedWorld where
  W : World
  g : GenContextC
  K : U32 → Prop
  L : LogicalWorld

/-- Helper: lift `ExprDenotes` + `ExprProjTeleOK` + closed typing across a single `Env.Prefix` step. -/
private theorem lift_closed_expr_step {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : Metalean.Checker.Value.punitEnv.as ⟶ E₀.as}
    {pre₁ : Metalean.Checker.Value.punitEnv.as ⟶ E₁.as}
    {B₀ : BindingTable E₀ pre₀} {B₁ : BindingTable E₁ pre₁}
    {nodes₀ nodes₁ : Nat → Option expr_ast.Node}
    {srcLevels₀ srcLevels₁ : Nat → Option level_ast.Univ}
    {ps : List U32} {hnd : ps.Nodup} {e : U32} {e₀ T₀ : Expr ζ₀ ps.length 0}
    (stepPre : E₀.as ⟶ E₁.as)
    (hext : BindingTableExtends B₀ B₁ stepPre)
    (hndMono : ∀ k nd, nodes₀ k = some nd → nodes₁ k = some nd)
    (hlevMono : ∀ l u, srcLevels₀ l = some u → srcLevels₁ l = some u)
    (hD : ExprDenotes E₀ .all B₀ nodes₀ srcLevels₀ ps hnd .nil (fun _ => none) e e₀)
    (hP : ExprProjTeleOK E₀ B₀ nodes₀ e e₀)
    (hTy : E₀[.nil] ⊢ e₀ : T₀) :
    ExprDenotes E₁ .all B₁ nodes₁ srcLevels₁ ps hnd .nil (fun _ => none) e (e₀.map stepPre.sigs) ∧
    ExprProjTeleOK E₁ B₁ nodes₁ e (e₀.map stepPre.sigs) ∧
    (E₁[.nil] ⊢ e₀.map stepPre.sigs : T₀.map stepPre.sigs) :=
  ⟨exprDenotes_map_env hext hndMono hlevMono hD,
   exprProjTeleOK_map_env hext hndMono hP,
   hTy.map stepPre⟩

/-- **Single-step `Axiom` admission:**
given a checked safe declaration certificate in `L₀` (e.g. from
`check_declaration_default_metalean_sound` or `check_validated_metalean_sound`), admits
`E₁ = L₀.E.snoc (.axiom ty₀)` and preserves `EnvWF` and `WorldAgreesC` across the step. -/
theorem const_decl_step_axiom_sound {W₀ W₁ : World} {g₀ g₁ : GenContextC} {K₀ K₁ : U32 → Prop}
    {L₀ : LogicalWorld} {nNew : U32} {dNew : DeclInfo} {hndNew : dNew.params.Nodup} {occNew : Occurrence}
    {ty₀ : Expr L₀.ζ dNew.params.length 0} {u : Level dNew.params.length}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (hKind : dNew.kind = .Axiom)
    (htyD : ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels dNew.params hndNew .nil (fun _ => none) dNew.ty ty₀)
    (htyP : ExprProjTeleOK L₀.E L₀.B L₀.nodes dNew.ty ty₀)
    (htyTy : L₀.E[.nil] ⊢ ty₀ : .sort u)
    (nodes₁ : Nat → Option expr_ast.Node) (srcLevels₁ : Nat → Option level_ast.Univ)
    (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
    (B₁ : BindingTable (L₀.E.snoc (.axiom ty₀)) L₀.pre.step)
    (hext : BindingTableExtends L₀.B B₁ (.step .refl))
    (hndMono : ∀ e nd, L₀.nodes e = some nd → nodes₁ e = some nd)
    (hlevMono : ∀ l v, L₀.srcLevels l = some v → srcLevels₁ l = some v)
    (hdecInj : ∀ {ι : IndSig} (η : Head L₀.ζ (.inductive ι))
      (dec₁ : IndBlockDecor (L₀.E.snoc (.axiom ty₀)) (η.map (.step .refl))),
      B₁.indDecor (η.map (.step .refl)) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
    (hcoNew : B₁.coord occNew = some (.const .axiom dNew.params.length .here))
    (hDeclNew : ∀ n d occ, W₁.decl n = some d → B₁.resolve n = some occ →
      (W₀.decl n = some d ∧ L₀.B.resolve n = some occ) ∨ (n = nNew ∧ d = dNew ∧ occ = occNew))
    (hResolveSafe : ∀ n occ, B₁.resolve n = some occ → ∃ d, W₁.decl n = some d ∧ d.Safe)
    (hResolvesFoot : ∀ n d, CFootprint W₁ g₁ K₁ n → W₁.decl n = some d → d.Safe →
      ∃ occ, B₁.resolve n = some occ)
    (hSpellings : ∀ sp ∈ fixedSpellings,
      match g₁.resolve sp with
      | none => B₁.support sp = none
      | some n =>
        match W₁.decl n with
        | some d =>
          if d.unsafe_ = false ∧ d.partial_ = false then
            ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
          else B₁.support sp = none
        | none => B₁.support sp = none)
    (hKnown : GenKnownMatch W₁ g₁)
    (hNodesAgree : ∀ e nd, W₁.node e = some nd → nodes₁ e.val = some nd)
    (hNodesAgreeInv : ∀ e nd, nodes₁ e.val = some nd → W₁.node e = some nd)
    (hSrcLevels : ∀ l v, W₁.srcLevel l = some v → srcLevels₁ l.val = some v)
    (hLevels : ∀ l v, W₁.level l = some v → RawUnivEval srcLevels₁ l v)
    (hReservedStep :
      (∀ n d, g₁.resolve `Nat = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Nat.zero = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat.zero = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Nat.succ = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat.succ = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Bool = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Bool = some n ∧ W₀.decl n = some d) ∧
      (∀ ofL : Expr (L₀.ζ.snoc (.const .axiom dNew.params.length)) 0 0,
        litC (L₀.E.snoc (.axiom ty₀)) B₁ `String.ofList List.nil = some ofL →
        (∃ ofL₀ : Expr L₀.ζ 0 0, litC L₀.E L₀.B `String.ofList List.nil = some ofL₀ ∧
          ofL = ofL₀.map (.step .refl)) ∨
        (∃ strT A : Expr (L₀.ζ.snoc (.const .axiom dNew.params.length)) 0 0,
          litC (L₀.E.snoc (.axiom ty₀)) B₁ `String List.nil = some strT ∧
          ((L₀.E.snoc (.axiom ty₀))[.nil] ⊢ ofL : .forallE A strT.wk))))
    (hNatStep : ∀ cname op x y r occ rc,
      W₁.ClassIs cname .Definition → W₁.natOp cname = some op → W₁.authorized cname →
      NativeResult W₁ op x y r → B₁.resolve cname = some occ → B₁.coord occ = some rc →
      ∃ rc₀, W₀.ClassIs cname .Definition ∧ W₀.natOp cname = some op ∧ W₀.authorized cname ∧
        NativeResult W₀ op x y r ∧ L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧
        rc = rc₀.map (.step .refl))
    (hPropProj : PropProjMotiveOK (LogicalWorld.mk _ (L₀.E.snoc (.axiom ty₀))
      (.snoc L₀.hE (.axiom ⟨u, htyTy⟩))
      L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁)) :
    let hE₁ : EnvWF (L₀.E.snoc (.axiom ty₀)) := .snoc L₀.hE (.axiom ⟨u, htyTy⟩)
    let L₁ : LogicalWorld := LogicalWorld.mk _ (L₀.E.snoc (.axiom ty₀))
      hE₁ L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁
    WorldAgreesC W₁ g₁ K₁ L₁ := by
  have hE₁ : EnvWF (L₀.E.snoc (.axiom ty₀)) := .snoc L₀.hE (.axiom ⟨u, htyTy⟩)
  let L₁ : LogicalWorld := LogicalWorld.mk _ (L₀.E.snoc (.axiom ty₀))
    hE₁ L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁
  have hNew : RowReadsAsC L₁ dNew occNew := by
    have ⟨htyD₁, htyP₁, htyTy₁⟩ :=
      lift_closed_expr_step (E₁ := L₀.E.snoc (.axiom ty₀)) (B₁ := B₁) (.step .refl) hext
        hndMono hlevMono htyD htyP htyTy
    exact rowReadsAsC_new_axiom (hnd := hndNew) hKind hcoNew htyD₁ htyP₁ htyTy₁
  have hCtorKind := ctorCoordKind_lift_step (W₁ := W₁) (L₁ := L₁) hL₀ (.step .refl) hext
    (fun n d occ ι η sSort c hd hres hco => by
      rcases hDeclNew n d occ hd hres with ⟨hd0, hres0⟩ | ⟨rfl, rfl, rfl⟩
      · obtain ⟨rc₀, _, _, _, hco0, _⟩ := hL₀.declSound n d occ hd0 hres0
        exact .inl ⟨hd0, hres0, rc₀, hco0⟩
      · rw [hcoNew] at hco; cases hco)
  refine worldAgrees_extend_step hL₀ (.step .refl) hext hndMono hlevMono hdecInj
    (fun n d occ hd hres => by
      rcases hDeclNew n d occ hd hres with hOld | ⟨rfl, rfl, rfl⟩
      · exact .inl hOld
      · exact .inr hNew)
    hResolveSafe hResolvesFoot hSpellings hKnown hNodesAgree hNodesAgreeInv
    hCtorKind hSrcLevels hLevels ?_ ?_ hPropProj
  · exact reservedBuiltins_lift_step (L₁ := L₁) hL₀ (.step .refl) hext
      (fun n d hg hd hs => let h := hReservedStep.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.2.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      hReservedStep.2.2.2.2
  · exact nativeSound_lift_step (L₁ := L₁) hL₀ (.step .refl) hext
      (fun cname op x y r occ rc h1 h2 h3 h4 h5 h6 =>
        .inl (hNatStep cname op x y r occ rc h1 h2 h3 h4 h5 h6))

/-- **Single-step `Opaque` (including `Theorem`) admission:**
admits `E₁ = L₀.E.snoc (.opaque ty₀)` from a checked type and value derivation and preserves
`EnvWF` and `WorldAgreesC` across the step. -/
theorem const_decl_step_opaque_sound {W₀ W₁ : World} {g₀ g₁ : GenContextC} {K₀ K₁ : U32 → Prop}
    {L₀ : LogicalWorld} {nNew : U32} {dNew : DeclInfo} {hndNew : dNew.params.Nodup} {occNew : Occurrence}
    {ty₀ v₀ : Expr L₀.ζ dNew.params.length 0} {u : Level dNew.params.length}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (hKind : dNew.kind = .Opaque)
    (htyD : ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels dNew.params hndNew .nil (fun _ => none) dNew.ty ty₀)
    (htyP : ExprProjTeleOK L₀.E L₀.B L₀.nodes dNew.ty ty₀)
    (htyTy : L₀.E[.nil] ⊢ ty₀ : .sort u)
    (hvTy : L₀.E[.nil] ⊢ v₀ : ty₀)
    (nodes₁ : Nat → Option expr_ast.Node) (srcLevels₁ : Nat → Option level_ast.Univ)
    (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
    (B₁ : BindingTable (L₀.E.snoc (.opaque ty₀)) L₀.pre.step)
    (hext : BindingTableExtends L₀.B B₁ (.step .refl))
    (hndMono : ∀ e nd, L₀.nodes e = some nd → nodes₁ e = some nd)
    (hlevMono : ∀ l v, L₀.srcLevels l = some v → srcLevels₁ l = some v)
    (hdecInj : ∀ {ι : IndSig} (η : Head L₀.ζ (.inductive ι))
      (dec₁ : IndBlockDecor (L₀.E.snoc (.opaque ty₀)) (η.map (.step .refl))),
      B₁.indDecor (η.map (.step .refl)) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
    (hcoNew : B₁.coord occNew = some (.const .opaque dNew.params.length .here))
    (hDeclNew : ∀ n d occ, W₁.decl n = some d → B₁.resolve n = some occ →
      (W₀.decl n = some d ∧ L₀.B.resolve n = some occ) ∨ (n = nNew ∧ d = dNew ∧ occ = occNew))
    (hResolveSafe : ∀ n occ, B₁.resolve n = some occ → ∃ d, W₁.decl n = some d ∧ d.Safe)
    (hResolvesFoot : ∀ n d, CFootprint W₁ g₁ K₁ n → W₁.decl n = some d → d.Safe →
      ∃ occ, B₁.resolve n = some occ)
    (hSpellings : ∀ sp ∈ fixedSpellings,
      match g₁.resolve sp with
      | none => B₁.support sp = none
      | some n =>
        match W₁.decl n with
        | some d =>
          if d.unsafe_ = false ∧ d.partial_ = false then
            ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
          else B₁.support sp = none
        | none => B₁.support sp = none)
    (hKnown : GenKnownMatch W₁ g₁)
    (hNodesAgree : ∀ e nd, W₁.node e = some nd → nodes₁ e.val = some nd)
    (hNodesAgreeInv : ∀ e nd, nodes₁ e.val = some nd → W₁.node e = some nd)
    (hSrcLevels : ∀ l v, W₁.srcLevel l = some v → srcLevels₁ l.val = some v)
    (hLevels : ∀ l v, W₁.level l = some v → RawUnivEval srcLevels₁ l v)
    (hReservedStep :
      (∀ n d, g₁.resolve `Nat = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Nat.zero = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat.zero = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Nat.succ = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat.succ = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Bool = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Bool = some n ∧ W₀.decl n = some d) ∧
      (∀ ofL : Expr (L₀.ζ.snoc (.const .opaque dNew.params.length)) 0 0,
        litC (L₀.E.snoc (.opaque ty₀)) B₁ `String.ofList List.nil = some ofL →
        (∃ ofL₀ : Expr L₀.ζ 0 0, litC L₀.E L₀.B `String.ofList List.nil = some ofL₀ ∧
          ofL = ofL₀.map (.step .refl)) ∨
        (∃ strT A : Expr (L₀.ζ.snoc (.const .opaque dNew.params.length)) 0 0,
          litC (L₀.E.snoc (.opaque ty₀)) B₁ `String List.nil = some strT ∧
          ((L₀.E.snoc (.opaque ty₀))[.nil] ⊢ ofL : .forallE A strT.wk))))
    (hNatStep : ∀ cname op x y r occ rc,
      W₁.ClassIs cname .Definition → W₁.natOp cname = some op → W₁.authorized cname →
      NativeResult W₁ op x y r → B₁.resolve cname = some occ → B₁.coord occ = some rc →
      ∃ rc₀, W₀.ClassIs cname .Definition ∧ W₀.natOp cname = some op ∧ W₀.authorized cname ∧
        NativeResult W₀ op x y r ∧ L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧
        rc = rc₀.map (.step .refl))
    (hPropProj : PropProjMotiveOK (LogicalWorld.mk _ (L₀.E.snoc (.opaque ty₀))
      (.snoc L₀.hE (.opaque hvTy ⟨u, htyTy⟩))
      L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁)) :
    let hE₁ : EnvWF (L₀.E.snoc (.opaque ty₀)) := .snoc L₀.hE (.opaque hvTy ⟨u, htyTy⟩)
    let L₁ : LogicalWorld := LogicalWorld.mk _ (L₀.E.snoc (.opaque ty₀))
      hE₁ L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁
    WorldAgreesC W₁ g₁ K₁ L₁ := by
  have hE₁ : EnvWF (L₀.E.snoc (.opaque ty₀)) := .snoc L₀.hE (.opaque hvTy ⟨u, htyTy⟩)
  let L₁ : LogicalWorld := LogicalWorld.mk _ (L₀.E.snoc (.opaque ty₀))
    hE₁ L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁
  have hNew : RowReadsAsC L₁ dNew occNew := by
    have ⟨htyD₁, htyP₁, htyTy₁⟩ :=
      lift_closed_expr_step (E₁ := L₀.E.snoc (.opaque ty₀)) (B₁ := B₁) (.step .refl) hext
        hndMono hlevMono htyD htyP htyTy
    exact rowReadsAsC_new_opaque (hnd := hndNew) hKind hcoNew htyD₁ htyP₁ htyTy₁
  have hCtorKind := ctorCoordKind_lift_step (W₁ := W₁) (L₁ := L₁) hL₀ (.step .refl) hext
    (fun n d occ ι η sSort c hd hres hco => by
      rcases hDeclNew n d occ hd hres with ⟨hd0, hres0⟩ | ⟨rfl, rfl, rfl⟩
      · obtain ⟨rc₀, _, _, _, hco0, _⟩ := hL₀.declSound n d occ hd0 hres0
        exact .inl ⟨hd0, hres0, rc₀, hco0⟩
      · rw [hcoNew] at hco; cases hco)
  refine worldAgrees_extend_step hL₀ (.step .refl) hext hndMono hlevMono hdecInj
    (fun n d occ hd hres => by
      rcases hDeclNew n d occ hd hres with hOld | ⟨rfl, rfl, rfl⟩
      · exact .inl hOld
      · exact .inr hNew)
    hResolveSafe hResolvesFoot hSpellings hKnown hNodesAgree hNodesAgreeInv
    hCtorKind hSrcLevels hLevels ?_ ?_ hPropProj
  · exact reservedBuiltins_lift_step (L₁ := L₁) hL₀ (.step .refl) hext
      (fun n d hg hd hs => let h := hReservedStep.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.2.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      hReservedStep.2.2.2.2
  · exact nativeSound_lift_step (L₁ := L₁) hL₀ (.step .refl) hext
      (fun cname op x y r occ rc h1 h2 h3 h4 h5 h6 =>
        .inl (hNatStep cname op x y r occ rc h1 h2 h3 h4 h5 h6))

/-- **Single-step safe `Definition` admission (including authorized `Nat.*` native ops):**
admits `E₁ = L₀.E.snoc (.def ty₀ v₀)` from a checked type and body derivation, discharging
δ-unfolding via `rowReadsAsC_new_def` and allowing newly authorized `Nat.*` ops to be discharged
via `Layered.Nbe.Sound.nativeSound_of_all_natOpEq`. -/
theorem const_decl_step_def_sound {W₀ W₁ : World} {g₀ g₁ : GenContextC} {K₀ K₁ : U32 → Prop}
    {L₀ : LogicalWorld} {nNew : U32} {dNew : DeclInfo} {hndNew : dNew.params.Nodup} {occNew : Occurrence}
    {val : U32} {hints}
    {ty₀ v₀ : Expr L₀.ζ dNew.params.length 0} {u : Level dNew.params.length}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (hKind : dNew.kind = .Definition val hints)
    (htyD : ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels dNew.params hndNew .nil (fun _ => none) dNew.ty ty₀)
    (htyP : ExprProjTeleOK L₀.E L₀.B L₀.nodes dNew.ty ty₀)
    (htyTy : L₀.E[.nil] ⊢ ty₀ : .sort u)
    (hvD : ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels dNew.params hndNew .nil (fun _ => none) val v₀)
    (hvP : ExprProjTeleOK L₀.E L₀.B L₀.nodes val v₀)
    (hvTy : L₀.E[.nil] ⊢ v₀ : ty₀)
    (nodes₁ : Nat → Option expr_ast.Node) (srcLevels₁ : Nat → Option level_ast.Univ)
    (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
    (B₁ : BindingTable (L₀.E.snoc (.def ty₀ v₀)) L₀.pre.step)
    (hext : BindingTableExtends L₀.B B₁ (.step .refl))
    (hndMono : ∀ e nd, L₀.nodes e = some nd → nodes₁ e = some nd)
    (hlevMono : ∀ l v, L₀.srcLevels l = some v → srcLevels₁ l = some v)
    (hdecInj : ∀ {ι : IndSig} (η : Head L₀.ζ (.inductive ι))
      (dec₁ : IndBlockDecor (L₀.E.snoc (.def ty₀ v₀)) (η.map (.step .refl))),
      B₁.indDecor (η.map (.step .refl)) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
    (hcoNew : B₁.coord occNew = some (.const .def dNew.params.length .here))
    (hDeclNew : ∀ n d occ, W₁.decl n = some d → B₁.resolve n = some occ →
      (W₀.decl n = some d ∧ L₀.B.resolve n = some occ) ∨ (n = nNew ∧ d = dNew ∧ occ = occNew))
    (hResolveSafe : ∀ n occ, B₁.resolve n = some occ → ∃ d, W₁.decl n = some d ∧ d.Safe)
    (hResolvesFoot : ∀ n d, CFootprint W₁ g₁ K₁ n → W₁.decl n = some d → d.Safe →
      ∃ occ, B₁.resolve n = some occ)
    (hSpellings : ∀ sp ∈ fixedSpellings,
      match g₁.resolve sp with
      | none => B₁.support sp = none
      | some n =>
        match W₁.decl n with
        | some d =>
          if d.unsafe_ = false ∧ d.partial_ = false then
            ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
          else B₁.support sp = none
        | none => B₁.support sp = none)
    (hKnown : GenKnownMatch W₁ g₁)
    (hNodesAgree : ∀ e nd, W₁.node e = some nd → nodes₁ e.val = some nd)
    (hNodesAgreeInv : ∀ e nd, nodes₁ e.val = some nd → W₁.node e = some nd)
    (hSrcLevels : ∀ l v, W₁.srcLevel l = some v → srcLevels₁ l.val = some v)
    (hLevels : ∀ l v, W₁.level l = some v → RawUnivEval srcLevels₁ l v)
    (hReservedStep :
      (∀ n d, g₁.resolve `Nat = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Nat.zero = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat.zero = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Nat.succ = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat.succ = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Bool = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Bool = some n ∧ W₀.decl n = some d) ∧
      (∀ ofL : Expr (L₀.ζ.snoc (.const .def dNew.params.length)) 0 0,
        litC (L₀.E.snoc (.def ty₀ v₀)) B₁ `String.ofList List.nil = some ofL →
        (∃ ofL₀ : Expr L₀.ζ 0 0, litC L₀.E L₀.B `String.ofList List.nil = some ofL₀ ∧
          ofL = ofL₀.map (.step .refl)) ∨
        (∃ strT A : Expr (L₀.ζ.snoc (.const .def dNew.params.length)) 0 0,
          litC (L₀.E.snoc (.def ty₀ v₀)) B₁ `String List.nil = some strT ∧
          ((L₀.E.snoc (.def ty₀ v₀))[.nil] ⊢ ofL : .forallE A strT.wk))))
    (hNatStep : ∀ cname op x y r occ rc,
      W₁.ClassIs cname .Definition → W₁.natOp cname = some op → W₁.authorized cname →
      NativeResult W₁ op x y r → B₁.resolve cname = some occ → B₁.coord occ = some rc →
      (∃ rc₀, W₀.ClassIs cname .Definition ∧ W₀.natOp cname = some op ∧ W₀.authorized cname ∧
        NativeResult W₀ op x y r ∧ L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧
        rc = rc₀.map (.step .refl)) ∨
      (∃ (h' a' b' T r' : Expr (L₀.ζ.snoc (.const .def dNew.params.length)) 0 0),
        denoteCoord (L₀.E.snoc (.def ty₀ v₀)) B₁ rc List.nil = some h' ∧
        litN (L₀.E.snoc (.def ty₀ v₀)) B₁ x = some a' ∧
        litN (L₀.E.snoc (.def ty₀ v₀)) B₁ y = some b' ∧
        (∀ z, r = .nat z → litN (L₀.E.snoc (.def ty₀ v₀)) B₁ z = some r') ∧
        (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
          ∃ bocc brc, B₁.resolve bname = some bocc ∧ B₁.coord bocc = some brc ∧
            denoteCoord (L₀.E.snoc (.def ty₀ v₀)) B₁ brc List.nil = some r') ∧
        ((L₀.E.snoc (.def ty₀ v₀))[.nil] ⊢ .app (.app h' a') b' ≡ r' : T)))
    (hPropProj : PropProjMotiveOK (LogicalWorld.mk _ (L₀.E.snoc (.def ty₀ v₀))
      (.snoc L₀.hE (.def ⟨u, htyTy⟩ hvTy))
      L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁)) :
    let hE₁ : EnvWF (L₀.E.snoc (.def ty₀ v₀)) := .snoc L₀.hE (.def ⟨u, htyTy⟩ hvTy)
    let L₁ : LogicalWorld := LogicalWorld.mk _ (L₀.E.snoc (.def ty₀ v₀))
      hE₁ L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁
    WorldAgreesC W₁ g₁ K₁ L₁ := by
  have hE₁ : EnvWF (L₀.E.snoc (.def ty₀ v₀)) := .snoc L₀.hE (.def ⟨u, htyTy⟩ hvTy)
  let L₁ : LogicalWorld := LogicalWorld.mk _ (L₀.E.snoc (.def ty₀ v₀))
    hE₁ L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁
  have hNew : RowReadsAsC L₁ dNew occNew := by
    have ⟨htyD₁, htyP₁, htyTy₁⟩ :=
      lift_closed_expr_step (E₁ := L₀.E.snoc (.def ty₀ v₀)) (B₁ := B₁) (.step .refl) hext
        hndMono hlevMono htyD htyP htyTy
    have ⟨hvD₁, hvP₁, hvTy₁⟩ :=
      lift_closed_expr_step (E₁ := L₀.E.snoc (.def ty₀ v₀)) (B₁ := B₁) (.step .refl) hext
        hndMono hlevMono hvD hvP hvTy
    exact rowReadsAsC_new_def (hnd := hndNew) hKind hcoNew htyD₁ htyP₁ htyTy₁ hvD₁ hvP₁ hvTy₁
  have hCtorKind := ctorCoordKind_lift_step (W₁ := W₁) (L₁ := L₁) hL₀ (.step .refl) hext
    (fun n d occ ι η sSort c hd hres hco => by
      rcases hDeclNew n d occ hd hres with ⟨hd0, hres0⟩ | ⟨rfl, rfl, rfl⟩
      · obtain ⟨rc₀, _, _, _, hco0, _⟩ := hL₀.declSound n d occ hd0 hres0
        exact .inl ⟨hd0, hres0, rc₀, hco0⟩
      · rw [hcoNew] at hco; cases hco)
  refine worldAgrees_extend_step hL₀ (.step .refl) hext hndMono hlevMono hdecInj
    (fun n d occ hd hres => by
      rcases hDeclNew n d occ hd hres with hOld | ⟨rfl, rfl, rfl⟩
      · exact .inl hOld
      · exact .inr hNew)
    hResolveSafe hResolvesFoot hSpellings hKnown hNodesAgree hNodesAgreeInv
    hCtorKind hSrcLevels hLevels ?_ ?_ hPropProj
  · exact reservedBuiltins_lift_step (L₁ := L₁) hL₀ (.step .refl) hext
      (fun n d hg hd hs => let h := hReservedStep.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.2.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      hReservedStep.2.2.2.2
  · exact nativeSound_lift_step (L₁ := L₁) hL₀ (.step .refl) hext hNatStep

/-- **Single-step `Quot` (`kind = "type"`) admission:**
admits `E₁ = L₀.E.snoc (.quot ηeq)` from a verified `Eq` head (`EntryWF.quot`) and checked
`Quot` type (`quotient_declare_metalean_sound`), discharging `RowReadsAsC` via `rowReadsAsC_new_quot`
and preserving `EnvWF` and `WorldAgreesC`. -/
theorem quot_decl_step_type_sound {W₀ W₁ : World} {g₀ g₁ : GenContextC} {K₀ K₁ : U32 → Prop}
    {L₀ : LogicalWorld} {nNew : U32} {dNew : DeclInfo} {hndNew : dNew.params.Nodup} {occNew : Occurrence}
    {ηeq : Head L₀.ζ (.inductive Eq.sig)}
    {ty₀ : Expr L₀.ζ dNew.params.length 0} {u : Level dNew.params.length}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (hEq : (L₀.E.get ηeq).block = Eq.block)
    (hKind : dNew.kind = .Quot "type")
    (htyD : ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels dNew.params hndNew .nil (fun _ => none) dNew.ty ty₀)
    (htyP : ExprProjTeleOK L₀.E L₀.B L₀.nodes dNew.ty ty₀)
    (htyTy : L₀.E[.nil] ⊢ ty₀ : .sort u)
    (nodes₁ : Nat → Option expr_ast.Node) (srcLevels₁ : Nat → Option level_ast.Univ)
    (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
    (B₁ : BindingTable (L₀.E.snoc (.quot ηeq)) L₀.pre.step)
    (hext : BindingTableExtends L₀.B B₁ (.step .refl))
    (hndMono : ∀ e nd, L₀.nodes e = some nd → nodes₁ e = some nd)
    (hlevMono : ∀ l v, L₀.srcLevels l = some v → srcLevels₁ l = some v)
    (hdecInj : ∀ {ι : IndSig} (η : Head L₀.ζ (.inductive ι))
      (dec₁ : IndBlockDecor (L₀.E.snoc (.quot ηeq)) (η.map (.step .refl))),
      B₁.indDecor (η.map (.step .refl)) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
    (hcoNew : B₁.coord occNew = some (.quotTy .here))
    (hDeclNew : ∀ n d occ, W₁.decl n = some d → B₁.resolve n = some occ →
      (W₀.decl n = some d ∧ L₀.B.resolve n = some occ) ∨ (n = nNew ∧ d = dNew ∧ occ = occNew))
    (hResolveSafe : ∀ n occ, B₁.resolve n = some occ → ∃ d, W₁.decl n = some d ∧ d.Safe)
    (hResolvesFoot : ∀ n d, CFootprint W₁ g₁ K₁ n → W₁.decl n = some d → d.Safe →
      ∃ occ, B₁.resolve n = some occ)
    (hSpellings : ∀ sp ∈ fixedSpellings,
      match g₁.resolve sp with
      | none => B₁.support sp = none
      | some n =>
        match W₁.decl n with
        | some d =>
          if d.unsafe_ = false ∧ d.partial_ = false then
            ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
          else B₁.support sp = none
        | none => B₁.support sp = none)
    (hKnown : GenKnownMatch W₁ g₁)
    (hNodesAgree : ∀ e nd, W₁.node e = some nd → nodes₁ e.val = some nd)
    (hNodesAgreeInv : ∀ e nd, nodes₁ e.val = some nd → W₁.node e = some nd)
    (hSrcLevels : ∀ l v, W₁.srcLevel l = some v → srcLevels₁ l.val = some v)
    (hLevels : ∀ l v, W₁.level l = some v → RawUnivEval srcLevels₁ l v)
    (hReservedStep :
      (∀ n d, g₁.resolve `Nat = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Nat.zero = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat.zero = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Nat.succ = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat.succ = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Bool = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Bool = some n ∧ W₀.decl n = some d) ∧
      (∀ ofL : Expr (L₀.ζ.snoc .quot) 0 0,
        litC (L₀.E.snoc (.quot ηeq)) B₁ `String.ofList List.nil = some ofL →
        ∃ ofL₀ : Expr L₀.ζ 0 0, litC L₀.E L₀.B `String.ofList List.nil = some ofL₀ ∧
          ofL = ofL₀.map (.step .refl)))
    (hNatStep : ∀ cname op x y r occ rc,
      W₁.ClassIs cname .Definition → W₁.natOp cname = some op → W₁.authorized cname →
      NativeResult W₁ op x y r → B₁.resolve cname = some occ → B₁.coord occ = some rc →
      ∃ rc₀, W₀.ClassIs cname .Definition ∧ W₀.natOp cname = some op ∧ W₀.authorized cname ∧
        NativeResult W₀ op x y r ∧ L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧
        rc = rc₀.map (.step .refl))
    (hHeadTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = dNew.params.length),
      ∃ H : HeadSpec (L₀.ζ.snoc .quot) ℓ,
        quotHeadSpec (L₀.E.snoc (.quot ηeq)) .here .type ls = some H ∧
        ((L₀.E.snoc (.quot ηeq))[.nil] ⊢ H.type ≡
          (ty₀.map (.step .refl)){fun i : Param dNew.params.length => ls[i.val]'(by have := i.isLt; omega)} typ))
    (hPropProj : PropProjMotiveOK (LogicalWorld.mk _ (L₀.E.snoc (.quot ηeq))
      (.snoc L₀.hE (.quot hEq)) L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁)) :
    let hE₁ : EnvWF (L₀.E.snoc (.quot ηeq)) := .snoc L₀.hE (.quot hEq)
    let L₁ : LogicalWorld := LogicalWorld.mk _ (L₀.E.snoc (.quot ηeq))
      hE₁ L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁
    WorldAgreesC W₁ g₁ K₁ L₁ := by
  have hE₁ : EnvWF (L₀.E.snoc (.quot ηeq)) := .snoc L₀.hE (.quot hEq)
  let L₁ : LogicalWorld := LogicalWorld.mk _ (L₀.E.snoc (.quot ηeq))
    hE₁ L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁
  have hNew : RowReadsAsC L₁ dNew occNew := by
    have ⟨htyD₁, htyP₁, htyTy₁⟩ :=
      lift_closed_expr_step (E₁ := L₀.E.snoc (.quot ηeq)) (B₁ := B₁) (.step .refl) hext
        hndMono hlevMono htyD htyP htyTy
    refine rowReadsAsC_new_quot (L₁ := L₁) (hnd := hndNew) (η := .here)
      (rc := .quotTy .here) (ty₀ := ty₀.map (.step .refl)) (u := u)
      hKind hcoNew ⟨fun _ => rfl, fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      ⟨.type, .inl ⟨rfl, rfl⟩⟩ htyD₁ htyP₁ htyTy₁ ?_
    intro ℓ ls hlen qk hqk
    rcases hqk with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hHeadTy ls hlen
    · cases h
    · cases h
    · cases h
  have hCtorKind := ctorCoordKind_lift_step (W₁ := W₁) (L₁ := L₁) hL₀ (.step .refl) hext
    (fun n d occ ι η sSort c hd hres hco => by
      rcases hDeclNew n d occ hd hres with ⟨hd0, hres0⟩ | ⟨rfl, rfl, rfl⟩
      · obtain ⟨rc₀, _, _, _, hco0, _⟩ := hL₀.declSound n d occ hd0 hres0
        exact .inl ⟨hd0, hres0, rc₀, hco0⟩
      · rw [hcoNew] at hco; cases hco)
  refine worldAgrees_extend_step hL₀ (.step .refl) hext hndMono hlevMono hdecInj
    (fun n d occ hd hres => by
      rcases hDeclNew n d occ hd hres with hOld | ⟨rfl, rfl, rfl⟩
      · exact .inl hOld
      · exact .inr hNew)
    hResolveSafe hResolvesFoot hSpellings hKnown hNodesAgree hNodesAgreeInv
    hCtorKind hSrcLevels hLevels ?_ ?_ hPropProj
  · exact reservedBuiltins_lift_step (L₁ := L₁) hL₀ (.step .refl) hext
      (fun n d hg hd hs => let h := hReservedStep.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.2.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun ofL hofL => .inl (hReservedStep.2.2.2.2 ofL hofL))
  · exact nativeSound_lift_step (L₁ := L₁) hL₀ (.step .refl) hext
      (fun cname op x y r occ rc h1 h2 h3 h4 h5 h6 =>
        .inl (hNatStep cname op x y r occ rc h1 h2 h3 h4 h5 h6))

/-- **Single-step `Quot.mk` / `Quot.lift` / `Quot.ind` admission:**
attaches a new quotient member binding coordinate to an already-admitted `η : Head L₀.ζ .quot`
(keeping `L₁.E = L₀.E`, `stepPre = Env.Prefix.refl`) and preserves `WorldAgreesC`. -/
theorem quot_decl_step_member_sound {W₀ W₁ : World} {g₀ g₁ : GenContextC} {K₀ K₁ : U32 → Prop}
    {L₀ : LogicalWorld} {nNew : U32} {dNew : DeclInfo} {hndNew : dNew.params.Nodup} {occNew : Occurrence}
    {q : String} {η : Head L₀.ζ .quot} {rcNew : RoleCoord (ζ := L₀.ζ)}
    {ty₀ : Expr L₀.ζ dNew.params.length 0} {u : Level dNew.params.length}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (hKind : dNew.kind = .Quot q)
    (hqRole : (q = "type" → rcNew = .quotTy η) ∧ (q = "ctor" → rcNew = .quotMk η) ∧
      (q = "lift" → rcNew = .quotLift η) ∧ (q = "ind" → rcNew = .quotInd η))
    (hrcKind : ∃ qk : KQuotKind,
      (rcNew = .quotTy η ∧ qk = .type) ∨ (rcNew = .quotMk η ∧ qk = .mk) ∨
      (rcNew = .quotLift η ∧ qk = .lift) ∨ (rcNew = .quotInd η ∧ qk = .ind))
    (htyD : ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels dNew.params hndNew .nil (fun _ => none) dNew.ty ty₀)
    (htyP : ExprProjTeleOK L₀.E L₀.B L₀.nodes dNew.ty ty₀)
    (htyTy : L₀.E[.nil] ⊢ ty₀ : .sort u)
    (nodes₁ : Nat → Option expr_ast.Node) (srcLevels₁ : Nat → Option level_ast.Univ)
    (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
    (B₁ : BindingTable L₀.E L₀.pre)
    (hext : BindingTableExtends L₀.B B₁ .refl)
    (hndMono : ∀ e nd, L₀.nodes e = some nd → nodes₁ e = some nd)
    (hlevMono : ∀ l v, L₀.srcLevels l = some v → srcLevels₁ l = some v)
    (hdecInj : ∀ {ι : IndSig} (ηi : Head L₀.ζ (.inductive ι))
      (dec₁ : IndBlockDecor L₀.E (ηi.map .refl)),
      B₁.indDecor (ηi.map .refl) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E ηi, L₀.B.indDecor ηi = some dec₀ ∧ dec₁ = dec₀.map .refl)
    (hcoNew : B₁.coord occNew = some rcNew)
    (hDeclNew : ∀ n d occ, W₁.decl n = some d → B₁.resolve n = some occ →
      (W₀.decl n = some d ∧ L₀.B.resolve n = some occ) ∨ (n = nNew ∧ d = dNew ∧ occ = occNew))
    (hResolveSafe : ∀ n occ, B₁.resolve n = some occ → ∃ d, W₁.decl n = some d ∧ d.Safe)
    (hResolvesFoot : ∀ n d, CFootprint W₁ g₁ K₁ n → W₁.decl n = some d → d.Safe →
      ∃ occ, B₁.resolve n = some occ)
    (hSpellings : ∀ sp ∈ fixedSpellings,
      match g₁.resolve sp with
      | none => B₁.support sp = none
      | some n =>
        match W₁.decl n with
        | some d =>
          if d.unsafe_ = false ∧ d.partial_ = false then
            ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
          else B₁.support sp = none
        | none => B₁.support sp = none)
    (hKnown : GenKnownMatch W₁ g₁)
    (hNodesAgree : ∀ e nd, W₁.node e = some nd → nodes₁ e.val = some nd)
    (hNodesAgreeInv : ∀ e nd, nodes₁ e.val = some nd → W₁.node e = some nd)
    (hSrcLevels : ∀ l v, W₁.srcLevel l = some v → srcLevels₁ l.val = some v)
    (hLevels : ∀ l v, W₁.level l = some v → RawUnivEval srcLevels₁ l v)
    (hReservedStep :
      (∀ n d, g₁.resolve `Nat = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Nat.zero = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat.zero = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Nat.succ = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Nat.succ = some n ∧ W₀.decl n = some d) ∧
      (∀ n d, g₁.resolve `Bool = some n → W₁.decl n = some d → d.Safe → g₀.resolve `Bool = some n ∧ W₀.decl n = some d) ∧
      (∀ ofL : Expr L₀.ζ 0 0,
        litC L₀.E B₁ `String.ofList List.nil = some ofL →
        ∃ ofL₀ : Expr L₀.ζ 0 0, litC L₀.E L₀.B `String.ofList List.nil = some ofL₀ ∧
          ofL = ofL₀.map .refl))
    (hNatStep : ∀ cname op x y r occ rc,
      W₁.ClassIs cname .Definition → W₁.natOp cname = some op → W₁.authorized cname →
      NativeResult W₁ op x y r → B₁.resolve cname = some occ → B₁.coord occ = some rc →
      ∃ rc₀, W₀.ClassIs cname .Definition ∧ W₀.natOp cname = some op ∧ W₀.authorized cname ∧
        NativeResult W₀ op x y r ∧ L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧
        rc = rc₀.map .refl)
    (hHeadTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = dNew.params.length) (qk : KQuotKind),
      ((rcNew = .quotTy η ∧ qk = .type) ∨ (rcNew = .quotMk η ∧ qk = .mk) ∨
       (rcNew = .quotLift η ∧ qk = .lift) ∨ (rcNew = .quotInd η ∧ qk = .ind)) →
      ∃ H : HeadSpec L₀.ζ ℓ,
        quotHeadSpec L₀.E η qk ls = some H ∧
        (L₀.E[.nil] ⊢ H.type ≡
          ty₀{fun i : Param dNew.params.length => ls[i.val]'(by have := i.isLt; omega)} typ)) :
    let L₁ : LogicalWorld := LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre B₁ nodes₁ srcLevels₁
      ps₁ hnodup₁ u₁ p₁
    WorldAgreesC W₁ g₁ K₁ L₁ := by
  let L₁ : LogicalWorld := LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre B₁ nodes₁ srcLevels₁
    ps₁ hnodup₁ u₁ p₁
  have hNew : RowReadsAsC L₁ dNew occNew := by
    have ⟨htyD₁, htyP₁, _⟩ :=
      lift_closed_expr_step (E₁ := L₀.E) (B₁ := B₁) .refl hext hndMono hlevMono htyD htyP htyTy
    have hmap : ty₀.map (Env.Prefix.refl (E := L₀.E)).sigs = ty₀ :=
      (Expr.functor dNew.params.length 0).map_id_apply L₀.ζ ty₀
    rw [hmap] at htyD₁ htyP₁
    exact rowReadsAsC_new_quot (L₁ := L₁) (hnd := hndNew) hKind hcoNew hqRole hrcKind
      htyD₁ htyP₁ htyTy hHeadTy
  have hCtorKind := ctorCoordKind_lift_step (W₁ := W₁) (L₁ := L₁) hL₀ .refl hext
    (fun n d occ ι ηi sSort c hd hres hco => by
      rcases hDeclNew n d occ hd hres with ⟨hd0, hres0⟩ | ⟨rfl, rfl, rfl⟩
      · obtain ⟨rc₀, _, _, _, hco0, _⟩ := hL₀.declSound n d occ hd0 hres0
        exact .inl ⟨hd0, hres0, rc₀, hco0⟩
      · rw [hcoNew] at hco
        rcases hrcKind with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> cases hco)
  refine worldAgrees_extend_step hL₀ .refl hext hndMono hlevMono hdecInj
    (fun n d occ hd hres => by
      rcases hDeclNew n d occ hd hres with hOld | ⟨rfl, rfl, rfl⟩
      · exact .inl hOld
      · exact .inr hNew)
    hResolveSafe hResolvesFoot hSpellings hKnown hNodesAgree hNodesAgreeInv
    hCtorKind hSrcLevels hLevels ?_ ?_ hL₀.propProjMotiveOK
  · exact reservedBuiltins_lift_step (L₁ := L₁) hL₀ .refl hext
      (fun n d hg hd hs => let h := hReservedStep.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun n d hg hd hs => let h := hReservedStep.2.2.2.1 n d hg hd hs; .inl ⟨h.1, d, h.2, hs⟩)
      (fun ofL hofL => .inl (hReservedStep.2.2.2.2 ofL hofL))
  · exact nativeSound_lift_step (L₁ := L₁) hL₀ .refl hext
      (fun cname op x y r occ rc h1 h2 h3 h4 h5 h6 =>
        .inl (hNatStep cname op x y r occ rc h1 h2 h3 h4 h5 h6))

/-- **Single-step inductive block admission combinator:**
wraps `worldAgrees_extend_step`, `ctorCoordKind_lift_step`, and `nativeSound_lift_step` to admit
`E₁ = L₀.E.snoc (.inductive I)` from any `InductiveBlockWF L₀.E I` and preserve `EnvWF` and
`WorldAgreesC`. Callers supply `RowReadsAsC` and constructor-kind facts only for the newly
resolved rows (e.g. via `rowReadsAsC_new_{inductive,constructor,recursor}`), while all
pre-existing declarations, constructor kinds, and native-op equations lift automatically from
`hL₀`. -/
theorem inductive_block_step_sound {W₀ W₁ : World} {g₀ g₁ : GenContextC} {K₀ K₁ : U32 → Prop}
    {L₀ : LogicalWorld} {ι : IndSig} {I : Inductive L₀.ζ ι}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (hBlock : InductiveBlockWF L₀.E I)
    (nodes₁ : Nat → Option expr_ast.Node) (srcLevels₁ : Nat → Option level_ast.Univ)
    (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
    (B₁ : BindingTable (L₀.E.snoc (.inductive I)) L₀.pre.step)
    (hext : BindingTableExtends L₀.B B₁ (.step .refl))
    (hndMono : ∀ e nd, L₀.nodes e = some nd → nodes₁ e = some nd)
    (hlevMono : ∀ l v, L₀.srcLevels l = some v → srcLevels₁ l = some v)
    (hdecInj : ∀ {ι' : IndSig} (η : Head L₀.ζ (.inductive ι'))
      (dec₁ : IndBlockDecor (L₀.E.snoc (.inductive I)) (η.map (.step .refl))),
      B₁.indDecor (η.map (.step .refl)) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
    (hDeclNew : ∀ n d occ, W₁.decl n = some d → B₁.resolve n = some occ →
      (W₀.decl n = some d ∧ L₀.B.resolve n = some occ) ∨
      RowReadsAsC (LogicalWorld.mk _ (L₀.E.snoc (.inductive I)) (.snoc L₀.hE (.inductive hBlock))
        L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁) d occ)
    (hResolveSafe : ∀ n occ, B₁.resolve n = some occ → ∃ d, W₁.decl n = some d ∧ d.Safe)
    (hResolvesFoot : ∀ n d, CFootprint W₁ g₁ K₁ n → W₁.decl n = some d → d.Safe →
      ∃ occ, B₁.resolve n = some occ)
    (hSpellings : ∀ sp ∈ fixedSpellings,
      match g₁.resolve sp with
      | none => B₁.support sp = none
      | some n =>
        match W₁.decl n with
        | some d =>
          if d.unsafe_ = false ∧ d.partial_ = false then
            ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
          else B₁.support sp = none
        | none => B₁.support sp = none)
    (hKnown : GenKnownMatch W₁ g₁)
    (hNodesAgree : ∀ e nd, W₁.node e = some nd → nodes₁ e.val = some nd)
    (hNodesAgreeInv : ∀ e nd, nodes₁ e.val = some nd → W₁.node e = some nd)
    (hCtorNew : ∀ n d occ {ι'} (η : Head (L₀.ζ.snoc (.inductive ι)) (.inductive ι'))
      (sSort : Fin ι'.nsorts) (c : Fin (ι'.nctors sSort)),
      W₁.decl n = some d → B₁.resolve n = some occ → B₁.coord occ = some (.ctor η sSort c) →
      ¬ (W₀.decl n = some d ∧ L₀.B.resolve n = some occ) →
      ∃ ind np nf, d.kind = .Constructor ind np nf)
    (hSrcLevels : ∀ l v, W₁.srcLevel l = some v → srcLevels₁ l.val = some v)
    (hLevels : ∀ l v, W₁.level l = some v → RawUnivEval srcLevels₁ l v)
    (hReserved :
      (∀ n d, g₁.resolve `Nat = some n → W₁.decl n = some d → d.Safe →
        ∃ natT : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
          litC (L₀.E.snoc (.inductive I)) B₁ `Nat List.nil = some natT ∧
          (∀ k : Nat, ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
            litN (L₀.E.snoc (.inductive I)) B₁ k = some t ∧
            ((L₀.E.snoc (.inductive I))[.nil] ⊢ t : natT))) ∧
      (∀ n d, g₁.resolve `Nat.zero = some n → W₁.decl n = some d → d.Safe →
        ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
          litC (L₀.E.snoc (.inductive I)) B₁ `Nat.zero List.nil = some t) ∧
      (∀ n d, g₁.resolve `Nat.succ = some n → W₁.decl n = some d → d.Safe →
        ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
          litC (L₀.E.snoc (.inductive I)) B₁ `Nat.succ List.nil = some t) ∧
      (∀ n d, g₁.resolve `Bool = some n → W₁.decl n = some d → d.Safe →
        ∃ boolT bt bf : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
          litC (L₀.E.snoc (.inductive I)) B₁ `Bool List.nil = some boolT ∧
          litC (L₀.E.snoc (.inductive I)) B₁ `Bool.true List.nil = some bt ∧
          litC (L₀.E.snoc (.inductive I)) B₁ `Bool.false List.nil = some bf ∧
          ((L₀.E.snoc (.inductive I))[.nil] ⊢ bt : boolT) ∧
          ((L₀.E.snoc (.inductive I))[.nil] ⊢ bf : boolT)) ∧
      (∀ ofL : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
        litC (L₀.E.snoc (.inductive I)) B₁ `String.ofList List.nil = some ofL →
        ∃ strT A : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
          litC (L₀.E.snoc (.inductive I)) B₁ `String List.nil = some strT ∧
          ((L₀.E.snoc (.inductive I))[.nil] ⊢ ofL : .forallE A strT.wk)))
    (hNatStep : ∀ cname op x y r occ rc,
      W₁.ClassIs cname .Definition → W₁.natOp cname = some op → W₁.authorized cname →
      NativeResult W₁ op x y r → B₁.resolve cname = some occ → B₁.coord occ = some rc →
      ∃ rc₀, W₀.ClassIs cname .Definition ∧ W₀.natOp cname = some op ∧ W₀.authorized cname ∧
        NativeResult W₀ op x y r ∧ L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧
        rc = rc₀.map (.step .refl))
    (hPropProj : PropProjMotiveOK (LogicalWorld.mk _ (L₀.E.snoc (.inductive I))
      (.snoc L₀.hE (.inductive hBlock)) L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁)) :
    let hE₁ : EnvWF (L₀.E.snoc (.inductive I)) := .snoc L₀.hE (.inductive hBlock)
    let L₁ : LogicalWorld := LogicalWorld.mk _ (L₀.E.snoc (.inductive I))
      hE₁ L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁
    WorldAgreesC W₁ g₁ K₁ L₁ := by
  have hE₁ : EnvWF (L₀.E.snoc (.inductive I)) := .snoc L₀.hE (.inductive hBlock)
  let L₁ : LogicalWorld := LogicalWorld.mk _ (L₀.E.snoc (.inductive I))
    hE₁ L₀.pre.step B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁
  have hCtorKind := ctorCoordKind_lift_step (W₁ := W₁) (L₁ := L₁) hL₀ (.step .refl) hext
    (fun n d occ ι' η sSort c hd hres hco => by
      by_cases hold : W₀.decl n = some d ∧ L₀.B.resolve n = some occ
      · obtain ⟨rc₀, _, _, _, hco0, _⟩ := hL₀.declSound n d occ hold.1 hold.2
        exact .inl ⟨hold.1, hold.2, rc₀, hco0⟩
      · exact .inr (hCtorNew n d occ η sSort c hd hres hco hold))
  exact worldAgrees_extend_step hL₀ (.step .refl) hext hndMono hlevMono hdecInj hDeclNew
    hResolveSafe hResolvesFoot hSpellings hKnown hNodesAgree hNodesAgreeInv
    hCtorKind hSrcLevels hLevels hReserved
    (nativeSound_lift_step (L₁ := L₁) hL₀ (.step .refl) hext
      (fun cname op x y r occ rc h1 h2 h3 h4 h5 h6 =>
        .inl (hNatStep cname op x y r occ rc h1 h2 h3 h4 h5 h6)))
    hPropProj

/-! ### 4. Multi-Step Declaration-Stream Combinators & End-Statement Consistency -/

/-- A single verified declaration-stream transition preserving `WorldAgreesC` and coherently
extending the `Metalean` environment prefix `S₀.L.pre ≫ stepPre = S₁.L.pre`. -/
structure DeclStreamStep (S₀ S₁ : CheckedWorld) where
  stepPre : S₀.L.E.as ⟶ S₁.L.E.as
  preEq : S₀.L.pre ≫ stepPre = S₁.L.pre
  preserves : WorldAgreesC S₀.W S₀.g S₀.K S₀.L → WorldAgreesC S₁.W S₁.g S₁.K S₁.L

/-- Multi-step verified declaration stream accumulating the realized `Metalean` prefix
`S₀.L.E.as ⟶ S₁.L.E.as`. -/
inductive DeclStream : CheckedWorld → CheckedWorld → Type 1 where
  | nil (S : CheckedWorld) : DeclStream S S
  | snoc {S₀ S₁ S₂ : CheckedWorld}
      (prev : DeclStream S₀ S₁) (step : DeclStreamStep S₁ S₂) : DeclStream S₀ S₂

/-- Extract the accumulated `Metalean` environment prefix `S₀.L.E.as ⟶ S₁.L.E.as` from a
verified declaration stream. -/
def DeclStream.prefix {S₀ S₁ : CheckedWorld} : DeclStream S₀ S₁ → (S₀.L.E.as ⟶ S₁.L.E.as)
  | .nil _ => .refl
  | .snoc prev step => prev.prefix ≫ step.stepPre

/-- Prefix coherence of `DeclStream.prefix` with `LogicalWorld.pre`. -/
theorem DeclStream.prefix_eq {S₀ S₁ : CheckedWorld} (tr : DeclStream S₀ S₁) :
    S₀.L.pre ≫ tr.prefix = S₁.L.pre := by
  induction tr with
  | nil => exact Category.comp_id _
  | snoc _ step ih =>
    change S₀.L.pre ≫ (_ ≫ step.stepPre) = _
    rw [← Category.assoc, ih, step.preEq]

/-- Per-step `Env.Prefix.ForallEnv` predicate lifted across a `DeclStream`. -/
inductive DeclStream.AllStepOK (p : ∀ {ζ sig}, Env ζ → Entry ζ sig → Prop) :
    {S₀ S₁ : CheckedWorld} → DeclStream S₀ S₁ → Prop where
  | nil (S : CheckedWorld) : DeclStream.AllStepOK p (.nil S)
  | snoc {S₀ S₁ S₂ : CheckedWorld} {prev : DeclStream S₀ S₁} {step : DeclStreamStep S₁ S₂} :
      DeclStream.AllStepOK p prev →
      Env.Prefix.ForallEnv p step.stepPre →
      DeclStream.AllStepOK p (.snoc prev step)

private theorem forallEnv_comp {p : ∀ {ζ sig}, Env ζ → Entry ζ sig → Prop}
    {ζ₀ ζ₁ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {p₁ : E₀.as ⟶ E₁.as} {p₂ : E₁.as ⟶ E₂.as}
    (h₁ : Env.Prefix.ForallEnv p p₁) (h₂ : Env.Prefix.ForallEnv p p₂) :
    Env.Prefix.ForallEnv p (p₁ ≫ p₂) := by
  induction h₂ with
  | refl => exact h₁
  | step _ hp ih => exact .step (ih h₁) hp

/-- Fold per-step `ForallEnv` witnesses along a `DeclStream` to obtain `ForallEnv p S₁.L.pre`. -/
theorem DeclStream.forallEnv_of_allStepOK {p : ∀ {ζ sig}, Env ζ → Entry ζ sig → Prop}
    {S₀ S₁ : CheckedWorld} {tr : DeclStream S₀ S₁}
    (hPre₀ : Env.Prefix.ForallEnv p S₀.L.pre)
    (hSteps : tr.AllStepOK p) :
    Env.Prefix.ForallEnv p S₁.L.pre := by
  induction hSteps with
  | nil => exact hPre₀
  | @snoc _ _ _ step _ hstep ih =>
    rw [← step.preEq]
    exact forallEnv_comp ih hstep

/-- **Multi-step declaration-stream soundness:** any verified declaration stream starting from a
valid initial world (in particular `input_new_worldAgreesC`) preserves `EnvWF` and
`WorldAgreesC` at the final state. -/
theorem declStream_worldAgreesC {S₀ S₁ : CheckedWorld} (tr : DeclStream S₀ S₁)
    (h₀ : WorldAgreesC S₀.W S₀.g S₀.K S₀.L) :
    EnvWF S₁.L.E ∧ WorldAgreesC S₁.W S₁.g S₁.K S₁.L := by
  induction tr with
  | nil => exact ⟨S₀.L.hE, h₀⟩
  | @snoc _ S₂ _ step ih =>
    exact ⟨S₂.L.hE, step.preserves ih.2⟩

/-- **Set-model existence folded over a verified declaration stream above `punitEnv`:**
starting from an initial state whose prefix satisfies `ForallEnv (StepOK Entry.SetSupported)` (e.g.
`initLogicalWorld`, where `pre = Env.Prefix.refl` and `ForallEnv.refl` holds trivially), folding
per-step `StepOK Entry.SetSupported` witnesses across `tr : DeclStream S₀ S₁` yields both
`WorldAgreesC` and a full `Metalean.Env.Model.{0}` of `S₁.L.E` extending `punitModel`. -/
theorem declStream_classical_model_exists {S₀ S₁ : CheckedWorld} (tr : DeclStream S₀ S₁)
    (h₀ : WorldAgreesC S₀.W S₀.g S₀.K S₀.L)
    (hPre₀ : Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) S₀.L.pre)
    (hSteps : tr.AllStepOK (Metalean.StepOK Entry.SetSupported)) :
    WorldAgreesC S₁.W S₁.g S₁.K S₁.L ∧
    Nonempty (Σ m : Env.Model.{0} S₁.L.E,
      Metalean.ModeledPrefix (@Entry.SetSupported) (@Extend.setSupported) punitModel S₁.L.pre m) :=
  ⟨(declStream_worldAgreesC tr h₀).2,
   Metalean.classical_model_exists_setSupported punitModel S₁.L.pre S₁.L.hE
     (tr.forallEnv_of_allStepOK hPre₀ hSteps)⟩

/-- **Consistency folded over a verified declaration stream above `punitEnv`:**
any `DeclStream S₀ S₁` starting from a valid initial world with `SetSupported` steps preserves
`WorldAgreesC` and proves that `S₁.L.E` is consistent (`S₁.L.E.Con`) and cannot inhabit
`Expr.falseTy`. -/
theorem declStream_consistent {S₀ S₁ : CheckedWorld} (tr : DeclStream S₀ S₁)
    (h₀ : WorldAgreesC S₀.W S₀.g S₀.K S₀.L)
    (hPre₀ : Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) S₀.L.pre)
    (hSteps : tr.AllStepOK (Metalean.StepOK Entry.SetSupported)) :
    WorldAgreesC S₁.W S₁.g S₁.K S₁.L ∧
    S₁.L.E.Con ∧ ¬ ∃ e : Expr S₁.L.ζ 0 0, S₁.L.E[.nil] ⊢ e : Expr.falseTy := by
  obtain ⟨hW₁, ⟨⟨m, _⟩⟩⟩ := declStream_classical_model_exists tr h₀ hPre₀ hSteps
  have hms := Metalean.model_sound S₁.L.hE m
  exact ⟨hW₁, hms.1, hms.2.1⟩

/-- **End-Statement §7 Consistency Theorem (`Leap.EndStatement.KernelConsistentStmt`):**
the Metalean model-soundness corollary of `FamilyOK D` + `ModeledPrefix`: for any selected
required cut `h` of a `WorldFamily` whose retained prefix above its seed carries a `ModeledPrefix`
witness, the cut's realized `Metalean` environment is consistent (`E.Con`) and cannot derive a
closed proof of `Expr.falseTy`. (Constructing `∃ D, FamilyOK D` from a full `RustPrefix` is
`KernelEntryPointsSoundInterimStmt`.) -/
theorem kernel_consistent : Leap.EndStatement.KernelConsistentStmt := by
  intro p J D hD h hh S ext m₀ ⟨⟨m, _⟩⟩
  have hms := Metalean.model_sound (hD.2.1 h hh).2.1 m
  exact ⟨hms.1, hms.2.1⟩

#print axioms propProjMotiveOK_init
#print axioms propProjMotiveOK_empty
#print axioms initWorld_worldAgreesC
#print axioms emptyWorld_worldAgreesC
#print axioms input_new_worldAgreesC
#print axioms punit_model_sound
#print axioms check_validated_ok
#print axioms check_job_ok
#print axioms check_one_ok
#print axioms check_declaration_engineWorld_metalean_sound_post
#print axioms check_validated_metalean_sound
#print axioms check_job_metalean_sound
#print axioms check_one_metalean_sound
#print axioms cover_spec
#print axioms check_positions_loop_ok
#print axioms check_positions_ok
#print axioms worker_loop_loop_ok
#print axioms worker_loop_ok
#print axioms worker_run_ok
#print axioms worker_entry_ok
#print axioms keep_earliest_spec
#print axioms settle_worker_outcome_ok
#print axioms covered_indices_inner_spec
#print axioms covered_indices_outer_spec
#print axioms covered_indices_spec
#print axioms all_true
#print axioms settle_batch_loop_ok
#print axioms settle_batch_ok
#print axioms settle_batch_none_ok
#print axioms finish_ok
#print axioms finish_none_ok
#print axioms finish_workers_all_jobs_checked
#print axioms recheck_run_loop_ok
#print axioms recheck_run_ok
#print axioms const_decl_step_axiom_sound
#print axioms const_decl_step_opaque_sound
#print axioms const_decl_step_def_sound
#print axioms quot_decl_step_type_sound
#print axioms quot_decl_step_member_sound
#print axioms inductive_block_step_sound
#print axioms DeclStream.prefix_eq
#print axioms DeclStream.forallEnv_of_allStepOK
#print axioms declStream_worldAgreesC
#print axioms declStream_classical_model_exists
#print axioms declStream_consistent
#print axioms kernel_consistent

end Layered.Check
