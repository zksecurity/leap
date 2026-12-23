import Layered.Check.BuiltinsValidateFrame
import Layered.Check.PoolRelease
import Layered.Check.StorePool
import Layered.Check.PooledNameRows
import Layered.Check.Transaction
import Layered.Check.EnvOKSteps
import Layered.Session.Reach
import Layered.Check.GenerateInner
import Layered.Check.QueryRetry

/-! Store selection for the pending batch saved across the worker join loop. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement Layered.Nbe Layered.Nbe.Physical
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms
namespace Layered.Check

/-- A returned worker store comes from the waited handle of this dispatch. -/
def WorkerReturns (d : parse.Dispatched) (s : nbe.Store) : Prop :=
  ∃ result received failure lr lost covered,
    parse.checkers.Handle.wait d.handle = Result.ok result ∧ core.result.Result.ok result = Result.ok received ∧
    parse.settle_worker_outcome received = Result.ok (failure, some s, lr, lost, covered)

/-- A store pushed by the join loop is the store of the outcome returned by this handle. -/
theorem WorkerReturns.waited {d s} (returned : WorkerReturns d s) :
    ∃ r lr panic covered, parse.checkers.Handle.wait d.handle = Result.ok (.Ok (r, s, lr, panic, covered)) := by
  obtain ⟨received, value, failure, lr, lost, covered, wait, get, settle⟩ := returned
  cases received with
  | Err err =>
    cases Result.ok_injective get
    unfold parse.settle_worker_outcome at settle
    obtain ⟨_, _, settle⟩ := bind_eq_ok settle
    cases Result.ok_injective settle
  | Ok worker =>
    cases Result.ok_injective get
    obtain ⟨r, st, large, panic, ran⟩ := worker
    unfold parse.settle_worker_outcome at settle
    simp only [Aeneas.Std.uncurry_apply_pair] at settle
    obtain ⟨_, _, settle⟩ := bind_eq_ok settle
    have eq := Result.ok_injective settle
    simp only [Prod.mk.injEq, Option.some.injEq] at eq
    obtain ⟨_, rfl, _, _, _⟩ := eq
    exact ⟨_, _, _, _, wait⟩

/-- A spawn failure joins the handles already launched and appends their returned stores. -/
theorem abandoned_pool (P : nbe.Store → Prop) :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (a b : parse.Input),
      (∀ s ∈ a.stores.val, P s) → (∀ d ∈ iter.val, ∀ s, WorkerReturns d s → P s) →
      parse.Input.join_abandoned_loop iter a = Result.ok b → ∀ s ∈ b.stores.val, P s := by
  partial_induct parse.Input.join_abandoned_loop
  intro loop ih iter a b pool worker h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases intoIter_next_cases hnext with ⟨rfl, -⟩ | ⟨d, rfl, listEq⟩
  · cases Result.ok_injective h; exact pool
  · obtain ⟨res, hr, h⟩ := bind_eq_ok h
    obtain ⟨received, hrec, h⟩ := bind_eq_ok h
    obtain ⟨t1, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨failure, maybeStore, lr, lost, covered⟩, hout, h⟩ := bind_eq_ok h
    have tail := fun d' (hd : d' ∈ iter1.val) => worker d' (listEq ▸ List.mem_cons_of_mem _ hd)
    cases maybeStore with
    | none => exact ih iter1 { a with t := t1, large_checking_release := a.large_checking_release || lr } b pool tail h
    | some st =>
      obtain ⟨v, hv, h⟩ := bind_eq_ok h
      apply ih iter1 { a with t := t1, large_checking_release := a.large_checking_release || lr, stores := v } b _ tail h
      change ∀ s ∈ v.val, P s
      rw [vec_push_val hv]
      intro s hs
      rcases List.mem_append.mp hs with before | last
      · exact pool s before
      · obtain rfl := List.mem_singleton.mp last
        exact worker d (listEq ▸ List.mem_cons_self) _ ⟨res, received, failure, lr, lost, covered, hr, hrec, hout⟩

/-- A holder at the actual reader and fork supplies the native premise even when the generation mismatches. -/
theorem select_in_reader {t : term.Terms} {reader : env.Environment} {ctx : synthetic.Context} {s out : nbe.Store}
    {G : Ghost} (known : KnownResolutions reader ctx ctx.known)
    (holder : HolderOK t reader s.verdict_known s.native)
    (values : (s.generation = none ∨ s.generation = some ctx.generation) →
      ∃ vs, StoreInv (staticWorld t reader ctx ctx.known) G { s with native := vs } reader)
    (locals : (s.generation = none ∨ s.generation = some ctx.generation) → ∀ lid, G.locals s.context.val lid = none)
    (call : nbe.Store.for_context s ctx = Result.ok out) :
    ∃ G', StoreInv (staticWorld t reader ctx ctx.known) G' out reader ∧ ∀ lid, G'.locals out.context.val lid = none := by
  have keyed : synthetic.Context.impl.known ctx = Result.ok s.verdict_known →
      NativeOK (staticWorld t reader ctx ctx.known) ⟨s, reader⟩ := by
    intro hk
    unfold synthetic.Context.impl.known at hk
    obtain ⟨_, _, hk⟩ := bind_eq_ok hk
    exact VerdictsOK.nativeOK_static (holder ctx (by rw [← Result.ok_injective hk]; exact known.headsAt))
  obtain ⟨G', inv, _, keep, reset⟩ := store_for_context_inv values keyed call
  refine ⟨G', inv, ?_⟩
  by_cases retained : s.generation = none ∨ s.generation = some ctx.generation
  · obtain ⟨rfl, eqCtx⟩ := keep retained
    rw [eqCtx]; exact locals retained
  · cases hg : s.generation with
    | none => exact (retained (.inl hg)).elim
    | some gen =>
      have diff : gen ≠ ctx.generation := fun h => retained (.inr (h ▸ hg))
      rw [(reset gen hg diff).1]
      exact fun _ => rfl

/-- On the session alphabet the base map has no entries, so an unselected seed satisfies the fresh alternative of the signed pool predicate. -/
theorem seed_pool_fresh {base copy : NativeVerdicts} {key : nbe.Known} {s : nbe.Store}
    (empty : ∀ m yes, (m, yes) ∉ base.contents.entries)
    (clone : std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone core.clone.CloneU32 core.clone.CloneBool
      rustc_hash.FxBuildHasher.Insts.CoreCloneClone core.clone.CloneGlobal base = Result.ok copy)
    (seed : nbe.Store.with_verdicts key copy = Result.ok s) :
    s.generation = none ∧ ∀ W ev, StoreInv W Ghost.init s ev ∧ ∀ lid, Ghost.init.locals s.context.val lid = none := by
  obtain ⟨v, hclone, same, _⟩ := Leap.Refinement.Models.hashMap_clone_spec core.clone.CloneU32 core.clone.CloneBool
    rustc_hash.FxBuildHasher.Insts.CoreCloneClone core.clone.CloneGlobal (fun _ => rfl) (fun _ => rfl) base
  cases Result.ok_injective (hclone.symm.trans clone)
  unfold nbe.Store.with_verdicts at seed
  obtain ⟨fresh, hdef, seed⟩ := bind_eq_ok seed
  cases Result.ok_injective seed
  refine ⟨(store_default_spec hdef).2.2.2, fun W ev => ?_⟩
  have inv := (store_default_inv (W := W) (env := ev) hdef).1
  refine ⟨inv.transport (hnat := ?_) (by cases inv.clearable; constructor <;> assumption)
    (fun _ _ h => h) rfl rfl (fun _ _ h => h) inv.cache.scopes inv.scopesValid inv.scopesBound inv.lastScopeValid, fun _ => rfl⟩
  intro m yes hm
  exact (empty m yes (same ▸ hm)).elim

private theorem extends_of_prefix {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α}
    (wa : ArenaWF a) (wb : ArenaWF b) (pre : arenaVals a <+: arenaVals b) :
    ArenaExtends a b := by
  intro k v cell
  rw [arenaCell_eq_vals wa] at cell
  obtain ⟨suffix, eq⟩ := pre
  rw [arenaCell_eq_vals wb, ← eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp cell).1]
  exact cell

private theorem init_verdict_known {s out : nbe.Store} (h : nbe.Store.init s = Result.ok out) :
    out.verdict_known = s.verdict_known := by
  unfold nbe.Store.init at h
  iterate 7 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

private theorem clear_verdict_known {s out : nbe.Store} (h : nbe.Store.clear s = Result.ok out) :
    out.verdict_known = s.verdict_known := by
  unfold nbe.Store.clear at h
  iterate 61 obtain ⟨_, _, h⟩ := bind_eq_ok h
  generalize hs : s.last_scope = scope at h
  obtain ⟨_, _, _, _⟩ := scope
  have key := init_verdict_known h
  exact key

/-- The worker returns its tagged store to the batch's original reader. A trim clears
the term-dependent caches. A retained store reads the same cells at the worker checkpoint. -/
theorem worker_store_at_base {parent child : term.Terms} {reader : env.Environment}
    {tag : synthetic.Context} {G : Ghost} {rows} {s out : nbe.Store}
    (store : StoreOK parent.u.levels parent.scope) (levels : LevelArenaWF parent.u.levels)
    (envOK : EnvOK parent reader tag rows)
    (nodes : TermArenasExtend parent.scope child.scope) (univs : ArenaExtends parent.u.levels child.u.levels)
    (gen : s.generation = some tag.generation) (key : s.verdict_known = tag.known)
    (known : KnownResolutions reader tag tag.known) (receipts : HolderOK child reader s.verdict_known s.native)
    (inv : StoreInv (staticWorld child reader tag tag.known) G s reader)
    (empty : ∀ lid, G.locals s.context.val lid = none)
    (finish : (out = s ∧ TermStoreWF child.scope ∧ TermArenasEq child.scope parent.scope ∧
        arenaCell child.u.levels = arenaCell parent.u.levels) ∨
      nbe.Store.release_values s = Result.ok out ∨ nbe.Store.clear s = Result.ok out) :
    out.generation = some tag.generation ∧ out.verdict_known = tag.known ∧
    HolderOK parent reader out.verdict_known out.native ∧
    ∃ G', StoreInv (staticWorld parent reader tag tag.known) G' out reader ∧
      ∀ lid, G'.locals out.context.val lid = none := by
  have valid := receipts tag (key ▸ known.headsAt)
  have old : VerdictsOK parent reader tag s.native := fun n hn =>
    .shrink store levels envOK nodes univs (valid n hn)
  rcases finish with ⟨rfl, childWF, arenas, levelCells⟩ | trim
  · have eq := staticWorld_of_cells (ev := reader) (ctx := tag) (kn := tag.known)
      arenas store.terms.store childWF levelCells
    exact ⟨gen, key, key ▸ old.holder known, G, eq ▸ inv, empty⟩
  have post : StoreInv (staticWorld parent reader tag tag.known) Ghost.init out reader ∧
      out.native = s.native ∧ out.generation = s.generation ∧ out.verdict_known = s.verdict_known := by
    rcases trim with release | clear
    · obtain ⟨h, _, _, nat, g⟩ := store_release_values_restrict_arenas store levels envOK nodes univs inv release
      exact ⟨h, nat, g, (release_values_fields release).2.2⟩
    · obtain ⟨h, _, _, nat, g⟩ := store_clear_restrict_arenas store levels envOK nodes univs inv clear
      exact ⟨h, nat, g, clear_verdict_known clear⟩
  exact ⟨post.2.2.1.trans gen, post.2.2.2.trans key,
    by rw [post.2.2.2, key, post.2.1]; exact old.holder known, Ghost.init, post.1, fun _ => rfl⟩

end Layered.Check
