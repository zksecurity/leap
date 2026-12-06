import Layered.Terms.Abstract
import Layered.Terms.Builders

/-!
# Importing Export Nodes (`term.rs`: `import_node`, `import_compound`)

The NDJSON reader builds expression nodes with `Terms::import_node`, which is `Storage::node` sharing
only leaves (`scope_backend.rs:485-495`), and `Terms::import_compound`, which appends an application or
binder with the combination of its children's metadata and no local (`scope_backend.rs:468-473`).
Exports have no free variables, so when no stored metadata counts one, that combination is the
metadata `Storage::meta_of` computes, and both keep the store invariants.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

/-- `Terms::import_node` (`term.rs:187-193`) is `Storage::node` on a node whose levels lie in the arena,
with some sharing flag. -/
theorem import_node_core {t t' : term.Terms} {n : expr_ast.Node} {i : U32}
    (h : term.Terms.import_node t n = ok (i, t')) :
    t' = { t with scope := t'.scope } ∧ ∃ leaf uh,
      NodeLevelsOK (fun l => l.val < arenaLen t.u.levels) n ∧
      verified_leaf_scope.parameters n t.u.levels = ok leaf ∧
      scope_backend.Storage.node t.scope n leaf uh = ok (some i, t'.scope) := by
  unfold term.Terms.import_node at h
  obtain ⟨⟨o, s⟩, hc, h⟩ := bind_eq_ok h
  obtain ⟨i', hi', h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases o with
  | none => simp [core.option.Option.expect] at hi'
  | some j =>
    simp only [core.option.Option.expect] at hi'
    cases Result.ok_injective hi'
    unfold scope_backend.Storage.import at hc
    obtain ⟨len, hlen, hc⟩ := bind_eq_ok hc
    obtain ⟨b, hb, hc⟩ := bind_eq_ok hc
    split at hc
    · rename_i hbt
      obtain ⟨leaf, hleaf, hc⟩ := bind_eq_ok hc
      have hin := levels_before_true (hbt ▸ hb)
      rw [arena_len_spec hlen] at hin
      refine ⟨rfl, leaf, ?_⟩
      split at hc <;> exact ⟨_, hin, hleaf, hc⟩
    · cases Result.ok_injective hc

/-- `Terms::import_node` keeps `StoreOK`, only grows the node and metadata arenas, keeps the levels, and
returns a handle decoding to the node's raw term. -/
theorem terms_import_node_store_ok {t t' : term.Terms} {n : expr_ast.Node} {i : U32} {r : RawTerm}
    (hok : StoreOK t.u.levels t.scope) (hr : RawOfNode (arenaCell t.scope.nodes) n r)
    (h : term.Terms.import_node t n = ok (i, t')) :
    t' = { t with scope := t'.scope } ∧ StoreOK t'.u.levels t'.scope ∧
      ArenaExtends t.scope.nodes t'.scope.nodes ∧ ArenaExtends t.scope.«meta» t'.scope.«meta» ∧
      RawTermDenotes (arenaCell t'.scope.nodes) i r := by
  obtain ⟨hsc, leaf, uh, hin, hleaf, hc⟩ := import_node_core h
  obtain ⟨_, hx, hf, hxm, -⟩ := storage_node_spec hok.terms.wf hc
  have hu : t'.u = t.u := by rw [hsc]
  refine ⟨hsc, ?_, hx, hxm, found_raw hf (hr.mono hx)⟩
  rw [hu]
  exact (storage_node_store_ok hok (fun hfl => parameters_false hok.terms.levelsWF (hfl ▸ hleaf)) hin hc).1


private theorem index_of_cell {α : Type} {a : verified_arena.Arena α} {i : Usize} {x : α}
    (hw : InMemoryArenaWF a) (h : arenaCell a i.val = some x) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i = ok x := by
  unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
  simp only [alloc.sync.Arc.deref, lift, bind_ok]
  have ht : verified_arena.Arena.try_get a i = ok (arenaCell a i.val) := by
    rw [arena_try_get_eq_append i hw, arenaCell_eq_append hw]
  unfold verified_arena.Arena.try_get at ht
  simp only [alloc.sync.Arc.deref, lift, bind_ok] at ht
  rw [ht, h]
  simp [core.option.Option.expect]

private theorem children_before_binary {a b : U32} {len : Usize} (n : expr_ast.Node)
    (hn : n = .App a b ∨ n = .Lam a b ∨ n = .Pi a b) (ha : a.val < len.val) (hb : b.val < len.val) :
    verified_node_eq.children_before n len = ok true := by
  have h1 : UScalar.cast .Usize a < len := by simpa [U32.cast_Usize_val_eq] using ha
  have h2 : UScalar.cast .Usize b < len := by simpa [U32.cast_Usize_val_eq] using hb
  rcases hn with rfl | rfl | rfl <;>
  · unfold verified_node_eq.children_before
    simp only [lift, bind_ok]
    change (if UScalar.cast .Usize a < len then ok (decide (UScalar.cast .Usize b < len)) else ok false) = ok true
    simp [h1, h2]

/-- `Storage::append` of a compound node whose children are stored, with the combination of their
metadata, stores what `Storage::node` without sharing does when the children count no free variable. -/
theorem append_eq_node {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage}
    {n : expr_ast.Node} {a b : U32} {binder : Bool} {ma mb m : scope_backend.Meta} {idx : U32}
    (hok : TermStoreOK L s)
    (hn : n = .App a b ∧ binder = false ∨ n = .Lam a b ∧ binder = true ∨ n = .Pi a b ∧ binder = true)
    (hma : arenaCell s.«meta» a.val = some ma) (hmb : arenaCell s.«meta» b.val = some mb)
    (hfa : ma.free.val = 0) (hfb : mb.free.val = 0)
    (hm : scope_backend.Meta.combine ma mb binder 0#u32 = ok m)
    (h : scope_backend.Storage.append s n m = ok (idx, s')) :
    scope_backend.Storage.node s n false false = ok (some idx, s') := by
  have hla : a.val < arenaLen s.nodes := by rw [← hok.len]; exact arenaCell_some_lt hok.metasWF hma
  have hlb : b.val < arenaLen s.nodes := by rw [← hok.len]; exact arenaCell_some_lt hok.metasWF hmb
  have hfa' : ma.free = 0#u32 := UScalar.eq_of_val_eq (by simpa using hfa)
  have hfb' : mb.free = 0#u32 := UScalar.eq_of_val_eq (by simpa using hfb)
  have hca : scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call s a = ok ma := by
    unfold scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call
    simp only [lift, bind_ok]
    exact index_of_cell hok.metasWF (by rw [cast_usize_val]; exact hma)
  have hcb : scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call s b = ok mb := by
    unfold scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call
    simp only [lift, bind_ok]
    exact index_of_cell hok.metasWF (by rw [cast_usize_val]; exact hmb)
  have hmax : verified_metadata.max_free ma.free mb.free = ok 0#u32 := by
    simp [verified_metadata.max_free, hfa', hfb']
  unfold scope_backend.Storage.append at h
  obtain ⟨len, hlen, h⟩ := bind_eq_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hlv := arena_len_spec hlen
  cases o with
  | none => simp [core.option.Option.expect] at h
  | some val =>
    obtain ⟨idx', hidx, h⟩ := bind_eq_ok h
    simp only [core.option.Option.expect] at hidx
    cases Result.ok_injective hidx
    obtain ⟨na, hna, h⟩ := bind_eq_ok h
    obtain ⟨ma', hma', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hn3 : n = .App a b ∨ n = .Lam a b ∨ n = .Pi a b := by
      rcases hn with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    have hchild : verified_node_eq.children_before n len = ok true :=
      children_before_binary n hn3 (by rw [hlv]; exact hla) (by rw [hlv]; exact hlb)
    have hmeta : scope_backend.Storage.meta_of s n false = ok (some m) := by
      rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [scope_backend.Storage.meta_of, hca, hcb, hmax, hm]
    rcases hn with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp only [scope_backend.Storage.node, hlen, bind_ok, hchild, ↓reduceIte, Bool.false_eq_true, ho,
        hmeta, hna, hma']

#print axioms terms_import_node_store_ok


/-- `Terms::import_compound` (`term.rs:197-207`) of an application or binder whose raw term has no free
variable keeps `StoreOK`, only grows the node and metadata arenas, keeps the levels, and returns a handle
decoding to the raw term. -/
theorem terms_import_compound_store_ok {t t' : term.Terms} {n : expr_ast.Node} {i : U32} {r : RawTerm}
    (hok : StoreOK t.u.levels t.scope) (hr : RawOfNode (arenaCell t.scope.nodes) n r) (hfree : r.freeBound = 0)
    (h : term.Terms.import_compound t n = ok (i, t')) :
    t' = { t with scope := t'.scope } ∧ StoreOK t'.u.levels t'.scope ∧
      ArenaExtends t.scope.nodes t'.scope.nodes ∧ ArenaExtends t.scope.«meta» t'.scope.«meta» ∧
      RawTermDenotes (arenaCell t'.scope.nodes) i r := by
  have key : ∀ {a b : U32} {binder : Bool} {ma mb m : scope_backend.Meta} {s' : scope_backend.Storage},
      (n = .App a b ∧ binder = false ∨ n = .Lam a b ∧ binder = true ∨ n = .Pi a b ∧ binder = true) →
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t.scope.«meta» (UScalar.cast .Usize a) = ok ma →
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t.scope.«meta» (UScalar.cast .Usize b) = ok mb →
      scope_backend.Meta.combine ma mb binder 0#u32 = ok m →
      scope_backend.Storage.append t.scope n m = ok (i, s') →
      (∀ ra rb, RawTermDenotes (arenaCell t.scope.nodes) a ra → RawTermDenotes (arenaCell t.scope.nodes) b rb →
        ra.freeBound = 0 ∧ rb.freeBound = 0) →
      (∃ ra rb, RawTermDenotes (arenaCell t.scope.nodes) a ra ∧ RawTermDenotes (arenaCell t.scope.nodes) b rb) →
      t' = { t with scope := s' } →
      t' = { t with scope := t'.scope } ∧ StoreOK t'.u.levels t'.scope ∧
        ArenaExtends t.scope.nodes t'.scope.nodes ∧ ArenaExtends t.scope.«meta» t'.scope.«meta» ∧
        RawTermDenotes (arenaCell t'.scope.nodes) i r := by
    intro a b binder ma mb m s' hn ha hb hm happ hfr hex ht'
    have hma := arena_index_cell hok.terms.metasWF ha
    have hmb := arena_index_cell hok.terms.metasWF hb
    rw [cast_usize_val] at hma hmb
    obtain ⟨ra, rb, hra, hrb⟩ := hex
    obtain ⟨hfa, hfb⟩ := hfr ra rb hra hrb
    have hnode := append_eq_node hok.terms hn hma hmb
      (by rw [hok.terms.free _ _ _ hma hra, hfa]) (by rw [hok.terms.free _ _ _ hmb hrb, hfb]) hm happ
    have hlv : NodeLevelsOK (fun l => l.val < arenaLen t.u.levels) n := by
      rcases hn with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> trivial
    have hlc : NodeLevelsOK (LevelClosedA (arenaCell t.u.levels)) n := by
      rcases hn with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> trivial
    subst ht'
    obtain ⟨_, hx, hf, hxm, -⟩ := storage_node_spec hok.terms.wf hnode
    exact ⟨rfl, (storage_node_store_ok hok (fun _ => hlc) hlv hnode).1, hx, hxm, found_raw hf (hr.mono hx)⟩
  unfold term.Terms.import_compound at h
  cases n with
  | App a b =>
    obtain ⟨ra, rb, rfl, hra, hrb⟩ := hr
    simp only [lift, bind_ok] at h
    obtain ⟨ma, hma, h⟩ := bind_eq_ok h
    obtain ⟨mb, hmb, h⟩ := bind_eq_ok h
    obtain ⟨m, hm, h⟩ := bind_eq_ok h
    obtain ⟨⟨i2, s⟩, happ, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    simp only [RawTerm.freeBound, Nat.max_eq_zero_iff] at hfree
    exact key (.inl ⟨rfl, rfl⟩) hma hmb hm happ
      (fun _ _ h1 h2 => ⟨RawTermDenotes.functional hra h1 ▸ hfree.1, RawTermDenotes.functional hrb h2 ▸ hfree.2⟩)
      ⟨ra, rb, hra, hrb⟩ rfl
  | Lam a b =>
    obtain ⟨ra, rb, rfl, hra, hrb⟩ := hr
    simp only [lift, bind_ok] at h
    obtain ⟨ma, hma, h⟩ := bind_eq_ok h
    obtain ⟨mb, hmb, h⟩ := bind_eq_ok h
    obtain ⟨m, hm, h⟩ := bind_eq_ok h
    obtain ⟨⟨i2, s⟩, happ, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    simp only [RawTerm.freeBound, Nat.max_eq_zero_iff] at hfree
    exact key (.inr (.inl ⟨rfl, rfl⟩)) hma hmb hm happ
      (fun _ _ h1 h2 => ⟨RawTermDenotes.functional hra h1 ▸ hfree.1, RawTermDenotes.functional hrb h2 ▸ hfree.2⟩)
      ⟨ra, rb, hra, hrb⟩ rfl
  | Pi a b =>
    obtain ⟨ra, rb, rfl, hra, hrb⟩ := hr
    simp only [lift, bind_ok] at h
    obtain ⟨ma, hma, h⟩ := bind_eq_ok h
    obtain ⟨mb, hmb, h⟩ := bind_eq_ok h
    obtain ⟨m, hm, h⟩ := bind_eq_ok h
    obtain ⟨⟨i2, s⟩, happ, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    simp only [RawTerm.freeBound, Nat.max_eq_zero_iff] at hfree
    exact key (.inr (.inr ⟨rfl, rfl⟩)) hma hmb hm happ
      (fun _ _ h1 h2 => ⟨RawTermDenotes.functional hra h1 ▸ hfree.1, RawTermDenotes.functional hrb h2 ▸ hfree.2⟩)
      ⟨ra, rb, hra, hrb⟩ rfl
  | _ => simp at h

#print axioms terms_import_compound_store_ok

end Layered.Terms
