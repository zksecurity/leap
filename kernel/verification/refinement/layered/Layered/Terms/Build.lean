import LeapRefinement.Terms.NodeEq

/-!
# Term Construction (`scope_backend.rs`, `term.rs`: `Terms::node`)

`Terms::node` hash-conses a node into the term arena. Every index it returns from the hint index
is re-checked against the requested node by `verified_node_eq::same`, and a free variable found in
the cache is re-checked to be that variable, so its specification needs no model of the hint
index: the returned cell holds a node structurally equal (`NodeSame`) to the requested one, and
the arena only grows.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

theorem NodeSame.refl (n : expr_ast.Node) : NodeSame n n := by
  cases n <;> simp [NodeSame]

theorem cast_usize_val (a : U32) : (UScalar.cast .Usize a).val = a.val := by
  simp

/-- A reused index holds a node structurally equal to the requested one. -/
def Found (nodes : verified_arena.Arena expr_ast.Node) (node : expr_ast.Node) (id : U32) : Prop :=
  ∃ old, arenaCell nodes id.val = some old ∧ NodeSame old node

theorem matches_hint_true {s : scope_backend.Storage} {id : U32} {node : expr_ast.Node}
    {leaf : Bool} (hwf : InMemoryArenaWF s.nodes)
    (h : scope_backend.Storage.matches_hint s id node leaf = ok true) : Found s.nodes node id := by
  unfold scope_backend.Storage.matches_hint at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hoEq := arena_try_get ho hwf
  rw [cast_usize_val] at hoEq
  cases o with
  | none => cases Result.ok_injective h
  | some old =>
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b with
    | false => cases Result.ok_injective h
    | true => exact ⟨old, hoEq.symm, verified_node_eq_same_true hb⟩

private theorem find_hinted_loop0_loop0_found (s : scope_backend.Storage) (hash : U64)
    (node : expr_ast.Node) (leaf : Bool) (hwf : InMemoryArenaWF s.nodes) :
    ∀ iter out, scope_backend.Storage.find_hinted_loop0_loop0 iter s hash node leaf = ok out →
      ∀ id, out = .inr id → Found s.nodes node id := by
  partial_induct scope_backend.Storage.find_hinted_loop0_loop0
  intro loop ih iter out h id hout
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; cases hout
  | some id0 =>
    simp only [lift, bind_ok] at h
    obtain ⟨o1, _, h⟩ := bind_eq_ok h
    cases o1 with
    | none => exact ih _ _ h id hout
    | some old =>
      obtain ⟨fp, _, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨b, hb, h⟩ := bind_eq_ok h
        cases b with
        | true =>
          cases Result.ok_injective h
          cases hout
          exact matches_hint_true hwf hb
        | false => exact ih _ _ h id hout
      · exact ih _ _ h id hout

private theorem find_hinted_loop0_found (s : scope_backend.Storage) (hash : U64) (ib : Bool)
    (node : expr_ast.Node) (leaf : Bool) (hwf : InMemoryArenaWF s.nodes) :
    ∀ (next : Option U32) out,
      scope_backend.Storage.find_hinted_loop0 next s hash ib node leaf = ok out →
      ∀ id, out = some id → Found s.nodes node id := by
  partial_induct scope_backend.Storage.find_hinted_loop0
  intro loop ih next out h id hout
  cases next with
  | none =>
    split at h
    · obtain ⟨o, _, h⟩ := bind_eq_ok h
      cases o with
      | none => cases Result.ok_injective h; cases hout
      | some val =>
        simp only [lift, bind_ok] at h
        obtain ⟨iter, _, h⟩ := bind_eq_ok h
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        cases s1 with
        | inl _ => cases Result.ok_injective h; cases hout
        | inr i =>
          cases Result.ok_injective h
          cases hout
          exact find_hinted_loop0_loop0_found _ _ _ _ hwf _ _ hs1 _ rfl
    · cases Result.ok_injective h; cases hout
  | some id0 =>
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      cases Result.ok_injective h
      cases hout
      exact matches_hint_true hwf hb
    | false =>
      obtain ⟨next1, _, h⟩ := bind_eq_ok h
      exact ih _ _ h id hout

theorem find_hinted_found {s : scope_backend.Storage} {hash : U64} {ib : Bool}
    {node : expr_ast.Node} {leaf : Bool} {id : U32} (hwf : InMemoryArenaWF s.nodes)
    (h : scope_backend.Storage.find_hinted s hash ib node leaf = ok (some id)) :
    Found s.nodes node id := by
  unfold scope_backend.Storage.find_hinted at h
  simp only [lift, bind_ok] at h
  obtain ⟨next, _, h⟩ := bind_eq_ok h
  exact find_hinted_loop0_found _ _ _ _ _ hwf _ _ h id rfl

theorem next_index_some {len : Usize} {v : U32}
    (h : scope_backend.next_index len = ok (some v)) : v.val = len.val := by
  unfold scope_backend.next_index at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  have hsp := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec len
  rw [hr, WP.spec_ok] at hsp
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases r with
  | Err _ =>
    unfold core.result.Result.ok at ho
    cases Result.ok_injective ho
    unfold core.option.Option.filter at h
    cases Result.ok_injective h
  | Ok x =>
    unfold core.result.Result.ok at ho
    cases Result.ok_injective ho
    unfold core.option.Option.filter at h
    obtain ⟨keep, _, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h
      by_cases hle : len.val ≤ U32.max
      · obtain ⟨x', hx', hval⟩ := hsp.1 hle
        cases hx'
        exact hval
      · cases hsp.2 (by omega)
    · cases Result.ok_injective h


/-- The term storage arenas are in memory and in step: one metadata cell per node. -/
structure StorageWF (s : scope_backend.Storage) : Prop where
  nodes : InMemoryArenaWF s.nodes
  metaWF : InMemoryArenaWF s.«meta»
  len : arenaLen s.«meta» = arenaLen s.nodes

/-- Pushing one node and its metadata at a fresh index keeps `StorageWF` and writes the node
there. -/
private theorem push_both {s : scope_backend.Storage} {node : expr_ast.Node}
    {m : scope_backend.Meta} {a : verified_arena.Arena expr_ast.Node}
    {a1 : verified_arena.Arena scope_backend.Meta} {len : Usize}
    (hwf : StorageWF s) (hlen : verified_arena.Arena.len s.nodes = ok len)
    (ha : verified_arena.Arena.push s.nodes node = ok a)
    (ha1 : verified_arena.Arena.push s.«meta» m = ok a1) :
    InMemoryArenaWF a ∧ InMemoryArenaWF a1 ∧ arenaLen a1 = arenaLen a ∧ ArenaExtends s.nodes a ∧
      arenaCell a len.val = some node ∧ ArenaExtends s.«meta» a1 ∧ arenaLen a = len.val + 1 := by
  have hl := arena_len_spec hlen
  have hb : arenaLen s.nodes + 1 ≤ Usize.max + 1 := by
    have := len.hBounds
    simp only [UScalarTy.numBits] at this
    have hm : Usize.max + 1 = 2 ^ System.Platform.numBits := by
      simp [Usize.max, Usize.numBits]
    omega
  obtain ⟨hw, hx, hl', hc, _⟩ := arena_push_spec hwf.nodes hb ha
  obtain ⟨hw1, hx1, hl1', _, _⟩ := arena_push_spec hwf.metaWF (by rw [hwf.len]; exact hb) ha1
  exact ⟨hw, hw1, by rw [hl1', hl', hwf.len], hx, by rw [hl]; exact hc, hx1, by rw [hl', hl]⟩

theorem free_variable_spec {s s' : scope_backend.Storage} {var i : U32}
    (hwf : StorageWF s)
    (h : scope_backend.Storage.free_variable s var = ok (some i, s')) :
    StorageWF s' ∧ ArenaExtends s.nodes s'.nodes ∧ arenaCell s'.nodes i.val = some (.Free var) ∧
      ArenaExtends s.«meta» s'.«meta» ∧ (∀ k, arenaLen s.nodes ≤ k → k < arenaLen s'.nodes → k = i.val) := by
  unfold scope_backend.Storage.free_variable at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
  have hhit : ∀ p, sm = .inr p → p = (o, s) ∧ ∃ idx, o = some idx ∧
      arenaCell s.nodes idx.val = some (.Free var) := by
    intro p hp
    subst hp
    cases o with
    | none => cases Result.ok_injective hsm
    | some idx =>
      simp only [lift, bind_ok] at hsm
      obtain ⟨o1, ho1, hsm⟩ := bind_eq_ok hsm
      have hoEq := arena_try_get ho1 hwf.nodes
      rw [cast_usize_val] at hoEq
      obtain ⟨s1, hs1, hsm⟩ := bind_eq_ok hsm
      split at hs1
      · cases Result.ok_injective hs1; cases Result.ok_injective hsm
      · obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
        split at hs2
        · rename_i found
          split at hs2
          · rename_i hf
            cases Result.ok_injective hs2
            cases Result.ok_injective hs1
            cases Result.ok_injective hsm
            refine ⟨rfl, idx, rfl, ?_⟩
            rw [← hf]
            exact hoEq.symm
          · cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hsm
        · cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hsm
  cases sm with
  | inr p =>
    cases Result.ok_injective h
    obtain ⟨hp, idx, hidx, hcell⟩ := hhit _ rfl
    cases hp
    cases hidx
    exact ⟨hwf, ArenaExtends.refl _, hcell, ArenaExtends.refl _, fun k h1 h2 => absurd h2 (by omega)⟩
  | inl _ =>
    simp only [lift, bind_ok] at h
    split at h
    · obtain ⟨len, hlen, h⟩ := bind_eq_ok h
      obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
      cases o2 with
      | none => cases Result.ok_injective h
      | some val1 =>
        obtain ⟨a, ha, h⟩ := bind_eq_ok h
        obtain ⟨m, _, h⟩ := bind_eq_ok h
        obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
        obtain ⟨c, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨hw, hw1, hl, hx, hc, hxm, hla⟩ := push_both hwf hlen ha ha1
        have hlv := arena_len_spec hlen
        refine ⟨⟨hw, hw1, hl⟩, hx, ?_, hxm, fun k h1 h2 => ?_⟩
        · rw [next_index_some ho2]; exact hc
        · change k < arenaLen a at h2
          rw [next_index_some ho2]; omega
    · cases Result.ok_injective h

/-- `Storage::node` (`scope_backend.rs`): a returned index holds a node structurally equal to the
requested one, the node arena only grows, and `StorageWF` is kept. -/
theorem storage_node_spec {s s' : scope_backend.Storage} {node : expr_ast.Node} {leaf uh : Bool}
    {i : U32} (hwf : StorageWF s)
    (h : scope_backend.Storage.node s node leaf uh = ok (some i, s')) :
    StorageWF s' ∧ ArenaExtends s.nodes s'.nodes ∧ Found s'.nodes node i ∧
      ArenaExtends s.«meta» s'.«meta» ∧ (∀ k, arenaLen s.nodes ≤ k → k < arenaLen s'.nodes → k = i.val) := by
  unfold scope_backend.Storage.node at h
  split at h
  · rename_i var
    obtain ⟨hw, hx, hc, hxm, hnew⟩ := free_variable_spec hwf h
    exact ⟨hw, hx, ⟨_, hc, NodeSame.refl _⟩, hxm, hnew⟩
  · obtain ⟨len, hlen, h⟩ := bind_eq_ok h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨hash, _, h⟩ := bind_eq_ok h
      obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
      have hhit : ∀ p, sm = .inr p → p.2 = s ∧ ∃ id, p.1 = some id ∧ Found s.nodes node id := by
        intro p hp
        subst hp
        split at hsm
        · obtain ⟨ib, _, hsm⟩ := bind_eq_ok hsm
          obtain ⟨o, ho, hsm⟩ := bind_eq_ok hsm
          cases o with
          | none => cases Result.ok_injective hsm
          | some id =>
            cases Result.ok_injective hsm
            exact ⟨rfl, id, rfl, find_hinted_found hwf.nodes ho⟩
        · cases Result.ok_injective hsm
      cases sm with
      | inr p =>
        cases Result.ok_injective h
        obtain ⟨hp2, id, hp1, hf⟩ := hhit _ rfl
        simp only at hp1 hp2
        obtain rfl : i = id := Option.some.inj hp1
        subst hp2
        exact ⟨hwf, ArenaExtends.refl _, hf, ArenaExtends.refl _, fun k h1 h2 => absurd h2 (by omega)⟩
      | inl _ =>
        obtain ⟨o, ho, h⟩ := bind_eq_ok h
        cases o with
        | none => cases Result.ok_injective h
        | some val =>
          obtain ⟨o1, _, h⟩ := bind_eq_ok h
          cases o1 with
          | none => cases Result.ok_injective h
          | some m =>
            obtain ⟨a, ha, h⟩ := bind_eq_ok h
            obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨hw, hw1, hl, hx, hc, hxm, hla⟩ := push_both hwf hlen ha ha1
            have hlv := arena_len_spec hlen
            have hnew : ∀ k, arenaLen s.nodes ≤ k → k < arenaLen a → k = val.val := fun k h1 h2 => by
              rw [next_index_some ho]; omega
            have hcell : arenaCell a i.val = some node := by
              split at h
              · obtain ⟨_, _, h⟩ := bind_eq_ok h
                obtain ⟨_, _, h⟩ := bind_eq_ok h
                cases Result.ok_injective h
                rw [next_index_some ho]; exact hc
              · cases Result.ok_injective h
                rw [next_index_some ho]; exact hc
            split at h
            · obtain ⟨_, _, h⟩ := bind_eq_ok h
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              exact ⟨⟨hw, hw1, hl⟩, hx, ⟨node, hcell, NodeSame.refl _⟩, hxm, hnew⟩
            · cases Result.ok_injective h
              exact ⟨⟨hw, hw1, hl⟩, hx, ⟨node, hcell, NodeSame.refl _⟩, hxm, hnew⟩
    · cases Result.ok_injective h

/-- `Terms::node` (`term.rs:182-186`). -/
theorem terms_node_spec {t t' : term.Terms} {node : expr_ast.Node} {i : U32}
    (hwf : StorageWF t.scope) (h : term.Terms.node t node = ok (i, t')) :
    StorageWF t'.scope ∧ ArenaExtends t.scope.nodes t'.scope.nodes ∧ t'.u = t.u ∧
      Found t'.scope.nodes node i ∧ ArenaExtends t.scope.«meta» t'.scope.«meta» ∧
      (∀ k, arenaLen t.scope.nodes ≤ k → k < arenaLen t'.scope.nodes → k = i.val) := by
  unfold term.Terms.node at h
  obtain ⟨⟨o, s⟩, hc, h⟩ := bind_eq_ok h
  obtain ⟨i', hi', h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases o with
  | none => simp [core.option.Option.expect] at hi'
  | some j =>
    simp only [core.option.Option.expect] at hi'
    cases Result.ok_injective hi'
    unfold scope_backend.Storage.construct at hc
    obtain ⟨_, _, hc⟩ := bind_eq_ok hc
    obtain ⟨b, _, hc⟩ := bind_eq_ok hc
    split at hc
    · obtain ⟨leaf, _, hc⟩ := bind_eq_ok hc
      obtain ⟨hw, hx, hf, hxm, hnew⟩ := storage_node_spec hwf hc
      exact ⟨hw, hx, rfl, hf, hxm, hnew⟩
    · cases Result.ok_injective hc


/-! ### Structural comparison (`verified_structural::same`) -/

theorem arena_index_cell {α : Type} {a : verified_arena.Arena α} {i : Usize} {x : α}
    (hwf : InMemoryArenaWF a)
    (h : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i = ok x) :
    arenaCell a i.val = some x := by
  unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index at h
  exact arena_get h hwf

/-- The raw term a cell holding `l` decodes to, one constructor deep. -/
def RawOfNode (nodes : Nat → Option expr_ast.Node) (l : expr_ast.Node) (ra : RawTerm) : Prop :=
  match l with
  | .Bound i => ra = .bound i.val
  | .Free f => ra = .free f
  | .«Sort» u => ra = .sort u
  | .Const n us => ra = .const n (UniverseArgs.toList us)
  | .App x y => ∃ rx ry, ra = .app rx ry ∧ RawTermDenotes nodes x rx ∧ RawTermDenotes nodes y ry
  | .Lam x y => ∃ rx ry, ra = .lam rx ry ∧ RawTermDenotes nodes x rx ∧ RawTermDenotes nodes y ry
  | .Pi x y => ∃ rx ry, ra = .pi rx ry ∧ RawTermDenotes nodes x rx ∧ RawTermDenotes nodes y ry
  | .Let x y z => ∃ rx ry rz, ra = .letE rx ry rz ∧ RawTermDenotes nodes x rx ∧
      RawTermDenotes nodes y ry ∧ RawTermDenotes nodes z rz
  | .Proj n i x => ∃ rx, ra = .proj n i rx ∧ RawTermDenotes nodes x rx
  | .Nat k => ra = .natLit k.val
  | .Str t => ra = .strLit t

theorem raw_inv {nodes : Nat → Option expr_ast.Node} {a : U32} {l : expr_ast.Node} {ra : RawTerm}
    (hl : nodes a.val = some l) (h : RawTermDenotes nodes a ra) : RawOfNode nodes l ra := by
  cases h with
  | bound h1 => rw [hl] at h1; cases h1; rfl
  | free h1 => rw [hl] at h1; cases h1; rfl
  | sort h1 => rw [hl] at h1; cases h1; rfl
  | const h1 => rw [hl] at h1; cases h1; rfl
  | app h1 hx hy => rw [hl] at h1; cases h1; exact ⟨_, _, rfl, hx, hy⟩
  | lam h1 hx hy => rw [hl] at h1; cases h1; exact ⟨_, _, rfl, hx, hy⟩
  | pi h1 hx hy => rw [hl] at h1; cases h1; exact ⟨_, _, rfl, hx, hy⟩
  | letE h1 hx hy hz => rw [hl] at h1; cases h1; exact ⟨_, _, _, rfl, hx, hy, hz⟩
  | proj h1 hx => rw [hl] at h1; cases h1; exact ⟨_, rfl, hx⟩
  | natLit h1 => rw [hl] at h1; cases h1; rfl
  | strLit h1 => rw [hl] at h1; cases h1; rfl

/-- Cells holding `NodeSame` nodes decode to the same raw term. -/
theorem nodeSame_raw {nodes : Nat → Option expr_ast.Node} {a b : U32} {l r : expr_ast.Node}
    {ra rb : RawTerm} (hl : nodes a.val = some l) (hr : nodes b.val = some r) (hs : NodeSame l r)
    (hra : RawTermDenotes nodes a ra) (hrb : RawTermDenotes nodes b rb) : ra = rb := by
  have ia := raw_inv hl hra
  have ib := raw_inv hr hrb
  cases l <;> cases r <;> simp only [NodeSame] at hs <;> simp only [RawOfNode] at ia ib
  all_goals first
    | (subst ia; subst ib; subst hs; rfl)
    | (obtain ⟨rx, ry, rfl, hx, hy⟩ := ia
       obtain ⟨ru, rv, rfl, hu, hv⟩ := ib
       obtain ⟨rfl, rfl⟩ := hs
       rw [hx.functional hu, hy.functional hv])
    | (obtain ⟨rx, ry, rz, rfl, hx, hy, hz⟩ := ia
       obtain ⟨ru, rv, rw, rfl, hu, hv, hw⟩ := ib
       obtain ⟨rfl, rfl, rfl⟩ := hs
       rw [hx.functional hu, hy.functional hv, hz.functional hw])
    | (obtain ⟨rx, rfl, hx⟩ := ia
       obtain ⟨ru, rfl, hu⟩ := ib
       obtain ⟨rfl, rfl, rfl⟩ := hs
       rw [hx.functional hu])
    | (obtain ⟨rfl, hus⟩ := hs; subst ia; subst ib; rw [hus])
    | (subst ia; subst ib; rw [hs])

/-- `verified_structural::same` (`verified_structural.rs:7-22`): `true` means the two handles
decode to the same raw term. -/
theorem same_true (nodes : verified_arena.Arena expr_ast.Node) (hwf : InMemoryArenaWF nodes) :
    ∀ (a b : U32) (r : Bool), verified_structural.same nodes a b = ok r → r = true →
      ∀ ra rb, RawTermDenotes (arenaCell nodes) a ra → RawTermDenotes (arenaCell nodes) b rb →
        ra = rb := by
  partial_induct verified_structural.same
  intro loop ih a b r h hr ra rb hra hrb
  dsimp only at h
  split at h
  · rename_i hab
    subst hab
    exact hra.functional hrb
  · simp only [lift, bind_ok] at h
    replace h := bind_eq_ok h
    obtain ⟨left, hleft, h⟩ := h
    replace h := bind_eq_ok h
    obtain ⟨right, hright, h⟩ := h
    have hl := arena_index_cell hwf hleft
    have hrc := arena_index_cell hwf hright
    rw [cast_usize_val] at hl hrc
    replace h := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := h
    have key : (∃ x y u v, s = .inl (x, y, u, v) ∧
        ((left = .App x y ∧ right = .App u v) ∨ (left = .Lam x y ∧ right = .Lam u v) ∨
          (left = .Pi x y ∧ right = .Pi u v))) ∨
      (∃ b, s = .inr b ∧ (b = true →
        (∃ x y z u v w, left = .Let x y z ∧ right = .Let u v w ∧ loop x u = ok true ∧
          loop y v = ok true ∧ loop z w = ok true) ∨
        (∃ n i x m j y, left = .Proj n i x ∧ right = .Proj m j y ∧ n = m ∧ i = j ∧
          loop x y = ok true) ∨
        NodeSame left right)) := by
      split at hs <;> (try split at hs)
      all_goals first
        | (cases Result.ok_injective hs; exact .inl ⟨_, _, _, _, rfl, by simp⟩)
        | (obtain ⟨b1, hb1, hs⟩ := bind_eq_ok hs
           cases Result.ok_injective hs
           exact .inr ⟨_, rfl, fun hb => .inr (.inr (verified_node_eq_same_true (hb ▸ hb1)))⟩)
        | (obtain ⟨c1, hc1, hs⟩ := bind_eq_ok hs
           cases c1 with
           | false => cases Result.ok_injective hs; exact .inr ⟨_, rfl, fun hb => by cases hb⟩
           | true =>
             obtain ⟨c2, hc2, hs⟩ := bind_eq_ok hs
             cases c2 with
             | false => cases Result.ok_injective hs; exact .inr ⟨_, rfl, fun hb => by cases hb⟩
             | true =>
               obtain ⟨c3, hc3, hs⟩ := bind_eq_ok hs
               cases Result.ok_injective hs
               exact .inr ⟨_, rfl, fun hb => .inl ⟨_, _, _, _, _, _, rfl, rfl, hc1, hc2, hb ▸ hc3⟩⟩)
        | (split at hs
           · rename_i hnm
             split at hs
             · rename_i hij
               obtain ⟨c3, hc3, hs⟩ := bind_eq_ok hs
               cases Result.ok_injective hs
               simp only [core.cmp.impls.PartialEqU32.eq, decide_eq_true_eq] at hnm hij
               exact .inr ⟨_, rfl, fun hb => .inr (.inl ⟨_, _, _, _, _, _, rfl, rfl, hnm, hij, hb ▸ hc3⟩)⟩
             · cases Result.ok_injective hs; exact .inr ⟨_, rfl, fun hb => by cases hb⟩
           · cases Result.ok_injective hs; exact .inr ⟨_, rfl, fun hb => by cases hb⟩)
    rcases key with ⟨x, y, u, v, rfl, hk⟩ | ⟨b1, rfl, hb⟩
    · obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
      cases c1 with
      | false => cases Result.ok_injective h; cases hr
      | true =>
        subst hr
        rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        all_goals
          obtain ⟨rx, ry, rfl, hx, hy⟩ := raw_inv hl hra
          obtain ⟨ru, rv, rfl, hu, hv⟩ := raw_inv hrc hrb
          rw [ih _ _ _ hc1 rfl _ _ hx hu, ih _ _ _ h rfl _ _ hy hv]
    · cases Result.ok_injective h
      rcases hb hr with ⟨x, y, z, u, v, w, rfl, rfl, h1, h2, h3⟩ | ⟨n, i, x, m, j, y, rfl, rfl, rfl, rfl, h1⟩ |
        hsame
      · obtain ⟨rx, ry, rz, rfl, hx, hy, hz⟩ := raw_inv hl hra
        obtain ⟨ru, rv, rw, rfl, hu, hv, hw⟩ := raw_inv hrc hrb
        rw [ih _ _ _ h1 rfl _ _ hx hu, ih _ _ _ h2 rfl _ _ hy hv, ih _ _ _ h3 rfl _ _ hz hw]
      · obtain ⟨rx, rfl, hx⟩ := raw_inv hl hra
        obtain ⟨ru, rfl, hu⟩ := raw_inv hrc hrb
        rw [ih _ _ _ h1 rfl _ _ hx hu]
      · exact nodeSame_raw hl hrc hsame hra hrb

#print axioms find_hinted_found
#print axioms next_index_some
#print axioms terms_node_spec
#print axioms same_true

end Layered.Terms
