import Layered.Check.NdjsonBuilders
import Layered.Check.HasOcc
import Layered.Check.Unwind

/-!
# Install-Time Dependency Checks (`parse.rs:1631-1825`)

While reading a stream, `install` checks that every constant a declaration's type and value mention is
declared and visible: `check_dependencies_for` walks the term, marks each node it has checked in
`dep_graph.owner`, and stops at nodes already marked. A marked node's constants, and those of every
node below it, are declared. This is the footprint property the stream's assembly needs: each row
mentions only rows installed before it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- The constants a node names directly. -/
def nodeConsts : expr_ast.Node → List U32
  | .Const n _ => [n]
  | .Proj n _ _ => [n]
  | _ => []

/-- The constant `n` is named at or below the node `u`. -/
inductive ConstReach (nodes : Nat → Option expr_ast.Node) : U32 → U32 → Prop
  | here {u n : U32} {x : expr_ast.Node} : nodes u.val = some x → n ∈ nodeConsts x → ConstReach nodes u n
  | child {u c n : U32} {x : expr_ast.Node} :
      nodes u.val = some x → c ∈ nodeChildren x → ConstReach nodes c n → ConstReach nodes u n

/-- A constant the input declares and its views make visible, as `get_dependency` checks. -/
def Declared (inp : parse.Input) (n : U32) : Prop :=
  ∃ d, parse.views.Input.get_dependency inp n = ok (.Ok d)

/-- A walk from the worklist `todo` that turns the marks `M` into `M'` marks only nodes inside every set
that contains the worklist and is closed under children. -/
def MarksBound (nodes : Nat → Option expr_ast.Node) (M M' : U32 → Prop) (todo : List U32) : Prop :=
  ∀ P : U32 → Prop, (∀ u x, P u → nodes u.val = some x → ∀ c ∈ nodeChildren x, P c) → (∀ u ∈ todo, P u) →
    ∀ u, M' u → M u ∨ P u

/-- A node the dependency walk has checked. -/
def Marked (owner : alloc.vec.Vec U32) (u : U32) : Prop :=
  ∃ o, owner.val[u.val]? = some o ∧ o ≠ core.num.U32.MAX

/-- Every checked node is a node of the arena, names only declared constants, and each of its children is
checked, pending in the worklist `todo`, or names no constant at or below it. -/
def LocalClosed (inp : parse.Input) (nodes : Nat → Option expr_ast.Node) (owner : alloc.vec.Vec U32)
    (todo : List U32) : Prop :=
  (∀ u x, Marked owner u → nodes u.val = some x →
    (∀ n ∈ nodeConsts x, Declared inp n) ∧
    ∀ c ∈ nodeChildren x, Marked owner c ∨ c ∈ todo ∨ ∀ n, ¬ ConstReach nodes c n) ∧
  ∀ u, Marked owner u → ∃ x, nodes u.val = some x

/-- With nothing pending, a checked node names only declared constants at and below it. -/
theorem LocalClosed.reach {inp : parse.Input} {nodes : Nat → Option expr_ast.Node} {owner : alloc.vec.Vec U32}
    (h : LocalClosed inp nodes owner []) {u n : U32} (hr : ConstReach nodes u n) :
    Marked owner u → Declared inp n := by
  induction hr with
  | here hx hn => exact fun hm => (h.1 _ _ hm hx).1 _ hn
  | child hx hc _ ih =>
    intro hm
    rcases (h.1 _ _ hm hx).2 _ hc with hm' | hm' | hm'
    · exact ih hm'
    · cases hm'
    · exact absurd ‹ConstReach _ _ _› (hm' _)

#print axioms LocalClosed.reach


theorem declared_congr {inp inp' : parse.Input} (hv : inp'.views = inp.views) (he : inp'.env = inp.env)
    {n : U32} : Declared inp' n ↔ Declared inp n := by
  unfold Declared parse.views.Input.get_dependency parse.views.Input.check_dependency_visibility
  rw [hv, he]

theorem record_edge_owner {g g' : parse.DepGraph} {dep user : U32}
    (h : parse.DepGraph.record_edge g dep user = ok g') : g'.owner = g.owner := by
  unfold parse.DepGraph.record_edge at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      rfl
    · cases Result.ok_injective h; rfl
  · cases Result.ok_injective h; rfl

theorem string_literal_support_package {self self1 : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = ok (r, self1)) :
    ∃ b, self1 = { self with string_package := b } := by
  unfold parse.Input.string_literal_support at h
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).2; exact ⟨self.string_package, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨r1, -, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).2; exact ⟨self.string_package, rfl⟩
    | Ok _ =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · cases (Prod.mk.inj (Result.ok_injective h)).2; exact ⟨true, rfl⟩
      · obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).2; exact ⟨self.string_package, rfl⟩

theorem marked_set {owner owner' : alloc.vec.Vec U32} {e : U32} {v : U32} (hv : v ≠ core.num.U32.MAX)
    (hlen : e.val < owner.val.length) (h : owner'.val = owner.val.set e.val v) {u : U32} :
    Marked owner' u ↔ u = e ∨ Marked owner u := by
  unfold Marked
  rw [h]
  by_cases hu : u = e
  · subst hu
    simp only [List.getElem?_set_self hlen, Option.some.injEq, true_or, iff_true]
    exact ⟨v, rfl, hv⟩
  · have hne : u.val ≠ e.val := fun he => hu (UScalar.eq_of_val_eq he)
    rw [List.getElem?_set_ne (Ne.symm hne)]
    simp [hu]

/-- One step of the walk keeps `LocalClosed`: the popped node either keeps its mark (or names no
constant), or gets marked with its constants declared and its children pushed. -/
theorem localClosed_step {inp inp' : parse.Input} {nodes : Nat → Option expr_ast.Node}
    {owner owner' : alloc.vec.Vec U32} {todo1 todo' : List U32} {e : U32} {G : List U32}
    (hdecl : ∀ n, Declared inp' n ↔ Declared inp n)
    (hlc : LocalClosed inp nodes owner (todo1 ++ [e]))
    (hG : ∀ g ∈ G, Marked owner g ∨ g ∈ todo1 ++ [e] ∨ ∀ n, ¬ ConstReach nodes g n)
    (hstep : (owner' = owner ∧ todo' = todo1 ∧ (Marked owner e ∨ ∀ n, ¬ ConstReach nodes e n)) ∨
      (∃ v, v ≠ core.num.U32.MAX ∧ e.val < owner.val.length ∧ owner'.val = owner.val.set e.val v ∧
        ∃ x, nodes e.val = some x ∧ (Marked owner e ∨ ∀ n ∈ nodeConsts x, Declared inp n) ∧
          todo' = todo1 ++ nodeChildren x)) :
    LocalClosed inp' nodes owner' todo' ∧
      ∀ g ∈ G, Marked owner' g ∨ g ∈ todo' ∨ ∀ n, ¬ ConstReach nodes g n := by
  rcases hstep with ⟨rfl, rfl, he⟩ | ⟨v, hv, hlen, hset, x, hx, hcon, rfl⟩
  · refine ⟨⟨fun u y hm hy => ?_, hlc.2⟩, fun g hg => ?_⟩
    · obtain ⟨h1, h2⟩ := hlc.1 u y hm hy
      refine ⟨fun n hn => (hdecl n).mpr (h1 n hn), fun c hc => ?_⟩
      rcases h2 c hc with h | h | h
      · exact .inl h
      · rcases List.mem_append.mp h with h | h
        · exact .inr (.inl h)
        · simp only [List.mem_singleton] at h; subst h
          rcases he with he | he
          · exact .inl he
          · exact .inr (.inr he)
      · exact .inr (.inr h)
    · rcases hG g hg with h | h | h
      · exact .inl h
      · rcases List.mem_append.mp h with h | h
        · exact .inr (.inl h)
        · simp only [List.mem_singleton] at h; subst h
          rcases he with he | he
          · exact .inl he
          · exact .inr (.inr he)
      · exact .inr (.inr h)
  · have hmk := fun u => marked_set (owner := owner) (owner' := owner') hv hlen hset (u := u)
    refine ⟨⟨fun u y hm hy => ?_, fun u hm => ?_⟩, fun g hg => ?_⟩
    · rcases (hmk u).mp hm with rfl | hm0
      · rw [hx] at hy; cases hy
        refine ⟨fun n hn => (hdecl n).mpr ?_, fun c hc => .inr (.inl (List.mem_append_right _ hc))⟩
        rcases hcon with hcon | hcon
        · exact (hlc.1 _ _ hcon hx).1 n hn
        · exact hcon n hn
      · obtain ⟨h1, h2⟩ := hlc.1 u y hm0 hy
        refine ⟨fun n hn => (hdecl n).mpr (h1 n hn), fun c hc => ?_⟩
        rcases h2 c hc with h | h | h
        · exact .inl ((hmk c).mpr (.inr h))
        · rcases List.mem_append.mp h with h | h
          · exact .inr (.inl (List.mem_append_left _ h))
          · simp only [List.mem_singleton] at h; subst h
            exact .inl ((hmk _).mpr (.inl rfl))
        · exact .inr (.inr h)
    · rcases (hmk u).mp hm with rfl | hm0
      · exact ⟨x, hx⟩
      · exact hlc.2 u hm0
    · rcases hG g hg with h | h | h
      · exact .inl ((hmk g).mpr (.inr h))
      · rcases List.mem_append.mp h with h | h
        · exact .inr (.inl (List.mem_append_left _ h))
        · simp only [List.mem_singleton] at h; subst h
          exact .inl ((hmk _).mpr (.inl rfl))
      · exact .inr (.inr h)

#print axioms localClosed_step


private theorem owner_index {v : alloc.vec.Vec U32} {i : Usize} {x : U32}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i = ok x) : v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  cases hg : v.val[i.val]? with
  | none => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; exact absurd h (by simp)
  | some y => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; cases Result.ok_injective h; rfl

private theorem owner_set {v : alloc.vec.Vec U32} {i : Usize} {x : U32} {back : U32 → alloc.vec.Vec U32}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) v i = ok (x, back)) :
    ∀ y, (back y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x0, hx0, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact fun z => alloc.vec.Vec.set_val_eq v i z

theorem non_job_owner_ne {v : U32} (h : parse.NON_JOB_OWNER = ok v) : v ≠ core.num.U32.MAX := by
  intro he
  subst he
  unfold parse.NON_JOB_OWNER at h
  have := UScalar.sub_equiv core.num.U32.MAX 1#u32
  rw [h] at this
  simp at this

theorem checked_unowned_ne {v : U32} (h : parse.CHECKED_UNOWNED = ok v) : v ≠ core.num.U32.MAX := by
  intro he
  subst he
  unfold parse.CHECKED_UNOWNED at h
  have := UScalar.sub_equiv core.num.U32.MAX 2#u32
  rw [h] at this
  simp at this

#print axioms owner_set


private theorem push_val {v v' : alloc.vec.Vec U32} {x : U32}
    (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

/-- The goal of the dependency walk over the worklist `todo` from `self`. -/
abbrev DepWalkPost (self out : parse.Input) (G : List U32) : Prop :=
  out.t = self.t ∧ out.env = self.env ∧ out.views = self.views ∧ out.recording_deps = self.recording_deps ∧
    LocalClosed out (arenaCell self.t.scope.nodes) out.dep_graph.owner [] ∧
    ∀ g ∈ G, Marked out.dep_graph.owner g ∨ ∀ n, ¬ ConstReach (arenaCell self.t.scope.nodes) g n

private theorem noConst_leaf {nodes : Nat → Option expr_ast.Node} {e : U32} {x : expr_ast.Node}
    (hx : nodes e.val = some x) (hc : nodeConsts x = []) (hch : nodeChildren x = []) :
    ∀ n, ¬ ConstReach nodes e n := by
  intro n hr
  cases hr with
  | here hx' hn => rw [hx] at hx'; cases hx'; rw [hc] at hn; cases hn
  | child hx' hc' _ => rw [hx] at hx'; cases hx'; rw [hch] at hc'; cases hc'

/-- `check_dependencies_for`'s worklist loop (`parse.rs:1723-1825`): when it succeeds, every node it
checked names only declared constants at and below it, and so does every node it started from. -/
theorem dep_for_loop_ok (owner_id : U32) (is_job : Bool) (hid : owner_id ≠ core.num.U32.MAX) :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) out,
      parse.Input.check_dependencies_for_loop_loop todo self owner_id is_job = ok out → out.1 = .Ok () →
      InMemoryArenaWF self.t.scope.nodes →
      ∀ G : List U32, LocalClosed self (arenaCell self.t.scope.nodes) self.dep_graph.owner todo.val →
      (∀ g ∈ G, Marked self.dep_graph.owner g ∨ g ∈ todo.val ∨
        ∀ n, ¬ ConstReach (arenaCell self.t.scope.nodes) g n) →
      DepWalkPost self out.2.1 G ∧
        MarksBound (arenaCell self.t.scope.nodes) (Marked self.dep_graph.owner) (Marked out.2.1.dep_graph.owner)
          todo.val := by
  partial_induct parse.Input.check_dependencies_for_loop_loop
  intro loop ih todo self out h hok hwf G hlc hG
  obtain ⟨⟨o, todo1⟩, hpop, h⟩ := bind_eq_ok h
  obtain ⟨htd, ho⟩ := vec_pop_last hpop
  cases o with
  | none =>
    cases Result.ok_injective h
    have hnil : todo.val = [] := List.getLast?_eq_none_iff.mp ho.symm
    rw [hnil] at hlc hG
    exact ⟨⟨rfl, rfl, rfl, rfl, hlc, fun g hg => (hG g hg).elim .inl
      (fun h => h.elim (fun h => absurd h List.not_mem_nil) .inr)⟩, fun _ _ _ _ hu => .inl hu⟩
  | some e =>
    have htodo : todo.val = todo1.val ++ [e] := by
      rw [htd]
      exact (List.dropLast_append_getLast? e ho.symm).symm
    rw [htodo] at hlc hG ⊢
    obtain ⟨idx, hidx, h⟩ := bind_eq_ok h
    simp only [lift] at hidx
    cases Result.ok_injective hidx
    obtain ⟨prev, hprev, h⟩ := bind_eq_ok h
    have hprev' := owner_index hprev
    rw [U32.cast_Usize_val_eq] at hprev'
    have hlen : e.val < self.dep_graph.owner.val.length := (List.getElem?_eq_some_iff.mp hprev').1
    have hmk : prev ≠ core.num.U32.MAX → Marked self.dep_graph.owner e := fun hne => ⟨prev, hprev', hne⟩
    have cont : ∀ (self' : parse.Input) (todo' : alloc.vec.Vec U32),
        loop todo' self' owner_id is_job = ok out →
        self'.t = self.t → self'.env = self.env → self'.views = self.views →
        self'.recording_deps = self.recording_deps →
        ((self'.dep_graph.owner = self.dep_graph.owner ∧ todo'.val = todo1.val ∧
            (Marked self.dep_graph.owner e ∨ ∀ n, ¬ ConstReach (arenaCell self.t.scope.nodes) e n)) ∨
          (∃ v, v ≠ core.num.U32.MAX ∧ e.val < self.dep_graph.owner.val.length ∧
            self'.dep_graph.owner.val = self.dep_graph.owner.val.set e.val v ∧
            ∃ x, arenaCell self.t.scope.nodes e.val = some x ∧
              (Marked self.dep_graph.owner e ∨ ∀ n ∈ nodeConsts x, Declared self n) ∧
              todo'.val = todo1.val ++ nodeChildren x)) →
        DepWalkPost self out.2.1 G ∧
          MarksBound (arenaCell self.t.scope.nodes) (Marked self.dep_graph.owner) (Marked out.2.1.dep_graph.owner)
            (todo1.val ++ [e]) := by
      intro self' todo' hrec ht he hv hrd hst
      have hst' : (self'.dep_graph.owner = self.dep_graph.owner ∧ todo'.val = todo1.val ∧
            (Marked self.dep_graph.owner e ∨ ∀ n, ¬ ConstReach (arenaCell self.t.scope.nodes) e n)) ∨
          (∃ v, v ≠ core.num.U32.MAX ∧ e.val < self.dep_graph.owner.val.length ∧
            self'.dep_graph.owner.val = self.dep_graph.owner.val.set e.val v ∧
            ∃ x, arenaCell self.t.scope.nodes e.val = some x ∧
              (Marked self.dep_graph.owner e ∨ ∀ n ∈ nodeConsts x, Declared self n) ∧
              todo'.val = todo1.val ++ nodeChildren x) := hst
      obtain ⟨hlc', hG'⟩ := localClosed_step (inp' := self') (owner' := self'.dep_graph.owner) (todo' := todo'.val)
        (fun n => declared_congr hv he) hlc hG hst'
      obtain ⟨⟨h1, h2, h3, h0, h4, h5⟩, hb⟩ := ih todo' self' out hrec hok (by rw [ht]; exact hwf) G
        (by rw [ht]; exact hlc') (by rw [ht]; exact hG')
      refine ⟨⟨h1.trans ht, h2.trans he, h3.trans hv, h0.trans hrd, by rw [ht] at h4; exact h4,
        by rw [ht] at h5; exact h5⟩, ?_⟩
      intro P hcl htP u hu
      rw [ht] at hb
      have heP : P e := htP e (List.mem_append_right _ (List.mem_singleton_self e))
      have ht1 : ∀ c ∈ todo1.val, P c := fun c hc => htP c (List.mem_append_left _ hc)
      rcases hst' with ⟨hown, htd', -⟩ | ⟨v0, hv0, hlen0, hset0, x, hx, -, htd'⟩
      · rw [← hown]
        exact hb P hcl (by rw [htd']; exact ht1) u hu
      · have htd2 : ∀ c ∈ todo'.val, P c := by
          rw [htd']
          intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · exact ht1 c hc
          · exact hcl e x heP hx c hc
        rcases hb P hcl htd2 u hu with hm | hm
        · rcases (marked_set hv0 hlen0 hset0).mp hm with rfl | hm
          · exact .inr heP
          · exact .inl hm
        · exact .inr hm
    have herr : ∀ {e1 : error_ast.Error error.Diagnostic} {x : parse.Input} {v : alloc.vec.Vec U32},
        (ok (.Err e1, x, v) : Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
          parse.Input × alloc.vec.Vec U32)) = ok out → False := fun h => by
      cases Result.ok_injective h; cases hok
    have hset : ∀ {y : U32} {back : U32 → alloc.vec.Vec U32} (w : U32),
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) self.dep_graph.owner
          (UScalar.cast .Usize e) = ok (y, back) →
        (back w).val = self.dep_graph.owner.val.set e.val w := fun w hm => by
      rw [owner_set hm w, U32.cast_Usize_val_eq]
    obtain ⟨sv, hs, h⟩ := bind_eq_ok h
    cases is_job with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      split at hs
      · rename_i hne
        cases Result.ok_injective hs
        exact cont self todo1 h rfl rfl rfl rfl (.inl ⟨rfl, rfl, .inl (hmk (by simpa using hne))⟩)
      · rename_i hmax
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at hs1
        cases Result.ok_injective hs1
        obtain ⟨nd, hnd, hs⟩ := bind_eq_ok hs
        have hcell := arena_index_cell hwf hnd
        rw [U32.cast_Usize_val_eq] at hcell
        obtain ⟨s2, hs2, hs⟩ := bind_eq_ok hs
        obtain ⟨s3, hs3, hs⟩ := bind_eq_ok hs
        have hpush2 : ∀ {t0 t1 t2 : alloc.vec.Vec U32} {a b : U32}, alloc.vec.Vec.push t0 a = ok t1 →
            alloc.vec.Vec.push t1 b = ok t2 → t2.val = t0.val ++ [a, b] := fun h1 h2 => by
          rw [push_val h2, push_val h1]; simp
        cases nd with
        | Const n1 us =>
          obtain ⟨r, hr, hs2⟩ := bind_eq_ok hs2
          cases r with
          | Err e1 =>
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact (herr h).elim
          | Ok d =>
            obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
            obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact cont _ todo1 h rfl rfl rfl rfl (.inr ⟨i, non_job_owner_ne hi, hlen, hset i hmut, _, hcell,
              .inr (fun n hn => by simp only [nodeConsts, List.mem_singleton] at hn; subst hn; exact ⟨d, hr⟩),
              by simp [nodeChildren]⟩)
        | App a b | Lam a b | Pi a b =>
          cases Result.ok_injective hs2
          obtain ⟨⟨y, back⟩, hmut, hs3⟩ := bind_eq_ok hs3
          obtain ⟨i, hi, hs3⟩ := bind_eq_ok hs3
          obtain ⟨t3, hp3, hs3⟩ := bind_eq_ok hs3
          obtain ⟨t4, hp4, hs3⟩ := bind_eq_ok hs3
          cases Result.ok_injective hs3; cases Result.ok_injective hs
          exact cont _ t4 h rfl rfl rfl rfl (.inr ⟨i, checked_unowned_ne hi, hlen, hset i hmut, _, hcell,
            .inr (by simp [nodeConsts]), by rw [hpush2 hp3 hp4]; rfl⟩)
        | Let a b c =>
          obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
          obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
          obtain ⟨t2, hp2, hs2⟩ := bind_eq_ok hs2
          obtain ⟨t3, hp3, hs2⟩ := bind_eq_ok hs2
          obtain ⟨t4, hp4, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
          exact cont _ t4 h rfl rfl rfl rfl (.inr ⟨i, checked_unowned_ne hi, hlen, hset i hmut, _, hcell,
            .inr (by simp [nodeConsts]),
            by rw [push_val hp4, push_val hp3, push_val hp2]; simp [nodeChildren]⟩)
        | Proj n1 k a =>
          obtain ⟨r, hr, hs2⟩ := bind_eq_ok hs2
          cases r with
          | Err e1 =>
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact (herr h).elim
          | Ok d =>
            obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
            obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
            obtain ⟨t2, hp2, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact cont _ t2 h rfl rfl rfl rfl (.inr ⟨i, checked_unowned_ne hi, hlen, hset i hmut, _, hcell,
              .inr (fun n hn => by simp only [nodeConsts, List.mem_singleton] at hn; subst hn; exact ⟨d, hr⟩),
              by rw [push_val hp2]; simp [nodeChildren]⟩)
        | Nat k =>
          obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
          obtain ⟨r, -, hs2⟩ := bind_eq_ok hs2
          cases r with
          | Err e1 =>
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact (herr h).elim
          | Ok _ =>
            obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
            obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact cont _ todo1 h rfl rfl rfl rfl (.inr ⟨i, non_job_owner_ne hi, hlen, hset i hmut, _, hcell,
              .inr (by simp [nodeConsts]), by simp [nodeChildren]⟩)
        | Str k =>
          obtain ⟨⟨r, self1⟩, hsl, hs2⟩ := bind_eq_ok hs2
          obtain ⟨b, rfl⟩ := string_literal_support_package hsl
          cases r with
          | Err e1 =>
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact (herr h).elim
          | Ok _ =>
            obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
            obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact cont _ todo1 h rfl rfl rfl rfl (.inr ⟨i, non_job_owner_ne hi, hlen, hset i hmut, _, hcell,
              .inr (by simp [nodeConsts]), by simp [nodeChildren]⟩)
        | Bound k | Free k | «Sort» k =>
          cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
          exact cont self todo1 h rfl rfl rfl rfl (.inl ⟨rfl, rfl, .inr (noConst_leaf hcell rfl rfl)⟩)
    | true =>
      simp only [↓reduceIte] at hs
      split at hs
      · rename_i heq
        cases Result.ok_injective hs
        exact cont self todo1 h rfl rfl rfl rfl (.inl ⟨rfl, rfl, .inl (hmk (heq ▸ hid))⟩)
      · obtain ⟨s1, hs1, hj0⟩ := bind_eq_ok hs
        simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at hs1
        cases Result.ok_injective hs1
        obtain ⟨nd, hnd, hj1⟩ := bind_eq_ok hj0
        have hcell := arena_index_cell hwf hnd
        rw [U32.cast_Usize_val_eq] at hcell
        obtain ⟨s2, hs2, hj2⟩ := bind_eq_ok hj1
        -- the final answer from the shape of the node step
        have fin_inl : ∀ x todo', sv = .inl (x, todo') → loop todo' x owner_id true = ok out := by
          intro x todo' he; subst he; exact h
        have fin_job : ∀ x todo', sv = .inr (.inl (x, todo', owner_id, true)) →
            loop todo' x owner_id true = ok out := by
          intro x todo' he; subst he; exact h
        have fin_err : ∀ t, sv = .inr (.inr t) → (∃ e1, t.1 = .Err e1) → False := by
          intro t he ht; subst he
          obtain ⟨e1, he1⟩ := ht
          have := (Result.ok_injective h)
          subst this
          rw [he1] at hok; cases hok
        have route_edge : ∀ dg todo', s2 = .inr (.inl (dg, todo')) →
            sv = .inl ({ self with dep_graph := dg }, todo') := by
          intro dg todo' he; subst he
          obtain ⟨r3, hr3, hk3⟩ := bind_eq_ok hj2
          have e3 := Result.ok_injective hr3; subst e3
          obtain ⟨r4, hr4, hk4⟩ := bind_eq_ok hk3
          have e4 := Result.ok_injective hr4; subst e4
          exact (Result.ok_injective hk4).symm
        have route_set : ∀ x todo', s2 = .inr (.inr (.inl (x, todo'))) →
            sv = .inr (.inl (x, todo', owner_id, true)) := by
          intro x todo' he; subst he
          obtain ⟨r3, hr3, hk3⟩ := bind_eq_ok hj2
          have e3 := Result.ok_injective hr3; subst e3
          obtain ⟨r4, hr4, hk4⟩ := bind_eq_ok hk3
          have e4 := Result.ok_injective hr4; subst e4
          exact (Result.ok_injective hk4).symm
        have route_err : ∀ t, s2 = .inr (.inr (.inr t)) → sv = .inr (.inr t) := by
          intro t he; subst he
          obtain ⟨r3, hr3, hk3⟩ := bind_eq_ok hj2
          have e3 := Result.ok_injective hr3; subst e3
          obtain ⟨r4, hr4, hk4⟩ := bind_eq_ok hk3
          have e4 := Result.ok_injective hr4; subst e4
          exact (Result.ok_injective hk4).symm
        have hlt_ne : ∀ {i : U32}, prev < i → prev ≠ core.num.U32.MAX := fun {i} hp he => by
          subst he
          have h1 : i.val < 2 ^ 32 := by have := i.hmax; simpa using this
          have h2 : (core.num.U32.MAX).val = 2 ^ 32 - 1 := rfl
          have h3 : (core.num.U32.MAX).val < i.val := hp
          omega
        have hpush2 : ∀ {t0 t1 t2 : alloc.vec.Vec U32} {a b : U32}, alloc.vec.Vec.push t0 a = ok t1 →
            alloc.vec.Vec.push t1 b = ok t2 → t2.val = t0.val ++ [a, b] := fun h1 h2 => by
          rw [push_val h2, push_val h1]; simp
        cases nd with
        | App a b | Lam a b | Pi a b =>
          have e2 := Result.ok_injective hs2
          subst e2
          obtain ⟨r3, hr3, hk3⟩ := bind_eq_ok hj2
          generalize hcu0 : parse.CHECKED_UNOWNED = cu at hr3
          change (do let i ← cu; if prev < i then _ else _) = ok r3 at hr3
          obtain ⟨i, hi, hr3⟩ := bind_eq_ok hr3
          split at hr3
          · rename_i hlt
            obtain ⟨dg, hre, hr3⟩ := bind_eq_ok hr3
            have e3 := Result.ok_injective hr3; subst e3
            obtain ⟨r4, hr4, hk4⟩ := bind_eq_ok hk3
            have e4 := Result.ok_injective hr4; subst e4
            have hsv := (Result.ok_injective hk4).symm
            exact cont _ todo1 (fin_inl _ _ hsv) rfl rfl rfl rfl
              (.inl ⟨record_edge_owner hre, rfl, .inl (hmk (hlt_ne hlt))⟩)
          · obtain ⟨⟨y, back⟩, hmut, hr3⟩ := bind_eq_ok hr3
            obtain ⟨t3, hp3, hr3⟩ := bind_eq_ok hr3
            obtain ⟨t4, hp4, hr3⟩ := bind_eq_ok hr3
            have e3 := Result.ok_injective hr3; subst e3
            obtain ⟨r4, hr4, hk4⟩ := bind_eq_ok hk3
            have e4 := Result.ok_injective hr4; subst e4
            have hsv := (Result.ok_injective hk4).symm
            exact cont _ t4 (fin_job _ _ hsv) rfl rfl rfl rfl (.inr ⟨owner_id, hid, hlen, hset owner_id hmut, _, hcell,
              .inr (by simp [nodeConsts]), by rw [hpush2 hp3 hp4]; rfl⟩)
        | Const n1 us =>
          obtain ⟨s5, hs5, hc2⟩ := bind_eq_ok hs2
          cases s5 with
          | inl p =>
            obtain ⟨v, todo2⟩ := p
            have hown : todo2 = todo1 ∧ ((v = self.dep_graph.owner ∧ prev ≠ core.num.U32.MAX) ∨
                ∃ i, i ≠ core.num.U32.MAX ∧ v.val = self.dep_graph.owner.val.set e.val i ∧ Declared self n1) := by
              split at hs5
              · obtain ⟨r, hr, hs5⟩ := bind_eq_ok hs5
                cases r with
                | Err _ => cases Result.ok_injective hs5
                | Ok d =>
                  obtain ⟨⟨y, back⟩, hmut, hs5⟩ := bind_eq_ok hs5
                  obtain ⟨i, hi, hs5⟩ := bind_eq_ok hs5
                  cases Result.ok_injective hs5
                  exact ⟨rfl, .inr ⟨i, non_job_owner_ne hi, hset i hmut, d, hr⟩⟩
              · rename_i hpm
                cases Result.ok_injective hs5
                exact ⟨rfl, .inl ⟨rfl, hpm⟩⟩
            obtain ⟨htd2, hv⟩ := hown
            subst htd2
            obtain ⟨_, -, hc2⟩ := bind_eq_ok hc2
            obtain ⟨o1, -, hc2⟩ := bind_eq_ok hc2
            have hfin : ∀ dg : parse.DepGraph, dg.owner = v →
                s2 = .inr (.inr (.inl ({ self with dep_graph := dg }, todo2))) → DepWalkPost self out.2.1 G ∧
                  MarksBound (arenaCell self.t.scope.nodes) (Marked self.dep_graph.owner)
                    (Marked out.2.1.dep_graph.owner) (todo2.val ++ [e]) := by
              intro dg hdg hs2'
              have hl := fin_job _ _ (route_set _ _ hs2')
              rcases hv with ⟨rfl, hpm⟩ | ⟨i, hi, hvs, hdcl⟩
              · exact cont _ todo2 hl rfl rfl rfl rfl (.inl ⟨hdg, rfl, .inl (hmk hpm)⟩)
              · exact cont _ todo2 hl rfl rfl rfl rfl (.inr ⟨i, hi, hlen, by rw [hdg, hvs], _, hcell,
                  .inr (fun n hn => by simp only [nodeConsts, List.mem_singleton] at hn; subst hn; exact hdcl),
                  by simp [nodeChildren]⟩)
            cases o1 with
            | none => exact hfin _ rfl (Result.ok_injective hc2).symm
            | some dep =>
              obtain ⟨dg, hre, hc2⟩ := bind_eq_ok hc2
              exact hfin dg (record_edge_owner hre) (Result.ok_injective hc2).symm
          | inr t =>
            have hte : ∃ e1, t.1 = .Err e1 := by
              split at hs5
              · obtain ⟨r, -, hs5⟩ := bind_eq_ok hs5
                cases r with
                | Err e1 => cases Result.ok_injective hs5; exact ⟨e1, rfl⟩
                | Ok _ =>
                  obtain ⟨_, -, hs5⟩ := bind_eq_ok hs5
                  obtain ⟨_, -, hs5⟩ := bind_eq_ok hs5
                  cases Result.ok_injective hs5
              · cases Result.ok_injective hs5
            exact (fin_err t (route_err t (Result.ok_injective hc2).symm) hte).elim
        | Let a b c =>
          generalize hcu0 : parse.CHECKED_UNOWNED = cu at hs2
          change (do let i ← cu; if prev < i then _ else _) = ok s2 at hs2
          obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
          split at hs2
          · rename_i hlt
            obtain ⟨dg, hre, hs2⟩ := bind_eq_ok hs2
            exact cont _ todo1 (fin_inl _ _ (route_edge _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl rfl
              (.inl ⟨record_edge_owner hre, rfl, .inl (hmk (hlt_ne hlt))⟩)
          · obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
            obtain ⟨t2, hp2, hs2⟩ := bind_eq_ok hs2
            obtain ⟨t3, hp3, hs2⟩ := bind_eq_ok hs2
            obtain ⟨t4, hp4, hs2⟩ := bind_eq_ok hs2
            exact cont _ t4 (fin_job _ _ (route_set _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl rfl
              (.inr ⟨owner_id, hid, hlen, hset owner_id hmut, _, hcell, .inr (by simp [nodeConsts]),
                by rw [push_val hp4, push_val hp3, push_val hp2]; simp [nodeChildren]⟩)
        | Proj n1 k a =>
          generalize hcu0 : parse.CHECKED_UNOWNED = cu at hs2
          change (do let i ← cu; if prev < i then _ else _) = ok s2 at hs2
          obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
          split at hs2
          · rename_i hlt
            obtain ⟨dg, hre, hs2⟩ := bind_eq_ok hs2
            exact cont _ todo1 (fin_inl _ _ (route_edge _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl rfl
              (.inl ⟨record_edge_owner hre, rfl, .inl (hmk (hlt_ne hlt))⟩)
          · obtain ⟨s5, hs5, hc2⟩ := bind_eq_ok hs2
            cases s5 with
            | inl todo2 =>
              have hd : todo2 = todo1 ∧ (Marked self.dep_graph.owner e ∨ Declared self n1) := by
                split at hs5
                · obtain ⟨r, hr, hs5⟩ := bind_eq_ok hs5
                  cases r with
                  | Err _ => cases Result.ok_injective hs5
                  | Ok d => cases Result.ok_injective hs5; exact ⟨rfl, .inr ⟨d, hr⟩⟩
                · rename_i hpm
                  cases Result.ok_injective hs5; exact ⟨rfl, .inl (hmk hpm)⟩
              obtain ⟨htd2, hdc⟩ := hd
              subst htd2
              obtain ⟨⟨y, back⟩, hmut, hc2⟩ := bind_eq_ok hc2
              obtain ⟨_, -, hc2⟩ := bind_eq_ok hc2
              obtain ⟨o1, -, hc2⟩ := bind_eq_ok hc2
              obtain ⟨dg, hdg, hc2⟩ := bind_eq_ok hc2
              obtain ⟨t3, hp3, hc2⟩ := bind_eq_ok hc2
              have hown : dg.owner = back owner_id := by
                cases o1 with
                | none => cases Result.ok_injective hdg; rfl
                | some _ => exact record_edge_owner hdg
              exact cont _ t3 (fin_job _ _ (route_set _ _ (Result.ok_injective hc2).symm)) rfl rfl rfl rfl
                (.inr ⟨owner_id, hid, hlen, by rw [hown, hset owner_id hmut], _, hcell,
                  (hdc.imp id fun hd n hn => by simp only [nodeConsts, List.mem_singleton] at hn; subst hn; exact hd),
                  by rw [push_val hp3]; simp [nodeChildren]⟩)
            | inr t =>
              have hte : ∃ e1, t.1 = .Err e1 := by
                split at hs5
                · obtain ⟨r, -, hs5⟩ := bind_eq_ok hs5
                  cases r with
                  | Err e1 => cases Result.ok_injective hs5; exact ⟨e1, rfl⟩
                  | Ok _ => cases Result.ok_injective hs5
                · cases Result.ok_injective hs5
              exact (fin_err t (route_err t (Result.ok_injective hc2).symm) hte).elim
        | Nat k =>
          change (if prev = core.num.U32.MAX then _ else _) = ok s2 at hs2
          split at hs2
          · obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
            obtain ⟨r, -, hs2⟩ := bind_eq_ok hs2
            cases r with
            | Err e1 =>
              exact (fin_err _ (route_err _ (Result.ok_injective hs2).symm) ⟨e1, rfl⟩).elim
            | Ok _ =>
              obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
              obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
              exact cont _ todo1 (fin_job _ _ (route_set _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl rfl
                (.inr ⟨i, non_job_owner_ne hi, hlen, hset i hmut, _, hcell, .inr (by simp [nodeConsts]),
                  by simp [nodeChildren]⟩)
          · rename_i hpm
            exact cont self todo1 (fin_job _ _ (route_set _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl rfl
              (.inl ⟨rfl, rfl, .inl (hmk hpm)⟩)
        | Str k =>
          change (if prev = core.num.U32.MAX then _ else _) = ok s2 at hs2
          split at hs2
          · obtain ⟨⟨r, self1⟩, hsl, hs2⟩ := bind_eq_ok hs2
            obtain ⟨b, rfl⟩ := string_literal_support_package hsl
            cases r with
            | Err e1 =>
              exact (fin_err _ (route_err _ (Result.ok_injective hs2).symm) ⟨e1, rfl⟩).elim
            | Ok _ =>
              obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
              obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
              exact cont _ todo1 (fin_job _ _ (route_set _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl rfl
                (.inr ⟨i, non_job_owner_ne hi, hlen, hset i hmut, _, hcell, .inr (by simp [nodeConsts]),
                  by simp [nodeChildren]⟩)
          · rename_i hpm
            exact cont self todo1 (fin_job _ _ (route_set _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl rfl
              (.inl ⟨rfl, rfl, .inl (hmk hpm)⟩)
        | Bound k | Free k | «Sort» k =>
          exact cont self todo1 (fin_job _ _ (route_set _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl rfl
            (.inl ⟨rfl, rfl, .inr (noConst_leaf hcell rfl rfl)⟩)

#print axioms dep_for_loop_ok


/-- Growing the owner table with unchecked entries keeps which nodes are checked. -/
theorem marked_resize {v v' : alloc.vec.Vec U32} {n : Usize} (hn : v.val.length ≤ n.val)
    (h : alloc.vec.Vec.resize core.clone.CloneU32 v n core.num.U32.MAX = ok v') (u : U32) :
    Marked v' u ↔ Marked v u := by
  have hsp := alloc.vec.Vec.resize_spec core.clone.CloneU32 v n core.num.U32.MAX rfl
  rw [h, WP.spec_ok] at hsp
  unfold Marked
  rw [hsp]
  unfold List.resize
  simp only [Nat.zero_le, ↓reduceIte]
  constructor
  · rintro ⟨o, ho, hne⟩
    refine ⟨o, ?_, hne⟩
    rcases Nat.lt_or_ge u.val (List.take n.val v.val).length with hu | hu
    · rw [List.getElem?_append_left hu] at ho
      rw [List.getElem?_take] at ho
      split at ho
      · exact ho
      · cases ho
    · rw [List.getElem?_append_right hu, List.getElem?_replicate] at ho
      split at ho
      · cases ho; exact absurd rfl hne
      · cases ho
  · rintro ⟨o, ho, hne⟩
    refine ⟨o, ?_, hne⟩
    have hu : u.val < v.val.length := (List.getElem?_eq_some_iff.mp ho).1
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_take, ite_eq_left_iff.mpr (fun hh => absurd (by omega) hh)]
    exact ho

theorem LocalClosed.mono_todo {inp : parse.Input} {nodes : Nat → Option expr_ast.Node} {owner : alloc.vec.Vec U32}
    {todo todo' : List U32} (h : LocalClosed inp nodes owner todo) (hs : ∀ c ∈ todo, c ∈ todo') :
    LocalClosed inp nodes owner todo' :=
  ⟨fun u x hm hx => ⟨(h.1 u x hm hx).1, fun c hc => ((h.1 u x hm hx).2 c hc).imp id (Or.imp (hs c) id)⟩, h.2⟩

#print axioms marked_resize


/-- `check_dependencies_for` (`parse.rs:1652-1675`): when it succeeds, every constant named at or below
its root is declared, and the checked nodes stay closed. -/
theorem dep_for_ok {self self' : parse.Input} {root owner_id : U32}
    (hid : owner_id ≠ core.num.U32.MAX) (hwf : InMemoryArenaWF self.t.scope.nodes)
    (hlc : LocalClosed self (arenaCell self.t.scope.nodes) self.dep_graph.owner [])
    (h : parse.Input.check_dependencies_for self root owner_id = ok (.Ok (), self')) :
    self'.t = self.t ∧ self'.env = self.env ∧ self'.views = self.views ∧ self'.recording_deps = self.recording_deps ∧
      LocalClosed self' (arenaCell self.t.scope.nodes) self'.dep_graph.owner [] ∧
      (∀ n, ConstReach (arenaCell self.t.scope.nodes) root n → Declared self n) ∧
      MarksBound (arenaCell self.t.scope.nodes) (Marked self.dep_graph.owner) (Marked self'.dep_graph.owner) [root] := by
  unfold parse.Input.check_dependencies_for at h
  obtain ⟨sc, hsc, h⟩ := bind_eq_ok h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at hsc
  cases Result.ok_injective hsc
  obtain ⟨nn, -, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  have hmv : ∀ u, Marked v u ↔ Marked self.dep_graph.owner u := by
    split at hv
    · rename_i hlt
      have hle : self.dep_graph.owner.val.length ≤ nn.val := by
        have h1 : (alloc.vec.Vec.len self.dep_graph.owner).val < nn.val := hlt
        exact Nat.le_of_lt (by simpa [alloc.vec.Vec.len] using h1)
      exact marked_resize hle hv
    · cases Result.ok_injective hv; exact fun _ => Iff.rfl
  have hlcv : ∀ (inp : parse.Input), inp.views = self.views → inp.env = self.env →
      ∀ (w : alloc.vec.Vec U32), (∀ u, Marked w u ↔ Marked v u) →
      LocalClosed inp (arenaCell self.t.scope.nodes) w [] := by
    intro inp hvw hen w hw
    refine ⟨fun u x hm hx => ?_, fun u hm => hlc.2 u ((hmv u).mp ((hw u).mp hm))⟩
    obtain ⟨h1, h2⟩ := hlc.1 u x ((hmv u).mp ((hw u).mp hm)) hx
    refine ⟨fun n hn => (declared_congr hvw hen).mpr (h1 n hn), fun c hc => ?_⟩
    rcases h2 c hc with hc | hc | hc
    · exact .inl ((hw c).mpr ((hmv c).mpr hc))
    · cases hc
    · exact .inr (.inr hc)
  generalize hnj0 : parse.NON_JOB_OWNER = nj0 at h
  obtain ⟨nj, hnj, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  simp only [lift] at hi2
  cases Result.ok_injective hi2
  obtain ⟨rp, hrp, h⟩ := bind_eq_ok h
  have hrp' := owner_index hrp
  rw [U32.cast_Usize_val_eq] at hrp'
  have hroot : rp ≠ core.num.U32.MAX → ∀ n, ConstReach (arenaCell self.t.scope.nodes) root n → Declared self n :=
    fun hne n hr => LocalClosed.reach (hlcv self rfl rfl v (fun _ => Iff.rfl)) hr ⟨rp, hrp', hne⟩
  obtain ⟨s1, hs1, hk⟩ := bind_eq_ok h
  have fast : ∀ (x : parse.Input), s1 = .inr (.Ok (), x) → x.t = self.t → x.env = self.env →
      x.views = self.views → x.recording_deps = self.recording_deps → (∀ u, Marked x.dep_graph.owner u ↔ Marked v u) → rp ≠ core.num.U32.MAX →
      self'.t = self.t ∧ self'.env = self.env ∧ self'.views = self.views ∧ self'.recording_deps = self.recording_deps ∧
        LocalClosed self' (arenaCell self.t.scope.nodes) self'.dep_graph.owner [] ∧
        (∀ n, ConstReach (arenaCell self.t.scope.nodes) root n → Declared self n) ∧
        MarksBound (arenaCell self.t.scope.nodes) (Marked self.dep_graph.owner) (Marked self'.dep_graph.owner)
          [root] := by
    intro x he ht hen hvw hrd hm hne
    subst he
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hk)
    exact ⟨ht, hen, hvw, hrd, hlcv x hvw hen _ hm, hroot hne,
      fun _ _ _ u hu => .inl ((hmv u).mp ((hm u).mp hu))⟩
  have slow : s1 = .inl () →
      self'.t = self.t ∧ self'.env = self.env ∧ self'.views = self.views ∧ self'.recording_deps = self.recording_deps ∧
        LocalClosed self' (arenaCell self.t.scope.nodes) self'.dep_graph.owner [] ∧
        (∀ n, ConstReach (arenaCell self.t.scope.nodes) root n → Declared self n) ∧
        MarksBound (arenaCell self.t.scope.nodes) (Marked self.dep_graph.owner) (Marked self'.dep_graph.owner)
          [root] := by
    intro he
    subst he
    obtain ⟨⟨tk, v1⟩, -, hk⟩ := bind_eq_ok hk
    obtain ⟨todo1, htc, hk⟩ := bind_eq_ok hk
    have htc' : todo1.val = [] := by unfold alloc.vec.Vec.clear at htc; cases Result.ok_injective htc; rfl
    obtain ⟨todo2, htp, hk⟩ := bind_eq_ok hk
    have htp' : todo2.val = [root] := by rw [push_val htp, htc']; rfl
    obtain ⟨⟨result, self1, todo3⟩, hl, hk⟩ := bind_eq_ok hk
    obtain ⟨hres, rfl⟩ := Prod.mk.inj (Result.ok_injective hk)
    unfold parse.Input.check_dependencies_for_loop at hl
    obtain ⟨⟨h1, h2, h3, h0, h4, h5⟩, hb⟩ := dep_for_loop_ok owner_id _ hid todo2 _ _ hl hres hwf [root]
      ((hlcv { self with dep_graph := { self.dep_graph with owner := v }, dep_todo := v1 } rfl rfl v
        (fun _ => Iff.rfl)).mono_todo (fun c hc => by cases hc))
      (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact .inr (.inl (by rw [htp']; simp)))
    refine ⟨h1, h2, h3, h0, ⟨fun u x hm hx => ?_, h4.2⟩, fun n hr => ?_,
      fun P hcl hrP u hu => (hb P hcl (by rw [htp']; exact hrP) u hu).imp (hmv u).mp id⟩
    · obtain ⟨c1, c2⟩ := h4.1 u x hm hx
      exact ⟨fun n hn => (declared_congr rfl rfl).mpr ((declared_congr h3 h2).mpr ((declared_congr h3 h2).mp (c1 n hn))), c2⟩
    · rcases h5 root (List.mem_singleton_self _) with hm | hm
      · exact (declared_congr h3 h2).mp (LocalClosed.reach h4 hr hm)
      · exact absurd hr (hm n)
  split at hs1
  · -- a job owner
    split at hs1
    · rename_i heq
      cases Result.ok_injective hs1
      exact fast _ rfl rfl rfl rfl rfl (fun _ => Iff.rfl) (heq ▸ hid)
    · generalize hcu0 : parse.CHECKED_UNOWNED = cu at hs1
      change (do let i3 ← cu; if rp < i3 then _ else _) = ok s1 at hs1
      obtain ⟨i3, hi3, hs1⟩ := bind_eq_ok hs1
      split at hs1
      · rename_i hlt
        have hne : rp ≠ core.num.U32.MAX := fun he => by
          subst he
          have hb1 : i3.val < 2 ^ 32 := by have := i3.hmax; simpa using this
          have hb2 : (core.num.U32.MAX).val = 2 ^ 32 - 1 := rfl
          have hb3 : (core.num.U32.MAX).val < i3.val := hlt
          omega
        obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨nd, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨bc, -, hs1⟩ := bind_eq_ok hs1
        split at hs1
        · exact slow (Result.ok_injective hs1).symm
        · obtain ⟨dg, hre, hs1⟩ := bind_eq_ok hs1
          exact fast _ (Result.ok_injective hs1).symm rfl rfl rfl rfl
            (fun u => by rw [record_edge_owner hre]) hne
      · exact slow (Result.ok_injective hs1).symm
  · -- the non-job owner
    split at hs1
    · rename_i hne
      cases Result.ok_injective hs1
      exact fast _ rfl rfl rfl rfl rfl (fun _ => Iff.rfl) (by simpa using hne)
    · exact slow (Result.ok_injective hs1).symm

#print axioms dep_for_ok


/-! ### Without job recording -/

/-- A node the plain dependency walk has reached. -/
def MarkedB (deps : alloc.vec.Vec Bool) (u : U32) : Prop := deps.val[u.val]? = some true

/-- Every reached node is pending in the worklist, or is a node of the arena that names only declared
constants and has all its children reached. -/
def ClosedB (inp : parse.Input) (nodes : Nat → Option expr_ast.Node) (deps : alloc.vec.Vec Bool)
    (todo : List U32) : Prop :=
  (∀ u x, MarkedB deps u → nodes u.val = some x →
    u ∈ todo ∨ ((∀ n ∈ nodeConsts x, Declared inp n) ∧ ∀ c ∈ nodeChildren x, MarkedB deps c)) ∧
  ∀ u, MarkedB deps u → u ∈ todo ∨ ∃ x, nodes u.val = some x

/-- With nothing pending, a reached node names only declared constants at and below it. -/
theorem ClosedB.reach {inp : parse.Input} {nodes : Nat → Option expr_ast.Node} {deps : alloc.vec.Vec Bool}
    (h : ClosedB inp nodes deps []) {u n : U32} (hr : ConstReach nodes u n) :
    MarkedB deps u → Declared inp n := by
  induction hr with
  | here hx hn =>
    intro hm
    rcases h.1 _ _ hm hx with hm' | hm'
    · cases hm'
    · exact hm'.1 _ hn
  | child hx hc _ ih =>
    intro hm
    rcases h.1 _ _ hm hx with hm' | hm'
    · cases hm'
    · exact ih (hm'.2 _ hc)

#print axioms ClosedB.reach

/-- A marking step keeps every reached node reached and pushes each newly reached node onto the
worklist. -/
def MarkStep (deps : alloc.vec.Vec Bool) (todo : List U32) (deps' : alloc.vec.Vec Bool) (todo' : List U32) :
    Prop :=
  (∀ u, MarkedB deps u → MarkedB deps' u) ∧ (∀ u, MarkedB deps' u → MarkedB deps u ∨ u ∈ todo') ∧
    ∀ u ∈ todo, u ∈ todo'

theorem MarkStep.refl (deps : alloc.vec.Vec Bool) (todo : List U32) : MarkStep deps todo deps todo :=
  ⟨fun _ h => h, fun _ h => .inl h, fun _ h => h⟩

theorem MarkStep.trans {d1 d2 d3 : alloc.vec.Vec Bool} {t1 t2 t3 : List U32} (h1 : MarkStep d1 t1 d2 t2)
    (h2 : MarkStep d2 t2 d3 t3) : MarkStep d1 t1 d3 t3 :=
  ⟨fun u h => h2.1 u (h1.1 u h), fun u h => (h2.2.1 u h).elim (fun h => (h1.2.1 u h).imp id (h2.2.2 u)) .inr,
    fun u h => h2.2.2 u (h1.2.2 u h)⟩

/-- Setting a node's flag in the plain walk's table reaches it and keeps every other reached node. -/
theorem bool_mark {deps : alloc.vec.Vec Bool} {c : U32} {b1 : Bool} {back : Bool → alloc.vec.Vec Bool}
    (hm : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) deps (UScalar.cast .Usize c) =
      ok (b1, back)) :
    deps.val[c.val]? = some b1 ∧ ∀ u, MarkedB (back true) u ↔ u = c ∨ MarkedB deps u := by
  rw [alloc.vec.Vec.index_mut_slice_index] at hm
  unfold alloc.vec.Vec.index_mut_usize at hm
  obtain ⟨x0, hx0, hm⟩ := bind_eq_ok hm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hm)
  have hget : deps.val[(UScalar.cast .Usize c : Usize).val]? = some x0 := by
    unfold alloc.vec.Vec.index_usize at hx0
    cases hg : deps.val[(UScalar.cast .Usize c : Usize).val]? with
    | none => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at hx0; exact absurd hx0 (by simp)
    | some y => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at hx0; cases Result.ok_injective hx0; rfl
  rw [U32.cast_Usize_val_eq] at hget
  have hlen : c.val < deps.val.length := (List.getElem?_eq_some_iff.mp hget).1
  refine ⟨hget, fun u => ?_⟩
  unfold MarkedB
  rw [alloc.vec.Vec.set_val_eq, U32.cast_Usize_val_eq]
  by_cases hu : u = c
  · subst hu
    simp [List.getElem?_set_self hlen]
  · have hne : u.val ≠ c.val := fun he => hu (UScalar.eq_of_val_eq he)
    rw [List.getElem?_set_ne (Ne.symm hne)]
    simp [hu]

/-- Marking the child `c` (`parse.rs:1700-1712`): set its flag, record it for undo in a transaction,
and push it onto the worklist when it was not reached before; then continue with `K`. -/
theorem mark_tail {α : Type} {deps : alloc.vec.Vec Bool} {c : U32} {b1 : Bool} {back : Bool → alloc.vec.Vec Bool}
    (hm : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) deps (UScalar.cast .Usize c) =
      ok (b1, back))
    {tr : Bool} {undo : alloc.vec.Vec Usize} {todo : alloc.vec.Vec U32}
    {K : alloc.vec.Vec Bool → alloc.vec.Vec Usize → alloc.vec.Vec U32 → Result α} {r : α}
    (h : (if b1 then K (back true) undo todo else do
        let (v2, v3) ← if tr then do
            let i2 ← lift (UScalar.cast .Usize c)
            let v4 ← alloc.vec.Vec.push undo i2
            ok (back true, v4)
          else ok (back true, undo)
        let todo4 ← alloc.vec.Vec.push todo c
        K v2 v3 todo4) = ok r) :
    ∃ v v1 todo', MarkStep deps todo.val v todo'.val ∧ (∀ u ∈ todo'.val, u ∈ todo.val ∨ u = c) ∧
      MarkedB v c ∧ K v v1 todo' = ok r := by
  obtain ⟨hget, hmk⟩ := bool_mark hm
  have hmono : ∀ u, MarkedB deps u → MarkedB (back true) u := fun u hu => (hmk u).mpr (.inr hu)
  cases b1 with
  | true =>
    simp only [↓reduceIte] at h
    refine ⟨_, undo, todo, ⟨hmono, fun u hu => .inl ?_, fun _ h => h⟩, fun _ h => .inl h, (hmk c).mpr (.inl rfl), h⟩
    rcases (hmk u).mp hu with rfl | hu
    · exact hget
    · exact hu
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨v2, v3⟩, hv, h⟩ := bind_eq_ok h
    obtain ⟨todo4, hp, h⟩ := bind_eq_ok h
    have hv2 : v2 = back true := by
      cases tr
      · simp only [Bool.false_eq_true, ↓reduceIte] at hv
        exact (Prod.mk.inj (Result.ok_injective hv)).1.symm
      · simp only [↓reduceIte] at hv
        obtain ⟨_, -, hv⟩ := bind_eq_ok hv
        obtain ⟨_, -, hv⟩ := bind_eq_ok hv
        exact (Prod.mk.inj (Result.ok_injective hv)).1.symm
    subst hv2
    refine ⟨_, v3, todo4, ⟨hmono, fun u hu => ?_, fun u hu => by rw [push_val hp]; simp [hu]⟩,
      fun u hu => by rw [push_val hp] at hu; simpa using hu, (hmk c).mpr (.inl rfl), h⟩
    rcases (hmk u).mp hu with rfl | hu
    · exact .inr (by rw [push_val hp]; simp)
    · exact .inl hu

/-- One step of the plain walk keeps `ClosedB`: the popped node's constants are declared and its
children are reached. -/
theorem closedB_step {inp inp' : parse.Input} {nodes : Nat → Option expr_ast.Node}
    {deps deps' : alloc.vec.Vec Bool} {todo1 todo' : List U32} {e : U32} {x : expr_ast.Node}
    (hdecl : ∀ n, Declared inp' n ↔ Declared inp n) (hcb : ClosedB inp nodes deps (todo1 ++ [e]))
    (hx : nodes e.val = some x) (hms : MarkStep deps todo1 deps' todo')
    (hcon : ∀ n ∈ nodeConsts x, Declared inp n) (hch : ∀ c ∈ nodeChildren x, MarkedB deps' c) :
    ClosedB inp' nodes deps' todo' := by
  refine ⟨fun u y hm hy => ?_, fun u hm => ?_⟩
  swap
  · rcases hms.2.1 u hm with hm0 | ht
    · rcases hcb.2 u hm0 with hin | hc
      · rcases List.mem_append.mp hin with hin | hin
        · exact .inl (hms.2.2 u hin)
        · simp only [List.mem_singleton] at hin
          subst hin
          exact .inr ⟨x, hx⟩
      · exact .inr hc
    · exact .inl ht
  rcases hms.2.1 u hm with hm0 | ht
  · rcases hcb.1 u y hm0 hy with hin | ⟨h1, h2⟩
    · rcases List.mem_append.mp hin with hin | hin
      · exact .inl (hms.2.2 u hin)
      · simp only [List.mem_singleton] at hin
        subst hin
        rw [hx] at hy
        cases hy
        exact .inr ⟨fun n hn => (hdecl n).mpr (hcon n hn), hch⟩
    · exact .inr ⟨fun n hn => (hdecl n).mpr (h1 n hn), fun c hc => hms.1 c (h2 c hc)⟩
  · exact .inl ht

#print axioms mark_tail
#print axioms closedB_step

/-- `check_dependencies`' worklist loop (`parse.rs:1677-1721`): when it succeeds, every reached node
names only declared constants at and below it, and the nodes reached before stay reached. -/
theorem depB_loop_ok :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) out,
      parse.Input.check_dependencies_loop_loop todo self = ok out → out.1 = .Ok () →
      InMemoryArenaWF self.t.scope.nodes →
      ∀ G : List U32, ClosedB self (arenaCell self.t.scope.nodes) self.dependencies todo.val →
      (∀ g ∈ G, MarkedB self.dependencies g) →
      out.2.1.t = self.t ∧ out.2.1.env = self.env ∧ out.2.1.views = self.views ∧
        out.2.1.recording_deps = self.recording_deps ∧ ClosedB out.2.1 (arenaCell self.t.scope.nodes) out.2.1.dependencies [] ∧
        (∀ g ∈ G, MarkedB out.2.1.dependencies g) ∧
        MarksBound (arenaCell self.t.scope.nodes) (MarkedB self.dependencies) (MarkedB out.2.1.dependencies) todo.val := by
  partial_induct parse.Input.check_dependencies_loop_loop
  intro loop ih todo self out h hok hwf G hcb hG
  obtain ⟨⟨o, todo1⟩, hpop, h⟩ := bind_eq_ok h
  obtain ⟨htd, ho⟩ := vec_pop_last hpop
  cases o with
  | none =>
    cases Result.ok_injective h
    have hnil : todo.val = [] := List.getLast?_eq_none_iff.mp ho.symm
    rw [hnil] at hcb
    exact ⟨rfl, rfl, rfl, rfl, hcb, hG, fun _ _ _ _ hu => .inl hu⟩
  | some e =>
    have htodo : todo.val = todo1.val ++ [e] := by
      rw [htd]
      exact (List.dropLast_append_getLast? e ho.symm).symm
    rw [htodo] at hcb ⊢
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at hs
    cases Result.ok_injective hs
    obtain ⟨idx, hidx, h⟩ := bind_eq_ok h
    simp only [lift] at hidx
    cases Result.ok_injective hidx
    obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
    have hcell := arena_index_cell hwf hnd
    rw [U32.cast_Usize_val_eq] at hcell
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    have cont : ∀ (self' : parse.Input) (todo' : alloc.vec.Vec U32), s2 = .inl (self', todo') →
        self'.t = self.t → self'.env = self.env → self'.views = self.views →
        self'.recording_deps = self.recording_deps → MarkStep self.dependencies todo1.val self'.dependencies todo'.val →
        (∀ u ∈ todo'.val, u ∈ todo1.val ∨ u ∈ nodeChildren nd) →
        (∀ n ∈ nodeConsts nd, Declared self n) → (∀ c ∈ nodeChildren nd, MarkedB self'.dependencies c) →
        out.2.1.t = self.t ∧ out.2.1.env = self.env ∧ out.2.1.views = self.views ∧
          out.2.1.recording_deps = self.recording_deps ∧ ClosedB out.2.1 (arenaCell self.t.scope.nodes) out.2.1.dependencies [] ∧
          (∀ g ∈ G, MarkedB out.2.1.dependencies g) ∧
          MarksBound (arenaCell self.t.scope.nodes) (MarkedB self.dependencies) (MarkedB out.2.1.dependencies)
            (todo1.val ++ [e]) := by
      intro self' todo' hs2e ht he hv hrd hms htq hcon hch
      subst hs2e
      have hrec : loop todo' self' = ok out := h
      have hcb' := closedB_step (inp' := self') (fun n => declared_congr hv he) hcb hcell hms hcon hch
      obtain ⟨h1, h2, h3, h0, h4, h5, hb⟩ := ih todo' self' out hrec hok (by rw [ht]; exact hwf) G
        (by rw [ht]; exact hcb') (fun g hg => hms.1 g (hG g hg))
      refine ⟨h1.trans ht, h2.trans he, h3.trans hv, h0.trans hrd, by rw [ht] at h4; exact h4, h5, ?_⟩
      intro P hcl htP u hu
      rw [ht] at hb
      have heP : P e := htP e (List.mem_append_right _ (List.mem_singleton_self e))
      have htd2 : ∀ c ∈ todo'.val, P c := fun c hc => by
        rcases htq c hc with hc | hc
        · exact htP c (List.mem_append_left _ hc)
        · exact hcl e nd heP hcell c hc
      rcases hb P hcl htd2 u hu with hm | hm
      · rcases hms.2.1 u hm with hm | hm
        · exact .inl hm
        · exact .inr (htd2 u hm)
      · exact .inr hm
    have fin_err : ∀ t, s2 = .inr t → (∃ e1, t.1 = .Err e1) → False := by
      intro t he ht
      subst he
      have := Result.ok_injective h
      subst this
      obtain ⟨e1, he1⟩ := ht
      rw [he1] at hok
      cases hok
    have route_set : ∀ p, s1 = .inr (.inl p) → s2 = .inl p := by
      intro p he; subst he; exact (Result.ok_injective hs2).symm
    have route_err : ∀ t, s1 = .inr (.inr t) → s2 = .inr t := by
      intro t he; subst he; exact (Result.ok_injective hs2).symm
    cases nd with
    | Const n1 us =>
      obtain ⟨r, hr, hs1⟩ := bind_eq_ok hs1
      cases r with
      | Err e1 => exact (fin_err _ (route_err _ (Result.ok_injective hs1).symm) ⟨e1, rfl⟩).elim
      | Ok d =>
        exact cont self todo1 (route_set _ (Result.ok_injective hs1).symm) rfl rfl rfl rfl (MarkStep.refl _ _) (fun _ h => .inl h)
          (fun n hn => by simp only [nodeConsts, List.mem_singleton] at hn; subst hn; exact ⟨d, hr⟩)
          (by simp [nodeChildren])
    | App a b | Lam a b | Pi a b =>
      have e1 := Result.ok_injective hs1
      subst e1
      obtain ⟨i1, hi1, hs2⟩ := bind_eq_ok hs2
      simp only [lift] at hi1
      cases Result.ok_injective hi1
      obtain ⟨⟨b1, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨v, v1, todo3⟩, hif, hs2⟩ := bind_eq_ok hs2
      obtain ⟨w, w1, t1, hms1, hq1, hma, hk1⟩ := mark_tail (K := fun a b c => ok (a, b, c)) hmut hif
      cases Result.ok_injective hk1
      obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
      simp only [lift] at hi2
      cases Result.ok_injective hi2
      obtain ⟨⟨b4, back1⟩, hmut1, hs2⟩ := bind_eq_ok hs2
      obtain ⟨w', w1', t2, hms2, hq2, hmb, hk2⟩ := mark_tail
        (K := fun x y z => ok (Sum.inl (({ self with dependencies := x, dependency_undo := y } : parse.Input), z))) hmut1 hs2
      exact cont _ t2 (Result.ok_injective hk2).symm rfl rfl rfl rfl (hms1.trans hms2)
        (fun u hu => (hq2 u hu).elim (fun hu => (hq1 u hu).elim .inl (fun h => .inr (by subst h; simp [nodeChildren]))) (fun h => .inr (by subst h; simp [nodeChildren])))
        (by simp [nodeConsts])
        (fun c hc => by
          simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          exacts [hms2.1 _ hma, hmb])
    | Let a b c =>
      obtain ⟨i1, hi1, hs1⟩ := bind_eq_ok hs1
      simp only [lift] at hi1
      cases Result.ok_injective hi1
      obtain ⟨⟨b1, back⟩, hmut, hs1⟩ := bind_eq_ok hs1
      obtain ⟨⟨v, v1, todo3⟩, hif, hs1⟩ := bind_eq_ok hs1
      obtain ⟨w, w1, t1, hms1, hq1, hma, hk1⟩ := mark_tail (K := fun a b c => ok (a, b, c)) hmut hif
      cases Result.ok_injective hk1
      obtain ⟨i2, hi2, hs1⟩ := bind_eq_ok hs1
      simp only [lift] at hi2
      cases Result.ok_injective hi2
      obtain ⟨⟨b4, back1⟩, hmut1, hs1⟩ := bind_eq_ok hs1
      obtain ⟨⟨v', v1', todo4⟩, hif1, hs1⟩ := bind_eq_ok hs1
      obtain ⟨w', w1', t2, hms2, hq2, hmb, hk2⟩ := mark_tail (K := fun a b c => ok (a, b, c)) hmut1 hif1
      cases Result.ok_injective hk2
      obtain ⟨i3, hi3, hs1⟩ := bind_eq_ok hs1
      simp only [lift] at hi3
      cases Result.ok_injective hi3
      obtain ⟨⟨b7, back2⟩, hmut2, hs1⟩ := bind_eq_ok hs1
      obtain ⟨w'', w1'', t3, hms3, hq3, hmc, hk3⟩ := mark_tail
        (K := fun x y z => ok (Sum.inr (Sum.inl (({ self with dependencies := x, dependency_undo := y } : parse.Input), z))))
        hmut2 hs1
      exact cont _ t3 (route_set _ (Result.ok_injective hk3).symm) rfl rfl rfl rfl
        ((hms1.trans hms2).trans hms3)
        (fun u hu => (hq3 u hu).elim (fun hu => (hq2 u hu).elim (fun hu => (hq1 u hu).elim .inl (fun h => .inr (by subst h; simp [nodeChildren]))) (fun h => .inr (by subst h; simp [nodeChildren]))) (fun h => .inr (by subst h; simp [nodeChildren])))
        (by simp [nodeConsts])
        (fun c hc => by
          simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl
          exacts [hms3.1 _ (hms2.1 _ hma), hms3.1 _ hmb, hmc])
    | Proj n1 k a =>
      obtain ⟨i1, hi1, hs1⟩ := bind_eq_ok hs1
      simp only [lift] at hi1
      cases Result.ok_injective hi1
      obtain ⟨⟨b1, back⟩, hmut, hs1⟩ := bind_eq_ok hs1
      obtain ⟨⟨v, v1, todo3⟩, hif, hs1⟩ := bind_eq_ok hs1
      obtain ⟨w, w1, t1, hms1, hq1, hma, hk1⟩ := mark_tail (K := fun a b c => ok (a, b, c)) hmut hif
      cases Result.ok_injective hk1
      obtain ⟨r, hr, hs1⟩ := bind_eq_ok hs1
      cases r with
      | Err e1 => exact (fin_err _ (route_err _ (Result.ok_injective hs1).symm) ⟨e1, rfl⟩).elim
      | Ok d =>
        exact cont _ _ (route_set _ (Result.ok_injective hs1).symm) rfl rfl rfl rfl hms1
          (fun u hu => (hq1 u hu).elim .inl (fun h => .inr (by subst h; simp [nodeChildren])))
          (fun n hn => by
            simp only [nodeConsts, List.mem_singleton] at hn
            subst hn
            exact (declared_congr rfl rfl).mp ⟨d, hr⟩)
          (fun c hc => by simp only [nodeChildren, List.mem_singleton] at hc; subst hc; exact hma)
    | Nat k =>
      obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
      obtain ⟨r, -, hs1⟩ := bind_eq_ok hs1
      cases r with
      | Err e1 => exact (fin_err _ (route_err _ (Result.ok_injective hs1).symm) ⟨e1, rfl⟩).elim
      | Ok _ =>
        exact cont self todo1 (route_set _ (Result.ok_injective hs1).symm) rfl rfl rfl rfl (MarkStep.refl _ _) (fun _ h => .inl h)
          (by simp [nodeConsts]) (by simp [nodeChildren])
    | Str k =>
      obtain ⟨⟨r, self1⟩, hsl, hs1⟩ := bind_eq_ok hs1
      obtain ⟨b, rfl⟩ := string_literal_support_package hsl
      cases r with
      | Err e1 => exact (fin_err _ (route_err _ (Result.ok_injective hs1).symm) ⟨e1, rfl⟩).elim
      | Ok _ =>
        exact cont _ todo1 (route_set _ (Result.ok_injective hs1).symm) rfl rfl rfl rfl (MarkStep.refl _ _) (fun _ h => .inl h)
          (by simp [nodeConsts]) (by simp [nodeChildren])
    | Bound k | Free k | «Sort» k =>
      exact cont self todo1 (route_set _ (Result.ok_injective hs1).symm) rfl rfl rfl rfl (MarkStep.refl _ _) (fun _ h => .inl h)
        (by simp [nodeConsts]) (by simp [nodeChildren])

#print axioms depB_loop_ok

theorem mark_dependency_ok {self self1 : parse.Input} {e : U32} {b : Bool}
    (h : parse.Input.mark_dependency self e = ok (b, self1)) :
    self1.t = self.t ∧ self1.env = self.env ∧ self1.views = self.views ∧
      self1.recording_deps = self.recording_deps ∧ self.dependencies.val[e.val]? = some b ∧
      ∀ u, MarkedB self1.dependencies u ↔ u = e ∨ MarkedB self.dependencies u := by
  unfold parse.Input.mark_dependency at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  simp only [lift] at hi
  cases Result.ok_injective hi
  obtain ⟨⟨b1, back⟩, hm, h⟩ := bind_eq_ok h
  obtain ⟨hget, hmk⟩ := bool_mark hm
  cases b1 with
  | true =>
    simp only [core.mem.replace] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl, rfl, rfl, hget, hmk⟩
  | false =>
    simp only [core.mem.replace] at h
    split at h
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, rfl, rfl, rfl, hget, hmk⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, rfl, rfl, rfl, hget, hmk⟩

/-- Growing the plain walk's table with unreached entries keeps which nodes are reached. -/
theorem markedB_resize {v v' : alloc.vec.Vec Bool} {n : Usize} (hn : v.val.length ≤ n.val)
    (h : alloc.vec.Vec.resize core.clone.CloneBool v n false = ok v') (u : U32) :
    MarkedB v' u ↔ MarkedB v u := by
  have hsp := alloc.vec.Vec.resize_spec core.clone.CloneBool v n false rfl
  rw [h, WP.spec_ok] at hsp
  unfold MarkedB
  rw [hsp]
  unfold List.resize
  simp only [Nat.zero_le, ↓reduceIte]
  constructor
  · intro ho
    rcases Nat.lt_or_ge u.val (List.take n.val v.val).length with hu | hu
    · rw [List.getElem?_append_left hu, List.getElem?_take] at ho
      split at ho
      · exact ho
      · cases ho
    · rw [List.getElem?_append_right hu, List.getElem?_replicate] at ho
      split at ho <;> cases ho
  · intro ho
    have hu : u.val < v.val.length := (List.getElem?_eq_some_iff.mp ho).1
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_take,
      ite_eq_left_iff.mpr (fun hh => absurd (by omega) hh)]
    exact ho

theorem ClosedB.congr {inp inp' : parse.Input} {nodes : Nat → Option expr_ast.Node} {deps : alloc.vec.Vec Bool}
    {todo : List U32} (hdecl : ∀ n, Declared inp' n ↔ Declared inp n) (h : ClosedB inp nodes deps todo) :
    ClosedB inp' nodes deps todo :=
  ⟨fun u x hm hx => (h.1 u x hm hx).imp id fun ⟨h1, h2⟩ => ⟨fun n hn => (hdecl n).mpr (h1 n hn), h2⟩, h.2⟩

theorem string_literal_support_deps {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = ok (r, self')) : self'.dependencies = self.dependencies := by
  obtain ⟨b, rfl⟩ := string_literal_support_package h
  rfl

theorem check_dependencies_for_loop_deps :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) (owner : U32) (job : Bool) res,
      parse.Input.check_dependencies_for_loop_loop todo self owner job = ok res →
      res.2.1.dependencies = self.dependencies := by
  partial_induct parse.Input.check_dependencies_for_loop_loop
  intro loop ih todo self owner job res h
  unwind h using [string_literal_support_deps]
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only)
    | (have h1 := ih _ _ _ _ _ h; clear_steps; simp_all only)

theorem check_dependencies_for_loop_deps' {todo : alloc.vec.Vec U32} {self : parse.Input} {owner : U32} {job : Bool}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : parse.Input.check_dependencies_for_loop_loop todo self owner job = ok res) :
    res.2.1.dependencies = self.dependencies :=
  check_dependencies_for_loop_deps _ _ _ _ _ h

/-- `check_dependencies_for` (`parse.rs:1741-1765`) writes only the owner table: the plain table stays. -/
theorem check_dependencies_for_deps {self self' : parse.Input} {e owner : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies_for self e owner = ok (r, self')) : self'.dependencies = self.dependencies := by
  unfold parse.Input.check_dependencies_for parse.Input.check_dependencies_for_loop at h
  unwind h using [check_dependencies_for_loop_deps']
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; clear_steps; simp_all only [not_true_eq_false])

theorem mark_dependency_dep_graph {self self' : parse.Input} {e : U32} {b : Bool}
    (h : parse.Input.mark_dependency self e = ok (b, self')) : self'.dep_graph = self.dep_graph := by
  unfold parse.Input.mark_dependency at h
  unwind h
  all_goals (cases ok_injective h; rfl)

theorem string_literal_support_dep_graph {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = ok (r, self')) : self'.dep_graph = self.dep_graph := by
  obtain ⟨b, rfl⟩ := string_literal_support_package h
  rfl

theorem check_dependencies_loop_dep_graph :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) res,
      parse.Input.check_dependencies_loop_loop todo self = ok res → res.2.1.dep_graph = self.dep_graph := by
  partial_induct parse.Input.check_dependencies_loop_loop
  intro loop ih todo self res h
  unwind h
  all_goals first
    | (cases ok_injective h; first | rfl | exact string_literal_support_dep_graph ‹_›)
    | (have h1 := ih _ _ _ h
       first | exact h1 | exact h1.trans (string_literal_support_dep_graph ‹_›))

theorem check_dependencies_loop_dep_graph' {todo : alloc.vec.Vec U32} {self : parse.Input}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : parse.Input.check_dependencies_loop_loop todo self = ok res) : res.2.1.dep_graph = self.dep_graph :=
  check_dependencies_loop_dep_graph _ _ _ h

/-- `check_dependencies` outside recording mode (`parse.rs:1719-1739`) leaves the dependency graph. -/
theorem check_dependencies_dep_graph {self self' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} (hr : self.recording_deps = false)
    (h : parse.Input.check_dependencies self e = ok (r, self')) : self'.dep_graph = self.dep_graph := by
  unfold parse.Input.check_dependencies parse.Input.check_dependencies_loop at h
  simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
  unwind h using [mark_dependency_dep_graph, check_dependencies_loop_dep_graph']
  all_goals first
    | (simp at h; done)
    | (cases ok_injective h; clear_steps; simp_all only)

/-- The dependency table in use is closed: the owner table when recording jobs, with the plain table empty, and the
plain table otherwise. -/
def DepClosed (inp : parse.Input) : Prop :=
  if inp.recording_deps then
    LocalClosed inp (arenaCell inp.t.scope.nodes) inp.dep_graph.owner [] ∧ inp.dependencies.val = []
  else ClosedB inp (arenaCell inp.t.scope.nodes) inp.dependencies []

/-- A node the dependency table in use marks. -/
def DepMarked (inp : parse.Input) (u : U32) : Prop :=
  if inp.recording_deps then Marked inp.dep_graph.owner u else MarkedB inp.dependencies u

/-- `check_dependencies` (`parse.rs:1630-1649`): when it succeeds, every constant named at or below
`root` is declared, the dependency table stays closed, and every node it newly marks lies in every
child-closed set containing `root`. -/
theorem dep_ok {self self' : parse.Input} {root : U32} (hwf : InMemoryArenaWF self.t.scope.nodes)
    (hdc : DepClosed self) (h : parse.Input.check_dependencies self root = ok (.Ok (), self')) :
    self'.t = self.t ∧ self'.env = self.env ∧ self'.views = self.views ∧
      self'.recording_deps = self.recording_deps ∧ DepClosed self' ∧
      (∀ n, ConstReach (arenaCell self.t.scope.nodes) root n → Declared self n) ∧
      MarksBound (arenaCell self.t.scope.nodes) (DepMarked self) (DepMarked self') [root] := by
  unfold parse.Input.check_dependencies at h
  unfold DepClosed at hdc ⊢
  cases hrd : self.recording_deps with
  | true =>
    simp only [hrd, ↓reduceIte] at hdc h
    generalize hnj0 : parse.NON_JOB_OWNER = nj0 at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨h1, h2, h3, h0, h4, h5, h6⟩ := dep_for_ok (non_job_owner_ne (hnj0.trans hi)) hwf hdc.1 h
    refine ⟨h1, h2, h3, h0.trans hrd, ?_, h5, fun P hcl hr u hu => ?_⟩
    · simp only [h0, hrd, h1, ↓reduceIte]
      exact ⟨h4, by rw [check_dependencies_for_deps h]; exact hdc.2⟩
    · simp only [DepMarked, h0, hrd, ↓reduceIte] at hu ⊢
      exact h6 P hcl hr u hu
  | false =>
    simp only [hrd, Bool.false_eq_true, ↓reduceIte] at hdc h
    obtain ⟨sc, hsc, h⟩ := bind_eq_ok h
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at hsc
    cases Result.ok_injective hsc
    obtain ⟨nn, -, h⟩ := bind_eq_ok h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    have hmv : ∀ u, MarkedB v u ↔ MarkedB self.dependencies u := by
      split at hv
      · rename_i hlt
        have hle : self.dependencies.val.length ≤ nn.val := by
          have h1 : (alloc.vec.Vec.len self.dependencies).val < nn.val := hlt
          exact Nat.le_of_lt (by simpa [alloc.vec.Vec.len] using h1)
        exact markedB_resize hle hv
      · cases Result.ok_injective hv; exact fun _ => Iff.rfl
    obtain ⟨⟨b, self1⟩, hmd, h⟩ := bind_eq_ok h
    obtain ⟨m1, m2, m3, m4, hget, hmk⟩ := mark_dependency_ok hmd
    have hmk' : ∀ u, MarkedB self1.dependencies u ↔ u = root ∨ MarkedB self.dependencies u :=
      fun u => (hmk u).trans (or_congr Iff.rfl (hmv u))
    cases b with
    | true =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hmr : MarkedB self.dependencies root := (hmv root).mp hget
      refine ⟨m1, m2, m3, m4, ?_, fun n hr => ClosedB.reach hdc hr hmr, fun P _ hr u hu => by
        simp only [DepMarked, m4, hrd, Bool.false_eq_true, ↓reduceIte] at hu ⊢
        rcases (hmk' u).mp hu with rfl | hm
        · exact .inr (hr _ (List.mem_singleton_self _))
        · exact .inl hm⟩
      simp only [m4, m1, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun u x hm hx => ?_, fun u hm => hdc.2 u (((hmk' u).mp hm).elim (fun he => he ▸ hmr) id)⟩
      have hm0 : MarkedB self.dependencies u := ((hmk' u).mp hm).elim (fun he => he ▸ hmr) id
      rcases hdc.1 u x hm0 hx with hin | ⟨c1, c2⟩
      · cases hin
      · exact .inr ⟨fun n hn => (declared_congr m3 m2).mpr (c1 n hn),
          fun c hc => (hmk' c).mpr (.inr (c2 c hc))⟩
    | false =>
      obtain ⟨⟨tk, v1⟩, -, h⟩ := bind_eq_ok h
      obtain ⟨todo1, htc, h⟩ := bind_eq_ok h
      have htc' : todo1.val = [] := by
        unfold alloc.vec.Vec.clear at htc; cases Result.ok_injective htc; rfl
      obtain ⟨todo2, htp, h⟩ := bind_eq_ok h
      have htp' : todo2.val = [root] := by rw [push_val htp, htc']; rfl
      obtain ⟨⟨result, self2, todo3⟩, hl, h⟩ := bind_eq_ok h
      obtain ⟨hres, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hcb0 : ClosedB ({ self1 with dep_todo := v1 } : parse.Input) (arenaCell self.t.scope.nodes)
          self1.dependencies [root] := by
        refine ⟨fun u x hm hx => ?_, fun u hm => ?_⟩
        swap
        · rcases (hmk' u).mp hm with rfl | hm0
          · exact .inl (List.mem_singleton_self _)
          · rcases hdc.2 u hm0 with hin | hc
            · cases hin
            · exact .inr hc
        rcases (hmk' u).mp hm with rfl | hm0
        · exact .inl (List.mem_singleton_self _)
        · rcases hdc.1 u x hm0 hx with hin | ⟨c1, c2⟩
          · cases hin
          · exact .inr ⟨fun n hn => (declared_congr m3 m2).mpr (c1 n hn),
              fun c hc => (hmk' c).mpr (.inr (c2 c hc))⟩
      have hT : ({ self1 with dep_todo := v1 } : parse.Input).t = self.t := m1
      obtain ⟨l1, l2, l3, l0, l4, l5, l6⟩ := depB_loop_ok todo2 _ _ hl hres (by rw [hT]; exact hwf) [root]
        (by rw [hT, htp']; exact hcb0)
        (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact (hmk' _).mpr (.inl rfl))
      rw [hT] at l1 l4 l6
      refine ⟨l1, l2.trans m2, l3.trans m3, l0.trans m4, ?_, fun n hr => ?_, fun P hcl hr u hu => ?_⟩
      · have hr2 : self2.recording_deps = false := l0.trans m4
        simp only [hr2, Bool.false_eq_true, ↓reduceIte]
        rw [l1]
        exact l4.congr (fun n => declared_congr rfl rfl)
      · exact (declared_congr (l3.trans m3) (l2.trans m2)).mp
          (ClosedB.reach l4 hr (l5 root (List.mem_singleton_self _)))
      · have hr2 : self2.recording_deps = false := l0.trans m4
        simp only [DepMarked, hr2, hrd, Bool.false_eq_true, ↓reduceIte] at hu ⊢
        rcases l6 P hcl (by rw [htp']; exact hr) u hu with hm | hm
        · rcases (hmk' u).mp hm with rfl | hm
          · exact .inr (hr _ (List.mem_singleton_self _))
          · exact .inl hm
        · exact .inr hm

#print axioms dep_ok

end Layered.Check
