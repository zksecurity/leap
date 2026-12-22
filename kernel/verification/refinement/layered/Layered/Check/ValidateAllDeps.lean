import Layered.Check.ValidateFrameProof
import Layered.Check.NdjsonDeps
import Layered.Check.NameScoping
import Layered.Check.CheckBlockBasics

/-!
# Dependencies of the Validated Block (`inductive.rs:820-836`)

`validate_all` checks the dependencies of the type of every name it revisits, and of every rule
right-hand side of a recursor among them, against the environment the block ends with. A checked
term names only constants declared there.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

/-- A constant a decoded term mentions is named at or below its root. -/
theorem constReach_of_constIn {nodes : Nat → Option expr_ast.Node} :
    ∀ {e : U32} {raw : RawTerm}, RawTermDenotes nodes e raw → ∀ {c : U32}, ConstIn c raw → ConstReach nodes e c := by
  intro e raw hr
  induction hr with
  | const h => intro c hc; obtain rfl : _ = c := hc; exact .here h (List.mem_singleton_self _)
  | app h _ _ ihf iha =>
    intro c hc
    rcases hc with hc | hc
    · exact .child h (by simp [nodeChildren]) (ihf hc)
    · exact .child h (by simp [nodeChildren]) (iha hc)
  | lam h _ _ iht ihb =>
    intro c hc
    rcases hc with hc | hc
    · exact .child h (by simp [nodeChildren]) (iht hc)
    · exact .child h (by simp [nodeChildren]) (ihb hc)
  | pi h _ _ iht ihb =>
    intro c hc
    rcases hc with hc | hc
    · exact .child h (by simp [nodeChildren]) (iht hc)
    · exact .child h (by simp [nodeChildren]) (ihb hc)
  | letE h _ _ _ iht ihv ihb =>
    intro c hc
    rcases hc with hc | hc | hc
    · exact .child h (by simp [nodeChildren]) (iht hc)
    · exact .child h (by simp [nodeChildren]) (ihv hc)
    · exact .child h (by simp [nodeChildren]) (ihb hc)
  | proj h _ ihs =>
    intro c hc
    rcases hc with hc | hc
    · subst hc; exact .here h (List.mem_singleton_self _)
    · exact .child h (by simp [nodeChildren]) (ihs hc)
  | _ => intro c hc; exact (hc : False).elim

/-- The children of a decoded node decode. -/
theorem decode_child {nodes : Nat → Option expr_ast.Node} {c : U32} {rc : RawTerm} (h : RawTermDenotes nodes c rc)
    {x : expr_ast.Node} (hx : nodes c.val = some x) {d : U32} (hd : d ∈ nodeChildren x) :
    ∃ rd, RawTermDenotes nodes d rd := by
  have hr := raw_inv hx h
  cases x with
  | App a b | Lam a b | Pi a b =>
    obtain ⟨ra, rb, -, ha, hb⟩ := hr
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    exacts [⟨_, ha⟩, ⟨_, hb⟩]
  | Let a b c =>
    obtain ⟨ra, rb, rc', -, ha, hb, hc⟩ := hr
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    exacts [⟨_, ha⟩, ⟨_, hb⟩, ⟨_, hc⟩]
  | Proj n i a =>
    obtain ⟨ra, -, ha⟩ := hr
    simp only [nodeChildren, List.mem_singleton] at hd
    subst hd
    exact ⟨_, ha⟩
  | _ => simp [nodeChildren] at hd

/-- The nodes that decode in an arena are closed under the children of any arena extending it. -/
theorem decodes_childClosed {a b : scope_backend.Storage} (hx : TermArenasExtend a b) :
    ∀ (u : U32) (x : expr_ast.Node), (∃ raw, RawTermDenotes (termCell a) u raw) →
      termCell b u.val = some x → ∀ c ∈ nodeChildren x, ∃ raw, RawTermDenotes (termCell a) c raw := by
  rintro u x ⟨raw, hr⟩ hxb c hc
  obtain ⟨y, hy⟩ := rawTermDenotes_cell hr
  rw [hx.cells _ _ hy] at hxb
  cases hxb
  exact decode_child hr hy hc

/-- Every node the dependency table in use marks is below `N`. -/
def MarksBelow (inp : parse.Input) (N : Nat) : Prop :=
  ∀ u, DepMarked inp u → u.val < N

/-- `check_dependencies` from a root that decodes in an arena of length `N`, which the current one
extends, marks only nodes below `N`. -/
theorem MarksBelow.of_dep {self self' : parse.Input} {root : U32} {a : scope_backend.Storage}
    (hwf : TermStoreWF self.t.scope) (hcells : TermCellsDecode self.t.scope) (hwa : TermStoreWF a)
    (hdc : DepClosed self) (hx : TermArenasExtend a self.t.scope) (hroot : ∃ raw, RawTermDenotes (termCell a) root raw)
    (hmb : MarksBelow self (termLen a))
    (h : parse.Input.check_dependencies self root = Result.ok (.Ok (), self')) :
    MarksBelow self' (termLen a) := by
  obtain ⟨-, -, -, -, -, -, hb⟩ := dep_ok hwf hcells hdc h
  intro u hu
  rcases hb _ (decodes_childClosed hx) (fun v hv => by
      simp only [List.mem_singleton] at hv; subst hv; exact hroot) u hu with hm | ⟨raw, hr⟩
  · exact hmb u hm
  · obtain ⟨y, hy⟩ := rawTermDenotes_cell hr
    exact termCell_some_lt hwa.packed hy

private theorem InputFrame.stream_memo {a b : parse.Input} (h : InputFrame a b) : b.stream_memo = a.stream_memo :=
  h.2.2.2.1.2.2.2

#decompose parse.Input.check_dependencies_loop_loop DepMemoC.split
  afterLets (branch 1 (letAt 4 (full))) => DepMemoC.next
  afterLets (branch 1 (letAt 3 (full))) => DepMemoC.node

private theorem dep_node_memo_continue {self : parse.Input} {todo : alloc.vec.Vec U32} {tr : Bool}
    {nv : scope_backend.NodeView} {p : parse.Input × alloc.vec.Vec U32}
    (h : DepMemoC.node self todo tr nv = Result.ok (.inr (.inl p))) :
    p.1.stream_memo = self.stream_memo := by
  unfold DepMemoC.node at h
  unwind h
  all_goals cases Result.ok_injective h
  all_goals first
    | rfl
    | exact InputFrame.stream_memo (string_literal_support_input ‹_›)
    | exact InputFrame.stream_memo (byte_array_literal_support_input ‹_›)

private theorem dep_node_memo_stop {self : parse.Input} {todo : alloc.vec.Vec U32} {tr : Bool}
    {nv : scope_backend.NodeView}
    {q : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : DepMemoC.node self todo tr nv = Result.ok (.inr (.inr q))) :
    q.2.1.stream_memo = self.stream_memo := by
  unfold DepMemoC.node at h
  unwind h
  all_goals cases Result.ok_injective h
  all_goals first
    | rfl
    | exact InputFrame.stream_memo (string_literal_support_input ‹_›)
    | exact InputFrame.stream_memo (byte_array_literal_support_input ‹_›)

private theorem dep_next_memo_continue {self : parse.Input} {todo : alloc.vec.Vec U32} {tr : Bool}
    {nv : scope_backend.NodeView}
    {s1 : alloc.vec.Vec U32 × U32 × U32 ⊕ (parse.Input × alloc.vec.Vec U32) ⊕
      (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32)}
    {p : parse.Input × alloc.vec.Vec U32}
    (node : DepMemoC.node self todo tr nv = Result.ok s1) (h : DepMemoC.next self tr s1 = Result.ok (.inl p)) :
    p.1.stream_memo = self.stream_memo := by
  unfold DepMemoC.next at h
  rcases s1 with s1 | s1 | s1
  · unwind h
    all_goals cases Result.ok_injective h
    all_goals rfl
  · cases Result.ok_injective h
    exact dep_node_memo_continue node
  · cases Result.ok_injective h

private theorem dep_next_memo_stop {self : parse.Input} {todo : alloc.vec.Vec U32} {tr : Bool}
    {nv : scope_backend.NodeView}
    {s1 : alloc.vec.Vec U32 × U32 × U32 ⊕ (parse.Input × alloc.vec.Vec U32) ⊕
      (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32)}
    {q : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (node : DepMemoC.node self todo tr nv = Result.ok s1) (h : DepMemoC.next self tr s1 = Result.ok (.inr q)) :
    q.2.1.stream_memo = self.stream_memo := by
  unfold DepMemoC.next at h
  rcases s1 with s1 | s1 | s1
  · unwind h
    all_goals cases Result.ok_injective h
  · cases Result.ok_injective h
  · cases Result.ok_injective h
    exact dep_node_memo_stop node

/-- Outside recording mode the plain dependency walk only marks `dependencies` and `dep_todo`: the stream memo
stays, and so does the rest of the input's frame at the string-literal step. -/
private theorem check_dependencies_loop_memo :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) res,
      parse.Input.check_dependencies_loop_loop todo self = Result.ok res →
      res.2.1.stream_memo = self.stream_memo := by
  partial_induct parse.Input.check_dependencies_loop_loop
  intro loop ih todo self res h
  simp only [← DepMemoC.node.eq_def, ← DepMemoC.next.eq_def] at h
  obtain ⟨⟨o, todo1⟩, _, h⟩ := bind_eq_ok h
  rcases o with _ | e
  · cases Result.ok_injective h
    rfl
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨s1, node, h⟩ := bind_eq_ok h
  obtain ⟨s2, next, h⟩ := bind_eq_ok h
  rcases s2 with ⟨self1, todo2⟩ | q
  · exact (ih _ _ _ h).trans (dep_next_memo_continue node next)
  · cases Result.ok_injective h
    exact dep_next_memo_stop node next

private theorem mark_dependency_memo {a b : parse.Input} {e : U32} {flag : Bool}
    (call : parse.Input.mark_dependency a e = Result.ok (flag, b)) : b.stream_memo = a.stream_memo := by
  unfold parse.Input.mark_dependency at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨old, _⟩, _, call⟩ := bind_eq_ok call
  cases old <;> dsimp only at call
  · split at call
    · iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call; rfl
    · cases Result.ok_injective call; rfl
  · cases Result.ok_injective call; rfl

/-- Outside recording mode `check_dependencies` keeps the stream memo. -/
private theorem check_dependencies_memo {a b : parse.Input} {root : U32}
    (plain : a.recording_deps = false)
    (call : parse.Input.check_dependencies a root = Result.ok (.Ok (), b)) :
    b.stream_memo = a.stream_memo := by
  unfold parse.Input.check_dependencies at call
  simp only [plain, Bool.false_eq_true, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨deps, cover, call⟩ := bind_eq_ok call
  obtain ⟨⟨old, marked⟩, mark, call⟩ := bind_eq_ok call
  have hm0 := mark_dependency_memo mark
  have hm : marked.stream_memo = a.stream_memo := hm0
  cases old with
  | true =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact hm
  | false =>
    obtain ⟨⟨_, v⟩, _, call⟩ := bind_eq_ok call
    obtain ⟨cleared, _, call⟩ := bind_eq_ok call
    obtain ⟨todo, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨r, visited, rest⟩, walk, call⟩ := bind_eq_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact (check_dependencies_loop_memo todo _ _ walk).trans hm

/-- `validate_all`'s walk over a recursor's rules (`inductive.rs:828-832`): every rule right-hand side
names only declared constants, and the dependency table stays closed. -/
theorem validate_rules_deps {n0 : U32} {iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global}
    {n1 : U32} {decl : alloc.sync.Arc env.Decl} {i i1 i2 i3 : Usize} {rules : alloc.vec.Vec env.Rule} {b : Bool}
    {i4 i5 : U32} {v : alloc.vec.Vec U32} {i6 : U32} {b1 b2 : Bool} {o : Option (alloc.sync.Arc env.Identity)} :
    ∀ (iter : core.slice.iter.Iter env.Rule) (input : parse.Input) res,
      inductive.validate_all_loop0_loop0 iter input n0 iter1 n1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o =
        Result.ok res → ∀ inp', res = Sum.inl inp' → TermStoreWF input.t.scope → TermCellsDecode input.t.scope →
        DepClosed input →
        DepClosed inp' ∧ inp'.t = input.t ∧ inp'.env = input.env ∧ inp'.views = input.views ∧
        inp'.recording_deps = input.recording_deps ∧
        (input.recording_deps = false → inp'.stream_memo = input.stream_memo) ∧
        (∀ r ∈ sliceRest iter, ∀ c, ConstReach (termCell input.t.scope) r.rhs c → Declared input c) ∧
        ∀ a : scope_backend.Storage, TermStoreWF a → TermArenasExtend a input.t.scope →
          (∀ r ∈ sliceRest iter, ∃ raw, RawTermDenotes (termCell a) r.rhs raw) →
          MarksBelow input (termLen a) → MarksBelow inp' (termLen a) := by
  partial_induct inductive.validate_all_loop0_loop0
  intro loop ih iter input res h inp' hres hwf hcells hdc
  obtain ⟨⟨o1, iter2⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o1 with
  | none =>
    cases Result.ok_injective h1
    cases hres
    have hnil : sliceRest iter = [] := List.head?_eq_none_iff.mp ho.symm
    exact ⟨hdc, rfl, rfl, rfl, rfl, fun _ => rfl, (by rw [hnil]; intro r hr; cases hr), fun _ _ _ _ hm => hm⟩
  | some rule =>
    simp only at h1
    have hcons : sliceRest iter = rule :: sliceRest iter2 := by
      rw [hrest]; exact (List.cons_head?_tail ho.symm).symm
    obtain ⟨⟨r, input1⟩, hcd, h2⟩ := bind_eq_ok h1
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    cases r with
    | Err _ =>
      cases Result.ok_injective h2
      cases hres
    | Ok u =>
      cases u
      obtain ⟨h1t, h1e, h1v, h1r, hdc1, hreach, -⟩ := dep_ok hwf hcells hdc hcd
      obtain ⟨hdc', ht', he', hv', hr', hdg', hall, hmk'⟩ :=
        ih iter2 input1 res h2 inp' hres (by rw [h1t]; exact hwf) (by rw [h1t]; exact hcells) hdc1
      refine ⟨hdc', ht'.trans h1t, he'.trans h1e, hv'.trans h1v, hr'.trans h1r,
        fun h0 => (hdg' (h1r.trans h0)).trans (check_dependencies_memo h0 hcd), fun r hr c hc => ?_,
        fun a hwa hxa hroots hm => hmk' a hwa (by rw [h1t]; exact hxa)
          (fun r hr => hroots r (by rw [hcons]; exact List.mem_cons_of_mem _ hr))
          (MarksBelow.of_dep hwf hcells hwa hdc hxa (hroots rule (by rw [hcons]; exact List.mem_cons_self)) hm hcd)⟩
      rw [hcons] at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hreach c hc
      · exact (declared_congr h1v h1e).mp (hall r hr c (by rw [h1t]; exact hc))

private theorem RawTermDenotes.child_raw' {nodes : Nat → Option expr_ast.Node} {e c : U32} {x : expr_ast.Node}
    {raw : RawTerm} (h : RawTermDenotes nodes e raw) (hx : nodes e.val = some x) (hc : c ∈ nodeChildren x) :
    ∃ rc, RawTermDenotes nodes c rc := by
  cases h with
  | app hn h1 h2 | lam hn h1 h2 | pi hn h1 h2 =>
    rw [hn] at hx; cases hx
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    exacts [⟨_, h1⟩, ⟨_, h2⟩]
  | letE hn h1 h2 h3 =>
    rw [hn] at hx; cases hx
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    exacts [⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩]
  | proj hn h1 =>
    rw [hn] at hx; cases hx
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; exact ⟨_, h1⟩
  | _ => rename_i hn; rw [hn] at hx; cases hx; simp [nodeChildren] at hc

/-- A constant named below a node of a smaller arena, in a larger one, is named below it in the smaller
one when the node decodes there. -/
theorem constReach_back {nb na : scope_backend.Storage} (hx : TermArenasExtend nb na) :
    ∀ {c n : U32}, ConstReach (termCell na) c n → ∀ {rc : RawTerm}, RawTermDenotes (termCell nb) c rc →
      ConstReach (termCell nb) c n := by
  intro c n h
  induction h with
  | here hn hm =>
    intro raw hr
    obtain ⟨y, hy⟩ : ∃ y, termCell nb _ = some y := by cases hr <;> exact ⟨_, ‹_›⟩
    rw [hx.cells _ _ hy] at hn
    cases hn
    exact .here hy hm
  | child hn hc _ ih =>
    intro raw hr
    obtain ⟨y, hy⟩ : ∃ y, termCell nb _ = some y := by cases hr <;> exact ⟨_, ‹_›⟩
    rw [hx.cells _ _ hy] at hn
    cases hn
    obtain ⟨rc, hrc⟩ := RawTermDenotes.child_raw' hr hy hc
    exact .child hy hc (ih hrc)

/-- The dependency table in use stays closed when the node arena grows and every declared constant stays
declared. -/
theorem DepClosed.grow {a b : parse.Input} (h : DepClosed b)
    (hx : TermArenasExtend b.t.scope a.t.scope) (hdecl : ∀ n, Declared b n → Declared a n)
    (hr : a.recording_deps = b.recording_deps) (ho : a.stream_memo = b.stream_memo)
    (hd : a.dependencies = b.dependencies) : DepClosed a := by
  unfold DepClosed at h ⊢
  rw [hr, ho, hd]
  cases hrb : b.recording_deps
  · simp only [hrb, Bool.false_eq_true, ↓reduceIte] at h ⊢
    refine ⟨fun u x hm hxa => ?_, fun u hm => ?_, h.tail⟩
    · rcases h.present u hm with hnil | ⟨y, hy⟩
      · cases hnil
      · have hyx := Option.some.inj ((hx.cells _ _ hy).symm.trans hxa)
        subst x
        rcases h.closed u y hm hy with hnil | ⟨hdeclared, hchildren⟩
        · cases hnil
        · exact .inr ⟨fun n hn => hdecl n (hdeclared n hn), hchildren⟩
    · exact (h.present u hm).imp id (fun ⟨y, hy⟩ => ⟨y, hx.cells _ _ hy⟩)
  · simp only [hrb, ↓reduceIte] at h ⊢
    refine ⟨⟨fun u x hm hxa => ?_, fun u hm => ?_⟩, h.2⟩
    · rcases h.1.present u hm with hnil | ⟨y, hy⟩
      · cases hnil
      · have hyx := Option.some.inj ((hx.cells _ _ hy).symm.trans hxa)
        subst x
        rcases h.1.closed u y hm hy with hnil | ⟨hdeclared, hchildren⟩
        · cases hnil
        · exact .inr ⟨fun n hn => hdecl n (hdeclared n hn), hchildren⟩
    · exact (h.1.present u hm).imp id (fun ⟨y, hy⟩ => ⟨y, hx.cells _ _ hy⟩)

theorem ConstReach.mono {a b : scope_backend.Storage} (hx : TermArenasExtend a b) {c n : U32}
    (h : ConstReach (termCell a) c n) : ConstReach (termCell b) c n := by
  induction h with
  | here hxa hn => exact .here (hx.cells _ _ hxa) hn
  | child hxa hc _ ih => exact .child (hx.cells _ _ hxa) hc ih

/-- `inductive::validate_all`'s loop (`inductive.rs:820-836`): the type of every name it revisits, and every
rule right-hand side of a recursor among them, names only constants declared in the input it starts from. -/
theorem validate_all_loop_deps {rows : U32 → Option env.Decl} :
    ∀ (it : std.collections.hash.set.IntoIter U32 alloc.alloc.Global) (inp : parse.Input) res,
      inductive.validate_all_loop0 it inp = Result.ok res → res.1 = .Ok () →
      EnvRows inp.env rows → StoreOK inp.t.u.levels inp.t.scope → LevelArenaWF inp.t.u.levels → InstOK inp.t →
      DepClosed inp →
      (res.2.recording_deps = inp.recording_deps ∧ (inp.recording_deps = false → res.2.stream_memo = inp.stream_memo)) ∧
      DepClosed res.2 ∧
      (∀ a : scope_backend.Storage, TermStoreWF a → TermArenasExtend a inp.t.scope →
        (∀ n ∈ it.remaining, ∀ d, rows n = some d → (∃ raw, RawTermDenotes (termCell a) d.ty raw) ∧
          ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
            ∃ raw, RawTermDenotes (termCell a) r.rhs raw) →
        MarksBelow inp (termLen a) → MarksBelow res.2 (termLen a)) ∧
      ∀ n ∈ it.remaining, ∀ d, rows n = some d →
        (∀ c, ConstReach (termCell inp.t.scope) d.ty c → Declared inp c) ∧
        ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∀ c,
          ConstReach (termCell inp.t.scope) r.rhs c → Declared inp c := by
  partial_induct inductive.validate_all_loop0
  intro loop ih it inp res h hok hrows hsok hlw hinst hdc
  obtain ⟨⟨o, it1⟩, hnext, h⟩ := bind_eq_ok h
  unfold std.collections.hash.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next at hnext
  split at hnext
  · rename_i hrem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    exact ⟨⟨rfl, fun _ => rfl⟩, hdc, fun _ _ _ _ hm => hm, fun n hn => by simp [hrem] at hn⟩
  rename_i x xs hrem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
  simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, lift, bind_ok] at h
  obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
  have hx := hrows.map x
  unfold lookupDeclInMap at hx
  rw [hx] at ho1
  cases Result.ok_injective ho1
  cases hrx : rows x with
  | none =>
    simp only [hrx, core.option.Option.ok_or_else] at h
    unwind h
    cases Result.ok_injective h
    cases hok
  | some val =>
  simp only [hrx, core.option.Option.ok_or_else, bind_ok, alloc.sync.Arc.clone] at h
  obtain ⟨⟨r1, input1⟩, hdep, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r1 with
  | Err e => cases Result.ok_injective h; cases hok
  | Ok u =>
  cases u
  obtain ⟨h1t, h1e, h1v, h1r, hdc1, hreach1, -⟩ := dep_ok hsok.terms.store hsok.cellsDecode hdc hdep
  dsimp only at h
  obtain ⟨sk, hsk, h⟩ := bind_eq_ok h
  have hskr : ∀ q, sk = Sum.inr q → q.1 ≠ .Ok () := by
    intro q hq
    subst hq
    split at hsk
    · obtain ⟨_, _, hsk⟩ := bind_eq_ok hsk
      obtain ⟨s1, hs1, hsk⟩ := bind_eq_ok hsk
      split at hsk
      · cases Result.ok_injective hsk
      · cases Result.ok_injective hsk
        exact (validate_rules_frame _ _ _ hs1).2 _ rfl
    · cases Result.ok_injective hsk
  have hsk' : ∀ p, sk = Sum.inl p → DepClosed p.1 ∧ p.1.t = inp.t ∧ p.1.env = inp.env ∧
      p.1.views = inp.views ∧ p.1.recording_deps = input1.recording_deps ∧
      (input1.recording_deps = false → p.1.stream_memo = input1.stream_memo) ∧ p.2 = ⟨xs⟩ ∧
      (∀ np ni nm nmin rules k ind, val.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∀ c,
        ConstReach (termCell inp.t.scope) r.rhs c → Declared inp c) ∧
      ∀ a : scope_backend.Storage, TermStoreWF a → TermArenasExtend a inp.t.scope →
        (∀ np ni nm nmin rules k ind, val.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
          ∃ raw, RawTermDenotes (termCell a) r.rhs raw) →
        MarksBelow input1 (termLen a) → MarksBelow p.1 (termLen a) := by
    intro p hp
    subst hp
    split at hsk
    · rename_i i i1 i2 i3 rules b i4 hk
      obtain ⟨it2, hit2, hsk⟩ := bind_eq_ok hsk
      obtain ⟨s1, hs1, hsk⟩ := bind_eq_ok hsk
      split at hsk
      · cases Result.ok_injective hsk
        simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter, core.slice.Slice.iter]
          at hit2
        cases Result.ok_injective hit2
        obtain ⟨hdc2, ht2, he2, hv2, hr2, hdg2, hall, hmk2⟩ :=
          validate_rules_deps _ _ _ hs1 _ rfl (by rw [h1t]; exact hsok.terms.store)
            (by rw [h1t]; exact hsok.cellsDecode) hdc1
        refine ⟨hdc2, ht2.trans h1t, he2.trans h1e, hv2.trans h1v, hr2, hdg2, rfl,
          fun np ni nm nmin rules' k ind hk' r hr c hc => ?_,
          fun a hwa hxa hroots hm => hmk2 a hwa (by rw [h1t]; exact hxa)
            (fun r hr => hroots _ _ _ _ _ _ _ hk r (by simp only [sliceRest, List.drop_zero] at hr; exact hr)) hm⟩
        rw [hk] at hk'
        cases hk'
        exact (declared_congr h1v h1e).mp (hall r hr c (by rw [h1t]; exact hc))
      · cases Result.ok_injective hsk
    · rename_i hne
      cases Result.ok_injective hsk
      exact ⟨hdc1, h1t, h1e, h1v, rfl, fun _ => rfl, rfl,
        fun np ni nm nmin rules k ind hk' => absurd hk' (hne _ _ _ _ _ _ _), fun _ _ _ _ hm => hm⟩
  split at h
  · rename_i p
    obtain ⟨input2, iter2⟩ := p
    obtain ⟨hdc2, ht2, he2, hv2, hr2, hdg2, hiter, hrules, hmk2⟩ := hsk' _ rfl
    subst hiter
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨ctx3, hcap, h⟩ := bind_eq_ok h
    obtain ⟨⟨r2, t2⟩, hval, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h hval
    cases r2 with
    | Err e => cases Result.ok_injective h; cases hok
    | Ok _ =>
    dsimp only at h
    obtain ⟨hok3, hlw3, hinst3, hxN3, -⟩ :=
      builtinsValidateFrame _ _ _ _ _ _ hval (by rw [ht2]; exact hsok) (by rw [ht2]; exact hlw) (by rw [ht2]; exact hinst)
    have hdc3 : DepClosed { input2 with t := t2 } :=
      DepClosed.grow hdc2 hxN3 (fun n hn => (declared_congr rfl rfl).mpr hn) rfl rfl rfl
    obtain ⟨⟨hrR, hdgR⟩, hdcR, hmkR, hrest⟩ :=
      ih _ _ _ h hok (show EnvRows input2.env rows by rw [he2]; exact hrows) hok3 hlw3 hinst3 hdc3
    have hx' : TermArenasExtend inp.t.scope t2.scope := by rw [← ht2]; exact hxN3
    have hD : ∀ c, Declared ({ input2 with t := t2 } : parse.Input) c → Declared inp c := fun c hc =>
      (declared_congr hv2 he2).mp ((declared_congr rfl rfl).mp hc)
    have hxmem : x ∈ it.remaining := by rw [hrem]; exact List.mem_cons_self
    refine ⟨⟨hrR.trans (hr2.trans h1r), fun h0 => (hdgR (hr2.trans (h1r.trans h0))).trans
        ((hdg2 (h1r.trans h0)).trans (check_dependencies_memo h0 hdep))⟩,
      hdcR, fun a hwa hxa hroots hm => hmkR a hwa (hxa.trans hx')
      (fun n hn d hd => hroots n (by rw [hrem]; exact List.mem_cons_of_mem _ hn) d hd)
      (hmk2 a hwa hxa (hroots x hxmem val hrx).2
        (MarksBelow.of_dep hsok.terms.store hsok.cellsDecode hwa hdc hxa (hroots x hxmem val hrx).1 hm hdep)), ?_⟩
    intro n hn d hd
    simp only [hrem, List.mem_cons] at hn
    rcases hn with rfl | hn
    · rw [hrx] at hd
      cases hd
      exact ⟨hreach1, hrules⟩
    · obtain ⟨a1, a2⟩ := hrest n hn d hd
      exact ⟨fun c hc => hD c (a1 c (ConstReach.mono hx' hc)),
        fun np ni nm nmin rules k ind hk r hr c hc => hD c (a2 np ni nm nmin rules k ind hk r hr c (ConstReach.mono hx' hc))⟩
  · cases Result.ok_injective h
    exact absurd hok (hskr _ rfl)

/-- `inductive::validate_all` (`inductive.rs:820-836`): the type of every name of `used`, and every rule
right-hand side of a recursor among them, names only constants declared in the input it starts from. -/
theorem validate_all_deps {inp inp' : parse.Input} {rows : U32 → Option env.Decl}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (h : inductive.validate_all inp used = Result.ok (.Ok (), inp')) (hrows : EnvRows inp.env rows)
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hdc : DepClosed inp) :
    ∀ n, SetMem used n → ∀ d, rows n = some d →
      (∀ c, ConstReach (termCell inp.t.scope) d.ty c → Declared inp c) ∧
      ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∀ c,
        ConstReach (termCell inp.t.scope) r.rhs c → Declared inp c := by
  unfold inductive.validate_all
    std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter at h
  simp only [bind_ok] at h
  intro n hn
  exact (validate_all_loop_deps _ _ _ h rfl hrows hok hlw hinst hdc).2.2.2 n
    ((KernelModel.setOrder_perm used).mem_iff.mpr hn)




/-- `inductive::validate_all` (`inductive.rs:820-836`) keeps the dependency table in use closed, the recording mode,
and outside it the dependency graph. -/
theorem validate_all_frame {inp inp' : parse.Input} {rows : U32 → Option env.Decl}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (h : inductive.validate_all inp used = Result.ok (.Ok (), inp')) (hrows : EnvRows inp.env rows)
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hdc : DepClosed inp) :
    DepClosed inp' ∧ inp'.recording_deps = inp.recording_deps ∧
      (inp.recording_deps = false → inp'.stream_memo = inp.stream_memo) := by
  unfold inductive.validate_all
    std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter at h
  simp only [bind_ok] at h
  obtain ⟨⟨hr, hg⟩, hdc', -⟩ := validate_all_loop_deps _ _ _ h rfl hrows hok hlw hinst hdc
  exact ⟨hdc', hr, hg⟩


theorem foldl_update_isSome {α : Type} (key : α → U32) (val : α → env.Decl) {R : U32 → Option env.Decl}
    (ds : List α) {n : U32} (h : ∃ d, R n = some d) :
    ∃ d, ds.foldl (fun (r : U32 → Option env.Decl) (x : α) => Function.update r (key x) (some (val x))) R n = some d := by
  induction ds generalizing R with
  | nil => exact h
  | cons x xs ih =>
    refine ih ?_
    beta_reduce
    by_cases hx : n = key x
    · subst hx
      exact ⟨val x, by simp⟩
    · rw [Function.update_of_ne hx]
      exact h

/-- A declared constant has a row. -/
theorem declared_rows {inp : parse.Input} {rows : U32 → Option env.Decl} (hr : EnvRows inp.env rows) {n : U32}
    (h : Declared inp n) : ∃ d, rows n = some d := by
  obtain ⟨d, h⟩ := h
  unfold parse.views.Input.get_dependency at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  cases r with
  | Ok _ => exact ⟨d, (env_get_rows hr n d).mp h⟩
  | Err _ => cases Result.ok_injective h

/-- A constant declared in one input is declared in another with the same views and a row at its name. -/
theorem declared_of_rows {a b : parse.Input} {rows : U32 → Option env.Decl} (hr : EnvRows b.env rows)
    (hv : b.views = a.views) {n : U32} (h : Declared a n) (hn : ∃ d, rows n = some d) : Declared b n := by
  obtain ⟨d, h⟩ := h
  obtain ⟨d', hd'⟩ := hn
  refine ⟨d', ?_⟩
  unfold parse.views.Input.get_dependency at h ⊢
  obtain ⟨r, hvis, h⟩ := bind_eq_ok h
  have hvis' : parse.views.Input.check_dependency_visibility b n = Result.ok r := by
    cases r with
    | Ok u =>
      unfold parse.views.Input.check_dependency_visibility at hvis ⊢
      rw [hv]
      obtain ⟨bv, hbv, hvis⟩ := bind_eq_ok hvis
      rw [hbv, bind_ok]
      cases bv
      · simp only [Bool.false_eq_true, ↓reduceIte] at hvis
        obtain ⟨_, -, hvis⟩ := bind_eq_ok hvis
        cases Result.ok_injective hvis
      · simp
    | Err _ => cases Result.ok_injective h
  cases r with
  | Ok u => rw [hvis', bind_ok]; exact (env_get_rows hr n d').mpr hd'
  | Err _ => cases Result.ok_injective h

theorem DepFields.marksBelow {a b : parse.Input} {N : Nat} (hd : DepFields a b) (h : MarksBelow b N) :
    MarksBelow a N := fun u hu => h u (by
  unfold DepMarked at hu ⊢
  rw [hd.2.1, hd.2.2.1, hd.2.2.2] at hu
  exact hu)


end Layered.Check
