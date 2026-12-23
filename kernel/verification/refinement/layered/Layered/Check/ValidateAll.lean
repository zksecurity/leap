import Layered.Check.EnvOKSteps
import Layered.Check.KnownResolutions
import Layered.Check.Unwind

/-!
# Checking Dependencies and Validating a Block

`Input::check_dependencies` (`parse.rs:2352-2476`) only marks visited expressions: it keeps the
environment, the terms and the package verdicts. `inductive::validate_all`
(`inductive.rs:820-836`) validates the row of every name of the block, so each such row whose name is
reserved is safe.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms

namespace Layered.Check

theorem string_literal_support_frame {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = Result.ok (r, self')) :
    self'.env = self.env ∧ self'.t = self.t ∧ self'.package_verdicts = self.package_verdicts ∧
      self'.views = self.views ∧ self'.root_view = self.root_view := by
  unfold parse.Input.string_literal_support at h
  unwind h
  all_goals (cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

theorem byte_array_literal_support_frame {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.byte_array_literal_support self = Result.ok (r, self')) :
    self'.env = self.env ∧ self'.t = self.t ∧ self'.package_verdicts = self.package_verdicts ∧
      self'.views = self.views ∧ self'.root_view = self.root_view := by
  unfold parse.Input.byte_array_literal_support at h
  unwind h
  all_goals (cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

theorem mark_dependency_frame {self self' : parse.Input} {e : U32} {b : Bool}
    (h : parse.Input.mark_dependency self e = Result.ok (b, self')) :
    self'.env = self.env ∧ self'.t = self.t ∧ self'.package_verdicts = self.package_verdicts ∧
      self'.views = self.views ∧ self'.root_view = self.root_view := by
  unfold parse.Input.mark_dependency at h
  unwind h
  all_goals (cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

#decompose parse.Input.check_dependencies_loop_loop DepC.split
  afterLets (branch 1 (letAt 4 (full))) => DepC.next
  afterLets (branch 1 (letAt 3 (full))) => DepC.node

private theorem dep_node_continue {self : parse.Input} {todo : alloc.vec.Vec U32} {tr : Bool}
    {nv : scope_backend.NodeView} {p : (parse.Input × alloc.vec.Vec U32)}
    (h : DepC.node self todo tr nv = Result.ok (.inr (.inl p))) :
    p.1.env = self.env ∧ p.1.t = self.t ∧ p.1.package_verdicts = self.package_verdicts ∧
      p.1.views = self.views ∧ p.1.root_view = self.root_view := by
  unfold DepC.node at h
  unwind h
  all_goals cases Result.ok_injective h
  all_goals first
    | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | exact string_literal_support_frame ‹_›
    | exact byte_array_literal_support_frame ‹_›

private theorem dep_node_stop {self : parse.Input} {todo : alloc.vec.Vec U32} {tr : Bool}
    {nv : scope_backend.NodeView} {q : (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32)}
    (h : DepC.node self todo tr nv = Result.ok (.inr (.inr q))) :
    q.2.1.env = self.env ∧ q.2.1.t = self.t ∧ q.2.1.package_verdicts = self.package_verdicts ∧
      q.2.1.views = self.views ∧ q.2.1.root_view = self.root_view := by
  unfold DepC.node at h
  unwind h
  all_goals cases Result.ok_injective h
  all_goals first
    | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | exact string_literal_support_frame ‹_›
    | exact byte_array_literal_support_frame ‹_›

private theorem dep_next_continue {self : parse.Input} {todo : alloc.vec.Vec U32} {tr : Bool}
    {nv : scope_backend.NodeView} {s1 : (alloc.vec.Vec U32 × U32 × U32 ⊕ (parse.Input × alloc.vec.Vec U32) ⊕ (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32))} {p : (parse.Input × alloc.vec.Vec U32)}
    (node : DepC.node self todo tr nv = Result.ok s1) (h : DepC.next self tr s1 = Result.ok (.inl p)) :
    p.1.env = self.env ∧ p.1.t = self.t ∧ p.1.package_verdicts = self.package_verdicts ∧
      p.1.views = self.views ∧ p.1.root_view = self.root_view := by
  unfold DepC.next at h
  rcases s1 with s1 | s1 | s1
  · unwind h
    all_goals cases Result.ok_injective h
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases Result.ok_injective h
    exact dep_node_continue node
  · cases Result.ok_injective h

private theorem dep_next_stop {self : parse.Input} {todo : alloc.vec.Vec U32} {tr : Bool}
    {nv : scope_backend.NodeView} {s1 : (alloc.vec.Vec U32 × U32 × U32 ⊕ (parse.Input × alloc.vec.Vec U32) ⊕ (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32))} {q : (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32)}
    (node : DepC.node self todo tr nv = Result.ok s1) (h : DepC.next self tr s1 = Result.ok (.inr q)) :
    q.2.1.env = self.env ∧ q.2.1.t = self.t ∧ q.2.1.package_verdicts = self.package_verdicts ∧
      q.2.1.views = self.views ∧ q.2.1.root_view = self.root_view := by
  unfold DepC.next at h
  rcases s1 with s1 | s1 | s1
  · unwind h
    all_goals cases Result.ok_injective h
  · cases Result.ok_injective h
  · cases Result.ok_injective h
    exact dep_node_stop node

theorem check_dependencies_loop_frame :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) res,
      parse.Input.check_dependencies_loop_loop todo self = Result.ok res →
        res.2.1.env = self.env ∧ res.2.1.t = self.t ∧ res.2.1.package_verdicts = self.package_verdicts ∧
      res.2.1.views = self.views ∧ res.2.1.root_view = self.root_view := by
  partial_induct parse.Input.check_dependencies_loop_loop
  intro loop ih todo self res h
  simp only [← DepC.node.eq_def, ← DepC.next.eq_def] at h
  obtain ⟨⟨o, todo1⟩, _, h⟩ := bind_eq_ok h
  rcases o with _ | e
  · cases Result.ok_injective h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨s1, node, h⟩ := bind_eq_ok h
  obtain ⟨s2, next, h⟩ := bind_eq_ok h
  rcases s2 with ⟨self1, todo2⟩ | q
  · obtain ⟨e1, t1, c1, v1, w1⟩ := ih _ _ _ h
    obtain ⟨e2, t2, c2, v2, w2⟩ := dep_next_continue node next
    exact ⟨e1.trans e2, t1.trans t2, c1.trans c2, v1.trans v2, w1.trans w2⟩
  · cases Result.ok_injective h
    exact dep_next_stop node next

theorem check_dependencies_monotonic_loop_frame :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) res,
      parse.Input.check_dependencies_monotonic_loop_loop todo self = Result.ok res →
        res.2.1.env = self.env ∧ res.2.1.t = self.t ∧ res.2.1.package_verdicts = self.package_verdicts ∧
      res.2.1.views = self.views ∧ res.2.1.root_view = self.root_view := by
  partial_induct parse.Input.check_dependencies_monotonic_loop_loop
  intro loop ih todo self res h
  unwind h
  all_goals first
    | (cases Result.ok_injective h
       first
         | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
         | exact string_literal_support_frame ‹_›
         | exact byte_array_literal_support_frame ‹_›)
    | (obtain ⟨e1, t1, c1, v1, w1⟩ := ih _ _ _ h
       first
         | exact ⟨e1, t1, c1, v1, w1⟩
         | (rename_i hv;
            exact let ⟨e2, t2, c2, v2, w2⟩ := string_literal_support_frame hv;
                  ⟨e1.trans e2, t1.trans t2, c1.trans c2, v1.trans v2, w1.trans w2⟩)
         | (rename_i hv;
            exact let ⟨e2, t2, c2, v2, w2⟩ := byte_array_literal_support_frame hv;
                  ⟨e1.trans e2, t1.trans t2, c1.trans c2, v1.trans v2, w1.trans w2⟩))

private theorem check_dependencies_loop_frame' {todo : alloc.vec.Vec U32} {self : parse.Input}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : parse.Input.check_dependencies_loop_loop todo self = Result.ok res) :
    res.2.1.env = self.env ∧ res.2.1.t = self.t ∧ res.2.1.package_verdicts = self.package_verdicts ∧
      res.2.1.views = self.views ∧ res.2.1.root_view = self.root_view := by
  exact check_dependencies_loop_frame _ _ _ h

private theorem check_dependencies_monotonic_loop_frame' {todo : alloc.vec.Vec U32} {self : parse.Input}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : parse.Input.check_dependencies_monotonic_loop_loop todo self = Result.ok res) :
    res.2.1.env = self.env ∧ res.2.1.t = self.t ∧ res.2.1.package_verdicts = self.package_verdicts ∧
      res.2.1.views = self.views ∧ res.2.1.root_view = self.root_view := by
  exact check_dependencies_monotonic_loop_frame _ _ _ h

private theorem check_dependencies_fields {self self' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies self e = Result.ok (r, self')) :
    self'.env = self.env ∧ self'.t = self.t ∧ self'.package_verdicts = self.package_verdicts ∧
      self'.views = self.views ∧ self'.root_view = self.root_view := by
  unfold parse.Input.check_dependencies at h
  by_cases hstream : self.recording_deps = true
  · simp only [hstream, ↓reduceIte] at h
    peel h as ⟨hit, hhit⟩
    cases hit
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      unfold parse.Input.check_dependencies_monotonic at h
      obtain ⟨⟨todo, rest⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨todo1, _, h⟩ := bind_eq_ok h
      obtain ⟨memo, _, h⟩ := bind_eq_ok h
      obtain ⟨todo2, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨res, out, todo3⟩, hloop, h⟩ := bind_eq_ok h
      have hf := check_dependencies_monotonic_loop_frame' hloop
      unwind h
      all_goals (cases Result.ok_injective h; exact hf)
    · cases Result.ok_injective h
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hstream, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
    obtain ⟨len, _, h⟩ := bind_eq_ok h
    obtain ⟨memo, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨hit, marked⟩, hmarked, h⟩ := bind_eq_ok h
    have ⟨he, ht, hc, hv, hw⟩ := mark_dependency_frame hmarked
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases hit
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨todo, rest⟩, _, h⟩ := bind_eq_ok h
      peel h as ⟨todo1, htodo1⟩
      peel h as ⟨todo2, htodo2⟩
      obtain ⟨⟨res, out, todo3⟩, hloop, h⟩ := bind_eq_ok h
      have ⟨he1, ht1, hc1, hv1, hw1⟩ := check_dependencies_loop_frame' hloop
      cases Result.ok_injective h
      exact ⟨he1.trans he, ht1.trans ht, hc1.trans hc, hv1.trans hv, hw1.trans hw⟩
    · cases Result.ok_injective h
      exact ⟨he, ht, hc, hv, hw⟩

/-- `Input::check_dependencies` keeps the environment, the terms and the package verdicts. -/
theorem check_dependencies_frame {self self' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies self e = Result.ok (r, self')) :
    self'.env = self.env ∧ self'.t = self.t ∧ self'.package_verdicts = self.package_verdicts :=
  let ⟨he, ht, hc, _, _⟩ := check_dependencies_fields h
  ⟨he, ht, hc⟩

/-- `Input::check_dependencies` keeps the module views. -/
theorem check_dependencies_views {self self' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies self e = Result.ok (r, self')) : self'.views = self.views :=
  (check_dependencies_fields h).2.2.2.1

/-- `Input::check_dependencies` keeps the root view. -/
theorem check_dependencies_root_view {self self' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies self e = Result.ok (r, self')) : self'.root_view = self.root_view :=
  (check_dependencies_fields h).2.2.2.2

/-- Every reserved text has a reserved shape. -/
theorem reserved_shape_reserved {x : Str} (hx : x ∈ reservedTexts) :
    ∃ p, builtins.reserved_shape x = Result.ok (some p) := by
  simp only [reservedTexts, List.mem_cons, List.not_mem_nil, or_false] at hx
  unfold builtins.reserved_shape
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok]
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := (rw [U32.max_eq]; decide)) [toStr_eq_iff]

/-- `builtins::validate` (`builtins.rs:68-77`) accepts a declaration with a reserved shape only
when it is safe. -/
theorem validate_shape_safe {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {d : env.Decl} {nm : alloc.sync.Arc Str} {p : Usize × builtins.Shape}
    (hname : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record ev.names
      (UScalar.cast .Usize d.name) = Result.ok nm)
    (hs : builtins.reserved_shape nm = Result.ok (some p))
    (h : builtins.validate t ev ctx d = Result.ok (.Ok (), t')) :
    d.unsafe_ = false ∧ d.«partial» = false := by
  unfold builtins.validate at h
  have hname' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names
      (UScalar.cast .Usize d.name) = Result.ok nm := hname
  simp only [env.Environment.impl.names, lift, bind_ok, hname', alloc.sync.Arc.as_ref, hs] at h
  obtain ⟨q, _, h⟩ := bind_eq_ok h
  obtain ⟨sh, hsh, h⟩ := bind_eq_ok h
  have : sh = Sum.inl (some p) := by
    cases q
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsh
      exact (Result.ok_injective hsh).symm
    · simp only [↓reduceIte] at hsh
      exact (Result.ok_injective hsh).symm
  subst this
  cases hu : d.unsafe_ <;> cases hp : d.«partial»
  · exact ⟨rfl, rfl⟩
  all_goals
    simp only [hu, hp, ↓reduceIte, Bool.false_eq_true] at h
    iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
theorem validate_rules_frame {n0 : U32} {iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global}
    {n1 : U32} {decl : alloc.sync.Arc env.Decl} {i i1 i2 i3 : Usize} {rules : alloc.vec.Vec env.Rule} {b : Bool}
    {i4 i5 : U32} {v : alloc.vec.Vec U32} {i6 : U32} {b1 b2 : Bool} {o : Option (alloc.sync.Arc env.Identity)} :
    ∀ (iter : core.slice.iter.Iter env.Rule) (input : parse.Input) res,
      inductive.validate_all_loop0_loop0 iter input n0 iter1 n1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o =
        Result.ok res → (∀ inp', res = Sum.inl inp' →
          inp'.env = input.env ∧ inp'.t = input.t ∧ inp'.package_verdicts = input.package_verdicts ∧
            inp'.views = input.views ∧ inp'.root_view = input.root_view) ∧
          (∀ q, res = Sum.inr q → q.1 ≠ .Ok ()) := by
  partial_induct inductive.validate_all_loop0_loop0
  intro loop ih iter input res h
  unwind h using [check_dependencies_fields]
  all_goals first
    | (cases Result.ok_injective h; simp)
    | (obtain ⟨h1, h2⟩ := ih _ _ _ h
       obtain ⟨fe, ft, fc, fv, fw⟩ := ‹_ ∧ _ ∧ _ ∧ _ ∧ _›
       exact ⟨fun inp' hres => (h1 inp' hres).imp (·.trans fe) (fun h => h.imp (·.trans ft)
         (fun h => h.imp (·.trans fc) (fun h => h.imp (·.trans fv) (·.trans fw)))), h2⟩)

/-- The term stores `builtins::validate` (`builtins.rs:68-137`) leaves after a sequence of calls. -/
inductive ValidateChain : term.Terms → term.Terms → Prop
  | refl (t : term.Terms) : ValidateChain t t
  | step {t t' t'' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {d : env.Decl}
      {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} :
      builtins.validate t ev ctx d = Result.ok (r, t') → ValidateChain t' t'' → ValidateChain t t''

/-- `inductive::validate_all` (`inductive.rs:820-836`) keeps the environment, and the row of every
name it validates exists and is safe when its name is reserved. -/
theorem validate_all_loop_safe {rows : U32 → Option env.Decl} :
    ∀ (it : std.collections.hash.set.IntoIter U32 alloc.alloc.Global) (inp : parse.Input) res,
      inductive.validate_all_loop0 it inp = Result.ok res → res.1 = .Ok () →
      EnvRows inp.env rows → ArenaWF inp.env.names →
      res.2.env = inp.env ∧ res.2.package_verdicts = inp.package_verdicts ∧ ValidateChain inp.t res.2.t ∧
      (∀ n ∈ it.remaining, ∃ d, rows n = some d ∧
        ∀ text, arenaCell inp.env.names n.val = some text → text ∈ reservedTexts →
          d.unsafe_ = false ∧ d.«partial» = false) ∧
      ∀ n ∈ it.remaining, ∃ d, rows n = some d ∧
        ∃ (t t' : term.Terms) (ctx : synthetic.Context), builtins.validate t inp.env ctx d = Result.ok (.Ok (), t') := by
  partial_induct inductive.validate_all_loop0
  intro loop ih it inp res h hok hrows hnw
  obtain ⟨⟨o, it1⟩, hnext, h⟩ := bind_eq_ok h
  unfold std.collections.hash.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next at hnext
  split at hnext
  · rename_i hrem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    exact ⟨rfl, rfl, .refl _, by simp [hrem], by simp [hrem]⟩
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
    cases Result.ok_injective h; cases hok
  | some val =>
  simp only [hrx, core.option.Option.ok_or_else, bind_ok, alloc.sync.Arc.clone] at h
  obtain ⟨⟨r1, input1⟩, hdep, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨hf1, hft1, hfc1⟩ := check_dependencies_frame hdep
  cases r1 with
  | Err e => cases Result.ok_injective h; cases hok
  | Ok _ =>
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
  have hsk' : ∀ p, sk = Sum.inl p → p.1.env = inp.env ∧ p.1.t = inp.t ∧ p.1.package_verdicts = inp.package_verdicts := by
    intro p hp
    subst hp
    split at hsk
    · obtain ⟨_, _, hsk⟩ := bind_eq_ok hsk
      obtain ⟨s1, hs1, hsk⟩ := bind_eq_ok hsk
      split at hsk
      · cases Result.ok_injective hsk
        obtain ⟨a, b, c, -, -⟩ := (validate_rules_frame _ _ _ hs1).1 _ rfl
        exact ⟨a.trans hf1, b.trans hft1, c.trans hfc1⟩
      · cases Result.ok_injective hsk
    · cases Result.ok_injective hsk
      exact ⟨hf1, hft1, hfc1⟩
  split at h
  · rename_i p
    obtain ⟨input2, iter2⟩ := p
    obtain ⟨he2, ht2, hc2⟩ : input2.env = inp.env ∧ input2.t = inp.t ∧ input2.package_verdicts = inp.package_verdicts := hsk' _ rfl
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨ctx, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨r2, t2⟩, hval, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r2 with
    | Err e => cases Result.ok_injective h; cases hok
    | Ok _ =>
    dsimp only at h
    have hiter : iter2 = ⟨xs⟩ := by
      split at hsk
      · obtain ⟨_, _, hsk⟩ := bind_eq_ok hsk
        obtain ⟨s1, hs1, hsk⟩ := bind_eq_ok hsk
        split at hsk
        · cases Result.ok_injective hsk; rfl
        · cases Result.ok_injective hsk
      · cases Result.ok_injective hsk; rfl
    subst hiter
    obtain ⟨hres, hresc, hrest_t, hrest, hrestV⟩ :=
      ih _ _ _ h hok (by simpa [he2] using hrows) (by simpa [he2] using hnw)
    refine ⟨hres.trans he2, hresc.trans hc2, by rw [← ht2]; exact .step hval hrest_t, fun n hn => ?_, fun n hn => ?_⟩
    rotate_left
    · simp only [hrem, List.mem_cons] at hn
      rcases hn with rfl | hn
      · exact ⟨val, hrx, _, _, _, by rw [← he2]; exact hval⟩
      · obtain ⟨d, hd, t, t', c', hv⟩ := hrestV n hn
        exact ⟨d, hd, t, t', c', by simpa [he2] using hv⟩
    simp only [hrem, List.mem_cons] at hn
    rcases hn with rfl | hn
    · refine ⟨val, hrx, fun text hc ht => ?_⟩
      obtain ⟨p, hp⟩ := reserved_shape_reserved ht
      have hname := hrows.names n val hrx
      refine validate_shape_safe (nm := text) ?_ hp hval
      rw [he2]
      exact Layered.Terms.arena_index_of_cell (by rw [Layered.Terms.cast_usize_val, hname]; exact hc)
    · obtain ⟨d, hd, hs⟩ := hrest n hn
      exact ⟨d, hd, fun text hc ht => hs text (by simpa [he2] using hc) ht⟩
  · cases Result.ok_injective h
    exact absurd hok (hskr _ rfl)

/-- `inductive::validate_all` (`inductive.rs:820-836`) keeps the environment, and every name of
`used` has a row, which is safe when its name is reserved. -/
theorem validate_all_safe {inp inp' : parse.Input} {rows : U32 → Option env.Decl}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (h : inductive.validate_all inp used = Result.ok (.Ok (), inp')) (hrows : EnvRows inp.env rows)
    (hnw : ArenaWF inp.env.names) :
    inp'.env = inp.env ∧ inp'.package_verdicts = inp.package_verdicts ∧ ValidateChain inp.t inp'.t ∧
      (∀ n ∈ used.map.contents.entries.map Prod.fst, ∃ d, rows n = some d ∧
      ∀ text, arenaCell inp.env.names n.val = some text → text ∈ reservedTexts →
        d.unsafe_ = false ∧ d.«partial» = false) ∧
      ∀ n ∈ used.map.contents.entries.map Prod.fst, ∃ d, rows n = some d ∧
        ∃ (t t' : term.Terms) (ctx : synthetic.Context), builtins.validate t inp.env ctx d = Result.ok (.Ok (), t') := by
  unfold inductive.validate_all
    std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter at h
  simp only [bind_ok] at h
  obtain ⟨he, hc, ht, hs, hv⟩ := validate_all_loop_safe _ _ _ h rfl hrows hnw
  exact ⟨he, hc, ht, fun n hn => hs n ((KernelModel.setOrder_perm used).mem_iff.mpr hn),
    fun n hn => hv n ((KernelModel.setOrder_perm used).mem_iff.mpr hn)⟩


end Layered.Check
