import Layered.Check.EnvOKSteps
import Layered.Check.Unwind

/-!
# Checking Dependencies and Validating a Block

`Input::check_dependencies` (`parse.rs:1630-1826`) only marks visited expressions and records
dependency edges: it keeps the environment and the terms. `inductive::validate_all`
(`inductive.rs:820-836`) validates the row of every name of the block, so each such row whose name is
reserved is safe.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms

namespace Layered.Check

theorem string_literal_support_frame {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = ok (r, self')) :
    self'.env = self.env ∧ self'.t = self.t ∧ self'.checks = self.checks := by
  unfold parse.Input.string_literal_support at h
  unwind h
  all_goals (cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩)

theorem mark_dependency_frame {self self' : parse.Input} {e : U32} {b : Bool}
    (h : parse.Input.mark_dependency self e = ok (b, self')) :
    self'.env = self.env ∧ self'.t = self.t ∧ self'.checks = self.checks := by
  unfold parse.Input.mark_dependency at h
  unwind h
  all_goals (cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩)

theorem check_dependencies_loop_frame :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) res,
      parse.Input.check_dependencies_loop_loop todo self = ok res →
        res.2.1.env = self.env ∧ res.2.1.t = self.t ∧ res.2.1.checks = self.checks := by
  partial_induct parse.Input.check_dependencies_loop_loop
  intro loop ih todo self res h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; first | exact ⟨rfl, rfl, rfl⟩ | exact string_literal_support_frame ‹_›)
    | (obtain ⟨e1, t1, c1⟩ := ih _ _ _ h
       first
         | exact ⟨e1, t1, c1⟩
         | (obtain ⟨e2, t2, c2⟩ := string_literal_support_frame ‹_›
            exact ⟨e1.trans e2, t1.trans t2, c1.trans c2⟩))

theorem check_dependencies_for_loop_frame :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) (owner : U32) (job : Bool) res,
      parse.Input.check_dependencies_for_loop_loop todo self owner job = ok res →
        res.2.1.env = self.env ∧ res.2.1.t = self.t ∧ res.2.1.checks = self.checks := by
  partial_induct parse.Input.check_dependencies_for_loop_loop
  intro loop ih todo self owner job res h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; first | exact ⟨rfl, rfl, rfl⟩ | exact string_literal_support_frame ‹_›)
    | (obtain ⟨e1, t1, c1⟩ := ih _ _ _ _ _ h
       first
         | exact ⟨e1, t1, c1⟩
         | (obtain ⟨e2, t2, c2⟩ := string_literal_support_frame ‹_›
            exact ⟨e1.trans e2, t1.trans t2, c1.trans c2⟩))

private theorem check_dependencies_loop_frame' {todo : alloc.vec.Vec U32} {self : parse.Input}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : parse.Input.check_dependencies_loop_loop todo self = ok res) :
    res.2.1.env = self.env ∧ res.2.1.t = self.t ∧ res.2.1.checks = self.checks :=
  check_dependencies_loop_frame _ _ _ h

private theorem check_dependencies_for_loop_frame' {todo : alloc.vec.Vec U32} {self : parse.Input}
    {owner : U32} {job : Bool}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : parse.Input.check_dependencies_for_loop_loop todo self owner job = ok res) :
    res.2.1.env = self.env ∧ res.2.1.t = self.t ∧ res.2.1.checks = self.checks :=
  check_dependencies_for_loop_frame _ _ _ _ _ h

/-- `Input::check_dependencies` keeps the environment and the terms. -/
theorem check_dependencies_frame {self self' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies self e = ok (r, self')) :
    self'.env = self.env ∧ self'.t = self.t ∧ self'.checks = self.checks := by
  unfold parse.Input.check_dependencies parse.Input.check_dependencies_for parse.Input.check_dependencies_loop
    parse.Input.check_dependencies_for_loop at h
  unwind h using [mark_dependency_frame, check_dependencies_loop_frame', check_dependencies_for_loop_frame']
  all_goals (cases Result.ok_injective h; clear_steps; simp_all only [and_self, not_true_eq_false])

/-- Every reserved text has a reserved shape. -/
theorem reserved_shape_reserved {x : Str} (hx : x ∈ reservedTexts) :
    ∃ p, builtins.reserved_shape x = ok (some p) := by
  simp only [reservedTexts, List.mem_cons, List.not_mem_nil, or_false] at hx
  unfold builtins.reserved_shape
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok]
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := (rw [U32.max_eq]; decide)) [toStr_eq_iff]

/-- `builtins::validate` (`builtins.rs:68-77`) accepts a declaration with a reserved shape only
when it is safe. -/
theorem validate_shape_safe {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {d : env.Decl} {nm : alloc.sync.Arc Str} {p : Usize × builtins.Shape}
    (hname : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev.names
      (UScalar.cast .Usize d.name) = ok nm)
    (hs : builtins.reserved_shape nm = ok (some p))
    (h : builtins.validate t ev ctx d = ok (.Ok (), t')) :
    d.unsafe_ = false ∧ d.«partial» = false := by
  unfold builtins.validate at h
  simp only [env.Environment.impl.names, lift, bind_ok, hname, alloc.sync.Arc.as_ref, hs] at h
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
        ok res → (∀ inp', res = Sum.inl inp' →
          inp'.env = input.env ∧ inp'.t = input.t ∧ inp'.checks = input.checks) ∧
          (∀ q, res = Sum.inr q → q.1 ≠ .Ok ()) := by
  partial_induct inductive.validate_all_loop0_loop0
  intro loop ih iter input res h
  unwind h using [check_dependencies_frame]
  all_goals first
    | (cases Result.ok_injective h; simp)
    | (obtain ⟨h1, h2⟩ := ih _ _ _ h
       obtain ⟨fe, ft, fc⟩ := ‹_ ∧ _ ∧ _›
       exact ⟨fun inp' hres => (h1 inp' hres).imp (·.trans fe) (fun h => h.imp (·.trans ft) (·.trans fc)), h2⟩)

/-- The term stores `builtins::validate` (`builtins.rs:68-137`) leaves after a sequence of calls. -/
inductive ValidateChain : term.Terms → term.Terms → Prop
  | refl (t : term.Terms) : ValidateChain t t
  | step {t t' t'' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {d : env.Decl}
      {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} :
      builtins.validate t ev ctx d = ok (r, t') → ValidateChain t' t'' → ValidateChain t t''

/-- `inductive::validate_all` (`inductive.rs:820-836`) keeps the environment, and the row of every
name it validates exists and is safe when its name is reserved. -/
theorem validate_all_loop_safe {rows : U32 → Option env.Decl} :
    ∀ (it : std.collections.hash.set.IntoIter U32 alloc.alloc.Global) (inp : parse.Input) res,
      inductive.validate_all_loop0 it inp = ok res → res.1 = .Ok () →
      EnvRows inp.env rows → InMemoryArenaWF inp.env.names →
      res.2.env = inp.env ∧ res.2.checks = inp.checks ∧ ValidateChain inp.t res.2.t ∧
      ∀ n ∈ it.remaining, ∃ d, rows n = some d ∧
        ∀ text, arenaCell inp.env.names n.val = some text → text ∈ reservedTexts →
          d.unsafe_ = false ∧ d.«partial» = false := by
  partial_induct inductive.validate_all_loop0
  intro loop ih it inp res h hok hrows hnw
  obtain ⟨⟨o, it1⟩, hnext, h⟩ := bind_eq_ok h
  unfold std.collections.hash.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next at hnext
  split at hnext
  · rename_i hrem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    exact ⟨rfl, rfl, .refl _, by simp [hrem]⟩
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
    all_goals (cases Result.ok_injective h; cases hok)
  | some val =>
  simp only [hrx, core.option.Option.ok_or_else, bind_ok, alloc.sync.Arc.clone] at h
  obtain ⟨⟨r1, input1⟩, hdep, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨hf1, hft1, hfc1⟩ := check_dependencies_frame hdep
  cases r1 with
  | Err e => cases Result.ok_injective h; cases hok
  | Ok _ =>
  try dsimp only at h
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
  have hsk' : ∀ p, sk = Sum.inl p → p.1.env = inp.env ∧ p.1.t = inp.t ∧ p.1.checks = inp.checks := by
    intro p hp
    subst hp
    split at hsk
    · obtain ⟨_, _, hsk⟩ := bind_eq_ok hsk
      obtain ⟨s1, hs1, hsk⟩ := bind_eq_ok hsk
      split at hsk
      · cases Result.ok_injective hsk
        obtain ⟨a, b, c⟩ := (validate_rules_frame _ _ _ hs1).1 _ rfl
        exact ⟨a.trans hf1, b.trans hft1, c.trans hfc1⟩
      · cases Result.ok_injective hsk
    · cases Result.ok_injective hsk
      exact ⟨hf1, hft1, hfc1⟩
  split at h
  · rename_i p
    obtain ⟨input2, iter2⟩ := p
    obtain ⟨he2, ht2, hc2⟩ : input2.env = inp.env ∧ input2.t = inp.t ∧ input2.checks = inp.checks := hsk' _ rfl
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨r2, t2⟩, hval, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r2 with
    | Err e => cases Result.ok_injective h; cases hok
    | Ok _ =>
    try dsimp only at h
    have hiter : iter2 = ⟨xs⟩ := by
      split at hsk
      · obtain ⟨_, _, hsk⟩ := bind_eq_ok hsk
        obtain ⟨s1, hs1, hsk⟩ := bind_eq_ok hsk
        split at hsk
        · cases Result.ok_injective hsk; rfl
        · cases Result.ok_injective hsk
      · cases Result.ok_injective hsk; rfl
    subst hiter
    obtain ⟨hres, hresc, hrest_t, hrest⟩ := ih _ _ _ h hok (by simpa [he2] using hrows) (by simpa [he2] using hnw)
    refine ⟨hres.trans he2, hresc.trans hc2, by rw [← ht2]; exact .step hval hrest_t, fun n hn => ?_⟩
    simp only [hrem, List.mem_cons] at hn
    rcases hn with rfl | hn
    · refine ⟨val, hrx, fun text hc ht => ?_⟩
      obtain ⟨p, hp⟩ := reserved_shape_reserved ht
      have hname := hrows.names n val hrx
      refine validate_shape_safe (nm := text) ?_ hp hval
      rw [he2]
      exact arena_index_of_cell hnw (by rw [Layered.Terms.cast_usize_val, hname]; exact hc)
    · obtain ⟨d, hd, hs⟩ := hrest n hn
      exact ⟨d, hd, fun text hc ht => hs text (by simpa [he2] using hc) ht⟩
  · cases Result.ok_injective h
    exact absurd hok (hskr _ rfl)

/-- `inductive::validate_all` (`inductive.rs:820-836`) keeps the environment, and every name of
`used` has a row, which is safe when its name is reserved. -/
theorem validate_all_safe {inp inp' : parse.Input} {rows : U32 → Option env.Decl}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (h : inductive.validate_all inp used = ok (.Ok (), inp')) (hrows : EnvRows inp.env rows)
    (hnw : InMemoryArenaWF inp.env.names) :
    inp'.env = inp.env ∧ inp'.checks = inp.checks ∧ ValidateChain inp.t inp'.t ∧
      ∀ n ∈ used.map.contents.entries.map Prod.fst, ∃ d, rows n = some d ∧
      ∀ text, arenaCell inp.env.names n.val = some text → text ∈ reservedTexts →
        d.unsafe_ = false ∧ d.«partial» = false := by
  unfold inductive.validate_all
    std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter at h
  simp only [bind_ok] at h
  obtain ⟨he, hc, ht, hs⟩ := validate_all_loop_safe _ _ _ h rfl hrows hnw
  exact ⟨he, hc, ht, fun n hn => hs n ((KernelModel.setOrder_perm used).mem_iff.mpr hn)⟩
#print axioms check_dependencies_frame
#print axioms validate_all_safe

end Layered.Check
