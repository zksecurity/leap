import Layered.Check.CheckBlock
import Layered.Check.Unwind

/-!
# Framing `parse.Input.install`

The passes inside `parse.Input.install` and the mutual definition block (dependency marking, string literal
support, universe scope, uninterpreted-expression and fingerprint checks) keep the input's core fields
(`InputInstallCoreEq`) and its outer state (`InputOuterEq`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- Outer state fields of `parse.Input` untouched by non-batch declaration checking/framing helpers. -/
def InputOuterEq (a b : parse.Input) : Prop :=
  a.jobs = b.jobs ∧ a.pending = b.pending ∧ a.pending_batch = b.pending_batch ∧
  a.stores = b.stores ∧ a.views = b.views ∧ a.transaction = b.transaction ∧
  a.transaction_failed = b.transaction_failed ∧ a.context = b.context ∧
  a.generations = b.generations ∧ a.names = b.names ∧ a.levels = b.levels ∧ a.exprs = b.exprs ∧
  a.clique = b.clique ∧ a.defer_submit = b.defer_submit

theorem InputOuterEq.refl (a : parse.Input) : InputOuterEq a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem InputOuterEq.trans {a b c : parse.Input}
    (h1 : InputOuterEq a b) (h2 : InputOuterEq b c) : InputOuterEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
   h1.2.2.2.2.1.trans h2.2.2.2.2.1, h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Core fields of `parse.Input` untouched by dependency/scope/fingerprint passes inside `parse.Input.install`. -/
def InputInstallCoreEq (a b : parse.Input) : Prop :=
  a.t = b.t ∧ a.env = b.env ∧ a.checks = b.checks ∧ a.defer_submit = b.defer_submit ∧ InputOuterEq a b

theorem InputInstallCoreEq.refl (a : parse.Input) : InputInstallCoreEq a a :=
  ⟨rfl, rfl, rfl, rfl, InputOuterEq.refl a⟩

theorem InputInstallCoreEq.trans {a b c : parse.Input}
    (h1 : InputInstallCoreEq a b) (h2 : InputInstallCoreEq b c) : InputInstallCoreEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.trans h2.2.2.2.2⟩

theorem string_literal_support_install_core {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = Result.ok (r, self')) :
    InputInstallCoreEq self' self := by
  unfold parse.Input.string_literal_support at h
  unwind h
  all_goals (cases Result.ok_injective h; exact InputInstallCoreEq.refl _)

theorem mark_dependency_install_core {self self' : parse.Input} {e : U32} {b : Bool}
    (h : parse.Input.mark_dependency self e = Result.ok (b, self')) :
    InputInstallCoreEq self' self := by
  unfold parse.Input.mark_dependency at h
  unwind h
  all_goals (cases Result.ok_injective h; exact InputInstallCoreEq.refl _)

theorem check_dependencies_loop_install_core :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) res,
      parse.Input.check_dependencies_loop_loop todo self = Result.ok res →
      InputInstallCoreEq res.2.1 self := by
  partial_induct parse.Input.check_dependencies_loop_loop
  intro loop ih todo self res h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; first | exact InputInstallCoreEq.refl _ | exact string_literal_support_install_core ‹_›)
    | (have h1 := ih _ _ _ h
       first
         | exact h1
         | exact h1.trans (string_literal_support_install_core ‹_›))

theorem check_dependencies_for_loop_install_core :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) (owner : U32) (job : Bool) res,
      parse.Input.check_dependencies_for_loop_loop todo self owner job = Result.ok res →
      InputInstallCoreEq res.2.1 self := by
  partial_induct parse.Input.check_dependencies_for_loop_loop
  intro loop ih todo self owner job res h
  unwind h using [string_literal_support_install_core]
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputInstallCoreEq, InputOuterEq, and_true])
    | (have h1 := ih _ _ _ _ _ h; clear_steps; simp_all only [InputInstallCoreEq, InputOuterEq, and_true])

theorem check_dependencies_loop_install_core' {todo : alloc.vec.Vec U32} {self : parse.Input}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : parse.Input.check_dependencies_loop_loop todo self = Result.ok res) :
    InputInstallCoreEq res.2.1 self :=
  check_dependencies_loop_install_core _ _ _ h

theorem check_dependencies_for_loop_install_core' {todo : alloc.vec.Vec U32} {self : parse.Input}
    {owner : U32} {job : Bool}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : parse.Input.check_dependencies_for_loop_loop todo self owner job = Result.ok res) :
    InputInstallCoreEq res.2.1 self :=
  check_dependencies_for_loop_install_core _ _ _ _ _ h

theorem check_dependencies_install_core {self self' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies self e = Result.ok (r, self')) :
    InputInstallCoreEq self' self := by
  unfold parse.Input.check_dependencies parse.Input.check_dependencies_for
    parse.Input.check_dependencies_loop parse.Input.check_dependencies_for_loop at h
  unwind h using [mark_dependency_install_core, check_dependencies_loop_install_core', check_dependencies_for_loop_install_core']
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputInstallCoreEq, InputOuterEq, and_true, not_true_eq_false])

theorem check_dependencies_for_install_core {self self' : parse.Input} {e job_idx : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies_for self e job_idx = Result.ok (r, self')) :
    InputInstallCoreEq self' self := by
  unfold parse.Input.check_dependencies_for parse.Input.check_dependencies_for_loop at h
  unwind h using [check_dependencies_for_loop_install_core']
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputInstallCoreEq, InputOuterEq, and_true, not_true_eq_false])

abbrev ueOut (res : _root_.Sum parse.Input (error_ast.Error error.Diagnostic × parse.Input)) :
    parse.Input :=
  match res with | .inl x => x | .inr p => p.2

theorem check_uninterpreted_expr_loop0_loop0_eq (params : Slice U32) (i : parse.Input)
    (root : U32) (rejects_unsafe : Bool) (m : scope_backend.Meta)
    (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (todo : alloc.vec.Vec U32) (expr expr1 nm : U32) (levels : expr_ast.universe_args.UniverseArgs)
    (s : scope_backend.Storage) (arity : Usize) (s1 : Slice U32) :
    ∀ (iter : core.slice.iter.Iter U32)
      (res : _root_.Sum parse.Input (error_ast.Error error.Diagnostic × parse.Input)),
      parse.Input.check_uninterpreted_expr_loop0_loop0 params iter i root rejects_unsafe m seen
        todo expr expr1 nm levels s arity s1 = Result.ok res →
      ueOut res = i := by
  partial_induct parse.Input.check_uninterpreted_expr_loop0_loop0
  intro loop ih iter res h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; rfl)
    | exact ih _ _ h

theorem check_uninterpreted_expr_loop0_loop0_eq' {params : Slice U32}
    {iter : core.slice.iter.Iter U32} {i : parse.Input} {root : U32} {rejects_unsafe : Bool}
    {m : scope_backend.Meta}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {todo : alloc.vec.Vec U32} {expr expr1 nm : U32} {levels : expr_ast.universe_args.UniverseArgs}
    {s : scope_backend.Storage} {arity : Usize} {s1 : Slice U32}
    {res : _root_.Sum parse.Input (error_ast.Error error.Diagnostic × parse.Input)}
    (h : parse.Input.check_uninterpreted_expr_loop0_loop0 params iter i root rejects_unsafe m seen
      todo expr expr1 nm levels s arity s1 = Result.ok res) :
    ueOut res = i :=
  check_uninterpreted_expr_loop0_loop0_eq params i root rejects_unsafe m seen todo expr expr1 nm
    levels s arity s1 iter res h

theorem check_uninterpreted_expr_loop0_install_core (params : Slice U32)
    (scope : Slice (U32 × Usize)) (root : U32) (rejects_unsafe : Bool) (m : scope_backend.Meta) :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.check_uninterpreted_expr_loop0 params scope todo self root rejects_unsafe m seen = Result.ok res →
      InputInstallCoreEq (litOut res) self := by
  partial_induct parse.Input.check_uninterpreted_expr_loop0
  intro loop ih todo self seen res h
  unwind h using [string_literal_support_install_core, check_uninterpreted_expr_loop0_loop0_eq']
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only [litOut, ueOut, InputInstallCoreEq, InputOuterEq, and_true])
    | (have h1 := ih _ _ _ _ h; clear_steps; simp_all only [litOut, ueOut, InputInstallCoreEq, InputOuterEq, and_true])

theorem check_uninterpreted_expr_install_core {self self' : parse.Input}
    {root : U32} {params : Slice U32} {scope : Slice (U32 × Usize)} {rejects_unsafe : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_uninterpreted_expr self root params scope rejects_unsafe = Result.ok (r, self')) :
    InputInstallCoreEq self' self := by
  unfold parse.Input.check_uninterpreted_expr at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact InputInstallCoreEq.refl _)
    | (cases Result.ok_injective h
       exact check_uninterpreted_expr_loop0_install_core params scope root rejects_unsafe _ _ _ _ _ ‹_›)

theorem level_param_bit_install_core {self self' : parse.Input} {nm : U32} {o : Option U64}
    (h : parse.Input.level_param_bit self nm = Result.ok (o, self')) :
    InputInstallCoreEq self' self := by
  unfold parse.Input.level_param_bit at h
  unwind h
  all_goals (cases Result.ok_injective h; exact InputInstallCoreEq.refl _)

theorem level_mask_loop_install_core :
    ∀ (iter : core.ops.range.Range Usize) (i i' : parse.Input),
      parse.Input.level_mask_loop iter i = Result.ok i' → InputInstallCoreEq i' i := by
  partial_induct parse.Input.level_mask_loop
  intro loop ih iter i i' h
  unwind h using [level_param_bit_install_core]
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputInstallCoreEq, InputOuterEq, and_true])
    | (have h1 := ih _ _ _ h; clear_steps; simp_all only [InputInstallCoreEq, InputOuterEq, and_true])

theorem level_mask_loop_install_core' {iter : core.ops.range.Range Usize} {i i' : parse.Input}
    (h : parse.Input.level_mask_loop iter i = Result.ok i') : InputInstallCoreEq i' i :=
  level_mask_loop_install_core iter i i' h

theorem level_mask_install_core {self self' : parse.Input} {l : U32} {m : U64}
    (h : parse.Input.level_mask self l = Result.ok (m, self')) :
    InputInstallCoreEq self' self := by
  unfold parse.Input.level_mask at h
  unwind h using [level_mask_loop_install_core']
  all_goals (cases Result.ok_injective h; clear_steps; simp_all only [InputInstallCoreEq, InputOuterEq, and_true])

theorem params_within_fast_loop0_loop0_install_core :
    ∀ (i : parse.Input) (root : U32) (decl_mask : U64) (mask_id : U8) (nodes_len : Usize)
      (root_id : U8) (out : parse.Input × Bool × Bool),
      parse.Input.params_within_fast_loop0_loop0 i root decl_mask mask_id nodes_len root_id = Result.ok out →
      InputInstallCoreEq out.1 i := by
  partial_induct parse.Input.params_within_fast_loop0_loop0
  intro loop ih i root decl_mask mask_id nodes_len root_id out h
  unwind h using [level_mask_install_core]
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputInstallCoreEq, InputOuterEq, and_true])
    | (have h1 := ih _ _ _ _ _ _ _ h; clear_steps; simp_all only [InputInstallCoreEq, InputOuterEq, and_true])

theorem params_within_fast_loop0_loop0_install_core' {i : parse.Input} {root : U32}
    {decl_mask : U64} {mask_id : U8} {nodes_len : Usize} {root_id : U8}
    {out : parse.Input × Bool × Bool}
    (h : parse.Input.params_within_fast_loop0_loop0 i root decl_mask mask_id nodes_len root_id = Result.ok out) :
    InputInstallCoreEq out.1 i :=
  params_within_fast_loop0_loop0_install_core i root decl_mask mask_id nodes_len root_id out h

theorem params_within_fast_loop0_loop1_install_core :
    ∀ (iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter (U32 × U8))) (i i' : parse.Input),
      parse.Input.params_within_fast_loop0_loop1 iter i = Result.ok i' →
      InputInstallCoreEq i' i := by
  partial_induct parse.Input.params_within_fast_loop0_loop1
  intro loop ih iter i i' h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact InputInstallCoreEq.refl _)
    | (have h1 := ih _ _ _ h; exact h1)

theorem params_within_fast_loop0_loop1_install_core'
    {iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter (U32 × U8))} {i i' : parse.Input}
    (h : parse.Input.params_within_fast_loop0_loop1 iter i = Result.ok i') :
    InputInstallCoreEq i' i :=
  params_within_fast_loop0_loop1_install_core iter i i' h

theorem params_within_fast_loop0_install_core (params : Slice U32) (root : U32) :
    ∀ (iter : core.slice.iter.Iter U32) (self : parse.Input) (decl_mask : U64) (out : Bool × parse.Input),
      parse.Input.params_within_fast_loop0 params iter self root decl_mask = Result.ok out →
      InputInstallCoreEq out.2 self := by
  partial_induct parse.Input.params_within_fast_loop0
  intro loop ih iter self decl_mask out h
  unwind h using [level_param_bit_install_core, level_mask_install_core,
    params_within_fast_loop0_loop0_install_core', params_within_fast_loop0_loop1_install_core']
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputInstallCoreEq, InputOuterEq, and_true])
    | (have h1 := ih _ _ _ _ h; clear_steps; simp_all only [InputInstallCoreEq, InputOuterEq, and_true])

theorem params_within_fast_install_core {self self' : parse.Input} {root : U32}
    {params : Slice U32} {b : Bool}
    (h : parse.Input.params_within_fast self root params = Result.ok (b, self')) :
    InputInstallCoreEq self' self := by
  unfold parse.Input.params_within_fast at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact params_within_fast_loop0_install_core params root _ self 0#u64 (b, self') h

theorem check_universe_scope_install_core {self self' : parse.Input}
    {root : U32} {params : Slice U32} {nm : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_universe_scope self root params nm = Result.ok (r, self')) :
    InputInstallCoreEq self' self := by
  unfold parse.Input.check_universe_scope at h
  unwind h using [params_within_fast_install_core, check_uninterpreted_expr_install_core]
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputInstallCoreEq, InputOuterEq, and_true])

theorem fingerprint_of_install_core {self self' : parse.Input} {e : U32}
    {r : core.result.Result U128 (error_ast.Error error.Diagnostic)}
    (h : declaration.identical.fingerprint_of self e = Result.ok (r, self')) :
    InputInstallCoreEq self' self := by
  unfold declaration.identical.fingerprint_of at h
  unwind h
  all_goals (cases Result.ok_injective h; exact InputInstallCoreEq.refl _)

theorem mutual_definitions_loop0_loop0_outer_eq
    (names : alloc.vec.Vec U32) (scope : alloc.vec.Vec (U32 × Usize)) :
    ∀ (iter : alloc.vec.into_iter.IntoIter (env.Decl × U32)) (self : parse.Input)
      (res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.mutual_definitions_loop0_loop0 iter self names scope = Result.ok res →
      InputOuterEq (litOut res) self := by
  partial_induct parse.Input.mutual_definitions_loop0_loop0
  intro loop ih iter self res h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact InputOuterEq.refl _)
    | exact (ih _ _ _ h).trans (InputOuterEq.refl _)

theorem mutual_definitions_loop0_loop0_outer_eq'
    {iter : alloc.vec.into_iter.IntoIter (env.Decl × U32)} {self : parse.Input}
    {names : alloc.vec.Vec U32} {scope : alloc.vec.Vec (U32 × Usize)}
    {res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)}
    (h : parse.Input.mutual_definitions_loop0_loop0 iter self names scope = Result.ok res) :
    InputOuterEq (litOut res) self :=
  mutual_definitions_loop0_loop0_outer_eq names scope iter self res h

abbrev mdOut (res : _root_.Sum (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input) parse.Input) : parse.Input :=
  match res with | .inl p => p.2 | .inr s => s

theorem mutual_definitions_loop0_outer_eq (decls : alloc.vec.Vec (env.Decl × U32))
    (names : alloc.vec.Vec U32) (scope : alloc.vec.Vec (U32 × Usize)) :
    ∀ (self : parse.Input) (iter : core.slice.iter.Iter (env.Decl × U32))
      (res : _root_.Sum (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input) parse.Input),
      parse.Input.mutual_definitions_loop0 self decls names scope iter = Result.ok res →
      InputOuterEq (mdOut res) self := by
  partial_induct parse.Input.mutual_definitions_loop0
  intro loop ih self iter res h
  unwind h using [check_uninterpreted_expr_install_core, mutual_definitions_loop0_loop0_outer_eq']
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only [mdOut, litOut, InputInstallCoreEq, InputOuterEq, and_self])
    | (have h1 := ih _ _ _ h; clear_steps; simp_all only [mdOut, InputInstallCoreEq, InputOuterEq, and_self])

theorem mutual_definition_block_outer_eq {inp inp' : parse.Input}
    {defs : alloc.vec.Vec declaration.MutualDefinition} {safety : declaration.Safety}
    (h : declaration.Input.mutual_definition_block inp defs safety = Result.ok (.Ok (), inp')) :
    InputOuterEq inp' inp := by
  have hMD : ∀ {s s' : parse.Input} {ds : alloc.vec.Vec (env.Decl × U32)},
      parse.Input.mutual_definitions s ds = Result.ok (.Ok (), s') → InputOuterEq s' s := by
    intro s s' ds hm
    unfold parse.Input.mutual_definitions at hm
    obtain ⟨_, _, hm⟩ := bind_eq_ok hm
    obtain ⟨_, _, hm⟩ := bind_eq_ok hm
    obtain ⟨names, _, hm⟩ := bind_eq_ok hm
    obtain ⟨b, _, hm⟩ := bind_eq_ok hm
    cases b with
    | true =>
      simp only [↓reduceIte] at hm
      obtain ⟨_, _, hm⟩ := bind_eq_ok hm
      cases (Prod.mk.inj (Result.ok_injective hm)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hm
      obtain ⟨_, _, hm⟩ := bind_eq_ok hm
      obtain ⟨_, _, hm⟩ := bind_eq_ok hm
      obtain ⟨scope, _, hm⟩ := bind_eq_ok hm
      obtain ⟨iter, _, hm⟩ := bind_eq_ok hm
      obtain ⟨s3, hs3, hm⟩ := bind_eq_ok hm
      have h0 := mutual_definitions_loop0_outer_eq ds names scope s iter s3 hs3
      cases s3 with
      | inl p =>
        cases Result.ok_injective hm
        exact h0
      | inr s1 =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hm)
        exact h0
  have hLoop : ∀ (iter : alloc.vec.into_iter.IntoIter declaration.MutualDefinition)
      (s : parse.Input) (sf : declaration.Safety) (u p : Bool) (ds : alloc.vec.Vec (env.Decl × U32))
      (res : _root_.Sum (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)
        (core.result.Result Unit (error_ast.Error error.Diagnostic))),
      declaration.Input.mutual_definition_block_loop iter s sf u p ds = Result.ok res →
      ∀ s', res = .inl (.Ok (), s') → InputOuterEq s' s := by
    partial_induct declaration.Input.mutual_definition_block_loop
    intro loop ih iter s sf u p ds res hl s' hres
    obtain ⟨⟨o, iter1⟩, _, hl⟩ := bind_eq_ok hl
    cases o with
    | none =>
      obtain ⟨⟨r1, self1⟩, hmd, hl⟩ := bind_eq_ok hl
      cases Result.ok_injective hl
      cases hres
      exact hMD hmd
    | some df =>
      obtain ⟨r, _, hl⟩ := bind_eq_ok hl
      obtain ⟨sm, hsm, hl⟩ := bind_eq_ok hl
      cases sm with
      | inl _ => cases Result.ok_injective hl; cases hres
      | inr t =>
        rcases t with ⟨i, s1, b, b1, v, ii⟩
        have hi : i = s := by
          cases r with
          | Err _ => cases Result.ok_injective hsm
          | Ok _ =>
            obtain ⟨r1, _, hsm⟩ := bind_eq_ok hsm
            cases r1 with
            | Err _ => cases Result.ok_injective hsm
            | Ok _ =>
              obtain ⟨_, _, hsm⟩ := bind_eq_ok hsm
              exact (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hsm))).1.symm
        subst i
        exact ih ii s s1 b b1 v res hl s' hres
  unfold declaration.Input.mutual_definition_block at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
    cases s0 with
    | inr p =>
      have hp := (Prod.mk.inj (Result.ok_injective h)).1
      cases safety with
      | Safe =>
        obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
        cases Sum.inr.inj (Result.ok_injective hs0); cases hp
      | Unsafe | Partial => cases Result.ok_injective hs0
    | inl tup =>
      rcases tup with ⟨sf, u, pa⟩
      obtain ⟨it, _, h⟩ := bind_eq_ok h
      obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
      cases s2 with
      | inl p =>
        cases Result.ok_injective h
        exact hLoop it inp sf u pa _ _ hs2 inp' rfl
      | inr r =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact InputOuterEq.refl _

theorem reserved_shape_axiom_name {a1 : Str} {arity : Usize}
    (h : builtins.reserved_shape a1 = Result.ok (some (arity, .Axiom))) :
    a1 = toStr "propext" ∨ a1 = toStr "Classical.choice" ∨
    a1 = toStr "Quot.sound" ∨ a1 = toStr "Lean.trustCompiler" := by
  have hEq : ∀ t, Str.Insts.CoreCmpPartialEqStr.eq a1 t = Result.ok true → a1 = t := fun t ht => by
    have h0 : Str.Insts.CoreCmpEq.partialEqInst.eq a1 t = Result.ok (decide (a1 = t)) := lawfulEq_str a1 t
    change Str.Insts.CoreCmpEq.partialEqInst.eq a1 t = Result.ok true at ht
    rw [h0] at ht
    exact of_decide_eq_true (Result.ok_injective ht)
  unfold builtins.reserved_shape at h
  iterate 15 (
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    cases b
    swap
    · simp only [↓reduceIte] at h
      cases (Prod.mk.inj (Option.some.inj (Result.ok_injective h))).2
    simp only [Bool.false_eq_true, ↓reduceIte] at h)
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | true => exact .inl (hEq _ hb)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b with
    | true => exact .inr (.inl (hEq _ hb))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      cases b with
      | true => exact .inr (.inr (.inl (hEq _ hb)))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨b, hb, h⟩ := bind_eq_ok h
        cases b with
        | true => exact .inr (.inr (.inr (hEq _ hb)))
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases Result.ok_injective h

/-- On any `Definition`, `Opaque`, or non-reserved `Axiom` declaration (i.e., whenever
`builtins.reserved_shape` does not return `Shape.Axiom`, or `d.kind` is `Definition`/`Opaque`),
`builtins.validate` leaves the term store `t` identically unchanged (`t' = t`). -/
theorem builtins_validate_nonreserved_eq {t t' : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {d : env.Decl}
    (hKindOrName : (∃ v h, d.kind = .Definition v h) ∨ d.kind = .Opaque ∨
      (d.kind = .Axiom ∧ ∀ s, arenaCell ev.names d.name.val = some s →
        s ≠ toStr "propext" ∧ s ≠ toStr "Classical.choice" ∧
        s ≠ toStr "Quot.sound" ∧ s ≠ toStr "Lean.trustCompiler"))
    (hNWF : InMemoryArenaWF ev.names)
    (h : builtins.validate t ev ctx d = Result.ok (.Ok (), t')) :
    t' = t := by
  unfold builtins.validate at h
  simp only [env.Environment.impl.names, lift, bind_ok] at h
  obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
  simp only [alloc.sync.Arc.as_ref] at h
  obtain ⟨q1, hq1, h⟩ := bind_eq_ok h
  obtain ⟨sh, hsh, h⟩ := bind_eq_ok h
  obtain ⟨s0, hs0, hM⟩ := bind_eq_ok h
  have hCell : arenaCell ev.names d.name.val = some a1 := by
    have := arena_index_cell hNWF ha1
    simpa [cast_usize_val] using this
  cases s0 with
  | inr p =>
    dsimp only at hM
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hM)
    cases q1 with
    | true => simp only [↓reduceIte] at hs0; cases Result.ok_injective hs0
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs0
      cases sh with
      | none =>
        simp only [Aeneas.Std.uncurry_apply_pair, bind_ok, ↓reduceIte] at hs0
        exact (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs0))).2.symm
      | some _ =>
        simp only [Aeneas.Std.uncurry_apply_pair, bind_ok, Bool.false_eq_true, ↓reduceIte] at hs0
        cases Result.ok_injective hs0
  | inl sh1 =>
    dsimp only at hM
    have hsh1Eq : sh1 = sh := by
      cases q1 with
      | true =>
        simp only [↓reduceIte] at hs0
        exact (Sum.inl.inj (Result.ok_injective hs0)).symm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs0
        cases sh with
        | none =>
          simp only [Aeneas.Std.uncurry_apply_pair, bind_ok, ↓reduceIte] at hs0
          cases Result.ok_injective hs0
        | some _ =>
          simp only [Aeneas.Std.uncurry_apply_pair, bind_ok, Bool.false_eq_true, ↓reduceIte] at hs0
          exact (Sum.inl.inj (Result.ok_injective hs0)).symm
    subst hsh1Eq
    cases hu : d.unsafe_ with
    | true =>
      rw [hu] at hM; simp only [↓reduceIte] at hM
      obtain ⟨_, _, hM⟩ := bind_eq_ok hM
      obtain ⟨_, _, hM⟩ := bind_eq_ok hM
      obtain ⟨_, _, hM⟩ := bind_eq_ok hM
      obtain ⟨_, _, hM⟩ := bind_eq_ok hM
      obtain ⟨_, _, hM⟩ := bind_eq_ok hM
      cases (Prod.mk.inj (Result.ok_injective hM)).1
    | false =>
      rw [hu] at hM; simp only [Bool.false_eq_true, ↓reduceIte] at hM
      cases hp : d.«partial» with
      | true =>
        rw [hp] at hM; simp only [↓reduceIte] at hM
        obtain ⟨_, _, hM⟩ := bind_eq_ok hM
        obtain ⟨_, _, hM⟩ := bind_eq_ok hM
        obtain ⟨_, _, hM⟩ := bind_eq_ok hM
        obtain ⟨_, _, hM⟩ := bind_eq_ok hM
        obtain ⟨_, _, hM⟩ := bind_eq_ok hM
        cases (Prod.mk.inj (Result.ok_injective hM)).1
      | false =>
        rw [hp] at hM; simp only [Bool.false_eq_true, ↓reduceIte] at hM
        cases sh1 with
        | none =>
          dsimp only at hM
          obtain ⟨b, hb, hM⟩ := bind_eq_ok hM
          cases b with
          | true =>
            simp only [↓reduceIte] at hM
            exact (Prod.mk.inj (Result.ok_injective hM)).2.symm
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hM
            obtain ⟨_, _, hM⟩ := bind_eq_ok hM
            cases (Prod.mk.inj (Result.ok_injective hM)).1
        | some p =>
          rcases p with ⟨arity, shape2⟩
          have hM' : (if (alloc.vec.Vec.len d.params != arity) = true then _ else _) =
              Result.ok (core.result.Result.Ok (), t') := hM
          split at hM'
          · obtain ⟨_, _, hM'⟩ := bind_eq_ok hM'
            obtain ⟨_, _, hM'⟩ := bind_eq_ok hM'
            obtain ⟨_, _, hM'⟩ := bind_eq_ok hM'
            obtain ⟨_, _, hM'⟩ := bind_eq_ok hM'
            obtain ⟨_, _, hM'⟩ := bind_eq_ok hM'
            cases (Prod.mk.inj (Result.ok_injective hM')).1
          · obtain ⟨s1, hs1, hM'⟩ := bind_eq_ok hM'
            cases s1 with
            | inr p1 =>
              dsimp only at hM'
              have hErr : ∃ e, p1.1 = .Err e := by
                cases shape2 with
                | Inductive _ _ _ =>
                  dsimp only at hs1
                  rcases hKindOrName with ⟨_, _, hk⟩ | hk | ⟨hk, _⟩ <;>
                  · rw [hk] at hs1; dsimp only at hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    cases Sum.inr.inj (Result.ok_injective hs1); exact ⟨_, rfl⟩
                | Constructor _ _ _ =>
                  dsimp only at hs1
                  rcases hKindOrName with ⟨_, _, hk⟩ | hk | ⟨hk, _⟩ <;>
                  · rw [hk] at hs1; dsimp only at hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    cases Sum.inr.inj (Result.ok_injective hs1); exact ⟨_, rfl⟩
                | Axiom =>
                  dsimp only at hs1
                  rcases hKindOrName with ⟨_, _, hk⟩ | hk | ⟨hk, _⟩
                  · rw [hk] at hs1; dsimp only at hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    cases Sum.inr.inj (Result.ok_injective hs1); exact ⟨_, rfl⟩
                  · rw [hk] at hs1; dsimp only at hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    cases Sum.inr.inj (Result.ok_injective hs1); exact ⟨_, rfl⟩
                  · rw [hk] at hs1; dsimp only at hs1; cases Result.ok_injective hs1
              obtain ⟨_, hpe⟩ := hErr
              have hp1 := (Prod.mk.inj (Result.ok_injective hM')).1
              rw [hpe] at hp1; cases hp1
            | inl _ =>
              exfalso
              cases shape2 with
              | Inductive _ _ _ =>
                dsimp only at hs1
                rcases hKindOrName with ⟨_, _, hk⟩ | hk | ⟨hk, _⟩ <;>
                · rw [hk] at hs1; dsimp only at hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  cases Result.ok_injective hs1
              | Constructor _ _ _ =>
                dsimp only at hs1
                rcases hKindOrName with ⟨_, _, hk⟩ | hk | ⟨hk, _⟩ <;>
                · rw [hk] at hs1; dsimp only at hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  cases Result.ok_injective hs1
              | Axiom =>
                dsimp only at hs1
                rcases hKindOrName with ⟨_, _, hk⟩ | hk | ⟨_, hnotRes⟩
                · rw [hk] at hs1; dsimp only at hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  cases Result.ok_injective hs1
                · rw [hk] at hs1; dsimp only at hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  cases Result.ok_injective hs1
                · obtain ⟨hn1, hn2, hn3, hn4⟩ := hnotRes _ hCell
                  rcases reserved_shape_axiom_name hsh with rfl | rfl | rfl | rfl
                  · exact (hn1 rfl).elim
                  · exact (hn2 rfl).elim
                  · exact (hn3 rfl).elim
                  · exact (hn4 rfl).elim

#print axioms InputOuterEq.refl
#print axioms InputOuterEq.trans
#print axioms InputInstallCoreEq.refl
#print axioms InputInstallCoreEq.trans
#print axioms string_literal_support_install_core
#print axioms mark_dependency_install_core
#print axioms check_dependencies_loop_install_core
#print axioms check_dependencies_for_loop_install_core
#print axioms check_dependencies_loop_install_core'
#print axioms check_dependencies_for_loop_install_core'
#print axioms check_dependencies_install_core
#print axioms check_dependencies_for_install_core
#print axioms check_uninterpreted_expr_loop0_loop0_eq
#print axioms check_uninterpreted_expr_loop0_loop0_eq'
#print axioms check_uninterpreted_expr_loop0_install_core
#print axioms check_uninterpreted_expr_install_core
#print axioms level_param_bit_install_core
#print axioms level_mask_loop_install_core
#print axioms level_mask_loop_install_core'
#print axioms level_mask_install_core
#print axioms params_within_fast_loop0_loop0_install_core
#print axioms params_within_fast_loop0_loop0_install_core'
#print axioms params_within_fast_loop0_loop1_install_core
#print axioms params_within_fast_loop0_loop1_install_core'
#print axioms params_within_fast_loop0_install_core
#print axioms params_within_fast_install_core
#print axioms check_universe_scope_install_core
#print axioms fingerprint_of_install_core
#print axioms mutual_definitions_loop0_loop0_outer_eq
#print axioms mutual_definitions_loop0_loop0_outer_eq'
#print axioms mutual_definitions_loop0_outer_eq
#print axioms mutual_definition_block_outer_eq
#print axioms reserved_shape_axiom_name
#print axioms builtins_validate_nonreserved_eq

end Layered.Check
