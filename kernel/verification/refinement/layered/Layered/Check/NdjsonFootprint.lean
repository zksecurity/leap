import Layered.Check.NdjsonDeps
import Layered.Check.Unwind

/-!
# The Install-Time Footprint (`parse.rs:1188-1290`)

`install` checks a safe declaration's type, and its value when it has one, with `check_dependencies`
(or `check_dependencies_for` when recording jobs) before it adds the row. On success, every constant
named at or below the type or the value is declared in the input `install` started from.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- The parts of the input the dependency tables are read against. -/
def DepTablesEq (a b : parse.Input) : Prop :=
  a.t = b.t ∧ a.env = b.env ∧ a.views = b.views ∧ a.recording_deps = b.recording_deps ∧
    a.dep_graph.owner = b.dep_graph.owner ∧ a.dependencies = b.dependencies

theorem DepTablesEq.refl (a : parse.Input) : DepTablesEq a a := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem DepTablesEq.trans {a b c : parse.Input} (h1 : DepTablesEq a b) (h2 : DepTablesEq b c) :
    DepTablesEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
    h1.2.2.2.2.1.trans h2.2.2.2.2.1, h1.2.2.2.2.2.trans h2.2.2.2.2.2⟩

theorem DepClosed.tables {a b : parse.Input} (hab : DepTablesEq a b) (h : DepClosed b) : DepClosed a := by
  obtain ⟨ht, he, hv, hr, ho, hd⟩ := hab
  unfold DepClosed at h ⊢
  rw [ht, hr, ho, hd]
  revert h
  cases b.recording_deps
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact fun h => h.congr (fun n => declared_congr hv he)
  · simp only [↓reduceIte]
    exact fun h => ⟨⟨fun u x hm hx => ⟨fun n hn => (declared_congr hv he).mpr ((h.1.1 u x hm hx).1 n hn),
      (h.1.1 u x hm hx).2⟩, h.1.2⟩, h.2⟩

theorem level_param_bit_tables {self self' : parse.Input} {nm : U32} {o : Option U64}
    (h : parse.Input.level_param_bit self nm = ok (o, self')) : DepTablesEq self' self := by
  unfold parse.Input.level_param_bit at h
  unwind h
  all_goals (cases Result.ok_injective h; exact DepTablesEq.refl _)

theorem level_mask_loop_tables :
    ∀ (iter : core.ops.range.Range Usize) (i i' : parse.Input),
      parse.Input.level_mask_loop iter i = ok i' → DepTablesEq i' i := by
  partial_induct parse.Input.level_mask_loop
  intro loop ih iter i i' h
  unwind h using [level_param_bit_tables]
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only [DepTablesEq, and_true])
    | (have h1 := ih _ _ _ h; clear_steps; simp_all only [DepTablesEq, and_true])

theorem level_mask_loop_tables' {iter : core.ops.range.Range Usize} {i i' : parse.Input}
    (h : parse.Input.level_mask_loop iter i = ok i') : DepTablesEq i' i :=
  level_mask_loop_tables iter i i' h

theorem level_mask_tables {self self' : parse.Input} {l : U32} {m : U64}
    (h : parse.Input.level_mask self l = ok (m, self')) : DepTablesEq self' self := by
  unfold parse.Input.level_mask at h
  unwind h using [level_mask_loop_tables']
  all_goals (cases Result.ok_injective h; clear_steps; simp_all only [DepTablesEq, and_true])

theorem params_within_fast_loop0_loop0_tables :
    ∀ (i : parse.Input) (root : U32) (decl_mask : U64) (mask_id : U8) (nodes_len : Usize)
      (root_id : U8) (out : parse.Input × Bool × Bool),
      parse.Input.params_within_fast_loop0_loop0 i root decl_mask mask_id nodes_len root_id = ok out →
      DepTablesEq out.1 i := by
  partial_induct parse.Input.params_within_fast_loop0_loop0
  intro loop ih i root decl_mask mask_id nodes_len root_id out h
  unwind h using [level_mask_tables]
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only [DepTablesEq, and_true])
    | (have h1 := ih _ _ _ _ _ _ _ h; clear_steps; simp_all only [DepTablesEq, and_true])

theorem params_within_fast_loop0_loop0_tables' {i : parse.Input} {root : U32}
    {decl_mask : U64} {mask_id : U8} {nodes_len : Usize} {root_id : U8}
    {out : parse.Input × Bool × Bool}
    (h : parse.Input.params_within_fast_loop0_loop0 i root decl_mask mask_id nodes_len root_id = ok out) :
    DepTablesEq out.1 i :=
  params_within_fast_loop0_loop0_tables i root decl_mask mask_id nodes_len root_id out h

theorem params_within_fast_loop0_loop1_tables :
    ∀ (iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter (U32 × U8))) (i i' : parse.Input),
      parse.Input.params_within_fast_loop0_loop1 iter i = ok i' → DepTablesEq i' i := by
  partial_induct parse.Input.params_within_fast_loop0_loop1
  intro loop ih iter i i' h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact DepTablesEq.refl _)
    | (have h1 := ih _ _ _ h; clear_steps; simp_all only [DepTablesEq, and_true])

theorem params_within_fast_loop0_loop1_tables'
    {iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter (U32 × U8))} {i i' : parse.Input}
    (h : parse.Input.params_within_fast_loop0_loop1 iter i = ok i') : DepTablesEq i' i :=
  params_within_fast_loop0_loop1_tables iter i i' h

theorem params_within_fast_loop0_tables (params : Slice U32) (root : U32) :
    ∀ (iter : core.slice.iter.Iter U32) (self : parse.Input) (decl_mask : U64) (out : Bool × parse.Input),
      parse.Input.params_within_fast_loop0 params iter self root decl_mask = ok out →
      DepTablesEq out.2 self := by
  partial_induct parse.Input.params_within_fast_loop0
  intro loop ih iter self decl_mask out h
  unwind h using [level_param_bit_tables, level_mask_tables,
    params_within_fast_loop0_loop0_tables', params_within_fast_loop0_loop1_tables']
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only [DepTablesEq, and_true])
    | (have h1 := ih _ _ _ _ h; clear_steps; simp_all only [DepTablesEq, and_true])

theorem params_within_fast_tables {self self' : parse.Input} {root : U32} {params : Slice U32} {b : Bool}
    (h : parse.Input.params_within_fast self root params = ok (b, self')) : DepTablesEq self' self := by
  unfold parse.Input.params_within_fast at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact params_within_fast_loop0_tables params root _ self 0#u64 (b, self') h

/-- `check_universe_scope` (`parse.rs:1525-1548`) succeeds without touching the dependency tables. -/
theorem universe_scope_tables {self self' : parse.Input} {root : U32} {params : Slice U32} {nm : U32}
    (h : parse.Input.check_universe_scope self root params nm = ok (.Ok (), self')) :
    DepTablesEq self' self := by
  unfold parse.Input.check_universe_scope at h
  unwind h using [params_within_fast_tables]
  all_goals first
    | (simp at h; done)
    | (cases (Prod.mk.inj (Result.ok_injective h)).1; done)
    | (cases Result.ok_injective h; clear_steps; simp_all only [DepTablesEq, and_true])

/-- `check_dependencies_for` with a job owner keeps the dependency table in use closed. -/
theorem dep_for_closed {self self' : parse.Input} {root owner_id : U32}
    (h : parse.Input.check_dependencies_for self root owner_id = ok (.Ok (), self'))
    (hid : owner_id ≠ core.num.U32.MAX) (hwf : InMemoryArenaWF self.t.scope.nodes) (hdc : DepClosed self)
    (hrec : self.recording_deps = true) :
    self'.t = self.t ∧ self'.env = self.env ∧ self'.views = self.views ∧
      self'.recording_deps = self.recording_deps ∧ DepClosed self' ∧
      ∀ n, ConstReach (arenaCell self.t.scope.nodes) root n → Declared self n := by
  unfold DepClosed at hdc
  simp only [hrec, ↓reduceIte] at hdc
  obtain ⟨h1, h2, h3, h0, h4, h5, -⟩ := dep_for_ok hid hwf hdc.1 h
  refine ⟨h1, h2, h3, h0, ?_, h5⟩
  unfold DepClosed
  simp only [h0, hrec, h1, ↓reduceIte]
  exact ⟨h4, by rw [check_dependencies_for_deps h]; exact hdc.2⟩

/-- `install` (`parse.rs:1188-1290`) of a safe declaration: every constant named at or below its type,
and at or below its value, is declared in the input it started from. -/
theorem install_footprint {inp inp' : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    (hsafe : d.unsafe_ = false) (hpart : d.«partial» = false)
    (hwf : InMemoryArenaWF inp.t.scope.nodes) (hdc : DepClosed inp)
    (hjobs : inp.jobs.val.length < 2 ^ 32 - 1)
    (h : parse.Input.install inp d value thm fp = ok (.Ok (), inp')) :
    (∀ n, ConstReach (arenaCell inp.t.scope.nodes) d.ty n → Declared inp n) ∧
      ∀ v, value = some v → ∀ n, ConstReach (arenaCell inp.t.scope.nodes) v n → Declared inp n := by
  unfold parse.Input.install at h
  obtain ⟨r0, _, h⟩ := bind_eq_ok h
  cases r0
  case Err => cases (Prod.mk.inj (Result.ok_injective h)).1
  obtain ⟨b0, _, h⟩ := bind_eq_ok h
  cases b0
  case true =>
    simp only [↓reduceIte] at h
    iterate 8 obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b1, _, h⟩ := bind_eq_ok h
  cases b1
  case true =>
    simp only [↓reduceIte] at h
    iterate 8 obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨r1, _, h⟩ := bind_eq_ok h
  cases r1
  case Err => cases (Prod.mk.inj (Result.ok_injective h)).1
  obtain ⟨sVal, hsVal, h⟩ := bind_eq_ok h
  cases sVal
  case inr p =>
    have hp1 := (Prod.mk.inj (Result.ok_injective h)).1
    have hErr : ∃ e, p.1 = .Err e := by
      cases value with
      | none => cases Result.ok_injective hsVal
      | some v =>
        obtain ⟨r2, _, hsVal⟩ := bind_eq_ok hsVal
        cases r2 with
        | Ok _ => cases Result.ok_injective hsVal
        | Err e => cases Sum.inr.inj (Result.ok_injective hsVal); exact ⟨e, rfl⟩
    obtain ⟨_, he⟩ := hErr
    rw [he] at hp1
    cases hp1
  rename_i value1
  have hv1 : value1 = value := by
    cases value with
    | none => exact (Sum.inl.inj (Result.ok_injective hsVal)).symm
    | some v =>
      obtain ⟨r2, _, hsVal⟩ := bind_eq_ok hsVal
      cases r2 with
      | Ok _ => exact (Sum.inl.inj (Result.ok_injective hsVal)).symm
      | Err _ => cases Result.ok_injective hsVal
  obtain ⟨unint, hun, h⟩ := bind_eq_ok h
  have hun' : unint = false := by
    rw [hsafe, hpart] at hun
    simp only [Bool.false_eq_true, ↓reduceIte] at hun
    exact (Result.ok_injective hun).symm
  subst hun'
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  simp only [Bool.false_eq_true, ↓reduceIte] at hs1
  cases s1
  case inr p =>
    exfalso
    have hp1 := (Prod.mk.inj (Result.ok_injective h)).1
    unwind hs1
    all_goals first
      | (simp at hs1; done)
      | (cases Result.ok_injective hs1; done)
      | (have h0 := Sum.inr.inj (Result.ok_injective hs1); rw [← h0] at hp1; cases hp1)
  rename_i tup
  obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
  have hs2e : s2 = .inl tup := by cases s2 <;> exact Result.ok_injective hs1
  subst hs2e
  clear h hs1
  split at hs2
  · rename_i hrec
    obtain ⟨job_idx, hj, hs2⟩ := bind_eq_ok hs2
    obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨sv, iv, ov⟩, -, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨r2, self1⟩, hd1, hs2⟩ := bind_eq_ok hs2
    cases r2
    case Err => cases Result.ok_injective hs2
    have hji : job_idx ≠ core.num.U32.MAX := by
      simp only [lift] at hj
      cases Result.ok_injective hj
      intro he
      have hl : (alloc.vec.Vec.len inp.jobs).val = inp.jobs.val.length := by simp [alloc.vec.Vec.len]
      have h1 : (UScalar.cast .U32 (alloc.vec.Vec.len inp.jobs)).val = inp.jobs.val.length := by
        rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, hl]
        exact Nat.mod_eq_of_lt (by omega)
      rw [he] at h1
      have h2 : (core.num.U32.MAX).val = 2 ^ 32 - 1 := rfl
      omega
    have hX : DepTablesEq ({ inp with dep_graph := { inp.dep_graph with stamp := sv, in_deg := iv, out_deg := ov } } : parse.Input) inp :=
      DepTablesEq.refl _
    obtain ⟨t1, e1, w1, rd1, dc1, fp1⟩ := dep_for_closed hd1 hji hwf (hdc.tables hX) hrec
    refine ⟨fun n hr => (declared_congr rfl rfl).mp (fp1 n hr), fun v hv n hr => ?_⟩
    rw [← hv1] at hv
    subst hv
    obtain ⟨⟨r3, self2⟩, hu1, hs2⟩ := bind_eq_ok hs2
    cases r3
    case Err => cases Result.ok_injective hs2
    have ht2 := universe_scope_tables hu1
    obtain ⟨s4, hs4, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨r4, self3⟩, hd2, hs4⟩ := bind_eq_ok hs4
    cases r4
    case Err =>
      cases Result.ok_injective hs4
      cases Result.ok_injective hs2
    have hT2 : self2.t = inp.t := ht2.1.trans t1
    obtain ⟨-, -, -, -, -, fp2⟩ := dep_for_closed hd2 hji (by rw [hT2]; exact hwf) (dc1.tables ht2)
      (ht2.2.2.2.1.trans (rd1.trans hrec))
    rw [hT2] at fp2
    exact (declared_congr (ht2.2.2.1.trans w1) (ht2.2.1.trans e1)).mp (fp2 n hr)
  · rename_i hrec
    obtain ⟨⟨r2, self1⟩, hd1, hs2⟩ := bind_eq_ok hs2
    cases r2
    case Err => cases Result.ok_injective hs2
    obtain ⟨t1, e1, w1, rd1, dc1, fp1, -⟩ := dep_ok hwf hdc hd1
    refine ⟨fp1, fun v hv n hr => ?_⟩
    rw [← hv1] at hv
    subst hv
    obtain ⟨⟨r3, self2⟩, hu1, hs2⟩ := bind_eq_ok hs2
    cases r3
    case Err => cases Result.ok_injective hs2
    have ht2 := universe_scope_tables hu1
    obtain ⟨⟨r4, self3⟩, hd2, hs2⟩ := bind_eq_ok hs2
    cases r4
    case Err => cases Result.ok_injective hs2
    have hT2 : self2.t = inp.t := ht2.1.trans t1
    obtain ⟨-, -, -, -, -, fp2, -⟩ := dep_ok (by rw [hT2]; exact hwf) (dc1.tables ht2) hd2
    rw [hT2] at fp2
    exact (declared_congr (ht2.2.2.1.trans w1) (ht2.2.1.trans e1)).mp (fp2 n hr)

#print axioms install_footprint

end Layered.Check
