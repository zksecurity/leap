module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.JsonString
public import LeapRefinement.Reader.JsonObject
public import LeapRefinement.Reader.Records
public import LeapRefinement.Reader.JsonNumber
public import LeapRefinement.Reader.Document
public import LeapRefinement.Reader.SessionCore
public import LeapRefinement.Reader.CliqueBounds

/-!
# Declaration, Constant, Quotient, and Commit-Layer Preservation on `SessionCoreWF`

Proves normal-return preservation of `SessionCoreWF` directly against the extracted `Kernel.Funs`
bodies across declaration installation, all `parse.Input.constant` variants (including closed-clique
creation dispatch through the real `constant` entry point), `quotient.add`, and the outer
`commit_term` / `commit_inner` / `commit` / `general_line` write-log and rewind layer:

- **Ordinary declarations (`parse_input_install_session_wf`, `parse_input_declaration_session_wf`)**:
  `parse.Input.install` and `parse.Input.declaration` preserve `SessionCoreWF`, leave `self.clique`
  unchanged, and preserve `self.env.written = none → self'.env.written = none` across both
  uninterpreted (`unsafe` / `partial`) and safe dependency/universe-scope paths, fingerprinting,
  signature validation, `insert_decl` / `insert_decl_arc`, and `refresh_context`.
- **All `parse.Input.constant` branches and closed-clique creation dispatch**:
  - `parse_input_constant_session_wf`: preserves `SessionCoreWF` and
    `self.env.written = none → self'.env.written = none` across `Axiom`, `Definition` (single
    definition, open-clique step, and closed-clique creation), `Opaque`, and `Theorem`, including
    all error returns.
  - `parse_input_constant_closed_clique_creation_dispatch`: when `self.clique = none` and
    `parse.Input.constant self v .Definition = .ok (.Ok (), self')` produces an open clique
    `self'.clique = some cl`, recovers the real `json.Value.field v "all"`,
    `parse.Input.constant_names`, `parse.Input.base_decl`, `safety ≠ .Safe`, `1 < all.len`, and
    `parse.Input.clique_member` call on the same `self`, establishing `cl.all = all`,
    `cl.defs.len = 1 < cl.all.len`, `SessionCoreWF self'`, and immediate interruption-lookup
    safety via `session_core_wf_clique_lookup_safe`.
- **Quotient packages (`quotient_declare_session_wf`, `quotient_add_session_wf`)**:
  preserves `SessionCoreWF`, leaves `self.clique` unchanged, and preserves
  `self.env.written = none → self'.env.written = none` across `parse.views.Input.display` /
  `display_name`, `quotient.prerequisite`, `quotient.check_primitive`, `quotient.declare`, and
  `quotient.add`.
- **Record and commit write-log / rewind composition**:
  - `parse_input_commit_term_session_wf`: preserves `SessionCoreWF`, `self.clique`, and
    `self.env.written` across `parse.Input.commit_term`.
  - `parse_input_record_session_wf_of_inductive` and `parse_input_record_non_inductive_session_wf`:
    preserves `SessionCoreWF` across `parse.Input.record` (all non-inductive records
    unconditionally; arbitrary records given preservation of `inductive.add`).
  - `parse_input_commit_inner_session_wf_of_record`, `parse_input_commit_session_wf_of_record`,
    `parse_input_general_line_session_wf_of_record` (plus non-inductive corollaries): composes
    `commit_term`, `Terms.checkpoint`, `env.log_writes`, `record`, `env.take_writes`,
    `Terms.rewind_nodes`, `check_kept_handles`, `transaction_ready`, and `transaction_result`,
    preserving `SessionCoreWF` and `self.env.written = none → self'.env.written = none` across
    `commit_inner`, `commit`, and `general_line`.
- **Compact-on CLI creation and interruption witness**:
  - `parse_input_record_def_eq_constant` and `parse_input_constant_create_partial_clique`:
    concrete reduction of `parse.Input.record` and `parse.Input.constant` for a single-key `"def"`
    mutual-definition record with `safety = "partial"` and `1 < all.len` creating an open clique
    from `self.clique = none`.
  - `control_cli_unsized_compact_clique_creation_and_interruption`: starts from
    `parse.Input.new threads = .ok s0`, runs unsized CLI compact init
    (`enable_compact_name_intern s0.env 256#usize`) and nonempty compact name insertion
    (`"compact_name_sample"` at handle `1#u32`), creates an open 2-member clique (`[0#u32, 1#u32]`)
    through real `constant` and `record` (and establishes `commit` write-log/rewind postconditions),
    and witnesses safe interruption-diagnostic lookup of handle `1#u32`, zero publication, and
    concrete `.Err` rejection through `record`, `commit_inner`, and `commit` with compact interning
    active (`compact_name_intern = some _`).

### Scope Outside This Module
- `inductive.add` preservation is deferred to its own module so `record` / `commit` discharge it
  separately without coupling inductive internals into declaration and clique proofs.
- Transaction undo-stack rollback beyond `parse_rollback_clears_clique` (`checkpoint`,
  `commit_checkpoint`, `rollback` name-table restoration), `parse.views` module-view mutations,
  `flush`, snapshot-backed inputs (`flat = some _`), and the opaque read-loop helpers
  (`fast_lines_block`, `fast_line_other`, threaded `blocks`) remain outside this module.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint

/-! ## Section 1: Frame-Equality Predicate and Declaration / Install Helpers -/

/-- Exact equality of all fields observed by `SessionCoreWF`, plus `env.written = none`
preservation. -/
private def SessionCoreFrameEq (a b : Kernel.parse.Input) : Prop :=
  b.clique = a.clique ∧
  b.env.names = a.env.names ∧
  b.env.name_keys = a.env.name_keys ∧
  b.env.name_intern = a.env.name_intern ∧
  b.env.compact_name_intern = a.env.compact_name_intern ∧
  b.names = a.names ∧
  b.views.local = a.views.local ∧
  (a.env.written = none → b.env.written = none)

private theorem sessionCoreFrameEq_refl (a : Kernel.parse.Input) :
    SessionCoreFrameEq a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩

private theorem sessionCoreFrameEq_trans {a b c : Kernel.parse.Input}
    (h1 : SessionCoreFrameEq a b) (h2 : SessionCoreFrameEq b c) :
    SessionCoreFrameEq a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
   fun hw => h2.2.2.2.2.2.2.2 (h1.2.2.2.2.2.2.2 hw)⟩

private theorem ite_true_ok {γ : Type _} {t e : Result γ} {y : γ}
    (h : (if (true = true) then t else e) = .ok y) : t = .ok y := by simpa using h

private theorem ite_false_ok {γ : Type _} {t e : Result γ} {y : γ}
    (h : (if (false = true) then t else e) = .ok y) : e = .ok y := by simpa using h

private theorem sessionCoreWF_of_frameEq {a b : Kernel.parse.Input}
    (hwf : SessionCoreWF a) (hfe : SessionCoreFrameEq a b) :
    SessionCoreWF b ∧ b.clique = a.clique ∧ (a.env.written = none → b.env.written = none) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hwf
  obtain ⟨hcl, hna, hnk, hni, hcni, hns, hloc, hwr⟩ := hfe
  have hlen : sessionArenaLen b.env.names = sessionArenaLen a.env.names := by
    unfold sessionArenaLen; rw [hna]
  have hlenk : sessionArenaLen b.env.name_keys = sessionArenaLen a.env.name_keys := by
    unfold sessionArenaLen; rw [hnk]
  refine ⟨⟨hna ▸ h1, hnk ▸ h2, by rw [hlenk, hlen, h3], hlen.symm ▸ h4, ?_, ?_, ?_, ?_, ?_⟩,
    hcl, hwr⟩
  · unfold SessionCliqueBoundsInv at h5 ⊢
    rw [hcl]
    cases ha : a.clique with
    | none => trivial
    | some c =>
      rw [ha] at h5
      exact ⟨h5.1, fun n hn => hlen.symm ▸ h5.2 n hn⟩
  · rw [hlen, hns]; exact h6
  · rw [hlen, hloc]; exact h7
  · rw [hlen, hni]; exact h8
  · rw [hlen, hcni]; exact h9

/-- Lift environment-only `SessionCoreWF` component growth (`str_name` / `num_name` / `name`)
to `SessionCoreWF { self with env := e' }`. -/
private theorem sessionCoreWF_of_env_step {self : Kernel.parse.Input} {e' : Kernel.env.Environment}
    (hwf : SessionCoreWF self)
    (hle : sessionArenaLen self.env.names ≤ sessionArenaLen e'.names)
    (heqLen : sessionArenaLen e'.name_keys = sessionArenaLen e'.names)
    (hnames : SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e'.names)
    (hkeys : SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord e'.name_keys)
    (hni : SessionMapValuesBounded e'.name_intern (sessionArenaLen e'.names))
    (hcni : OptionCompactNameInternWF e'.compact_name_intern (sessionArenaLen e'.names)) :
    SessionCoreWF { self with env := e' } := by
  obtain ⟨_, _, _, hpos, hcl, him, hvis, _, _⟩ := hwf
  refine ⟨hnames, hkeys, heqLen, Nat.lt_of_lt_of_le hpos hle, ?_, ?_, ?_, hni, hcni⟩
  · unfold SessionCliqueBoundsInv at hcl ⊢
    cases hsc : self.clique with
    | none => trivial
    | some c =>
      rw [hsc] at hcl
      exact ⟨hcl.1, fun n hn => Nat.lt_of_lt_of_le (hcl.2 n hn) hle⟩
  · exact ⟨Nat.le_trans him.1 hle,
      fun x hx => Nat.lt_of_lt_of_le (him.2.1 x hx) hle,
      fun p hp => Nat.lt_of_lt_of_le (him.2.2 p hp) hle⟩
  · exact ⟨fun p hp => Nat.lt_of_lt_of_le (hvis.1 p hp) hle, hvis.2⟩

private theorem string_literal_support_frameEq {self self' : Kernel.parse.Input}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.string_literal_support self = .ok (r, self')) :
    SessionCoreFrameEq self self' := by
  unfold Kernel.parse.Input.string_literal_support at h
  cases hsp : self.string_package with
  | true =>
    rw [hsp, ite_eq_left rfl] at h
    have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
  | false =>
    rw [hsp, ite_eq_right Bool.false_ne_true] at h
    dsimp only [lift] at h; rw [Std.bind_ok] at h
    obtain ⟨r1, _, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
    | Ok _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨b, _, h⟩ := bind_eq_ok h
      cases b with
      | true => have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
      | false =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _

private theorem check_uninterpreted_expr_loop0_loop0_eq_sd
    {params : Slice Std.U32} {i : Kernel.parse.Input} {root : Std.U32}
    {rejects_unsafe : Bool} {m : Kernel.scope_backend.Meta}
    {seen : std.collections.hash.set.HashSet Std.U32 Kernel.rustc_hash.FxBuildHasher alloc.alloc.Global}
    {todo : alloc.vec.Vec Std.U32} {expr expr1 nm : Std.U32} {empty : Bool}
    {s : Kernel.scope_backend.Storage} {nm1 : Std.U32} {empty1 : Bool}
    {arity : Std.Usize}
    {levels : smallvec.SmallVec (Array Std.U32 4#usize) Std.U32}
    {s1 : Slice Std.U32} :
    ∀ iter res,
      Kernel.parse.Input.check_uninterpreted_expr_loop0_loop0 params iter i root rejects_unsafe m
        seen todo expr expr1 nm empty s nm1 empty1 arity levels s1 = .ok res →
      match res with
      | .inl i' => i' = i
      | .inr (_, i') => i' = i := by
  partial_induct Kernel.parse.Input.check_uninterpreted_expr_loop0_loop0
  intro _ ih iter res hloop
  dsimp only at hloop
  obtain ⟨⟨o, iter1⟩, _, hloop⟩ := bind_eq_ok hloop
  cases o with
  | none => have := Result.ok_injective hloop; subst this; rfl
  | some level =>
    obtain ⟨b, _, hloop⟩ := bind_eq_ok hloop
    cases b with
    | true => exact ih iter1 res hloop
    | false =>
      obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
      have := Result.ok_injective hloop; subst this; rfl

private theorem check_uninterpreted_expr_loop0_frameEq
    {params : Slice Std.U32} {scope : Slice (Std.U32 × Std.Usize)}
    {root : Std.U32} {rej : Bool} {m : Kernel.scope_backend.Meta} :
    ∀ ret self seen res,
      Kernel.parse.Input.check_uninterpreted_expr_loop0 params scope ret self root rej m seen =
        .ok res →
      SessionCoreFrameEq self (match res with | .inl s => s | .inr (_, s) => s) := by
  partial_induct Kernel.parse.Input.check_uninterpreted_expr_loop0
  intro _ ih ret self seen res hloop
  dsimp only at hloop
  obtain ⟨⟨o, ret1⟩, _, hloop⟩ := bind_eq_ok hloop
  cases o with
  | none =>
    have := Result.ok_injective hloop; subst this; exact sessionCoreFrameEq_refl _
  | some expr =>
    obtain ⟨⟨ins, seen1⟩, _, hloop⟩ := bind_eq_ok hloop
    cases ins with
    | false => exact ih ret1 self seen1 res hloop
    | true =>
      obtain ⟨s, _, hloop⟩ := bind_eq_ok hloop
      obtain ⟨nv, _, hloop⟩ := bind_eq_ok hloop
      obtain ⟨s1, hs1, hloop⟩ := bind_eq_ok hloop
      have hs1_pres :
          match s1 with
          | .inl _ => True
          | .inr (.inl (self1, _, _)) => SessionCoreFrameEq self self1
          | .inr (.inr (_, self1)) => SessionCoreFrameEq self self1 := by
        cases nv with
        | Bound _ => have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
        | Free _ => have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
        | «Sort» l =>
          obtain ⟨b, _, hs1⟩ := bind_eq_ok hs1
          cases b with
          | true =>
            have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
          | false =>
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
        | Const nm empty =>
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨o1, _, hs1⟩ := bind_eq_ok hs1
          by_cases hb1 : core.option.Option.is_none o1 = true
          · rw [ite_eq_left hb1] at hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
          · rw [ite_eq_right hb1] at hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨⟨_, _⟩, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨s2, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
            cases s3 with
            | inl p =>
              rcases p with ⟨r0, t0⟩
              have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
            | inr t =>
              have := Result.ok_injective hs1; subst this
              cases s2 with
              | inr _ => cases Result.ok_injective hs3
              | inl p2 =>
                rcases p2 with ⟨seen2, todo2, arity2⟩
                obtain ⟨levels, _, hs3⟩ := bind_eq_ok hs3
                obtain ⟨i2, _, hs3⟩ := bind_eq_ok hs3
                obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
                cases s4 with
                | inl _ => cases Result.ok_injective hs3
                | inr t1 =>
                  have ht1 := Sum.inr.inj (Result.ok_injective hs3); subst ht1
                  by_cases hne : (arity2 != i2) = true
                  · rw [ite_eq_left hne] at hs4
                    obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                    obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                    cases Result.ok_injective hs4
                  · rw [ite_eq_right hne] at hs4
                    obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                    obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                    obtain ⟨s6, hs6, hs4⟩ := bind_eq_ok hs4
                    have heq6 := check_uninterpreted_expr_loop0_loop0_eq_sd _ _ hs6
                    cases s6 with
                    | inr _ => cases Result.ok_injective hs4
                    | inl i3 =>
                      have h := Sum.inr.inj (Result.ok_injective hs4); cases h
                      dsimp only at heq6; subst heq6
                      exact sessionCoreFrameEq_refl _
        | App _ _ => have := Result.ok_injective hs1; subst this; trivial
        | Lam _ _ => have := Result.ok_injective hs1; subst this; trivial
        | Pi _ _ => have := Result.ok_injective hs1; subst this; trivial
        | Let _ _ _ =>
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
        | Proj _ _ _ =>
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨o1, _, hs1⟩ := bind_eq_ok hs1
          by_cases hb1 : core.option.Option.is_none o1 = true
          · rw [ite_eq_left hb1] at hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
          · rw [ite_eq_right hb1] at hs1
            obtain ⟨r, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
            cases s2 with
            | inl _ =>
              have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
            | inr t2 =>
              have := Result.ok_injective hs1; subst this
              cases r with
              | Err _ => cases Result.ok_injective hs2
              | Ok _ =>
                obtain ⟨s3, _, hs2⟩ := bind_eq_ok hs2
                cases s3 with
                | inr _ => cases Result.ok_injective hs2
                | inl p3 =>
                  obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                  have h := Sum.inr.inj (Result.ok_injective hs2); cases h
                  exact sessionCoreFrameEq_refl _
        | Nat =>
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨r0, _, hs1⟩ := bind_eq_ok hs1
          cases r0 with
          | Ok _ =>
            have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
          | Err _ =>
            have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
        | Str =>
          obtain ⟨⟨r0, self1⟩, hsup, hs1⟩ := bind_eq_ok hs1
          have hsp := string_literal_support_frameEq hsup
          cases r0 with
          | Ok _ => have := Result.ok_injective hs1; subst this; exact hsp
          | Err _ => have := Result.ok_injective hs1; subst this; exact hsp
      obtain ⟨s2, hs2, hloop⟩ := bind_eq_ok hloop
      obtain ⟨s3, hs3, hloop⟩ := bind_eq_ok hloop
      have hs2_pres :
          match s2 with
          | .inl (self1, _, _) => SessionCoreFrameEq self self1
          | .inr (_, self1) => SessionCoreFrameEq self self1 := by
        cases s1 with
        | inl _ =>
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          have := Result.ok_injective hs2; subst this; exact sessionCoreFrameEq_refl _
        | inr s1' =>
          have := Result.ok_injective hs2; subst this
          cases s1' with
          | inl p => exact hs1_pres
          | inr p => exact hs1_pres
      cases s3 with
      | inl p =>
        have := Result.ok_injective hloop; subst this
        cases s2 with
        | inl _ => cases Result.ok_injective hs3
        | inr q =>
          have := Sum.inl.inj (Result.ok_injective hs3); subst this; exact hs2_pres
      | inr t =>
        cases s2 with
        | inr _ => cases Result.ok_injective hs3
        | inl q =>
          rcases q with ⟨self1', seen2', todo2'⟩
          have h := Sum.inr.inj (Result.ok_injective hs3); subst h
          exact sessionCoreFrameEq_trans hs2_pres (ih todo2' self1' seen2' res hloop)

private theorem check_uninterpreted_expr_frameEq
    {self self' : Kernel.parse.Input} {root : Std.U32} {params : Slice Std.U32}
    {scope : Slice (Std.U32 × Std.Usize)} {rej : Bool}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.check_uninterpreted_expr self root params scope rej = .ok (r, self')) :
    SessionCoreFrameEq self self' := by
  unfold Kernel.parse.Input.check_uninterpreted_expr at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨m, _, h⟩ := bind_eq_ok h
  by_cases hf : m.free ≠ 0#u32
  · rw [ite_eq_left (by simp [hf])] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
  · rw [ite_eq_right (by simp [hf])] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hp := check_uninterpreted_expr_loop0_frameEq _ self _ s1 hs1
    cases s1 with
    | inl s => have := Result.ok_injective h; cases this; exact hp
    | inr p => have := Result.ok_injective h; cases this; exact hp

private theorem mark_dependency_frameEq {self self' : Kernel.parse.Input} {e : Std.U32} {b : Bool}
    (h : Kernel.parse.Input.mark_dependency self e = .ok (b, self')) :
    SessionCoreFrameEq self self' := by
  unfold Kernel.parse.Input.mark_dependency at h
  dsimp only [lift] at h; rw [Std.bind_ok] at h
  obtain ⟨⟨old, nm⟩, _, h⟩ := bind_eq_ok h
  dsimp only [uncurry] at h
  cases old with
  | true =>
    replace h := ite_true_ok h
    have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
  | false =>
    replace h := ite_false_ok h
    by_cases ht : (core.option.Option.is_some self.transaction) = true
    · rw [ite_eq_left ht] at h
      rw [Std.bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
    · rw [ite_eq_right ht] at h
      have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _

private theorem check_dependencies_loop_loop_frameEq :
    ∀ todo self res,
      Kernel.parse.Input.check_dependencies_loop_loop todo self = .ok res →
      SessionCoreFrameEq self res.2.1 := by
  partial_induct Kernel.parse.Input.check_dependencies_loop_loop
  intro _ ih todo self res hloop
  dsimp only at hloop
  obtain ⟨⟨o, todo1⟩, _, hloop⟩ := bind_eq_ok hloop
  cases o with
  | none =>
    have := Result.ok_injective hloop; subst this; exact sessionCoreFrameEq_refl _
  | some e =>
    obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨nv, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨s1, hs1, hloop⟩ := bind_eq_ok hloop
    have hs1_pres :
        match s1 with
        | .inl _ => True
        | .inr (.inl (self1, _)) => SessionCoreFrameEq self self1
        | .inr (.inr (_, self1, _)) => SessionCoreFrameEq self self1 := by
      cases nv with
      | Bound _ => have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
      | Free _ => have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
      | «Sort» _ => have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
      | Const _ _ =>
        obtain ⟨r, _, hs1⟩ := bind_eq_ok hs1
        cases r with
        | Ok _ => have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
        | Err _ => have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
      | App _ _ => have := Result.ok_injective hs1; subst this; trivial
      | Lam _ _ => have := Result.ok_injective hs1; subst this; trivial
      | Pi _ _ => have := Result.ok_injective hs1; subst this; trivial
      | Let _ _ _ =>
        dsimp only [lift] at hs1; rw [Std.bind_ok] at hs1
        obtain ⟨⟨b1, nm⟩, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨nm1, v, todo2⟩, _, hs1⟩ := bind_eq_ok hs1
        dsimp only [uncurry, lift] at hs1; rw [Std.bind_ok] at hs1
        obtain ⟨⟨b2, nm2⟩, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨nm3, v1, todo3⟩, _, hs1⟩ := bind_eq_ok hs1
        dsimp only [uncurry, lift] at hs1; rw [Std.bind_ok] at hs1
        obtain ⟨⟨b3, nm4⟩, _, hs1⟩ := bind_eq_ok hs1
        dsimp only [uncurry] at hs1
        cases b3 with
        | true =>
          replace hs1 := ite_true_ok hs1; have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
        | false =>
          replace hs1 := ite_false_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
      | Proj _ _ _ =>
        dsimp only [lift] at hs1; rw [Std.bind_ok] at hs1
        obtain ⟨⟨_, _⟩, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨_, _, _⟩, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨r, _, hs1⟩ := bind_eq_ok hs1
        cases r with
        | Ok _ => have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
        | Err _ => have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
      | Nat =>
        dsimp only [lift] at hs1; rw [Std.bind_ok] at hs1
        obtain ⟨r, _, hs1⟩ := bind_eq_ok hs1
        cases r with
        | Ok _ => have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
        | Err _ => have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
      | Str =>
        obtain ⟨⟨r, self1⟩, hsup, hs1⟩ := bind_eq_ok hs1
        have hsp := string_literal_support_frameEq hsup
        cases r with
        | Ok _ => have := Result.ok_injective hs1; subst this; exact hsp
        | Err _ => have := Result.ok_injective hs1; subst this; exact hsp
    obtain ⟨s2, hs2, hloop⟩ := bind_eq_ok hloop
    have hs2_pres :
        match s2 with
        | .inl (self1, _) => SessionCoreFrameEq self self1
        | .inr (_, self1, _) => SessionCoreFrameEq self self1 := by
      cases s1 with
      | inl t =>
        rcases t with ⟨todo2, a, b⟩
        dsimp only [uncurry, lift] at hs2; rw [Std.bind_ok] at hs2
        obtain ⟨⟨_, _⟩, _, hs2⟩ := bind_eq_ok hs2
        obtain ⟨⟨_, _, _⟩, _, hs2⟩ := bind_eq_ok hs2
        dsimp only [uncurry, lift] at hs2; rw [Std.bind_ok] at hs2
        obtain ⟨⟨b2, _⟩, _, hs2⟩ := bind_eq_ok hs2
        dsimp only [uncurry] at hs2
        cases b2 with
        | true =>
          replace hs2 := ite_true_ok hs2; have := Result.ok_injective hs2; subst this; exact sessionCoreFrameEq_refl _
        | false =>
          replace hs2 := ite_false_ok hs2
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          have := Result.ok_injective hs2; subst this; exact sessionCoreFrameEq_refl _
      | inr s3 =>
        have := Result.ok_injective hs2; subst this
        cases s3 with
        | inl _ => exact hs1_pres
        | inr _ => exact hs1_pres
    cases s2 with
    | inr t =>
      have := Result.ok_injective hloop; subst this; exact hs2_pres
    | inl p =>
      exact sessionCoreFrameEq_trans hs2_pres (ih p.2 p.1 res hloop)

private theorem check_dependencies_monotonic_loop_loop_frameEq :
    ∀ todo self res,
      Kernel.parse.Input.check_dependencies_monotonic_loop_loop todo self = .ok res →
      SessionCoreFrameEq self res.2.1 := by
  partial_induct Kernel.parse.Input.check_dependencies_monotonic_loop_loop
  intro _ ih todo self res hloop
  dsimp only at hloop
  obtain ⟨⟨o, todo1⟩, _, hloop⟩ := bind_eq_ok hloop
  cases o with
  | none =>
    have := Result.ok_injective hloop; subst this; exact sessionCoreFrameEq_refl _
  | some e =>
    obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨nv, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨s1, hs1, hloop⟩ := bind_eq_ok hloop
    have hs1_pres :
        match s1 with
        | .inl _ => True
        | .inr (.inl (self1, _)) => SessionCoreFrameEq self self1
        | .inr (.inr (_, self1, _)) => SessionCoreFrameEq self self1 := by
      cases nv with
      | Bound _ => have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
      | Free _ => have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
      | «Sort» _ => have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
      | Const _ _ =>
        obtain ⟨r, _, hs1⟩ := bind_eq_ok hs1
        cases r with
        | Ok _ => have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
        | Err _ => have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
      | App _ _ => have := Result.ok_injective hs1; subst this; trivial
      | Lam _ _ => have := Result.ok_injective hs1; subst this; trivial
      | Pi _ _ => have := Result.ok_injective hs1; subst this; trivial
      | Let _ _ _ =>
        obtain ⟨⟨_, _⟩, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨_, _⟩, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨b3, _⟩, _, hs1⟩ := bind_eq_ok hs1
        cases b3 with
        | true => have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
        | false =>
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
      | Proj _ _ _ =>
        obtain ⟨⟨_, _⟩, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨r, _, hs1⟩ := bind_eq_ok hs1
        cases r with
        | Ok _ => have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
        | Err _ => have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
      | Nat =>
        dsimp only [lift] at hs1; rw [Std.bind_ok] at hs1
        obtain ⟨r, _, hs1⟩ := bind_eq_ok hs1
        cases r with
        | Ok _ => have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
        | Err _ => have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
      | Str =>
        obtain ⟨⟨r, self1⟩, hsup, hs1⟩ := bind_eq_ok hs1
        have hsp := string_literal_support_frameEq hsup
        cases r with
        | Ok _ => have := Result.ok_injective hs1; subst this; exact hsp
        | Err _ => have := Result.ok_injective hs1; subst this; exact hsp
    obtain ⟨s2, hs2, hloop⟩ := bind_eq_ok hloop
    have hs2_pres :
        match s2 with
        | .inl (self1, _) => SessionCoreFrameEq self self1
        | .inr (_, self1, _) => SessionCoreFrameEq self self1 := by
      cases s1 with
      | inl _ =>
        obtain ⟨⟨_, _⟩, _, hs2⟩ := bind_eq_ok hs2
        obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
        obtain ⟨⟨b2, _⟩, _, hs2⟩ := bind_eq_ok hs2
        cases b2 with
        | true => have := Result.ok_injective hs2; subst this; exact sessionCoreFrameEq_refl _
        | false =>
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          have := Result.ok_injective hs2; subst this; exact sessionCoreFrameEq_refl _
      | inr s3 =>
        have := Result.ok_injective hs2; subst this
        cases s3 with
        | inl _ => exact hs1_pres
        | inr _ => exact hs1_pres
    cases s2 with
    | inr t =>
      have := Result.ok_injective hloop; subst this; exact hs2_pres
    | inl p =>
      exact sessionCoreFrameEq_trans hs2_pres (ih p.2 p.1 res hloop)

private theorem check_dependencies_frameEq {self self' : Kernel.parse.Input} {e : Std.U32}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.check_dependencies self e = .ok (r, self')) :
    SessionCoreFrameEq self self' := by
  unfold Kernel.parse.Input.check_dependencies at h
  cases hrec : self.recording_deps with
  | true =>
    rw [hrec, ite_eq_left rfl] at h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    cases b with
    | true => have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
    | false =>
      unfold Kernel.parse.Input.check_dependencies_monotonic at h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨res, self1, todo3⟩, hloop, h⟩ := bind_eq_ok h
      have hp := check_dependencies_monotonic_loop_loop_frameEq _ _ _ hloop
      obtain ⟨b1, _, h⟩ := bind_eq_ok h
      cases b1 with
      | true =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        have := Result.ok_injective h; cases this; exact hp
      | false =>
        have := Result.ok_injective h; cases this; exact hp
  | false =>
    rw [hrec, ite_eq_right Bool.false_ne_true] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨b, self1⟩, hmk, h⟩ := bind_eq_ok h
    have hp1 := mark_dependency_frameEq hmk
    cases b with
    | true => have := Result.ok_injective h; cases this; exact hp1
    | false =>
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨res, self2, todo3⟩, hloop, h⟩ := bind_eq_ok h
      have hp2 := check_dependencies_loop_loop_frameEq _ _ _ hloop
      have := Result.ok_injective h; cases this
      exact sessionCoreFrameEq_trans hp1 hp2

private theorem level_param_bit_frameEq {self self' : Kernel.parse.Input} {n : Std.U32}
    {o : Option Std.U128}
    (h : Kernel.parse.Input.level_param_bit self n = .ok (o, self')) :
    SessionCoreFrameEq self self' := by
  unfold Kernel.parse.Input.level_param_bit at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _

private theorem params_within_fast_loop0_loop1_frameEq :
    ∀ i root dm mid fl nlen sv lp li dm1 ll s res,
      Kernel.parse.Input.params_within_fast_loop0_loop1 i root dm mid fl nlen sv lp li dm1 ll s =
        .ok res →
      SessionCoreFrameEq i res.1 := by
  partial_induct Kernel.parse.Input.params_within_fast_loop0_loop1
  intro _ ih i root dm mid fl nlen sv lp li dm1 ll s res hloop
  dsimp only at hloop
  obtain ⟨⟨o, v⟩, _, hloop⟩ := bind_eq_ok hloop
  obtain ⟨s1, hs1, hloop⟩ := bind_eq_ok hloop
  cases s1 with
  | inl _ =>
    have := Result.ok_injective hloop; subst this; exact sessionCoreFrameEq_refl _
  | inr t =>
    rcases t with ⟨i1, i2, i3, i4, b, i5, sv1, i6, i7, i8, i9, s2⟩
    have hi1 : SessionCoreFrameEq i i1 := by
      cases o with
      | none => cases Result.ok_injective hs1
      | some e =>
        dsimp only [lift] at hs1; rw [Std.bind_ok] at hs1
        obtain ⟨prev, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨s2', hs2', hs1⟩ := bind_eq_ok hs1
        cases s2' with
        | inr t2 =>
          have ht := Sum.inr.inj (Result.ok_injective hs1); subst ht
          by_cases hne : (prev != 0#u16) = true
          · rw [ite_eq_left hne] at hs2'
            by_cases heq : prev = mid
            · rw [ite_eq_left heq] at hs2'
              have := Sum.inr.inj (Result.ok_injective hs2'); cases this
              exact sessionCoreFrameEq_refl _
            · rw [ite_eq_right heq] at hs2'
              rw [Std.bind_ok] at hs2'
              obtain ⟨_, _, hs2'⟩ := bind_eq_ok hs2'
              rw [Std.bind_ok, Std.bind_ok] at hs2'
              split at hs2'
              · have := Sum.inr.inj (Result.ok_injective hs2'); cases this
                exact sessionCoreFrameEq_refl _
              · cases Result.ok_injective hs2'
          · rw [ite_eq_right hne] at hs2'
            cases Result.ok_injective hs2'
        | inl _ =>
          obtain ⟨⟨_, _, _, _, _⟩, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨⟨_, _⟩, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨s5, _, hs1⟩ := bind_eq_ok hs1
          cases s5 with
          | inr _ => cases Result.ok_injective hs1
          | inl _ =>
            have := Sum.inr.inj (Result.ok_injective hs1); cases this
            exact sessionCoreFrameEq_refl _
    exact sessionCoreFrameEq_trans hi1 (ih i1 i2 i3 i4 b i5 sv1 i6 i7 i8 i9 s2 res hloop)

private theorem params_within_fast_loop0_frameEq {params : Slice Std.U32} :
    ∀ self root dm iter res,
      Kernel.parse.Input.params_within_fast_loop0 params self root dm iter = .ok res →
      SessionCoreFrameEq self (match res with | .inl (_, s) => s | .inr s => s) := by
  partial_induct Kernel.parse.Input.params_within_fast_loop0
  intro _ ih self root dm iter res hloop
  dsimp only at hloop
  obtain ⟨⟨o, iter1⟩, _, hloop⟩ := bind_eq_ok hloop
  obtain ⟨s, hs, hloop⟩ := bind_eq_ok hloop
  have hs_pres :
      match s with
      | .inl (_, self1) => SessionCoreFrameEq self self1
      | .inr (.inl (self1, _, _, _)) => SessionCoreFrameEq self self1
      | .inr (.inr self1) => SessionCoreFrameEq self self1 := by
    cases o with
    | some p =>
      obtain ⟨⟨o1, self1⟩, hlpb, hs⟩ := bind_eq_ok hs
      dsimp only [uncurry] at hs
      have hp1 := level_param_bit_frameEq hlpb
      cases o1 with
      | none =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        have := Result.ok_injective hs; subst this; exact hp1
      | some _ =>
        dsimp only [lift] at hs; rw [Std.bind_ok] at hs
        have := Result.ok_injective hs; subst this; exact hp1
    | none =>
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨s1, _, hs⟩ := bind_eq_ok hs
      obtain ⟨s2, hs2, hs⟩ := bind_eq_ok hs
      cases s2 with
      | inl _ =>
        have := Result.ok_injective hs; subst this; exact sessionCoreFrameEq_refl _
      | inr i_out =>
        have := Result.ok_injective hs; subst this
        cases s1 with
        | inr _ => cases Result.ok_injective hs2
        | inl _ =>
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          obtain ⟨s5, _, hs2⟩ := bind_eq_ok hs2
          obtain ⟨s6, hs6, hs2⟩ := bind_eq_ok hs2
          cases s6 with
          | inl _ => cases Result.ok_injective hs2
          | inr i' =>
            have hi' := Sum.inr.inj (Result.ok_injective hs2); subst i'
            cases s5 with
            | inr _ => cases Result.ok_injective hs6
            | inl p5 =>
              rcases p5 with ⟨sm, nm⟩
              dsimp only [uncurry] at hs6
              obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
              obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
              obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
              obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
              by_cases hrd : self.recording_deps = true
              · rw [ite_eq_left hrd] at hs6
                obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
                dsimp only [uncurry] at hs6
                obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
                obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
                cases Result.ok_injective hs6
              · rw [ite_eq_right hrd] at hs6
                obtain ⟨⟨i1, ok1, ovf⟩, hinner, hs6⟩ := bind_eq_ok hs6
                dsimp only [uncurry] at hs6
                have hp1 := params_within_fast_loop0_loop1_frameEq
                  _ _ _ _ _ _ _ _ _ _ _ _ _ hinner
                obtain ⟨s8, hs8, hs6⟩ := bind_eq_ok hs6
                cases s8 with
                | inl _ =>
                  dsimp only [] at hs6
                  obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
                  cases ovf with
                  | true =>
                    replace hs6 := ite_true_ok hs6
                    obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
                    cases Result.ok_injective hs6
                  | false =>
                    replace hs6 := ite_false_ok hs6; cases Result.ok_injective hs6
                | inr i2 =>
                  dsimp only [] at hs6
                  have hi2 := Sum.inr.inj (Result.ok_injective hs6); subst i2
                  cases ok1 with
                  | false => replace hs8 := ite_false_ok hs8; cases Result.ok_injective hs8
                  | true =>
                    replace hs8 := ite_true_ok hs8
                    cases ovf with
                    | true => replace hs8 := ite_true_ok hs8; cases Result.ok_injective hs8
                    | false =>
                      replace hs8 := ite_false_ok hs8
                      have := Sum.inr.inj (Result.ok_injective hs8); subst this
                      exact hp1
  cases s with
  | inl p => have := Result.ok_injective hloop; subst this; exact hs_pres
  | inr s1 =>
    cases s1 with
    | inr i_out => have := Result.ok_injective hloop; subst this; exact hs_pres
    | inl t =>
      rcases t with ⟨self1, r1, dm1, iter1'⟩
      exact sessionCoreFrameEq_trans hs_pres (ih self1 r1 dm1 iter1' res hloop)

private theorem params_within_fast_frameEq {self self' : Kernel.parse.Input} {root : Std.U32}
    {params : Slice Std.U32} {b : Bool}
    (h : Kernel.parse.Input.params_within_fast self root params = .ok (b, self')) :
    SessionCoreFrameEq self self' := by
  unfold Kernel.parse.Input.params_within_fast at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨b0, _, h⟩ := bind_eq_ok h
  cases b0 with
  | false => have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hp := params_within_fast_loop0_frameEq self root 0#u128 _ s1 hs1
    cases s1 with
    | inl p => have := Result.ok_injective h; cases this; exact hp
    | inr i => have := Result.ok_injective h; cases this; exact hp

private theorem check_universe_scope_frameEq {self self' : Kernel.parse.Input} {root : Std.U32}
    {params : Slice Std.U32} {nm : Std.U32}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.check_universe_scope self root params nm = .ok (r, self')) :
    SessionCoreFrameEq self self' := by
  unfold Kernel.parse.Input.check_universe_scope at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | false => have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
  | true =>
    obtain ⟨⟨b1, self1⟩, hpw, h⟩ := bind_eq_ok h
    dsimp only [uncurry] at h
    have hp1 := params_within_fast_frameEq hpw
    cases b1 with
    | true => replace h := ite_true_ok h; have := Result.ok_injective h; cases this; exact hp1
    | false =>
      replace h := ite_false_ok h
      dsimp only [lift] at h; rw [Std.bind_ok] at h
      obtain ⟨⟨r1, self2⟩, hcu, h⟩ := bind_eq_ok h
      have hp2 := sessionCoreFrameEq_trans hp1 (check_uninterpreted_expr_frameEq hcu)
      cases r1 with
      | Ok _ => simp at h
      | Err _ =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        have := Result.ok_injective h; cases this; exact hp2

private theorem fingerprint_of_frameEq {self self' : Kernel.parse.Input} {e : Std.U32}
    {r : core.result.Result Std.U128 (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.declaration.identical.fingerprint_of self e = .ok (r, self')) :
    SessionCoreFrameEq self self' := by
  unfold Kernel.declaration.identical.fingerprint_of at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _

private theorem refresh_context_frameEq {self self' : Kernel.parse.Input} {force : Bool}
    (h : Kernel.parse.views.Input.refresh_context self force = .ok self') :
    SessionCoreFrameEq self self' := by
  unfold Kernel.parse.views.Input.refresh_context at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases force with
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
  | false =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    cases b with
    | true => have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
    | false =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _

private theorem env_put_frameEq {e1 e2 : Kernel.env.Environment}
    {d : alloc.sync.Arc Kernel.env.Decl}
    (hput : Kernel.env.Environment.put e1 d = .ok e2) :
    e2.names = e1.names ∧ e2.name_keys = e1.name_keys ∧
    e2.name_intern = e1.name_intern ∧ e2.compact_name_intern = e1.compact_name_intern ∧
    (e1.written = none → e2.written = none) := by
  unfold Kernel.env.Environment.put at hput
  have hdm_eq : ∀ (e : Kernel.env.Environment) m back m1,
      Kernel.env.Environment.decls_mut e = .ok (m, back) →
      (back m1).names = e.names ∧ (back m1).name_keys = e.name_keys ∧
      (back m1).name_intern = e.name_intern ∧
      (back m1).compact_name_intern = e.compact_name_intern ∧
      (back m1).written = e.written := by
    intro e m back m1 hdm
    unfold Kernel.env.Environment.decls_mut at hdm
    obtain ⟨⟨_, _⟩, _, hdm⟩ := bind_eq_ok hdm
    obtain ⟨⟨_, _⟩, _, hdm⟩ := bind_eq_ok hdm
    have := Result.ok_injective hdm; cases this; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  cases hw : e1.written with
  | none =>
    rw [hw] at hput
    obtain ⟨⟨m, back⟩, hdm, hput⟩ := bind_eq_ok hput
    obtain ⟨_, _, hput⟩ := bind_eq_ok hput
    obtain ⟨m1, _, hput⟩ := bind_eq_ok hput
    have heq := Result.ok_injective hput; subst heq
    have h := hdm_eq e1 m back m1 hdm
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ => h.2.2.2.2.trans hw⟩
  | some written =>
    rw [hw] at hput
    obtain ⟨_, _, hput⟩ := bind_eq_ok hput
    obtain ⟨written1, _, hput⟩ := bind_eq_ok hput
    obtain ⟨⟨m, back⟩, hdm, hput⟩ := bind_eq_ok hput
    obtain ⟨_, _, hput⟩ := bind_eq_ok hput
    obtain ⟨m1, _, hput⟩ := bind_eq_ok hput
    have heq := Result.ok_injective hput; subst heq
    have h := hdm_eq { e1 with written := some written1 } m back m1 hdm
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun hnone => by cases hnone⟩

private theorem env_insert_arc_frameEq {env env' : Kernel.env.Environment}
    {d : alloc.sync.Arc Kernel.env.Decl}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.env.Environment.insert_arc env d = .ok (r, env')) :
    env'.names = env.names ∧ env'.name_keys = env.name_keys ∧
    env'.name_intern = env.name_intern ∧ env'.compact_name_intern = env.compact_name_intern ∧
    (env.written = none → env'.written = none) := by
  unfold Kernel.env.Environment.insert_arc at h
  obtain ⟨d1, _, h⟩ := bind_eq_ok h
  by_cases h0 : d1.name = 0#u32
  · rw [ite_eq_left h0] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have := Result.ok_injective h; cases this; exact ⟨rfl, rfl, rfl, rfl, id⟩
  · rw [ite_eq_right h0] at h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inr p =>
      have heq := Result.ok_injective h; subst heq
      cases b with
      | true => cases Result.ok_injective hs
      | false =>
        dsimp only at hs
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        cases s1 with
        | inl _ => cases Result.ok_injective hs
        | inr p1 =>
          have hp := Sum.inr.inj (Result.ok_injective hs); subst hp
          by_cases hb1 : (core.option.Option.is_none env.written) = true
          · rw [ite_eq_left hb1] at hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨⟨o, back⟩, _, hs1⟩ := bind_eq_ok hs1
            cases o with
            | none => cases Result.ok_injective hs1
            | some _ =>
              obtain ⟨⟨b2, _⟩, _, hs1⟩ := bind_eq_ok hs1
              cases b2 with
              | true =>
                obtain ⟨⟨_, _⟩, _, hs1⟩ := bind_eq_ok hs1
                have := Sum.inr.inj (Result.ok_injective hs1); cases this
                exact ⟨rfl, rfl, rfl, rfl, id⟩
              | false =>
                obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                have := Sum.inr.inj (Result.ok_injective hs1); cases this
                exact ⟨rfl, rfl, rfl, rfl, id⟩
          · rw [ite_eq_right hb1] at hs1
            cases Result.ok_injective hs1
    | inl e1 =>
      have he1_eq :
          e1.names = env.names ∧ e1.name_keys = env.name_keys ∧
          e1.name_intern = env.name_intern ∧
          e1.compact_name_intern = env.compact_name_intern ∧
          e1.written = env.written := by
        cases b with
        | true => have := Sum.inl.inj (Result.ok_injective hs); subst this; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        | false =>
          dsimp only at hs
          obtain ⟨s1, _, hs⟩ := bind_eq_ok hs
          cases s1 with
          | inr _ => cases Result.ok_injective hs
          | inl a =>
            have ha := Sum.inl.inj (Result.ok_injective hs); subst ha
            exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨b2, _, h⟩ := bind_eq_ok h
      cases b2 with
      | true =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        have := Result.ok_injective h; cases this
        exact ⟨he1_eq.1, he1_eq.2.1, he1_eq.2.2.1, he1_eq.2.2.2.1, fun hw => he1_eq.2.2.2.2.trans hw⟩
      | false =>
        obtain ⟨e2, hput, h⟩ := bind_eq_ok h
        have hp := env_put_frameEq hput
        have := Result.ok_injective h; cases this
        exact ⟨hp.1.trans he1_eq.1, hp.2.1.trans he1_eq.2.1, hp.2.2.1.trans he1_eq.2.2.1,
          hp.2.2.2.1.trans he1_eq.2.2.2.1, fun hw => hp.2.2.2.2 (he1_eq.2.2.2.2.trans hw)⟩

private theorem insert_decl_arc_frameEq {self self' : Kernel.parse.Input}
    {d : alloc.sync.Arc Kernel.env.Decl}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.insert_decl_arc self d = .ok (r, self')) :
    SessionCoreFrameEq self self' := by
  unfold Kernel.parse.Input.insert_decl_arc at h
  dsimp only [lift] at h; rw [Std.bind_ok] at h
  obtain ⟨⟨r1, e⟩, hins, h⟩ := bind_eq_ok h
  have he := env_insert_arc_frameEq hins
  have hmid : SessionCoreFrameEq self { self with env := e } :=
    ⟨rfl, he.1, he.2.1, he.2.2.1, he.2.2.2.1, rfl, rfl, he.2.2.2.2⟩
  cases r1 with
  | Err _ => have := Result.ok_injective h; cases this; exact hmid
  | Ok _ =>
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    cases b with
    | false => have := Result.ok_injective h; cases this; exact hmid
    | true =>
      obtain ⟨self1, href, h⟩ := bind_eq_ok h
      have := Result.ok_injective h; cases this
      exact sessionCoreFrameEq_trans hmid (refresh_context_frameEq href)

private theorem insert_decl_frameEq {self self' : Kernel.parse.Input} {d : Kernel.env.Decl}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.insert_decl self d = .ok (r, self')) :
    SessionCoreFrameEq self self' := by
  unfold Kernel.parse.Input.insert_decl at h
  dsimp only [lift] at h; rw [Std.bind_ok] at h
  exact insert_decl_arc_frameEq h

private theorem parse_input_install_frameEq {self self' : Kernel.parse.Input} {d : Kernel.env.Decl}
    {value : Option Std.U32} {isThm fingerprinted : Bool}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.install self d value isThm fingerprinted = .ok (r, self')) :
    SessionCoreFrameEq self self' := by
  unfold Kernel.parse.Input.install at h
  obtain ⟨r0, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
  | Ok _ =>
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
    | false =>
      obtain ⟨b1, _, h⟩ := bind_eq_ok h
      cases b1 with
      | true =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
      | false =>
        obtain ⟨r1, _, h⟩ := bind_eq_ok h
        cases r1 with
        | Err _ => have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
        | Ok _ =>
          obtain ⟨s, hs, h⟩ := bind_eq_ok h
          cases s with
          | inr p =>
            have := Result.ok_injective h; subst this
            cases value with
            | none => cases Result.ok_injective hs
            | some _ =>
              obtain ⟨r2, _, hs⟩ := bind_eq_ok hs
              cases r2 with
              | Ok _ => cases Result.ok_injective hs
              | Err _ => have := Sum.inr.inj (Result.ok_injective hs); cases this; exact sessionCoreFrameEq_refl _
          | inl value1 =>
            obtain ⟨uninterp, _, h⟩ := bind_eq_ok h
            obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
            have hs1_pres :
                match s1 with
                | .inl (self1, _, _) => SessionCoreFrameEq self self1
                | .inr (_, self1) => SessionCoreFrameEq self self1 := by
              cases uninterp with
              | true =>
                dsimp only [lift] at hs1; rw [Std.bind_ok] at hs1
                obtain ⟨⟨r2, self1⟩, hc1, hs1⟩ := bind_eq_ok hs1
                have hp1 := check_uninterpreted_expr_frameEq hc1
                obtain ⟨r3, _, hs1⟩ := bind_eq_ok hs1
                cases r3 with
                | Err _ => have := Result.ok_injective hs1; subst this; exact hp1
                | Ok _ =>
                  cases value1 with
                  | none => have := Result.ok_injective hs1; subst this; exact hp1
                  | some value2 =>
                    obtain ⟨⟨_, _⟩, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨⟨r4, self2⟩, hc2, hs1⟩ := bind_eq_ok hs1
                    have hp2 := sessionCoreFrameEq_trans hp1 (check_uninterpreted_expr_frameEq hc2)
                    obtain ⟨r5, _, hs1⟩ := bind_eq_ok hs1
                    cases r5 with
                    | Ok _ => have := Result.ok_injective hs1; subst this; exact hp2
                    | Err _ => have := Result.ok_injective hs1; subst this; exact hp2
              | false =>
                obtain ⟨⟨r2, self1⟩, hd1, hs1⟩ := bind_eq_ok hs1
                have hp1 := check_dependencies_frameEq hd1
                cases r2 with
                | Err _ => have := Result.ok_injective hs1; subst this; exact hp1
                | Ok _ =>
                  obtain ⟨⟨r3, self2⟩, hu1, hs1⟩ := bind_eq_ok hs1
                  have hp2 := sessionCoreFrameEq_trans hp1 (check_universe_scope_frameEq hu1)
                  cases r3 with
                  | Err _ => have := Result.ok_injective hs1; subst this; exact hp2
                  | Ok _ =>
                    cases value1 with
                    | none => have := Result.ok_injective hs1; subst this; exact hp2
                    | some value2 =>
                      obtain ⟨⟨r4, self3⟩, hd2, hs1⟩ := bind_eq_ok hs1
                      have hp3 := sessionCoreFrameEq_trans hp2 (check_dependencies_frameEq hd2)
                      cases r4 with
                      | Err _ => have := Result.ok_injective hs1; subst this; exact hp3
                      | Ok _ =>
                        obtain ⟨⟨_, b2⟩, _, hs1⟩ := bind_eq_ok hs1
                        cases b2 with
                        | false => have := Result.ok_injective hs1; subst this; exact hp3
                        | true =>
                          obtain ⟨⟨r5, self4⟩, hu2, hs1⟩ := bind_eq_ok hs1
                          have hp4 := sessionCoreFrameEq_trans hp3 (check_universe_scope_frameEq hu2)
                          cases r5 with
                          | Ok _ => have := Result.ok_injective hs1; subst this; exact hp4
                          | Err _ => have := Result.ok_injective hs1; subst this; exact hp4
            cases s1 with
            | inr p => have := Result.ok_injective h; subst this; exact hs1_pres
            | inl t =>
              rcases t with ⟨self1, k, value2⟩
              obtain ⟨b2, _, h⟩ := bind_eq_ok h
              obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
              have hs2_pres :
                  match s2 with
                  | .inl (self2, _) => SessionCoreFrameEq self self2
                  | .inr (_, self2) => SessionCoreFrameEq self self2 := by
                cases b2 with
                | false => have := Result.ok_injective hs2; subst this; exact hs1_pres
                | true =>
                  by_cases hid : (core.option.Option.is_none d.identity) = true
                  · rw [ite_eq_left hid] at hs2
                    obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                    obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
                    have hs3_pres :
                        match s3 with
                        | .inl (self2, _) => SessionCoreFrameEq self self2
                        | .inr (_, self2) => SessionCoreFrameEq self self2 := by
                      cases fingerprinted with
                      | false => have := Result.ok_injective hs3; subst this; exact hs1_pres
                      | true =>
                        obtain ⟨⟨r2, self2⟩, hfp, hs3⟩ := bind_eq_ok hs3
                        have hp2 := sessionCoreFrameEq_trans hs1_pres (fingerprint_of_frameEq hfp)
                        cases r2 with
                        | Ok _ => have := Result.ok_injective hs3; subst this; exact hp2
                        | Err _ => have := Result.ok_injective hs3; subst this; exact hp2
                    cases s3 with
                    | inr _ => have := Result.ok_injective hs2; subst this; exact hs3_pres
                    | inl p3 =>
                      rcases p3 with ⟨self2, _⟩
                      dsimp only [uncurry, lift] at hs2; rw [Std.bind_ok] at hs2
                      have := Result.ok_injective hs2; subst this; exact hs3_pres
                  · rw [ite_eq_right hid] at hs2
                    have := Result.ok_injective hs2; subst this; exact hs1_pres
              cases s2 with
              | inr p => have := Result.ok_injective h; subst this; exact hs2_pres
              | inl p =>
                rcases p with ⟨self2, o⟩
                dsimp only [uncurry] at h
                obtain ⟨_, _, h⟩ := bind_eq_ok h
                dsimp only [lift] at h; rw [Std.bind_ok] at h
                obtain ⟨⟨r2, t1⟩, _, h⟩ := bind_eq_ok h
                dsimp only [uncurry] at h
                cases r2 with
                | Err _ => have := Result.ok_injective h; cases this; exact hs2_pres
                | Ok _ =>
                  cases uninterp with
                  | true =>
                    obtain ⟨⟨r3, self3⟩, hins, h⟩ := bind_eq_ok h
                    dsimp only [uncurry] at h
                    have hp3 := sessionCoreFrameEq_trans hs2_pres
                      (insert_decl_frameEq (self := { self2 with t := t1 }) hins)
                    cases r3 with
                    | Err _ => have := Result.ok_injective h; cases this; exact hp3
                    | Ok _ =>
                      rw [Std.bind_ok] at h
                      have := Result.ok_injective h; cases this; exact hp3
                  | false =>
                    dsimp only [lift] at h; rw [Std.bind_ok, Std.bind_ok] at h
                    obtain ⟨⟨r3, self3⟩, hins, h⟩ := bind_eq_ok h
                    dsimp only [uncurry] at h
                    have hp3 := sessionCoreFrameEq_trans hs2_pres
                      (insert_decl_arc_frameEq (self := { self2 with t := t1 }) hins)
                    cases r3 with
                    | Err _ => have := Result.ok_injective h; cases this; exact hp3
                    | Ok _ =>
                      obtain ⟨_, _, h⟩ := bind_eq_ok h
                      obtain ⟨_, _, h⟩ := bind_eq_ok h
                      rw [Std.bind_ok] at h
                      have := Result.ok_injective h; cases this; exact hp3

/-- Normal-return preservation of `SessionCoreWF`, `self.clique`, and `env.written = none`
across `Kernel.parse.Input.install`. -/
theorem parse_input_install_session_wf {self self' : Kernel.parse.Input} {d : Kernel.env.Decl}
    {value : Option Std.U32} {isThm fingerprinted : Bool}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (h : Kernel.parse.Input.install self d value isThm fingerprinted = .ok (r, self')) :
    SessionCoreWF self' ∧ self'.clique = self.clique ∧
    (self.env.written = none → self'.env.written = none) :=
  sessionCoreWF_of_frameEq hwf (parse_input_install_frameEq h)

/-- Normal-return preservation of `SessionCoreWF`, `self.clique`, and `env.written = none`
across `Kernel.parse.Input.declaration`. -/
theorem parse_input_declaration_session_wf {self self' : Kernel.parse.Input} {d : Kernel.env.Decl}
    {value : Option Std.U32} {isThm : Bool}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (h : Kernel.parse.Input.declaration self d value isThm = .ok (r, self')) :
    SessionCoreWF self' ∧ self'.clique = self.clique ∧
    (self.env.written = none → self'.env.written = none) :=
  parse_input_install_session_wf hwf h

/-! ## Section 2: `parse.Input.constant` Preservation and Closed-Clique Creation Dispatch -/

/-- Normal-return preservation of `SessionCoreWF` (and `self.env.written = none →
self'.env.written = none`) across ALL four `Kernel.parse.Constant` kinds (`Axiom`, `Definition`,
`Opaque`, `Theorem`), covering closed-clique creation, open-clique progression/reset/completion,
ordinary declaration installation, and every error return. -/
theorem parse_input_constant_session_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {v : Kernel.json.Value} {c : Kernel.parse.Constant}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hconst : Kernel.parse.Input.constant self v c = .ok (r, self')) :
    SessionCoreWF self' ∧ (self.env.written = none → self'.env.written = none) := by
  unfold Kernel.parse.Input.constant at hconst
  obtain ⟨s, hs, hconst⟩ := bind_eq_ok hconst
  have hs_res : match s with | .inl c1 => c = c1 | .inr (_, s') => s' = self := by
    cases c <;>
      (dsimp only [lift] at hs; rw [Std.bind_ok] at hs;
       obtain ⟨r0, _, hs⟩ := bind_eq_ok hs;
       cases r0 with
       | Ok _ => have := Result.ok_injective hs; subst this; rfl
       | Err _ => have := Result.ok_injective hs; subst this; rfl)
  cases s with
  | inr p =>
    have := Result.ok_injective hconst; subst this
    dsimp only at hs_res; subst hs_res; exact ⟨hwf, id⟩
  | inl c1 =>
    dsimp only at hs_res; subst c1
    obtain ⟨s1, hs1, hconst⟩ := bind_eq_ok hconst
    cases s1 with
    | inr p =>
      have := Result.ok_injective hconst; subst this
      cases c with
      | Axiom => cases Result.ok_injective hs1
      | Opaque => cases Result.ok_injective hs1
      | Theorem => cases Result.ok_injective hs1
      | Definition =>
        obtain ⟨r0, _, hs1⟩ := bind_eq_ok hs1
        cases r0 with
        | Err _ => have := Sum.inr.inj (Result.ok_injective hs1); cases this; exact ⟨hwf, id⟩
        | Ok _ =>
          obtain ⟨r1, _, hs1⟩ := bind_eq_ok hs1
          cases r1 with
          | Err _ => have := Sum.inr.inj (Result.ok_injective hs1); cases this; exact ⟨hwf, id⟩
          | Ok _ =>
            obtain ⟨r2, _, hs1⟩ := bind_eq_ok hs1
            cases r2 with
            | Err _ => have := Sum.inr.inj (Result.ok_injective hs1); cases this; exact ⟨hwf, id⟩
            | Ok _ =>
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨b, _, hs1⟩ := bind_eq_ok hs1
              cases b with
              | true => cases Result.ok_injective hs1
              | false =>
                obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨b1, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
                cases s2 with
                | inl _ => cases Result.ok_injective hs1
                | inr p2 =>
                  have hp2 := Sum.inr.inj (Result.ok_injective hs1); subst hp2
                  cases b1 with
                  | true => cases Result.ok_injective hs2
                  | false =>
                    dsimp only [lift] at hs2; rw [Std.bind_ok] at hs2
                    obtain ⟨r3, _, hs2⟩ := bind_eq_ok hs2
                    cases r3 with
                    | Err _ => have := Sum.inr.inj (Result.ok_injective hs2); cases this; exact ⟨hwf, id⟩
                    | Ok _ =>
                      obtain ⟨r4, _, hs2⟩ := bind_eq_ok hs2
                      cases r4 with
                      | Err _ => have := Sum.inr.inj (Result.ok_injective hs2); cases this; exact ⟨hwf, id⟩
                      | Ok _ =>
                        obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                        obtain ⟨r6, _, hs2⟩ := bind_eq_ok hs2
                        cases r6 with
                        | Ok _ => cases Result.ok_injective hs2
                        | Err _ =>
                          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                          have := Sum.inr.inj (Result.ok_injective hs2); cases this; exact ⟨hwf, id⟩
    | inl p1 =>
      rcases p1 with ⟨c2, kind⟩
      have hc2 : c2 = c := by
        cases c with
        | Axiom => exact (Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs1))).1.symm
        | Opaque => exact (Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs1))).1.symm
        | Theorem => exact (Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs1))).1.symm
        | Definition =>
          obtain ⟨r0, _, hs1⟩ := bind_eq_ok hs1
          cases r0 with
          | Err _ => cases Result.ok_injective hs1
          | Ok _ =>
            obtain ⟨r1, _, hs1⟩ := bind_eq_ok hs1
            cases r1 with
            | Err _ => cases Result.ok_injective hs1
            | Ok _ =>
              obtain ⟨r2, _, hs1⟩ := bind_eq_ok hs1
              cases r2 with
              | Err _ => cases Result.ok_injective hs1
              | Ok _ =>
                obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨b, _, hs1⟩ := bind_eq_ok hs1
                cases b with
                | true => exact (Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs1))).1.symm
                | false =>
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨s2, _, hs1⟩ := bind_eq_ok hs1
                  cases s2 with
                  | inr _ => cases Result.ok_injective hs1
                  | inl _ => exact (Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs1))).1.symm
      dsimp only [uncurry] at hconst
      rw [hc2] at hconst
      obtain ⟨b0, _, hconst⟩ := bind_eq_ok hconst
      obtain ⟨s2, hs2, hconst⟩ := bind_eq_ok hconst
      cases s2 with
      | inr p =>
        have := Result.ok_injective hconst; subst this
        cases b0 with
        | false => cases Result.ok_injective hs2
        | true =>
          obtain ⟨r0, _, hs2⟩ := bind_eq_ok hs2
          cases r0 with
          | Ok _ => cases Result.ok_injective hs2
          | Err _ => have := Sum.inr.inj (Result.ok_injective hs2); cases this; exact ⟨hwf, id⟩
      | inl _ =>
        obtain ⟨b1, hb1, hconst⟩ := bind_eq_ok hconst
        obtain ⟨s3, hs3, hconst⟩ := bind_eq_ok hconst
        cases s3 with
        | inr p =>
          have := Result.ok_injective hconst; subst this
          cases b1 with
          | true => cases Result.ok_injective hs3
          | false =>
            obtain ⟨r0, _, hs3⟩ := bind_eq_ok hs3
            cases r0 with
            | Err _ => have := Sum.inr.inj (Result.ok_injective hs3); cases this; exact ⟨hwf, id⟩
            | Ok _ =>
              obtain ⟨r1, _, hs3⟩ := bind_eq_ok hs3
              cases r1 with
              | Ok _ => cases Result.ok_injective hs3
              | Err _ => have := Sum.inr.inj (Result.ok_injective hs3); cases this; exact ⟨hwf, id⟩
        | inl all =>
          have hall_bnd : ∀ n ∈ all.val, n.val < sessionArenaLen self.env.names := by
            cases b1 with
            | true =>
              have := Sum.inl.inj (Result.ok_injective hs3); subst this
              intro n hn; simp [alloc.vec.Vec.new] at hn
            | false =>
              obtain ⟨r0, _, hs3⟩ := bind_eq_ok hs3
              cases r0 with
              | Err _ => cases Result.ok_injective hs3
              | Ok vAll =>
                obtain ⟨r1, hcn, hs3⟩ := bind_eq_ok hs3
                cases r1 with
                | Err _ => cases Result.ok_injective hs3
                | Ok all0 =>
                  have hall0 := Sum.inl.inj (Result.ok_injective hs3); subst hall0
                  exact parse_input_constant_names_bounded w64
                    hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2.1 hcn
          obtain ⟨rdecl, _, hconst⟩ := bind_eq_ok hconst
          cases rdecl with
          | Err _ => have := Result.ok_injective hconst; cases this; exact ⟨hwf, id⟩
          | Ok d =>
            obtain ⟨b2, _, hconst⟩ := bind_eq_ok hconst
            obtain ⟨s4, hs4, hconst⟩ := bind_eq_ok hconst
            cases s4 with
            | inl p =>
              rcases p with ⟨self1, d1⟩
              have hself1_eq : self1 = self := by
                cases b2 with
                | false => have := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs4)); exact this.1.symm
                | true =>
                  obtain ⟨r1, _, hs4⟩ := bind_eq_ok hs4
                  cases r1 with
                  | Err _ => cases Result.ok_injective hs4
                  | Ok _ =>
                    obtain ⟨r2, _, hs4⟩ := bind_eq_ok hs4
                    cases r2 with
                    | Err _ => cases Result.ok_injective hs4
                    | Ok _ =>
                      obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                      obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                      obtain ⟨s6, _, hs4⟩ := bind_eq_ok hs4
                      cases s6 with
                      | inr _ => cases Result.ok_injective hs4
                      | inl safety =>
                        dsimp only [] at hs4
                        by_cases hcs : (core.option.Option.is_some self.clique) = true
                        · rw [ite_eq_left hcs] at hs4
                          obtain ⟨⟨_, _⟩, _, hs4⟩ := bind_eq_ok hs4
                          cases Result.ok_injective hs4
                        · rw [ite_eq_right hcs] at hs4
                          obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                          obtain ⟨s7, _, hs4⟩ := bind_eq_ok hs4
                          cases s7 with
                          | inr _ => cases Result.ok_injective hs4
                          | inl _ =>
                            obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                            cases safety <;>
                              (have := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs4)); exact this.1.symm)
              dsimp only [uncurry] at hconst
              rw [hself1_eq] at hconst
              obtain ⟨b3, _, hconst⟩ := bind_eq_ok hconst
              cases b3 with
              | true =>
                obtain ⟨_, _, hconst⟩ := bind_eq_ok hconst
                have hdec := parse_input_declaration_session_wf hwf hconst
                exact ⟨hdec.1, hdec.2.2⟩
              | false =>
                obtain ⟨r1, _, hconst⟩ := bind_eq_ok hconst
                cases r1 with
                | Err _ => have := Result.ok_injective hconst; cases this; exact ⟨hwf, id⟩
                | Ok _ =>
                  obtain ⟨r2, _, hconst⟩ := bind_eq_ok hconst
                  cases r2 with
                  | Err _ => have := Result.ok_injective hconst; cases this; exact ⟨hwf, id⟩
                  | Ok _ =>
                    obtain ⟨_, _, hconst⟩ := bind_eq_ok hconst
                    have hdec := parse_input_declaration_session_wf hwf hconst
                    exact ⟨hdec.1, hdec.2.2⟩
            | inr p =>
              have := Result.ok_injective hconst; subst this
              cases b2 with
              | false => cases Result.ok_injective hs4
              | true =>
                obtain ⟨r1, _, hs4⟩ := bind_eq_ok hs4
                cases r1 with
                | Err _ => have := Sum.inr.inj (Result.ok_injective hs4); cases this; exact ⟨hwf, id⟩
                | Ok _ =>
                  obtain ⟨r2, _, hs4⟩ := bind_eq_ok hs4
                  cases r2 with
                  | Err _ => have := Sum.inr.inj (Result.ok_injective hs4); cases this; exact ⟨hwf, id⟩
                  | Ok _ =>
                    obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                    obtain ⟨b3, _, hs4⟩ := bind_eq_ok hs4
                    obtain ⟨s6, hs6, hs4⟩ := bind_eq_ok hs4
                    cases s6 with
                    | inr p6 =>
                      have hp6 := Sum.inr.inj (Result.ok_injective hs4); subst hp6
                      cases b3 with
                      | true => cases Result.ok_injective hs6
                      | false =>
                        obtain ⟨b4, _, hs6⟩ := bind_eq_ok hs6
                        cases b4 with
                        | true => cases Result.ok_injective hs6
                        | false =>
                          obtain ⟨b5, _, hs6⟩ := bind_eq_ok hs6
                          cases b5 with
                          | true => cases Result.ok_injective hs6
                          | false =>
                            obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
                            have := Sum.inr.inj (Result.ok_injective hs6); cases this; exact ⟨hwf, id⟩
                    | inl safety =>
                      dsimp only [] at hs4
                      by_cases hcs : (core.option.Option.is_some self.clique) = true
                      · rw [ite_eq_left hcs] at hs4
                        obtain ⟨⟨r3, self1⟩, hcm, hs4⟩ := bind_eq_ok hs4
                        have := Sum.inr.inj (Result.ok_injective hs4); cases this
                        exact parse_input_clique_member_session_wf hwf
                          (fun hnone => by rw [hnone] at hcs; simp [core.option.Option.is_some] at hcs) hcm
                      · rw [ite_eq_right hcs] at hs4
                        obtain ⟨b5, _, hs4⟩ := bind_eq_ok hs4
                        obtain ⟨s7, hs7, hs4⟩ := bind_eq_ok hs4
                        cases s7 with
                        | inl _ =>
                          obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                          cases safety <;> cases Result.ok_injective hs4
                        | inr p7 =>
                          have hp7 := Sum.inr.inj (Result.ok_injective hs4); subst hp7
                          cases b5 with
                          | true => cases Result.ok_injective hs7
                          | false =>
                            by_cases hgt : alloc.vec.Vec.len all > 1#usize
                            · rw [ite_eq_left hgt] at hs7
                              obtain ⟨⟨r3, self1⟩, hcm, hs7⟩ := bind_eq_ok hs7
                              have := Sum.inr.inj (Result.ok_injective hs7); cases this
                              exact parse_input_clique_member_session_wf hwf
                                (fun _ => ⟨hgt, hall_bnd⟩) hcm
                            · rw [ite_eq_right hgt] at hs7
                              cases Result.ok_injective hs7

/-- **Closed-clique creation dispatch through `Kernel.parse.Input.constant`**:
starting from any `SessionCoreWF self` with `self.clique = none`, whenever
`Kernel.parse.Input.constant self v .Definition = .ok (.Ok (), self')` opens a clique
`self'.clique = some cl`, recovers the exact real call chain on `self`:
- `json.Value.field v "all" = .ok (.Ok vAll)` and
  `parse.Input.constant_names self vAll = .ok (.Ok all)` with `1 < all.len` and every handle in
  `all` strictly below `sessionArenaLen self.env.names`;
- `parse.Input.base_decl self v kind = .ok (.Ok d)` (same `self`, since `base_decl` is `&self`);
- `safety ≠ .Safe`;
- `parse.Input.clique_member self d all safety = .ok (.Ok (), self')`;
- `cl.all = all`, `cl.defs.val.length = 1 < cl.all.val.length`, `SessionCoreWF self'`,
  `self.env.written = none → self'.env.written = none`, and safe interruption lookups on `self'`. -/
theorem parse_input_constant_closed_clique_creation_dispatch (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {v : Kernel.json.Value} {cl : Kernel.parse.Clique}
    (hwf : SessionCoreWF self) (hcl0 : self.clique = none)
    (hconst : Kernel.parse.Input.constant self v .Definition = .ok (.Ok (), self'))
    (hcl' : self'.clique = some cl) :
    ∃ (vAll : Kernel.json.Value) (all : alloc.vec.Vec Std.U32)
      (kind : Kernel.env.Kind) (d : Kernel.env.Decl) (safety : Kernel.declaration.Safety),
      Kernel.json.Value.field v (toStr "all") = .ok (.Ok vAll) ∧
      Kernel.parse.Input.constant_names self vAll = .ok (.Ok all) ∧
      1 < all.val.length ∧
      (∀ n ∈ all.val, n.val < sessionArenaLen self.env.names) ∧
      Kernel.parse.Input.base_decl self v kind = .ok (.Ok d) ∧
      safety ≠ .Safe ∧
      Kernel.parse.Input.clique_member self d all safety = .ok (.Ok (), self') ∧
      cl.all = all ∧
      cl.defs.val.length = 1 ∧
      cl.defs.val.length < cl.all.val.length ∧
      SessionCoreWF self' ∧
      (self.env.written = none → self'.env.written = none) ∧
      (∃ (next : Std.U32) (disp : alloc.sync.Arc Str),
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          cl.all (alloc.vec.Vec.len cl.defs) = .ok next ∧
        Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
          self'.env.names (UScalar.cast .Usize next) = .ok disp) := by
  unfold Kernel.parse.Input.constant at hconst
  obtain ⟨s, hs, hconst⟩ := bind_eq_ok hconst
  have hs_res : match s with | .inl c1 => c1 = .Definition | .inr (_, s') => s' = self := by
    dsimp only [lift] at hs; rw [Std.bind_ok] at hs
    obtain ⟨r0, _, hs⟩ := bind_eq_ok hs
    cases r0 with
    | Ok _ => have := Result.ok_injective hs; subst this; rfl
    | Err _ => have := Result.ok_injective hs; subst this; rfl
  cases s with
  | inr p =>
    have := Result.ok_injective hconst; cases this
    dsimp only at hs_res; rw [hs_res, hcl0] at hcl'; cases hcl'
  | inl c1 =>
    dsimp only at hs_res; subst hs_res
    obtain ⟨s1, hs1, hconst⟩ := bind_eq_ok hconst
    cases s1 with
    | inr p =>
      have := Result.ok_injective hconst; cases this
      -- Every `.inr` from `s1` returns `(.Err _, self)`, contradicting `.Ok ()`.
      obtain ⟨r0, _, hs1⟩ := bind_eq_ok hs1
      cases r0 with
      | Err _ => cases Sum.inr.inj (Result.ok_injective hs1)
      | Ok _ =>
        obtain ⟨r1, _, hs1⟩ := bind_eq_ok hs1
        cases r1 with
        | Err _ => cases Sum.inr.inj (Result.ok_injective hs1)
        | Ok _ =>
          obtain ⟨r2, _, hs1⟩ := bind_eq_ok hs1
          cases r2 with
          | Err _ => cases Sum.inr.inj (Result.ok_injective hs1)
          | Ok _ =>
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨b, _, hs1⟩ := bind_eq_ok hs1
            cases b with
            | true => cases Result.ok_injective hs1
            | false =>
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨b1, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
              cases s2 with
              | inl _ => cases Result.ok_injective hs1
              | inr p2 =>
                have hp2 := Sum.inr.inj (Result.ok_injective hs1); subst hp2
                cases b1 with
                | true => cases Result.ok_injective hs2
                | false =>
                  dsimp only [lift] at hs2; rw [Std.bind_ok] at hs2
                  obtain ⟨r3, _, hs2⟩ := bind_eq_ok hs2
                  cases r3 with
                  | Err _ => cases Sum.inr.inj (Result.ok_injective hs2)
                  | Ok _ =>
                    obtain ⟨r4, _, hs2⟩ := bind_eq_ok hs2
                    cases r4 with
                    | Err _ => cases Sum.inr.inj (Result.ok_injective hs2)
                    | Ok _ =>
                      obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                      obtain ⟨r6, _, hs2⟩ := bind_eq_ok hs2
                      cases r6 with
                      | Ok _ => cases Result.ok_injective hs2
                      | Err _ =>
                        obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                        cases Sum.inr.inj (Result.ok_injective hs2)
    | inl p1 =>
      rcases p1 with ⟨c2, kind⟩
      have hc2 : c2 = .Definition := by
        obtain ⟨r0, _, hs1⟩ := bind_eq_ok hs1
        cases r0 with
        | Err _ => cases Result.ok_injective hs1
        | Ok _ =>
          obtain ⟨r1, _, hs1⟩ := bind_eq_ok hs1
          cases r1 with
          | Err _ => cases Result.ok_injective hs1
          | Ok _ =>
            obtain ⟨r2, _, hs1⟩ := bind_eq_ok hs1
            cases r2 with
            | Err _ => cases Result.ok_injective hs1
            | Ok _ =>
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨b, _, hs1⟩ := bind_eq_ok hs1
              cases b with
              | true => exact (Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs1))).1.symm
              | false =>
                obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨s2, _, hs1⟩ := bind_eq_ok hs1
                cases s2 with
                | inr _ => cases Result.ok_injective hs1
                | inl _ => exact (Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs1))).1.symm
      subst hc2
      obtain ⟨b0, hb0, hconst⟩ := bind_eq_ok hconst
      have hb0' : b0 = false := (Result.ok_injective hb0).symm; subst hb0'
      obtain ⟨s2, hs2, hconst⟩ := bind_eq_ok hconst
      have hs2' : s2 = .inl () := (Result.ok_injective hs2).symm; subst hs2'
      obtain ⟨b1, hb1, hconst⟩ := bind_eq_ok hconst
      have hb1' : b1 = false := by
        have : Kernel.parse.Constant.Insts.CoreCmpPartialEqConstant.eq .Definition .Axiom = .ok false := by
          simp [Kernel.parse.Constant.Insts.CoreCmpPartialEqConstant.eq,
            Kernel.parse.Constant.read_discriminant]
        rw [this] at hb1; exact (Result.ok_injective hb1).symm
      subst hb1'
      obtain ⟨s3, hs3, hconst⟩ := bind_eq_ok hconst
      cases s3 with
      | inr p =>
        have := Result.ok_injective hconst; cases this
        obtain ⟨r0, _, hs3⟩ := bind_eq_ok hs3
        cases r0 with
        | Err _ => cases Sum.inr.inj (Result.ok_injective hs3)
        | Ok _ =>
          obtain ⟨r1, _, hs3⟩ := bind_eq_ok hs3
          cases r1 with
          | Ok _ => cases Result.ok_injective hs3
          | Err _ => cases Sum.inr.inj (Result.ok_injective hs3)
      | inl all =>
        obtain ⟨r0, hfieldAll, hs3⟩ := bind_eq_ok hs3
        cases r0 with
        | Err _ => cases Result.ok_injective hs3
        | Ok vAll =>
          obtain ⟨r1, hcn, hs3⟩ := bind_eq_ok hs3
          cases r1 with
          | Err _ => cases Result.ok_injective hs3
          | Ok all0 =>
            have hall0 := Sum.inl.inj (Result.ok_injective hs3); subst all0
            have hall_bnd := parse_input_constant_names_bounded w64
              hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2.1 hcn
            obtain ⟨rdecl, hbase, hconst⟩ := bind_eq_ok hconst
            cases rdecl with
            | Err _ => cases Result.ok_injective hconst
            | Ok d =>
              obtain ⟨b2, hb2, hconst⟩ := bind_eq_ok hconst
              have hb2' : b2 = true := by
                have : Kernel.parse.Constant.Insts.CoreCmpPartialEqConstant.eq .Definition .Definition = .ok true := by
                  simp [Kernel.parse.Constant.Insts.CoreCmpPartialEqConstant.eq,
                    Kernel.parse.Constant.read_discriminant]
                rw [this] at hb2; exact (Result.ok_injective hb2).symm
              subst hb2'
              obtain ⟨s4, hs4, hconst⟩ := bind_eq_ok hconst
              cases s4 with
              | inl p =>
                -- Unreachable because `declaration` preserves `self.clique = none`, contradicting `hcl'`.
                rcases p with ⟨self1, d1⟩
                have hself1_eq : self1 = self := by
                  obtain ⟨r1, _, hs4⟩ := bind_eq_ok hs4
                  cases r1 with
                  | Err _ => cases Result.ok_injective hs4
                  | Ok _ =>
                    obtain ⟨r2, _, hs4⟩ := bind_eq_ok hs4
                    cases r2 with
                    | Err _ => cases Result.ok_injective hs4
                    | Ok _ =>
                      obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                      obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                      obtain ⟨s6, _, hs4⟩ := bind_eq_ok hs4
                      cases s6 with
                      | inr _ => cases Result.ok_injective hs4
                      | inl safety =>
                        rw [hcl0] at hs4
                        dsimp only [core.option.Option.is_some] at hs4
                        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hs4
                        obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                        obtain ⟨s7, _, hs4⟩ := bind_eq_ok hs4
                        cases s7 with
                        | inr _ => cases Result.ok_injective hs4
                        | inl _ =>
                          obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                          cases safety <;>
                            (have := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs4)); exact this.1.symm)
                dsimp only [uncurry] at hconst
                rw [hself1_eq] at hconst
                obtain ⟨b3, _, hconst⟩ := bind_eq_ok hconst
                cases b3 with
                | true =>
                  obtain ⟨_, _, hconst⟩ := bind_eq_ok hconst
                  have hcl_eq := (parse_input_declaration_session_wf hwf hconst).2.1
                  rw [hcl_eq, hcl0] at hcl'; cases hcl'
                | false =>
                  obtain ⟨r1, _, hconst⟩ := bind_eq_ok hconst
                  cases r1 with
                  | Err _ => cases Result.ok_injective hconst
                  | Ok _ =>
                    obtain ⟨r2, _, hconst⟩ := bind_eq_ok hconst
                    cases r2 with
                    | Err _ => cases Result.ok_injective hconst
                    | Ok _ =>
                      obtain ⟨_, _, hconst⟩ := bind_eq_ok hconst
                      have hcl_eq := (parse_input_declaration_session_wf hwf hconst).2.1
                      rw [hcl_eq, hcl0] at hcl'; cases hcl'
              | inr p =>
                have := Result.ok_injective hconst; cases this
                obtain ⟨r1, _, hs4⟩ := bind_eq_ok hs4
                cases r1 with
                | Err _ => cases Sum.inr.inj (Result.ok_injective hs4)
                | Ok _ =>
                  obtain ⟨r2, _, hs4⟩ := bind_eq_ok hs4
                  cases r2 with
                  | Err _ => cases Sum.inr.inj (Result.ok_injective hs4)
                  | Ok _ =>
                    obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                    obtain ⟨b3, _, hs4⟩ := bind_eq_ok hs4
                    obtain ⟨s6, hs6, hs4⟩ := bind_eq_ok hs4
                    cases s6 with
                    | inr p6 =>
                      have hp6 := Sum.inr.inj (Result.ok_injective hs4); subst hp6
                      cases b3 with
                      | true => cases Result.ok_injective hs6
                      | false =>
                        obtain ⟨b4, _, hs6⟩ := bind_eq_ok hs6
                        cases b4 with
                        | true => cases Result.ok_injective hs6
                        | false =>
                          obtain ⟨b5, _, hs6⟩ := bind_eq_ok hs6
                          cases b5 with
                          | true => cases Result.ok_injective hs6
                          | false =>
                            obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
                            cases Sum.inr.inj (Result.ok_injective hs6)
                    | inl safety =>
                      rw [hcl0] at hs4
                      dsimp only [core.option.Option.is_some] at hs4
                      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hs4
                      obtain ⟨b5, hb5, hs4⟩ := bind_eq_ok hs4
                      obtain ⟨s7, hs7, hs4⟩ := bind_eq_ok hs4
                      cases s7 with
                      | inl _ =>
                        obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                        cases safety <;> cases Result.ok_injective hs4
                      | inr p7 =>
                        have hp7 := Sum.inr.inj (Result.ok_injective hs4); subst hp7
                        cases b5 with
                        | true => cases Result.ok_injective hs7
                        | false =>
                          have hunsafe : safety ≠ .Safe := by
                            intro hs_eq; subst hs_eq
                            have := Result.ok_injective hb5; cases this
                          by_cases hgt : alloc.vec.Vec.len all > 1#usize
                          · rw [ite_eq_left hgt] at hs7
                            obtain ⟨⟨r3, self1⟩, hcm, hs7⟩ := bind_eq_ok hs7
                            have heq := Sum.inr.inj (Result.ok_injective hs7); cases heq
                            have ⟨hwf', hwr'⟩ :=
                              parse_input_clique_member_session_wf hwf (fun _ => ⟨hgt, hall_bnd⟩) hcm
                            -- Extract `cl.all = all` and `cl.defs.val.length = 1` from `hcm` with `hcl0`.
                            have hcl_shape : cl.all = all ∧ cl.defs.val.length = 1 := by
                              have hcm' := hcm
                              unfold Kernel.parse.Input.clique_member at hcm'
                              dsimp only [core.option.Option.take] at hcm'
                              rw [hcl0] at hcm'
                              obtain ⟨clique, hcl_init, hcm'⟩ := bind_eq_ok hcm'
                              unfold core.option.Option.unwrap_or_else
                                Kernel.parse.Input.clique_member.closure.Insts.CoreOpsFunctionFnOnceTupleClique
                                Kernel.parse.Input.clique_member.closure.Insts.CoreOpsFunctionFnOnceTupleClique.call_once
                                at hcl_init
                              obtain ⟨v2, hv2, hcl_init⟩ := bind_eq_ok hcl_init
                              have hv2_eq : v2 = all := by
                                unfold alloc.vec.CloneVec.clone at hv2
                                have hspec := Slice.clone_spec (clone := core.clone.CloneU32.clone)
                                  (s := all.slice) (fun _ _ => rfl)
                                cases hcl_m : Slice.clone core.clone.CloneU32.clone all.slice using Result.cases with
                                | ret s' =>
                                  rw [hcl_m] at hv2 hspec
                                  obtain ⟨s_cl, hs_cl, hv2⟩ := bind_eq_ok hv2
                                  have hs_cl' := Result.ok_injective hs_cl; subst hs_cl'
                                  have heqs := (WP.spec_ok s').mp hspec
                                  have hv2' := Result.ok_injective hv2
                                  subst hv2'; rw [← heqs]
                                | vis _ _ => rw [hcl_m] at hv2; simp at hv2
                                | div => rw [hcl_m] at hv2; simp at hv2
                              subst v2
                              have hcl_eq := Result.ok_injective hcl_init; subst hcl_eq
                              obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
                              obtain ⟨bne, _, hcm'⟩ := bind_eq_ok hcm'
                              cases bne with
                              | true =>
                                replace hcm' := ite_true_ok hcm'
                                obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
                                obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
                                obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
                                obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
                                obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
                                obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
                                obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
                                obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
                                cases Result.ok_injective hcm'
                              | false =>
                                replace hcm' := ite_false_ok hcm'
                                split at hcm'
                                · obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
                                  obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
                                  obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
                                  obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
                                  obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
                                  obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
                                  obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
                                  obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
                                  obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
                                  obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
                                  obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
                                  obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
                                  cases Result.ok_injective hcm'
                                · obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
                                  obtain ⟨⟨o2, same⟩, _, hcm'⟩ := bind_eq_ok hcm'
                                  dsimp only [uncurry] at hcm'
                                  cases same with
                                  | false =>
                                    replace hcm' := ite_false_ok hcm'
                                    obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
                                    cases Result.ok_injective hcm'
                                  | true =>
                                    replace hcm' := ite_true_ok hcm'
                                    cases hdk : d.kind with
                                    | Definition value hints =>
                                      rw [hdk] at hcm'
                                      obtain ⟨v1, hv1, hcm'⟩ := bind_eq_ok hcm'
                                      have hv1_len : v1.val.length = 1 := by
                                        rw [vec_push_ok_spec hv1]
                                        simp [alloc.vec.Vec.with_capacity]
                                      have hlt1 : alloc.vec.Vec.len v1 < alloc.vec.Vec.len all := by
                                        change v1.val.length < all.val.length
                                        rw [hv1_len]; exact hgt
                                      rw [ite_eq_left hlt1] at hcm'
                                      have hs1_eq := Result.ok_injective hcm'; cases hs1_eq
                                      have hcl_eq2 := Option.some.inj hcl'; subst hcl_eq2
                                      exact ⟨rfl, hv1_len⟩
                                    | _ => rw [hdk] at hcm'; simp at hcm'
                            obtain ⟨hlt_cl, next, disp, hidx, hdisp⟩ :=
                              session_core_wf_clique_lookup_safe w64 hwf' hcl'
                            exact ⟨vAll, all, kind, d, safety, hfieldAll, hcn, hgt, hall_bnd,
                              hbase, hunsafe, hcm, hcl_shape.1, hcl_shape.2, hlt_cl,
                              hwf', hwr', next, disp, hidx, hdisp⟩
                          · rw [ite_eq_right hgt] at hs7
                            cases Result.ok_injective hs7

/-! ## Section 3: Quotient Packages (`parse.views.display`, `quotient.declare`, `quotient.add`) -/

/-- Normal-return preservation of `SessionCoreWF`, `self.clique`, and `self.env.written`
across `Kernel.parse.views.Input.display`. -/
theorem parse_views_display_session_wf (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} (hwf : SessionCoreWF self) :
    ∀ n res,
      Kernel.parse.views.Input.display self n = .ok res →
      SessionCoreWF res.2 ∧ res.2.clique = self.clique ∧ res.2.env.written = self.env.written := by
  partial_induct Kernel.parse.views.Input.display
  intro _ ih n res hdisp
  dsimp only at hdisp
  obtain ⟨_, _, hdisp⟩ := bind_eq_ok hdisp
  obtain ⟨o1, _, hdisp⟩ := bind_eq_ok hdisp
  cases o1 with
  | some d =>
    have := Result.ok_injective hdisp; subst this; exact ⟨hwf, rfl, rfl⟩
  | none =>
    obtain ⟨_, _, hdisp⟩ := bind_eq_ok hdisp
    obtain ⟨nk1, _, hdisp⟩ := bind_eq_ok hdisp
    cases nk1 with
    | Root =>
      have := Result.ok_injective hdisp; subst this; exact ⟨hwf, rfl, rfl⟩
    | Str pre s =>
      obtain ⟨⟨p, self1⟩, hrec, hdisp⟩ := bind_eq_ok hdisp
      dsimp only [uncurry] at hdisp
      obtain ⟨hwf1, hcl1, hwr1⟩ := ih pre (p, self1) hrec
      by_cases heq : p = pre
      · rw [ite_eq_left heq] at hdisp
        have := Result.ok_injective hdisp; subst this; exact ⟨hwf1, hcl1, hwr1⟩
      · rw [ite_eq_right heq] at hdisp
        dsimp only [lift] at hdisp; rw [Std.bind_ok] at hdisp
        obtain ⟨⟨n1, e1⟩, hstr, hdisp⟩ := bind_eq_ok hdisp
        have := Result.ok_injective hdisp; subst this
        obtain ⟨_, hle, heqL, hn', hk', hni', hcni', hwr'⟩ :=
          env_str_name_session_wf w64 hwf1.1 hwf1.2.1 hwf1.2.2.1 hwf1.2.2.2.1
            hwf1.2.2.2.2.2.2.2.1 hwf1.2.2.2.2.2.2.2.2 hstr
        exact ⟨sessionCoreWF_of_env_step hwf1 hle heqL hn' hk' hni' hcni', hcl1, hwr'.trans hwr1⟩
    | Num pre i =>
      obtain ⟨⟨p, self1⟩, hrec, hdisp⟩ := bind_eq_ok hdisp
      dsimp only [uncurry] at hdisp
      obtain ⟨hwf1, hcl1, hwr1⟩ := ih pre (p, self1) hrec
      by_cases heq : p = pre
      · rw [ite_eq_left heq] at hdisp
        have := Result.ok_injective hdisp; subst this; exact ⟨hwf1, hcl1, hwr1⟩
      · rw [ite_eq_right heq] at hdisp
        obtain ⟨⟨n1, e1⟩, hnum, hdisp⟩ := bind_eq_ok hdisp
        have := Result.ok_injective hdisp; subst this
        obtain ⟨_, hle, heqL, hn', hk', hni', hcni', hwr'⟩ :=
          env_num_name_session_wf w64 hwf1.1 hwf1.2.1 hwf1.2.2.1 hwf1.2.2.2.1
            hwf1.2.2.2.2.2.2.2.1 hwf1.2.2.2.2.2.2.2.2 hnum
        exact ⟨sessionCoreWF_of_env_step hwf1 hle heqL hn' hk' hni' hcni', hcl1, hwr'.trans hwr1⟩

/-- Normal-return preservation of `SessionCoreWF`, `self.clique`, and `self.env.written`
across `Kernel.parse.views.Input.display_name`. -/
theorem parse_views_display_name_session_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {n m : Std.U32}
    (hwf : SessionCoreWF self)
    (h : Kernel.parse.views.Input.display_name self n = .ok (m, self')) :
    SessionCoreWF self' ∧ self'.clique = self.clique ∧ self'.env.written = self.env.written := by
  unfold Kernel.parse.views.Input.display_name at h
  obtain ⟨i, _, h⟩ := bind_eq_ok h
  by_cases h0 : i = 0#usize
  · rw [ite_eq_left h0] at h
    obtain ⟨i1, _, h⟩ := bind_eq_ok h
    by_cases h1 : i1 = 0#usize
    · rw [ite_eq_left h1] at h
      have := Result.ok_injective h; cases this; exact ⟨hwf, rfl, rfl⟩
    · rw [ite_eq_right h1] at h
      exact parse_views_display_session_wf w64 hwf n (m, self') h
  · rw [ite_eq_right h0] at h
    exact parse_views_display_session_wf w64 hwf n (m, self') h

/-- Normal-return preservation of `SessionCoreWF`, `self.clique`, and `self.env.written`
across `Kernel.quotient.prerequisite`. -/
theorem quotient_prerequisite_session_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {text : Str} {n : Std.U32}
    (hwf : SessionCoreWF self)
    (h : Kernel.quotient.prerequisite self text = .ok (n, self')) :
    SessionCoreWF self' ∧ self'.clique = self.clique ∧ self'.env.written = self.env.written := by
  unfold Kernel.quotient.prerequisite at h
  obtain ⟨⟨n0, e1⟩, hname, h⟩ := bind_eq_ok h
  obtain ⟨hle, heqL, hn', hk', hni', hcni', hwr'⟩ :=
    env_name_session_wf w64 hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2.1
      hwf.2.2.2.2.2.2.2.1 hwf.2.2.2.2.2.2.2.2 hname
  have hwf1 := sessionCoreWF_of_env_step hwf hle heqL hn' hk' hni' hcni'
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | false =>
    have := Result.ok_injective h; cases this; exact ⟨hwf1, rfl, hwr'⟩
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have := Result.ok_injective h; cases this; exact ⟨hwf1, rfl, hwr'⟩

private theorem quotient_check_primitive_frameEq {config : Kernel.limits.Config}
    {input input' : Kernel.parse.Input} {d : Kernel.env.Decl} {kind : Str}
    {quot mk : Std.U32} {eq : Option Std.U32}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.quotient.check_primitive config input d kind quot mk eq = .ok (r, input')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.quotient.check_primitive at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨count, _, h⟩ := bind_eq_ok h
  by_cases hne : (alloc.vec.Vec.len d.params != count) = true
  · rw [ite_eq_left hne] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
  · rw [ite_eq_right hne] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨b1, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inr p =>
      have := Result.ok_injective h; subst this
      cases b1 with
      | false => cases Result.ok_injective hs
      | true =>
        obtain ⟨r0, _, hs⟩ := bind_eq_ok hs
        cases r0 with
        | Err _ => have := Sum.inr.inj (Result.ok_injective hs); cases this; exact sessionCoreFrameEq_refl _
        | Ok _ =>
          obtain ⟨⟨d1, b2⟩, _, hs⟩ := bind_eq_ok hs
          dsimp only [uncurry] at hs
          cases b2 with
          | false =>
            replace hs := ite_false_ok hs
            obtain ⟨_, _, hs⟩ := bind_eq_ok hs
            have := Sum.inr.inj (Result.ok_injective hs); cases this; exact sessionCoreFrameEq_refl _
          | true =>
            replace hs := ite_true_ok hs
            by_cases hdu : d1.unsafe_ = true
            · rw [ite_eq_left hdu] at hs
              obtain ⟨_, _, hs⟩ := bind_eq_ok hs
              have := Sum.inr.inj (Result.ok_injective hs); cases this; exact sessionCoreFrameEq_refl _
            · rw [ite_eq_right hdu] at hs
              by_cases hdp : d1.partial = true
              · rw [ite_eq_left hdp] at hs
                obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                have := Sum.inr.inj (Result.ok_injective hs); cases this; exact sessionCoreFrameEq_refl _
              · rw [ite_eq_right hdp] at hs
                cases Result.ok_injective hs
    | inl _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨b3, _, h⟩ := bind_eq_ok h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      cases s1 with
      | inr p =>
        have := Result.ok_injective h; subst this
        cases b3 with
        | false => cases Result.ok_injective hs1
        | true =>
          obtain ⟨r0, _, hs1⟩ := bind_eq_ok hs1
          cases r0 with
          | Err _ => have := Sum.inr.inj (Result.ok_injective hs1); cases this; exact sessionCoreFrameEq_refl _
          | Ok _ =>
            obtain ⟨⟨d1, b4⟩, _, hs1⟩ := bind_eq_ok hs1
            dsimp only [uncurry] at hs1
            cases b4 with
            | false =>
              replace hs1 := ite_false_ok hs1
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              have := Sum.inr.inj (Result.ok_injective hs1); cases this; exact sessionCoreFrameEq_refl _
            | true =>
              replace hs1 := ite_true_ok hs1
              by_cases hdu : d1.unsafe_ = true
              · rw [ite_eq_left hdu] at hs1
                obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                have := Sum.inr.inj (Result.ok_injective hs1); cases this; exact sessionCoreFrameEq_refl _
              · rw [ite_eq_right hdu] at hs1
                by_cases hdp : d1.partial = true
                · rw [ite_eq_left hdp] at hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  have := Sum.inr.inj (Result.ok_injective hs1); cases this; exact sessionCoreFrameEq_refl _
                · rw [ite_eq_right hdp] at hs1
                  cases Result.ok_injective hs1
      | inl _ =>
        obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
        cases s2 with
        | inl _ =>
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          dsimp only [lift] at h; rw [Std.bind_ok] at h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
          have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
        | inr p =>
          have := Result.ok_injective h; subst this
          cases eq with
          | none => cases Result.ok_injective hs2
          | some _ =>
            obtain ⟨r0, _, hs2⟩ := bind_eq_ok hs2
            cases r0 with
            | Err _ => have := Sum.inr.inj (Result.ok_injective hs2); cases this; exact sessionCoreFrameEq_refl _
            | Ok val =>
              dsimp only at hs2
              cases hvk : val.kind with
              | Inductive i2 i3 ctors _ _ nested all _ _ =>
                rw [hvk] at hs2
                dsimp only at hs2
                split at hs2
                · split at hs2
                  · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                    obtain ⟨b4, _, hs2⟩ := bind_eq_ok hs2
                    cases b4 with
                    | true =>
                      obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                      have hin := (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2))).2
                      rw [← hin]; exact sessionCoreFrameEq_refl _
                    | false =>
                      by_cases hn0 : (nested != 0#usize) = true
                      · rw [ite_eq_left hn0] at hs2
                        obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                        have hin := (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2))).2
                        rw [← hin]; exact sessionCoreFrameEq_refl _
                      · rw [ite_eq_right hn0] at hs2
                        by_cases hp1 : (alloc.vec.Vec.len val.params != 1#usize) = true
                        · rw [ite_eq_left hp1] at hs2
                          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                          have hin := (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2))).2
                          rw [← hin]; exact sessionCoreFrameEq_refl _
                        · rw [ite_eq_right hp1] at hs2
                          by_cases hc1 : (alloc.vec.Vec.len ctors != 1#usize) = true
                          · rw [ite_eq_left hc1] at hs2
                            obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                            have hin := (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2))).2
                            rw [← hin]; exact sessionCoreFrameEq_refl _
                          · rw [ite_eq_right hc1] at hs2
                            obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                            obtain ⟨r1, _, hs2⟩ := bind_eq_ok hs2
                            cases r1 with
                            | Err _ =>
                              have hin := (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2))).2
                              rw [← hin]; exact sessionCoreFrameEq_refl _
                            | Ok _ =>
                              obtain ⟨⟨d1, b5⟩, _, hs2⟩ := bind_eq_ok hs2
                              dsimp only [uncurry] at hs2
                              cases b5 with
                              | false =>
                                replace hs2 := ite_false_ok hs2
                                obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                                have hin := (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2))).2
                                rw [← hin]; exact sessionCoreFrameEq_refl _
                              | true =>
                                replace hs2 := ite_true_ok hs2
                                by_cases hvu : val.unsafe_ = true
                                · rw [ite_eq_left hvu] at hs2
                                  obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                                  have hin := (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2))).2
                                  rw [← hin]; exact sessionCoreFrameEq_refl _
                                · rw [ite_eq_right hvu] at hs2
                                  by_cases hvp : val.partial = true
                                  · rw [ite_eq_left hvp] at hs2
                                    obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                                    have hin := (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2))).2
                                    rw [← hin]; exact sessionCoreFrameEq_refl _
                                  · rw [ite_eq_right hvp] at hs2
                                    by_cases hdu : d1.unsafe_ = true
                                    · rw [ite_eq_left hdu] at hs2
                                      obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                                      have hin := (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2))).2
                                      rw [← hin]; exact sessionCoreFrameEq_refl _
                                    · rw [ite_eq_right hdu] at hs2
                                      by_cases hdp : d1.partial = true
                                      · rw [ite_eq_left hdp] at hs2
                                        obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                                        have hin := (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2))).2
                                        rw [← hin]; exact sessionCoreFrameEq_refl _
                                      · rw [ite_eq_right hdp] at hs2
                                        obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                                        obtain ⟨⟨_, _⟩, _, hs2⟩ := bind_eq_ok hs2
                                        dsimp only [uncurry] at hs2
                                        obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                                        obtain ⟨⟨_, _⟩, _, hs2⟩ := bind_eq_ok hs2
                                        obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                                        obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                                        obtain ⟨⟨r2, _⟩, _, hs2⟩ := bind_eq_ok hs2
                                        dsimp only [uncurry] at hs2
                                        obtain ⟨⟨_, _⟩, _, hs2⟩ := bind_eq_ok hs2
                                        cases r2 with
                                        | Ok _ => cases Result.ok_injective hs2
                                        | Err _ =>
                                          have hin := (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2))).2
                                          rw [← hin]; exact sessionCoreFrameEq_refl _
                  · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                    have hin := (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2))).2
                    rw [← hin]; exact sessionCoreFrameEq_refl _
                · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                  have hin := (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2))).2
                  rw [← hin]; exact sessionCoreFrameEq_refl _
              | _ =>
                rw [hvk] at hs2
                obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                have hin := (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2))).2
                rw [← hin]; exact sessionCoreFrameEq_refl _

/-- Normal-return preservation of `SessionCoreWF`, `self.clique`, and `env.written = none`
across `Kernel.quotient.declare`. -/
theorem quotient_declare_session_wf (w64 : System.Platform.numBits = 64)
    {input input' : Kernel.parse.Input} {d : Kernel.env.Decl} {kind : Str}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF input)
    (h : Kernel.quotient.declare input d kind = .ok (r, input')) :
    SessionCoreWF input' ∧ input'.clique = input.clique ∧
    (input.env.written = none → input'.env.written = none) := by
  unfold Kernel.quotient.declare at h
  obtain ⟨r0, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => have := Result.ok_injective h; cases this; exact ⟨hwf, rfl, id⟩
  | Ok _ =>
    obtain ⟨r1, _, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => have := Result.ok_injective h; cases this; exact ⟨hwf, rfl, id⟩
    | Ok _ =>
      obtain ⟨b, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨input1, display⟩, h1, h⟩ := bind_eq_ok h
      have ⟨hwf1, hcl1, hwr1⟩ :
          SessionCoreWF input1 ∧ input1.clique = input.clique ∧ input1.env.written = input.env.written := by
        cases b with
        | false => have := Result.ok_injective h1; cases this; exact ⟨hwf, rfl, rfl⟩
        | true =>
          obtain ⟨⟨_, input2⟩, hdn, h1⟩ := bind_eq_ok h1
          have := Result.ok_injective h1; cases this
          exact parse_views_display_name_session_wf w64 hwf hdn
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      dsimp only [lift] at h; rw [Std.bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      rw [Std.bind_ok] at h
      obtain ⟨b1, _, h⟩ := bind_eq_ok h
      cases b1 with
      | true =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        have := Result.ok_injective h; cases this; exact ⟨hwf1, hcl1, fun hw => hwr1.trans hw⟩
      | false =>
        obtain ⟨b2, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨input2, quot⟩, h2, h⟩ := bind_eq_ok h
        have ⟨hwf2, hcl2, hwr2⟩ :
            SessionCoreWF input2 ∧ input2.clique = input.clique ∧ input2.env.written = input.env.written := by
          cases b2 with
          | true => have := Result.ok_injective h2; cases this; exact ⟨hwf1, hcl1, hwr1⟩
          | false =>
            obtain ⟨⟨_, input3⟩, hpq, h2⟩ := bind_eq_ok h2
            have := Result.ok_injective h2; cases this
            obtain ⟨hwf3, hcl3, hwr3⟩ := quotient_prerequisite_session_wf w64 hwf1 hpq
            exact ⟨hwf3, hcl3.trans hcl1, hwr3.trans hwr1⟩
        obtain ⟨⟨mk1, input3⟩, hmk, h⟩ := bind_eq_ok h
        obtain ⟨hwf3, hcl3, hwr3⟩ := quotient_prerequisite_session_wf w64 hwf2 hmk
        have hcl3' := hcl3.trans hcl2
        have hwr3' := hwr3.trans hwr2
        obtain ⟨b3, _, h⟩ := bind_eq_ok h
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        cases s1 with
        | inr p =>
          have := Result.ok_injective h; subst this
          cases b3 with
          | false => cases Result.ok_injective hs1
          | true =>
            obtain ⟨r2, _, hs1⟩ := bind_eq_ok hs1
            cases r2 with
            | Ok _ => cases Result.ok_injective hs1
            | Err _ => have := Sum.inr.inj (Result.ok_injective hs1); cases this; exact ⟨hwf3, hcl3', fun hw => hwr3'.trans hw⟩
        | inl input4 =>
          dsimp only [] at h
          have hi4 : input4 = input3 := by
            cases b3 with
            | false => exact (Sum.inl.inj (Result.ok_injective hs1)).symm
            | true =>
              obtain ⟨r2, _, hs1⟩ := bind_eq_ok hs1
              cases r2 with
              | Err _ => cases Result.ok_injective hs1
              | Ok _ => exact (Sum.inl.inj (Result.ok_injective hs1)).symm
          rw [hi4] at h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨b5, _, h⟩ := bind_eq_ok h
          obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
          cases s2 with
          | inr p =>
            have := Result.ok_injective h; subst this
            cases b5 with
            | false => cases Result.ok_injective hs2
            | true =>
              obtain ⟨r2, _, hs2⟩ := bind_eq_ok hs2
              cases r2 with
              | Ok _ => cases Result.ok_injective hs2
              | Err _ => have := Sum.inr.inj (Result.ok_injective hs2); cases this; exact ⟨hwf3, hcl3', fun hw => hwr3'.trans hw⟩
          | inl _ =>
            obtain ⟨⟨eq, input5⟩, heq_pre, h⟩ := bind_eq_ok h
            obtain ⟨hwf5, hcl5, hwr5⟩ := quotient_prerequisite_session_wf w64 hwf3 heq_pre
            have hcl5' := hcl5.trans hcl3'
            have hwr5' := hwr5.trans hwr3'
            obtain ⟨r2, _, h⟩ := bind_eq_ok h
            cases r2 with
            | Err _ => have := Result.ok_injective h; cases this; exact ⟨hwf5, hcl5', fun hw => hwr5'.trans hw⟩
            | Ok _ =>
              obtain ⟨o, _, h⟩ := bind_eq_ok h
              obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
              cases s3 with
              | inr p =>
                have := Result.ok_injective h; subst this
                cases o with
                | none => cases Result.ok_injective hs3
                | some _ =>
                  obtain ⟨r3, _, hs3⟩ := bind_eq_ok hs3
                  cases r3 with
                  | Ok _ => cases Result.ok_injective hs3
                  | Err _ => have := Sum.inr.inj (Result.ok_injective hs3); cases this; exact ⟨hwf5, hcl5', fun hw => hwr5'.trans hw⟩
              | inl _ =>
                obtain ⟨l, _, h⟩ := bind_eq_ok h
                obtain ⟨⟨r3, input6⟩, hcp, h⟩ := bind_eq_ok h
                obtain ⟨hwf6, hcl6, hwr6⟩ := sessionCoreWF_of_frameEq hwf5 (quotient_check_primitive_frameEq hcp)
                have hcl6' := hcl6.trans hcl5'
                have hwr6' : input.env.written = none → input6.env.written = none :=
                  fun hw => hwr6 (hwr5'.trans hw)
                cases r3 with
                | Err _ => have := Result.ok_injective h; cases this; exact ⟨hwf6, hcl6', hwr6'⟩
                | Ok _ =>
                  obtain ⟨b6, _, h⟩ := bind_eq_ok h
                  obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
                  cases s4 with
                  | inr p =>
                    have := Result.ok_injective h; subst this
                    cases b6 with
                    | false => cases Result.ok_injective hs4
                    | true =>
                      obtain ⟨b7, _, hs4⟩ := bind_eq_ok hs4
                      cases b7 with
                      | false => cases Result.ok_injective hs4
                      | true =>
                        obtain ⟨r4, _, hs4⟩ := bind_eq_ok hs4
                        cases r4 with
                        | Ok _ => cases Result.ok_injective hs4
                        | Err _ => have := Sum.inr.inj (Result.ok_injective hs4); cases this; exact ⟨hwf6, hcl6', hwr6'⟩
                  | inl input7 =>
                    dsimp only [] at h
                    have hi7 : input7 = input6 := by
                      cases b6 with
                      | false => exact (Sum.inl.inj (Result.ok_injective hs4)).symm
                      | true =>
                        obtain ⟨b7, _, hs4⟩ := bind_eq_ok hs4
                        cases b7 with
                        | false => exact (Sum.inl.inj (Result.ok_injective hs4)).symm
                        | true =>
                          obtain ⟨r4, _, hs4⟩ := bind_eq_ok hs4
                          cases r4 with
                          | Err _ => cases Result.ok_injective hs4
                          | Ok _ => exact (Sum.inl.inj (Result.ok_injective hs4)).symm
                    rw [hi7] at h
                    obtain ⟨⟨r4, t⟩, _, h⟩ := bind_eq_ok h
                    dsimp only [uncurry] at h
                    cases r4 with
                    | Err _ =>
                      have := Result.ok_injective h; cases this
                      exact ⟨session_core_wf_with_terms t hwf6, hcl6', hwr6'⟩
                    | Ok _ =>
                      obtain ⟨hwf7, hcl7, hwr7⟩ :=
                        sessionCoreWF_of_frameEq (session_core_wf_with_terms t hwf6)
                          (insert_decl_frameEq h)
                      exact ⟨hwf7, hcl7.trans hcl6', fun hw => hwr7 (hwr6' hw)⟩

/-- Normal-return preservation of `SessionCoreWF`, `self.clique`, and `env.written = none`
across `Kernel.quotient.add`. -/
theorem quotient_add_session_wf (w64 : System.Platform.numBits = 64)
    {input input' : Kernel.parse.Input} {v : Kernel.json.Value}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF input)
    (h : Kernel.quotient.add input v = .ok (r, input')) :
    SessionCoreWF input' ∧ input'.clique = input.clique ∧
    (input.env.written = none → input'.env.written = none) := by
  unfold Kernel.quotient.add at h
  dsimp only [lift] at h; rw [Std.bind_ok] at h
  obtain ⟨r0, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => have := Result.ok_injective h; cases this; exact ⟨hwf, rfl, id⟩
  | Ok _ =>
    obtain ⟨r1, _, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => have := Result.ok_injective h; cases this; exact ⟨hwf, rfl, id⟩
    | Ok _ =>
      obtain ⟨r2, _, h⟩ := bind_eq_ok h
      cases r2 with
      | Err _ => have := Result.ok_injective h; cases this; exact ⟨hwf, rfl, id⟩
      | Ok _ =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨r3, _, h⟩ := bind_eq_ok h
        cases r3 with
        | Err _ => have := Result.ok_injective h; cases this; exact ⟨hwf, rfl, id⟩
        | Ok _ => exact quotient_declare_session_wf w64 hwf h

/-! ## Section 4: `finish_package`, `record`, `commit_term`, `commit_inner`, `commit`, `general_line` -/

/-- `Kernel.parse.Input.finish_package` only increments `self.count`, preserving `SessionCoreWF`,
`self.clique`, and `self.env.written` identically. -/
theorem parse_input_finish_package_session_wf {self self' : Kernel.parse.Input}
    {result r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (h : Kernel.parse.Input.finish_package self result = .ok (r, self')) :
    SessionCoreWF self' ∧ self'.clique = self.clique ∧ self'.env.written = self.env.written := by
  unfold Kernel.parse.Input.finish_package at h
  cases result with
  | Err _ => have := Result.ok_injective h; cases this; exact ⟨hwf, rfl, rfl⟩
  | Ok _ =>
    dsimp only [lift] at h; rw [Std.bind_ok] at h
    have := Result.ok_injective h; cases this; exact ⟨hwf, rfl, rfl⟩

private theorem parse_input_record_loop_session_wf (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {self : Kernel.parse.Input} {d : Kernel.json.Document} {idx : Std.U32}
    (hwf : SessionCoreWF self) :
    ∀ iter res,
      Kernel.parse.Input.record_loop v iter self d idx = .ok res →
      match res with
      | .inl self' => self' = self
      | .inr (_, self') =>
        SessionCoreWF self' ∧ (self.env.written = none → self'.env.written = none) := by
  partial_induct Kernel.parse.Input.record_loop
  intro _ ih iter res hloop
  dsimp only at hloop
  obtain ⟨⟨o, iter1⟩, _, hloop⟩ := bind_eq_ok hloop
  cases o with
  | none => have := Result.ok_injective hloop; subst this; rfl
  | some p =>
    obtain ⟨o1, _, hloop⟩ := bind_eq_ok hloop
    cases o1 with
    | none => exact ih iter1 res hloop
    | some v1 =>
      obtain ⟨⟨r, self1⟩, hconst, hloop⟩ := bind_eq_ok hloop
      have := Result.ok_injective hloop; subst this
      exact parse_input_constant_session_wf w64 hwf hconst

/-- Normal-return preservation of `SessionCoreWF` across `Kernel.parse.Input.record` for any record
`v`, given an `inductive.add` preservation witness for `v`'s `"inductive"` payload (if present). -/
theorem parse_input_record_session_wf_of_inductive (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {v : Kernel.json.Value}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hind : ∀ v1 r1 s1,
      Kernel.json.Value.get v (toStr "inductive") = .ok (some v1) →
      Kernel.inductive.add self v1 = .ok (r1, s1) →
      SessionCoreWF s1 ∧ (self.env.written = none → s1.env.written = none))
    (hrec : Kernel.parse.Input.record self v = .ok (r, self')) :
    SessionCoreWF self' ∧ (self.env.written = none → self'.env.written = none) := by
  unfold Kernel.parse.Input.record at hrec
  obtain ⟨r0, _, hrec⟩ := bind_eq_ok hrec
  cases r0 with
  | Err _ => have := Result.ok_injective hrec; cases this; exact ⟨hwf, id⟩
  | Ok _ =>
    obtain ⟨b, _, hrec⟩ := bind_eq_ok hrec
    cases b with
    | false =>
      obtain ⟨_, _, hrec⟩ := bind_eq_ok hrec
      have := Result.ok_injective hrec; cases this; exact ⟨hwf, id⟩
    | true =>
      obtain ⟨i, _, hrec⟩ := bind_eq_ok hrec
      by_cases hne : (i != 1#usize) = true
      · rw [ite_eq_left hne] at hrec
        obtain ⟨_, _, hrec⟩ := bind_eq_ok hrec
        have := Result.ok_injective hrec; cases this; exact ⟨hwf, id⟩
      · rw [ite_eq_right hne] at hrec
        obtain ⟨s, hs, hrec⟩ := bind_eq_ok hrec
        cases s with
        | inr p =>
          have := Result.ok_injective hrec; subst this
          cases hcl : self.clique with
          | none => rw [hcl] at hs; cases Result.ok_injective hs
          | some clique =>
            rw [hcl] at hs
            obtain ⟨o, _, hs⟩ := bind_eq_ok hs
            by_cases hn : (core.option.Option.is_none o) = true
            · rw [ite_eq_left hn] at hs
              obtain ⟨_, _, hs⟩ := bind_eq_ok hs
              obtain ⟨_, _, hs⟩ := bind_eq_ok hs
              dsimp only [lift] at hs; rw [Std.bind_ok] at hs
              obtain ⟨_, _, hs⟩ := bind_eq_ok hs
              obtain ⟨_, _, hs⟩ := bind_eq_ok hs
              obtain ⟨_, _, hs⟩ := bind_eq_ok hs
              obtain ⟨_, _, hs⟩ := bind_eq_ok hs
              obtain ⟨_, _, hs⟩ := bind_eq_ok hs
              obtain ⟨_, _, hs⟩ := bind_eq_ok hs
              have := Sum.inr.inj (Result.ok_injective hs); cases this; exact ⟨hwf, id⟩
            · rw [ite_eq_right hn] at hs; cases Result.ok_injective hs
        | inl o =>
          have ho : o = self.clique := by
            cases hcl : self.clique with
            | none => rw [hcl] at hs; exact (Sum.inl.inj (Result.ok_injective hs)).symm
            | some clique =>
              rw [hcl] at hs
              obtain ⟨o0, _, hs⟩ := bind_eq_ok hs
              by_cases hn : (core.option.Option.is_none o0) = true
              · rw [ite_eq_left hn] at hs
                obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                dsimp only [lift] at hs; rw [Std.bind_ok] at hs
                obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                cases Result.ok_injective hs
              · rw [ite_eq_right hn] at hs
                have := (Sum.inl.inj (Result.ok_injective hs)).symm
                exact this
          subst ho
          have hself_o : { self with clique := self.clique } = self := by cases self; rfl
          dsimp only at hrec
          obtain ⟨o1, ho1, hrec⟩ := bind_eq_ok hrec
          cases o1 with
          | some v1 =>
            rw [hself_o] at hrec
            obtain ⟨⟨r1, self1⟩, hadd, hrec⟩ := bind_eq_ok hrec
            obtain ⟨hwf1, hwr1⟩ := hind v1 r1 self1 ho1 hadd
            obtain ⟨hwf2, _, hwr2⟩ := parse_input_finish_package_session_wf hwf1 hrec
            exact ⟨hwf2, fun hw => hwr2.trans (hwr1 hw)⟩
          | none =>
            obtain ⟨o2, _, hrec⟩ := bind_eq_ok hrec
            cases o2 with
            | some v1 =>
              rw [hself_o] at hrec
              obtain ⟨⟨r1, self1⟩, hq, hrec⟩ := bind_eq_ok hrec
              obtain ⟨hwf1, _, hwr1⟩ := quotient_add_session_wf w64 hwf hq
              obtain ⟨hwf2, _, hwr2⟩ := parse_input_finish_package_session_wf hwf1 hrec
              exact ⟨hwf2, fun hw => hwr2.trans (hwr1 hw)⟩
            | none =>
              rw [hself_o] at hrec
              obtain ⟨iter, _, hrec⟩ := bind_eq_ok hrec
              obtain ⟨s1, hs1, hrec⟩ := bind_eq_ok hrec
              have hres := parse_input_record_loop_session_wf w64 hwf iter s1 hs1
              cases s1 with
              | inl self1 =>
                dsimp only [] at hrec
                dsimp only at hres
                rw [hres] at hrec
                obtain ⟨_, _, hrec⟩ := bind_eq_ok hrec
                have := Result.ok_injective hrec; cases this; exact ⟨hwf, id⟩
              | inr p =>
                have := Result.ok_injective hrec; subst this; exact hres

/-- Unconditional normal-return preservation of `SessionCoreWF` across `Kernel.parse.Input.record`
for every non-inductive record (`json.Value.get v "inductive" = .ok none`), covering `quot`,
`axiom`, `def` (including closed-clique creation and open-clique steps), `opaque`, `thm`,
non-objects, wrong-arity objects, interrupted cliques, and unknown record tags. -/
theorem parse_input_record_non_inductive_session_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {v : Kernel.json.Value}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hnoind : Kernel.json.Value.get v (toStr "inductive") = .ok none)
    (hrec : Kernel.parse.Input.record self v = .ok (r, self')) :
    SessionCoreWF self' ∧ (self.env.written = none → self'.env.written = none) :=
  parse_input_record_session_wf_of_inductive w64 hwf
    (fun _ _ _ hget _ => by rw [hnoind] at hget; cases Result.ok_injective hget) hrec

/-- Normal-return preservation of `SessionCoreWF`, `self.clique`, and `self.env.written`
across `Kernel.parse.Input.commit_term`. -/
theorem parse_input_commit_term_session_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {rec : Kernel.ingest.Record}
    {r : core.result.Result (Option Kernel.json.Value) (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (h : Kernel.parse.Input.commit_term self rec = .ok (r, self')) :
    SessionCoreWF self' ∧ self'.clique = self.clique ∧ self'.env.written = self.env.written := by
  unfold Kernel.parse.Input.commit_term at h
  cases rec with
  | Name id pre part =>
    obtain ⟨⟨r1, self1⟩, hn, h⟩ := bind_eq_ok h
    obtain ⟨hwf1, _, hcl1, hwr1, _⟩ := parse_input_name_record_session_wf w64 hwf hn
    cases r1 with
    | Ok _ => have := Result.ok_injective h; cases this; exact ⟨hwf1, hcl1, hwr1⟩
    | Err _ => have := Result.ok_injective h; cases this; exact ⟨hwf1, hcl1, hwr1⟩
  | Level id lvl =>
    obtain ⟨⟨r1, self1⟩, hl, h⟩ := bind_eq_ok h
    obtain ⟨hwf1, henv1, _, _, hcl1, _⟩ := parse_input_level_record_session_wf hwf hl
    cases r1 with
    | Ok _ => have := Result.ok_injective h; cases this; exact ⟨hwf1, hcl1, by rw [henv1]⟩
    | Err _ => have := Result.ok_injective h; cases this; exact ⟨hwf1, hcl1, by rw [henv1]⟩
  | Expr id expr =>
    obtain ⟨⟨r1, self1⟩, he, h⟩ := bind_eq_ok h
    obtain ⟨hwf1, henv1, _, _, hcl1, _⟩ := parse_input_expr_record_session_wf hwf he
    cases r1 with
    | Ok _ => have := Result.ok_injective h; cases this; exact ⟨hwf1, hcl1, by rw [henv1]⟩
    | Err _ => have := Result.ok_injective h; cases this; exact ⟨hwf1, hcl1, by rw [henv1]⟩
  | Other v =>
    have := Result.ok_injective h; cases this; exact ⟨hwf, rfl, rfl⟩

/-- Normal-return preservation of `SessionCoreWF` across `Kernel.parse.Input.commit_inner`
(including `commit_term`, `Terms.checkpoint`, `env.log_writes`, `record`, `env.take_writes`,
`Terms.rewind_nodes`, and `check_kept_handles`), carrying `env.written` separately across the inner
`record` step and preserving `self.env.written = none → self'.env.written = none`. -/
theorem parse_input_commit_inner_session_wf_of_record (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {rec : Kernel.ingest.Record}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hrec_wf : ∀ (s1 s2 : Kernel.parse.Input) (v : Kernel.json.Value) (r1),
      SessionCoreWF s1 →
      rec = .Other v →
      Kernel.parse.Input.record s1 v = .ok (r1, s2) →
      SessionCoreWF s2)
    (h : Kernel.parse.Input.commit_inner self rec = .ok (r, self')) :
    SessionCoreWF self' ∧ (self.env.written = none → self'.env.written = none) := by
  unfold Kernel.parse.Input.commit_inner at h
  obtain ⟨⟨r0, self1⟩, hct, h⟩ := bind_eq_ok h
  obtain ⟨hwf1, _, hwr1⟩ := parse_input_commit_term_session_wf w64 hwf hct
  cases r0 with
  | Err _ =>
    have := Result.ok_injective h; cases this
    exact ⟨hwf1, fun hw => hwr1.trans hw⟩
  | Ok o =>
    cases o with
    | none =>
      have := Result.ok_injective h; cases this
      exact ⟨hwf1, fun hw => hwr1.trans hw⟩
    | some v =>
      have hrec_eq : rec = .Other v := by
        unfold Kernel.parse.Input.commit_term at hct
        cases rec with
        | Other v0 =>
          have := Result.ok_injective hct; cases this; rfl
        | Name _ _ _ =>
          obtain ⟨⟨r1, _⟩, _, hct⟩ := bind_eq_ok hct
          cases r1 <;> cases Result.ok_injective hct
        | Level _ _ =>
          obtain ⟨⟨r1, _⟩, _, hct⟩ := bind_eq_ok hct
          cases r1 <;> cases Result.ok_injective hct
        | Expr _ _ =>
          obtain ⟨⟨r1, _⟩, _, hct⟩ := bind_eq_ok hct
          cases r1 <;> cases Result.ok_injective hct
      obtain ⟨cp, _, h⟩ := bind_eq_ok h
      obtain ⟨eLog, hlog, h⟩ := bind_eq_ok h
      obtain ⟨hwfLog, _, _⟩ := env_log_writes_session_wf hwf1 hlog
      obtain ⟨⟨r1, self2⟩, hrec, h⟩ := bind_eq_ok h
      have hwf2 := hrec_wf { self1 with env := eLog } self2 v r1 hwfLog hrec_eq hrec
      obtain ⟨⟨written, eRest⟩, htake, h⟩ := bind_eq_ok h
      obtain ⟨hwfRest, heRest, _⟩ := env_take_writes_session_wf hwf2 htake
      have hwrRest : eRest.written = none := by rw [heRest]
      cases r1 with
      | Err _ =>
        have := Result.ok_injective h; cases this
        exact ⟨hwfRest, fun _ => hwrRest⟩
      | Ok _ =>
        obtain ⟨t', _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        have := Result.ok_injective h; cases this
        exact ⟨session_core_wf_with_terms t' hwfRest, fun _ => hwrRest⟩

/-- Normal-return preservation of `SessionCoreWF` across `Kernel.parse.Input.commit`
(`transaction_ready`, `commit_inner` including write log and rewind, and `transaction_result`). -/
theorem parse_input_commit_session_wf_of_record (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {rec : Kernel.ingest.Record}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hrec_wf : ∀ (s1 s2 : Kernel.parse.Input) (v : Kernel.json.Value) (r1),
      SessionCoreWF s1 →
      rec = .Other v →
      Kernel.parse.Input.record s1 v = .ok (r1, s2) →
      SessionCoreWF s2)
    (h : Kernel.parse.Input.commit self rec = .ok (r, self')) :
    SessionCoreWF self' ∧ (self.env.written = none → self'.env.written = none) := by
  unfold Kernel.parse.Input.commit at h
  obtain ⟨r0, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => have := Result.ok_injective h; cases this; exact ⟨hwf, id⟩
  | Ok _ =>
    obtain ⟨⟨r1, self1⟩, hci, h⟩ := bind_eq_ok h
    dsimp only [uncurry] at h
    obtain ⟨hwf1, hwr1⟩ := parse_input_commit_inner_session_wf_of_record w64 hwf hrec_wf hci
    cases r1 with
    | Ok x =>
      obtain ⟨htr, _⟩ := (parse_input_transaction_result_session_wf (.Ok x) hwf1).1 x rfl
      rw [htr] at h; have := Result.ok_injective h; cases this
      exact ⟨hwf1, hwr1⟩
    | Err err =>
      obtain ⟨htr, hwf2⟩ := (parse_input_transaction_result_session_wf (.Err err) hwf1).2 err rfl
      rw [htr] at h; have := Result.ok_injective h; cases this
      exact ⟨hwf2, hwr1⟩

/-- Direct non-inductive corollary for `Kernel.parse.Input.commit_inner`: covers every `Name`,
`Level`, `Expr`, and non-inductive `Other` record (`quot`, `axiom`, `def`, `opaque`, `thm`, and
invalid/unhandled records) through `log_writes`, `record`, `take_writes`, `rewind_nodes`, and
`check_kept_handles`. -/
theorem parse_input_commit_inner_non_inductive_session_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {rec : Kernel.ingest.Record}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hnoind : ∀ v, rec = .Other v → Kernel.json.Value.get v (toStr "inductive") = .ok none)
    (h : Kernel.parse.Input.commit_inner self rec = .ok (r, self')) :
    SessionCoreWF self' ∧ (self.env.written = none → self'.env.written = none) :=
  parse_input_commit_inner_session_wf_of_record w64 hwf
    (fun _ _ v _ hwf1 hrec hr =>
      (parse_input_record_non_inductive_session_wf w64 hwf1 (hnoind v hrec) hr).1) h

/-- Direct non-inductive corollary for `Kernel.parse.Input.commit`. -/
theorem parse_input_commit_non_inductive_session_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {rec : Kernel.ingest.Record}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hnoind : ∀ v, rec = .Other v → Kernel.json.Value.get v (toStr "inductive") = .ok none)
    (h : Kernel.parse.Input.commit self rec = .ok (r, self')) :
    SessionCoreWF self' ∧ (self.env.written = none → self'.env.written = none) :=
  parse_input_commit_session_wf_of_record w64 hwf
    (fun _ _ v _ hwf1 hrec hr =>
      (parse_input_record_non_inductive_session_wf w64 hwf1 (hnoind v hrec) hr).1) h

/-- Normal-return preservation of `SessionCoreWF` across `Kernel.parse.Input.general_line`
(UTF-8 decode, `ingest.decode`, metadata header line, and `commit` with write log and rewind). -/
theorem parse_input_general_line_session_wf_of_record (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {doc doc' : Kernel.json.Document} {first : Bool}
    {line : Slice Std.U8}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hrec_wf : ∀ (s1 s2 : Kernel.parse.Input) (v : Kernel.json.Value) (r1),
      SessionCoreWF s1 →
      Kernel.parse.Input.record s1 v = .ok (r1, s2) →
      SessionCoreWF s2)
    (h : Kernel.parse.Input.general_line self doc first line = .ok (r, self', doc')) :
    SessionCoreWF self' ∧ (self.env.written = none → self'.env.written = none) := by
  unfold Kernel.parse.Input.general_line at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨r1, _, h⟩ := bind_eq_ok h
  cases r1 with
  | Err _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have := Result.ok_injective h; cases this; exact ⟨hwf, id⟩
  | Ok _ =>
    obtain ⟨⟨r2, doc1⟩, _, h⟩ := bind_eq_ok h
    cases r2 with
    | Err _ => have := Result.ok_injective h; cases this; exact ⟨hwf, id⟩
    | Ok rec =>
      cases first with
      | true =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        have := Result.ok_injective h; cases this; exact ⟨hwf, id⟩
      | false =>
        obtain ⟨⟨r3, self1⟩, hcom, h⟩ := bind_eq_ok h
        have := Result.ok_injective h; cases this
        exact parse_input_commit_session_wf_of_record w64 hwf
          (fun s1 s2 v r1 hwf1 _ hr => hrec_wf s1 s2 v r1 hwf1 hr) hcom

/-! ## Section 5: Compact-On CLI Clique Creation and Interruption Witness -/

private theorem u32_max_eq_sd : U32.max = 2 ^ 32 - 1 := by
  simp [U32.max, U32.numBits, UScalarTy.U32_numBits_eq]

private theorem usize_max_eq_sd (w64 : System.Platform.numBits = 64) :
    Usize.max = 2 ^ 64 - 1 := by
  simp [Usize.max, Usize.numBits, w64]

private theorem toStr_bytes_eq_sd (s : String) (h : s.toByteArray.size ≤ 64) :
    (toStr s).val = bytesOfChars s.toList :=
  toStr_val s (by rw [u32_max_eq_sd]; omega)

private theorem str_eq_toStr_decide_sd (a b : String)
    (ha : a.toByteArray.size ≤ 64) (hb : b.toByteArray.size ≤ 64) :
    Str.Insts.CoreCmpPartialEqStr.eq (toStr a) (toStr b) =
      .ok (decide (a = b)) := by
  have heq : Str.Insts.CoreCmpPartialEqStr.eq (toStr a) (toStr b) =
      .ok (decide (toStr a = toStr b)) := rfl
  rw [heq]
  congr 1
  rw [decide_eq_decide]
  rw [str_eq_iff_val_eq, toStr_bytes_eq_sd a ha, toStr_bytes_eq_sd b hb]
  constructor
  · intro h
    have hcs := bytesOfChars_inj h
    exact String.ext hcs
  · intro h; subst h; rfl

private theorem vec_index_usize_ok_sd {T : Type _} (v : alloc.vec.Vec T) (i : Std.Usize)
    (hlt : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = .ok (v.val[i.val]'hlt) := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]
  simp [hlt]

private theorem list_anyM_ne_zip_self_sd (xs : List Std.U32) :
    List.anyM (fun p : Std.U32 × Std.U32 => core.cmp.PartialEqU32.ne p.1 p.2) (xs.zip xs) =
      .ok false := by
  induction xs with
  | nil => simp [List.zip, List.anyM_nil]; rfl
  | cons x rest ih =>
    rw [List.zip_cons_cons, List.anyM_cons]
    have hne : core.cmp.PartialEqU32.ne x x = .ok false := by simp
    rw [hne]
    exact (Std.bind_ok false _).trans ih

private theorem vec_partialEq_u32_ne_self_sd (v : alloc.vec.Vec Std.U32) :
    alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32 v v = .ok false := by
  unfold alloc.vec.partial_eq.PartialEqVec.ne
  simp only [↓reduceIte]
  exact list_anyM_ne_zip_self_sd v.val

private theorem vec_push_ok_of_lt_sd {T : Type _} (v : alloc.vec.Vec T) (x : T)
    (hlt : v.val.length < Usize.max) :
    ∃ v', alloc.vec.Vec.push v x = .ok v' ∧ v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push
  have hcond : (decide (v.val.length + 1 ≤ U32.max) || decide (v.val.length + 1 ≤ Usize.max)) = true := by
    simp [show v.val.length + 1 ≤ Usize.max by omega]
  simp only [hcond]
  exact ⟨_, rfl, by simp [alloc.vec.Vec.from_val, List.concat_eq_append]⟩

private theorem vec_clone_u32_sd (v : alloc.vec.Vec Std.U32) :
    alloc.vec.CloneVec.clone core.clone.CloneU32 v = .ok v := by
  unfold alloc.vec.CloneVec.clone
  have hspec := Slice.clone_spec (clone := core.clone.CloneU32.clone)
    (s := v.slice) (fun _ _ => rfl)
  cases h : Slice.clone core.clone.CloneU32.clone v.slice using Result.cases with
  | ret s' =>
    rw [h] at hspec
    have heq := (WP.spec_ok s').mp hspec
    rw [← heq]
    simp
  | vis _ _ => rw [h] at hspec; simp at hspec
  | div => rw [h] at hspec; simp at hspec

/-- Concrete reduction of `Kernel.parse.Input.record` for a single-key `"def"` object when
`self.root = false` and `self.clique = none`: dispatches directly to
`Kernel.parse.Input.constant self vDef .Definition`. -/
theorem parse_input_record_def_eq_constant (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} (hroot : self.root = false) (hcl0 : self.clique = none)
    {vWrap vDef : Kernel.json.Value}
    (hwrap : ObjectMembersWF vWrap [("def", vDef)]) :
    Kernel.parse.Input.record self vWrap = Kernel.parse.Input.constant self vDef .Definition := by
  have hisobj : Kernel.json.Value.is_object vWrap = .ok true :=
    json_value_is_object_of_object w64 hwrap
  have hlen1 : Kernel.json.Value.len vWrap = .ok 1#usize := by
    obtain ⟨n, hn, hnv⟩ := json_value_len_of_object w64 hwrap
    exact (UScalar.eq_of_val_eq (by simpa using hnv) : n = 1#usize) ▸ hn
  have hget_ind : Kernel.json.Value.get vWrap (toStr "inductive") = .ok none := by
    have h := json_value_get_object_toStr w64 hwrap "inductive" (by rw [u32_max_eq_sd]; decide)
    simpa using h
  have hget_quot : Kernel.json.Value.get vWrap (toStr "quot") = .ok none := by
    have h := json_value_get_object_toStr w64 hwrap "quot" (by rw [u32_max_eq_sd]; decide)
    simpa using h
  have hget_ax : Kernel.json.Value.get vWrap (toStr "axiom") = .ok none := by
    have h := json_value_get_object_toStr w64 hwrap "axiom" (by rw [u32_max_eq_sd]; decide)
    simpa using h
  have hget_def : Kernel.json.Value.get vWrap (toStr "def") = .ok (some vDef) := by
    have h := json_value_get_object_toStr w64 hwrap "def" (by rw [u32_max_eq_sd]; decide)
    simpa using h
  have hself_cl : { self with clique := none, root := false } = self := by
    cases self; cases hcl0; cases hroot; rfl
  have hvw_eq : { vWrap with doc := vWrap.doc, index := vWrap.index } = vWrap := by cases vWrap; rfl
  unfold Kernel.parse.Input.record Kernel.parse.Input.ensure_reads
  rw [hroot, ite_eq_right Bool.false_ne_true, Std.bind_ok]
  dsimp only
  rw [hisobj, Std.bind_ok, ite_eq_left rfl, hlen1, Std.bind_ok]
  have hne1 : ¬ ((1#usize != 1#usize) = true) := by decide
  rw [ite_eq_right hne1, hcl0, Std.bind_ok]
  dsimp only
  rw [hget_ind, Std.bind_ok]
  dsimp only
  rw [hget_quot, Std.bind_ok]
  dsimp only
  unfold Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
  dsimp only [Array.make]
  rw [Std.bind_ok, Array.from_val, hself_cl, Kernel.parse.Input.record_loop.eq_def]
  simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
    StdModel.arrayIterator, StdModel.arrayNext, Std.bind_ok, uncurry]
  rw [hvw_eq, hget_ax, Std.bind_ok]
  rw [Kernel.parse.Input.record_loop.eq_def]
  simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
    StdModel.arrayIterator, StdModel.arrayNext, Std.bind_ok, uncurry]
  rw [hvw_eq, hget_def, Std.bind_ok, Std.bind_assoc]
  trans (Std.bind (Kernel.parse.Input.constant self vDef .Definition) Result.ok)
  · congr 1
    funext ⟨r, s'⟩
    simp only [uncurry, Std.bind_ok]
  · exact Std.bind_pure _

private theorem clique_member_create_partial_step_sd (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} (hcl : self.clique = none)
    {all : alloc.vec.Vec Std.U32} (hlen : 1 < all.val.length)
    {d : Kernel.env.Decl} {val : Std.U32} {hints : Kernel.env.Hints}
    (hkind : d.kind = .Definition val hints)
    (hname : d.name = all.val[0]'(by omega)) :
    ∃ (defs1 : alloc.vec.Vec Kernel.declaration.MutualDefinition),
      defs1.val = [{ signature := { «name» := d.name, params := d.params, ty := d.ty },
                     value := val, hints }] ∧
      Kernel.parse.Input.clique_member self d all .Partial =
        .ok (.Ok (), { self with clique := some { all, safety := .Partial, defs := defs1 } }) := by
  have h0_lt : (0#usize).val < all.val.length := by change 0 < all.val.length; omega
  have hidx0 := vec_index_usize_ok_sd all 0#usize h0_lt
  have hne_all := vec_partialEq_u32_ne_self_sd all
  have hd_eq : (d.name != all.val[(0#usize).val]'h0_lt) = false := by
    rw [hname]; exact bne_self_eq_false _
  have hlt_max : (alloc.vec.Vec.with_capacity Kernel.declaration.MutualDefinition
      (alloc.vec.Vec.len all)).val.length < Usize.max := by
    rw [usize_max_eq_sd w64]; simp [alloc.vec.Vec.with_capacity]
  let md : Kernel.declaration.MutualDefinition :=
    { signature := { «name» := d.name, params := d.params, ty := d.ty }, value := val, hints }
  obtain ⟨defs1, hpush, hdefs1_raw⟩ :=
    vec_push_ok_of_lt_sd
      (alloc.vec.Vec.with_capacity Kernel.declaration.MutualDefinition (alloc.vec.Vec.len all))
      md hlt_max
  have hdefs1 : defs1.val = [md] := by
    simpa [alloc.vec.Vec.with_capacity] using hdefs1_raw
  have hlt1 : alloc.vec.Vec.len defs1 < alloc.vec.Vec.len all := by
    change defs1.val.length < all.val.length; rw [hdefs1]; exact hlen
  refine ⟨defs1, hdefs1, ?_⟩
  unfold Kernel.parse.Input.clique_member
  dsimp only [core.option.Option.take]
  rw [hcl]
  unfold core.option.Option.unwrap_or_else
    Kernel.parse.Input.clique_member.closure.Insts.CoreOpsFunctionFnOnceTupleClique
    Kernel.parse.Input.clique_member.closure.Insts.CoreOpsFunctionFnOnceTupleClique.call_once
  have hcl_ok :
      (do
        let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU32 all
        Result.ok ({ all := v2, safety := Kernel.declaration.Safety.Partial, defs := alloc.vec.Vec.with_capacity Kernel.declaration.MutualDefinition (alloc.vec.Vec.len all) } : Kernel.parse.Clique)) =
      Result.ok { all, safety := Kernel.declaration.Safety.Partial, defs := alloc.vec.Vec.with_capacity Kernel.declaration.MutualDefinition (alloc.vec.Vec.len all) } := by
    rw [vec_clone_u32_sd, Std.bind_ok]
  refine (congrArg (fun m => Std.bind m _) hcl_ok).trans ((Std.bind_ok _ _).trans ?_)
  have hlen0 : alloc.vec.Vec.len
      (alloc.vec.Vec.with_capacity Kernel.declaration.MutualDefinition (alloc.vec.Vec.len all)) =
      0#usize := UScalar.eq_of_val_eq (by simp [alloc.vec.Vec.with_capacity])
  rw [hlen0, hidx0, Std.bind_ok, hne_all, Std.bind_ok, ite_eq_right Bool.false_ne_true,
    hd_eq, ite_eq_right Bool.false_ne_true]
  cases d; dsimp only at hkind; subst hkind
  refine (Std.bind_ok _ _).trans ((Std.bind_ok ((none : Option Kernel.parse.Clique), true) _).trans ?_)
  refine (congrArg (fun m => Std.bind m _) hpush).trans ((Std.bind_ok defs1 _).trans ?_)
  rw [ite_eq_left hlt1]

/-- Concrete closed-clique creation execution through real `Kernel.parse.Input.constant` for a
`"def"` object with `hints = "abbrev"`, `safety = "partial"`, and `1 < all.val.length` starting
from `self.clique = none`. -/
theorem parse_input_constant_create_partial_clique (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} (hcl0 : self.clique = none)
    {vDef vName vLp vTy vVal vHints vSafety vAll : Kernel.json.Value}
    (hdef : ObjectMembersWF vDef
      [("name", vName), ("levelParams", vLp), ("type", vTy), ("value", vVal),
       ("hints", vHints), ("safety", vSafety), ("all", vAll)])
    {val0 : Std.U32} (hexpr : Kernel.parse.Input.expr self vVal = .ok (.Ok val0))
    {cowH : Kernel.alloc.borrow.Cow Str String}
    (hhints : Kernel.json.Value.as_str vHints = .ok (.Ok cowH))
    (hderefH : alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref
      Kernel.Str.Insts.AllocBorrowToOwnedString cowH = .ok (toStr "abbrev"))
    {cowS : Kernel.alloc.borrow.Cow Str String}
    (hsafety : Kernel.json.Value.as_str vSafety = .ok (.Ok cowS))
    (hderefS : alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref
      Kernel.Str.Insts.AllocBorrowToOwnedString cowS = .ok (toStr "partial"))
    {all : alloc.vec.Vec Std.U32}
    (hcn : Kernel.parse.Input.constant_names self vAll = .ok (.Ok all))
    (hlen : 1 < all.val.length)
    {d0 : Kernel.env.Decl}
    (hbase : Kernel.parse.Input.base_decl self vDef (.Definition val0 .Abbrev) = .ok (.Ok d0))
    (hkind : d0.kind = .Definition val0 .Abbrev)
    (hname : d0.name = all.val[0]'(by omega)) :
    ∃ (defs1 : alloc.vec.Vec Kernel.declaration.MutualDefinition),
      defs1.val = [{ signature := { «name» := d0.name, params := d0.params, ty := d0.ty },
                     value := val0, hints := .Abbrev }] ∧
      Kernel.parse.Input.constant self vDef .Definition =
        .ok (.Ok (), { self with clique := some { all, safety := .Partial, defs := defs1 } }) := by
  have hexact : Kernel.ingest.exactly vDef
      (Array.to_slice (Array.make 7#usize
        [toStr "name", toStr "levelParams", toStr "type", toStr "value",
         toStr "hints", toStr "safety", toStr "all"])) = .ok (.Ok vDef) := by
    let ks : List String := ["name", "levelParams", "type", "value", "hints", "safety", "all"]
    have hspec := (ingest_exactly_object_spec w64 hdef
      (Array.to_slice (Array.make 7#usize
        [toStr "name", toStr "levelParams", toStr "type", toStr "value",
         toStr "hints", toStr "safety", toStr "all"])) ks rfl (by
        intro p hp
        rcases p with _ | _ | _ | _ | _ | _ | _ | p
        · exact toStr_bytes_eq_sd "name" (by decide)
        · exact toStr_bytes_eq_sd "levelParams" (by decide)
        · exact toStr_bytes_eq_sd "type" (by decide)
        · exact toStr_bytes_eq_sd "value" (by decide)
        · exact toStr_bytes_eq_sd "hints" (by decide)
        · exact toStr_bytes_eq_sd "safety" (by decide)
        · exact toStr_bytes_eq_sd "all" (by decide)
        · change p + 7 < 7 at hp; exact absurd hp (by omega))).1
    refine hspec ⟨rfl, ?_⟩
    intro k hk
    simp only [ks, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨vName, by simp⟩
    · exact ⟨vLp, by simp⟩
    · exact ⟨vTy, by simp⟩
    · exact ⟨vVal, by simp⟩
    · exact ⟨vHints, by simp⟩
    · exact ⟨vSafety, by simp⟩
    · exact ⟨vAll, by simp⟩
  have hf_val : Kernel.json.Value.field vDef (toStr "value") = .ok (.Ok vVal) :=
    json_value_field_of_get_some (by
      have h := json_value_get_object_toStr w64 hdef "value" (by rw [u32_max_eq_sd]; decide)
      simpa using h)
  have hf_hints : Kernel.json.Value.field vDef (toStr "hints") = .ok (.Ok vHints) :=
    json_value_field_of_get_some (by
      have h := json_value_get_object_toStr w64 hdef "hints" (by rw [u32_max_eq_sd]; decide)
      simpa using h)
  have hf_all : Kernel.json.Value.field vDef (toStr "all") = .ok (.Ok vAll) :=
    json_value_field_of_get_some (by
      have h := json_value_get_object_toStr w64 hdef "all" (by rw [u32_max_eq_sd]; decide)
      simpa using h)
  have hf_safety : Kernel.json.Value.field vDef (toStr "safety") = .ok (.Ok vSafety) :=
    json_value_field_of_get_some (by
      have h := json_value_get_object_toStr w64 hdef "safety" (by rw [u32_max_eq_sd]; decide)
      simpa using h)
  have heq_abbrev : Str.Insts.CoreCmpPartialEqStr.eq (toStr "abbrev") (toStr "abbrev") =
      .ok true := by
    simpa using str_eq_toStr_decide_sd "abbrev" "abbrev" (by decide) (by decide)
  have heq_ps : Str.Insts.CoreCmpPartialEqStr.eq (toStr "partial") (toStr "safe") =
      .ok false := by
    simpa using str_eq_toStr_decide_sd "partial" "safe" (by decide) (by decide)
  have heq_pu : Str.Insts.CoreCmpPartialEqStr.eq (toStr "partial") (toStr "unsafe") =
      .ok false := by
    simpa using str_eq_toStr_decide_sd "partial" "unsafe" (by decide) (by decide)
  have heq_pp : Str.Insts.CoreCmpPartialEqStr.eq (toStr "partial") (toStr "partial") =
      .ok true := by
    simpa using str_eq_toStr_decide_sd "partial" "partial" (by decide) (by decide)
  have hdef_ne_ax : Kernel.parse.Constant.Insts.CoreCmpPartialEqConstant.eq .Definition .Axiom =
      .ok false := by
    simp [Kernel.parse.Constant.Insts.CoreCmpPartialEqConstant.eq,
      Kernel.parse.Constant.read_discriminant]
  have hdef_eq_def : Kernel.parse.Constant.Insts.CoreCmpPartialEqConstant.eq .Definition .Definition =
      .ok true := by
    simp [Kernel.parse.Constant.Insts.CoreCmpPartialEqConstant.eq,
      Kernel.parse.Constant.read_discriminant]
  obtain ⟨defs1, hdefs1, hcm⟩ :=
    clique_member_create_partial_step_sd w64 hcl0 hlen hkind hname
  refine ⟨defs1, hdefs1, ?_⟩
  unfold Kernel.parse.Input.constant
  dsimp only [lift]
  rw [Std.bind_ok, hexact, Std.bind_ok]
  dsimp only
  rw [Std.bind_ok]
  dsimp only
  rw [hf_val, Std.bind_ok]
  dsimp only
  rw [hexpr, Std.bind_ok]
  dsimp only
  rw [hf_hints, Std.bind_ok]
  dsimp only
  rw [hhints, Std.bind_ok]
  unfold core.result.Result.ok
  dsimp only
  rw [Std.bind_ok]
  unfold core.option.Option.as_deref
  dsimp only
  rw [hderefH, Std.bind_ok, Std.bind_ok]
  unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqShared
    core.cmp.impls.PartialEqShared.eq Kernel.Str.Insts.CoreCmpPartialEqStr
  dsimp only
  rw [heq_abbrev, Std.bind_ok, ite_eq_left rfl, Std.bind_ok]
  dsimp only [uncurry]
  rw [Std.bind_ok, ite_eq_right Bool.false_ne_true, Std.bind_ok]
  dsimp only
  rw [hdef_ne_ax, Std.bind_ok, ite_eq_right Bool.false_ne_true, hf_all, Std.bind_ok]
  dsimp only
  rw [hcn, Std.bind_ok]
  dsimp only
  rw [Std.bind_ok]
  dsimp only
  rw [hbase, Std.bind_ok]
  dsimp only
  rw [hdef_eq_def, Std.bind_ok, ite_eq_left rfl, hf_safety, Std.bind_ok]
  dsimp only
  rw [hsafety, Std.bind_ok]
  dsimp only
  rw [hderefS, Std.bind_ok, heq_ps, Std.bind_ok, ite_eq_right Bool.false_ne_true,
    heq_pu, Std.bind_ok, ite_eq_right Bool.false_ne_true, heq_pp, Std.bind_ok,
    ite_eq_left rfl, Std.bind_ok]
  dsimp only
  rw [hcl0]
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    Std.bind_ok]
  have hgt1 : alloc.vec.Vec.len all > 1#usize := hlen
  rw [ite_eq_left hgt1, hcm, Std.bind_ok]
  dsimp only [uncurry]
  rw [Std.bind_ok, Std.bind_ok]

private def implNamesLoopWithEnv (self : Kernel.parse.Input) (e' : Kernel.env.Environment)
    (iter : Kernel.json.Elements) (acc : alloc.vec.Vec Std.U32)
    (res : Sum (alloc.vec.Vec Std.U32 × Kernel.json.Elements)
      (core.result.Result (alloc.vec.Vec Std.U32) (Kernel.error_ast.Error Kernel.error.Diagnostic))) : Prop :=
  Kernel.parse.Input.impl.names_loop iter { self with env := e' } acc = .ok res

private theorem parse_input_impl_names_loop_with_env_ok (self : Kernel.parse.Input)
    (e' : Kernel.env.Environment) :
    ∀ iter acc res,
      Kernel.parse.Input.impl.names_loop iter self acc = .ok res →
      implNamesLoopWithEnv self e' iter acc res := by
  partial_induct Kernel.parse.Input.impl.names_loop
  intro _ ih iter acc res hloop
  dsimp only at hloop
  unfold implNamesLoopWithEnv
  rw [Kernel.parse.Input.impl.names_loop.eq_def]
  obtain ⟨⟨o, iter1⟩, hnext, hloop⟩ := bind_eq_ok hloop
  dsimp only [uncurry] at hloop
  rw [hnext, Std.bind_ok]
  dsimp only [uncurry]
  cases o with
  | none => exact hloop
  | some elem =>
    dsimp only at hloop ⊢
    obtain ⟨r, hr, hloop⟩ := bind_eq_ok hloop
    have hr' : Kernel.parse.Input.name { self with env := e' } elem = .ok r := hr
    rw [hr', Std.bind_ok]
    cases r with
    | Err _ => exact hloop
    | Ok val =>
      dsimp only at hloop ⊢
      obtain ⟨acc1, hpush, hloop⟩ := bind_eq_ok hloop
      rw [hpush, Std.bind_ok]
      exact ih iter1 acc1 res hloop

private theorem parse_input_impl_names_with_env_ok {self : Kernel.parse.Input}
    (e' : Kernel.env.Environment) {u : Kernel.json.Value}
    {r : core.result.Result (alloc.vec.Vec Std.U32) (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.impl.names self u = .ok r) :
    Kernel.parse.Input.impl.names { self with env := e' } u = .ok r := by
  unfold Kernel.parse.Input.impl.names at h ⊢
  obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
  rw [hr0, Std.bind_ok]
  cases r0 with
  | Err _ => exact h
  | Ok _ =>
    dsimp only at h ⊢
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    rw [parse_input_impl_names_loop_with_env_ok self e' _ _ _ hs, Std.bind_ok]
    exact h

private def constantNamesLoopWithEnv (self : Kernel.parse.Input) (e' : Kernel.env.Environment)
    (names : alloc.vec.Vec Std.U32) (i : Std.Usize) (res : alloc.vec.Vec Std.U32) : Prop :=
  Kernel.parse.Input.constant_names_loop { self with env := e' } names i = .ok res

private theorem parse_input_constant_names_loop_with_env_ok (self : Kernel.parse.Input)
    (e' : Kernel.env.Environment) :
    ∀ names i res,
      Kernel.parse.Input.constant_names_loop self names i = .ok res →
      constantNamesLoopWithEnv self e' names i res := by
  partial_induct Kernel.parse.Input.constant_names_loop
  intro _ ih names i res hloop
  dsimp only at hloop
  unfold constantNamesLoopWithEnv
  rw [Kernel.parse.Input.constant_names_loop.eq_def]
  by_cases hlt : i < alloc.vec.Vec.len names
  · rw [ite_eq_left hlt] at hloop ⊢
    obtain ⟨i2, hi2, hloop⟩ := bind_eq_ok hloop
    rw [hi2, Std.bind_ok]
    obtain ⟨i3, hi3, hloop⟩ := bind_eq_ok hloop
    have hi3' : Kernel.parse.views.Input.visible_constant { self with env := e' } i2 = .ok i3 := hi3
    rw [hi3', Std.bind_ok]
    obtain ⟨⟨_, back⟩, hmut, hloop⟩ := bind_eq_ok hloop
    dsimp only [uncurry] at hloop
    rw [hmut, Std.bind_ok]
    dsimp only [uncurry]
    dsimp only [lift] at hloop ⊢
    rw [Std.bind_ok] at hloop ⊢
    exact ih (back i3) _ res hloop
  · rw [ite_eq_right hlt] at hloop ⊢
    exact hloop

private theorem parse_input_constant_names_with_env_ok {self : Kernel.parse.Input}
    (e' : Kernel.env.Environment) {u : Kernel.json.Value}
    {r : core.result.Result (alloc.vec.Vec Std.U32) (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.constant_names self u = .ok r) :
    Kernel.parse.Input.constant_names { self with env := e' } u = .ok r := by
  unfold Kernel.parse.Input.constant_names at h ⊢
  obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
  rw [parse_input_impl_names_with_env_ok e' hr0, Std.bind_ok]
  cases r0 with
  | Err _ => exact h
  | Ok val =>
    dsimp only at h ⊢
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    rw [parse_input_constant_names_loop_with_env_ok self e' val 0#usize v1 hv1, Std.bind_ok]
    exact h

private theorem parse_input_base_decl_with_env_ok {self : Kernel.parse.Input}
    (e' : Kernel.env.Environment) {v : Kernel.json.Value} {kind : Kernel.env.Kind}
    {d : Kernel.env.Decl}
    (h : Kernel.parse.Input.base_decl self v kind = .ok (.Ok d)) :
    Kernel.parse.Input.base_decl { self with env := e' } v kind = .ok (.Ok d) := by
  have hcname_eq : ∀ u, Kernel.parse.Input.constant_name { self with env := e' } u =
      Kernel.parse.Input.constant_name self u := fun _ => rfl
  have hexpr_eq : ∀ u, Kernel.parse.Input.expr { self with env := e' } u =
      Kernel.parse.Input.expr self u := fun _ => rfl
  unfold Kernel.parse.Input.base_decl at h ⊢
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  rw [hr, Std.bind_ok]
  cases r with
  | Err _ => cases Result.ok_injective h
  | Ok v1 =>
    dsimp only at h ⊢
    obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
    rw [parse_input_impl_names_with_env_ok e' hr1, Std.bind_ok]
    cases r1 with
    | Err _ => cases Result.ok_injective h
    | Ok val =>
      dsimp only at h ⊢
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      rw [hb, Std.bind_ok]
      cases b with
      | true =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at h ⊢
        obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [hr2, Std.bind_ok]
        cases r2 with
        | Err _ => cases Result.ok_injective h
        | Ok v2 =>
          dsimp only at h ⊢
          obtain ⟨r3, hr3, h⟩ := bind_eq_ok h
          rw [hcname_eq v2, hr3, Std.bind_ok]
          cases r3 with
          | Err _ => cases Result.ok_injective h
          | Ok val1 =>
            dsimp only at h ⊢
            obtain ⟨r4, hr4, h⟩ := bind_eq_ok h
            rw [hr4, Std.bind_ok]
            cases r4 with
            | Err _ => cases Result.ok_injective h
            | Ok v3 =>
              dsimp only at h ⊢
              obtain ⟨r5, hr5, h⟩ := bind_eq_ok h
              rw [hexpr_eq v3, hr5, Std.bind_ok]
              exact h

private theorem log_writes_take_writes_roundtrip_sd {e : Kernel.env.Environment}
    (hwr : e.written = none) :
    ∃ eLog,
      Kernel.env.Environment.log_writes e = .ok eLog ∧
      eLog = { e with written := some (alloc.vec.Vec.new Std.U32) } ∧
      Kernel.env.Environment.take_writes eLog = .ok (alloc.vec.Vec.new Std.U32, e) := by
  refine ⟨{ e with written := some (alloc.vec.Vec.new Std.U32) }, ?_, rfl, ?_⟩
  · unfold Kernel.env.Environment.log_writes
    rw [hwr]
    unfold core.option.Option.replace
    rw [Std.bind_ok]
    exact Std.bind_ok () _
  · unfold Kernel.env.Environment.take_writes
    dsimp only [core.option.Option.take]
    unfold core.option.Option.expect
    cases e; simp only at hwr; subst hwr
    exact Std.bind_ok (alloc.vec.Vec.new Std.U32) _

/-- End-to-end compact-on CLI clique creation and interruption witness: starting from any fresh
`Kernel.parse.Input.new threads = .ok s0`, under the `CompactNameIntern.hash_str` boundary-axiom
success witness for `"compact_name_sample"` and a well-formed 2-member `partial` `"def"` JSON
record (`all = [0#u32, 1#u32]`) plus an interrupting UTF-8 decoded non-`"def"` record `vOther`:
1. Executes unsized CLI compact init (`enable_compact_name_intern s0.env 256#usize = .ok e1`) and
   real compact nonempty name insertion (`"compact_name_sample"` at handle `1#u32`), yielding the
   compact-on state `s2 := { s0 with env := e2 }` with `e2.compact_name_intern = some cni2` and
   `SessionCoreWF s2`;
2. Executes closed-clique creation on `s2` through real `parse.Input.constant` and
   `parse.Input.record`, producing `sClique` with `sClique.clique = some cl` (`cl.all = all`,
   `cl.defs.len = 1 < 2`), `sClique.env.compact_name_intern = some cni2`,
   `sClique.env.written = none`, and `SessionCoreWF sClique`;
3. Proves that any normal return `parse.Input.commit s2 (.Other vWrap) = .ok (rC, sCommit)`
   (through `transaction_ready`, `commit_inner`, `log_writes`, `record`, `constant`,
   `clique_member`, `take_writes`, `rewind_nodes`, `check_kept_handles`, `transaction_result`)
   yields `rC = .Ok ()`, `sCommit.clique = some cl`, `sCommit.env = e2` (keeping
   `compact_name_intern = some cni2` and `written = none`), `sCommit.transaction_failed = false`,
   and `SessionCoreWF sCommit`;
4. Proves that interrupting `sClique` with `vOther` safely looks up
   `next = 1#u32` (the compact-interned nonempty name) and its display string `disp` in
   `env.names` without format premises, publishes nothing, preserves `SessionCoreWF` and
   `compact_name_intern = some cni2`, and concretely returns `.Err` from `record`, `commit_inner`,
   and `commit` under format-success evidence on `interruptedCliqueFmtArgs disp`. -/
theorem control_cli_unsized_compact_clique_creation_and_interruption
    (w64 : System.Platform.numBits = 64)
    {threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner}
    {s0 : Kernel.parse.Input} (hnew : Kernel.parse.Input.new threads = .ok s0)
    {h : Std.U32}
    (hhash : Kernel.env.CompactNameIntern.hash_str 0#u32 (toStr "compact_name_sample") = .ok h)
    {vWrap vDef vName vLp vTy vVal vHints vSafety vAll : Kernel.json.Value}
    (hwrap : ObjectMembersWF vWrap [("def", vDef)])
    (hdef : ObjectMembersWF vDef
      [("name", vName), ("levelParams", vLp), ("type", vTy), ("value", vVal),
       ("hints", vHints), ("safety", vSafety), ("all", vAll)])
    {val0 : Std.U32} (hexpr : Kernel.parse.Input.expr s0 vVal = .ok (.Ok val0))
    {cowH : Kernel.alloc.borrow.Cow Str String}
    (hhints : Kernel.json.Value.as_str vHints = .ok (.Ok cowH))
    (hderefH : alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref
      Kernel.Str.Insts.AllocBorrowToOwnedString cowH = .ok (toStr "abbrev"))
    {cowS : Kernel.alloc.borrow.Cow Str String}
    (hsafety : Kernel.json.Value.as_str vSafety = .ok (.Ok cowS))
    (hderefS : alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref
      Kernel.Str.Insts.AllocBorrowToOwnedString cowS = .ok (toStr "partial"))
    {all : alloc.vec.Vec Std.U32}
    (hcn : Kernel.parse.Input.constant_names s0 vAll = .ok (.Ok all))
    (hall : all.val = [0#u32, 1#u32])
    {d0 : Kernel.env.Decl}
    (hbase : Kernel.parse.Input.base_decl s0 vDef (.Definition val0 .Abbrev) = .ok (.Ok d0))
    (hkind : d0.kind = .Definition val0 .Abbrev)
    (hname : d0.name = 0#u32)
    {doc doc1 : Kernel.json.Document} {line : Str} {textCs : List Char}
    {vOther wOther : Kernel.json.Value} {kOther : String}
    (hutf8 : line.val = bytesOfChars textCs)
    (hdec : Kernel.ingest.decode doc line = .ok (.Ok (.Other vOther), doc1))
    (hobjOther : ObjectMembersWF vOther [(kOther, wOther)])
    (hk_unhandled : kOther ∉ ["inductive", "quot", "axiom", "def", "opaque", "thm"]) :
    ∃ (e1 e2 : Kernel.env.Environment)
      (cni1 cni2 : Kernel.env.CompactNameIntern)
      (sClique : Kernel.parse.Input) (cl : Kernel.parse.Clique)
      (disp : alloc.sync.Arc Str),
      -- 1. Compact-on CLI init + nonempty name insertion
      Kernel.env.Environment.enable_compact_name_intern s0.env 256#usize = .ok e1 ∧
      e1.compact_name_intern = some cni1 ∧
      Kernel.env.Environment.str_name_in e1 0#u32 (toStr "compact_name_sample") "" false =
        .ok (1#u32, e2, "") ∧
      e2.compact_name_intern = some cni2 ∧
      SessionCoreWF { s0 with env := e2 } ∧
      -- 2. Closed-clique creation through real `constant` and `record` on compact-on state
      Kernel.parse.Input.constant { s0 with env := e2 } vDef .Definition = .ok (.Ok (), sClique) ∧
      Kernel.parse.Input.record { s0 with env := e2 } vWrap = .ok (.Ok (), sClique) ∧
      sClique.clique = some cl ∧
      cl.all = all ∧
      cl.defs.val.length = 1 ∧
      sClique.env = e2 ∧
      sClique.env.compact_name_intern = some cni2 ∧
      sClique.env.written = none ∧
      SessionCoreWF sClique ∧
      -- 3. Commit write-log/rewind postcondition on the same compact-on `def` record
      (∀ rC sCommit,
        Kernel.parse.Input.commit { s0 with env := e2 } (.Other vWrap) = .ok (rC, sCommit) →
        rC = .Ok () ∧
        sCommit.clique = some cl ∧
        sCommit.env = e2 ∧
        sCommit.env.compact_name_intern = some cni2 ∧
        sCommit.env.written = none ∧
        sCommit.transaction_failed = false ∧
        SessionCoreWF sCommit) ∧
      -- 4. Safe interruption-diagnostic lookup of handle `1#u32` (compact-interned name) and
      --    non-publication / concrete `.Err` rejection through `record`, `commit_inner`, `commit`
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        cl.all (alloc.vec.Vec.len cl.defs) = .ok 1#u32 ∧
      Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
        sClique.env.names 1#usize = .ok disp ∧
      (∀ r s', Kernel.parse.Input.record sClique vOther = .ok (r, s') →
        (∃ err, r = .Err err) ∧ s' = sClique) ∧
      (∀ r s', Kernel.parse.Input.commit_inner sClique (.Other vOther) = .ok (r, s') →
        (∃ err, r = .Err err) ∧ s' = sClique) ∧
      (∀ r s', Kernel.parse.Input.commit sClique (.Other vOther) = .ok (r, s') →
        (∃ err, r = .Err err) ∧ s'.env = e2 ∧ s'.clique = some cl ∧ SessionCoreWF s') ∧
      (∀ a2 msg, interruptedCliqueFmtArgs disp = .ok a2 →
        alloc.fmt.format a2 = .ok msg →
        ∃ err,
          Kernel.parse.Input.record sClique vOther = .ok (.Err err, sClique) ∧
          Kernel.parse.Input.commit_inner sClique (.Other vOther) = .ok (.Err err, sClique) ∧
          Kernel.parse.Input.commit sClique (.Other vOther) =
            .ok (.Err err, { sClique with transaction_failed := true })) := by
  obtain ⟨_, _, hcl0, hroot0, _, hwr0, _, htf0, _⟩ := parse_input_new_session_wf w64 hnew
  obtain ⟨e1, e2, cni1, cni2, disp, hen, hcni1, _, _, _, hins, _, hcni2, _, _, _, hwf2, hdisp2⟩ :=
    control_cli_unsized_compact_init_and_nonempty_name_insert w64 hnew hhash
  let s2 : Kernel.parse.Input := { s0 with env := e2 }
  have hwr_e1 : e1.written = none := by
    unfold Kernel.env.Environment.enable_compact_name_intern at hen
    obtain ⟨_, _, hen⟩ := bind_eq_ok hen
    split at hen
    · dsimp only [lift] at hen; rw [Std.bind_ok] at hen
      obtain ⟨_, _, hen⟩ := bind_eq_ok hen
      split at hen
      · split at hen
        · obtain ⟨_, _, hen⟩ := bind_eq_ok hen
          obtain ⟨_, _, hen⟩ := bind_eq_ok hen
          have := Result.ok_injective hen; subst this; exact hwr0
        · have := Result.ok_injective hen; subst this; exact hwr0
      · have := Result.ok_injective hen; subst this; exact hwr0
    · have := Result.ok_injective hen; subst this; exact hwr0
  have hwr_e2 : e2.written = none := by
    obtain ⟨_, _, _, _, _, _, _, hwr'⟩ :=
      env_str_name_in_session_wf w64
        (by
          have hwf1 := (parse_input_cli_init_unsized_wf w64
            (parse_input_new_session_wf w64 hnew).1 hen).1
          exact hwf1.1)
        (by
          have hwf1 := (parse_input_cli_init_unsized_wf w64
            (parse_input_new_session_wf w64 hnew).1 hen).1
          exact hwf1.2.1)
        (by
          have hwf1 := (parse_input_cli_init_unsized_wf w64
            (parse_input_new_session_wf w64 hnew).1 hen).1
          exact hwf1.2.2.1)
        (by
          have hwf1 := (parse_input_cli_init_unsized_wf w64
            (parse_input_new_session_wf w64 hnew).1 hen).1
          exact hwf1.2.2.2.1)
        (by
          have hwf1 := (parse_input_cli_init_unsized_wf w64
            (parse_input_new_session_wf w64 hnew).1 hen).1
          exact hwf1.2.2.2.2.2.2.2.1)
        (by
          have hwf1 := (parse_input_cli_init_unsized_wf w64
            (parse_input_new_session_wf w64 hnew).1 hen).1
          exact hwf1.2.2.2.2.2.2.2.2)
        hins
    exact hwr'.trans hwr_e1
  have hall_len : 1 < all.val.length := by rw [hall]; decide
  have hname0 : d0.name = all.val[0]'(by omega) := by simp [hall, hname]
  have hcn_env : ∀ e', Kernel.parse.Input.constant_names { s0 with env := e' } vAll = .ok (.Ok all) :=
    fun e' => parse_input_constant_names_with_env_ok e' hcn
  have hexpr_env : ∀ e', Kernel.parse.Input.expr { s0 with env := e' } vVal = .ok (.Ok val0) :=
    fun _ => hexpr
  obtain ⟨defs1, hdefs1, hconst_s2⟩ :=
    parse_input_constant_create_partial_clique w64 (self := s2) hcl0 hdef
      (hexpr_env e2) hhints hderefH hsafety hderefS (hcn_env e2) hall_len
      (parse_input_base_decl_with_env_ok e2 hbase) hkind hname0
  let cl : Kernel.parse.Clique := { all, safety := .Partial, defs := defs1 }
  let sClique : Kernel.parse.Input := { s2 with clique := some cl }
  have hrec_s2 : Kernel.parse.Input.record s2 vWrap = .ok (.Ok (), sClique) := by
    rw [parse_input_record_def_eq_constant w64 (self := s2) hroot0 hcl0 hwrap]; exact hconst_s2
  have hwf_cl : SessionCoreWF sClique :=
    (parse_input_constant_session_wf w64 hwf2 hconst_s2).1
  have hcommit_post : ∀ rC sCommit,
      Kernel.parse.Input.commit s2 (.Other vWrap) = .ok (rC, sCommit) →
      rC = .Ok () ∧
      sCommit.clique = some cl ∧
      sCommit.env = e2 ∧
      sCommit.env.compact_name_intern = some cni2 ∧
      sCommit.env.written = none ∧
      sCommit.transaction_failed = false ∧
      SessionCoreWF sCommit := by
    intro rC sCommit hcom
    unfold Kernel.parse.Input.commit at hcom
    unfold Kernel.parse.transaction.Input.transaction_ready at hcom
    rw [htf0, ite_eq_right Bool.false_ne_true, Std.bind_ok] at hcom
    obtain ⟨⟨r1, self1⟩, hci, hcom⟩ := bind_eq_ok hcom
    dsimp only [uncurry] at hcom
    unfold Kernel.parse.Input.commit_inner at hci
    rw [parse_commit_term_other, Std.bind_ok] at hci
    obtain ⟨cp, _, hci⟩ := bind_eq_ok hci
    obtain ⟨eLog, hlog, hci⟩ := bind_eq_ok hci
    obtain ⟨eLog0, hlog0, heLog0, htake0⟩ := log_writes_take_writes_roundtrip_sd hwr_e2
    have heLog_eq : eLog = eLog0 := by rw [hlog0] at hlog; exact (Result.ok_injective hlog).symm
    have hrec_log : Kernel.parse.Input.record { s2 with env := eLog } vWrap =
        .ok (.Ok (), { sClique with env := eLog }) := by
      have hs2_log : { s2 with env := eLog } = { s0 with env := eLog } := rfl
      rw [hs2_log, parse_input_record_def_eq_constant w64 (self := { s0 with env := eLog }) hroot0 hcl0 hwrap]
      obtain ⟨defs1', hdefs1', hconst_log⟩ :=
        parse_input_constant_create_partial_clique w64 (self := { s0 with env := eLog }) hcl0 hdef
          (hexpr_env eLog) hhints hderefH hsafety hderefS (hcn_env eLog) hall_len
          (parse_input_base_decl_with_env_ok eLog hbase) hkind hname0
      have hdefs_eq : defs1' = defs1 := by
        cases defs1'; cases defs1; congr 1
        exact Slice.ext _ _ (hdefs1'.trans hdefs1.symm)
      rw [hdefs_eq] at hconst_log
      exact hconst_log
    rw [hrec_log, Std.bind_ok] at hci
    dsimp only [uncurry] at hci
    rw [heLog_eq, htake0, Std.bind_ok] at hci
    dsimp only [uncurry] at hci
    obtain ⟨t', _, hci⟩ := bind_eq_ok hci
    obtain ⟨_, _, hci⟩ := bind_eq_ok hci
    have hci_eq := Result.ok_injective hci
    cases hci_eq
    obtain ⟨htr, _⟩ :=
      (parse_input_transaction_result_session_wf (.Ok ()) (session_core_wf_with_terms t' hwf_cl)).1 () rfl
    rw [htr] at hcom
    have hcom_eq := Result.ok_injective hcom
    cases hcom_eq
    exact ⟨rfl, rfl, rfl, hcni2, hwr_e2, htf0, session_core_wf_with_terms t' hwf_cl⟩
  have hnot_handled : NotHandledDeclarationTag vOther := by
    intro k w hobj hk_in
    have hk_bound : k.toByteArray.size ≤ U32.max := by
      rw [u32_max_eq_sd]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_in
      rcases hk_in with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h1 := json_value_get_object_toStr w64 hobj k hk_bound
    have h2 := json_value_get_object_toStr w64 hobjOther k hk_bound
    have hne : k ≠ kOther := fun heq => hk_unhandled (heq ▸ hk_in)
    have hne_beq : (kOther == k) = false := beq_eq_false_iff_ne.mpr hne.symm
    simp only [List.find?_cons, beq_self_eq_true] at h1
    simp only [List.find?_cons, List.find?_nil, hne_beq] at h2
    rw [h1] at h2
    cases Result.ok_injective h2
  have hk_ne_def : kOther ≠ "def" := fun h => hk_unhandled (by simp [h])
  obtain ⟨next, disp', hidx, hdisp', hred0, hrec_norm, hrec_fmt⟩ :=
    parse_input_record_interrupted_clique_exact w64 hwf_cl hroot0 (self := sClique) rfl hobjOther hk_ne_def
  have hnext_eq : next = 1#u32 := by
    have h1 := vec_index_usize_ok_sd cl.all (alloc.vec.Vec.len cl.defs) (by simp [cl, hdefs1, hall])
    rw [h1] at hidx
    have := Result.ok_injective hidx
    subst this
    simp [cl, hdefs1, hall]
  rw [hnext_eq] at hidx hdisp'
  have hcast1 : UScalar.cast UScalarTy.Usize 1#u32 = 1#usize := by
    apply UScalar.eq_of_val_eq
    have hnum : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
    simp only [UScalar.cast_val_eq, hnum]; decide
  have hdisp_eq : disp' = disp := by
    rw [hcast1, hdisp2] at hdisp'
    exact (Result.ok_injective hdisp').symm
  rw [hdisp_eq] at hdisp' hred0 hrec_fmt
  obtain ⟨hci_norm, hcom_norm, _, hcom_int⟩ :=
    parse_input_commit_unhandled_other_of_utf8 w64 hwf_cl hutf8 hdec hnot_handled
  obtain ⟨next2, disp2, hidx2, hdisp2', hfmt2⟩ :=
    hcom_int cl hroot0 rfl ⟨kOther, wOther, hobjOther, hk_unhandled⟩
  have hnext2_eq : next2 = 1#u32 := by
    rw [hidx] at hidx2; exact (Result.ok_injective hidx2).symm
  rw [hnext2_eq] at hdisp2'
  have hdisp2_eq : disp2 = disp := by
    rw [hdisp'] at hdisp2'; exact (Result.ok_injective hdisp2').symm
  rw [hdisp2_eq] at hfmt2
  refine ⟨e1, e2, cni1, cni2, sClique, cl, disp,
    hen, hcni1, hins, hcni2, hwf2,
    hconst_s2, hrec_s2, rfl, rfl, by simp [cl, hdefs1], rfl, hcni2, hwr_e2, hwf_cl,
    hcommit_post,
    hidx, hdisp2, hrec_norm, hci_norm, ?_, ?_⟩
  · intro r s' hcom_o
    obtain ⟨herr, henv', _, _, _⟩ := hcom_norm r s' hcom_o
    have hwf_o := (parse_input_commit_non_inductive_session_wf w64 hwf_cl
      (fun v hv => by
        cases hv
        have h := json_value_get_object_toStr w64 hobjOther "inductive" (by rw [u32_max_eq_sd]; decide)
        have hk_ne_ind : kOther ≠ "inductive" := fun heq => hk_unhandled (by simp [heq])
        simpa [hk_ne_ind] using h) hcom_o).1
    have hcl_o : s'.clique = some cl := by
      unfold Kernel.parse.Input.commit at hcom_o
      unfold Kernel.parse.transaction.Input.transaction_ready at hcom_o
      rw [htf0, ite_eq_right Bool.false_ne_true, Std.bind_ok] at hcom_o
      obtain ⟨⟨r1, self1⟩, hci_o, hcom_o⟩ := bind_eq_ok hcom_o
      dsimp only [uncurry] at hcom_o
      have hs1_eq := (hci_norm r1 self1 hci_o).2
      subst hs1_eq
      obtain ⟨e, he⟩ := (hci_norm r1 sClique hci_o).1
      rw [he] at hcom_o
      obtain ⟨htr, _⟩ := (parse_input_transaction_result_session_wf (.Err e) hwf_cl).2 e rfl
      rw [htr] at hcom_o
      have := Result.ok_injective hcom_o; cases this; rfl
    exact ⟨herr, henv', hcl_o, hwf_o⟩
  · intro a2 msg ha2 hfmt
    obtain ⟨err1, herr1⟩ := hrec_fmt a2 msg ha2 hfmt
    obtain ⟨err2, hci2, hcom2⟩ := hfmt2 hwr_e2 a2 msg ha2 hfmt
    have herr_eq : err1 = err2 := by
      -- Both come from `record sClique vOther` with the same `a2` and `msg`.
      unfold Kernel.parse.Input.commit_inner at hci2
      rw [parse_commit_term_other, Std.bind_ok] at hci2
      obtain ⟨cp, _, hci2⟩ := bind_eq_ok hci2
      obtain ⟨eLog, hlog, hci2⟩ := bind_eq_ok hci2
      have hrec_log_eq : Kernel.parse.Input.record { sClique with env := eLog } vOther =
          .ok (.Err err1, { sClique with env := eLog }) := by
        have hwr_log : eLog.names = e2.names := by
          unfold Kernel.env.Environment.log_writes at hlog
          rw [hwr_e2] at hlog
          unfold core.option.Option.replace at hlog
          rw [Std.bind_ok] at hlog
          have hlog' : Result.ok { e2 with written := some (alloc.vec.Vec.new Std.U32) } = Result.ok eLog :=
            (Std.bind_ok () _).symm.trans hlog
          have := (Result.ok_injective hlog').symm; rw [this]
        have hwf_log := (env_log_writes_session_wf hwf_cl hlog).1
        obtain ⟨nextL, dispL, hidxL, hdispL, hredL, _, _⟩ :=
          parse_input_record_interrupted_clique_exact w64 hwf_log hroot0
            (self := { sClique with env := eLog }) rfl hobjOther hk_ne_def
        have hnextL : nextL = 1#u32 := by
          rw [hidx] at hidxL; exact (Result.ok_injective hidxL).symm
        rw [hnextL] at hdispL
        have hdispL_eq : dispL = disp := by
          rw [hcast1, hwr_log, hdisp2] at hdispL
          exact (Result.ok_injective hdispL).symm
        rw [hdispL_eq] at hredL
        rw [hred0, ha2, Std.bind_ok, hfmt, Std.bind_ok] at herr1
        rw [hredL, ha2, Std.bind_ok, hfmt, Std.bind_ok]
        unfold core.hint.must_use at herr1 ⊢
        rw [Std.bind_ok] at herr1 ⊢
        obtain ⟨e, he, herr1⟩ := bind_eq_ok herr1
        rw [he, Std.bind_ok]
        have h1 := (Prod.mk.inj (Result.ok_injective herr1)).1
        cases h1; rfl
      rw [hrec_log_eq, Std.bind_ok] at hci2
      dsimp only [uncurry] at hci2
      obtain ⟨⟨_, _⟩, _, hci2⟩ := bind_eq_ok hci2
      dsimp only [uncurry] at hci2
      exact (core.result.Result.Err.inj (Prod.mk.inj (Result.ok_injective hci2)).1)
    subst herr_eq
    exact ⟨err1, herr1, hci2, hcom2 htf0⟩

end LeapRefinement.Reader
