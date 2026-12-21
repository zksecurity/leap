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
import all Aeneas.Std.Core.Core
import all Init.Data.Nat.Power2.Basic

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
    `parse.Input.constant_names`, `parse.Input.base_decl` with `.Definition val hints`,
    `safety ≠ .Safe`, `1 < all.len`, and `parse.Input.clique_member` call on the same `self`,
    establishing `cl.all = all`, `cl.defs.len = 1 < cl.all.len`, `SessionCoreWF self'`, and
    immediate interruption-lookup safety via `session_core_wf_clique_lookup_safe`.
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
  - `parse_input_commit_inner_session_wf_of_record`, `parse_input_commit_session_wf_of_record`
    (with direct non-inductive corollaries `parse_input_commit_inner_non_inductive_session_wf` and
    `parse_input_commit_non_inductive_session_wf`, whose record premise is restricted to
    `rec = .Other v`), and `parse_input_general_line_session_wf_of_record` (which requires `record`
    preservation for all records and has no non-inductive corollary in this module): composes
    `commit_term`, `Terms.checkpoint`, `env.log_writes`, `record`, `env.take_writes`,
    `Terms.rewind_nodes`, `check_kept_handles`, `transaction_ready`, and `transaction_result`,
    preserving `SessionCoreWF` and `self.env.written = none → self'.env.written = none` on normal
    return (with no totality claim for `Terms.rewind_nodes` or `check_kept_handles`).
- **Record-level clique creation and interruption with unsized CLI compact initialization**:
  - `parse_input_record_def_eq_constant` and `parse_input_constant_create_partial_clique`:
    concrete reduction of `parse.Input.record` and `parse.Input.constant` for a single-key `"def"`
    mutual-definition record with `safety = "partial"` and `1 < all.len` creating an open clique
    from `self.clique = none`.
  - `control_cli_unsized_compact_clique_creation_and_interruption`: starts from
    `parse.Input.new threads = .ok s0`, runs unsized CLI compact init
    (`enable_compact_name_intern s0.env 256#usize`), populates two non-anonymous names
    (`"f"` at `1#u32` and `"g"` at `2#u32`) through real `name_record` /
    `commit_term` transitions and one `Sort 0` expression (`0#u32`) through a real `expr_record` /
    `commit_term` transition, derives all `expr`, `constant_names`, and `base_decl` lookups on the
    resulting state using a hand-built `"def"` JSON item table, creates an open 2-member `partial`
    clique (`[1#u32, 2#u32]`) through real `constant` and `record`, states the normal-return
    postcondition implication for `commit` on that creation record, and from the `record`-produced
    state `sClique` witnesses safe interruption-diagnostic lookup of compact-interned handle
    `2#u32`, zero publication, and (under conditional format-success evidence on
    `interruptedCliqueFmtArgs disp`) concrete `.Err` rejection through `record`, `commit_inner`,
    and `commit` with compact interning active (`compact_name_intern = some _`).

### Scope Outside This Module
- `inductive.add` preservation, and unconditional `record` / `commit` / `general_line`
  preservation covering inductive records.
- Transaction undo-stack rollback beyond `parse_rollback_clears_clique` (`checkpoint`,
  `commit_checkpoint`, `rollback` name-table restoration), `parse.views` module-view mutations,
  `flush`, snapshot-backed inputs (`flat = some _`), and the block loop and fast paths
  (`read_inner`, `consume_block`, `fast_lines_block`, `fast_line_other`).
-/

@[expose] public section

namespace LeapRefinement.Reader

open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint

/-! ## Section 1: Frame-Equality Predicate and Declaration / Install Helpers -/

/-- Exact equality of all fields observed by `SessionCoreWF`, full `views`, `levels`, and `exprs`,
plus `env.written = none` preservation. -/
private def SessionCoreFrameEq (a b : Kernel.parse.Input) : Prop :=
  b.clique = a.clique ∧
  b.env.names = a.env.names ∧
  b.env.name_keys = a.env.name_keys ∧
  b.env.name_intern = a.env.name_intern ∧
  b.env.compact_name_intern = a.env.compact_name_intern ∧
  b.names = a.names ∧
  b.views = a.views ∧
  (a.env.written = none → b.env.written = none) ∧
  b.levels = a.levels ∧
  b.exprs = a.exprs

private theorem sessionCoreFrameEq_refl (a : Kernel.parse.Input) :
    SessionCoreFrameEq a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, rfl, rfl⟩

private theorem sessionCoreFrameEq_trans {a b c : Kernel.parse.Input}
    (h1 : SessionCoreFrameEq a b) (h2 : SessionCoreFrameEq b c) :
    SessionCoreFrameEq a c := by
  obtain ⟨c1, n1, k1, i1, ci1, ns1, v1, w1, l1, e1⟩ := h1
  obtain ⟨c2, n2, k2, i2, ci2, ns2, v2, w2, l2, e2⟩ := h2
  exact ⟨c2.trans c1, n2.trans n1, k2.trans k1, i2.trans i1, ci2.trans ci1,
    ns2.trans ns1, v2.trans v1, fun hw => w2 (w1 hw), l2.trans l1, e2.trans e1⟩

private theorem ite_true_ok {γ : Type _} {t e : Result γ} {y : γ}
    (h : (if (true = true) then t else e) = .ok y) : t = .ok y := by simpa using h

private theorem ite_false_ok {γ : Type _} {t e : Result γ} {y : γ}
    (h : (if (false = true) then t else e) = .ok y) : e = .ok y := by simpa using h

private theorem sessionCoreWF_of_frameEq {a b : Kernel.parse.Input}
    (hwf : SessionCoreWF a) (hfe : SessionCoreFrameEq a b) :
    SessionCoreWF b ∧ b.clique = a.clique ∧ (a.env.written = none → b.env.written = none) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hwf
  obtain ⟨hcl, hna, hnk, hni, hcni, hns, hviews, hwr, _, _⟩ := hfe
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
  · rw [hlen, hviews]; exact h7
  · rw [hlen, hni]; exact h8
  · rw [hlen, hcni]; exact h9

/-- Lift environment-only `SessionCoreWF` component growth (`str_name` / `num_name` / `name`)
to `SessionCoreWF { self with env := e' }`. -/
theorem sessionCoreWF_of_env_step {self : Kernel.parse.Input} {e' : Kernel.env.Environment}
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
    ⟨rfl, he.1, he.2.1, he.2.2.1, he.2.2.2.1, rfl, rfl, he.2.2.2.2, rfl, rfl⟩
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

/-- Exact frame preservation across `Kernel.parse.Input.insert_decl` on every normal return
(both inner `Ok` and inner `Err`): `clique`, `env.names`, `env.name_keys`, `env.name_intern`,
`env.compact_name_intern`, `names`, and `views` are unchanged, and `env.written = none` is
preserved. -/
theorem parse_input_insert_decl_frame_eq
    {self self' : Kernel.parse.Input} {d : Kernel.env.Decl}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.insert_decl self d = .ok (r, self')) :
    self'.clique = self.clique ∧
    self'.env.names = self.env.names ∧
    self'.env.name_keys = self.env.name_keys ∧
    self'.env.name_intern = self.env.name_intern ∧
    self'.env.compact_name_intern = self.env.compact_name_intern ∧
    self'.names = self.names ∧
    self'.views = self.views ∧
    (self.env.written = none → self'.env.written = none) := by
  obtain ⟨hcl, hna, hnk, hni, hcni, hns, hviews, hwr, _, _⟩ := insert_decl_frameEq h
  exact ⟨hcl, hna, hnk, hni, hcni, hns, hviews, hwr⟩

/-- Unconditional index-map equality across `Kernel.parse.Input.insert_decl` on every normal
return (`Ok` and all inner `Err` exits), definitionally equal to
`SessionIndexRollback.IndexMapsEq self self'`. -/
theorem parse_input_insert_decl_index_maps_eq
    {self self' : Kernel.parse.Input} {d : Kernel.env.Decl}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.insert_decl self d = .ok (r, self')) :
    self.names = self'.names ∧ self.levels = self'.levels ∧ self.exprs = self'.exprs := by
  obtain ⟨_, _, _, _, _, hns, _, _, hlv, hex⟩ := insert_decl_frameEq h
  exact ⟨hns.symm, hlv.symm, hex.symm⟩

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

/-- Exact frame preservation across `Kernel.parse.Input.install` on every normal return (both
inner `Ok` and inner `Err`): `clique`, `env.names`, `env.name_keys`, `env.name_intern`,
`env.compact_name_intern`, `names`, and `views` are unchanged, and `env.written = none` is
preserved. -/
theorem parse_input_install_frame_eq
    {self self' : Kernel.parse.Input} {d : Kernel.env.Decl}
    {value : Option Std.U32} {isThm fingerprinted : Bool}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.install self d value isThm fingerprinted = .ok (r, self')) :
    self'.clique = self.clique ∧
    self'.env.names = self.env.names ∧
    self'.env.name_keys = self.env.name_keys ∧
    self'.env.name_intern = self.env.name_intern ∧
    self'.env.compact_name_intern = self.env.compact_name_intern ∧
    self'.names = self.names ∧
    self'.views = self.views ∧
    (self.env.written = none → self'.env.written = none) := by
  obtain ⟨hcl, hna, hnk, hni, hcni, hns, hviews, hwr, _, _⟩ := parse_input_install_frameEq h
  exact ⟨hcl, hna, hnk, hni, hcni, hns, hviews, hwr⟩

/-- Unconditional index-map equality across `Kernel.parse.Input.install` on every normal return
(`Ok` and all inner `Err` exits), definitionally equal to
`SessionIndexRollback.IndexMapsEq self self'`. -/
theorem parse_input_install_index_maps_eq
    {self self' : Kernel.parse.Input} {d : Kernel.env.Decl}
    {value : Option Std.U32} {isThm fingerprinted : Bool}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.install self d value isThm fingerprinted = .ok (r, self')) :
    self.names = self'.names ∧ self.levels = self'.levels ∧ self.exprs = self'.exprs := by
  obtain ⟨_, _, _, _, _, hns, _, _, hlv, hex⟩ := parse_input_install_frameEq h
  exact ⟨hns.symm, hlv.symm, hex.symm⟩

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
- `parse.Input.base_decl self v (.Definition val hints) = .ok (.Ok d)` (same `self`, since
  `base_decl` is `&self`);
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
      (val : Std.U32) (hints : Kernel.env.Hints)
      (d : Kernel.env.Decl) (safety : Kernel.declaration.Safety),
      Kernel.json.Value.field v (toStr "all") = .ok (.Ok vAll) ∧
      Kernel.parse.Input.constant_names self vAll = .ok (.Ok all) ∧
      1 < all.val.length ∧
      (∀ n ∈ all.val, n.val < sessionArenaLen self.env.names) ∧
      Kernel.parse.Input.base_decl self v (.Definition val hints) = .ok (.Ok d) ∧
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
      have hc2_kind : c2 = .Definition ∧ ∃ val hints, kind = .Definition val hints := by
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
              | true =>
                have hpair := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs1))
                exact ⟨hpair.1.symm, _, _, hpair.2.symm⟩
              | false =>
                obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨s2, _, hs1⟩ := bind_eq_ok hs1
                cases s2 with
                | inr _ => cases Result.ok_injective hs1
                | inl _ =>
                  have hpair := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs1))
                  exact ⟨hpair.1.symm, _, _, hpair.2.symm⟩
      rcases hc2_kind with ⟨hc2, valDef, hintsDef, hkind_eq⟩
      subst hc2; subst hkind_eq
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
                            exact ⟨vAll, all, valDef, hintsDef, d, safety, hfieldAll, hcn, hgt, hall_bnd,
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
          obtain ⟨_, _, h⟩ := bind_eq_ok h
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

/-- Exact frame preservation across `Kernel.quotient.check_primitive` on every normal return
(both inner `Ok` and inner `Err`): `clique`, `env.names`, `env.name_keys`, `env.name_intern`,
`env.compact_name_intern`, `names`, and `views` are unchanged, and `env.written = none` is
preserved. -/
theorem quotient_check_primitive_frame_eq
    {config : Kernel.limits.Config}
    {input input' : Kernel.parse.Input} {d : Kernel.env.Decl} {kind : Str}
    {quot mk : Std.U32} {eq : Option Std.U32}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.quotient.check_primitive config input d kind quot mk eq = .ok (r, input')) :
    input'.clique = input.clique ∧
    input'.env.names = input.env.names ∧
    input'.env.name_keys = input.env.name_keys ∧
    input'.env.name_intern = input.env.name_intern ∧
    input'.env.compact_name_intern = input.env.compact_name_intern ∧
    input'.names = input.names ∧
    input'.views = input.views ∧
    (input.env.written = none → input'.env.written = none) := by
  obtain ⟨hcl, hna, hnk, hni, hcni, hns, hviews, hwr, _, _⟩ := quotient_check_primitive_frameEq h
  exact ⟨hcl, hna, hnk, hni, hcni, hns, hviews, hwr⟩

/-- Unconditional index-map equality across `Kernel.quotient.check_primitive` on every normal
return (`Ok` and all inner `Err` exits), definitionally equal to
`SessionIndexRollback.IndexMapsEq input input'`. -/
theorem quotient_check_primitive_index_maps_eq
    {config : Kernel.limits.Config}
    {input input' : Kernel.parse.Input} {d : Kernel.env.Decl} {kind : Str}
    {quot mk : Std.U32} {eq : Option Std.U32}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.quotient.check_primitive config input d kind quot mk eq = .ok (r, input')) :
    input.names = input'.names ∧ input.levels = input'.levels ∧ input.exprs = input'.exprs := by
  obtain ⟨_, _, _, _, _, hns, _, _, hlv, hex⟩ := quotient_check_primitive_frameEq h
  exact ⟨hns.symm, hlv.symm, hex.symm⟩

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
                    obtain ⟨_, _, h⟩ := bind_eq_ok h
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

private theorem usize_wrapping_add_val_sd (w64 : System.Platform.numBits = 64)
    (a b : Std.Usize) (h : a.val + b.val < 2 ^ 64) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  change (BitVec.toNat (a.bv + b.bv)) = a.val + b.val
  rw [BitVec.toNat_add]
  have hnb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  change (a.val + b.val) % 2 ^ UScalarTy.Usize.numBits = a.val + b.val
  rw [hnb]
  exact Nat.mod_eq_of_lt h

private theorem usize_wrapping_mul_val_sd (w64 : System.Platform.numBits = 64)
    (a b : Std.Usize) (h : a.val * b.val < 2 ^ 64) :
    (Std.Usize.wrapping_mul a b).val = a.val * b.val := by
  change (BitVec.toNat (a.bv * b.bv)) = a.val * b.val
  rw [BitVec.toNat_mul]
  have hnb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  change (a.val * b.val) % 2 ^ UScalarTy.Usize.numBits = a.val * b.val
  rw [hnb]
  exact Nat.mod_eq_of_lt h

private theorem usize_wrapping_sub_val_sd (w64 : System.Platform.numBits = 64)
    (a b : Std.Usize) (h : b.val ≤ a.val) :
    (Std.Usize.wrapping_sub a b).val = a.val - b.val := by
  have hnb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  have ha : a.val < 2 ^ 64 := by have := a.hBounds; rw [hnb] at this; exact this
  change (BitVec.toNat (a.bv - b.bv)) = a.val - b.val
  rw [BitVec.toNat_sub]
  change (2 ^ UScalarTy.Usize.numBits - b.val + a.val) % 2 ^ UScalarTy.Usize.numBits = a.val - b.val
  rw [hnb]
  have heq : 2 ^ 64 - b.val + a.val = (a.val - b.val) + 2 ^ 64 := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem u32_wrapping_add_val_sd (a b : Std.U32) (h : a.val + b.val < 2 ^ 32) :
    (Std.U32.wrapping_add a b).val = a.val + b.val := by
  change (BitVec.toNat (a.bv + b.bv)) = a.val + b.val
  rw [BitVec.toNat_add]
  change (a.val + b.val) % 2 ^ UScalarTy.U32.numBits = a.val + b.val
  rw [UScalarTy.U32_numBits_eq]
  exact Nat.mod_eq_of_lt h

private theorem u32_wrapping_sub_val_sd (a b : Std.U32) (h : b.val ≤ a.val) :
    (Std.U32.wrapping_sub a b).val = a.val - b.val := by
  have ha : a.val < 2 ^ 32 := by have := a.hBounds; simpa [UScalarTy.U32_numBits_eq] using this
  change (BitVec.toNat (a.bv - b.bv)) = a.val - b.val
  rw [BitVec.toNat_sub]
  change (2 ^ UScalarTy.U32.numBits - b.val + a.val) % 2 ^ UScalarTy.U32.numBits = a.val - b.val
  rw [UScalarTy.U32_numBits_eq]
  have heq : 2 ^ 32 - b.val + a.val = (a.val - b.val) + 2 ^ 32 := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private abbrev u32OfSd (k : Nat) (h : k < 2 ^ 32) : Std.U32 :=
  U32.ofNatCore k (by rw [UScalarTy.U32_numBits_eq]; exact h)

private abbrev u64OfSd (k : Nat) (h : k < 2 ^ 64) : Std.U64 :=
  U64.ofNatCore k (by rw [UScalarTy.U64_numBits_eq]; exact h)

private abbrev usizeOfSd (w64 : System.Platform.numBits = 64) (k : Nat) (h : k < 2 ^ 64) : Std.Usize :=
  Usize.ofNatCore k (by simp [UScalarTy.numBits, w64]; exact h)

private theorem usize_and_511_val_sd (a : Std.Usize) :
    (a &&& 511#usize).val = a.val % 512 := by
  have h511 : (511#usize).val = 511 := rfl
  have hbv : (a &&& 511#usize).val = a.val &&& (511#usize).val := by
    change BitVec.toNat (UScalar.bv a &&& UScalar.bv 511#usize) = a.val &&& (511#usize).val
    rw [BitVec.toNat_and]
    rfl
  rw [hbv, h511, show (511 : Nat) = 2 ^ 9 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

private theorem arena_push_concrete_sd
    {T : Type _} (a : Kernel.verified_arena.Arena T) (x : T)
    (hlen : a.tail.val.length < 16) :
    ∃ a', Kernel.verified_arena.Arena.push a x = .ok a' ∧
      a'.base = a.base ∧
      a'.tail.val = a.tail.val ++ [x] := by
  unfold Kernel.verified_arena.Arena.push
  obtain ⟨v', hv', hv'_val⟩ : ∃ v', alloc.vec.Vec.push a.tail x = .ok v' ∧ v'.val = a.tail.val ++ [x] := by
    unfold alloc.vec.Vec.push
    have hcond : (decide (a.tail.val.length + 1 ≤ U32.max) ||
        decide (a.tail.val.length + 1 ≤ Usize.max)) = true := by
      have h32 : a.tail.val.length + 1 ≤ U32.max := by rw [u32_max_eq_sd]; omega
      simp [h32]
    dsimp only
    rw [dite_eq_left hcond]
    exact ⟨_, rfl, by simp [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val, List.concat_eq_append]⟩
  refine ⟨{ a with tail := v' }, ?_, rfl, hv'_val⟩
  rw [hv', Std.bind_ok]

private theorem arena_len_concrete_sd (w64 : System.Platform.numBits = 64)
    {T : Type _} (a : Kernel.verified_arena.Arena T)
    (hbl : a.base.deref.len = 0#usize)
    (hlen : a.tail.val.length < 16) :
    ∃ n, Kernel.verified_arena.Arena.len a = .ok n ∧ n.val = a.tail.val.length := by
  unfold Kernel.verified_arena.Arena.len Kernel.storage.Base.impl.len
  dsimp only [lift]
  rw [Std.bind_ok, Std.bind_ok, hbl]
  refine ⟨Std.Usize.wrapping_add 0#usize (alloc.vec.Vec.len a.tail), rfl, ?_⟩
  have h0 : (0#usize).val = 0 := rfl
  have hl : (alloc.vec.Vec.len a.tail).val = a.tail.val.length := rfl
  rw [usize_wrapping_add_val_sd w64 0#usize (alloc.vec.Vec.len a.tail) (by omega), h0, hl, Nat.zero_add]

private theorem arena_try_get_tail_sd (w64 : System.Platform.numBits = 64)
    {T : Type _} {inst : Kernel.storage.PageRecord T}
    (a : Kernel.verified_arena.Arena T) (i : Std.Usize)
    (hbl : a.base.deref.len = 0#usize) (hvals : a.base.deref.values.val = [])
    (hi : i.val < a.tail.val.length) :
    Kernel.verified_arena.Arena.try_get inst a i = .ok (some (a.tail.val[i.val]'hi)) := by
  unfold Kernel.verified_arena.Arena.try_get Kernel.storage.Base.get_with_tail
  dsimp only [lift]
  rw [Std.bind_ok, slice_get_usize_eq, Std.bind_ok]
  have hval_deref : a.base.deref.values.deref.val = [] := by
    simp [alloc.vec.Vec.deref, Slice.from_val, hvals]
  rw [hval_deref]
  simp only [List.getElem?_nil, Std.bind_ok]
  rw [slice_get_usize_eq, Std.bind_ok]
  have ht_deref : a.tail.deref.val = a.tail.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
  rw [ht_deref]
  have hsub : (core.num.Usize.wrapping_sub i a.base.deref.len).val = i.val := by
    rw [hbl]
    exact (usize_wrapping_sub_val_sd w64 i 0#usize (by change 0 ≤ i.val; omega)).trans (Nat.sub_zero _)
  rw [hsub, List.getElem?_eq_getElem hi]

private theorem arena_index_tail_sd (w64 : System.Platform.numBits = 64)
    {T : Type _} {inst : Kernel.storage.PageRecord T}
    (a : Kernel.verified_arena.Arena T) (i : Std.Usize)
    (hbl : a.base.deref.len = 0#usize) (hvals : a.base.deref.values.val = [])
    (hi : i.val < a.tail.val.length) :
    Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index inst a i =
      .ok (a.tail.val[i.val]'hi) := by
  unfold Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
    Kernel.verified_arena.Arena.get Kernel.storage.Base.get_with_tail
  dsimp only [lift]
  rw [Std.bind_ok, slice_get_usize_eq, Std.bind_ok]
  have hval_deref : a.base.deref.values.deref.val = [] := by
    simp [alloc.vec.Vec.deref, Slice.from_val, hvals]
  rw [hval_deref]
  simp only [List.getElem?_nil, Std.bind_ok]
  rw [slice_get_usize_eq, Std.bind_ok]
  have ht_deref : a.tail.deref.val = a.tail.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
  rw [ht_deref]
  have hsub : (core.num.Usize.wrapping_sub i a.base.deref.len).val = i.val := by
    rw [hbl]
    exact (usize_wrapping_sub_val_sd w64 i 0#usize (by change 0 ≤ i.val; omega)).trans (Nat.sub_zero _)
  rw [hsub, List.getElem?_eq_getElem hi, Std.bind_ok]
  unfold core.option.Option.expect
  rfl

private theorem finiteMap_search_arcStr_ok (q : alloc.sync.Arc Str) :
    ∀ (entries : List (alloc.sync.Arc Str × Std.U32)),
      ∃ r, KernelModel.FiniteMap.search ⟨fun k => Result.ok k⟩
        (Kernel.alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Kernel.Str.Insts.CoreCmpEq) q entries = .ok r
  | [] => ⟨none, rfl⟩
  | p :: ps => by
    unfold KernelModel.FiniteMap.search
    dsimp only [Kernel.alloc.sync.Arc.Insts.CoreCmpEq, core.cmp.PartialEqArc,
      alloc.sync.Arc.eq,
      Kernel.Str.Insts.CoreCmpEq, Kernel.Str.Insts.CoreCmpPartialEqStr,
      Str.Insts.CoreCmpPartialEqStr.eq]
    rw [Std.bind_ok, Std.bind_ok]
    split
    · exact ⟨some p, rfl⟩
    · exact finiteMap_search_arcStr_ok q ps

private theorem storage_map_insert_if_absent_arcStr_ok (w64 : System.Platform.numBits = 64)
    (m : Kernel.storage.Map (alloc.sync.Arc Str) Std.U32)
    (k : alloc.sync.Arc Str) (v : Std.U32)
    (hfl : m.flat = none) (hundo : m.undo = none)
    (hlen : m.local.contents.entries.length < 16) :
    ∃ (b : Bool) (m' : Kernel.storage.Map (alloc.sync.Arc Str) Std.U32),
      Kernel.storage.Map.insert_if_absent
        (Kernel.alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Kernel.Str.Insts.CoreHashHash)
        (Kernel.alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Kernel.Str.Insts.CoreCmpEq)
        Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
        (core.clone.CloneArc Str)
        Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord m k v = .ok (b, m') ∧
      m'.flat = none ∧ m'.undo = none ∧
      m'.local.contents.entries.length ≤ m.local.contents.entries.length + 1 := by
  unfold Kernel.storage.Map.insert_if_absent
  rw [hfl, hundo]
  simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
  unfold std.collections.hash.map.HashMap.entry
  obtain ⟨found, hfound⟩ := finiteMap_search_arcStr_ok k m.local.contents.entries
  rw [hfound, Std.bind_ok]
  cases found with
  | some p =>
    rcases p with ⟨stored, oldv⟩
    dsimp only
    rw [Std.bind_ok]
    dsimp only [uncurry]
    rw [Std.bind_ok]
    refine ⟨false, _, rfl, rfl, rfl, ?_⟩
    simp only [KernelModel.updateValue, List.length_map]
    exact Nat.le_succ _
  | none =>
    have hlt : m.local.contents.entries.length + 1 ≤ Usize.max := by
      rw [usize_max_eq_sd w64]; omega
    simp only [hlt, ↓reduceDIte, Std.bind_ok, uncurry,
      std.collections.hash.map.VacantEntry.insert]
    refine ⟨true, _, rfl, rfl, rfl, ?_⟩
    exact KernelModel.FiniteMap.put_length_le _ _ _

private theorem vec_index_mut_ok_sd {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    ∃ back : T → alloc.vec.Vec T,
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i =
        .ok (v.val[i.val]'hi, back) ∧
      (∀ x, (back x).val = v.val.set i.val x) ∧
      back (v.val[i.val]'hi) = v := by
  simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize]
  have hget : alloc.vec.Vec.index_usize v i = .ok (v.val[i.val]'hi) := by
    simp [alloc.vec.Vec.index_usize, hi]
  refine ⟨fun x => v.set i x, by simp [hget], fun x => by simp [alloc.vec.Vec.set], ?_⟩
  cases v
  unfold alloc.vec.Vec.set alloc.vec.Vec.from
  dsimp only
  congr 1; apply Slice.ext
  simp [Slice.from_val, List.set_getElem_self]; rfl

private theorem needs_escape_single_letter_sd (w64 : System.Platform.numBits = 64)
    {s : Str} {b : Std.U8} (hs : s.val = [b])
    (h35 : b ≠ 35#u8) (h46 : b ≠ 46#u8) (h194 : b ≠ 194#u8) :
    Kernel.env.needs_escape s = .ok false := by
  let sl : Slice Std.U8 := s
  have hsl : sl.val = [b] := hs
  have hbytes : core.str.Str.as_bytes s = .ok sl := rfl
  have hnot_emp : core.slice.Slice.is_empty sl = .ok false := by
    unfold core.slice.Slice.is_empty
    change Result.ok (decide (sl.val.length = 0)) = .ok false
    rw [hsl]; rfl
  have hidx0 : Slice.index_usize sl 0#usize = .ok b := by
    unfold Slice.index_usize
    have hget : sl[0#usize]? = some b := by change sl.val[0]? = some b; rw [hsl]; rfl
    rw [hget]
  have hlen1 : Slice.len sl = 1#usize := UScalar.eq_of_val_eq (by change sl.val.length = 1; rw [hsl]; rfl)
  have hadd01 : Std.Usize.wrapping_add 0#usize 1#usize = 1#usize :=
    UScalar.eq_of_val_eq (usize_wrapping_add_val_sd w64 0#usize 1#usize (by decide))
  have hloop1 : Kernel.env.needs_escape_loop sl 1#usize b = .ok (Sum.inr ()) := by
    rw [Kernel.env.needs_escape_loop.eq_def, hlen1, ite_eq_right (show ¬ ((1#usize : Std.Usize) < 1#usize) by decide)]
  have hloop0 : Kernel.env.needs_escape_loop sl 0#usize b = .ok (Sum.inr ()) := by
    rw [Kernel.env.needs_escape_loop.eq_def, hlen1, ite_eq_left (show (0#usize : Std.Usize) < 1#usize by decide), hidx0]
    rw [Std.bind_ok, ite_eq_right h46, Std.bind_ok, ite_eq_right h194, Std.bind_ok]
    dsimp only [lift]
    rw [Std.bind_ok, Std.bind_ok]
    dsimp only
    rw [hadd01]
    exact hloop1
  unfold Kernel.env.needs_escape
  rw [hbytes, Std.bind_ok, hnot_emp, Std.bind_ok, ite_eq_right Bool.false_ne_true,
    hidx0, Std.bind_ok, ite_eq_right h35, hloop0, Std.bind_ok]

private theorem format_str_display_root_plain_sd (w64 : System.Platform.numBits = 64)
    (names : Kernel.verified_arena.Arena (alloc.sync.Arc Str))
    {s : Str} {b : Std.U8} (hs : s.val = [b])
    (h35 : b ≠ 35#u8) (h46 : b ≠ 46#u8) (h194 : b ≠ 194#u8) :
    Kernel.env.format_str_display names 0#u32 s "" = .ok (s, "") := by
  unfold Kernel.env.format_str_display
  rw [ite_eq_left rfl]
  dsimp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone]
  rw [Std.bind_ok, needs_escape_single_letter_sd w64 hs h35 h46 h194, Std.bind_ok,
    ite_eq_right Bool.false_ne_true, Std.bind_ok]

private theorem u64_checked_add_one_sd {a : Std.U64} (ha : a.val < 16) :
    Std.U64.checked_add a 1#u64 = some (Std.U64.wrapping_add a 1#u64) := by
  have hspec := U64.checked_add_bv_spec a 1#u64
  have h1 : (1#u64).val = 1 := rfl
  have hm : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  cases hc : Std.U64.checked_add a 1#u64 with
  | none => rw [hc] at hspec; omega
  | some v =>
    rw [hc] at hspec
    congr 1
    apply UScalar.eq_of_val_eq
    have hwrap : (Std.U64.wrapping_add a 1#u64).val = (a.val + (1#u64).val) % 2 ^ 64 := by
      change BitVec.toNat (UScalar.bv a + UScalar.bv 1#u64) = _
      rw [BitVec.toNat_add]
      change (a.val + (1#u64).val) % 2 ^ UScalarTy.U64.numBits = _
      rw [UScalarTy.U64_numBits_eq]
    rw [hwrap, Nat.mod_eq_of_lt (by omega)]
    exact hspec.2.1

private theorem record_new_name_track_true_sd (w64 : System.Platform.numBits = 64)
    {e : Kernel.env.Environment} {n : Std.U32} {key : Kernel.env.NameKey}
    {disp : alloc.sync.Arc Str}
    (hn_lt : e.names.tail.val.length < 16)
    (hk_lt : e.name_keys.tail.val.length < 16)
    (hhold : e.names_ledger.holders.val = [])
    (hnm_fl : e.name_map.deref.flat = none) (hnm_un : e.name_map.deref.undo = none)
    (hnm_lt : e.name_map.deref.local.contents.entries.length < 16)
    (hll : e.last_label.val < 16) :
    ∃ e',
      Kernel.env.Environment.record_new_name e n key disp true = .ok (n, e') ∧
      e'.names.base = e.names.base ∧
      e'.names.tail.val = e.names.tail.val ++ [disp] ∧
      e'.name_keys.base = e.name_keys.base ∧
      e'.name_keys.tail.val = e.name_keys.tail.val ++ [key] ∧
      e'.compact_name_intern = e.compact_name_intern ∧
      e'.written = e.written ∧
      e'.names_ledger.holders.val = [] ∧
      e'.name_map.deref.flat = none ∧
      e'.name_map.deref.undo = none ∧
      e'.name_map.deref.local.contents.entries.length ≤
        e.name_map.deref.local.contents.entries.length + 1 ∧
      e'.last_label.val ≤ e.last_label.val + 1 := by
  unfold Kernel.env.Environment.record_new_name
  obtain ⟨ak, hak, hak_b, hak_t⟩ := arena_push_concrete_sd e.name_keys key hk_lt
  rw [hak, Std.bind_ok, ite_eq_left rfl, Std.bind_ok]
  dsimp only [lift, alloc.sync.Arc.clone]
  rw [Std.bind_ok]
  obtain ⟨an, han, han_b, han_t⟩ := arena_push_concrete_sd e.names disp hn_lt
  rw [han, Std.bind_ok]
  have hheld : Kernel.env.MapLedger.held e.names_ledger = .ok false := by
    unfold Kernel.env.MapLedger.held Kernel.env.MapLedger.entry
    rw [Kernel.env.MapLedger.entry_loop.eq_def]
    have hlen0 : alloc.vec.Vec.len e.names_ledger.holders = 0#usize :=
      UScalar.eq_of_val_eq (by change e.names_ledger.holders.val.length = 0; rw [hhold]; rfl)
    rw [hlen0, ite_eq_right (show ¬ ((0#usize : Std.Usize) < 0#usize) by decide), Std.bind_ok]
    rfl
  rw [hheld, Std.bind_ok, ite_eq_right Bool.false_ne_true]
  rw [alloc.sync.Arc.get_mut.eq_source]
  unfold alloc.sync.Arc.get_mut.source
  rw [Std.bind_ok]
  dsimp only [uncurry]
  obtain ⟨b1, map1, hins, hm1_fl, hm1_un, hm1_lt⟩ :=
    storage_map_insert_if_absent_arcStr_ok w64 e.name_map disp n hnm_fl hnm_un hnm_lt
  rw [hins, Std.bind_ok]
  dsimp only [uncurry]
  cases b1 with
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    exact ⟨_, rfl, han_b, han_t, hak_b, hak_t, rfl, rfl, hhold, hm1_fl, hm1_un, hm1_lt, Nat.le_succ _⟩
  | true =>
    rw [ite_eq_left rfl]
    have hflab : Kernel.env.fresh_label e.last_label =
        .ok (Std.U64.wrapping_add e.last_label 1#u64, Std.U64.wrapping_add e.last_label 1#u64) := by
      unfold Kernel.env.fresh_label
      dsimp only [lift]
      rw [u64_checked_add_one_sd hll, Std.bind_ok]
      unfold core.option.Option.expect Result.ofOption
      rw [Std.bind_ok]
    rw [hflab, Std.bind_ok]
    dsimp only [uncurry]
    have hadd_le : (Std.U64.wrapping_add e.last_label 1#u64).val ≤ e.last_label.val + 1 := by
      have hwrap : (Std.U64.wrapping_add e.last_label 1#u64).val = (e.last_label.val + (1#u64).val) % 2 ^ 64 := by
        change BitVec.toNat (UScalar.bv e.last_label + UScalar.bv 1#u64) = _
        rw [BitVec.toNat_add]
        change (e.last_label.val + (1#u64).val) % 2 ^ UScalarTy.U64.numBits = _
        rw [UScalarTy.U64_numBits_eq]
      have h1 : (1#u64).val = 1 := rfl
      rw [hwrap, h1, Nat.mod_eq_of_lt (by omega)]
    exact ⟨_, rfl, han_b, han_t, hak_b, hak_t, rfl, rfl, hhold, hm1_fl, hm1_un, hm1_lt, hadd_le⟩

private def CompactFreshEnv (e : Kernel.env.Environment) (cni : Kernel.env.CompactNameIntern)
    (keys : List Kernel.env.NameKey) (n : Nat) : Prop :=
  e.compact_name_intern = some cni ∧
  cni.slots.val.length = 512 ∧
  cni.len.val = n ∧
  e.names.base.deref.len = 0#usize ∧
  e.names.base.deref.values.val = [] ∧
  e.names.tail.val.length = n ∧
  e.name_keys.base.deref.len = 0#usize ∧
  e.name_keys.base.deref.values.val = [] ∧
  e.name_keys.tail.val = keys ∧
  keys.length = n ∧
  e.names_ledger.holders.val = [] ∧
  e.name_map.deref.flat = none ∧
  e.name_map.deref.undo = none ∧
  e.name_map.deref.local.contents.entries.length ≤ n ∧
  e.last_label.val ≤ n ∧
  e.written = none

private theorem compact_str_name_in_true_skip_slot (w64 : System.Platform.numBits = 64)
    {e : Kernel.env.Environment} {cni : Kernel.env.CompactNameIntern}
    {part : Str} {h : Std.U32} {slotIdx : Std.Usize} {sh np1 : Std.U32}
    {res : Std.U32 × Kernel.env.Environment × String}
    (hcni_len : cni.slots.val.length = 512)
    (hslot_lt : slotIdx.val < 512)
    (hslot_val : cni.slots.val[slotIdx.val]'(by omega) = (sh, np1))
    (hnp1_ne0 : np1 ≠ 0#u32)
    (hne_key : sh = h →
      ∃ (hk_lt : np1.val - 1 < e.name_keys.tail.val.length),
        match e.name_keys.tail.val[np1.val - 1]'hk_lt with
        | .Str kpre kstr => kpre = 0#u32 → kstr.val ≠ part.val
        | _ => True)
    (hnext : Kernel.env.Environment.str_name_in_loop part (fun r => some (r.getD cni))
      e.decls e.names e.name_map e.name_keys e.name_intern e.checking_cache
      e.decls_ledger e.names_ledger e.last_label e.saved_decls_undo e.written
      0#u32 "" true cni h 511#usize (Std.Usize.wrapping_add slotIdx 1#usize &&& 511#usize)
      e.name_keys.tail.slice = .ok res) :
    Kernel.env.Environment.str_name_in_loop part (fun r => some (r.getD cni))
      e.decls e.names e.name_map e.name_keys e.name_intern e.checking_cache
      e.decls_ledger e.names_ledger e.last_label e.saved_decls_undo e.written
      0#u32 "" true cni h 511#usize slotIdx e.name_keys.tail.slice = .ok res := by
  rw [Kernel.env.Environment.str_name_in_loop.eq_def]
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Std.U32))
      cni.slots slotIdx = .ok (sh, np1) := by
    rw [vec_index_usize_ok_sd cni.slots slotIdx (by omega)]; exact congrArg Result.ok hslot_val
  rw [hidx, Std.bind_ok]
  dsimp only [uncurry]
  rw [ite_eq_right hnp1_ne0]
  by_cases hsh : sh = h
  · rw [ite_eq_left hsh]
    obtain ⟨hk_lt, hk_ne⟩ := hne_key hsh
    have hnp1_pos : (1#u32).val ≤ np1.val := by
      have h1 : (1#u32).val = 1 := rfl
      by_contra hlt; apply hnp1_ne0; exact UScalar.eq_of_val_eq (by change np1.val = 0; omega)
    have hsub_val : (Std.U32.wrapping_sub np1 1#u32).val = np1.val - 1 :=
      u32_wrapping_sub_val_sd np1 1#u32 hnp1_pos
    have hcast_val : (UScalar.cast .Usize (Std.U32.wrapping_sub np1 1#u32)).val = np1.val - 1 := by
      have hnb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
      have hlt32 : np1.val < 2 ^ 32 := by have := np1.hBounds; simpa [UScalarTy.U32_numBits_eq] using this
      rw [UScalar.cast_val_eq, hsub_val, hnb]
      exact Nat.mod_eq_of_lt (by omega)
    have hlt_tail : UScalar.cast .Usize (Std.U32.wrapping_sub np1 1#u32) <
        Slice.len e.name_keys.tail.slice := by
      change (UScalar.cast .Usize (Std.U32.wrapping_sub np1 1#u32)).val < e.name_keys.tail.val.length
      rw [hcast_val]; exact hk_lt
    dsimp only [lift]
    rw [Std.bind_ok, Std.bind_ok, ite_eq_left hlt_tail]
    have hget : Slice.index_usize e.name_keys.tail.slice
        (UScalar.cast .Usize (Std.U32.wrapping_sub np1 1#u32)) =
        .ok (e.name_keys.tail.val[np1.val - 1]'hk_lt) := by
      unfold Slice.index_usize
      have hget' : e.name_keys.tail.slice[UScalar.cast .Usize (Std.U32.wrapping_sub np1 1#u32)]? =
          some (e.name_keys.tail.val[np1.val - 1]'hk_lt) := by
        change e.name_keys.tail.val[(UScalar.cast .Usize (Std.U32.wrapping_sub np1 1#u32)).val]? = _
        rw [hcast_val, List.getElem?_eq_getElem hk_lt]
      rw [hget']
    rw [hget, Std.bind_ok]
    cases hk_eq : e.name_keys.tail.val[np1.val - 1]'hk_lt with
    | Root =>
      rw [Std.bind_ok, Std.bind_ok, Std.bind_ok, Std.bind_ok, Std.bind_ok]
      exact hnext
    | Num _ _ =>
      rw [Std.bind_ok, Std.bind_ok, Std.bind_ok, Std.bind_ok, Std.bind_ok]
      exact hnext
    | Str kpre kstr =>
      rw [hk_eq] at hk_ne
      dsimp only
      by_cases hkpre : kpre = 0#u32
      · subst hkpre
        rw [ite_eq_left rfl]
        dsimp only [lift, alloc.sync.Arc.as_ref]
        rw [Std.bind_ok]
        have hneq_str : Str.Insts.CoreCmpPartialEqStr.eq kstr part = .ok false := by
          unfold Str.Insts.CoreCmpPartialEqStr.eq
          have hne_eq : ¬ (kstr = part) := fun heq => hk_ne rfl (congrArg Slice.val heq)
          simp [hne_eq]
        rw [hneq_str, Std.bind_ok, ite_eq_right Bool.false_ne_true,
          Std.bind_ok, Std.bind_ok, Std.bind_ok, Std.bind_ok, Std.bind_ok, Std.bind_ok]
        exact hnext
      · rw [ite_eq_right hkpre, Std.bind_ok, Std.bind_ok, Std.bind_ok, Std.bind_ok,
          Std.bind_ok, Std.bind_ok]
        exact hnext
  · rw [ite_eq_right hsh, Std.bind_ok]
    dsimp only [lift]
    rw [Std.bind_ok, Std.bind_ok, Std.bind_ok]
    exact hnext

private theorem tryFromU32Usize_ok_sd {u : Std.Usize} {k : Nat}
    (hu : u.val = k) (hk : k < 2 ^ 32) :
    core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from u =
      .ok (.Ok (u32OfSd k hk)) := by
  unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar
  have hle : u.val ≤ UScalar.max .U32 := by
    simp only [UScalar.max, UScalarTy.U32_numBits_eq]; omega
  rw [ite_eq_left hle]
  congr 2; apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, hu]
  exact Nat.mod_eq_of_lt hk

private theorem tryFromUsizeU64_ok_sd (w64 : System.Platform.numBits = 64) {k : Nat}
    (hk : k < 2 ^ 64) :
    Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from (u64OfSd k hk) =
      .ok (.Ok (usizeOfSd w64 k hk)) := by
  unfold Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from core.num.tryFromUScalar
  have hnb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  have hle : (u64OfSd k hk).val ≤ UScalar.max .Usize := by
    simp only [UScalar.max, hnb]; change k ≤ 2 ^ 64 - 1; omega
  rw [ite_eq_left hle]
  congr 2; apply UScalar.eq_of_val_eq
  have hcv : (UScalar.cast UScalarTy.Usize (u64OfSd k hk)).val = k % 2 ^ 64 := by
    rw [UScalar.cast_val_eq, hnb]; rfl
  exact hcv.trans (Nat.mod_eq_of_lt hk)

private theorem compact_str_name_in_true_write_empty (w64 : System.Platform.numBits = 64)
    {e : Kernel.env.Environment} {cni : Kernel.env.CompactNameIntern}
    {keys : List Kernel.env.NameKey} {n : Nat}
    {part : Str} {b : Std.U8} {h : Std.U32} {slotIdx : Std.Usize}
    (hf : CompactFreshEnv e cni keys n) (hn_le : n ≤ 2)
    (hs : part.val = [b]) (h35 : b ≠ 35#u8) (h46 : b ≠ 46#u8) (h194 : b ≠ 194#u8)
    (hslot_lt : slotIdx.val < 512)
    (hslot_empty : cni.slots.val[slotIdx.val]'(by have := hf.2.1; omega) = (0#u32, 0#u32)) :
    ∃ (e' : Kernel.env.Environment) (cni' : Kernel.env.CompactNameIntern),
      Kernel.env.Environment.str_name_in_loop part (fun r => some (r.getD cni))
        e.decls e.names e.name_map e.name_keys e.name_intern e.checking_cache
        e.decls_ledger e.names_ledger e.last_label e.saved_decls_undo e.written
        0#u32 "" true cni h 511#usize slotIdx e.name_keys.tail.slice =
        .ok (u32OfSd n (by omega), e', "") ∧
      CompactFreshEnv e' cni' (keys ++ [.Str 0#u32 part]) (n + 1) ∧
      cni'.slots.val = cni.slots.val.set slotIdx.val (h, u32OfSd (n + 1) (by omega)) := by
  obtain ⟨hcni_eq, hslots_len, hclen, hn_bl, hn_vals, hn_len,
    hk_bl, hk_vals, hk_tail, hk_len, hhold, hnm_fl, hnm_un, hnm_le, hll_le, hwr⟩ := hf
  rw [Kernel.env.Environment.str_name_in_loop.eq_def]
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Std.U32))
      cni.slots slotIdx = .ok (0#u32, 0#u32) := by
    rw [vec_index_usize_ok_sd cni.slots slotIdx (by omega)]; exact congrArg Result.ok hslot_empty
  rw [hidx, Std.bind_ok]
  dsimp only [uncurry]
  rw [ite_eq_left rfl]
  obtain ⟨lenU, hlenU, hlenU_val⟩ := arena_len_concrete_sd w64 e.names hn_bl (by omega)
  rw [hlenU, Std.bind_ok]
  let nU32 : Std.U32 := u32OfSd n (by omega)
  rw [tryFromU32Usize_ok_sd (hlenU_val.trans hn_len) (by omega), Std.bind_ok]
  unfold core.result.Result.expect
  rw [Std.bind_ok]
  have hn_lt_max : nU32 < core.num.U32.MAX := by
    change n < (core.num.U32.MAX).val
    have : (core.num.U32.MAX).val = 2 ^ 32 - 1 := by decide
    omega
  have hm_ok : massert (u32OfSd n (by omega) < core.num.U32.MAX) = .ok () := by
    unfold massert; simp [nU32] at hn_lt_max; simp [hn_lt_max]
  rw [hm_ok, Std.bind_ok]
  dsimp only [lift]
  rw [Std.bind_ok, Std.bind_ok, Std.bind_ok]
  have h1u : (1#usize).val = 1 := rfl
  have h3u : (3#usize).val = 3 := rfl
  have h4u : (4#usize).val = 4 := rfl
  have hno_grow : ¬ (Std.Usize.wrapping_mul (Std.Usize.wrapping_add cni.len 1#usize) 4#usize >=
      Std.Usize.wrapping_mul (alloc.vec.Vec.len cni.slots) 3#usize) := by
    have h1 : (Std.Usize.wrapping_add cni.len 1#usize).val = n + 1 := by
      rw [usize_wrapping_add_val_sd w64 cni.len 1#usize (by omega), hclen, h1u]
    have h2 : (Std.Usize.wrapping_mul (Std.Usize.wrapping_add cni.len 1#usize) 4#usize).val = (n + 1) * 4 := by
      rw [usize_wrapping_mul_val_sd w64 _ 4#usize (by rw [h1, h4u]; omega), h1, h4u]
    have h3 : (alloc.vec.Vec.len cni.slots).val = 512 := hslots_len
    have h4 : (Std.Usize.wrapping_mul (alloc.vec.Vec.len cni.slots) 3#usize).val = 1536 := by
      rw [usize_wrapping_mul_val_sd w64 _ 3#usize (by rw [h3, h3u]; omega), h3, h3u]
    change ¬ ((Std.Usize.wrapping_mul (Std.Usize.wrapping_add cni.len 1#usize) 4#usize).val ≥
      (Std.Usize.wrapping_mul (alloc.vec.Vec.len cni.slots) 3#usize).val)
    rw [h2, h4]; omega
  rw [ite_eq_right hno_grow]
  rw [Std.bind_ok]
  let np1U32 : Std.U32 := u32OfSd (n + 1) (by omega)
  have hadd_n1 : Std.U32.wrapping_add nU32 1#u32 = np1U32 := by
    apply UScalar.eq_of_val_eq
    have h1u32 : (1#u32).val = 1 := rfl
    rw [u32_wrapping_add_val_sd nU32 1#u32 (by change n + (1#u32).val < 2 ^ 32; omega), h1u32]; rfl
  rw [hadd_n1]
  obtain ⟨back, hmut, hback_val, _⟩ := vec_index_mut_ok_sd cni.slots slotIdx (by omega)
  rw [hslot_empty] at hmut
  rw [hmut, Std.bind_ok]
  dsimp only [uncurry]
  rw [Std.bind_ok, Std.bind_ok]
  let cni' : Kernel.env.CompactNameIntern :=
    { slots := back (h, np1U32), len := Std.Usize.wrapping_add cni.len 1#usize }
  have hpart_arc : alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from part = .ok part := rfl
  rw [hpart_arc, Std.bind_ok, format_str_display_root_plain_sd w64 e.names hs h35 h46 h194, Std.bind_ok]
  dsimp only [uncurry, Option.getD]
  let eMid : Kernel.env.Environment := { e with compact_name_intern := some cni' }
  obtain ⟨e', hrec, han_b, han_t, hak_b, hak_t, hcni', hwr', hhold', hm_fl', hm_un', hm_le', hll'⟩ :=
    record_new_name_track_true_sd w64 (e := eMid) (n := nU32) (key := .Str 0#u32 part) (disp := part)
      (by change e.names.tail.val.length < 16; omega)
      (by change e.name_keys.tail.val.length < 16; rw [hk_tail, hk_len]; omega)
      hhold hnm_fl hnm_un
      (by change e.name_map.deref.local.contents.entries.length < 16; omega)
      (by change e.last_label.val < 16; omega)
  rw [hrec, Std.bind_ok]
  dsimp only [uncurry]
  rw [Std.bind_ok]
  have hclen' : cni'.len.val = n + 1 := by
    change (Std.Usize.wrapping_add cni.len 1#usize).val = n + 1
    rw [usize_wrapping_add_val_sd w64 cni.len 1#usize (by omega), hclen, h1u]
  refine ⟨e', cni', rfl, ?_, hback_val (h, np1U32)⟩
  exact ⟨hcni', by rw [hback_val, List.length_set, hslots_len], hclen',
    by rw [han_b]; exact hn_bl, by rw [han_b]; exact hn_vals,
    by rw [han_t, List.length_append, hn_len]; rfl,
    by rw [hak_b]; exact hk_bl, by rw [hak_b]; exact hk_vals,
    by rw [hak_t, hk_tail], by rw [List.length_append, hk_len]; rfl,
    hhold', hm_fl', hm_un', by dsimp only [eMid] at hm_le'; omega,
    by dsimp only [eMid] at hll'; omega, hwr'.trans hwr⟩

private theorem compact_str_name_insert_first_sd (w64 : System.Platform.numBits = 64)
    {e1 : Kernel.env.Environment} {cni1 : Kernel.env.CompactNameIntern} {h1 : Std.U32}
    (hf1 : CompactFreshEnv e1 cni1 [.Root] 1)
    (hslots1 : cni1.slots.val = (List.replicate 512 (0#u32, 0#u32)).set 0 (0#u32, 1#u32))
    (hhash1 : Kernel.env.CompactNameIntern.hash_str 0#u32 (toStr "f") = .ok h1) :
    ∃ (e2 : Kernel.env.Environment) (cni2 : Kernel.env.CompactNameIntern) (idx1 : Nat),
      Kernel.env.Environment.str_name e1 0#u32 (toStr "f") = .ok (1#u32, e2) ∧
      CompactFreshEnv e2 cni2 [.Root, .Str 0#u32 (toStr "f")] 2 ∧
      0 < idx1 ∧ idx1 < 512 ∧
      cni2.slots.val = cni1.slots.val.set idx1 (h1, 2#u32) := by
  have hf_val : (toStr "f").val = [102#u8] := by
    rw [toStr_val "f" (by rw [u32_max_eq_sd]; decide)]; decide
  unfold Kernel.env.Environment.str_name Kernel.env.Environment.str_name_in
  unfold alloc.string.String.new
  rw [Std.bind_ok, hf1.1]
  unfold core.option.Option.as_mut
  rw [Std.bind_ok]
  dsimp only [uncurry]
  rw [hhash1, Std.bind_ok]
  have hlen_slots : alloc.vec.Vec.len cni1.slots = 512#usize :=
    UScalar.eq_of_val_eq (by change cni1.slots.val.length = 512; exact hf1.2.1)
  have hmask : Std.Usize.wrapping_sub 512#usize 1#usize = 511#usize :=
    UScalar.eq_of_val_eq (usize_wrapping_sub_val_sd w64 512#usize 1#usize (by decide))
  have htail_nk : Kernel.verified_arena.Arena.unfrozen_tail e1.name_keys =
      .ok e1.name_keys.tail.slice := by
    unfold Kernel.verified_arena.Arena.unfrozen_tail Kernel.storage.Base.is_empty
    dsimp only [lift]
    rw [Std.bind_ok, hf1.2.2.2.2.2.2.1]
    simp only [decide_true, Std.bind_ok, ↓reduceIte, alloc.vec.Vec.as_slice]
  dsimp only [lift]
  rw [hlen_slots, hmask, Std.bind_ok, Std.bind_ok, Std.bind_ok, htail_nk, Std.bind_ok]
  have hlen512 : cni1.slots.val.length = 512 := hf1.2.1
  let slot0 : Std.Usize := UScalar.cast .Usize h1 &&& 511#usize
  have hslot0_lt : slot0.val < 512 := by
    rw [usize_and_511_val_sd]; exact Nat.mod_lt _ (by decide)
  by_cases hs0 : slot0 = 0#usize
  · have hstep0 : Std.Usize.wrapping_add slot0 1#usize &&& 511#usize = 1#usize := by
      apply UScalar.eq_of_val_eq
      rw [hs0, usize_and_511_val_sd, usize_wrapping_add_val_sd w64 0#usize 1#usize (by decide)]
      decide
    have hslot0_root : cni1.slots.val[slot0.val]'(by omega) = (0#u32, 1#u32) := by
      have hs0v : slot0.val = 0 := by rw [hs0]; rfl
      simp only [hslots1, hs0v]
      exact List.getElem_set_self (by rw [List.length_set, List.length_replicate]; decide)
    have h1v : (1#usize).val = 1 := rfl
    have hslot1_empty : cni1.slots.val[(1#usize).val]'(by omega) = (0#u32, 0#u32) := by
      simp only [hslots1, h1v]
      rw [List.getElem_set_ne (by decide)]
      exact List.getElem_replicate (by rw [List.length_replicate]; decide)
    obtain ⟨e2, cni2, hloop1, hf2, hslots2⟩ :=
      compact_str_name_in_true_write_empty w64 hf1 (by omega) hf_val (by decide) (by decide) (by decide)
        (h := h1) (slotIdx := 1#usize) (by decide) hslot1_empty
    have hloop0 := compact_str_name_in_true_skip_slot w64 hf1.2.1 hslot0_lt hslot0_root
      (by decide) (fun _ => ⟨by rw [hf1.2.2.2.2.2.2.2.2.1]; decide, by simp [hf1.2.2.2.2.2.2.2.2.1]⟩)
      (hstep0 ▸ hloop1)
    rw [hloop0, Std.bind_ok]
    exact ⟨e2, cni2, 1, rfl, hf2, by decide, by decide, hslots2⟩
  · have hs0_pos : 0 < slot0.val := by
      by_contra hle; apply hs0; exact UScalar.eq_of_val_eq (by change slot0.val = 0; omega)
    have hslot0_empty : cni1.slots.val[slot0.val]'(by omega) = (0#u32, 0#u32) := by
      simp only [hslots1]
      rw [List.getElem_set_ne (by omega : 0 ≠ slot0.val)]
      exact List.getElem_replicate (by rw [List.length_replicate]; omega)
    obtain ⟨e2, cni2, hloop0, hf2, hslots2⟩ :=
      compact_str_name_in_true_write_empty w64 hf1 (by omega) hf_val (by decide) (by decide) (by decide)
        (h := h1) (slotIdx := slot0) hslot0_lt hslot0_empty
    rw [hloop0, Std.bind_ok]
    exact ⟨e2, cni2, slot0.val, rfl, hf2, hs0_pos, hslot0_lt, hslots2⟩

private theorem compact_str_name_insert_second_sd (w64 : System.Platform.numBits = 64)
    {e2 : Kernel.env.Environment} {cni2 : Kernel.env.CompactNameIntern}
    {h1 h2 : Std.U32} {idx1 : Nat}
    (hf2 : CompactFreshEnv e2 cni2 [.Root, .Str 0#u32 (toStr "f")] 2)
    (hidx1_pos : 0 < idx1) (hidx1_lt : idx1 < 512)
    (hslots2 : cni2.slots.val =
      ((List.replicate 512 (0#u32, 0#u32)).set 0 (0#u32, 1#u32)).set idx1 (h1, 2#u32))
    (hhash2 : Kernel.env.CompactNameIntern.hash_str 0#u32 (toStr "g") = .ok h2) :
    ∃ (e3 : Kernel.env.Environment) (cni3 : Kernel.env.CompactNameIntern),
      Kernel.env.Environment.str_name e2 0#u32 (toStr "g") = .ok (2#u32, e3) ∧
      CompactFreshEnv e3 cni3 [.Root, .Str 0#u32 (toStr "f"), .Str 0#u32 (toStr "g")] 3 := by
  have hg_val : (toStr "g").val = [103#u8] := by
    rw [toStr_val "g" (by rw [u32_max_eq_sd]; decide)]; decide
  have hf_val : (toStr "f").val = [102#u8] := by
    rw [toStr_val "f" (by rw [u32_max_eq_sd]; decide)]; decide
  have hfg_ne : (toStr "f").val ≠ (toStr "g").val := by rw [hf_val, hg_val]; decide
  unfold Kernel.env.Environment.str_name Kernel.env.Environment.str_name_in
  unfold alloc.string.String.new
  rw [Std.bind_ok, hf2.1]
  unfold core.option.Option.as_mut
  rw [Std.bind_ok]
  dsimp only [uncurry]
  rw [hhash2, Std.bind_ok]
  have hlen_slots : alloc.vec.Vec.len cni2.slots = 512#usize :=
    UScalar.eq_of_val_eq (by change cni2.slots.val.length = 512; exact hf2.2.1)
  have hmask : Std.Usize.wrapping_sub 512#usize 1#usize = 511#usize :=
    UScalar.eq_of_val_eq (usize_wrapping_sub_val_sd w64 512#usize 1#usize (by decide))
  have htail_nk : Kernel.verified_arena.Arena.unfrozen_tail e2.name_keys =
      .ok e2.name_keys.tail.slice := by
    unfold Kernel.verified_arena.Arena.unfrozen_tail Kernel.storage.Base.is_empty
    dsimp only [lift]
    rw [Std.bind_ok, hf2.2.2.2.2.2.2.1]
    simp only [decide_true, Std.bind_ok, ↓reduceIte, alloc.vec.Vec.as_slice]
  dsimp only [lift]
  rw [hlen_slots, hmask, Std.bind_ok, Std.bind_ok, Std.bind_ok, htail_nk, Std.bind_ok]
  have hlen512 : cni2.slots.val.length = 512 := hf2.2.1
  have hslot_empty_of : ∀ (j : Std.Usize) (hj : j.val < 512), j.val ≠ 0 → j.val ≠ idx1 →
      cni2.slots.val[j.val]'(by omega) = (0#u32, 0#u32) := by
    intro j hj h0 h1'
    simp only [hslots2]
    rw [List.getElem_set_ne (by omega : idx1 ≠ j.val), List.getElem_set_ne (by omega : 0 ≠ j.val)]
    exact List.getElem_replicate (by rw [List.length_replicate]; omega)
  have h0v : (0#usize).val = 0 := rfl
  have hslot_zero : cni2.slots.val[(0#usize).val]'(by omega) = (0#u32, 1#u32) := by
    simp only [hslots2, h0v]
    rw [List.getElem_set_ne (by omega : idx1 ≠ 0)]
    exact List.getElem_set_self (by rw [List.length_set, List.length_replicate]; decide)
  have hslot_idx1 : ∀ (j : Std.Usize) (hj : j.val = idx1),
      cni2.slots.val[j.val]'(by omega) = (h1, 2#u32) := by
    intro j hj
    simp only [hslots2, hj]
    exact List.getElem_set_self (by
      rw [List.length_set, List.length_set, List.length_replicate]; exact hidx1_lt)
  have hskip_zero : ∀ {res},
      Kernel.env.Environment.str_name_in_loop (toStr "g") (fun r => some (r.getD cni2))
        e2.decls e2.names e2.name_map e2.name_keys e2.name_intern e2.checking_cache
        e2.decls_ledger e2.names_ledger e2.last_label e2.saved_decls_undo e2.written
        0#u32 "" true cni2 h2 511#usize 1#usize e2.name_keys.tail.slice = .ok res →
      Kernel.env.Environment.str_name_in_loop (toStr "g") (fun r => some (r.getD cni2))
        e2.decls e2.names e2.name_map e2.name_keys e2.name_intern e2.checking_cache
        e2.decls_ledger e2.names_ledger e2.last_label e2.saved_decls_undo e2.written
        0#u32 "" true cni2 h2 511#usize 0#usize e2.name_keys.tail.slice = .ok res := by
    intro res hnext
    have hstep0 : Std.Usize.wrapping_add 0#usize 1#usize &&& 511#usize = 1#usize := by
      apply UScalar.eq_of_val_eq
      rw [usize_and_511_val_sd, usize_wrapping_add_val_sd w64 0#usize 1#usize (by decide)]
      decide
    exact compact_str_name_in_true_skip_slot w64 hf2.2.1 (by decide) hslot_zero (by decide)
      (fun _ => ⟨by rw [hf2.2.2.2.2.2.2.2.2.1]; decide, by simp [hf2.2.2.2.2.2.2.2.2.1]⟩)
      (hstep0.symm ▸ hnext)
  have hskip_idx1 : ∀ (j : Std.Usize) {res}, j.val = idx1 →
      Kernel.env.Environment.str_name_in_loop (toStr "g") (fun r => some (r.getD cni2))
        e2.decls e2.names e2.name_map e2.name_keys e2.name_intern e2.checking_cache
        e2.decls_ledger e2.names_ledger e2.last_label e2.saved_decls_undo e2.written
        0#u32 "" true cni2 h2 511#usize (Std.Usize.wrapping_add j 1#usize &&& 511#usize)
        e2.name_keys.tail.slice = .ok res →
      Kernel.env.Environment.str_name_in_loop (toStr "g") (fun r => some (r.getD cni2))
        e2.decls e2.names e2.name_map e2.name_keys e2.name_intern e2.checking_cache
        e2.decls_ledger e2.names_ledger e2.last_label e2.saved_decls_undo e2.written
        0#u32 "" true cni2 h2 511#usize j e2.name_keys.tail.slice = .ok res := by
    intro j res hj hnext
    exact compact_str_name_in_true_skip_slot w64 hf2.2.1 (by omega) (hslot_idx1 j hj) (by decide)
      (fun _ => ⟨by rw [hf2.2.2.2.2.2.2.2.2.1]; decide, by
        simp only [hf2.2.2.2.2.2.2.2.2.1]; exact fun _ => hfg_ne⟩)
      hnext
  let slot0 : Std.Usize := UScalar.cast .Usize h2 &&& 511#usize
  have hslot0_lt : slot0.val < 512 := by
    rw [usize_and_511_val_sd]; exact Nat.mod_lt _ (by decide)
  change ∃ e3 cni3,
    (do let (i, self1, _) ← Kernel.env.Environment.str_name_in_loop (toStr "g")
          (fun r => some (r.getD cni2)) e2.decls e2.names e2.name_map e2.name_keys e2.name_intern
          e2.checking_cache e2.decls_ledger e2.names_ledger e2.last_label e2.saved_decls_undo
          e2.written 0#u32 "" true cni2 h2 511#usize slot0 e2.name_keys.tail.slice
        Result.ok (i, self1)) = Result.ok (2#u32, e3) ∧
    CompactFreshEnv e3 cni3 [.Root, .Str 0#u32 (toStr "f"), .Str 0#u32 (toStr "g")] 3
  by_cases hs0_z : slot0.val = 0
  · have hs0_eq0 : slot0 = 0#usize := UScalar.eq_of_val_eq hs0_z
    rw [hs0_eq0]
    by_cases h1_eq : idx1 = 1
    · obtain ⟨e3, cni3, hloop2, hf3, _⟩ :=
        compact_str_name_in_true_write_empty w64 hf2 (by omega) hg_val (by decide) (by decide) (by decide)
          (slotIdx := 2#usize) (by decide) (hslot_empty_of 2#usize (by decide) (by decide) (by change 2 ≠ idx1; omega))
      have hstep1 : Std.Usize.wrapping_add 1#usize 1#usize &&& 511#usize = 2#usize := by
        apply UScalar.eq_of_val_eq
        rw [usize_and_511_val_sd, usize_wrapping_add_val_sd w64 1#usize 1#usize (by decide)]
        decide
      have hloop0 := hskip_zero (hskip_idx1 1#usize h1_eq.symm (hstep1.symm ▸ hloop2))
      rw [hloop0, Std.bind_ok]; exact ⟨e3, cni3, rfl, hf3⟩
    · obtain ⟨e3, cni3, hloop1, hf3, _⟩ :=
        compact_str_name_in_true_write_empty w64 hf2 (by omega) hg_val (by decide) (by decide) (by decide)
          (slotIdx := 1#usize) (by decide) (hslot_empty_of 1#usize (by decide) (by decide) (by change 1 ≠ idx1; omega))
      rw [hskip_zero hloop1, Std.bind_ok]; exact ⟨e3, cni3, rfl, hf3⟩
  · by_cases hs0_i : slot0.val = idx1
    · let slot1 : Std.Usize := Std.Usize.wrapping_add slot0 1#usize &&& 511#usize
      have hslot1_val : slot1.val = (idx1 + 1) % 512 := by
        have h1u : (1#usize).val = 1 := rfl
        rw [usize_and_511_val_sd, usize_wrapping_add_val_sd w64 slot0 1#usize (by omega), hs0_i, h1u]
      have hslot1_lt : slot1.val < 512 := by rw [hslot1_val]; exact Nat.mod_lt _ (by decide)
      by_cases hs1_z : slot1.val = 0
      · have hs1_eq0 : slot1 = 0#usize := UScalar.eq_of_val_eq hs1_z
        have hidx1_511 : idx1 = 511 := by omega
        obtain ⟨e3, cni3, hloop2, hf3, _⟩ :=
          compact_str_name_in_true_write_empty w64 hf2 (by omega) hg_val (by decide) (by decide) (by decide)
            (slotIdx := 1#usize) (by decide) (hslot_empty_of 1#usize (by decide) (by decide) (by change 1 ≠ idx1; omega))
        have hloop0 := hskip_idx1 slot0 hs0_i (hs1_eq0.symm ▸ hskip_zero hloop2)
        rw [hloop0, Std.bind_ok]; exact ⟨e3, cni3, rfl, hf3⟩
      · have hs1_nei : slot1.val ≠ idx1 := by omega
        obtain ⟨e3, cni3, hloop1, hf3, _⟩ :=
          compact_str_name_in_true_write_empty w64 hf2 (by omega) hg_val (by decide) (by decide) (by decide)
            (slotIdx := slot1) hslot1_lt (hslot_empty_of slot1 hslot1_lt hs1_z hs1_nei)
        have hloop0 := hskip_idx1 slot0 hs0_i hloop1
        rw [hloop0, Std.bind_ok]; exact ⟨e3, cni3, rfl, hf3⟩
    · obtain ⟨e3, cni3, hloop0, hf3, _⟩ :=
        compact_str_name_in_true_write_empty w64 hf2 (by omega) hg_val (by decide) (by decide) (by decide)
          (slotIdx := slot0) hslot0_lt (hslot_empty_of slot0 hslot0_lt hs0_z hs0_i)
      rw [hloop0, Std.bind_ok]; exact ⟨e3, cni3, rfl, hf3⟩

private theorem indexMap_get_small_identity_sd (w64 : System.Platform.numBits = 64)
    {im : Kernel.parse.IndexMap} {k : Nat}
    (hk_lt : k < im.identity.val) (hk_u32 : k < 2 ^ 32) :
    Kernel.parse.IndexMap.get im (.Small (u64OfSd k (by omega))) =
      .ok (some (u32OfSd k hk_u32)) := by
  unfold Kernel.parse.IndexMap.get
  dsimp only
  rw [tryFromUsizeU64_ok_sd w64 (by omega), Std.bind_ok]
  dsimp only
  have hlt_id : usizeOfSd w64 k (by omega) < im.identity := hk_lt
  rw [ite_eq_left hlt_id]
  dsimp only [lift]
  rw [Std.bind_ok]
  congr 2
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
  exact Nat.mod_eq_of_lt hk_u32

private theorem indexMap_get_small_miss_sd (w64 : System.Platform.numBits = 64)
    {im : Kernel.parse.IndexMap} {k : Nat}
    (hk_ge : im.identity.val ≤ k) (hk_lt : k < 16)
    (hdense : im.dense.val = []) (hsparse : im.sparse.contents.entries = []) :
    Kernel.parse.IndexMap.get im (.Small (u64OfSd k (by omega))) = .ok none := by
  unfold Kernel.parse.IndexMap.get
  dsimp only
  rw [tryFromUsizeU64_ok_sd w64 (by omega), Std.bind_ok]
  dsimp only
  have hnot_lt : ¬ (usizeOfSd w64 k (by omega) < im.identity) := by
    change ¬ (k < im.identity.val); omega
  rw [ite_eq_right hnot_lt]
  dsimp only [lift]
  rw [Std.bind_ok, slice_get_usize_eq, Std.bind_ok]
  have hdd : im.dense.deref.val = [] := by simp [alloc.vec.Vec.deref, Slice.from_val, hdense]
  rw [hdd]
  simp only [List.getElem?_nil]
  unfold std.collections.hash.map.HashMap.get
  rw [hsparse]
  unfold KernelModel.FiniteMap.search
  rw [Std.bind_ok]
  dsimp only [Option.map]
  rw [Std.bind_ok]
  rfl

private theorem indexMap_insert_next_identity_sd (w64 : System.Platform.numBits = 64)
    {im : Kernel.parse.IndexMap} {k : Nat}
    (hid : im.identity.val = k) (hk_lt : k < 16)
    (hdense : im.dense.val = []) (hsparse : im.sparse.contents.entries = [])
    (hundo : im.undo = none) :
    Kernel.parse.IndexMap.insert im (.Small (u64OfSd k (by omega)))
        (u32OfSd k (by omega)) =
      .ok { im with identity := usizeOfSd w64 (k + 1) (by omega) } := by
  have hnb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  unfold Kernel.parse.IndexMap.insert
  dsimp only
  rw [tryFromUsizeU64_ok_sd w64 (by omega), Std.bind_ok]
  dsimp only
  have hlen_eq : Kernel.parse.IndexMap.len im = .ok (usizeOfSd w64 k (by omega)) := by
    unfold Kernel.parse.IndexMap.len
    dsimp only; congr 1; apply UScalar.eq_of_val_eq
    have hd0 : (alloc.vec.Vec.len im.dense).val = 0 := by change im.dense.val.length = 0; rw [hdense]; rfl
    rw [usize_wrapping_add_val_sd w64 im.identity (alloc.vec.Vec.len im.dense) (by omega), hid, hd0, Nat.add_zero]
    rfl
  rw [hlen_eq, Std.bind_ok]
  rw [ite_eq_right (show ¬ (usizeOfSd w64 k (by omega) < usizeOfSd w64 k (by omega)) by
    change ¬ (k < k); omega)]
  have room : (usizeOfSd w64 k (by omega) != core.num.Usize.MAX) = true := by
    simp [usizeOfSd, core.num.Usize.MAX, usize_max_eq_sd w64]
    omega
  rw [ite_eq_left rfl, ite_eq_left room]
  have hrem : std.collections.hash.map.HashMap.remove Kernel.ingest.Index.Insts.CoreCmpEq
      Kernel.ingest.Index.Insts.CoreHashHash
      Kernel.rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (Kernel.core.borrow.Borrow.Blanket Kernel.ingest.Index)
      Kernel.ingest.Index.Insts.CoreHashHash Kernel.ingest.Index.Insts.CoreCmpEq
      im.sparse (.Small (u64OfSd k (by omega))) = .ok (none, im.sparse) := by
    unfold std.collections.hash.map.HashMap.remove
    rw [hsparse]
    unfold KernelModel.FiniteMap.search
    rw [Std.bind_ok]
  rw [hrem, Std.bind_ok]
  dsimp only [uncurry]
  rw [hundo]
  unfold Kernel.parse.IndexMap.push_fresh
  have hempty : alloc.vec.Vec.is_empty alloc.alloc.Global im.dense = .ok true := by
    unfold alloc.vec.Vec.is_empty; simp [hdense]
  rw [hempty, Std.bind_ok, ite_eq_left rfl]
  dsimp only [lift]
  rw [Std.bind_ok]
  have hcast : UScalar.cast .Usize (u32OfSd k (by omega)) = im.identity := by
    apply UScalar.eq_of_val_eq
    have hcv : (UScalar.cast UScalarTy.Usize (u32OfSd k (by omega))).val = k % 2 ^ 64 := by
      rw [UScalar.cast_val_eq, hnb]; rfl
    rw [hcv, hid]; exact Nat.mod_eq_of_lt (by omega)
  rw [ite_eq_left hcast, Std.bind_ok, Std.bind_ok, Std.bind_ok]
  apply congrArg Result.ok
  cases im; congr 1
  apply UScalar.eq_of_val_eq
  have h1u : (1#usize).val = 1 := rfl
  rw [usize_wrapping_add_val_sd w64 _ 1#usize (by omega), hid, h1u]; rfl

private theorem parse_input_name_record_plain_sd (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} {e' : Kernel.env.Environment} {part : Str} {k : Nat}
    (hk_pos : 0 < k) (hk_lt : k < 16)
    (hid : self.names.identity.val = k)
    (hdense : self.names.dense.val = [])
    (hsparse : self.names.sparse.contents.entries = [])
    (hundo : self.names.undo = none)
    (hplen : part.val.length = 1)
    (hstr : Kernel.env.Environment.str_name self.env 0#u32 part =
      .ok (u32OfSd k (by omega), e')) :
    let im' := { self.names with identity := usizeOfSd w64 (k + 1) (by omega) }
    Kernel.parse.Input.name_record self (.Small (u64OfSd k (by omega)))
        (.Small 0#u64) (.Str part) =
      .ok (.Ok (), { self with env := e', names := im' }) ∧
    Kernel.parse.Input.commit_term self (.Name (.Small (u64OfSd k (by omega)))
        (.Small 0#u64) (.Str part)) =
      .ok (.Ok none, { self with env := e', names := im' }) := by
  have hnr : Kernel.parse.Input.name_record self (.Small (u64OfSd k (by omega)))
      (.Small 0#u64) (.Str part) =
      .ok (.Ok (), { self with env := e', names := { self.names with identity := usizeOfSd w64 (k + 1) (by omega) } }) := by
    unfold Kernel.parse.Input.name_record Kernel.parse.IndexMap.contains_key
    rw [indexMap_get_small_miss_sd w64 (by omega) hk_lt hdense hsparse, Std.bind_ok]
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    unfold Kernel.parse.Input.name_index
    have h0u64 : (0#u64 : Std.U64) = u64OfSd 0 (by decide) := UScalar.eq_of_val_eq rfl
    rw [h0u64, indexMap_get_small_identity_sd w64 (k := 0) (by omega) (by decide), Std.bind_ok]
    unfold core.option.Option.ok_or_else
    dsimp only
    rw [Std.bind_ok]
    dsimp only
    have h0u32 : u32OfSd 0 (by decide) = 0#u32 := UScalar.eq_of_val_eq rfl
    rw [h0u32]
    have hread : Kernel.parse.views.Input.read_name_part self part = .ok self := by
      unfold Kernel.parse.views.Input.read_name_part
      have hlp : core.str.Str.len part = .ok 1#usize := by
        unfold core.str.Str.len; congr 1; exact UScalar.eq_of_val_eq hplen
      have hlc : core.str.Str.len Kernel.parse.views.COPY = .ok 10#usize := by
        unfold core.str.Str.len Kernel.parse.views.COPY
        congr 1; apply UScalar.eq_of_val_eq
        change (toStr "_leap_copy").val.length = 10
        rw [toStr_val "_leap_copy" (by rw [u32_max_eq_sd]; decide)]; decide
      rw [hlp, Std.bind_ok, hlc, Std.bind_ok, ite_eq_right (by decide)]
    rw [hread, Std.bind_ok, hstr, Std.bind_ok]
    dsimp only [uncurry]
    rw [indexMap_insert_next_identity_sd w64 hid hk_lt hdense hsparse hundo, Std.bind_ok]
  refine ⟨hnr, ?_⟩
  unfold Kernel.parse.Input.commit_term
  dsimp only
  rw [hnr, Std.bind_ok]
  dsimp only [uncurry]

private theorem module_views_default_local_empty_sd {mv : Kernel.parse.views.ModuleViews}
    (hmv : Kernel.parse.views.ModuleViews.Insts.CoreDefaultDefault.default = .ok mv) :
    mv.local.flat = none ∧ mv.local.local.contents.entries = [] := by
  unfold Kernel.parse.views.ModuleViews.Insts.CoreDefaultDefault.default at hmv
  obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv; obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
  obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv; obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
  obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv; obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
  obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv; obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
  obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv; obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
  obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv; obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
  obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv; obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
  obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv; obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
  obtain ⟨m7, hm7, hmv⟩ := bind_eq_ok hmv
  obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv; obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
  obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
  obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
  obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
  obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
  obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
  have := Result.ok_injective hmv; subst this
  unfold Kernel.storage.Map.Insts.CoreDefaultDefault.default at hm7
  obtain ⟨hm, hhm, hm7⟩ := bind_eq_ok hm7
  obtain ⟨_, _, hm7⟩ := bind_eq_ok hm7
  have := Result.ok_injective hm7; subst this
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
  have := Result.ok_injective hhm; subst this
  exact ⟨rfl, rfl⟩

private theorem parse_input_new_extra_sd (w64 : System.Platform.numBits = 64)
    {threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner}
    {s0 : Kernel.parse.Input} (hnew : Kernel.parse.Input.new threads = .ok s0) :
    s0.names.identity = 1#usize ∧ s0.names.dense.val = [] ∧
    s0.names.sparse.contents.entries = [] ∧ s0.names.undo = none ∧
    s0.levels.identity = 1#usize ∧ s0.levels.dense.val = [] ∧
    s0.levels.sparse.contents.entries = [] ∧ s0.levels.undo = none ∧
    s0.exprs.identity = 0#usize ∧ s0.exprs.dense.val = [] ∧
    s0.exprs.sparse.contents.entries = [] ∧ s0.exprs.undo = none ∧
    s0.import_hints = true ∧
    s0.views.local.flat = none ∧ s0.views.local.local.contents.entries = [] ∧
    s0.env.names_ledger.holders.val = [] ∧
    s0.env.name_map.deref.flat = none ∧ s0.env.name_map.deref.undo = none ∧
    s0.env.name_map.deref.local.contents.entries.length ≤ 1 ∧
    s0.env.names.tail.val.length = 1 ∧
    s0.t.u.levels.base.deref.len = 0#usize ∧ s0.t.u.levels.base.deref.values.val = [] ∧
    s0.t.u.levels.tail.val = [.Zero] ∧
    s0.t.scope.packed.base.deref.len = 0#usize ∧ s0.t.scope.packed.base.deref.values.val = [] ∧
    s0.t.scope.packed.tail.val = [] ∧
    s0.t.scope.base_len = 0#usize ∧ s0.t.scope.hints.packed = none ∧
    s0.t.scope.hints.heads.tail.contents.entries = [] ∧
    s0.t.scope.hints.heads.base.deref.flat = none ∧
    s0.t.scope.hints.heads.base.deref.undo = none ∧
    s0.t.scope.hints.heads.base.deref.local.contents.entries = [] ∧
    s0.t.scope.hints.heads.private = false ∧ s0.t.scope.hints.heads.leases = 0#usize ∧
    (∃ m_ni, Kernel.storage.Map.Insts.CoreDefaultDefault.default Kernel.env.NameKey Std.U32 = .ok m_ni) := by
  have him_def : ∀ {im}, Kernel.parse.IndexMap.Insts.CoreDefaultDefault.default = .ok im →
      im.identity = 0#usize ∧ im.dense.val = [] ∧ im.sparse.contents.entries = [] ∧ im.undo = none := by
    intro im h
    unfold Kernel.parse.IndexMap.Insts.CoreDefaultDefault.default at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have := Result.ok_injective h; subst this
    unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hv
    have hv' := Result.ok_injective hv; subst hv'
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    have hhm' := Result.ok_injective hhm; subst hhm'
    unfold core.option.Option.Insts.CoreDefaultDefault.default at ho
    have ho' := Result.ok_injective ho; subst ho'
    exact ⟨rfl, rfl, rfl, rfl⟩
  have him_one : ∀ {im},
      Kernel.parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter
        (Kernel.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter
          (Kernel.ingest.Index × Std.U32) 1#usize)
        (Array.make 1#usize [ (Kernel.ingest.Index.Small 0#u64, 0#u32) ]) = .ok im →
      im.identity = 1#usize ∧ im.dense.val = [] ∧ im.sparse.contents.entries = [] ∧ im.undo = none := by
    intro im h
    unfold Kernel.parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter at h
    obtain ⟨im0, him0, h⟩ := bind_eq_ok h
    obtain ⟨hid0, hd0, hs0, hu0⟩ := him_def him0
    obtain ⟨iter0, hiter0, h⟩ := bind_eq_ok h
    have hiter0' : iter0 = ⟨[(Kernel.ingest.Index.Small 0#u64, 0#u32)]⟩ := by
      unfold Kernel.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter
        Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter at hiter0
      exact (Result.ok_injective hiter0).symm
    subst hiter0'
    rw [Kernel.parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter_loop.eq_def] at h
    simp only [Kernel.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter,
      Kernel.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator,
      core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.arrayIterator, StdModel.arrayNext, Std.bind_ok] at h
    have h0u64 : (0#u64 : Std.U64) = u64OfSd 0 (by decide) := UScalar.eq_of_val_eq rfl
    have h0u32 : (0#u32 : Std.U32) = u32OfSd 0 (by decide) := UScalar.eq_of_val_eq rfl
    have hins0 := indexMap_insert_next_identity_sd w64 (im := im0) (k := 0)
      (by rw [hid0]; rfl) (by decide) hd0 hs0 hu0
    change (do
      let result1 ← im0.insert (Kernel.ingest.Index.Small 0#u64) 0#u32
      Kernel.parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter_loop
        (Kernel.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter
          (Kernel.ingest.Index × Std.U32) 1#usize)
        ⟨[]⟩ result1) = .ok im at h
    rw [h0u64, h0u32, hins0, Std.bind_tc_ok] at h
    rw [Kernel.parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter_loop.eq_def] at h
    simp only [Kernel.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter,
      Kernel.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator,
      core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.arrayIterator, StdModel.arrayNext, Std.bind_ok] at h
    have := Result.ok_injective h; subst this
    exact ⟨UScalar.eq_of_val_eq rfl, hd0, hs0, hu0⟩
  unfold Kernel.parse.Input.new at hnew
  obtain ⟨t, ht, hnew⟩ := bind_eq_ok hnew
  obtain ⟨e, he, hnew⟩ := bind_eq_ok hnew
  obtain ⟨imN, himN, hnew⟩ := bind_eq_ok hnew
  obtain ⟨imL, himL, hnew⟩ := bind_eq_ok hnew
  obtain ⟨imE, himE, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨mv, hmv, hnew⟩ := bind_eq_ok hnew
  obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  have hs0_eq := Result.ok_injective hnew; subst hs0_eq
  obtain ⟨hn_id, hn_d, hn_s, hn_u⟩ := him_one himN
  obtain ⟨hl_id, hl_d, hl_s, hl_u⟩ := him_one himL
  obtain ⟨he_id, he_d, he_s, he_u⟩ := him_def himE
  have hmv_empty := module_views_default_local_empty_sd hmv
  have he_extra : e.names_ledger.holders.val = [] ∧
      e.name_map.deref.flat = none ∧ e.name_map.deref.undo = none ∧
      e.name_map.deref.local.contents.entries.length ≤ 1 ∧
      e.names.tail.val.length = 1 ∧
      (∃ m_ni, Kernel.storage.Map.Insts.CoreDefaultDefault.default Kernel.env.NameKey Std.U32 = .ok m_ni) := by
    unfold Kernel.env.Environment.new at he
    obtain ⟨e0, he0, he⟩ := bind_eq_ok he
    obtain ⟨a0, _, he⟩ := bind_eq_ok he
    obtain ⟨a1, ha1, he⟩ := bind_eq_ok he
    obtain ⟨_, _, he⟩ := bind_eq_ok he
    obtain ⟨_, _, he⟩ := bind_eq_ok he
    obtain ⟨⟨m1, back⟩, hmut, he⟩ := bind_eq_ok he
    dsimp only [uncurry] at he
    obtain ⟨a3, _, he⟩ := bind_eq_ok he
    obtain ⟨m2, hm2, he⟩ := bind_eq_ok he
    have he_eq := Result.ok_injective he; subst he_eq
    unfold Kernel.env.Environment.Insts.CoreDefaultDefault.default at he0
    obtain ⟨_, _, he0⟩ := bind_eq_ok he0
    obtain ⟨an0, han0, he0⟩ := bind_eq_ok he0
    obtain ⟨nm0, hnm0, he0⟩ := bind_eq_ok he0
    obtain ⟨_, _, he0⟩ := bind_eq_ok he0
    obtain ⟨m_ni0, hm_ni0, he0⟩ := bind_eq_ok he0
    obtain ⟨_, _, he0⟩ := bind_eq_ok he0
    obtain ⟨_, _, he0⟩ := bind_eq_ok he0
    obtain ⟨_, _, he0⟩ := bind_eq_ok he0
    obtain ⟨ml1, hml1, he0⟩ := bind_eq_ok he0
    obtain ⟨_, _, he0⟩ := bind_eq_ok he0
    have he0' := Result.ok_injective he0; subst he0'
    have hml1' : ml1.holders.val = [] := by
      unfold Kernel.env.MapLedger.Insts.CoreDefaultDefault.default at hml1
      obtain ⟨v, hv, hml1⟩ := bind_eq_ok hml1
      have := Result.ok_injective hml1; subst this
      unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hv
      have := Result.ok_injective hv; subst this; rfl
    have han0' : an0.tail.val = [] := by
      unfold Kernel.verified_arena.Arena.Insts.CoreDefaultDefault.default at han0
      obtain ⟨_, _, han0⟩ := bind_eq_ok han0
      obtain ⟨_, _, han0⟩ := bind_eq_ok han0
      have := Result.ok_injective han0; subst this; rfl
    have ha1' : a1.tail.val.length = 1 := by
      unfold Kernel.verified_arena.Arena.push at ha1
      obtain ⟨v1, hv1, ha1⟩ := bind_eq_ok ha1
      have := Result.ok_injective ha1; subst this
      rw [vec_push_ok_spec hv1, han0']; rfl
    have hnm0' : nm0.deref.flat = none ∧ nm0.deref.undo = none ∧ nm0.deref.local.contents.entries = [] := by
      unfold alloc.sync.Arc.default Kernel.storage.Map.Insts.CoreDefaultDefault
        Kernel.storage.Map.Insts.CoreDefaultDefault.default at hnm0
      obtain ⟨hm, hhm, hnm0⟩ := bind_eq_ok hnm0
      obtain ⟨_, _, hnm0⟩ := bind_eq_ok hnm0
      have := Result.ok_injective hnm0; subst this
      unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
      obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
      have := Result.ok_injective hhm; subst this
      exact ⟨rfl, rfl, rfl⟩
    unfold Kernel.env.Environment.name_map_mut at hmut
    obtain ⟨⟨_, _⟩, _, hmut⟩ := bind_eq_ok hmut
    dsimp only [uncurry] at hmut
    unfold alloc.sync.Arc.make_mut at hmut
    rw [Std.bind_ok] at hmut
    dsimp only [uncurry] at hmut
    have hmut_eq := Prod.mk.inj (Result.ok_injective hmut)
    rcases hmut_eq with ⟨hm1_eq, hback_eq⟩
    subst hm1_eq; subst hback_eq
    unfold Kernel.storage.Map.insert at hm2
    rw [show nm0.flat = none from hnm0'.1, show nm0.undo = none from hnm0'.2.1] at hm2
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at hm2
    obtain ⟨s_ins, hs_ins, hm2⟩ := bind_eq_ok hm2
    obtain ⟨⟨_, hm_ins⟩, hhm_ins, hs_ins⟩ := bind_eq_ok hs_ins
    have hs_eq := Result.ok_injective hs_ins; subst hs_eq
    have hm2_eq := Result.ok_injective hm2; subst hm2_eq
    have hlen_ins : hm_ins.contents.entries.length ≤ 1 := by
      unfold std.collections.hash.map.HashMap.insert at hhm_ins
      obtain ⟨found, _, hhm_ins⟩ := bind_eq_ok hhm_ins
      obtain ⟨m', hm', hhm_ins⟩ := bind_eq_ok hhm_ins
      have := (Prod.mk.inj (Result.ok_injective hhm_ins)).2; subst this
      unfold KernelModel.withContents at hm'
      cases found with
      | none =>
        dsimp only at hm'
        split at hm'
        · have := Result.ok_injective hm'; subst this
          have hle := KernelModel.FiniteMap.put_length_le nm0.deref.local.contents a3 0#u32
          rw [hnm0'.2.2] at hle; exact hle
        · simp at hm'
      | some p =>
        dsimp only at hm'
        split at hm'
        · have := Result.ok_injective hm'; subst this
          have hle := KernelModel.FiniteMap.put_length_le nm0.deref.local.contents p.1 0#u32
          rw [hnm0'.2.2] at hle; exact hle
        · simp at hm'
    exact ⟨hml1', rfl, rfl, hlen_ins, ha1', ⟨m_ni0, hm_ni0⟩⟩
  have ht_extra : t.u.levels.base.deref.len = 0#usize ∧ t.u.levels.base.deref.values.val = [] ∧
      t.u.levels.tail.val = [.Zero] ∧
      t.scope.packed.base.deref.len = 0#usize ∧ t.scope.packed.base.deref.values.val = [] ∧
      t.scope.packed.tail.val = [] ∧
      t.scope.base_len = 0#usize ∧ t.scope.hints.packed = none ∧
      t.scope.hints.heads.tail.contents.entries = [] ∧
      t.scope.hints.heads.base.deref.flat = none ∧
      t.scope.hints.heads.base.deref.undo = none ∧
      t.scope.hints.heads.base.deref.local.contents.entries = [] ∧
      t.scope.hints.heads.private = false ∧ t.scope.hints.heads.leases = 0#usize := by
    unfold Kernel.term.Terms.new Kernel.term.Terms.Insts.CoreDefaultDefault.default at ht
    obtain ⟨sc, hsc, ht⟩ := bind_eq_ok ht
    obtain ⟨u, hu, ht⟩ := bind_eq_ok ht
    obtain ⟨_, _, ht⟩ := bind_eq_ok ht
    obtain ⟨_, _, ht⟩ := bind_eq_ok ht
    obtain ⟨_, _, ht⟩ := bind_eq_ok ht
    have ht_eq := Result.ok_injective ht; subst ht_eq
    have harena_def : ∀ {T : Type _} {a : Kernel.verified_arena.Arena T},
        Kernel.verified_arena.Arena.Insts.CoreDefaultDefault.default T = .ok a →
        a.base.deref.len = 0#usize ∧ a.base.deref.values.val = [] ∧ a.tail.val = [] := by
      intro T a ha
      unfold Kernel.verified_arena.Arena.Insts.CoreDefaultDefault.default at ha
      obtain ⟨b, hb, ha⟩ := bind_eq_ok ha
      obtain ⟨a0, ha0, ha⟩ := bind_eq_ok ha
      have := Result.ok_injective ha; subst this
      have := Result.ok_injective ha0; subst this
      unfold Kernel.storage.Base.new at hb
      have := Result.ok_injective hb; subst this
      exact ⟨rfl, rfl, rfl⟩
    have hintern_def : ∀ {K V : Type _} {it : Kernel.verified_interner.Interner K V},
        Kernel.verified_interner.Interner.Insts.CoreDefaultDefault.default K V = .ok it →
        it.tail.contents.entries = [] ∧ it.base.deref.flat = none ∧ it.base.deref.undo = none ∧
        it.base.deref.local.contents.entries = [] ∧ it.private = false ∧ it.leases = 0#usize := by
      intro K V it hit
      unfold Kernel.verified_interner.Interner.Insts.CoreDefaultDefault.default at hit
      obtain ⟨b, hb, hit⟩ := bind_eq_ok hit
      obtain ⟨a0, ha0, hit⟩ := bind_eq_ok hit
      obtain ⟨tl, htl, hit⟩ := bind_eq_ok hit
      have := Result.ok_injective hit; subst this
      have := Result.ok_injective ha0; subst this
      unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at htl
      obtain ⟨_, _, htl⟩ := bind_eq_ok htl
      have := Result.ok_injective htl; subst this
      unfold Kernel.storage.Map.Insts.CoreDefaultDefault.default at hb
      obtain ⟨hm, hhm, hb⟩ := bind_eq_ok hb
      obtain ⟨_, _, hb⟩ := bind_eq_ok hb
      have := Result.ok_injective hb; subst this
      unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
      obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
      have := Result.ok_injective hhm; subst this
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hu_extra : u.levels.base.deref.len = 0#usize ∧ u.levels.base.deref.values.val = [] ∧
        u.levels.tail.val = [.Zero] := by
      unfold Kernel.term.Universes.Insts.CoreDefaultDefault.default at hu
      obtain ⟨al0, hal0, hu⟩ := bind_eq_ok hu
      obtain ⟨it0, hit0, hu⟩ := bind_eq_ok hu
      obtain ⟨⟨_, u1⟩, hlev, hu⟩ := bind_eq_ok hu
      dsimp only [uncurry] at hu
      have := Result.ok_injective hu; subst this
      obtain ⟨hal_bl, hal_vals, hal_t⟩ := harena_def hal0
      obtain ⟨hit_tl, hit_fl, _, hit_le, _, _⟩ := hintern_def hit0
      unfold Kernel.term.Universes.level at hlev
      obtain ⟨⟨o0, al1, it1⟩, hint, hlev⟩ := bind_eq_ok hlev
      dsimp only [uncurry] at hlev
      obtain ⟨_, _, hlev⟩ := bind_eq_ok hlev
      have hu1 := (Prod.mk.inj (Result.ok_injective hlev)).2; subst hu1
      unfold Kernel.verified_level_store.intern at hint
      obtain ⟨len0, hlen0, hint⟩ := bind_eq_ok hint
      have hlen0_val : len0.val = 0 := by
        obtain ⟨n0, hn0, hn0_v⟩ := arena_len_concrete_sd w64 al0 hal_bl (by rw [hal_t]; decide)
        rw [hn0] at hlen0; have := Result.ok_injective hlen0; subst this; rw [hn0_v, hal_t]; rfl
      have hlen0_eq : len0 = 0#usize := UScalar.eq_of_val_eq hlen0_val
      subst hlen0_eq
      unfold Kernel.verified_level_store.fits at hint
      dsimp only at hint
      rw [Std.bind_ok] at hint
      dsimp only at hint
      rw [Std.bind_ok, ite_eq_left rfl] at hint
      have hget0 : Kernel.verified_interner.Interner.get
          Kernel.level_ast.Univ.Insts.CoreHashHash Kernel.level_ast.Univ.Insts.CoreCmpEq
          Kernel.level_ast.Univ.Insts.Leap_kernelStorageStableHash
          Kernel.level_ast.Univ.Insts.CoreCloneClone
          Kernel.PairUnivU32.Insts.Leap_kernelStoragePageRecord it0 .Zero = .ok none := by
        unfold Kernel.verified_interner.Interner.get std.collections.hash.map.HashMap.get
        rw [hit_tl]
        unfold KernelModel.FiniteMap.search
        rw [Std.bind_ok]
        dsimp only [Option.map]; rw [Std.bind_ok]
        dsimp only [lift]; rw [Std.bind_ok]
        unfold Kernel.storage.Map.get std.collections.hash.map.HashMap.get
        rw [hit_le]
        unfold KernelModel.FiniteMap.search
        rw [Std.bind_ok, hit_fl]
        simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, Option.map]
        rw [Std.bind_ok]
      rw [hget0, Std.bind_ok, Std.bind_ok] at hint
      have h0_ne_max : ¬ ((0#usize : Std.Usize) = core.num.Usize.MAX) := by
        intro heq; have h := congrArg UScalar.val heq
        have hm : (core.num.Usize.MAX).val = 2 ^ 64 - 1 := usize_max_eq_sd w64
        change 0 = (core.num.Usize.MAX).val at h; omega
      have h0_le_u32 : ¬ ((0#usize : Std.Usize) > UScalar.cast .Usize core.num.U32.MAX) := by
        change ¬ (0 > (UScalar.cast .Usize core.num.U32.MAX).val); omega
      rw [ite_eq_right h0_ne_max] at hint
      dsimp only [lift] at hint
      rw [Std.bind_ok, ite_eq_right h0_le_u32, Std.bind_ok] at hint
      obtain ⟨al1', hal1, hint⟩ := bind_eq_ok hint
      obtain ⟨_, _, hint⟩ := bind_eq_ok hint
      have hal1_eq := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hint)).2).1; subst hal1_eq
      obtain ⟨al1'', hal1'', hal1_b, hal1_t⟩ :=
        arena_push_concrete_sd al0 .Zero (by rw [hal_t]; decide)
      rw [hal1''] at hal1; have := Result.ok_injective hal1; subst this
      exact ⟨by rw [hal1_b]; exact hal_bl, by rw [hal1_b]; exact hal_vals, by rw [hal1_t, hal_t]; rfl⟩
    have hsc_extra : sc.packed.base.deref.len = 0#usize ∧ sc.packed.base.deref.values.val = [] ∧
        sc.packed.tail.val = [] ∧ sc.base_len = 0#usize ∧ sc.hints.packed = none ∧
        sc.hints.heads.tail.contents.entries = [] ∧ sc.hints.heads.base.deref.flat = none ∧
        sc.hints.heads.base.deref.undo = none ∧ sc.hints.heads.base.deref.local.contents.entries = [] ∧
        sc.hints.heads.private = false ∧ sc.hints.heads.leases = 0#usize := by
      unfold Kernel.scope_backend.Storage.Insts.CoreDefaultDefault.default at hsc
      obtain ⟨ap, hap, hsc⟩ := bind_eq_ok hsc
      obtain ⟨_, _, hsc⟩ := bind_eq_ok hsc; obtain ⟨_, _, hsc⟩ := bind_eq_ok hsc
      obtain ⟨_, _, hsc⟩ := bind_eq_ok hsc; obtain ⟨_, _, hsc⟩ := bind_eq_ok hsc
      obtain ⟨_, _, hsc⟩ := bind_eq_ok hsc; obtain ⟨_, _, hsc⟩ := bind_eq_ok hsc
      obtain ⟨th, hth, hsc⟩ := bind_eq_ok hsc
      obtain ⟨_, _, hsc⟩ := bind_eq_ok hsc; obtain ⟨_, _, hsc⟩ := bind_eq_ok hsc
      obtain ⟨_, _, hsc⟩ := bind_eq_ok hsc; obtain ⟨_, _, hsc⟩ := bind_eq_ok hsc
      have := Result.ok_injective hsc; subst this
      obtain ⟨hap_bl, hap_vals, hap_t⟩ := harena_def hap
      unfold Kernel.scope_backend.TermHints.Insts.CoreDefaultDefault.default at hth
      obtain ⟨ih, hih, hth⟩ := bind_eq_ok hth
      obtain ⟨_, _, hth⟩ := bind_eq_ok hth
      have := Result.ok_injective hth; subst this
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hintern_def hih
      exact ⟨hap_bl, hap_vals, hap_t, rfl, rfl, h1, h2, h3, h4, h5, h6⟩
    exact ⟨hu_extra.1, hu_extra.2.1, hu_extra.2.2, hsc_extra.1, hsc_extra.2.1, hsc_extra.2.2.1,
      hsc_extra.2.2.2.1, hsc_extra.2.2.2.2.1, hsc_extra.2.2.2.2.2.1, hsc_extra.2.2.2.2.2.2.1,
      hsc_extra.2.2.2.2.2.2.2.1, hsc_extra.2.2.2.2.2.2.2.2.1, hsc_extra.2.2.2.2.2.2.2.2.2.1,
      hsc_extra.2.2.2.2.2.2.2.2.2.2⟩
  exact ⟨hn_id, hn_d, hn_s, hn_u, hl_id, hl_d, hl_s, hl_u, he_id, he_d, he_s, he_u, rfl,
    hmv_empty.1, hmv_empty.2, he_extra.1, he_extra.2.1, he_extra.2.2.1, he_extra.2.2.2.1,
    he_extra.2.2.2.2.1, ht_extra.1, ht_extra.2.1, ht_extra.2.2.1, ht_extra.2.2.2.1,
    ht_extra.2.2.2.2.1, ht_extra.2.2.2.2.2.1, ht_extra.2.2.2.2.2.2.1, ht_extra.2.2.2.2.2.2.2.1,
    ht_extra.2.2.2.2.2.2.2.2.1, ht_extra.2.2.2.2.2.2.2.2.2.1, ht_extra.2.2.2.2.2.2.2.2.2.2.1,
    ht_extra.2.2.2.2.2.2.2.2.2.2.2.1, ht_extra.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ht_extra.2.2.2.2.2.2.2.2.2.2.2.2.2, he_extra.2.2.2.2.2⟩

private theorem parse_input_expr_record_sort0_sd (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input}
    (hexp_id : self.exprs.identity = 0#usize) (hexp_d : self.exprs.dense.val = [])
    (hexp_s : self.exprs.sparse.contents.entries = []) (hexp_u : self.exprs.undo = none)
    (hlev_id : self.levels.identity = 1#usize) (hhints : self.import_hints = true)
    (hul_bl : self.t.u.levels.base.deref.len = 0#usize)
    (hul_vals : self.t.u.levels.base.deref.values.val = [])
    (hul_t : self.t.u.levels.tail.val = [.Zero])
    (hpk_bl : self.t.scope.packed.base.deref.len = 0#usize)
    (hpk_t : self.t.scope.packed.tail.val = [])
    (hbl0 : self.t.scope.base_len = 0#usize) (hhpk : self.t.scope.hints.packed = none)
    (hhtl : self.t.scope.hints.heads.tail.contents.entries = [])
    (hhfl : self.t.scope.hints.heads.base.deref.flat = none)
    (hhun : self.t.scope.hints.heads.base.deref.undo = none)
    (hhle : self.t.scope.hints.heads.base.deref.local.contents.entries = [])
    (hhpr : self.t.scope.hints.heads.private = false)
    (hhls : self.t.scope.hints.heads.leases = 0#usize) :
    ∃ (t4 : Kernel.term.Terms),
      let imE4 := { self.exprs with identity := 1#usize }
      Kernel.parse.Input.expr_record self (.Small 0#u64) (.Sort (.Small 0#u64)) =
        .ok (.Ok (), { self with t := t4, exprs := imE4 }) ∧
      Kernel.parse.Input.commit_term self (.Expr (.Small 0#u64) (.Sort (.Small 0#u64))) =
        .ok (.Ok none, { self with t := t4, exprs := imE4 }) := by
  have himp : ∃ t4, Kernel.term.Terms.import_node_with_hints self.t (.Sort 0#u32) true =
      .ok (0#u32, t4) := by
    unfold Kernel.term.Terms.import_node_with_hints Kernel.scope_backend.Storage.import
    obtain ⟨nL, hnL, hnL_val⟩ :=
      arena_len_concrete_sd w64 self.t.u.levels hul_bl (by rw [hul_t]; decide)
    have hnL_eq : nL = 1#usize := UScalar.eq_of_val_eq (by rw [hnL_val, hul_t]; rfl)
    rw [hnL, hnL_eq, Std.bind_ok]
    have hlb : Kernel.verified_leaf_scope.levels_before (.Sort 0#u32) 1#usize = .ok true := by
      unfold Kernel.verified_leaf_scope.levels_before
      dsimp only [lift]; rw [Std.bind_ok]
      have h0 : UScalar.cast .Usize 0#u32 = 0#usize := by
        apply UScalar.eq_of_val_eq
        have hnb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
        simp [UScalar.cast_val_eq, hnb]
      rw [h0]
      exact congrArg Result.ok (by decide)
    rw [hlb, Std.bind_ok, ite_eq_left rfl]
    have hpar : Kernel.verified_leaf_scope.parameters (.Sort 0#u32) self.t.u.levels = .ok false := by
      unfold Kernel.verified_leaf_scope.parameters
      dsimp only [lift]; rw [Std.bind_ok]
      rw [Kernel.verified_level_scope.allowed.eq_def]
      dsimp only [lift]; rw [Std.bind_ok]
      have h0 : UScalar.cast .Usize 0#u32 = 0#usize := by
        apply UScalar.eq_of_val_eq
        have hnb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
        simp [UScalar.cast_val_eq, hnb]
      rw [h0, arena_try_get_tail_sd w64 self.t.u.levels 0#usize hul_bl hul_vals (by rw [hul_t]; decide)]
      have h0v : (0#usize).val = 0 := rfl
      simp only [hul_t, h0v, List.getElem_cons_zero, Std.bind_ok]
      rfl
    rw [hpar, Std.bind_ok, ite_eq_left rfl]
    unfold Kernel.scope_backend.Storage.node
    dsimp only
    obtain ⟨nP, hnP, hnP_val⟩ :=
      arena_len_concrete_sd w64 self.t.scope.packed hpk_bl (by rw [hpk_t]; decide)
    have hnP_eq : nP = 0#usize := UScalar.eq_of_val_eq (by rw [hnP_val, hpk_t]; rfl)
    rw [hnP, hnP_eq, Std.bind_ok]
    have hcb : Kernel.verified_node_eq.children_before (.Sort 0#u32) 0#usize = .ok true := by
      unfold Kernel.verified_node_eq.children_before; rw [Std.bind_ok]
    rw [hcb, Std.bind_ok, ite_eq_left rfl, ite_eq_left rfl]
    have hfp : ∃ hash, Kernel.verified_node_eq.fingerprint (.Sort 0#u32) = .ok hash := by
      unfold Kernel.verified_node_eq.fingerprint Kernel.verified_node_eq.mix_hint
      dsimp only [lift]; rw [Std.bind_ok, Std.bind_ok]; exact ⟨_, rfl⟩
    obtain ⟨hash, hfp⟩ := hfp
    rw [hfp, Std.bind_ok, ite_eq_left rfl, hbl0, ite_eq_left rfl, Std.bind_ok]
    have hfh : Kernel.scope_backend.Storage.find_hinted self.t.scope hash true (.Sort 0#u32) false =
        .ok none := by
      unfold Kernel.scope_backend.Storage.find_hinted
      dsimp only [lift]; rw [Std.bind_ok, ite_eq_left rfl]
      have hget : Kernel.verified_interner.Interner.get Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
          Kernel.U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
          Kernel.PairU32U32.Insts.Leap_kernelStoragePageRecord
          self.t.scope.hints.heads (UScalar.cast .U32 hash) = .ok none := by
        unfold Kernel.verified_interner.Interner.get std.collections.hash.map.HashMap.get
        rw [hhtl]; unfold KernelModel.FiniteMap.search; rw [Std.bind_ok]
        dsimp only [Option.map]; rw [Std.bind_ok]
        dsimp only [lift]; rw [Std.bind_ok]
        unfold Kernel.storage.Map.get std.collections.hash.map.HashMap.get
        rw [hhle]; unfold KernelModel.FiniteMap.search; rw [Std.bind_ok, hhfl]
        simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, Option.map]
        rw [Std.bind_ok]
      rw [hget, Std.bind_ok]
      rw [Kernel.scope_backend.Storage.find_hinted_loop0.eq_def]
      rw [ite_eq_left rfl, hhpk]
      unfold core.option.Option.as_ref; rw [Std.bind_ok]
    rw [hfh, Std.bind_ok, Std.bind_ok]
    have hpush_inline : ∃ sc1,
        Kernel.scope_backend.Storage.try_push_inline self.t.scope (.Sort 0#u32) false =
          .ok (some (some 0#u32), sc1) ∧
        sc1.hints = self.t.scope.hints := by
      unfold Kernel.scope_backend.Storage.try_push_inline
      have hnext0 : Kernel.scope_backend.next_index 0#usize = .ok (some 0#u32) := by
        unfold Kernel.scope_backend.next_index
        rw [tryFromU32Usize_ok_sd (k := 0) rfl (by decide), Std.bind_ok]
        unfold core.result.Result.ok core.option.Option.filter
          Kernel.scope_backend.next_index.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32Bool
          Kernel.scope_backend.next_index.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32Bool.call_once
        rw [Std.bind_ok]
        have h0_ne : (u32OfSd 0 (by decide) != core.num.U32.MAX) = true := by decide
        have hstep : (do
            let keep ← Result.ok (u32OfSd 0 (by decide) != core.num.U32.MAX)
            Result.ok (if keep = true then some (u32OfSd 0 (by decide)) else none)) =
          Result.ok (if (u32OfSd 0 (by decide) != core.num.U32.MAX) = true
            then some (u32OfSd 0 (by decide)) else none) :=
          Std.bind_tc_ok _ _
        refine hstep.trans ?_
        rw [ite_eq_left h0_ne]
        exact congrArg (fun x => Result.ok (some x)) (UScalar.eq_of_val_eq rfl)
      obtain ⟨ap1, hap1, _, _⟩ :=
        arena_push_concrete_sd self.t.scope.packed
          { a := 0#u32, b := 0#u32, u := 0#u32, kind := .Sort,
            flags := core.convert.num.FromU8Bool.from false, rng := 0#u16 }
          (by rw [hpk_t]; decide)
      dsimp only [lift]
      rw [Std.bind_ok, Std.bind_ok]
      change ∃ sc1, (do
        let i ← self.t.scope.packed.len
        let o ← Kernel.scope_backend.next_index i
        match o with
        | none => Result.ok (some none, self.t.scope)
        | some _ => do
          let a ← self.t.scope.packed.push
            { a := 0#u32, b := 0#u32, u := 0#u32, kind := .Sort,
              flags := core.convert.num.FromU8Bool.from false, rng := 0#u16 }
          Result.ok (some o, { self.t.scope with packed := a })) =
        .ok (some (some 0#u32), sc1) ∧ sc1.hints = self.t.scope.hints
      rw [hnP, hnP_eq, Std.bind_tc_ok, hnext0, Std.bind_tc_ok, hap1, Std.bind_tc_ok]
      exact ⟨_, rfl, rfl⟩
    obtain ⟨sc1, hsc1, hsc1_h⟩ := hpush_inline
    rw [hsc1, Std.bind_ok]
    dsimp only [uncurry]
    rw [Std.bind_ok]
    dsimp only
    rw [ite_eq_left rfl]
    dsimp only [lift]; rw [Std.bind_ok]
    have hthi : ∃ th1, Kernel.scope_backend.TermHints.insert sc1.hints (UScalar.cast .U32 hash) 0#u32 =
        .ok th1 := by
      unfold Kernel.scope_backend.TermHints.insert
      rw [hsc1_h]
      obtain ⟨minI, hminI⟩ : ∃ minI,
          (if (0#u32 : Std.U32) < self.t.scope.hints.min_id then Result.ok 0#u32
            else Result.ok self.t.scope.hints.min_id) = .ok minI := by
        split <;> exact ⟨_, rfl⟩
      rw [hminI, Std.bind_ok]
      have hget : Kernel.verified_interner.Interner.get Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
          Kernel.U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
          Kernel.PairU32U32.Insts.Leap_kernelStoragePageRecord
          self.t.scope.hints.heads (UScalar.cast .U32 hash) = .ok none := by
        unfold Kernel.verified_interner.Interner.get std.collections.hash.map.HashMap.get
        rw [hhtl]; unfold KernelModel.FiniteMap.search; rw [Std.bind_ok]
        dsimp only [Option.map]; rw [Std.bind_ok]
        dsimp only [lift]; rw [Std.bind_ok]
        unfold Kernel.storage.Map.get std.collections.hash.map.HashMap.get
        rw [hhle]; unfold KernelModel.FiniteMap.search; rw [Std.bind_ok, hhfl]
        simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, Option.map]
        rw [Std.bind_ok]
      rw [hget, Std.bind_ok]
      unfold Kernel.verified_interner.Interner.insert
      rw [hhpr, ite_eq_right Bool.false_ne_true]
      have htail_emp : std.collections.hash.map.HashMap.is_empty self.t.scope.hints.heads.tail = .ok true := by
        unfold std.collections.hash.map.HashMap.is_empty; simp [hhtl]
      rw [htail_emp, Std.bind_ok, ite_eq_left rfl, hhls,
        ite_eq_right (show ¬ ((0#usize : Std.Usize) > 0#usize) by decide)]
      unfold Kernel.verified_exclusive.arc_exclusive_mut
      rw [alloc.sync.Arc.get_mut.eq_source]
      unfold alloc.sync.Arc.get_mut.source
      rw [Std.bind_ok]; dsimp only [uncurry]
      unfold core.option.Option.expect0Mut1T0 core.option.Option.unwrapMut0T0
      rw [Std.bind_ok]; dsimp only [uncurry]; rw [Std.bind_ok]; dsimp only [uncurry]
      unfold Kernel.storage.Map.insert
      rw [show self.t.scope.hints.heads.base.flat = none from hhfl,
        show self.t.scope.hints.heads.base.undo = none from hhun]
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      unfold std.collections.hash.map.HashMap.insert
      rw [show self.t.scope.hints.heads.base.local.contents.entries = [] from hhle]
      unfold KernelModel.FiniteMap.search; rw [Std.bind_ok]
      unfold KernelModel.withContents
      have h1_le : (KernelModel.FiniteMap.put
          self.t.scope.hints.heads.base.local.contents (UScalar.cast .U32 hash) 0#u32).entries.length ≤
          Usize.max := by
        have hle := KernelModel.FiniteMap.put_length_le
          self.t.scope.hints.heads.base.local.contents (UScalar.cast .U32 hash) 0#u32
        rw [show self.t.scope.hints.heads.base.local.contents.entries = [] from hhle,
          List.length_nil, usize_max_eq_sd w64] at *
        omega
      simp only [h1_le, ↓reduceDIte, Std.bind_ok, uncurry]
      exact ⟨_, rfl⟩
    obtain ⟨th1, hthi⟩ := hthi
    rw [hthi, Std.bind_ok, Std.bind_ok]
    dsimp only [uncurry]
    unfold core.option.Option.expect Result.ofOption
    rw [Std.bind_ok]
    exact ⟨_, rfl⟩
  obtain ⟨t4, himp⟩ := himp
  have her : Kernel.parse.Input.expr_record self (.Small 0#u64) (.Sort (.Small 0#u64)) =
      .ok (.Ok (), { self with t := t4, exprs := { self.exprs with identity := 1#usize } }) := by
    have h0u64 : (0#u64 : Std.U64) = u64OfSd 0 (by decide) := UScalar.eq_of_val_eq rfl
    have h0u32 : (0#u32 : Std.U32) = u32OfSd 0 (by decide) := UScalar.eq_of_val_eq rfl
    unfold Kernel.parse.Input.expr_record Kernel.parse.IndexMap.contains_key
    rw [h0u64, indexMap_get_small_miss_sd w64 (by rw [hexp_id]; decide) (by decide) hexp_d hexp_s, Std.bind_ok]
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    unfold Kernel.parse.Input.level_index
    rw [indexMap_get_small_identity_sd w64 (k := 0) (by rw [hlev_id]; decide) (by decide), Std.bind_ok]
    unfold core.option.Option.ok_or_else
    rw [Std.bind_ok]
    dsimp only
    rw [hhints, ← h0u32, himp, Std.bind_ok]
    dsimp only [uncurry]
    have hins := indexMap_insert_next_identity_sd w64 (im := self.exprs) (k := 0)
      (by rw [hexp_id]; rfl) (by decide) hexp_d hexp_s hexp_u
    have h1eq : usizeOfSd w64 (0 + 1) (by omega) = 1#usize := UScalar.eq_of_val_eq rfl
    rw [h1eq] at hins
    rw [h0u32, hins, Std.bind_ok]
  refine ⟨t4, her, ?_⟩
  unfold Kernel.parse.Input.commit_term
  dsimp only
  rw [her, Std.bind_ok]
  dsimp only [uncurry]

/-! ### Concrete `"def"` JSON document and derived lookups -/

private def defCliqueRawStr : String :=
  "{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"hints\":\"abbrev\",\"safety\":\"partial\",\"all\":[1,2]}}"

private def defCliqueText : Str := toStr defCliqueRawStr

private def defCliqueItemsList : List Kernel.json.Item :=
  [ .Object 0#u32 1#u32,         -- 0: vWrap {"def": vDef}
    .String 2#u32 5#u32 false,   -- 1: "def"
    .Object 2#u32 7#u32,         -- 2: vDef
    .String 9#u32 13#u32 false,  -- 3: "name"
    .Number 15#u32 16#u32,       -- 4: 1
    .String 18#u32 29#u32 false, -- 5: "levelParams"
    .Array 16#u32 0#u32,         -- 6: []
    .String 35#u32 39#u32 false, -- 7: "type"
    .Number 41#u32 42#u32,       -- 8: 0
    .String 44#u32 49#u32 false, -- 9: "value"
    .Number 51#u32 52#u32,       -- 10: 0
    .String 54#u32 59#u32 false, -- 11: "hints"
    .String 62#u32 68#u32 false, -- 12: "abbrev"
    .String 71#u32 77#u32 false, -- 13: "safety"
    .String 80#u32 87#u32 false, -- 14: "partial"
    .String 90#u32 93#u32 false, -- 15: "all"
    .Array 16#u32 2#u32,         -- 16: [1, 2]
    .Number 96#u32 97#u32,       -- 17: 1
    .Number 98#u32 99#u32 ]      -- 18: 2

private def defCliqueLinksList : List Std.U32 :=
  [ 1#u32, 2#u32,
    3#u32, 4#u32, 5#u32, 6#u32, 7#u32, 8#u32, 9#u32, 10#u32,
    11#u32, 12#u32, 13#u32, 14#u32, 15#u32, 16#u32,
    17#u32, 18#u32 ]

private def defCliqueDoc (w64 : System.Platform.numBits = 64) : Kernel.json.Document :=
  { items := alloc.vec.Vec.from defCliqueItemsList (by rw [usize_max_eq_sd w64]; decide)
    links := alloc.vec.Vec.from defCliqueLinksList (by rw [usize_max_eq_sd w64]; decide)
    stack := alloc.vec.Vec.new Std.U32 }

private def defCliqueVal (w64 : System.Platform.numBits = 64) (idx : Std.U32) : Kernel.json.Value :=
  { text := defCliqueText, doc := defCliqueDoc w64, index := idx }

private theorem defCliqueText_bytes :
    defCliqueText.val = bytesOfChars defCliqueRawStr.toList :=
  toStr_val defCliqueRawStr (by rw [u32_max_eq_sd]; decide)

private theorem scannedStringAt_defClique_slice {s e : Std.U32} {tok : String}
    (hs_le : s.val ≤ e.val) (_he_le : e.val ≤ defCliqueRawStr.toList.length)
    (htok : (defCliqueRawStr.toList.drop s.val).take (e.val - s.val) = tok.toList)
    (hpre_len : (bytesOfChars (defCliqueRawStr.toList.take s.val)).length = s.val)
    (hpr_len : (bytesOfChars (defCliqueRawStr.toList.take s.val ++ tok.toList)).length = e.val)
    (hplain : ∀ c ∈ tok.toList, PlainChar c) :
    ScannedStringAt defCliqueText (.String s e false) tok.toList := by
  refine ⟨s, e, false, defCliqueRawStr.toList.take s.val, tok.toList,
    defCliqueRawStr.toList.drop e.val, rfl, ?_, hpre_len.symm, hpr_len.symm,
    (jsonStringBodyRel_unescaped_iff tok.toList tok.toList).mpr ⟨rfl, hplain⟩⟩
  rw [defCliqueText_bytes]
  congr 1
  have hsplit : defCliqueRawStr.toList =
      defCliqueRawStr.toList.take s.val ++
      (defCliqueRawStr.toList.drop s.val).take (e.val - s.val) ++
      defCliqueRawStr.toList.drop e.val := by
    have hd : defCliqueRawStr.toList.drop e.val =
        (defCliqueRawStr.toList.drop s.val).drop (e.val - s.val) := by
      rw [List.drop_drop, show s.val + (e.val - s.val) = e.val by omega]
    rw [hd, List.append_assoc, List.take_append_drop, List.take_append_drop]
  rw [← htok]; exact hsplit

private theorem valueNaturalDigits_defClique (w64 : System.Platform.numBits = 64)
    {idx s e : Std.U32} {d : Std.U8}
    (hitem : defCliqueItemsList[idx.val]? = some (.Number s e))
    (hs_le : s.val ≤ e.val) (he_le : e.val ≤ defCliqueRawStr.toList.length)
    (hpre_len : (bytesOfChars (defCliqueRawStr.toList.take s.val)).length = s.val)
    (he_len : (bytesOfChars (defCliqueRawStr.toList.take e.val)).length = e.val)
    (hslice : ((bytesOfChars defCliqueRawStr.toList).drop s.val).take (e.val - s.val) = [d])
    (hd : 48 ≤ d.val ∧ d.val ≤ 57) :
    ValueNaturalDigits (defCliqueVal w64 idx) [d] := by
  refine ⟨s, e, ?_, ⟨s, e, rfl, hs_le, ?_, ?_, ?_, ?_⟩, List.cons_ne_nil _ _, ?_⟩
  · simpa [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val] using hitem
  · dsimp only [defCliqueVal]; rw [defCliqueText_bytes]; exact Nat.le_trans he_le (by decide)
  · have hcb := charBoundary_bytesOfChars_append defCliqueText
      (defCliqueRawStr.toList.take s.val) (defCliqueRawStr.toList.drop s.val)
      (by rw [List.take_append_drop]; exact defCliqueText_bytes)
    rw [hpre_len] at hcb; exact hcb
  · have hcb := charBoundary_bytesOfChars_append defCliqueText
      (defCliqueRawStr.toList.take e.val) (defCliqueRawStr.toList.drop e.val)
      (by rw [List.take_append_drop]; exact defCliqueText_bytes)
    rw [he_len] at hcb; exact hcb
  · dsimp only [defCliqueVal]; rw [defCliqueText_bytes]; exact hslice
  · intro b hb; rw [List.mem_singleton] at hb; subst hb; exact hd

private theorem plainChar_of_forall_mem {cs : List Char}
    (h : cs.all (fun c => decide (0x20 ≤ c.toNat ∧ c ≠ '"' ∧ c ≠ '\\')) = true) :
    ∀ c ∈ cs, PlainChar c := by
  intro c hc
  exact (of_decide_eq_true (List.all_eq_true.mp h c hc) : 0x20 ≤ c.toNat ∧ c ≠ '"' ∧ c ≠ '\\')

private theorem objectMembersWF_defCliqueWrap (w64 : System.Platform.numBits = 64) :
    ObjectMembersWF (defCliqueVal w64 0#u32) [("def", defCliqueVal w64 2#u32)] := by
  refine ⟨0#u32, 1#u32, by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList],
    by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueLinksList], rfl, ?_⟩
  intro p hp
  have hp0 : p = 0 := by have h1 : (1#u32).val = 1 := rfl; omega
  subst hp0
  refine ⟨1#u32, 2#u32, .String 2#u32 5#u32 false, "def".toList,
    by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueLinksList],
    by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueLinksList],
    by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList], ?_,
    by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList], rfl⟩
  exact scannedStringAt_defClique_slice (by decide) (by decide) (by decide) (by decide) (by decide)
    (plainChar_of_forall_mem (by decide))

private theorem objectMembersWF_defCliqueDef (w64 : System.Platform.numBits = 64) :
    ObjectMembersWF (defCliqueVal w64 2#u32)
      [ ("name", defCliqueVal w64 4#u32),
        ("levelParams", defCliqueVal w64 6#u32),
        ("type", defCliqueVal w64 8#u32),
        ("value", defCliqueVal w64 10#u32),
        ("hints", defCliqueVal w64 12#u32),
        ("safety", defCliqueVal w64 14#u32),
        ("all", defCliqueVal w64 16#u32) ] := by
  refine ⟨2#u32, 7#u32, by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList],
    by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueLinksList], rfl, ?_⟩
  intro p hp
  have h7 : (7#u32).val = 7 := rfl
  have hcases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨3#u32, 4#u32, .String 9#u32 13#u32 false, "name".toList,
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueLinksList],
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueLinksList],
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList], ?_,
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList], rfl⟩
    exact scannedStringAt_defClique_slice (by decide) (by decide) (by decide) (by decide) (by decide)
      (plainChar_of_forall_mem (by decide))
  · refine ⟨5#u32, 6#u32, .String 18#u32 29#u32 false, "levelParams".toList,
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueLinksList],
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueLinksList],
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList], ?_,
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList], rfl⟩
    exact scannedStringAt_defClique_slice (by decide) (by decide) (by decide) (by decide) (by decide)
      (plainChar_of_forall_mem (by decide))
  · refine ⟨7#u32, 8#u32, .String 35#u32 39#u32 false, "type".toList,
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueLinksList],
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueLinksList],
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList], ?_,
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList], rfl⟩
    exact scannedStringAt_defClique_slice (by decide) (by decide) (by decide) (by decide) (by decide)
      (plainChar_of_forall_mem (by decide))
  · refine ⟨9#u32, 10#u32, .String 44#u32 49#u32 false, "value".toList,
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueLinksList],
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueLinksList],
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList], ?_,
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList], rfl⟩
    exact scannedStringAt_defClique_slice (by decide) (by decide) (by decide) (by decide) (by decide)
      (plainChar_of_forall_mem (by decide))
  · refine ⟨11#u32, 12#u32, .String 54#u32 59#u32 false, "hints".toList,
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueLinksList],
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueLinksList],
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList], ?_,
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList], rfl⟩
    exact scannedStringAt_defClique_slice (by decide) (by decide) (by decide) (by decide) (by decide)
      (plainChar_of_forall_mem (by decide))
  · refine ⟨13#u32, 14#u32, .String 71#u32 77#u32 false, "safety".toList,
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueLinksList],
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueLinksList],
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList], ?_,
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList], rfl⟩
    exact scannedStringAt_defClique_slice (by decide) (by decide) (by decide) (by decide) (by decide)
      (plainChar_of_forall_mem (by decide))
  · refine ⟨15#u32, 16#u32, .String 90#u32 93#u32 false, "all".toList,
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueLinksList],
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueLinksList],
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList], ?_,
      by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList], rfl⟩
    exact scannedStringAt_defClique_slice (by decide) (by decide) (by decide) (by decide) (by decide)
      (plainChar_of_forall_mem (by decide))

private theorem as_str_deref_of_scanned_sd (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {s : String}
    (hscan : ValueScannedString v s.toList)
    (hs_b : s.toByteArray.size ≤ U32.max) :
    ∃ cow,
      Kernel.json.Value.as_str v = .ok (.Ok cow) ∧
      alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref
        Kernel.Str.Insts.AllocBorrowToOwnedString cow = .ok (toStr s) := by
  obtain ⟨cow, has, hcow⟩ := json_value_as_str_of_scanned w64 hscan
  refine ⟨cow, has, ?_⟩
  rcases hcow with ⟨sl, rfl, hsl⟩ | ⟨rfl, hlen⟩
  · unfold alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref
    dsimp only
    congr 1; exact (str_eq_iff_val_eq sl (toStr s)).mpr (by rw [hsl, toStr_val s hs_b])
  · unfold alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref
      Kernel.Str.Insts.AllocBorrowToOwnedString
      Kernel.alloc.string.String.Insts.CoreBorrowBorrowStr
      alloc.string.String.Insts.CoreBorrowBorrowStr.borrow
    obtain ⟨sl, hsl_ok, hsl_val⟩ := strOfString_ofList s.toList hlen
    change StdModel.strOfString (String.ofList s.toList) = .ok (toStr s)
    rw [hsl_ok]; congr 1
    exact (str_eq_iff_val_eq sl (toStr s)).mpr (by rw [hsl_val, toStr_val s hs_b])

private theorem parse_input_visible_constant_empty_sd {self : Kernel.parse.Input} (n : Std.U32)
    (hfl : self.views.local.flat = none)
    (hent : self.views.local.local.contents.entries = []) :
    Kernel.parse.views.Input.visible_constant self n = .ok n := by
  unfold Kernel.parse.views.Input.visible_constant Kernel.storage.Map.impl.len
  rw [hfl]
  simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte,
    std.collections.hash.map.HashMap.len, hent, List.length_nil]
  have h0 : Usize.ofNatCore 0 (by simp [UScalarTy.numBits]) = 0#usize :=
    UScalar.eq_of_val_eq rfl
  rw [h0, Std.bind_ok, ite_eq_left rfl]

private theorem parse_input_name_of_digit_sd (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} {v : Kernel.json.Value} {d : Std.U8} {k : Nat}
    (hnat : ValueNaturalDigits v [d]) (hdk : natOfDigitBytes [d] = k)
    (hk_lt : k < self.names.identity.val) (hk_u32 : k < 2 ^ 32) :
    Kernel.parse.Input.name self v = .ok (.Ok (u32OfSd k hk_u32)) := by
  obtain ⟨idx, hidx, _, hsmall, _⟩ := ingest_index_of_valueNaturalDigits w64 hnat
  have hu64m : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  obtain ⟨u, rfl, hu⟩ := hsmall (by rw [hdk, hu64m]; omega)
  have hu_eq : u = u64OfSd k (by omega) := UScalar.eq_of_val_eq (hu.trans hdk)
  rw [hu_eq] at hidx
  unfold Kernel.parse.Input.name
  rw [hidx, Std.bind_ok]
  dsimp only
  rw [indexMap_get_small_identity_sd w64 hk_lt hk_u32, Std.bind_ok]
  unfold core.option.Option.ok_or_else
  rfl

private theorem parse_input_expr_of_digit_sd (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} {v : Kernel.json.Value} {d : Std.U8} {k : Nat}
    (hnat : ValueNaturalDigits v [d]) (hdk : natOfDigitBytes [d] = k)
    (hk_lt : k < self.exprs.identity.val) (hk_u32 : k < 2 ^ 32) :
    Kernel.parse.Input.expr self v = .ok (.Ok (u32OfSd k hk_u32)) := by
  obtain ⟨idx, hidx, _, hsmall, _⟩ := ingest_index_of_valueNaturalDigits w64 hnat
  have hu64m : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  obtain ⟨u, rfl, hu⟩ := hsmall (by rw [hdk, hu64m]; omega)
  have hu_eq : u = u64OfSd k (by omega) := UScalar.eq_of_val_eq (hu.trans hdk)
  rw [hu_eq] at hidx
  unfold Kernel.parse.Input.expr
  rw [hidx, Std.bind_ok]
  dsimp only
  rw [indexMap_get_small_identity_sd w64 hk_lt hk_u32, Std.bind_ok]
  unfold core.option.Option.ok_or_else
  rfl

private theorem defClique_lp_names_sd (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} :
    Kernel.parse.Input.impl.names self (defCliqueVal w64 6#u32) =
      .ok (.Ok (alloc.vec.Vec.new Std.U32)) := by
  have hnb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  have hcast6 : UScalar.cast .Usize 6#u32 = 6#usize := by
    apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq, hnb]; decide
  unfold Kernel.parse.Input.impl.names Kernel.json.Value.elements Kernel.json.Value.item
  dsimp only [lift, defCliqueVal]; rw [Std.bind_ok, hcast6]
  have hitem6 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Kernel.json.Item)
      (defCliqueDoc w64).items 6#usize = .ok (.Array 16#u32 0#u32) := by
    rw [vec_index_usize_ok_sd _ 6#usize (by simp [defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList])]
    simp [defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList]
  rw [hitem6, Std.bind_ok]
  dsimp only
  rw [Std.bind_ok, Std.bind_ok, Std.bind_ok, Std.bind_ok]
  dsimp only
  rw [Kernel.parse.Input.impl.names_loop.eq_def]
  unfold Kernel.json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.next
  have hadd16 : Std.U32.wrapping_add 16#u32 0#u32 = 16#u32 :=
    UScalar.eq_of_val_eq (u32_wrapping_add_val_sd 16#u32 0#u32 (by decide))
  rw [hadd16, ite_eq_left rfl, Std.bind_ok]; dsimp only [uncurry]; rw [Std.bind_ok]

private theorem defClique_all_impl_sd (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} (hnames_id : self.names.identity = 3#usize) :
    ∃ vAllVec : alloc.vec.Vec Std.U32,
      Kernel.parse.Input.impl.names self (defCliqueVal w64 16#u32) = .ok (.Ok vAllVec) ∧
      vAllVec.val = [1#u32, 2#u32] := by
  have hnb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  have hcast16 : UScalar.cast .Usize 16#u32 = 16#usize := by
    apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq, hnb]; decide
  have hcast18 : UScalar.cast .Usize 18#u32 = 18#usize := by
    apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq, hnb]; decide
  have hnat_all0 : ValueNaturalDigits (defCliqueVal w64 17#u32) [49#u8] :=
    valueNaturalDigits_defClique w64 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hnat_all1 : ValueNaturalDigits (defCliqueVal w64 18#u32) [50#u8] :=
    valueNaturalDigits_defClique w64 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hname_a0 : Kernel.parse.Input.name self (defCliqueVal w64 17#u32) = .ok (.Ok 1#u32) :=
    parse_input_name_of_digit_sd w64 hnat_all0 (by decide) (by rw [hnames_id]; decide) (by decide)
  have hname_a1 : Kernel.parse.Input.name self (defCliqueVal w64 18#u32) = .ok (.Ok 2#u32) :=
    parse_input_name_of_digit_sd w64 hnat_all1 (by decide) (by rw [hnames_id]; decide) (by decide)
  unfold Kernel.parse.Input.impl.names Kernel.json.Value.elements Kernel.json.Value.item
  dsimp only [lift, defCliqueVal]; rw [Std.bind_ok, hcast16]
  have hitem16 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Kernel.json.Item)
      (defCliqueDoc w64).items 16#usize = .ok (.Array 16#u32 2#u32) := by
    rw [vec_index_usize_ok_sd _ 16#usize (by simp [defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList])]
    simp [defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList]
  have hadd162 : Std.U32.wrapping_add 16#u32 2#u32 = 18#u32 :=
    UScalar.eq_of_val_eq (u32_wrapping_add_val_sd 16#u32 2#u32 (by decide))
  rw [hitem16, Std.bind_ok]
  dsimp only
  rw [Std.bind_ok, hadd162, Std.bind_ok, Std.bind_ok,
    hcast16, hcast18, Std.bind_ok]
  dsimp only
  have hnext16 : Kernel.json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.next
      { array := { text := defCliqueText, doc := defCliqueDoc w64, index := 16#u32 },
        next := 16#usize, «end» := 18#usize } =
      .ok (some (defCliqueVal w64 17#u32),
        { array := { text := defCliqueText, doc := defCliqueDoc w64, index := 16#u32 },
          next := 17#usize, «end» := 18#usize }) := by
    unfold Kernel.json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.next
    dsimp only [lift]
    rw [ite_eq_right (show ¬ ((16#usize : Std.Usize) = 18#usize) by decide)]
    have hl16 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        (defCliqueDoc w64).links 16#usize = .ok 17#u32 := by
      rw [vec_index_usize_ok_sd _ 16#usize (by simp [defCliqueDoc, alloc.vec.Vec.from_val, defCliqueLinksList])]
      simp [defCliqueDoc, alloc.vec.Vec.from_val, defCliqueLinksList]
    have hadd16_1 : Std.Usize.wrapping_add 16#usize 1#usize = 17#usize :=
      UScalar.eq_of_val_eq (usize_wrapping_add_val_sd w64 16#usize 1#usize (by decide))
    have hat17 : Kernel.json.Value.at
        { text := defCliqueText, doc := defCliqueDoc w64, index := 16#u32 } 17#u32 =
        .ok (defCliqueVal w64 17#u32) := rfl
    rw [hl16, Std.bind_ok, hadd16_1, Std.bind_ok, hat17, Std.bind_ok]
  have hnext17 : Kernel.json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.next
      { array := { text := defCliqueText, doc := defCliqueDoc w64, index := 16#u32 },
        next := 17#usize, «end» := 18#usize } =
      .ok (some (defCliqueVal w64 18#u32),
        { array := { text := defCliqueText, doc := defCliqueDoc w64, index := 16#u32 },
          next := 18#usize, «end» := 18#usize }) := by
    unfold Kernel.json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.next
    dsimp only [lift]
    rw [ite_eq_right (show ¬ ((17#usize : Std.Usize) = 18#usize) by decide)]
    have hl17 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        (defCliqueDoc w64).links 17#usize = .ok 18#u32 := by
      rw [vec_index_usize_ok_sd _ 17#usize (by simp [defCliqueDoc, alloc.vec.Vec.from_val, defCliqueLinksList])]
      simp [defCliqueDoc, alloc.vec.Vec.from_val, defCliqueLinksList]
    have hadd17_1 : Std.Usize.wrapping_add 17#usize 1#usize = 18#usize :=
      UScalar.eq_of_val_eq (usize_wrapping_add_val_sd w64 17#usize 1#usize (by decide))
    have hat18 : Kernel.json.Value.at
        { text := defCliqueText, doc := defCliqueDoc w64, index := 16#u32 } 18#u32 =
        .ok (defCliqueVal w64 18#u32) := rfl
    rw [hl17, Std.bind_ok, hadd17_1, Std.bind_ok, hat18, Std.bind_ok]
  have hnext18 : Kernel.json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.next
      { array := { text := defCliqueText, doc := defCliqueDoc w64, index := 16#u32 },
        next := 18#usize, «end» := 18#usize } =
      .ok (none,
        { array := { text := defCliqueText, doc := defCliqueDoc w64, index := 16#u32 },
          next := 18#usize, «end» := 18#usize }) := by
    unfold Kernel.json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.next
    dsimp only
    rw [ite_eq_left rfl]
  have hpush1 : ∃ v1, alloc.vec.Vec.push (alloc.vec.Vec.new Std.U32) 1#u32 = .ok v1 ∧ v1.val = [1#u32] := by
    unfold alloc.vec.Vec.push
    have hcond : (decide ((alloc.vec.Vec.new Std.U32).val.length + 1 ≤ U32.max) ||
        decide ((alloc.vec.Vec.new Std.U32).val.length + 1 ≤ Usize.max)) = true := by
      have h32 : (alloc.vec.Vec.new Std.U32).val.length + 1 ≤ U32.max := by rw [u32_max_eq_sd]; decide
      exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h32))
    dsimp only; rw [dite_eq_left hcond]
    exact ⟨_, rfl, by simp [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val]⟩
  obtain ⟨v1, hv1, hv1_val⟩ := hpush1
  have hpush2 : ∃ v2, alloc.vec.Vec.push v1 2#u32 = .ok v2 ∧ v2.val = [1#u32, 2#u32] := by
    unfold alloc.vec.Vec.push
    have hcond : (decide (v1.val.length + 1 ≤ U32.max) ||
        decide (v1.val.length + 1 ≤ Usize.max)) = true := by
      have h32 : v1.val.length + 1 ≤ U32.max := by rw [hv1_val, u32_max_eq_sd]; decide
      exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h32))
    dsimp only; rw [dite_eq_left hcond]
    exact ⟨_, rfl, by
      simp only [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val, List.concat_eq_append]
      change v1.val ++ [2#u32] = [1#u32, 2#u32]
      rw [hv1_val]; rfl⟩
  obtain ⟨v2, hv2, hv2_val⟩ := hpush2
  have hloop18 : Kernel.parse.Input.impl.names_loop
      { array := { text := defCliqueText, doc := defCliqueDoc w64, index := 16#u32 },
        next := 18#usize, «end» := 18#usize } self v2 =
      .ok (Sum.inl (v2,
        { array := { text := defCliqueText, doc := defCliqueDoc w64, index := 16#u32 },
          next := 18#usize, «end» := 18#usize })) := by
    rw [Kernel.parse.Input.impl.names_loop.eq_def, hnext18, Std.bind_ok]; rfl
  have hloop17 : Kernel.parse.Input.impl.names_loop
      { array := { text := defCliqueText, doc := defCliqueDoc w64, index := 16#u32 },
        next := 17#usize, «end» := 18#usize } self v1 =
      .ok (Sum.inl (v2,
        { array := { text := defCliqueText, doc := defCliqueDoc w64, index := 16#u32 },
          next := 18#usize, «end» := 18#usize })) := by
    rw [Kernel.parse.Input.impl.names_loop.eq_def, hnext17, Std.bind_ok]
    dsimp only [uncurry]
    rw [hname_a1, Std.bind_ok]
    change (do
      let names1 ← v1.push 2#u32
      Kernel.parse.Input.impl.names_loop
        { array := { text := defCliqueText, doc := defCliqueDoc w64, index := 16#u32 },
          next := 18#usize, «end» := 18#usize } self names1) = _
    rw [hv2, Std.bind_tc_ok]
    exact hloop18
  have hloop16 : Kernel.parse.Input.impl.names_loop
      { array := { text := defCliqueText, doc := defCliqueDoc w64, index := 16#u32 },
        next := 16#usize, «end» := 18#usize } self (alloc.vec.Vec.new Std.U32) =
      .ok (Sum.inl (v2,
        { array := { text := defCliqueText, doc := defCliqueDoc w64, index := 16#u32 },
          next := 18#usize, «end» := 18#usize })) := by
    rw [Kernel.parse.Input.impl.names_loop.eq_def, hnext16, Std.bind_ok]
    dsimp only [uncurry]
    rw [hname_a0, Std.bind_ok]
    change (do
      let names1 ← (alloc.vec.Vec.new Std.U32).push 1#u32
      Kernel.parse.Input.impl.names_loop
        { array := { text := defCliqueText, doc := defCliqueDoc w64, index := 16#u32 },
          next := 17#usize, «end» := 18#usize } self names1) = _
    rw [hv1, Std.bind_tc_ok]
    exact hloop17
  rw [hloop16, Std.bind_ok]
  exact ⟨v2, rfl, hv2_val⟩

private theorem defClique_constant_names_sd (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} (hnames_id : self.names.identity = 3#usize)
    (hv_fl : self.views.local.flat = none)
    (hv_ent : self.views.local.local.contents.entries = []) :
    ∃ all : alloc.vec.Vec Std.U32,
      Kernel.parse.Input.constant_names self (defCliqueVal w64 16#u32) = .ok (.Ok all) ∧
      all.val = [1#u32, 2#u32] := by
  obtain ⟨vAllVec, hall_impl, hall_val⟩ := defClique_all_impl_sd w64 hnames_id
  refine ⟨vAllVec, ?_, hall_val⟩
  unfold Kernel.parse.Input.constant_names
  rw [hall_impl, Std.bind_ok]
  have hlen2 : alloc.vec.Vec.len vAllVec = 2#usize :=
    UScalar.eq_of_val_eq (by change vAllVec.val.length = 2; rw [hall_val]; rfl)
  dsimp only
  rw [Kernel.parse.Input.constant_names_loop.eq_def]
  have h0lt : (0#usize).val < vAllVec.val.length := by rw [hall_val]; decide
  obtain ⟨back0, hmut0, _, hself0⟩ := vec_index_mut_ok_sd vAllVec 0#usize h0lt
  rw [hlen2, ite_eq_left (by decide), vec_index_usize_ok_sd vAllVec 0#usize h0lt,
    Std.bind_ok, parse_input_visible_constant_empty_sd _ hv_fl hv_ent, Std.bind_ok,
    hmut0, Std.bind_ok]
  dsimp only [uncurry, lift]; rw [Std.bind_ok, hself0]
  rw [show Std.Usize.wrapping_add 0#usize 1#usize = 1#usize from
    UScalar.eq_of_val_eq (usize_wrapping_add_val_sd w64 0#usize 1#usize (by decide))]
  rw [Kernel.parse.Input.constant_names_loop.eq_def]
  have h1lt : (1#usize).val < vAllVec.val.length := by rw [hall_val]; decide
  obtain ⟨back1, hmut1, _, hself1⟩ := vec_index_mut_ok_sd vAllVec 1#usize h1lt
  rw [hlen2, ite_eq_left (by decide), vec_index_usize_ok_sd vAllVec 1#usize h1lt,
    Std.bind_ok, parse_input_visible_constant_empty_sd _ hv_fl hv_ent, Std.bind_ok,
    hmut1, Std.bind_ok]
  dsimp only [uncurry, lift]; rw [Std.bind_ok, hself1]
  rw [show Std.Usize.wrapping_add 1#usize 1#usize = 2#usize from
    UScalar.eq_of_val_eq (usize_wrapping_add_val_sd w64 1#usize 1#usize (by decide))]
  rw [Kernel.parse.Input.constant_names_loop.eq_def]
  rw [hlen2, ite_eq_right (show ¬ ((2#usize : Std.Usize) < 2#usize) by decide), Std.bind_ok]

private theorem defClique_hnat_name_sd (w64 : System.Platform.numBits = 64) :
    ValueNaturalDigits (defCliqueVal w64 4#u32) [49#u8] :=
  valueNaturalDigits_defClique w64 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem defClique_hnat_ty_sd (w64 : System.Platform.numBits = 64) :
    ValueNaturalDigits (defCliqueVal w64 8#u32) [48#u8] :=
  valueNaturalDigits_defClique w64 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem defClique_hnat_val_sd (w64 : System.Platform.numBits = 64) :
    ValueNaturalDigits (defCliqueVal w64 10#u32) [48#u8] :=
  valueNaturalDigits_defClique w64 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem defClique_hscan_h_sd (w64 : System.Platform.numBits = 64) :
    ValueScannedString (defCliqueVal w64 12#u32) "abbrev".toList :=
  ⟨.String 62#u32 68#u32 false,
    by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList],
    scannedStringAt_defClique_slice (by decide) (by decide) (by decide) (by decide) (by decide)
      (plainChar_of_forall_mem (by decide))⟩

private theorem defClique_hscan_s_sd (w64 : System.Platform.numBits = 64) :
    ValueScannedString (defCliqueVal w64 14#u32) "partial".toList :=
  ⟨.String 80#u32 87#u32 false,
    by simp [defCliqueVal, defCliqueDoc, alloc.vec.Vec.from_val, defCliqueItemsList],
    scannedStringAt_defClique_slice (by decide) (by decide) (by decide) (by decide) (by decide)
      (plainChar_of_forall_mem (by decide))⟩

private theorem derive_defClique_lookups_sd (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input}
    (hnames_id : self.names.identity = 3#usize)
    (hexprs_id : self.exprs.identity = 1#usize)
    (hv_fl : self.views.local.flat = none)
    (hv_ent : self.views.local.local.contents.entries = []) :
    ∃ (cowH cowS : Kernel.alloc.borrow.Cow Str String)
      (all : alloc.vec.Vec Std.U32) (d0 : Kernel.env.Decl),
      Kernel.parse.Input.expr self (defCliqueVal w64 8#u32) = .ok (.Ok 0#u32) ∧
      Kernel.parse.Input.expr self (defCliqueVal w64 10#u32) = .ok (.Ok 0#u32) ∧
      Kernel.json.Value.as_str (defCliqueVal w64 12#u32) = .ok (.Ok cowH) ∧
      alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref
        Kernel.Str.Insts.AllocBorrowToOwnedString cowH = .ok (toStr "abbrev") ∧
      Kernel.json.Value.as_str (defCliqueVal w64 14#u32) = .ok (.Ok cowS) ∧
      alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref
        Kernel.Str.Insts.AllocBorrowToOwnedString cowS = .ok (toStr "partial") ∧
      Kernel.parse.Input.constant_names self (defCliqueVal w64 16#u32) = .ok (.Ok all) ∧
      all.val = [1#u32, 2#u32] ∧
      Kernel.parse.Input.base_decl self (defCliqueVal w64 2#u32) (.Definition 0#u32 .Abbrev) =
        .ok (.Ok d0) ∧
      d0.kind = .Definition 0#u32 .Abbrev ∧
      d0.name = 1#u32 := by
  obtain ⟨cowH, hhints, hderefH⟩ :=
    as_str_deref_of_scanned_sd w64 (defClique_hscan_h_sd w64) (by rw [u32_max_eq_sd]; decide)
  obtain ⟨cowS, hsafety, hderefS⟩ :=
    as_str_deref_of_scanned_sd w64 (defClique_hscan_s_sd w64) (by rw [u32_max_eq_sd]; decide)
  have hexpr_ty : Kernel.parse.Input.expr self (defCliqueVal w64 8#u32) = .ok (.Ok 0#u32) :=
    parse_input_expr_of_digit_sd w64 (defClique_hnat_ty_sd w64) (by decide) (by rw [hexprs_id]; decide) (by decide)
  have hexpr_val : Kernel.parse.Input.expr self (defCliqueVal w64 10#u32) = .ok (.Ok 0#u32) :=
    parse_input_expr_of_digit_sd w64 (defClique_hnat_val_sd w64) (by decide) (by rw [hexprs_id]; decide) (by decide)
  have hname1 : Kernel.parse.Input.name self (defCliqueVal w64 4#u32) = .ok (.Ok 1#u32) :=
    parse_input_name_of_digit_sd w64 (defClique_hnat_name_sd w64) (by decide) (by rw [hnames_id]; decide) (by decide)
  obtain ⟨vAllVec, hcn, hall_val⟩ := defClique_constant_names_sd w64 hnames_id hv_fl hv_ent
  have hdef := objectMembersWF_defCliqueDef w64
  have hfield_lp : Kernel.json.Value.field (defCliqueVal w64 2#u32) (toStr "levelParams") =
      .ok (.Ok (defCliqueVal w64 6#u32)) :=
    json_value_field_of_get_some
      (json_value_get_object_toStr w64 hdef "levelParams" (by rw [u32_max_eq_sd]; decide))
  have hfield_nm : Kernel.json.Value.field (defCliqueVal w64 2#u32) (toStr "name") =
      .ok (.Ok (defCliqueVal w64 4#u32)) :=
    json_value_field_of_get_some
      (json_value_get_object_toStr w64 hdef "name" (by rw [u32_max_eq_sd]; decide))
  have hfield_ty : Kernel.json.Value.field (defCliqueVal w64 2#u32) (toStr "type") =
      .ok (.Ok (defCliqueVal w64 8#u32)) :=
    json_value_field_of_get_some
      (json_value_get_object_toStr w64 hdef "type" (by rw [u32_max_eq_sd]; decide))
  have hget_uns : Kernel.json.Value.get (defCliqueVal w64 2#u32) (toStr "isUnsafe") = .ok none :=
    json_value_get_object_toStr w64 hdef "isUnsafe" (by rw [u32_max_eq_sd]; decide)
  let d0 : Kernel.env.Decl :=
    { «name» := 1#u32, params := alloc.vec.Vec.new Std.U32, ty := 0#u32,
      kind := .Definition 0#u32 .Abbrev, unsafe_ := false, «partial» := false, identity := none }
  have hbase : Kernel.parse.Input.base_decl self (defCliqueVal w64 2#u32) (.Definition 0#u32 .Abbrev) =
      .ok (.Ok d0) := by
    unfold Kernel.parse.Input.base_decl
    rw [hfield_lp, Std.bind_ok]; dsimp only
    rw [defClique_lp_names_sd w64, Std.bind_ok]; dsimp only
    have hdup : Kernel.parse.has_duplicates (alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U32)) = .ok false := by
      unfold Kernel.parse.has_duplicates
      rw [ite_eq_left (show Slice.len (alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U32)) <= 1#usize by decide)]
    rw [hdup, Std.bind_ok, ite_eq_right Bool.false_ne_true, hfield_nm, Std.bind_ok]; dsimp only
    have hcname : Kernel.parse.Input.constant_name self (defCliqueVal w64 4#u32) = .ok (.Ok 1#u32) := by
      unfold Kernel.parse.Input.constant_name
      rw [hname1, Std.bind_ok]; dsimp only
      rw [parse_input_visible_constant_empty_sd _ hv_fl hv_ent, Std.bind_ok]
    rw [hcname, Std.bind_ok]; dsimp only
    rw [hfield_ty, Std.bind_ok]; dsimp only
    rw [hexpr_ty, Std.bind_ok]; dsimp only
    rw [hget_uns, Std.bind_ok, Std.bind_ok]
  exact ⟨cowH, cowS, vAllVec, d0, hexpr_ty, hexpr_val, hhints, hderefH, hsafety, hderefS,
    hcn, hall_val, hbase, rfl, rfl⟩

private theorem compact_with_capacity_256_ok_sd (w64 : System.Platform.numBits = 64) :
    ∃ cni1, Kernel.env.CompactNameIntern.with_capacity 256#usize = .ok cni1 ∧
      cni1.len = 1#usize ∧
      cni1.slots.val = (List.replicate 512 (0#u32, 0#u32)).set 0 (0#u32, 1#u32) := by
  unfold Kernel.env.CompactNameIntern.with_capacity
  have hnb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  have hmul : (256#usize).val * 2 ≤ Usize.max := by rw [usize_max_eq_sd w64]; decide
  have hsat : core.num.Usize.saturating_mul 256#usize 2#usize = .ok 512#usize := by
    unfold core.num.Usize.saturating_mul
    dsimp only; congr 1; apply UScalar.eq_of_val_eq
    change min ((256#usize).val * (2#usize).val) Usize.max = 512
    have h256 : (256#usize).val = 256 := rfl
    have h2 : (2#usize).val = 2 := rfl
    rw [h256, h2, Nat.min_eq_left (by rw [usize_max_eq_sd w64]; decide)]
  have h512_np : (512 : Nat).nextPowerOfTwo = 512 :=
    Nat.nextPowerOfTwo_eq_self (show Nat.isPowerOfTwo 512 from ⟨9, by decide⟩)
  have hnp2 : core.num.Usize.next_power_of_two 512#usize = .ok 512#usize := by
    unfold core.num.Usize.next_power_of_two
    have hlt512 : (512#usize).val.nextPowerOfTwo < 2 ^ UScalarTy.Usize.numBits := by
      change (512 : Nat).nextPowerOfTwo < 2 ^ UScalarTy.Usize.numBits
      rw [h512_np, hnb]; decide
    change (if h : (512#usize).val.nextPowerOfTwo < 2 ^ UScalarTy.Usize.numBits then
      Result.ok (Usize.ofNatCore (512#usize).val.nextPowerOfTwo h) else Result.ok 0#usize) = .ok 512#usize
    rw [dite_eq_left hlt512]
    congr 1; apply UScalar.eq_of_val_eq; change (512 : Nat).nextPowerOfTwo = 512; exact h512_np
  have hmax : core.cmp.impls.OrdUsize.max 512#usize 256#usize = 512#usize := by
    apply UScalar.eq_of_val_eq; rw [core.cmp.impls.OrdUsize.max_val]; decide
  rw [hsat, Std.bind_ok, hnp2, Std.bind_ok]; dsimp only [lift]
  rw [hmax, Std.bind_ok]
  obtain ⟨v512, hv512_ok, hv512_val⟩ : ∃ v : alloc.vec.Vec (Std.U32 × Std.U32),
      alloc.vec.from_elem (BuiltinClone (Std.U32 × Std.U32)) (0#u32, 0#u32) 512#usize = .ok v ∧
      v.val = List.replicate 512 (0#u32, 0#u32) := by
    have hspec := alloc.vec.from_elem_spec (BuiltinClone (Std.U32 × Std.U32)) (0#u32, 0#u32) 512#usize rfl
    cases hm : alloc.vec.from_elem (BuiltinClone (Std.U32 × Std.U32)) (0#u32, 0#u32) 512#usize using Result.cases with
    | ret v => rw [hm] at hspec; exact ⟨v, rfl, ((WP.spec_ok v).mp hspec).1⟩
    | vis i k => rw [hm] at hspec; exact ((WP.spec_vis i k).mp hspec).elim
    | div => rw [hm] at hspec; exact (WP.spec_div.mp hspec).elim
  rw [hv512_ok, Std.bind_ok]
  unfold Kernel.env.CompactNameIntern.insert_raw
  have hlen512 : alloc.vec.Vec.len v512 = 512#usize :=
    UScalar.eq_of_val_eq (by change v512.val.length = 512; rw [hv512_val, List.length_replicate])
  have hnogrow : ¬ (Std.Usize.wrapping_mul (Std.Usize.wrapping_add 0#usize 1#usize) 4#usize >=
      Std.Usize.wrapping_mul 512#usize 3#usize) := by
    have h1 : (Std.Usize.wrapping_add 0#usize 1#usize).val = 1 :=
      usize_wrapping_add_val_sd w64 0#usize 1#usize (by decide)
    have h2 : (Std.Usize.wrapping_mul (Std.Usize.wrapping_add 0#usize 1#usize) 4#usize).val = 4 := by
      rw [usize_wrapping_mul_val_sd w64 _ 4#usize (by rw [h1]; decide), h1]; rfl
    have h3 : (Std.Usize.wrapping_mul 512#usize 3#usize).val = 1536 :=
      usize_wrapping_mul_val_sd w64 512#usize 3#usize (by decide)
    change ¬ ((Std.Usize.wrapping_mul (Std.Usize.wrapping_add 0#usize 1#usize) 4#usize).val ≥
      (Std.Usize.wrapping_mul 512#usize 3#usize).val)
    rw [h2, h3]; decide
  dsimp only [lift]
  rw [hlen512, Std.bind_ok, Std.bind_ok, Std.bind_ok, ite_eq_right hnogrow, Std.bind_ok]
  have hmask : Std.Usize.wrapping_sub 512#usize 1#usize = 511#usize :=
    UScalar.eq_of_val_eq (usize_wrapping_sub_val_sd w64 512#usize 1#usize (by decide))
  have h0and : UScalar.cast .Usize 0#u32 &&& 511#usize = 0#usize := by
    apply UScalar.eq_of_val_eq
    rw [usize_and_511_val_sd]
    have hcv : (UScalar.cast UScalarTy.Usize 0#u32).val = 0 := by
      rw [UScalar.cast_val_eq, hnb]; decide
    rw [hcv]; rfl
  dsimp only
  rw [hlen512, hmask, Std.bind_ok, Std.bind_ok, h0and, Std.bind_ok]
  have h0_lt : (0#usize).val < v512.val.length := by rw [hv512_val, List.length_replicate]; decide
  have hv512_0 : v512.val[(0#usize).val]'h0_lt = (0#u32, 0#u32) := by
    have h0v : (0#usize).val = 0 := rfl
    simp only [hv512_val, h0v]; exact List.getElem_replicate (by rw [List.length_replicate]; decide)
  rw [Kernel.env.CompactNameIntern.insert_raw_loop.eq_def]
  rw [vec_index_usize_ok_sd v512 0#usize h0_lt, hv512_0, Std.bind_ok]
  dsimp only [uncurry]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  have hadd01_u32 : Std.U32.wrapping_add 0#u32 1#u32 = 1#u32 :=
    UScalar.eq_of_val_eq (u32_wrapping_add_val_sd 0#u32 1#u32 (by decide))
  have hadd01_us : Std.Usize.wrapping_add 0#usize 1#usize = 1#usize :=
    UScalar.eq_of_val_eq (usize_wrapping_add_val_sd w64 0#usize 1#usize (by decide))
  rw [hadd01_u32]
  obtain ⟨back0, hmut0, hback0_val, _⟩ := vec_index_mut_ok_sd v512 0#usize h0_lt
  rw [hv512_0] at hmut0
  rw [hmut0, Std.bind_ok]
  dsimp only [uncurry]
  rw [hadd01_us]
  exact ⟨_, rfl, rfl, by rw [hback0_val, hv512_val]; rfl⟩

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

/-- Record-level clique creation and interruption with the unsized CLI compact initialization.
Only the environment changes at initialization, so `import_hints` retains its initial value.
The creation record uses a hand-built JSON item table with root index zero. The witness makes
no claim that decoding the text produces this layout.

Starting from `Kernel.parse.Input.new threads = .ok s0` on a 64-bit platform, given the
`CompactNameIntern.hash_str`
boundary-axiom success witnesses for `"f"` and `"g"` plus an interrupting UTF-8 decoded
single-key unhandled record `vOther`:
1. Executes unsized CLI compact init (`enable_compact_name_intern s0.env 256#usize = .ok e1`,
   `s1 := { s0 with env := e1 }`) with `e1.compact_name_intern = some cni1` and `SessionCoreWF s1`;
2. Populates two valid non-anonymous names (`"f"` at `1#u32` and `"g"` at `2#u32`) through real
   `parse.Input.name_record` (and `parse.Input.commit_term`) transitions (`s1 → s2 → s3`), and one
   `Sort 0` expression (`0#u32`, reusing level `0` from `Input.new`) through a real
   `parse.Input.expr_record` (and `parse.Input.commit_term`) transition (`s3 → s4`), preserving
   `compact_name_intern = some _` and `SessionCoreWF` at every step;
3. Constructs a concrete `"def"` JSON document (`vWrap`, `vDef`) and derives `expr`,
   `constant_names` (`[1#u32, 2#u32]`), and `base_decl` on `s4` (with zero assumed lookups), then
   executes closed-clique creation through real `parse.Input.constant` and `parse.Input.record`,
   producing `sClique` with `sClique.clique = some cl` (`cl.all.val = [1#u32, 2#u32]`,
   `cl.defs.val.length = 1`), `sClique.env = s4.env`, `sClique.env.compact_name_intern = some cni3`,
   `sClique.env.written = none`, and `SessionCoreWF sClique`;
4. States the normal-return implication for `parse.Input.commit s4 (.Other vWrap) = .ok (rC, sCommit)`
   (distinct from constructing the `commit` / `rewind_nodes` / `check_kept_handles` call): any such
   normal return yields `rC = .Ok ()`, `sCommit.clique = some cl`, `sCommit.env = s4.env`,
   `sCommit.env.compact_name_intern = some cni3`, `sCommit.env.written = none`,
   `sCommit.transaction_failed = false`, and `SessionCoreWF sCommit`;
5. Starting from the `record`-produced state `sClique` (distinct from a committed sequence), proves
   that interrupting `sClique` with `vOther` safely looks up `next = 2#u32` (compact-interned `"g"`)
   and its display string `disp` in `sClique.env.names` without format premises, publishes nothing,
   preserves `SessionCoreWF` and `compact_name_intern = some cni3`, and—under conditional
   format-success evidence on `interruptedCliqueFmtArgs disp`—concretely returns `.Err` from
   `record`, `commit_inner`, and `commit`. -/
theorem control_cli_unsized_compact_clique_creation_and_interruption
    (w64 : System.Platform.numBits = 64)
    {threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner}
    {s0 : Kernel.parse.Input} (hnew : Kernel.parse.Input.new threads = .ok s0)
    {h1 h2 : Std.U32}
    (hhash1 : Kernel.env.CompactNameIntern.hash_str 0#u32 (toStr "f") = .ok h1)
    (hhash2 : Kernel.env.CompactNameIntern.hash_str 0#u32 (toStr "g") = .ok h2)
    {doc doc1 : Kernel.json.Document} {line : Str} {textCs : List Char}
    {vOther wOther : Kernel.json.Value} {kOther : String}
    (hutf8 : line.val = bytesOfChars textCs)
    (hdec : Kernel.ingest.decode doc line = .ok (.Ok (.Other vOther), doc1))
    (hobjOther : ObjectMembersWF vOther [(kOther, wOther)])
    (hk_unhandled : kOther ∉ ["inductive", "quot", "axiom", "def", "opaque", "thm"]) :
    ∃ (e1 : Kernel.env.Environment)
      (cni1 cni2 cni3 : Kernel.env.CompactNameIntern)
      (s2 s3 s4 sClique : Kernel.parse.Input)
      (vWrap vDef vAll : Kernel.json.Value)
      (all : alloc.vec.Vec Std.U32) (d0 : Kernel.env.Decl)
      (cl : Kernel.parse.Clique) (disp : alloc.sync.Arc Str),
      let s1 : Kernel.parse.Input := { s0 with env := e1 }
      -- 1. Unsized CLI compact init
      Kernel.env.Environment.enable_compact_name_intern s0.env 256#usize = .ok e1 ∧
      e1.compact_name_intern = some cni1 ∧
      SessionCoreWF s1 ∧
      -- 2. Real `name_record` (x2) and `expr_record` (`Sort 0`) population via `commit_term`
      Kernel.parse.Input.name_record s1 (.Small 1#u64) (.Small 0#u64) (.Str (toStr "f")) =
        .ok (.Ok (), s2) ∧
      Kernel.parse.Input.commit_term s1 (.Name (.Small 1#u64) (.Small 0#u64) (.Str (toStr "f"))) =
        .ok (.Ok none, s2) ∧
      s2.env.compact_name_intern = some cni2 ∧
      SessionCoreWF s2 ∧
      Kernel.parse.Input.name_record s2 (.Small 2#u64) (.Small 0#u64) (.Str (toStr "g")) =
        .ok (.Ok (), s3) ∧
      Kernel.parse.Input.commit_term s2 (.Name (.Small 2#u64) (.Small 0#u64) (.Str (toStr "g"))) =
        .ok (.Ok none, s3) ∧
      s3.env.compact_name_intern = some cni3 ∧
      SessionCoreWF s3 ∧
      Kernel.parse.Input.expr_record s3 (.Small 0#u64) (.Sort (.Small 0#u64)) =
        .ok (.Ok (), s4) ∧
      Kernel.parse.Input.commit_term s3 (.Expr (.Small 0#u64) (.Sort (.Small 0#u64))) =
        .ok (.Ok none, s4) ∧
      s4.env = s3.env ∧
      s4.env.compact_name_intern = some cni3 ∧
      SessionCoreWF s4 ∧
      -- 3. Derived lookups on `s4` and real closed-clique creation through `constant` and `record`
      ObjectMembersWF vWrap [("def", vDef)] ∧
      Kernel.json.Value.field vDef (toStr "all") = .ok (.Ok vAll) ∧
      Kernel.parse.Input.constant_names s4 vAll = .ok (.Ok all) ∧
      all.val = [1#u32, 2#u32] ∧
      Kernel.parse.Input.base_decl s4 vDef (.Definition 0#u32 .Abbrev) = .ok (.Ok d0) ∧
      d0.name = 1#u32 ∧
      Kernel.parse.Input.constant s4 vDef .Definition = .ok (.Ok (), sClique) ∧
      Kernel.parse.Input.record s4 vWrap = .ok (.Ok (), sClique) ∧
      sClique.clique = some cl ∧
      cl.all = all ∧
      cl.defs.val.length = 1 ∧
      sClique.env = s4.env ∧
      sClique.env.compact_name_intern = some cni3 ∧
      sClique.env.written = none ∧
      SessionCoreWF sClique ∧
      -- 4. Normal-return postcondition implication for `commit` on the creation record
      (∀ rC sCommit,
        Kernel.parse.Input.commit s4 (.Other vWrap) = .ok (rC, sCommit) →
        rC = .Ok () ∧
        sCommit.clique = some cl ∧
        sCommit.env = s4.env ∧
        sCommit.env.compact_name_intern = some cni3 ∧
        sCommit.env.written = none ∧
        sCommit.transaction_failed = false ∧
        SessionCoreWF sCommit) ∧
      -- 5. Safe interruption-diagnostic lookup of handle `2#u32` (compact-interned `"g"`) from
      --    `sClique`, zero publication, and conditional concrete `.Err` rejection
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        cl.all (alloc.vec.Vec.len cl.defs) = .ok 2#u32 ∧
      Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
        sClique.env.names 2#usize = .ok disp ∧
      (∀ r s', Kernel.parse.Input.record sClique vOther = .ok (r, s') →
        (∃ err, r = .Err err) ∧ s' = sClique) ∧
      (∀ r s', Kernel.parse.Input.commit_inner sClique (.Other vOther) = .ok (r, s') →
        (∃ err, r = .Err err) ∧ s' = sClique) ∧
      (∀ r s', Kernel.parse.Input.commit sClique (.Other vOther) = .ok (r, s') →
        (∃ err, r = .Err err) ∧ s'.env = s4.env ∧ s'.clique = some cl ∧ SessionCoreWF s') ∧
      (∀ a2 msg, interruptedCliqueFmtArgs disp = .ok a2 →
        alloc.fmt.format a2 = .ok msg →
        ∃ err,
          Kernel.parse.Input.record sClique vOther = .ok (.Err err, sClique) ∧
          Kernel.parse.Input.commit_inner sClique (.Other vOther) = .ok (.Err err, sClique) ∧
          Kernel.parse.Input.commit sClique (.Other vOther) =
            .ok (.Err err, { sClique with transaction_failed := true })) := by
  obtain ⟨hwf0, hlen0, hcl0, hroot0, hcni0, hwr0, _, htf0, hd_ent, hd_fl,
    hn_bl, _, hn_vl, _, _, hk_bl, _, hk_vl, hk_tl, _, _, hll0⟩ := parse_input_new_session_wf w64 hnew
  obtain ⟨hn_id0, hn_d0, hn_s0, hn_u0, hl_id0, _, _, _, he_id0, he_d0, he_s0, he_u0, hih0,
    hv_fl0, hv_ent0, hhold0, hnm_fl0, hnm_un0, hnm_le0, hnt_len0,
    hul_bl, hul_vals, hul_t, hpk_bl, _, hpk_t, hbl0, hhpk, hhtl, hhfl, hhun, hhle, hhpr, hhls,
    ⟨m_ni, hm_ni⟩⟩ :=
    parse_input_new_extra_sd w64 hnew
  -- Step 1: Unsized CLI compact init (`enable_compact_name_intern s0.env 256#usize = .ok e1`)
  obtain ⟨cni1, hcni1_ok, hclen1, hcslots1⟩ := compact_with_capacity_256_ok_sd w64
  let e1 : Kernel.env.Environment :=
    { s0.env with name_intern := m_ni, compact_name_intern := some cni1 }
  have hen : Kernel.env.Environment.enable_compact_name_intern s0.env 256#usize = .ok e1 := by
    unfold Kernel.env.Environment.enable_compact_name_intern
    obtain ⟨n1, hn1, hn1_val⟩ := arena_len_concrete_sd w64 s0.env.names hn_bl (by omega)
    have hn1_eq : n1 = 1#usize := UScalar.eq_of_val_eq (by rw [hn1_val, hnt_len0]; rfl)
    have hdecls_len : Kernel.storage.Map.impl.len Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
        Kernel.U32.Insts.Leap_kernelStorageStableHash s0.env.decls.deref = .ok 0#usize := by
      unfold Kernel.storage.Map.impl.len; rw [hd_fl]
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte,
        std.collections.hash.map.HashMap.len, hd_ent, List.length_nil]
      exact congrArg Result.ok (UScalar.eq_of_val_eq rfl)
    rw [hn1, hn1_eq, Std.bind_ok, ite_eq_left rfl]
    dsimp only [lift]; rw [Std.bind_ok, hdecls_len, Std.bind_ok, ite_eq_left rfl, hcni0]
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, hm_ni, Std.bind_ok, hcni1_ok]
    rfl
  let s1 : Kernel.parse.Input := { s0 with env := e1 }
  have hwf1 : SessionCoreWF s1 := (parse_input_cli_init_unsized_wf w64 hwf0 hen).1
  have hf1 : CompactFreshEnv e1 cni1 [.Root] 1 :=
    ⟨rfl, by rw [hcslots1, List.length_set, List.length_replicate], by rw [hclen1]; rfl,
      hn_bl, hn_vl, hnt_len0, hk_bl, hk_vl, hk_tl, rfl, hhold0, hnm_fl0, hnm_un0, hnm_le0,
      by rw [hll0]; decide, hwr0⟩
  -- Step 2: Real `name_record` ("f" -> 1#u32, "g" -> 2#u32) and `expr_record` (`Sort 0` -> 0#u32)
  obtain ⟨e2, cni2, idx1, hstr1, hf2, hidx1_pos, hidx1_lt, hslots2⟩ :=
    compact_str_name_insert_first_sd w64 hf1 hcslots1 hhash1
  have hplen_f : (toStr "f").val.length = 1 := by
    rw [toStr_val "f" (by rw [u32_max_eq_sd]; decide)]; decide
  obtain ⟨hnr1, hct1⟩ := parse_input_name_record_plain_sd w64 (self := s1) (k := 1)
    (by decide) (by decide) (by rw [hn_id0]; rfl) hn_d0 hn_s0 hn_u0 hplen_f hstr1
  let s2 : Kernel.parse.Input :=
    { s1 with env := e2, names := { s1.names with identity := 2#usize } }
  have hs2_eq : { s1 with env := e2, names := { s1.names with identity := usizeOfSd w64 (1 + 1) (by omega) } } = s2 := by
    dsimp only [s2]; congr 2
  rw [hs2_eq] at hnr1 hct1
  have hwf2 : SessionCoreWF s2 := (parse_input_name_record_session_wf w64 hwf1 hnr1).1
  obtain ⟨e3, cni3, hstr2, hf3⟩ :=
    compact_str_name_insert_second_sd w64 hf2 hidx1_pos hidx1_lt (hcslots1 ▸ hslots2) hhash2
  have hplen_g : (toStr "g").val.length = 1 := by
    rw [toStr_val "g" (by rw [u32_max_eq_sd]; decide)]; decide
  obtain ⟨hnr2, hct2⟩ := parse_input_name_record_plain_sd w64 (self := s2) (k := 2)
    (by decide) (by decide) rfl hn_d0 hn_s0 hn_u0 hplen_g hstr2
  let s3 : Kernel.parse.Input :=
    { s2 with env := e3, names := { s2.names with identity := 3#usize } }
  have hs3_eq : { s2 with env := e3, names := { s2.names with identity := usizeOfSd w64 (2 + 1) (by omega) } } = s3 := by
    dsimp only [s3]; congr 2
  rw [hs3_eq] at hnr2 hct2
  have hwf3 : SessionCoreWF s3 := (parse_input_name_record_session_wf w64 hwf2 hnr2).1
  obtain ⟨t4, her4, hct4⟩ :=
    parse_input_expr_record_sort0_sd w64 (self := s3) he_id0 he_d0 he_s0 he_u0 hl_id0 hih0
      hul_bl hul_vals hul_t hpk_bl hpk_t hbl0 hhpk hhtl hhfl hhun hhle hhpr hhls
  let s4 : Kernel.parse.Input :=
    { s3 with t := t4, exprs := { s3.exprs with identity := 1#usize } }
  have hwf4 : SessionCoreWF s4 := (parse_input_commit_term_session_wf w64 hwf3 hct4).1
  -- Step 3: Derive lookups on `s4` and execute real `constant` and `record`
  let vWrap := defCliqueVal w64 0#u32
  let vDef := defCliqueVal w64 2#u32
  have hwrap : ObjectMembersWF vWrap [("def", vDef)] := objectMembersWF_defCliqueWrap w64
  have hdef : ObjectMembersWF vDef
      [ ("name", defCliqueVal w64 4#u32), ("levelParams", defCliqueVal w64 6#u32),
        ("type", defCliqueVal w64 8#u32), ("value", defCliqueVal w64 10#u32),
        ("hints", defCliqueVal w64 12#u32), ("safety", defCliqueVal w64 14#u32),
        ("all", defCliqueVal w64 16#u32) ] := objectMembersWF_defCliqueDef w64
  obtain ⟨cowH, cowS, all, d0, _, hexpr_val, hhints, hderefH, hsafety, hderefS,
    hcn, hall_val, hbase, hkind, hd0_name⟩ :=
    derive_defClique_lookups_sd w64 (self := s4) rfl rfl hv_fl0 hv_ent0
  have hall_len : 1 < all.val.length := by rw [hall_val]; decide
  have hname0 : d0.name = all.val[0]'(by omega) := by simp [hall_val, hd0_name]
  obtain ⟨defs1, hdefs1, hconst_s4⟩ :=
    parse_input_constant_create_partial_clique w64 (self := s4) hcl0 hdef
      hexpr_val hhints hderefH hsafety hderefS hcn hall_len hbase hkind hname0
  let cl : Kernel.parse.Clique := { all, safety := .Partial, defs := defs1 }
  let sClique : Kernel.parse.Input := { s4 with clique := some cl }
  have hrec_s4 : Kernel.parse.Input.record s4 vWrap = .ok (.Ok (), sClique) := by
    rw [parse_input_record_def_eq_constant w64 (self := s4) hroot0 hcl0 hwrap]; exact hconst_s4
  have hwf_cl : SessionCoreWF sClique :=
    (parse_input_constant_session_wf w64 hwf4 hconst_s4).1
  -- Step 4: Normal-return implication for `commit s4 (.Other vWrap)`
  have hwr_e3 : e3.written = none := hf3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hcni3_eq : e3.compact_name_intern = some cni3 := hf3.1
  have hcommit_post : ∀ rC sCommit,
      Kernel.parse.Input.commit s4 (.Other vWrap) = .ok (rC, sCommit) →
      rC = .Ok () ∧
      sCommit.clique = some cl ∧
      sCommit.env = s4.env ∧
      sCommit.env.compact_name_intern = some cni3 ∧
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
    obtain ⟨eLog0, hlog0, _, htake0⟩ := log_writes_take_writes_roundtrip_sd hwr_e3
    have heLog_eq : eLog = eLog0 := by rw [hlog0] at hlog; exact (Result.ok_injective hlog).symm
    have hrec_log : Kernel.parse.Input.record { s4 with env := eLog } vWrap =
        .ok (.Ok (), { sClique with env := eLog }) := by
      rw [parse_input_record_def_eq_constant w64 (self := { s4 with env := eLog }) hroot0 hcl0 hwrap]
      obtain ⟨defs1', hdefs1', hconst_log⟩ :=
        parse_input_constant_create_partial_clique w64 (self := { s4 with env := eLog }) hcl0 hdef
          hexpr_val hhints hderefH hsafety hderefS
          (parse_input_constant_names_with_env_ok eLog hcn) hall_len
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
    exact ⟨rfl, rfl, rfl, hcni3_eq, hwr_e3, htf0, session_core_wf_with_terms t' hwf_cl⟩
  -- Step 5: Interruption from `sClique` (record-produced state) with lookup of `next = 2#u32`
  have hdisp2 : Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
      sClique.env.names 2#usize =
      .ok (e3.names.tail.val[2]'(by rw [hf3.2.2.2.2.2.1]; decide)) :=
    arena_index_tail_sd w64 e3.names 2#usize hf3.2.2.2.1 hf3.2.2.2.2.1
      (by rw [hf3.2.2.2.2.2.1]; decide)
  let disp := e3.names.tail.val[2]'(by rw [hf3.2.2.2.2.2.1]; decide)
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
  have hnext_eq : next = 2#u32 := by
    have h1 := vec_index_usize_ok_sd cl.all (alloc.vec.Vec.len cl.defs) (by simp [cl, hdefs1, hall_val])
    rw [h1] at hidx
    have := Result.ok_injective hidx
    subst this
    simp [cl, hdefs1, hall_val]
  rw [hnext_eq] at hidx hdisp'
  have hcast2 : UScalar.cast UScalarTy.Usize 2#u32 = 2#usize := by
    apply UScalar.eq_of_val_eq
    have hnum : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
    simp only [UScalar.cast_val_eq, hnum]; decide
  have hdisp_eq : disp' = disp := by
    rw [hcast2, hdisp2] at hdisp'
    exact (Result.ok_injective hdisp').symm
  rw [hdisp_eq] at hdisp' hred0 hrec_fmt
  obtain ⟨hci_norm, hcom_norm, _, hcom_int⟩ :=
    parse_input_commit_unhandled_other_of_utf8 w64 hwf_cl hutf8 hdec hnot_handled
  obtain ⟨next2, disp2, hidx2, hdisp2', hfmt2⟩ :=
    hcom_int cl hroot0 rfl ⟨kOther, wOther, hobjOther, hk_unhandled⟩
  have hnext2_eq : next2 = 2#u32 := by
    rw [hidx] at hidx2; exact (Result.ok_injective hidx2).symm
  rw [hnext2_eq] at hdisp2'
  have hdisp2_eq : disp2 = disp := by
    rw [hdisp'] at hdisp2'; exact (Result.ok_injective hdisp2').symm
  rw [hdisp2_eq] at hfmt2
  have hfield_all : Kernel.json.Value.field vDef (toStr "all") =
      .ok (.Ok (defCliqueVal w64 16#u32)) :=
    json_value_field_of_get_some (by
      have h := json_value_get_object_toStr w64 hdef "all" (by rw [u32_max_eq_sd]; decide)
      simpa using h)
  refine ⟨e1, cni1, cni2, cni3, s2, s3, s4, sClique, vWrap, vDef, defCliqueVal w64 16#u32, all, d0, cl, disp,
    hen, rfl, hwf1,
    hnr1, hct1, hf2.1, hwf2,
    hnr2, hct2, hcni3_eq, hwf3,
    her4, hct4, rfl, hcni3_eq, hwf4,
    hwrap, hfield_all, hcn, hall_val, hbase, hd0_name, hconst_s4, hrec_s4,
    rfl, rfl, by simp [cl, hdefs1], rfl, hcni3_eq, hwr_e3, hwf_cl,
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
    obtain ⟨err2, hci2, hcom2⟩ := hfmt2 hwr_e3 a2 msg ha2 hfmt
    have herr_eq : err1 = err2 := by
      unfold Kernel.parse.Input.commit_inner at hci2
      rw [parse_commit_term_other, Std.bind_ok] at hci2
      obtain ⟨cp, _, hci2⟩ := bind_eq_ok hci2
      obtain ⟨eLog, hlog, hci2⟩ := bind_eq_ok hci2
      have hrec_log_eq : Kernel.parse.Input.record { sClique with env := eLog } vOther =
          .ok (.Err err1, { sClique with env := eLog }) := by
        have hwr_log : eLog.names = e3.names := by
          unfold Kernel.env.Environment.log_writes at hlog
          rw [hwr_e3] at hlog
          unfold core.option.Option.replace at hlog
          rw [Std.bind_ok] at hlog
          have hlog' : Result.ok { e3 with written := some (alloc.vec.Vec.new Std.U32) } = Result.ok eLog :=
            (Std.bind_ok () _).symm.trans hlog
          have := (Result.ok_injective hlog').symm; rw [this]
        have hwf_log := (env_log_writes_session_wf hwf_cl hlog).1
        obtain ⟨nextL, dispL, hidxL, hdispL, hredL, _, _⟩ :=
          parse_input_record_interrupted_clique_exact w64 hwf_log hroot0
            (self := { sClique with env := eLog }) rfl hobjOther hk_ne_def
        have hnextL : nextL = 2#u32 := by
          rw [hidx] at hidxL; exact (Result.ok_injective hidxL).symm
        rw [hnextL] at hdispL
        have hdispL_eq : dispL = disp := by
          rw [hcast2, hwr_log, hdisp2] at hdispL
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
