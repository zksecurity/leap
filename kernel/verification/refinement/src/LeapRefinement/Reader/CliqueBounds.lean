module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.JsonString
public import LeapRefinement.Reader.JsonObject
public import LeapRefinement.Reader.Records
public import LeapRefinement.Reader.JsonNumber
public import LeapRefinement.Reader.Document
public import LeapRefinement.Reader.SessionCore

/-!
# Extracted Clique-Bounds Transitions and Interrupted-Clique Record Rejection

Proves mutual-definition clique transition preservation, lookup-safe interruption diagnostics,
rollback and mutual-block clique clearing, and unhandled-`Other` nonpublication directly against
the extracted `Kernel.Funs` bodies on top of the compact-aware `SessionCoreWF` invariant and
`session_core_wf_clique_lookup_safe` from `LeapRefinement.Reader.SessionCore`, composing with
`LeapRefinement.Reader.Records` and `LeapRefinement.Reader.Document` (no axioms beyond the
extraction boundary, and no raw document-invariant caller premises):

- **Premise-free standalone clique-clearing results**:
  - `mutual_definition_block_preserves_no_clique`: `declaration.Input.mutual_definition_block`
    preserves `self.clique = none` for any `env.written`.
  - `parse_rollback_clears_clique`: `parse.transaction.Input.rollback` clears `self.clique = none`
    on `.Ok ()` and leaves `self` unchanged on `.Err _`.
- **Clique transition preservation on `SessionCoreWF`**:
  - `parse_input_clique_member_session_wf`: normal-return preservation of `SessionCoreWF` (and
    `self.env.written = none → self'.env.written = none`) across `parse.Input.clique_member`
    (creation from bounded `all` with `1 < all.len`, partial progress, error reset, and completion
    through `declaration.Input.mutual_definition_block`).
  - `parse_input_constant_def_clique_session_wf`: normal-return preservation of `SessionCoreWF`
    across `parse.Input.constant` on `Constant.Definition` when a clique is already open
    (`self.clique.isSome = true`).
- **Lookup and rejection theorems on `SessionCoreWF`** (reusing
  `session_core_wf_clique_lookup_safe` from `Reader.SessionCore`):
  - `session_core_wf_clique_complete_spec`: specifies `parse.Input.clique_complete` on any
    `SessionCoreWF` state (returning `.ok (.Ok ())` when `self.clique = none`, and safe lookup
    plus exact reduction to `alloc.fmt.format` on `incompleteCliqueFmtArgs disp` when open).
  - `parse_input_record_interrupted_clique_exact`, `NotHandledDeclarationTag`,
    `parse_input_record_unhandled_other_of_utf8`, `parse_input_commit_unhandled_other_of_utf8`:
    on any valid UTF-8 line decoded by `Kernel.ingest.decode` as `.Other v` satisfying
    `NotHandledDeclarationTag v` and any `SessionCoreWF self` (deriving
    `NonObjectWF v ∨ ∃ ms, ObjectMembersWF v ms` directly from `Reader.Document` with no
    document-invariant caller premise), proves:
    - normal-return rejection (`∃ err, r = .Err err`) with zero name, expression, or declaration
      publication (`self'.env = self.env ∧ self'.names = self.names ∧ self'.exprs = self.exprs ∧
      self'.t = self.t`, and `self' = self` on `parse.Input.record` and `parse.Input.commit_inner`);
    - concrete `.ok (.Err err, _)` existence whenever `self.root = true`, `self.clique = none`,
      `v` is a non-object, or `v` has member count `≠ 1` (and for `commit_inner` / `commit` when
      `self.env.written = none` and `self.transaction_failed = false`);
    - in the non-root open-clique interruption branch (`self.root = false`, `self.clique = some _`,
      1-key unhandled object), lookup safety plus exact reduction to `alloc.fmt.format`
      (an extraction-boundary axiom `core.fmt.Arguments → Result String`), yielding concrete
      `.ok (.Err err, _)` whenever format-success evidence (`∃ msg, alloc.fmt.format a2 = .ok msg`)
      is supplied.
- **Parametric lifecycle lemma (`control_clique_lifecycle_and_interruption`)**: parametric over an
  arbitrary `SessionCoreWF self` (covering both compact-off and compact-on session states) and
  explicit call/value hypotheses (not a concrete `toStr` byte control); shows clique creation
  (`0 → 1 < 3`), interruption at progress 1 (resolving `n1`), two alternative transitions from
  `self1` — safety-mismatch reset (`Unsafe` against open `Partial` clique clearing `clique := none`)
  vs. partial progress (`1 → 2 < 3`) — interruption at progress 2 (resolving `n2`), and the
  completion postcondition (`2 → 3`) for any normal `.ok (r3, self3)` return (including inner
  `Err`, without constructing a returning third call, a successfully installed clique, or a full
  stream witness).

### Extraction-Boundary and Scope Notes
- `Kernel.FunsExternal` declares `axiom alloc.fmt.format : core.fmt.Arguments → Result String`
  without a totality/success axiom. Accordingly, on the two diagnostic-formatting paths
  (`parse.Input.clique_complete` and the non-root open-clique interruption branch of
  `parse.Input.record`), lookup safety, exact reduction to `alloc.fmt.format`, normal-return
  `.Err`, and zero publication are proved without format premises (given `SessionCoreWF self`),
  while concrete `.ok (.Err err, _)` existence requires an explicit format-success witness.
- `parse_input_constant_def_clique_session_wf` covers `parse.Input.constant` on
  `Constant.Definition` only when a clique is already open (`self.clique.isSome = true`);
  closed-clique creation dispatch through `parse.Input.constant` (connecting `constant_names`,
  `base_decl`, `safety ≠ Safe`, and `all.len > 1` to `clique_member`) and preservation across
  general `parse.Input.constant`, `parse.Input.declaration`, `inductive.add`, `quotient.add`,
  general `parse.Input.record`, `commit_inner` / `commit` (including write log and rewind),
  transaction rollback name-table re-establishment beyond `parse_rollback_clears_clique`,
  `parse.views` mutations, snapshot-backed inputs (`flat = some _`), and opaque read-loop helpers
  are outside this module.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint

/-! ## Section 1: Internal Low-Level Helpers -/

private theorem u32_max_eq_cb : U32.max = 2 ^ 32 - 1 := by
  simp [U32.max, U32.numBits, UScalarTy.U32_numBits_eq]

private theorem usize_max_eq_cb (w64 : System.Platform.numBits = 64) :
    Usize.max = 2 ^ 64 - 1 := by
  simp [Usize.max, Usize.numBits, w64]

private theorem vec_index_usize_ok {T : Type _} (v : alloc.vec.Vec T) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = .ok (v.val[i.val]'hi) := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]
  simp [hi]

private theorem vec_index_usize_eq_ok {T : Type _} {v : alloc.vec.Vec T} {i : Std.Usize} {x : T}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = .ok x) :
    ∃ (hi : i.val < v.val.length), x = v.val[i.val]'hi := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index
    Slice.index_usize at h
  change (match v.val[i.val]? with | none => Result.fail Error.arrayOutOfBounds | some y => Result.ok y) = Result.ok x at h
  cases hget : v.val[i.val]? with
  | none => rw [hget] at h; simp at h
  | some y =>
    rw [hget] at h
    have hy := Result.ok_injective h
    subst hy
    obtain ⟨hi, hval⟩ := List.getElem?_eq_some_iff.mp hget
    exact ⟨hi, hval.symm⟩

private theorem vec_index_mut_set_mem {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize}
    {cur : T} {back : T → alloc.vec.Vec T}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = .ok (cur, back))
    (x : T) :
    (back x).val = v.val.set i.val x := by
  simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  have heq := Result.ok_injective h
  cases heq
  simp [alloc.vec.Vec.set]

private theorem spec_eq_ok_cb {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = Result.ok x ∧ p x := by
  cases m using Result.cases with
  | ret a => exact ⟨a, rfl, (WP.spec_ok a).mp h⟩
  | vis i k => exact ((WP.spec_vis i k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

private theorem vec_clone_u32 (v : alloc.vec.Vec Std.U32) :
    alloc.vec.CloneVec.clone core.clone.CloneU32 v = .ok v := by
  unfold alloc.vec.CloneVec.clone
  obtain ⟨s', hs', heq⟩ := spec_eq_ok_cb (Slice.clone_spec (clone := core.clone.CloneU32.clone)
    (s := v.slice) (fun _ _ => rfl))
  rw [hs', ← heq]
  simp

private theorem mem_of_mem_set_cb {α : Type _} {l : List α} {i : Nat} {x y : α}
    (h : x ∈ l.set i y) : x ∈ l ∨ x = y := by
  induction l generalizing i with
  | nil => simp at h
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.set, List.mem_cons] at h
      rcases h with rfl | ht
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem _ ht)
    | succ i =>
      simp only [List.set, List.mem_cons] at h
      rcases h with rfl | ht
      · exact Or.inl List.mem_cons_self
      · rcases ih ht with h1 | rfl
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr rfl

/-! ## Section 2: Constant-Name Bounds and Mutual-Definition / Clique Transitions -/

private theorem parse_input_name_bounded (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} {bound : Nat}
    (him : SessionIndexMapValuesBounded self.names bound)
    {v : Kernel.json.Value} {n : Std.U32}
    (hname : Kernel.parse.Input.name self v = .ok (.Ok n)) :
    n.val < bound := by
  unfold Kernel.parse.Input.name at hname
  obtain ⟨r, _, hname⟩ := bind_eq_ok hname
  cases r with
  | Err _ => cases Result.ok_injective hname
  | Ok idx =>
    obtain ⟨o, ho, hname⟩ := bind_eq_ok hname
    cases o with
    | none =>
      unfold core.option.Option.ok_or_else at hname
      obtain ⟨_, _, hname⟩ := bind_eq_ok hname
      cases Result.ok_injective hname
    | some val =>
      unfold core.option.Option.ok_or_else at hname
      have heq := core.result.Result.Ok.inj (Result.ok_injective hname)
      subst heq
      exact session_index_map_get_bounded w64 him ho

private theorem parse_input_names_loop_bounded (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} {bound : Nat}
    (him : SessionIndexMapValuesBounded self.names bound) :
    ∀ iter acc res,
      (∀ n ∈ acc.val, n.val < bound) →
      Kernel.parse.Input.impl.names_loop iter self acc = .ok (.inl res) →
      ∀ n ∈ res.1.val, n.val < bound := by
  partial_induct Kernel.parse.Input.impl.names_loop
  intro _ ih iter acc res hacc hloop
  obtain ⟨⟨o, iter1⟩, _, hloop⟩ := bind_eq_ok hloop
  cases o with
  | none =>
    have heq := Sum.inl.inj (Result.ok_injective hloop)
    subst heq; exact hacc
  | some elem =>
    obtain ⟨r, hr, hloop⟩ := bind_eq_ok hloop
    cases r with
    | Err _ => cases Result.ok_injective hloop
    | Ok val =>
      have hval := parse_input_name_bounded w64 him hr
      obtain ⟨acc1, hpush, hloop⟩ := bind_eq_ok hloop
      have hpush_val := vec_push_ok_spec hpush
      refine ih iter1 acc1 res (fun n hn => ?_) hloop
      rw [hpush_val, List.mem_append, List.mem_singleton] at hn
      rcases hn with hm | rfl
      · exact hacc n hm
      · exact hval

private theorem parse_input_constant_names_loop_bounded
    {self : Kernel.parse.Input} {bound : Nat}
    (hvis : SessionMapValuesBounded self.views.local bound) :
    ∀ names i res,
      (∀ n ∈ names.val, n.val < bound) →
      Kernel.parse.Input.constant_names_loop self names i = .ok res →
      ∀ n ∈ res.val, n.val < bound := by
  partial_induct Kernel.parse.Input.constant_names_loop
  intro _ ih names i res hnames hloop
  dsimp only at hloop
  by_cases hlt : i < alloc.vec.Vec.len names
  · rw [ite_eq_left hlt] at hloop
    obtain ⟨i2, hi2, hloop⟩ := bind_eq_ok hloop
    obtain ⟨hi2_lt, hi2_eq⟩ := vec_index_usize_eq_ok hi2
    have hi2_b : i2.val < bound := by
      rw [hi2_eq]; exact hnames _ (List.getElem_mem hi2_lt)
    obtain ⟨i3, hi3, hloop⟩ := bind_eq_ok hloop
    have hi3_b := session_views_visible_constant_bounded hvis hi2_b hi3
    obtain ⟨⟨_, back⟩, hmut, hloop⟩ := bind_eq_ok hloop
    obtain ⟨i4, _, hloop⟩ := bind_eq_ok hloop
    have hset := vec_index_mut_set_mem hmut i3
    refine ih (back i3) i4 res (fun n hn => ?_) hloop
    rw [hset] at hn
    rcases mem_of_mem_set_cb hn with hm | rfl
    · exact hnames n hm
    · exact hi3_b
  · rw [ite_eq_right hlt] at hloop
    have heq := Result.ok_injective hloop; subst heq; exact hnames

/-- Every name handle returned by `Kernel.parse.Input.constant_names` is strictly below `bound`
whenever `self.names` and `self.views.local` are bounded by `bound`. -/
theorem parse_input_constant_names_bounded (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} {bound : Nat}
    (him : SessionIndexMapValuesBounded self.names bound)
    (hvis : SessionMapValuesBounded self.views.local bound)
    {v : Kernel.json.Value} {all : alloc.vec.Vec Std.U32}
    (hcn : Kernel.parse.Input.constant_names self v = .ok (.Ok all)) :
    ∀ n ∈ all.val, n.val < bound := by
  unfold Kernel.parse.Input.constant_names at hcn
  obtain ⟨r, hr, hcn⟩ := bind_eq_ok hcn
  cases r with
  | Err _ => cases Result.ok_injective hcn
  | Ok rawNames =>
    obtain ⟨res, hloop, hcn⟩ := bind_eq_ok hcn
    have heq := core.result.Result.Ok.inj (Result.ok_injective hcn)
    subst heq
    unfold Kernel.parse.Input.impl.names at hr
    obtain ⟨re, _, hr⟩ := bind_eq_ok hr
    cases re with
    | Err _ => cases Result.ok_injective hr
    | Ok elems =>
      obtain ⟨s, hs, hr⟩ := bind_eq_ok hr
      cases s with
      | inr _ =>
        have hr' := Result.ok_injective hr
        subst hr'
        -- unreachable: `names_loop` only returns `.inr (.Err _)`
        have hne : ∀ iter acc errRes,
            Kernel.parse.Input.impl.names_loop iter self acc = .ok (.inr errRes) →
            ∀ v', errRes ≠ .Ok v' := by
          partial_induct Kernel.parse.Input.impl.names_loop
          intro _ ih iter acc errRes hnl v'
          obtain ⟨⟨o, iter1⟩, _, hnl⟩ := bind_eq_ok hnl
          cases o with
          | none => cases Result.ok_injective hnl
          | some elem =>
            obtain ⟨r1, _, hnl⟩ := bind_eq_ok hnl
            cases r1 with
            | Err _ =>
              have := Sum.inr.inj (Result.ok_injective hnl); subst this; intro h; cases h
            | Ok _ =>
              obtain ⟨acc1, _, hnl⟩ := bind_eq_ok hnl
              exact ih iter1 acc1 errRes hnl v'
        exact absurd rfl (hne elems _ _ hs rawNames)
      | inl p =>
        have hp := core.result.Result.Ok.inj (Result.ok_injective hr)
        subst hp
        have hraw := parse_input_names_loop_bounded w64 him elems _ p
          (fun _ hm => by simp [alloc.vec.Vec.new] at hm) hs
        exact parse_input_constant_names_loop_bounded hvis _ 0#usize res hraw hloop

/-- Internal field-preservation predicate for `mutual_definition_block` and its helpers.
Preserves all `SessionCoreWF` fields, full `views`, `levels`, and `exprs` identically, and
preserves `env.written = none`. -/
private def PreservesCliqueFields (self self' : Kernel.parse.Input) : Prop :=
  self'.clique = self.clique ∧
  self'.env.names = self.env.names ∧
  self'.env.name_keys = self.env.name_keys ∧
  self'.env.name_intern = self.env.name_intern ∧
  self'.env.compact_name_intern = self.env.compact_name_intern ∧
  self'.names = self.names ∧
  self'.views = self.views ∧
  (self.env.written = none → self'.env.written = none) ∧
  self'.levels = self.levels ∧
  self'.exprs = self.exprs

private theorem preservesCliqueFields_refl (self : Kernel.parse.Input) :
    PreservesCliqueFields self self :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, rfl, rfl⟩

private theorem preservesCliqueFields_trans {a b c : Kernel.parse.Input}
    (h1 : PreservesCliqueFields a b) (h2 : PreservesCliqueFields b c) :
    PreservesCliqueFields a c := by
  obtain ⟨c1, n1, k1, i1, ci1, ns1, v1, w1, l1, e1⟩ := h1
  obtain ⟨c2, n2, k2, i2, ci2, ns2, v2, w2, l2, e2⟩ := h2
  exact ⟨c2.trans c1, n2.trans n1, k2.trans k1, i2.trans i1, ci2.trans ci1,
    ns2.trans ns1, v2.trans v1, fun hw => w2 (w1 hw), l2.trans l1, e2.trans e1⟩

private theorem sessionCoreWF_of_preserves {self self' : Kernel.parse.Input}
    (hwf : SessionCoreWF self) (hp : PreservesCliqueFields self self') :
    SessionCoreWF self' ∧ (self.env.written = none → self'.env.written = none) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hwf
  obtain ⟨hcl, hna, hnk, hni, hcni, hns, hviews, hwr, _, _⟩ := hp
  have hlen : sessionArenaLen self'.env.names = sessionArenaLen self.env.names := by
    unfold sessionArenaLen; rw [hna]
  have hlenk : sessionArenaLen self'.env.name_keys = sessionArenaLen self.env.name_keys := by
    unfold sessionArenaLen; rw [hnk]
  refine ⟨⟨hna ▸ h1, hnk ▸ h2, by rw [hlenk, hlen, h3], hlen.symm ▸ h4, ?_, ?_, ?_, ?_, ?_⟩, hwr⟩
  · unfold SessionCliqueBoundsInv at h5 ⊢
    rw [hcl]
    cases hsc : self.clique with
    | none => trivial
    | some c =>
      rw [hsc] at h5
      exact ⟨h5.1, fun n hn => hlen.symm ▸ h5.2 n hn⟩
  · rw [hlen, hns]; exact h6
  · rw [hlen, hviews]; exact h7
  · rw [hlen, hni]; exact h8
  · rw [hlen, hcni]; exact h9

private theorem string_literal_support_preserves {self self' : Kernel.parse.Input}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.string_literal_support self = .ok (r, self')) :
    PreservesCliqueFields self self' := by
  unfold Kernel.parse.Input.string_literal_support at h
  cases hsp : self.string_package with
  | true =>
    rw [hsp, ite_eq_left rfl] at h
    have := Result.ok_injective h; cases this; exact preservesCliqueFields_refl _
  | false =>
    rw [hsp, ite_eq_right Bool.false_ne_true] at h
    dsimp only [lift] at h; rw [Std.bind_ok] at h
    obtain ⟨r1, _, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => have := Result.ok_injective h; cases this; exact preservesCliqueFields_refl _
    | Ok _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨b, _, h⟩ := bind_eq_ok h
      cases b with
      | true => have := Result.ok_injective h; cases this; exact preservesCliqueFields_refl _
      | false =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        have := Result.ok_injective h; cases this; exact preservesCliqueFields_refl _

private theorem check_uninterpreted_expr_loop0_loop0_eq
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

private theorem check_uninterpreted_expr_loop0_preserves
    {params : Slice Std.U32} {scope : Slice (Std.U32 × Std.Usize)}
    {root : Std.U32} {rej : Bool} {m : Kernel.scope_backend.Meta} :
    ∀ ret self seen res,
      Kernel.parse.Input.check_uninterpreted_expr_loop0 params scope ret self root rej m seen =
        .ok res →
      PreservesCliqueFields self (match res with | .inl s => s | .inr (_, s) => s) := by
  partial_induct Kernel.parse.Input.check_uninterpreted_expr_loop0
  intro _ ih ret self seen res hloop
  dsimp only at hloop
  obtain ⟨⟨o, ret1⟩, _, hloop⟩ := bind_eq_ok hloop
  cases o with
  | none =>
    have := Result.ok_injective hloop; subst this; exact preservesCliqueFields_refl _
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
          | .inr (.inl (self1, _, _)) => PreservesCliqueFields self self1
          | .inr (.inr (_, self1)) => PreservesCliqueFields self self1 := by
        cases nv with
        | Bound _ => have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
        | Free _ => have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
        | «Sort» _ =>
          obtain ⟨b1, _, hs1⟩ := bind_eq_ok hs1
          cases b1 with
          | true =>
            have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
          | false =>
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
        | Const nm empty =>
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨o1, _, hs1⟩ := bind_eq_ok hs1
          by_cases hb1 : core.option.Option.is_none o1 = true
          · rw [ite_eq_left hb1] at hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
          · rw [ite_eq_right hb1] at hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨⟨_, _⟩, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨s2, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
            cases s3 with
            | inl p =>
              rcases p with ⟨r0, t0⟩
              have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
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
                    have heq6 := check_uninterpreted_expr_loop0_loop0_eq _ _ hs6
                    cases s6 with
                    | inr _ => cases Result.ok_injective hs4
                    | inl i3 =>
                      have h := Sum.inr.inj (Result.ok_injective hs4); cases h
                      dsimp only at heq6; subst heq6
                      exact preservesCliqueFields_refl _
        | App _ _ => have := Result.ok_injective hs1; subst this; trivial
        | Lam _ _ => have := Result.ok_injective hs1; subst this; trivial
        | Pi _ _ => have := Result.ok_injective hs1; subst this; trivial
        | Let _ _ _ =>
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
        | Proj _ _ _ =>
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨o1, _, hs1⟩ := bind_eq_ok hs1
          by_cases hb1 : core.option.Option.is_none o1 = true
          · rw [ite_eq_left hb1] at hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
          · rw [ite_eq_right hb1] at hs1
            obtain ⟨r, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
            cases s2 with
            | inl _ =>
              have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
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
                  exact preservesCliqueFields_refl _
        | Nat =>
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨r, _, hs1⟩ := bind_eq_ok hs1
          cases r with
          | Ok _ => have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
          | Err _ => have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
        | Str =>
          obtain ⟨⟨r1, self1⟩, hsup, hs1⟩ := bind_eq_ok hs1
          have hpr := string_literal_support_preserves hsup
          cases r1 with
          | Ok _ => have := Result.ok_injective hs1; subst this; exact hpr
          | Err _ => have := Result.ok_injective hs1; subst this; exact hpr
      obtain ⟨s2, hs2, hloop⟩ := bind_eq_ok hloop
      obtain ⟨s3, hs3, hloop⟩ := bind_eq_ok hloop
      have hs2_pres :
          match s2 with
          | .inl (self1, _, _) => PreservesCliqueFields self self1
          | .inr (_, self1) => PreservesCliqueFields self self1 := by
        cases s1 with
        | inl _ =>
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          have := Result.ok_injective hs2; subst this; exact preservesCliqueFields_refl _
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
          exact preservesCliqueFields_trans hs2_pres (ih todo2' self1' seen2' res hloop)

private theorem check_uninterpreted_expr_preserves
    {self self' : Kernel.parse.Input} {root : Std.U32} {params : Slice Std.U32}
    {scope : Slice (Std.U32 × Std.Usize)} {rej : Bool}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.check_uninterpreted_expr self root params scope rej = .ok (r, self')) :
    PreservesCliqueFields self self' := by
  unfold Kernel.parse.Input.check_uninterpreted_expr at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨m, _, h⟩ := bind_eq_ok h
  by_cases hf : m.free ≠ 0#u32
  · rw [ite_eq_left (by simp [hf])] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have := Result.ok_injective h; cases this; exact preservesCliqueFields_refl _
  · rw [ite_eq_right (by simp [hf])] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hp := check_uninterpreted_expr_loop0_preserves _ self _ s1 hs1
    cases s1 with
    | inl s => have := Result.ok_injective h; cases this; exact hp
    | inr p => have := Result.ok_injective h; cases this; exact hp

private theorem refresh_context_preserves {self self' : Kernel.parse.Input} {force : Bool}
    (h : Kernel.parse.views.Input.refresh_context self force = .ok self') :
    PreservesCliqueFields self self' := by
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
    have := Result.ok_injective h; subst this; exact preservesCliqueFields_refl _
  | false =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    cases b with
    | true => have := Result.ok_injective h; subst this; exact preservesCliqueFields_refl _
    | false =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      have := Result.ok_injective h; subst this; exact preservesCliqueFields_refl _

private theorem env_put_preserves {e1 e2 : Kernel.env.Environment}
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

private theorem env_insert_arc_preserves {env env' : Kernel.env.Environment}
    {d : alloc.sync.Arc Kernel.env.Decl}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.env.Environment.insert_arc env d = .ok (r, env')) :
    env'.names = env.names ∧
    env'.name_keys = env.name_keys ∧
    env'.name_intern = env.name_intern ∧
    env'.compact_name_intern = env.compact_name_intern ∧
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
        have hp := env_put_preserves hput
        have := Result.ok_injective h; cases this
        exact ⟨hp.1.trans he1_eq.1, hp.2.1.trans he1_eq.2.1, hp.2.2.1.trans he1_eq.2.2.1,
          hp.2.2.2.1.trans he1_eq.2.2.2.1, fun hw => hp.2.2.2.2 (he1_eq.2.2.2.2.trans hw)⟩

private theorem insert_decl_preserves {self self' : Kernel.parse.Input} {d : Kernel.env.Decl}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.insert_decl self d = .ok (r, self')) :
    PreservesCliqueFields self self' := by
  unfold Kernel.parse.Input.insert_decl Kernel.parse.Input.insert_decl_arc at h
  dsimp only [lift] at h; rw [Std.bind_ok, Std.bind_ok] at h
  obtain ⟨⟨r1, e⟩, hins, h⟩ := bind_eq_ok h
  have he := env_insert_arc_preserves hins
  have hmid : PreservesCliqueFields self { self with env := e } :=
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
      exact preservesCliqueFields_trans hmid (refresh_context_preserves href)

private theorem mutual_definitions_loop0_loop0_preserves
    {names : alloc.vec.Vec Std.U32} {scope : alloc.vec.Vec (Std.U32 × Std.Usize)} :
    ∀ iter self res,
      Kernel.parse.Input.mutual_definitions_loop0_loop0 iter self names scope = .ok res →
      PreservesCliqueFields self (match res with | .inl s => s | .inr (_, s) => s) := by
  partial_induct Kernel.parse.Input.mutual_definitions_loop0_loop0
  intro _ ih iter self res hloop
  dsimp only at hloop
  obtain ⟨⟨o, iter1⟩, _, hloop⟩ := bind_eq_ok hloop
  cases o with
  | none => have := Result.ok_injective hloop; subst this; exact preservesCliqueFields_refl _
  | some p =>
    obtain ⟨⟨r, self1⟩, hins, hloop⟩ := bind_eq_ok hloop
    have hp1 := insert_decl_preserves hins
    cases r with
    | Err _ => have := Result.ok_injective hloop; subst this; exact hp1
    | Ok _ =>
      obtain ⟨cnt1, _, hloop⟩ := bind_eq_ok hloop
      have hp2 := ih iter1 { self1 with count := cnt1 } res hloop
      exact preservesCliqueFields_trans hp1 hp2

private theorem mutual_definitions_loop0_preserves :
    ∀ self decls names scope iter res,
      Kernel.parse.Input.mutual_definitions_loop0 self decls names scope iter = .ok res →
      PreservesCliqueFields self (match res with | .inl (_, s) => s | .inr s => s) := by
  partial_induct Kernel.parse.Input.mutual_definitions_loop0
  intro _ ih self decls names scope iter res hloop
  dsimp only at hloop
  obtain ⟨⟨o, iter1⟩, _, hloop⟩ := bind_eq_ok hloop
  obtain ⟨s, hs, hloop⟩ := bind_eq_ok hloop
  cases o with
  | none =>
    obtain ⟨iter2, _, hs⟩ := bind_eq_ok hs
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    have hp1 := mutual_definitions_loop0_loop0_preserves iter2 self s1 hs1
    cases s1 with
    | inl s' =>
      have := Result.ok_injective hs; subst this
      have := Result.ok_injective hloop; subst this; exact hp1
    | inr p =>
      have := Result.ok_injective hs; subst this
      have := Result.ok_injective hloop; subst this; exact hp1
  | some p =>
    rcases p with ⟨d, value⟩
    obtain ⟨r, _, hs⟩ := bind_eq_ok hs
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    have hs1_pres :
        match s1 with
        | .inl (_, self1) => PreservesCliqueFields self self1
        | .inr (self1, _, _, _, _) => PreservesCliqueFields self self1 := by
      cases r with
      | Err _ => have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
      | Ok _ =>
        obtain ⟨bt, _, hs1⟩ := bind_eq_ok hs1
        cases bt with
        | true =>
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
        | false =>
          obtain ⟨r1, _, hs1⟩ := bind_eq_ok hs1
          cases r1 with
          | Err _ => have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
          | Ok _ =>
            obtain ⟨r2, _, hs1⟩ := bind_eq_ok hs1
            cases r2 with
            | Err _ => have := Result.ok_injective hs1; subst this; exact preservesCliqueFields_refl _
            | Ok _ =>
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨⟨r3, self1⟩, hc1, hs1⟩ := bind_eq_ok hs1
              have hp1 := check_uninterpreted_expr_preserves hc1
              obtain ⟨r4, _, hs1⟩ := bind_eq_ok hs1
              cases r4 with
              | Err _ => have := Result.ok_injective hs1; subst this; exact hp1
              | Ok _ =>
                obtain ⟨⟨r5, self2⟩, hc2, hs1⟩ := bind_eq_ok hs1
                have hp2 := preservesCliqueFields_trans hp1 (check_uninterpreted_expr_preserves hc2)
                obtain ⟨r6, _, hs1⟩ := bind_eq_ok hs1
                cases r6 with
                | Err _ => have := Result.ok_injective hs1; subst this; exact hp2
                | Ok _ =>
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨⟨r7, t'⟩, _, hs1⟩ := bind_eq_ok hs1
                  cases r7 with
                  | Err _ => have := Result.ok_injective hs1; subst this; exact hp2
                  | Ok _ => have := Result.ok_injective hs1; subst this; exact hp2
    cases s1 with
    | inl p1 =>
      have := Result.ok_injective hs; subst this
      have := Result.ok_injective hloop; subst this; exact hs1_pres
    | inr t1 =>
      have := Result.ok_injective hs; subst this
      rcases t1 with ⟨self', decls', names', scope', iter'⟩
      exact preservesCliqueFields_trans hs1_pres
        (ih self' decls' names' scope' iter' res hloop)

private theorem mutual_definitions_preserves
    {self self' : Kernel.parse.Input}
    {decls : alloc.vec.Vec (Kernel.env.Decl × Std.U32)}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.mutual_definitions self decls = .ok (r, self')) :
    PreservesCliqueFields self self' := by
  unfold Kernel.parse.Input.mutual_definitions at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨bdup, _, h⟩ := bind_eq_ok h
  cases bdup with
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have := Result.ok_injective h; cases this; exact preservesCliqueFields_refl _
  | false =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
    have hp := mutual_definitions_loop0_preserves self decls _ _ _ s3 hs3
    cases s3 with
    | inl p1 => have := Result.ok_injective h; cases this; exact hp
    | inr s' => have := Result.ok_injective h; cases this; exact hp

/-- Exact frame preservation across `Kernel.parse.Input.mutual_definitions` on every normal
return (both inner `Ok` and inner `Err`): `clique`, `env.names`, `env.name_keys`,
`env.name_intern`, `env.compact_name_intern`, `names`, and `views` are unchanged, and
`env.written = none` is preserved. -/
theorem parse_input_mutual_definitions_frame_eq
    {self self' : Kernel.parse.Input}
    {decls : alloc.vec.Vec (Kernel.env.Decl × Std.U32)}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.mutual_definitions self decls = .ok (r, self')) :
    self'.clique = self.clique ∧
    self'.env.names = self.env.names ∧
    self'.env.name_keys = self.env.name_keys ∧
    self'.env.name_intern = self.env.name_intern ∧
    self'.env.compact_name_intern = self.env.compact_name_intern ∧
    self'.names = self.names ∧
    self'.views = self.views ∧
    (self.env.written = none → self'.env.written = none) := by
  obtain ⟨hcl, hna, hnk, hni, hcni, hns, hviews, hwr, _, _⟩ := mutual_definitions_preserves h
  exact ⟨hcl, hna, hnk, hni, hcni, hns, hviews, hwr⟩

/-- Unconditional index-map equality across `Kernel.parse.Input.mutual_definitions` on every
normal return (`Ok` and all inner `Err` exits), definitionally equal to
`SessionIndexRollback.IndexMapsEq self self'`. -/
theorem parse_input_mutual_definitions_index_maps_eq
    {self self' : Kernel.parse.Input}
    {decls : alloc.vec.Vec (Kernel.env.Decl × Std.U32)}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.mutual_definitions self decls = .ok (r, self')) :
    self.names = self'.names ∧ self.levels = self'.levels ∧ self.exprs = self'.exprs := by
  obtain ⟨_, _, _, _, _, hns, _, _, hlv, hex⟩ := mutual_definitions_preserves h
  exact ⟨hns.symm, hlv.symm, hex.symm⟩

private theorem mutual_definition_block_loop_preserves :
    ∀ iter self safety u p decls res,
      Kernel.declaration.Input.mutual_definition_block_loop iter self safety u p decls = .ok res →
      PreservesCliqueFields self (match res with | .inl (_, s) => s | .inr _ => self) := by
  partial_induct Kernel.declaration.Input.mutual_definition_block_loop
  intro _ ih iter self safety u p decls res hloop
  dsimp only at hloop
  obtain ⟨⟨o, iter1⟩, _, hloop⟩ := bind_eq_ok hloop
  cases o with
  | none =>
    obtain ⟨⟨r, self1⟩, hmd, hloop⟩ := bind_eq_ok hloop
    have := Result.ok_injective hloop; subst this
    exact mutual_definitions_preserves hmd
  | some d =>
    obtain ⟨r, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨s, hs, hloop⟩ := bind_eq_ok hloop
    cases s with
    | inl _ =>
      have := Result.ok_injective hloop; subst this; exact preservesCliqueFields_refl _
    | inr t =>
      rcases t with ⟨self', safety', u', p', decls', iter'⟩
      have hself_eq : self' = self := by
        cases r with
        | Err _ => cases Result.ok_injective hs
        | Ok _ =>
          obtain ⟨r1, _, hs⟩ := bind_eq_ok hs
          cases r1 with
          | Err _ => cases Result.ok_injective hs
          | Ok _ =>
            obtain ⟨_, _, hs⟩ := bind_eq_ok hs
            have := Sum.inr.inj (Result.ok_injective hs); cases this; rfl
      subst self'
      exact ih iter' self safety' u' p' decls' res hloop

private theorem mutual_definition_block_preserves_fields
    {self self' : Kernel.parse.Input}
    {defs : alloc.vec.Vec Kernel.declaration.MutualDefinition}
    {safety : Kernel.declaration.Safety}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.declaration.Input.mutual_definition_block self defs safety = .ok (r, self')) :
    PreservesCliqueFields self self' := by
  unfold Kernel.declaration.Input.mutual_definition_block at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have := Result.ok_injective h; cases this; exact preservesCliqueFields_refl _
  | false =>
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inr p =>
      have := Result.ok_injective h; subst this
      cases safety with
      | Safe =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        have := Sum.inr.inj (Result.ok_injective hs); cases this; exact preservesCliqueFields_refl _
      | Unsafe => cases Result.ok_injective hs
      | Partial => cases Result.ok_injective hs
    | inl t =>
      obtain ⟨iter, _, h⟩ := bind_eq_ok h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      have hp := mutual_definition_block_loop_preserves iter self t.1 t.2.1 t.2.2 _ s1 hs1
      cases s1 with
      | inl p => have := Result.ok_injective h; cases this; exact hp
      | inr _ => have := Result.ok_injective h; cases this; exact preservesCliqueFields_refl _

/-- Exact frame preservation across `Kernel.declaration.Input.mutual_definition_block` on every
normal return (both inner `Ok` and inner `Err`): `clique`, `env.names`, `env.name_keys`,
`env.name_intern`, `env.compact_name_intern`, `names`, and `views` are unchanged, and
`env.written = none` is preserved. -/
theorem mutual_definition_block_frame_eq
    {self self' : Kernel.parse.Input}
    {defs : alloc.vec.Vec Kernel.declaration.MutualDefinition}
    {safety : Kernel.declaration.Safety}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.declaration.Input.mutual_definition_block self defs safety = .ok (r, self')) :
    self'.clique = self.clique ∧
    self'.env.names = self.env.names ∧
    self'.env.name_keys = self.env.name_keys ∧
    self'.env.name_intern = self.env.name_intern ∧
    self'.env.compact_name_intern = self.env.compact_name_intern ∧
    self'.names = self.names ∧
    self'.views = self.views ∧
    (self.env.written = none → self'.env.written = none) := by
  obtain ⟨hcl, hna, hnk, hni, hcni, hns, hviews, hwr, _, _⟩ :=
    mutual_definition_block_preserves_fields h
  exact ⟨hcl, hna, hnk, hni, hcni, hns, hviews, hwr⟩

/-- Unconditional index-map equality across `Kernel.declaration.Input.mutual_definition_block` on
every normal return (`Ok` and all inner `Err` exits), definitionally equal to
`SessionIndexRollback.IndexMapsEq self self'`. -/
theorem declaration_input_mutual_definition_block_index_maps_eq
    {self self' : Kernel.parse.Input}
    {defs : alloc.vec.Vec Kernel.declaration.MutualDefinition}
    {safety : Kernel.declaration.Safety}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.declaration.Input.mutual_definition_block self defs safety = .ok (r, self')) :
    self.names = self'.names ∧ self.levels = self'.levels ∧ self.exprs = self'.exprs := by
  obtain ⟨_, _, _, _, _, hns, _, _, hlv, hex⟩ := mutual_definition_block_preserves_fields h
  exact ⟨hns.symm, hlv.symm, hex.symm⟩

/-- `declaration.Input.mutual_definition_block` preserves `self.clique = none` unconditionally
(for any `env.written` and any compact-interning state). -/
theorem mutual_definition_block_preserves_no_clique
    {self self' : Kernel.parse.Input}
    {defs : alloc.vec.Vec Kernel.declaration.MutualDefinition}
    {safety : Kernel.declaration.Safety}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hcl : self.clique = none)
    (h : Kernel.declaration.Input.mutual_definition_block self defs safety = .ok (r, self')) :
    self'.clique = none :=
  (mutual_definition_block_preserves_fields h).1.trans hcl

/-- Normal-return preservation of `SessionCoreWF` (and `self.env.written = none →
self'.env.written = none`) across `Kernel.parse.Input.clique_member` — covering initial clique
creation from a bounded `all` list of length `> 1`, partial progress, error reset, and completion
through `declaration.Input.mutual_definition_block`. -/
theorem parse_input_clique_member_session_wf
    {self self' : Kernel.parse.Input} {d : Kernel.env.Decl}
    {all : alloc.vec.Vec Std.U32} {safety : Kernel.declaration.Safety}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hpre : self.clique = none →
      1 < all.val.length ∧ ∀ n ∈ all.val, n.val < sessionArenaLen self.env.names)
    (hcm : Kernel.parse.Input.clique_member self d all safety = .ok (r, self')) :
    SessionCoreWF self' ∧ (self.env.written = none → self'.env.written = none) := by
  obtain ⟨hnames, hkeys, heqLen, hpos, hcl, him, hvis, hni, hcni⟩ := hwf
  unfold Kernel.parse.Input.clique_member at hcm
  dsimp only [core.option.Option.take] at hcm
  obtain ⟨clique, hcl_init, hcm⟩ := bind_eq_ok hcm
  -- Both branches (`self.clique = none` or `some c`) produce `clique` with
  -- `clique.defs.len < clique.all.len` and all `n ∈ clique.all` bounded by `sessionArenaLen self.env.names`.
  have hcl_wf : clique.defs.val.length < clique.all.val.length ∧
      ∀ n ∈ clique.all.val, n.val < sessionArenaLen self.env.names := by
    cases hsc : self.clique with
    | none =>
      rw [hsc] at hcl_init
      unfold core.option.Option.unwrap_or_else
        Kernel.parse.Input.clique_member.closure.Insts.CoreOpsFunctionFnOnceTupleClique
        Kernel.parse.Input.clique_member.closure.Insts.CoreOpsFunctionFnOnceTupleClique.call_once at hcl_init
      obtain ⟨v2, hv2, hcl_init⟩ := bind_eq_ok hcl_init
      rw [vec_clone_u32] at hv2
      have hv2' := Result.ok_injective hv2; subst hv2'
      have hcl' := Result.ok_injective hcl_init; subst hcl'
      obtain ⟨hlt1, hall⟩ := hpre hsc
      exact ⟨by simp [alloc.vec.Vec.with_capacity]; omega, hall⟩
    | some c =>
      unfold SessionCliqueBoundsInv at hcl
      rw [hsc] at hcl_init hcl
      unfold core.option.Option.unwrap_or_else at hcl_init
      have hcl' := Result.ok_injective hcl_init; subst hcl'
      exact hcl
  obtain ⟨next, _, hcm⟩ := bind_eq_ok hcm
  obtain ⟨bne, _, hcm⟩ := bind_eq_ok hcm
  have hwf_none : SessionCoreWF { self with clique := none } :=
    ⟨hnames, hkeys, heqLen, hpos, trivial, him, hvis, hni, hcni⟩
  cases bne with
  | true =>
    obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
    obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
    obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
    obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
    obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
    obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
    obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
    obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
    have := Result.ok_injective hcm; cases this; exact ⟨hwf_none, id⟩
  | false =>
    by_cases hdne : (d.name != next) = true
    · rw [ite_eq_left hdne] at hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
      have := Result.ok_injective hcm; cases this; exact ⟨hwf_none, id⟩
    · rw [ite_eq_right hdne] at hcm
      obtain ⟨s, hs, hcm⟩ := bind_eq_ok hcm
      have ho2_none : ∀ o2 same,
          (match s with | .inl o3 => Result.ok (o3, false) | .inr p => Result.ok p) =
            .ok (o2, same) →
          o2 = none := by
        intro o2 same hm
        cases safety with
        | Safe =>
          dsimp only at hs
          have := Result.ok_injective hs; subst this
          have := Result.ok_injective hm; cases this; rfl
        | Unsafe =>
          cases hcs : clique.safety <;>
            (rw [hcs] at hs; dsimp only at hs; have := Result.ok_injective hs; subst this; have := Result.ok_injective hm; cases this; rfl)
        | Partial =>
          cases hcs : clique.safety <;>
            (rw [hcs] at hs; dsimp only at hs; have := Result.ok_injective hs; subst this; have := Result.ok_injective hm; cases this; rfl)
      obtain ⟨⟨o2, same⟩, hm, hcm⟩ := bind_eq_ok hcm
      have ho2 := ho2_none o2 same hm
      subst ho2
      cases same with
      | false =>
        obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
        have := Result.ok_injective hcm; cases this; exact ⟨hwf_none, id⟩
      | true =>
        cases hdk : d.kind with
        | Definition value hints =>
          rw [hdk] at hcm
          obtain ⟨v, hv, hcm⟩ := bind_eq_ok hcm
          by_cases hlt : alloc.vec.Vec.len v < alloc.vec.Vec.len clique.all
          · rw [ite_eq_left hlt] at hcm
            have := Result.ok_injective hcm; cases this
            exact ⟨⟨hnames, hkeys, heqLen, hpos, ⟨hlt, hcl_wf.2⟩, him, hvis, hni, hcni⟩, id⟩
          · rw [ite_eq_right hlt] at hcm
            have hp := mutual_definition_block_preserves_fields
              (self := { self with clique := none }) hcm
            exact sessionCoreWF_of_preserves (self := { self with clique := none }) hwf_none hp
        | _ => rw [hdk] at hcm; simp at hcm

/-- `Kernel.parse.transaction.Input.rollback` always clears `self.clique := none` on `.Ok ()`
and leaves `self` unchanged on `.Err _`. -/
theorem parse_rollback_clears_clique
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.transaction.Input.rollback self cp = .ok (r, self')) :
    (r = .Ok () → self'.clique = none) ∧
    (∀ err, r = .Err err → self' = self) := by
  unfold Kernel.parse.transaction.Input.rollback at h
  obtain ⟨r0, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err e =>
    have := Result.ok_injective h; cases this
    exact ⟨fun hok => (by cases hok), fun _ _ => rfl⟩
  | Ok _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have := Result.ok_injective h; cases this
    exact ⟨fun _ => rfl, fun _ herr => by cases herr⟩

/-! ## Section 3: Open-Clique Constant Dispatch and `clique_complete` Specification -/

/-- Any `Kernel.parse.Input.constant` call on `Constant.Definition` starting from a
`SessionCoreWF` state with an already-open clique (`self.clique.isSome = true`) preserves
`SessionCoreWF` and `self.env.written = none → self'.env.written = none` (either unchanged on
pre-clique error, or via `parse_input_clique_member_session_wf`).
Covers only the open-clique branch of `constant`; closed-clique creation dispatch from
`self.clique = none` is outside this module. -/
theorem parse_input_constant_def_clique_session_wf
    {self self' : Kernel.parse.Input} {v : Kernel.json.Value}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hcl : self.clique.isSome = true)
    (hconst : Kernel.parse.Input.constant self v .Definition = .ok (r, self')) :
    SessionCoreWF self' ∧ (self.env.written = none → self'.env.written = none) := by
  cases hsc : self.clique with
  | none => simp [hsc] at hcl
  | some c =>
    unfold Kernel.parse.Input.constant at hconst
    obtain ⟨s, hs, hconst⟩ := bind_eq_ok hconst
    cases s with
    | inr p =>
      have := Result.ok_injective hconst; subst this
      dsimp only [lift] at hs; rw [Std.bind_ok] at hs
      obtain ⟨r0, _, hs⟩ := bind_eq_ok hs
      cases r0 with
      | Ok _ => cases Result.ok_injective hs
      | Err _ => have := Sum.inr.inj (Result.ok_injective hs); cases this; exact ⟨hwf, id⟩
    | inl c1 =>
      have hc1 : c1 = .Definition := by
        dsimp only [lift] at hs; rw [Std.bind_ok] at hs
        obtain ⟨r0, _, hs⟩ := bind_eq_ok hs
        cases r0 with
        | Ok _ => exact (Sum.inl.inj (Result.ok_injective hs)).symm
        | Err _ => cases Result.ok_injective hs
      subst hc1
      obtain ⟨s1, hs1, hconst⟩ := bind_eq_ok hconst
      cases s1 with
      | inr p =>
        have := Result.ok_injective hconst; subst this
        -- Every `.inr` from `s1` returns `(Err _, self)`.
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
                        obtain ⟨r5, _, hs2⟩ := bind_eq_ok hs2
                        obtain ⟨r6, _, hs2⟩ := bind_eq_ok hs2
                        cases r6 with
                        | Ok _ => cases Result.ok_injective hs2
                        | Err _ =>
                          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                          have := Sum.inr.inj (Result.ok_injective hs2); cases this; exact ⟨hwf, id⟩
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
                  obtain ⟨b1, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨s2, _, hs1⟩ := bind_eq_ok hs1
                  cases s2 with
                  | inr _ => cases Result.ok_injective hs1
                  | inl _ => exact (Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs1))).1.symm
        subst hc2
        obtain ⟨b0, hb0, hconst⟩ := bind_eq_ok hconst
        have hb0' : b0 = false := (Result.ok_injective hb0).symm
        subst hb0'
        obtain ⟨s2, hs2, hconst⟩ := bind_eq_ok hconst
        have hs2' : s2 = .inl () := (Result.ok_injective hs2).symm
        subst hs2'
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
          have := Result.ok_injective hconst; subst this
          obtain ⟨r0, _, hs3⟩ := bind_eq_ok hs3
          cases r0 with
          | Err _ => have := Sum.inr.inj (Result.ok_injective hs3); cases this; exact ⟨hwf, id⟩
          | Ok _ =>
            obtain ⟨r1, _, hs3⟩ := bind_eq_ok hs3
            cases r1 with
            | Ok _ => cases Result.ok_injective hs3
            | Err _ => have := Sum.inr.inj (Result.ok_injective hs3); cases this; exact ⟨hwf, id⟩
        | inl all =>
          obtain ⟨rdecl, _, hconst⟩ := bind_eq_ok hconst
          cases rdecl with
          | Err _ => have := Result.ok_injective hconst; cases this; exact ⟨hwf, id⟩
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
            | inl _ =>
              -- Unreachable because `self.clique = some c` always branches to `clique_member` -> `.inr`.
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
                  | inl _ =>
                    rw [hsc] at hs4
                    dsimp only [core.option.Option.is_some] at hs4
                    simp only [Option.isSome_some, ↓reduceIte] at hs4
                    obtain ⟨⟨_, _⟩, _, hs4⟩ := bind_eq_ok hs4
                    cases Result.ok_injective hs4
            | inr p =>
              have := Result.ok_injective hconst; subst this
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
                    rw [hsc] at hs4
                    dsimp only [core.option.Option.is_some] at hs4
                    simp only [Option.isSome_some, ↓reduceIte] at hs4
                    obtain ⟨⟨r3, self1⟩, hcm, hs4⟩ := bind_eq_ok hs4
                    have := Sum.inr.inj (Result.ok_injective hs4); cases this
                    exact parse_input_clique_member_session_wf hwf
                      (fun hnone => by rw [hsc] at hnone; cases hnone) hcm

/-- Exact `core.fmt.Arguments` constructed by `Kernel.parse.Input.clique_complete` for a
resolved missing-member display string `disp`. -/
noncomputable def incompleteCliqueFmtArgs (disp : alloc.sync.Arc Str) :
    Result core.fmt.Arguments := do
  let a1 ←
    core.fmt.rt.Argument.new_display
      (Kernel.alloc.sync.Arc.Insts.CoreFmtDisplay alloc.alloc.Global
        Kernel.Str.Insts.CoreFmtDisplay) disp
  core.fmt.Arguments.new
    (Array.make 50#usize [
      45#u8, 105#u8, 110#u8, 99#u8, 111#u8, 109#u8, 112#u8, 108#u8, 101#u8,
      116#u8, 101#u8, 32#u8, 109#u8, 117#u8, 116#u8, 117#u8, 97#u8, 108#u8,
      32#u8, 100#u8, 101#u8, 102#u8, 105#u8, 110#u8, 105#u8, 116#u8, 105#u8,
      111#u8, 110#u8, 32#u8, 98#u8, 108#u8, 111#u8, 99#u8, 107#u8, 58#u8,
      32#u8, 109#u8, 105#u8, 115#u8, 115#u8, 105#u8, 110#u8, 103#u8, 32#u8,
      39#u8, 192#u8, 1#u8, 39#u8, 0#u8
    ]) (Array.make 1#usize [ a1 ])

/-- Exact `core.fmt.Arguments` constructed by `Kernel.parse.Input.record` in its open-clique
interruption branch for a resolved next-member display string `disp`. -/
noncomputable def interruptedCliqueFmtArgs (disp : alloc.sync.Arc Str) :
    Result core.fmt.Arguments := do
  let a1 ←
    core.fmt.rt.Argument.new_display
      (Kernel.alloc.sync.Arc.Insts.CoreFmtDisplay alloc.alloc.Global
        Kernel.Str.Insts.CoreFmtDisplay) disp
  core.fmt.Arguments.new
    (Array.make 49#usize [
      44#u8, 109#u8, 117#u8, 116#u8, 117#u8, 97#u8, 108#u8, 32#u8, 100#u8,
      101#u8, 102#u8, 105#u8, 110#u8, 105#u8, 116#u8, 105#u8, 111#u8, 110#u8,
      32#u8, 98#u8, 108#u8, 111#u8, 99#u8, 107#u8, 32#u8, 105#u8, 110#u8,
      116#u8, 101#u8, 114#u8, 114#u8, 117#u8, 112#u8, 116#u8, 101#u8, 100#u8,
      32#u8, 98#u8, 101#u8, 102#u8, 111#u8, 114#u8, 101#u8, 32#u8, 39#u8,
      192#u8, 1#u8, 39#u8, 0#u8
    ]) (Array.make 1#usize [ a1 ])

private theorem error_diagnostic_from_string_ok (msg : String) :
    ∃ e, core.convert.IntoFrom.into
      Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromString msg = .ok e := by
  simp only [core.convert.IntoFrom.into,
    Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromString.from,
    Kernel.error.Diagnostic.Insts.CoreConvertFromString.from,
    Kernel.error.Diagnostic.new,
    alloc.string.String.Insts.CoreCloneClone.clone, Std.bind_ok]
  exact ⟨_, rfl⟩

/-- Complete specification of `Kernel.parse.Input.clique_complete` on any `SessionCoreWF` state
(reusing `session_core_wf_clique_lookup_safe` from `Reader.SessionCore`):
- if `self.clique = none`, returns `.ok (.Ok ())`;
- if `self.clique = some clique`, both lookups succeed (`next`, `disp`), `clique_complete`
  reduces directly to `alloc.fmt.format` on `incompleteCliqueFmtArgs disp`, every `.ok r` return
  is an `.Err err`, and given format-success evidence (`∃ a2 msg, incompleteCliqueFmtArgs disp =
  .ok a2 ∧ alloc.fmt.format a2 = .ok msg`) it concretely returns `.ok (.Err err)`. -/
theorem session_core_wf_clique_complete_spec (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} (hwf : SessionCoreWF self) :
    (self.clique = none → Kernel.parse.Input.clique_complete self = .ok (.Ok ())) ∧
    (∀ clique, self.clique = some clique →
      ∃ (next : Std.U32) (disp : alloc.sync.Arc Str),
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          clique.all (alloc.vec.Vec.len clique.defs) = .ok next ∧
        Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
          self.env.names (UScalar.cast .Usize next) = .ok disp ∧
        Kernel.parse.Input.clique_complete self = (do
          let a2 ← incompleteCliqueFmtArgs disp
          let s ← alloc.fmt.format a2
          let s1 ← core.hint.must_use s
          let e ← core.convert.IntoFrom.into
            Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromString s1
          Result.ok (core.result.Result.Err e)) ∧
        (∀ r, Kernel.parse.Input.clique_complete self = .ok r → ∃ err, r = .Err err) ∧
        (∀ a2 msg, incompleteCliqueFmtArgs disp = .ok a2 →
          alloc.fmt.format a2 = .ok msg →
          ∃ err, Kernel.parse.Input.clique_complete self = .ok (.Err err))) := by
  refine ⟨fun hnone => by unfold Kernel.parse.Input.clique_complete; rw [hnone], ?_⟩
  intro clique hcl
  obtain ⟨_, next, disp, hidx, hdisp⟩ := session_core_wf_clique_lookup_safe w64 hwf hcl
  have hnames : Kernel.env.Environment.impl.names self.env = .ok self.env.names := rfl
  have hred : Kernel.parse.Input.clique_complete self = (do
      let a2 ← incompleteCliqueFmtArgs disp
      let s ← alloc.fmt.format a2
      let s1 ← core.hint.must_use s
      let e ← core.convert.IntoFrom.into
        Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromString s1
      Result.ok (core.result.Result.Err e)) := by
    unfold Kernel.parse.Input.clique_complete incompleteCliqueFmtArgs
    rw [hcl]
    dsimp only
    rw [hidx, Std.bind_ok, hnames, Std.bind_ok]
    dsimp only [lift]
    rw [Std.bind_ok, hdisp, Std.bind_ok]
    simp only [Std.bind_assoc]
  refine ⟨next, disp, hidx, hdisp, hred, ?_, ?_⟩
  · intro r hr
    rw [hred] at hr
    obtain ⟨_, _, hr⟩ := bind_eq_ok hr
    obtain ⟨_, _, hr⟩ := bind_eq_ok hr
    obtain ⟨_, _, hr⟩ := bind_eq_ok hr
    obtain ⟨e, _, hr⟩ := bind_eq_ok hr
    exact ⟨e, (Result.ok_injective hr).symm⟩
  · intro a2 msg ha2 hfmt
    rw [hred, ha2, Std.bind_ok, hfmt, Std.bind_ok]
    unfold core.hint.must_use
    rw [Std.bind_ok]
    obtain ⟨e, he⟩ := error_diagnostic_from_string_ok msg
    rw [he, Std.bind_ok]
    exact ⟨e, rfl⟩

/-! ## Section 4: Interrupted-Clique Reduction and Composition with `Records` / `Document` -/

/-- Exact reduction of `Kernel.parse.Input.record` in the non-root open-clique interruption
branch (`self.root = false`, `self.clique = some clique`, single-key object with key `≠ "def"`),
given `hwf : SessionCoreWF self`: both interruption-diagnostic lookups succeed without format
premises (`next`, `disp`), `record` reduces directly to `alloc.fmt.format` on
`interruptedCliqueFmtArgs disp`, every normal `.ok (r, self')` return is `(.Err err, self)` with
zero name/expression/declaration publication, and format-success evidence yields concrete
`.ok (.Err err, self)`. -/
theorem parse_input_record_interrupted_clique_exact (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} (hwf : SessionCoreWF self)
    (hroot : self.root = false)
    {clique : Kernel.parse.Clique} (hcl : self.clique = some clique)
    {v : Kernel.json.Value} {k : String} {w : Kernel.json.Value}
    (hobj : ObjectMembersWF v [(k, w)]) (hk_ne : k ≠ "def") :
    ∃ (next : Std.U32) (disp : alloc.sync.Arc Str),
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        clique.all (alloc.vec.Vec.len clique.defs) = .ok next ∧
      Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
        self.env.names (UScalar.cast .Usize next) = .ok disp ∧
      Kernel.parse.Input.record self v = (do
        let a2 ← interruptedCliqueFmtArgs disp
        let s1 ← alloc.fmt.format a2
        let s2 ← core.hint.must_use s1
        let e ← core.convert.IntoFrom.into
          Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromString s2
        Result.ok (core.result.Result.Err e, self)) ∧
      (∀ r self', Kernel.parse.Input.record self v = .ok (r, self') →
        (∃ err, r = .Err err) ∧ self' = self) ∧
      (∀ a2 msg, interruptedCliqueFmtArgs disp = .ok a2 →
        alloc.fmt.format a2 = .ok msg →
        ∃ err, Kernel.parse.Input.record self v = .ok (.Err err, self)) := by
  obtain ⟨_, next, disp, hidx, hdisp⟩ := session_core_wf_clique_lookup_safe w64 hwf hcl
  have hnames : Kernel.env.Environment.impl.names self.env = .ok self.env.names := rfl
  have hisobj : Kernel.json.Value.is_object v = .ok true :=
    json_value_is_object_of_object w64 hobj
  have hlen1 : Kernel.json.Value.len v = .ok 1#usize := by
    obtain ⟨n, hn, hnv⟩ := json_value_len_of_object w64 hobj
    exact (UScalar.eq_of_val_eq (by simpa using hnv) : n = 1#usize) ▸ hn
  have hget_def : Kernel.json.Value.get v (toStr "def") = .ok none := by
    have h := json_value_get_object_toStr w64 hobj "def"
      (by rw [u32_max_eq_cb]; decide)
    simpa [hk_ne] using h
  have hred : Kernel.parse.Input.record self v = (do
      let a2 ← interruptedCliqueFmtArgs disp
      let s1 ← alloc.fmt.format a2
      let s2 ← core.hint.must_use s1
      let e ← core.convert.IntoFrom.into
        Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromString s2
      Result.ok (core.result.Result.Err e, self)) := by
    unfold Kernel.parse.Input.record Kernel.parse.Input.ensure_reads interruptedCliqueFmtArgs
    rw [hroot, ite_eq_right Bool.false_ne_true, Std.bind_ok]
    dsimp only
    rw [hisobj, Std.bind_ok, ite_eq_left rfl, hlen1, Std.bind_ok]
    have hne1 : ((1#usize != 1#usize) = true) → False := by decide
    rw [ite_eq_right hne1, hcl]
    dsimp only
    rw [hget_def, Std.bind_ok]
    dsimp only [core.option.Option.is_none]
    simp only [Option.isNone_none, ↓reduceIte]
    rw [hidx, Std.bind_ok, hnames, Std.bind_ok]
    dsimp only [lift]
    rw [Std.bind_ok, hdisp, Std.bind_ok]
    simp only [Std.bind_assoc, Std.bind_ok]
  refine ⟨next, disp, hidx, hdisp, hred, ?_, ?_⟩
  · intro r self' hr
    rw [hred] at hr
    obtain ⟨_, _, hr⟩ := bind_eq_ok hr
    obtain ⟨_, _, hr⟩ := bind_eq_ok hr
    obtain ⟨_, _, hr⟩ := bind_eq_ok hr
    obtain ⟨e, _, hr⟩ := bind_eq_ok hr
    have heq := Result.ok_injective hr
    cases heq
    exact ⟨⟨e, rfl⟩, rfl⟩
  · intro a2 msg ha2 hfmt
    rw [hred, ha2, Std.bind_ok, hfmt, Std.bind_ok]
    unfold core.hint.must_use
    rw [Std.bind_ok]
    obtain ⟨e, he⟩ := error_diagnostic_from_string_ok msg
    rw [he, Std.bind_ok]
    exact ⟨e, rfl⟩

/-- Inversion for `Kernel.ingest.decode` returning `.Ok (.Other v)`: the underlying
`Kernel.json.Document.parse` returned the exact same root value `v` and document `doc1`. -/
private theorem ingest_decode_other_parse_eq
    {doc doc1 : Kernel.json.Document} {line : Str} {v : Kernel.json.Value}
    (hdec : Kernel.ingest.decode doc line = .ok (.Ok (.Other v), doc1)) :
    Kernel.json.Document.parse doc line = .ok (.Ok v, doc1) := by
  unfold Kernel.ingest.decode at hdec
  obtain ⟨⟨r, doc'⟩, hparse, hdec⟩ := bind_eq_ok hdec
  cases r with
  | Err _ => dsimp only at hdec; cases Result.ok_injective hdec
  | Ok v0 =>
    dsimp only at hdec
    obtain ⟨_, _, hdec⟩ := bind_eq_ok hdec
    obtain ⟨_, _, hdec⟩ := bind_eq_ok hdec
    obtain ⟨_, _, hdec⟩ := bind_eq_ok hdec
    obtain ⟨_, _, hdec⟩ := bind_eq_ok hdec
    obtain ⟨o4, _, hdec⟩ := bind_eq_ok hdec
    obtain ⟨_, _, hdec⟩ := bind_eq_ok hdec
    obtain ⟨kind, _, hdec⟩ := bind_eq_ok hdec
    cases o4 with
    | none =>
      have heq := Result.ok_injective hdec; cases heq; exact hparse
    | some v1 =>
      dsimp only at hdec
      obtain ⟨vlen, _, hdec⟩ := bind_eq_ok hdec
      by_cases hne : (vlen != 2#usize) = true
      · rw [ite_eq_left hne] at hdec
        obtain ⟨_, _, hdec⟩ := bind_eq_ok hdec
        cases Result.ok_injective hdec
      · rw [ite_eq_right hne] at hdec
        obtain ⟨rIdx, _, hdec⟩ := bind_eq_ok hdec
        cases rIdx with
        | Err _ => cases Result.ok_injective hdec
        | Ok _ =>
          dsimp only at hdec
          split at hdec
          · -- kind = 0 (Name)
            obtain ⟨o6, _, hdec⟩ := bind_eq_ok hdec
            obtain ⟨s, hs, hdec⟩ := bind_eq_ok hdec
            cases s with
            | inl p =>
              rcases p with ⟨v2, part⟩
              dsimp only at hdec
              obtain ⟨r2, _, hdec⟩ := bind_eq_ok hdec
              cases r2 with
              | Ok _ => cases Result.ok_injective hdec
              | Err _ => cases Result.ok_injective hdec
            | inr p =>
              have hp := Result.ok_injective hdec; subst hp
              cases o6 with
              | none =>
                dsimp only at hs
                obtain ⟨o7, _, hs⟩ := bind_eq_ok hs
                cases o7 with
                | none =>
                  obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                  cases Sum.inr.inj (Result.ok_injective hs)
                | some _ =>
                  dsimp only [lift] at hs; rw [Std.bind_ok] at hs
                  obtain ⟨r2, _, hs⟩ := bind_eq_ok hs
                  cases r2 with
                  | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                  | Ok _ =>
                    obtain ⟨r3, _, hs⟩ := bind_eq_ok hs
                    cases r3 with
                    | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                    | Ok _ =>
                      obtain ⟨r4, _, hs⟩ := bind_eq_ok hs
                      cases r4 with
                      | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                      | Ok _ =>
                        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                        obtain ⟨r5, _, hs⟩ := bind_eq_ok hs
                        cases r5 with
                        | Ok _ => cases Result.ok_injective hs
                        | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
              | some _ =>
                dsimp only [lift] at hs; rw [Std.bind_ok] at hs
                obtain ⟨r2, _, hs⟩ := bind_eq_ok hs
                cases r2 with
                | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                | Ok _ =>
                  obtain ⟨r3, _, hs⟩ := bind_eq_ok hs
                  cases r3 with
                  | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                  | Ok _ =>
                    obtain ⟨r4, _, hs⟩ := bind_eq_ok hs
                    cases r4 with
                    | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                    | Ok _ =>
                      obtain ⟨r5, _, hs⟩ := bind_eq_ok hs
                      cases r5 with
                      | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                      | Ok _ =>
                        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                        cases Result.ok_injective hs
          · -- kind = 1 (Level)
            obtain ⟨o6, _, hdec⟩ := bind_eq_ok hdec
            obtain ⟨s, hs, hdec⟩ := bind_eq_ok hdec
            cases s with
            | inl _ => cases Result.ok_injective hdec
            | inr p =>
              have hp := Result.ok_injective hdec; subst hp
              cases o6 with
              | some _ =>
                obtain ⟨r2, _, hs⟩ := bind_eq_ok hs
                cases r2 with
                | Ok _ => cases Result.ok_injective hs
                | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
              | none =>
                dsimp only at hs
                obtain ⟨o7, _, hs⟩ := bind_eq_ok hs
                cases o7 with
                | some _ =>
                  obtain ⟨r2, _, hs⟩ := bind_eq_ok hs
                  cases r2 with
                  | Ok _ => cases Result.ok_injective hs
                  | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                | none =>
                  obtain ⟨o8, _, hs⟩ := bind_eq_ok hs
                  cases o8 with
                  | some _ =>
                    obtain ⟨r2, _, hs⟩ := bind_eq_ok hs
                    cases r2 with
                    | Ok _ => cases Result.ok_injective hs
                    | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
                  | none =>
                    obtain ⟨o9, _, hs⟩ := bind_eq_ok hs
                    cases o9 with
                    | none =>
                      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
                      cases Sum.inr.inj (Result.ok_injective hs)
                    | some _ =>
                      obtain ⟨r2, _, hs⟩ := bind_eq_ok hs
                      cases r2 with
                      | Ok _ => cases Result.ok_injective hs
                      | Err _ => cases Sum.inr.inj (Result.ok_injective hs)
          · -- kind = 2 (Expr)
            obtain ⟨r2, _, hdec⟩ := bind_eq_ok hdec
            cases r2 with
            | Ok _ => cases Result.ok_injective hdec
            | Err _ => cases Result.ok_injective hdec

/-- From a valid UTF-8 line decoded as `.Other v` by `Kernel.ingest.decode`, `Reader.Document`
automatically proves `line.val.length < U32.max`, `DocumentWF line doc1`, and the root-value
dichotomy (`NonObjectWF v` or `ObjectMembersWF v ms` with `Nodup` decoded keys). -/
private theorem ingest_decode_other_root_wf (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str} {textCs : List Char}
    {v : Kernel.json.Value}
    (hutf8 : line.val = bytesOfChars textCs)
    (hdec : Kernel.ingest.decode doc line = .ok (.Ok (.Other v), doc1)) :
    line.val.length < U32.max ∧
    DocumentWF line doc1 ∧
    (NonObjectWF v ∨
      ∃ ms : List (String × Kernel.json.Value),
        ObjectMembersWF v ms ∧ (ms.map Prod.fst).Nodup) := by
  have hparse := ingest_decode_other_parse_eq hdec
  obtain ⟨hlt, hv_text, hv_doc, hv_idx, hwf⟩ := json_document_parse_ok_wf w64 hutf8 hparse
  refine ⟨hlt, hwf, ?_⟩
  rcases documentWF_value_dichotomy hwf hv_text hv_doc hv_idx with
    ⟨ms, hms_wf, hnodup, _⟩ | hnonobj
  · exact Or.inr ⟨ms, hms_wf, hnodup⟩
  · exact Or.inl hnonobj

/-- A root JSON value `v` is not a single-key declaration record (`inductive`, `quot`, `axiom`,
`def`, `opaque`, `thm`). Automatically holds for every non-object, every object with member count
`≠ 1`, and every 1-key object whose decoded key is not one of the six declaration tags. -/
def NotHandledDeclarationTag (v : Kernel.json.Value) : Prop :=
  ∀ k w, ObjectMembersWF v [(k, w)] →
    k ∉ ["inductive", "quot", "axiom", "def", "opaque", "thm"]

private theorem unhandled_dichotomy_of_utf8 (w64 : System.Platform.numBits = 64)
    {doc doc1 : Kernel.json.Document} {line : Str} {textCs : List Char}
    {v : Kernel.json.Value}
    (hutf8 : line.val = bytesOfChars textCs)
    (hdec : Kernel.ingest.decode doc line = .ok (.Ok (.Other v), doc1))
    (hunhandled : NotHandledDeclarationTag v) :
    NonObjectWF v ∨
    (∃ ms, ObjectMembersWF v ms ∧ ms.length ≠ 1) ∨
    (∃ k w, ObjectMembersWF v [(k, w)] ∧
      k ∉ ["inductive", "quot", "axiom", "def", "opaque", "thm"]) := by
  obtain ⟨_, _, hroot⟩ := ingest_decode_other_root_wf w64 hutf8 hdec
  rcases hroot with hno | ⟨ms, hms, _⟩
  · exact Or.inl hno
  · cases ms with
    | nil => exact Or.inr (Or.inl ⟨[], hms, by decide⟩)
    | cons hd tl =>
      cases tl with
      | nil =>
        rcases hd with ⟨k, w⟩
        exact Or.inr (Or.inr ⟨k, w, hms, hunhandled k w hms⟩)
      | cons hd2 tl2 =>
        exact Or.inr (Or.inl ⟨hd :: hd2 :: tl2, hms, by simp⟩)

/-- Full composition of `Reader.Document`, `Reader.Records`, `Reader.SessionCore`, and
`Reader.CliqueBounds` for `Kernel.parse.Input.record` on any valid UTF-8 line decoded as
`.Other v`, taking `hwf : SessionCoreWF self` as the state premise (deriving root-value
well-formedness directly from `hutf8` and `hdec` via `Reader.Document` with no
document-invariant caller premise):
1. Every `.ok (r, self')` return is `(.Err err, self)` with zero name,
   expression, or declaration publication (`self' = self`).
2. Whenever `self.root = true`, `self.clique = none`, `v` is a non-object, or `v` has member
   count `≠ 1`, `record` concretely returns `∃ err, Kernel.parse.Input.record self v = .ok (.Err err, self)`.
3. In the remaining branch (`self.root = false`, `self.clique = some clique`, 1-key unhandled
   object), both interruption-diagnostic lookups (`clique.all[clique.defs.len]` and
   `self.env.names[next]`) succeed without format premises, and any format-success witness on
   `interruptedCliqueFmtArgs disp` yields `∃ err, Kernel.parse.Input.record self v = .ok (.Err err, self)`. -/
theorem parse_input_record_unhandled_other_of_utf8 (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} (hwf : SessionCoreWF self)
    {doc doc1 : Kernel.json.Document} {line : Str} {textCs : List Char}
    {v : Kernel.json.Value}
    (hutf8 : line.val = bytesOfChars textCs)
    (hdec : Kernel.ingest.decode doc line = .ok (.Ok (.Other v), doc1))
    (hunhandled : NotHandledDeclarationTag v) :
    (∀ r self', Kernel.parse.Input.record self v = .ok (r, self') →
      (∃ err, r = .Err err) ∧ self' = self ∧
      self'.env = self.env ∧ self'.names = self.names ∧
      self'.exprs = self.exprs ∧ self'.t = self.t) ∧
    (self.root = true ∨ self.clique = none ∨ NonObjectWF v ∨
      (∃ ms, ObjectMembersWF v ms ∧ ms.length ≠ 1) →
      ∃ err, Kernel.parse.Input.record self v = .ok (.Err err, self)) ∧
    (∀ clique, self.root = false → self.clique = some clique →
      (∃ k w, ObjectMembersWF v [(k, w)] ∧
        k ∉ ["inductive", "quot", "axiom", "def", "opaque", "thm"]) →
      ∃ (next : Std.U32) (disp : alloc.sync.Arc Str),
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          clique.all (alloc.vec.Vec.len clique.defs) = .ok next ∧
        Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
          self.env.names (UScalar.cast .Usize next) = .ok disp ∧
        (∀ a2 msg, interruptedCliqueFmtArgs disp = .ok a2 →
          alloc.fmt.format a2 = .ok msg →
          ∃ err, Kernel.parse.Input.record self v = .ok (.Err err, self))) := by
  have hdich := unhandled_dichotomy_of_utf8 w64 hutf8 hdec hunhandled
  refine ⟨?_, ?_, ?_⟩
  · intro r self' hr
    rcases hdich with hno | ⟨ms, hms, hne⟩ | ⟨k, w, hobj, hk⟩
    · obtain ⟨err, herr⟩ := parse_input_record_rejects_non_object w64 self hno
      rw [herr] at hr; have := Result.ok_injective hr; cases this
      exact ⟨⟨err, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨err, herr⟩ := parse_input_record_rejects_len_ne_one w64 self hms hne
      rw [herr] at hr; have := Result.ok_injective hr; cases this
      exact ⟨⟨err, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
    · have ⟨⟨err, herr⟩, hself⟩ :=
        parse_input_record_rejects_unhandled_other w64 self hobj hk r self' hr
      subst hself
      exact ⟨⟨err, herr⟩, rfl, rfl, rfl, rfl, rfl⟩
  · intro hcase
    rcases hcase with hroot | hnone | hno | ⟨ms, hms, hne⟩
    · unfold Kernel.parse.Input.record Kernel.parse.Input.ensure_reads
      rw [hroot, ite_eq_left rfl]
      obtain ⟨e, he⟩ := error_diagnostic_from_toStr
        "an import root's kernel input reads no export" (by rw [u32_max_eq_cb]; decide)
      rw [he, Std.bind_ok, Std.bind_ok]
      exact ⟨e, rfl⟩
    · rcases hdich with hno | ⟨ms, hms, hne⟩ | ⟨k, w, hobj, hk⟩
      · exact parse_input_record_rejects_non_object w64 self hno
      · exact parse_input_record_rejects_len_ne_one w64 self hms hne
      · exact parse_input_record_rejects_unhandled_other_no_clique w64 self hnone hobj hk
    · exact parse_input_record_rejects_non_object w64 self hno
    · exact parse_input_record_rejects_len_ne_one w64 self hms hne
  · intro clique hroot hcl ⟨k, w, hobj, hk⟩
    have hk_def : k ≠ "def" := fun heq => hk (by simp [heq])
    obtain ⟨next, disp, hidx, hdisp, _, _, hfmt⟩ :=
      parse_input_record_interrupted_clique_exact w64 hwf hroot hcl hobj hk_def
    exact ⟨next, disp, hidx, hdisp, hfmt⟩

private theorem terms_checkpoint_ok (t : Kernel.term.Terms) :
    ∃ cp, Kernel.term.Terms.checkpoint t = .ok cp := by
  unfold Kernel.term.Terms.checkpoint Kernel.scope_backend.Storage.checkpoint
    Kernel.verified_arena.Arena.len Kernel.storage.Base.impl.len
  dsimp only [lift]
  simp only [Std.bind_ok]
  exact ⟨_, rfl⟩

private theorem log_writes_take_writes_roundtrip {e : Kernel.env.Environment}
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

/-- Full composition through `Kernel.parse.Input.commit_inner` and `Kernel.parse.Input.commit` on
an unhandled `ingest.Record.Other v` decoded from valid UTF-8 `line` against any
`SessionCoreWF self` (deriving root-value well-formedness directly from `Reader.Document`):
- On `commit_inner self (.Other v)`, every `.ok (r, self')` return is `(.Err err, self)` with
  exact state restoration (`self' = self`, zero name/expression/declaration publication);
- On `commit self (.Other v)`, every `.ok (r, self')` return is `(.Err err, self')` with zero
  name/expression/declaration publication (`self'.env = self.env ∧ self'.names = self.names ∧
  self'.exprs = self.exprs ∧ self'.t = self.t`);
- Whenever `self.env.written = none` and (`self.root = true`, `self.clique = none`, `v` is
  non-object, or `v` has length `≠ 1`), `commit_inner` concretely returns `.ok (.Err err, self)`
  (and `commit` returns `.ok (.Err err, { self with transaction_failed := true })` when
  `self.transaction_failed = false`);
- In the non-root open-clique interruption branch, both lookups succeed without format or
  `env.written` premises, and whenever `self.env.written = none`, format-success evidence yields
  concrete `.ok (.Err err, _)` through `commit_inner` (and `commit` when
  `self.transaction_failed = false`). -/
theorem parse_input_commit_unhandled_other_of_utf8 (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} (hwf : SessionCoreWF self)
    {doc doc1 : Kernel.json.Document} {line : Str} {textCs : List Char}
    {v : Kernel.json.Value}
    (hutf8 : line.val = bytesOfChars textCs)
    (hdec : Kernel.ingest.decode doc line = .ok (.Ok (.Other v), doc1))
    (hunhandled : NotHandledDeclarationTag v) :
    (∀ r self', Kernel.parse.Input.commit_inner self (.Other v) = .ok (r, self') →
      (∃ err, r = .Err err) ∧ self' = self) ∧
    (∀ r self', Kernel.parse.Input.commit self (.Other v) = .ok (r, self') →
      (∃ err, r = .Err err) ∧
      self'.env = self.env ∧ self'.names = self.names ∧
      self'.exprs = self.exprs ∧ self'.t = self.t) ∧
    (self.env.written = none →
      (self.root = true ∨ self.clique = none ∨ NonObjectWF v ∨
        (∃ ms, ObjectMembersWF v ms ∧ ms.length ≠ 1)) →
      ∃ err,
        Kernel.parse.Input.commit_inner self (.Other v) = .ok (.Err err, self) ∧
        (self.transaction_failed = false →
          Kernel.parse.Input.commit self (.Other v) =
            .ok (.Err err, { self with transaction_failed := true }))) ∧
    (∀ clique, self.root = false → self.clique = some clique →
      (∃ k w, ObjectMembersWF v [(k, w)] ∧
        k ∉ ["inductive", "quot", "axiom", "def", "opaque", "thm"]) →
      ∃ (next : Std.U32) (disp : alloc.sync.Arc Str),
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          clique.all (alloc.vec.Vec.len clique.defs) = .ok next ∧
        Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
          self.env.names (UScalar.cast .Usize next) = .ok disp ∧
        (self.env.written = none →
          ∀ a2 msg, interruptedCliqueFmtArgs disp = .ok a2 →
            alloc.fmt.format a2 = .ok msg →
            ∃ err,
              Kernel.parse.Input.commit_inner self (.Other v) = .ok (.Err err, self) ∧
              (self.transaction_failed = false →
                Kernel.parse.Input.commit self (.Other v) =
                  .ok (.Err err, { self with transaction_failed := true })))) := by
  have hdich := unhandled_dichotomy_of_utf8 w64 hutf8 hdec hunhandled
  obtain ⟨cp, hcp⟩ := terms_checkpoint_ok self.t
  have hrec_eq_any : ∀ (s0 : Kernel.parse.Input) {r' self2},
      Kernel.parse.Input.record s0 v = .ok (r', self2) →
      (∃ err, r' = .Err err) ∧ self2 = s0 := by
    intro s0 r' self2 hr
    rcases hdich with hno | ⟨ms, hms, hne⟩ | ⟨k, w, hmwf, hk⟩
    · obtain ⟨err, herr⟩ := parse_input_record_rejects_non_object w64 s0 hno
      rw [herr] at hr; have := Result.ok_injective hr; cases this; exact ⟨⟨err, rfl⟩, rfl⟩
    · obtain ⟨err, herr⟩ := parse_input_record_rejects_len_ne_one w64 s0 hms hne
      rw [herr] at hr; have := Result.ok_injective hr; cases this; exact ⟨⟨err, rfl⟩, rfl⟩
    · exact parse_input_record_rejects_unhandled_other w64 s0 hmwf hk r' self2 hr
  have hci_norm : ∀ r self', Kernel.parse.Input.commit_inner self (.Other v) = .ok (r, self') →
      (∃ err, r = .Err err) ∧ self' = self := by
    intro r self' hci
    unfold Kernel.parse.Input.commit_inner Kernel.parse.Input.commit_term at hci
    obtain ⟨⟨r0, self0⟩, hr0, hci⟩ := bind_eq_ok hci
    have hr0' := Result.ok_injective hr0; cases hr0'
    obtain ⟨cp1, _, hci⟩ := bind_eq_ok hci
    obtain ⟨eLog1, hlog1, hci⟩ := bind_eq_ok hci
    obtain ⟨_, _, hwr⟩ := env_log_writes_session_wf hwf hlog1
    obtain ⟨eLog, hlog, _, htake⟩ := log_writes_take_writes_roundtrip hwr
    rw [hlog] at hlog1; have he1 := Result.ok_injective hlog1; subst he1
    obtain ⟨⟨r1, self2⟩, hr1, hci⟩ := bind_eq_ok hci
    obtain ⟨⟨err, rfl⟩, rfl⟩ := hrec_eq_any { self with env := eLog } hr1
    obtain ⟨⟨w1, eRest⟩, htake1, hci⟩ := bind_eq_ok hci
    rw [htake] at htake1; have ht1 := Result.ok_injective htake1; cases ht1
    have heq := Result.ok_injective hci; cases heq
    exact ⟨⟨err, rfl⟩, by cases self; rfl⟩
  have hcommit_of_ci : ∀ {err},
      Kernel.parse.Input.commit_inner self (.Other v) = .ok (.Err err, self) →
      self.transaction_failed = false →
      Kernel.parse.Input.commit self (.Other v) =
        .ok (.Err err, { self with transaction_failed := true }) := by
    intro err hci htf
    unfold Kernel.parse.Input.commit Kernel.parse.transaction.Input.transaction_ready
      Kernel.parse.transaction.Input.transaction_result
    rw [htf, ite_eq_right Bool.false_ne_true, Std.bind_ok]
    dsimp only
    rw [hci, Std.bind_ok]
    exact Std.bind_ok true _
  have hci_of_rec : ∀ (eLog : Kernel.env.Environment)
      (_hlog : Kernel.env.Environment.log_writes self.env = .ok eLog)
      (_htake : Kernel.env.Environment.take_writes eLog = .ok (alloc.vec.Vec.new Std.U32, self.env))
      {err},
      Kernel.parse.Input.record { self with env := eLog } v =
        .ok (.Err err, { self with env := eLog }) →
      Kernel.parse.Input.commit_inner self (.Other v) = .ok (.Err err, self) := by
    intro eLog hlog htake err hrec
    unfold Kernel.parse.Input.commit_inner Kernel.parse.Input.commit_term
    refine (Std.bind_ok (core.result.Result.Ok (some v), self) _).trans ?_
    refine (congrArg (fun m => Std.bind m _) hcp).trans ((Std.bind_ok cp _).trans ?_)
    refine (congrArg (fun m => Std.bind m _) hlog).trans ((Std.bind_ok eLog _).trans ?_)
    refine (congrArg (fun m => Std.bind m _) hrec).trans
      ((Std.bind_ok (core.result.Result.Err err, { self with env := eLog }) _).trans ?_)
    refine (congrArg (fun m => Std.bind m _) htake).trans
      ((Std.bind_ok (alloc.vec.Vec.new Std.U32, self.env) _).trans ?_)
    cases self; rfl
  refine ⟨hci_norm, ?_, ?_, ?_⟩
  · intro r self' hcom
    unfold Kernel.parse.Input.commit Kernel.parse.transaction.Input.transaction_ready at hcom
    cases htf : self.transaction_failed with
    | true =>
      rw [htf, ite_eq_left rfl] at hcom
      obtain ⟨r0, hr0, hcom⟩ := bind_eq_ok hcom
      obtain ⟨e, _, hr0⟩ := bind_eq_ok hr0
      have hr0' := Result.ok_injective hr0; subst hr0'
      have := Result.ok_injective hcom; cases this
      exact ⟨⟨e, rfl⟩, rfl, rfl, rfl, rfl⟩
    | false =>
      rw [htf, ite_eq_right Bool.false_ne_true, Std.bind_ok] at hcom
      dsimp only at hcom
      obtain ⟨⟨r1, self1⟩, hci, hcom1⟩ := bind_eq_ok hcom
      obtain ⟨⟨err, rfl⟩, rfl⟩ := hci_norm r1 self1 hci
      unfold Kernel.parse.transaction.Input.transaction_result core.result.Result.is_err at hcom1
      obtain ⟨b, hb, hcom2⟩ := bind_eq_ok hcom1
      have hb' : b = true := (Result.ok_injective hb).symm
      subst hb'
      have := Result.ok_injective hcom2; cases this
      exact ⟨⟨err, rfl⟩, rfl, rfl, rfl, rfl⟩
  · intro hwr hcase
    obtain ⟨eLog, hlog, _, htake⟩ := log_writes_take_writes_roundtrip hwr
    let selfLog : Kernel.parse.Input := { self with env := eLog }
    have hrec_err : ∃ err, Kernel.parse.Input.record selfLog v = .ok (.Err err, selfLog) := by
      rcases hcase with hroot | hnone | hno | ⟨ms, hms, hne⟩
      · unfold Kernel.parse.Input.record Kernel.parse.Input.ensure_reads
        have hrl : selfLog.root = true := hroot
        rw [hrl, ite_eq_left rfl]
        obtain ⟨e, he⟩ := error_diagnostic_from_toStr
          "an import root's kernel input reads no export" (by rw [u32_max_eq_cb]; decide)
        rw [he, Std.bind_ok, Std.bind_ok]
        exact ⟨e, rfl⟩
      · rcases hdich with hno | ⟨ms, hms, hne⟩ | ⟨k, w, hmwf, hk⟩
        · exact parse_input_record_rejects_non_object w64 selfLog hno
        · exact parse_input_record_rejects_len_ne_one w64 selfLog hms hne
        · exact parse_input_record_rejects_unhandled_other_no_clique w64 selfLog hnone hmwf hk
      · exact parse_input_record_rejects_non_object w64 selfLog hno
      · exact parse_input_record_rejects_len_ne_one w64 selfLog hms hne
    obtain ⟨err, herr⟩ := hrec_err
    have hci := hci_of_rec eLog hlog htake herr
    exact ⟨err, hci, hcommit_of_ci hci⟩
  · intro clique hroot hcl ⟨k, w, hmwf, hk⟩
    have hk_def : k ≠ "def" := fun heq => hk (by simp [heq])
    obtain ⟨next, disp, hidx, hdisp, _, _, _⟩ :=
      parse_input_record_interrupted_clique_exact w64 hwf hroot hcl hmwf hk_def
    refine ⟨next, disp, hidx, hdisp, ?_⟩
    intro hwr a2 msg ha2 hfmt
    obtain ⟨eLog, hlog, heLog, htake⟩ := log_writes_take_writes_roundtrip hwr
    let selfLog : Kernel.parse.Input := { self with env := eLog }
    have hdispLog :
        Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
          selfLog.env.names (UScalar.cast .Usize next) = .ok disp := by
      change Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
        eLog.names (UScalar.cast .Usize next) = .ok disp
      rw [heLog]; exact hdisp
    have hisobj := json_value_is_object_of_object w64 hmwf
    have hlen1 : Kernel.json.Value.len v = .ok 1#usize := by
      obtain ⟨n, hn, hnv⟩ := json_value_len_of_object w64 hmwf
      exact (UScalar.eq_of_val_eq (by simpa using hnv) : n = 1#usize) ▸ hn
    have hget_def : Kernel.json.Value.get v (toStr "def") = .ok none := by
      have h := json_value_get_object_toStr w64 hmwf "def"
        (by rw [u32_max_eq_cb]; decide)
      simpa [hk_def] using h
    have hrec_log : ∃ err, Kernel.parse.Input.record selfLog v = .ok (.Err err, selfLog) := by
      unfold Kernel.parse.Input.record Kernel.parse.Input.ensure_reads
      have hrl : selfLog.root = false := hroot
      have hcll : selfLog.clique = some clique := hcl
      rw [hrl, ite_eq_right Bool.false_ne_true, Std.bind_ok]
      dsimp only
      rw [hisobj, Std.bind_ok, ite_eq_left rfl, hlen1, Std.bind_ok]
      have hne1 : ((1#usize != 1#usize) = true) → False := by decide
      rw [ite_eq_right hne1, hcll]
      dsimp only
      rw [hget_def, Std.bind_ok]
      dsimp only [core.option.Option.is_none]
      simp only [Option.isNone_none, ↓reduceIte]
      rw [hidx, Std.bind_ok]
      have hnames_log : Kernel.env.Environment.impl.names selfLog.env = .ok selfLog.env.names := rfl
      rw [hnames_log, Std.bind_ok]
      dsimp only [lift]
      rw [Std.bind_ok, hdispLog, Std.bind_ok]
      unfold interruptedCliqueFmtArgs at ha2
      obtain ⟨a1, ha1, ha2'⟩ := bind_eq_ok ha2
      rw [ha1, Std.bind_ok, ha2', Std.bind_ok, hfmt, Std.bind_ok]
      unfold core.hint.must_use
      rw [Std.bind_ok]
      obtain ⟨e, he⟩ := error_diagnostic_from_string_ok msg
      rw [he, Std.bind_ok, Std.bind_ok]
      exact ⟨e, rfl⟩
    obtain ⟨err, herr⟩ := hrec_log
    have hci := hci_of_rec eLog hlog htake herr
    exact ⟨err, hci, hcommit_of_ci hci⟩

/-! ## Section 5: Parametric Lifecycle Lemma (Creation, Partial Progress, Completion, and Interruption) -/

private theorem list_anyM_ne_zip_self (xs : List Std.U32) :
    List.anyM (fun p : Std.U32 × Std.U32 => core.cmp.PartialEqU32.ne p.1 p.2) (xs.zip xs) =
      .ok false := by
  induction xs with
  | nil => simp [List.zip, List.anyM_nil]; rfl
  | cons x rest ih =>
    rw [List.zip_cons_cons, List.anyM_cons]
    have hne : core.cmp.PartialEqU32.ne x x = .ok false := by
      simp
    rw [hne]
    exact (Std.bind_ok false _).trans ih

private theorem vec_partialEq_u32_ne_self (v : alloc.vec.Vec Std.U32) :
    alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32 v v = .ok false := by
  unfold alloc.vec.partial_eq.PartialEqVec.ne
  simp only [↓reduceIte]
  exact list_anyM_ne_zip_self v.val

private theorem vec_push_ok_of_lt_cb {T : Type _} (v : alloc.vec.Vec T) (x : T)
    (hlt : v.val.length < Usize.max) :
    ∃ v', alloc.vec.Vec.push v x = .ok v' ∧ v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push
  have hcond : (decide (v.val.length + 1 ≤ U32.max) || decide (v.val.length + 1 ≤ Usize.max)) = true := by
    simp [show v.val.length + 1 ≤ Usize.max by omega]
  simp only [hcond]
  exact ⟨_, rfl, by simp [alloc.vec.Vec.from_val, List.concat_eq_append]⟩

private theorem clique_member_create_step (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} (hcl : self.clique = none)
    {all : alloc.vec.Vec Std.U32} (hlen : 1 < all.val.length)
    {d : Kernel.env.Decl} {val : Std.U32} {hints : Kernel.env.Hints}
    (hkind : d.kind = .Definition val hints)
    (hname : d.name = all.val[0]'(by omega))
    {safety : Kernel.declaration.Safety} (hsafe : safety ≠ .Safe) :
    ∃ (md : Kernel.declaration.MutualDefinition) (defs1 : alloc.vec.Vec Kernel.declaration.MutualDefinition),
      defs1.val = [md] ∧
      Kernel.parse.Input.clique_member self d all safety =
        .ok (.Ok (), { self with clique := some { all, safety, defs := defs1 } }) := by
  have h0_lt : (0#usize).val < all.val.length := by change 0 < all.val.length; omega
  have hidx0 := vec_index_usize_ok all 0#usize h0_lt
  have hne_all := vec_partialEq_u32_ne_self all
  have hd_eq : (d.name != all.val[(0#usize).val]'h0_lt) = false := by
    rw [hname]; exact bne_self_eq_false _
  have hlt_max : (alloc.vec.Vec.with_capacity Kernel.declaration.MutualDefinition
      (alloc.vec.Vec.len all)).val.length < Usize.max := by
    rw [usize_max_eq_cb w64]; simp [alloc.vec.Vec.with_capacity]
  let md : Kernel.declaration.MutualDefinition :=
    { signature := { «name» := d.name, params := d.params, ty := d.ty }, value := val, hints }
  obtain ⟨defs1, hpush, hdefs1⟩ :=
    vec_push_ok_of_lt_cb
      (alloc.vec.Vec.with_capacity Kernel.declaration.MutualDefinition (alloc.vec.Vec.len all))
      md hlt_max
  have hdefs1_sing : defs1.val = [md] := by
    simpa [alloc.vec.Vec.with_capacity] using hdefs1
  have hlen_lt : alloc.vec.Vec.len defs1 < alloc.vec.Vec.len all := by
    change defs1.val.length < all.val.length
    rw [hdefs1_sing]; simpa using hlen
  refine ⟨md, defs1, hdefs1_sing, ?_⟩
  unfold Kernel.parse.Input.clique_member
  dsimp only [core.option.Option.take]
  rw [hcl]
  unfold core.option.Option.unwrap_or_else
    Kernel.parse.Input.clique_member.closure.Insts.CoreOpsFunctionFnOnceTupleClique
    Kernel.parse.Input.clique_member.closure.Insts.CoreOpsFunctionFnOnceTupleClique.call_once
  have hcl_ok :
      (do
        let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU32 all
        Result.ok ({ all := v2, safety, defs := alloc.vec.Vec.with_capacity Kernel.declaration.MutualDefinition (alloc.vec.Vec.len all) } : Kernel.parse.Clique)) =
      Result.ok { all, safety, defs := alloc.vec.Vec.with_capacity Kernel.declaration.MutualDefinition (alloc.vec.Vec.len all) } := by
    rw [vec_clone_u32, Std.bind_ok]
  refine (congrArg (fun m => Std.bind m _) hcl_ok).trans ((Std.bind_ok _ _).trans ?_)
  have hlen0 : alloc.vec.Vec.len
      (alloc.vec.Vec.with_capacity Kernel.declaration.MutualDefinition (alloc.vec.Vec.len all)) =
      0#usize := UScalar.eq_of_val_eq (by simp [alloc.vec.Vec.with_capacity])
  rw [hlen0, hidx0, Std.bind_ok, hne_all, Std.bind_ok, ite_eq_right Bool.false_ne_true,
    hd_eq, ite_eq_right Bool.false_ne_true]
  cases safety with
  | Safe => exact absurd rfl hsafe
  | Unsafe =>
    cases d; dsimp only at hkind; subst hkind
    refine (Std.bind_ok _ _).trans ((Std.bind_ok ((none : Option Kernel.parse.Clique), true) _).trans ?_)
    refine (congrArg (fun m => Std.bind m _) hpush).trans ((Std.bind_ok defs1 _).trans ?_)
    rw [ite_eq_left hlen_lt]
  | Partial =>
    cases d; dsimp only at hkind; subst hkind
    refine (Std.bind_ok _ _).trans ((Std.bind_ok ((none : Option Kernel.parse.Clique), true) _).trans ?_)
    refine (congrArg (fun m => Std.bind m _) hpush).trans ((Std.bind_ok defs1 _).trans ?_)
    rw [ite_eq_left hlen_lt]

private theorem clique_member_progress_step (_w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} {clique : Kernel.parse.Clique}
    (hcl : self.clique = some clique)
    (hlen : clique.defs.val.length + 1 < clique.all.val.length)
    {d : Kernel.env.Decl} {val : Std.U32} {hints : Kernel.env.Hints}
    (hkind : d.kind = .Definition val hints)
    (hname : d.name = clique.all.val[clique.defs.val.length]'(by omega))
    (hsafe : clique.safety ≠ .Safe) :
    ∃ (md : Kernel.declaration.MutualDefinition) (defs' : alloc.vec.Vec Kernel.declaration.MutualDefinition),
      defs'.val = clique.defs.val ++ [md] ∧
      Kernel.parse.Input.clique_member self d clique.all clique.safety =
        .ok (.Ok (), { self with clique := some { clique with defs := defs' } }) := by
  have hcur_lt : clique.defs.val.length < clique.all.val.length := by omega
  have hidx := vec_index_usize_ok clique.all (alloc.vec.Vec.len clique.defs) hcur_lt
  have hne_all := vec_partialEq_u32_ne_self clique.all
  have hd_eq : (d.name != clique.all.val[(alloc.vec.Vec.len clique.defs).val]'hcur_lt) = false := by
    rw [hname]; exact bne_self_eq_false _
  have hlt_max : clique.defs.val.length < Usize.max := by
    have := clique.all.property; omega
  let md : Kernel.declaration.MutualDefinition :=
    { signature := { «name» := d.name, params := d.params, ty := d.ty }, value := val, hints }
  obtain ⟨defs', hpush, hdefs'⟩ := vec_push_ok_of_lt_cb clique.defs md hlt_max
  have hlen_lt : alloc.vec.Vec.len defs' < alloc.vec.Vec.len clique.all := by
    change defs'.val.length < clique.all.val.length
    rw [hdefs', List.length_append, List.length_singleton]; exact hlen
  refine ⟨md, defs', hdefs', ?_⟩
  unfold Kernel.parse.Input.clique_member
  dsimp only [core.option.Option.take]
  rw [hcl]
  unfold core.option.Option.unwrap_or_else
  refine (Std.bind_ok clique _).trans ?_
  rw [hidx, Std.bind_ok, hne_all, Std.bind_ok, ite_eq_right Bool.false_ne_true,
    hd_eq, ite_eq_right Bool.false_ne_true]
  cases hcs : clique.safety with
  | Safe => exact absurd hcs hsafe
  | Unsafe =>
    cases d; dsimp only at hkind; subst hkind
    refine (Std.bind_ok _ _).trans ((Std.bind_ok ((none : Option Kernel.parse.Clique), true) _).trans ?_)
    refine (congrArg (fun m => Std.bind m _) hpush).trans ((Std.bind_ok defs' _).trans ?_)
    rw [ite_eq_left hlen_lt]
  | Partial =>
    cases d; dsimp only at hkind; subst hkind
    refine (Std.bind_ok _ _).trans ((Std.bind_ok ((none : Option Kernel.parse.Clique), true) _).trans ?_)
    refine (congrArg (fun m => Std.bind m _) hpush).trans ((Std.bind_ok defs' _).trans ?_)
    rw [ite_eq_left hlen_lt]

private theorem clique_member_safety_mismatch_resets
    {self : Kernel.parse.Input} {clique : Kernel.parse.Clique}
    (hcl : self.clique = some clique)
    (hcur_lt : clique.defs.val.length < clique.all.val.length)
    {d : Kernel.env.Decl}
    (hname : d.name = clique.all.val[clique.defs.val.length]'hcur_lt)
    {safety : Kernel.declaration.Safety}
    (hmismatch : (safety = .Safe) ∨ (safety = .Unsafe ∧ clique.safety ≠ .Unsafe) ∨
      (safety = .Partial ∧ clique.safety ≠ .Partial)) :
    ∃ err,
      Kernel.parse.Input.clique_member self d clique.all safety =
        .ok (.Err err, { self with clique := none }) := by
  have hidx := vec_index_usize_ok clique.all (alloc.vec.Vec.len clique.defs) hcur_lt
  have hne_all := vec_partialEq_u32_ne_self clique.all
  have hd_eq : (d.name != clique.all.val[(alloc.vec.Vec.len clique.defs).val]'hcur_lt) = false := by
    rw [hname]; exact bne_self_eq_false _
  obtain ⟨e, he⟩ := error_diagnostic_from_toStr
    "invalid mutual definition, declarations must have the same safety annotation"
    (by rw [u32_max_eq_cb]; decide)
  refine ⟨e, ?_⟩
  unfold Kernel.parse.Input.clique_member
  dsimp only [core.option.Option.take]
  rw [hcl]
  unfold core.option.Option.unwrap_or_else
  refine (Std.bind_ok clique _).trans ?_
  rw [hidx, Std.bind_ok, hne_all, Std.bind_ok, ite_eq_right Bool.false_ne_true,
    hd_eq, ite_eq_right Bool.false_ne_true]
  have hs_inl :
      (match safety with
        | .Safe => Result.ok (Sum.inl (none : Option Kernel.parse.Clique) :
            _root_.Sum (Option Kernel.parse.Clique) (Option Kernel.parse.Clique × Bool))
        | .Unsafe =>
          match clique.safety with
          | .Unsafe => Result.ok (Sum.inr (none, true))
          | _ => Result.ok (Sum.inl none)
        | .Partial =>
          match clique.safety with
          | .Partial => Result.ok (Sum.inr (none, true))
          | _ => Result.ok (Sum.inl none)) =
      Result.ok (Sum.inl none) := by
    rcases hmismatch with rfl | ⟨rfl, hne⟩ | ⟨rfl, hne⟩
    · rfl
    · cases hcs : clique.safety with
      | Unsafe => exact absurd hcs hne
      | Safe => rfl
      | Partial => rfl
    · cases hcs : clique.safety with
      | Partial => exact absurd hcs hne
      | Safe => rfl
      | Unsafe => rfl
  refine (congrArg (fun m => Std.bind m _) hs_inl).trans
    ((Std.bind_ok _ _).trans ((Std.bind_ok ((none : Option Kernel.parse.Clique), false) _).trans ?_))
  refine (congrArg (fun m => Std.bind m (fun err =>
    Result.ok (core.result.Result.Err err, { self with clique := none }))) he).trans
    (Std.bind_ok e _)

private theorem clique_member_complete_delegates (_w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} {clique : Kernel.parse.Clique}
    (hcl : self.clique = some clique)
    (hlen : clique.defs.val.length + 1 = clique.all.val.length)
    {d : Kernel.env.Decl} {val : Std.U32} {hints : Kernel.env.Hints}
    (hkind : d.kind = .Definition val hints)
    (hname : d.name = clique.all.val[clique.defs.val.length]'(by omega))
    (hsafe : clique.safety ≠ .Safe) :
    ∃ (md : Kernel.declaration.MutualDefinition) (defs' : alloc.vec.Vec Kernel.declaration.MutualDefinition),
      defs'.val = clique.defs.val ++ [md] ∧
      Kernel.parse.Input.clique_member self d clique.all clique.safety =
        Kernel.declaration.Input.mutual_definition_block
          { self with clique := none } defs' clique.safety := by
  have hcur_lt : clique.defs.val.length < clique.all.val.length := by omega
  have hidx := vec_index_usize_ok clique.all (alloc.vec.Vec.len clique.defs) hcur_lt
  have hne_all := vec_partialEq_u32_ne_self clique.all
  have hd_eq : (d.name != clique.all.val[(alloc.vec.Vec.len clique.defs).val]'hcur_lt) = false := by
    rw [hname]; exact bne_self_eq_false _
  have hlt_max : clique.defs.val.length < Usize.max := by
    have := clique.all.property; omega
  let md : Kernel.declaration.MutualDefinition :=
    { signature := { «name» := d.name, params := d.params, ty := d.ty }, value := val, hints }
  obtain ⟨defs', hpush, hdefs'⟩ := vec_push_ok_of_lt_cb clique.defs md hlt_max
  have hnot_lt : ¬ (alloc.vec.Vec.len defs' < alloc.vec.Vec.len clique.all) := by
    change ¬ (defs'.val.length < clique.all.val.length)
    rw [hdefs', List.length_append, List.length_singleton]; omega
  refine ⟨md, defs', hdefs', ?_⟩
  unfold Kernel.parse.Input.clique_member
  dsimp only [core.option.Option.take]
  rw [hcl]
  unfold core.option.Option.unwrap_or_else
  refine (Std.bind_ok clique _).trans ?_
  rw [hidx, Std.bind_ok, hne_all, Std.bind_ok, ite_eq_right Bool.false_ne_true,
    hd_eq, ite_eq_right Bool.false_ne_true]
  cases hcs : clique.safety with
  | Safe => exact absurd hcs hsafe
  | Unsafe =>
    cases d; dsimp only at hkind; subst hkind
    refine (Std.bind_ok _ _).trans ((Std.bind_ok ((none : Option Kernel.parse.Clique), true) _).trans ?_)
    refine (congrArg (fun m => Std.bind m _) hpush).trans ((Std.bind_ok defs' _).trans ?_)
    rw [ite_eq_right hnot_lt]
  | Partial =>
    cases d; dsimp only at hkind; subst hkind
    refine (Std.bind_ok _ _).trans ((Std.bind_ok ((none : Option Kernel.parse.Clique), true) _).trans ?_)
    refine (congrArg (fun m => Std.bind m _) hpush).trans ((Std.bind_ok defs' _).trans ?_)
    rw [ite_eq_right hnot_lt]

/-- Parametric lifecycle lemma over an arbitrary `hwf : SessionCoreWF self` (covering both
compact-off and compact-on session states) and explicit call/value hypotheses (not a concrete
`toStr` byte control): shows clique creation (`defs.len = 0 → 1 < 3`), interruption at progress 1,
two alternative transitions from `self1` — safety-mismatch reset (`Unsafe` against open `Partial`
clique clearing `clique := none`) vs. partial progress (`defs.len = 1 → 2 < 3`) — interruption at
progress 2, and the completion postcondition (`defs.len = 2 → 3`) for any normal `.ok (r3, self3)`
return (including inner `Err`, without constructing a returning third call, a successfully
installed clique, or a full stream witness). -/
theorem control_clique_lifecycle_and_interruption (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} (hwf : SessionCoreWF self)
    (hroot : self.root = false) (hcl0 : self.clique = none)
    {vAll : Kernel.json.Value} {all : alloc.vec.Vec Std.U32}
    (hcn : Kernel.parse.Input.constant_names self vAll = .ok (.Ok all))
    {n0 n1 n2 : Std.U32} (hall : all.val = [n0, n1, n2])
    {d0 d1 d2 : Kernel.env.Decl} {val0 val1 val2 : Std.U32}
    {h0 h1 h2 : Kernel.env.Hints}
    (hk0 : d0.kind = .Definition val0 h0) (hn0 : d0.name = n0)
    (hk1 : d1.kind = .Definition val1 h1) (hn1 : d1.name = n1)
    (hk2 : d2.kind = .Definition val2 h2) (hn2 : d2.name = n2)
    {doc doc1 : Kernel.json.Document} {line : Str} {textCs : List Char}
    {vOther wOther : Kernel.json.Value} {kOther : String}
    (hutf8 : line.val = bytesOfChars textCs)
    (hdec : Kernel.ingest.decode doc line = .ok (.Ok (.Other vOther), doc1))
    (hobj : ObjectMembersWF vOther [(kOther, wOther)])
    (hk_unhandled : kOther ∉ ["inductive", "quot", "axiom", "def", "opaque", "thm"]) :
    ∃ (self1 self2 : Kernel.parse.Input) (c1 c2 : Kernel.parse.Clique)
      (disp1 disp2 : alloc.sync.Arc Str) (errMis : Kernel.error_ast.Error Kernel.error.Diagnostic),
      -- 1. Creation (`0 → 1 < 3`)
      Kernel.parse.Input.clique_member self d0 all .Partial = .ok (.Ok (), self1) ∧
      self1.clique = some c1 ∧ c1.defs.val.length = 1 ∧ c1.all.val.length = 3 ∧
      SessionCoreWF self1 ∧
      -- 2. Interruption at progress 1: lookup safety (`next = n1`), zero publication, `.Err` under `hfmt`
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        c1.all (alloc.vec.Vec.len c1.defs) = .ok n1 ∧
      Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
        self1.env.names (UScalar.cast .Usize n1) = .ok disp1 ∧
      (∀ r s', Kernel.parse.Input.record self1 vOther = .ok (r, s') →
        (∃ err, r = .Err err) ∧ s' = self1) ∧
      (∀ a2 msg, interruptedCliqueFmtArgs disp1 = .ok a2 →
        alloc.fmt.format a2 = .ok msg →
        ∃ err, Kernel.parse.Input.record self1 vOther = .ok (.Err err, self1)) ∧
      -- 3. Safety-mismatch reset (`Unsafe` against open `Partial` clique → concrete `.Err` + `clique = none`)
      Kernel.parse.Input.clique_member self1 d1 all .Unsafe =
        .ok (.Err errMis, { self1 with clique := none }) ∧
      -- 4. Partial progress (`1 → 2 < 3`)
      Kernel.parse.Input.clique_member self1 d1 all .Partial = .ok (.Ok (), self2) ∧
      self2.clique = some c2 ∧ c2.defs.val.length = 2 ∧ c2.all.val.length = 3 ∧
      SessionCoreWF self2 ∧
      -- 5. Interruption at progress 2: lookup safety (`next = n2`), zero publication, `.Err` under `hfmt`
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        c2.all (alloc.vec.Vec.len c2.defs) = .ok n2 ∧
      Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
        self2.env.names (UScalar.cast .Usize n2) = .ok disp2 ∧
      (∀ r s', Kernel.parse.Input.record self2 vOther = .ok (r, s') →
        (∃ err, r = .Err err) ∧ s' = self2) ∧
      (∀ a2 msg, interruptedCliqueFmtArgs disp2 = .ok a2 →
        alloc.fmt.format a2 = .ok msg →
        ∃ err, Kernel.parse.Input.record self2 vOther = .ok (.Err err, self2)) ∧
      -- 6. Completion postcondition (`2 → 3`) for any normal `.ok (r3, self3)` return (including
      --    inner `Err`): clears `clique := none`, preserves `SessionCoreWF`, `clique_complete =
      --    .ok (.Ok ())`, and `record` (and `commit_inner` when `self.env.written = none`)
      --    concretely reject `vOther` (no `hfmt`). Does not construct a returning third call, a
      --    successfully installed clique, or a full stream witness.
      (∀ r3 self3, Kernel.parse.Input.clique_member self2 d2 all .Partial = .ok (r3, self3) →
        self3.clique = none ∧
        SessionCoreWF self3 ∧
        Kernel.parse.Input.clique_complete self3 = .ok (.Ok ()) ∧
        (∃ err, Kernel.parse.Input.record self3 vOther = .ok (.Err err, self3)) ∧
        (self.env.written = none →
          ∃ err, Kernel.parse.Input.commit_inner self3 (.Other vOther) = .ok (.Err err, self3))) := by
  have hall_len : all.val.length = 3 := by rw [hall]; rfl
  obtain ⟨md0, defs1, hdefs1, hstep1⟩ :=
    clique_member_create_step w64 (all := all) (safety := .Partial)
      hcl0 (by omega) hk0 (by simp [hall, hn0]) (fun h => by cases h)
  let c1 : Kernel.parse.Clique := { all, safety := .Partial, defs := defs1 }
  let self1 : Kernel.parse.Input := { self with clique := some c1 }
  have hall_bnd : ∀ n ∈ all.val, n.val < sessionArenaLen self.env.names :=
    parse_input_constant_names_bounded w64 hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2.1 hcn
  have ⟨hwf1, hwr1⟩ :=
    parse_input_clique_member_session_wf hwf (fun _ => ⟨by omega, hall_bnd⟩) hstep1
  have hk_def : kOther ≠ "def" := fun h => hk_unhandled (by simp [h])
  obtain ⟨next1, disp1, hidx1, hdisp1, _, hnorm1, hfmt1⟩ :=
    parse_input_record_interrupted_clique_exact w64 hwf1 hroot (self := self1) rfl hobj hk_def
  have hnext1_eq : next1 = n1 := by
    have h1 := vec_index_usize_ok c1.all (alloc.vec.Vec.len c1.defs) (by simp [c1, hdefs1, hall_len])
    rw [h1] at hidx1
    have := Result.ok_injective hidx1
    subst this
    simp [c1, hdefs1, hall]
  rw [hnext1_eq] at hidx1 hdisp1
  obtain ⟨errMis, herrMis⟩ :=
    clique_member_safety_mismatch_resets (self := self1) (clique := c1) (d := d1) (safety := .Unsafe)
      rfl (by simp [c1, hdefs1, hall_len]) (by simp [c1, hdefs1, hall, hn1])
      (Or.inr (Or.inl ⟨rfl, fun h => by cases h⟩))
  obtain ⟨md1, defs2, hdefs2, hstep2⟩ :=
    clique_member_progress_step w64 (self := self1) (clique := c1) rfl
      (by simp [c1, hdefs1, hall_len]) hk1 (by simp [c1, hdefs1, hall, hn1]) (fun h => by cases h)
  let c2 : Kernel.parse.Clique := { c1 with defs := defs2 }
  let self2 : Kernel.parse.Input := { self1 with clique := some c2 }
  have ⟨hwf2, hwr2⟩ :=
    parse_input_clique_member_session_wf hwf1 (fun hnone => by cases hnone) hstep2
  obtain ⟨next2, disp2, hidx2, hdisp2, _, hnorm2, hfmt2⟩ :=
    parse_input_record_interrupted_clique_exact w64 hwf2 hroot (self := self2) rfl hobj hk_def
  have hnext2_eq : next2 = n2 := by
    have h2 := vec_index_usize_ok c2.all (alloc.vec.Vec.len c2.defs)
      (by simp [c2, c1, hdefs2, hdefs1, hall_len])
    rw [h2] at hidx2
    have := Result.ok_injective hidx2
    subst this
    simp [c2, c1, hdefs2, hdefs1, hall]
  rw [hnext2_eq] at hidx2 hdisp2
  refine ⟨self1, self2, c1, c2, disp1, disp2, errMis,
    hstep1, rfl, by change defs1.val.length = 1; rw [hdefs1]; rfl, hall_len, hwf1,
    hidx1, hdisp1, hnorm1, hfmt1, herrMis,
    hstep2, rfl, by change defs2.val.length = 2; rw [hdefs2, hdefs1]; rfl, hall_len, hwf2,
    hidx2, hdisp2, hnorm2, hfmt2, ?_⟩
  intro r3 self3 hstep3
  have ⟨hwf3, hwr3⟩ :=
    parse_input_clique_member_session_wf hwf2 (fun hnone => by cases hnone) hstep3
  obtain ⟨md2, defs3, _, hdel⟩ :=
    clique_member_complete_delegates w64 (self := self2) (clique := c2) rfl
      (by simp [c2, c1, hdefs2, hdefs1, hall_len]) hk2 (by simp [c2, c1, hdefs2, hdefs1, hall, hn2])
      (fun h => by cases h)
  rw [hdel] at hstep3
  have hcl3 : self3.clique = none :=
    mutual_definition_block_preserves_no_clique
      (self := { self2 with clique := none }) rfl hstep3
  have hcc3 := (session_core_wf_clique_complete_spec w64 hwf3).1 hcl3
  have hnot_handled : NotHandledDeclarationTag vOther := by
    intro k' w' hobj' hmem
    have hget1 := json_value_get_object_toStr w64 hobj k'
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [u32_max_eq_cb]; decide))
    have hget2 := json_value_get_object_toStr w64 hobj' k'
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [u32_max_eq_cb]; decide))
    have hk_ne : kOther ≠ k' := fun h => hk_unhandled (h ▸ hmem)
    simp [hk_ne] at hget1
    simp at hget2
    rw [hget1] at hget2
    cases Result.ok_injective hget2
  have hrec3 :=
    (parse_input_record_unhandled_other_of_utf8 w64 hwf3 hutf8 hdec hnot_handled).2.1
      (Or.inr (Or.inl hcl3))
  have hci3 : self.env.written = none →
      ∃ err, Kernel.parse.Input.commit_inner self3 (.Other vOther) = .ok (.Err err, self3) := by
    intro hwr0
    have hwr3' : self3.env.written = none := hwr3 (hwr2 (hwr1 hwr0))
    obtain ⟨err, hci, _⟩ :=
      (parse_input_commit_unhandled_other_of_utf8 w64 hwf3 hutf8 hdec hnot_handled).2.2.1
        hwr3' (Or.inr (Or.inl hcl3))
    exact ⟨err, hci⟩
  exact ⟨hcl3, hwf3, hcc3, hrec3, hci3⟩

end LeapRefinement.Reader
