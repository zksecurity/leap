module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.SessionCore
public import LeapRefinement.Reader.SessionDecl
public import LeapRefinement.Reader.SessionNameIntern
public import LeapRefinement.Reader.SessionViewBounds
public import LeapRefinement.Reader.SessionInputBacking

/-!
# Inductive Preservation and Unconditional Record / Commit / General-Line Preservation on `SessionCoreWF`

Proves normal-return preservation of `SessionCoreWF` directly against the extracted `Kernel.Funs`
bodies across the remaining environment name-rewriting mutators (`env.Environment.replace_prefix`,
`env.Environment.append_after`) and the full `inductive.add` pipeline (including nested inductive
rewriting, auxiliary generation, restoration, supplied recursor verification, metadata installation,
and JSON decoding), and discharges the inductive premise in `SessionDecl` to establish unconditional
normal-return preservation across `parse.Input.record`, `parse.Input.commit_inner`,
`parse.Input.commit`, and `parse.Input.general_line`:

- **Environment name-rewriting mutators (`env_replace_prefix_session_wf`,
  `env_append_after_session_wf`)**: preserve `SessionArenaWF` on `env.names` and `env.name_keys`,
  monotonicity of `sessionArenaLen env.names`, lockstep `sessionArenaLen env.name_keys =
  sessionArenaLen env.names`, `SessionMapValuesBounded env.name_intern`,
  `OptionCompactNameInternWF env.compact_name_intern`, and exact equality of `env.written`.
- **Full inductive pipeline (`inductive_add_session_wf`)**: preserves `SessionCoreWF`, leaves
  `self.clique` unchanged, and preserves `self.env.written = none → self'.env.written = none`
  across all ordinary, mutual, and nested inductive paths (including error returns).
- **Unconditional record, commit, and general-line preservation**:
  `parse_input_record_session_wf`, `parse_input_commit_inner_session_wf`,
  `parse_input_commit_session_wf`, and `parse_input_general_line_session_wf` preserve
  `SessionCoreWF` and `self.env.written = none → self'.env.written = none` on normal return
  for all records (with no totality claim for `Terms.rewind_nodes` or `check_kept_handles`).
- `inductive_add_typed_pres` preserves the views and both name arena bases on normal return.
  It transports `SessionCoreWF` and `SessionNameInternFrames` under their respective entry
  hypotheses, including when the inner result is an error.

### Scope Outside This Module
- Transaction undo-stack rollback (`checkpoint`, `commit_checkpoint`, `rollback` name-table
  restoration), `parse.views` module-view mutations, `flush`, snapshot-backed inputs
  (`flat = some _`), and whole-session reader-loop transfer.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint

/-! ## Section 1: Core Preservation Predicates and Environment / Input Helpers -/

/-- Exact equality of all fields observed by `SessionCoreWF` and full `views`, plus
`env.written = none` preservation and index-map (`levels`, `exprs`) equality. -/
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

/-- Uniform transition contract on `parse.Input` keeping the core-only projection independent of
copies and interner-frame premises while carrying whole-`views`, arena-`.base`,
`SessionNameInternFrames`, `compact_name_intern = none`, and index-map preservation. -/
private def InputPres (a b : Kernel.parse.Input) : Prop :=
  (SessionCoreWF a →
    SessionCoreWF b ∧ b.clique = a.clique ∧
    (a.env.written = none → b.env.written = none) ∧
    sessionArenaLen a.env.names ≤ sessionArenaLen b.env.names) ∧
  b.views = a.views ∧
  b.env.names.base = a.env.names.base ∧
  b.env.name_keys.base = a.env.name_keys.base ∧
  (∀ niBounds, SessionNameInternFrames a.env.name_intern niBounds →
    SessionNameInternFrames b.env.name_intern niBounds ∧
    (a.env.compact_name_intern = none → b.env.compact_name_intern = none)) ∧
  b.names = a.names ∧
  b.levels = a.levels ∧
  b.exprs = a.exprs

private theorem sessionCoreFrameEq_with_t (a : Kernel.parse.Input) (t : Kernel.term.Terms) :
    SessionCoreFrameEq a { a with t } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, rfl, rfl⟩

private theorem inputPres_refl (a : Kernel.parse.Input) : InputPres a a :=
  ⟨fun hwf => ⟨hwf, rfl, id, Nat.le_refl _⟩, rfl, rfl, rfl, fun _ hf => ⟨hf, id⟩, rfl, rfl, rfl⟩

private theorem inputPres_trans {a b c : Kernel.parse.Input}
    (h1 : InputPres a b) (h2 : InputPres b c) : InputPres a c := by
  obtain ⟨hc1, hv1, hbn1, hbk1, hni1, hns1, hlv1, hex1⟩ := h1
  obtain ⟨hc2, hv2, hbn2, hbk2, hni2, hns2, hlv2, hex2⟩ := h2
  refine ⟨?_, hv2.trans hv1, hbn2.trans hbn1, hbk2.trans hbk1, ?_,
    hns2.trans hns1, hlv2.trans hlv1, hex2.trans hex1⟩
  · intro hwf
    obtain ⟨hwf1, hcl1, hwr1, hle1⟩ := hc1 hwf
    obtain ⟨hwf2, hcl2, hwr2, hle2⟩ := hc2 hwf1
    exact ⟨hwf2, hcl2.trans hcl1, fun hw => hwr2 (hwr1 hw), Nat.le_trans hle1 hle2⟩
  · intro niBounds hf
    obtain ⟨hf1, hcn1⟩ := hni1 niBounds hf
    obtain ⟨hf2, hcn2⟩ := hni2 niBounds hf1
    exact ⟨hf2, fun h0 => hcn2 (hcn1 h0)⟩

private theorem inputPres_of_frameEq {a b : Kernel.parse.Input}
    (hfe : SessionCoreFrameEq a b) : InputPres a b := by
  obtain ⟨hcl, hna, hnk, hni, hcni, hns, hviews, hwr, hlv, hex⟩ := hfe
  have hlen : sessionArenaLen b.env.names = sessionArenaLen a.env.names := by
    unfold sessionArenaLen; rw [hna]
  have hlenk : sessionArenaLen b.env.name_keys = sessionArenaLen a.env.name_keys := by
    unfold sessionArenaLen; rw [hnk]
  refine ⟨?_, hviews, congrArg Kernel.verified_arena.Arena.base hna,
    congrArg Kernel.verified_arena.Arena.base hnk,
    fun _ hf => ⟨hni.symm ▸ hf, fun h0 => hcni.trans h0⟩, hns, hlv, hex⟩
  intro hwf
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hwf
  refine ⟨⟨hna ▸ h1, hnk ▸ h2, by rw [hlenk, hlen, h3], hlen.symm ▸ h4, ?_, ?_, ?_, ?_, ?_⟩,
    hcl, hwr, Nat.le_of_eq hlen.symm⟩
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

private theorem inputPres_of_env_step {self : Kernel.parse.Input} {e' : Kernel.env.Environment}
    (hstep :
      SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names →
      SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys →
      sessionArenaLen self.env.name_keys = sessionArenaLen self.env.names →
      0 < sessionArenaLen self.env.names →
      SessionMapValuesBounded self.env.name_intern (sessionArenaLen self.env.names) →
      OptionCompactNameInternWF self.env.compact_name_intern (sessionArenaLen self.env.names) →
      sessionArenaLen self.env.names ≤ sessionArenaLen e'.names ∧
      sessionArenaLen e'.name_keys = sessionArenaLen e'.names ∧
      SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e'.names ∧
      SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord e'.name_keys ∧
      SessionMapValuesBounded e'.name_intern (sessionArenaLen e'.names) ∧
      OptionCompactNameInternWF e'.compact_name_intern (sessionArenaLen e'.names) ∧
      e'.written = self.env.written)
    (hbase : e'.names.base = self.env.names.base ∧ e'.name_keys.base = self.env.name_keys.base)
    (hni_step : ∀ niBounds, SessionNameInternFrames self.env.name_intern niBounds →
      SessionNameInternFrames e'.name_intern niBounds ∧
      (self.env.compact_name_intern = none → e'.compact_name_intern = none)) :
    InputPres self { self with env := e' } := by
  refine ⟨?_, rfl, hbase.1, hbase.2, hni_step, rfl, rfl, rfl⟩
  intro hwf
  obtain ⟨hnames, hkeys, heqLen, hpos, hcl, him, hvis, hni, hcni⟩ := hwf
  obtain ⟨hle, heqLen', hnames', hkeys', hni', hcni', hwr'⟩ :=
    hstep hnames hkeys heqLen hpos hni hcni
  refine ⟨⟨hnames', hkeys', heqLen', Nat.lt_of_lt_of_le hpos hle, ?_, ?_, ?_, hni', hcni'⟩,
    rfl, fun hw => hwr'.trans hw, hle⟩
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

private theorem ite_true_ok {γ : Type _} {t e : Result γ} {y : γ}
    (h : (if (true = true) then t else e) = .ok y) : t = .ok y := by simpa using h

private theorem ite_false_ok {γ : Type _} {t e : Result γ} {y : γ}
    (h : (if (false = true) then t else e) = .ok y) : e = .ok y := by simpa using h

/-- `Kernel.env.Environment.replace_prefix` preserves all environment-level `SessionCoreWF`
components, grows `sessionArenaLen env.names` monotonically, and leaves `env.written` unchanged. -/
theorem env_replace_prefix_session_wf (w64 : System.Platform.numBits = 64)
    {env env' : Kernel.env.Environment} {n old new : Std.U32} {o : Option Std.U32}
    (hnames : SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env.names)
    (hkeys : SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord env.name_keys)
    (heqLen : sessionArenaLen env.name_keys = sessionArenaLen env.names)
    (hpos : 0 < sessionArenaLen env.names)
    (hni : SessionMapValuesBounded env.name_intern (sessionArenaLen env.names))
    (hcni : OptionCompactNameInternWF env.compact_name_intern (sessionArenaLen env.names))
    (h : Kernel.env.Environment.replace_prefix env n old new = .ok (o, env')) :
    sessionArenaLen env.names ≤ sessionArenaLen env'.names ∧
    sessionArenaLen env'.name_keys = sessionArenaLen env'.names ∧
    SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env'.names ∧
    SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord env'.name_keys ∧
    SessionMapValuesBounded env'.name_intern (sessionArenaLen env'.names) ∧
    OptionCompactNameInternWF env'.compact_name_intern (sessionArenaLen env'.names) ∧
    env'.written = env.written := by
  have hgen : ∀ n res,
      Kernel.env.Environment.replace_prefix env n old new = .ok res →
      sessionArenaLen env.names ≤ sessionArenaLen res.2.names ∧
      sessionArenaLen res.2.name_keys = sessionArenaLen res.2.names ∧
      SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord res.2.names ∧
      SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord res.2.name_keys ∧
      SessionMapValuesBounded res.2.name_intern (sessionArenaLen res.2.names) ∧
      OptionCompactNameInternWF res.2.compact_name_intern (sessionArenaLen res.2.names) ∧
      res.2.written = env.written := by
    partial_induct Kernel.env.Environment.replace_prefix
    intro _ ih n res hrep
    dsimp only at hrep
    by_cases hno : n = old
    · rw [ite_eq_left hno] at hrep
      have := Result.ok_injective hrep; subst this
      exact ⟨Nat.le_refl _, heqLen, hnames, hkeys, hni, hcni, rfl⟩
    · rw [ite_eq_right hno] at hrep
      dsimp only [lift] at hrep; rw [Std.bind_ok] at hrep
      obtain ⟨_, _, hrep⟩ := bind_eq_ok hrep
      obtain ⟨nk1, _, hrep⟩ := bind_eq_ok hrep
      cases nk1 with
      | Root =>
        have := Result.ok_injective hrep; subst this
        exact ⟨Nat.le_refl _, heqLen, hnames, hkeys, hni, hcni, rfl⟩
      | Str pre s =>
        obtain ⟨⟨o1, e1⟩, hrec, hrep⟩ := bind_eq_ok hrep
        obtain ⟨hle1, heq1, hna1, hnk1, hni1, hcni1, hwr1⟩ := ih pre (o1, e1) hrec
        cases o1 with
        | none =>
          have := Result.ok_injective hrep; subst this
          exact ⟨hle1, heq1, hna1, hnk1, hni1, hcni1, hwr1⟩
        | some val =>
          obtain ⟨_, _, hrep⟩ := bind_eq_ok hrep
          obtain ⟨⟨i1, e2⟩, hstr, hrep⟩ := bind_eq_ok hrep
          have := Result.ok_injective hrep; subst this
          obtain ⟨_, hle2, heq2, hna2, hnk2, hni2, hcni2, hwr2⟩ :=
            env_str_name_session_wf w64 hna1 hnk1 heq1 (Nat.lt_of_lt_of_le hpos hle1) hni1 hcni1 hstr
          exact ⟨Nat.le_trans hle1 hle2, heq2, hna2, hnk2, hni2, hcni2, hwr2.trans hwr1⟩
      | Num pre i1 =>
        obtain ⟨⟨o1, e1⟩, hrec, hrep⟩ := bind_eq_ok hrep
        obtain ⟨hle1, heq1, hna1, hnk1, hni1, hcni1, hwr1⟩ := ih pre (o1, e1) hrec
        cases o1 with
        | none =>
          have := Result.ok_injective hrep; subst this
          exact ⟨hle1, heq1, hna1, hnk1, hni1, hcni1, hwr1⟩
        | some val =>
          obtain ⟨⟨i2, e2⟩, hnum, hrep⟩ := bind_eq_ok hrep
          have := Result.ok_injective hrep; subst this
          obtain ⟨_, hle2, heq2, hna2, hnk2, hni2, hcni2, hwr2⟩ :=
            env_num_name_session_wf w64 hna1 hnk1 heq1 (Nat.lt_of_lt_of_le hpos hle1) hni1 hcni1 hnum
          exact ⟨Nat.le_trans hle1 hle2, heq2, hna2, hnk2, hni2, hcni2, hwr2.trans hwr1⟩
  exact hgen n (o, env') h

/-- `Kernel.env.Environment.append_after` preserves all environment-level `SessionCoreWF`
components, grows `sessionArenaLen env.names` monotonically, and leaves `env.written` unchanged. -/
theorem env_append_after_session_wf (w64 : System.Platform.numBits = 64)
    {env env' : Kernel.env.Environment} {n out : Std.U32} {suffix : Str}
    (hnames : SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env.names)
    (hkeys : SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord env.name_keys)
    (heqLen : sessionArenaLen env.name_keys = sessionArenaLen env.names)
    (hpos : 0 < sessionArenaLen env.names)
    (hni : SessionMapValuesBounded env.name_intern (sessionArenaLen env.names))
    (hcni : OptionCompactNameInternWF env.compact_name_intern (sessionArenaLen env.names))
    (h : Kernel.env.Environment.append_after env n suffix = .ok (out, env')) :
    sessionArenaLen env.names ≤ sessionArenaLen env'.names ∧
    sessionArenaLen env'.name_keys = sessionArenaLen env'.names ∧
    SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env'.names ∧
    SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord env'.name_keys ∧
    SessionMapValuesBounded env'.name_intern (sessionArenaLen env'.names) ∧
    OptionCompactNameInternWF env'.compact_name_intern (sessionArenaLen env'.names) ∧
    env'.written = env.written := by
  unfold Kernel.env.Environment.append_after at h
  obtain ⟨tail, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨base, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨nk2, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨e1, out0⟩, hstep1, h⟩ := bind_eq_ok h
  have he1 :
      sessionArenaLen env.names ≤ sessionArenaLen e1.names ∧
      sessionArenaLen e1.name_keys = sessionArenaLen e1.names ∧
      SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e1.names ∧
      SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord e1.name_keys ∧
      SessionMapValuesBounded e1.name_intern (sessionArenaLen e1.names) ∧
      OptionCompactNameInternWF e1.compact_name_intern (sessionArenaLen e1.names) ∧
      e1.written = env.written := by
    cases nk2 with
    | Str pre s =>
      dsimp only [lift] at hstep1; rw [Std.bind_ok] at hstep1
      obtain ⟨_, _, hstep1⟩ := bind_eq_ok hstep1
      obtain ⟨_, _, hstep1⟩ := bind_eq_ok hstep1
      rw [Std.bind_ok] at hstep1
      obtain ⟨_, _, hstep1⟩ := bind_eq_ok hstep1
      rw [Std.bind_ok] at hstep1
      obtain ⟨_, _, hstep1⟩ := bind_eq_ok hstep1
      obtain ⟨_, _, hstep1⟩ := bind_eq_ok hstep1
      obtain ⟨_, _, hstep1⟩ := bind_eq_ok hstep1
      obtain ⟨⟨out1, e2⟩, hstr, hstep1⟩ := bind_eq_ok hstep1
      have := Prod.mk.inj (Result.ok_injective hstep1); cases this.1
      obtain ⟨_, hle, heq, hna, hnk, hni1, hcni1, hwr1⟩ :=
        env_str_name_session_wf w64 hnames hkeys heqLen hpos hni hcni hstr
      exact ⟨hle, heq, hna, hnk, hni1, hcni1, hwr1⟩
    | Root =>
      obtain ⟨⟨out1, e2⟩, hstr, hstep1⟩ := bind_eq_ok hstep1
      have := Prod.mk.inj (Result.ok_injective hstep1); cases this.1
      obtain ⟨_, hle, heq, hna, hnk, hni1, hcni1, hwr1⟩ :=
        env_str_name_session_wf w64 hnames hkeys heqLen hpos hni hcni hstr
      exact ⟨hle, heq, hna, hnk, hni1, hcni1, hwr1⟩
    | Num _ _ =>
      obtain ⟨⟨out1, e2⟩, hstr, hstep1⟩ := bind_eq_ok hstep1
      have := Prod.mk.inj (Result.ok_injective hstep1); cases this.1
      obtain ⟨_, hle, heq, hna, hnk, hni1, hcni1, hwr1⟩ :=
        env_str_name_session_wf w64 hnames hkeys heqLen hpos hni hcni hstr
      exact ⟨hle, heq, hna, hnk, hni1, hcni1, hwr1⟩
  obtain ⟨hle1, heq1, hna1, hnk1, hni1, hcni1, hwr1⟩ := he1
  change (if base = n then _ else _) = _ at h
  by_cases hbn : base = n
  · rw [ite_eq_left hbn] at h
    have := Prod.mk.inj (Result.ok_injective h); cases this.2
    exact ⟨hle1, heq1, hna1, hnk1, hni1, hcni1, hwr1⟩
  · rw [ite_eq_right hbn] at h
    by_cases htn : tail = n
    · rw [ite_eq_left htn] at h
      have := Prod.mk.inj (Result.ok_injective h); cases this.2
      exact ⟨hle1, heq1, hna1, hnk1, hni1, hcni1, hwr1⟩
    · rw [ite_eq_right htn] at h
      obtain ⟨⟨o1, e2⟩, hrep, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      have := Prod.mk.inj (Result.ok_injective h); cases this.2
      obtain ⟨hle2, heq2, hna2, hnk2, hni2, hcni2, hwr2⟩ :=
        env_replace_prefix_session_wf w64 hna1 hnk1 heq1 (Nat.lt_of_lt_of_le hpos hle1) hni1 hcni1 hrep
      exact ⟨Nat.le_trans hle1 hle2, heq2, hna2, hnk2, hni2, hcni2, hwr2.trans hwr1⟩

private theorem env_decls_mut_frameEq {e : Kernel.env.Environment}
    {m : Kernel.storage.Map Std.U32 (alloc.sync.Arc Kernel.env.Decl)}
    {back : Kernel.storage.Map Std.U32 (alloc.sync.Arc Kernel.env.Decl) → Kernel.env.Environment}
    (hdm : Kernel.env.Environment.decls_mut e = .ok (m, back)) (m1) :
    (back m1).names = e.names ∧ (back m1).name_keys = e.name_keys ∧
    (back m1).name_intern = e.name_intern ∧
    (back m1).compact_name_intern = e.compact_name_intern ∧
    (back m1).written = e.written := by
  unfold Kernel.env.Environment.decls_mut at hdm
  obtain ⟨⟨_, _⟩, _, hdm⟩ := bind_eq_ok hdm
  obtain ⟨⟨_, _⟩, _, hdm⟩ := bind_eq_ok hdm
  have := Result.ok_injective hdm; cases this; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem env_put_frameEq {e1 e2 : Kernel.env.Environment}
    {d : alloc.sync.Arc Kernel.env.Decl}
    (hput : Kernel.env.Environment.put e1 d = .ok e2) :
    e2.names = e1.names ∧ e2.name_keys = e1.name_keys ∧
    e2.name_intern = e1.name_intern ∧ e2.compact_name_intern = e1.compact_name_intern ∧
    (e1.written = none → e2.written = none) := by
  unfold Kernel.env.Environment.put at hput
  cases hw : e1.written with
  | none =>
    rw [hw] at hput
    obtain ⟨⟨m, back⟩, hdm, hput⟩ := bind_eq_ok hput
    obtain ⟨_, _, hput⟩ := bind_eq_ok hput
    obtain ⟨m1, _, hput⟩ := bind_eq_ok hput
    have heq := Result.ok_injective hput; subst heq
    have h := env_decls_mut_frameEq hdm m1
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ => h.2.2.2.2.trans hw⟩
  | some written =>
    rw [hw] at hput
    obtain ⟨_, _, hput⟩ := bind_eq_ok hput
    obtain ⟨written1, _, hput⟩ := bind_eq_ok hput
    obtain ⟨⟨m, back⟩, hdm, hput⟩ := bind_eq_ok hput
    obtain ⟨_, _, hput⟩ := bind_eq_ok hput
    obtain ⟨m1, _, hput⟩ := bind_eq_ok hput
    have heq := Result.ok_injective hput; subst heq
    have h := env_decls_mut_frameEq hdm m1
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun hnone => by cases hnone⟩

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

private theorem env_save_decls_frameEq {e e' : Kernel.env.Environment} {saved : Kernel.env.SavedDecls}
    (h : Kernel.env.Environment.save_decls e = .ok (saved, e')) :
    e'.names = e.names ∧ e'.name_keys = e.name_keys ∧
    e'.name_intern = e.name_intern ∧ e'.compact_name_intern = e.compact_name_intern ∧
    e'.written = e.written := by
  unfold Kernel.env.Environment.save_decls at h
  obtain ⟨⟨o, back⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have := Prod.mk.inj (Result.ok_injective h); cases this.2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | some _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have := Prod.mk.inj (Result.ok_injective h); cases this.2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem env_restore_decls_frameEq {e e' : Kernel.env.Environment} {saved : Kernel.env.SavedDecls}
    (h : Kernel.env.Environment.restore_decls e saved = .ok e') :
    e'.names = e.names ∧ e'.name_keys = e.name_keys ∧
    e'.name_intern = e.name_intern ∧ e'.compact_name_intern = e.compact_name_intern ∧
    e'.written = e.written := by
  unfold Kernel.env.Environment.restore_decls at h
  cases hm : saved.map with
  | none =>
    rw [hm] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have := Result.ok_injective h; subst this; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | some _ =>
    rw [hm] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have := Result.ok_injective h; subst this; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem env_discard_decls_frameEq {e e' : Kernel.env.Environment} {saved : Kernel.env.SavedDecls}
    (h : Kernel.env.Environment.discard_decls e saved = .ok e') :
    e'.names = e.names ∧ e'.name_keys = e.name_keys ∧
    e'.name_intern = e.name_intern ∧ e'.compact_name_intern = e.compact_name_intern ∧
    e'.written = e.written := by
  unfold Kernel.env.Environment.discard_decls at h
  cases hm : saved.map with
  | none =>
    rw [hm] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have := Result.ok_injective h; subst this; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | some _ =>
    rw [hm] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have := Result.ok_injective h; subst this; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem return_package_verdicts_frameEq {self self' : Kernel.parse.Input}
    {store : Kernel.nbe.Store}
    (h : Kernel.parse.Input.return_package_verdicts self store = .ok self') :
    SessionCoreFrameEq self self' := by
  unfold Kernel.parse.Input.return_package_verdicts at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _

private theorem take_package_store_frameEq {self self' : Kernel.parse.Input}
    {store : Kernel.nbe.Store}
    (h : Kernel.parse.Input.take_package_store self = .ok (store, self')) :
    SessionCoreFrameEq self self' := by
  unfold Kernel.parse.Input.take_package_store at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  have := Prod.mk.inj (Result.ok_injective h); cases this.2; exact sessionCoreFrameEq_refl _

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

private theorem check_string_literals_loop_frameEq (i : Kernel.parse.Input) :
    ∀ ret seen res,
      Kernel.parse.Input.check_string_literals_loop ret i seen = .ok res →
      match res with
      | .inl i' => SessionCoreFrameEq i i'
      | .inr (_, i') => SessionCoreFrameEq i i' := by
  partial_induct Kernel.parse.Input.check_string_literals_loop
  intro _ ih ret seen res hloop
  dsimp only at hloop
  obtain ⟨⟨o, ret1⟩, _, hloop⟩ := bind_eq_ok hloop
  cases o with
  | none =>
    have := Result.ok_injective hloop; subst this; exact sessionCoreFrameEq_refl _
  | some e =>
    obtain ⟨⟨b, seen1⟩, _, hloop⟩ := bind_eq_ok hloop
    cases b with
    | false =>
      replace hloop := ite_false_ok hloop
      exact ih ret1 seen1 res hloop
    | true =>
      replace hloop := ite_true_ok hloop
      obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
      obtain ⟨nv, _, hloop⟩ := bind_eq_ok hloop
      obtain ⟨s1, hs1, hloop⟩ := bind_eq_ok hloop
      have hs1_p : match s1 with
          | .inl _ => True
          | .inr (.inl _) => True
          | .inr (.inr (_, self')) => SessionCoreFrameEq i self' := by
        cases nv with
        | App _ _ => have := Result.ok_injective hs1; subst this; trivial
        | Lam _ _ => have := Result.ok_injective hs1; subst this; trivial
        | Pi _ _ => have := Result.ok_injective hs1; subst this; trivial
        | Let _ _ _ =>
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          have := Result.ok_injective hs1; subst this; trivial
        | Proj _ _ _ =>
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          have := Result.ok_injective hs1; subst this; trivial
        | Str =>
          obtain ⟨⟨r, self1⟩, hsup, hs1⟩ := bind_eq_ok hs1
          have := Result.ok_injective hs1; subst this
          exact string_literal_support_frameEq hsup
        | Bound _ => have := Result.ok_injective hs1; subst this; trivial
        | Free _ => have := Result.ok_injective hs1; subst this; trivial
        | «Sort» _ => have := Result.ok_injective hs1; subst this; trivial
        | Const _ _ => have := Result.ok_injective hs1; subst this; trivial
        | Nat => have := Result.ok_injective hs1; subst this; trivial
      obtain ⟨s2, hs2, hloop⟩ := bind_eq_ok hloop
      have hs2_p : match s2 with
          | .inl _ => True
          | .inr (_, self') => SessionCoreFrameEq i self' := by
        cases s1 with
        | inl t =>
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          have := Result.ok_injective hs2; subst this; trivial
        | inr s3 =>
          have := Result.ok_injective hs2; subst this
          cases s3 with
          | inl _ => trivial
          | inr _ => exact hs1_p
      cases s2 with
      | inl p => exact ih p.2 p.1 res hloop
      | inr p =>
        have := Result.ok_injective hloop; subst this; exact hs2_p

private theorem check_string_literals_frameEq {self self' : Kernel.parse.Input} {root : Std.U32}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.check_string_literals self root = .ok (r, self')) :
    SessionCoreFrameEq self self' := by
  unfold Kernel.parse.Input.check_string_literals at h
  cases hsp : self.string_package with
  | true =>
    rw [hsp, ite_eq_left rfl] at h
    have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
  | false =>
    rw [hsp, ite_eq_right Bool.false_ne_true] at h
    obtain ⟨seen, _, h⟩ := bind_eq_ok h
    dsimp only [lift] at h; rw [Std.bind_ok] at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hsp := check_string_literals_loop_frameEq _ _ _ _ hs
    cases s with
    | inl i1 => have := Result.ok_injective h; cases this; exact hsp
    | inr p => have := Result.ok_injective h; cases this; exact hsp

/-! ## Section 2: Inductive Metadata, Declarations, Rules, and Generation Helpers -/

private theorem inductive_replace_frameEq {input input' : Kernel.parse.Input} {d : Kernel.env.Decl}
    (h : Kernel.inductive.replace input d = .ok input') :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.replace at h
  dsimp only [lift] at h; rw [Std.bind_ok] at h
  obtain ⟨e, hput, h⟩ := bind_eq_ok h
  have := Result.ok_injective h; subst this
  have hp := env_put_frameEq hput
  exact ⟨rfl, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, rfl, rfl, hp.2.2.2.2, rfl, rfl⟩

private theorem install_inductive_metadata_loop_frameEq
    (recursive reflexive : Bool) (nested : Std.Usize) (result : Std.U32) :
    ∀ iter input input',
      Kernel.inductive.install_inductive_metadata_loop iter input recursive reflexive nested result =
        .ok input' →
      SessionCoreFrameEq input input' := by
  partial_induct Kernel.inductive.install_inductive_metadata_loop
  intro _ ih iter input input' h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
  | some p =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    dsimp only [lift] at h; rw [Std.bind_ok] at h
    obtain ⟨input1, hrep, h⟩ := bind_eq_ok h
    exact sessionCoreFrameEq_trans (inductive_replace_frameEq hrep) (ih iter1 input1 input' h)

private theorem install_inductive_metadata_frameEq {input input' : Kernel.parse.Input}
    {inds : Slice Kernel.inductive.Ind} {recursive reflexive : Bool}
    {nested : Std.Usize} {result : Std.U32} {index_levels : Slice Std.U32}
    (h : Kernel.inductive.install_inductive_metadata input inds recursive reflexive nested result
      index_levels = .ok input') :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.install_inductive_metadata at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨iter, _, h⟩ := bind_eq_ok h
  exact install_inductive_metadata_loop_frameEq _ _ _ _ _ _ _ h

private theorem inductive_declare_loop_frameEq :
    ∀ iter input res,
      Kernel.inductive.declare_loop iter input = .ok res →
      SessionCoreFrameEq input res.2 := by
  partial_induct Kernel.inductive.declare_loop
  intro _ ih iter input res h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
  | some d =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, input1⟩, hins, h⟩ := bind_eq_ok h
    have h1 := insert_decl_frameEq hins
    cases r with
    | Ok _ => exact sessionCoreFrameEq_trans h1 (ih iter1 input1 res h)
    | Err _ => have := Result.ok_injective h; subst this; exact h1

private theorem inductive_declare_frameEq {input input' : Kernel.parse.Input}
    {decls : Slice Kernel.env.Decl}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.declare input decls = .ok (r, input')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.declare at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact inductive_declare_loop_frameEq _ _ _ h

private theorem inductive_declare_constructors_loop_frameEq (np : Std.Usize) :
    ∀ iter input res,
      Kernel.inductive.declare_constructors_loop iter input np = .ok res →
      SessionCoreFrameEq input res.2 := by
  partial_induct Kernel.inductive.declare_constructors_loop
  intro _ ih iter input res h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
  | some c =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, input1⟩, hins, h⟩ := bind_eq_ok h
    have h1 := insert_decl_frameEq hins
    cases r with
    | Ok _ => exact sessionCoreFrameEq_trans h1 (ih iter1 input1 res h)
    | Err _ => have := Result.ok_injective h; subst this; exact h1

private theorem inductive_declare_constructors_frameEq {input input' : Kernel.parse.Input}
    {ctors : Slice Kernel.inductive.Ctor} {np : Std.Usize}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.declare_constructors input ctors np = .ok (r, input')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.declare_constructors at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact inductive_declare_constructors_loop_frameEq _ _ _ _ h

private theorem inductive_check_recursor_rules_frameEq {input input' : Kernel.parse.Input}
    {config : Kernel.limits.Config} {checks checks' : Kernel.nbe.Store} {d : Kernel.env.Decl}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.check_recursor_rules input config checks d = .ok (r, input', checks')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.check_recursor_rules at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  dsimp only [lift] at h; rw [Std.bind_ok] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _

private theorem inductive_check_computation_rules_loop_frameEq (config : Kernel.limits.Config) :
    ∀ iter input checks res,
      Kernel.inductive.check_computation_rules_loop iter input config checks = .ok res →
      SessionCoreFrameEq input res.2.1 := by
  partial_induct Kernel.inductive.check_computation_rules_loop
  intro _ ih iter input checks res h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
  | some d =>
    obtain ⟨⟨r, input1, checks1⟩, hcr, h⟩ := bind_eq_ok h
    have h1 := inductive_check_recursor_rules_frameEq hcr
    cases r with
    | Ok _ => exact sessionCoreFrameEq_trans h1 (ih iter1 input1 checks1 res h)
    | Err _ => have := Result.ok_injective h; subst this; exact h1

private theorem inductive_check_computation_rules_frameEq {input input' : Kernel.parse.Input}
    {config : Kernel.limits.Config} {checks checks' : Kernel.nbe.Store}
    {recs : Slice Kernel.env.Decl}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.check_computation_rules input config checks recs = .ok (r, input', checks')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.check_computation_rules at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact inductive_check_computation_rules_loop_frameEq _ _ _ _ _ h

private theorem inductive_install_rules_loop_frameEq :
    ∀ iter input input',
      Kernel.inductive.install_rules_loop iter input = .ok input' →
      SessionCoreFrameEq input input' := by
  partial_induct Kernel.inductive.install_rules_loop
  intro _ ih iter input input' h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
  | some d =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨input1, hrep, h⟩ := bind_eq_ok h
    exact sessionCoreFrameEq_trans (inductive_replace_frameEq hrep) (ih iter1 input1 input' h)

private theorem inductive_install_rules_frameEq {input input' : Kernel.parse.Input}
    {checks checks' : Kernel.nbe.Store} {recs : Slice Kernel.env.Decl}
    (h : Kernel.inductive.install_rules input checks recs = .ok (input', checks')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.install_rules at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨input1, hloop, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  have := Prod.mk.inj (Result.ok_injective h); cases this.1
  exact inductive_install_rules_loop_frameEq _ _ _ hloop

private theorem inductive_fresh_universe_session_wf (w64 : System.Platform.numBits = 64)
    {env env' : Kernel.env.Environment} {ps : Slice Std.U32} {n : Std.U32}
    (hnames : SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env.names)
    (hkeys : SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord env.name_keys)
    (heqLen : sessionArenaLen env.name_keys = sessionArenaLen env.names)
    (hpos : 0 < sessionArenaLen env.names)
    (hni : SessionMapValuesBounded env.name_intern (sessionArenaLen env.names))
    (hcni : OptionCompactNameInternWF env.compact_name_intern (sessionArenaLen env.names))
    (h : Kernel.inductive.fresh_universe env ps = .ok (n, env')) :
    sessionArenaLen env.names ≤ sessionArenaLen env'.names ∧
    sessionArenaLen env'.name_keys = sessionArenaLen env'.names ∧
    SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env'.names ∧
    SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord env'.name_keys ∧
    SessionMapValuesBounded env'.name_intern (sessionArenaLen env'.names) ∧
    OptionCompactNameInternWF env'.compact_name_intern (sessionArenaLen env'.names) ∧
    env'.written = env.written := by
  unfold Kernel.inductive.fresh_universe at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact env_name_session_wf w64 hnames hkeys heqLen hpos hni hcni h

private theorem inductive_fresh_universe_extra
    {env env' : Kernel.env.Environment} {ps : Slice Std.U32} {n : Std.U32}
    (h : Kernel.inductive.fresh_universe env ps = .ok (n, env')) :
    (env'.names.base = env.names.base ∧ env'.name_keys.base = env.name_keys.base) ∧
    (∀ niBounds, SessionNameInternFrames env.name_intern niBounds →
      SessionNameInternFrames env'.name_intern niBounds ∧
      (env.compact_name_intern = none → env'.compact_name_intern = none)) := by
  unfold Kernel.inductive.fresh_universe at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact ⟨env_name_arena_base_eq h, fun _ hf =>
    let r := env_name_name_intern_frames hf h; ⟨r.1, r.2.1⟩⟩

private theorem declare_checked_inductives_loop_frameEq
    (inds : Slice Kernel.inductive.Ind) (ctors : Slice Kernel.inductive.Ctor)
    (names : Slice Std.U32) :
    ∀ iter input recursive result res,
      Kernel.inductive.declare_checked_inductives_loop inds ctors names iter input recursive result =
        .ok res →
      match res with
      | .inl input' => SessionCoreFrameEq input input'
      | .inr (_, input') => SessionCoreFrameEq input input' := by
  partial_induct Kernel.inductive.declare_checked_inductives_loop
  intro _ ih iter input recursive result res h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
  | some p =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hs_p : match s with
        | .inl (_, input1) => SessionCoreFrameEq input input1
        | .inr (input1, _, _, _) => SessionCoreFrameEq input input1 := by
      cases b with
      | true =>
        replace hs := ite_true_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        have := Result.ok_injective hs; subst this; exact sessionCoreFrameEq_refl _
      | false =>
        replace hs := ite_false_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        dsimp only [lift] at hs; rw [Std.bind_ok] at hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨⟨r, input1⟩, hins, hs⟩ := bind_eq_ok hs
        have h1 := insert_decl_frameEq hins
        cases r with
        | Ok _ => have := Result.ok_injective hs; subst this; exact h1
        | Err _ => have := Result.ok_injective hs; subst this; exact h1
    cases s with
    | inl p1 => have := Result.ok_injective h; subst this; exact hs_p
    | inr t =>
      rcases t with ⟨input1, r1, res1, iter2⟩
      have hrec := ih iter2 input1 r1 res1 res h
      cases res with
      | inl _ => exact sessionCoreFrameEq_trans hs_p hrec
      | inr _ => exact sessionCoreFrameEq_trans hs_p hrec

private theorem declare_checked_inductives_frameEq {input input' : Kernel.parse.Input}
    {inds : Slice Kernel.inductive.Ind} {ctors : Slice Kernel.inductive.Ctor}
    {names : Slice Std.U32} {recursive : Bool} {result : Std.U32}
    {index_levels : Slice Std.U32}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.declare_checked_inductives input inds ctors names recursive result
      index_levels = .ok (r, input')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.declare_checked_inductives at h
  dsimp only [lift] at h; rw [Std.bind_ok] at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  by_cases hb : (core.option.Option.is_none o) = true
  · rw [ite_eq_left hb] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
  · rw [ite_eq_right hb] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hp := declare_checked_inductives_loop_frameEq _ _ _ _ _ _ _ _ hs
    cases s with
    | inl _ => have := Result.ok_injective h; cases this; exact hp
    | inr _ => have := Result.ok_injective h; cases this; exact hp

private theorem inductive_generate_inner_tail_frameEq
    {input3 input' : Kernel.parse.Input} {config : Kernel.limits.Config}
    {checks3 checks' : Kernel.nbe.Store} {inds : Slice Kernel.inductive.Ind}
    {ctors : Slice Kernel.inductive.Ctor} {recnames : Slice Std.U32}
    {recps1 levels index_levels : alloc.vec.Vec Std.U32}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (Std.U32 × Std.Usize)))}
    {unsafe_ recursive reflexive k : Bool} {result1 elim : Std.U32}
    {r : core.result.Result
      (alloc.vec.Vec Kernel.env.Decl × Bool × Bool × Std.U32 × alloc.vec.Vec Std.U32)
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h :
      (do
        let context3 ← Kernel.parse.views.Input.context input3
        let c6 ← lift (alloc.sync.Arc.deref context3)
        let (store3, _) ← Kernel.parse.Input.stage_store input3 checks3 c6
        let (t7, _) ←
          core.mem.take Kernel.term.Terms.Insts.CoreDefaultDefault input3.t
        let c7 ← lift (alloc.sync.Arc.deref context3)
        let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU32 recps1
        let ck7 ←
          Kernel.check.Checker.with_safety config t7 input3.env c7 store3 v3
            unsafe_
        let s10 := alloc.vec.Vec.deref shapes
        let s11 := alloc.vec.Vec.deref recps1
        let s12 := alloc.vec.Vec.deref levels
        let (generated, ck8) ←
          Kernel.inductive.recursor_declarations ck7 inds ctors s10 recnames s11
            s12 k elim
        let (t8, checks4) ← Kernel.check.Checker.into_parts ck8
        match generated with
        | core.result.Result.Ok val3 =>
          let a ← Kernel.parse.views.Input.context { input3 with t := t8 }
          let c8 ← lift (alloc.sync.Arc.deref a)
          let known ← Kernel.synthetic.Context.impl.known c8
          let s13 := alloc.vec.Vec.deref val3
          let r2 ←
            Kernel.inductive.dependencies.check { input3 with t := t8 } known inds
              ctors s13
          match r2 with
          | core.result.Result.Ok _ =>
            let s14 := alloc.vec.Vec.deref val3
            let v4 ← Kernel.inductive.without_rules s14
            let s15 := alloc.vec.Vec.deref v4
            let (r3, input4) ←
              Kernel.inductive.declare { input3 with t := t8 } s15
            match r3 with
            | core.result.Result.Ok _ =>
              let s16 := alloc.vec.Vec.deref val3
              let (r4, input5, checks5) ←
                Kernel.inductive.check_computation_rules input4 config checks4 s16
              match r4 with
              | core.result.Result.Ok _ =>
                let s17 := alloc.vec.Vec.deref val3
                let (input6, checks6) ←
                  Kernel.inductive.install_rules input5 checks5 s17
                _root_.Aeneas.Std.Result.ok (core.result.Result.Ok (val3,
                  recursive, reflexive, result1, index_levels), input6,
                  checks6)
              | core.result.Result.Err e =>
                _root_.Aeneas.Std.Result.ok (core.result.Result.Err e,
                  input5, checks5)
            | core.result.Result.Err e =>
              _root_.Aeneas.Std.Result.ok (core.result.Result.Err e,
                input4, checks4)
          | core.result.Result.Err e =>
            _root_.Aeneas.Std.Result.ok (core.result.Result.Err e,
              { input3 with t := t8 }, checks4)
        | core.result.Result.Err e =>
          _root_.Aeneas.Std.Result.ok (core.result.Result.Err e,
            { input3 with t := t8 }, checks4)) = .ok (r, input', checks')) :
    SessionCoreFrameEq input3 input' := by
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨generated, ck8⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨t8, checks4⟩, _, h⟩
  cases generated with
  | Err _ =>
    have := Result.ok_injective h; cases this
    exact sessionCoreFrameEq_with_t _ _
  | Ok val3 =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨r2, _, h⟩
    cases r2 with
    | Err _ =>
      have := Result.ok_injective h; cases this
      exact sessionCoreFrameEq_with_t _ _
    | Ok _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨⟨r3, input4⟩, hdecl, h⟩
      have hf4 : SessionCoreFrameEq input3 input4 :=
        sessionCoreFrameEq_trans (sessionCoreFrameEq_with_t _ _) (inductive_declare_frameEq hdecl)
      cases r3 with
      | Err _ => have := Result.ok_injective h; cases this; exact hf4
      | Ok _ =>
        rcases bind_eq_ok h with ⟨⟨r4, input5, checks5⟩, hccr, h⟩
        have hf5 : SessionCoreFrameEq input3 input5 :=
          sessionCoreFrameEq_trans hf4 (inductive_check_computation_rules_frameEq hccr)
        cases r4 with
        | Err _ => have := Result.ok_injective h; cases this; exact hf5
        | Ok _ =>
          rcases bind_eq_ok h with ⟨⟨input6, checks6⟩, hir, h⟩
          have := Result.ok_injective h; cases this
          exact sessionCoreFrameEq_trans hf5 (inductive_install_rules_frameEq hir)

private theorem inductive_generate_inner_mid_pres (w64 : System.Platform.numBits = 64)
    {input1 input' : Kernel.parse.Input} {config : Kernel.limits.Config}
    {checks1 checks' : Kernel.nbe.Store} {inds : Slice Kernel.inductive.Ind}
    {ctors : Slice Kernel.inductive.Ctor} {recnames : Slice Std.U32}
    {ps params levels names index_levels : alloc.vec.Vec Std.U32}
    {saved_locals : alloc.vec.Vec (Std.U32 × Option Std.U32)}
    {saved_binders : alloc.vec.Vec (Std.U32 × Std.U32)}
    {i1 i3 : Kernel.inductive.Ind} {recursive : Bool} {result1 : Std.U32}
    {r : core.result.Result
      (alloc.vec.Vec Kernel.env.Decl × Bool × Bool × Std.U32 × alloc.vec.Vec Std.U32)
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h :
      (do
        let context1 ← Kernel.parse.views.Input.context input1
        let c2 ← lift (alloc.sync.Arc.deref context1)
        let (store1, _) ← Kernel.parse.Input.stage_store input1 checks1 c2
        let (t3, _) ← core.mem.take Kernel.term.Terms.Insts.CoreDefaultDefault input1.t
        let c3 ← lift (alloc.sync.Arc.deref context1)
        let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 ps
        let ck2 ←
          Kernel.check.Checker.continuing config t3 input1.env c3 store1 v1 i3.d.unsafe_
            saved_locals saved_binders
        let s5 := alloc.vec.Vec.deref params
        let s6 := alloc.vec.Vec.deref levels
        let s7 := alloc.vec.Vec.deref names
        let (checked, ck3) ←
          Kernel.inductive.check_ctors ck2 ctors inds s5 s6 result1 s7
            Kernel.inductive.Fields.Positive
        let s8 ← Kernel.nbe.Engine.impl.locals ck3.en
        let saved_locals1 ←
          alloc.slice.Slice.to_vec (BuiltinClone (Std.U32 × (Option Std.U32))) s8
        let saved_binders1 ←
          alloc.vec.CloneVec.clone (BuiltinClone (Std.U32 × Std.U32))
            ck3.en.local_binders
        let (t4, checks2) ← Kernel.check.Checker.into_parts ck3
        match checked with
        | core.result.Result.Ok val1 =>
          let (reflexive, shapes) := val1
          let context2 ← Kernel.parse.views.Input.context { input1 with t := t4 }
          let c4 ← lift (alloc.sync.Arc.deref context2)
          let (store2, _) ←
            Kernel.parse.Input.stage_store { input1 with t := t4 } checks2 c4
          let (t5, _) ← core.mem.take Kernel.term.Terms.Insts.CoreDefaultDefault t4
          let c5 ← lift (alloc.sync.Arc.deref context2)
          let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU32 ps
          let ck4 ←
            Kernel.check.Checker.continuing config t5 input1.env c5 store2 v2
              i3.d.unsafe_ saved_locals1 saved_binders1
          let s9 := alloc.vec.Vec.deref params
          let (only_prop, ck5) ←
            Kernel.inductive.eliminates_only_into_prop ck4 inds ctors s9 result1
          let i4 := Slice.len inds
          let (ck6, k) ←
            (if i4 = 1#usize
            then
              do
              let b ← Kernel.universe.Terms.level_eq ck5.en.t result1 0#u32
              if b
              then
                let i5 := Slice.len ctors
                if i5 = 1#usize
                then
                  let c6 ← Slice.index_usize ctors 0#usize
                  _root_.Aeneas.Std.Result.ok (ck5, Decidable.decide (c6.fields =
                    0#usize))
                else _root_.Aeneas.Std.Result.ok (ck5, false)
              else _root_.Aeneas.Std.Result.ok (ck5, false)
            else _root_.Aeneas.Std.Result.ok (ck5, false))
          let (t6, checks3) ← Kernel.check.Checker.into_parts ck6
          match only_prop with
          | core.result.Result.Ok val2 =>
            let (r1, input2) ←
              Kernel.inductive.declare_constructors { input1 with t := t6 } ctors
                i1.params
            match r1 with
            | core.result.Result.Ok _ =>
              let recps ← alloc.vec.CloneVec.clone core.clone.CloneU32 ps
              let (input3, recps1, elim) ←
                (if val2
                then _root_.Aeneas.Std.Result.ok (input2, recps, 0#u32)
                else
                  do
                  let s10 := alloc.vec.Vec.deref ps
                  let (n, e) ← Kernel.inductive.fresh_universe input2.env s10
                  let recps2 ← alloc.vec.Vec.insert recps 0#usize n
                  let (elim1, t7) ←
                    Kernel.term.Terms.level input2.t (Kernel.level_ast.Univ.Param n)
                  _root_.Aeneas.Std.Result.ok ({ input2 with t := t7, env := e },
                    recps2, elim1))
              let context3 ← Kernel.parse.views.Input.context input3
              let c6 ← lift (alloc.sync.Arc.deref context3)
              let (store3, _) ← Kernel.parse.Input.stage_store input3 checks3 c6
              let (t7, _) ←
                core.mem.take Kernel.term.Terms.Insts.CoreDefaultDefault input3.t
              let c7 ← lift (alloc.sync.Arc.deref context3)
              let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU32 recps1
              let ck7 ←
                Kernel.check.Checker.with_safety config t7 input3.env c7 store3 v3
                  i3.d.unsafe_
              let s10 := alloc.vec.Vec.deref shapes
              let s11 := alloc.vec.Vec.deref recps1
              let s12 := alloc.vec.Vec.deref levels
              let (generated, ck8) ←
                Kernel.inductive.recursor_declarations ck7 inds ctors s10 recnames s11
                  s12 k elim
              let (t8, checks4) ← Kernel.check.Checker.into_parts ck8
              match generated with
              | core.result.Result.Ok val3 =>
                let a ← Kernel.parse.views.Input.context { input3 with t := t8 }
                let c8 ← lift (alloc.sync.Arc.deref a)
                let known ← Kernel.synthetic.Context.impl.known c8
                let s13 := alloc.vec.Vec.deref val3
                let r2 ←
                  Kernel.inductive.dependencies.check { input3 with t := t8 } known inds
                    ctors s13
                match r2 with
                | core.result.Result.Ok _ =>
                  let s14 := alloc.vec.Vec.deref val3
                  let v4 ← Kernel.inductive.without_rules s14
                  let s15 := alloc.vec.Vec.deref v4
                  let (r3, input4) ←
                    Kernel.inductive.declare { input3 with t := t8 } s15
                  match r3 with
                  | core.result.Result.Ok _ =>
                    let s16 := alloc.vec.Vec.deref val3
                    let (r4, input5, checks5) ←
                      Kernel.inductive.check_computation_rules input4 config checks4 s16
                    match r4 with
                    | core.result.Result.Ok _ =>
                      let s17 := alloc.vec.Vec.deref val3
                      let (input6, checks6) ←
                        Kernel.inductive.install_rules input5 checks5 s17
                      _root_.Aeneas.Std.Result.ok (core.result.Result.Ok (val3,
                        recursive, reflexive, result1, index_levels), input6,
                        checks6)
                    | core.result.Result.Err e =>
                      _root_.Aeneas.Std.Result.ok (core.result.Result.Err e,
                        input5, checks5)
                  | core.result.Result.Err e =>
                    _root_.Aeneas.Std.Result.ok (core.result.Result.Err e,
                      input4, checks4)
                | core.result.Result.Err e =>
                  _root_.Aeneas.Std.Result.ok (core.result.Result.Err e,
                    { input3 with t := t8 }, checks4)
              | core.result.Result.Err e =>
                _root_.Aeneas.Std.Result.ok (core.result.Result.Err e,
                  { input3 with t := t8 }, checks4)
            | core.result.Result.Err e =>
              _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, input2,
                checks3)
          | core.result.Result.Err e =>
            _root_.Aeneas.Std.Result.ok (core.result.Result.Err e,
              { input1 with t := t6 }, checks3)
        | core.result.Result.Err e =>
          _root_.Aeneas.Std.Result.ok (core.result.Result.Err e,
            { input1 with t := t4 }, checks2)) = .ok (r, input', checks')) :
    InputPres input1 input' := by
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨checked, ck3⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨t4, checks2⟩, _, h⟩
  cases checked with
  | Err _ =>
    have := Result.ok_injective h; cases this
    exact inputPres_of_frameEq (sessionCoreFrameEq_with_t _ _)
  | Ok val1 =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨only_prop, ck5⟩, _, h⟩
    rcases bind_eq_ok h with ⟨⟨ck6, k⟩, _, h⟩
    rcases bind_eq_ok h with ⟨⟨t6, checks3⟩, _, h⟩
    cases only_prop with
    | Err _ =>
      have := Result.ok_injective h; cases this
      exact inputPres_of_frameEq (sessionCoreFrameEq_with_t _ _)
    | Ok val2 =>
      rcases bind_eq_ok h with ⟨⟨r1, input2⟩, hdc, h⟩
      have hp2 : InputPres input1 input2 :=
        inputPres_of_frameEq (sessionCoreFrameEq_trans (sessionCoreFrameEq_with_t _ _)
          (inductive_declare_constructors_frameEq hdc))
      cases r1 with
      | Err _ => have := Result.ok_injective h; cases this; exact hp2
      | Ok _ =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨⟨input3, recps1, elim⟩, hfresh, h⟩
        have hp3 : InputPres input1 input3 := by
          apply inputPres_trans hp2
          cases val2 with
          | true =>
            replace hfresh := ite_true_ok hfresh
            have := Prod.mk.inj (Result.ok_injective hfresh); cases this.1
            exact inputPres_refl _
          | false =>
            replace hfresh := ite_false_ok hfresh
            rcases bind_eq_ok hfresh with ⟨⟨n, e⟩, hfu, hfresh⟩
            rcases bind_eq_ok hfresh with ⟨_, _, hfresh⟩
            rcases bind_eq_ok hfresh with ⟨⟨_, t7⟩, _, hfresh⟩
            have := Prod.mk.inj (Result.ok_injective hfresh); cases this.1
            have hp_env : InputPres input2 { input2 with env := e } :=
              let hex := inductive_fresh_universe_extra hfu
              inputPres_of_env_step (fun hna hnk heq hpos hni hcni =>
                inductive_fresh_universe_session_wf w64 hna hnk heq hpos hni hcni hfu)
                hex.1 hex.2
            exact inputPres_trans hp_env (inputPres_of_frameEq (sessionCoreFrameEq_with_t _ _))
        exact inputPres_trans hp3 (inputPres_of_frameEq (inductive_generate_inner_tail_frameEq h))

private theorem inductive_generate_inner_pres (w64 : System.Platform.numBits = 64)
    {input input' : Kernel.parse.Input} {config : Kernel.limits.Config}
    {checks checks' : Kernel.nbe.Store} {inds : Slice Kernel.inductive.Ind}
    {ctors : Slice Kernel.inductive.Ctor} {recnames : Slice Std.U32}
    {r : core.result.Result
      (alloc.vec.Vec Kernel.env.Decl × Bool × Bool × Std.U32 × alloc.vec.Vec Std.U32)
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.generate_inner input config checks inds ctors recnames =
      .ok (r, input', checks')) :
    InputPres input input' := by
  unfold Kernel.inductive.generate_inner at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨result, ck1, params⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨t2, checks1⟩, _, h⟩
  cases result with
  | Err _ =>
    have := Result.ok_injective h; cases this
    exact inputPres_of_frameEq (sessionCoreFrameEq_with_t _ _)
  | Ok val =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨r0, input1⟩, hdec, h⟩
    have hp1 : InputPres input input1 :=
      inputPres_of_frameEq (sessionCoreFrameEq_trans (sessionCoreFrameEq_with_t _ _)
        (declare_checked_inductives_frameEq hdec))
    cases r0 with
    | Err _ => have := Result.ok_injective h; cases this; exact hp1
    | Ok _ => exact inputPres_trans hp1 (inductive_generate_inner_mid_pres w64 h)

private theorem inductive_generate_pres (w64 : System.Platform.numBits = 64)
    {input input' : Kernel.parse.Input} {config : Kernel.limits.Config}
    {checks checks' : Kernel.nbe.Store} {inds : Slice Kernel.inductive.Ind}
    {ctors : Slice Kernel.inductive.Ctor} {recnames : Slice Std.U32}
    {r : core.result.Result
      (alloc.vec.Vec Kernel.env.Decl × Bool × Bool × Std.U32 × alloc.vec.Vec Std.U32)
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.generate input config checks inds ctors recnames =
      .ok (r, input', checks')) :
    InputPres input input' := by
  unfold Kernel.inductive.generate at h
  obtain ⟨⟨r0, input1, checks1⟩, hgen, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  have := Result.ok_injective h; cases this
  exact inductive_generate_inner_pres w64 hgen

private theorem inductive_check_restored_frameEq {input input' : Kernel.parse.Input}
    {config : Kernel.limits.Config} {checks checks' : Kernel.nbe.Store} {d : Kernel.env.Decl}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.check_restored input config checks d = .ok (r, input', checks')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.check_restored at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  dsimp only [lift] at h; rw [Std.bind_ok] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _

private theorem inductive_check_all_restored_loop_frameEq (config : Kernel.limits.Config) :
    ∀ iter input checks res,
      Kernel.inductive.check_all_restored_loop iter input config checks = .ok res →
      SessionCoreFrameEq input res.2.1 := by
  partial_induct Kernel.inductive.check_all_restored_loop
  intro _ ih iter input checks res h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
  | some d =>
    obtain ⟨⟨r, input1, checks1⟩, hcr, h⟩ := bind_eq_ok h
    have h1 := inductive_check_restored_frameEq hcr
    cases r with
    | Ok _ => exact sessionCoreFrameEq_trans h1 (ih iter1 input1 checks1 res h)
    | Err _ => have := Result.ok_injective h; subst this; exact h1

private theorem inductive_check_all_restored_frameEq {input input' : Kernel.parse.Input}
    {config : Kernel.limits.Config} {checks checks' : Kernel.nbe.Store}
    {restored : Slice Kernel.env.Decl}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.check_all_restored input config checks restored = .ok (r, input', checks')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.check_all_restored at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact inductive_check_all_restored_loop_frameEq _ _ _ _ _ h

private theorem declare_inductives_loop_frameEq
    (inds : Slice Kernel.inductive.Ind) (recursive : Bool) (result : Std.U32)
    (names : alloc.vec.Vec Std.U32) :
    ∀ iter input res,
      Kernel.inductive.declare_inductives_loop inds iter input recursive result names = .ok res →
      SessionCoreFrameEq input res.2 := by
  partial_induct Kernel.inductive.declare_inductives_loop
  intro _ ih iter input res h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
  | some p =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    dsimp only [lift] at h; rw [Std.bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, input1⟩, hins, h⟩ := bind_eq_ok h
    have h1 := insert_decl_frameEq hins
    cases r with
    | Ok _ => exact sessionCoreFrameEq_trans h1 (ih iter1 input1 res h)
    | Err _ => have := Result.ok_injective h; subst this; exact h1

private theorem declare_inductives_frameEq {input input' : Kernel.parse.Input}
    {inds : Slice Kernel.inductive.Ind} {recursive : Bool} {result : Std.U32}
    {index_levels : Slice Std.U32}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.declare_inductives input inds recursive result index_levels =
      .ok (r, input')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.declare_inductives at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact declare_inductives_loop_frameEq _ _ _ _ _ _ _ h

/-! ## Section 3: Nested Restoration, Auxiliary Generation, Guarded Decls, and Occurrences -/

private theorem nested_check_container_levels_loop0_frameEq
    (index_levels : Slice Std.U32) (n : Kernel.inductive.Nested) (result : Std.U32) :
    ∀ iter input res,
      Kernel.inductive.Nested.check_container_levels_loop0 index_levels iter n input result =
        .ok res →
      SessionCoreFrameEq input res.2 := by
  partial_induct Kernel.inductive.Nested.check_container_levels_loop0
  intro _ ih iter input res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none => have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
  | some p =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨nv, _, h⟩
    cases nv with
    | Const container empty =>
      rcases bind_eq_ok h with ⟨us, _, h⟩
      rcases bind_eq_ok h with ⟨r, _, h⟩
      cases r with
      | Err _ => have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
      | Ok val =>
        dsimp only at h
        cases hvk : val.kind with
        | Inductive _ _ _ _ _ _ _ result1 index =>
          rw [hvk] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨⟨_, t⟩, _, h⟩
          rcases bind_eq_ok h with ⟨b, _, h⟩
          cases b with
          | false =>
            replace h := ite_false_ok h
            rcases bind_eq_ok h with ⟨_, _, h⟩
            have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_with_t _ _
          | true =>
            replace h := ite_true_ok h
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
            rcases bind_eq_ok h with ⟨r1, _, h⟩
            cases r1 with
            | Err _ =>
              rcases bind_eq_ok h with ⟨_, _, h⟩
              have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_with_t _ _
            | Ok _ =>
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨⟨_, t1⟩, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨b1, _, h⟩
              cases b1 with
              | false =>
                replace h := ite_false_ok h
                rcases bind_eq_ok h with ⟨_, _, h⟩
                have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_with_t _ _
              | true =>
                replace h := ite_true_ok h
                exact sessionCoreFrameEq_trans (sessionCoreFrameEq_with_t _ _)
                  (ih iter1 { input with t := t1 } res h)
        | Axiom | Definition _ _ | Opaque | Quot _ | Constructor _ _ _
        | Recursor _ _ _ _ _ _ _ =>
          rw [hvk] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩
          have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
    | Bound _ | Free _ | «Sort» _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _
    | Nat | Str | Proj _ _ _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _

private theorem nested_check_container_levels_frameEq
    {self : Kernel.inductive.Nested} {input input' : Kernel.parse.Input}
    {result : Std.U32} {index_levels : Slice Std.U32}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.Nested.check_container_levels self input result index_levels =
      .ok (r, input')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.Nested.check_container_levels at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  exact nested_check_container_levels_loop0_frameEq _ _ _ _ _ _ h

private theorem nested_bind_frameEq {self : Kernel.inductive.Nested}
    {input input' : Kernel.parse.Input} {e e' : Std.U32} {lambda : Bool}
    (h : Kernel.inductive.Nested.bind self input e lambda = .ok (e', input')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.Nested.bind at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  have := Result.ok_injective h; cases this
  exact sessionCoreFrameEq_with_t _ _

private theorem nested_restore_step_tail_frameEq
    {f_restore :
      Kernel.inductive.Nested → Kernel.parse.Input → Std.U32 →
      Result (core.result.Result Std.U32
        (Kernel.error_ast.Error Kernel.error.Diagnostic) × Kernel.parse.Input)}
    (ih_r : ∀ self input e res, f_restore self input e = .ok res →
      SessionCoreFrameEq input res.2)
    {input : Kernel.parse.Input} {e : Std.U32}
    {s1 : Sum (Kernel.inductive.Nested × Kernel.term.Terms)
      (core.result.Result Std.U32 (Kernel.error_ast.Error Kernel.error.Diagnostic) ×
        Kernel.parse.Input)}
    (hs1_p : match s1 with
      | .inl _ => True
      | .inr (_, input') => SessionCoreFrameEq input input')
    {res : core.result.Result Std.U32 (Kernel.error_ast.Error Kernel.error.Diagnostic) ×
      Kernel.parse.Input}
    (h :
      (match s1 with
      | Sum.inl p =>
        let (n, t) := p
        do
        let s2 ← Kernel.term.Terms.Insts.CoreOpsDerefDerefStorage.deref t
        let nv1 ← Kernel.scope_backend.Storage.view_node s2 e
        match nv1 with
        | Kernel.scope_backend.NodeView.App a b =>
          let (r, input1) ← f_restore n { input with t } a
          match r with
          | core.result.Result.Ok val =>
            let (r1, input2) ← f_restore n input1 b
            match r1 with
            | core.result.Result.Ok val1 =>
              let (i, t1) ← Kernel.term.Terms.node input2.t (Kernel.expr_ast.Node.App val val1)
              _root_.Aeneas.Std.Result.ok (core.result.Result.Ok i,
                { input2 with t := t1 })
            | core.result.Result.Err _ => _root_.Aeneas.Std.Result.ok (r1, input2)
          | core.result.Result.Err _ => _root_.Aeneas.Std.Result.ok (r, input1)
        | Kernel.scope_backend.NodeView.Lam a b =>
          let (r, input1) ← f_restore n { input with t } a
          match r with
          | core.result.Result.Ok val =>
            let (r1, input2) ← f_restore n input1 b
            match r1 with
            | core.result.Result.Ok val1 =>
              let (i, t1) ← Kernel.term.Terms.node input2.t (Kernel.expr_ast.Node.Lam val val1)
              _root_.Aeneas.Std.Result.ok (core.result.Result.Ok i,
                { input2 with t := t1 })
            | core.result.Result.Err _ => _root_.Aeneas.Std.Result.ok (r1, input2)
          | core.result.Result.Err _ => _root_.Aeneas.Std.Result.ok (r, input1)
        | Kernel.scope_backend.NodeView.Pi a b =>
          let (r, input1) ← f_restore n { input with t } a
          match r with
          | core.result.Result.Ok val =>
            let (r1, input2) ← f_restore n input1 b
            match r1 with
            | core.result.Result.Ok val1 =>
              let (i, t1) ← Kernel.term.Terms.node input2.t (Kernel.expr_ast.Node.Pi val val1)
              _root_.Aeneas.Std.Result.ok (core.result.Result.Ok i,
                { input2 with t := t1 })
            | core.result.Result.Err _ => _root_.Aeneas.Std.Result.ok (r1, input2)
          | core.result.Result.Err _ => _root_.Aeneas.Std.Result.ok (r, input1)
        | Kernel.scope_backend.NodeView.Let a b c =>
          let (r, input1) ← f_restore n { input with t } a
          match r with
          | core.result.Result.Ok val =>
            let (r1, input2) ← f_restore n input1 b
            match r1 with
            | core.result.Result.Ok val1 =>
              let (r2, input3) ← f_restore n input2 c
              match r2 with
              | core.result.Result.Ok val2 =>
                let (i, t1) ←
                  Kernel.term.Terms.node input3.t (Kernel.expr_ast.Node.Let val val1 val2)
                _root_.Aeneas.Std.Result.ok (core.result.Result.Ok i,
                  { input3 with t := t1 })
              | core.result.Result.Err _ =>
                _root_.Aeneas.Std.Result.ok (r2, input3)
            | core.result.Result.Err _ => _root_.Aeneas.Std.Result.ok (r1, input2)
          | core.result.Result.Err _ => _root_.Aeneas.Std.Result.ok (r, input1)
        | Kernel.scope_backend.NodeView.Proj n1 i a =>
          let (r, input1) ← f_restore n { input with t } a
          match r with
          | core.result.Result.Ok val =>
            let (i1, t1) ← Kernel.term.Terms.node input1.t (Kernel.expr_ast.Node.Proj n1 i val)
            _root_.Aeneas.Std.Result.ok (core.result.Result.Ok i1,
              { input1 with t := t1 })
          | core.result.Result.Err _ => _root_.Aeneas.Std.Result.ok (r, input1)
        | _ =>
          let s3 ← Kernel.term.Terms.Insts.CoreOpsDerefDerefStorage.deref t
          let node ← Kernel.scope_backend.Storage.unpack s3 e
          let (i, t1) ← Kernel.term.Terms.node t node
          _root_.Aeneas.Std.Result.ok (core.result.Result.Ok i,
            { input with t := t1 })
      | Sum.inr p => _root_.Aeneas.Std.Result.ok p) = .ok res) :
    SessionCoreFrameEq input res.2 := by
  cases s1 with
  | inr p => have := Result.ok_injective h; subst this; exact hs1_p
  | inl p =>
    rcases p with ⟨n, t⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨nv1, _, h⟩
    cases nv1 with
    | App a b =>
      rcases bind_eq_ok h with ⟨⟨r, input1⟩, hr1, h⟩
      have h1 := sessionCoreFrameEq_trans (sessionCoreFrameEq_with_t _ _) (ih_r _ _ _ _ hr1)
      cases r with
      | Err _ => have := Result.ok_injective h; subst this; exact h1
      | Ok _ =>
        rcases bind_eq_ok h with ⟨⟨r1, input2⟩, hr2, h⟩
        have h2 := sessionCoreFrameEq_trans h1 (ih_r _ _ _ _ hr2)
        cases r1 with
        | Err _ => have := Result.ok_injective h; subst this; exact h2
        | Ok _ =>
          rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
          have := Result.ok_injective h; subst this
          exact sessionCoreFrameEq_trans h2 (sessionCoreFrameEq_with_t _ _)
    | Lam a b =>
      rcases bind_eq_ok h with ⟨⟨r, input1⟩, hr1, h⟩
      have h1 := sessionCoreFrameEq_trans (sessionCoreFrameEq_with_t _ _) (ih_r _ _ _ _ hr1)
      cases r with
      | Err _ => have := Result.ok_injective h; subst this; exact h1
      | Ok _ =>
        rcases bind_eq_ok h with ⟨⟨r1, input2⟩, hr2, h⟩
        have h2 := sessionCoreFrameEq_trans h1 (ih_r _ _ _ _ hr2)
        cases r1 with
        | Err _ => have := Result.ok_injective h; subst this; exact h2
        | Ok _ =>
          rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
          have := Result.ok_injective h; subst this
          exact sessionCoreFrameEq_trans h2 (sessionCoreFrameEq_with_t _ _)
    | Pi a b =>
      rcases bind_eq_ok h with ⟨⟨r, input1⟩, hr1, h⟩
      have h1 := sessionCoreFrameEq_trans (sessionCoreFrameEq_with_t _ _) (ih_r _ _ _ _ hr1)
      cases r with
      | Err _ => have := Result.ok_injective h; subst this; exact h1
      | Ok _ =>
        rcases bind_eq_ok h with ⟨⟨r1, input2⟩, hr2, h⟩
        have h2 := sessionCoreFrameEq_trans h1 (ih_r _ _ _ _ hr2)
        cases r1 with
        | Err _ => have := Result.ok_injective h; subst this; exact h2
        | Ok _ =>
          rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
          have := Result.ok_injective h; subst this
          exact sessionCoreFrameEq_trans h2 (sessionCoreFrameEq_with_t _ _)
    | Let a b c =>
      rcases bind_eq_ok h with ⟨⟨r, input1⟩, hr1, h⟩
      have h1 := sessionCoreFrameEq_trans (sessionCoreFrameEq_with_t _ _) (ih_r _ _ _ _ hr1)
      cases r with
      | Err _ => have := Result.ok_injective h; subst this; exact h1
      | Ok _ =>
        rcases bind_eq_ok h with ⟨⟨r1, input2⟩, hr2, h⟩
        have h2 := sessionCoreFrameEq_trans h1 (ih_r _ _ _ _ hr2)
        cases r1 with
        | Err _ => have := Result.ok_injective h; subst this; exact h2
        | Ok _ =>
          rcases bind_eq_ok h with ⟨⟨r2, input3⟩, hr3, h⟩
          have h3 := sessionCoreFrameEq_trans h2 (ih_r _ _ _ _ hr3)
          cases r2 with
          | Err _ => have := Result.ok_injective h; subst this; exact h3
          | Ok _ =>
            rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
            have := Result.ok_injective h; subst this
            exact sessionCoreFrameEq_trans h3 (sessionCoreFrameEq_with_t _ _)
    | Proj _ _ a =>
      rcases bind_eq_ok h with ⟨⟨r, input1⟩, hr1, h⟩
      have h1 := sessionCoreFrameEq_trans (sessionCoreFrameEq_with_t _ _) (ih_r _ _ _ _ hr1)
      cases r with
      | Err _ => have := Result.ok_injective h; subst this; exact h1
      | Ok _ =>
        rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
        have := Result.ok_injective h; subst this
        exact sessionCoreFrameEq_trans h1 (sessionCoreFrameEq_with_t _ _)
    | Bound _ | Free _ | «Sort» _ | Const _ _ | Nat | Str =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
      have := Result.ok_injective h; subst this
      exact sessionCoreFrameEq_with_t _ _

private theorem nested_restore_frameEq {self : Kernel.inductive.Nested}
    {input input' : Kernel.parse.Input} {e : Std.U32}
    {recmap : Slice (Std.U32 × Std.U32)}
    {r : core.result.Result Std.U32 (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.Nested.restore self input e recmap = .ok (r, input')) :
    SessionCoreFrameEq input input' := by
  have hgen :
      ∀ self input e res,
        Kernel.inductive.Nested.restore self input e recmap = .ok res →
        SessionCoreFrameEq input res.2 := by
    apply Kernel.inductive.Nested.restore.fixpoint_induct recmap
      (motive_1 := fun f => ∀ iter self input out res,
        f iter self input out = .ok res → SessionCoreFrameEq input res.2)
      (motive_2 := fun f => ∀ self input e res,
        f self input e = .ok res → SessionCoreFrameEq input res.2)
      (motive_3 := fun f => ∀ self input es res,
        f self input es = .ok res → SessionCoreFrameEq input res.2)
      (motive_4 := fun f => ∀ n input e f0 args n1 empty n2 empty1 aux nf t0 t1 s s1 iter res,
        f n input e f0 args n1 empty n2 empty1 aux nf t0 t1 s s1 iter = .ok res →
        SessionCoreFrameEq input res.2)
    · admissible_ok_imp
    · admissible_ok_imp
    · admissible_ok_imp
    · admissible_ok_imp
    · intro f_ral f_r ih_ral ih_r iter self input out res h
      dsimp only at h
      rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
      cases o with
      | none => have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
      | some e =>
        rcases bind_eq_ok h with ⟨⟨r, input1⟩, hr, h⟩
        have h1 := ih_r _ _ _ _ hr
        cases r with
        | Err _ => have := Result.ok_injective h; subst this; exact h1
        | Ok _ =>
          rcases bind_eq_ok h with ⟨_, _, h⟩
          exact sessionCoreFrameEq_trans h1 (ih_ral _ _ _ _ _ h)
    · intro f_r f_ra f_rl ih_r ih_ra ih_rl self input e res h
      dsimp only at h
      rcases bind_eq_ok h with ⟨⟨f0, args⟩, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨nv, _, h⟩
      rcases bind_eq_ok h with ⟨s1, hs1, h⟩
      have hs1_p : (match (generalizing := false) s1 with
          | .inl _ => True
          | .inr (_, input') => SessionCoreFrameEq input input') := by
        cases nv with
        | Const n empty =>
          rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
          rcases bind_eq_ok hs1 with ⟨⟨o, _⟩, _, hs1⟩
          cases o with
          | some p =>
            rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
            rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
            rcases bind_eq_ok hs1 with ⟨⟨_, t⟩, _, hs1⟩
            rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
            rcases bind_eq_ok hs1 with ⟨⟨r, input1⟩, hra, hs1⟩
            have h1 : SessionCoreFrameEq input input1 :=
              sessionCoreFrameEq_trans (sessionCoreFrameEq_with_t _ _) (ih_ra _ _ _ _ hra)
            cases r with
            | Ok _ =>
              rcases bind_eq_ok hs1 with ⟨⟨_, _⟩, _, hs1⟩
              have := Result.ok_injective hs1; subst this
              exact sessionCoreFrameEq_trans h1 (sessionCoreFrameEq_with_t _ _)
            | Err _ =>
              have := Result.ok_injective hs1; subst this; exact h1
          | none =>
            rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
            rcases bind_eq_ok hs1 with ⟨⟨o1, _⟩, _, hs1⟩
            rcases bind_eq_ok hs1 with ⟨s3, hs3, hs1⟩
            have hs3_p : (match (generalizing := false) s3 with
                | .inl _ => True
                | .inr (_, input') => SessionCoreFrameEq input input') := by
              cases o1 with
              | some p => have := Result.ok_injective hs3; subst this; trivial
              | none =>
                rcases bind_eq_ok hs3 with ⟨_, _, hs3⟩
                rcases bind_eq_ok hs3 with ⟨⟨o2, _⟩, _, hs3⟩
                cases o2 with
                | none => have := Result.ok_injective hs3; subst this; trivial
                | some t =>
                  rcases bind_eq_ok hs3 with ⟨_, _, hs3⟩
                  rcases bind_eq_ok hs3 with ⟨⟨o3, _⟩, _, hs3⟩
                  rcases bind_eq_ok hs3 with ⟨r, _, hs3⟩
                  cases r with
                  | Err _ =>
                    rcases bind_eq_ok hs3 with ⟨_, _, hs3⟩
                    have := Result.ok_injective hs3; subst this; exact sessionCoreFrameEq_refl _
                  | Ok _ =>
                    rcases bind_eq_ok hs3 with ⟨⟨_, _⟩, _, hs3⟩
                    rcases bind_eq_ok hs3 with ⟨_, _, hs3⟩
                    rcases bind_eq_ok hs3 with ⟨nv1, _, hs3⟩
                    cases nv1 with
                    | Const _ _ =>
                      rcases bind_eq_ok hs3 with ⟨_, _, hs3⟩
                      rcases bind_eq_ok hs3 with ⟨_, _, hs3⟩
                      rcases bind_eq_ok hs3 with ⟨⟨_, _⟩, _, hs3⟩
                      rcases bind_eq_ok hs3 with ⟨_, _, hs3⟩
                      rcases bind_eq_ok hs3 with ⟨⟨_, _⟩, _, hs3⟩
                      have := Result.ok_injective hs3; subst this; trivial
                    | Bound _ | Free _ | «Sort» _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _
                    | Nat | Str | Proj _ _ _ => simp at hs3
            cases s3 with
            | inr p => have := Result.ok_injective hs1; subst this; exact hs3_p
            | inl t =>
              rcases t with ⟨t1, aux, nf⟩
              change (if (aux != 0#u32) = true then _ else _) = _ at hs1
              by_cases haux : (aux != 0#u32) = true
              · rw [ite_eq_left haux] at hs1
                rcases bind_eq_ok hs1 with ⟨s4, _, hs1⟩
                by_cases hlt : Slice.len s4 < self.np
                · rw [ite_eq_left hlt] at hs1
                  rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
                  rcases bind_eq_ok hs1 with ⟨⟨b, _⟩, _, hs1⟩
                  cases b with
                  | true =>
                    replace hs1 := ite_true_ok hs1
                    rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
                    rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
                    rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
                    rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
                    rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
                    have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_with_t _ _
                  | false =>
                    replace hs1 := ite_false_ok hs1
                    rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
                    rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
                    rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
                    rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
                    rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
                    have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_with_t _ _
                · rw [ite_eq_right hlt] at hs1
                  rcases bind_eq_ok hs1 with ⟨⟨_, input1⟩, hbind, hs1⟩
                  rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
                  rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
                  rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
                  rcases bind_eq_ok hs1 with ⟨⟨r, input2⟩, hrl, hs1⟩
                  have := Result.ok_injective hs1; subst this
                  exact sessionCoreFrameEq_trans
                    (sessionCoreFrameEq_trans (sessionCoreFrameEq_with_t _ _) (nested_bind_frameEq hbind))
                    (ih_rl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrl)
              · rw [ite_eq_right haux] at hs1
                have := Result.ok_injective hs1; subst this; trivial
        | Bound _ | Free _ | «Sort» _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _
        | Nat | Str | Proj _ _ _ =>
          have := Result.ok_injective hs1; subst this; trivial
      exact nested_restore_step_tail_frameEq ih_r hs1_p h
    · intro f_ral ih_ral self input es res h
      dsimp only at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      exact ih_ral _ _ _ _ _ h
    · intro f_r f_ra f_rl ih_r ih_ra ih_rl
        n input e f0 args n1 empty n2 empty1 aux nf t0 t1 s s1 iter res h
      dsimp only at h
      rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
      rcases bind_eq_ok h with ⟨s2, hs2, h⟩
      have hs2_p : match s2 with
          | .inl (_, input') => SessionCoreFrameEq input input'
          | .inr t => SessionCoreFrameEq input t.2.1 := by
        cases o with
        | none =>
          rcases bind_eq_ok hs2 with ⟨_, _, hs2⟩
          rcases bind_eq_ok hs2 with ⟨_, _, hs2⟩
          rcases bind_eq_ok hs2 with ⟨⟨r, input1⟩, hra, hs2⟩
          have h1 := ih_ra _ _ _ _ hra
          rcases bind_eq_ok hs2 with ⟨⟨r1, input2⟩, hstep, hs2⟩
          have := Result.ok_injective hs2; subst this
          cases r with
          | Err _ =>
            have := Prod.mk.inj (Result.ok_injective hstep); cases this.2; exact h1
          | Ok _ =>
            rcases bind_eq_ok hstep with ⟨⟨_, _⟩, _, hstep⟩
            have := Prod.mk.inj (Result.ok_injective hstep); cases this.2
            exact sessionCoreFrameEq_trans h1 (sessionCoreFrameEq_with_t _ _)
        | some a =>
          rcases bind_eq_ok hs2 with ⟨_, _, hs2⟩
          rcases bind_eq_ok hs2 with ⟨nv, _, hs2⟩
          rcases bind_eq_ok hs2 with ⟨s4, hs4, hs2⟩
          have hs4_p : match s4 with
              | .inl (_, input') => SessionCoreFrameEq input input'
              | .inr t => SessionCoreFrameEq input t.2.1 := by
            cases nv with
            | Lam _ _ =>
              rcases bind_eq_ok hs4 with ⟨⟨r, input1⟩, hr, hs4⟩
              have h1 := ih_r _ _ _ _ hr
              cases r with
              | Err _ => have := Result.ok_injective hs4; subst this; exact h1
              | Ok _ =>
                rcases bind_eq_ok hs4 with ⟨⟨_, _⟩, _, hs4⟩
                have := Result.ok_injective hs4; subst this
                exact sessionCoreFrameEq_trans h1 (sessionCoreFrameEq_with_t _ _)
            | Bound _ | Free _ | «Sort» _ | Const _ _ | App _ _ | Pi _ _ | Let _ _ _
            | Nat | Str | Proj _ _ _ =>
              rcases bind_eq_ok hs4 with ⟨_, _, hs4⟩
              have := Result.ok_injective hs4; subst this; exact sessionCoreFrameEq_refl _
          cases s4 with
          | inl _ => have := Result.ok_injective hs2; subst this; exact hs4_p
          | inr _ => have := Result.ok_injective hs2; subst this; exact hs4_p
      cases s2 with
      | inl _ => have := Result.ok_injective h; subst this; exact hs2_p
      | inr t =>
        exact sessionCoreFrameEq_trans hs2_p (ih_rl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h)
  exact hgen self input e (r, input') h

private theorem nested_restore_binders_loop_frameEq
    (recmap : Slice (Std.U32 × Std.U32)) (n : Kernel.inductive.Nested) (lambda : Bool) :
    ∀ iter i e res,
      Kernel.inductive.Nested.restore_binders_loop recmap iter n i e lambda = .ok res →
      SessionCoreFrameEq i res.2 := by
  partial_induct Kernel.inductive.Nested.restore_binders_loop
  intro _ ih iter i e res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none =>
    rcases bind_eq_ok h with ⟨⟨r, input1⟩, hres, h⟩
    have h1 := nested_restore_frameEq hres
    cases r with
    | Err _ => have := Result.ok_injective h; subst this; exact h1
    | Ok _ =>
      rcases bind_eq_ok h with ⟨⟨_, input2⟩, hbind, h⟩
      have := Result.ok_injective h; subst this
      exact sessionCoreFrameEq_trans h1 (nested_bind_frameEq hbind)
  | some p =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨nv, _, h⟩
    rcases bind_eq_ok h with ⟨s1, hs1, h⟩
    have hs1_p : match s1 with
        | .inl _ => True
        | .inr (_, i') => SessionCoreFrameEq i i' := by
      cases nv with
      | Lam _ _ => have := Result.ok_injective hs1; subst this; trivial
      | Pi _ _ => have := Result.ok_injective hs1; subst this; trivial
      | Bound _ | Free _ | «Sort» _ | Const _ _ | App _ _ | Let _ _ _
      | Nat | Str | Proj _ _ _ =>
        rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
        have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_refl _
    cases s1 with
    | inr _ => have := Result.ok_injective h; subst this; exact hs1_p
    | inl p1 =>
      rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
      exact sessionCoreFrameEq_trans (sessionCoreFrameEq_with_t _ _) (ih _ _ _ _ h)

private theorem nested_restore_binders_frameEq
    {self : Kernel.inductive.Nested} {input input' : Kernel.parse.Input}
    {e : Std.U32} {recmap : Slice (Std.U32 × Std.U32)}
    {r : core.result.Result Std.U32 (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.Nested.restore_binders self input e recmap = .ok (r, input')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.Nested.restore_binders at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  exact nested_restore_binders_loop_frameEq _ _ _ _ _ _ _ h

private theorem nested_restore_recursor_loop_frameEq
    (recmap : Slice (Std.U32 × Std.U32)) (self : Kernel.inductive.Nested) :
    ∀ iter input newrules res,
      Kernel.inductive.Nested.restore_recursor_loop recmap iter self input newrules = .ok res →
      match res with
      | .inl (_, input', _) => SessionCoreFrameEq input input'
      | .inr (_, input') => SessionCoreFrameEq input input' := by
  partial_induct Kernel.inductive.Nested.restore_recursor_loop
  intro _ ih iter input newrules res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none => have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
  | some rule =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨r, input1⟩, hrb, h⟩
    have h1 := nested_restore_binders_frameEq hrb
    cases r with
    | Err _ => have := Result.ok_injective h; subst this; exact h1
    | Ok _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      have hrec := ih iter1 input1 _ res h
      cases res with
      | inl _ => exact sessionCoreFrameEq_trans h1 hrec
      | inr _ => exact sessionCoreFrameEq_trans h1 hrec

private theorem nested_restore_recursor_frameEq
    {self : Kernel.inductive.Nested} {input input' : Kernel.parse.Input}
    {d : Kernel.env.Decl} {recmap : Slice (Std.U32 × Std.U32)}
    {r : core.result.Result Kernel.env.Decl (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.Nested.restore_recursor self input d recmap = .ok (r, input')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.Nested.restore_recursor at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨r0, input1⟩, hrb, h⟩
  have h1 := nested_restore_binders_frameEq hrb
  cases r0 with
  | Err _ => have := Result.ok_injective h; cases this; exact h1
  | Ok _ =>
    cases hdk : d.kind with
    | Recursor _ _ _ _ _ _ _ =>
      rw [hdk] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨s, hs, h⟩
      have h2 := nested_restore_recursor_loop_frameEq _ _ _ _ _ _ hs
      cases s with
      | inr _ => have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_trans h1 h2
      | inl t =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_trans h1 h2
    | Axiom | Definition _ _ | Opaque | Quot _ | Inductive _ _ _ _ _ _ _ _ _
    | Constructor _ _ _ => rw [hdk] at h; simp at h

private theorem nested_restore_recursors_loop_frameEq
    (recmap : Slice (Std.U32 × Std.U32)) (self : Kernel.inductive.Nested) :
    ∀ iter input restored res,
      Kernel.inductive.Nested.restore_recursors_loop recmap iter self input restored = .ok res →
      SessionCoreFrameEq input res.2 := by
  partial_induct Kernel.inductive.Nested.restore_recursors_loop
  intro _ ih iter input restored res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none => have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
  | some d =>
    rcases bind_eq_ok h with ⟨⟨r, input1⟩, hrr, h⟩
    have h1 := nested_restore_recursor_frameEq hrr
    cases r with
    | Err _ => have := Result.ok_injective h; subst this; exact h1
    | Ok _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      exact sessionCoreFrameEq_trans h1 (ih iter1 input1 _ res h)

private theorem nested_restore_recursors_frameEq
    {self : Kernel.inductive.Nested} {input input' : Kernel.parse.Input}
    {generated : alloc.vec.Vec Kernel.env.Decl} {recmap : Slice (Std.U32 × Std.U32)}
    {r : core.result.Result (alloc.vec.Vec Kernel.env.Decl)
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.Nested.restore_recursors self input generated recmap = .ok (r, input')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.Nested.restore_recursors at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  exact nested_restore_recursors_loop_frameEq _ _ _ _ _ _ h

private theorem inductive_generate_auxiliary_pres (w64 : System.Platform.numBits = 64)
    {input input' : Kernel.parse.Input} {config : Kernel.limits.Config}
    {checks checks' : Kernel.nbe.Store} {nested : Kernel.inductive.Nested}
    {inds : Slice Kernel.inductive.Ind} {ctors : Slice Kernel.inductive.Ctor}
    {auxrecnames : Slice Std.U32} {recmap : Slice (Std.U32 × Std.U32)}
    {r : core.result.Result
      (Bool × Bool × Std.U32 × alloc.vec.Vec Std.U32 × alloc.vec.Vec Kernel.env.Decl)
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.generate_auxiliary input config checks nested inds ctors auxrecnames
      recmap = .ok (r, input', checks')) :
    InputPres input input' := by
  unfold Kernel.inductive.generate_auxiliary at h
  rcases bind_eq_ok h with ⟨⟨r0, input1, checks1⟩, hgen, h⟩
  have hp1 := inductive_generate_pres w64 hgen
  rcases bind_eq_ok h with ⟨r1, _, h⟩
  cases r1 with
  | Err _ => have := Result.ok_injective h; cases this; exact hp1
  | Ok val =>
    rcases bind_eq_ok h with ⟨⟨r2, input2⟩, hccl, h⟩
    have hp2 := inputPres_trans hp1 (inputPres_of_frameEq (nested_check_container_levels_frameEq hccl))
    cases r2 with
    | Err _ => have := Result.ok_injective h; cases this; exact hp2
    | Ok _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨⟨r3, input3⟩, hrr, h⟩
      have hp3 := inputPres_trans hp2 (inputPres_of_frameEq (nested_restore_recursors_frameEq hrr))
      rcases bind_eq_ok h with ⟨r4, _, h⟩
      cases r4 with
      | Err _ => have := Result.ok_injective h; cases this; exact hp3
      | Ok _ => have := Result.ok_injective h; cases this; exact hp3

private theorem generate_nested_closure_1_pres (w64 : System.Platform.numBits = 64)
    {c c' : Kernel.inductive.generate_nested.closure_1}
    {input input' : Kernel.parse.Input}
    {r : core.result.Result
      (Bool × Bool × Std.U32 × alloc.vec.Vec Std.U32 × alloc.vec.Vec Kernel.env.Decl)
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.generate_nested.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut7InputResultTupleBoolBoolU32VecU32VecDeclErrorDiagnostic.call_once
      c input = .ok (r, c', input')) :
    InputPres input input' := by
  unfold Kernel.inductive.generate_nested.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut7InputResultTupleBoolBoolU32VecU32VecDeclErrorDiagnostic.call_once at h
  rcases bind_eq_ok h with ⟨⟨_, input1, _⟩, hga, h⟩
  have := Result.ok_injective h; cases this
  exact inductive_generate_auxiliary_pres w64 hga

private theorem parse_input_guarded0_generate_nested_pres (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input}
    {f f' : Kernel.inductive.generate_nested.closure_1}
    {r : core.result.Result
      (Bool × Bool × Std.U32 × alloc.vec.Vec Std.U32 × alloc.vec.Vec Kernel.env.Decl)
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.guarded0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1
      self f = .ok (r, self', f')) :
    InputPres self self' := by
  unfold Kernel.parse.Input.guarded0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1 at h
  rcases bind_eq_ok h with ⟨⟨_, _, self1⟩, hcall, h⟩
  have := Result.ok_injective h; cases this
  have hfe1 : SessionCoreFrameEq self { self with transaction_failed := true } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, rfl, rfl⟩
  have hfe2 : SessionCoreFrameEq self1 { self1 with transaction_failed := self.transaction_failed } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, rfl, rfl⟩
  exact inputPres_trans (inputPres_of_frameEq hfe1)
    (inputPres_trans (generate_nested_closure_1_pres w64 hcall) (inputPres_of_frameEq hfe2))

private theorem parse_input_with_saved_decls0_generate_nested_pres (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input}
    {f f' : Kernel.inductive.generate_nested.closure_1}
    {r : core.result.Result
      (Bool × Bool × Std.U32 × alloc.vec.Vec Std.U32 × alloc.vec.Vec Kernel.env.Decl)
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1
      self f = .ok (r, self', f')) :
    InputPres self self' := by
  unfold Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1 at h
  rcases bind_eq_ok h with ⟨⟨saved, e⟩, hsave, h⟩
  have hfe_save : SessionCoreFrameEq self { self with env := e } := by
    have hs := env_save_decls_frameEq hsave
    exact ⟨rfl, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, rfl, rfl, fun hw => hs.2.2.2.2.trans hw, rfl, rfl⟩
  rcases bind_eq_ok h with ⟨⟨r0, self1, c1⟩, hguard, h⟩
  have hp1 := inputPres_trans (inputPres_of_frameEq hfe_save)
    (parse_input_guarded0_generate_nested_pres w64 hguard)
  cases r0 with
  | Ok _ =>
    rcases bind_eq_ok h with ⟨e1, hrest, h⟩
    rcases bind_eq_ok h with ⟨self2, href, h⟩
    have := Result.ok_injective h; cases this
    have hfe_rest : SessionCoreFrameEq self1 { self1 with env := e1 } := by
      have hr := env_restore_decls_frameEq hrest
      exact ⟨rfl, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, rfl, rfl, fun hw => hr.2.2.2.2.trans hw, rfl, rfl⟩
    exact inputPres_trans hp1
      (inputPres_of_frameEq (sessionCoreFrameEq_trans hfe_rest (refresh_context_frameEq href)))
  | Err _ =>
    rcases bind_eq_ok h with ⟨e1, hdisc, h⟩
    have := Result.ok_injective h; cases this
    have hfe_disc : SessionCoreFrameEq self1 { self1 with env := e1 } := by
      have hd := env_discard_decls_frameEq hdisc
      exact ⟨rfl, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, rfl, rfl, fun hw => hd.2.2.2.2.trans hw, rfl, rfl⟩
    exact inputPres_trans hp1 (inputPres_of_frameEq hfe_disc)

private theorem nested_check_original_ctors_frameEq
    {self : Kernel.inductive.Nested} {input input' : Kernel.parse.Input}
    {checks checks' : Kernel.nbe.Store} {inds : Slice Kernel.inductive.Ind}
    {ctors : Slice Kernel.inductive.Ctor} {result : Std.U32}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.Nested.check_original_ctors self input checks inds ctors result =
      .ok (r, input', checks')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.Nested.check_original_ctors at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨r0, _⟩, _, h⟩
  cases r0 with
  | Err _ =>
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_with_t _ _
  | Ok _ =>
    rcases bind_eq_ok h with ⟨⟨checked, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    cases checked with
    | Ok _ => have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_with_t _ _
    | Err _ => have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_with_t _ _

private theorem nested_check_occurrences_loop_frameEq :
    ∀ n i checks context ck iter c s s1 s2 e c1 s3 s4 s5 e1 c2 res,
      Kernel.inductive.Nested.check_occurrences_loop n i checks context ck iter c s s1 s2 e c1
        s3 s4 s5 e1 c2 = .ok res →
      res.1 = i := by
  partial_induct Kernel.inductive.Nested.check_occurrences_loop
  intro _ ih n i checks context ck iter c s s1 s2 e c1 s3 s4 s5 e1 c2 res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  rcases bind_eq_ok h with ⟨s6, hs6, h⟩
  have hs6_p : match s6 with
      | .inl _ => True
      | .inr t => t.2.1 = i := by
    cases o with
    | none => have := Result.ok_injective hs6; subst this; trivial
    | some p =>
      rcases bind_eq_ok hs6 with ⟨⟨r, _⟩, _, hs6⟩
      cases r with
      | Ok _ => have := Result.ok_injective hs6; subst this; rfl
      | Err _ => have := Result.ok_injective hs6; subst this; trivial
  cases s6 with
  | inl _ => have := Result.ok_injective h; subst this; rfl
  | inr t =>
    exact (ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h).trans hs6_p

private theorem nested_check_occurrences_frameEq
    {self : Kernel.inductive.Nested} {input input' : Kernel.parse.Input}
    {checks checks' : Kernel.nbe.Store}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.Nested.check_occurrences self input checks = .ok (r, input', checks')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.Nested.check_occurrences at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨i, _, _⟩, hloop, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  have := Result.ok_injective h; cases this
  have hi : i = { input with t := _ } := nested_check_occurrences_loop_frameEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hloop
  rw [hi]
  exact sessionCoreFrameEq_with_t _ _

private theorem nested_recursor_names_loop_pres (w64 : System.Platform.numBits = 64)
    (inds : Slice Kernel.inductive.Ind) (n : Kernel.inductive.Nested) :
    ∀ iter input auxrecnames recmap res,
      Kernel.inductive.Nested.recursor_names_loop inds iter n input auxrecnames recmap = .ok res →
      InputPres input res.2 := by
  partial_induct Kernel.inductive.Nested.recursor_names_loop
  intro _ ih iter input auxrecnames recmap res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none => have := Result.ok_injective h; subst this; exact inputPres_refl _
  | some p =>
    rcases bind_eq_ok h with ⟨⟨old, e⟩, hstr1, h⟩
    have hp1 : InputPres input { input with env := e } :=
      inputPres_of_env_step (fun hna hnk heq hpos hni hcni => by
        obtain ⟨_, h1, h2, h3, h4, h5, h6, h7⟩ :=
          env_str_name_session_wf w64 hna hnk heq hpos hni hcni hstr1
        exact ⟨h1, h2, h3, h4, h5, h6, h7⟩)
        (env_str_name_arena_base_eq hstr1)
        (fun _ hf => let r := env_str_name_name_intern_frames hf hstr1; ⟨r.1, r.2.1⟩)
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨new, e1⟩, hstr2, h⟩
    have hp2 : InputPres input { input with env := e1 } :=
      inputPres_trans hp1 (inputPres_of_env_step (fun hna hnk heq hpos hni hcni => by
        obtain ⟨_, h1, h2, h3, h4, h5, h6, h7⟩ :=
          env_str_name_session_wf w64 hna hnk heq hpos hni hcni hstr2
        exact ⟨h1, h2, h3, h4, h5, h6, h7⟩)
        (env_str_name_arena_base_eq hstr2)
        (fun _ hf => let r := env_str_name_name_intern_frames hf hstr2; ⟨r.1, r.2.1⟩))
    rcases bind_eq_ok h with ⟨b, _, h⟩
    cases b with
    | true =>
      replace h := ite_true_ok h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      have := Result.ok_injective h; subst this; exact hp2
    | false =>
      replace h := ite_false_ok h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨⟨b1, _⟩, _, h⟩
      cases b1 with
      | true =>
        replace h := ite_true_ok h
        rcases bind_eq_ok h with ⟨_, _, h⟩
        have := Result.ok_injective h; subst this; exact hp2
      | false =>
        replace h := ite_false_ok h
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨⟨b2, _⟩, _, h⟩
        cases b2 with
        | true =>
          replace h := ite_true_ok h
          rcases bind_eq_ok h with ⟨_, _, h⟩
          have := Result.ok_injective h; subst this; exact hp2
        | false =>
          replace h := ite_false_ok h
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          exact inputPres_trans hp2 (ih iter1 { input with env := e1 } _ _ res h)

private theorem nested_recursor_names_pres (w64 : System.Platform.numBits = 64)
    {self : Kernel.inductive.Nested} {input input' : Kernel.parse.Input}
    {inds : Slice Kernel.inductive.Ind} {recnames : Slice Std.U32}
    {r : core.result.Result (alloc.vec.Vec Std.U32 × alloc.vec.Vec (Std.U32 × Std.U32))
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.Nested.recursor_names self input inds recnames = .ok (r, input')) :
    InputPres input input' := by
  unfold Kernel.inductive.Nested.recursor_names at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  exact nested_recursor_names_loop_pres w64 _ _ _ _ _ _ _ h

private theorem nested_instantiate_params_loop_frameEq :
    ∀ iter input e res,
      Kernel.inductive.Nested.instantiate_params_loop iter input e = .ok res →
      SessionCoreFrameEq input res.2 := by
  partial_induct Kernel.inductive.Nested.instantiate_params_loop
  intro _ ih iter input e res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none => have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
  | some p =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨nv, _, h⟩
    cases nv with
    | Pi _ _ =>
      rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
      exact sessionCoreFrameEq_trans (sessionCoreFrameEq_with_t _ _) (ih iter1 _ _ res h)
    | Bound _ | Free _ | «Sort» _ | Const _ _ | App _ _ | Lam _ _ | Let _ _ _
    | Nat | Str | Proj _ _ _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _

private theorem nested_instantiate_params_frameEq
    {self : Kernel.inductive.Nested} {input input' : Kernel.parse.Input}
    {e : Std.U32} {params : Slice Std.U32}
    {r : core.result.Result Std.U32 (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.Nested.instantiate_params self input e params = .ok (r, input')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.Nested.instantiate_params at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  exact nested_instantiate_params_loop_frameEq _ _ _ _ h

/-! ## Section 4: Nested Auxiliaries, Replacement, Zero-Rank Checks, and `generate_nested` -/

private theorem nested_add_auxiliary_ctor_pres (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.inductive.Nested} {input input' : Kernel.parse.Input}
    {j aux cn : Std.U32} {idx : Std.Usize} {us params : Slice Std.U32}
    {r : core.result.Result Std.U32 (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.Nested.add_auxiliary_ctor self input j aux idx cn us params =
      .ok (r, self', input')) :
    InputPres input input' := by
  unfold Kernel.inductive.Nested.add_auxiliary_ctor at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err _ => have := Result.ok_injective h; cases this; exact inputPres_refl _
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨r1, _⟩, _, h⟩
    cases r1 with
    | Err _ => have := Result.ok_injective h; cases this; exact inputPres_refl _
    | Ok val1 =>
      rcases bind_eq_ok h with ⟨s, hs, h⟩
      have hs_p : (match (generalizing := false) s with
          | .inl (_, e, _) => InputPres input { input with env := e }
          | .inr (_, _, i') => InputPres input i') := by
        cases val1 with
        | some an => have := Result.ok_injective hs; subst this; exact inputPres_refl _
        | none =>
          rcases bind_eq_ok hs with ⟨⟨o, e⟩, hrep, hs⟩
          have hp_env : InputPres input { input with env := e } :=
            inputPres_of_env_step (fun hna hnk heq hpos hni hcni =>
              env_replace_prefix_session_wf w64 hna hnk heq hpos hni hcni hrep)
              (env_replace_prefix_arena_base_eq hrep)
              (fun _ hf => let r := env_replace_prefix_name_intern_frames hf hrep; ⟨r.1, r.2.1⟩)
          rcases bind_eq_ok hs with ⟨r2, _, hs⟩
          cases r2 with
          | Ok _ => have := Result.ok_injective hs; subst this; exact hp_env
          | Err _ =>
            rcases bind_eq_ok hs with ⟨_, _, hs⟩
            have := Result.ok_injective hs; subst this; exact hp_env
      cases s with
      | inr _ => have := Result.ok_injective h; cases this; exact hs_p
      | inl t =>
        rcases t with ⟨self2, e, an⟩
        rcases bind_eq_ok h with ⟨⟨r2, t1⟩, _, h⟩
        cases r2 with
        | Err _ =>
          have := Result.ok_injective h; cases this
          exact inputPres_trans hs_p (inputPres_of_frameEq (sessionCoreFrameEq_with_t _ _))
        | Ok _ =>
          rcases bind_eq_ok h with ⟨⟨r3, input1⟩, hinst, h⟩
          have hp1 : InputPres input input1 :=
            inputPres_trans hs_p (inputPres_of_frameEq
              (sessionCoreFrameEq_trans (sessionCoreFrameEq_with_t _ _)
                (nested_instantiate_params_frameEq hinst)))
          cases r3 with
          | Err _ => have := Result.ok_injective h; cases this; exact hp1
          | Ok _ =>
            rcases bind_eq_ok h with ⟨⟨_, input2⟩, hbind, h⟩
            have hp2 : InputPres input input2 :=
              inputPres_trans hp1 (inputPres_of_frameEq (nested_bind_frameEq hbind))
            rcases bind_eq_ok h with ⟨arity, _, h⟩
            by_cases hlt : arity < self2.np
            · rw [ite_eq_left hlt] at h
              rcases bind_eq_ok h with ⟨_, _, h⟩
              have := Result.ok_injective h; cases this; exact hp2
            · rw [ite_eq_right hlt] at h
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              have := Result.ok_injective h; cases this; exact hp2

private theorem nested_auxiliary_name_loop_pres (w64 : System.Platform.numBits = 64)
    (j : Std.U32) :
    ∀ self i res,
      Kernel.inductive.Nested.auxiliary_name_loop self i j = .ok res →
      InputPres i res.2.1 := by
  partial_induct Kernel.inductive.Nested.auxiliary_name_loop
  intro _ ih self i res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨_, e⟩, hname, h⟩
  have hp1 : InputPres i { i with env := e } :=
    inputPres_of_env_step (fun hna hnk heq hpos hni hcni =>
      env_name_session_wf w64 hna hnk heq hpos hni hcni hname)
      (env_name_arena_base_eq hname)
      (fun _ hf => let r := env_name_name_intern_frames hf hname; ⟨r.1, r.2.1⟩)
  rcases bind_eq_ok h with ⟨⟨_, e1⟩, hrep, h⟩
  have hp2 : InputPres i { i with env := e1 } :=
    inputPres_trans hp1 (inputPres_of_env_step (fun hna hnk heq hpos hni hcni =>
      env_replace_prefix_session_wf w64 hna hnk heq hpos hni hcni hrep)
      (env_replace_prefix_arena_base_eq hrep)
      (fun _ hf => let r := env_replace_prefix_name_intern_frames hf hrep; ⟨r.1, r.2.1⟩))
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, e2⟩, happ, h⟩
  have hp3 : InputPres i { i with env := e2 } :=
    inputPres_trans hp2 (inputPres_of_env_step (fun hna hnk heq hpos hni hcni =>
      env_append_after_session_wf w64 hna hnk heq hpos hni hcni happ)
      (env_append_after_arena_base_eq happ)
      (fun _ hf => let r := env_append_after_name_intern_frames hf happ; ⟨r.1, r.2.1⟩))
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨b, _, h⟩
  cases b with
  | true =>
    replace h := ite_true_ok h
    exact inputPres_trans hp3 (ih _ { i with env := e2 } res h)
  | false =>
    replace h := ite_false_ok h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨b1, _⟩, _, h⟩
    cases b1 with
    | true =>
      replace h := ite_true_ok h
      exact inputPres_trans hp3 (ih _ { i with env := e2 } res h)
    | false =>
      replace h := ite_false_ok h
      have := Result.ok_injective h; subst this; exact hp3

private theorem nested_auxiliary_name_pres (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.inductive.Nested} {input input' : Kernel.parse.Input}
    {j : Std.U32}
    {r : core.result.Result Std.U32 (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.Nested.auxiliary_name self input j = .ok (r, self', input')) :
    InputPres input input' := by
  unfold Kernel.inductive.Nested.auxiliary_name at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨r0, _⟩, _, h⟩
  cases r0 with
  | Err _ => have := Result.ok_injective h; cases this; exact inputPres_refl _
  | Ok val =>
    cases val with
    | some _ => have := Result.ok_injective h; cases this; exact inputPres_refl _
    | none =>
      rcases bind_eq_ok h with ⟨⟨_, i1, _⟩, hloop, h⟩
      have := Result.ok_injective h; cases this
      exact nested_auxiliary_name_loop_pres w64 _ _ _ _ hloop

private theorem nested_add_auxiliary_loop_pres (w64 : System.Platform.numBits = 64)
    (us params : Slice Std.U32) (j aux : Std.U32) :
    ∀ iter self input auxctors res,
      Kernel.inductive.Nested.add_auxiliary_loop us params iter self input j aux auxctors =
        .ok res →
      match (generalizing := false) res with
      | .inl (_, input', _) => InputPres input input'
      | .inr (_, _, input') => InputPres input input' := by
  partial_induct Kernel.inductive.Nested.add_auxiliary_loop
  intro _ ih iter self input auxctors res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none => have := Result.ok_injective h; subst this; exact inputPres_refl _
  | some p =>
    rcases bind_eq_ok h with ⟨⟨r, self1, input1⟩, hctor, h⟩
    have hp1 := nested_add_auxiliary_ctor_pres w64 hctor
    cases r with
    | Err _ => have := Result.ok_injective h; subst this; exact hp1
    | Ok _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      have hrec := ih iter1 self1 input1 _ res h
      cases res with
      | inl _ => exact inputPres_trans hp1 hrec
      | inr _ => exact inputPres_trans hp1 hrec

private theorem nested_add_auxiliary_pres (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.inductive.Nested} {input input' : Kernel.parse.Input}
    {j : Std.U32} {us params : Slice Std.U32}
    {r : core.result.Result Std.U32 (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.Nested.add_auxiliary self input j us params = .ok (r, self', input')) :
    InputPres input input' := by
  unfold Kernel.inductive.Nested.add_auxiliary at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err _ => have := Result.ok_injective h; cases this; exact inputPres_refl _
  | Ok _ =>
    rcases bind_eq_ok h with ⟨jd, _, h⟩
    cases hjk : jd.kind with
    | Inductive _ _ _ _ _ _ _ _ _ =>
      rw [hjk] at h
      rcases bind_eq_ok h with ⟨⟨r1, self1, input1⟩, han, h⟩
      have hp1 := nested_auxiliary_name_pres w64 han
      cases r1 with
      | Err _ => have := Result.ok_injective h; cases this; exact hp1
      | Ok _ =>
        rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
        rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨⟨r2, _⟩, _, h⟩
        cases r2 with
        | Err _ =>
          have := Result.ok_injective h; cases this
          exact inputPres_trans hp1 (inputPres_of_frameEq (sessionCoreFrameEq_with_t _ _))
        | Ok _ =>
          rcases bind_eq_ok h with ⟨⟨r3, input2⟩, hinst, h⟩
          have hp2 : InputPres input input2 :=
            inputPres_trans hp1 (inputPres_of_frameEq
              (sessionCoreFrameEq_trans (sessionCoreFrameEq_with_t _ _)
                (nested_instantiate_params_frameEq hinst)))
          cases r3 with
          | Err _ => have := Result.ok_injective h; cases this; exact hp2
          | Ok _ =>
            rcases bind_eq_ok h with ⟨⟨_, input3⟩, hbind, h⟩
            have hp3 : InputPres input input3 :=
              inputPres_trans hp2 (inputPres_of_frameEq (nested_bind_frameEq hbind))
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨s2, hs2, h⟩
            have hp4 := nested_add_auxiliary_loop_pres w64 _ _ _ _ _ _ _ _ _ hs2
            cases s2 with
            | inr _ => have := Result.ok_injective h; cases this; exact inputPres_trans hp3 hp4
            | inl _ =>
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              have := Result.ok_injective h; cases this; exact inputPres_trans hp3 hp4
    | Axiom | Definition _ _ | Opaque | Quot _ | Constructor _ _ _
    | Recursor _ _ _ _ _ _ _ =>
      rw [hjk] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      have := Result.ok_injective h; cases this; exact inputPres_refl _

private theorem nested_replace_uncached_loop_pres (w64 : System.Platform.numBits = 64) :
    ∀ self input e f n empty np f1 n1 empty1 np1 args d all i v i1 i2 i3 v1 b b1 i4 i5 i6
      b2 b3 o us nested result «at» res,
      Kernel.inductive.Nested.replace_uncached_loop self input e f n empty np f1 n1 empty1 np1
        args d all i v i1 i2 i3 v1 b b1 i4 i5 i6 b2 b3 o us nested result «at» = .ok res →
      InputPres input res.2.2 := by
  partial_induct Kernel.inductive.Nested.replace_uncached_loop
  intro _ ih self input e f n empty np f1 n1 empty1 np1 args d all i v i1 i2 i3 v1 b b1 i4
    i5 i6 b2 b3 o us nested result «at» res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨s, hs, h⟩
  have hs_p : (match (generalizing := false) s with
      | .inl (_, _, input') => InputPres input input'
      | .inr t => InputPres input t.2.1) := by
    by_cases hlt : «at» < alloc.vec.Vec.len all
    · rw [ite_eq_left hlt] at hs
      rcases bind_eq_ok hs with ⟨j, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨⟨r, self1, input1⟩, haux, hs⟩
      have hp1 := nested_add_auxiliary_pres w64 haux
      cases r with
      | Err _ => have := Result.ok_injective hs; subst this; exact hp1
      | Ok _ =>
        rcases bind_eq_ok hs with ⟨⟨self2, input2, result1⟩, hstep, hs⟩
        have hp2 : InputPres input input2 := by
          by_cases hjn : j = n1
          · rw [ite_eq_left hjn] at hstep
            rcases bind_eq_ok hstep with ⟨⟨_, _⟩, _, hstep⟩
            rcases bind_eq_ok hstep with ⟨⟨_, _⟩, _, hstep⟩
            rcases bind_eq_ok hstep with ⟨_, _, hstep⟩
            rcases bind_eq_ok hstep with ⟨_, _, hstep⟩
            rcases bind_eq_ok hstep with ⟨⟨_, _⟩, _, hstep⟩
            have := Prod.mk.inj (Result.ok_injective hstep)
            have hi2 := (Prod.mk.inj this.2).1; subst hi2
            exact inputPres_trans hp1 (inputPres_of_frameEq (sessionCoreFrameEq_with_t _ _))
          · rw [ite_eq_right hjn] at hstep
            have := Prod.mk.inj (Result.ok_injective hstep)
            have hi2 := (Prod.mk.inj this.2).1; subst hi2
            exact hp1
        rcases bind_eq_ok hs with ⟨_, _, hs⟩
        have := Result.ok_injective hs; subst this; exact hp2
    · rw [ite_eq_right hlt] at hs
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      have := Result.ok_injective hs; subst this; exact inputPres_refl _
  cases s with
  | inl _ => have := Result.ok_injective h; subst this; exact hs_p
  | inr t =>
    exact inputPres_trans hs_p
      (ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h)

private theorem nested_replace_pres (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.inductive.Nested} {input input' : Kernel.parse.Input} {e : Std.U32}
    {r : core.result.Result Std.U32 (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.Nested.replace self input e = .ok (r, self', input')) :
    InputPres input input' := by
  have hgen :
      ∀ self input e res,
        Kernel.inductive.Nested.replace self input e = .ok res →
        InputPres input res.2.2 := by
    apply Kernel.inductive.Nested.replace.fixpoint_induct
      (motive_1 := fun f => ∀ self input e res, f self input e = .ok res → InputPres input res.2.2)
      (motive_2 := fun f => ∀ self input e res, f self input e = .ok res → InputPres input res.2.2)
    · admissible_ok_imp
    · admissible_ok_imp
    · intro f_ru ih_ru self input e res h
      dsimp only at h
      rcases bind_eq_ok h with ⟨o, _, h⟩
      cases o with
      | some _ => have := Result.ok_injective h; subst this; exact inputPres_refl _
      | none =>
        rcases bind_eq_ok h with ⟨⟨r, self1, input1⟩, hru, h⟩
        have hp1 := ih_ru _ _ _ _ hru
        cases r with
        | Err _ => have := Result.ok_injective h; subst this; exact hp1
        | Ok _ =>
          rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
          have := Result.ok_injective h; subst this; exact hp1
    · intro f_r ih_r self input e res h
      dsimp only at h
      rcases bind_eq_ok h with ⟨o, _, h⟩
      cases o with
      | none =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨nv, _, h⟩
        cases nv with
        | App a b =>
          rcases bind_eq_ok h with ⟨⟨r, self1, input1⟩, hr1, h⟩
          have hp1 := ih_r _ _ _ _ hr1
          cases r with
          | Err _ => have := Result.ok_injective h; subst this; exact hp1
          | Ok _ =>
            rcases bind_eq_ok h with ⟨⟨r1, self2, input2⟩, hr2, h⟩
            have hp2 := inputPres_trans hp1 (ih_r _ _ _ _ hr2)
            cases r1 with
            | Err _ => have := Result.ok_injective h; subst this; exact hp2
            | Ok _ =>
              rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
              have := Result.ok_injective h; subst this
              exact inputPres_trans hp2 (inputPres_of_frameEq (sessionCoreFrameEq_with_t _ _))
        | Lam a b =>
          rcases bind_eq_ok h with ⟨⟨r, self1, input1⟩, hr1, h⟩
          have hp1 := ih_r _ _ _ _ hr1
          cases r with
          | Err _ => have := Result.ok_injective h; subst this; exact hp1
          | Ok _ =>
            rcases bind_eq_ok h with ⟨⟨r1, self2, input2⟩, hr2, h⟩
            have hp2 := inputPres_trans hp1 (ih_r _ _ _ _ hr2)
            cases r1 with
            | Err _ => have := Result.ok_injective h; subst this; exact hp2
            | Ok _ =>
              rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
              have := Result.ok_injective h; subst this
              exact inputPres_trans hp2 (inputPres_of_frameEq (sessionCoreFrameEq_with_t _ _))
        | Pi a b =>
          rcases bind_eq_ok h with ⟨⟨r, self1, input1⟩, hr1, h⟩
          have hp1 := ih_r _ _ _ _ hr1
          cases r with
          | Err _ => have := Result.ok_injective h; subst this; exact hp1
          | Ok _ =>
            rcases bind_eq_ok h with ⟨⟨r1, self2, input2⟩, hr2, h⟩
            have hp2 := inputPres_trans hp1 (ih_r _ _ _ _ hr2)
            cases r1 with
            | Err _ => have := Result.ok_injective h; subst this; exact hp2
            | Ok _ =>
              rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
              have := Result.ok_injective h; subst this
              exact inputPres_trans hp2 (inputPres_of_frameEq (sessionCoreFrameEq_with_t _ _))
        | Let a b c =>
          rcases bind_eq_ok h with ⟨⟨r, self1, input1⟩, hr1, h⟩
          have hp1 := ih_r _ _ _ _ hr1
          cases r with
          | Err _ => have := Result.ok_injective h; subst this; exact hp1
          | Ok _ =>
            rcases bind_eq_ok h with ⟨⟨r1, self2, input2⟩, hr2, h⟩
            have hp2 := inputPres_trans hp1 (ih_r _ _ _ _ hr2)
            cases r1 with
            | Err _ => have := Result.ok_injective h; subst this; exact hp2
            | Ok _ =>
              rcases bind_eq_ok h with ⟨⟨r2, self3, input3⟩, hr3, h⟩
              have hp3 := inputPres_trans hp2 (ih_r _ _ _ _ hr3)
              cases r2 with
              | Err _ => have := Result.ok_injective h; subst this; exact hp3
              | Ok _ =>
                rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
                have := Result.ok_injective h; subst this
                exact inputPres_trans hp3 (inputPres_of_frameEq (sessionCoreFrameEq_with_t _ _))
        | Proj _ _ a =>
          rcases bind_eq_ok h with ⟨⟨r, self1, input1⟩, hr1, h⟩
          have hp1 := ih_r _ _ _ _ hr1
          cases r with
          | Err _ => have := Result.ok_injective h; subst this; exact hp1
          | Ok _ =>
            rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
            have := Result.ok_injective h; subst this
            exact inputPres_trans hp1 (inputPres_of_frameEq (sessionCoreFrameEq_with_t _ _))
        | Bound _ | Free _ | «Sort» _ | Const _ _ | Nat | Str =>
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
          have := Result.ok_injective h; subst this
          exact inputPres_of_frameEq (sessionCoreFrameEq_with_t _ _)
      | some t =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨d2, _, h⟩
        cases hdk : d2.kind with
        | Inductive _ _ _ _ _ _ _ _ _ =>
          rw [hdk] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨⟨b2, _⟩, _, h⟩
          cases b2 with
          | true =>
            replace h := ite_true_ok h
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            have := Result.ok_injective h; subst this; exact inputPres_refl _
          | false =>
            replace h := ite_false_ok h
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨⟨_, t1⟩, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨⟨o1, _⟩, _, h⟩
            cases o1 with
            | none =>
              rcases bind_eq_ok h with ⟨_, _, h⟩
              exact inputPres_trans (inputPres_of_frameEq (sessionCoreFrameEq_with_t _ _))
                (nested_replace_uncached_loop_pres w64 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h)
            | some _ =>
              rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
              rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
              have := Result.ok_injective h; subst this
              exact inputPres_of_frameEq (sessionCoreFrameEq_with_t _ _)
        | Axiom | Definition _ _ | Opaque | Quot _ | Constructor _ _ _
        | Recursor _ _ _ _ _ _ _ => rw [hdk] at h; simp at h
  exact hgen self input e (r, self', input') h

private theorem nested_replace_ctors_loop_pres (w64 : System.Platform.numBits = 64) :
    ∀ self input idx res,
      Kernel.inductive.Nested.replace_ctors_loop self input idx = .ok res →
      InputPres input res.2.2 := by
  partial_induct Kernel.inductive.Nested.replace_ctors_loop
  intro _ ih self input idx res h
  dsimp only at h
  by_cases hlt : idx < alloc.vec.Vec.len self.ctors
  · rw [ite_eq_left hlt] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨i1, _, h⟩
    by_cases hlt2 : i1 < alloc.vec.Vec.len self.params
    · rw [ite_eq_left hlt2] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      have := Result.ok_injective h; subst this; exact inputPres_refl _
    · rw [ite_eq_right hlt2] at h
      rcases bind_eq_ok h with ⟨⟨r, input1⟩, hinst, h⟩
      have hp1 := inputPres_of_frameEq (nested_instantiate_params_frameEq hinst)
      cases r with
      | Err _ => have := Result.ok_injective h; subst this; exact hp1
      | Ok _ =>
        rcases bind_eq_ok h with ⟨⟨r1, self1, input2⟩, hrep, h⟩
        have hp2 := inputPres_trans hp1 (nested_replace_pres w64 hrep)
        cases r1 with
        | Err _ => have := Result.ok_injective h; subst this; exact hp2
        | Ok _ =>
          rcases bind_eq_ok h with ⟨⟨_, input3⟩, hbind, h⟩
          have hp3 := inputPres_trans hp2 (inputPres_of_frameEq (nested_bind_frameEq hbind))
          rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          exact inputPres_trans hp3 (ih _ input3 _ res h)
  · rw [ite_eq_right hlt] at h
    have := Result.ok_injective h; subst this; exact inputPres_refl _

private theorem nested_replace_ctors_pres (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.inductive.Nested} {input input' : Kernel.parse.Input}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.Nested.replace_ctors self input = .ok (r, self', input')) :
    InputPres input input' :=
  nested_replace_ctors_loop_pres w64 _ _ _ _ h

private theorem nested_new_inner_frameEq
    {input input' : Kernel.parse.Input} {config : Kernel.limits.Config}
    {checks checks' : Kernel.nbe.Store} {inds : Slice Kernel.inductive.Ind}
    {ctors : Slice Kernel.inductive.Ctor} {skip_containers : alloc.vec.Vec Std.U32}
    {local_names : Option Std.U32}
    {r : core.result.Result Kernel.inductive.Nested (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.Nested.new_inner input config checks inds ctors skip_containers
      local_names = .ok (r, input', checks')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.Nested.new_inner at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨params, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  cases params with
  | Err _ => have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_with_t _ _
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_with_t _ _

private theorem nested_new_template_frameEq
    {input input' : Kernel.parse.Input} {config : Kernel.limits.Config}
    {checks checks' : Kernel.nbe.Store} {inds : Slice Kernel.inductive.Ind}
    {ctors : Slice Kernel.inductive.Ctor} {skip_containers : alloc.vec.Vec Std.U32}
    {r : core.result.Result Kernel.inductive.Nested (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.Nested.new_template input config checks inds ctors skip_containers =
      .ok (r, input', checks')) :
    SessionCoreFrameEq input input' :=
  nested_new_inner_frameEq h

private theorem nested_new_frameEq
    {input input' : Kernel.parse.Input} {config : Kernel.limits.Config}
    {checks checks' : Kernel.nbe.Store} {inds : Slice Kernel.inductive.Ind}
    {ctors : Slice Kernel.inductive.Ctor}
    {r : core.result.Result Kernel.inductive.Nested (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.Nested.new input config checks inds ctors = .ok (r, input', checks')) :
    SessionCoreFrameEq input input' :=
  nested_new_inner_frameEq h

private theorem nested_zero_rank_nested_family_loop0_loop0_frameEq
    (k_all g_auxs us p_args : Slice Std.U32) :
    ∀ iter n input k_np target_map k_inds k_ctors tmpl_checks n1 found_pairs res,
      Kernel.inductive.Nested.zero_rank_nested_family_loop0_loop0 k_all g_auxs us p_args iter n
        input k_np target_map k_inds k_ctors tmpl_checks n1 found_pairs = .ok res →
      match (generalizing := false) res with
      | .inl (_, input', _) => SessionCoreFrameEq input input'
      | .inr (_, input', _) => SessionCoreFrameEq input input' := by
  partial_induct Kernel.inductive.Nested.zero_rank_nested_family_loop0_loop0
  intro _ ih iter n input k_np target_map k_inds k_ctors tmpl_checks n1 found_pairs res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
  | some p =>
    rcases bind_eq_ok h with ⟨⟨r, t⟩, _, h⟩
    rcases bind_eq_ok h with ⟨s1, hs1, h⟩
    have hs1_p : (match (generalizing := false) s1 with
        | .inl (_, input') => SessionCoreFrameEq input input'
        | .inr t1 => SessionCoreFrameEq input t1.2.1) := by
      cases r with
      | Err _ => have := Result.ok_injective hs1; subst this; exact sessionCoreFrameEq_with_t _ _
      | Ok _ =>
        rcases bind_eq_ok hs1 with ⟨⟨_, input1⟩, hbind, hs1⟩
        have hf1 := sessionCoreFrameEq_trans (sessionCoreFrameEq_with_t _ _)
          (nested_bind_frameEq hbind)
        rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
        rcases bind_eq_ok hs1 with ⟨⟨r1, input2⟩, hinst, hs1⟩
        have hf2 := sessionCoreFrameEq_trans hf1 (nested_instantiate_params_frameEq hinst)
        rcases bind_eq_ok hs1 with ⟨s3, hs3, hs1⟩
        have hs3_p : (match (generalizing := false) s3 with
            | .inl (_, input') => SessionCoreFrameEq input input'
            | .inr t1 => SessionCoreFrameEq input t1.2.1) := by
          cases r1 with
          | Err _ => have := Result.ok_injective hs3; subst this; exact hf2
          | Ok _ =>
            rcases bind_eq_ok hs3 with ⟨o1, _, hs3⟩
            cases o1 with
            | none =>
              rcases bind_eq_ok hs3 with ⟨_, _, hs3⟩
              have := Result.ok_injective hs3; subst this; exact hf2
            | some _ =>
              rcases bind_eq_ok hs3 with ⟨⟨_, _⟩, _, hs3⟩
              rcases bind_eq_ok hs3 with ⟨_, _, hs3⟩
              have := Result.ok_injective hs3; subst this; exact hf2
        cases s3 with
        | inl _ => have := Result.ok_injective hs1; subst this; exact hs3_p
        | inr _ => have := Result.ok_injective hs1; subst this; exact hs3_p
    cases s1 with
    | inl _ => have := Result.ok_injective h; subst this; exact hs1_p
    | inr _ =>
      have hrec := ih _ _ _ _ _ _ _ _ _ _ res h
      cases res with
      | inl _ => exact sessionCoreFrameEq_trans hs1_p hrec
      | inr _ => exact sessionCoreFrameEq_trans hs1_p hrec

private theorem nested_zero_rank_nested_family_loop0_loop1_frameEq
    (k_all : Slice Std.U32) :
    ∀ iter self i k_np target_map k_inds k_ctors j iter1 j1 i1 v i2 params indices ctors b b1
      i3 v1 i4 i5 b2 b3 o params1 indices1 cs res,
      Kernel.inductive.Nested.zero_rank_nested_family_loop0_loop1 k_all iter self i k_np
        target_map k_inds k_ctors j iter1 j1 i1 v i2 params indices ctors b b1 i3 v1 i4 i5 b2
        b3 o params1 indices1 cs = .ok res →
      match (generalizing := false) res with
      | .inl (i', _, _) => i' = i
      | .inr (_, i') => i' = i := by
  partial_induct Kernel.inductive.Nested.zero_rank_nested_family_loop0_loop1
  intro _ ih iter self i k_np target_map k_inds k_ctors j iter1 j1 i1 v i2 params indices ctors
    b b1 i3 v1 i4 i5 b2 b3 o params1 indices1 cs res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o1, iter2⟩, _, h⟩
  cases o1 with
  | none =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    have := Result.ok_injective h; subst this; rfl
  | some _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨r, _, h⟩
    rcases bind_eq_ok h with ⟨s, hs, h⟩
    have hs_p : (match (generalizing := false) s with
        | .inl _ => True
        | .inr t => t.2.1 = i) := by
      cases r with
      | Err _ => have := Result.ok_injective hs; subst this; trivial
      | Ok _ =>
        rcases bind_eq_ok hs with ⟨cnd, _, hs⟩
        cases hck : cnd.kind with
        | Constructor _ _ _ =>
          rw [hck] at hs
          rcases bind_eq_ok hs with ⟨_, _, hs⟩
          have := Result.ok_injective hs; subst this; rfl
        | Axiom | Definition _ _ | Opaque | Quot _ | Inductive _ _ _ _ _ _ _ _ _
        | Recursor _ _ _ _ _ _ _ =>
          rw [hck] at hs
          rcases bind_eq_ok hs with ⟨_, _, hs⟩
          have := Result.ok_injective hs; subst this; trivial
    cases s with
    | inl _ => have := Result.ok_injective h; subst this; rfl
    | inr t =>
      have hrec := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ res h
      cases res with
      | inl _ => exact hrec.trans hs_p
      | inr _ => exact hrec.trans hs_p

private theorem nested_zero_rank_nested_family_loop0_pres (w64 : System.Platform.numBits = 64)
    (k_all g_auxs us p_args : Slice Std.U32) (self : Kernel.inductive.Nested)
    (k_np : Std.Usize)
    (target_map : std.collections.hash.map.HashMap Std.U32 Std.U32
      Kernel.rustc_hash.FxBuildHasher alloc.alloc.Global) :
    ∀ iter input k_inds k_ctors res,
      Kernel.inductive.Nested.zero_rank_nested_family_loop0 k_all g_auxs us p_args iter self
        input k_np target_map k_inds k_ctors = .ok res →
      InputPres input res.2.1 := by
  partial_induct Kernel.inductive.Nested.zero_rank_nested_family_loop0
  intro _ ih iter input k_inds k_ctors res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨r, input1, _⟩, hnt, h⟩
    have hp1 := inputPres_of_frameEq (nested_new_template_frameEq hnt)
    cases r with
    | Err _ => have := Result.ok_injective h; subst this; exact hp1
    | Ok _ =>
      rcases bind_eq_ok h with ⟨⟨r1, _, input2⟩, hrc, h⟩
      have hp2 := inputPres_trans hp1 (nested_replace_ctors_pres w64 hrc)
      cases r1 with
      | Err _ => have := Result.ok_injective h; subst this; exact hp2
      | Ok _ =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨s2, hs2, h⟩
        have hf3 := nested_zero_rank_nested_family_loop0_loop0_frameEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs2
        cases s2 with
        | inl _ => have := Result.ok_injective h; subst this; exact inputPres_trans hp2 (inputPres_of_frameEq hf3)
        | inr _ => have := Result.ok_injective h; subst this; exact inputPres_trans hp2 (inputPres_of_frameEq hf3)
  | some _ =>
    rcases bind_eq_ok h with ⟨r, _, h⟩
    cases r with
    | Err _ => have := Result.ok_injective h; subst this; exact inputPres_refl _
    | Ok _ =>
      rcases bind_eq_ok h with ⟨jd, _, h⟩
      cases hjk : jd.kind with
      | Inductive _ _ _ _ _ _ _ _ _ =>
        rw [hjk] at h
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨s, hs, h⟩
        have hs_eq := nested_zero_rank_nested_family_loop0_loop1_frameEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs
        cases s with
        | inl t =>
          rcases t with ⟨i4, v1, v2⟩
          have hi4 : i4 = input := hs_eq
          dsimp only at h
          rw [hi4] at h
          exact ih iter1 input _ _ res h
        | inr p =>
          rcases p with ⟨r1, i4⟩
          have hi4 : i4 = input := hs_eq
          have := Result.ok_injective h; subst this
          rw [hi4]; exact inputPres_refl _
      | Axiom | Definition _ _ | Opaque | Quot _ | Constructor _ _ _
      | Recursor _ _ _ _ _ _ _ =>
        rw [hjk] at h
        rcases bind_eq_ok h with ⟨_, _, h⟩
        have := Result.ok_injective h; subst this; exact inputPres_refl _

private theorem nested_zero_rank_nested_family_pres (w64 : System.Platform.numBits = 64)
    {self : Kernel.inductive.Nested} {input input' : Kernel.parse.Input}
    {k_np : Std.Usize} {k_all g_auxs us p_args : Slice Std.U32}
    {target_map target_map' : std.collections.hash.map.HashMap Std.U32 Std.U32
      Kernel.rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r : core.result.Result
      (alloc.vec.Vec (Std.Usize × alloc.vec.Vec Std.U32 × alloc.vec.Vec Kernel.inductive.Ctor))
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.Nested.zero_rank_nested_family self input k_np k_all g_auxs us p_args
      target_map = .ok (r, input', target_map')) :
    InputPres input input' := by
  unfold Kernel.inductive.Nested.zero_rank_nested_family at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  exact nested_zero_rank_nested_family_loop0_pres w64 _ _ _ _ _ _ _ _ _ _ _ _ h

private theorem nested_check_zero_rank_inner_loop1_pres (w64 : System.Platform.numBits = 64)
    (n : Kernel.inductive.Nested) (ngroups : Std.Usize)
    (group_of : std.collections.hash.map.HashMap Std.U32 Std.Usize
      Kernel.rustc_hash.FxBuildHasher alloc.alloc.Global) :
    ∀ iter input edges res,
      Kernel.inductive.Nested.check_zero_rank_inner_loop1 iter n input ngroups group_of edges =
        .ok res →
      InputPres input res.2 := by
  partial_induct Kernel.inductive.Nested.check_zero_rank_inner_loop1
  intro _ ih iter input edges res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    have := Result.ok_injective h; subst this; exact inputPres_refl _
  | some _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨p_args, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨nv, _, h⟩
    cases nv with
    | Const _ _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨r, _, h⟩
      cases r with
      | Err _ => have := Result.ok_injective h; subst this; exact inputPres_refl _
      | Ok _ =>
        rcases bind_eq_ok h with ⟨cd, _, h⟩
        cases hck : cd.kind with
        | Inductive k_np _ _ _ _ k_nested _ _ _ =>
          rw [hck] at h
          dsimp only at h
          by_cases hlt : alloc.vec.Vec.len p_args < k_np
          · rw [ite_eq_left hlt] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩
            have := Result.ok_injective h; subst this; exact inputPres_refl _
          · rw [ite_eq_right hlt] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
            rcases bind_eq_ok h with ⟨s2, hs2, h⟩
            have hs2_p : (match (generalizing := false) s2 with
                | .inl (input1, _, _) => InputPres input input1
                | .inr (_, input1) => InputPres input input1) := by
              by_cases hkn : k_nested = 0#usize
              · rw [ite_eq_left hkn] at hs2
                rcases bind_eq_ok hs2 with ⟨r1, _, hs2⟩
                cases r1 with
                | Ok _ => have := Result.ok_injective hs2; subst this; exact inputPres_refl _
                | Err _ => have := Result.ok_injective hs2; subst this; exact inputPres_refl _
              · rw [ite_eq_right hkn] at hs2
                rcases bind_eq_ok hs2 with ⟨⟨r1, input1, _⟩, hzn, hs2⟩
                have hp1 := nested_zero_rank_nested_family_pres w64 hzn
                cases r1 with
                | Ok _ => have := Result.ok_injective hs2; subst this; exact hp1
                | Err _ => have := Result.ok_injective hs2; subst this; exact hp1
            cases s2 with
            | inr _ => have := Result.ok_injective h; subst this; exact hs2_p
            | inl t =>
              rcases bind_eq_ok h with ⟨⟨r1, _⟩, _, h⟩
              cases r1 with
              | Err _ => have := Result.ok_injective h; subst this; exact hs2_p
              | Ok _ => exact inputPres_trans hs2_p (ih iter1 _ _ res h)
        | Axiom | Definition _ _ | Opaque | Quot _ | Constructor _ _ _
        | Recursor _ _ _ _ _ _ _ =>
          rw [hck] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩
          have := Result.ok_injective h; subst this; exact inputPres_refl _
    | Bound _ | Free _ | «Sort» _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _
    | Nat | Str | Proj _ _ _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      have := Result.ok_injective h; subst this; exact inputPres_refl _

private theorem nested_check_zero_rank_inner_pres (w64 : System.Platform.numBits = 64)
    {self : Kernel.inductive.Nested} {input input' : Kernel.parse.Input}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.Nested.check_zero_rank_inner self input = .ok (r, input')) :
    InputPres input input' := by
  unfold Kernel.inductive.Nested.check_zero_rank_inner at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  exact nested_check_zero_rank_inner_loop1_pres w64 _ _ _ _ _ _ _ h

private theorem nested_check_zero_rank_loop_frameEq :
    ∀ self i result g res,
      Kernel.inductive.Nested.check_zero_rank_loop self i result g = .ok res →
      res.2.1 = i := by
  partial_induct Kernel.inductive.Nested.check_zero_rank_loop
  intro _ ih self i result g res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨s, hs, h⟩
  have hs_p : (match (generalizing := false) s with
      | .inl _ => True
      | .inr t => t.2.1 = i) := by
    by_cases hlt : g < alloc.vec.Vec.len self.groups
    · rw [ite_eq_left hlt] at hs
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨⟨_, _⟩, _, hs⟩
      rcases bind_eq_ok hs with ⟨⟨_, _⟩, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨s2, _, hs⟩
      cases s2 with
      | inr _ => have := Result.ok_injective hs; subst this; trivial
      | inl _ =>
        rcases bind_eq_ok hs with ⟨_, _, hs⟩
        have := Result.ok_injective hs; subst this; rfl
    · rw [ite_eq_right hlt] at hs
      have := Result.ok_injective hs; subst this; trivial
  cases s with
  | inl _ => have := Result.ok_injective h; subst this; rfl
  | inr _ => exact (ih _ _ _ _ _ h).trans hs_p

private theorem nested_check_zero_rank_pres (w64 : System.Platform.numBits = 64)
    {self : Kernel.inductive.Nested} {input input' : Kernel.parse.Input} {result : Std.U32}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.Nested.check_zero_rank self input result = .ok (r, input')) :
    InputPres input input' := by
  unfold Kernel.inductive.Nested.check_zero_rank at h
  rcases bind_eq_ok h with ⟨b, _, h⟩
  cases b with
  | true =>
    replace h := ite_true_ok h
    have := Result.ok_injective h; cases this; exact inputPres_refl _
  | false =>
    replace h := ite_false_ok h
    rcases bind_eq_ok h with ⟨⟨_, i, hnc⟩, hloop, h⟩
    have hi : i = input := nested_check_zero_rank_loop_frameEq _ _ _ _ _ hloop
    rw [hi] at h
    change (if hnc = true then _ else _) = _ at h
    cases hnc with
    | false =>
      replace h := ite_false_ok h
      have := Result.ok_injective h; cases this; exact inputPres_refl _
    | true =>
      replace h := ite_true_ok h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨⟨_, input1⟩, hinner, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      have := Result.ok_injective h; cases this
      exact inputPres_trans (nested_check_zero_rank_inner_pres w64 hinner)
        (inputPres_of_frameEq (sessionCoreFrameEq_with_t _ _))

private theorem inductive_generate_nested_tail_frameEq
    {input5 input' : Kernel.parse.Input} {config : Kernel.limits.Config}
    {checks3 checks' : Kernel.nbe.Store} {nested : Kernel.inductive.Nested}
    {inds : Slice Kernel.inductive.Ind} {ctors : Slice Kernel.inductive.Ctor}
    {recursive reflexive : Bool} {nnested : Std.Usize} {result : Std.U32}
    {index_levels : alloc.vec.Vec Std.U32} {restored : alloc.vec.Vec Kernel.env.Decl}
    {r : core.result.Result
      (alloc.vec.Vec Kernel.env.Decl × Bool × Bool × Std.Usize × Std.U32 × alloc.vec.Vec Std.U32)
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h :
      (do
        let checks4 ← Kernel.nbe.Store.reset_keeping_verdicts checks3
        let s1 := alloc.vec.Vec.deref index_levels
        let (r6, input6) ←
          Kernel.inductive.declare_inductives input5 inds recursive result s1
        let r7 ←
          core.result.Result.map_err
            Kernel.inductive.generate_nested.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
            r6 (input6, inds, ctors, restored)
        match r7 with
        | core.result.Result.Ok _ =>
          let (r8, input7, checks5) ←
            Kernel.inductive.Nested.check_original_ctors nested input6 checks4 inds ctors result
          let r9 ←
            core.result.Result.map_err
              Kernel.inductive.generate_nested.closure_3.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
              r8 (input7, inds, ctors, restored)
          match r9 with
          | core.result.Result.Ok _ =>
            let (r10, input8, checks6) ←
              Kernel.inductive.Nested.check_occurrences nested input7 checks5
            let r11 ←
              core.result.Result.map_err
                Kernel.inductive.generate_nested.closure_4.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                r10 (input8, inds, ctors, restored)
            match r11 with
            | core.result.Result.Ok _ =>
              let i ← Slice.index_usize inds 0#usize
              let (r12, input9) ←
                Kernel.inductive.declare_constructors input8 ctors i.params
              let r13 ←
                core.result.Result.map_err
                  Kernel.inductive.generate_nested.closure_5.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                  r12 (input9, inds, ctors, restored)
              match r13 with
              | core.result.Result.Ok _ =>
                let a ← Kernel.parse.views.Input.context input9
                let c1 ← lift (alloc.sync.Arc.deref a)
                let known ← Kernel.synthetic.Context.impl.known c1
                let s2 := alloc.vec.Vec.deref restored
                let r14 ←
                  Kernel.inductive.dependencies.check input9 known inds ctors s2
                let r15 ←
                  core.result.Result.map_err
                    Kernel.inductive.generate_nested.closure_6.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                    r14 (input9, inds, ctors, restored)
                match r15 with
                | core.result.Result.Ok _ =>
                  let s3 := alloc.vec.Vec.deref restored
                  let v ← Kernel.inductive.without_rules s3
                  let s4 := alloc.vec.Vec.deref v
                  let (r16, input10) ← Kernel.inductive.declare input9 s4
                  let r17 ←
                    core.result.Result.map_err
                      Kernel.inductive.generate_nested.closure_7.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                      r16 (input10, inds, ctors, restored)
                  match r17 with
                  | core.result.Result.Ok _ =>
                    let s5 := alloc.vec.Vec.deref restored
                    let (r18, input11, checks7) ←
                      Kernel.inductive.check_all_restored input10 config checks6 s5
                    let r19 ←
                      core.result.Result.map_err
                        Kernel.inductive.generate_nested.closure_8.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                        r18 (input11, inds, ctors, restored)
                    match r19 with
                    | core.result.Result.Ok _ =>
                      let s6 := alloc.vec.Vec.deref restored
                      let (r20, input12, checks8) ←
                        Kernel.inductive.check_computation_rules input11 config checks7 s6
                      let r21 ←
                        core.result.Result.map_err
                          Kernel.inductive.generate_nested.closure_9.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                          r20 (input12, inds, ctors, restored)
                      match r21 with
                      | core.result.Result.Ok _ =>
                        let s7 := alloc.vec.Vec.deref restored
                        let (input13, checks9) ←
                          Kernel.inductive.install_rules input12 checks8 s7
                        _root_.Aeneas.Std.Result.ok
                          (core.result.Result.Ok (restored, recursive, reflexive, nnested, result,
                          index_levels), input13, checks9)
                      | core.result.Result.Err e =>
                        _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, input12, checks8)
                    | core.result.Result.Err e =>
                      _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, input11, checks7)
                  | core.result.Result.Err e =>
                    _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, input10, checks6)
                | core.result.Result.Err e =>
                  _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, input9, checks6)
              | core.result.Result.Err e =>
                _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, input9, checks6)
            | core.result.Result.Err e =>
              _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, input8, checks6)
          | core.result.Result.Err e =>
            _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, input7, checks5)
        | core.result.Result.Err e =>
          _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, input6, checks4)) =
        .ok (r, input', checks')) :
    SessionCoreFrameEq input5 input' := by
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, input6⟩, hdi, h⟩
  have hf6 := declare_inductives_frameEq hdi
  rcases bind_eq_ok h with ⟨r7, _, h⟩
  cases r7 with
  | Err _ => have := Result.ok_injective h; cases this; exact hf6
  | Ok _ =>
    rcases bind_eq_ok h with ⟨⟨_, input7, _⟩, hcoc, h⟩
    have hf7 := sessionCoreFrameEq_trans hf6 (nested_check_original_ctors_frameEq hcoc)
    rcases bind_eq_ok h with ⟨r9, _, h⟩
    cases r9 with
    | Err _ => have := Result.ok_injective h; cases this; exact hf7
    | Ok _ =>
      rcases bind_eq_ok h with ⟨⟨_, input8, _⟩, hco, h⟩
      have hf8 := sessionCoreFrameEq_trans hf7 (nested_check_occurrences_frameEq hco)
      rcases bind_eq_ok h with ⟨r11, _, h⟩
      cases r11 with
      | Err _ => have := Result.ok_injective h; cases this; exact hf8
      | Ok _ =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨⟨_, input9⟩, hdc, h⟩
        have hf9 := sessionCoreFrameEq_trans hf8 (inductive_declare_constructors_frameEq hdc)
        rcases bind_eq_ok h with ⟨r13, _, h⟩
        cases r13 with
        | Err _ => have := Result.ok_injective h; cases this; exact hf9
        | Ok _ =>
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨r15, _, h⟩
          cases r15 with
          | Err _ => have := Result.ok_injective h; cases this; exact hf9
          | Ok _ =>
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨⟨_, input10⟩, hdec, h⟩
            have hf10 := sessionCoreFrameEq_trans hf9 (inductive_declare_frameEq hdec)
            rcases bind_eq_ok h with ⟨r17, _, h⟩
            cases r17 with
            | Err _ => have := Result.ok_injective h; cases this; exact hf10
            | Ok _ =>
              rcases bind_eq_ok h with ⟨⟨_, input11, _⟩, hcar, h⟩
              have hf11 := sessionCoreFrameEq_trans hf10 (inductive_check_all_restored_frameEq hcar)
              rcases bind_eq_ok h with ⟨r19, _, h⟩
              cases r19 with
              | Err _ => have := Result.ok_injective h; cases this; exact hf11
              | Ok _ =>
                rcases bind_eq_ok h with ⟨⟨_, input12, _⟩, hccr, h⟩
                have hf12 := sessionCoreFrameEq_trans hf11
                  (inductive_check_computation_rules_frameEq hccr)
                rcases bind_eq_ok h with ⟨r21, _, h⟩
                cases r21 with
                | Err _ => have := Result.ok_injective h; cases this; exact hf12
                | Ok _ =>
                  rcases bind_eq_ok h with ⟨⟨_, _⟩, hir, h⟩
                  have := Result.ok_injective h; cases this
                  exact sessionCoreFrameEq_trans hf12 (inductive_install_rules_frameEq hir)

private theorem inductive_generate_nested_pres (w64 : System.Platform.numBits = 64)
    {input input' : Kernel.parse.Input} {config : Kernel.limits.Config}
    {checks checks' : Kernel.nbe.Store} {inds : Slice Kernel.inductive.Ind}
    {ctors : Slice Kernel.inductive.Ctor} {recnames : Slice Std.U32}
    {records : Kernel.inductive.BlockRecords}
    {r : core.result.Result
      (alloc.vec.Vec Kernel.env.Decl × Bool × Bool × Std.Usize × Std.U32 × alloc.vec.Vec Std.U32)
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.generate_nested input config checks inds ctors recnames records =
      .ok (r, input', checks')) :
    InputPres input input' := by
  unfold Kernel.inductive.generate_nested at h
  rcases bind_eq_ok h with ⟨b, _, h⟩
  cases b with
  | false =>
    replace h := ite_false_ok h
    rcases bind_eq_ok h with ⟨⟨r0, input1, _⟩, hgen, h⟩
    have hp1 := inductive_generate_pres w64 hgen
    cases r0 with
    | Ok _ => have := Result.ok_injective h; cases this; exact hp1
    | Err _ => have := Result.ok_injective h; cases this; exact hp1
  | true =>
    replace h := ite_true_ok h
    rcases bind_eq_ok h with ⟨⟨r0, input1, _⟩, hnew, h⟩
    have hp1 := inputPres_of_frameEq (nested_new_frameEq hnew)
    cases r0 with
    | Err _ => have := Result.ok_injective h; cases this; exact hp1
    | Ok val =>
      rcases bind_eq_ok h with ⟨⟨r1, val1, input2⟩, hrc, h⟩
      have hp2 := inputPres_trans hp1 (nested_replace_ctors_pres w64 hrc)
      cases r1 with
      | Err _ => have := Result.ok_injective h; cases this; exact hp2
      | Ok _ =>
        rcases bind_eq_ok h with ⟨r2, _, h⟩
        cases r2 with
        | Err _ => have := Result.ok_injective h; cases this; exact hp2
        | Ok _ =>
          rcases bind_eq_ok h with ⟨s, hs, h⟩
          have hs_p : (match (generalizing := false) s with
              | .inl _ => True
              | .inr (_, i', _) => i' = input2) := by
            cases records with
            | Generated => have := Result.ok_injective hs; subst this; trivial
            | Export _ =>
              rcases bind_eq_ok hs with ⟨_, _, hs⟩
              rcases bind_eq_ok hs with ⟨⟨b1, _⟩, _, hs⟩
              cases b1 with
              | false =>
                replace hs := ite_false_ok hs
                have := Result.ok_injective hs; subst this; trivial
              | true =>
                replace hs := ite_true_ok hs
                rcases bind_eq_ok hs with ⟨_, _, hs⟩
                have := Result.ok_injective hs; subst this; rfl
          cases s with
          | inr t =>
            have := Result.ok_injective h; cases this
            exact hs_p ▸ hp2
          | inl _ =>
            dsimp only at h
            by_cases hnn : alloc.vec.Vec.len val1.mapping = 0#usize
            · rw [ite_eq_left hnn] at h
              rcases bind_eq_ok h with ⟨_, _, h⟩
              have := Result.ok_injective h; cases this; exact hp2
            · rw [ite_eq_right hnn] at h
              rcases bind_eq_ok h with ⟨nested, _, h⟩
              rcases bind_eq_ok h with ⟨⟨r3, input3⟩, hrn, h⟩
              have hp3 := inputPres_trans hp2 (nested_recursor_names_pres w64 hrn)
              cases r3 with
              | Err _ => have := Result.ok_injective h; cases this; exact hp3
              | Ok _ =>
                rcases bind_eq_ok h with ⟨⟨r4, input4, _⟩, hwsd, h⟩
                have hp4 := inputPres_trans hp3
                  (parse_input_with_saved_decls0_generate_nested_pres w64 hwsd)
                cases r4 with
                | Err _ => have := Result.ok_injective h; cases this; exact hp4
                | Ok _ =>
                  rcases bind_eq_ok h with ⟨⟨r5, input5⟩, hczr, h⟩
                  have hp5 := inputPres_trans hp4 (nested_check_zero_rank_pres w64 hczr)
                  cases r5 with
                  | Err _ => have := Result.ok_injective h; cases this; exact hp5
                  | Ok _ =>
                    exact inputPres_trans hp5
                      (inputPres_of_frameEq (inductive_generate_nested_tail_frameEq h))

/-! ## Section 5: Verification, Validation, Reserved Names, Block Literals, and `check_block` -/

private theorem inductive_verify_rec_loop0_loop0_frameEq
    (v us : alloc.vec.Vec Std.U32) :
    ∀ iter i rhss res,
      Kernel.inductive.verify_rec_loop0_loop0 iter i v us rhss = .ok res →
      SessionCoreFrameEq i res.1 := by
  partial_induct Kernel.inductive.verify_rec_loop0_loop0
  intro _ ih iter i rhss res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none => have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
  | some _ =>
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    exact sessionCoreFrameEq_trans (sessionCoreFrameEq_with_t _ _) (ih iter1 _ _ res h)

private theorem inductive_verify_rec_loop0_loop1_eq
    (i : Kernel.parse.Input) (i1 : Std.U32) (v : alloc.vec.Vec Std.U32) (i2 : Std.U32)
    (ap ai am an : Std.Usize) (rules : alloc.vec.Vec Kernel.env.Rule) (ak : Bool) (i3 : Std.U32)
    (b b1 : Bool) (o : Option (alloc.sync.Arc Kernel.env.Identity))
    (v1 : alloc.vec.Vec Std.U32) (i4 : Std.U32) (v2 : alloc.vec.Vec Std.U32) (i5 : Std.U32)
    (ep ei em en : Std.Usize) (er : alloc.vec.Vec Kernel.env.Rule) (ek : Bool) (i6 : Std.U32)
    (b2 b3 : Bool) (o1 : Option (alloc.sync.Arc Kernel.env.Identity))
    (us : alloc.vec.Vec Std.U32) (actual_ty : Std.U32) (rhss : alloc.vec.Vec Std.U32)
    (s : Slice Std.U32) (s1 : Str) :
    ∀ iter seen res,
      Kernel.inductive.verify_rec_loop0_loop1 iter i i1 v i2 ap ai am an rules ak i3 b b1 o v1 i4
        v2 i5 ep ei em en er ek i6 b2 b3 o1 us actual_ty rhss seen s s1 = .ok res →
      match (generalizing := false) res with
      | .inl i' => i' = i
      | .inr _ => True := by
  partial_induct Kernel.inductive.verify_rec_loop0_loop1
  intro _ ih iter seen res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o2, iter1⟩, _, h⟩
  cases o2 with
  | none => have := Result.ok_injective h; subst this; rfl
  | some _ =>
    rcases bind_eq_ok h with ⟨⟨b4, seen1⟩, _, h⟩
    cases b4 with
    | true =>
      replace h := ite_true_ok h
      exact ih iter1 seen1 res h
    | false =>
      replace h := ite_false_ok h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      have := Result.ok_injective h; subst this; trivial

private theorem inductive_verify_rec_loop0_frameEq :
    ∀ iter input i v i1 ap ai am an rules ak i2 b b1 o v1 i3 v2 i4 ep ei em en er ek i5 b2 b3
      o1 s s1 res,
      Kernel.inductive.verify_rec_loop0 iter input i v i1 ap ai am an rules ak i2 b b1 o v1 i3 v2
        i4 ep ei em en er ek i5 b2 b3 o1 s s1 = .ok res →
      match (generalizing := false) res with
      | .inl (_, input') => SessionCoreFrameEq input input'
      | .inr input' => SessionCoreFrameEq input input' := by
  partial_induct Kernel.inductive.verify_rec_loop0
  intro _ ih iter input i v i1 ap ai am an rules ak i2 b b1 o v1 i3 v2 i4 ep ei em en er ek i5
    b2 b3 o1 s s1 res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o2, iter1⟩, _, h⟩
  cases o2 with
  | none =>
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨i7, _⟩, hloop0, h⟩
    have hf7 : SessionCoreFrameEq input i7 :=
      sessionCoreFrameEq_trans (sessionCoreFrameEq_with_t _ _)
        (inductive_verify_rec_loop0_loop0_frameEq _ _ _ _ _ _ hloop0)
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨b4, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨s5, hs5, h⟩
    have hs5_p : (match (generalizing := false) s5 with
        | .inl _ => True
        | .inr i8 => i8 = i7) := by
      cases b4 with
      | true =>
        replace hs5 := ite_true_ok hs5
        rcases bind_eq_ok hs5 with ⟨_, _, hs5⟩
        rcases bind_eq_ok hs5 with ⟨_, _, hs5⟩
        rcases bind_eq_ok hs5 with ⟨s7, hs7, hs5⟩
        have hs7_eq := inductive_verify_rec_loop0_loop1_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs7
        cases s7 with
        | inl _ => have := Result.ok_injective hs5; subst this; exact hs7_eq
        | inr _ => have := Result.ok_injective hs5; subst this; trivial
      | false =>
        replace hs5 := ite_false_ok hs5
        rcases bind_eq_ok hs5 with ⟨_, _, hs5⟩
        rcases bind_eq_ok hs5 with ⟨_, _, hs5⟩
        rcases bind_eq_ok hs5 with ⟨_, _, hs5⟩
        rcases bind_eq_ok hs5 with ⟨_, _, hs5⟩
        rcases bind_eq_ok hs5 with ⟨_, _, hs5⟩
        rcases bind_eq_ok hs5 with ⟨_, _, hs5⟩
        rcases bind_eq_ok hs5 with ⟨_, _, hs5⟩
        rcases bind_eq_ok hs5 with ⟨_, _, hs5⟩
        have := Result.ok_injective hs5; subst this; trivial
    cases s5 with
    | inl _ => have := Result.ok_injective h; subst this; exact hf7
    | inr i8 =>
      have := Result.ok_injective h; subst this
      have hi8 : i8 = i7 := hs5_p
      rw [hi8]; exact hf7
  | some p =>
    rcases bind_eq_ok h with ⟨s2, hs2, h⟩
    have hs2_p : (match (generalizing := false) s2 with
        | .inl _ => True
        | .inr t => t.1 = input) := by
      by_cases h1 : (p.1.ctor != p.2.ctor) = true
      · rw [ite_eq_left h1] at hs2
        have := Result.ok_injective hs2; subst this; trivial
      · rw [ite_eq_right h1] at hs2
        by_cases h2 : (p.1.nfields != p.2.nfields) = true
        · rw [ite_eq_left h2] at hs2
          have := Result.ok_injective hs2; subst this; trivial
        · rw [ite_eq_right h2] at hs2
          have := Result.ok_injective hs2; subst this; rfl
    cases s2 with
    | inl _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
    | inr t =>
      have ht : t.1 = input := hs2_p
      have hrec := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ res h
      rw [ht] at hrec; exact hrec

private theorem inductive_verify_rec_frameEq
    {input input' : Kernel.parse.Input} {actual : Kernel.inductive.Rec}
    {generated : Slice Kernel.env.Decl} {names : Slice Std.U32}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.verify_rec input actual generated names = .ok (r, input')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.verify_rec at h
  rcases bind_eq_ok h with ⟨b, _, h⟩
  cases b with
  | true =>
    replace h := ite_true_ok h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
  | false =>
    replace h := ite_false_ok h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨r0, _, h⟩
    cases r0 with
    | Err _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
    | Ok val =>
      dsimp only at h
      by_cases hu : (actual.d.unsafe_ != val.unsafe_) = true
      · rw [ite_eq_left hu] at h
        rcases bind_eq_ok h with ⟨_, _, h⟩
        have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
      · rw [ite_eq_right hu] at h
        by_cases hlen : (alloc.vec.Vec.len actual.d.params != alloc.vec.Vec.len val.params) = true
        · rw [ite_eq_left hlen] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩
          have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
        · rw [ite_eq_right hlen] at h
          cases hak : actual.d.kind with
          | Recursor _ _ _ _ rules _ _ =>
            rw [hak] at h
            rcases bind_eq_ok h with ⟨b1, _, h⟩
            rcases bind_eq_ok h with ⟨s, hs, h⟩
            have hs_p : (match (generalizing := false) s with
                | .inl i1 => i1 = input
                | .inr (_, i1) => i1 = input) := by
              cases b1 with
              | false =>
                replace hs := ite_false_ok hs
                have := Result.ok_injective hs; subst this; rfl
              | true =>
                replace hs := ite_true_ok hs
                rcases bind_eq_ok hs with ⟨b2, _, hs⟩
                cases b2 with
                | false =>
                  replace hs := ite_false_ok hs
                  rcases bind_eq_ok hs with ⟨_, _, hs⟩
                  have := Result.ok_injective hs; subst this; rfl
                | true =>
                  replace hs := ite_true_ok hs
                  rcases bind_eq_ok hs with ⟨_, _, hs⟩
                  rcases bind_eq_ok hs with ⟨⟨b3, _⟩, _, hs⟩
                  cases b3 with
                  | false =>
                    replace hs := ite_false_ok hs
                    have := Result.ok_injective hs; subst this; rfl
                  | true =>
                    replace hs := ite_true_ok hs
                    rcases bind_eq_ok hs with ⟨_, _, hs⟩
                    have := Result.ok_injective hs; subst this; rfl
            cases s with
            | inr p =>
              rcases p with ⟨_, i1⟩
              have hi1 : i1 = input := hs_p
              have := Result.ok_injective h; cases this
              rw [hi1]; exact sessionCoreFrameEq_refl _
            | inl input1 =>
              have hi1 : input1 = input := hs_p
              rw [hi1] at h
              dsimp only at h
              cases hvk : val.kind with
              | Recursor _ _ _ _ er _ _ =>
                rw [hvk] at h
                rcases bind_eq_ok h with ⟨b2, _, h⟩
                cases b2 with
                | true =>
                  replace h := ite_true_ok h
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
                | false =>
                  replace h := ite_false_ok h
                  by_cases hrl : (alloc.vec.Vec.len rules != alloc.vec.Vec.len er) = true
                  · rw [ite_eq_left hrl] at h
                    rcases bind_eq_ok h with ⟨_, _, h⟩
                    have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
                  · rw [ite_eq_right hrl] at h
                    rcases bind_eq_ok h with ⟨_, _, h⟩
                    rcases bind_eq_ok h with ⟨_, _, h⟩
                    rcases bind_eq_ok h with ⟨s2, hs2, h⟩
                    have hf2 := inductive_verify_rec_loop0_frameEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs2
                    cases s2 with
                    | inl _ => have := Result.ok_injective h; cases this; exact hf2
                    | inr _ => have := Result.ok_injective h; cases this; exact hf2
              | Axiom | Definition _ _ | Opaque | Quot _ | Inductive _ _ _ _ _ _ _ _ _
              | Constructor _ _ _ => rw [hvk] at h; simp at h
          | Axiom | Definition _ _ | Opaque | Quot _ | Inductive _ _ _ _ _ _ _ _ _
          | Constructor _ _ _ => rw [hak] at h; simp at h

private theorem inductive_declare_supplied_loop_frameEq
    (generated : Slice Kernel.env.Decl) :
    ∀ iter input input',
      Kernel.inductive.declare_supplied_loop generated iter input = .ok input' →
      SessionCoreFrameEq input input' := by
  partial_induct Kernel.inductive.declare_supplied_loop
  intro _ ih iter input input' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none => have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
  | some _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨input1, hrep, h⟩
    exact sessionCoreFrameEq_trans (inductive_replace_frameEq hrep) (ih iter1 input1 input' h)

private theorem inductive_declare_supplied_frameEq
    {input input' : Kernel.parse.Input} {recs : Slice Kernel.inductive.Rec}
    {generated : Slice Kernel.env.Decl}
    (h : Kernel.inductive.declare_supplied input recs generated = .ok input') :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.declare_supplied at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  exact inductive_declare_supplied_loop_frameEq _ _ _ _ h

private theorem inductive_verify_recs_loop0_frameEq
    (generated : Slice Kernel.env.Decl) (names : Slice Std.U32) :
    ∀ iter input res,
      Kernel.inductive.verify_recs_loop0 generated names iter input = .ok res →
      match (generalizing := false) res with
      | .inl input' => SessionCoreFrameEq input input'
      | .inr (_, input') => SessionCoreFrameEq input input' := by
  partial_induct Kernel.inductive.verify_recs_loop0
  intro _ ih iter input res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none => have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
  | some _ =>
    rcases bind_eq_ok h with ⟨⟨r, input1⟩, hvr, h⟩
    have hf1 := inductive_verify_rec_frameEq hvr
    cases r with
    | Err _ => have := Result.ok_injective h; subst this; exact hf1
    | Ok _ =>
      have hrec := ih iter1 input1 res h
      cases res with
      | inl _ => exact sessionCoreFrameEq_trans hf1 hrec
      | inr _ => exact sessionCoreFrameEq_trans hf1 hrec

private theorem inductive_verify_recs_frameEq
    {input input' : Kernel.parse.Input} {recs : Slice Kernel.inductive.Rec}
    {generated : Slice Kernel.env.Decl} {names : Slice Std.U32}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.verify_recs input recs generated names = .ok (r, input')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.verify_recs at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err _ => have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨s1, hs1, h⟩
    have hf1 := inductive_verify_recs_loop0_frameEq _ _ _ _ _ hs1
    cases s1 with
    | inr _ => have := Result.ok_injective h; cases this; exact hf1
    | inl input1 =>
      rcases bind_eq_ok h with ⟨input2, hds, h⟩
      have hf2 := sessionCoreFrameEq_trans hf1 (inductive_declare_supplied_frameEq hds)
      rcases bind_eq_ok h with ⟨⟨decls, back⟩, hdm, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨decls1, _, h⟩
      have := Result.ok_injective h; cases this
      have hback := env_decls_mut_frameEq hdm decls1
      exact sessionCoreFrameEq_trans hf2
        ⟨rfl, hback.1, hback.2.1, hback.2.2.1, hback.2.2.2.1, rfl, rfl,
          fun hw => hback.2.2.2.2.trans hw, rfl, rfl⟩

private theorem inductive_validate_all_loop0_loop0_frameEq
    (nm : Std.U32) (iter1 : std.collections.hash.set.IntoIter Std.U32 alloc.alloc.Global)
    (name1 : Std.U32) (declaration1 : alloc.sync.Arc Kernel.env.Decl)
    (i i1 i2 i3 : Std.Usize) (rules : alloc.vec.Vec Kernel.env.Rule)
    (b : Bool) (i4 i5 : Std.U32) (v : alloc.vec.Vec Std.U32) (i6 : Std.U32)
    (b1 b2 : Bool) (o : Option (alloc.sync.Arc Kernel.env.Identity)) :
    ∀ iter input res,
      Kernel.inductive.validate_all_loop0_loop0 iter input nm iter1 name1 declaration1
        i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o = .ok res →
      match (generalizing := false) res with
      | .inl input' => SessionCoreFrameEq input input'
      | .inr (_, input') => SessionCoreFrameEq input input' := by
  partial_induct Kernel.inductive.validate_all_loop0_loop0
  intro _ ih iter input res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o1, iter2⟩, _, h⟩
  cases o1 with
  | none => have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
  | some _ =>
    rcases bind_eq_ok h with ⟨⟨r, input1⟩, hcd, h⟩
    have hf1 := check_dependencies_frameEq hcd
    cases r with
    | Err _ => have := Result.ok_injective h; subst this; exact hf1
    | Ok _ =>
      have hrec := ih iter2 input1 res h
      cases res with
      | inl _ => exact sessionCoreFrameEq_trans hf1 hrec
      | inr _ => exact sessionCoreFrameEq_trans hf1 hrec

private theorem inductive_validate_all_loop0_frameEq :
    ∀ iter input res,
      Kernel.inductive.validate_all_loop0 iter input = .ok res →
      SessionCoreFrameEq input res.2 := by
  partial_induct Kernel.inductive.validate_all_loop0
  intro _ ih iter input res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none => have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
  | some _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨r, _, h⟩
    cases r with
    | Err _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
    | Ok _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨⟨r1, input1⟩, hcd, h⟩
      have hf1 := check_dependencies_frameEq hcd
      cases r1 with
      | Err _ => have := Result.ok_injective h; subst this; exact hf1
      | Ok _ =>
        rcases bind_eq_ok h with ⟨d1, _, h⟩
        rcases bind_eq_ok h with ⟨s, hs, h⟩
        have hs_p : (match (generalizing := false) s with
            | .inl (input2, _) => SessionCoreFrameEq input input2
            | .inr (_, input2) => SessionCoreFrameEq input input2) := by
          cases hdk : d1.kind with
          | Recursor _ _ _ _ _ _ _ =>
            rw [hdk] at hs
            rcases bind_eq_ok hs with ⟨_, _, hs⟩
            rcases bind_eq_ok hs with ⟨s1, hs1, hs⟩
            have hf2 := inductive_validate_all_loop0_loop0_frameEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs1
            cases s1 with
            | inl _ => have := Result.ok_injective hs; subst this; exact sessionCoreFrameEq_trans hf1 hf2
            | inr _ => have := Result.ok_injective hs; subst this; exact sessionCoreFrameEq_trans hf1 hf2
          | Axiom | Definition _ _ | Opaque | Quot _ | Inductive _ _ _ _ _ _ _ _ _
          | Constructor _ _ _ =>
            rw [hdk] at hs
            have := Result.ok_injective hs; subst this; exact hf1
        cases s with
        | inr _ => have := Result.ok_injective h; subst this; exact hs_p
        | inl p =>
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨⟨r2, _⟩, _, h⟩
          cases r2 with
          | Err _ =>
            have := Result.ok_injective h; subst this
            exact sessionCoreFrameEq_trans hs_p (sessionCoreFrameEq_with_t _ _)
          | Ok _ =>
            exact sessionCoreFrameEq_trans
              (sessionCoreFrameEq_trans hs_p (sessionCoreFrameEq_with_t _ _))
              (ih _ _ res h)

private theorem inductive_validate_all_frameEq
    {input input' : Kernel.parse.Input}
    {used : std.collections.hash.set.HashSet Std.U32 Kernel.rustc_hash.FxBuildHasher
      alloc.alloc.Global}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.validate_all input used = .ok (r, input')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.validate_all at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  exact inductive_validate_all_loop0_frameEq _ _ _ h

private theorem inductive_reserved_recursor_names_loop_pres (w64 : System.Platform.numBits = 64) :
    ∀ iter input recnames res,
      Kernel.inductive.reserved_recursor_names_loop iter input recnames = .ok res →
      InputPres input res.2 := by
  partial_induct Kernel.inductive.reserved_recursor_names_loop
  intro _ ih iter input recnames res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none => have := Result.ok_injective h; subst this; exact inputPres_refl _
  | some _ =>
    rcases bind_eq_ok h with ⟨⟨_, e⟩, hstr, h⟩
    have hp1 : InputPres input { input with env := e } :=
      inputPres_of_env_step (fun hna hnk heq hpos hni hcni => by
        obtain ⟨_, h1, h2, h3, h4, h5, h6, h7⟩ :=
          env_str_name_session_wf w64 hna hnk heq hpos hni hcni hstr
        exact ⟨h1, h2, h3, h4, h5, h6, h7⟩)
        (env_str_name_arena_base_eq hstr)
        (fun _ hf => let r := env_str_name_name_intern_frames hf hstr; ⟨r.1, r.2.1⟩)
    rcases bind_eq_ok h with ⟨_, _, h⟩
    exact inputPres_trans hp1 (ih iter1 { input with env := e } _ res h)

private theorem inductive_reserved_recursor_names_pres (w64 : System.Platform.numBits = 64)
    {input input' : Kernel.parse.Input} {names : Slice Std.U32}
    {recnames : alloc.vec.Vec Std.U32}
    (h : Kernel.inductive.reserved_recursor_names input names = .ok (recnames, input')) :
    InputPres input input' := by
  unfold Kernel.inductive.reserved_recursor_names at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  exact inductive_reserved_recursor_names_loop_pres w64 _ _ _ _ h

private theorem inductive_check_block_literals_loop0_frameEq :
    ∀ iter input res,
      Kernel.inductive.check_block_literals_loop0 iter input = .ok res →
      match (generalizing := false) res with
      | .inl input' => SessionCoreFrameEq input input'
      | .inr (_, input') => SessionCoreFrameEq input input' := by
  partial_induct Kernel.inductive.check_block_literals_loop0
  intro _ ih iter input res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none => have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
  | some _ =>
    rcases bind_eq_ok h with ⟨⟨r, input1⟩, hcsl, h⟩
    have hf1 := check_string_literals_frameEq hcsl
    cases r with
    | Err _ => have := Result.ok_injective h; subst this; exact hf1
    | Ok _ =>
      have hrec := ih iter1 input1 res h
      cases res with
      | inl _ => exact sessionCoreFrameEq_trans hf1 hrec
      | inr _ => exact sessionCoreFrameEq_trans hf1 hrec

private theorem inductive_check_block_literals_loop1_loop0_frameEq
    (recs : alloc.vec.Vec Kernel.inductive.Rec) (i : Std.U32)
    (v : alloc.vec.Vec Std.U32) (i1 : Std.U32) (i2 i3 i4 i5 : Std.Usize)
    (rules : alloc.vec.Vec Kernel.env.Rule) (b : Bool) (i6 : Std.U32) (b1 b2 : Bool)
    (o : Option (alloc.sync.Arc Kernel.env.Identity)) (v1 : alloc.vec.Vec Std.U32)
    (iter1 : core.slice.iter.Iter Kernel.inductive.Rec) :
    ∀ iter input res,
      Kernel.inductive.check_block_literals_loop1_loop0 iter input recs i v i1 i2 i3 i4 i5 rules
        b i6 b1 b2 o v1 iter1 = .ok res →
      match (generalizing := false) res with
      | .inl input' => SessionCoreFrameEq input input'
      | .inr (_, input') => SessionCoreFrameEq input input' := by
  partial_induct Kernel.inductive.check_block_literals_loop1_loop0
  intro _ ih iter input res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o1, iter2⟩, _, h⟩
  cases o1 with
  | none => have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
  | some _ =>
    rcases bind_eq_ok h with ⟨⟨r, input1⟩, hcsl, h⟩
    have hf1 := check_string_literals_frameEq hcsl
    cases r with
    | Err _ => have := Result.ok_injective h; subst this; exact hf1
    | Ok _ =>
      have hrec := ih iter2 input1 res h
      cases res with
      | inl _ => exact sessionCoreFrameEq_trans hf1 hrec
      | inr _ => exact sessionCoreFrameEq_trans hf1 hrec

private theorem inductive_check_block_literals_loop1_frameEq :
    ∀ iter input recs res,
      Kernel.inductive.check_block_literals_loop1 iter input recs = .ok res →
      match (generalizing := false) res with
      | .inl input' => SessionCoreFrameEq input input'
      | .inr (_, input') => SessionCoreFrameEq input input' := by
  partial_induct Kernel.inductive.check_block_literals_loop1
  intro _ ih iter input recs res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none => have := Result.ok_injective h; subst this; exact sessionCoreFrameEq_refl _
  | some r =>
    rcases bind_eq_ok h with ⟨⟨r1, input1⟩, hcsl, h⟩
    have hf1 := check_string_literals_frameEq hcsl
    rcases bind_eq_ok h with ⟨s, hs, h⟩
    have hs_p : (match (generalizing := false) s with
        | .inl (_, input') => SessionCoreFrameEq input input'
        | .inr (input', _, _) => SessionCoreFrameEq input input') := by
      cases r1 with
      | Err _ => have := Result.ok_injective hs; subst this; exact hf1
      | Ok _ =>
        dsimp only at hs
        cases hrk : r.d.kind with
        | Recursor _ _ _ _ _ _ _ =>
          rw [hrk] at hs
          rcases bind_eq_ok hs with ⟨_, _, hs⟩
          rcases bind_eq_ok hs with ⟨s1, hs1, hs⟩
          have hf2 := inductive_check_block_literals_loop1_loop0_frameEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs1
          cases s1 with
          | inl _ => have := Result.ok_injective hs; subst this; exact sessionCoreFrameEq_trans hf1 hf2
          | inr _ => have := Result.ok_injective hs; subst this; exact sessionCoreFrameEq_trans hf1 hf2
        | Axiom | Definition _ _ | Opaque | Quot _ | Inductive _ _ _ _ _ _ _ _ _
        | Constructor _ _ _ =>
          rw [hrk] at hs
          have := Result.ok_injective hs; subst this; exact hf1
    cases s with
    | inl _ => have := Result.ok_injective h; subst this; exact hs_p
    | inr _ =>
      have hrec := ih _ _ _ res h
      cases res with
      | inl _ => exact sessionCoreFrameEq_trans hs_p hrec
      | inr _ => exact sessionCoreFrameEq_trans hs_p hrec

private theorem inductive_check_block_literals_frameEq
    {input input' : Kernel.parse.Input} {inds : Slice Kernel.inductive.Ind}
    {ctors : Slice Kernel.inductive.Ctor} {recursors : Kernel.inductive.BlockRecords}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.check_block_literals input inds ctors recursors = .ok (r, input')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.check_block_literals at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨s, hs, h⟩
  have hf1 := inductive_check_block_literals_loop0_frameEq _ _ _ hs
  cases s with
  | inr _ => have := Result.ok_injective h; cases this; exact hf1
  | inl input1 =>
    cases recursors with
    | Generated => have := Result.ok_injective h; cases this; exact hf1
    | Export _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨s1, hs1, h⟩
      have hf2 := inductive_check_block_literals_loop1_frameEq _ _ _ _ hs1
      cases s1 with
      | inl _ => have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_trans hf1 hf2
      | inr _ => have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_trans hf1 hf2

private theorem inductive_check_block_with_store_pres (w64 : System.Platform.numBits = 64)
    {input input' : Kernel.parse.Input} {config : Kernel.limits.Config}
    {checks checks' : Kernel.nbe.Store}
    {inds : alloc.vec.Vec Kernel.inductive.Ind} {ctors : alloc.vec.Vec Kernel.inductive.Ctor}
    {header : Kernel.inductive.BlockHeader} {recursors : Kernel.inductive.BlockRecords}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.check_block_with_store input config checks inds ctors header recursors =
      .ok (r, input', checks')) :
    InputPres input input' := by
  unfold Kernel.inductive.check_block_with_store at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err _ => have := Result.ok_injective h; cases this; exact inputPres_refl _
  | Ok _ =>
    rcases bind_eq_ok h with ⟨⟨r1, input1⟩, hcbl, h⟩
    have hp1 := inputPres_of_frameEq (inductive_check_block_literals_frameEq hcbl)
    cases r1 with
    | Err _ => have := Result.ok_injective h; cases this; exact hp1
    | Ok _ =>
      rcases bind_eq_ok h with ⟨s4, hs4, h⟩
      have hs4_p : (match (generalizing := false) s4 with
          | .inl (i2, _, _) => i2 = input1
          | .inr (_, i2, _) => i2 = input1) := by
        cases recursors with
        | Generated =>
          rcases bind_eq_ok hs4 with ⟨_, _, hs4⟩
          rcases bind_eq_ok hs4 with ⟨r2, _, hs4⟩
          cases r2 with
          | Ok _ => have := Result.ok_injective hs4; subst this; rfl
          | Err _ => have := Result.ok_injective hs4; subst this; rfl
        | Export _ =>
          rcases bind_eq_ok hs4 with ⟨r2, _, hs4⟩
          cases r2 with
          | Ok _ => have := Result.ok_injective hs4; subst this; rfl
          | Err _ => have := Result.ok_injective hs4; subst this; rfl
      cases s4 with
      | inr t =>
        have := Result.ok_injective h; cases this
        exact hs4_p ▸ hp1
      | inl t =>
        rcases t with ⟨input2, recursors1, used⟩
        have hi2 : input2 = input1 := hs4_p
        dsimp only at h
        rw [hi2] at h
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨r2, _, h⟩
        cases r2 with
        | Err _ => have := Result.ok_injective h; cases this; exact hp1
        | Ok _ =>
          rcases bind_eq_ok h with ⟨r3, _, h⟩
          cases r3 with
          | Err _ => have := Result.ok_injective h; cases this; exact hp1
          | Ok _ =>
            rcases bind_eq_ok h with ⟨r4, _, h⟩
            cases r4 with
            | Err _ => have := Result.ok_injective h; cases this; exact hp1
            | Ok _ =>
              rcases bind_eq_ok h with ⟨⟨_, input3⟩, hrrn, h⟩
              have hp3 := inputPres_trans hp1 (inductive_reserved_recursor_names_pres w64 hrrn)
              rcases bind_eq_ok h with ⟨r5, _, h⟩
              cases r5 with
              | Err _ => have := Result.ok_injective h; cases this; exact hp3
              | Ok _ =>
                rcases bind_eq_ok h with ⟨⟨r6, input4, _⟩, hgn, h⟩
                have hp4 := inputPres_trans hp3 (inductive_generate_nested_pres w64 hgn)
                cases r6 with
                | Err _ => have := Result.ok_injective h; cases this; exact hp4
                | Ok _ =>
                  cases recursors1 with
                  | Generated =>
                    rcases bind_eq_ok h with ⟨_, _, h⟩
                    rcases bind_eq_ok h with ⟨_, _, h⟩
                    rcases bind_eq_ok h with ⟨input5, him, h⟩
                    have hp5 := inputPres_trans hp4
                      (inputPres_of_frameEq (install_inductive_metadata_frameEq him))
                    rcases bind_eq_ok h with ⟨⟨_, input6⟩, hva, h⟩
                    rcases bind_eq_ok h with ⟨_, _, h⟩
                    have := Result.ok_injective h; cases this
                    exact inputPres_trans hp5 (inputPres_of_frameEq (inductive_validate_all_frameEq hva))
                  | Export _ =>
                    rcases bind_eq_ok h with ⟨_, _, h⟩
                    rcases bind_eq_ok h with ⟨⟨b, _⟩, _, h⟩
                    cases b with
                    | true =>
                      replace h := ite_true_ok h
                      rcases bind_eq_ok h with ⟨_, _, h⟩
                      rcases bind_eq_ok h with ⟨_, _, h⟩
                      have := Result.ok_injective h; cases this; exact hp4
                    | false =>
                      replace h := ite_false_ok h
                      rcases bind_eq_ok h with ⟨⟨_, input5⟩, hvr, h⟩
                      have hp5 := inputPres_trans hp4
                        (inputPres_of_frameEq (inductive_verify_recs_frameEq hvr))
                      rcases bind_eq_ok h with ⟨r8, _, h⟩
                      cases r8 with
                      | Err _ => have := Result.ok_injective h; cases this; exact hp5
                      | Ok _ =>
                        rcases bind_eq_ok h with ⟨input6, him, h⟩
                        have hp6 := inputPres_trans hp5
                          (inputPres_of_frameEq (install_inductive_metadata_frameEq him))
                        rcases bind_eq_ok h with ⟨⟨_, input7⟩, hva, h⟩
                        rcases bind_eq_ok h with ⟨_, _, h⟩
                        have := Result.ok_injective h; cases this
                        exact inputPres_trans hp6
                          (inputPres_of_frameEq (inductive_validate_all_frameEq hva))

private theorem inductive_check_block_pres (w64 : System.Platform.numBits = 64)
    {input input' : Kernel.parse.Input}
    {inds : alloc.vec.Vec Kernel.inductive.Ind} {ctors : alloc.vec.Vec Kernel.inductive.Ctor}
    {header : Kernel.inductive.BlockHeader} {recursors : Kernel.inductive.BlockRecords}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.check_block input inds ctors header recursors = .ok (r, input')) :
    InputPres input input' := by
  unfold Kernel.inductive.check_block at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, input1⟩, htake, h⟩
  have hp1 := inputPres_of_frameEq (take_package_store_frameEq htake)
  rcases bind_eq_ok h with ⟨⟨_, input2, _⟩, hcb, h⟩
  have hp2 := inputPres_trans hp1 (inductive_check_block_with_store_pres w64 hcb)
  rcases bind_eq_ok h with ⟨input3, hret, h⟩
  have := Result.ok_injective h; cases this
  exact inputPres_trans hp2 (inputPres_of_frameEq (return_package_verdicts_frameEq hret))

private theorem inductive_block_header_frameEq
    {input input' : Kernel.parse.Input} {inds : Slice Kernel.inductive.Ind}
    {r : core.result.Result Kernel.inductive.BlockHeader
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.block_header input inds = .ok (r, input')) :
    SessionCoreFrameEq input input' := by
  unfold Kernel.inductive.block_header at h
  rcases bind_eq_ok h with ⟨b, _, h⟩
  cases b with
  | true =>
    replace h := ite_true_ok h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_refl _
  | false =>
    replace h := ite_false_ok h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    have := Result.ok_injective h; cases this; exact sessionCoreFrameEq_with_t _ _

/-! ## Section 6: Inductive Parsing, `inductive.add`, and Unconditional Session Preservation -/

private theorem inductive_read_rec_eq
    {input input' : Kernel.parse.Input} {v : Kernel.json.Value}
    {r : core.result.Result Kernel.inductive.Rec (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.read_rec input v = .ok (r, input')) :
    input' = input := by
  unfold Kernel.inductive.read_rec at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨r1, _, h⟩
  cases r1 with
  | Err _ => have := Result.ok_injective h; cases this; rfl
  | Ok _ =>
    rcases bind_eq_ok h with ⟨r2, _, h⟩
    cases r2 with
    | Err _ => have := Result.ok_injective h; cases this; rfl
    | Ok _ =>
      rcases bind_eq_ok h with ⟨r3, _, h⟩
      cases r3 with
      | Err _ => have := Result.ok_injective h; cases this; rfl
      | Ok _ =>
        rcases bind_eq_ok h with ⟨s1, _, h⟩
        cases s1 with
        | inl _ => have := Result.ok_injective h; cases this; rfl
        | inr s2 =>
          cases s2 with
          | inl _ => have := Result.ok_injective h; cases this; rfl
          | inr _ => have := Result.ok_injective h; cases this; rfl

private theorem inductive_read_recs_loop_eq :
    ∀ iter input recs res,
      Kernel.inductive.read_recs_loop iter input recs = .ok res →
      match (generalizing := false) res with
      | .inl (input', _, _) => input' = input
      | .inr (_, input') => input' = input := by
  partial_induct Kernel.inductive.read_recs_loop
  intro _ ih iter input recs res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none => have := Result.ok_injective h; subst this; rfl
  | some _ =>
    rcases bind_eq_ok h with ⟨⟨r, input1⟩, hrr, h⟩
    have hi1 : input1 = input := inductive_read_rec_eq hrr
    rw [hi1] at h
    cases r with
    | Err _ => have := Result.ok_injective h; subst this; rfl
    | Ok _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      exact ih iter1 input _ res h

private theorem inductive_read_recs_eq
    {input input' : Kernel.parse.Input} {records : Kernel.json.Value}
    {r : core.result.Result (alloc.vec.Vec Kernel.inductive.Rec)
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.read_recs input records = .ok (r, input')) :
    input' = input := by
  unfold Kernel.inductive.read_recs at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err _ => have := Result.ok_injective h; cases this; rfl
  | Ok _ =>
    rcases bind_eq_ok h with ⟨s, hs, h⟩
    have hseq := inductive_read_recs_loop_eq _ _ _ _ hs
    cases s with
    | inl _ => have := Result.ok_injective h; cases this; exact hseq
    | inr _ => have := Result.ok_injective h; cases this; exact hseq

private theorem inductive_read_ctors_eq
    {input input' : Kernel.parse.Input} {records : Kernel.json.Value}
    {r : core.result.Result (alloc.vec.Vec Kernel.inductive.Ctor)
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.read_ctors input records = .ok (r, input')) :
    input' = input := by
  unfold Kernel.inductive.read_ctors at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err _ => have := Result.ok_injective h; cases this; rfl
  | Ok _ =>
    rcases bind_eq_ok h with ⟨s, _, h⟩
    cases s with
    | inl _ => have := Result.ok_injective h; cases this; rfl
    | inr _ => have := Result.ok_injective h; cases this; rfl

private theorem inductive_read_inds_eq
    {input input' : Kernel.parse.Input} {types : Kernel.json.Value}
    {r : core.result.Result (alloc.vec.Vec Kernel.inductive.Ind)
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.read_inds input types = .ok (r, input')) :
    input' = input := by
  unfold Kernel.inductive.read_inds at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err _ => have := Result.ok_injective h; cases this; rfl
  | Ok _ =>
    rcases bind_eq_ok h with ⟨s, _, h⟩
    cases s with
    | inl _ => have := Result.ok_injective h; cases this; rfl
    | inr _ => have := Result.ok_injective h; cases this; rfl

/-- `Kernel.inductive.add` preserves `SessionCoreWF`, leaves `clique` unchanged, and preserves
`env.written = none` on every normal return (both `Ok` and `Err`). -/
theorem inductive_add_session_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {v : Kernel.json.Value}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (h : Kernel.inductive.add self v = .ok (r, self')) :
    SessionCoreWF self' ∧ self'.clique = self.clique ∧
      (self.env.written = none → self'.env.written = none) := by
  have hp : InputPres self self' := by
    unfold Kernel.inductive.add at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨r0, _, h⟩
    cases r0 with
    | Err _ => have := Result.ok_injective h; cases this; exact inputPres_refl _
    | Ok _ =>
      rcases bind_eq_ok h with ⟨r1, _, h⟩
      cases r1 with
      | Err _ => have := Result.ok_injective h; cases this; exact inputPres_refl _
      | Ok _ =>
        rcases bind_eq_ok h with ⟨⟨r2, input1⟩, hri, h⟩
        have hi1 : input1 = self := inductive_read_inds_eq hri
        subst hi1
        cases r2 with
        | Err _ => have := Result.ok_injective h; cases this; exact inputPres_refl _
        | Ok _ =>
          rcases bind_eq_ok h with ⟨⟨r3, input2⟩, hbh, h⟩
          have hp2 := inputPres_of_frameEq (inductive_block_header_frameEq hbh)
          cases r3 with
          | Err _ => have := Result.ok_injective h; cases this; exact hp2
          | Ok _ =>
            rcases bind_eq_ok h with ⟨r4, _, h⟩
            cases r4 with
            | Err _ => have := Result.ok_injective h; cases this; exact hp2
            | Ok _ =>
              rcases bind_eq_ok h with ⟨⟨r5, input3⟩, hrc, h⟩
              have hi3 : input3 = input2 := inductive_read_ctors_eq hrc
              rw [hi3] at h
              cases r5 with
              | Err _ => have := Result.ok_injective h; cases this; exact hp2
              | Ok _ =>
                rcases bind_eq_ok h with ⟨r6, _, h⟩
                cases r6 with
                | Err _ => have := Result.ok_injective h; cases this; exact hp2
                | Ok _ =>
                  rcases bind_eq_ok h with ⟨r7, _, h⟩
                  cases r7 with
                  | Err _ => have := Result.ok_injective h; cases this; exact hp2
                  | Ok _ =>
                    rcases bind_eq_ok h with ⟨⟨r8, input4⟩, hrr, h⟩
                    have hi4 : input4 = input2 := inductive_read_recs_eq hrr
                    rw [hi4] at h
                    cases r8 with
                    | Err _ => have := Result.ok_injective h; cases this; exact hp2
                    | Ok _ => exact inputPres_trans hp2 (inductive_check_block_pres w64 h)
  let ⟨hc, hcl, hwr, _⟩ := hp.1 hwf
  exact ⟨hc, hcl, hwr⟩

private theorem inductive_add_typed_loop0_pres (w64 : System.Platform.numBits = 64)
    {input : Kernel.parse.Input} {i : Std.U32} {names : alloc.vec.Vec Std.U32} :
    ∀ iter inds ctors res,
      Kernel.inductive.add_typed_loop0 iter input i names inds ctors = .ok res →
      InputPres input res.2 := by
  partial_induct Kernel.inductive.add_typed_loop0
  intro _ ih iter inds ctors res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none =>
    rcases bind_eq_ok h with ⟨⟨r0, input1⟩, hbh, h⟩
    have hp1 := inputPres_of_frameEq (inductive_block_header_frameEq hbh)
    cases r0 with
    | Err _ =>
      have hres := Result.ok_injective h
      subst hres
      exact hp1
    | Ok val =>
      rcases bind_eq_ok h with ⟨r1, _, h⟩
      cases r1 with
      | Err _ =>
        have hres := Result.ok_injective h
        subst hres
        exact hp1
      | Ok val1 =>
        rcases res with ⟨r, input'⟩
        exact inputPres_trans hp1 (inductive_check_block_pres w64 h)
  | some i1 =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨r0, _, h⟩
    cases r0 with
    | Err _ =>
      have hres := Result.ok_injective h
      subst hres
      exact inputPres_refl _
    | Ok val =>
      dsimp only [lift] at h; rw [Std.bind_ok, Std.bind_ok] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨inds1, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨s1, _, h⟩
      cases s1 with
      | inr _ =>
        have hres := Result.ok_injective h
        subst hres
        exact inputPres_refl _
      | inl v1 =>
        exact ih iter1 inds1 v1 res h

private theorem inductive_add_typed_pres_aux (w64 : System.Platform.numBits = 64)
    {input input' : Kernel.parse.Input} {block : Kernel.declaration.InductiveBlock}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.add_typed input block = .ok (r, input')) :
    InputPres input input' := by
  unfold Kernel.inductive.add_typed at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  exact inductive_add_typed_loop0_pres w64 _ _ _ (r, input') h

/-- Normal-return preservation across `Kernel.inductive.add_typed` (both inner `Ok` and every
inner `Err`): core-only `SessionCoreWF`, `clique`, `env.written = none`, and `env.names` length
monotonicity (requiring no copies or interner-frame premises), together with whole-`views`,
arena-`.base`, `SessionNameInternFrames`, and `compact_name_intern = none` preservation. -/
theorem inductive_add_typed_pres (w64 : System.Platform.numBits = 64)
    {input input' : Kernel.parse.Input} {block : Kernel.declaration.InductiveBlock}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.add_typed input block = .ok (r, input')) :
    (SessionCoreWF input →
      SessionCoreWF input' ∧ input'.clique = input.clique ∧
      (input.env.written = none → input'.env.written = none) ∧
      sessionArenaLen input.env.names ≤ sessionArenaLen input'.env.names) ∧
    input'.views = input.views ∧
    input'.env.names.base = input.env.names.base ∧
    input'.env.name_keys.base = input.env.name_keys.base ∧
    (∀ niBounds, SessionNameInternFrames input.env.name_intern niBounds →
      SessionNameInternFrames input'.env.name_intern niBounds ∧
      (input.env.compact_name_intern = none → input'.env.compact_name_intern = none)) := by
  obtain ⟨h1, h2, h3, h4, h5, _, _, _⟩ := inductive_add_typed_pres_aux w64 h
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Normal-return index-map equality across `Kernel.inductive.add_typed` (both inner `Ok` and
every inner `Err`), reusing `SessionInductive`'s `InputPres` frame machinery under `w64` with no
session-invariant premises; definitionally equal to
`SessionIndexRollback.IndexMapsEq input input'`. -/
theorem inductive_add_typed_index_maps_eq (w64 : System.Platform.numBits = 64)
    {input input' : Kernel.parse.Input} {block : Kernel.declaration.InductiveBlock}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.inductive.add_typed input block = .ok (r, input')) :
    input.names = input'.names ∧ input.levels = input'.levels ∧ input.exprs = input'.exprs := by
  obtain ⟨_, _, _, _, _, hns, hlv, hex⟩ := inductive_add_typed_pres_aux w64 h
  exact ⟨hns.symm, hlv.symm, hex.symm⟩

/-- Unconditional normal-return preservation of `SessionCoreWF` across `Kernel.parse.Input.record`,
covering declarations, inductive blocks, quotients, and closed-clique transitions. -/
theorem parse_input_record_session_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {v : Kernel.json.Value}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hrec : Kernel.parse.Input.record self v = .ok (r, self')) :
    SessionCoreWF self' ∧ (self.env.written = none → self'.env.written = none) :=
  parse_input_record_session_wf_of_inductive w64 hwf
    (fun _ _ _ _ hadd =>
      let ⟨hwf', _, hwr⟩ := inductive_add_session_wf w64 hwf hadd
      ⟨hwf', hwr⟩)
    hrec

/-- Unconditional normal-return preservation of `SessionCoreWF` across
`Kernel.parse.Input.commit_inner` for all `Kernel.ingest.Record` variants. -/
theorem parse_input_commit_inner_session_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {rec : Kernel.ingest.Record}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (h : Kernel.parse.Input.commit_inner self rec = .ok (r, self')) :
    SessionCoreWF self' ∧ (self.env.written = none → self'.env.written = none) :=
  parse_input_commit_inner_session_wf_of_record w64 hwf
    (fun _ _ _ _ hwf1 _ hrec => (parse_input_record_session_wf w64 hwf1 hrec).1)
    h

/-- Unconditional normal-return preservation of `SessionCoreWF` across `Kernel.parse.Input.commit`
for all `Kernel.ingest.Record` variants, including transaction write-log framing and rewind. -/
theorem parse_input_commit_session_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {rec : Kernel.ingest.Record}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (h : Kernel.parse.Input.commit self rec = .ok (r, self')) :
    SessionCoreWF self' ∧ (self.env.written = none → self'.env.written = none) :=
  parse_input_commit_session_wf_of_record w64 hwf
    (fun _ _ _ _ hwf1 _ hrec => (parse_input_record_session_wf w64 hwf1 hrec).1)
    h

/-- Unconditional normal-return preservation of `SessionCoreWF` across
`Kernel.parse.Input.general_line` for all decoded JSON lines. -/
theorem parse_input_general_line_session_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {doc doc' : Kernel.json.Document} {first : Bool}
    {line : Slice Std.U8}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (h : Kernel.parse.Input.general_line self doc first line = .ok (r, self', doc')) :
    SessionCoreWF self' ∧ (self.env.written = none → self'.env.written = none) :=
  parse_input_general_line_session_wf_of_record w64 hwf
    (fun _ _ _ _ hwf1 hrec => (parse_input_record_session_wf w64 hwf1 hrec).1)
    h

end LeapRefinement.Reader
