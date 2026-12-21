module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.SessionCore
public import LeapRefinement.Reader.SessionDecl
public import LeapRefinement.Reader.SessionCopies
public import LeapRefinement.Reader.SessionNameIntern
public import LeapRefinement.Reader.SessionViewBounds
public import LeapRefinement.Reader.SessionDeclareComp
public import LeapRefinement.Reader.SessionDeclareBackends
public import LeapRefinement.Reader.SessionArtifactDecls

/-!
# Artifact Arena Bridge and Replay Composition (`artifact::arena`, `artifact::replay`)

Proves row-default initialization, unconditional and session-level `read_terms` frame preservation,
`read_tables` session/row invariant preservation, and end-to-end `parse.artifact.replay`
composition:

- `parse_artifact_arena_rows_default_spec`: `Rows.default` initializes all five row vectors to `[]`.
- `parse_artifact_arena_read_terms_frame_eq` and `parse_artifact_arena_read_terms_inv`: every normal
  return (`Ok` and `Err`) of `parse.artifact.arena.read_terms` leaves `input.{env, names, clique,
  views}` and `rows.{names, levels, level_parameters, declarations}` unchanged and preserves
  `SessionDeclareInv`, bridging `read_directory` to `read_blocks`.
- `parse_artifact_arena_read_tables_inv`: every normal return (`Ok` and `Err`) of
  `parse.artifact.arena.read_tables` preserves `SessionDeclareInv`, `input.{views, names}`,
  `input.env.written`, `rows.{declarations, terms}`, and `rows.names` handle boundedness across both
  name and level loops, supplying the entry premises of `parse_artifact_decls_read_directory_inv`.
- `parse_artifact_replay_inv`: composes `read_references`, `replay_loop`, `Rows.default`,
  `read_tables`, `read_directory`, `read_terms`, `read_blocks`, `Reader.end`, and both
  `literal_dependencies` checks into `SessionDeclareInv` on every normal return plus both
  `rows'.declarations` and `rows'.names` handle boundedness at `sessionArenaLen input'.env.names`
  on `Ok`.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint

/-! ## Section 1: Numeric name construction -/

/-- Numeric name construction preserves the declaration invariant and the write log.
The returned handle is strictly below the resulting names arena length. -/
theorem env_num_name_declare_inv (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} {e : Kernel.env.Environment} {pre out : Std.U32}
    {num : num_bigint.biguint.BigUint} {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (h : Kernel.env.Environment.num_name self.env pre num = .ok (out, e)) :
    SessionDeclareInv self { self with env := e } bounds niBounds ∧
    e.written = self.env.written ∧
    out.val < sessionArenaLen e.names := by
  have ⟨h1, h2, h3, h4, _, _, _, h8, h9⟩ := hcore
  obtain ⟨hout, hle, heqLen, hnames', hkeys', hni', hcni', hwr⟩ :=
    env_num_name_session_wf w64 h1 h2 h3 h4 h8 h9 h
  obtain ⟨hnb, hnkb⟩ := env_num_name_arena_base_eq h
  obtain ⟨hf', hcni_none, _⟩ := env_num_name_name_intern_frames hf h
  have hcore' := sessionCoreWF_of_env_step hcore hle heqLen hnames' hkeys' hni' hcni'
  have hinv' : SessionViewsCopiesInv { self with env := e } bounds :=
    session_views_copies_inv_mono (self := self) (self' := { self with env := e })
      rfl rfl rfl hle hinv
  exact ⟨⟨hcore', hnb, hnkb, hinv', hf', hcni_none, rfl, fun hw => hwr.trans hw, hle⟩, hwr, hout⟩

/-! ## Section 2: `Rows.default` Initialization -/

/-- `Kernel.parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default` produces empty vectors for
all five row tables. -/
theorem parse_artifact_arena_rows_default_spec
    {rows : Kernel.parse.artifact.arena.Rows}
    (h : Kernel.parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default = .ok rows) :
    rows.names.val = [] ∧
    rows.levels.val = [] ∧
    rows.level_parameters.val = [] ∧
    rows.terms.val = [] ∧
    rows.declarations.val = [] := by
  unfold Kernel.parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default at h
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, Std.bind_ok] at h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 3: Term-Table Bridge (`read_terms`) -/

private def ReadTermsS1Eq (input : Kernel.parse.Input)
    (s1 : _root_.Sum
      (Kernel.parse.Input × Kernel.parse.artifact.wire.Reader ×
        Kernel.parse.artifact.arena.Needs × Kernel.parse.artifact.arena.Needs ×
        Bool × Kernel.expr_ast.Node)
      (core.result.Result
        (alloc.vec.Vec Kernel.parse.artifact.arena.Needs × Kernel.parse.artifact.arena.Needs)
        (Kernel.error_ast.Error Kernel.error.Diagnostic) ×
        Kernel.parse.Input × Kernel.parse.artifact.wire.Reader)) : Prop :=
  match s1 with
  | .inl (input1, _, _, _, _, _) => input1 = input
  | .inr (_, input1, _) => input1 = input

private theorem read_terms_loop_frame_eq_saa
    {imported : Slice Kernel.parse.artifact.InstalledRows}
    {declaration_blocks : Slice Std.U32}
    {declaration_arities : Slice Std.Usize} :
    ∀ input reader rows needs literals count i res,
      Kernel.parse.artifact.arena.read_terms_loop imported declaration_blocks declaration_arities
        input reader rows needs literals count i = .ok res →
      match res with
      | .inl (_, input', _, rows') =>
        input'.env = input.env ∧
        input'.names = input.names ∧
        input'.clique = input.clique ∧
        input'.views = input.views ∧
        rows'.names = rows.names ∧
        rows'.levels = rows.levels ∧
        rows'.level_parameters = rows.level_parameters ∧
        rows'.declarations = rows.declarations ∧
        input'.levels = input.levels ∧
        input'.exprs = input.exprs
      | .inr (_, _, input', _, rows') =>
        input'.env = input.env ∧
        input'.names = input.names ∧
        input'.clique = input.clique ∧
        input'.views = input.views ∧
        rows'.names = rows.names ∧
        rows'.levels = rows.levels ∧
        rows'.level_parameters = rows.level_parameters ∧
        rows'.declarations = rows.declarations ∧
        input'.levels = input.levels ∧
        input'.exprs = input.exprs := by
  partial_induct Kernel.parse.artifact.arena.read_terms_loop
  intro _ ih input reader rows needs literals count i res hloop
  dsimp only at hloop
  by_cases hlt : i < count
  · rw [ite_eq_left hlt] at hloop
    obtain ⟨⟨r, reader1⟩, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨s, hs, hloop⟩ := bind_eq_ok hloop
    have hs_eq :
        match s with
        | .inl (_, input1, _) =>
          input1.env = input.env ∧
          input1.names = input.names ∧
          input1.clique = input.clique ∧
          input1.views = input.views ∧
          input1.levels = input.levels ∧
          input1.exprs = input.exprs
        | .inr (input1, _, rows1, _, _, _, _) =>
          input1.env = input.env ∧
          input1.names = input.names ∧
          input1.clique = input.clique ∧
          input1.views = input.views ∧
          rows1.names = rows.names ∧
          rows1.levels = rows.levels ∧
          rows1.level_parameters = rows.level_parameters ∧
          rows1.declarations = rows.declarations ∧
          input1.levels = input.levels ∧
          input1.exprs = input.exprs := by
      clear ih
      cases r with
      | Err _ =>
        cases Result.ok_injective hs
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | Ok val =>
        obtain ⟨required, _, hs⟩ := bind_eq_ok hs
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        have hs1_eq : ReadTermsS1Eq input s1 := by
          clear hs
          split at hs1
          · obtain ⟨⟨r1, _⟩, _, hs1⟩ := bind_eq_ok hs1
            cases r1 <;> (cases Result.ok_injective hs1; rfl)
          · obtain ⟨⟨r1, _⟩, _, hs1⟩ := bind_eq_ok hs1
            cases r1 <;> (cases Result.ok_injective hs1; rfl)
          · obtain ⟨⟨r1, _⟩, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
            have hs2_eq :
                match s2 with
                | .inl (_, input1, _) => input1 = input
                | .inr (input1, _, _, _, _, _) => input1 = input := by
              cases r1 with
              | Err _ => cases Result.ok_injective hs2; rfl
              | Ok val1 =>
                obtain ⟨r2, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
                have hs3_eq : s3 = s2 := by cases s3 <;> exact Result.ok_injective hs2
                subst hs3_eq
                cases r2 with
                | Err _ => cases Result.ok_injective hs3; rfl
                | Ok val2 =>
                  obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
                  have hs4_eq :
                      match s4 with
                      | .inl (input1, _, _, _) => input1 = input
                      | .inr (_, input1, _) => input1 = input := by
                    by_cases hsl : val1.slot = Kernel.parse.artifact.wire.SELF_SLOT
                    · rw [ite_eq_left hsl] at hs4
                      obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                      obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                      obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                      obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                      cases Result.ok_injective hs4; rfl
                    · rw [ite_eq_right hsl] at hs4
                      obtain ⟨r3, _, hs4⟩ := bind_eq_ok hs4
                      cases r3 <;> (cases Result.ok_injective hs4; rfl)
                  obtain ⟨s5, hs5, hs3⟩ := bind_eq_ok hs3
                  have hs5_eq : s5 = s3 := by cases s5 <;> exact Result.ok_injective hs3
                  subst hs5_eq
                  cases s4 with
                  | inr _ => cases Result.ok_injective hs5; exact hs4_eq
                  | inl t =>
                    rcases t with ⟨input1, _, _, _⟩
                    obtain ⟨⟨r3, _⟩, _, hs5⟩ := bind_eq_ok hs5
                    cases r3 with
                    | Err _ => cases Result.ok_injective hs5; exact hs4_eq
                    | Ok _ =>
                      obtain ⟨_, _, hs5⟩ := bind_eq_ok hs5
                      cases Result.ok_injective hs5; exact hs4_eq
            cases s2 <;> (cases Result.ok_injective hs1; exact hs2_eq)
          · obtain ⟨⟨r1, _, _⟩, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
            cases s3 with
            | inl _ => cases Result.ok_injective hs1; rfl
            | inr t3 =>
              cases Result.ok_injective hs1
              cases r1 with
              | Err _ => cases Result.ok_injective hs3
              | Ok _ =>
                obtain ⟨⟨r2, _, _⟩, _, hs3⟩ := bind_eq_ok hs3
                obtain ⟨s5, hs5, hs3⟩ := bind_eq_ok hs3
                have hs5_eq : s5 = .inr t3 := by cases s5 <;> exact Result.ok_injective hs3
                cases r2 with
                | Err _ => cases (Result.ok_injective hs5).trans hs5_eq
                | Ok _ =>
                  obtain ⟨⟨r3, _, _⟩, _, hs5⟩ := bind_eq_ok hs5
                  cases r3 with
                  | Err _ => cases (Result.ok_injective hs5).trans hs5_eq
                  | Ok _ =>
                    cases Sum.inr.inj ((Result.ok_injective hs5).trans hs5_eq)
                    rfl
          · obtain ⟨⟨r1, _⟩, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
            cases s2 with
            | inl _ => cases Result.ok_injective hs1; rfl
            | inr t2 =>
              cases Result.ok_injective hs1
              cases r1 with
              | Err _ => cases Result.ok_injective hs2
              | Ok val1 =>
                obtain ⟨r2, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
                have hs3_eq : s3 = .inr t2 := by cases s3 <;> exact Result.ok_injective hs2
                cases r2 with
                | Err _ => cases (Result.ok_injective hs3).trans hs3_eq
                | Ok _ =>
                  obtain ⟨⟨r3, _⟩, _, hs3⟩ := bind_eq_ok hs3
                  obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
                  have hs4_eq : s4 = s3 := by cases s4 <;> exact Result.ok_injective hs3
                  rw [hs4_eq] at hs4
                  cases r3 with
                  | Err _ => cases (Result.ok_injective hs4).trans hs3_eq
                  | Ok _ =>
                    obtain ⟨⟨r4, _, _⟩, _, hs4⟩ := bind_eq_ok hs4
                    cases r4 with
                    | Err _ => cases (Result.ok_injective hs4).trans hs3_eq
                    | Ok _ =>
                      change (if val1.slot = Kernel.parse.artifact.wire.SELF_SLOT then _ else _) = _ at hs4
                      by_cases hsl : val1.slot = Kernel.parse.artifact.wire.SELF_SLOT
                      · rw [ite_eq_left hsl] at hs4
                        obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                        obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                        obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                        cases Sum.inr.inj ((Result.ok_injective hs4).trans hs3_eq)
                        rfl
                      · rw [ite_eq_right hsl] at hs4
                        cases Sum.inr.inj ((Result.ok_injective hs4).trans hs3_eq)
                        rfl
          · obtain ⟨⟨r1, _⟩, _, hs1⟩ := bind_eq_ok hs1
            cases r1 with
            | Err _ => cases Result.ok_injective hs1; rfl
            | Ok _ =>
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              cases Result.ok_injective hs1; rfl
          · obtain ⟨⟨r1, _⟩, _, hs1⟩ := bind_eq_ok hs1
            cases r1 with
            | Err _ => cases Result.ok_injective hs1; rfl
            | Ok _ =>
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              cases Result.ok_injective hs1; rfl
          · obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
            cases s2 with
            | inl _ =>
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              cases Result.ok_injective hs1; rfl
            | inr s3 =>
              cases Result.ok_injective hs1
              by_cases hge : 3#u8 ≤ val
              · rw [ite_eq_left hge] at hs2
                by_cases hle : val ≤ 5#u8
                · rw [ite_eq_left hle] at hs2
                  obtain ⟨⟨r1, _, _⟩, _, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨s4, hs4, hs2⟩ := bind_eq_ok hs2
                  cases s4 with
                  | inl _ =>
                    cases Sum.inr.inj (Result.ok_injective hs2); rfl
                  | inr _ =>
                    cases Sum.inr.inj (Result.ok_injective hs2)
                    cases r1 with
                    | Err _ => cases Result.ok_injective hs4
                    | Ok _ =>
                      obtain ⟨⟨r2, _, _⟩, _, hs4⟩ := bind_eq_ok hs4
                      cases r2 with
                      | Err _ => cases Result.ok_injective hs4
                      | Ok _ =>
                        split at hs4 <;> (cases Sum.inr.inj (Result.ok_injective hs4); rfl)
                · rw [ite_eq_right hle] at hs2; cases Result.ok_injective hs2
              · rw [ite_eq_right hge] at hs2; cases Result.ok_injective hs2
        obtain ⟨s2, hs2, hs⟩ := bind_eq_ok hs
        have hs2_eq : s2 = s := by cases s2 <;> exact Result.ok_injective hs
        subst hs2_eq
        cases s1 with
        | inr t =>
          cases Result.ok_injective hs2
          rcases t with ⟨_, input1, _⟩
          have heq : input1 = input := hs1_eq
          subst heq
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | inl t =>
          rcases t with ⟨input1, _, _, _, _, _⟩
          have heq : input1 = input := hs1_eq
          subst heq
          obtain ⟨⟨o, s3⟩, _, hs2⟩ := bind_eq_ok hs2
          obtain ⟨r1, _, hs2⟩ := bind_eq_ok hs2
          cases r1 with
          | Err _ =>
            obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          | Ok _ =>
            obtain ⟨v, _, hs2⟩ := bind_eq_ok hs2
            obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
            obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases s with
    | inl t =>
      cases Result.ok_injective hloop
      exact ⟨hs_eq.1, hs_eq.2.1, hs_eq.2.2.1, hs_eq.2.2.2.1, rfl, rfl, rfl, rfl,
        hs_eq.2.2.2.2.1, hs_eq.2.2.2.2.2⟩
    | inr t =>
      rcases t with ⟨input1, reader1, rows1, needs1, literals1, count1, i1⟩
      obtain ⟨he1, hn1, hc1, hv1, hrn1, hrl1, hrlp1, hrd1, hlv1, hex1⟩ := hs_eq
      have hrec := ih input1 reader1 rows1 needs1 literals1 count1 i1 res hloop
      cases res with
      | inl _ =>
        obtain ⟨he2, hn2, hc2, hv2, hrn2, hrl2, hrlp2, hrd2, hlv2, hex2⟩ := hrec
        exact ⟨he2.trans he1, hn2.trans hn1, hc2.trans hc1, hv2.trans hv1,
          hrn2.trans hrn1, hrl2.trans hrl1, hrlp2.trans hrlp1, hrd2.trans hrd1,
          hlv2.trans hlv1, hex2.trans hex1⟩
      | inr _ =>
        obtain ⟨he2, hn2, hc2, hv2, hrn2, hrl2, hrlp2, hrd2, hlv2, hex2⟩ := hrec
        exact ⟨he2.trans he1, hn2.trans hn1, hc2.trans hc1, hv2.trans hv1,
          hrn2.trans hrn1, hrl2.trans hrl1, hrlp2.trans hrlp1, hrd2.trans hrd1,
          hlv2.trans hlv1, hex2.trans hex1⟩
  · rw [ite_eq_right hlt] at hloop
    cases Result.ok_injective hloop
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem read_terms_frame_eq_saa
    {input input' : Kernel.parse.Input}
    {reader reader' : Kernel.parse.artifact.wire.Reader}
    {imported : Slice Kernel.parse.artifact.InstalledRows}
    {rows rows' : Kernel.parse.artifact.arena.Rows}
    {declaration_blocks : Slice Std.U32}
    {declaration_arities : Slice Std.Usize}
    {r : core.result.Result
      (alloc.vec.Vec Kernel.parse.artifact.arena.Needs × Kernel.parse.artifact.arena.Needs)
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.artifact.arena.read_terms input reader imported rows
      declaration_blocks declaration_arities = .ok (r, input', reader', rows')) :
    input'.env = input.env ∧
    input'.names = input.names ∧
    input'.clique = input.clique ∧
    input'.views = input.views ∧
    rows'.names = rows.names ∧
    rows'.levels = rows.levels ∧
    rows'.level_parameters = rows.level_parameters ∧
    rows'.declarations = rows.declarations ∧
    input'.levels = input.levels ∧
    input'.exprs = input.exprs := by
  unfold Kernel.parse.artifact.arena.read_terms at h
  obtain ⟨literals, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨r0, reader1⟩, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ =>
    cases Result.ok_injective h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | Ok val =>
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hloop := read_terms_loop_frame_eq_saa input reader1 rows
      (alloc.vec.Vec.new Kernel.parse.artifact.arena.Needs) literals val 0#usize s hs
    cases s with
    | inl _ => cases Result.ok_injective h; exact hloop
    | inr _ => cases Result.ok_injective h; exact hloop

/-- Unconditional frame preservation across `Kernel.parse.artifact.arena.read_terms` on every
normal return (`Ok` and all inner `Err` exits, including `construct_artifact = none`): `input.env`,
`input.names`, `input.clique`, `input.views`, and all four non-`terms` fields of `rows` are
unchanged. -/
theorem parse_artifact_arena_read_terms_frame_eq
    {input input' : Kernel.parse.Input}
    {reader reader' : Kernel.parse.artifact.wire.Reader}
    {imported : Slice Kernel.parse.artifact.InstalledRows}
    {rows rows' : Kernel.parse.artifact.arena.Rows}
    {declaration_blocks : Slice Std.U32}
    {declaration_arities : Slice Std.Usize}
    {r : core.result.Result
      (alloc.vec.Vec Kernel.parse.artifact.arena.Needs × Kernel.parse.artifact.arena.Needs)
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.artifact.arena.read_terms input reader imported rows
      declaration_blocks declaration_arities = .ok (r, input', reader', rows')) :
    input'.env = input.env ∧
    input'.names = input.names ∧
    input'.clique = input.clique ∧
    input'.views = input.views ∧
    rows'.names = rows.names ∧
    rows'.levels = rows.levels ∧
    rows'.level_parameters = rows.level_parameters ∧
    rows'.declarations = rows.declarations := by
  obtain ⟨he, hn, hc, hv, hrn, hrl, hrlp, hrd, _, _⟩ := read_terms_frame_eq_saa h
  exact ⟨he, hn, hc, hv, hrn, hrl, hrlp, hrd⟩

private theorem read_terms_index_maps_eq_saa
    {input input' : Kernel.parse.Input}
    {reader reader' : Kernel.parse.artifact.wire.Reader}
    {imported : Slice Kernel.parse.artifact.InstalledRows}
    {rows rows' : Kernel.parse.artifact.arena.Rows}
    {declaration_blocks : Slice Std.U32}
    {declaration_arities : Slice Std.Usize}
    {r : core.result.Result
      (alloc.vec.Vec Kernel.parse.artifact.arena.Needs × Kernel.parse.artifact.arena.Needs)
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.artifact.arena.read_terms input reader imported rows
      declaration_blocks declaration_arities = .ok (r, input', reader', rows')) :
    SessionIndexRollback.IndexMapsEq input input' := by
  obtain ⟨_, hn, _, _, _, _, _, _, hlv, hex⟩ := read_terms_frame_eq_saa h
  exact ⟨hn.symm, hlv.symm, hex.symm⟩

/-- `SessionDeclareInv` preservation across `Kernel.parse.artifact.arena.read_terms` on every
normal return (`Ok` and `Err`), bridging `read_directory` to `read_blocks`. Callers obtain the
unchanged `env`/`views`/`rows` equalities from `parse_artifact_arena_read_terms_frame_eq`. -/
theorem parse_artifact_arena_read_terms_inv
    {input input' : Kernel.parse.Input}
    {reader reader' : Kernel.parse.artifact.wire.Reader}
    {imported : Slice Kernel.parse.artifact.InstalledRows}
    {rows rows' : Kernel.parse.artifact.arena.Rows}
    {declaration_blocks : Slice Std.U32}
    {declaration_arities : Slice Std.Usize}
    {r : core.result.Result
      (alloc.vec.Vec Kernel.parse.artifact.arena.Needs × Kernel.parse.artifact.arena.Needs)
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF input)
    (hinv : SessionViewsCopiesInv input bounds)
    (hf : SessionNameInternFrames input.env.name_intern niBounds)
    (h : Kernel.parse.artifact.arena.read_terms input reader imported rows
      declaration_blocks declaration_arities = .ok (r, input', reader', rows')) :
    SessionDeclareInv input input' bounds niBounds := by
  obtain ⟨henv, hnames, hclique, hviews, _, _, _, _⟩ :=
    parse_artifact_arena_read_terms_frame_eq h
  exact sessionDeclareInv_of_frame_eq hcore hinv hf hclique
    (by rw [henv]) (by rw [henv]) (by rw [henv]) (by rw [henv])
    hnames hviews (fun hw => by rw [henv]; exact hw)

/-! ## Section 4: Table Replay (`read_tables`) -/

private theorem read_tables_loop0_loop0_frame_eq_saa
    {imported : Slice Kernel.parse.artifact.InstalledRows} :
    ∀ input reader rows count i count1 s res,
      Kernel.parse.artifact.arena.read_tables_loop0_loop0 imported input reader rows count i count1 s
        = .ok res →
      match res with
      | .inl (_, input', _, rows') =>
        input'.env = input.env ∧
        input'.names = input.names ∧
        input'.clique = input.clique ∧
        input'.views = input.views ∧
        rows'.names = rows.names ∧
        rows'.terms = rows.terms ∧
        rows'.declarations = rows.declarations ∧
        input'.levels = input.levels ∧
        input'.exprs = input.exprs
      | .inr (input', _, rows') =>
        input'.env = input.env ∧
        input'.names = input.names ∧
        input'.clique = input.clique ∧
        input'.views = input.views ∧
        rows'.names = rows.names ∧
        rows'.terms = rows.terms ∧
        rows'.declarations = rows.declarations ∧
        input'.levels = input.levels ∧
        input'.exprs = input.exprs := by
  partial_induct Kernel.parse.artifact.arena.read_tables_loop0_loop0
  intro _ ih input reader rows count i count1 s res hloop
  dsimp only at hloop
  by_cases hlt : i < count1
  · rw [ite_eq_left hlt] at hloop
    obtain ⟨⟨r, reader1⟩, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨s1, hs1, hloop⟩ := bind_eq_ok hloop
    have hs1_eq :
        match s1 with
        | .inl (_, input1, _) =>
          input1.env = input.env ∧
          input1.names = input.names ∧
          input1.clique = input.clique ∧
          input1.views = input.views ∧
          input1.levels = input.levels ∧
          input1.exprs = input.exprs
        | .inr (input1, _, rows1, _, _, _, _) =>
          input1.env = input.env ∧
          input1.names = input.names ∧
          input1.clique = input.clique ∧
          input1.views = input.views ∧
          rows1.names = rows.names ∧
          rows1.terms = rows.terms ∧
          rows1.declarations = rows.declarations ∧
          input1.levels = input.levels ∧
          input1.exprs = input.exprs := by
      clear ih
      cases r with
      | Err _ =>
        cases Result.ok_injective hs1
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨s2, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
        cases s2 with
        | inr _ =>
          cases Result.ok_injective hs3
          cases Result.ok_injective hs1
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | inl _ =>
          obtain ⟨⟨o, a, i1⟩, _, hs3⟩ := bind_eq_ok hs3
          obtain ⟨r1, _, hs3⟩ := bind_eq_ok hs3
          cases r1 with
          | Err _ =>
            obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
            cases Result.ok_injective hs3
            cases Result.ok_injective hs1
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          | Ok _ =>
            obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
            obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
            obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
            cases Result.ok_injective hs3
            cases Result.ok_injective hs1
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases s1 with
    | inl _ =>
      cases Result.ok_injective hloop
      exact ⟨hs1_eq.1, hs1_eq.2.1, hs1_eq.2.2.1, hs1_eq.2.2.2.1, rfl, rfl, rfl,
        hs1_eq.2.2.2.2.1, hs1_eq.2.2.2.2.2⟩
    | inr t =>
      rcases t with ⟨input1, reader1, rows1, count', i', count1', s'⟩
      obtain ⟨he1, hn1, hc1, hv1, hrn1, hrt1, hrd1, hlv1, hex1⟩ := hs1_eq
      have hrec := ih input1 reader1 rows1 count' i' count1' s' res hloop
      cases res with
      | inl _ =>
        obtain ⟨he2, hn2, hc2, hv2, hrn2, hrt2, hrd2, hlv2, hex2⟩ := hrec
        exact ⟨he2.trans he1, hn2.trans hn1, hc2.trans hc1, hv2.trans hv1,
          hrn2.trans hrn1, hrt2.trans hrt1, hrd2.trans hrd1,
          hlv2.trans hlv1, hex2.trans hex1⟩
      | inr _ =>
        obtain ⟨he2, hn2, hc2, hv2, hrn2, hrt2, hrd2, hlv2, hex2⟩ := hrec
        exact ⟨he2.trans he1, hn2.trans hn1, hc2.trans hc1, hv2.trans hv1,
          hrn2.trans hrn1, hrt2.trans hrt1, hrd2.trans hrd1,
          hlv2.trans hlv1, hex2.trans hex1⟩
  · rw [ite_eq_right hlt] at hloop
    cases Result.ok_injective hloop
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def ReadTablesS1Inv (input : Kernel.parse.Input) (bounds niBounds : List Nat)
    (s1 : _root_.Sum
      (Kernel.parse.Input × Kernel.parse.artifact.wire.Reader × Std.U32)
      (core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic) ×
        Kernel.parse.Input × Kernel.parse.artifact.wire.Reader)) : Prop :=
  match s1 with
  | .inl (input1, _, nm) =>
    SessionDeclareInv input input1 bounds niBounds ∧
    input1.views = input.views ∧
    input1.names = input.names ∧
    input1.env.written = input.env.written ∧
    nm.val < sessionArenaLen input1.env.names
  | .inr (_, input1, _) =>
    SessionDeclareInv input input1 bounds niBounds ∧
    input1.views = input.views ∧
    input1.names = input.names ∧
    input1.env.written = input.env.written

private theorem read_tables_loop0_inv_saa (w64 : System.Platform.numBits = 64)
    {imported : Slice Kernel.parse.artifact.InstalledRows}
    {bounds niBounds : List Nat} :
    ∀ input reader rows count i res,
      SessionCoreWF input →
      SessionViewsCopiesInv input bounds →
      SessionNameInternFrames input.env.name_intern niBounds →
      (∀ n ∈ rows.names.val, n.val < sessionArenaLen input.env.names) →
      Kernel.parse.artifact.arena.read_tables_loop0 imported input reader rows count i = .ok res →
      match res with
      | .inl (_, input', _, rows') =>
        SessionDeclareInv input input' bounds niBounds ∧
        input'.views = input.views ∧
        input'.names = input.names ∧
        input'.env.written = input.env.written ∧
        rows'.declarations = rows.declarations ∧
        rows'.terms = rows.terms ∧
        ∀ n ∈ rows'.names.val, n.val < sessionArenaLen input'.env.names
      | .inr (input', _, rows') =>
        SessionDeclareInv input input' bounds niBounds ∧
        input'.views = input.views ∧
        input'.names = input.names ∧
        input'.env.written = input.env.written ∧
        rows'.declarations = rows.declarations ∧
        rows'.terms = rows.terms ∧
        ∀ n ∈ rows'.names.val, n.val < sessionArenaLen input'.env.names := by
  partial_induct Kernel.parse.artifact.arena.read_tables_loop0
  intro _ ih input reader rows count i res hcore hinv hf hrows_names hloop
  dsimp only at hloop
  by_cases hlt : i < count
  · rw [ite_eq_left hlt] at hloop
    obtain ⟨⟨r, reader1⟩, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨s, hs, hloop⟩ := bind_eq_ok hloop
    have hs_inv :
        match s with
        | .inl (_, input1, _) =>
          SessionDeclareInv input input1 bounds niBounds ∧
          input1.views = input.views ∧
          input1.names = input.names ∧
          input1.env.written = input.env.written
        | .inr (input1, _, rows1, _, _) =>
          SessionDeclareInv input input1 bounds niBounds ∧
          input1.views = input.views ∧
          input1.names = input.names ∧
          input1.env.written = input.env.written ∧
          rows1.declarations = rows.declarations ∧
          rows1.terms = rows.terms ∧
          ∀ n ∈ rows1.names.val, n.val < sessionArenaLen input1.env.names := by
      clear ih
      cases r with
      | Err _ =>
        cases Result.ok_injective hs
        exact ⟨sessionDeclareInv_refl hcore hinv hf, rfl, rfl, rfl⟩
      | Ok val =>
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        have hs1_inv : ReadTablesS1Inv input bounds niBounds s1 := by
          clear hs
          split at hs1
          · cases Result.ok_injective hs1
            exact ⟨sessionDeclareInv_refl hcore hinv hf, rfl, rfl, rfl, hcore.2.2.2.1⟩
          · obtain ⟨⟨r1, _⟩, _, hs1a⟩ := bind_eq_ok hs1
            obtain ⟨s2, hs2, hs1b⟩ := bind_eq_ok hs1a
            obtain ⟨s3, hs3, hs1c⟩ := bind_eq_ok hs1b
            have hs2_inv :
                match s2 with
                | .inl _ => True
                | .inr (.inl (_, input1, _)) =>
                  SessionDeclareInv input input1 bounds niBounds ∧
                  input1.views = input.views ∧
                  input1.names = input.names ∧
                  input1.env.written = input.env.written
                | .inr (.inr (input1, _, nm)) =>
                  SessionDeclareInv input input1 bounds niBounds ∧
                  input1.views = input.views ∧
                  input1.names = input.names ∧
                  input1.env.written = input.env.written ∧
                  nm.val < sessionArenaLen input1.env.names := by
              cases r1 with
              | Err _ => cases Result.ok_injective hs2; trivial
              | Ok _ =>
                obtain ⟨r2, _, hs2⟩ := bind_eq_ok hs2
                cases r2 with
                | Err _ => cases Result.ok_injective hs2; trivial
                | Ok _ =>
                  obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨r3, _, hs2⟩ := bind_eq_ok hs2
                  cases r3 with
                  | Err _ =>
                    cases Result.ok_injective hs2
                    exact ⟨sessionDeclareInv_refl hcore hinv hf, rfl, rfl, rfl⟩
                  | Ok _ =>
                    obtain ⟨s3', hs3', hs2⟩ := bind_eq_ok hs2
                    obtain ⟨s4, hs4, hs2⟩ := bind_eq_ok hs2
                    cases s3' with
                    | inr _ =>
                      cases Result.ok_injective hs4
                      cases Result.ok_injective hs2
                      exact ⟨sessionDeclareInv_refl hcore hinv hf, rfl, rfl, rfl⟩
                    | inl _ =>
                      cases Result.ok_injective hs4
                      cases Result.ok_injective hs2
                      rw [ite_eq_left (by decide)] at hs3'
                      obtain ⟨⟨r4, _⟩, _, hs3'⟩ := bind_eq_ok hs3'
                      cases r4 with
                      | Err _ => cases Result.ok_injective hs3'
                      | Ok _ =>
                        obtain ⟨⟨nm, e⟩, hstr, hs3'⟩ := bind_eq_ok hs3'
                        cases Sum.inl.inj (Result.ok_injective hs3')
                        obtain ⟨hdi, hwr, hnm⟩ :=
                          env_str_name_declare_inv w64 hcore hinv hf hstr
                        exact ⟨hdi, rfl, rfl, hwr, hnm⟩
            cases s2 with
            | inl _ =>
              cases Result.ok_injective hs3
              cases Result.ok_injective hs1c
              exact ⟨sessionDeclareInv_refl hcore hinv hf, rfl, rfl, rfl⟩
            | inr s4 =>
              cases Result.ok_injective hs3
              cases s3 <;> (cases Result.ok_injective hs1c; exact hs2_inv)
          · obtain ⟨⟨r1, _⟩, _, hs1a⟩ := bind_eq_ok hs1
            obtain ⟨s2, hs2, hs1b⟩ := bind_eq_ok hs1a
            obtain ⟨s3, hs3, hs1c⟩ := bind_eq_ok hs1b
            have hs2_inv :
                match s2 with
                | .inl _ => True
                | .inr (.inl (_, input1, _)) =>
                  SessionDeclareInv input input1 bounds niBounds ∧
                  input1.views = input.views ∧
                  input1.names = input.names ∧
                  input1.env.written = input.env.written
                | .inr (.inr (input1, _, nm)) =>
                  SessionDeclareInv input input1 bounds niBounds ∧
                  input1.views = input.views ∧
                  input1.names = input.names ∧
                  input1.env.written = input.env.written ∧
                  nm.val < sessionArenaLen input1.env.names := by
              cases r1 with
              | Err _ => cases Result.ok_injective hs2; trivial
              | Ok _ =>
                obtain ⟨r2, _, hs2⟩ := bind_eq_ok hs2
                cases r2 with
                | Err _ => cases Result.ok_injective hs2; trivial
                | Ok _ =>
                  obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨r3, _, hs2⟩ := bind_eq_ok hs2
                  cases r3 with
                  | Err _ =>
                    cases Result.ok_injective hs2
                    exact ⟨sessionDeclareInv_refl hcore hinv hf, rfl, rfl, rfl⟩
                  | Ok _ =>
                    obtain ⟨s3', hs3', hs2⟩ := bind_eq_ok hs2
                    obtain ⟨s4, hs4, hs2⟩ := bind_eq_ok hs2
                    cases s3' with
                    | inr _ =>
                      cases Result.ok_injective hs4
                      cases Result.ok_injective hs2
                      exact ⟨sessionDeclareInv_refl hcore hinv hf, rfl, rfl, rfl⟩
                    | inl _ =>
                      cases Result.ok_injective hs4
                      cases Result.ok_injective hs2
                      rw [ite_eq_right (by decide)] at hs3'
                      obtain ⟨⟨r4, _⟩, _, hs3'⟩ := bind_eq_ok hs3'
                      cases r4 with
                      | Err _ => cases Result.ok_injective hs3'
                      | Ok _ =>
                        obtain ⟨⟨nm, e⟩, hnum, hs3'⟩ := bind_eq_ok hs3'
                        cases Sum.inl.inj (Result.ok_injective hs3')
                        obtain ⟨hdi, hwr, hnm⟩ :=
                          env_num_name_declare_inv w64 hcore hinv hf hnum
                        exact ⟨hdi, rfl, rfl, hwr, hnm⟩
            cases s2 with
            | inl _ =>
              cases Result.ok_injective hs3
              cases Result.ok_injective hs1c
              exact ⟨sessionDeclareInv_refl hcore hinv hf, rfl, rfl, rfl⟩
            | inr s4 =>
              cases Result.ok_injective hs3
              cases s3 <;> (cases Result.ok_injective hs1c; exact hs2_inv)
          · obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
            exact ⟨sessionDeclareInv_refl hcore hinv hf, rfl, rfl, rfl⟩
        obtain ⟨s2, hs2, hs⟩ := bind_eq_ok hs
        have hs2_eq : s2 = s := by cases s2 <;> exact Result.ok_injective hs
        subst hs2_eq
        cases s1 with
        | inr _ => cases Result.ok_injective hs2; exact hs1_inv
        | inl t =>
          rcases t with ⟨input1, _, nm⟩
          obtain ⟨hdi1, hv1, hn1, hwr1, hnm1⟩ := hs1_inv
          obtain ⟨v, hv, hs2⟩ := bind_eq_ok hs2
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
          have hv_val := vec_push_ok_spec hv
          refine ⟨hdi1, hv1, hn1, hwr1, rfl, rfl, ?_⟩
          intro n hn
          simp only [hv_val, List.mem_append, List.mem_singleton] at hn
          rcases hn with hn | rfl
          · exact Nat.lt_of_lt_of_le (hrows_names n hn) hdi1.2.2.2.2.2.2.2.2
          · exact hnm1
    cases s with
    | inl _ =>
      cases Result.ok_injective hloop
      obtain ⟨hdi1, hv1, hn1, hwr1⟩ := hs_inv
      refine ⟨hdi1, hv1, hn1, hwr1, rfl, rfl, ?_⟩
      intro n hn
      exact Nat.lt_of_lt_of_le (hrows_names n hn) hdi1.2.2.2.2.2.2.2.2
    | inr t =>
      rcases t with ⟨input1, reader1, rows1, count1, i1⟩
      obtain ⟨hdi1, hv1, hn1, hwr1, hrd1, hrt1, hrn1⟩ := hs_inv
      have hrec := ih input1 reader1 rows1 count1 i1 res
        hdi1.1 hdi1.2.2.2.1 hdi1.2.2.2.2.1 hrn1 hloop
      cases res with
      | inl _ =>
        obtain ⟨hdi2, hv2, hn2, hwr2, hrd2, hrt2, hrn2⟩ := hrec
        exact ⟨sessionDeclareInv_trans hdi1 hdi2, hv2.trans hv1, hn2.trans hn1,
          hwr2.trans hwr1, hrd2.trans hrd1, hrt2.trans hrt1, hrn2⟩
      | inr _ =>
        obtain ⟨hdi2, hv2, hn2, hwr2, hrd2, hrt2, hrn2⟩ := hrec
        exact ⟨sessionDeclareInv_trans hdi1 hdi2, hv2.trans hv1, hn2.trans hn1,
          hwr2.trans hwr1, hrd2.trans hrd1, hrt2.trans hrt1, hrn2⟩
  · rw [ite_eq_right hlt] at hloop
    obtain ⟨⟨r, reader1⟩, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨s, hs, hloop⟩ := bind_eq_ok hloop
    have hs_eq : s = res := by cases s <;> exact Result.ok_injective hloop
    subst hs_eq
    cases r with
    | Err _ =>
      cases Result.ok_injective hs
      exact ⟨sessionDeclareInv_refl hcore hinv hf, rfl, rfl, rfl, rfl, rfl, hrows_names⟩
    | Ok val =>
      obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
      have hs1_eq : s1 = s := by cases s1 <;> exact Result.ok_injective hs
      subst hs1_eq
      have hll := read_tables_loop0_loop0_frame_eq_saa input reader1 rows count 0#usize val
        reader.remaining s1 hs1
      cases s1 with
      | inl _ =>
        obtain ⟨henv, hnames, hclique, hviews, hrn, hrt, hrd, _, _⟩ := hll
        refine ⟨sessionDeclareInv_of_frame_eq hcore hinv hf hclique
          (by rw [henv]) (by rw [henv]) (by rw [henv]) (by rw [henv])
          hnames hviews (fun hw => by rw [henv]; exact hw),
          hviews, hnames, by rw [henv], hrd, hrt, ?_⟩
        rw [hrn, henv]; exact hrows_names
      | inr _ =>
        obtain ⟨henv, hnames, hclique, hviews, hrn, hrt, hrd, _, _⟩ := hll
        refine ⟨sessionDeclareInv_of_frame_eq hcore hinv hf hclique
          (by rw [henv]) (by rw [henv]) (by rw [henv]) (by rw [henv])
          hnames hviews (fun hw => by rw [henv]; exact hw),
          hviews, hnames, by rw [henv], hrd, hrt, ?_⟩
        rw [hrn, henv]; exact hrows_names

/-- `SessionDeclareInv`, exact `views`/`names`/`env.written`/`rows.{declarations,terms}`
preservation, and `rows.names` handle boundedness across `Kernel.parse.artifact.arena.read_tables`
on every normal return (`Ok` and `Err`). Combined with `Rows.default` and a caller's
`SessionArenaBackingWF input.env.name_keys` (transported via `input'.env.name_keys.base =
input.env.name_keys.base`), supplies all five entry premises of
`parse_artifact_decls_read_directory_inv`. -/
theorem parse_artifact_arena_read_tables_inv (w64 : System.Platform.numBits = 64)
    {input input' : Kernel.parse.Input}
    {reader reader' : Kernel.parse.artifact.wire.Reader}
    {imported : Slice Kernel.parse.artifact.InstalledRows}
    {rows rows' : Kernel.parse.artifact.arena.Rows}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF input)
    (hinv : SessionViewsCopiesInv input bounds)
    (hf : SessionNameInternFrames input.env.name_intern niBounds)
    (hrows_names : ∀ n ∈ rows.names.val, n.val < sessionArenaLen input.env.names)
    (h : Kernel.parse.artifact.arena.read_tables input reader imported rows =
      .ok (r, input', reader', rows')) :
    SessionDeclareInv input input' bounds niBounds ∧
    input'.views = input.views ∧
    input'.names = input.names ∧
    input'.env.written = input.env.written ∧
    rows'.declarations = rows.declarations ∧
    rows'.terms = rows.terms ∧
    ∀ n ∈ rows'.names.val, n.val < sessionArenaLen input'.env.names := by
  unfold Kernel.parse.artifact.arena.read_tables at h
  obtain ⟨⟨r0, reader1⟩, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ =>
    cases Result.ok_injective h
    exact ⟨sessionDeclareInv_refl hcore hinv hf, rfl, rfl, rfl, rfl, rfl, hrows_names⟩
  | Ok val =>
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hloop := read_tables_loop0_inv_saa w64 input reader1 rows val 0#usize s
      hcore hinv hf hrows_names hs
    cases s with
    | inl _ => cases Result.ok_injective h; exact hloop
    | inr _ => cases Result.ok_injective h; exact hloop

/-! ## Section 5: End-to-End Replay Composition (`parse.artifact.replay`) -/

/-- `SessionDeclareInv` preservation across `Kernel.parse.artifact.replay` on every normal return
(`Ok` and all inner `Err` exits), plus both `rows'.declarations` and `rows'.names` handle
boundedness at `sessionArenaLen input'.env.names` on `Ok`. -/
theorem parse_artifact_replay_inv (w64 : System.Platform.numBits = 64)
    {input input' : Kernel.parse.Input}
    {reader : Kernel.parse.artifact.wire.Reader}
    {module : Kernel.parse.artifact.Module}
    {provenance : Kernel.parse.artifact.manifest.Provenance}
    {r : core.result.Result
      (Kernel.parse.artifact.arena.Rows × alloc.vec.Vec (Array Std.U8 32#usize × Std.U32))
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF input)
    (hb : SessionArenaBackingWF input.env.name_keys)
    (hinv : SessionViewsCopiesInv input bounds)
    (hf : SessionNameInternFrames input.env.name_intern niBounds)
    (h : Kernel.parse.artifact.replay input reader module provenance = .ok (r, input')) :
    SessionDeclareInv input input' bounds niBounds ∧
    ∀ rows' addresses, r = .Ok (rows', addresses) →
      (∀ d ∈ rows'.declarations.val, d.val < sessionArenaLen input'.env.names) ∧
      (∀ n ∈ rows'.names.val, n.val < sessionArenaLen input'.env.names) := by
  unfold Kernel.parse.artifact.replay at h
  obtain ⟨⟨r0, reader1⟩, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ =>
    cases Result.ok_injective h
    exact ⟨sessionDeclareInv_refl hcore hinv hf, fun _ _ hok => by cases hok⟩
  | Ok val =>
    obtain ⟨imported1, _, h⟩ := bind_eq_ok h
    obtain ⟨rows, hrows_def, h⟩ := bind_eq_ok h
    obtain ⟨hdef_names, _, _, _, hdef_decls⟩ := parse_artifact_arena_rows_default_spec hrows_def
    obtain ⟨⟨r1, input1, reader2, rows1⟩, htables, h⟩ := bind_eq_ok h
    have hrows0_names : ∀ n ∈ rows.names.val, n.val < sessionArenaLen input.env.names := by
      rw [hdef_names]; intro _ hn; cases hn
    obtain ⟨hdi1, _, _, _, hrows1_decls, _, hrows1_names_bd⟩ :=
      parse_artifact_arena_read_tables_inv w64 hcore hinv hf hrows0_names htables
    cases r1 with
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨hdi1, fun _ _ hok => by cases hok⟩
    | Ok _ =>
      have hb1 : SessionArenaBackingWF input1.env.name_keys := by
        unfold SessionArenaBackingWF at hb ⊢
        rw [hdi1.2.2.1]
        exact hb
      have hrows1_empty : rows1.declarations.val = [] := by rw [hrows1_decls, hdef_decls]
      obtain ⟨⟨r2, input2, reader3, rows2⟩, hdir, h⟩ := bind_eq_ok h
      obtain ⟨hdi2, _, _, _, hrows2_names_eq, _, hdir_ok⟩ :=
        parse_artifact_decls_read_directory_inv w64 hdi1.1 hb1 hdi1.2.2.2.1 hdi1.2.2.2.2.1
          hrows1_empty hdir
      have hdi12 := sessionDeclareInv_trans hdi1 hdi2
      cases r2 with
      | Err _ =>
        cases Result.ok_injective h
        exact ⟨hdi12, fun _ _ hok => by cases hok⟩
      | Ok dir =>
        have halign2 := hdir_ok dir rfl
        obtain ⟨⟨r3, input3, reader4, rows3⟩, hterms, h⟩ := bind_eq_ok h
        have hdi3 :=
          parse_artifact_arena_read_terms_inv hdi2.1 hdi2.2.2.2.1 hdi2.2.2.2.2.1 hterms
        obtain ⟨henv3, _, _, _, hnames3, _, _, hdecls3⟩ :=
          parse_artifact_arena_read_terms_frame_eq hterms
        have hdi123 := sessionDeclareInv_trans hdi12 hdi3
        cases r3 with
        | Err _ =>
          cases Result.ok_injective h
          exact ⟨hdi123, fun _ _ hok => by cases hok⟩
        | Ok val2 =>
          rcases val2 with ⟨needs, literals⟩
          have hrb3 : ArtifactDeclsRowsBounded rows3 dir (sessionArenaLen input3.env.names) := by
            unfold ArtifactDeclsRowsBounded
            rw [hdecls3, henv3]
            exact halign2.1
          obtain ⟨⟨r4, input4, reader5⟩, hblks, h⟩ := bind_eq_ok h
          have hdi4 :=
            parse_artifact_decls_read_blocks_inv w64 hdi3.1 hdi3.2.2.2.1 hdi3.2.2.2.2.1 hrb3 hblks
          have hdi1234 := sessionDeclareInv_trans hdi123 hdi4
          cases r4 with
          | Err _ =>
            cases Result.ok_injective h
            exact ⟨hdi1234, fun _ _ hok => by cases hok⟩
          | Ok _ =>
            obtain ⟨r5, _, h⟩ := bind_eq_ok h
            cases r5 with
            | Err _ =>
              cases Result.ok_injective h
              exact ⟨hdi1234, fun _ _ hok => by cases hok⟩
            | Ok _ =>
              have hrows3_decls_bd :
                  ∀ d ∈ rows3.declarations.val, d.val < sessionArenaLen input4.env.names :=
                fun d hd => Nat.lt_of_lt_of_le (hrb3.2.1 d hd) hdi4.2.2.2.2.2.2.2.2
              have hrows3_names_bd :
                  ∀ n ∈ rows3.names.val, n.val < sessionArenaLen input4.env.names := by
                intro n hn
                rw [hnames3, hrows2_names_eq] at hn
                have h1 := hrows1_names_bd n hn
                have h2 := Nat.lt_of_lt_of_le h1 hdi2.2.2.2.2.2.2.2.2
                rw [← henv3] at h2
                exact Nat.lt_of_lt_of_le h2 hdi4.2.2.2.2.2.2.2.2
              cases hls : literals.string with
              | true =>
                simp only [hls, ↓reduceIte] at h
                obtain ⟨_, _, h⟩ := bind_eq_ok h
                obtain ⟨r6, _, h⟩ := bind_eq_ok h
                cases r6 with
                | Err _ =>
                  cases Result.ok_injective h
                  exact ⟨hdi1234, fun _ _ hok => by cases hok⟩
                | Ok _ =>
                  cases Result.ok_injective h
                  refine ⟨hdi1234, fun _ _ hok => ?_⟩
                  rcases Prod.mk.inj (core.result.Result.Ok.inj hok) with ⟨rfl, _⟩
                  exact ⟨hrows3_decls_bd, hrows3_names_bd⟩
              | false =>
                simp only [hls, Bool.false_eq_true, ↓reduceIte] at h
                cases hln : literals.nat with
                | true =>
                  simp only [hln, ↓reduceIte] at h
                  obtain ⟨_, _, h⟩ := bind_eq_ok h
                  obtain ⟨r6, _, h⟩ := bind_eq_ok h
                  cases r6 with
                  | Err _ =>
                    cases Result.ok_injective h
                    exact ⟨hdi1234, fun _ _ hok => by cases hok⟩
                  | Ok _ =>
                    cases Result.ok_injective h
                    refine ⟨hdi1234, fun _ _ hok => ?_⟩
                    rcases Prod.mk.inj (core.result.Result.Ok.inj hok) with ⟨rfl, _⟩
                    exact ⟨hrows3_decls_bd, hrows3_names_bd⟩
                | false =>
                  simp only [hln, Bool.false_eq_true, ↓reduceIte] at h
                  cases Result.ok_injective h
                  refine ⟨hdi1234, fun _ _ hok => ?_⟩
                  rcases Prod.mk.inj (core.result.Result.Ok.inj hok) with ⟨rfl, _⟩
                  exact ⟨hrows3_decls_bd, hrows3_names_bd⟩

/-! ## Section 6: Unconditional `IndexMapsEq` Preservation (`parse.artifact.replay`) -/

private theorem read_tables_loop0_index_maps_eq_saa
    {imported : Slice Kernel.parse.artifact.InstalledRows} :
    ∀ input reader rows count i res,
      Kernel.parse.artifact.arena.read_tables_loop0 imported input reader rows count i = .ok res →
      match res with
      | .inl (_, input', _, _) => SessionIndexRollback.IndexMapsEq input input'
      | .inr (input', _, _) => SessionIndexRollback.IndexMapsEq input input' := by
  partial_induct Kernel.parse.artifact.arena.read_tables_loop0
  intro _ ih input reader rows count i res hloop
  dsimp only at hloop
  by_cases hlt : i < count
  · rw [ite_eq_left hlt] at hloop
    obtain ⟨⟨r, reader1⟩, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨s, hs, hloop⟩ := bind_eq_ok hloop
    have hs_eq :
        match s with
        | .inl (_, input1, _) => SessionIndexRollback.IndexMapsEq input input1
        | .inr (input1, _, _, _, _) => SessionIndexRollback.IndexMapsEq input input1 := by
      clear ih
      cases r with
      | Err _ => cases Result.ok_injective hs; exact ⟨rfl, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        have hs1_eq :
            match s1 with
            | .inl (input1, _, _) => SessionIndexRollback.IndexMapsEq input input1
            | .inr (_, input1, _) => SessionIndexRollback.IndexMapsEq input input1 := by
          split at hs1
          · cases Result.ok_injective hs1; exact ⟨rfl, rfl, rfl⟩
          · obtain ⟨⟨r1, _⟩, _, hs1a⟩ := bind_eq_ok hs1
            obtain ⟨s2, hs2, hs1b⟩ := bind_eq_ok hs1a
            obtain ⟨s3, hs3, hs1c⟩ := bind_eq_ok hs1b
            have hs2_eq :
                match s2 with
                | .inl _ => True
                | .inr (.inl (_, input1, _)) => SessionIndexRollback.IndexMapsEq input input1
                | .inr (.inr (input1, _, _)) => SessionIndexRollback.IndexMapsEq input input1 := by
              cases r1 with
              | Err _ => cases Result.ok_injective hs2; trivial
              | Ok _ =>
                obtain ⟨r2, _, hs2⟩ := bind_eq_ok hs2
                cases r2 with
                | Err _ => cases Result.ok_injective hs2; trivial
                | Ok _ =>
                  obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨r3, _, hs2⟩ := bind_eq_ok hs2
                  cases r3 with
                  | Err _ => cases Result.ok_injective hs2; exact ⟨rfl, rfl, rfl⟩
                  | Ok _ =>
                    obtain ⟨s3', hs3', hs2⟩ := bind_eq_ok hs2
                    obtain ⟨s4, hs4, hs2⟩ := bind_eq_ok hs2
                    cases s3' with
                    | inr _ =>
                      cases Result.ok_injective hs4
                      cases Result.ok_injective hs2
                      exact ⟨rfl, rfl, rfl⟩
                    | inl _ =>
                      cases Result.ok_injective hs4
                      cases Result.ok_injective hs2
                      rw [ite_eq_left (by decide)] at hs3'
                      obtain ⟨⟨r4, _⟩, _, hs3'⟩ := bind_eq_ok hs3'
                      cases r4 with
                      | Err _ => cases Result.ok_injective hs3'
                      | Ok _ =>
                        obtain ⟨⟨_, _⟩, _, hs3'⟩ := bind_eq_ok hs3'
                        cases Sum.inl.inj (Result.ok_injective hs3')
                        exact ⟨rfl, rfl, rfl⟩
            cases s2 with
            | inl _ =>
              cases Result.ok_injective hs3
              cases Result.ok_injective hs1c
              exact ⟨rfl, rfl, rfl⟩
            | inr _ =>
              cases Result.ok_injective hs3
              cases s3 <;> (cases Result.ok_injective hs1c; exact hs2_eq)
          · obtain ⟨⟨r1, _⟩, _, hs1a⟩ := bind_eq_ok hs1
            obtain ⟨s2, hs2, hs1b⟩ := bind_eq_ok hs1a
            obtain ⟨s3, hs3, hs1c⟩ := bind_eq_ok hs1b
            have hs2_eq :
                match s2 with
                | .inl _ => True
                | .inr (.inl (_, input1, _)) => SessionIndexRollback.IndexMapsEq input input1
                | .inr (.inr (input1, _, _)) => SessionIndexRollback.IndexMapsEq input input1 := by
              cases r1 with
              | Err _ => cases Result.ok_injective hs2; trivial
              | Ok _ =>
                obtain ⟨r2, _, hs2⟩ := bind_eq_ok hs2
                cases r2 with
                | Err _ => cases Result.ok_injective hs2; trivial
                | Ok _ =>
                  obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨r3, _, hs2⟩ := bind_eq_ok hs2
                  cases r3 with
                  | Err _ => cases Result.ok_injective hs2; exact ⟨rfl, rfl, rfl⟩
                  | Ok _ =>
                    obtain ⟨s3', hs3', hs2⟩ := bind_eq_ok hs2
                    obtain ⟨s4, hs4, hs2⟩ := bind_eq_ok hs2
                    cases s3' with
                    | inr _ =>
                      cases Result.ok_injective hs4
                      cases Result.ok_injective hs2
                      exact ⟨rfl, rfl, rfl⟩
                    | inl _ =>
                      cases Result.ok_injective hs4
                      cases Result.ok_injective hs2
                      rw [ite_eq_right (by decide)] at hs3'
                      obtain ⟨⟨r4, _⟩, _, hs3'⟩ := bind_eq_ok hs3'
                      cases r4 with
                      | Err _ => cases Result.ok_injective hs3'
                      | Ok _ =>
                        obtain ⟨⟨_, _⟩, _, hs3'⟩ := bind_eq_ok hs3'
                        cases Sum.inl.inj (Result.ok_injective hs3')
                        exact ⟨rfl, rfl, rfl⟩
            cases s2 with
            | inl _ =>
              cases Result.ok_injective hs3
              cases Result.ok_injective hs1c
              exact ⟨rfl, rfl, rfl⟩
            | inr _ =>
              cases Result.ok_injective hs3
              cases s3 <;> (cases Result.ok_injective hs1c; exact hs2_eq)
          · obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
            exact ⟨rfl, rfl, rfl⟩
        obtain ⟨s2, hs2, hs⟩ := bind_eq_ok hs
        have hs2_eq : s2 = s := by cases s2 <;> exact Result.ok_injective hs
        subst hs2_eq
        cases s1 with
        | inr _ => cases Result.ok_injective hs2; exact hs1_eq
        | inl _ =>
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
          exact hs1_eq
    cases s with
    | inl _ => cases Result.ok_injective hloop; exact hs_eq
    | inr t =>
      rcases t with ⟨input1, reader1, rows1, count1, i1⟩
      have hrec := ih input1 reader1 rows1 count1 i1 res hloop
      cases res with
      | inl _ => exact SessionIndexRollback.indexMapsEq_trans hs_eq hrec
      | inr _ => exact SessionIndexRollback.indexMapsEq_trans hs_eq hrec
  · rw [ite_eq_right hlt] at hloop
    obtain ⟨⟨r, reader1⟩, _, hloop⟩ := bind_eq_ok hloop
    obtain ⟨s, hs, hloop⟩ := bind_eq_ok hloop
    have hs_eq : s = res := by cases s <;> exact Result.ok_injective hloop
    subst hs_eq
    cases r with
    | Err _ => cases Result.ok_injective hs; exact ⟨rfl, rfl, rfl⟩
    | Ok val =>
      obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
      have hs1_eq : s1 = s := by cases s1 <;> exact Result.ok_injective hs
      subst hs1_eq
      have hll := read_tables_loop0_loop0_frame_eq_saa input reader1 rows count 0#usize val
        reader.remaining s1 hs1
      cases s1 with
      | inl _ =>
        obtain ⟨_, hn, _, _, _, _, _, hlv, hex⟩ := hll
        exact ⟨hn.symm, hlv.symm, hex.symm⟩
      | inr _ =>
        obtain ⟨_, hn, _, _, _, _, _, hlv, hex⟩ := hll
        exact ⟨hn.symm, hlv.symm, hex.symm⟩

private theorem read_tables_index_maps_eq_saa
    {input input' : Kernel.parse.Input}
    {reader reader' : Kernel.parse.artifact.wire.Reader}
    {imported : Slice Kernel.parse.artifact.InstalledRows}
    {rows rows' : Kernel.parse.artifact.arena.Rows}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.artifact.arena.read_tables input reader imported rows =
      .ok (r, input', reader', rows')) :
    SessionIndexRollback.IndexMapsEq input input' := by
  unfold Kernel.parse.artifact.arena.read_tables at h
  obtain ⟨⟨r0, reader1⟩, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
  | Ok val =>
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hloop := read_tables_loop0_index_maps_eq_saa input reader1 rows val 0#usize s hs
    cases s with
    | inl _ => cases Result.ok_injective h; exact hloop
    | inr _ => cases Result.ok_injective h; exact hloop

/-- Unconditional `IndexMapsEq` preservation across `Kernel.parse.artifact.replay` on every normal
return (`Ok` and all partial `Err` exits across `read_references`, `read_tables`,
`read_directory`, `read_terms`, `read_blocks`, `Reader.end`, and `literal_dependencies`). -/
theorem parse_artifact_replay_index_maps_eq
    {input input' : Kernel.parse.Input}
    {reader : Kernel.parse.artifact.wire.Reader}
    {module : Kernel.parse.artifact.Module}
    {provenance : Kernel.parse.artifact.manifest.Provenance}
    {r : core.result.Result
      (Kernel.parse.artifact.arena.Rows × alloc.vec.Vec (Array Std.U8 32#usize × Std.U32))
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.artifact.replay input reader module provenance = .ok (r, input')) :
    SessionIndexRollback.IndexMapsEq input input' := by
  unfold Kernel.parse.artifact.replay at h
  obtain ⟨⟨r0, reader1⟩, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
  | Ok _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, input1, reader2, rows1⟩, htables, h⟩ := bind_eq_ok h
    have h1 := read_tables_index_maps_eq_saa htables
    cases r1 with
    | Err _ => cases Result.ok_injective h; exact h1
    | Ok _ =>
      obtain ⟨⟨r2, input2, reader3, rows2⟩, hdir, h⟩ := bind_eq_ok h
      have h12 := SessionIndexRollback.indexMapsEq_trans h1
        (parse_artifact_decls_read_directory_index_maps_eq hdir)
      cases r2 with
      | Err _ => cases Result.ok_injective h; exact h12
      | Ok _ =>
        obtain ⟨⟨r3, input3, reader4, rows3⟩, hterms, h⟩ := bind_eq_ok h
        have h123 := SessionIndexRollback.indexMapsEq_trans h12
          (read_terms_index_maps_eq_saa hterms)
        cases r3 with
        | Err _ => cases Result.ok_injective h; exact h123
        | Ok val2 =>
          rcases val2 with ⟨_, literals⟩
          obtain ⟨⟨r4, input4, _⟩, hblks, h⟩ := bind_eq_ok h
          have h1234 := SessionIndexRollback.indexMapsEq_trans h123
            (parse_artifact_decls_read_blocks_index_maps_eq hblks)
          cases r4 with
          | Err _ => cases Result.ok_injective h; exact h1234
          | Ok _ =>
            obtain ⟨r5, _, h⟩ := bind_eq_ok h
            cases r5 with
            | Err _ => cases Result.ok_injective h; exact h1234
            | Ok _ =>
              cases hls : literals.string with
              | true =>
                simp only [hls, ↓reduceIte] at h
                obtain ⟨_, _, h⟩ := bind_eq_ok h
                obtain ⟨r6, _, h⟩ := bind_eq_ok h
                cases r6 with
                | Err _ => cases Result.ok_injective h; exact h1234
                | Ok _ => cases Result.ok_injective h; exact h1234
              | false =>
                simp only [hls, Bool.false_eq_true, ↓reduceIte] at h
                cases hln : literals.nat with
                | true =>
                  simp only [hln, ↓reduceIte] at h
                  obtain ⟨_, _, h⟩ := bind_eq_ok h
                  obtain ⟨r6, _, h⟩ := bind_eq_ok h
                  cases r6 with
                  | Err _ => cases Result.ok_injective h; exact h1234
                  | Ok _ => cases Result.ok_injective h; exact h1234
                | false =>
                  simp only [hln, Bool.false_eq_true, ↓reduceIte] at h
                  cases Result.ok_injective h; exact h1234

end LeapRefinement.Reader
