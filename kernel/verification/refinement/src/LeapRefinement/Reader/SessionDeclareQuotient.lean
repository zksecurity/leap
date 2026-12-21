module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.SessionCore
public import LeapRefinement.Reader.SessionCopies
public import LeapRefinement.Reader.SessionNameIntern
public import LeapRefinement.Reader.SessionViewBounds
public import LeapRefinement.Reader.SessionInputBacking
public import LeapRefinement.Reader.SessionDeclareComp
public import LeapRefinement.Reader.SessionDecl
public import LeapRefinement.Reader.SessionDeclareBackends

/-!
# Quotient Declaration Backend (`quotient.prerequisite`, `quotient.declare`)

Proves `SessionDeclareInv` preservation across `Kernel.quotient.prerequisite` and
`Kernel.quotient.declare` on every normal return (both inner `Ok` and every inner `Err`, including
potentially mutated intermediate states), and discharges the `quotient.declare` backend obligation
of `parse_input_declare_inner_inv_of_quot_ind` and `parse_input_declare_inv_of_quot_ind`.

Scope conditions:
- `parse_input_declare_inner_inv_of_ind` and `parse_input_declare_inv_of_ind` remain conditional on
  the explicit `inductive.add_typed` (`hind`) backend obligation, which is not discharged in this
  module.
- `parse_input_declare_inv_of_ind` requires entry arena backing
  `SessionArenaBackingWF self.env.names`.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Kernel
open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint

/-- `SessionDeclareInv` preservation across `Kernel.quotient.prerequisite` on every normal
return. -/
theorem quotient_prerequisite_declare_inv
    (w64 : System.Platform.numBits = 64)
    {input input' : Kernel.parse.Input} {text : Str} {n : Std.U32}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF input)
    (hinv : SessionViewsCopiesInv input bounds)
    (hf : SessionNameInternFrames input.env.name_intern niBounds)
    (h : Kernel.quotient.prerequisite input text = .ok (n, input')) :
    SessionDeclareInv input input' bounds niBounds := by
  obtain ⟨hcore', hcl', hwr'⟩ := quotient_prerequisite_session_wf w64 hcore h
  unfold Kernel.quotient.prerequisite at h
  rcases bind_eq_ok h with ⟨⟨n0, e⟩, hname, h⟩
  rcases bind_eq_ok h with ⟨b, _, h⟩
  have hinput' : input' = { input with env := e } := by
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact (Prod.mk.inj (Result.ok_injective h)).2.symm
    | true =>
      simp only [↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  obtain ⟨hbN, hbK⟩ := env_name_arena_base_eq hname
  obtain ⟨hle, _, _, _, _, _, _⟩ :=
    env_name_session_wf w64 hcore.1 hcore.2.1 hcore.2.2.1 hcore.2.2.2.1
      hcore.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2 hname
  obtain ⟨hf', hnone', _⟩ := env_name_name_intern_frames hf hname
  have hinv' : SessionViewsCopiesInv input' bounds := by
    rw [hinput']
    exact session_views_copies_inv_mono (self := input) (self' := { input with env := e }) rfl rfl rfl hle hinv
  exact ⟨hcore', hinput' ▸ hbN, hinput' ▸ hbK, hinv', hinput' ▸ hf',
    fun h0 => hinput' ▸ hnone' h0, hcl', fun hw => hwr'.trans hw, hinput' ▸ hle⟩

/-- `SessionDeclareInv` preservation across `Kernel.quotient.declare` on every normal return
(both inner `Ok` and every inner `Err`, including potentially mutated intermediate states after
`display_name`, prerequisite interning, `check_primitive`, and `builtins.validate`), discharging
the `quotient.declare` backend obligation of `parse_input_declare_inner_inv_of_quot_ind` and
`parse_input_declare_inv_of_quot_ind`. -/
theorem quotient_declare_declare_inv
    (w64 : System.Platform.numBits = 64)
    {input input' : Kernel.parse.Input} {d : Kernel.env.Decl} {kind : Str}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF input)
    (hinv : SessionViewsCopiesInv input bounds)
    (hf : SessionNameInternFrames input.env.name_intern niBounds)
    (h : Kernel.quotient.declare input d kind = .ok (r, input')) :
    SessionDeclareInv input input' bounds niBounds := by
  have hrefl := sessionDeclareInv_refl hcore hinv hf
  unfold Kernel.quotient.declare at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact hrefl
  | Ok _ =>
    rcases bind_eq_ok h with ⟨r1, _, h⟩
    cases r1 with
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact hrefl
    | Ok _ =>
      rcases bind_eq_ok h with ⟨b, _, h⟩
      rcases bind_eq_ok h with ⟨⟨input1, display⟩, h1, h⟩
      have hinv1 : SessionDeclareInv input input1 bounds niBounds := by
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          rcases Prod.mk.inj (Result.ok_injective h1) with ⟨rfl, -⟩
          exact hrefl
        | true =>
          simp only [↓reduceIte] at h1
          rcases bind_eq_ok h1 with ⟨⟨_, input2⟩, hdn, h1⟩
          rcases Prod.mk.inj (Result.ok_injective h1) with ⟨rfl, -⟩
          obtain ⟨hc1, hbN1, hbK1, hi1, hf1, hnone1, _, hcl1, hwr1, hgrow1, _⟩ :=
            parse_views_display_name_inv w64 hcore hinv hf hdn
          exact ⟨hc1, hbN1, hbK1, hi1, hf1, hnone1, hcl1, fun hw => hwr1.trans hw, hgrow1⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      dsimp only [lift] at h; rw [Std.bind_ok] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rw [Std.bind_ok] at h
      rcases bind_eq_ok h with ⟨b1, _, h⟩
      cases b1 with
      | true =>
        simp only [↓reduceIte] at h
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact hinv1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rcases bind_eq_ok h with ⟨b2, _, h⟩
        rcases bind_eq_ok h with ⟨⟨input2, quot⟩, h2, h⟩
        have hinv2 : SessionDeclareInv input input2 bounds niBounds := by
          cases b2 with
          | true =>
            simp only [↓reduceIte] at h2
            rcases Prod.mk.inj (Result.ok_injective h2) with ⟨rfl, -⟩
            exact hinv1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h2
            rcases bind_eq_ok h2 with ⟨⟨_, input3⟩, hpq, h2⟩
            rcases Prod.mk.inj (Result.ok_injective h2) with ⟨rfl, -⟩
            exact sessionDeclareInv_trans hinv1
              (quotient_prerequisite_declare_inv w64 hinv1.1 hinv1.2.2.2.1 hinv1.2.2.2.2.1 hpq)
        rcases bind_eq_ok h with ⟨⟨mk1, input3⟩, hmk, h⟩
        have hinv3 : SessionDeclareInv input input3 bounds niBounds :=
          sessionDeclareInv_trans hinv2
            (quotient_prerequisite_declare_inv w64 hinv2.1 hinv2.2.2.2.1 hinv2.2.2.2.2.1 hmk)
        rcases bind_eq_ok h with ⟨b3, _, h⟩
        rcases bind_eq_ok h with ⟨s1, hs1, h⟩
        cases s1 with
        | inr p =>
          cases Result.ok_injective h
          cases b3 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs1
            cases Result.ok_injective hs1
          | true =>
            simp only [↓reduceIte] at hs1
            rcases bind_eq_ok hs1 with ⟨r2, _, hs1⟩
            cases r2 with
            | Ok _ => cases Result.ok_injective hs1
            | Err _ =>
              rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1)) with ⟨-, rfl⟩
              exact hinv3
        | inl input4 =>
          dsimp only [] at h
          have hi4 : input4 = input3 := by
            cases b3 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs1
              exact (Sum.inl.inj (Result.ok_injective hs1)).symm
            | true =>
              simp only [↓reduceIte] at hs1
              rcases bind_eq_ok hs1 with ⟨r2, _, hs1⟩
              cases r2 with
              | Err _ => cases Result.ok_injective hs1
              | Ok _ => exact (Sum.inl.inj (Result.ok_injective hs1)).symm
          rw [hi4] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨b5, _, h⟩
          rcases bind_eq_ok h with ⟨s2, hs2, h⟩
          cases s2 with
          | inr p =>
            cases Result.ok_injective h
            cases b5 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs2
              cases Result.ok_injective hs2
            | true =>
              simp only [↓reduceIte] at hs2
              rcases bind_eq_ok hs2 with ⟨r2, _, hs2⟩
              cases r2 with
              | Ok _ => cases Result.ok_injective hs2
              | Err _ =>
                rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2)) with ⟨-, rfl⟩
                exact hinv3
          | inl _ =>
            rcases bind_eq_ok h with ⟨⟨eq, input5⟩, heq_pre, h⟩
            have hinv5 : SessionDeclareInv input input5 bounds niBounds :=
              sessionDeclareInv_trans hinv3
                (quotient_prerequisite_declare_inv w64 hinv3.1 hinv3.2.2.2.1 hinv3.2.2.2.2.1 heq_pre)
            rcases bind_eq_ok h with ⟨r2, _, h⟩
            cases r2 with
            | Err _ =>
              rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
              exact hinv5
            | Ok _ =>
              rcases bind_eq_ok h with ⟨o, _, h⟩
              rcases bind_eq_ok h with ⟨s3, hs3, h⟩
              cases s3 with
              | inr p =>
                cases Result.ok_injective h
                cases o with
                | none => cases Result.ok_injective hs3
                | some _ =>
                  rcases bind_eq_ok hs3 with ⟨r3, _, hs3⟩
                  cases r3 with
                  | Ok _ => cases Result.ok_injective hs3
                  | Err _ =>
                    rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs3)) with ⟨-, rfl⟩
                    exact hinv5
              | inl _ =>
                rcases bind_eq_ok h with ⟨l, _, h⟩
                rcases bind_eq_ok h with ⟨⟨r3, input6⟩, hcp, h⟩
                obtain ⟨hcl6, hna6, hnk6, hni6, hcni6, hns6, hviews6, hwr6⟩ :=
                  quotient_check_primitive_frame_eq hcp
                have hinv6 : SessionDeclareInv input input6 bounds niBounds :=
                  sessionDeclareInv_trans hinv5
                    (sessionDeclareInv_of_frame_eq hinv5.1 hinv5.2.2.2.1 hinv5.2.2.2.2.1
                      hcl6 hna6 hnk6 hni6 hcni6 hns6 hviews6 hwr6)
                cases r3 with
                | Err _ =>
                  rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
                  exact hinv6
                | Ok _ =>
                  rcases bind_eq_ok h with ⟨b6, _, h⟩
                  rcases bind_eq_ok h with ⟨s4, hs4, h⟩
                  cases s4 with
                  | inr p =>
                    cases Result.ok_injective h
                    cases b6 with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hs4
                      cases Result.ok_injective hs4
                    | true =>
                      simp only [↓reduceIte] at hs4
                      rcases bind_eq_ok hs4 with ⟨b7, _, hs4⟩
                      cases b7 with
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hs4
                        cases Result.ok_injective hs4
                      | true =>
                        simp only [↓reduceIte] at hs4
                        rcases bind_eq_ok hs4 with ⟨r4, _, hs4⟩
                        cases r4 with
                        | Ok _ => cases Result.ok_injective hs4
                        | Err _ =>
                          rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs4)) with ⟨-, rfl⟩
                          exact hinv6
                  | inl input7 =>
                    dsimp only [] at h
                    have hi7 : input7 = input6 := by
                      cases b6 with
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hs4
                        exact (Sum.inl.inj (Result.ok_injective hs4)).symm
                      | true =>
                        simp only [↓reduceIte] at hs4
                        rcases bind_eq_ok hs4 with ⟨b7, _, hs4⟩
                        cases b7 with
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at hs4
                          exact (Sum.inl.inj (Result.ok_injective hs4)).symm
                        | true =>
                          simp only [↓reduceIte] at hs4
                          rcases bind_eq_ok hs4 with ⟨r4, _, hs4⟩
                          cases r4 with
                          | Err _ => cases Result.ok_injective hs4
                          | Ok _ => exact (Sum.inl.inj (Result.ok_injective hs4)).symm
                    rw [hi7] at h
                    rcases bind_eq_ok h with ⟨⟨r4, t⟩, _, h⟩
                    have hinv7 : SessionDeclareInv input { input6 with t } bounds niBounds :=
                      sessionDeclareInv_trans hinv6
                        (sessionDeclareInv_of_frame_eq hinv6.1 hinv6.2.2.2.1 hinv6.2.2.2.2.1
                          rfl rfl rfl rfl rfl rfl rfl id)
                    cases r4 with
                    | Err _ =>
                      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
                      exact hinv7
                    | Ok _ =>
                      obtain ⟨hcl8, hna8, hnk8, hni8, hcni8, hns8, hviews8, hwr8⟩ :=
                        parse_input_insert_decl_frame_eq h
                      exact sessionDeclareInv_trans hinv7
                        (sessionDeclareInv_of_frame_eq hinv7.1 hinv7.2.2.2.1 hinv7.2.2.2.2.1
                          hcl8 hna8 hnk8 hni8 hcni8 hns8 hviews8 hwr8)

/-- `declaration.Input.declare_inner` composition with `parse.Input.install`,
`declaration.Input.mutual_definition_block`, and `quotient.declare` discharged, leaving only the
explicit `inductive.add_typed` backend obligation. -/
theorem parse_input_declare_inner_inv_of_ind
    (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {decl : Kernel.declaration.Declaration}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (hind : ∀ {block r1 self1},
      Kernel.inductive.add_typed self block = .ok (r1, self1) →
      SessionDeclareInv self self1 bounds niBounds)
    (h : Kernel.declaration.Input.declare_inner self decl = .ok (r, self')) :
    SessionDeclareInv self self' bounds niBounds :=
  parse_input_declare_inner_inv_of_quot_ind hcore hinv hf
    (fun hq => quotient_declare_declare_inv w64 hcore hinv hf hq)
    hind h

/-- End-to-end `declaration.Input.declare` composition with `parse.Input.install`,
`declaration.Input.mutual_definition_block`, and `quotient.declare` discharged, leaving only the
explicit `inductive.add_typed` backend obligation while retaining `w64` and entry arena backing
`SessionArenaBackingWF self.env.names`. -/
theorem parse_input_declare_inv_of_ind
    (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {decl : Kernel.declaration.Declaration}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hbN : SessionArenaBackingWF self.env.names)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (hind : ∀ {block r1 self1},
      Kernel.inductive.add_typed self block = .ok (r1, self1) →
      SessionDeclareInv self self1 bounds niBounds)
    (h : Kernel.declaration.Input.declare self decl = .ok (r, self')) :
    SessionDeclareInv self self' bounds niBounds :=
  parse_input_declare_inv_of_quot_ind w64 hcore hbN hinv hf
    (fun hq => quotient_declare_declare_inv w64 hcore hinv hf hq)
    hind h

end LeapRefinement.Reader
