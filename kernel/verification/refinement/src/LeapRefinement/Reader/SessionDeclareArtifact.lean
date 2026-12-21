module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.CliqueBounds
public import LeapRefinement.Reader.SessionDecl
public import LeapRefinement.Reader.SessionViewBounds
public import LeapRefinement.Reader.SessionInductive
public import LeapRefinement.Reader.SessionDeclareInductive
public import LeapRefinement.Reader.SessionIndexRollback
public import LeapRefinement.Reader.SessionArtifactLifecycle

/-!
# Declaration `IndexMapsEq` and `SessionArtifactInv` Lift (`declaration.Input.declare`)

Proves normal-return `SessionIndexRollback.IndexMapsEq` preservation across
`Kernel.declaration.Input.declare` (all seven `Declaration` variants, both inner `Ok` and every
inner `Err`) and lifts `SessionDeclareInductive.parse_input_declare_inv` into the eight-conjunct
`SessionArtifactInv` bundle with arbitrary independent copies (`bs`), name-intern (`niBs`), and
index-map snapshot (`snaps`) stacks for the transactional module caller.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Kernel
open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint

/-! ## Private Helpers -/

private theorem quotient_prerequisite_index_maps_eq_sda
    {input input' : Kernel.parse.Input} {text : Str} {n : Std.U32}
    (h : Kernel.quotient.prerequisite input text = .ok (n, input')) :
    SessionIndexRollback.IndexMapsEq input input' := by
  unfold Kernel.quotient.prerequisite at h
  rcases bind_eq_ok h with ⟨⟨_, e⟩, _, h⟩
  rcases bind_eq_ok h with ⟨b, _, h⟩
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  | true =>
    simp only [↓reduceIte] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

private theorem quotient_declare_index_maps_eq_sda
    {input input' : Kernel.parse.Input} {d : Kernel.env.Decl} {kind : Str}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.quotient.declare input d kind = .ok (r, input')) :
    SessionIndexRollback.IndexMapsEq input input' := by
  unfold Kernel.quotient.declare at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨r1, _, h⟩
    cases r1 with
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
    | Ok _ =>
      rcases bind_eq_ok h with ⟨b, _, h⟩
      rcases bind_eq_ok h with ⟨⟨input1, display⟩, h1, h⟩
      have heq1 : SessionIndexRollback.IndexMapsEq input input1 := by
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          rcases Prod.mk.inj (Result.ok_injective h1) with ⟨rfl, -⟩
          exact ⟨rfl, rfl, rfl⟩
        | true =>
          simp only [↓reduceIte] at h1
          rcases bind_eq_ok h1 with ⟨⟨_, input2⟩, hdn, h1⟩
          rcases Prod.mk.inj (Result.ok_injective h1) with ⟨rfl, -⟩
          exact parse_views_display_name_index_maps_eq hdn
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
        exact heq1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rcases bind_eq_ok h with ⟨b2, _, h⟩
        rcases bind_eq_ok h with ⟨⟨input2, quot⟩, h2, h⟩
        have heq2 : SessionIndexRollback.IndexMapsEq input input2 := by
          cases b2 with
          | true =>
            simp only [↓reduceIte] at h2
            rcases Prod.mk.inj (Result.ok_injective h2) with ⟨rfl, -⟩
            exact heq1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h2
            rcases bind_eq_ok h2 with ⟨⟨_, input3⟩, hpq, h2⟩
            rcases Prod.mk.inj (Result.ok_injective h2) with ⟨rfl, -⟩
            exact SessionIndexRollback.indexMapsEq_trans heq1
              (quotient_prerequisite_index_maps_eq_sda hpq)
        rcases bind_eq_ok h with ⟨⟨mk1, input3⟩, hmk, h⟩
        have heq3 : SessionIndexRollback.IndexMapsEq input input3 :=
          SessionIndexRollback.indexMapsEq_trans heq2
            (quotient_prerequisite_index_maps_eq_sda hmk)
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
              exact heq3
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
                exact heq3
          | inl _ =>
            rcases bind_eq_ok h with ⟨⟨eq, input5⟩, heq_pre, h⟩
            have heq5 : SessionIndexRollback.IndexMapsEq input input5 :=
              SessionIndexRollback.indexMapsEq_trans heq3
                (quotient_prerequisite_index_maps_eq_sda heq_pre)
            rcases bind_eq_ok h with ⟨r2, _, h⟩
            cases r2 with
            | Err _ =>
              rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
              exact heq5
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
                    exact heq5
              | inl _ =>
                rcases bind_eq_ok h with ⟨l, _, h⟩
                rcases bind_eq_ok h with ⟨⟨r3, input6⟩, hcp, h⟩
                have heq6 : SessionIndexRollback.IndexMapsEq input input6 :=
                  SessionIndexRollback.indexMapsEq_trans heq5
                    (quotient_check_primitive_index_maps_eq hcp)
                cases r3 with
                | Err _ =>
                  rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
                  exact heq6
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
                          exact heq6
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
                    rcases bind_eq_ok h with ⟨_, _, h⟩
                    rcases bind_eq_ok h with ⟨⟨r4, t⟩, _, h⟩
                    cases r4 with
                    | Err _ =>
                      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
                      exact heq6
                    | Ok _ =>
                      have heq7 : SessionIndexRollback.IndexMapsEq input { input6 with t } := heq6
                      have h8 := parse_input_insert_decl_index_maps_eq h
                      exact SessionIndexRollback.indexMapsEq_trans heq7 h8

private theorem finish_package_index_maps_eq_sda
    {self self' : Kernel.parse.Input}
    {res r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.finish_package self res = .ok (r, self')) :
    SessionIndexRollback.IndexMapsEq self self' := by
  unfold Kernel.parse.Input.finish_package at h
  cases res with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

private theorem transaction_result_index_maps_eq_sda
    {self self' : Kernel.parse.Input}
    {res r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.transaction.Input.transaction_result self res = .ok (r, self')) :
    SessionIndexRollback.IndexMapsEq self self' := by
  unfold Kernel.parse.transaction.Input.transaction_result at h
  rcases bind_eq_ok h with ⟨b, _, h⟩
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  | true =>
    simp only [↓reduceIte] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

private theorem declare_inner_index_maps_eq_sda (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {decl : Kernel.declaration.Declaration}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.declaration.Input.declare_inner self decl = .ok (r, self')) :
    SessionIndexRollback.IndexMapsEq self self' := by
  unfold Kernel.declaration.Input.declare_inner at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  | Ok same =>
    cases same with
    | true =>
      simp only [↓reduceIte] at h
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases decl with
      | Axiom sig unsafe_ =>
        rcases bind_eq_ok h with ⟨r1, _, h⟩
        cases r1 with
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact ⟨rfl, rfl, rfl⟩
        | Ok d =>
          unfold Kernel.parse.Input.declaration at h
          exact parse_input_install_index_maps_eq h
      | Definition sig value hints safety =>
        rcases bind_eq_ok h with ⟨r1, _, h⟩
        cases r1 with
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact ⟨rfl, rfl, rfl⟩
        | Ok _ =>
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨r2, _, h⟩
          cases r2 with
          | Err _ =>
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
            exact ⟨rfl, rfl, rfl⟩
          | Ok d =>
            unfold Kernel.parse.Input.declaration at h
            exact parse_input_install_index_maps_eq h
      | Theorem sig value =>
        rcases bind_eq_ok h with ⟨r1, _, h⟩
        cases r1 with
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact ⟨rfl, rfl, rfl⟩
        | Ok _ =>
          rcases bind_eq_ok h with ⟨r2, _, h⟩
          cases r2 with
          | Err _ =>
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
            exact ⟨rfl, rfl, rfl⟩
          | Ok d =>
            unfold Kernel.parse.Input.typed_theorem at h
            exact parse_input_install_index_maps_eq h
      | Opaque sig value unsafe_ =>
        rcases bind_eq_ok h with ⟨r1, _, h⟩
        cases r1 with
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact ⟨rfl, rfl, rfl⟩
        | Ok _ =>
          rcases bind_eq_ok h with ⟨r2, _, h⟩
          cases r2 with
          | Err _ =>
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
            exact ⟨rfl, rfl, rfl⟩
          | Ok d =>
            unfold Kernel.parse.Input.declaration at h
            exact parse_input_install_index_maps_eq h
      | Inductive block =>
        rcases bind_eq_ok h with ⟨⟨res, self1⟩, hadd, hfin⟩
        exact SessionIndexRollback.indexMapsEq_trans
          (inductive_add_typed_index_maps_eq w64 hadd)
          (finish_package_index_maps_eq_sda hfin)
      | Quotient sig kind =>
        rcases bind_eq_ok h with ⟨kind1, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨r1, _, h⟩
        cases r1 with
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact ⟨rfl, rfl, rfl⟩
        | Ok d =>
          rcases bind_eq_ok h with ⟨⟨res, self1⟩, hq, hfin⟩
          exact SessionIndexRollback.indexMapsEq_trans
            (quotient_declare_index_maps_eq_sda hq)
            (finish_package_index_maps_eq_sda hfin)
      | MutualDefinitions defs safety =>
        exact declaration_input_mutual_definition_block_index_maps_eq h

/-! ## Public Theorems -/

/-- Normal-return `SessionIndexRollback.IndexMapsEq` preservation across
`Kernel.declaration.Input.declare` across all seven `Declaration` variants (both inner `Ok` and
every inner `Err`), requiring only `w64` and no session-invariant premises. -/
theorem parse_input_declare_index_maps_eq (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {decl : Kernel.declaration.Declaration}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.declaration.Input.declare self decl = .ok (r, self')) :
    SessionIndexRollback.IndexMapsEq self self' := by
  unfold Kernel.declaration.Input.declare at h
  rcases bind_eq_ok h with ⟨rtr, _, h⟩
  cases rtr with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨⟨names, types⟩, _, h⟩
    rcases bind_eq_ok h with ⟨it, hit, h⟩
    simp only [core.slice.Slice.iter] at hit
    cases Result.ok_injective hit
    rcases bind_eq_ok h with ⟨⟨b, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨b1, _, h⟩
    rcases bind_eq_ok h with ⟨s1, hs1, h⟩
    cases s1 with
    | inr p =>
      cases Result.ok_injective h
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs1
        cases Result.ok_injective hs1
      | true =>
        simp only [↓reduceIte] at hs1
        rcases bind_eq_ok hs1 with ⟨r1, _, hs1⟩
        cases r1 with
        | Ok _ => cases Result.ok_injective hs1
        | Err _ =>
          rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1)) with ⟨-, rfl⟩
          exact ⟨rfl, rfl, rfl⟩
    | inl _ =>
      rcases bind_eq_ok h with ⟨r1, _, h⟩
      rcases bind_eq_ok h with ⟨⟨result, c⟩, hand, h⟩
      unfold core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1 at hand
      rcases bind_eq_ok hand with ⟨⟨r_mid, b_mid, back⟩, hmatch, hand⟩
      have hhand :
          Result.ok (r_mid, ((!b, names, back, decl) : Kernel.declaration.Input.declare.closure_1)) =
          Result.ok (result, c) := by
        cases b_mid <;> exact hand
      rcases Prod.mk.inj (Result.ok_injective hhand) with ⟨hrmid, rfl⟩
      subst r_mid
      have hstep : SessionIndexRollback.IndexMapsEq self back := by
        cases r1 with
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective hmatch) with ⟨rfl, hrest⟩
          rcases Prod.mk.inj hrest with ⟨-, rfl⟩
          exact ⟨rfl, rfl, rfl⟩
        | Ok _ =>
          rcases bind_eq_ok hmatch with ⟨⟨r2, c1⟩, hcall, hmatch⟩
          rcases Prod.mk.inj (Result.ok_injective hmatch) with ⟨rfl, hrest⟩
          rcases Prod.mk.inj hrest with ⟨-, rfl⟩
          unfold Kernel.declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once
            at hcall
          cases b with
          | false =>
            rcases bind_eq_ok hcall with ⟨⟨r3, self1⟩, hdi, hcall⟩
            rcases Prod.mk.inj (Result.ok_injective hcall) with ⟨rfl, rfl⟩
            exact declare_inner_index_maps_eq_sda w64 hdi
          | true =>
            rcases bind_eq_ok hcall with ⟨s, _, hcall⟩
            cases s with
            | inl r3 =>
              rcases Prod.mk.inj (Result.ok_injective hcall) with ⟨rfl, rfl⟩
              exact ⟨rfl, rfl, rfl⟩
            | inr _ =>
              rcases bind_eq_ok hcall with ⟨⟨r3, self1⟩, hdi, hcall⟩
              rcases Prod.mk.inj (Result.ok_injective hcall) with ⟨rfl, rfl⟩
              exact declare_inner_index_maps_eq_sda w64 hdi
      rcases bind_eq_ok h with ⟨b2, _, h⟩
      cases b2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact SessionIndexRollback.indexMapsEq_trans hstep (transaction_result_index_maps_eq_sda h)
      | true =>
        simp only [↓reduceIte] at h
        cases b with
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          exact SessionIndexRollback.indexMapsEq_trans hstep (transaction_result_index_maps_eq_sda h)
        | false =>
          simp only [Bool.not_false, ↓reduceIte] at h
          rcases bind_eq_ok h with ⟨b3, _, h⟩
          cases b3 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            exact SessionIndexRollback.indexMapsEq_trans hstep (transaction_result_index_maps_eq_sda h)
          | true =>
            simp only [↓reduceIte] at h
            rcases bind_eq_ok h with ⟨self2, hreg, h⟩
            exact SessionIndexRollback.indexMapsEq_trans hstep
              (SessionIndexRollback.indexMapsEq_trans
                (parse_views_register_installed_index_maps_eq hreg)
                (transaction_result_index_maps_eq_sda h))

/-- Normal-return `SessionArtifactInv` preservation across `Kernel.declaration.Input.declare`
for all seven `Declaration` variants (both inner `Ok` and every inner `Err`), parameterized by
arbitrary independent copies (`bs`), name-intern (`niBs`), and index-map snapshot (`snaps`)
stacks. Reuses `SessionDeclareInductive.parse_input_declare_inv` (sourcing
`SessionArenaBackingWF self.env.names` from `SessionArtifactInv` and transporting both
`SessionArenaFlatOK` and both `SessionArenaBackingWF` conjuncts via `sessionArenaFlatOK_of_base_eq`
and `sessionArenaBackingWF_of_base_eq`) and `parse_input_declare_index_maps_eq` (transporting
`SessionIndexNestedWF` on the identical `snaps` stack), together with `compact_name_intern = none`,
`clique`, `env.written = none`, and `sessionArenaLen` monotonicity for downstream artifact commit
and rollback. -/
theorem parse_input_declare_artifact_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {decl : Kernel.declaration.Declaration}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs niBs : List Nat} {snaps : SessionIndexRollback.SessionIndexSnaps}
    (hinv : SessionArtifactInv self bs niBs snaps)
    (h : Kernel.declaration.Input.declare self decl = .ok (r, self')) :
    SessionArtifactInv self' bs niBs snaps ∧
    (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
    self'.clique = self.clique ∧
    (self.env.written = none → self'.env.written = none) ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names := by
  rcases hinv with ⟨hcore, hfn, hfk, hbN, hbK, hcop, hni, hidx⟩
  obtain ⟨hcore', hbaseN, hbaseK, hcop', hni', hnone', hcl', hwr', hlen_le⟩ :=
    parse_input_declare_inv w64 hcore hbN hcop hni h
  have hidx' :=
    SessionIndexRollback.sessionIndexNestedWF_of_eq hidx
      (parse_input_declare_index_maps_eq w64 h)
  exact ⟨⟨hcore',
    sessionArenaFlatOK_of_base_eq hfn hbaseN,
    sessionArenaFlatOK_of_base_eq hfk hbaseK,
    sessionArenaBackingWF_of_base_eq hbN hbaseN,
    sessionArenaBackingWF_of_base_eq hbK hbaseK,
    hcop', hni', hidx'⟩, hnone', hcl', hwr', hlen_le⟩

end LeapRefinement.Reader
