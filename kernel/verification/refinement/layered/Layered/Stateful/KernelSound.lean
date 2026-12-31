import LeapRefinement.Statement.NonVacuous
import LeapRefinement.Host.SessionRefinement
import Layered.Stateful.PureSim

/-!
# The session soundness assembly

`kernel_sound_assembled` composes `non_vacuous_of_host` (`Statement/NonVacuous.lean`), Layer (B)
`kernel_refines_simple` (`Host/SessionRefinement.lean`), and Layer (A) `pure_kernel_sound`
(`Layered.Stateful.PureSim`).
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Statement

/-- End-to-end M5 assembly: combines `non_vacuous_of_host` (`Statement/NonVacuous.lean`),
`kernel_refines_simple` (`Host/SessionRefinement.lean`), and `pure_kernel_sound`
(`Layered.Stateful.PureSim`) to prove the conclusion `Layered.Theorem` exports as `kernel_sound`. -/
theorem kernel_sound_assembled (b : BuildIdentity) (host : StdLibAndImagePremises b) :
    AdmitsAcceptingAndRejectingRuns (Runs b) ∧ ∀ (tr : Transcript), Runs b tr → SoundTranscript tr := by
  refine ⟨non_vacuous_of_host host, ?_⟩
  rintro tr ⟨H, hH, r, -, hc, rfl⟩
  exact pure_kernel_sound (kernel_refines_simple hH r hc)

/-- Composes `kernel_refines_simple` (`Host/SessionRefinement.lean`) and `pure_kernel_consistent`
(`Layered.Stateful.PureSim`) to prove the conclusion `Layered.Theorem` exports as `kernel_consistent`. -/
theorem kernel_consistent_assembled (b : BuildIdentity) :
    ∀ (tr : Transcript), Runs b tr → ConsistentTranscript tr := by
  rintro tr ⟨H, hH, r, -, hc, rfl⟩
  exact pure_kernel_consistent (kernel_refines_simple hH r hc)

/-- For some valid handle interpretation, each fresh safe constant in each settled
list has typed readings in the environment immediately preceding it. -/
theorem kernel_constant_prefix_typing_assembled (b : BuildIdentity) :
    ∀ (tr : Transcript), Runs b tr →
      ∃ ms, ValidHandleInterp tr ms ∧
        ∀ i, i ≤ tr.length → ∀ iid, ConstantPrefixTyping (settledDecls (tr.take i) ms iid) := by
  rintro tr ⟨H, hH, r, -, hc, rfl⟩
  obtain ⟨ms, hread, k, tids, hinit, hstep⟩ :=
    pure_session_trace_sim (kernel_refines_simple hH r hc)
  obtain ⟨chain, hTI, -⟩ := trace_sim_core _ ms k tids hinit hstep
  refine ⟨ms, hread, ?_⟩
  intro i hi iid
  obtain ⟨hinv, -, hp, hs⟩ := hTI i hi iid
  unfold settledDecls
  rw [hs.accepted_eq]
  refine hp.chainOK.constantPrefixTyping (inv_entries hinv) ?_ ?_
  · rw [hp.lenEq]; exact Nat.lt_succ_of_le hs.settledLeChecked
  · intro e he
    rw [← checkedPrefix_take hs.settledLeChecked] at he
    exact pred_of_mem_takeWhile he

end Layered.Stateful

namespace Leap.Statement

open Aeneas Aeneas.Std Kernel Leap.EndStatement

private def testDef (n : Lean.Name) (v : Model.Term) : Model.Decl :=
  .definition ⟨n, List.nil, .sort (.succ .zero)⟩ v .abbrev .safe

private theorem namedBody {e : InterpretedEnv} {n target : Lean.Name}
    (h : ConstantTypedBefore e (testDef n (.const target List.nil))) :
    e.roles.coord n = none ∧ ∃ rc, e.roles.coord target = some rc := by
  obtain ⟨fresh, -, _, _, -, -, value⟩ := h
  obtain ⟨_, hr, -⟩ := value _ rfl
  refine ⟨fresh, ?_⟩
  cases hr with
  | const _ head =>
    cases hc : e.roles.coord target with
    | none => simp [Roles.head, hc] at head
    | some rc => exact ⟨rc, rfl⟩

example : ¬ ConstantPrefixTyping [testDef `loop (.const `loop List.nil)] := by
  rintro ⟨_, -, step⟩
  obtain ⟨fresh, _, bound⟩ := namedBody (step 0 (by decide)).2
  rw [fresh] at bound
  cases bound

example : ¬ ConstantPrefixTyping [testDef `a (.const `b List.nil), testDef `b (.const `a List.nil)] := by
  rintro ⟨_, -, step⟩
  obtain ⟨-, rc, bound⟩ := namedBody (step 0 (by decide)).2
  obtain ⟨fresh, -⟩ := namedBody (step 1 (by decide)).2
  obtain ⟨_, -, keep, -⟩ := (step 0 (by decide)).1
  have contra := keep _ rc bound
  rw [fresh] at contra
  cases contra

example {b : BuildIdentity} (host : StdLibAndImagePremises b) :
    ConstantPrefixTyping [testDef `D (.sort .zero)] := by
  obtain ⟨threads, iid, nD, l1, eProp, eType, hr⟩ := non_vacuous_good host
  obtain ⟨ms, h, hp⟩ := Layered.Stateful.kernel_constant_prefix_typing_assembled b _ hr
  obtain ⟨p, h0, hn⟩ := h.built 1 ⟨.mkStrName iid 0#u32 "D", nD⟩ rfl
  rw [(h.base 1 iid).1] at h0
  cases h0
  obtain ⟨l, hl, h1⟩ := h.built 2 ⟨.level iid (.Succ 0#u32), l1⟩ rfl
  simp [HandleInterp.readUniv, (h.base 2 iid).2] at hl
  subst l
  obtain ⟨v, hv, hP⟩ := h.built 3 ⟨.node iid (.«Sort» 0#u32), eProp⟩ rfl
  simp [HandleInterp.readNode, (h.base 3 iid).2] at hv
  subst v
  obtain ⟨ty, ht, hT⟩ := h.built 4 ⟨.node iid (.«Sort» l1), eType⟩ rfl
  have k₂ := h.kept 2 ⟨.level iid (.Succ 0#u32), l1⟩ iid rfl (.inr (by simp [Event.IsOkRollback]))
  have k₃ := h.kept 3 ⟨.node iid (.«Sort» 0#u32), eProp⟩ iid rfl (.inr (by simp [Event.IsOkRollback]))
  have k₄ := h.kept 4 ⟨.node iid (.«Sort» l1), eType⟩ iid rfl (.inr (by simp [Event.IsOkRollback]))
  have nameD := k₄.1 _ _ (k₃.1 _ _ (k₂.1 _ _ hn))
  have val := k₄.2.2 _ _ hP
  simp [HandleInterp.readNode, k₃.2.1 _ _ h1] at ht
  subst ty
  have accepted := hp 7 (by simp) iid
  let d : declaration.Declaration :=
    .Definition ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eType⟩ eProp .Abbrev .Safe
  have read : (ms 5 iid).readDecl d = some (testDef `D (.sort .zero)) := by
    have params : (alloc.vec.Vec.from (List.nil : List U32) (by simp [Usize.max])).val = List.nil := by
      unfold alloc.vec.Vec.from
      exact Slice.from_val _ _
    simp [d, HandleInterp.readDecl, HandleInterp.readSig, nameD, val, hT, testDef,
      HandleInterp.readHints, HandleInterp.readSafety, params]
  dsimp only [d] at read
  simp [settledDecls, settledDeclsState, List.zipIdx, stepSettled, Call.targetInput,
    SettledState.empty, read, Decl.primaryNames, Decl.sigs, testDef] at accepted
  exact accepted

end Leap.Statement
