import Layered.Check.ModuleDirectory

/-! # The row installed by artifact replay -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check.ModuleCodec

/-- Only a safe, non-partial theorem can acquire a new type handle during publication.
The replacement retains the decoded identity, including the theorem fingerprint. -/
inductive ReplayRow (raw : env.Decl) : env.Decl → Prop where
  | unchanged : ReplayRow raw raw
  | shared (ty : U32) (theoremRow : parse.views.is_theorem raw = .ok true)
      (safe : raw.unsafe_ = false) (total : raw.«partial» = false) :
      ReplayRow raw { raw with ty }

namespace ReplayRow

variable {raw installed : env.Decl}

theorem nameEq (h : ReplayRow raw installed) : installed.name = raw.name := by
  cases h <;> rfl

theorem identity (h : ReplayRow raw installed) : installed.identity = raw.identity := by
  cases h <;> rfl

theorem of_nonopaque (h : ReplayRow raw installed) (other : installed.kind ≠ .Opaque) :
    installed = raw := by
  cases h with
  | unchanged => rfl
  | shared _ theoremRow _ _ =>
    unfold parse.views.is_theorem at theoremRow
    cases kind : raw.kind with
    | Opaque => exact (other kind).elim
    | Axiom | Definition _ _ | Inductive _ _ _ _ _ _ _ _ _ | Constructor _ _ _ | Recursor _ _ _ _ _ _ _ | Quot _ =>
      simp [kind] at theoremRow

theorem of_partial (h : ReplayRow raw installed) (flag : installed.«partial» = true) :
    installed = raw := by
  cases h with
  | unchanged => rfl
  | shared _ _ _ total => cases total.symm.trans flag

theorem names {decoded actual : List env.Decl} (aligned : List.Forall₂ ReplayRow decoded actual) :
    actual.map env.Decl.name = decoded.map env.Decl.name := by
  induction aligned with
  | nil => rfl
  | cons row _ ih => simp only [List.map_cons, row.nameEq, ih]

theorem same (rows : List env.Decl) : List.Forall₂ ReplayRow rows rows := by
  induction rows with
  | nil => exact .nil
  | cons _ _ ih => exact .cons .unchanged ih

theorem append {a b c d : List env.Decl} (first : List.Forall₂ ReplayRow a b)
    (last : List.Forall₂ ReplayRow c d) : List.Forall₂ ReplayRow (a ++ c) (b ++ d) := by
  induction first with
  | nil => exact last
  | cons row _ ih => exact .cons row ih

end ReplayRow

/-- The selected handle must come from an actual lookup in this input. The
comparison starts with a fresh memo and puts the prior type on the left. -/
inductive ReplayChoice (s : parse.Input) (raw : env.Decl) : env.Decl → Prop where
  | unchanged : ReplayChoice s raw raw
  | shared (key : U32) (prior : env.Decl) (initial final : declaration.identical.Equal)
      (theoremRow : parse.views.is_theorem raw = .ok true) (safe : raw.unsafe_ = false) (total : raw.«partial» = false)
      (found : Leap.EndStatement.lookupDeclInMap s.env.decls key = .ok (some prior))
      (fresh : declaration.identical.Equal.Insts.CoreDefaultDefault.default = .ok initial)
      (equal : declaration.identical.Equal.expr initial s.t prior.ty raw.ty = .ok (true, final)) :
      ReplayChoice s raw { raw with ty := prior.ty }

theorem ReplayChoice.origin {s : parse.Input} {raw actual : env.Decl} {rows : U32 → Option env.Decl}
    (choice : ReplayChoice s raw actual) (before : EnvRows s.env rows) :
    ReplayRow raw actual ∧
      (actual = raw ∨ ∃ key prior, rows key = some prior ∧ actual.ty = prior.ty) := by
  cases choice with
  | unchanged => exact ⟨.unchanged, .inl rfl⟩
  | shared key prior _ _ theoremRow safe total found _ _ =>
    exact ⟨.shared _ theoremRow safe total,
      .inr ⟨key, prior, Result.ok_injective ((before.map key).symm.trans found), rfl⟩⟩

/-- A published type comes from the decoded block or a previously installed row.
This includes chains of copies encountered within the same block. -/
def ReplayTypeOrigins (prior : U32 → Option env.Decl) (decoded installed : List env.Decl) : Prop :=
  ∀ P : U32 → Prop, (∀ key d, prior key = some d → P d.ty) →
    (∀ d ∈ decoded, P d.ty) → ∀ d ∈ installed, P d.ty

/-- The head is inserted before the tail is replayed. A later row may reuse
the head's handle, whose source must then be traced back one step further. -/
theorem ReplayTypeOrigins.cons {prior : U32 → Option env.Decl} {raw actual : env.Decl}
    {rest later : List env.Decl}
    (tail : ReplayTypeOrigins (Function.update prior actual.name (some actual)) rest later)
    (origin : actual = raw ∨ ∃ key d, prior key = some d ∧ actual.ty = d.ty) :
    ReplayTypeOrigins prior (rest ++ [raw]) (actual :: later) := by
  intro P old decoded d member
  have head : P actual.ty := by
    rcases origin with same | ⟨key, priorRow, read, eq⟩
    · rw [same]
      exact decoded raw (by simp)
    · rw [eq]
      exact old key priorRow read
  rcases List.mem_cons.mp member with rfl | more
  · exact head
  · refine tail P ?_ (fun r mem => decoded r (List.mem_append_left _ mem)) d more
    intro key r atKey
    by_cases hit : key = actual.name
    · subst key
      rw [Function.update_self] at atKey
      exact Option.some.inj atKey ▸ head
    · exact old key r (by rwa [Function.update_of_ne hit] at atKey)

theorem ReplayRow.decodedOfOther {decoded actual : List env.Decl}
    (aligned : List.Forall₂ ReplayRow decoded actual) {d : env.Decl} (mem : d ∈ actual)
    (other : d.kind ≠ .Opaque) : d ∈ decoded := by
  obtain ⟨raw, atRaw, shape⟩ := List.Forall₂.mem_right aligned d mem
  rwa [shape.of_nonopaque other]

theorem ReplayRow.decodedOfPartial {decoded actual : List env.Decl}
    (aligned : List.Forall₂ ReplayRow decoded actual) {d : env.Decl} (mem : d ∈ actual)
    (flag : d.«partial» = true) : d ∈ decoded := by
  obtain ⟨raw, atRaw, shape⟩ := List.Forall₂.mem_right aligned d mem
  rwa [shape.of_partial flag]

end Layered.Check.ModuleCodec
