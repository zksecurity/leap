import Layered.Check.ModuleDirectory

/-! # The row installed by artifact replay -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check.ModuleCodec

/-- Only an opaque row can acquire a different type handle during publication.
The replacement retains the decoded identity, including the theorem fingerprint. -/
inductive ReplayRow (raw : env.Decl) : env.Decl → Prop where
  | unchanged : ReplayRow raw raw
  | shared (ty : U32) (opaqueKind : raw.kind = .Opaque)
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
  | shared _ kind _ _ => exact (other kind).elim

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
      (opaqueKind : raw.kind = .Opaque) (safe : raw.unsafe_ = false) (total : raw.«partial» = false)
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
  | shared key prior _ _ kind safe total found _ _ =>
    exact ⟨.shared _ kind safe total,
      .inr ⟨key, prior, Result.ok_injective ((before.map key).symm.trans found), rfl⟩⟩

end Layered.Check.ModuleCodec
