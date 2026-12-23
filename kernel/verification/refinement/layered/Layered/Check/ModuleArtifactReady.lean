import Layered.Check.ModuleScope
import LeapRefinement.EndStatement.ModuleWire

/-! # Registry and pending publication invariants for the module alphabet -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement.ModuleWire

namespace Layered.Check.ModuleCodec

/-- The module names stored in the installed registry are UTF-8. -/
def RegistryNamesDecode (input : parse.Input) : Prop :=
  ∀ index entry, moduleMapGet input.views.artifacts index = Result.ok (some entry) →
    ∃ spelling, Leap.EndStatement.strToUTF8? (alloc.sync.Arc.as_ref (alloc.sync.Arc.as_ref entry).name) = some spelling

def quotientText : QuotKind → String
  | .type => "type"
  | .ctor => "ctor"
  | .lift => "lift"
  | .ind => "ind"

/-- The quotient spelling of each declaration available to the writer is the
one certified by its catalogue. -/
def CanonicalQuotPayloads (input : parse.Input) : Prop :=
  ∀ key row native text, env.Environment.get input.env key = Result.ok (.Ok row) →
    row.kind = .Quot native → alloc.string.String.as_str native = Result.ok text →
    ∃ q, Leap.EndStatement.strToUTF8? text = some (quotientText q)

/-- The extra writer case for an unsafe inductive encoded as an axiom. -/
def pendingSelection (row : env.Decl) : Result (Sum Unit parse.artifact.decls.Group) :=
  match row.kind with
  | .Axiom => do
    let identity ← core.option.Option.as_deref (core.ops.deref.DerefArc env.Identity) row.identity
    let bootstrap ← match identity with
      | none => Result.ok false
      | some identity =>
        match identity with
        | .Inductive _ _ _ _ _ _ unsafeFlag _ _ _ _ _ => if unsafeFlag then Result.ok true else Result.ok false
        | _ => Result.ok false
    if bootstrap then Result.ok (.inr .BootstrapInductive) else Result.ok (.inl ())
  | _ => Result.ok (.inl ())

/-- The group selected from the first row when the block is emitted. -/
def pendingGroup (row : env.Decl) : Result parse.artifact.decls.Group := do
  let selection ← pendingSelection row
  match selection with
  | .inl _ => parse.artifact.decls.Group.of row.kind row.unsafe_ row.«partial»
  | .inr group => Result.ok group

/-- Only the head of a pending writing block determines its directory group.
Stock replay contributes rows to the environment without adding a pending block. -/
def PendingBlockGroups (input : parse.Input) : Prop :=
  ∀ block ∈ input.views.installed_blocks.val, ∀ key, block.val[0]? = some key →
    (∀ saved ∈ input.views.partial_definitions.val, saved.name ≠ key) ∧
    ∀ row group, env.Environment.get input.env key = Result.ok (.Ok row) → pendingGroup row = Result.ok group →
      (group = .Single → block.val.length = 1) ∧ group ≠ .BootstrapInductive

/-- Source-installed partial rows have bodies in the effective table. An active
mask saves such a row and replaces it with an axiom whose partial flag is false. -/
def SourcePartialDefinitions (input : parse.Input) : Prop :=
  ∀ key row, env.Environment.get input.env key = Result.ok (.Ok row) → row.«partial» = true →
    ∃ value hints, row.kind = .Definition value hints

/-- The registry and pending block facts for reachable source inputs. -/
structure ArtifactsReady (input : parse.Input) : Prop where
  registry : RegistryNamesDecode input
  quotients : CanonicalQuotPayloads input
  savedDefinitions : ∀ row ∈ input.views.partial_definitions.val, ∃ value hints, row.kind = .Definition value hints
  groups : PendingBlockGroups input

end Layered.Check.ModuleCodec
