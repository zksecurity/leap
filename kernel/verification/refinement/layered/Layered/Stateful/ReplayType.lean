import Layered.Check.ModuleReplayType
import Layered.Stateful.EqualSound
import Layered.Stateful.Module

/-! # Denotation of a replayed theorem with a shared type -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.Refinement.Terms Layered.Terms Layered.Sim Layered.Check.ModuleCodec

namespace Layered.Stateful

/-- The prior handle is the left operand. The incoming declaration supplies the
right operand's denotation, even when both handles are identical and the
comparison succeeds without reading either node. -/
theorem replayTypeDenotes {s : parse.Input} {raw : env.Decl} {prior : U32}
    {initial final : declaration.identical.Equal} {r : Model.Row}
    (store : TermStoreWF s.t.scope)
    (fresh : declaration.identical.Equal.Insts.CoreDefaultDefault.default = .ok initial)
    (equal : declaration.identical.Equal.expr initial s.t prior raw.ty = .ok (true, final))
    (decoded : DenotesRow s raw r) : DenotesRow s { raw with ty := prior } r := by
  obtain ⟨inv, _, _, certified⟩ := equal_expr_sound store (equal_default_inv fresh) equal
  exact ⟨decoded.name, decoded.params, inv.denotesTerm decoded.type prior certified,
    decoded.kind, decoded.unsafeEq, decoded.partialEq⟩

/-- The old environment bounds the shared type. All other fields retain
their decoded bounds, and the certified comparison transfers the type. -/
theorem replayChoicePacked {s : parse.Input} {rows : U32 → Option env.Decl} {raw actual : env.Decl}
    (before : RepPacked s rows) (bounds : PackedDeclOK s raw) (choice : ReplayChoice s raw actual) :
    ReplayRow raw actual ∧ PackedDeclOK s actual ∧
      ∀ r, DenotesRow s raw r → DenotesRow s actual r := by
  refine ⟨(choice.origin before.envRows).1, ?_⟩
  cases choice with
  | unchanged => exact ⟨bounds, fun _ h => h⟩
  | shared key prior _ _ _ _ _ found fresh equal =>
    have read := Result.ok_injective ((before.envRows.map key).symm.trans found)
    have bound := (before.envHandles key prior read).1
    exact ⟨⟨bounds.names, ⟨bound, bounds.handles.2⟩, bounds.quotTag⟩,
      fun _ h => replayTypeDenotes before.terms.phys.store.terms.store fresh equal h⟩

/-- At each decoded key, publication stores a row with the same identity and meaning.
A successful comparison may change the physical type witness of a theorem. -/
def PublishedRow (input output : parse.Input) (rows : U32 → Option env.Decl)
    (raw : env.Decl) : Prop :=
  ∃ actual, rows raw.name = some actual ∧ ReplayRow raw actual ∧
    ∀ r, DenotesRow input raw r → DenotesRow output actual r

theorem PublishedRow.prepend {s t u : parse.Input} {rows : U32 → Option env.Decl}
    {d : env.Decl} (pub : PublishedRow t u rows d) (grow : ArenasExtend s t) :
    PublishedRow s u rows d := by
  obtain ⟨actual, read, shape, transfer⟩ := pub
  exact ⟨actual, read, shape, fun r h => transfer r (h.mono grow)⟩

theorem PublishedRow.ofChoice {s t : parse.Input} {rows : U32 → Option env.Decl}
    {raw actual : env.Decl} (shape : ReplayRow raw actual)
    (transfer : ∀ r, DenotesRow s raw r → DenotesRow s actual r)
    (stored : rows actual.name = some actual) (grow : ArenasExtend s t) :
    PublishedRow s t rows raw :=
  ⟨actual, by rwa [← shape.nameEq], shape, fun r h => (transfer r h).mono grow⟩

end Layered.Stateful
