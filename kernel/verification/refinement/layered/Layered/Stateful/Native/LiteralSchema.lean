import Layered.Check.StringSchema
import Layered.Stateful.Native.LiteralDependencies

/-! The canonical package read before dependency verification supplies the
byte schema for the initialized verifier, including the string verifier. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Leap.Host Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical Layered.Terms Layered.Check
open Model.Native

namespace Layered.Stateful.Native

variable {v : native.Verifier} {S : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
  {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}

/-- Dependency calls restore the input cells. Building level one can extend the
level arena, and the original schema still holds over the extended cells. -/
theorem selected_byte_schema {t : term.Terms} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    {n text closure deps q rest} {owner : Option InputId}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels)
    (envOK : EnvOK t v.en.env ctx rows)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (selected : LiteralVerifierSelection t v.en.env v.en.known n text closure deps q rest)
    (nodes : termCell v.en.t.scope = termCell t.scope)
    (extension : ArenaExtends t.u.levels v.en.t.u.levels)
    (world : VWorld v S g K L P Bl)
    (bytes : ByteArrayKnownClean (maskedNatFree v S) S) :
    (maskedNatFree v S).ByteArrayTypeSchema := by
  obtain ⟨_, ext, _, clean, _⟩ := world.world
  have known := knownClean_of_knownExtends ext clean
  apply world.subClosed₀.byteArrayTypeSchema_of ⟨known.1, known.2.1, known.2.2.1⟩ bytes
  rw [natFreeWorld_eq_natFree_engineWorld (en := v.en) envOK.table]
  let en := { v.en with t := t }
  have node : ∀ (e : U32) x, termCell en.t.scope e.val = some x → (engineWorld v.en).node e = some x :=
    fun e x h => (congrFun nodes e.val).trans h
  have level : ∀ (l : U32) u, LvlEval (arenaCell en.t.u.levels) l u → (engineWorld v.en).level l = some u :=
    fun _ _ h => engineWorld_level.mpr (LvlEval.mono extension h)
  have decl : ∀ n d, rows n = some d → (engineWorld v.en).decl n = some (declInfo d) := by
    intro m d h
    rw [engineWorld_decl_rows envOK.table, h]
    rfl
  have wf := store.terms.store
  obtain ⟨_, run | run⟩ := selected.package
  · have check := Leap.Host.Transfer.nbe.canonical_string_package_src wf.packed wf.extra wf.level_args
      levels.mem envOK.declsFlat legal run
    have result := (stringSchemaSupported_of_check (en := en) (W₀ := engineWorld v.en)
      node level envOK.table wf decl rfl check).1
    exact result
  · have check := Leap.Host.Transfer.nbe.canonical_byte_array_package_src wf.packed wf.extra wf.level_args
      levels.mem envOK.declsFlat legal run
    exact byteArraySchemaSupported_of_check (en := en) (W₀ := engineWorld v.en)
      node level envOK.table wf decl rfl check

end Layered.Stateful.Native
