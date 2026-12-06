import Layered.Check.StringSchema
import Layered.Check.WorldMeta

/-!
# The Engine World Matches Its Engine

An engine whose term store is well formed, whose node and metadata overlays agree with the store,
and whose environment and known constants satisfy `EnvOK` and `KnownOK` matches `engineWorld en`.
`hNat` is the one fact the extracted code does not establish: an authorized native arithmetic
operation's `Nat.zero` and `Nat.succ` are safe rows (`native::matches` reaches them only through the
embedded reference packages).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem engineWorld_matches {en : nbe.Engine} {rows : U32 → Option env.Decl}
    (hok : StoreOK en.t.u.levels en.t.scope) (hlw : LevelArenaWF en.t.u.levels)
    (hnb : NodeOverlayOK en) (hmb : MetaOverlayOK en)
    (hE : EnvOK en.t en.env en.context rows) (hK : KnownOK en.env en.context en.known)
    (hNat : ∀ (n : U32), (engineWorld en).authorized n →
      (∀ z, (engineWorld en).known.nat_zero = some z →
        (engineWorld en).ReservedSafe (engineWorld en).known.nat_zero z) ∧
      (∀ s, (engineWorld en).known.nat_succ = some s →
        (engineWorld en).ReservedSafe (engineWorld en).known.nat_succ s)) :
    WorldMatches (engineWorld en) en where
  srcLevels := engineWorld_srcLevels hlw.mem
  node := engineWorld_node hok.terms.nodesWF hnb
  decl := engineWorld_decl
  cls := engineWorld_cls hE.table
  known := rfl
  metaHasFree := world_metaHasFree (fun _ _ h => h) hok.terms hmb
    (fun vw e n hvw hn => arenaCell_some_lt hok.terms.nodesWF (engineWorld_node hok.terms.nodesWF hnb vw e n hvw hn))
  metaHasFreeTrue := world_metaHasFreeTrue (fun _ _ h => h) hok.terms hmb
  metaShortBound := world_metaShortBound (fun _ _ h => h) hok.terms hmb
  metaPolymorphic := world_metaPolymorphic (fun _ _ h => h) hok.terms hmb (fun _ _ => engineWorld_level.mpr)
    (fun _ _ h => h)
  metaKeySupportClosed := world_metaKeySupportClosed (fun _ _ h => h) hok.terms hmb
  metaKeySupportMasked := world_metaKeySupportMasked (fun _ _ h => h) hok.terms hmb
  metaMask := world_metaMask (fun _ _ h => h) hok.terms hmb
  metaShortBoundLe := world_metaShortBoundLe (fun _ _ h => h) hok.terms hmb
  levelZero := engineWorld_levelZero hlw
  levelDefined := engineWorld_levelDefined hok hlw
  argsDefined := engineWorld_argsDefined hok hlw
  indResLevel := engineWorld_indResLevel hE hlw
  declNoFree := engineWorld_declNoFree hE
  knownReserved := engineWorld_knownReserved hE hK
  knownDecl := engineWorld_knownDecl hE.table hK
  natOpMatch := engineWorld_natOp
  nativeAuthorized := fun n op hop h => by
    refine ⟨?_, NativeMatch.of_authorized h⟩
    simp only [engineWorld] at hop
    split at hop
    · rename_i hex; exact hex
    · cases hop
  authorizedNatReserved := hNat
  stringSchemaSupported := engineWorld_stringSchemaSupported hE.table hok.terms.nodesWF hlw
  nonrecStructure := engineWorld_nonrecStructure hE.table
  ctorFieldsFitU32 := engineWorld_ctorFieldsFitU32 hE
  srcLevelCell := fun _ _ h => h
  srcLevelArenaWF := hlw
  nodeAvoids e n hn := by
    obtain ⟨raw, hraw⟩ := hok.terms.decodes e (arenaCell_some_lt hok.terms.nodesWF hn)
    exact ⟨raw.looseBound, avoids_of_raw (fun _ _ h => h) hraw _
      (fun ho => Nat.lt_irrefl _ (RawTerm.occurs_lt raw _ ho))⟩

#print axioms engineWorld_matches

end Layered.Check
