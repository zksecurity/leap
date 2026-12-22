import Layered.Check.PackageAuthorization
import Layered.Stateful.Native.Sound

/-!
# Safe literal rows at package entry

The verifier can run in a smaller environment than the one holding a verdict.
Use the operation spelling in a common extension to identify the selected
package, then carry each positive resolution and safe row to the holder.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check
open Leap.Host Leap.Host.PureRun Leap.Statement

namespace Layered.Stateful.Native

def literalSlots (k : nbe.Known) (text : Str) : List (Option U32) :=
  let bytes := [k.list, k.list_nil, k.list_cons, k.nat, k.nat_zero, k.nat_succ,
    k.byte_array, k.byte_array_mk, k.array, k.array_mk, k.uint8, k.uint8_of_nat]
  if text = toStr "String.ofList" then [k.string, k.string_of_list, k.char_, k.char_of_nat] ++ bytes
  else bytes

def SafeLiteralRows (ev : env.Environment) (k : nbe.Known) (text : Str) : Prop :=
  ∀ slot ∈ literalSlots k text, ∃ n d, slot = some n ∧
    lookupDeclInMap ev.decls n = .ok (some d) ∧ declSafe d

theorem selected_literal_rows {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {k n text closure deps q rest} {owner : Option InputId}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels)
    (envOK : EnvOK t ev ctx rows) (legal : AllReplies (LegalReply pureClosures owner) q)
    (selected : LiteralVerifierSelection t ev k n text closure deps q rest) :
    SafeLiteralRows ev k text := by
  have named : ∀ i d, lookupDeclInMap ev.decls i = .ok (some d) → d.name = i :=
    fun i d h => envOK.table.names i d (Result.ok_injective ((envOK.table.map i).symm.trans h))
  have wf := store.terms.store
  rcases selected with ⟨rfl, _, _, _, _, _, run, _⟩ | ⟨rfl, run, _⟩ | ⟨rfl, _, _, _, run, _⟩
  · have h := Leap.Host.Transfer.nbe.canonical_string_package_src wf.packed wf.extra wf.level_args
      levels.mem envOK.declsFlat legal run
    unfold SafeLiteralRows literalSlots
    rw [ite_eq_left rfl]
    exact strSchema_supported_safe named h
  · have h := Leap.Host.Transfer.nbe.canonical_byte_array_package_src wf.packed wf.extra wf.level_args
      levels.mem envOK.declsFlat legal run
    unfold SafeLiteralRows literalSlots
    rw [ite_eq_right (show toStr "ByteArray.size" ≠ toStr "String.ofList" by
      rw [Ne, toStr_eq_iff (lit_fits _ (by decide)) (lit_fits _ (by decide))]; decide)]
    exact byteSchema_supported_safe named h
  · have h := Leap.Host.Transfer.nbe.canonical_byte_array_package_src wf.packed wf.extra wf.level_args
      levels.mem envOK.declsFlat legal run
    unfold SafeLiteralRows literalSlots
    rw [ite_eq_right (show toStr "ByteArray.getAsNat!" ≠ toStr "String.ofList" by
      rw [Ne, toStr_eq_iff (lit_fits _ (by decide)) (lit_fits _ (by decide))]; decide)]
    exact byteSchema_supported_safe named h

/-- Only the positive resolutions need to persist. The verifier's original
key may have had empty slots that the current key fills. -/
theorem literalRows_of_receipt {t ev ctx n} {current : env.Environment} {s : String}
    (receipt : NativeMatch t ev ctx n) (keys : IndexExtends ev.name_keys current.name_keys)
    (spelling : native.spelling current n = .ok s) (literal : native.Op.of (toStr s) = .ok none) :
    ∃ k, HeadsAt ev ctx k ∧ SafeLiteralRows ev k (toStr s) := by
  induction receipt with
  | run store levels _ envOK flat known resolved _ _ verified _ =>
    obtain ⟨printed, text, op, k, closure, deps, _, _, _, _, printRun, deref, recognized,
        legalRow, newRun, legalKnown, selected, _⟩ :=
      nativeVerify_dependencies_startP verified.legal verified.returns
    have read := native_spelling_srcP flat verified.legal printRun
    obtain rfl := Result.ok_injective ((native_spelling_mono keys read).symm.trans spelling)
    have txt := verifier_spelling deref recognized (by rintro rfl; exact selected.spelling)
    subst text
    obtain rfl := Result.ok_injective (recognized.symm.trans literal)
    obtain rfl := Result.ok_injective ((Leap.Host.Transfer.nbe.Known.new_src envOK.nameMapFlat
      legalRow newRun).symm.trans known)
    exact ⟨_, resolved.headsAt, selected_literal_rows store levels envOK legalKnown selected⟩
  | grow _ _ keyStep _ heads rows _ ih =>
    obtain ⟨k, atKey, safe⟩ := ih (fun i x h => keys i x (keyStep i x h)) spelling
    refine ⟨k, fun i text m ht hm => heads text (List.mem_of_getElem? ht) m (atKey i text m ht hm), ?_⟩
    intro slot mem
    obtain ⟨m, d, eq, found, flags⟩ := safe slot mem
    exact ⟨m, d, eq, rows.safe found flags, flags⟩
  | shrink _ _ _ _ _ _ ih => exact ih keys spelling

/-- Entry authorization fixes the handles used by the current checker,
including the byte conversion even for the size operation. -/
theorem entry_literal_slot {entry current : env.Environment} {k n} {s : String}
    (auth : EntryAuthorized entry k n) (keys : IndexExtends entry.name_keys current.name_keys)
    (spelling : native.spelling current n = .ok s) (literal : native.Op.of (toStr s) = .ok none)
    (i : Nat) (text : Str) (atText : (knownTexts.map toStr)[i]? = some text)
    (slot : nbe.Known → Option U32) (atSlot : ∀ a, (knownOptions a)[i]? = some (slot a))
    (used : ∀ a, slot a ∈ literalSlots a (toStr s)) :
    ∃ m d, slot k = some m ∧ lookupDeclInMap entry.decls m = .ok (some d) ∧ declSafe d := by
  obtain ⟨t, ctx, res, receipt⟩ := auth
  obtain ⟨a, heads, safe⟩ := literalRows_of_receipt receipt keys spelling literal
  obtain ⟨m, d, eq, found, flags⟩ := safe _ (used a)
  have old := heads i text m atText (by rw [atSlot, eq])
  exact ⟨m, d, Result.ok_injective ((res i text _ atText (atSlot k)).symm.trans old), found, flags⟩

end Layered.Stateful.Native
