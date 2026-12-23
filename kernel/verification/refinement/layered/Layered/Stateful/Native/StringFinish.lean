import Layered.Stateful.Native.StringEvidence
import Layered.Stateful.Native.StringDecision
import Layered.Stateful.Native.StringBranch
import Layered.Stateful.Native.StringConnectives
import Layered.Stateful.Native.ConnectiveHeads
import Layered.Stateful.Native.CharSchemas

/-! The branch, connective and character verifiers complete the checked
UTF-8 equations at the helper heads selected by the same closure. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Terms
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical Layered.Terms Layered.Check Model.Native

namespace Layered.Stateful.Native

theorem stringFinishP {start v9 v10 v11 out : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {drop : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {B : ByteTerms L.E} {D : CharTerms L.E B.P} {Bl : Bools L.E}
    {l : native.Logic} {c : native.Closure} {b : native.literals.Bytes} {k : nbe.Known}
    {ev : env.Environment} {ch n d ne : U32} {o : Option InputId}
    {bytes flat encode append leH dH bleH : Expr L.ζ 0 0} {lhs : Expr L.ζ 0 1}
    (st : VState G Δ start) (world : VWorld start drop g K L B.P (some Bl))
    (envEq : start.en.env = ev) (clean : StringKnownClean (maskedNatFree start drop) drop)
    (slot : LiteralSlot start drop g K L k.char_of_nat List.nil D.ofNat)
    (closure : ClosureInFootprint start drop g K c)
    (logic : native.Verifier.logic start c = .ok (some l))
    (le : c.get (toStr "Nat.le") = .ok (some n)) (hle : DenotesHead L n 0 leH)
    (dec : c.get (toStr "Nat.decLe") = .ok (some d)) (hdec : DenotesHead L d 0 dH)
    (ble : BoolEq B.P Bl bleH (fun a b => decide (a ≤ b)))
    (decision : ∀ diteH falseH, DenotesHead L l.dite 1 diteH → DenotesHead L l.false_ 0 falseH →
      ∃ lh, LogicMatch start drop g K L l lh ∧
        DecSchC B.P lh (fun a b => ap₂ (w leH) a b) dH bleH)
    (arith : StringArithmetic L B.P Bl c)
    (heads : ByteHeads L.B B) (packing : B.Packing bytes)
    (br : BytesRead start drop g K L B List.nil .nil b)
    (charRead : VRead L start drop g K List.nil .nil ch D.char)
    (getE : c.get (toStr "String.utf8EncodeChar") = .ok (some ne))
    (encodeHead : DenotesHead L ne 0 encode)
    (lists : StringListChecks B D flat encode append)
    (projection : ClosedCheck L.E (tele1 (.app D.list D.char)) (w bytes) lhs
      (ByteHeads.pack B (.app (w flat) (v 0))))
    (bound : start.next.val + 22 < 2 ^ 32)
    (branch : SchemaSuccess o (Twin.Body.Kernel.native.literals.Verifier.branch_schemas start l c b.list ch) v9)
    (disj : SchemaSuccess o (Twin.Body.Kernel.native.literals.Verifier.connective_schemas v9 ev l c false) v10)
    (conj : SchemaSuccess o (Twin.Body.Kernel.native.literals.Verifier.connective_schemas v10 ev l c true) v11)
    (chars : SchemaSuccess o (Twin.Body.Kernel.native.literals.Verifier.char_schemas v11 ev k c b ch) out) :
    StringVerified L D lhs := by
  obtain ⟨_, _, lb, runB⟩ := branch
  obtain ⟨⟨ft, kt⟩, _, _, ⟨ff, kf⟩, _⟩ := v_logic_closure closure logic
  obtain ⟨_, _, i, iteH, diteH, falseH, _, st9, e9, n9, getIte, hi, ht, hf⟩ :=
    string_branch_headsP st world closure ft kt ff kf (VRead.lt st br.list)
      (VRead.lt st charRead) (by omega) lb runB
  obtain ⟨lh, lm, decLe⟩ := decision diteH falseH ht hf
  obtain ⟨na, addH, ga, ha, addEq⟩ := arith.add
  obtain ⟨nd, divH, gd, hd, divEq⟩ := arith.div
  obtain ⟨nm, modH, gm, hm, modEq⟩ := arith.mod
  obtain ⟨_, _, lo, runO⟩ := disj
  have world9 := st.vworld_mono world e9
  obtain ⟨no, ndo, orH, decOrH, go, ho, gdo, hdo⟩ :=
    connectiveHeadsP st9 world9 (closure.of_vext e9) (lm.of_vext e9) (by omega) lo runO
  -- Only the disjunction and its decision heads are used by the first check.
  -- Each verifier supplies the remaining heads before their equations are used.
  let base : Utf8Sem L.E := {
    B := packing.utf8, Bl := Bl, L := lh, charTy := D.char, charOfNat := D.ofNat
    charOfNatAux := D.ofNat, listChar := .app D.list D.char, nilChar := .app D.nil D.char
    consChar := .app D.cons D.char, utf8EncodeChar := encode, flatMapCharU8 := flat
    appendU8 := append, iteU8L := .app iteH B.listU8, diteChar := .app lh.dite D.char
    orHead := orH, orInl := orH, orInr := orH, andHead := orH, andIntro := orH
    decOr := decOrH, decAnd := decOrH, natLe := leH, natDecLe := dH
    bleOp := bleH, addOp := addH, divOp := divH, modOp := modH, elseFn := v 0
    charTyTyped := D.charTy, charOfNatTyped := D.ofNatTy, listCharTyped := D.listTy
    nilCharTyped := D.nilTy, consCharTyped := D.consTy }
  obtain ⟨_, leftH, rightH, st10, e10, n10, orCheck⟩ :=
    verifier_or_soundP (S := base) st9 world9 (e9.envEq.trans envEq)
      (closure.of_vext e9) (lm.of_vext e9) go ho gdo hdo (by omega) lo runO
  have x10 := e9.trans e10
  have world10 := st.vworld_mono world x10
  obtain ⟨_, _, la, runA⟩ := conj
  obtain ⟨nc, ndc, andH, decAndH, gc, hc, gdc, hdc⟩ :=
    connectiveHeadsP st10 world10 (closure.of_vext x10) (lm.of_vext x10) (by omega) la runA
  let both := { base with orInl := leftH, orInr := rightH, andHead := andH, decAnd := decAndH }
  obtain ⟨_, introH, st11, e11, n11, andCheck⟩ :=
    verifier_and_soundP (S := both) st10 world10 (x10.envEq.trans envEq)
      (closure.of_vext x10) (lm.of_vext x10) gc hc gdc hdc (by omega) la runA
  have x11 := x10.trans e11
  let sem := { both with andIntro := introH }
  have helpers : CharHelpers L sem c na nd nm :=
    ⟨ga, ha, gd, hd, gm, hm, ⟨n, le, hle⟩, ⟨d, dec, hdec⟩, ⟨nc, gc, hc⟩, ⟨no, go, ho⟩,
      ⟨ndc, gdc, hdc⟩, ⟨ndo, gdo, hdo⟩, ⟨ne, getE, encodeHead⟩, ⟨i, iteH, getIte, hi, rfl⟩, rfl⟩
  have read := br.mono x11
  obtain ⟨_, _, lc, runC⟩ := chars
  obtain ⟨ofn, key, foot, kept, head⟩ := slot
  obtain ⟨_, aux, fallback, _, _, _, add, div, modCheck, charCheck⟩ :=
    verifier_char_schemas_soundP (D := D) (S := sem) st11 (st.vworld_mono world x11)
      (x11.envEq.trans envEq) (StringKnownClean.of_known_eq (W := maskedNatFree start drop) x11.knownEq clean)
      ⟨ofn, key, cfootprint_of_vext foot x11, kept, head⟩ rfl (closure.of_vext x11) helpers
      logic (lm.of_vext x11) (charRead.mono x11) read.list read.ofNat read.nil read.cons (by omega) lc runC
  let S := { sem with charOfNatAux := aux, elseFn := fallback }
  have branchCheck := verifier_string_branch_soundP (S := S) st world lm closure getIte hi
    rfl rfl br.list charRead (by omega) lb runB
  refine ⟨B, heads, bytes, packing, S, rfl, rfl, rfl, rfl, rfl, ?_, ble, addEq, divEq, modEq, projection⟩
  exact {
    reflectsCongr := branchCheck.reflectsCongr, reflectsLit := branchCheck.reflectsLit
    introCongr := branchCheck.introCongr, decLe := decLe
    flatMapNil := lists.flatMapNil, flatMapCons := lists.flatMapCons
    appendTy := lists.appendTy, appendNil := lists.appendNil, appendCons := lists.appendCons
    addCongr := add, divCongr := div, modCongr := modCheck
    utf8CharTy := lists.utf8CharTy, utf8Char := charCheck.utf8Char
    iteCongr := branchCheck.iteCongr, iteLit := branchCheck.iteLit
    diteCongr := branchCheck.diteCongr, diteTrue := branchCheck.diteTrue
    orTy := orCheck.orTy, andTy := andCheck.andTy
    decOrTy := orCheck.decOrTy, decAndTy := andCheck.decAndTy
    orInlTy := orCheck.orInlTy, orInrTy := orCheck.orInrTy, andIntroTy := andCheck.andIntroTy
    decOrTrueL := orCheck.decOrTrueL, decOrFalseTrue := orCheck.decOrFalseTrue
    decAndTrue := andCheck.decAndTrue, elseFnTy := charCheck.elseFnTy
    charOfNatEq := charCheck.charOfNatEq, charOfNatThenTy := charCheck.charOfNatThenTy }

end Layered.Stateful.Native
