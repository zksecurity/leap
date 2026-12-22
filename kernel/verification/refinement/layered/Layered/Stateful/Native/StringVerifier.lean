import Layered.Stateful.Native.StringFinish

/-! Interpretation of all checks made by a successful string verifier run. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean Metalean.Checker.Value
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical Layered.Terms Layered.Check Model.Native

namespace Layered.Stateful.Native

theorem verifier_string_equations {start out : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {drop : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {D : CharTerms L.E P} {Bl : Bools L.E}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {ev : env.Environment} {c : native.Closure} {nStr : U32}
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {so : Fin ι.nsorts} {ctor : Fin (ι.nctors so)}
    {hi : IsEmpty (Fin (ι.nindices so))} {occ : Occurrence} {dec : IndBlockDecor L.E η}
    {u : Level 0}
    (st : VState G Δ start) (world : VWorld start drop g K L P (some Bl))
    (envEq : start.en.env = ev)
    (nat : start.en.known.nat = some start.nat) (succ : start.en.known.nat_succ = some start.succ)
    (schema : (maskedNatFree start drop).ByteArrayTypeSchema)
    (rows : SafeLiteralRows ev start.en.known (toStr "String.ofList"))
    (clean : StringKnownClean (maskedNatFree start drop) drop) (chars : CharHeads L.B D)
    (closure : ClosureInFootprint start drop g K c) (arith : StringArithmetic L P Bl c)
    (level0 : ι.nlevels = 0) (params : ι.nparams = 0)
    (str : start.en.known.string = some nStr) (res : L.B.resolve nStr = some occ)
    (coord : L.B.coord occ = some (.ind η so)) (decor : L.B.indDecor η = some dec)
    (unique : ∀ c', c' = ctor) (lt : 0 < ι.allCtorArity (.inl so) ctor)
    (read : denoteCoord L.E L.B (.ind η so) List.nil = some D.str)
    (proj : GenericProjOK L.E η (Head.here.map L.pre.sigs) so ctor hi
      (fun i => Fin.elim0 (i.cast level0)) u (splitFields ((dec.ctorPerm (.inl so) ctor).toMeta ⟨0, lt⟩)))
    (bound : start.next.val + 34 < 2 ^ 32) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let body := Twin.Body.Kernel.native.literals.Verifier.string_schemas start ev start.en.known c
           body.eval body.entry q = .ok ((some (), out), rest)) :
    StringVerified L D
      (canonicalProjTerm L.E η (Head.here.map L.pre.sigs) so ctor hi
        (fun i => Fin.elim0 (i.cast level0)) u (fun i => Fin.elim0 (i.cast params))
        (splitFields ((dec.ctorPerm (.inl so) ctor).toMeta ⟨0, lt⟩)) (.app (w D.ofList) (v 0))) := by
  obtain ⟨B, rfl, heads, bs, byteTy, byteRead, packing⟩ := world.byteSlots nat succ schema
  have slots := world.charSlots rows chars
  have byteSlot : LiteralSlot start drop g K L start.en.known.byte_array List.nil byteTy := by
    obtain ⟨_, ext, _, _, agree⟩ := world.world
    obtain ⟨i, _, found, _⟩ := rows start.en.known.byte_array (by simp [literalSlots])
    exact .of_litC agree (by decide)
      ((found.trans (ext.byte_array i found).symm).trans agree.knownMatch.byte_array) byteRead
  obtain ⟨_, mid, b, bytes, ch, st1, e1, n1, br, rb, rc, calls⟩ :=
    stringStartP st world bs byteSlot slots.char (by omega) legal run
  obtain ⟨l, le, d, ble, v7, v8, v9, v10, v11, logic, gl, gd, gb, decideCall,
    ⟨_, _, ll, runL⟩, branch, disj, conj, charCall⟩ := calls
  obtain ⟨_, leH, dH, bleH, st7, e7, n7, hl, hd, hb, decision⟩ :=
    stringDecisionP st1 (st.vworld_mono world e1) (closure.of_vext e1)
      logic gl gd gb arith (by omega) decideCall
  have x7 := e1.trans e7
  have world7 := st.vworld_mono world x7
  have clo7 := closure.of_vext x7
  have br7 := br.mono e7
  have rb7 := rb.mono e7
  have rc7 := rc.mono e7
  obtain ⟨_, _, _, _, _, _, getF, getE, getA, flatSlot, encodeHead, appendSlot⟩ :=
    string_list_headsP st7 world7 clo7 (VRead.lt st7 br7.byte) (VRead.lt st7 br7.list)
      (VRead.lt st7 br7.nil) (VRead.lt st7 br7.array) (VRead.lt st7 br7.byteMk)
      (VRead.lt st7 rb7) (VRead.lt st7 rc7) (by omega) ll runL
  have slots7 : CharSlots v7 drop g K L D start.en.known := by
    rw [← x7.knownEq]
    exact world7.charSlots (x7.knownEq.symm ▸ rows) chars
  obtain ⟨_, st8, e8, n8, lists, projection⟩ :=
    verifier_string_list_soundP st7 world7 slots7 clo7 br7 rb7 rc7 level0 params
      str res coord decor unique lt read proj getF getE getA flatSlot encodeHead appendSlot
      (by omega) ll runL
  have x8 := x7.trans e8
  obtain ⟨ofn, key, foot, kept, head⟩ := slots.ofNat
  refine stringFinishP st8 (st.vworld_mono world x8) (x8.envEq.trans envEq)
    (StringKnownClean.of_known_eq (W := maskedNatFree start drop) x8.knownEq clean)
    ⟨ofn, key, cfootprint_of_vext foot x8, kept, head⟩ (closure.of_vext x8)
    logic gl hl gd hd hb ?_ arith heads packing (br7.mono e8) (rc7.mono e8)
    getE encodeHead lists projection (by omega) branch disj conj charCall
  intro diteH falseH ht hf
  obtain ⟨lh, lm, checks⟩ := decision diteH falseH ht hf
  exact ⟨lh, lm.of_vext (e7.trans e8), checks⟩

end Layered.Stateful.Native
