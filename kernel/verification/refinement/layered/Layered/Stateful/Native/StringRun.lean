import Layered.Stateful.Native.StringVerifier

/-! Recover the checked string equations in the original consumer's table. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean Metalean.Checker.Value
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical Layered.Terms Layered.Check Model.Native

namespace Layered.Stateful.Native

variable {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {k kw : nbe.Known}
  {S : U32 → Bool} {g : GenContextC} {K : U32 → Prop}
  {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}

theorem LiteralWorld.stringClean {v : native.Verifier}
    (h : LiteralWorld t ev ctx k kw S g K L P Bl)
    (clean : StringKnownClean (maskWorld (natFreeWorld t ev kw) S) S)
    (key : v.en.known = k) : StringKnownClean (maskedNatFree v S) S := by
  obtain ⟨str, ol, ch, ofn, bytes⟩ := clean
  have ext : KnownExtends v.en.known kw := key.symm ▸ h.ext
  exact ⟨fun i e => str i (ext.string i e), fun i e => ol i (ext.string_of_list i e),
    fun i e => ch i (ext.char_ i e), fun i e => ofn i (ext.char_of_nat i e), h.byteClean bytes key⟩

/-- The selected string slot must resolve to the consumer's occurrence:
it is positive in the captured table, and restriction only filters resolutions. -/
theorem LiteralWorld.stringRun {n nStr : U32} {D : CharTerms L.E P}
    {vs after : NativeVerdicts} {owner : Option InputId} {q : Cursor pureSignature}
    {safeAt : U32 → Prop} {kept : Lean.Name → Prop}
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {so : Fin ι.nsorts} {ctor : Fin (ι.nctors so)}
    {hi : IsEmpty (Fin (ι.nindices so))} {occ : Occurrence} {dec : IndBlockDecor L.E η}
    {u : Level 0}
    (h : LiteralWorld t ev ctx k kw S g K
      { L with B := restrictTable L.B safeAt kept, srcLevels := arenaCell t.u.levels } P Bl)
    (clean : StringKnownClean (maskWorld (natFreeWorld t ev kw) S) S)
    (arith : ArithmeticReceipts t ev ctx kw S g K
      { L with B := restrictTable L.B safeAt kept, srcLevels := arenaCell t.u.levels } P Bl)
    (closed : DeclsClosed t ev) (prior : VerdictsOK t ev ctx vs)
    (verified : NativeVerifierRun t ev ctx vs n out after owner q)
    (spelling : native.spelling ev n = .ok "String.ofList")
    (chars : CharHeads L.B D)
    (level0 : ι.nlevels = 0) (params : ι.nparams = 0)
    (str : kw.string = some nStr) (res : L.B.resolve nStr = some occ)
    (coord : L.B.coord occ = some (.ind η so)) (decor : L.B.indDecor η = some dec)
    (unique : ∀ c', c' = ctor) (lt : 0 < ι.allCtorArity (.inl so) ctor)
    (read : denoteCoord L.E L.B (.ind η so) List.nil = some D.str)
    (proj : GenericProjOK L.E η (Head.here.map L.pre.sigs) so ctor hi
      (fun i => Fin.elim0 (i.cast level0)) u (splitFields ((dec.ctorPerm (.inl so) ctor).toMeta ⟨0, lt⟩))) :
    StringVerified L D
      (canonicalProjTerm L.E η (Head.here.map L.pre.sigs) so ctor hi
        (fun i => Fin.elim0 (i.cast level0)) u (fun i => Fin.elim0 (i.cast params))
        (splitFields ((dec.ctorPerm (.inl so) ctor).toMeta ⟨0, lt⟩)) (.app (w D.ofList) (v 0))) := by
  let L₀ := { L with B := restrictTable L.B safeAt kept, srcLevels := arenaCell t.u.levels }
  obtain ⟨rows, envOK⟩ := h.phys.envOK
  obtain ⟨closure, deps, start, next, terms, cursor, legal, selected, receipts, post, legalTail, tail⟩ :=
    literal_verifier_tail h.phys.storeOK h.phys.levelsWF h.phys.instOK envOK
      h.phys.nameKeysFlat h.known h.phys.knownRes closed prior verified spelling stringOfList_not_nat
  have safe := selected_literal_rows h.phys.storeOK h.phys.levelsWF envOK legal selected
  have heads := charHeads_to_restriction (L := L) h clean safe chars
  obtain ⟨foot, B, rfl, depsEq⟩ := h.stringDependencies clean arith legal selected receipts
  obtain ⟨v, w, G, Δ, pos, stop, st, world, envEq, key, nat, succ, zero, nodes, ext, legalOp, dispatch⟩ :=
    h.init post legalTail tail
  have schema := selected_byte_schema (v := v) (ctx := ctx) (rows := rows)
    h.phys.storeOK h.phys.levelsWF (envEq.symm ▸ envOK) legal
    (envEq.symm ▸ key.symm ▸ selected) nodes ext world (h.byteClean clean.2.2.2.2 key)
  have carry : ∀ {i}, CFootprint (maskWorld (natFreeWorld t ev kw) S) g K i →
      CFootprint (maskedNatFree v S) g K i :=
    cfootprint_of_node_decl_eq (by funext i; exact congrFun nodes i.val)
      (by funext i; dsimp only [maskedNatFree, maskWorld, natFreeWorld]; rw [envEq])
  have captured : v.en.known.string = some nStr := by
    obtain ⟨i, _, found, _⟩ := safe k.string (by simp [literalSlots])
    obtain rfl := Option.some.inj ((h.ext.string i found).symm.trans str)
    rw [key, found]
  have slots := world.charSlots (L := withTermsLevels L₀ v.en.t) (ev := ev) (key.symm ▸ safe) (D := D) heads
  have resolve : L₀.B.resolve nStr = some occ := by
    obtain ⟨i, found, _, _, o, _, atSlot, _⟩ := slots.str
    obtain rfl := Option.some.inj (found.symm.trans captured)
    change (restrictTable L.B safeAt kept).resolve i = some o at atSlot
    by_cases good : safeAt i
    · simp [L₀, restrictTable, good, res]
    · simp [restrictTable, good] at atSlot
  apply StringVerified.of_restriction (L := L) (safeAt := safeAt) (kept := kept) (t := t)
  refine verifier_string_equations (L := withTermsLevels L₀ v.en.t) (c := closure) (D := D)
    st world envEq (key.symm ▸ nat) (key.symm ▸ succ) schema (key.symm ▸ safe)
    (h.stringClean clean key) heads ?_ ⟨depsEq.ble, depsEq.add, depsEq.div, depsEq.mod⟩ level0 params captured resolve coord decor unique lt
    read proj (by rw [zero]; decide) legalOp (string_dispatch (key.symm ▸ dispatch))
  intro text m get
  exact ⟨carry (foot text m get).1, (foot text m get).2⟩

end Layered.Stateful.Native
